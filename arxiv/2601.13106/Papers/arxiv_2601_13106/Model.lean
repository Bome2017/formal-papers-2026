module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincenzo Lipardi, David Mestel, Georgios
   Stamoulis, "Product-State Approximation Algorithms for the Transverse Field Ising Model",
   arXiv:2601.13106, https://arxiv.org/abs/2601.13106. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# The Transverse Field Ising Model (TFIM) and Its Max-CSP Formulation

This module formalizes Section 2 of *Product-State Approximation Algorithms for the Transverse
Field Ising Model* (`arXiv:2601.13106`) by Vincenzo Lipardi, David Mestel, and Georgios Stamoulis.

## Main definitions

* `pauliY`, `blochState`: single-qubit Pauli `Y` and Bloch-sphere density matrix parameterization.
* `pauliXAt`, `pauliZAt`, `pauliZZ`: multi-qubit Pauli operators `Xᵢ`, `Zᵢ`, and `Zᵢ Zⱼ` built
  from `Cslib.Quantum.pauliXPow` and `Cslib.Quantum.pauliZPow`.
* `expectVal`: real expectation value `Re(Tr(ρ A))`.
* `productState`, `IsProductState`: `n`-qubit product states `⨂ᵢ ρᵢ`.
* `TFIMInstance`: a weighted signed TFIM instance on a finite simple graph `G = (V, E)`.
* `projZ`, `projX`, `hamiltonianTFIM`, `hamiltonianTFIM'`, `hamiltonianZ`, `fieldWeightSum`:
  the local projectors `Πᵢⱼ^Z`, `Πᵢ^X` and Hamiltonians `H_TFIM`, `H_TFIM'`, `H_Z`.
* `maxEigenvalue`, `minEigenvalue`, `tfimOpt`, `tfimOptZ`, `tfimOptProd`: extreme eigenvalues and
  quantum / product-state optima.

## Main results

* `isDensityMatrix_blochState_iff`, `exists_blochState_of_isDensityMatrix`: exact Bloch-ball
  characterization of single-qubit density matrices.
* `isDensityMatrix_productState`, `expectVal_productState_pauliXAt`,
  `expectVal_productState_pauliZAt_mul`: product states are density matrices with factorized Pauli
  expectations.
* `expectVal_le_maxEigenvalue`, `exists_pureState_expectVal_eq_maxEigenvalue`,
  `maxEigenvalue_add_le`: variational characterization and subadditivity of `λ_max`.
* `hamiltonianTFIM'_eq_affine_shift`, `maxEigenvalue_hamiltonianTFIM'_eq`: exact affine
  equivalence between `H_TFIM` and `H_TFIM'`.
* `projZ_isProjector_iff`, `projZ_posSemidef_iff`: Remark 1 of Section 2.
-/

public section

namespace Papers.arxiv_2601_13106

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped ComplexOrder MatrixOrder

private theorem ofReal_nonneg_iff (r : ℝ) : (0 : ℂ) ≤ (r : ℂ) ↔ 0 ≤ r := by
  rw [Complex.le_def]
  simp

/-! ### Single-qubit Pauli operators and Bloch states -/

/-- The single-qubit Pauli `Y` matrix `[[0, -i], [i, 0]]` on `Bool`. -/
def pauliY : Matrix Bool Bool ℂ :=
  fun b c ↦ if b = !c then (if b then Complex.I else -Complex.I) else 0

@[simp] theorem pauliY_apply (b c : Bool) :
    pauliY b c = if b = !c then (if b then Complex.I else -Complex.I) else 0 := by rfl

/-- Pauli `Y` is Hermitian. -/
theorem pauliY_isHermitian : pauliY.IsHermitian := by
  ext b c
  cases b <;> cases c <;> simp [conjTranspose_apply, pauliY_apply]

/-- Pauli `Y` squares to the identity. -/
theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply, pauliY_apply]

/-- Single-qubit Bloch state `(1/2)(I + x X + y Y + z Z)`. -/
noncomputable def blochState (x y z : ℝ) : Matrix Bool Bool ℂ :=
  (1 / 2 : ℂ) • (1 + (x : ℂ) • pauliX + (y : ℂ) • pauliY + (z : ℂ) • pauliZ)

/-- Explicit entries of `blochState x y z`. -/
theorem blochState_apply (x y z : ℝ) (b c : Bool) :
    blochState x y z b c =
      match b, c with
      | false, false => ((1 + z) / 2 : ℂ)
      | false, true => (((x : ℂ) - (y : ℂ) * Complex.I) / 2)
      | true, false => (((x : ℂ) + (y : ℂ) * Complex.I) / 2)
      | true, true => ((1 - z) / 2 : ℂ) := by
  cases b <;> cases c <;>
    simp [blochState, pauliX_apply, pauliY_apply, pauliZ_apply] <;> ring

/-- Every Bloch matrix is Hermitian. -/
theorem blochState_isHermitian (x y z : ℝ) : (blochState x y z).IsHermitian := by
  ext b c
  cases b <;> cases c <;>
    simp [conjTranspose_apply, blochState_apply, Complex.conj_ofReal, sub_eq_add_neg]

/-- Every Bloch matrix has trace `1`. -/
theorem trace_blochState (x y z : ℝ) : (blochState x y z).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_bool, blochState_apply]
  ring

private theorem star_dotProduct_blochState_mulVec (x y z : ℝ) (v : Bool → ℂ) :
    star v ⬝ᵥ (blochState x y z *ᵥ v) =
      (((1 + z) / 2 : ℝ) * Complex.normSq (v false) +
        ((1 - z) / 2 : ℝ) * Complex.normSq (v true) +
        x * (star (v false) * v true).re + y * (star (v false) * v true).im : ℝ) := by
  have h1 : star v ⬝ᵥ (blochState x y z *ᵥ v) =
      star (v false) * (blochState x y z false false * v false +
        blochState x y z false true * v true) +
      star (v true) * (blochState x y z true false * v false +
        blochState x y z true true * v true) := by
    simp only [dotProduct, mulVec, Fintype.sum_bool, Pi.star_apply]
    ring
  rw [h1]
  simp only [blochState_apply]
  apply Complex.ext
  · simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  · simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring

/-- A Bloch matrix `blochState x y z` is a density matrix if and only if `x² + y² + z² ≤ 1`. -/
theorem isDensityMatrix_blochState_iff (x y z : ℝ) :
    IsDensityMatrix (blochState x y z) ↔ x ^ 2 + y ^ 2 + z ^ 2 ≤ 1 := by
  constructor
  · intro hρ
    have hdet : 0 ≤ (blochState x y z).det := hρ.posSemidef.det_nonneg
    have hdet_eq : (blochState x y z).det = (((1 - (x ^ 2 + y ^ 2 + z ^ 2)) / 4 : ℝ) : ℂ) := by
      have h2 : (blochState x y z).det =
          blochState x y z false false * blochState x y z true true -
            blochState x y z false true * blochState x y z true false := by
        rw [Matrix.det_apply]
        rw [Finset.sum_eq_add (1 : Equiv.Perm Bool) (Equiv.swap false true)]
        · simp
          ring
        · decide
        · intro σ _ hσ
          exfalso
          rcases Bool.dichotomy (σ false) with hf | hf
          · apply hσ.1; ext b; cases b
            · exact hf
            · by_contra hb
              have htrue : σ true = false := by cases h : σ true <;> simp_all
              exact Bool.false_ne_true (σ.injective (hf.trans htrue.symm))
          · apply hσ.2; ext b; cases b
            · simpa [Equiv.swap_apply_left] using hf
            · by_contra hb
              have htrue : σ true = true := by cases h : σ true <;> simp_all
              exact Bool.false_ne_true (σ.injective (hf.trans htrue.symm))
        · simp
        · simp
      rw [h2]
      simp only [blochState_apply]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hdet_eq, ofReal_nonneg_iff] at hdet
    linarith
  · intro hle
    refine ⟨?_, trace_blochState x y z⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨blochState_isHermitian x y z, fun v ↦ ?_⟩
    rw [star_dotProduct_blochState_mulVec, ofReal_nonneg_iff]
    set a := (star (v false) * v true).re
    set b := (star (v false) * v true).im
    set n0 := Complex.normSq (v false)
    set n1 := Complex.normSq (v true)
    have hn0 : 0 ≤ n0 := Complex.normSq_nonneg _
    have hn1 : 0 ≤ n1 := Complex.normSq_nonneg _
    have hab : a ^ 2 + b ^ 2 = n0 * n1 := by
      have hsq : Complex.normSq (star (v false) * v true) = n0 * n1 := by
        rw [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]
      rw [Complex.normSq_apply] at hsq
      linarith
    have hcs : -(x * a + y * b) ≤ Real.sqrt ((x ^ 2 + y ^ 2) * (a ^ 2 + b ^ 2)) := by
      have hsq : (-(x * a + y * b)) ^ 2 ≤ (x ^ 2 + y ^ 2) * (a ^ 2 + b ^ 2) := by
        nlinarith [sq_nonneg (x * b - y * a)]
      exact le_trans (le_abs_self _) (by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hsq)
    have hxy : x ^ 2 + y ^ 2 ≤ 1 - z ^ 2 := by linarith
    have hz1 : 0 ≤ 1 + z := by nlinarith
    have hz2 : 0 ≤ 1 - z := by nlinarith
    have hprod : (x ^ 2 + y ^ 2) * (a ^ 2 + b ^ 2) ≤ ((1 + z) * n0) * ((1 - z) * n1) := by
      rw [hab]
      have h0 : 0 ≤ n0 * n1 := mul_nonneg hn0 hn1
      nlinarith
    have hamgm : Real.sqrt (((1 + z) * n0) * ((1 - z) * n1)) ≤
        ((1 + z) * n0 + (1 - z) * n1) / 2 := by
      have h1 : 0 ≤ (1 + z) * n0 := mul_nonneg hz1 hn0
      have h2 : 0 ≤ (1 - z) * n1 := mul_nonneg hz2 hn1
      have hsq : ((1 + z) * n0) * ((1 - z) * n1) ≤ (((1 + z) * n0 + (1 - z) * n1) / 2) ^ 2 := by
        nlinarith [sq_nonneg ((1 + z) * n0 - (1 - z) * n1)]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith))
    have hstep := hcs.trans ((Real.sqrt_le_sqrt hprod).trans hamgm)
    linarith

/-- Real expectation value `⟨A⟩_ρ = Re(Tr(ρ A))`. -/
noncomputable def expectVal {ι : Type*} [Fintype ι] (ρ A : Matrix ι ι ℂ) : ℝ :=
  (ρ * A).trace.re

/-- For Hermitian matrices `ρ` and `A`, `Tr(ρ A)` is real. -/
theorem trace_mul_eq_ofReal_expectVal {ι : Type*} [Fintype ι] {ρ A : Matrix ι ι ℂ}
    (hρ : ρ.IsHermitian) (hA : A.IsHermitian) :
    (ρ * A).trace = (expectVal ρ A : ℂ) := by
  apply Complex.ext
  · simp [expectVal]
  · simp only [Complex.ofReal_im]
    have hconj : star (ρ * A).trace = (ρ * A).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hρ.eq,
        Matrix.trace_mul_comm]
    rw [Complex.star_def, Complex.conj_eq_iff_im] at hconj
    exact hconj

/-- `expectVal` is linear in its second argument (addition). -/
theorem expectVal_add {ι : Type*} [Fintype ι] (ρ A B : Matrix ι ι ℂ) :
    expectVal ρ (A + B) = expectVal ρ A + expectVal ρ B := by
  simp [expectVal, mul_add, Matrix.trace_add]

/-- `expectVal` negates in its second argument. -/
theorem expectVal_neg {ι : Type*} [Fintype ι] (ρ A : Matrix ι ι ℂ) :
    expectVal ρ (-A) = -expectVal ρ A := by
  simp [expectVal]

/-- `expectVal` is linear in its second argument (subtraction). -/
theorem expectVal_sub {ι : Type*} [Fintype ι] (ρ A B : Matrix ι ι ℂ) :
    expectVal ρ (A - B) = expectVal ρ A - expectVal ρ B := by
  rw [sub_eq_add_neg, expectVal_add, expectVal_neg, sub_eq_add_neg]

/-- `expectVal` scales linearly by real scalars in its second argument. -/
theorem expectVal_real_smul {ι : Type*} [Fintype ι] (ρ A : Matrix ι ι ℂ) (c : ℝ) :
    expectVal ρ ((c : ℂ) • A) = c * expectVal ρ A := by
  simp [expectVal, Matrix.mul_smul, Matrix.trace_smul]

/-- `expectVal` distributes over finite sums in its second argument. -/
theorem expectVal_sum {ι α : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) (s : Finset α)
    (f : α → Matrix ι ι ℂ) :
    expectVal ρ (∑ a ∈ s, f a) = ∑ a ∈ s, expectVal ρ (f a) := by
  simp [expectVal, Finset.mul_sum, Matrix.trace_sum]

/-- `expectVal ρ 1 = 1` for every density matrix `ρ`. -/
theorem expectVal_one {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : expectVal ρ 1 = 1 := by
  simp [expectVal, hρ.trace_eq_one]

/-- `expectVal ρ A ≥ 0` when `ρ` and `A` are positive semidefinite. -/
theorem expectVal_nonneg {ι : Type*} [Fintype ι] {ρ A : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hA : A.PosSemidef) : 0 ≤ expectVal ρ A := by
  have h := hρ.trace_mul_nonneg hA
  rw [trace_mul_eq_ofReal_expectVal hρ.isHermitian hA.isHermitian, ofReal_nonneg_iff] at h
  exact h

/-- `expectVal` of `pauliX` on a Bloch state equals `x`. -/
theorem expectVal_blochState_pauliX (x y z : ℝ) :
    expectVal (blochState x y z) pauliX = x := by
  simp only [expectVal, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_bool,
    blochState_apply, pauliX_apply]
  norm_num [Complex.add_re, Complex.mul_re, Complex.div_ofNat_re]

/-- `expectVal` of `pauliY` on a Bloch state equals `y`. -/
theorem expectVal_blochState_pauliY (x y z : ℝ) :
    expectVal (blochState x y z) pauliY = y := by
  simp only [expectVal, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_bool,
    blochState_apply, pauliY_apply]
  norm_num [Complex.add_re, Complex.mul_re, Complex.div_ofNat_re]
  ring

/-- `expectVal` of `pauliZ` on a Bloch state equals `z`. -/
theorem expectVal_blochState_pauliZ (x y z : ℝ) :
    expectVal (blochState x y z) pauliZ = z := by
  simp only [expectVal, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_bool,
    blochState_apply, pauliZ_apply]
  norm_num [Complex.add_re, Complex.mul_re, Complex.div_ofNat_re]
  ring

/-- Every single-qubit density matrix has a Bloch representation with `x² + y² + z² ≤ 1`. -/
theorem exists_blochState_of_isDensityMatrix {σ : Matrix Bool Bool ℂ}
    (hσ : IsDensityMatrix σ) :
    σ = blochState (expectVal σ pauliX) (expectVal σ pauliY) (expectVal σ pauliZ) ∧
      (expectVal σ pauliX) ^ 2 + (expectVal σ pauliY) ^ 2 + (expectVal σ pauliZ) ^ 2 ≤ 1 := by
  have hH := hσ.posSemidef.isHermitian
  have htr := hσ.trace_eq_one
  have h00_im : (σ false false).im = 0 := by
    have := congr_fun (congr_fun hH.eq false) false
    simp only [conjTranspose_apply, Complex.star_def, Complex.conj_eq_iff_im] at this
    exact this
  have h11_im : (σ true true).im = 0 := by
    have := congr_fun (congr_fun hH.eq true) true
    simp only [conjTranspose_apply, Complex.star_def, Complex.conj_eq_iff_im] at this
    exact this
  have h01 : σ true false = star (σ false true) := by
    have := congr_fun (congr_fun hH.eq true) false
    simpa [conjTranspose_apply] using this.symm
  have htr_re : (σ false false).re + (σ true true).re = 1 := by
    have := congr_arg Complex.re htr
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_bool, Complex.add_re,
      Complex.one_re] at this
    linarith
  have heq : σ = blochState (expectVal σ pauliX) (expectVal σ pauliY) (expectVal σ pauliZ) := by
    ext b c
    cases b <;> cases c
    · apply Complex.ext
      · simp [blochState_apply, expectVal, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          pauliZ_apply]
        linarith
      · simp [blochState_apply, h00_im]
    · apply Complex.ext
      · simp [blochState_apply, expectVal, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          pauliX_apply, pauliY_apply, h01]
      · simp [blochState_apply, expectVal, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          pauliX_apply, pauliY_apply, h01]
    · apply Complex.ext
      · simp [blochState_apply, expectVal, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          pauliX_apply, pauliY_apply, h01]
      · simp [blochState_apply, expectVal, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          pauliX_apply, pauliY_apply, h01]
    · apply Complex.ext
      · simp [blochState_apply, expectVal, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          pauliZ_apply]
        linarith
      · simp [blochState_apply, h11_im]
  refine ⟨heq, (isDensityMatrix_blochState_iff _ _ _).mp (heq ▸ hσ)⟩

/-! ### Multi-qubit Pauli operators and product states -/

section BitIndicator

variable {V : Type*} [DecidableEq V]

/-- Single-bit indicator vector `eᵢ : V → Bool` with `true` at `i` and `false` elsewhere. -/
def bitIndicator (i : V) : V → Bool :=
  fun k ↦ decide (k = i)

@[simp] theorem bitIndicator_apply (i k : V) : bitIndicator i k = decide (k = i) := by rfl

end BitIndicator

section ProductStateOps

variable {V : Type*} [Fintype V]

/-- Tensor product of `n` single-qubit operators `⨂ᵢ Aᵢ` on `V → Bool`. -/
def productState (σ : V → Matrix Bool Bool ℂ) : Matrix (V → Bool) (V → Bool) ℂ :=
  fun y z ↦ ∏ i, σ i (y i) (z i)

@[simp] theorem productState_apply (σ : V → Matrix Bool Bool ℂ) (y z : V → Bool) :
    productState σ y z = ∏ i, σ i (y i) (z i) := by rfl

/-- Conjugate transpose of a tensor product is componentwise. -/
theorem conjTranspose_productState (A : V → Matrix Bool Bool ℂ) :
    (productState A)ᴴ = productState (fun i ↦ (A i)ᴴ) := by
  ext y z
  simp [conjTranspose_apply, productState_apply]

end ProductStateOps

section ProductStateFintype

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Multiplication of tensor products is componentwise: `(⨂ᵢ Aᵢ)(⨂ᵢ Bᵢ) = ⨂ᵢ (Aᵢ Bᵢ)`. -/
theorem productState_mul (A B : V → Matrix Bool Bool ℂ) :
    productState A * productState B = productState (fun i ↦ A i * B i) := by
  ext y z
  simp only [Matrix.mul_apply, productState_apply]
  have h1 : ∀ w : V → Bool,
      (∏ i, A i (y i) (w i)) * (∏ i, B i (w i) (z i)) =
        ∏ i, A i (y i) (w i) * B i (w i) (z i) := fun w ↦ (Finset.prod_mul_distrib).symm
  simp_rw [h1]
  exact (Fintype.prod_sum (fun i b ↦ A i (y i) b * B i b (z i))).symm

/-- Trace of a tensor product is the product of traces. -/
theorem trace_productState (A : V → Matrix Bool Bool ℂ) :
    (productState A).trace = ∏ i, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, productState_apply]
  exact (Fintype.prod_sum (fun i b ↦ A i b b)).symm

omit [DecidableEq V] in
/-- A tensor product of positive semidefinite single-qubit matrices is positive semidefinite. -/
theorem posSemidef_productState {σ : V → Matrix Bool Bool ℂ}
    (hσ : ∀ i, (σ i).PosSemidef) : (productState σ).PosSemidef := by
  classical
  let S : V → Matrix Bool Bool ℂ := fun i ↦ CFC.sqrt (σ i)
  have hS_herm : ∀ i, (S i)ᴴ = S i := fun i ↦
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (σ i))).isHermitian.eq
  have hS_mul : ∀ i, S i * (S i)ᴴ = σ i := fun i ↦ by
    rw [hS_herm i]
    exact CFC.sqrt_mul_sqrt_self (σ i) (Matrix.nonneg_iff_posSemidef.mpr (hσ i))
  have heq : productState σ = productState S * (productState S)ᴴ := by
    rw [conjTranspose_productState, productState_mul]
    congr 1; funext i; exact (hS_mul i).symm
  rw [heq]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- A tensor product of single-qubit density matrices is a multi-qubit density matrix. -/
theorem isDensityMatrix_productState {σ : V → Matrix Bool Bool ℂ}
    (hσ : ∀ i, IsDensityMatrix (σ i)) : IsDensityMatrix (productState σ) :=
  ⟨posSemidef_productState (fun i ↦ (hσ i).posSemidef),
    by rw [trace_productState]; exact Finset.prod_eq_one fun i _ ↦ (hσ i).trace_eq_one⟩

omit [DecidableEq V] in
/-- Predicate characterizing an `n`-qubit product state `ρ = ⨂ᵢ ρᵢ`. -/
def IsProductState (ρ : Matrix (V → Bool) (V → Bool) ℂ) : Prop :=
  ∃ σ : V → Matrix Bool Bool ℂ, (∀ i, IsDensityMatrix (σ i)) ∧ ρ = productState σ

omit [DecidableEq V] in
/-- A tensor product of single-qubit density matrices satisfies `IsProductState`. -/
theorem isProductState_productState {σ : V → Matrix Bool Bool ℂ}
    (hσ : ∀ i, IsDensityMatrix (σ i)) : IsProductState (productState σ) :=
  ⟨σ, hσ, rfl⟩

omit [DecidableEq V] in
/-- Unpacking a product state into its single-qubit density-matrix factors. -/
theorem IsProductState.exists_factors {ρ : Matrix (V → Bool) (V → Bool) ℂ}
    (hρ : IsProductState ρ) :
    ∃ σ : V → Matrix Bool Bool ℂ, (∀ i, IsDensityMatrix (σ i)) ∧ ρ = productState σ := hρ

/-- Every product state is a density matrix. -/
theorem IsProductState.isDensityMatrix {ρ : Matrix (V → Bool) (V → Bool) ℂ}
    (hρ : IsProductState ρ) : IsDensityMatrix ρ := by
  rcases hρ with ⟨σ, hσ, rfl⟩
  exact isDensityMatrix_productState hσ

end ProductStateFintype

section MultiQubit

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem bitIndicator_dotProduct_right (i : V) (y : V → Bool) :
    bitIndicator i ⬝ᵥ y = y i := by
  rw [dotProduct, Finset.sum_eq_single i]
  · simp only [bitIndicator_apply, decide_true]
    cases y i <;> rfl
  · intro k _ hki
    simp only [bitIndicator_apply, decide_eq_false_iff_not.mpr hki]
    cases y k <;> rfl
  · simp

/-- The Pauli `Xᵢ` operator acting on qubit `i` and as identity on all other qubits. -/
def pauliXAt (i : V) : Matrix (V → Bool) (V → Bool) ℂ :=
  pauliXPow (bitIndicator i)

/-- The Pauli `Zᵢ` operator acting on qubit `i` and as identity on all other qubits. -/
noncomputable def pauliZAt (i : V) : Matrix (V → Bool) (V → Bool) ℂ :=
  pauliZPow (bitIndicator i)

/-- `Xᵢ` is Hermitian. -/
theorem pauliXAt_isHermitian (i : V) : (pauliXAt i).IsHermitian :=
  pauliXPow_isHermitian _

/-- `Zᵢ` is Hermitian. -/
theorem pauliZAt_isHermitian (i : V) : (pauliZAt i).IsHermitian :=
  pauliZPow_isHermitian _

/-- `Xᵢ² = I`. -/
theorem pauliXAt_mul_self (i : V) : pauliXAt i * pauliXAt i = 1 :=
  pauliXPow_mul_self _

/-- `Zᵢ² = I`. -/
theorem pauliZAt_mul_self (i : V) : pauliZAt i * pauliZAt i = 1 :=
  pauliZPow_mul_self _

/-- `Xᵢ` and `Xⱼ` commute. -/
theorem pauliXAt_comm (i j : V) : pauliXAt i * pauliXAt j = pauliXAt j * pauliXAt i := by
  simp only [pauliXAt, pauliXPow_mul, add_comm]

/-- `Zᵢ` and `Zⱼ` commute. -/
theorem pauliZAt_comm (i j : V) : pauliZAt i * pauliZAt j = pauliZAt j * pauliZAt i := by
  simp only [pauliZAt, pauliZPow_mul, add_comm]

private theorem bitIndicator_dotProduct (i j : V) :
    bitIndicator i ⬝ᵥ bitIndicator j = decide (i = j) := by
  rw [bitIndicator_dotProduct_right, bitIndicator_apply]

/-- `Zᵢ Xᵢ = -Xᵢ Zᵢ` on the same qubit. -/
theorem pauliZAt_mul_pauliXAt_self (i : V) :
    pauliZAt i * pauliXAt i = -(pauliXAt i * pauliZAt i) := by
  rw [pauliZAt, pauliXAt, pauliZPow_mul_pauliXPow, bitIndicator_dotProduct]
  simp [signVal]

/-- `Xᵢ Zᵢ = -Zᵢ Xᵢ` on the same qubit. -/
theorem pauliXAt_mul_pauliZAt_self (i : V) :
    pauliXAt i * pauliZAt i = -(pauliZAt i * pauliXAt i) := by
  rw [pauliZAt_mul_pauliXAt_self, neg_neg]

/-- `Zⱼ Xᵢ = Xᵢ Zⱼ` on distinct qubits `i ≠ j`. -/
theorem pauliZAt_mul_pauliXAt_of_ne {i j : V} (hij : i ≠ j) :
    pauliZAt j * pauliXAt i = pauliXAt i * pauliZAt j := by
  rw [pauliZAt, pauliXAt, pauliZPow_mul_pauliXPow, bitIndicator_dotProduct]
  simp [hij, signVal]

/-- `Zᵢ Zⱼ` is Hermitian. -/
theorem pauliZAt_mul_isHermitian (i j : V) : (pauliZAt i * pauliZAt j).IsHermitian := by
  rw [pauliZAt, pauliZAt, pauliZPow_mul]
  exact pauliZPow_isHermitian _

/-- `(Zᵢ Zⱼ)² = I`. -/
theorem pauliZAt_mul_sq (i j : V) : (pauliZAt i * pauliZAt j) * (pauliZAt i * pauliZAt j) = 1 := by
  rw [pauliZAt, pauliZAt, pauliZPow_mul, pauliZPow_mul_self]

/-- `Xᵢ` anticommutes with `Zᵢ Zⱼ` whenever `i ≠ j`. -/
theorem pauliXAt_anticomm_pauliZZ {i j : V} (hij : i ≠ j) :
    pauliXAt i * (pauliZAt i * pauliZAt j) = -((pauliZAt i * pauliZAt j) * pauliXAt i) := by
  calc pauliXAt i * (pauliZAt i * pauliZAt j)
      = (pauliXAt i * pauliZAt i) * pauliZAt j := by rw [Matrix.mul_assoc]
    _ = (-(pauliZAt i * pauliXAt i)) * pauliZAt j := by rw [pauliXAt_mul_pauliZAt_self]
    _ = -(pauliZAt i * (pauliXAt i * pauliZAt j)) := by rw [Matrix.neg_mul, Matrix.mul_assoc]
    _ = -(pauliZAt i * (pauliZAt j * pauliXAt i)) := by rw [pauliZAt_mul_pauliXAt_of_ne hij]
    _ = -((pauliZAt i * pauliZAt j) * pauliXAt i) := by rw [Matrix.mul_assoc]

/-- Two-qubit `Zᵢ Zⱼ` operator indexed by an unordered pair `e : Sym2 V`. -/
noncomputable def pauliZZ (e : Sym2 V) : Matrix (V → Bool) (V → Bool) ℂ :=
  Sym2.lift ⟨fun i j ↦ pauliZAt i * pauliZAt j, fun i j ↦ pauliZAt_comm i j⟩ e

@[simp] theorem pauliZZ_mk (i j : V) : pauliZZ s(i, j) = pauliZAt i * pauliZAt j := by rfl

/-- `pauliZZ e` is Hermitian. -/
theorem pauliZZ_isHermitian (e : Sym2 V) : (pauliZZ e).IsHermitian :=
  Sym2.ind (fun i j ↦ pauliZAt_mul_isHermitian i j) e

/-- `(pauliZZ e)² = I`. -/
theorem pauliZZ_mul_self (e : Sym2 V) : pauliZZ e * pauliZZ e = 1 :=
  Sym2.ind (fun i j ↦ pauliZAt_mul_sq i j) e

private theorem pauliZZ_apply_eq (i j : V) (y : V → Bool) :
    pauliZZ s(i, j) y y = (signVal (y i) * signVal (y j) : ℂ) := by
  rw [pauliZZ_mk, pauliZAt, pauliZAt, pauliZPow_mul, pauliZPow_apply, ite_eq_left rfl]
  have hdot : (bitIndicator i + bitIndicator j) ⬝ᵥ y = (y i ^^ y j) := by
    rw [add_dotProduct, bitIndicator_dotProduct_right, bitIndicator_dotProduct_right]
    rfl
  rw [hdot]
  exact_mod_cast signVal_xor (y i) (y j)

private theorem pauliZZ_apply_ne (i j : V) {y z : V → Bool} (hyz : y ≠ z) :
    pauliZZ s(i, j) y z = 0 := by
  rw [pauliZZ_mk, pauliZAt, pauliZAt, pauliZPow_mul, pauliZPow_apply, ite_eq_right hyz]

/-- `Xᵢ` as a product operator with `pauliX` at `i` and `1` elsewhere. -/
theorem pauliXAt_eq_productState (i : V) :
    pauliXAt i = productState (fun k ↦ if k = i then pauliX else 1) := by
  ext y z
  rw [pauliXAt, pauliXPow_apply, productState_apply]
  by_cases h : z = y + bitIndicator i
  · subst h
    rw [ite_eq_left rfl]
    symm
    refine Finset.prod_eq_one fun k _ ↦ ?_
    by_cases hk : k = i
    · subst hk
      have hbit : (y + bitIndicator k) k = !(y k) := by
        simp only [Pi.add_apply, bitIndicator_apply]
        cases y k <;> rfl
      simp [pauliX_apply, hbit]
    · have hbit : (y + bitIndicator i) k = y k := by
        rw [Pi.add_apply, bitIndicator_apply, decide_eq_false_iff_not.mpr hk]
        cases y k <;> rfl
      rw [ite_eq_right hk, hbit, Matrix.one_apply_eq]
  · rw [ite_eq_right h]
    symm
    have hex : ∃ k, z k ≠ (y + bitIndicator i) k := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨k, hk⟩
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    by_cases hki : k = i
    · subst hki
      have hbit : (y + bitIndicator k) k = !(y k) := by
        simp only [Pi.add_apply, bitIndicator_apply]
        cases y k <;> rfl
      rw [hbit] at hk
      have hne : y k ≠ !(z k) := by cases hy : y k <;> cases hz : z k <;> simp_all
      simp [pauliX_apply, hne]
    · have hbit : (y + bitIndicator i) k = y k := by
        rw [Pi.add_apply, bitIndicator_apply, decide_eq_false_iff_not.mpr hki]
        cases y k <;> rfl
      rw [hbit] at hk
      simp [hki, Ne.symm hk]

/-- `Zᵢ` as a product operator with `pauliZ` at `i` and `1` elsewhere. -/
theorem pauliZAt_eq_productState (i : V) :
    pauliZAt i = productState (fun k ↦ if k = i then pauliZ else 1) := by
  ext y z
  rw [pauliZAt, pauliZPow_apply, productState_apply]
  by_cases h : y = z
  · subst h
    rw [ite_eq_left rfl, bitIndicator_dotProduct_right, Finset.prod_eq_single i]
    · simp only [↓reduceIte, pauliZ_apply, signVal]
      cases y i <;> simp
    · intro k _ hki; simp [hki]
    · simp
  · rw [ite_eq_right h]
    symm
    have hex : ∃ k, y k ≠ z k := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨k, hk⟩
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    by_cases hki : k = i
    · subst hki; simp [pauliZ_apply, hk]
    · simp [hki, hk]

/-- Expectation of `Xᵢ` in a product state equals the local expectation `⟨X⟩_{σᵢ}`. -/
theorem expectVal_productState_pauliXAt {σ : V → Matrix Bool Bool ℂ}
    (hσ : ∀ k, IsDensityMatrix (σ k)) (i : V) :
    expectVal (productState σ) (pauliXAt i) = expectVal (σ i) pauliX := by
  rw [expectVal, pauliXAt_eq_productState, productState_mul, trace_productState,
    Finset.prod_eq_single i]
  · simp [expectVal]
  · intro k _ hki
    simp [hki, (hσ k).trace_eq_one]
  · simp

/-- Expectation of `Zᵢ` in a product state equals the local expectation `⟨Z⟩_{σᵢ}`. -/
theorem expectVal_productState_pauliZAt {σ : V → Matrix Bool Bool ℂ}
    (hσ : ∀ k, IsDensityMatrix (σ k)) (i : V) :
    expectVal (productState σ) (pauliZAt i) = expectVal (σ i) pauliZ := by
  rw [expectVal, pauliZAt_eq_productState, productState_mul, trace_productState,
    Finset.prod_eq_single i]
  · simp [expectVal]
  · intro k _ hki
    simp [hki, (hσ k).trace_eq_one]
  · simp

/-- Expectation of `Zᵢ Zⱼ` (`i ≠ j`) in a product state factorizes as `⟨Z⟩_{σᵢ} ⟨Z⟩_{σⱼ}`. -/
theorem expectVal_productState_pauliZAt_mul {σ : V → Matrix Bool Bool ℂ}
    (hσ : ∀ k, IsDensityMatrix (σ k)) {i j : V} (hij : i ≠ j) :
    expectVal (productState σ) (pauliZAt i * pauliZAt j) =
      expectVal (σ i) pauliZ * expectVal (σ j) pauliZ := by
  have hprod : pauliZAt i * pauliZAt j =
      productState (fun k ↦ if k = i then pauliZ else if k = j then pauliZ else 1) := by
    rw [pauliZAt_eq_productState i, pauliZAt_eq_productState j, productState_mul]
    congr 1; funext k
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [Ne.symm hij]
      · simp [hki, hkj]
  have htr : (productState σ * (pauliZAt i * pauliZAt j)).trace =
      (σ i * pauliZ).trace * (σ j * pauliZ).trace := by
    rw [hprod, productState_mul, trace_productState]
    have hsub : ({i, j} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_subset hsub]
    · rw [Finset.prod_pair hij]
      simp [Ne.symm hij]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2, (hσ k).trace_eq_one]
  rw [expectVal, htr,
    trace_mul_eq_ofReal_expectVal (hσ i).posSemidef.isHermitian pauliZ_isHermitian,
    trace_mul_eq_ofReal_expectVal (hσ j).posSemidef.isHermitian pauliZ_isHermitian]
  simp [← Complex.ofReal_mul]

/-! ### Extreme eigenvalues and variational characterization -/

/-- Maximum eigenvalue `λ_max(A)` of a Hermitian matrix on a nonempty finite index type. -/
noncomputable def maxEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : ℝ :=
  hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩

/-- Minimum eigenvalue `λ_min(A)` of a Hermitian matrix on a nonempty finite index type. -/
noncomputable def minEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : ℝ :=
  hA.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- Every eigenvalue of `A` is at most `maxEigenvalue hA`. -/
theorem eigenvalues_le_maxEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i : ι) :
    hA.eigenvalues i ≤ maxEigenvalue hA := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hi : hA.eigenvalues i = hA.eigenvalues₀ (e.symm i) := by
    have := hA.eigenvalues_apply_equivOfCardEq (e.symm i)
    simpa [e] using this
  rw [hi, maxEigenvalue]
  exact hA.eigenvalues₀_antitone (Fin.zero_le _)

/-- Every eigenvalue of `A` is at least `minEigenvalue hA`. -/
theorem minEigenvalue_le_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i : ι) :
    minEigenvalue hA ≤ hA.eigenvalues i := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hi : hA.eigenvalues i = hA.eigenvalues₀ (e.symm i) := by
    have := hA.eigenvalues_apply_equivOfCardEq (e.symm i)
    simpa [e] using this
  rw [hi, minEigenvalue]
  exact hA.eigenvalues₀_antitone (Nat.le_sub_one_of_lt (e.symm i).isLt)

/-- `λ_max(A) • I - A` is positive semidefinite. -/
theorem posSemidef_maxEigenvalue_smul_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ((maxEigenvalue hA : ℂ) • (1 : Matrix ι ι ℂ) - A).PosSemidef := by
  set lam := maxEigenvalue hA
  let U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.prop
  have hspec : A = U * diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, star_eq_conjTranspose] using
      hA.spectral_theorem
  have hdiag : (lam : ℂ) • (1 : Matrix ι ι ℂ) - A =
      U * diagonal (fun i ↦ ((lam - hA.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hspec]
    have hdiag_const : diagonal (fun _ : ι ↦ (lam : ℂ)) = (lam : ℂ) • (1 : Matrix ι ι ℂ) := by
      ext i j; by_cases h : i = j <;> simp [h]
    have h1 : (lam : ℂ) • (1 : Matrix ι ι ℂ) =
        U * diagonal (fun _ : ι ↦ (lam : ℂ)) * Uᴴ := by
      rw [hdiag_const, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases h : i = j <;> simp [h]
  rw [hdiag]
  refine (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_).mul_mul_conjTranspose_same U
  rw [ofReal_nonneg_iff]
  linarith [eigenvalues_le_maxEigenvalue hA i]

/-- `A - λ_min(A) • I` is positive semidefinite. -/
theorem posSemidef_sub_minEigenvalue_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (A - (minEigenvalue hA : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
  set lam := minEigenvalue hA
  let U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.prop
  have hspec : A = U * diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, star_eq_conjTranspose] using
      hA.spectral_theorem
  have hdiag : A - (lam : ℂ) • (1 : Matrix ι ι ℂ) =
      U * diagonal (fun i ↦ ((hA.eigenvalues i - lam : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hspec]
    have hdiag_const : diagonal (fun _ : ι ↦ (lam : ℂ)) = (lam : ℂ) • (1 : Matrix ι ι ℂ) := by
      ext i j; by_cases h : i = j <;> simp [h]
    have h1 : (lam : ℂ) • (1 : Matrix ι ι ℂ) =
        U * diagonal (fun _ : ι ↦ (lam : ℂ)) * Uᴴ := by
      rw [hdiag_const, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases h : i = j <;> simp [h]
  rw [hdiag]
  refine (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_).mul_mul_conjTranspose_same U
  rw [ofReal_nonneg_iff]
  linarith [minEigenvalue_le_eigenvalues hA i]

/-- For every density matrix `ρ`, `⟨A⟩_ρ ≤ λ_max(A)`. -/
theorem expectVal_le_maxEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    expectVal ρ A ≤ maxEigenvalue hA := by
  have hnn := expectVal_nonneg hρ.posSemidef (posSemidef_maxEigenvalue_smul_one_sub hA)
  rw [expectVal_sub, expectVal_real_smul, expectVal_one hρ, mul_one] at hnn
  linarith

/-- For every density matrix `ρ`, `λ_min(A) ≤ ⟨A⟩_ρ`. -/
theorem minEigenvalue_le_expectVal {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    minEigenvalue hA ≤ expectVal ρ A := by
  have hnn := expectVal_nonneg hρ.posSemidef (posSemidef_sub_minEigenvalue_smul_one hA)
  rw [expectVal_sub, expectVal_real_smul, expectVal_one hρ, mul_one] at hnn
  linarith

/-- Expectation value of `A` in a pure state `|ψ⟩⟨ψ|` equals `Re ⟨ψ|A|ψ⟩`. -/
theorem expectVal_pureState {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    expectVal (pureState ψ) A = (star ψ.ofLp ⬝ᵥ (A *ᵥ ψ.ofLp)).re := by
  rw [expectVal]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply, dotProduct,
    mulVec, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- `λ_max(A)` is attained by an explicit pure state `|ψ⟩⟨ψ|`. -/
theorem exists_pureState_expectVal_eq_maxEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ∃ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 ∧ expectVal (pureState ψ) A = maxEigenvalue hA := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let j := e ⟨0, Fintype.card_pos⟩
  refine ⟨hA.eigenvectorBasis j, hA.eigenvectorBasis.orthonormal.1 j, ?_⟩
  rw [expectVal_pureState]
  have heig := hA.eigenvalues_eq j
  have heq : hA.eigenvalues j = maxEigenvalue hA := hA.eigenvalues_apply_equivOfCardEq _
  simpa [RCLike.re_to_complex, heq] using heig.symm

/-- `λ_min(A)` is attained by an explicit pure state `|ψ⟩⟨ψ|`. -/
theorem exists_pureState_expectVal_eq_minEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ∃ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 ∧ expectVal (pureState ψ) A = minEigenvalue hA := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let j := e ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  refine ⟨hA.eigenvectorBasis j, hA.eigenvectorBasis.orthonormal.1 j, ?_⟩
  rw [expectVal_pureState]
  have heig := hA.eigenvalues_eq j
  have heq : hA.eigenvalues j = minEigenvalue hA := hA.eigenvalues_apply_equivOfCardEq _
  simpa [RCLike.re_to_complex, heq] using heig.symm

/-- Subadditivity of maximum eigenvalue: `λ_max(A + B) ≤ λ_max(A) + λ_max(B)`. -/
theorem maxEigenvalue_add_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    maxEigenvalue (hA.add hB) ≤ maxEigenvalue hA + maxEigenvalue hB :=
  hA.eigenvalues₀_add_le hB (i := ⟨0, Fintype.card_pos⟩) (j := ⟨0, Fintype.card_pos⟩)
    (k := ⟨0, Fintype.card_pos⟩) (by simp)

/-- Variational equality: if `⟨A⟩_ρ ≤ M` for all density matrices `ρ` and `⟨A⟩_σ = M` for some
density matrix `σ`, then `λ_max(A) = M`. -/
theorem maxEigenvalue_eq_of_isMax {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {M : ℝ}
    (hle : ∀ ρ, IsDensityMatrix ρ → expectVal ρ A ≤ M)
    (hatt : ∃ ρ, IsDensityMatrix ρ ∧ expectVal ρ A = M) :
    maxEigenvalue hA = M := by
  apply le_antisymm
  · obtain ⟨ψ, hψ, hval⟩ := exists_pureState_expectVal_eq_maxEigenvalue hA
    rw [← hval]
    exact hle _ (isDensityMatrix_pureState hψ)
  · obtain ⟨ρ, hρ, rfl⟩ := hatt
    exact expectVal_le_maxEigenvalue hA hρ

/-- Maximum eigenvalue of a real diagonal matrix equals the maximum diagonal entry. -/
theorem maxEigenvalue_diagonal_real {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (d : ι → ℝ) :
    maxEigenvalue (isHermitian_diagonal_of_self_adjoint (fun i ↦ (d i : ℂ))
      (funext fun i ↦ by simp)) =
      Finset.univ.sup' Finset.univ_nonempty d := by
  set hD := isHermitian_diagonal_of_self_adjoint (fun i ↦ (d i : ℂ)) (funext fun i ↦ by simp)
  set M := Finset.univ.sup' Finset.univ_nonempty d
  apply maxEigenvalue_eq_of_isMax hD
  · intro ρ hρ
    have hdiag : (M : ℂ) • (1 : Matrix ι ι ℂ) - diagonal (fun i ↦ (d i : ℂ)) =
        diagonal (fun i ↦ ((M - d i : ℝ) : ℂ)) := by
      ext i j; by_cases h : i = j <;> simp [h]
    have hpsd : ((M : ℂ) • (1 : Matrix ι ι ℂ) - diagonal (fun i ↦ (d i : ℂ))).PosSemidef := by
      rw [hdiag, Matrix.posSemidef_diagonal_iff]
      intro i
      rw [ofReal_nonneg_iff]
      exact sub_nonneg.mpr (Finset.le_sup' d (Finset.mem_univ i))
    have hnn := expectVal_nonneg hρ.posSemidef hpsd
    rw [expectVal_sub, expectVal_real_smul, expectVal_one hρ, mul_one] at hnn
    linarith
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
    let ψ : EuclideanSpace ℂ ι := WithLp.toLp 2 (Pi.single i₀ (1 : ℂ))
    have hψ : ‖ψ‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ i : ι, ‖(Pi.single i₀ (1 : ℂ) : ι → ℂ) i‖ ^ 2 = 1 := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · simp
      change Real.sqrt (∑ i : ι, ‖(Pi.single i₀ (1 : ℂ) : ι → ℂ) i‖ ^ 2) = 1
      rw [hsum, Real.sqrt_one]
    refine ⟨pureState ψ, isDensityMatrix_pureState hψ, ?_⟩
    rw [expectVal_pureState]
    have hmul : diagonal (fun i ↦ (d i : ℂ)) *ᵥ ψ.ofLp = (d i₀ : ℂ) • ψ.ofLp := by
      ext k
      have hk1 : (diagonal (fun i ↦ (d i : ℂ)) *ᵥ ψ.ofLp) k = (d k : ℂ) * ψ.ofLp k :=
        mulVec_diagonal _ _ k
      rw [hk1, Pi.smul_apply, smul_eq_mul]
      change (d k : ℂ) * (Pi.single i₀ (1 : ℂ) : ι → ℂ) k =
        (d i₀ : ℂ) * (Pi.single i₀ (1 : ℂ) : ι → ℂ) k
      by_cases hk : k = i₀
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
    rw [hmul, dotProduct_smul, smul_eq_mul]
    have hnorm : star ψ.ofLp ⬝ᵥ ψ.ofLp = 1 := by
      change ∑ k : ι, star ((Pi.single i₀ (1 : ℂ) : ι → ℂ) k) *
        (Pi.single i₀ (1 : ℂ) : ι → ℂ) k = 1
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · simp
    rw [hnorm, mul_one, Complex.ofReal_re, ← hi₀]

end MultiQubit

/-! ### TFIM instances, local projectors, and Hamiltonians -/

/-- A weighted signed Transverse Field Ising Model (TFIM) instance on a finite simple graph
`G = (V, E)` with edge weights `w_e ≥ 0`, couplings `J_e ∈ {-1, +1}`, and field strengths
`h_i ≥ 0`. -/
@[ext] structure TFIMInstance (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Edge set `E` of the simple undirected graph `G = (V, E)`. -/
  edges : Finset (Sym2 V)
  /-- No self-loops: every edge connects two distinct vertices. -/
  loopless : ∀ e ∈ edges, ¬ e.IsDiag
  /-- Nonnegative edge weights `w_{ij} ≥ 0`. -/
  w : Sym2 V → ℝ
  /-- Proof that edge weights are nonnegative on `E`. -/
  w_nonneg : ∀ e ∈ edges, 0 ≤ w e
  /-- Signed Ising couplings `J_{ij} ∈ {-1, +1}`. -/
  J : Sym2 V → ℝ
  /-- Proof that couplings take values in `{-1, +1}` on `E`. -/
  J_sign : ∀ e ∈ edges, J e = 1 ∨ J e = -1
  /-- Nonnegative transverse-field weights `h_i ≥ 0`. -/
  h : V → ℝ
  /-- Proof that field weights are nonnegative. -/
  h_nonneg : ∀ i, 0 ≤ h i

section TFIMSection

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Underlying Mathlib `SimpleGraph V` of a `TFIMInstance`. -/
def TFIMInstance.toSimpleGraph (inst : TFIMInstance V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (inst.edges : Set (Sym2 V))

/-- Two vertices are adjacent in `inst.toSimpleGraph` iff `s(i, j) ∈ inst.edges`. -/
theorem TFIMInstance.toSimpleGraph_adj (inst : TFIMInstance V) (i j : V) :
    inst.toSimpleGraph.Adj i j ↔ s(i, j) ∈ inst.edges := by
  simp only [TFIMInstance.toSimpleGraph, SimpleGraph.fromEdgeSet_adj, SetLike.mem_coe]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hij ↦ inst.loopless _ h (by simp [hij])⟩⟩

/-- Square of any edge coupling `J e` is `1`. -/
theorem TFIMInstance.J_sq (inst : TFIMInstance V) {e : Sym2 V} (he : e ∈ inst.edges) :
    inst.J e ^ 2 = 1 := by
  rcases inst.J_sign e he with h | h <;> simp [h]

/-- Absolute value of any edge coupling `J e` is `1`. -/
theorem TFIMInstance.abs_J (inst : TFIMInstance V) {e : Sym2 V} (he : e ∈ inst.edges) :
    |inst.J e| = 1 := by
  rcases inst.J_sign e he with h | h <;> simp [h]

/-- Ising edge projector `Π_{ij}^Z = (1/2)(I - J_{ij} Z_i Z_j)`. -/
noncomputable def projZ (Jij : ℝ) (e : Sym2 V) : Matrix (V → Bool) (V → Bool) ℂ :=
  (1 / 2 : ℂ) • (1 - (Jij : ℂ) • pauliZZ e)

/-- Field projector `Π_i^X = (1/2)(I + X_i)`. -/
noncomputable def projX (i : V) : Matrix (V → Bool) (V → Bool) ℂ :=
  (1 / 2 : ℂ) • (1 + pauliXAt i)

/-- `projZ Jij e` is Hermitian. -/
theorem projZ_isHermitian (Jij : ℝ) (e : Sym2 V) : (projZ Jij e).IsHermitian := by
  unfold projZ
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, Matrix.conjTranspose_smul, (pauliZZ_isHermitian e).eq]
  simp [Complex.conj_ofReal]

/-- `projX i` is Hermitian. -/
theorem projX_isHermitian (i : V) : (projX i).IsHermitian := by
  unfold projX
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, (pauliXAt_isHermitian i).eq]
  simp

/-- `projX i` is an idempotent projector: `(Π_i^X)² = Π_i^X`. -/
theorem projX_mul_self (i : V) : projX i * projX i = projX i := by
  unfold projX
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add, mul_add,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, pauliXAt_mul_self]
  ext y z
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- `projX i` is positive semidefinite. -/
theorem projX_posSemidef (i : V) : (projX i).PosSemidef := by
  have h : projX i = projX i * (projX i)ᴴ := by
    rw [(projX_isHermitian i).eq, projX_mul_self]
  rw [h]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- `projZ Jij e` is an idempotent projector whenever `Jij ∈ {-1, +1}`. -/
theorem projZ_mul_self_of_sq_eq_one {Jij : ℝ} (hJ : Jij ^ 2 = 1) (e : Sym2 V) :
    projZ Jij e * projZ Jij e = projZ Jij e := by
  unfold projZ
  have hJc : (Jij : ℂ) * (Jij : ℂ) = 1 := by exact_mod_cast (by linarith [sq Jij] : Jij * Jij = 1)
  have hsq : ((Jij : ℂ) • pauliZZ e) * ((Jij : ℂ) • pauliZZ e) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hJc, one_smul, pauliZZ_mul_self]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sub_mul, mul_sub, mul_sub,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hsq]
  ext y z
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- `projZ Jij e` is positive semidefinite whenever `|Jij| ≤ 1`. -/
theorem projZ_posSemidef_of_abs_le_one {Jij : ℝ} (hJ : |Jij| ≤ 1) (e : Sym2 V) :
    (projZ Jij e).PosSemidef := by
  have h1 : 0 ≤ (1 + Jij) / 2 := by linarith [(abs_le.mp hJ).1]
  have h2 : 0 ≤ (1 - Jij) / 2 := by linarith [(abs_le.mp hJ).2]
  have hdecomp : projZ Jij e =
      (((1 - Jij) / 2 : ℝ) : ℂ) • projZ (-1) e + (((1 + Jij) / 2 : ℝ) : ℂ) • projZ 1 e := by
    unfold projZ
    ext y z
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    push_cast
    ring
  rw [hdecomp]
  have hp1 : (projZ (-1) e).PosSemidef := by
    have h : projZ (-1) e = projZ (-1) e * (projZ (-1) e)ᴴ := by
      rw [(projZ_isHermitian (-1) e).eq, projZ_mul_self_of_sq_eq_one (by norm_num)]
    rw [h]; exact Matrix.posSemidef_self_mul_conjTranspose _
  have hp2 : (projZ 1 e).PosSemidef := by
    have h : projZ 1 e = projZ 1 e * (projZ 1 e)ᴴ := by
      rw [(projZ_isHermitian 1 e).eq, projZ_mul_self_of_sq_eq_one (by norm_num)]
    rw [h]; exact Matrix.posSemidef_self_mul_conjTranspose _
  refine Matrix.PosSemidef.add ?_ ?_
  · exact hp1.smul ((ofReal_nonneg_iff _).mpr h2)
  · exact hp2.smul ((ofReal_nonneg_iff _).mpr h1)

/-- `I - projZ Jij e` is positive semidefinite whenever `|Jij| ≤ 1`. -/
theorem one_sub_projZ_posSemidef {Jij : ℝ} (hJ : |Jij| ≤ 1) (e : Sym2 V) :
    (1 - projZ Jij e).PosSemidef := by
  have heq : (1 : Matrix (V → Bool) (V → Bool) ℂ) - projZ Jij e = projZ (-Jij) e := by
    unfold projZ
    ext y z
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [heq]
  exact projZ_posSemidef_of_abs_le_one (by simpa using hJ) e

/-- `I - projX i` is positive semidefinite. -/
theorem one_sub_projX_posSemidef (i : V) :
    (1 - projX i).PosSemidef := by
  let Q := (1 / 2 : ℂ) • (1 - pauliXAt i)
  have hQ : (1 : Matrix (V → Bool) (V → Bool) ℂ) - projX i = Q := by
    unfold projX Q
    ext y z
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have hQH : Q.IsHermitian := by
    rw [← hQ]; exact Matrix.isHermitian_one.sub (projX_isHermitian i)
  have hQsq : Q * Q = Q := by
    unfold Q
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sub_mul, mul_sub, mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, pauliXAt_mul_self]
    ext y z
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  rw [hQ, show Q = Q * Qᴴ by rw [hQH.eq, hQsq]]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- The original TFIM Hamiltonian `H_TFIM = ∑_{e ∈ E} w_e J_e Z_i Z_j - ∑_{i ∈ V} h_i X_i`
(Eq. 1 of `arXiv:2601.13106`). -/
noncomputable def hamiltonianTFIM (inst : TFIMInstance V) : Matrix (V → Bool) (V → Bool) ℂ :=
  (∑ e ∈ inst.edges, ((inst.w e * inst.J e : ℝ) : ℂ) • pauliZZ e) -
    ∑ i, (inst.h i : ℂ) • pauliXAt i

/-- The Ising part `H_Z = ∑_{e ∈ E} w_e Π_e^Z`. -/
noncomputable def hamiltonianZ (inst : TFIMInstance V) : Matrix (V → Bool) (V → Bool) ℂ :=
  ∑ e ∈ inst.edges, (inst.w e : ℂ) • projZ (inst.J e) e

/-- The field part `H_X = ∑_{i ∈ V} h_i Π_i^X`. -/
noncomputable def hamiltonianX (inst : TFIMInstance V) : Matrix (V → Bool) (V → Bool) ℂ :=
  ∑ i, (inst.h i : ℂ) • projX i

/-- The transformed Max-CSP TFIM Hamiltonian `H_TFIM' = H_Z + H_X` (Eq. 2 of `arXiv:2601.13106`). -/
noncomputable def hamiltonianTFIM' (inst : TFIMInstance V) : Matrix (V → Bool) (V → Bool) ℂ :=
  hamiltonianZ inst + hamiltonianX inst

/-- Total field weight `H = ∑_{i ∈ V} h_i`. -/
def fieldWeightSum (inst : TFIMInstance V) : ℝ :=
  ∑ i, inst.h i

/-- Total edge weight `W = ∑_{e ∈ E} w_e`. -/
def edgeWeightSum (inst : TFIMInstance V) : ℝ :=
  ∑ e ∈ inst.edges, inst.w e

/-- `H_Z` is positive semidefinite. -/
theorem hamiltonianZ_posSemidef (inst : TFIMInstance V) : (hamiltonianZ inst).PosSemidef := by
  refine Matrix.posSemidef_sum _ fun e he ↦ ?_
  have hw : (0 : ℂ) ≤ (inst.w e : ℂ) := (ofReal_nonneg_iff _).mpr (inst.w_nonneg e he)
  exact (projZ_posSemidef_of_abs_le_one (by rw [inst.abs_J he]) e).smul hw

/-- `H_X` is positive semidefinite. -/
theorem hamiltonianX_posSemidef (inst : TFIMInstance V) : (hamiltonianX inst).PosSemidef := by
  refine Matrix.posSemidef_sum _ fun i _ ↦ ?_
  have hh : (0 : ℂ) ≤ (inst.h i : ℂ) := (ofReal_nonneg_iff _).mpr (inst.h_nonneg i)
  exact (projX_posSemidef i).smul hh

/-- `H_TFIM'` is positive semidefinite. -/
theorem hamiltonianTFIM'_posSemidef (inst : TFIMInstance V) : (hamiltonianTFIM' inst).PosSemidef :=
  (hamiltonianZ_posSemidef inst).add (hamiltonianX_posSemidef inst)

/-- `H_Z` is Hermitian. -/
theorem hamiltonianZ_isHermitian (inst : TFIMInstance V) : (hamiltonianZ inst).IsHermitian :=
  (hamiltonianZ_posSemidef inst).isHermitian

/-- `H_X` is Hermitian. -/
theorem hamiltonianX_isHermitian (inst : TFIMInstance V) : (hamiltonianX inst).IsHermitian :=
  (hamiltonianX_posSemidef inst).isHermitian

/-- `H_TFIM'` is Hermitian. -/
theorem hamiltonianTFIM'_isHermitian (inst : TFIMInstance V) :
    (hamiltonianTFIM' inst).IsHermitian :=
  (hamiltonianTFIM'_posSemidef inst).isHermitian

/-- `H_TFIM` is Hermitian. -/
theorem hamiltonianTFIM_isHermitian (inst : TFIMInstance V) :
    (hamiltonianTFIM inst).IsHermitian := by
  unfold hamiltonianTFIM
  refine Matrix.IsHermitian.sub ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Matrix.conjTranspose_smul, (pauliZZ_isHermitian e).eq]
    simp [Complex.conj_ofReal]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.conjTranspose_smul, (pauliXAt_isHermitian i).eq]
    simp [Complex.conj_ofReal]

/-- Affine shift equivalence (Section 2.1):
`H_TFIM' = (1/2) (∑_{e ∈ E} w_e + ∑_{i ∈ V} h_i) I - (1/2) H_TFIM`. -/
theorem hamiltonianTFIM'_eq_affine_shift (inst : TFIMInstance V) :
    hamiltonianTFIM' inst =
      (((1 / 2 : ℝ) * (edgeWeightSum inst + fieldWeightSum inst) : ℝ) : ℂ) •
        (1 : Matrix (V → Bool) (V → Bool) ℂ) -
        (1 / 2 : ℂ) • hamiltonianTFIM inst := by
  unfold hamiltonianTFIM' hamiltonianZ hamiltonianX hamiltonianTFIM projZ projX
    edgeWeightSum fieldWeightSum
  ext y z
  set idEntry : ℂ := (1 : Matrix (V → Bool) (V → Bool) ℂ) y z
  have h1 : (∑ e ∈ inst.edges, (inst.w e : ℂ) •
        ((1 / 2 : ℂ) • ((1 : Matrix (V → Bool) (V → Bool) ℂ) -
          (inst.J e : ℂ) • pauliZZ e))) y z =
      (1 / 2 : ℂ) * (∑ e ∈ inst.edges, (inst.w e : ℂ)) * idEntry -
        (1 / 2 : ℂ) * ∑ e ∈ inst.edges, (inst.w e : ℂ) * (inst.J e : ℂ) * pauliZZ e y z := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    change (inst.w e : ℂ) * ((1 / 2 : ℂ) * (idEntry - (inst.J e : ℂ) * pauliZZ e y z)) = _
    ring
  have h2 : (∑ i : V, (inst.h i : ℂ) •
        ((1 / 2 : ℂ) • ((1 : Matrix (V → Bool) (V → Bool) ℂ) + pauliXAt i))) y z =
      (1 / 2 : ℂ) * (∑ i : V, (inst.h i : ℂ)) * idEntry +
        (1 / 2 : ℂ) * ∑ i : V, (inst.h i : ℂ) * pauliXAt i y z := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (inst.h i : ℂ) * ((1 / 2 : ℂ) * (idEntry + pauliXAt i y z)) = _
    ring
  rw [Matrix.add_apply, h1, h2]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  change _ = (1 / 2 : ℂ) * ((∑ e ∈ inst.edges, (inst.w e : ℂ)) + ∑ i : V, (inst.h i : ℂ)) *
      idEntry - (1 / 2 : ℂ) * ((∑ e ∈ inst.edges, (inst.w e : ℂ) * (inst.J e : ℂ) *
        pauliZZ e y z) - ∑ i : V, (inst.h i : ℂ) * pauliXAt i y z)
  ring

/-- True quantum optimum `OPT = λ_max(H_TFIM')`. -/
noncomputable def tfimOpt (inst : TFIMInstance V) : ℝ :=
  maxEigenvalue (hamiltonianTFIM'_isHermitian inst)

/-- Ising optimum `OPT_Z = λ_max(H_Z)`. -/
noncomputable def tfimOptZ (inst : TFIMInstance V) : ℝ :=
  maxEigenvalue (hamiltonianZ_isHermitian inst)

/-- Product-state optimum `OPT_prod = sup { ⟨H_TFIM'⟩_ρ | ρ product state }`. -/
noncomputable def tfimOptProd (inst : TFIMInstance V) : ℝ :=
  sSup { v : ℝ | ∃ ρ, IsProductState ρ ∧ expectVal ρ (hamiltonianTFIM' inst) = v }

/-- Eigenvalue equivalence (Section 2.1):
`λ_max(H_TFIM') = (1/2) (∑ w_e + ∑ h_i) - (1/2) λ_min(H_TFIM)`. -/
theorem maxEigenvalue_hamiltonianTFIM'_eq (inst : TFIMInstance V) :
    tfimOpt inst =
      (1 / 2 : ℝ) * (edgeWeightSum inst + fieldWeightSum inst) -
        (1 / 2 : ℝ) * minEigenvalue (hamiltonianTFIM_isHermitian inst) := by
  have hrel : ∀ ρ, IsDensityMatrix ρ →
      expectVal ρ (hamiltonianTFIM' inst) =
        (1 / 2 : ℝ) * (edgeWeightSum inst + fieldWeightSum inst) -
          (1 / 2 : ℝ) * expectVal ρ (hamiltonianTFIM inst) := by
    intro ρ hρ
    rw [hamiltonianTFIM'_eq_affine_shift, expectVal_sub, expectVal_real_smul, expectVal_one hρ,
      mul_one]
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h12, expectVal_real_smul]
  apply maxEigenvalue_eq_of_isMax (hamiltonianTFIM'_isHermitian inst)
  · intro ρ hρ
    rw [hrel ρ hρ]
    linarith [minEigenvalue_le_expectVal (hamiltonianTFIM_isHermitian inst) hρ]
  · obtain ⟨ψ, hψ, hval⟩ :=
      exists_pureState_expectVal_eq_minEigenvalue (hamiltonianTFIM_isHermitian inst)
    refine ⟨pureState ψ, isDensityMatrix_pureState hψ, ?_⟩
    rw [hrel _ (isDensityMatrix_pureState hψ), hval]

/-- `OPT ≥ 0` since `H_TFIM'` is positive semidefinite. -/
theorem tfimOpt_nonneg (inst : TFIMInstance V) : 0 ≤ tfimOpt inst := by
  obtain ⟨ψ, hψ, hval⟩ :=
    exists_pureState_expectVal_eq_maxEigenvalue (hamiltonianTFIM'_isHermitian inst)
  rw [tfimOpt, ← hval]
  exact expectVal_nonneg (isDensityMatrix_pureState hψ).posSemidef
    (hamiltonianTFIM'_posSemidef inst)

/-- `OPT_Z ≥ 0` since `H_Z` is positive semidefinite. -/
theorem tfimOptZ_nonneg (inst : TFIMInstance V) : 0 ≤ tfimOptZ inst := by
  obtain ⟨ψ, hψ, hval⟩ :=
    exists_pureState_expectVal_eq_maxEigenvalue (hamiltonianZ_isHermitian inst)
  rw [tfimOptZ, ← hval]
  exact expectVal_nonneg (isDensityMatrix_pureState hψ).posSemidef (hamiltonianZ_posSemidef inst)

/-- `OPT_Z ≤ ∑_{e ∈ E} w_e` since every `Π_e^Z ⪯ I`. -/
theorem tfimOptZ_le_edgeWeightSum (inst : TFIMInstance V) :
    tfimOptZ inst ≤ edgeWeightSum inst := by
  obtain ⟨ψ, hψ, hval⟩ :=
    exists_pureState_expectVal_eq_maxEigenvalue (hamiltonianZ_isHermitian inst)
  rw [tfimOptZ, ← hval, hamiltonianZ, expectVal_sum, edgeWeightSum]
  refine Finset.sum_le_sum fun e he ↦ ?_
  rw [expectVal_real_smul]
  have hle1 : expectVal (pureState ψ) (projZ (inst.J e) e) ≤ 1 := by
    have hnn := expectVal_nonneg (isDensityMatrix_pureState hψ).posSemidef
      (one_sub_projZ_posSemidef (by rw [inst.abs_J he]) e)
    rw [expectVal_sub, expectVal_one (isDensityMatrix_pureState hψ)] at hnn
    linarith
  nlinarith [inst.w_nonneg e he]

/-- `λ_max(H_X) = ∑_{i ∈ V} h_i`. -/
theorem maxEigenvalue_hamiltonianX (inst : TFIMInstance V) :
    maxEigenvalue (hamiltonianX_isHermitian inst) = fieldWeightSum inst := by
  apply maxEigenvalue_eq_of_isMax (hamiltonianX_isHermitian inst)
  · intro ρ hρ
    rw [hamiltonianX, expectVal_sum, fieldWeightSum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [expectVal_real_smul]
    have hle1 : expectVal ρ (projX i) ≤ 1 := by
      have hnn := expectVal_nonneg hρ.posSemidef (one_sub_projX_posSemidef i)
      rw [expectVal_sub, expectVal_one hρ] at hnn
      linarith
    nlinarith [inst.h_nonneg i]
  · let σ : V → Matrix Bool Bool ℂ := fun _ ↦ blochState 1 0 0
    have hσ : ∀ i, IsDensityMatrix (σ i) := fun _ ↦
      (isDensityMatrix_blochState_iff 1 0 0).mpr (by norm_num)
    refine ⟨productState σ, isDensityMatrix_productState hσ, ?_⟩
    rw [hamiltonianX, expectVal_sum, fieldWeightSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [expectVal_real_smul, projX]
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h12, expectVal_real_smul, expectVal_add, expectVal_one (isDensityMatrix_productState hσ),
      expectVal_productState_pauliXAt hσ i, expectVal_blochState_pauliX]
    ring

/-- Subadditivity bound (Section 3): `OPT ≤ OPT_Z + H`. -/
theorem tfimOpt_le_tfimOptZ_add_fieldWeightSum (inst : TFIMInstance V) :
    tfimOpt inst ≤ tfimOptZ inst + fieldWeightSum inst := by
  have hsub := maxEigenvalue_add_le (hamiltonianZ_isHermitian inst) (hamiltonianX_isHermitian inst)
  rw [maxEigenvalue_hamiltonianX] at hsub
  exact hsub

/-- Classical `Z`-basis objective of `H_Z` on a Boolean assignment `z : V → Bool`. -/
noncomputable def classicalZObj (inst : TFIMInstance V) (z : V → Bool) : ℝ :=
  ∑ e ∈ inst.edges, inst.w e *
    ((1 - inst.J e * Sym2.lift ⟨fun i j ↦ signVal (z i) * signVal (z j),
      fun _ _ ↦ mul_comm _ _⟩ e) / 2)

/-- `H_Z` is diagonal in the computational `Z` basis with diagonal entries
`classicalZObj inst z`. -/
theorem hamiltonianZ_eq_diagonal (inst : TFIMInstance V) :
    hamiltonianZ inst = diagonal (fun z ↦ (classicalZObj inst z : ℂ)) := by
  ext y z
  unfold hamiltonianZ projZ classicalZObj
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, diagonal_apply]
  by_cases hyz : y = z
  · subst hyz
    rw [ite_eq_left rfl, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ i j =>
      simp only [Matrix.one_apply_eq, pauliZZ_apply_eq, Sym2.lift_mk]
      push_cast
      ring
  · rw [ite_eq_right hyz]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ i j =>
      simp [Matrix.one_apply_ne hyz, pauliZZ_apply_ne i j hyz]

/-- `OPT_Z` equals the maximum of the classical `Z`-basis objective over `z : V → Bool`. -/
theorem tfimOptZ_eq_sup_classicalZObj (inst : TFIMInstance V) :
    tfimOptZ inst = Finset.univ.sup' Finset.univ_nonempty (classicalZObj inst) := by
  have heq := hamiltonianZ_eq_diagonal inst
  have h1 := maxEigenvalue_diagonal_real (classicalZObj inst)
  unfold tfimOptZ
  have hcongr : ∀ (A B : Matrix (V → Bool) (V → Bool) ℂ) (hA : A.IsHermitian)
      (hB : B.IsHermitian), A = B → maxEigenvalue hA = maxEigenvalue hB := by
    rintro A _ hA hB rfl; rfl
  exact (hcongr _ _ _ _ heq).trans h1

/-! ### Section 2 Remarks (Projector characterization, frustration, and MaxCut) -/

/-- **Section 2, Remark 1 (projector characterization)**: for distinct qubits `i ≠ j`,
`Π_{ij}^Z` is an idempotent projector iff `J_{ij} ∈ {-1, +1}`. -/
theorem projZ_isProjector_iff (Jij : ℝ) {i j : V} (hij : i ≠ j) :
    projZ Jij s(i, j) * projZ Jij s(i, j) = projZ Jij s(i, j) ↔ Jij = 1 ∨ Jij = -1 := by
  constructor
  · intro hmul
    have hdiag_eq (y : V → Bool) :
        projZ Jij s(i, j) y y = ((1 - Jij * (signVal (y i) * signVal (y j))) / 2 : ℂ) := by
      unfold projZ
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq,
        pauliZZ_apply_eq, smul_eq_mul]
      ring
    have hdiag_ne (y z : V → Bool) (hyz : y ≠ z) : projZ Jij s(i, j) y z = 0 := by
      unfold projZ
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne hyz,
        pauliZZ_apply_ne i j hyz, smul_eq_mul, mul_zero, sub_self]
    have hmul_diag (y : V → Bool) :
        (projZ Jij s(i, j) * projZ Jij s(i, j)) y y =
          projZ Jij s(i, j) y y * projZ Jij s(i, j) y y := by
      rw [Matrix.mul_apply, Finset.sum_eq_single y]
      · intro w _ hwy; rw [hdiag_ne y w (Ne.symm hwy), zero_mul]
      · simp
    have h0 := congr_fun (congr_fun hmul (fun _ ↦ false)) (fun _ ↦ false)
    have h1 := congr_fun (congr_fun hmul (bitIndicator i)) (bitIndicator i)
    rw [hmul_diag, hdiag_eq] at h0 h1
    have h0' : (((1 - Jij) / 2 : ℝ) : ℂ) * (((1 - Jij) / 2 : ℝ) : ℂ) =
        (((1 - Jij) / 2 : ℝ) : ℂ) := by
      simpa [signVal] using h0
    have h1' : (((1 + Jij) / 2 : ℝ) : ℂ) * (((1 + Jij) / 2 : ℝ) : ℂ) =
        (((1 + Jij) / 2 : ℝ) : ℂ) := by
      have hi : bitIndicator i i = true := by simp [bitIndicator_apply]
      have hj : bitIndicator i j = false := by
        simp [bitIndicator_apply, decide_eq_false_iff_not.mpr (Ne.symm hij)]
      rw [hi, hj] at h1
      simpa [signVal] using h1
    have h0r : (1 - Jij) / 2 * ((1 - Jij) / 2) = (1 - Jij) / 2 := by exact_mod_cast h0'
    have h1r : (1 + Jij) / 2 * ((1 + Jij) / 2) = (1 + Jij) / 2 := by exact_mod_cast h1'
    exact sq_eq_one_iff.mp (by nlinarith : Jij ^ 2 = 1)
  · intro h
    refine projZ_mul_self_of_sq_eq_one ?_ s(i, j)
    rcases h with rfl | rfl <;> norm_num

/-- **Section 2, Remark 1 (PSD characterization)**: for distinct qubits `i ≠ j`,
`Π_{ij}^Z ⪰ 0` iff `|J_{ij}| ≤ 1`. -/
theorem projZ_posSemidef_iff (Jij : ℝ) {i j : V} (hij : i ≠ j) :
    (projZ Jij s(i, j)).PosSemidef ↔ |Jij| ≤ 1 := by
  constructor
  · intro hpsd
    have hdiag_nn (y : V → Bool) : 0 ≤ (projZ Jij s(i, j) y y).re := by
      have h := hpsd.re_dotProduct_nonneg (Pi.single y (1 : ℂ))
      have hmul : projZ Jij s(i, j) *ᵥ Pi.single y (1 : ℂ) = fun k ↦ projZ Jij s(i, j) k y := by
        ext k
        rw [mulVec, dotProduct, Finset.sum_eq_single y]
        · simp
        · intro x _ hxy; simp [Pi.single_eq_of_ne hxy]
        · simp
      rw [hmul] at h
      have hdot : star (Pi.single y (1 : ℂ)) ⬝ᵥ (fun k ↦ projZ Jij s(i, j) k y) =
          projZ Jij s(i, j) y y := by
        rw [dotProduct, Finset.sum_eq_single y]
        · simp
        · intro x _ hxy; simp [Pi.single_eq_of_ne hxy]
        · simp
      simpa [hdot, RCLike.re_to_complex] using h
    have hval (y : V → Bool) :
        (projZ Jij s(i, j) y y).re = (1 - Jij * (signVal (y i) * signVal (y j))) / 2 := by
      unfold projZ
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq,
        pauliZZ_apply_eq, smul_eq_mul]
      norm_num [Complex.sub_re, Complex.mul_re, Complex.div_ofNat_re]
      ring
    have h0 := hdiag_nn (fun _ ↦ false)
    have h1 := hdiag_nn (bitIndicator i)
    rw [hval] at h0 h1
    have hi : bitIndicator i i = true := by simp [bitIndicator_apply]
    have hj : bitIndicator i j = false := by
      simp [bitIndicator_apply, decide_eq_false_iff_not.mpr (Ne.symm hij)]
    rw [hi, hj] at h1
    simp [signVal] at h0 h1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact fun h ↦ projZ_posSemidef_of_abs_le_one h s(i, j)

/-! ### Semantic API lemmas for Hamiltonians and optima -/

/-- `edgeWeightSum inst = ∑ e ∈ inst.edges, inst.w e`. -/
theorem edgeWeightSum_eq (inst : TFIMInstance V) :
    edgeWeightSum inst = ∑ e ∈ inst.edges, inst.w e := by rfl

/-- `fieldWeightSum inst = ∑ i, inst.h i`. -/
theorem fieldWeightSum_eq (inst : TFIMInstance V) :
    fieldWeightSum inst = ∑ i, inst.h i := by rfl

/-- `expectVal ρ (projZ Jij e) = (1 - Jij * expectVal ρ (pauliZZ e)) / 2` for density matrices. -/
theorem expectVal_projZ {ρ : Matrix (V → Bool) (V → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    (Jij : ℝ) (e : Sym2 V) :
    expectVal ρ (projZ Jij e) = (1 - Jij * expectVal ρ (pauliZZ e)) / 2 := by
  unfold projZ
  have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [h12, expectVal_real_smul, expectVal_sub, expectVal_one hρ, expectVal_real_smul]
  ring

/-- `expectVal ρ (projX i) = (1 + expectVal ρ (pauliXAt i)) / 2` for density matrices. -/
theorem expectVal_projX {ρ : Matrix (V → Bool) (V → Bool) ℂ} (hρ : IsDensityMatrix ρ) (i : V) :
    expectVal ρ (projX i) = (1 + expectVal ρ (pauliXAt i)) / 2 := by
  unfold projX
  have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [h12, expectVal_real_smul, expectVal_add, expectVal_one hρ]
  ring

/-- `expectVal` of `hamiltonianZ` expands over edges. -/
theorem expectVal_hamiltonianZ (inst : TFIMInstance V) (ρ : Matrix (V → Bool) (V → Bool) ℂ) :
    expectVal ρ (hamiltonianZ inst) =
      ∑ e ∈ inst.edges, inst.w e * expectVal ρ (projZ (inst.J e) e) := by
  unfold hamiltonianZ
  rw [expectVal_sum]
  refine Finset.sum_congr rfl fun e _ ↦ expectVal_real_smul _ _ _

/-- `expectVal` of `hamiltonianX` expands over vertices. -/
theorem expectVal_hamiltonianX (inst : TFIMInstance V) (ρ : Matrix (V → Bool) (V → Bool) ℂ) :
    expectVal ρ (hamiltonianX inst) = ∑ i, inst.h i * expectVal ρ (projX i) := by
  unfold hamiltonianX
  rw [expectVal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ expectVal_real_smul _ _ _

/-- `expectVal` of `hamiltonianTFIM'` splits into Ising (`H_Z`) and field (`H_X`) parts. -/
theorem expectVal_hamiltonianTFIM' (inst : TFIMInstance V) (ρ : Matrix (V → Bool) (V → Bool) ℂ) :
    expectVal ρ (hamiltonianTFIM' inst) =
      expectVal ρ (hamiltonianZ inst) + expectVal ρ (hamiltonianX inst) :=
  expectVal_add ρ (hamiltonianZ inst) (hamiltonianX inst)

/-- Every density matrix has energy at most `tfimOpt inst`. -/
theorem expectVal_le_tfimOpt (inst : TFIMInstance V) {ρ : Matrix (V → Bool) (V → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) : expectVal ρ (hamiltonianTFIM' inst) ≤ tfimOpt inst :=
  expectVal_le_maxEigenvalue (hamiltonianTFIM'_isHermitian inst) hρ

/-- `tfimOpt inst` is attained by a pure state `|ψ⟩⟨ψ|`. -/
theorem exists_pureState_expectVal_eq_tfimOpt (inst : TFIMInstance V) :
    ∃ ψ : EuclideanSpace ℂ (V → Bool),
      ‖ψ‖ = 1 ∧ expectVal (pureState ψ) (hamiltonianTFIM' inst) = tfimOpt inst :=
  exists_pureState_expectVal_eq_maxEigenvalue (hamiltonianTFIM'_isHermitian inst)

/-- `tfimOpt inst = tfimOptZ inst` whenever all field weights vanish (`inst.h = 0`). -/
theorem tfimOpt_eq_tfimOptZ_of_h_eq_zero (inst : TFIMInstance V) (hh : ∀ i, inst.h i = 0) :
    tfimOpt inst = tfimOptZ inst := by
  have hX0 : hamiltonianX inst = 0 := by
    unfold hamiltonianX
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hh i]
  have hH : hamiltonianTFIM' inst = hamiltonianZ inst := by simp [hamiltonianTFIM', hX0]
  unfold tfimOpt tfimOptZ
  have hcongr : ∀ (A B : Matrix (V → Bool) (V → Bool) ℂ) (hA : A.IsHermitian)
      (hB : B.IsHermitian), A = B → maxEigenvalue hA = maxEigenvalue hB := by
    rintro A _ hA hB rfl; rfl
  exact hcongr _ _ _ _ hH

/-- Every product state has energy at most `tfimOptProd inst`. -/
theorem expectVal_le_tfimOptProd (inst : TFIMInstance V) {ρ : Matrix (V → Bool) (V → Bool) ℂ}
    (hρ : IsProductState ρ) : expectVal ρ (hamiltonianTFIM' inst) ≤ tfimOptProd inst := by
  refine le_csSup ⟨tfimOpt inst, ?_⟩ ⟨ρ, hρ, rfl⟩
  rintro _ ⟨σ, hσ, rfl⟩
  exact expectVal_le_tfimOpt inst hσ.isDensityMatrix

/-- Characterization of `tfimOptProd`: if every product state has energy `≤ M` and some product
state achieves `M`, then `tfimOptProd inst = M`. -/
theorem tfimOptProd_eq_of_isMax (inst : TFIMInstance V) {M : ℝ}
    (hle : ∀ ρ, IsProductState ρ → expectVal ρ (hamiltonianTFIM' inst) ≤ M)
    (hatt : ∃ ρ, IsProductState ρ ∧ expectVal ρ (hamiltonianTFIM' inst) = M) :
    tfimOptProd inst = M := by
  apply le_antisymm
  · rcases hatt with ⟨ρ₀, hρ₀, hval⟩
    refine csSup_le ⟨M, ρ₀, hρ₀, hval⟩ ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    exact hle ρ hρ
  · rcases hatt with ⟨ρ₀, hρ₀, rfl⟩
    exact expectVal_le_tfimOptProd inst hρ₀

/-- Explicit formula for `classicalZObj inst z`. -/
theorem classicalZObj_eq (inst : TFIMInstance V) (z : V → Bool) :
    classicalZObj inst z = ∑ e ∈ inst.edges, inst.w e *
      ((1 - inst.J e * Sym2.lift ⟨fun i j ↦ signVal (z i) * signVal (z j),
        fun _ _ ↦ mul_comm _ _⟩ e) / 2) := by rfl

/-- `H_TFIM' = H_Z + H_X`. -/
theorem hamiltonianTFIM'_eq (inst : TFIMInstance V) :
    hamiltonianTFIM' inst = hamiltonianZ inst + hamiltonianX inst := by rfl

/-- Explicit expansion of `H_X = ∑ i, h_i • ((1 / 2) • (1 + X_i))`. -/
theorem hamiltonianX_eq (inst : TFIMInstance V) :
    hamiltonianX inst = ∑ i, (inst.h i : ℂ) • ((1 / 2 : ℂ) • (1 + pauliXAt i)) := by rfl

/-- Action of `pauliXAt i` on a state vector flips bit `i`. -/
theorem pauliXAt_mulVec (i : V) (v : (V → Bool) → ℂ) (y : V → Bool) :
    (pauliXAt i *ᵥ v) y = v (Function.update y i (!(y i))) := by
  have hupd : y + bitIndicator i = Function.update y i (!(y i)) := by
    ext k
    by_cases hk : k = i
    · subst hk
      simp only [Pi.add_apply, bitIndicator_apply, decide_true, Function.update_self]
      cases y k <;> rfl
    · simp only [Pi.add_apply, bitIndicator_apply, decide_eq_false_iff_not.mpr hk,
        Function.update_of_ne hk]
      cases y k <;> rfl
  rw [mulVec, dotProduct, Finset.sum_eq_single (y + bitIndicator i)]
  · rw [pauliXAt, pauliXPow_apply, ite_eq_left rfl, one_mul, hupd]
  · intro z _ hz
    rw [pauliXAt, pauliXPow_apply, ite_eq_right hz, zero_mul]
  · simp

end TFIMSection

end Papers.arxiv_2601_13106
