module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Buzet, André Chailloux, "IQP
   circuits for 2-Forrelation", arXiv:2604.15248, https://arxiv.org/abs/2604.15248. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Code
public import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Finset.Piecewise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Preliminaries for IQP Circuits for 2-Forrelation

This module formalizes the mathematical definitions and preliminary results of Section 2
(`Section:2`, `iqpmain3.tex`) and Section 1 (`introduction3d.tex`) of Buzet and Chailloux,
*"IQP circuits for 2-Forrelation"* (`arXiv:2604.15248`):

- Boolean-cube Fourier analysis with unitary Hadamard normalization (`hadamardTransform`,
  `hadamardTransformReal`), Hadamard layer operator `hadamardOp`, Parseval's identity,
  involution, and parity-restricted character sums (Section 2.1, Claim at `iqpmain3.tex:103-129`).
- The 2-Forrelation functional `forrelation`, its parity-split components `forrelationOdd` and
  `forrelationEven`, and the joint phase oracle `jointOraclePhase` (`introduction3d.tex:14-41`,
  `2forr4.tex:87-91`).
- Multilinear Fourier growth `fourierGrowth` (`L_{1,\ell}`), full Fourier `ℓ₁`-norm `fourierL1`,
  and coordinate restrictions `Restriction` / `restrictFun` (Section 2.2, `fourier3.tex:14-17`),
  reusing `Cslib.BitString.fourierCoeff` and `Cslib.BitString.chi`.
- Frobenius and operator norms on complex matrices and the three standard matrix-norm facts
  (Section 2.3, `iqpmain3.tex:142-154`).
- Concrete IQP circuit descriptions (`IQPGate`, `IQPCircuitDesc`), general diagonal-phase IQP
  state evolution (`iqpState`, `iqpAcceptProb`, `iqpOutputPMF`), the IQP sampling oracle
  `iqpOracle`, and the complexity classes `BPPIQP` and `BPPWithIQPOracle` (Section 2.4,
  `iqpmain3.tex:156-172`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2604_15248

open Finset Cslib Cslib.BitString Cslib.Quantum Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators Matrix ComplexConjugate RealInnerProductSpace

/-! ## Section 2.1: Bitstrings, Hamming Weight, Dot Product, and Hadamard Transform -/

/-- The Hamming weight `|x|` of a bitstring `x ∈ {0, 1}^n`, i.e., the number of `true`
coordinates. -/
@[expose]
def hammingWeight {n : ℕ} (x : BitString n) : ℕ :=
  #{i : Fin n | x i = true}

/-- The mod-2 inner product `x · y = ∑ i, x_i y_i (mod 2)` as a natural-number sum of
coordinate products. -/
@[expose]
def dotNat {n : ℕ} (x y : BitString n) : ℕ :=
  ∑ i : Fin n, (x i && y i).toNat

/-- The Boolean parity of the inner product `x · y (mod 2)`. -/
@[expose]
def dotBool {n : ℕ} (x y : BitString n) : Bool :=
  (Finset.univ.filter fun i : Fin n ↦ x i && y i).card % 2 == 1

/-- The sign `(-1)^{x · y}` in a ring `R`. -/
@[expose]
def dotSign (R : Type*) [CommRing R] {n : ℕ} (x y : BitString n) : R :=
  (-1 : R) ^ dotNat x y

/-- The all-zero bitstring `0^n ∈ {0, 1}^n`. -/
@[expose]
def zeroBits (n : ℕ) : BitString n :=
  fun _ ↦ false

/-- The all-one bitstring `1^n ∈ {0, 1}^n`. -/
@[expose]
def oneBits (n : ℕ) : BitString n :=
  fun _ ↦ true

theorem hammingWeight_eq_sum {n : ℕ} (x : BitString n) :
    hammingWeight x = ∑ i : Fin n, (x i).toNat := by
  unfold hammingWeight
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases x i <;> rfl

theorem hammingWeight_zeroBits (n : ℕ) : hammingWeight (zeroBits n) = 0 := by
  simp [hammingWeight, zeroBits]

theorem hammingWeight_oneBits (n : ℕ) : hammingWeight (oneBits n) = n := by
  simp [hammingWeight, oneBits]

theorem dotNat_comm {n : ℕ} (x y : BitString n) : dotNat x y = dotNat y x := by
  unfold dotNat
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Bool.and_comm]

theorem dotNat_self {n : ℕ} (x : BitString n) : dotNat x x = hammingWeight x := by
  rw [dotNat, hammingWeight_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

theorem dotNat_zeroBits_left {n : ℕ} (y : BitString n) : dotNat (zeroBits n) y = 0 := by
  simp [dotNat, zeroBits]

theorem dotNat_zeroBits_right {n : ℕ} (x : BitString n) : dotNat x (zeroBits n) = 0 := by
  simp [dotNat, zeroBits]

theorem dotNat_oneBits_left {n : ℕ} (y : BitString n) :
    dotNat (oneBits n) y = hammingWeight y := by
  rw [dotNat, hammingWeight_eq_sum]
  simp [oneBits]

theorem dotNat_oneBits_right {n : ℕ} (x : BitString n) :
    dotNat x (oneBits n) = hammingWeight x := by
  rw [dotNat_comm, dotNat_oneBits_left]

theorem dotSign_comm (R : Type*) [CommRing R] {n : ℕ} (x y : BitString n) :
    dotSign R x y = dotSign R y x := by
  rw [dotSign, dotNat_comm, dotSign]

theorem dotSign_eq_prod (R : Type*) [CommRing R] {n : ℕ} (x y : BitString n) :
    dotSign R x y = ∏ i : Fin n, (-1 : R) ^ (x i && y i).toNat := by
  rw [dotSign, dotNat, Finset.prod_pow_eq_pow_sum]

theorem dotSign_mul_self (R : Type*) [CommRing R] {n : ℕ} (x y : BitString n) :
    dotSign R x y * dotSign R x y = 1 := by
  rw [dotSign, ← pow_add, ← two_mul, pow_mul]
  norm_num

theorem dotSign_add_left (R : Type*) [CommRing R] {n : ℕ} (x₁ x₂ y : BitString n) :
    dotSign R (x₁ + x₂) y = dotSign R x₁ y * dotSign R x₂ y := by
  simp only [dotSign_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change (-1 : R) ^ ((x₁ i ^^ x₂ i) && y i).toNat =
    (-1 : R) ^ (x₁ i && y i).toNat * (-1 : R) ^ (x₂ i && y i).toNat
  cases x₁ i <;> cases x₂ i <;> cases y i <;> norm_num

theorem dotSign_add_right (R : Type*) [CommRing R] {n : ℕ} (x y₁ y₂ : BitString n) :
    dotSign R x (y₁ + y₂) = dotSign R x y₁ * dotSign R x y₂ := by
  rw [dotSign_comm, dotSign_add_left, dotSign_comm R y₁ x, dotSign_comm R y₂ x]

theorem dotSign_zeroBits_left (R : Type*) [CommRing R] {n : ℕ} (y : BitString n) :
    dotSign R (zeroBits n) y = 1 := by
  simp [dotSign, dotNat_zeroBits_left]

theorem dotSign_zeroBits_right (R : Type*) [CommRing R] {n : ℕ} (x : BitString n) :
    dotSign R x (zeroBits n) = 1 := by
  simp [dotSign, dotNat_zeroBits_right]

theorem dotSign_oneBits_left (R : Type*) [CommRing R] {n : ℕ} (y : BitString n) :
    dotSign R (oneBits n) y = (-1 : R) ^ hammingWeight y := by
  rw [dotSign, dotNat_oneBits_left]

theorem dotSign_oneBits_right (R : Type*) [CommRing R] {n : ℕ} (x : BitString n) :
    dotSign R x (oneBits n) = (-1 : R) ^ hammingWeight x := by
  rw [dotSign, dotNat_oneBits_right]

theorem dotSign_eq_chi (R : Type*) [CommRing R] {n : ℕ} (x y : BitString n) :
    dotSign R x y = chi R (Finset.univ.filter fun i : Fin n ↦ x i = true) y := by
  rw [dotSign_eq_prod, chi_eq_prod_univ]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases hxi : x i <;> cases hyi : y i <;> simp [hxi]

theorem neg_one_pow_hammingWeight_add (R : Type*) [CommRing R] {n : ℕ} (x y : BitString n) :
    (-1 : R) ^ hammingWeight (x + y) = (-1 : R) ^ hammingWeight x * (-1 : R) ^ hammingWeight y := by
  rw [← dotSign_oneBits_left, ← dotSign_oneBits_left, ← dotSign_oneBits_left, dotSign_add_right]

/-- Sum of `(-1)^{x · y}` over all `y ∈ {0, 1}^n` (Claim 1, part 1, `iqpmain3.tex:106-112`). -/
theorem sum_dotSign (R : Type*) [CommRing R] {n : ℕ} (x : BitString n) :
    ∑ y : BitString n, dotSign R x y = if x = zeroBits n then (2 : R) ^ n else 0 := by
  have hprod : ∑ y : BitString n, dotSign R x y =
      ∏ i : Fin n, ((1 : R) + (-1 : R) ^ (x i).toNat) := by
    calc ∑ y : BitString n, dotSign R x y
        = ∑ y : BitString n, ∏ i : Fin n, (-1 : R) ^ (x i && y i).toNat := by
          refine Finset.sum_congr rfl fun y _ ↦ dotSign_eq_prod R x y
      _ = ∏ i : Fin n, ∑ b : Bool, (-1 : R) ^ (x i && b).toNat := by
          rw [Fintype.prod_sum]
      _ = ∏ i : Fin n, ((1 : R) + (-1 : R) ^ (x i).toNat) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Fintype.sum_bool]
          simp [add_comm]
  rw [hprod]
  by_cases hx : x = zeroBits n
  · subst hx
    simp only [↓reduceIte, zeroBits, Bool.toNat_false, pow_zero]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  · simp only [hx, ↓reduceIte]
    have hex : ∃ i : Fin n, x i = true := by
      by_contra h
      push Not at h
      exact hx (funext fun i ↦ by cases hxi : x i <;> simp_all [zeroBits])
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private theorem add_eq_zeroBits_iff {n : ℕ} (x y : BitString n) :
    x + y = zeroBits n ↔ x = y := by
  constructor
  · intro h
    funext i
    have hi : (x i ^^ y i) = false := congrFun h i
    cases hxi : x i <;> cases hyi : y i <;> simp_all
  · rintro rfl
    funext i
    change (x i ^^ x i) = false
    exact Bool.xor_self (x i)

/-- Sum of `(-1)^{x · y}` over even-Hamming-weight `y ∈ {0, 1}^n` for `n ≥ 1`
(Claim 1, part 2, `iqpmain3.tex:113-119`). -/
theorem sum_dotSign_even {n : ℕ} (hn : 1 ≤ n) (x : BitString n) :
    ∑ y ∈ Finset.univ.filter (fun y : BitString n ↦ Even (hammingWeight y)), dotSign ℝ x y =
      if x = zeroBits n ∨ x = oneBits n then (2 : ℝ) ^ (n - 1) else 0 := by
  have hne : zeroBits n ≠ oneBits n := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    simp [zeroBits, oneBits] at h0
  have hcomb :
      2 * ∑ y ∈ Finset.univ.filter (fun y : BitString n ↦ Even (hammingWeight y)),
          dotSign ℝ x y =
        (∑ y : BitString n, dotSign ℝ x y) +
          (∑ y : BitString n, dotSign ℝ (x + oneBits n) y) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [dotSign_add_left, dotSign_oneBits_left]
    by_cases he : Even (hammingWeight y)
    · simp only [he, ↓reduceIte, he.neg_one_pow]
      ring
    · simp only [he, ↓reduceIte, (Nat.not_even_iff_odd.mp he).neg_one_pow]
      ring
  have hx1 : x + oneBits n = zeroBits n ↔ x = oneBits n := add_eq_zeroBits_iff x (oneBits n)
  rw [sum_dotSign, sum_dotSign] at hcomb
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  by_cases h0 : x = zeroBits n
  · subst h0
    have h1' : zeroBits n + oneBits n ≠ zeroBits n := fun h ↦ hne (hx1.mp h)
    simp only [h1', ↓reduceIte, true_or, add_zero] at hcomb ⊢
    linarith
  · by_cases h1 : x = oneBits n
    · subst h1
      have h1' : oneBits n + oneBits n = zeroBits n := hx1.mpr rfl
      simp only [h0, h1', ↓reduceIte, or_true, zero_add] at hcomb ⊢
      linarith
    · have h1' : x + oneBits n ≠ zeroBits n := fun h ↦ h1 (hx1.mp h)
      simp only [h0, h1, h1', ↓reduceIte, or_self, add_zero] at hcomb ⊢
      linarith

/-- Sum of `(-1)^{x · y}` over odd-Hamming-weight `y ∈ {0, 1}^n` for `n ≥ 1`
(Claim 1, part 3, `iqpmain3.tex:120-127`). -/
theorem sum_dotSign_odd {n : ℕ} (hn : 1 ≤ n) (x : BitString n) :
    ∑ y ∈ Finset.univ.filter (fun y : BitString n ↦ Odd (hammingWeight y)), dotSign ℝ x y =
      if x = zeroBits n then (2 : ℝ) ^ (n - 1)
      else if x = oneBits n then -((2 : ℝ) ^ (n - 1))
      else 0 := by
  have hne : zeroBits n ≠ oneBits n := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    simp [zeroBits, oneBits] at h0
  have hsplit :
      (∑ y ∈ Finset.univ.filter (fun y : BitString n ↦ Even (hammingWeight y)), dotSign ℝ x y) +
      (∑ y ∈ Finset.univ.filter (fun y : BitString n ↦ Odd (hammingWeight y)), dotSign ℝ x y) =
      ∑ y : BitString n, dotSign ℝ x y := by
    have hfilt :
        Finset.univ.filter (fun y : BitString n ↦ Odd (hammingWeight y)) =
        Finset.univ.filter (fun y : BitString n ↦ ¬Even (hammingWeight y)) := by
      ext y
      simp [Nat.not_even_iff_odd]
    rw [hfilt, Finset.sum_filter_add_sum_filter_not]
  rw [sum_dotSign_even hn, sum_dotSign] at hsplit
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  by_cases h0 : x = zeroBits n
  · simp only [h0, ↓reduceIte, true_or] at hsplit ⊢
    linarith
  · by_cases h1 : x = oneBits n
    · have h0' : oneBits n ≠ zeroBits n := Ne.symm hne
      simp only [h1, h0', ↓reduceIte, or_true] at hsplit ⊢
      linarith
    · simp only [h0, h1, ↓reduceIte, or_self] at hsplit ⊢
      linarith

/-- The unitary Boolean-cube Fourier transform on `{0, 1}^n → ℂ`:
`f̂(x) = (1 / √(2^n)) ∑_{y ∈ {0,1}^n} (-1)^{x · y} f(y)` (`iqpmain3.tex:95`). -/
@[expose]
noncomputable def hadamardTransform {n : ℕ} (f : BitString n → ℂ) (x : BitString n) : ℂ :=
  ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) * ∑ y : BitString n, dotSign ℂ x y * f y

/-- The real-valued unitary Boolean-cube Fourier transform on `{0, 1}^n → ℝ`. -/
@[expose]
noncomputable def hadamardTransformReal {n : ℕ} (f : BitString n → ℝ) (x : BitString n) : ℝ :=
  (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ y : BitString n, dotSign ℝ x y * f y

theorem ofReal_hadamardTransformReal {n : ℕ} (f : BitString n → ℝ) (x : BitString n) :
    (hadamardTransformReal f x : ℂ) = hadamardTransform (fun y ↦ (f y : ℂ)) x := by
  simp only [hadamardTransformReal, hadamardTransform, Complex.ofReal_mul, Complex.ofReal_sum,
    dotSign, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]

/-- The `n`-qubit Hadamard matrix `H^{\otimes n}` in the computational basis. -/
@[expose]
noncomputable def hadamardMatrixN (n : ℕ) : Matrix (BitString n) (BitString n) ℂ :=
  Matrix.of fun x y ↦ ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) * dotSign ℂ x y

theorem hadamardMatrixN_conjTranspose (n : ℕ) :
    (hadamardMatrixN n)ᴴ = hadamardMatrixN n := by
  ext x y
  simp only [Matrix.conjTranspose_apply, hadamardMatrixN, Matrix.of_apply, dotSign, dotNat_comm,
    star_mul', Complex.star_def, Complex.conj_ofReal, map_pow, map_neg, map_one]

theorem hadamardMatrixN_mul_self (n : ℕ) :
    hadamardMatrixN n * hadamardMatrixN n = 1 := by
  ext x z
  simp only [Matrix.mul_apply, hadamardMatrixN, Matrix.of_apply, Matrix.one_apply]
  have hsq : ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) =
      ((2 : ℂ) ^ n)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  calc ∑ y : BitString n,
        (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) * dotSign ℂ x y) *
          (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) * dotSign ℂ y z)
      = ((2 : ℂ) ^ n)⁻¹ * ∑ y : BitString n, dotSign ℂ (x + z) y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [dotSign_add_left, dotSign_comm ℂ y z]
        have := congrArg (· * (dotSign ℂ x y * dotSign ℂ z y)) hsq
        simpa [mul_assoc, mul_left_comm, mul_comm] using this
    _ = if x = z then 1 else 0 := by
        rw [sum_dotSign]
        by_cases hxz : x = z
        · subst hxz
          have hadd : x + x = zeroBits n := (add_eq_zeroBits_iff x x).mpr rfl
          simp only [hadd, ↓reduceIte]
          exact inv_mul_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0))
        · have hadd : x + z ≠ zeroBits n := fun h ↦ hxz ((add_eq_zeroBits_iff x z).mp h)
          simp only [hxz, hadd, ↓reduceIte, mul_zero]

theorem hadamardMatrixN_mem_unitaryGroup (n : ℕ) :
    hadamardMatrixN n ∈ Matrix.unitaryGroup (BitString n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hadamardMatrixN_conjTranspose]
  exact hadamardMatrixN_mul_self n

/-- The `n`-qubit Hadamard unitary operator `H^{\otimes n}` acting on `Qubits n`. -/
@[expose]
noncomputable def hadamardOp (n : ℕ) : Qubits n ≃ₗᵢ[ℂ] Qubits n :=
  unitaryEquiv ⟨hadamardMatrixN n, hadamardMatrixN_mem_unitaryGroup n⟩

theorem hadamardOp_apply {n : ℕ} (ψ : Qubits n) (x : BitString n) :
    (hadamardOp n ψ).ofLp x = hadamardTransform (fun y ↦ ψ.ofLp y) x := by
  rw [hadamardOp, unitaryEquiv_apply, Matrix.mulVec, dotProduct, hadamardTransform, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp [hadamardMatrixN, mul_assoc]

/-- Action of `H^{\otimes n}` on a state `∑_x f(x) |x⟩` (`iqpmain3.tex:98`). -/
theorem hadamardOp_sum_ket {n : ℕ} (f : BitString n → ℂ) :
    hadamardOp n (∑ y : BitString n, f y • ket y) =
      ∑ x : BitString n, hadamardTransform f x • ket x := by
  ext x
  rw [hadamardOp_apply]
  have h1 : ∀ y, (∑ z : BitString n, f z • ket z).ofLp y = f y := by
    intro y
    simp [ket_apply]
  have h2 : (∑ z : BitString n, hadamardTransform f z • ket z).ofLp x =
      hadamardTransform f x := by
    simp [ket_apply]
  simp only [h1, h2]

/-- `hadamardOp n` agrees with `Cslib.Quantum.Circuit.eval` of a layer of `n` Hadamard gates
on `|0^n⟩`. -/
theorem hadamardOp_ket_zeroBits_eq_hadamardCodes (n : ℕ) :
    hadamardOp n (ket (zeroBits n)) =
      Circuit.eval (Circuit.ofCodes n (hadamardCodes 0 n)) (ket (zeroBits n)) := by
  have h0 : 0 + n ≤ n := by omega
  rw [eval_hadamardCodes_ket h0 (zeroBits n) (fun _ ↦ rfl)]
  ext x
  rw [hadamardOp_apply]
  have hket : ∀ y : BitString n, (ket (zeroBits n)).ofLp y = if y = zeroBits n then 1 else 0 :=
    fun y ↦ ket_apply (zeroBits n) y
  have hlhs : hadamardTransform (fun y ↦ (ket (zeroBits n)).ofLp y) x =
      ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) := by
    simp only [hadamardTransform, hket, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, dotSign_zeroBits_right, mul_one]
  have hglue : ∀ r : BitString n, glue (blockEmb 0 h0) r (zeroBits n) = r := by
    intro r
    funext i
    rw [glue_blockEmb_apply]
    have hi : 0 ≤ (i : ℕ) ∧ (i : ℕ) < 0 + n := ⟨Nat.zero_le _, by simp⟩
    simp [hi]
  have hsqrt_pow : Real.sqrt 2 ^ n = Real.sqrt ((2 : ℝ) ^ n) := by
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm,
      pow_mul, Real.sq_sqrt (by norm_num)]
  have hpow : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n = ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) := by
    rw [← Complex.ofReal_pow, inv_pow, hsqrt_pow]
  rw [hlhs, hpow]
  have hsum : (∑ r : BitString n, (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) •
      ket (glue (blockEmb 0 h0) r (zeroBits n))).ofLp x =
      ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) := by
    simp only [hglue]
    simp [ket_apply]
  exact hsum.symm

/-- Parseval's identity for the unitary Boolean-cube Fourier transform (`iqpmain3.tex:99`). -/
theorem parseval_hadamardTransform {n : ℕ} (f : BitString n → ℂ) :
    ∑ x : BitString n, ‖hadamardTransform f x‖ ^ 2 = ∑ x : BitString n, ‖f x‖ ^ 2 := by
  let ψ : Qubits n := WithLp.toLp 2 f
  have hnorm : ‖hadamardOp n ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [(hadamardOp n).norm_map]
  simpa only [EuclideanSpace.norm_sq_eq, hadamardOp_apply, ψ] using hnorm

/-- Real Parseval's identity for `hadamardTransformReal`. -/
theorem parseval_hadamardTransformReal {n : ℕ} (f : BitString n → ℝ) :
    ∑ x : BitString n, (hadamardTransformReal f x) ^ 2 = ∑ x : BitString n, (f x) ^ 2 := by
  have h := parseval_hadamardTransform (fun x ↦ (f x : ℂ))
  have hlhs : ∑ x : BitString n, (hadamardTransformReal f x) ^ 2 =
      ∑ x : BitString n, ‖hadamardTransform (fun y ↦ (f y : ℂ)) x‖ ^ 2 :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [← ofReal_hadamardTransformReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hrhs : ∑ x : BitString n, ‖(f x : ℂ)‖ ^ 2 = ∑ x : BitString n, (f x) ^ 2 :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact hlhs.trans (h.trans hrhs)

/-- Involution property `f̂̂ = f` (`iqpmain3.tex:100`). -/
theorem hadamardTransform_involutive {n : ℕ} (f : BitString n → ℂ) :
    hadamardTransform (hadamardTransform f) = f := by
  funext x
  let ψ : Qubits n := WithLp.toLp 2 f
  have hsq : hadamardOp n (hadamardOp n ψ) = ψ := by
    rw [hadamardOp, ← unitaryEquiv_mul]
    have hmul : (⟨hadamardMatrixN n, hadamardMatrixN_mem_unitaryGroup n⟩ :
        Matrix.unitaryGroup (BitString n) ℂ) *
        ⟨hadamardMatrixN n, hadamardMatrixN_mem_unitaryGroup n⟩ = 1 := by
      ext a b
      exact congrFun (congrFun (hadamardMatrixN_mul_self n) a) b
    rw [hmul]
    ext a
    simp
  have hpt := congrArg (fun v : Qubits n ↦ v.ofLp x) hsq
  simpa only [hadamardOp_apply, ψ] using hpt

/-- Real involution property for `hadamardTransformReal`. -/
theorem hadamardTransformReal_involutive {n : ℕ} (f : BitString n → ℝ) :
    hadamardTransformReal (hadamardTransformReal f) = f := by
  funext x
  apply Complex.ofReal_injective
  have h := congrFun (hadamardTransform_involutive (fun y ↦ (f y : ℂ))) x
  simpa only [ofReal_hadamardTransformReal] using h

/-- Triple Fourier sum / convolution identity used in Section 3.1 (`2forr4.tex:47-51`). -/
theorem sum_hadamardTransformReal_triple {n : ℕ} (a b σ : BitString n → ℝ) :
    ∑ x : BitString n,
        hadamardTransformReal a x * hadamardTransformReal b x * hadamardTransformReal σ x =
      (Real.sqrt ((2 : ℝ) ^ n))⁻¹ *
        ∑ x : BitString n, ∑ y : BitString n, a x * b y * σ (x + y) := by
  set s := Real.sqrt ((2 : ℝ) ^ n) with hs_def
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = (2 : ℝ) ^ n := Real.sq_sqrt (by positivity)
  have hinv_cube : (s⁻¹) ^ 3 * (2 : ℝ) ^ n = s⁻¹ := by
    rw [← hs_sq]
    have hne : s ≠ 0 := hs_pos.ne'
    field_simp
  calc ∑ x : BitString n,
        hadamardTransformReal a x * hadamardTransformReal b x * hadamardTransformReal σ x
      = (s⁻¹) ^ 3 *
          ∑ x : BitString n, ∑ r : BitString n, ∑ s' : BitString n, ∑ t : BitString n,
            dotSign ℝ x (r + s' + t) * (a r * b s' * σ t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [hadamardTransformReal, ← hs_def]
        rw [show s⁻¹ * (∑ y, dotSign ℝ x y * a y) *
              (s⁻¹ * (∑ y, dotSign ℝ x y * b y)) *
              (s⁻¹ * (∑ y, dotSign ℝ x y * σ y)) =
            (s⁻¹) ^ 3 *
              ((∑ r, dotSign ℝ x r * a r) *
                ((∑ s', dotSign ℝ x s' * b s') * (∑ t, dotSign ℝ x t * σ t))) by ring]
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [dotSign_add_right, dotSign_add_right]
        ring
    _ = (s⁻¹) ^ 3 *
          ∑ r : BitString n, ∑ s' : BitString n, ∑ t : BitString n,
            (∑ x : BitString n, dotSign ℝ (r + s' + t) x) * (a r * b s' * σ t) := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [dotSign_comm]
    _ = (s⁻¹) ^ 3 * (2 : ℝ) ^ n *
          ∑ r : BitString n, ∑ s' : BitString n, a r * b s' * σ (r + s') := by
        rw [mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        have huniq : ∀ t : BitString n, r + s' + t = zeroBits n ↔ t = r + s' := fun t ↦
          (add_eq_zeroBits_iff (r + s') t).trans eq_comm
        simp only [sum_dotSign]
        rw [Finset.sum_eq_single (r + s')]
        · have hz : r + s' + (r + s') = zeroBits n := (huniq (r + s')).mpr rfl
          simp [hz]
        · intro t _ ht
          have hnz : r + s' + t ≠ zeroBits n := fun h ↦ ht ((huniq t).mp h)
          simp [hnz]
        · simp
    _ = s⁻¹ *
          ∑ x : BitString n, ∑ y : BitString n, a x * b y * σ (x + y) := by
        rw [hinv_cube]

/-! ## 2-Forrelation Functional and Parity Decomposition -/

/-- The 2-Forrelation functional (`introduction3d.tex:16-18`) for real-valued functions
`f, g : {0, 1}^n → ℝ`:
`Φ(f, g) = (1 / 2^{3n/2}) ∑_{x, y ∈ {0,1}^n} (-1)^{x · y} f(x) g(y)`. -/
@[expose]
noncomputable def forrelationReal {n : ℕ} (f g : BitString n → ℝ) : ℝ :=
  (Real.sqrt ((2 : ℝ) ^ (3 * n)))⁻¹ *
    ∑ x : BitString n, ∑ y : BitString n, dotSign ℝ x y * f x * g y

/-- The 2-Forrelation functional on Boolean truth tables `f, g : BitString n → Bool`,
interpreted in `{-1, +1}` via `signVal`. -/
@[expose]
noncomputable def forrelation {n : ℕ} (f g : BitString n → Bool) : ℝ :=
  forrelationReal (fun x ↦ signVal (f x)) (fun y ↦ signVal (g y))

/-- The odd-parity part `Φ_odd(f, g)` (`2forr4.tex:88`). -/
@[expose]
noncomputable def forrelationOddReal {n : ℕ} (f g : BitString n → ℝ) : ℝ :=
  (Real.sqrt ((2 : ℝ) ^ (3 * n)))⁻¹ *
    ∑ x : BitString n,
      ∑ y ∈ Finset.univ.filter (fun y : BitString n ↦ Odd (hammingWeight (x + y))),
        dotSign ℝ x y * f x * g y

/-- The even-parity part `Φ_even(f, g)` (`2forr4.tex:89`). -/
@[expose]
noncomputable def forrelationEvenReal {n : ℕ} (f g : BitString n → ℝ) : ℝ :=
  (Real.sqrt ((2 : ℝ) ^ (3 * n)))⁻¹ *
    ∑ x : BitString n,
      ∑ y ∈ Finset.univ.filter (fun y : BitString n ↦ Even (hammingWeight (x + y))),
        dotSign ℝ x y * f x * g y

/-- Odd-parity 2-Forrelation on Boolean truth tables. -/
@[expose]
noncomputable def forrelationOdd {n : ℕ} (f g : BitString n → Bool) : ℝ :=
  forrelationOddReal (fun x ↦ signVal (f x)) (fun y ↦ signVal (g y))

/-- Even-parity 2-Forrelation on Boolean truth tables. -/
@[expose]
noncomputable def forrelationEven {n : ℕ} (f g : BitString n → Bool) : ℝ :=
  forrelationEvenReal (fun x ↦ signVal (f x)) (fun y ↦ signVal (g y))

theorem forrelationReal_eq_odd_add_even {n : ℕ} (f g : BitString n → ℝ) :
    forrelationReal f g = forrelationOddReal f g + forrelationEvenReal f g := by
  simp only [forrelationReal, forrelationOddReal, forrelationEvenReal, ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hfilt :
      Finset.univ.filter (fun y : BitString n ↦ Odd (hammingWeight (x + y))) =
      Finset.univ.filter (fun y : BitString n ↦ ¬Even (hammingWeight (x + y))) := by
    ext y
    simp [Nat.not_even_iff_odd]
  rw [hfilt, add_comm, Finset.sum_filter_add_sum_filter_not]

theorem forrelation_eq_odd_add_even {n : ℕ} (f g : BitString n → Bool) :
    forrelation f g = forrelationOdd f g + forrelationEven f g :=
  forrelationReal_eq_odd_add_even _ _

/-- `Φ(f, g) = (1 / 2^n) ∑_y f̂(y) g(y)`. -/
theorem forrelationReal_eq_inner_hadamard {n : ℕ} (f g : BitString n → ℝ) :
    forrelationReal f g = ((2 : ℝ) ^ n)⁻¹ * ∑ y : BitString n, hadamardTransformReal f y * g y := by
  have hpow : Real.sqrt ((2 : ℝ) ^ (3 * n)) = (2 : ℝ) ^ n * Real.sqrt ((2 : ℝ) ^ n) := by
    rw [show 3 * n = 2 * n + n by omega, pow_add, Real.sqrt_mul (by positivity),
      show (2 : ℝ) ^ (2 * n) = ((2 : ℝ) ^ n) ^ 2 by rw [← pow_mul, mul_comm],
      Real.sqrt_sq (by positivity)]
  rw [forrelationReal, hpow, mul_inv, mul_assoc]
  congr 1
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hadamardTransformReal, mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [dotSign_comm]

/-- Universal bound `|Φ(f, g)| ≤ 1` for `f, g : {0, 1}^n → [-1, 1]`. -/
theorem abs_forrelationReal_le_one {n : ℕ} {f g : BitString n → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (hg : ∀ y, |g y| ≤ 1) :
    |forrelationReal f g| ≤ 1 := by
  rw [forrelationReal_eq_inner_hadamard, abs_mul, abs_of_nonneg (by positivity)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (hadamardTransformReal f) g
  have hf2 : ∑ y : BitString n, (hadamardTransformReal f y) ^ 2 ≤ (2 : ℝ) ^ n := by
    rw [parseval_hadamardTransformReal]
    calc ∑ x : BitString n, (f x) ^ 2
        ≤ ∑ _x : BitString n, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦ by
          rw [← sq_abs]
          nlinarith [hf x, abs_nonneg (f x)]
      _ = (2 : ℝ) ^ n := by simp
  have hg2 : ∑ y : BitString n, (g y) ^ 2 ≤ (2 : ℝ) ^ n := by
    calc ∑ y : BitString n, (g y) ^ 2
        ≤ ∑ _y : BitString n, (1 : ℝ) := Finset.sum_le_sum fun y _ ↦ by
          rw [← sq_abs]
          nlinarith [hg y, abs_nonneg (g y)]
      _ = (2 : ℝ) ^ n := by simp
  have hsq : (∑ y : BitString n, hadamardTransformReal f y * g y) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by
    calc (∑ y : BitString n, hadamardTransformReal f y * g y) ^ 2
        ≤ (∑ y, (hadamardTransformReal f y) ^ 2) * (∑ y, (g y) ^ 2) := hcs
      _ ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n :=
          mul_le_mul hf2 hg2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = ((2 : ℝ) ^ n) ^ 2 := (sq _).symm
  have hpow_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
  have habs : |∑ y : BitString n, hadamardTransformReal f y * g y| ≤ (2 : ℝ) ^ n := by
    nlinarith [sq_abs (∑ y : BitString n, hadamardTransformReal f y * g y),
      abs_nonneg (∑ y : BitString n, hadamardTransformReal f y * g y)]
  calc ((2 : ℝ) ^ n)⁻¹ * |∑ y : BitString n, hadamardTransformReal f y * g y|
      ≤ ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left habs (by positivity)
    _ = 1 := inv_mul_cancel₀ (by positivity)

theorem abs_forrelation_le_one {n : ℕ} (f g : BitString n → Bool) :
    |forrelation f g| ≤ 1 :=
  abs_forrelationReal_le_one (fun x ↦ by rw [abs_signVal]) (fun y ↦ by rw [abs_signVal])

/-! ## Section 2.2: Fourier Growth and Restrictions on Oracle Bits -/

/-- Level-`ℓ` Fourier growth `L_{1,ℓ}(f) = ∑_{|S| = ℓ} |f̂(S)|` (`iqpmain3.tex:136-139`). -/
@[expose]
noncomputable def fourierGrowth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℓ : ℕ) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ #S = ℓ), |fourierCoeff f S|

/-- Full Fourier `ℓ₁`-norm `‖f̂‖₁ = ∑_S |f̂(S)|` (`fourier3.tex:21`). -/
@[expose]
noncomputable def fourierL1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ S : Finset ι, |fourierCoeff f S|

theorem fourierGrowth_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℓ : ℕ) (f : (ι → Bool) → ℝ) : 0 ≤ fourierGrowth ℓ f :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem fourierL1_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) : 0 ≤ fourierL1 f :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Equation `Eq:Top` (`fourier3.tex:21`): `L_{1,ℓ}(f) ≤ ‖f̂‖₁`. -/
theorem fourierGrowth_le_fourierL1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℓ : ℕ) (f : (ι → Bool) → ℝ) : fourierGrowth ℓ f ≤ fourierL1 f :=
  Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _

/-- A coordinate restriction `ρ ∈ {-1, 1, *}^ι`, represented as `ι → Option Bool` where
`none` denotes `*` (free) and `some b` fixes coordinate `i` to `b` (`fourier3.tex:14-17`). -/
abbrev Restriction (ι : Type*) : Type _ :=
  ι → Option Bool

/-- The set of free coordinates `U = {i | ρ i = *}` of a restriction `ρ`. -/
@[expose]
def Restriction.freeSet {ι : Type*} [Fintype ι] (ρ : Restriction ι) : Finset ι :=
  Finset.univ.filter fun i ↦ (ρ i).isNone

/-- The default fixed assignment of a restriction `ρ`, assigning `b` when `ρ i = some b`
and `false` on free coordinates. -/
@[expose]
def Restriction.fixedBits {ι : Type*} (ρ : Restriction ι) : ι → Bool :=
  fun i ↦ (ρ i).getD false

/-- Applying a restriction `ρ` to an assignment `x : ι → Bool`. -/
@[expose]
def Restriction.apply {ι : Type*} (ρ : Restriction ι) (x : ι → Bool) : ι → Bool :=
  fun i ↦ (ρ i).getD (x i)

/-- The restricted function `p_{|ρ}(x) = p(ρ.apply x)` (`fourier3.tex:15-17`). -/
@[expose]
def restrictFun {ι : Type*} (p : (ι → Bool) → ℝ) (ρ : Restriction ι) : (ι → Bool) → ℝ :=
  fun x ↦ p (ρ.apply x)

theorem Restriction.apply_eq_piecewise {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Restriction ι) (x : ι → Bool) :
    ρ.apply x = ρ.freeSet.piecewise x ρ.fixedBits := by
  funext i
  cases h : ρ i with
  | none =>
    have hi : i ∈ ρ.freeSet := by simp [Restriction.freeSet, h]
    simp [Restriction.apply, h, Finset.piecewise, hi]
  | some b =>
    have hi : i ∉ ρ.freeSet := by simp [Restriction.freeSet, h]
    simp [Restriction.apply, Restriction.fixedBits, h, Finset.piecewise, hi]

/-! ## Section 2.3: Matrix Frobenius and Operator Norms -/

/-- The Frobenius norm `‖A‖_F = (∑_{i,j} |A_{i,j}|^2)^{1/2}` of a complex matrix
(`iqpmain3.tex:144`). -/
@[expose]
noncomputable def frobeniusNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : ℝ :=
  Real.sqrt (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2)

/-- The operator norm `‖A‖_{op} = sup_{‖x‖_2 = 1} ‖A x‖_2` of a complex matrix acting on
`EuclideanSpace ℂ` (`iqpmain3.tex:146`). -/
@[expose]
noncomputable def matrixOpNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) : ℝ :=
  ‖A.toEuclideanLin.toContinuousLinearMap‖

theorem frobeniusNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobeniusNorm A :=
  Real.sqrt_nonneg _

theorem frobeniusNorm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusNorm A ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem matrixOpNorm_nonneg {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) :
    0 ≤ matrixOpNorm A :=
  norm_nonneg _

private lemma toEuclideanLin_ofLp {m n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    (A.toEuclideanLin v).ofLp = A.mulVec v.ofLp :=
  rfl

private lemma isometry_norm_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (W : Matrix n m ℂ) (hW : Wᴴ * W = 1)
    (v : EuclideanSpace ℂ m) :
    ‖W.toEuclideanLin v‖ = ‖v‖ := by
  have hsq : ‖W.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
    apply Complex.ofReal_injective
    have h1 : ((‖W.toEuclideanLin v‖ ^ 2 : ℝ) : ℂ) =
        inner ℂ (W.toEuclideanLin v) (W.toEuclideanLin v) := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    have h2 : ((‖v‖ ^ 2 : ℝ) : ℂ) = inner ℂ v v := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    rw [h1, h2]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin_ofLp,
      Matrix.star_mulVec]
    calc (W.mulVec v.ofLp) ⬝ᵥ (star v.ofLp ᵥ* Wᴴ)
        = (Wᴴ *ᵥ (W *ᵥ v.ofLp)) ⬝ᵥ star v.ofLp := by
          simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, Matrix.conjTranspose_apply,
            Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ((Wᴴ * W) *ᵥ v.ofLp) ⬝ᵥ star v.ofLp := by rw [Matrix.mulVec_mulVec]
      _ = v.ofLp ⬝ᵥ star v.ofLp := by rw [hW, Matrix.one_mulVec]
  nlinarith [norm_nonneg (W.toEuclideanLin v), norm_nonneg v]

private lemma isometry_conjTranspose_norm_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (W : Matrix n m ℂ) (hW : Wᴴ * W = 1)
    (u : EuclideanSpace ℂ n) :
    ‖Wᴴ.toEuclideanLin u‖ ≤ ‖u‖ := by
  have hinner : inner ℂ (Wᴴ.toEuclideanLin u) (Wᴴ.toEuclideanLin u) =
      inner ℂ u (W.toEuclideanLin (Wᴴ.toEuclideanLin u)) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin_ofLp,
      Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  have hnorm_eq : (‖Wᴴ.toEuclideanLin u‖ ^ 2 : ℝ) =
      (inner ℂ u (W.toEuclideanLin (Wᴴ.toEuclideanLin u))).re := by
    rw [← hinner, inner_self_eq_norm_sq_to_K]
    change ‖Wᴴ.toEuclideanLin u‖ ^ 2 = (((‖Wᴴ.toEuclideanLin u‖ : ℂ) ^ 2)).re
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hle : ‖Wᴴ.toEuclideanLin u‖ ^ 2 ≤ ‖u‖ * ‖Wᴴ.toEuclideanLin u‖ := by
    rw [hnorm_eq]
    calc (inner ℂ u (W.toEuclideanLin (Wᴴ.toEuclideanLin u))).re
        ≤ ‖inner ℂ u (W.toEuclideanLin (Wᴴ.toEuclideanLin u))‖ := Complex.re_le_norm _
      _ ≤ ‖u‖ * ‖W.toEuclideanLin (Wᴴ.toEuclideanLin u)‖ := norm_inner_le_norm _ _
      _ = ‖u‖ * ‖Wᴴ.toEuclideanLin u‖ := by rw [isometry_norm_eq W hW]
  nlinarith [norm_nonneg (Wᴴ.toEuclideanLin u), norm_nonneg u]

/-- Frobenius norm is sub-multiplicative under conjugation by an isometry
`W^* W = 1` (`iqpmain3.tex:151`). -/
theorem frobeniusNorm_isometry_conj_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m]
    (W : Matrix n m ℂ) (hW : Wᴴ * W = 1) (A : Matrix n n ℂ) :
    frobeniusNorm (Wᴴ * A * W) ≤ frobeniusNorm A := by
  classical
  have hcol : ∀ u : EuclideanSpace ℂ n, ‖Wᴴ.toEuclideanLin u‖ ^ 2 ≤ ‖u‖ ^ 2 := fun u ↦
    pow_le_pow_left₀ (norm_nonneg _) (isometry_conjTranspose_norm_le W hW u) 2
  have hstep1 : ∑ i : m, ∑ j : m, ‖(Wᴴ * A * W) i j‖ ^ 2 ≤
      ∑ k : n, ∑ j : m, ‖(A * W) k j‖ ^ 2 := by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := n))]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    let u : EuclideanSpace ℂ n := WithLp.toLp 2 fun k ↦ (A * W) k j
    have hu := hcol u
    have heq : ∀ i : m, (Wᴴ.toEuclideanLin u).ofLp i = (Wᴴ * A * W) i j := fun i ↦ by
      rw [Matrix.mul_assoc]
      rfl
    have hrhs : ‖u‖ ^ 2 = ∑ k : n, ‖(A * W) k j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    rw [EuclideanSpace.norm_sq_eq, hrhs] at hu
    simpa only [heq] using hu
  have hstep2 : ∑ k : n, ∑ j : m, ‖(A * W) k j‖ ^ 2 ≤
      ∑ k : n, ∑ l : n, ‖A k l‖ ^ 2 := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    let u : EuclideanSpace ℂ n := WithLp.toLp 2 fun l ↦ star (A k l)
    have hu := hcol u
    have hlhs : ‖Wᴴ.toEuclideanLin u‖ ^ 2 = ∑ j : m, ‖(A * W) k j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hconj : (Wᴴ.toEuclideanLin u).ofLp j = star ((A * W) k j) := by
        simp only [toEuclideanLin_ofLp, Matrix.mulVec, dotProduct,
          Matrix.conjTranspose_apply, Matrix.mul_apply, star_sum, star_mul', u]
        refine Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
      rw [hconj, norm_star]
    have hrhs : ‖u‖ ^ 2 = ∑ l : n, ‖A k l‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun l _ ↦ by simp [u]
    linarith
  exact Real.sqrt_le_sqrt (hstep1.trans hstep2)

/-- Operator norm is non-increasing under conjugation by an isometry `W^* W = 1`
(`iqpmain3.tex:151`). -/
theorem matrixOpNorm_isometry_conj_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (W : Matrix n m ℂ) (hW : Wᴴ * W = 1) (A : Matrix n n ℂ) :
    matrixOpNorm (Wᴴ * A * W) ≤ matrixOpNorm A := by
  rw [matrixOpNorm, matrixOpNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  have hcomp : (Wᴴ * A * W).toEuclideanLin v =
      Wᴴ.toEuclideanLin (A.toEuclideanLin (W.toEuclideanLin v)) := by
    ext i
    simp [Matrix.mulVec_mulVec]
  rw [LinearMap.coe_toContinuousLinearMap', hcomp]
  calc ‖Wᴴ.toEuclideanLin (A.toEuclideanLin (W.toEuclideanLin v))‖
      ≤ ‖A.toEuclideanLin (W.toEuclideanLin v)‖ := isometry_conjTranspose_norm_le W hW _
    _ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖W.toEuclideanLin v‖ :=
        A.toEuclideanLin.toContinuousLinearMap.le_opNorm _
    _ = ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖v‖ := by rw [isometry_norm_eq W hW]

/-- `‖A‖_F ≤ √N ‖A‖_{op}` for an `N × N` matrix (`iqpmain3.tex:152`). -/
theorem frobeniusNorm_le_sqrt_mul_matrixOpNorm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    frobeniusNorm A ≤ Real.sqrt (Fintype.card n : ℝ) * matrixOpNorm A := by
  have hsq : frobeniusNorm A ^ 2 ≤ (Fintype.card n : ℝ) * matrixOpNorm A ^ 2 := by
    rw [frobeniusNorm_sq, Finset.sum_comm]
    calc ∑ j : n, ∑ i : n, ‖A i j‖ ^ 2
        ≤ ∑ _j : n, matrixOpNorm A ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hcol : ∑ i : n, ‖A i j‖ ^ 2 = ‖A.toEuclideanLin (ket j)‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hv : (A.toEuclideanLin (ket j)).ofLp i = A i j := by
              simp [Matrix.mulVec, dotProduct, ket_apply]
            rw [hv]
          rw [hcol]
          have hle : ‖A.toEuclideanLin (ket j)‖ ≤ matrixOpNorm A * ‖ket j‖ :=
            A.toEuclideanLin.toContinuousLinearMap.le_opNorm (ket j)
          rw [norm_ket, mul_one] at hle
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = (Fintype.card n : ℝ) * matrixOpNorm A ^ 2 := by simp
  have h2 := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (frobeniusNorm_nonneg A), Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (matrixOpNorm_nonneg A)] at h2
  exact h2

/-- Frobenius norm of an orthogonal projection `P = U^* Π_F U` onto a subspace of
dimension `|F|` (`iqpmain3.tex:153`). -/
theorem frobeniusNorm_orthProj {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (F : Finset n) :
    frobeniusNorm ((U : Matrix n n ℂ)ᴴ * Matrix.diagonal (fun x ↦ if x ∈ F then (1 : ℂ) else 0) *
      (U : Matrix n n ℂ)) = Real.sqrt (#F : ℝ) := by
  let D : Matrix n n ℂ := Matrix.diagonal fun x ↦ if x ∈ F then (1 : ℂ) else 0
  have hU1 : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hU2 : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have hle1 : frobeniusNorm ((U : Matrix n n ℂ)ᴴ * D * (U : Matrix n n ℂ)) ≤ frobeniusNorm D :=
    frobeniusNorm_isometry_conj_le (U : Matrix n n ℂ) hU1 D
  have hle2 : frobeniusNorm D ≤ frobeniusNorm ((U : Matrix n n ℂ)ᴴ * D * (U : Matrix n n ℂ)) := by
    have heq : D = ((U : Matrix n n ℂ)ᴴ)ᴴ * ((U : Matrix n n ℂ)ᴴ * D * (U : Matrix n n ℂ)) *
        (U : Matrix n n ℂ)ᴴ := by
      simp only [Matrix.conjTranspose_conjTranspose]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU2, Matrix.one_mul, Matrix.mul_assoc, hU2,
        Matrix.mul_one]
    conv_lhs => rw [heq]
    exact frobeniusNorm_isometry_conj_le (U : Matrix n n ℂ)ᴴ (by simpa using hU2) _
  have hD : frobeniusNorm D = Real.sqrt (#F : ℝ) := by
    rw [frobeniusNorm]
    congr 1
    calc ∑ i : n, ∑ j : n, ‖D i j‖ ^ 2
        = ∑ i : n, if i ∈ F then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i]
          · simp only [D, Matrix.diagonal_apply_eq]
            split_ifs <;> norm_num
          · intro j _ hji
            simp [D, Matrix.diagonal_apply_ne _ (Ne.symm hji)]
          · simp
      _ = (#F : ℝ) := by simp
  exact le_antisymm (hle1.trans_eq hD) (hD.symm.trans_le hle2)

theorem matrixOpNorm_orthProj_le_one {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (F : Finset n) :
    matrixOpNorm ((U : Matrix n n ℂ)ᴴ * Matrix.diagonal (fun x ↦ if x ∈ F then (1 : ℂ) else 0) *
      (U : Matrix n n ℂ)) ≤ 1 := by
  let D : Matrix n n ℂ := Matrix.diagonal fun x ↦ if x ∈ F then (1 : ℂ) else 0
  have hU1 : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  refine (matrixOpNorm_isometry_conj_le (U : Matrix n n ℂ) hU1 D).trans ?_
  rw [matrixOpNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, LinearMap.coe_toContinuousLinearMap']
  have hsq : ‖D.toEuclideanLin v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hv : (D.toEuclideanLin v).ofLp i = if i ∈ F then v.ofLp i else 0 := by
      simp [D, Matrix.mulVec_diagonal]
    rw [hv]
    split_ifs
    · exact le_rfl
    · simp
  nlinarith [norm_nonneg (D.toEuclideanLin v), norm_nonneg v]

theorem matrixOpNorm_orthProj_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) {F : Finset n} (hF : F.Nonempty) :
    matrixOpNorm ((U : Matrix n n ℂ)ᴴ * Matrix.diagonal (fun x ↦ if x ∈ F then (1 : ℂ) else 0) *
      (U : Matrix n n ℂ)) = 1 := by
  refine le_antisymm (matrixOpNorm_orthProj_le_one U F) ?_
  obtain ⟨x, hx⟩ := hF
  let D : Matrix n n ℂ := Matrix.diagonal fun y ↦ if y ∈ F then (1 : ℂ) else 0
  let P : Matrix n n ℂ := (U : Matrix n n ℂ)ᴴ * D * (U : Matrix n n ℂ)
  let v : EuclideanSpace ℂ n := (U : Matrix n n ℂ)ᴴ.toEuclideanLin (ket x)
  have hU2 : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have hv_norm : ‖v‖ = 1 := by
    rw [isometry_norm_eq (U : Matrix n n ℂ)ᴴ (by simpa using hU2), norm_ket]
  have hPv : P.toEuclideanLin v = v := by
    ext i
    have hmul : P * (U : Matrix n n ℂ)ᴴ = (U : Matrix n n ℂ)ᴴ * D := by
      simp only [P, Matrix.mul_assoc, hU2, Matrix.mul_one]
    have hdiag : D.mulVec (ket x).ofLp = (ket x).ofLp := by
      funext y
      simp only [D, Matrix.mulVec_diagonal, ket_apply]
      by_cases h1 : y ∈ F <;> by_cases h2 : y = x <;> simp_all
    calc (P.toEuclideanLin v).ofLp i
        = (P.mulVec ((U : Matrix n n ℂ)ᴴ.mulVec (ket x).ofLp)) i := rfl
      _ = ((P * (U : Matrix n n ℂ)ᴴ).mulVec (ket x).ofLp) i := by
          rw [Matrix.mulVec_mulVec]
      _ = (((U : Matrix n n ℂ)ᴴ * D).mulVec (ket x).ofLp) i := by rw [hmul]
      _ = ((U : Matrix n n ℂ)ᴴ.mulVec (D.mulVec (ket x).ofLp)) i := by
          rw [← Matrix.mulVec_mulVec]
      _ = ((U : Matrix n n ℂ)ᴴ.mulVec (ket x).ofLp) i := by rw [hdiag]
      _ = v.ofLp i := rfl
  have hle : ‖P.toEuclideanLin v‖ ≤ matrixOpNorm P * ‖v‖ :=
    P.toEuclideanLin.toContinuousLinearMap.le_opNorm v
  rw [hPv, hv_norm, mul_one] at hle
  exact hle

/-! ## Section 2.4: IQP Circuits, IQP Oracle, and `BPP^IQP` -/

/-- The diagonal unitary operator `diag(d)` on `Qubits m` for unit-modulus phases `d`. -/
@[expose]
noncomputable def diagOp {m : ℕ} (d : BitString m → ℂ) (hd : ∀ x, ‖d x‖ = 1) :
    Qubits m ≃ₗᵢ[ℂ] Qubits m :=
  unitaryEquiv ⟨Matrix.diagonal d, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext x y
    rw [Matrix.mul_apply]
    have hterm : ∀ k : BitString m,
        (Matrix.diagonal d)ᴴ x k * Matrix.diagonal d k y =
          if k = x ∧ k = y then star (d x) * d x else 0 := by
      intro k
      rw [Matrix.conjTranspose_apply]
      by_cases hkx : k = x
      · subst hkx
        by_cases hky : k = y
        · subst hky
          simp
        · simp [hky]
      · simp [hkx]
    simp_rw [hterm]
    by_cases hxy : x = y
    · subst hxy
      simp only [and_self, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply_eq]
      have h1 : star (d x) * d x = ((‖d x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [h1, hd x]
      norm_num
    · simp only [Matrix.one_apply_ne hxy]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [ite_eq_right]
      rintro ⟨rfl, rfl⟩
      exact hxy rfl⟩

theorem diagOp_apply {m : ℕ} (d : BitString m → ℂ) (hd : ∀ x, ‖d x‖ = 1)
    (ψ : Qubits m) (x : BitString m) :
    (diagOp d hd ψ).ofLp x = d x * ψ.ofLp x := by
  simp [diagOp, unitaryEquiv_apply, Matrix.mulVec_diagonal]

/-- The final state `H^{\otimes m} D H^{\otimes m} |0^m⟩` of an IQP circuit with diagonal phase
function `d` (`iqpmain3.tex:159-164`). -/
@[expose]
noncomputable def iqpState {m : ℕ} (d : BitString m → ℂ) (hd : ∀ x, ‖d x‖ = 1) : Qubits m :=
  hadamardOp m (diagOp d hd (hadamardOp m (ket (zeroBits m))))

theorem norm_iqpState {m : ℕ} (d : BitString m → ℂ) (hd : ∀ x, ‖d x‖ = 1) :
    ‖iqpState d hd‖ = 1 := by
  simp only [iqpState, LinearIsometryEquiv.norm_map, norm_ket]

/-- Explicit amplitude of `iqpState d hd` at basis string `y`:
`⟨y | H^{\otimes m} D H^{\otimes m} | 0^m⟩ = (1 / 2^m) ∑_x (-1)^{x · y} d(x)`. -/
theorem iqpState_apply {m : ℕ} (d : BitString m → ℂ) (hd : ∀ x, ‖d x‖ = 1) (y : BitString m) :
    (iqpState d hd).ofLp y =
      ((2 : ℂ) ^ m)⁻¹ * ∑ x : BitString m, dotSign ℂ y x * d x := by
  have hfirst : ∀ x : BitString m,
      (hadamardOp m (ket (zeroBits m))).ofLp x = ((Real.sqrt ((2 : ℝ) ^ m))⁻¹ : ℝ) := by
    intro x
    rw [hadamardOp_apply, hadamardTransform]
    simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, dotSign_zeroBits_right, mul_one]
  rw [iqpState, hadamardOp_apply, hadamardTransform]
  simp only [diagOp_apply, hfirst]
  have hsq : ((Real.sqrt ((2 : ℝ) ^ m))⁻¹ : ℂ) * ((Real.sqrt ((2 : ℝ) ^ m))⁻¹ : ℂ) =
      ((2 : ℂ) ^ m)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have := congrArg (· * (dotSign ℂ y x * d x)) hsq
  simpa [mul_assoc, mul_left_comm, mul_comm] using this

/-- Born output distribution `PMF (BitString m)` of an IQP circuit (`iqpmain3.tex:164`). -/
@[expose]
noncomputable def iqpOutputPMF {m : ℕ} (d : BitString m → ℂ) (hd : ∀ x, ‖d x‖ = 1) :
    PMF (BitString m) :=
  measure (iqpState d hd) (norm_iqpState d hd)

/-- Acceptance probability of an IQP circuit with diagonal phases `d` and acceptance set `F`. -/
@[expose]
noncomputable def iqpAcceptProb {m : ℕ} (d : BitString m → ℂ) (hd : ∀ x, ‖d x‖ = 1)
    (F : Finset (BitString m)) : ℝ :=
  measureProb (iqpState d hd) F

theorem iqpAcceptProb_eq_sum {m : ℕ} (d : BitString m → ℂ) (hd : ∀ x, ‖d x‖ = 1)
    (F : Finset (BitString m)) :
    iqpAcceptProb d hd F = ∑ y ∈ F, ‖(iqpState d hd).ofLp y‖ ^ 2 :=
  rfl

theorem iqpAcceptProb_nonneg {m : ℕ} (d : BitString m → ℂ) (hd : ∀ x, ‖d x‖ = 1)
    (F : Finset (BitString m)) : 0 ≤ iqpAcceptProb d hd F :=
  measureProb_nonneg _ _

theorem iqpAcceptProb_le_one {m : ℕ} (d : BitString m → ℂ) (hd : ∀ x, ‖d x‖ = 1)
    (F : Finset (BitString m)) : iqpAcceptProb d hd F ≤ 1 := by
  calc iqpAcceptProb d hd F ≤ measureProb (iqpState d hd) Finset.univ :=
        measureProb_le_measureProb_univ _ _
    _ = ‖iqpState d hd‖ ^ 2 := measureProb_univ _
    _ = 1 := by rw [norm_iqpState]; norm_num

/-- Elementary commuting diagonal gates in an IQP circuit description (`iqpmain3.tex:159`). -/
inductive IQPGate where
  /-- Single-qubit Pauli `Z` gate on wire `i`. -/
  | z (i : ℕ)
  /-- Two-qubit controlled-`Z` gate on wires `i, j`. -/
  | cz (i j : ℕ)
  /-- Multi-controlled dyadic phase gate `diag(exp(2πi · num / 2^denomPow))` on `wires`. -/
  | phase (wires : List ℕ) (num denomPow : ℕ)
  /-- Diagonal phase-oracle gate querying oracle `O` on the bitstring read from `wires`. -/
  | oracleQuery (wires : List ℕ)
  deriving DecidableEq

/-- Concrete description `w` of an IQP circuit on `qubits` qubits (`iqpmain3.tex:159`). -/
@[ext]
structure IQPCircuitDesc where
  /-- Number of qubits `m`. -/
  qubits : ℕ
  /-- List of commuting diagonal gates comprising `D_w`. -/
  gates : List IQPGate
  deriving DecidableEq

/-- Read a qubit from `x : BitString m` at index `i` (defaulting to `false` if `i ≥ m`). -/
@[expose]
def readQubit {m : ℕ} (x : BitString m) (i : ℕ) : Bool :=
  if h : i < m then x ⟨i, h⟩ else false

/-- The phase factor of a single `IQPGate` on basis string `x` relative to oracle `O`. -/
@[expose]
noncomputable def IQPGate.phaseFactor (O : Set (List Bool)) {m : ℕ}
    (g : IQPGate) (x : BitString m) : ℂ := by
  classical
  exact match g with
  | .z i => if readQubit x i then -1 else 1
  | .cz i j => if readQubit x i && readQubit x j then -1 else 1
  | .phase wires num denomPow =>
    if wires.all (readQubit x) then
      Complex.exp (2 * Real.pi * Complex.I * (num : ℂ) / ((2 : ℂ) ^ denomPow))
    else 1
  | .oracleQuery wires =>
    (signVal (decide (wires.map (readQubit x) ∈ O)) : ℂ)

theorem IQPGate.norm_phaseFactor (O : Set (List Bool)) {m : ℕ}
    (g : IQPGate) (x : BitString m) : ‖g.phaseFactor O x‖ = 1 := by
  classical
  cases g with
  | z i =>
    simp only [IQPGate.phaseFactor]
    split_ifs <;> simp
  | cz i j =>
    simp only [IQPGate.phaseFactor]
    split_ifs <;> simp
  | phase wires num denomPow =>
    simp only [IQPGate.phaseFactor]
    split_ifs
    · have hexp : 2 * ↑Real.pi * Complex.I * (num : ℂ) / ((2 : ℂ) ^ denomPow) =
          (((2 * Real.pi * (num : ℝ) / ((2 : ℝ) ^ denomPow) : ℝ) : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [hexp, Complex.norm_exp_ofReal_mul_I]
    · simp
  | oracleQuery wires =>
    simp only [IQPGate.phaseFactor, Complex.norm_real, Real.norm_eq_abs, abs_signVal]

/-- The combined diagonal phase function `D_w` of an IQP circuit description `desc` relative to
oracle `O`. -/
@[expose]
noncomputable def IQPCircuitDesc.diagPhase (O : Set (List Bool)) (desc : IQPCircuitDesc)
    (x : BitString desc.qubits) : ℂ :=
  (desc.gates.map fun g ↦ g.phaseFactor O x).prod

theorem IQPCircuitDesc.norm_diagPhase (O : Set (List Bool)) (desc : IQPCircuitDesc)
    (x : BitString desc.qubits) : ‖desc.diagPhase O x‖ = 1 := by
  unfold IQPCircuitDesc.diagPhase
  induction desc.gates with
  | nil => simp
  | cons g gs ih =>
    rw [List.map_cons, List.prod_cons, norm_mul, IQPGate.norm_phaseFactor, one_mul]
    exact ih

/-- Born output distribution `PMF (BitString desc.qubits)` of an IQP circuit description `desc`
relative to oracle `O` (`iqpmain3.tex:164`). -/
@[expose]
noncomputable def IQPCircuitDesc.outputPMF (O : Set (List Bool)) (desc : IQPCircuitDesc) :
    PMF (BitString desc.qubits) :=
  iqpOutputPMF (desc.diagPhase O) (desc.norm_diagPhase O)

/-- Whether an IQP circuit description uses no external oracle queries. -/
@[expose]
def IQPCircuitDesc.IsOracleFree (desc : IQPCircuitDesc) : Prop :=
  ∀ g ∈ desc.gates, ∀ wires, g ≠ IQPGate.oracleQuery wires

theorem IQPCircuitDesc.diagPhase_congr_of_isOracleFree {O₁ O₂ : Set (List Bool)}
    {desc : IQPCircuitDesc} (hfree : desc.IsOracleFree) (x : BitString desc.qubits) :
    desc.diagPhase O₁ x = desc.diagPhase O₂ x := by
  unfold IQPCircuitDesc.diagPhase
  congr 1
  refine List.map_congr_left fun g hg ↦ ?_
  cases g with
  | z i => rfl
  | cz i j => rfl
  | phase ws k p => rfl
  | oracleQuery ws => exact absurd rfl (hfree _ hg ws)

/-- Tuple representation of `IQPGate` for canonical binary encoding. -/
@[expose]
def IQPGate.toTuple : IQPGate → (Bool × Bool) × (List ℕ × (ℕ × ℕ))
  | .z i => ((false, false), ([], (i, 0)))
  | .cz i j => ((false, true), ([], (i, j)))
  | .phase ws k p => ((true, false), (ws, (k, p)))
  | .oracleQuery ws => ((true, true), (ws, (0, 0)))

theorem IQPGate.toTuple_injective : Function.Injective IQPGate.toTuple := by
  intro a b h
  cases a <;> cases b <;> simp [IQPGate.toTuple] at h <;> simp_all

/-- Canonical binary encoding of `IQPGate`. -/
@[expose]
def encIQPGate : IQPGate ↪ List Bool :=
  ⟨fun g ↦ encPair (encPair encBool encBool)
      (encPair (encList encUnary) (encPair encUnary encUnary)) g.toTuple,
    (encPair _ _).injective.comp IQPGate.toTuple_injective⟩

/-- Canonical binary encoding of `IQPCircuitDesc` as a string `w ∈ {0, 1}^*`. -/
@[expose]
def encIQPCircuitDesc : IQPCircuitDesc ↪ List Bool :=
  ⟨fun d ↦ encPair encUnary (encList encIQPGate) (d.qubits, d.gates), by
    intro a b h
    have h' := (encPair encUnary (encList encIQPGate)).injective h
    exact IQPCircuitDesc.ext (congrArg Prod.fst h') (congrArg Prod.snd h')⟩

/-- The IQP sampling oracle `O_IQP^O` (`iqpmain3.tex:162-165`): given a binary encoding `w` of an
IQP circuit description `desc`, it returns a single sample `y ∈ {0, 1}^m` drawn from the output
distribution `desc.outputPMF O`. Invalid strings return `[]`. -/
@[expose]
noncomputable def iqpOracle (O : Set (List Bool)) :
    Unit × List Bool → StateT PUnit PMF (List Bool) := by
  classical
  exact fun q s ↦
    if h : ∃ desc : IQPCircuitDesc, encIQPCircuitDesc desc = q.2 then
      (h.choose.outputPMF O).map fun y ↦ (List.ofFn y, s)
    else
      PMF.pure ([], s)

theorem iqpOracle_encIQPCircuitDesc (O : Set (List Bool)) (desc : IQPCircuitDesc) (s : PUnit) :
    iqpOracle O ((), encIQPCircuitDesc desc) s =
      (desc.outputPMF O).map fun y ↦ (List.ofFn y, s) := by
  classical
  dsimp only [iqpOracle]
  split_ifs with hex
  · have hch : hex.choose = desc := encIQPCircuitDesc.injective hex.choose_spec
    rw [hch]
  · exact absurd ⟨desc, rfl⟩ hex

/-- The complexity class `(BPP^IQP)^O` relative to an oracle language `O : Set (List Bool)`
(`iqpmain3.tex:167-169`, `iqpmain3.tex:200-202`): languages decided with error `≤ 1/3` by a
uniform polynomial-time probabilistic Turing machine (`IsOraclePPTOn`) with access to the IQP
sampling oracle `iqpOracle O`. -/
@[expose]
def BPPWithIQPOracle (O : Set (List Bool)) {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ program : α → WordOracleComp Unit Bool,
    IsOraclePPTOn enc encBool program ∧
    ∀ a,
      (a ∈ L → (2 / 3 : ℝ) ≤
        ((ProbOracleComp.runWith (iqpOracle O) (program a) ()).map Prod.fst true).toReal) ∧
      (a ∉ L →
        ((ProbOracleComp.runWith (iqpOracle O) (program a) ()).map Prod.fst true).toReal ≤
          (1 / 3 : ℝ))}

/-- The unrelativized complexity class `BPP^IQP` (`iqpmain3.tex:167-169`), defined with no
external oracle (`O = ∅`, where oracle-free IQP circuits are identical across all `O`). -/
@[expose]
def BPPIQP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  BPPWithIQPOracle ∅ enc

/-- Extracting the pair of truth tables `(f, g)` at input length `n` from an oracle language
`O : Set (List Bool)` via `f(x) = decide (false :: x ∈ O)` and
`g(x) = decide (true :: x ∈ O)`. -/
@[expose]
noncomputable def oraclePairAt (O : Set (List Bool)) (n : ℕ) :
    (BitString n → Bool) × (BitString n → Bool) := by
  classical
  exact (fun x ↦ decide (false :: List.ofFn x ∈ O), fun x ↦ decide (true :: List.ofFn x ∈ O))

/-- The joint phase oracle `O_{f,g}` (`introduction3d.tex:37-41`) encoded on `BitString (n + 1)`
where bit `0` selects `f` (`false`) or `g` (`true`) and bits `1, …, n` hold `x ∈ {0, 1}^n`. -/
@[expose]
def jointOraclePhase {n : ℕ} (f g : BitString n → Bool) (bx : BitString (n + 1)) : ℂ :=
  if bx 0 = false then (signVal (f (Fin.tail bx)) : ℂ) else (signVal (g (Fin.tail bx)) : ℂ)

theorem norm_jointOraclePhase {n : ℕ} (f g : BitString n → Bool) (bx : BitString (n + 1)) :
    ‖jointOraclePhase f g bx‖ = 1 := by
  unfold jointOraclePhase
  split_ifs <;> simp [abs_signVal]

theorem oracleQuery_range_eq_jointOraclePhase (O : Set (List Bool)) (n : ℕ)
    (bx : BitString (n + 1)) :
    (IQPGate.oracleQuery (List.range (n + 1))).phaseFactor O bx =
      jointOraclePhase (oraclePairAt O n).1 (oraclePairAt O n).2 bx := by
  classical
  have hmap : (List.range (n + 1)).map (readQubit bx) =
      bx 0 :: List.ofFn (Fin.tail bx) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      have hi : i < n + 1 := by simpa using h1
      simp only [readQubit, hi, ↓reduceDIte]
      cases i with
      | zero => rfl
      | succ j =>
        simp only [List.getElem_cons_succ, List.getElem_ofFn, Fin.tail]
        rfl
  simp only [IQPGate.phaseFactor, hmap, jointOraclePhase, oraclePairAt]
  cases h0 : bx 0 <;> simp

/-! ## Semantic API Projection Lemmas -/

theorem hammingWeight_eq_card {n : ℕ} (x : BitString n) :
    hammingWeight x = (Finset.univ.filter fun i : Fin n ↦ x i = true).card := rfl

theorem dotNat_eq_sum {n : ℕ} (x y : BitString n) :
    dotNat x y = ∑ i : Fin n, (x i && y i).toNat := rfl

theorem dotBool_eq_decide {n : ℕ} (x y : BitString n) :
    dotBool x y = ((Finset.univ.filter fun i : Fin n ↦ x i && y i).card % 2 == 1) := rfl

theorem dotSign_eq_neg_one_pow (R : Type*) [CommRing R] {n : ℕ} (x y : BitString n) :
    dotSign R x y = (-1 : R) ^ dotNat x y := rfl

theorem zeroBits_apply {n : ℕ} (i : Fin n) : zeroBits n i = false := rfl

theorem hadamardTransform_apply {n : ℕ} (f : BitString n → ℂ) (x : BitString n) :
    hadamardTransform f x =
      ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) * ∑ y : BitString n, dotSign ℂ x y * f y := rfl

theorem hadamardTransformReal_apply {n : ℕ} (f : BitString n → ℝ) (x : BitString n) :
    hadamardTransformReal f x =
      (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ y : BitString n, dotSign ℝ x y * f y := rfl

theorem hadamardMatrixN_apply (n : ℕ) (x y : BitString n) :
    hadamardMatrixN n x y = ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) * dotSign ℂ x y := rfl

theorem forrelationReal_eq_sum {n : ℕ} (f g : BitString n → ℝ) :
    forrelationReal f g =
      (Real.sqrt ((2 : ℝ) ^ (3 * n)))⁻¹ *
        ∑ x : BitString n, ∑ y : BitString n, dotSign ℝ x y * f x * g y := rfl

theorem forrelation_eq_forrelationReal {n : ℕ} (f g : BitString n → Bool) :
    forrelation f g = forrelationReal (fun x ↦ signVal (f x)) (fun y ↦ signVal (g y)) := rfl

theorem forrelationOddReal_eq_sum {n : ℕ} (f g : BitString n → ℝ) :
    forrelationOddReal f g =
      (Real.sqrt ((2 : ℝ) ^ (3 * n)))⁻¹ *
        ∑ x : BitString n,
          ∑ y ∈ Finset.univ.filter (fun y : BitString n ↦ Odd (hammingWeight (x + y))),
            dotSign ℝ x y * f x * g y := rfl

theorem forrelationEvenReal_eq_sum {n : ℕ} (f g : BitString n → ℝ) :
    forrelationEvenReal f g =
      (Real.sqrt ((2 : ℝ) ^ (3 * n)))⁻¹ *
        ∑ x : BitString n,
          ∑ y ∈ Finset.univ.filter (fun y : BitString n ↦ Even (hammingWeight (x + y))),
            dotSign ℝ x y * f x * g y := rfl

theorem forrelationOdd_eq_real {n : ℕ} (f g : BitString n → Bool) :
    forrelationOdd f g = forrelationOddReal (fun x ↦ signVal (f x)) (fun y ↦ signVal (g y)) := rfl

theorem forrelationEven_eq_real {n : ℕ} (f g : BitString n → Bool) :
    forrelationEven f g =
      forrelationEvenReal (fun x ↦ signVal (f x)) (fun y ↦ signVal (g y)) := rfl

theorem fourierGrowth_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℓ : ℕ) (p : (ι → Bool) → ℝ) :
    fourierGrowth ℓ p =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card = ℓ), |fourierCoeff p S| := rfl

theorem fourierL1_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (p : (ι → Bool) → ℝ) :
    fourierL1 p = ∑ S : Finset ι, |fourierCoeff p S| := rfl

theorem Restriction.mem_freeSet_iff {ι : Type*} [Fintype ι]
    (ρ : Restriction ι) (i : ι) : i ∈ ρ.freeSet ↔ (ρ i).isNone = true := by
  simp [Restriction.freeSet]

theorem Restriction.fixedBits_apply {ι : Type*} (ρ : Restriction ι) (i : ι) :
    ρ.fixedBits i = (ρ i).getD false := rfl

theorem restrictFun_apply {ι : Type*} (p : (ι → Bool) → ℝ) (ρ : Restriction ι) (x : ι → Bool) :
    restrictFun p ρ x = p (ρ.apply x) := rfl

theorem frobeniusNorm_eq_sqrt {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusNorm A = Real.sqrt (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2) := rfl

theorem iqpOutputPMF_apply {m : ℕ} (phase : BitString m → ℂ) (hphase : ∀ x, ‖phase x‖ = 1)
    (y : BitString m) :
    iqpOutputPMF phase hphase y = ENNReal.ofReal (‖(iqpState phase hphase).ofLp y‖ ^ 2) := rfl

theorem readQubit_apply {m : ℕ} (x : BitString m) (i : ℕ) :
    readQubit x i = if h : i < m then x ⟨i, h⟩ else false := rfl

theorem IQPGate.phaseFactor_cz {m : ℕ} (O : Set (List Bool)) (x : BitString m) (i j : ℕ) :
    (IQPGate.cz i j).phaseFactor O x = if readQubit x i && readQubit x j then (-1 : ℂ) else 1 := rfl

theorem IQPGate.phaseFactor_oracleQuery {m : ℕ} (O : Set (List Bool)) (x : BitString m)
    (ws : List ℕ) :
    (IQPGate.oracleQuery ws).phaseFactor O x =
      (signVal (@decide (ws.map (readQubit x) ∈ O) (Classical.propDecidable _)) : ℂ) := by
  classical rfl

theorem IQPCircuitDesc.diagPhase_apply (d : IQPCircuitDesc) (O : Set (List Bool))
    (x : BitString d.qubits) :
    d.diagPhase O x = (d.gates.map fun g ↦ g.phaseFactor O x).prod := rfl

theorem IQPCircuitDesc.outputPMF_eq (d : IQPCircuitDesc) (O : Set (List Bool)) :
    d.outputPMF O = iqpOutputPMF (d.diagPhase O) (d.norm_diagPhase O) := rfl

theorem encIQPGate_cz (i j : ℕ) :
    encIQPGate (IQPGate.cz i j) =
      encPair (encPair encBool encBool)
        (encPair (encList encUnary) (encPair encUnary encUnary))
        ((false, true), ([], (i, j))) := rfl

theorem encIQPGate_oracleQuery (ws : List ℕ) :
    encIQPGate (IQPGate.oracleQuery ws) =
      encPair (encPair encBool encBool)
        (encPair (encList encUnary) (encPair encUnary encUnary))
        ((true, true), (ws, (0, 0))) := rfl

theorem encIQPCircuitDesc_apply (d : IQPCircuitDesc) :
    encIQPCircuitDesc d = encPair encUnary (encList encIQPGate) (d.qubits, d.gates) := rfl

theorem oraclePairAt_fst_eq_true (O : Set (List Bool)) {n : ℕ} (x : BitString n) :
    (oraclePairAt O n).1 x = true ↔ false :: List.ofFn x ∈ O := by
  classical simp [oraclePairAt]

theorem oraclePairAt_snd_eq_true (O : Set (List Bool)) {n : ℕ} (x : BitString n) :
    (oraclePairAt O n).2 x = true ↔ true :: List.ofFn x ∈ O := by
  classical simp [oraclePairAt]

theorem oraclePairAt_fst (O : Set (List Bool)) {n : ℕ} (x : BitString n) :
    (oraclePairAt O n).1 x = @decide (false :: List.ofFn x ∈ O) (Classical.propDecidable _) := by
  classical simp [oraclePairAt]

theorem oraclePairAt_snd (O : Set (List Bool)) {n : ℕ} (x : BitString n) :
    (oraclePairAt O n).2 x = @decide (true :: List.ofFn x ∈ O) (Classical.propDecidable _) := by
  classical simp [oraclePairAt]

theorem jointOraclePhase_apply {n : ℕ} (f g : BitString n → Bool) (bx : BitString (n + 1)) :
    jointOraclePhase f g bx =
      if bx 0 = false then (signVal (f (Fin.tail bx)) : ℂ) else (signVal (g (Fin.tail bx)) : ℂ) :=
  rfl

end Papers.arxiv_2604_15248
