module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiran Adhikari, "Certified Fidelity
   Susceptibility from Classical Shadows", arXiv:2608.24732, https://arxiv.org/abs/2608.24732.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Finset.Median
public import CslibFrontier.Foundations.Quantum.Pauli
public import Papers.arxiv_2608_24732.CertifiedBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Local Pauli Classical Shadows and Probabilistic Certification

This module formalizes Section 4.1, Theorem 5 (`thm:certified-shadow-bound`, probabilistic
statement), and Appendix C (`sec:classical_shadows`) of Kiran Adhikari, *Certified Fidelity
Susceptibility from Classical Shadows* (`arXiv:2608.24732`).

## Main definitions

* `PauliBasis`, `PauliLabel`, `pauliY`, `pauliMatrix`, `pauliLabelMatrix`: single-qubit Pauli
  operators extending `Cslib.Quantum.pauliX` and `Cslib.Quantum.pauliZ`.
* `tensorProd`, `pauliTensor`, `pauliWeight`: `N`-qubit tensor-product operators and Pauli
  strings with Hamming weight `w`.
* `localPauliProj`, `localPauliSnapshot`, `localPauliProb`: the local-Pauli measurement
  projectors, classical-shadow snapshots `ρ̂ = ⊗_j (1/2)(I + 3 μ_j P_j)` (Eq. (C3)), and Born-rule
  sampling distribution.
* `groupMean`, `medianOfMeansEst`, `prodProb`: the median-of-means estimator built on
  `Cslib.median` (Eq. (C4)) over `K` groups of `m` i.i.d. snapshots.

## Main results

* `localPauliProb_nonneg`, `sum_localPauliProb_eq_one`: Born-rule distribution validity for any
  density matrix `ρ`.
* `localPauliSnapshot_unbiased`, `localPauliEstimator_unbiased`: unbiasedness `E[ρ̂] = ρ` and
  `E[Tr(O ρ̂)] = Tr(O ρ)` (Eq. (22) and Appendix C).
* `localPauliSecondMoment_pauliTensor`: exact Pauli-string shadow norm `‖P‖_shadow² = 3^w`.
* `localPauliSecondMoment_local_observable`: local-observable shadow-norm bound
  `E[‖Tr(O ρ̂)‖²] ≤ 4^w ‖O‖_∞²` (Appendix C).
* `medianOfMeans_simultaneous_prob_ge`: simultaneous median-of-means estimation guarantee
  with `N_sh = K m = O((ν_max / η²) log(2M / δ))` shots (Eq. (23)–(24) and Eq. (C1)).
* `certified_shadow_bound_prob`: end-to-end probabilistic Theorem 5 (`thm:certified-shadow-bound`)
  and Algorithm 1 guarantee with confidence at least `1 - δ`.
-/

public section

namespace Papers.arxiv_2608_24732

open Matrix
open scoped InnerProductSpace BigOperators Matrix.Norms.L2Operator ComplexOrder

section SingleQubitPauli

/-- Single-qubit Pauli measurement basis `{X, Y, Z}`. -/
inductive PauliBasis : Type
  | X
  | Y
  | Z
  deriving DecidableEq

/-- Single-qubit Pauli operator label `{I, X, Y, Z}`. -/
inductive PauliLabel : Type
  | I
  | X
  | Y
  | Z
  deriving DecidableEq

/-- Finite enumeration of `PauliBasis`. -/
instance instFintypePauliBasis : Fintype PauliBasis :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun i => match i with | 0 => .X | 1 => .Y | 2 => .Z
      invFun := fun b => match b with | .X => 0 | .Y => 1 | .Z => 2
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun b => by cases b <;> rfl }

/-- Finite enumeration of `PauliLabel`. -/
instance instFintypePauliLabel : Fintype PauliLabel :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun i => match i with | 0 => .I | 1 => .X | 2 => .Y | 3 => .Z
      invFun := fun l => match l with | .I => 0 | .X => 1 | .Y => 2 | .Z => 3
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun l => by cases l <;> rfl }

/-- Cardinality of `PauliBasis` is `3`. -/
@[simp] theorem card_pauliBasis : Fintype.card PauliBasis = 3 := by rfl

/-- Cardinality of `PauliLabel` is `4`. -/
@[simp] theorem card_pauliLabel : Fintype.card PauliLabel = 4 := by rfl

/-- Embed a measurement basis `{X, Y, Z}` into `{I, X, Y, Z}`. -/
def PauliBasis.toLabel : PauliBasis → PauliLabel
  | .X => .X
  | .Y => .Y
  | .Z => .Z

/-- Single-qubit Pauli-`Y` matrix `[[0, -i], [i, 0]]` on `Bool`. -/
def pauliY : Matrix Bool Bool ℂ :=
  Matrix.of fun b c => if b = !c then (if b then Complex.I else -Complex.I) else 0

/-- Single-qubit Pauli matrix for `p ∈ {X, Y, Z}`, reusing `Cslib.Quantum.pauliX` and
`Cslib.Quantum.pauliZ`. -/
noncomputable def pauliMatrix : PauliBasis → Matrix Bool Bool ℂ
  | .X => Cslib.Quantum.pauliX
  | .Y => pauliY
  | .Z => Cslib.Quantum.pauliZ

/-- Single-qubit Pauli operator for `l ∈ {I, X, Y, Z}`. -/
noncomputable def pauliLabelMatrix : PauliLabel → Matrix Bool Bool ℂ
  | .I => 1
  | .X => Cslib.Quantum.pauliX
  | .Y => pauliY
  | .Z => Cslib.Quantum.pauliZ

/-- Measurement sign `μ ∈ {+1, -1}` encoded by `Bool` (`false ↦ +1`, `true ↦ -1`). -/
def pauliSign (μ : Bool) : ℝ :=
  if μ then -1 else 1

/-- Single-qubit Pauli eigenprojector `Π_{P, μ} = (1 / 2)(I + μ P)`. -/
noncomputable def pauliProj (p : PauliBasis) (μ : Bool) : Matrix Bool Bool ℂ :=
  (2⁻¹ : ℂ) • (1 + (pauliSign μ : ℂ) • pauliMatrix p)

/-- Single-qubit local-Pauli shadow snapshot factor `(1 / 2)(I + 3 μ P)` (Eq. (C3)). -/
noncomputable def snapshotFactor (p : PauliBasis) (μ : Bool) : Matrix Bool Bool ℂ :=
  (2⁻¹ : ℂ) • (1 + ((3 * pauliSign μ : ℝ) : ℂ) • pauliMatrix p)

/-- Normalized eigenvector of `pauliMatrix p` with eigenvalue `pauliSign μ`. -/
noncomputable def pauliEigenket (p : PauliBasis) (μ : Bool) : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b =>
    match p, μ, b with
    | .Z, false, false => 1
    | .Z, false, true => 0
    | .Z, true, false => 0
    | .Z, true, true => 1
    | .X, false, _ => ((Real.sqrt 2)⁻¹ : ℂ)
    | .X, true, false => ((Real.sqrt 2)⁻¹ : ℂ)
    | .X, true, true => -((Real.sqrt 2)⁻¹ : ℂ)
    | .Y, false, false => ((Real.sqrt 2)⁻¹ : ℂ)
    | .Y, false, true => Complex.I * ((Real.sqrt 2)⁻¹ : ℂ)
    | .Y, true, false => ((Real.sqrt 2)⁻¹ : ℂ)
    | .Y, true, true => -(Complex.I * ((Real.sqrt 2)⁻¹ : ℂ))

private lemma sq_inv_sqrt_two_complex :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
  rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Each single-qubit eigenprojector `Π_{P, μ}` is the pure state of `pauliEigenket p μ`. -/
theorem pauliProj_eq_pureState (p : PauliBasis) (μ : Bool) :
    pauliProj p μ = Cslib.Quantum.pureState (pauliEigenket p μ) := by
  have h2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2⁻¹ : ℂ) := by
    rw [sq]; exact_mod_cast sq_inv_sqrt_two_complex
  ext b c
  cases p with
  | Z =>
    cases μ <;> cases b <;> cases c <;>
      (simp only [pauliProj, pauliMatrix, pauliSign, pauliEigenket,
        Cslib.Quantum.pureState_apply, Cslib.Quantum.pauliZ_apply,
        Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, smul_eq_mul,
        Complex.star_def, map_one, map_zero, Complex.ofReal_neg, Complex.ofReal_one]
       ring)
  | X =>
    cases μ <;> cases b <;> cases c <;>
      (simp only [pauliProj, pauliMatrix, pauliSign, pauliEigenket,
        Cslib.Quantum.pureState_apply, Cslib.Quantum.pauliX_apply,
        Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
        Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, ↓reduceIte,
        smul_eq_mul, Complex.star_def, map_neg, map_inv₀, Complex.conj_ofReal,
        Complex.ofReal_neg, Complex.ofReal_one]
       ring_nf
       simp only [h2]
       ring)
  | Y =>
    cases μ <;> cases b <;> cases c <;>
      (simp only [pauliProj, pauliMatrix, pauliSign, pauliY, pauliEigenket,
        Cslib.Quantum.pureState_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.of_apply, Bool.false_eq_true, Bool.true_eq_false,
        Bool.not_false, Bool.not_true, ↓reduceIte, smul_eq_mul,
        Complex.star_def, map_neg, map_mul, map_inv₀, Complex.conj_I,
        Complex.conj_ofReal, Complex.ofReal_neg, Complex.ofReal_one]
       ring_nf
       simp only [h2, Complex.I_sq]
       ring)

/-- Single-qubit projectors sum to identity for each basis `p`. -/
theorem sum_pauliProj (p : PauliBasis) : ∑ μ : Bool, pauliProj p μ = 1 := by
  ext b c
  rw [Fintype.sum_bool]
  cases p <;> cases b <;> cases c <;>
    (simp only [pauliProj, pauliMatrix, pauliSign, pauliY,
      Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, ↓reduceIte,
      smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_one]
     ring)

/-- Trace orthogonality of single-qubit Pauli labels:
`Tr(P_l * P_{l'}) = 2` if `l = l'` else `0`. -/
theorem trace_pauliLabelMatrix_mul (l l' : PauliLabel) :
    (pauliLabelMatrix l * pauliLabelMatrix l').trace = if l = l' then 2 else 0 := by
  cases l <;> cases l' <;>
    (simp only [pauliLabelMatrix, pauliY, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fintype.sum_bool, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply,
      Matrix.one_apply, Matrix.of_apply, Bool.false_eq_true, Bool.true_eq_false,
      Bool.not_false, Bool.not_true, ↓reduceIte, reduceCtorEq, mul_neg, neg_mul,
      Complex.I_mul_I]
     ring)

/-- Single-qubit Pauli matrices are Hermitian. -/
theorem isHermitian_pauliLabelMatrix (l : PauliLabel) : (pauliLabelMatrix l).IsHermitian := by
  ext b c
  cases l <;> cases b <;> cases c <;>
    simp only [pauliLabelMatrix, pauliY, Matrix.conjTranspose_apply,
      Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply, Matrix.one_apply, Matrix.of_apply,
      Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, ↓reduceIte,
      Complex.star_def, map_neg, map_zero, map_one, Complex.conj_I, neg_neg]

/-- Single-qubit trace against snapshot factor:
`Tr(P_l * snapshotFactor p μ)` is `1` for `l = I`, `3 μ` for `l = p.toLabel`, and `0` otherwise. -/
theorem trace_pauliLabelMatrix_mul_snapshotFactor (l : PauliLabel) (p : PauliBasis) (μ : Bool) :
    (pauliLabelMatrix l * snapshotFactor p μ).trace =
      if l = .I then 1 else if l = p.toLabel then ((3 * pauliSign μ : ℝ) : ℂ) else 0 := by
  cases l <;> cases p <;> cases μ <;>
    simp only [pauliLabelMatrix, snapshotFactor, pauliMatrix, pauliSign, pauliY,
      PauliBasis.toLabel, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_bool,
      Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.of_apply, Bool.false_eq_true, Bool.true_eq_false,
      Bool.not_false, Bool.not_true, ↓reduceIte, reduceCtorEq, smul_eq_mul] <;>
    ring_nf <;>
    simp only [Complex.I_sq] <;>
    ring

/-- Single-qubit unbiasedness of the local Pauli classical-shadow channel on every Pauli label. -/
theorem singleQubit_shadow_unbiased (l : PauliLabel) :
    ∑ p : PauliBasis, ∑ μ : Bool,
      ((3⁻¹ : ℂ) * (pauliLabelMatrix l * pauliProj p μ).trace) • snapshotFactor p μ =
      pauliLabelMatrix l := by
  ext b c
  have hsumP : ∀ f : PauliBasis → ℂ, ∑ p : PauliBasis, f p = f .X + f .Y + f .Z := by
    intro f
    rw [show (Finset.univ : Finset PauliBasis) = {.X, .Y, .Z} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
      or_self, not_false_eq_true, Finset.sum_singleton]
    ring
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hsumP]
  simp only [Fintype.sum_bool]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  cases l <;> cases b <;> cases c <;>
    (simp only [pauliLabelMatrix, pauliProj, snapshotFactor, pauliMatrix, pauliSign, pauliY,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_bool,
      Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.of_apply, Bool.false_eq_true, Bool.true_eq_false,
      Bool.not_false, Bool.not_true, ↓reduceIte, smul_eq_mul,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
     ring_nf
     first | done | simp only [hI3, neg_neg])

/-- Single-qubit Pauli basis expansion of any `2 × 2` complex matrix. -/
theorem singleQubit_pauli_expansion (A : Matrix Bool Bool ℂ) :
    (2⁻¹ : ℂ) • ∑ l : PauliLabel, (pauliLabelMatrix l * A).trace • pauliLabelMatrix l = A := by
  have hsumL : ∀ f : PauliLabel → ℂ, ∑ l : PauliLabel, f l = f .I + f .X + f .Y + f .Z := by
    intro f
    rw [show (Finset.univ : Finset PauliLabel) = {.I, .X, .Y, .Z} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
      or_self, not_false_eq_true, Finset.sum_singleton]
    ring
  ext b c
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [hsumL]
  cases b <;> cases c <;>
    simp only [pauliLabelMatrix, pauliY, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fintype.sum_bool, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply,
      Matrix.one_apply, Matrix.of_apply, Bool.false_eq_true, Bool.true_eq_false,
      Bool.not_false, Bool.not_true, ↓reduceIte] <;>
    ring_nf <;>
    simp only [Complex.I_sq] <;>
    ring

end SingleQubitPauli

section MultiQubitShadows

/-- `N`-qubit tensor product of single-qubit matrices `A : Fin N → Matrix Bool Bool ℂ`. -/
def tensorProd {N : ℕ} (A : Fin N → Matrix Bool Bool ℂ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun y z => ∏ j : Fin N, A j (y j) (z j)

/-- `N`-qubit Pauli string `⊗_j P_{s j}`. -/
noncomputable def pauliTensor {N : ℕ} (s : Fin N → PauliLabel) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  tensorProd fun j => pauliLabelMatrix (s j)

/-- Hamming weight `w(s) = #{j | s j ≠ I}` of an `N`-qubit Pauli string. -/
def pauliWeight {N : ℕ} (s : Fin N → PauliLabel) : ℕ :=
  (Finset.univ.filter fun j : Fin N => s j ≠ .I).card

/-- Every `N`-qubit Pauli string `P_s` is Hermitian. -/
theorem isHermitian_pauliTensor {N : ℕ} (s : Fin N → PauliLabel) :
    (pauliTensor s).IsHermitian := by
  ext y z
  simp only [Matrix.conjTranspose_apply, pauliTensor, tensorProd, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact congrFun (congrFun (isHermitian_pauliLabelMatrix (s j)).eq (y j)) (z j)

/-- `N`-qubit local-Pauli measurement projector `Π_{p, μ} = ⊗_j Π_{p_j, μ_j}`. -/
noncomputable def localPauliProj {N : ℕ} (p : Fin N → PauliBasis) (μ : Fin N → Bool) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  tensorProd fun j => pauliProj (p j) (μ j)

/-- `N`-qubit local-Pauli classical-shadow snapshot `ρ̂(p, μ) = ⊗_j (1/2)(I + 3 μ_j P_{p_j})`
(Eq. (C3)). -/
noncomputable def localPauliSnapshot {N : ℕ} (p : Fin N → PauliBasis) (μ : Fin N → Bool) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  tensorProd fun j => snapshotFactor (p j) (μ j)

/-- Born-rule probability `Pr(p, μ) = 3⁻ᴺ Re Tr(ρ Π_{p, μ})` of sampling snapshot `(p, μ)`. -/
noncomputable def localPauliProb {N : ℕ} (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (p : Fin N → PauliBasis) (μ : Fin N → Bool) : ℝ :=
  (3⁻¹ : ℝ) ^ N * (ρ * localPauliProj p μ).trace.re

/-- Entrywise formula for `tensorProd`. -/
@[simp] theorem tensorProd_apply {N : ℕ} (A : Fin N → Matrix Bool Bool ℂ) (y z : Fin N → Bool) :
    tensorProd A y z = ∏ j : Fin N, A j (y j) (z j) := by rfl

/-- Tensor product of identities is the identity matrix. -/
theorem tensorProd_one (N : ℕ) :
    tensorProd (fun _ : Fin N => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext y z
  simp only [tensorProd_apply, Matrix.one_apply]
  by_cases h : y = z
  · subst h
    simp only [↓reduceIte, Finset.prod_const_one]
  · simp only [h, ↓reduceIte]
    have hex : ∃ j : Fin N, y j ≠ z j := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp only [hj, ↓reduceIte])

/-- Matrix multiplication distributes over `tensorProd`. -/
theorem tensorProd_mul {N : ℕ} (A B : Fin N → Matrix Bool Bool ℂ) :
    tensorProd A * tensorProd B = tensorProd fun j => A j * B j := by
  ext y z
  simp only [Matrix.mul_apply, tensorProd_apply]
  have h := Fintype.prod_sum fun j (b : Bool) => A j (y j) b * B j b (z j)
  rw [h]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib]

/-- Trace of `tensorProd` is the product of single-qubit traces. -/
theorem trace_tensorProd {N : ℕ} (A : Fin N → Matrix Bool Bool ℂ) :
    (tensorProd A).trace = ∏ j : Fin N, (A j).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, tensorProd_apply]
  exact (Fintype.prod_sum fun j (b : Bool) => A j b b).symm

/-- `tensorProd` of rank-one pure states is a rank-one pure state. -/
theorem tensorProd_pureState {N : ℕ} (v : Fin N → EuclideanSpace ℂ Bool) :
    tensorProd (fun j => Cslib.Quantum.pureState (v j)) =
      Cslib.Quantum.pureState (WithLp.toLp 2 fun y : Fin N → Bool => ∏ j, (v j).ofLp (y j)) := by
  ext y z
  simp only [tensorProd_apply, Cslib.Quantum.pureState_apply, star_prod, Finset.prod_mul_distrib]

/-- Each `localPauliProj p μ` is a rank-one pure state projector. -/
theorem localPauliProj_eq_pureState {N : ℕ} (p : Fin N → PauliBasis) (μ : Fin N → Bool) :
    localPauliProj p μ =
      Cslib.Quantum.pureState
        (WithLp.toLp 2 fun y : Fin N → Bool => ∏ j, (pauliEigenket (p j) (μ j)).ofLp (y j)) := by
  unfold localPauliProj
  simp_rw [pauliProj_eq_pureState]
  exact tensorProd_pureState _

/-- Summing `localPauliProj p μ` over all outcomes `μ` gives the identity matrix. -/
theorem sum_localPauliProj {N : ℕ} (p : Fin N → PauliBasis) :
    ∑ μ : Fin N → Bool, localPauliProj p μ = 1 := by
  ext y z
  simp only [Matrix.sum_apply, localPauliProj, tensorProd_apply]
  have h := (Fintype.prod_sum fun j (b : Bool) => pauliProj (p j) b (y j) (z j)).symm
  rw [h]
  have h1 : ∀ j : Fin N, ∑ b : Bool, pauliProj (p j) b (y j) (z j) =
      (1 : Matrix Bool Bool ℂ) (y j) (z j) := fun j => by
    rw [← Matrix.sum_apply, sum_pauliProj]
  simp_rw [h1]
  change tensorProd (fun _ : Fin N => (1 : Matrix Bool Bool ℂ)) y z = _
  rw [tensorProd_one]

/-- Nonnegativity of Born-rule snapshot probabilities for any positive semidefinite `ρ`. -/
theorem localPauliProb_nonneg {N : ℕ} {ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (hρ : ρ.PosSemidef) (p : Fin N → PauliBasis) (μ : Fin N → Bool) :
    0 ≤ localPauliProb ρ p μ := by
  unfold localPauliProb
  refine mul_nonneg (by positivity) ?_
  rw [localPauliProj_eq_pureState, Matrix.trace_mul_comm, trace_pureState_mul]
  let ψ : EuclideanSpace ℂ (Fin N → Bool) :=
    WithLp.toLp 2 fun y => ∏ j, (pauliEigenket (p j) (μ j)).ofLp (y j)
  have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).2 ψ.ofLp
  have hinner : ⟪ψ, toEuclideanCLM (𝕜 := ℂ) ρ ψ⟫_ℂ = star ψ.ofLp ⬝ᵥ ρ *ᵥ ψ.ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.ofLp_toEuclideanCLM, dotProduct,
      Pi.star_apply, starRingEnd_apply]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hinner]
  exact (Complex.nonneg_iff.mp hq).1

/-- Summing Born-rule snapshot probabilities over outcomes `μ` gives `3⁻ᴺ` for each basis `p`. -/
theorem sum_localPauliProb_outcomes {N : ℕ} {ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (htr : ρ.trace = 1) (p : Fin N → PauliBasis) :
    ∑ μ : Fin N → Bool, localPauliProb ρ p μ = (3⁻¹ : ℝ) ^ N := by
  unfold localPauliProb
  rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum,
    sum_localPauliProj, Matrix.mul_one, htr, Complex.one_re, mul_one]

/-- Born-rule snapshot probabilities sum to `1` for any trace-one matrix `ρ`. -/
theorem sum_localPauliProb_eq_one {N : ℕ} {ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (htr : ρ.trace = 1) :
    ∑ p : Fin N → PauliBasis, ∑ μ : Fin N → Bool, localPauliProb ρ p μ = 1 := by
  simp_rw [sum_localPauliProb_outcomes htr]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, card_pauliBasis,
    Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
  exact mul_inv_cancel₀ (pow_ne_zero N (by norm_num : (3 : ℝ) ≠ 0))

/-- `N`-qubit Pauli basis expansion of an arbitrary `2^N × 2^N` matrix. -/
theorem pauliTensor_expansion {N : ℕ} (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    ((2⁻¹ : ℂ) ^ N) • ∑ s : Fin N → PauliLabel, (pauliTensor s * A).trace • pauliTensor s = A := by
  ext y z
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, pauliTensor, tensorProd_apply,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hstep : ∑ s : Fin N → PauliLabel,
        (∑ u : Fin N → Bool, ∑ v : Fin N → Bool,
          (∏ j, pauliLabelMatrix (s j) (u j) (v j)) * A v u) *
        (∏ j, pauliLabelMatrix (s j) (y j) (z j)) =
      ∑ u : Fin N → Bool, ∑ v : Fin N → Bool, A v u *
        ∏ j : Fin N, ∑ l : PauliLabel,
          pauliLabelMatrix l (u j) (v j) * pauliLabelMatrix l (y j) (z j) := by
    calc ∑ s : Fin N → PauliLabel,
          (∑ u : Fin N → Bool, ∑ v : Fin N → Bool,
            (∏ j, pauliLabelMatrix (s j) (u j) (v j)) * A v u) *
          (∏ j, pauliLabelMatrix (s j) (y j) (z j))
        = ∑ s : Fin N → PauliLabel, ∑ u : Fin N → Bool, ∑ v : Fin N → Bool,
            A v u * ∏ j : Fin N,
              pauliLabelMatrix (s j) (u j) (v j) * pauliLabelMatrix (s j) (y j) (z j) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.prod_mul_distrib]
          ring
      _ = ∑ u : Fin N → Bool, ∑ v : Fin N → Bool, ∑ s : Fin N → PauliLabel,
            A v u * ∏ j : Fin N,
              pauliLabelMatrix (s j) (u j) (v j) * pauliLabelMatrix (s j) (y j) (z j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ u : Fin N → Bool, ∑ v : Fin N → Bool, A v u *
            ∏ j : Fin N, ∑ l : PauliLabel,
              pauliLabelMatrix l (u j) (v j) * pauliLabelMatrix l (y j) (z j) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.mul_sum, Fintype.prod_sum]
  rw [hstep]
  have h1q : ∀ a b c d : Bool,
      ∑ l : PauliLabel, pauliLabelMatrix l a b * pauliLabelMatrix l c d =
        if a = d ∧ b = c then 2 else 0 := by
    intro a b c d
    have hsumL : ∀ f : PauliLabel → ℂ, ∑ l : PauliLabel, f l = f .I + f .X + f .Y + f .Z := by
      intro f
      rw [show (Finset.univ : Finset PauliLabel) = {.I, .X, .Y, .Z} by decide]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
        or_self, not_false_eq_true, Finset.sum_singleton]
      ring
    rw [hsumL]
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp only [pauliLabelMatrix, pauliY, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply,
        Matrix.one_apply, Matrix.of_apply, Bool.false_eq_true, Bool.true_eq_false,
        Bool.not_false, Bool.not_true, ↓reduceIte, and_self, and_false, false_and] <;>
      ring_nf <;>
      simp only [Complex.I_sq] <;>
      ring
  simp_rw [h1q]
  have hinner : ∀ u : Fin N → Bool,
      ∑ v : Fin N → Bool, A v u * (∏ j : Fin N, if u j = z j ∧ v j = y j then (2 : ℂ) else 0) =
        if u = z then A y z * (2 : ℂ) ^ N else 0 := by
    intro u
    by_cases huz : u = z
    · subst huz
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), Finset.sum_eq_single y]
      · simp only [true_and, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      · intro v _ hvy
        have hex : ∃ j : Fin N, v j ≠ y j := by
          by_contra hall; push Not at hall; exact hvy (funext hall)
        obtain ⟨j, hj⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp only [hj, and_false, ↓reduceIte]),
          mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ y) hnot
    · simp only [huz, ↓reduceIte]
      refine Finset.sum_eq_zero fun v _ => ?_
      have hex : ∃ j : Fin N, u j ≠ z j := by
        by_contra hall; push Not at hall; exact huz (funext hall)
      obtain ⟨j, hj⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp only [hj, false_and, ↓reduceIte]),
        mul_zero]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [← mul_assoc, mul_comm ((2⁻¹ : ℂ) ^ N) (A y z), mul_assoc, ← mul_pow,
    inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_pow, mul_one]

/-- **Unbiasedness of `N`-qubit local Pauli classical shadows (Appendix C)**:
`E[ρ̂] = ρ` for every `N`-qubit density matrix (and every Hermitian matrix) `ρ`. -/
theorem localPauliSnapshot_unbiased {N : ℕ} {ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (hρ : ρ.IsHermitian) :
    ∑ p : Fin N → PauliBasis, ∑ μ : Fin N → Bool,
      (localPauliProb ρ p μ : ℂ) • localPauliSnapshot p μ = ρ := by
  -- First prove the complex-trace linear identity for any matrix A
  have hlin : ∀ A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ,
      ∑ p : Fin N → PauliBasis, ∑ μ : Fin N → Bool,
        ((3⁻¹ : ℂ) ^ N * (A * localPauliProj p μ).trace) • localPauliSnapshot p μ = A := by
    intro A
    -- Check on a Pauli tensor basis element
    have hbasis : ∀ s : Fin N → PauliLabel,
        ∑ p : Fin N → PauliBasis, ∑ μ : Fin N → Bool,
          ((3⁻¹ : ℂ) ^ N * (pauliTensor s * localPauliProj p μ).trace) •
            localPauliSnapshot p μ = pauliTensor s := by
      intro s
      ext y z
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pauliTensor, localPauliProj,
        localPauliSnapshot, tensorProd_mul, trace_tensorProd, tensorProd_apply]
      have hfac : ∀ p : Fin N → PauliBasis, ∀ μ : Fin N → Bool,
          (3⁻¹ : ℂ) ^ N * (∏ j, (pauliLabelMatrix (s j) * pauliProj (p j) (μ j)).trace) *
              (∏ j, snapshotFactor (p j) (μ j) (y j) (z j)) =
            ∏ j : Fin N, (3⁻¹ : ℂ) * (pauliLabelMatrix (s j) * pauliProj (p j) (μ j)).trace *
              snapshotFactor (p j) (μ j) (y j) (z j) := by
        intro p μ
        have h3 : (3⁻¹ : ℂ) ^ N = ∏ _j : Fin N, (3⁻¹ : ℂ) := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [h3, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      simp_rw [hfac]
      have h1 : ∀ p : Fin N → PauliBasis,
          ∑ μ : Fin N → Bool, ∏ j : Fin N,
            (3⁻¹ : ℂ) * (pauliLabelMatrix (s j) * pauliProj (p j) (μ j)).trace *
              snapshotFactor (p j) (μ j) (y j) (z j) =
          ∏ j : Fin N, ∑ b : Bool,
            (3⁻¹ : ℂ) * (pauliLabelMatrix (s j) * pauliProj (p j) b).trace *
              snapshotFactor (p j) b (y j) (z j) := fun p =>
        (Fintype.prod_sum fun j (b : Bool) =>
          (3⁻¹ : ℂ) * (pauliLabelMatrix (s j) * pauliProj (p j) b).trace *
            snapshotFactor (p j) b (y j) (z j)).symm
      simp_rw [h1]
      rw [← Fintype.prod_sum fun j (p : PauliBasis) =>
        ∑ b : Bool, (3⁻¹ : ℂ) * (pauliLabelMatrix (s j) * pauliProj p b).trace *
          snapshotFactor p b (y j) (z j)]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hsq := congrFun (congrFun (singleQubit_shadow_unbiased (s j)) (y j)) (z j)
      simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hsq
    let α : (Fin N → PauliLabel) → ℂ := fun s => (2⁻¹ : ℂ) ^ N * (pauliTensor s * A).trace
    have hA_exp : A = ∑ s : Fin N → PauliLabel, α s • pauliTensor s := by
      rw [← pauliTensor_expansion A, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ => by rw [smul_smul]
    let F : (Fin N → PauliLabel) → (Fin N → PauliBasis) → (Fin N → Bool) →
        Matrix (Fin N → Bool) (Fin N → Bool) ℂ := fun s p μ =>
      (α s * ((3⁻¹ : ℂ) ^ N * (pauliTensor s * localPauliProj p μ).trace)) •
        localPauliSnapshot p μ
    have hstep1 : ∑ p : Fin N → PauliBasis, ∑ μ : Fin N → Bool,
          ((3⁻¹ : ℂ) ^ N * (A * localPauliProj p μ).trace) • localPauliSnapshot p μ =
        ∑ p : Fin N → PauliBasis, ∑ μ : Fin N → Bool, ∑ s : Fin N → PauliLabel, F s p μ := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun μ _ => ?_
      have htrA : (A * localPauliProj p μ).trace =
          ∑ s : Fin N → PauliLabel, α s * (pauliTensor s * localPauliProj p μ).trace := by
        conv_lhs => rw [hA_exp]
        rw [Finset.sum_mul, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun s _ => by
          rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      rw [htrA, Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [F]
      congr 1; ring
    have hstep2 : ∑ p : Fin N → PauliBasis, ∑ μ : Fin N → Bool, ∑ s : Fin N → PauliLabel, F s p μ =
        ∑ s : Fin N → PauliLabel, ∑ p : Fin N → PauliBasis, ∑ μ : Fin N → Bool, F s p μ := by
      rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
    have hstep3 : ∀ s : Fin N → PauliLabel,
        ∑ p : Fin N → PauliBasis, ∑ μ : Fin N → Bool, F s p μ = α s • pauliTensor s := fun s => by
      have hpull : ∀ p : Fin N → PauliBasis,
          ∑ μ : Fin N → Bool, F s p μ =
            α s • ∑ μ : Fin N → Bool,
              ((3⁻¹ : ℂ) ^ N * (pauliTensor s * localPauliProj p μ).trace) •
                localPauliSnapshot p μ := fun p => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun μ _ => mul_smul _ _ _
      simp_rw [hpull, ← Finset.smul_sum]
      rw [hbasis s]
    rw [hstep1, hstep2]
    conv_rhs => rw [hA_exp]
    exact Finset.sum_congr rfl fun s _ => hstep3 s
  -- For Hermitian ρ, Tr(ρ Π_{p, μ}) is real, so the coefficient equals (localPauliProb ρ p μ : ℂ)
  conv_rhs => rw [← hlin ρ]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun μ _ => ?_
  congr 1
  unfold localPauliProb
  have hreal : ((ρ * localPauliProj p μ).trace.re : ℂ) = (ρ * localPauliProj p μ).trace := by
    let ψ : EuclideanSpace ℂ (Fin N → Bool) :=
      WithLp.toLp 2 fun y => ∏ j, (pauliEigenket (p j) (μ j)).ofLp (y j)
    rw [localPauliProj_eq_pureState, Matrix.trace_mul_comm, trace_pureState_mul]
    have hconj : (starRingEnd ℂ) ⟪ψ, toEuclideanCLM (𝕜 := ℂ) ρ ψ⟫_ℂ =
        ⟪ψ, toEuclideanCLM (𝕜 := ℂ) ρ ψ⟫_ℂ := by
      rw [inner_conj_symm, inner_toEuclideanCLM_hermitian hρ]
    exact Complex.conj_eq_iff_re.mp hconj
  push_cast
  rw [hreal]

/-- **Unbiasedness of single-shot observable estimators (Eq. (22) and Appendix C)**:
`E[Re Tr(O ρ̂)] = Re Tr(O ρ)` for every Hermitian state `ρ` and observable `O`. -/
theorem localPauliEstimator_unbiased {N : ℕ} {ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (hρ : ρ.IsHermitian) (O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    ∑ p : Fin N → PauliBasis, ∑ μ : Fin N → Bool,
      localPauliProb ρ p μ * (O * localPauliSnapshot p μ).trace.re = (O * ρ).trace.re := by
  have h := congrArg (fun M => (O * M).trace.re) (localPauliSnapshot_unbiased hρ)
  simp only [Finset.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    Complex.re_sum, Complex.re_ofReal_mul] at h
  exact h

private lemma card_compatible_pauliBasis {N : ℕ} (s : Fin N → PauliLabel) :
    ((Finset.univ.filter fun p : Fin N → PauliBasis =>
        ∀ j : Fin N, s j ≠ .I → s j = (p j).toLabel).card : ℝ) =
      (3 : ℝ) ^ (N - pauliWeight s) := by
  let allowed : Fin N → Finset PauliBasis := fun j =>
    if s j = .I then Finset.univ
    else Finset.univ.filter fun b => s j = b.toLabel
  have hfilt : (Finset.univ.filter fun p : Fin N → PauliBasis =>
      ∀ j : Fin N, s j ≠ .I → s j = (p j).toLabel) = Fintype.piFinset allowed := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, allowed]
    refine forall_congr' fun j => ?_
    by_cases hj : s j = .I
    · simp only [hj, ↓reduceIte, ne_eq, not_true_eq_false, IsEmpty.forall_iff, Finset.mem_univ]
    · simp only [hj, ↓reduceIte, ne_eq, not_false_eq_true, forall_const, Finset.mem_filter,
        Finset.mem_univ, true_and]
  rw [hfilt, Fintype.card_piFinset]
  have hcard_j : ∀ j : Fin N, (allowed j).card = if s j = .I then 3 else 1 := fun j => by
    dsimp only [allowed]; cases hsj : s j <;> decide
  simp_rw [hcard_j, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
    (p := fun j => s j = .I)
  simp only [Finset.card_univ, Fintype.card_fin, ← ne_eq] at hpart
  unfold pauliWeight
  omega

/-- **Exact Pauli-string shadow norm (Appendix C)**:
for any `N`-qubit Pauli string `P_s` of weight `w = pauliWeight s` and any density matrix `ρ`,
`E[(Re Tr(P_s ρ̂))²] = 3^w`. -/
theorem localPauliSecondMoment_pauliTensor {N : ℕ}
    {ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    (s : Fin N → PauliLabel) :
    ∑ p : Fin N → PauliBasis, ∑ μ : Fin N → Bool,
      localPauliProb ρ p μ * ((pauliTensor s * localPauliSnapshot p μ).trace.re) ^ 2 =
      (3 : ℝ) ^ pauliWeight s := by
  have hsq_val : ∀ (p : Fin N → PauliBasis) (μ : Fin N → Bool),
      ((pauliTensor s * localPauliSnapshot p μ).trace.re) ^ 2 =
        if ∀ j : Fin N, s j ≠ .I → s j = (p j).toLabel then (9 : ℝ) ^ pauliWeight s else 0 := by
    intro p μ
    have htr : (pauliTensor s * localPauliSnapshot p μ).trace =
        ∏ j : Fin N,
          (if s j = .I then (1 : ℂ)
            else if s j = (p j).toLabel then ((3 * pauliSign (μ j) : ℝ) : ℂ) else 0) := by
      unfold pauliTensor localPauliSnapshot
      rw [tensorProd_mul, trace_tensorProd]
      refine Finset.prod_congr rfl fun j _ =>
        trace_pauliLabelMatrix_mul_snapshotFactor (s j) (p j) (μ j)
    by_cases hall : ∀ j : Fin N, s j ≠ .I → s j = (p j).toLabel
    · rw [ite_eq_left_iff.mpr fun h => absurd hall h]
      have hreal : (pauliTensor s * localPauliSnapshot p μ).trace =
          ((∏ j : Fin N, if s j = .I then (1 : ℝ) else 3 * pauliSign (μ j) : ℝ) : ℂ) := by
        rw [htr, Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hj : s j = .I
        · simp only [hj, ↓reduceIte, Complex.ofReal_one]
        · have hne : (p j).toLabel ≠ .I := by cases p j <;> decide
          simp only [hall j hj, hne, ↓reduceIte]
      rw [hreal, Complex.ofReal_re, ← Finset.prod_pow]
      have hterm : ∀ j : Fin N, (if s j = .I then (1 : ℝ) else 3 * pauliSign (μ j)) ^ 2 =
          if s j ≠ .I then (9 : ℝ) else 1 := by
        intro j
        by_cases hj : s j = .I
        · simp only [hj, ↓reduceIte, ne_eq, not_true_eq_false, one_pow]
        · simp only [hj, ↓reduceIte, ne_eq, not_false_eq_true]
          cases μ j <;> simp only [pauliSign] <;> norm_num
      simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      rfl
    · rw [ite_eq_right_iff.mpr fun h => absurd h hall]
      push Not at hall
      obtain ⟨j, hjI, hjp⟩ := hall
      have hzero : (pauliTensor s * localPauliSnapshot p μ).trace = 0 := by
        rw [htr]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp only [hjI, hjp, ↓reduceIte])
      rw [hzero, Complex.zero_re, sq, mul_zero]
  simp_rw [hsq_val, ← Finset.sum_mul, sum_localPauliProb_outcomes hρ.trace_eq_one]
  rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, card_compatible_pauliBasis s]
  have hw_le : pauliWeight s ≤ N := by
    unfold pauliWeight
    exact (Finset.card_filter_le _ _).trans (by simp only [Finset.card_univ, Fintype.card_fin,
      le_refl])
  have h3pow : (3 : ℝ) ^ (N - pauliWeight s) * (3⁻¹ : ℝ) ^ N = (3⁻¹ : ℝ) ^ pauliWeight s := by
    rw [inv_pow, inv_pow]
    calc (3 : ℝ) ^ (N - pauliWeight s) * ((3 : ℝ) ^ N)⁻¹
        = (3 : ℝ) ^ (N - pauliWeight s) *
            ((3 : ℝ) ^ (N - pauliWeight s) * (3 : ℝ) ^ pauliWeight s)⁻¹ := by
          rw [← pow_add, Nat.sub_add_cancel hw_le]
      _ = ((3 : ℝ) ^ (N - pauliWeight s) * ((3 : ℝ) ^ (N - pauliWeight s))⁻¹) *
            ((3 : ℝ) ^ pauliWeight s)⁻¹ := by rw [mul_inv, ← mul_assoc]
      _ = ((3 : ℝ) ^ pauliWeight s)⁻¹ := by
          rw [mul_inv_cancel₀ (pow_ne_zero _ (by norm_num : (3 : ℝ) ≠ 0)), one_mul]
  calc (3⁻¹ : ℝ) ^ N * ((3 : ℝ) ^ (N - pauliWeight s) * (9 : ℝ) ^ pauliWeight s)
      = ((3 : ℝ) ^ (N - pauliWeight s) * (3⁻¹ : ℝ) ^ N) * (9 : ℝ) ^ pauliWeight s := by ring
    _ = (3⁻¹ : ℝ) ^ pauliWeight s * (9 : ℝ) ^ pauliWeight s := by rw [h3pow]
    _ = (3⁻¹ * 9 : ℝ) ^ pauliWeight s := (mul_pow _ _ _).symm
    _ = (3 : ℝ) ^ pauliWeight s := by norm_num

/-- **Local-observable shadow-norm bound (Appendix C)**:
if `O` is supported on a subset `S ⊆ Fin N` of `w = S.card` qubits (i.e., every Pauli string
acting non-trivially outside `S` has zero overlap `Tr(P_s O) = 0`), then for every density matrix
`ρ`, `E[‖Tr(O ρ̂)‖²] ≤ 4^w ‖O‖_∞²`. -/
theorem localPauliSecondMoment_local_observable {N : ℕ}
    {ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    (O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (S : Finset (Fin N))
    (hsupp : ∀ s : Fin N → PauliLabel, (∃ j ∉ S, s j ≠ .I) → (pauliTensor s * O).trace = 0) :
    ∑ p : Fin N → PauliBasis, ∑ μ : Fin N → Bool,
      localPauliProb ρ p μ * ‖(O * localPauliSnapshot p μ).trace‖ ^ 2 ≤
      (4 : ℝ) ^ S.card * ‖O‖ ^ 2 := by
  -- Define Pauli coefficients α s = 2⁻ᴺ Tr(P_s O)
  let α : (Fin N → PauliLabel) → ℂ := fun s => (2⁻¹ : ℂ) ^ N * (pauliTensor s * O).trace
  -- Step 1: Parseval identity ∑ |α s|² = 2⁻ᴺ ‖O‖_F² ≤ ‖O‖_∞²
  have hparseval : ∑ s : Fin N → PauliLabel, ‖α s‖ ^ 2 ≤ ‖O‖ ^ 2 := by
    have hO_exp : O = ∑ s : Fin N → PauliLabel, α s • pauliTensor s := by
      rw [← pauliTensor_expansion O, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ => by rw [smul_smul]
    have htr_sq : (O * Oᴴ).trace = ((2 : ℝ) ^ N : ℂ) * ∑ s : Fin N → PauliLabel, ‖α s‖ ^ 2 := by
      have hherm_p : ∀ s : Fin N → PauliLabel, (pauliTensor s)ᴴ = pauliTensor s := fun s => by
        ext y z
        simp only [Matrix.conjTranspose_apply, pauliTensor, tensorProd_apply, star_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        exact congrFun (congrFun (isHermitian_pauliLabelMatrix (s j)).eq (y j)) (z j)
      have horth : ∀ s t : Fin N → PauliLabel,
          (pauliTensor s * pauliTensor t).trace = if s = t then (2 : ℂ) ^ N else 0 := by
        intro s t
        unfold pauliTensor
        rw [tensorProd_mul, trace_tensorProd]
        simp_rw [trace_pauliLabelMatrix_mul]
        by_cases hst : s = t
        · subst hst
          simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        · simp only [hst, ↓reduceIte]
          have hex : ∃ j, s j ≠ t j := by
            by_contra hall; push Not at hall; exact hst (funext hall)
          obtain ⟨j, hj⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp only [hj, ↓reduceIte])
      conv_lhs => rw [hO_exp, Matrix.conjTranspose_sum]
      simp_rw [Matrix.conjTranspose_smul, hherm_p, Finset.sum_mul, Finset.mul_sum,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, horth]
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single s]
      · simp only [↓reduceIte, Complex.star_def, Complex.ofReal_pow]
        calc α s * ((starRingEnd ℂ) (α s) * (2 : ℂ) ^ N)
            = (2 : ℂ) ^ N * (α s * (starRingEnd ℂ) (α s)) := by ring
          _ = (2 : ℂ) ^ N * (‖α s‖ : ℂ) ^ 2 := by rw [Complex.mul_conj']
      · intro t _ hts
        simp only [Ne.symm hts, ↓reduceIte, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ s) hnot
    have hfrob_le : ∑ y : Fin N → Bool, ∑ z : Fin N → Bool, ‖O y z‖ ^ 2 ≤
        (2 : ℝ) ^ N * ‖O‖ ^ 2 := by
      have h := Matrix.sum_sum_norm_sq_le_card_mul_l2_opNorm_sq O
      simpa only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using h
    have htr_re : (O * Oᴴ).trace.re = ∑ y : Fin N → Bool, ∑ z : Fin N → Bool, ‖O y z‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have htr_re2 : (O * Oᴴ).trace.re = (2 : ℝ) ^ N * ∑ s : Fin N → PauliLabel, ‖α s‖ ^ 2 := by
      rw [htr_sq, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    nlinarith
  -- Step 2: Cauchy-Schwarz per basis choice p, independent of μ
  let compat : (Fin N → PauliBasis) → Finset (Fin N → PauliLabel) := fun p =>
    Finset.univ.filter fun s =>
      (∀ j ∉ S, s j = .I) ∧ (∀ j ∈ S, s j = .I ∨ s j = (p j).toLabel)
  have hcompat_wt_sum : ∀ p : Fin N → PauliBasis,
      ∑ s ∈ compat p, (3 : ℝ) ^ pauliWeight s = (4 : ℝ) ^ S.card := by
    intro p
    let choices : Fin N → Finset PauliLabel := fun j =>
      if j ∈ S then {.I, (p j).toLabel} else {.I}
    have hset : compat p = Fintype.piFinset choices := by
      ext s
      simp only [compat, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        choices]
      constructor
      · intro ⟨h1, h2⟩ j
        by_cases hj : j ∈ S
        · simp only [hj, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
          exact h2 j hj
        · simp only [hj, ↓reduceIte, Finset.mem_singleton]
          exact h1 j hj
      · intro h
        refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · have h' := h j; simp only [hj, ↓reduceIte, Finset.mem_singleton] at h'; exact h'
        · have h' := h j
          simp only [hj, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at h'
          exact h'
    rw [hset]
    let g : Fin N → PauliLabel → ℝ := fun j l =>
      if l ∈ choices j then (if l = .I then (1 : ℝ) else 3) else 0
    have hsum_eq : ∑ s ∈ Fintype.piFinset choices, (3 : ℝ) ^ pauliWeight s =
        ∑ s : Fin N → PauliLabel, ∏ j : Fin N, g j (s j) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Fintype.piFinset choices))]
      · refine Finset.sum_congr rfl fun s hs => ?_
        have hmem := Fintype.mem_piFinset.mp hs
        have hwt : (3 : ℝ) ^ pauliWeight s = ∏ j : Fin N, if s j = .I then (1 : ℝ) else 3 := by
          rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]; rfl
        rw [hwt]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp only [g, hmem j, ↓reduceIte]
      · intro s _ hsnot
        rw [Fintype.mem_piFinset] at hsnot
        push Not at hsnot
        obtain ⟨j, hj⟩ := hsnot
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp only [g, hj, ↓reduceIte])
    rw [hsum_eq, ← Fintype.prod_sum g]
    have hterm : ∀ j : Fin N, ∑ l : PauliLabel, g j l = if j ∈ S then (4 : ℝ) else 1 := by
      intro j
      have hsub : ∑ l : PauliLabel, g j l = ∑ l ∈ choices j, (if l = .I then (1 : ℝ) else 3) := by
        symm
        rw [← Finset.sum_subset (Finset.subset_univ (choices j))]
        · refine Finset.sum_congr rfl fun l hl => by simp only [g, hl, ↓reduceIte]
        · intro l _ hl; simp only [g, hl, ↓reduceIte]
      rw [hsub]
      dsimp only [choices]
      by_cases hj : j ∈ S
      · simp only [hj, ↓reduceIte]
        have hne : PauliLabel.I ≠ (p j).toLabel := by cases p j <;> decide
        rw [Finset.sum_pair hne]
        simp only [↓reduceIte, hne.symm]
        norm_num
      · simp only [hj, ↓reduceIte, Finset.sum_singleton]
    simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hpoint : ∀ (p : Fin N → PauliBasis) (μ : Fin N → Bool),
      ‖(O * localPauliSnapshot p μ).trace‖ ^ 2 ≤
        (4 : ℝ) ^ S.card * ∑ s ∈ compat p, (3 : ℝ) ^ pauliWeight s * ‖α s‖ ^ 2 := by
    intro p μ
    have hexp : (O * localPauliSnapshot p μ).trace =
        ∑ s ∈ compat p, α s * (pauliTensor s * localPauliSnapshot p μ).trace := by
      have hO_exp : O = ∑ s : Fin N → PauliLabel, α s • pauliTensor s := by
        rw [← pauliTensor_expansion O, Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ => by rw [smul_smul]
      conv_lhs => rw [hO_exp]
      rw [Finset.sum_mul, Matrix.trace_sum]
      have hterm : ∀ s : Fin N → PauliLabel,
          (α s • pauliTensor s * localPauliSnapshot p μ).trace =
            α s * (pauliTensor s * localPauliSnapshot p μ).trace := fun s => by
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      simp_rw [hterm]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun s _ hsnot => ?_
      by_cases h1 : ∀ j ∉ S, s j = .I
      · have h2 : ¬ ∀ j ∈ S, s j = .I ∨ s j = (p j).toLabel := fun h2 =>
          hsnot (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h1, h2⟩)
        push Not at h2
        obtain ⟨j, _, hjI, hjp⟩ := h2
        have htr0 : (pauliTensor s * localPauliSnapshot p μ).trace = 0 := by
          unfold pauliTensor localPauliSnapshot
          rw [tensorProd_mul, trace_tensorProd]
          refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          rw [trace_pauliLabelMatrix_mul_snapshotFactor]
          simp only [hjI, hjp, ↓reduceIte]
        rw [htr0, mul_zero]
      · push Not at h1
        have hα0 : α s = 0 := by
          dsimp only [α]
          rw [hsupp s h1, mul_zero]
        rw [hα0, zero_mul]
    have hnorm_tr : ∀ s ∈ compat p,
        ‖(pauliTensor s * localPauliSnapshot p μ).trace‖ = (3 : ℝ) ^ pauliWeight s := by
      intro s hs
      unfold pauliTensor localPauliSnapshot
      rw [tensorProd_mul, trace_tensorProd, norm_prod]
      have hf : ∀ j : Fin N,
          ‖(pauliLabelMatrix (s j) * snapshotFactor (p j) (μ j)).trace‖ =
            if s j = .I then 1 else 3 := by
        intro j
        rw [trace_pauliLabelMatrix_mul_snapshotFactor]
        by_cases hjI : s j = .I
        · simp only [hjI, ↓reduceIte, norm_one]
        · have hjS : j ∈ S := by
            by_contra hnot
            exact hjI ((Finset.mem_filter.mp hs).2.1 j hnot)
          have hjp : s j = (p j).toLabel := by
            rcases (Finset.mem_filter.mp hs).2.2 j hjS with h | h
            · exact absurd h hjI
            · exact h
          have hne : (p j).toLabel ≠ .I := by cases p j <;> decide
          simp only [hjp, hne, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
          cases μ j <;> simp only [pauliSign] <;> norm_num
      simp_rw [hf, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
      rfl
    have htri : ‖(O * localPauliSnapshot p μ).trace‖ ≤
        ∑ s ∈ compat p, Real.sqrt ((3 : ℝ) ^ pauliWeight s) *
          (Real.sqrt ((3 : ℝ) ^ pauliWeight s) * ‖α s‖) := by
      rw [hexp]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
      rw [norm_mul, hnorm_tr s hs, ← mul_assoc, Real.mul_self_sqrt (by positivity), mul_comm]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (compat p)
      (fun s => Real.sqrt ((3 : ℝ) ^ pauliWeight s))
      (fun s => Real.sqrt ((3 : ℝ) ^ pauliWeight s) * ‖α s‖)
    have hsq1 : (∑ s ∈ compat p, Real.sqrt ((3 : ℝ) ^ pauliWeight s) ^ 2) = (4 : ℝ) ^ S.card := by
      rw [← hcompat_wt_sum p]
      refine Finset.sum_congr rfl fun s _ => Real.sq_sqrt (by positivity)
    have hsq2 : (∑ s ∈ compat p, (Real.sqrt ((3 : ℝ) ^ pauliWeight s) * ‖α s‖) ^ 2) =
        ∑ s ∈ compat p, (3 : ℝ) ^ pauliWeight s * ‖α s‖ ^ 2 := by
      refine Finset.sum_congr rfl fun s _ => by rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hpow := pow_le_pow_left₀ (norm_nonneg _) htri 2
    rw [hsq1, hsq2] at hcs
    exact hpow.trans hcs
  -- Step 3: Sum over μ (yielding 3⁻ᴺ) and average over p
  have hsum_mu : ∀ p : Fin N → PauliBasis,
      ∑ μ : Fin N → Bool, localPauliProb ρ p μ = (3⁻¹ : ℝ) ^ N := by
    intro p
    unfold localPauliProb
    rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum,
      sum_localPauliProj, Matrix.mul_one, hρ.trace_eq_one, Complex.one_re, mul_one]
  have hstep1 : ∑ p : Fin N → PauliBasis, ∑ μ : Fin N → Bool,
        localPauliProb ρ p μ * ‖(O * localPauliSnapshot p μ).trace‖ ^ 2 ≤
      (4 : ℝ) ^ S.card * ((3⁻¹ : ℝ) ^ N *
        ∑ p : Fin N → PauliBasis, ∑ s ∈ compat p, (3 : ℝ) ^ pauliWeight s * ‖α s‖ ^ 2) := by
    calc ∑ p, ∑ μ, localPauliProb ρ p μ * ‖(O * localPauliSnapshot p μ).trace‖ ^ 2
        ≤ ∑ p, ∑ μ, localPauliProb ρ p μ *
            ((4 : ℝ) ^ S.card * ∑ s ∈ compat p, (3 : ℝ) ^ pauliWeight s * ‖α s‖ ^ 2) :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun μ _ =>
            mul_le_mul_of_nonneg_left (hpoint p μ) (localPauliProb_nonneg hρ.posSemidef p μ)
      _ = ∑ p, (3⁻¹ : ℝ) ^ N *
            ((4 : ℝ) ^ S.card * ∑ s ∈ compat p, (3 : ℝ) ^ pauliWeight s * ‖α s‖ ^ 2) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_mul, hsum_mu p]
      _ = (4 : ℝ) ^ S.card * ((3⁻¹ : ℝ) ^ N *
            ∑ p, ∑ s ∈ compat p, (3 : ℝ) ^ pauliWeight s * ‖α s‖ ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
  refine hstep1.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- Swap sums over p and s: each s ∈ compat p appears in exactly 3^{N - w(s)} choices of p
  have havg : (3⁻¹ : ℝ) ^ N *
        ∑ p : Fin N → PauliBasis, ∑ s ∈ compat p, (3 : ℝ) ^ pauliWeight s * ‖α s‖ ^ 2 ≤
      ∑ s : Fin N → PauliLabel, ‖α s‖ ^ 2 := by
    have hswap : ∑ p : Fin N → PauliBasis, ∑ s ∈ compat p, (3 : ℝ) ^ pauliWeight s * ‖α s‖ ^ 2 =
        ∑ s : Fin N → PauliLabel,
          ((Finset.univ.filter fun p : Fin N → PauliBasis => s ∈ compat p).card : ℝ) *
            ((3 : ℝ) ^ pauliWeight s * ‖α s‖ ^ 2) := by
      have hite : ∀ p : Fin N → PauliBasis,
          ∑ s ∈ compat p, (3 : ℝ) ^ pauliWeight s * ‖α s‖ ^ 2 =
            ∑ s : Fin N → PauliLabel,
              if s ∈ compat p then (3 : ℝ) ^ pauliWeight s * ‖α s‖ ^ 2 else 0 := fun p => by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext s; simp only [Finset.mem_filter, Finset.mem_univ,
          true_and]) fun _ _ => rfl
      simp_rw [hite]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have hcard_le : ((Finset.univ.filter fun p : Fin N → PauliBasis => s ∈ compat p).card : ℝ) ≤
        (3 : ℝ) ^ (N - pauliWeight s) := by
      have hsub : Finset.univ.filter (fun p : Fin N → PauliBasis => s ∈ compat p) ⊆
          Finset.univ.filter (fun p : Fin N → PauliBasis =>
            ∀ j : Fin N, s j ≠ .I → s j = (p j).toLabel) := by
        intro p hp
        have hmem := (Finset.mem_filter.mp hp).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ p, fun j hj => ?_⟩
        have hjS : j ∈ S := by
          by_contra hnot
          exact hj ((Finset.mem_filter.mp hmem).2.1 j hnot)
        rcases (Finset.mem_filter.mp hmem).2.2 j hjS with h | h
        · exact absurd h hj
        · exact h
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
        (card_compatible_pauliBasis s).le
    have hw_le : pauliWeight s ≤ N := by
      unfold pauliWeight
      exact (Finset.card_filter_le _ _).trans (by simp only [Finset.card_univ, Fintype.card_fin,
        le_refl])
    have hcancel :
        (3⁻¹ : ℝ) ^ N * ((3 : ℝ) ^ (N - pauliWeight s) * (3 : ℝ) ^ pauliWeight s) = 1 := by
      rw [← pow_add, show N - pauliWeight s + pauliWeight s = N by omega, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero N (by norm_num : (3 : ℝ) ≠ 0))]
    calc (3⁻¹ : ℝ) ^ N * (((Finset.univ.filter fun p => s ∈ compat p).card : ℝ) *
            ((3 : ℝ) ^ pauliWeight s * ‖α s‖ ^ 2))
        ≤ (3⁻¹ : ℝ) ^ N * ((3 : ℝ) ^ (N - pauliWeight s) *
            ((3 : ℝ) ^ pauliWeight s * ‖α s‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcard_le (by positivity)) (by positivity)
      _ = ((3⁻¹ : ℝ) ^ N * ((3 : ℝ) ^ (N - pauliWeight s) * (3 : ℝ) ^ pauliWeight s)) *
            ‖α s‖ ^ 2 := by ring
      _ = ‖α s‖ ^ 2 := by rw [hcancel, one_mul]
  exact havg.trans hparseval

end MultiQubitShadows

section MedianOfMeans

variable {Ω : Type*} [Fintype Ω]

/-- Product probability weight of `K` independent groups of `m` i.i.d. draws from `P : Ω → ℝ`. -/
def prodProb (P : Ω → ℝ) {K m : ℕ} (ω : Fin K → Fin m → Ω) : ℝ :=
  ∏ g : Fin K, ∏ s : Fin m, P (ω g s)

/-- Group sample mean `ō^{(g)} = (1 / m) ∑_{s=1}^m X(ω_s)` (Appendix C). -/
noncomputable def groupMean (X : Ω → ℝ) {m : ℕ} (v : Fin m → Ω) : ℝ :=
  (m : ℝ)⁻¹ * ∑ s : Fin m, X (v s)

/-- Median-of-means estimator built on `Cslib.median` (Eq. (C4)). -/
noncomputable def medianOfMeansEst (X : Ω → ℝ) {K m : ℕ} (ω : Fin K → Fin m → Ω) : ℝ :=
  Cslib.median fun g : Fin K => groupMean X (ω g)

/-- Expectation of `X` under a finite distribution `P : Ω → ℝ`. -/
def finExpect (P : Ω → ℝ) (X : Ω → ℝ) : ℝ :=
  ∑ x : Ω, P x * X x

/-- Variance of `X` under a finite distribution `P : Ω → ℝ`. -/
def finVar (P : Ω → ℝ) (X : Ω → ℝ) : ℝ :=
  ∑ x : Ω, P x * (X x - finExpect P X) ^ 2

private lemma sum_prod_prob {P : Ω → ℝ} (hsum : ∑ x : Ω, P x = 1) (m : ℕ) :
    ∑ v : Fin m → Ω, ∏ s : Fin m, P (v s) = 1 := by
  rw [← Fintype.prod_sum, Finset.prod_congr rfl fun _ _ => hsum, Finset.prod_const_one]

/-- Variance of an i.i.d. group mean of size `m`: `Var(groupMean X) = Var(X) / m`. -/
theorem groupMean_variance {P : Ω → ℝ} (hsum : ∑ x : Ω, P x = 1) (X : Ω → ℝ) {m : ℕ}
    (hm : 1 ≤ m) :
    ∑ v : Fin m → Ω, (∏ s : Fin m, P (v s)) * (groupMean X v - finExpect P X) ^ 2 =
      finVar P X / (m : ℝ) := by
  let μ := finExpect P X
  let Y : Ω → ℝ := fun x => X x - μ
  have hY0 : ∑ x : Ω, P x * Y x = 0 := by
    simp only [Y, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
    exact sub_self _
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hdiff : ∀ v : Fin m → Ω, groupMean X v - μ = (m : ℝ)⁻¹ * ∑ s : Fin m, Y (v s) := by
    intro v
    unfold groupMean
    simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hm_ne]
  have hpull : ∑ v : Fin m → Ω, (∏ s : Fin m, P (v s)) * (groupMean X v - μ) ^ 2 =
      ((m : ℝ)⁻¹ ^ 2) *
        ∑ v : Fin m → Ω, (∏ s : Fin m, P (v s)) * (∑ s : Fin m, Y (v s)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hdiff v, mul_pow]
    ring
  rw [hpull]
  have hcross : ∑ v : Fin m → Ω, (∏ s : Fin m, P (v s)) * (∑ s : Fin m, Y (v s)) ^ 2 =
      (m : ℝ) * finVar P X := by
    have hsq : ∀ v : Fin m → Ω, (∑ s : Fin m, Y (v s)) ^ 2 =
        ∑ s : Fin m, ∑ t : Fin m, Y (v s) * Y (v t) := fun v => by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => Finset.mul_sum _ _ _
    simp_rw [hsq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ s : Fin m, ∑ v : Fin m → Ω, ∑ t : Fin m,
          (∏ r : Fin m, P (v r)) * (Y (v s) * Y (v t)) = finVar P X := by
      intro s
      rw [Finset.sum_comm, Finset.sum_eq_single s]
      · have hfac : ∀ v : Fin m → Ω,
            (∏ r : Fin m, P (v r)) * (Y (v s) * Y (v s)) =
              ∏ r : Fin m, if r = s then P (v r) * Y (v r) ^ 2 else P (v r) := by
          intro v
          conv_lhs =>
            rw [← Finset.mul_prod_erase Finset.univ (fun r => P (v r)) (Finset.mem_univ s)]
          conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
          simp only [↓reduceIte, sq]
          have heq : ∏ r ∈ Finset.univ.erase s,
              (if r = s then P (v r) * (Y (v r) * Y (v r)) else P (v r)) =
              ∏ r ∈ Finset.univ.erase s, P (v r) :=
            Finset.prod_congr rfl fun r hr => by simp only [(Finset.mem_erase.mp hr).1, ↓reduceIte]
          rw [heq]; ring
        simp_rw [hfac]
        rw [← Fintype.prod_sum fun r (x : Ω) => if r = s then P x * Y x ^ 2 else P x,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
        simp only [↓reduceIte]
        have h1 : ∏ r ∈ Finset.univ.erase s,
            ∑ x : Ω, (if r = s then P x * Y x ^ 2 else P x) = 1 :=
          Finset.prod_eq_one fun r hr => by
            simp only [(Finset.mem_erase.mp hr).1, ↓reduceIte, hsum]
        rw [h1, mul_one]
        rfl
      · intro t _ hts
        have hfac : ∀ v : Fin m → Ω,
            (∏ r : Fin m, P (v r)) * (Y (v s) * Y (v t)) =
              ∏ r : Fin m, if r = s then P (v r) * Y (v r)
                else if r = t then P (v r) * Y (v r) else P (v r) := by
          intro v
          have hmem_t : t ∈ Finset.univ.erase s := Finset.mem_erase.mpr ⟨hts, Finset.mem_univ t⟩
          conv_lhs =>
            rw [← Finset.mul_prod_erase Finset.univ (fun r => P (v r)) (Finset.mem_univ s),
              ← Finset.mul_prod_erase (Finset.univ.erase s) (fun r => P (v r)) hmem_t]
          conv_rhs =>
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
              ← Finset.mul_prod_erase (Finset.univ.erase s) _ hmem_t]
          simp only [hts, ↓reduceIte]
          have heq : ∏ r ∈ (Finset.univ.erase s).erase t,
              (if r = s then P (v r) * Y (v r)
                else if r = t then P (v r) * Y (v r) else P (v r)) =
              ∏ r ∈ (Finset.univ.erase s).erase t, P (v r) :=
            Finset.prod_congr rfl fun r hr => by
              simp only [(Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1,
                (Finset.mem_erase.mp hr).1, ↓reduceIte]
          rw [heq]; ring
        simp_rw [hfac]
        rw [← Fintype.prod_sum fun r (x : Ω) =>
          if r = s then P x * Y x else if r = t then P x * Y x else P x]
        exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp only [↓reduceIte, hY0])
      · intro hnot; exact absurd (Finset.mem_univ s) hnot
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hcross]
  field_simp [hm_ne]

/-- Chebyshev inequality for one group mean:
when `4 * ν ≤ m * η²` and `finVar P X ≤ ν`, `Pr(|groupMean X - μ| > η) ≤ 1 / 4`. -/
theorem groupMean_chebyshev {P : Ω → ℝ} (hP : ∀ x, 0 ≤ P x) (hsum : ∑ x : Ω, P x = 1)
    (X : Ω → ℝ) {m : ℕ} (hm : 1 ≤ m) {ν η : ℝ} (hη : 0 < η)
    (hvar : finVar P X ≤ ν) (hsize : 4 * ν ≤ (m : ℝ) * η ^ 2) :
    ∑ v ∈ Finset.univ.filter (fun v : Fin m → Ω => η < |groupMean X v - finExpect P X|),
      ∏ s : Fin m, P (v s) ≤ 1 / 4 := by
  classical
  let bad := Finset.univ.filter (fun v : Fin m → Ω => η < |groupMean X v - finExpect P X|)
  have hmarkov : η ^ 2 * ∑ v ∈ bad, ∏ s : Fin m, P (v s) ≤ finVar P X / (m : ℝ) := by
    rw [← groupMean_variance hsum X hm, Finset.mul_sum]
    calc ∑ v ∈ bad, η ^ 2 * ∏ s : Fin m, P (v s)
        ≤ ∑ v ∈ bad, (∏ s : Fin m, P (v s)) * (groupMean X v - finExpect P X) ^ 2 := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hgt : η < |groupMean X v - finExpect P X| := (Finset.mem_filter.mp hv).2
          have hsq : η ^ 2 ≤ (groupMean X v - finExpect P X) ^ 2 := by
            rw [← sq_abs (groupMean X v - finExpect P X)]
            exact pow_le_pow_left₀ hη.le hgt.le 2
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hsq (Finset.prod_nonneg fun s _ => hP (v s))
      _ ≤ ∑ v : Fin m → Ω, (∏ s : Fin m, P (v s)) * (groupMean X v - finExpect P X) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun v =>
            mul_nonneg (Finset.prod_nonneg fun s _ => hP (v s)) (sq_nonneg _)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h1 : finVar P X / (m : ℝ) ≤ η ^ 2 / 4 := by
    rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have h2 : η ^ 2 * ∑ v ∈ bad, ∏ s : Fin m, P (v s) ≤ η ^ 2 * (1 / 4) := by linarith
  exact le_of_mul_le_mul_left h2 (sq_pos_of_pos hη)

/-- Single-observable median-of-means exponential concentration bound:
`Pr(|medianOfMeansEst X - μ| > η) ≤ exp(-K / 8)`. -/
theorem medianOfMeans_failure_le {P : Ω → ℝ} (hP : ∀ x, 0 ≤ P x) (hsum : ∑ x : Ω, P x = 1)
    (X : Ω → ℝ) {K m : ℕ} (hm : 1 ≤ m) {ν η : ℝ} (hη : 0 < η)
    (hvar : finVar P X ≤ ν) (hsize : 4 * ν ≤ (m : ℝ) * η ^ 2) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → Fin m → Ω =>
        η < |medianOfMeansEst X ω - finExpect P X|),
      prodProb P ω ≤ Real.exp (-((K : ℝ) / 8)) := by
  classical
  let badGrp : (Fin m → Ω) → Prop := fun v => η < |groupMean X v - finExpect P X|
  let Z : (Fin K → Fin m → Ω) → ℝ := fun ω => ∏ g : Fin K, if badGrp (ω g) then (3 : ℝ) else 1
  -- Step 1: E[Z] ≤ (3 / 2)^K
  have hEZ : ∑ ω : Fin K → Fin m → Ω, prodProb P ω * Z ω ≤ (3 / 2 : ℝ) ^ K := by
    have hfac : ∀ ω : Fin K → Fin m → Ω,
        prodProb P ω * Z ω =
          ∏ g : Fin K, (∏ s : Fin m, P (ω g s)) * (if badGrp (ω g) then (3 : ℝ) else 1) := by
      intro ω
      unfold prodProb
      dsimp only [Z]
      rw [Finset.prod_mul_distrib]
    simp_rw [hfac]
    rw [← Fintype.prod_sum fun (_ : Fin K) (v : Fin m → Ω) =>
      (∏ s : Fin m, P (v s)) * if badGrp v then (3 : ℝ) else 1]
    have hsingle : ∀ _g : Fin K,
        ∑ v : Fin m → Ω, (∏ s : Fin m, P (v s)) * (if badGrp v then (3 : ℝ) else 1) ≤ 3 / 2 := by
      intro _
      have hsplit : ∀ v : Fin m → Ω,
          (∏ s : Fin m, P (v s)) * (if badGrp v then (3 : ℝ) else 1) =
            (∏ s : Fin m, P (v s)) + 2 * (if badGrp v then ∏ s : Fin m, P (v s) else 0) := by
        intro v
        by_cases h : badGrp v <;> simp only [h, ↓reduceIte] <;> ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite,
        Finset.sum_const_zero, add_zero, sum_prod_prob hsum m]
      have hcheb := groupMean_chebyshev hP hsum X hm hη hvar hsize
      linarith
    have hsingle_nn : ∀ _g : Fin K,
        0 ≤ ∑ v : Fin m → Ω, (∏ s : Fin m, P (v s)) * (if badGrp v then (3 : ℝ) else 1) :=
      fun _ => Finset.sum_nonneg fun v _ =>
        mul_nonneg (Finset.prod_nonneg fun s _ => hP (v s)) (by split_ifs <;> norm_num)
    have hprod_le : ∀ s : Finset (Fin K),
        ∏ _g ∈ s, (∑ v : Fin m → Ω, (∏ r : Fin m, P (v r)) * (if badGrp v then (3 : ℝ) else 1)) ≤
          ∏ _g ∈ s, (3 / 2 : ℝ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [Finset.prod_empty, le_refl]
      | insert a t hat ih =>
        rw [Finset.prod_insert hat, Finset.prod_insert hat]
        exact mul_le_mul (hsingle a) ih
          (Finset.prod_nonneg fun g _ => hsingle_nn g) (by norm_num)
    calc ∏ _g : Fin K, ∑ v : Fin m → Ω,
            (∏ s : Fin m, P (v s)) * (if badGrp v then (3 : ℝ) else 1)
        ≤ ∏ _g : Fin K, (3 / 2 : ℝ) := hprod_le Finset.univ
      _ = (3 / 2 : ℝ) ^ K := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- Step 2: On the bad median event, Z ω ≥ (√3)^K
  let badMed := Finset.univ.filter (fun ω : Fin K → Fin m → Ω =>
    η < |medianOfMeansEst X ω - finExpect P X|)
  have hZ_ge : ∀ ω ∈ badMed, Real.sqrt 3 ^ K ≤ Z ω := by
    intro ω hω
    have hgt : η < |medianOfMeansEst X ω - finExpect P X| := (Finset.mem_filter.mp hω).2
    have hnot_maj : ¬ (Fintype.card (Fin K) <
        2 * (Finset.univ.filter fun g : Fin K =>
          |groupMean X (ω g) - finExpect P X| ≤ η).card) := by
      intro hmaj
      have hle := Cslib.abs_median_sub_le (v := fun g => groupMean X (ω g)) hmaj
      exact not_le_of_gt hgt hle
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin K)))
      (p := fun g => |groupMean X (ω g) - finExpect P X| ≤ η)
    simp only [Finset.card_univ, Fintype.card_fin, not_le] at hnot_maj hcomp
    have hbad_ge : K ≤ 2 * (Finset.univ.filter fun g : Fin K => badGrp (ω g)).card := by
      dsimp only [badGrp]
      omega
    have hZ_eq : Z ω = (3 : ℝ) ^ (Finset.univ.filter fun g : Fin K => badGrp (ω g)).card := by
      dsimp only [Z]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [hZ_eq]
    let cbad : ℕ := (Finset.univ.filter fun g : Fin K => badGrp (ω g)).card
    have hsq_le : (Real.sqrt 3 ^ K) ^ 2 ≤ ((3 : ℝ) ^ cbad) ^ 2 := by
      rw [← pow_mul, mul_comm K 2, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
        ← pow_mul, mul_comm _ 2]
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hbad_ge
    nlinarith [pow_nonneg (Real.sqrt_nonneg 3) K,
      pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) cbad]
  -- Step 3: Markov inequality + (√3 / 2)^K ≤ exp(-K / 8)
  have hmarkov : Real.sqrt 3 ^ K * ∑ ω ∈ badMed, prodProb P ω ≤ (3 / 2 : ℝ) ^ K := by
    rw [Finset.mul_sum]
    calc ∑ ω ∈ badMed, Real.sqrt 3 ^ K * prodProb P ω
        ≤ ∑ ω ∈ badMed, prodProb P ω * Z ω := by
          refine Finset.sum_le_sum fun ω hω => ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (hZ_ge ω hω)
            (Finset.prod_nonneg fun g _ => Finset.prod_nonneg fun s _ => hP (ω g s))
      _ ≤ ∑ ω : Fin K → Fin m → Ω, prodProb P ω * Z ω :=
          Finset.sum_le_univ_sum_of_nonneg fun ω =>
            mul_nonneg (Finset.prod_nonneg fun g _ => Finset.prod_nonneg fun s _ => hP (ω g s))
              (Finset.prod_nonneg fun g _ => by split_ifs <;> norm_num)
      _ ≤ (3 / 2 : ℝ) ^ K := hEZ
  have hsq3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hprob_le : ∑ ω ∈ badMed, prodProb P ω ≤ (Real.sqrt 3 / 2) ^ K := by
    have hdiv := (le_div_iff₀' (pow_pos hsq3_pos K)).mpr hmarkov
    refine hdiv.trans (le_of_eq ?_)
    rw [← div_pow]
    congr 1
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [hsq3_pos.ne']
    linarith
  have hbase : Real.sqrt 3 / 2 ≤ Real.exp (-(1 / 8 : ℝ)) := by
    have h8 : (Real.sqrt 3 / 2) ^ 8 ≤ (Real.exp (-(1 / 8 : ℝ))) ^ 8 := by
      rw [← Real.exp_nat_mul]
      have hlhs : (Real.sqrt 3 / 2) ^ 8 = 81 / 256 := by
        rw [div_pow, show (Real.sqrt 3) ^ 8 = ((Real.sqrt 3) ^ 2) ^ 4 by ring,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      have hrhs : Real.exp ((8 : ℕ) * -(1 / 8 : ℝ)) = (Real.exp 1)⁻¹ := by
        rw [← Real.exp_neg]; congr 1; norm_num
      rw [hlhs, hrhs, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
      exact (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
    have hnn1 : 0 ≤ Real.sqrt 3 / 2 := by positivity
    have hnn2 : 0 ≤ Real.exp (-(1 / 8 : ℝ)) := (Real.exp_pos _).le
    by_contra hlt
    push Not at hlt
    have hpow := pow_lt_pow_left₀ hlt hnn2 (by norm_num : 8 ≠ 0)
    linarith
  calc ∑ ω ∈ badMed, prodProb P ω
      ≤ (Real.sqrt 3 / 2) ^ K := hprob_le
    _ ≤ (Real.exp (-(1 / 8 : ℝ))) ^ K := pow_le_pow_left₀ (by positivity) hbase K
    _ = Real.exp (-((K : ℝ) / 8)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

/-- **Simultaneous median-of-means guarantee (Eq. (23)–(24) and Eq. (C1))**:
for `M` observables with variances bounded by `ν_max`, using `K` groups of size `m` with
`4 * ν_max ≤ m * η²` and `K ≥ 8 * ln(2 M / δ)`, all `M` expectations are simultaneously
estimated within additive error `η` with probability at least `1 - δ`. -/
theorem medianOfMeans_simultaneous_prob_ge {P : Ω → ℝ} (hP : ∀ x, 0 ≤ P x)
    (hsum : ∑ x : Ω, P x = 1) {M : ℕ} (X : Fin M → Ω → ℝ) {K m : ℕ} (hm : 1 ≤ m)
    {ν_max η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hvar : ∀ k : Fin M, finVar P (X k) ≤ ν_max)
    (hsize : 4 * ν_max ≤ (m : ℝ) * η ^ 2)
    (hK : 8 * Real.log (2 * (M : ℝ) / δ) ≤ (K : ℝ)) :
    1 - δ ≤
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → Fin m → Ω =>
          ∀ k : Fin M, |medianOfMeansEst (X k) ω - finExpect P (X k)| ≤ η),
        prodProb P ω := by
  classical
  let good := Finset.univ.filter (fun ω : Fin K → Fin m → Ω =>
    ∀ k : Fin M, |medianOfMeansEst (X k) ω - finExpect P (X k)| ≤ η)
  let badAll := Finset.univ.filter (fun ω : Fin K → Fin m → Ω =>
    ¬ ∀ k : Fin M, |medianOfMeansEst (X k) ω - finExpect P (X k)| ≤ η)
  have htot : ∑ ω : Fin K → Fin m → Ω, prodProb P ω = 1 := by
    unfold prodProb
    rw [← Fintype.prod_sum fun (_ : Fin K) (v : Fin m → Ω) => ∏ s : Fin m, P (v s)]
    exact Finset.prod_eq_one fun _ _ => sum_prod_prob hsum m
  have hpart : (∑ ω ∈ good, prodProb P ω) + (∑ ω ∈ badAll, prodProb P ω) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, htot]
  have hbad_le : ∑ ω ∈ badAll, prodProb P ω ≤ δ := by
    by_cases hM0 : M = 0
    · subst hM0
      have hemp : badAll = ∅ := by
        ext ω
        simp only [badAll, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_not]
        intro k; exact Fin.elim0 k
      rw [hemp, Finset.sum_empty]
      exact hδ.le
    · have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
      have hunion : badAll ⊆ Finset.univ.biUnion fun k : Fin M =>
          Finset.univ.filter fun ω : Fin K → Fin m → Ω =>
            η < |medianOfMeansEst (X k) ω - finExpect P (X k)| := by
        intro ω hω
        have hnot := (Finset.mem_filter.mp hω).2
        push Not at hnot
        obtain ⟨k, hk⟩ := hnot
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
          Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hk⟩⟩
      have hprob_nn : ∀ ω : Fin K → Fin m → Ω, 0 ≤ prodProb P ω := fun ω =>
        Finset.prod_nonneg fun g _ => Finset.prod_nonneg fun s _ => hP (ω g s)
      have hle_sum : ∑ ω ∈ badAll, prodProb P ω ≤
          ∑ k : Fin M, ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → Fin m → Ω =>
              η < |medianOfMeansEst (X k) ω - finExpect P (X k)|), prodProb P ω := by
        have hbiUnion_le : ∀ (s : Finset (Fin M))
            (A : Fin M → Finset (Fin K → Fin m → Ω)),
            ∑ ω ∈ s.biUnion A, prodProb P ω ≤ ∑ k ∈ s, ∑ ω ∈ A k, prodProb P ω := by
          intro s A
          induction s using Finset.induction_on with
          | empty => simp only [Finset.biUnion_empty, Finset.sum_empty, le_refl]
          | insert a t hat ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert hat]
            have hun : ∑ ω ∈ A a ∪ t.biUnion A, prodProb P ω ≤
                (∑ ω ∈ A a, prodProb P ω) + ∑ ω ∈ t.biUnion A, prodProb P ω := by
              rw [← Finset.sum_union_inter]
              linarith [Finset.sum_nonneg fun ω (_ : ω ∈ A a ∩ t.biUnion A) => hprob_nn ω]
            linarith
        calc ∑ ω ∈ badAll, prodProb P ω
            ≤ ∑ ω ∈ Finset.univ.biUnion (fun k : Fin M =>
                Finset.univ.filter fun ω => η < |medianOfMeansEst (X k) ω - finExpect P (X k)|),
                prodProb P ω := Finset.sum_le_sum_of_subset_of_nonneg hunion fun ω _ _ => hprob_nn ω
          _ ≤ ∑ k : Fin M, ∑ ω ∈ Finset.univ.filter (fun ω =>
                η < |medianOfMeansEst (X k) ω - finExpect P (X k)|), prodProb P ω :=
              hbiUnion_le Finset.univ _
      have hexp_le : Real.exp (-((K : ℝ) / 8)) ≤ δ / (2 * (M : ℝ)) := by
        have hneg : -((K : ℝ) / 8) ≤ -Real.log (2 * (M : ℝ) / δ) := by linarith
        calc Real.exp (-((K : ℝ) / 8))
            ≤ Real.exp (-Real.log (2 * (M : ℝ) / δ)) := Real.exp_le_exp.mpr hneg
          _ = δ / (2 * (M : ℝ)) := by
              rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      calc ∑ ω ∈ badAll, prodProb P ω
          ≤ ∑ _k : Fin M, Real.exp (-((K : ℝ) / 8)) :=
            hle_sum.trans (Finset.sum_le_sum fun k _ =>
              medianOfMeans_failure_le hP hsum (X k) hm hη (hvar k) hsize)
        _ = (M : ℝ) * Real.exp (-((K : ℝ) / 8)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (M : ℝ) * (δ / (2 * (M : ℝ))) := mul_le_mul_of_nonneg_left hexp_le hMpos.le
        _ = δ / 2 := by field_simp [hMpos.ne']
        _ ≤ δ := by linarith
  linarith

/-- **Theorem 5 (Full probabilistic local-Pauli shadow version, `thm:certified-shadow-bound`,
Eq. (23)–(27) & Algorithm 1)**:
for an `N`-qubit Hamiltonian `H` with non-degenerate ground state `|Ψ₀⟩`, collecting
`K` groups of `m` local-Pauli classical-shadow snapshots with `4 * ν_max ≤ m * η²` and
`K ≥ 8 * log(2 (2 n_max + 1) / δ)` guarantees with probability at least `1 - δ` that
every admissible Krylov order `n ∈ A` yields a certified lower bound `B(n) ≤ χ_F`, and hence
`B★ ≤ χ_F` whenever `A` is nonempty. -/
theorem certified_shadow_bound_prob {N : ℕ}
    {H : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (hH : H.IsHermitian)
    (j₀ : Fin N → Bool) {H_I : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (hHI : H_I.IsHermitian)
    (hgap : ∀ j ≠ j₀, groundEnergy hH j₀ < hH.eigenvalues j)
    {Ω ν_max η δ : ℝ} (hΩ : 0 < Ω) (hη : 0 < η) (hδ : 0 < δ)
    {n_max K m : ℕ} (hm : 1 ≤ m)
    (hvar : ∀ k : Fin (2 * n_max + 1),
      finVar (fun s : (Fin N → PauliBasis) × (Fin N → Bool) =>
          localPauliProb (groundDensity hH j₀) s.1 s.2)
        (fun s => (normalizedObservable H (groundEnergy hH j₀) Ω H_I (groundState hH j₀) k.val *
          localPauliSnapshot s.1 s.2).trace.re) ≤ ν_max)
    (hsize : 4 * ν_max ≤ (m : ℝ) * η ^ 2)
    (hK : 8 * Real.log (2 * ((2 * n_max + 1 : ℕ) : ℝ) / δ) ≤ (K : ℝ)) :
    let P : (Fin N → PauliBasis) × (Fin N → Bool) → ℝ :=
      fun s => localPauliProb (groundDensity hH j₀) s.1 s.2
    let Mhat : (Fin K → Fin m → (Fin N → PauliBasis) × (Fin N → Bool)) → ℕ → ℝ :=
      fun ω k => medianOfMeansEst
        (fun s => (normalizedObservable H (groundEnergy hH j₀) Ω H_I (groundState hH j₀) k *
          localPauliSnapshot s.1 s.2).trace.re) ω
    let certEvent : (Fin K → Fin m → (Fin N → PauliBasis) × (Fin N → Bool)) → Prop := fun ω =>
      (∀ n : ℕ, ∀ hn : 1 ≤ n, n ≤ n_max →
        (n : ℝ) * η < estMinEigenvalue (Mhat ω) hn →
        certifiedBound (Mhat ω) hn Ω η ≤ fidelitySusceptibility hH j₀ H_I) ∧
      (∀ hA : (admissibleOrders (Mhat ω) n_max η).Nonempty,
        bestCertifiedBound (Mhat ω) n_max Ω η hA ≤ fidelitySusceptibility hH j₀ H_I)
    1 - δ ≤ ∑ ω ∈ @Finset.filter _ certEvent (Classical.decPred _) Finset.univ, prodProb P ω := by
  intro P Mhat certEvent
  have hρ0 := isDensityMatrix_groundDensity hH j₀
  have hP_nn : ∀ s, 0 ≤ P s := fun s => localPauliProb_nonneg hρ0.posSemidef s.1 s.2
  have hP_sum : ∑ s, P s = 1 := by
    rw [Fintype.sum_prod_type]
    exact sum_localPauliProb_eq_one hρ0.trace_eq_one
  let X : Fin (2 * n_max + 1) → ((Fin N → PauliBasis) × (Fin N → Bool)) → ℝ :=
    fun k s => (normalizedObservable H (groundEnergy hH j₀) Ω H_I (groundState hH j₀) k.val *
      localPauliSnapshot s.1 s.2).trace.re
  have hexp_eq : ∀ k : Fin (2 * n_max + 1),
      finExpect P (X k) = normalizedMoment hH j₀ H_I Ω k.val := by
    intro k
    unfold finExpect
    rw [Fintype.sum_prod_type]
    have hunb := localPauliEstimator_unbiased hρ0.posSemidef.isHermitian
      (normalizedObservable H (groundEnergy hH j₀) Ω H_I (groundState hH j₀) k.val)
    rw [normalizedMoment_eq_trace hH j₀ hHI Ω k.val, Matrix.trace_mul_comm]
    exact hunb
  have hsim := medianOfMeans_simultaneous_prob_ge hP_nn hP_sum X hm hη hδ hvar hsize hK
  refine hsim.trans ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ω _ _ =>
    Finset.prod_nonneg fun g _ => Finset.prod_nonneg fun s _ => hP_nn (ω g s))
  intro ω hω
  have herr_fin := (Finset.mem_filter.mp hω).2
  have herr : ∀ k ≤ 2 * n_max, |Mhat ω k - normalizedMoment hH j₀ H_I Ω k| ≤ η := by
    intro k hk
    have hlt : k < 2 * n_max + 1 := by omega
    have h1 := herr_fin ⟨k, hlt⟩
    rw [hexp_eq ⟨k, hlt⟩] at h1
    exact h1
  refine (@Finset.mem_filter _ certEvent (Classical.decPred _) Finset.univ ω).mpr
    ⟨Finset.mem_univ ω, fun n hn hnle hadm => ?_, fun hA => ?_⟩
  · exact certified_shadow_bound_deterministic hH j₀ H_I hgap hΩ hn
      (fun k hk => herr k (le_trans hk (by omega))) hadm
  · exact bestCertifiedBound_le_chiF hH j₀ H_I hgap hΩ herr hA

end MedianOfMeans

end Papers.arxiv_2608_24732
