module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stuart Hadfield, Filip B. Maciejewski,
   Davide Venturelli, "Noise-Directed Adaptive Remapping for Integer Optimization: from qubits
   to (encoded) qudits", arXiv:2606.28234, https://arxiv.org/abs/2606.28234. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Noise-Directed Adaptive Remapping (NDAR)

Foundational definitions for the Lean 4 formalization of Hadfield, Maciejewski, and Venturelli,
*Noise-Directed Adaptive Remapping for Integer Optimization: from qubits to (encoded) qudits*
(`arXiv:2606.28234`).

## Main definitions

- `Papers.arxiv_2606_28234.costHamiltonian`: diagonal cost Hamiltonian encoding `c : ι → ℝ`.
- `Papers.arxiv_2606_28234.IsFeasible`, `penaltyHamiltonian`: hard constraints and quadratic
  penalty Hamiltonian `H + λ ∑_j A_j^2` (Sec. 2.1–2.2).
- `Papers.arxiv_2606_28234.gaugeTransform`, `permMatrix`, `NdarGaugeRule`, `NdarState`,
  `ndarStep`, `ndarRun`: unitary gauge transformations, basis permutations, and NDAR Algorithm 1.
- `Papers.arxiv_2606_28234.maxKColorCost`: objective function of the Max-$k$-colorable subgraph
  problem (Sec. 3.3).
- `Papers.arxiv_2606_28234.pauliWeight`, `pauliCoeff`, `singleQubitX`, `singleQubitY`,
  `singleQubitZ`, `IsLocalQubitOp`, `HasExactQubitLocality`: canonical Pauli-basis expansion and
  intrinsic $r$-locality for multi-qubit Hamiltonians.

## Main results

- `Papers.arxiv_2606_28234.pauli_reconstruction`: exact Pauli-string expansion of any qubit
  operator.
- `Papers.arxiv_2606_28234.pauliCoeff_gaugeTransform_pauliXPow`: bitflip gauge transforms act on
  Pauli coefficients strictly by $\pm 1$ signs, preserving Pauli support and exact locality.
-/

public section

namespace Papers.arxiv_2606_28234

open Cslib.Quantum Cslib.BitString Matrix

private lemma boolVec_add_self {ι : Type*} (a : ι → Bool) : a + a = 0 := by
  ext i
  change xor (a i) (a i) = false
  cases a i <;> rfl

private lemma boolVec_add_eq_zero {ι : Type*} {a b : ι → Bool} : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    ext i
    have hi : xor (a i) (b i) = false := congrFun h i
    cases ha : a i <;> cases hb : b i <;> simp [ha, hb] at hi ⊢
  · intro h
    subst h
    exact boolVec_add_self a

private lemma bool_add_eq_xor (a b : Bool) : a + b = (a ^^ b) := rfl

private lemma bool_mul_eq_and (a b : Bool) : a * b = (a && b) := rfl

private lemma bool_zero_eq_false : (0 : Bool) = false := rfl

private lemma dotProduct_indicator_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → Bool) (i₀ : ι) :
    b ⬝ᵥ (fun i ↦ decide (i = i₀)) = b i₀ := by
  change (∑ i : ι, b i * decide (i = i₀)) = b i₀
  have hpt : ∀ i : ι, b i * decide (i = i₀) = if i = i₀ then b i₀ else 0 := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [decide_true, ↓reduceIte]
      exact Bool.and_true (b i)
    · simp only [hi, decide_false, ↓reduceIte]
      exact Bool.and_false (b i)
  simp [hpt]

private lemma dotProduct_indicator_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (b : ι → Bool) :
    (fun i ↦ decide (i = i₀)) ⬝ᵥ b = b i₀ := by
  rw [dotProduct_comm]
  exact dotProduct_indicator_right b i₀

/-! ### Diagonal Cost and Constraint Hamiltonians (Section 2.1) -/

section CostHamiltonians

/-- The diagonal cost Hamiltonian `H` encoding a classical cost function `c : ι → ℝ`,
satisfying `H |x⟩ = c(x) |x⟩` (Sec. 2.1, Eq. (1)–(2), and Sec. 2.3). -/
noncomputable def costHamiltonian {ι : Type*} [DecidableEq ι] (c : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun x ↦ (c x : ℂ)

/-- Entrywise evaluation of `costHamiltonian`. -/
@[simp]
theorem costHamiltonian_apply {ι : Type*} [DecidableEq ι] (c : ι → ℝ) (x y : ι) :
    costHamiltonian c x y = if x = y then (c x : ℂ) else 0 := by
  simp [costHamiltonian, Matrix.diagonal_apply]

/-- A diagonal cost Hamiltonian is Hermitian. -/
theorem costHamiltonian_isHermitian {ι : Type*} [DecidableEq ι] (c : ι → ℝ) :
    (costHamiltonian c).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, costHamiltonian_apply]
  by_cases h : x = y
  · subst h; simp
  · have h' : y ≠ x := Ne.symm h
    simp [h, h']

/-- Action of `costHamiltonian c` on a computational basis state `|x⟩`. -/
theorem costHamiltonian_mulVec_ket {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℝ) (x : ι) :
    costHamiltonian c *ᵥ (ket x).ofLp = (c x : ℂ) • (ket x).ofLp := by
  ext y
  simp only [Matrix.mulVec, dotProduct, costHamiltonian_apply, ket_apply, Pi.smul_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  split_ifs with h
  · subst h; simp
  · simp

/-- Expectation value `⟨x | H | x⟩` of an operator `H` in the computational basis state `|x⟩`. -/
noncomputable def ketExpectation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (x : ι) : ℂ :=
  inner ℂ (ket x) (WithLp.toLp 2 (H *ᵥ (ket x).ofLp))

/-- The expectation value `⟨x | H | x⟩` equals the diagonal matrix entry `H x x`. -/
@[simp]
theorem ketExpectation_eq_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (x : ι) :
    ketExpectation H x = H x x := by
  simp only [ketExpectation, PiLp.inner_apply, RCLike.inner_apply, ket_apply,
    Matrix.mulVec, dotProduct]
  simp

/-- Expectation value of `costHamiltonian c` in basis state `|x⟩` equals `c x`. -/
theorem ketExpectation_costHamiltonian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℝ) (x : ι) :
    ketExpectation (costHamiltonian c) x = (c x : ℂ) := by
  simp

/-- Feasibility predicate for a family of hard constraints `a : J → ι → ℝ`:
`∀ j, a j x = 0` (Sec. 2.1, Eq. (2)). -/
def IsFeasible {ι J : Type*} (a : J → ι → ℝ) (x : ι) : Prop :=
  ∀ j, a j x = 0

/-- Characterization of `IsFeasible`. -/
theorem isFeasible_iff {ι J : Type*} {a : J → ι → ℝ} {x : ι} :
    IsFeasible a x ↔ ∀ j, a j x = 0 :=
  Iff.rfl

/-- Diagonal constraint Hamiltonian `A_j` encoding a hard constraint `a_j` (Sec. 2.1). -/
noncomputable def constraintHamiltonian {ι : Type*} [DecidableEq ι] (a : ι → ℝ) :
    Matrix ι ι ℂ :=
  costHamiltonian a

/-- Entrywise evaluation of `constraintHamiltonian`. -/
@[simp]
theorem constraintHamiltonian_apply {ι : Type*} [DecidableEq ι] (a : ι → ℝ) (x y : ι) :
    constraintHamiltonian a x y = if x = y then (a x : ℂ) else 0 := by
  simp [constraintHamiltonian]

/-- `constraintHamiltonian a` coincides with `costHamiltonian a`. -/
theorem constraintHamiltonian_eq_costHamiltonian {ι : Type*} [DecidableEq ι] (a : ι → ℝ) :
    constraintHamiltonian a = costHamiltonian a := by
  rw [constraintHamiltonian]

/-- Feasibility in terms of vanishing constraint Hamiltonian expectation values. -/
theorem isFeasible_iff_ketExpectation_eq_zero {ι J : Type*} [Fintype ι] [DecidableEq ι]
    {a : J → ι → ℝ} {x : ι} :
    IsFeasible a x ↔ ∀ j, ketExpectation (constraintHamiltonian (a j)) x = 0 := by
  simp [IsFeasible, constraintHamiltonian]

/-- Quadratic penalty Hamiltonian `H' = H + λ ∑_j A_j^2` incorporating hard constraints into the
cost operator (Sec. 2.2, "Remarks on hard constraints", lines 558–563). -/
noncomputable def penaltyHamiltonian {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    (c : ι → ℝ) (a : J → ι → ℝ) (lam : ℝ) : Matrix ι ι ℂ :=
  costHamiltonian c + (lam : ℂ) • ∑ j : J, (constraintHamiltonian (a j)) ^ 2

/-- Decomposition of `penaltyHamiltonian` into cost and quadratic constraint terms. -/
theorem penaltyHamiltonian_eq_add_sum {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    (c : ι → ℝ) (a : J → ι → ℝ) (lam : ℝ) :
    penaltyHamiltonian c a lam =
      costHamiltonian c + (lam : ℂ) • ∑ j : J, (constraintHamiltonian (a j)) ^ 2 := by
  rw [penaltyHamiltonian]

/-- Entrywise diagonal value of `penaltyHamiltonian`. -/
theorem penaltyHamiltonian_diag {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    (c : ι → ℝ) (a : J → ι → ℝ) (lam : ℝ) (x : ι) :
    penaltyHamiltonian c a lam x x =
      (c x : ℂ) + (lam : ℂ) * ∑ j : J, ((a j x : ℂ) ^ 2) := by
  have hsq : ∀ j : J, ((constraintHamiltonian (a j)) ^ 2) x x = (a j x : ℂ) ^ 2 := by
    intro j
    rw [sq, constraintHamiltonian, costHamiltonian, Matrix.diagonal_mul_diagonal]
    simp [sq]
  simp [penaltyHamiltonian, Matrix.sum_apply, hsq]

/-- On any feasible state, the penalty Hamiltonian agrees with the unpenalized cost. -/
theorem penaltyHamiltonian_diag_of_isFeasible {ι J : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype J] {c : ι → ℝ} {a : J → ι → ℝ} {x : ι} (lam : ℝ) (hx : IsFeasible a x) :
    penaltyHamiltonian c a lam x x = (c x : ℂ) := by
  rw [penaltyHamiltonian_diag]
  have hzero : ∑ j : J, ((a j x : ℂ) ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    simp [hx j]
  simp [hzero]

/-- The quadratic penalty Hamiltonian is Hermitian. -/
theorem penaltyHamiltonian_isHermitian {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    (c : ι → ℝ) (a : J → ι → ℝ) (lam : ℝ) :
    (penaltyHamiltonian c a lam).IsHermitian := by
  have hH := costHamiltonian_isHermitian c
  have hsum : (∑ j : J, (constraintHamiltonian (a j)) ^ 2).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (constraintHamiltonian (a j)).IsHermitian := costHamiltonian_isHermitian (a j)
    rw [sq, Matrix.conjTranspose_mul, hj.eq]
  rw [penaltyHamiltonian, Matrix.IsHermitian, Matrix.conjTranspose_add, hH.eq,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hsum.eq]

end CostHamiltonians

/-! ### Gauge Transformations, Permutations, and NDAR State (Sections 2.1–2.2) -/

section GaugeAndNdar

/-- Unitary gauge transformation `H ↦ Pᴴ H P` (Sec. 2.1 Eq. (3), Alg. 1 Step 5, Sec. 3.2). -/
noncomputable def gaugeTransform {ι : Type*} [Fintype ι]
    (P H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Pᴴ * H * P

/-- Matrix-product formula for `gaugeTransform`. -/
theorem gaugeTransform_eq {ι : Type*} [Fintype ι] (P H : Matrix ι ι ℂ) :
    gaugeTransform P H = Pᴴ * H * P := by
  rw [gaugeTransform]

/-- `gaugeTransform` with the identity operator is the identity. -/
@[simp]
theorem gaugeTransform_one {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) :
    gaugeTransform 1 H = H := by
  simp [gaugeTransform]

/-- Composition of gauge transformations: `(P Q)ᴴ H (P Q) = Qᴴ (Pᴴ H P) Q`. -/
theorem gaugeTransform_mul {ι : Type*} [Fintype ι] (P Q H : Matrix ι ι ℂ) :
    gaugeTransform (P * Q) H = gaugeTransform Q (gaugeTransform P H) := by
  simp [gaugeTransform, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Additivity of `gaugeTransform`. -/
theorem gaugeTransform_add {ι : Type*} [Fintype ι] (P H₁ H₂ : Matrix ι ι ℂ) :
    gaugeTransform P (H₁ + H₂) = gaugeTransform P H₁ + gaugeTransform P H₂ := by
  simp [gaugeTransform, Matrix.mul_add, Matrix.add_mul]

/-- Subtractivity of `gaugeTransform`. -/
theorem gaugeTransform_sub {ι : Type*} [Fintype ι] (P H₁ H₂ : Matrix ι ι ℂ) :
    gaugeTransform P (H₁ - H₂) = gaugeTransform P H₁ - gaugeTransform P H₂ := by
  simp [gaugeTransform, Matrix.mul_sub, Matrix.sub_mul]

/-- Scalar homogeneity of `gaugeTransform`. -/
theorem gaugeTransform_smul {ι : Type*} [Fintype ι] (P H : Matrix ι ι ℂ) (c : ℂ) :
    gaugeTransform P (c • H) = c • gaugeTransform P H := by
  simp [gaugeTransform, Matrix.mul_smul, Matrix.smul_mul]

/-- Finite-sum linearity of `gaugeTransform`. -/
theorem gaugeTransform_sum {ι α : Type*} [Fintype ι] (P : Matrix ι ι ℂ)
    (s : Finset α) (f : α → Matrix ι ι ℂ) :
    gaugeTransform P (∑ a ∈ s, f a) = ∑ a ∈ s, gaugeTransform P (f a) := by
  simp [gaugeTransform, Matrix.mul_sum, Matrix.sum_mul]

/-- Gauge transformations preserve Hermiticity. -/
theorem gaugeTransform_isHermitian {ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℂ) {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (gaugeTransform P H).IsHermitian :=
  Matrix.isHermitian_conjTranspose_mul_mul P hH

/-- A unitary gauge transformation is multiplicative: `Pᴴ (A B) P = (Pᴴ A P) (Pᴴ B P)`. -/
theorem gaugeTransform_mul_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P ∈ unitaryGroup ι ℂ) (A B : Matrix ι ι ℂ) :
    gaugeTransform P (A * B) = gaugeTransform P A * gaugeTransform P B := by
  have hPP : P * Pᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hP
  calc
    Pᴴ * (A * B) * P = Pᴴ * A * (1 * B) * P := by simp [Matrix.mul_assoc]
    _ = Pᴴ * A * ((P * Pᴴ) * B) * P := by rw [hPP]
    _ = (Pᴴ * A * P) * (Pᴴ * B * P) := by simp [Matrix.mul_assoc]

/-- A unitary gauge transformation commutes with squaring: `Pᴴ A² P = (Pᴴ A P)²`. -/
theorem gaugeTransform_sq_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P ∈ unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    gaugeTransform P (A ^ 2) = (gaugeTransform P A) ^ 2 := by
  rw [sq, sq, gaugeTransform_mul_of_mem_unitaryGroup hP]

/-- A unitary gauge transformation preserves the identity matrix. -/
theorem gaugeTransform_one_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P ∈ unitaryGroup ι ℂ) :
    gaugeTransform P 1 = 1 := by
  have hPP : Pᴴ * P = 1 := (Matrix.mem_unitaryGroup_iff').mp hP
  simp [gaugeTransform, hPP]

/-- The permutation matrix `P_σ` sending computational basis state `|x⟩` to `|σ x⟩`. -/
noncomputable def permMatrix {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) : Matrix ι ι ℂ :=
  Matrix.of fun y z ↦ if y = σ z then 1 else 0

/-- Entrywise evaluation of `permMatrix`. -/
@[simp]
theorem permMatrix_apply {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) (y z : ι) :
    permMatrix σ y z = if y = σ z then 1 else 0 := by
  simp [permMatrix]

/-- `permMatrix 1 = 1`. -/
@[simp]
theorem permMatrix_one {ι : Type*} [DecidableEq ι] :
    permMatrix (1 : Equiv.Perm ι) = 1 := by
  ext y z
  by_cases h : y = z <;> simp [Matrix.one_apply, h]

/-- Multiplicativity of `permMatrix`: `P_{σ * τ} = P_σ * P_τ`. -/
theorem permMatrix_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (σ τ : Equiv.Perm ι) :
    permMatrix (σ * τ) = permMatrix σ * permMatrix τ := by
  ext y z
  by_cases h : y = σ (τ z) <;> simp [Matrix.mul_apply, Equiv.Perm.mul_apply, h]

/-- Conjugate transpose of a permutation matrix equals the inverse permutation matrix. -/
theorem permMatrix_conjTranspose {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) :
    (permMatrix σ)ᴴ = permMatrix σ⁻¹ := by
  ext y z
  simp only [Matrix.conjTranspose_apply, permMatrix_apply]
  have hiff : z = σ y ↔ y = σ⁻¹ z := by
    constructor <;> intro h
    · rw [h]; exact (σ.symm_apply_apply y).symm
    · rw [h]; exact (σ.apply_symm_apply z).symm
  split_ifs with h1 h2 h3
  · simp
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h3) h1
  · simp

/-- Every permutation matrix is unitary. -/
theorem permMatrix_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) :
    permMatrix σ ∈ unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, permMatrix_conjTranspose,
    ← permMatrix_mul, mul_inv_cancel, permMatrix_one]

/-- `permMatrix` as a group homomorphism into the unitary group. -/
noncomputable def permMatrixHom (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Equiv.Perm ι →* unitaryGroup ι ℂ where
  toFun σ := ⟨permMatrix σ, permMatrix_mem_unitaryGroup σ⟩
  map_one' := by
    apply Subtype.ext
    exact permMatrix_one
  map_mul' σ τ := by
    apply Subtype.ext
    exact permMatrix_mul σ τ

/-- Value of `permMatrixHom` as a matrix. -/
@[simp]
theorem permMatrixHom_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    ((permMatrixHom ι σ : unitaryGroup ι ℂ) : Matrix ι ι ℂ) = permMatrix σ := by
  rfl

/-- `permMatrixHom` is injective: distinct permutations yield distinct unitary matrices. -/
theorem permMatrixHom_injective (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Function.Injective (permMatrixHom ι) := by
  intro σ τ h
  ext x
  have hmat : permMatrix σ = permMatrix τ := congrArg Subtype.val h
  have hval : permMatrix σ (σ x) x = permMatrix τ (σ x) x :=
    congrArg (fun M : Matrix ι ι ℂ ↦ M (σ x) x) hmat
  simp only [permMatrix_apply, ↓reduceIte] at hval
  by_contra hne
  have hzero : (if σ x = τ x then (1 : ℂ) else 0) = 0 := ite_eq_right fun hc ↦ absurd hc hne
  rw [hzero] at hval
  exact one_ne_zero hval

/-- Action of `permMatrix σ` on computational basis vector `|x⟩`: `P_σ |x⟩ = |σ x⟩`. -/
theorem permMatrix_mulVec_ket {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (x : ι) :
    permMatrix σ *ᵥ (ket x).ofLp = (ket (σ x)).ofLp := by
  ext y
  simp [Matrix.mulVec, dotProduct, ket_apply]

/-- Entrywise action of a permutation gauge transformation: `(P_σᴴ H P_σ)_{a,b} = H_{σ a, σ b}`. -/
@[simp]
theorem gaugeTransform_permMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (H : Matrix ι ι ℂ) (a b : ι) :
    gaugeTransform (permMatrix σ) H a b = H (σ a) (σ b) := by
  simp only [gaugeTransform, Matrix.mul_apply, Matrix.conjTranspose_apply, permMatrix_apply]
  simp

/-- A permutation gauge transformation maps a diagonal cost Hamiltonian `H(c)` to `H(c ∘ σ)`. -/
theorem gaugeTransform_permMatrix_costHamiltonian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (c : ι → ℝ) :
    gaugeTransform (permMatrix σ) (costHamiltonian c) = costHamiltonian (c ∘ σ) := by
  ext a b
  simp only [gaugeTransform_permMatrix_apply, costHamiltonian_apply, Function.comp_apply]
  by_cases h : a = b
  · subst h; simp
  · have h' : σ a ≠ σ b := fun heq ↦ h (σ.injective heq)
    simp [h, h']

/-- A gauge selection rule for NDAR (Sec. 2.2 Ingredient 3, Alg. 1 Input, Sec. 3.2):
specifies a classical attractor state and maps each target string `y` to a permutation `gauge y`
sending `attractor` to `y` (`P_y |attractor⟩ = |y⟩`). -/
@[ext]
structure NdarGaugeRule (ι : Type*) where
  /-- Classical noise attractor state (e.g. `|00…0⟩`). -/
  attractor : ι
  /-- Gauge permutation assigned to each target string `y`. -/
  gauge : ι → Equiv.Perm ι
  /-- Alignment condition `P_y |attractor⟩ = |y⟩`. -/
  maps_attractor : ∀ y : ι, gauge y attractor = y

/-- State tracked across iterations of NDAR Algorithm 1: current cost Hamiltonian `H_{(j)}`
and family of hard-constraint Hamiltonians `{A_i}`. -/
@[ext]
structure NdarState (ι J : Type*) where
  /-- Current remapped cost Hamiltonian. -/
  costHam : Matrix ι ι ℂ
  /-- Current remapped hard-constraint Hamiltonians. -/
  constraints : J → Matrix ι ι ℂ

/-- One remapping step (Steps 5–6) of NDAR Algorithm 1 (`alg:NDAR_main`):
applies `P_{x*}` to both the cost Hamiltonian and every constraint Hamiltonian. -/
noncomputable def ndarStep {ι J : Type*} [Fintype ι] [DecidableEq ι]
    (rule : NdarGaugeRule ι) (state : NdarState ι J) (target : ι) : NdarState ι J where
  costHam := gaugeTransform (permMatrix (rule.gauge target)) state.costHam
  constraints := fun j ↦ gaugeTransform (permMatrix (rule.gauge target)) (state.constraints j)

/-- Cost Hamiltonian field of `ndarStep`. -/
@[simp]
theorem ndarStep_costHam {ι J : Type*} [Fintype ι] [DecidableEq ι]
    (rule : NdarGaugeRule ι) (state : NdarState ι J) (target : ι) :
    (ndarStep rule state target).costHam =
      gaugeTransform (permMatrix (rule.gauge target)) state.costHam := by
  simp [ndarStep]

/-- Constraints field of `ndarStep`. -/
@[simp]
theorem ndarStep_constraints {ι J : Type*} [Fintype ι] [DecidableEq ι]
    (rule : NdarGaugeRule ι) (state : NdarState ι J) (target : ι) (j : J) :
    (ndarStep rule state target).constraints j =
      gaugeTransform (permMatrix (rule.gauge target)) (state.constraints j) := by
  simp [ndarStep]

/-- Multi-iteration execution of NDAR Algorithm 1 over a list of selected targets. -/
noncomputable def ndarRun {ι J : Type*} [Fintype ι] [DecidableEq ι]
    (rule : NdarGaugeRule ι) (init : NdarState ι J) (targets : List ι) : NdarState ι J :=
  targets.foldl (ndarStep rule) init

/-- `ndarRun` on an empty list leaves the state unchanged. -/
@[simp]
theorem ndarRun_nil {ι J : Type*} [Fintype ι] [DecidableEq ι]
    (rule : NdarGaugeRule ι) (init : NdarState ι J) :
    ndarRun rule init [] = init := by
  simp [ndarRun]

/-- `ndarRun` on a cons list applies one `ndarStep` then continues. -/
@[simp]
theorem ndarRun_cons {ι J : Type*} [Fintype ι] [DecidableEq ι]
    (rule : NdarGaugeRule ι) (init : NdarState ι J) (t : ι) (ts : List ι) :
    ndarRun rule init (t :: ts) = ndarRun rule (ndarStep rule init t) ts := by
  simp [ndarRun]

end GaugeAndNdar

/-! ### Max-$k$-Colorable Subgraph Objective (Section 3.3) -/

section MaxKColorableSubgraph

/-- Edge inequality indicator on unordered edges `Sym2 V`: returns `true` iff the two endpoints
of `e` receive distinct colors under `x`. -/
def edgeColorNe {V α : Type*} [DecidableEq α] (x : V → α) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v ↦ decide (x u ≠ x v), fun u v ↦ by
    simp [ne_comm]⟩

/-- Evaluation of `edgeColorNe` on an unordered pair `s(u, v)`. -/
@[simp]
theorem edgeColorNe_mk {V α : Type*} [DecidableEq α] (x : V → α) (u v : V) :
    edgeColorNe x s(u, v) = decide (x u ≠ x v) := by
  simp [edgeColorNe]

/-- Objective function of the Max-$k$-colorable subgraph problem (Sec. 3.3, lines 796–810):
counts the number of edges of `G` whose endpoints are assigned different colors by `x`. -/
noncomputable def maxKColorCost {V α : Type*} [Fintype V] [DecidableEq α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → α) : ℝ :=
  ((G.edgeFinset.filter fun e ↦ edgeColorNe x e = true).card : ℝ)

/-- Sum representation `c(x) = ∑_{(u,v) ∈ E} NEQ(x_u, x_v)` (Sec. 3.3, line 807). -/
theorem maxKColorCost_eq_sum {V α : Type*} [Fintype V] [DecidableEq α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → α) :
    maxKColorCost G x = ∑ e ∈ G.edgeFinset, if edgeColorNe x e = true then (1 : ℝ) else 0 := by
  simp [maxKColorCost, Finset.sum_boole]

/-- Complementary projector representation `c(x) = |E| - ∑_{(u,v) ∈ E} EQ(x_u, x_v)`. -/
theorem maxKColorCost_eq_card_sub_eq {V α : Type*} [Fintype V] [DecidableEq α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → α) :
    maxKColorCost G x =
      (G.edgeFinset.card : ℝ) -
        ∑ e ∈ G.edgeFinset, if edgeColorNe x e = false then (1 : ℝ) else 0 := by
  rw [maxKColorCost_eq_sum]
  have hadd :
      (∑ e ∈ G.edgeFinset, if edgeColorNe x e = true then (1 : ℝ) else 0) +
        (∑ e ∈ G.edgeFinset, if edgeColorNe x e = false then (1 : ℝ) else 0) =
      (G.edgeFinset.card : ℝ) := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ e ∈ G.edgeFinset,
        (if edgeColorNe x e = true then (1 : ℝ) else 0) +
          (if edgeColorNe x e = false then (1 : ℝ) else 0) = 1 := by
      intro e _
      cases edgeColorNe x e <;> norm_num
    rw [Finset.sum_congr rfl hpt]
    simp
  linarith

/-- `maxKColorCost` is bounded above by the number of edges `|E|`. -/
theorem maxKColorCost_le_edgeCount {V α : Type*} [Fintype V] [DecidableEq α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → α) :
    maxKColorCost G x ≤ (G.edgeFinset.card : ℝ) := by
  rw [maxKColorCost]
  exact_mod_cast Finset.card_filter_le G.edgeFinset _

/-- `maxKColorCost G x = |E|` if and only if `x` is a proper coloring of `G`. -/
theorem maxKColorCost_eq_edgeCount_iff {V α : Type*} [Fintype V] [DecidableEq α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → α) :
    maxKColorCost G x = (G.edgeFinset.card : ℝ) ↔ ∀ ⦃u v : V⦄, G.Adj u v → x u ≠ x v := by
  rw [maxKColorCost, Nat.cast_inj, Finset.card_filter_eq_iff]
  constructor
  · intro h u v huv
    have hmem : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huv
    simpa [edgeColorNe] using h s(u, v) hmem
  · intro h e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he
      simpa [edgeColorNe] using h huv

/-- `maxKColorCost` is invariant under post-composing colors with any injective encoding. -/
theorem maxKColorCost_comp_injective {V α β : Type*} [Fintype V]
    [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph V) [DecidableRel G.Adj] {f : α → β} (hf : Function.Injective f)
    (x : V → α) :
    maxKColorCost G (f ∘ x) = maxKColorCost G x := by
  simp only [maxKColorCost]
  congr 2
  refine Finset.filter_congr fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    simp [edgeColorNe, hf.ne_iff]

/-- Every proper `G.Coloring α` achieves the maximum cost `|E|`. -/
theorem maxKColorCost_of_coloring {V α : Type*} [Fintype V] [DecidableEq α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.Coloring α) :
    maxKColorCost G C = (G.edgeFinset.card : ℝ) :=
  (maxKColorCost_eq_edgeCount_iff G C).mpr fun _ _ huv ↦ C.valid huv

/-- For `k = 2` (`Bool`), `maxKColorCost` equals the MaxCut cut-size objective (Sec. 3.3,
line 799). -/
theorem maxKColorCost_bool_eq_cut_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) :
    maxKColorCost G x =
      ((G.edgeFinset.filter fun e ↦ Sym2.lift ⟨fun u v ↦ x u != x v, fun u v ↦ by
        dsimp; cases x u <;> cases x v <;> simp⟩ e = true).card : ℝ) := by
  simp only [maxKColorCost]
  congr 1

end MaxKColorableSubgraph

/-! ### Canonical Qubit Pauli Basis, Site Operators, and Intrinsic $r$-Locality -/

section QubitPauliBasis

/-- Weight (locality) of a Pauli string `pauliString a b`: number of qubit sites where either
the `X`-mask `a` or the `Z`-mask `b` is active. -/
def pauliWeight {ι : Type*} [Fintype ι] (a b : ι → Bool) : ℕ :=
  (Finset.univ.filter fun i : ι ↦ a i || b i).card

/-- Characterization of `pauliWeight` as the cardinality of active sites. -/
theorem pauliWeight_eq_card_filter {ι : Type*} [Fintype ι] (a b : ι → Bool) :
    pauliWeight a b = (Finset.univ.filter fun i : ι ↦ (a i || b i) = true).card := by
  rfl

/-- `pauliWeight 0 0 = 0`. -/
@[simp]
theorem pauliWeight_zero {ι : Type*} [Fintype ι] :
    pauliWeight (0 : ι → Bool) (0 : ι → Bool) = 0 := by
  simp [pauliWeight]

/-- `pauliWeight` of a pure `Z`-string equals its Hamming weight. -/
theorem pauliWeight_zero_left {ι : Type*} [Fintype ι] (b : ι → Bool) :
    pauliWeight (0 : ι → Bool) b = Cslib.BitString.weight b := by
  simp [pauliWeight, Cslib.BitString.weight]

/-- `pauliWeight` of a pure `X`-string equals its Hamming weight. -/
theorem pauliWeight_zero_right {ι : Type*} [Fintype ι] (a : ι → Bool) :
    pauliWeight a (0 : ι → Bool) = Cslib.BitString.weight a := by
  simp [pauliWeight, Cslib.BitString.weight]

/-- `pauliWeight` is bounded by the total number of qubits. -/
theorem pauliWeight_le_card {ι : Type*} [Fintype ι] (a b : ι → Bool) :
    pauliWeight a b ≤ Fintype.card ι :=
  Finset.card_filter_le _ _

/-- Canonical Hilbert-Schmidt Pauli coefficient of an `n`-qubit matrix `H` along
`pauliString a b`. -/
noncomputable def pauliCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix (ι → Bool) (ι → Bool) ℂ) (a b : ι → Bool) : ℂ :=
  ((2 : ℂ) ^ Fintype.card ι)⁻¹ * ((pauliString a b)ᴴ * H).trace

/-- Sum of `signVal (b ⬝ᵥ x)` over all bitstrings `x : ι → Bool` is `2^|ι|` if `b = 0` and
`0` otherwise. -/
theorem sum_signVal_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → Bool) :
    (∑ x : ι → Bool, (signVal (b ⬝ᵥ x) : ℂ)) =
      if b = 0 then (2 : ℂ) ^ Fintype.card ι else 0 := by
  by_cases hb : b = 0
  · subst hb
    have hzero : ∀ x : ι → Bool, (0 : ι → Bool) ⬝ᵥ x = false := fun x ↦ by
      rw [zero_dotProduct]
      rfl
    simp [hzero, signVal_false]
  · rw [ite_eq_right fun hc ↦ absurd hc hb]
    have hex : ∃ i : ι, b i = true := by
      by_contra hall
      push Not at hall
      apply hb
      ext i
      cases hbi : b i
      · rfl
      · exact absurd hbi (hall i)
    rcases hex with ⟨i₀, hi₀⟩
    let e : ι → Bool := fun i ↦ decide (i = i₀)
    have hdot : b ⬝ᵥ e = true := by
      simpa [e, hi₀] using dotProduct_indicator_right b i₀
    have hshift :
        (∑ x : ι → Bool, (signVal (b ⬝ᵥ x) : ℂ)) =
          ∑ x : ι → Bool, (signVal (b ⬝ᵥ (x + e)) : ℂ) :=
      (Equiv.sum_comp (Equiv.addRight e) fun x ↦ (signVal (b ⬝ᵥ x) : ℂ)).symm
    have hneg : ∀ x : ι → Bool,
        (signVal (b ⬝ᵥ (x + e)) : ℂ) = -(signVal (b ⬝ᵥ x) : ℂ) := by
      intro x
      have hd : b ⬝ᵥ (x + e) = ((b ⬝ᵥ x) ^^ (b ⬝ᵥ e)) := by
        rw [dotProduct_add]
        rfl
      rw [hd, hdot, signVal_xor, signVal_true]
      push_cast
      ring
    have hS : (∑ x : ι → Bool, (signVal (b ⬝ᵥ x) : ℂ)) =
        -(∑ x : ι → Bool, (signVal (b ⬝ᵥ x) : ℂ)) := by
      calc
        ∑ x : ι → Bool, (signVal (b ⬝ᵥ x) : ℂ)
            = ∑ x : ι → Bool, (signVal (b ⬝ᵥ (x + e)) : ℂ) := hshift
        _ = ∑ x : ι → Bool, -(signVal (b ⬝ᵥ x) : ℂ) :=
            Finset.sum_congr rfl fun x _ ↦ hneg x
        _ = -(∑ x : ι → Bool, (signVal (b ⬝ᵥ x) : ℂ)) := Finset.sum_neg_distrib _
    have h2 : (2 : ℂ) * (∑ x : ι → Bool, (signVal (b ⬝ᵥ x) : ℂ)) = 0 := by
      linear_combination hS
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Hilbert-Schmidt orthogonality of `Cslib.Quantum.pauliString`. -/
theorem trace_pauliString_conjTranspose_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b a' b' : ι → Bool) :
    ((pauliString a b)ᴴ * pauliString a' b').trace =
      if a = a' ∧ b = b' then (2 : ℂ) ^ Fintype.card ι else 0 := by
  have hmul : (pauliString a b)ᴴ * pauliString a' b' =
      pauliZPow b * pauliXPow (a + a') * pauliZPow b' := by
    rw [pauliString, pauliString, Matrix.conjTranspose_mul,
      (pauliXPow_isHermitian a).eq, (pauliZPow_isHermitian b).eq]
    calc
      pauliZPow b * pauliXPow a * (pauliXPow a' * pauliZPow b')
          = pauliZPow b * (pauliXPow a * pauliXPow a') * pauliZPow b' := by
              simp [Matrix.mul_assoc]
      _ = pauliZPow b * pauliXPow (a + a') * pauliZPow b' := by rw [pauliXPow_mul]
  rw [hmul, Matrix.trace_mul_cycle, pauliZPow_mul]
  by_cases ha : a = a'
  · subst ha
    rw [boolVec_add_self, pauliXPow_zero, Matrix.mul_one]
    have htr : (pauliZPow (b' + b)).trace = ∑ x : ι → Bool, (signVal ((b' + b) ⬝ᵥ x) : ℂ) := by
      simp [Matrix.trace, pauliZPow_apply]
    rw [htr, sum_signVal_dotProduct]
    by_cases hb : b = b'
    · subst hb
      rw [boolVec_add_self]
      simp
    · have hb' : b' + b ≠ 0 := fun h ↦ hb (boolVec_add_eq_zero.mp h).symm
      simp [hb, hb']
  · have hne : a + a' ≠ 0 := fun h ↦ ha (boolVec_add_eq_zero.mp h)
    have hdiag : ∀ x : ι → Bool, (pauliZPow (b' + b) * pauliXPow (a + a')) x x = 0 := by
      intro x
      simp only [Matrix.mul_apply, pauliZPow_apply, pauliXPow_apply]
      apply Finset.sum_eq_zero
      intro y _
      by_cases hxy : x = y
      · subst hxy
        have hne' : x ≠ x + (a + a') := by
          intro heq
          have h1 := congrArg (fun v ↦ x + v) heq.symm
          rw [← add_assoc, boolVec_add_self, zero_add] at h1
          exact hne h1
        simp [hne']
      · simp [hxy]
    simp [Matrix.trace, hdiag, ha]

/-- Orthogonality of `pauliCoeff` on basis Pauli strings. -/
@[simp]
theorem pauliCoeff_pauliString {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b a' b' : ι → Bool) :
    pauliCoeff (pauliString a b) a' b' = if a' = a ∧ b' = b then 1 else 0 := by
  rw [pauliCoeff, trace_pauliString_conjTranspose_mul]
  split_ifs
  · field_simp
  · simp

/-- `pauliCoeff` of the zero matrix is zero. -/
@[simp]
theorem pauliCoeff_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → Bool) :
    pauliCoeff (0 : Matrix (ι → Bool) (ι → Bool) ℂ) a b = 0 := by
  simp [pauliCoeff]

/-- `pauliCoeff` is additive. -/
theorem pauliCoeff_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₁ H₂ : Matrix (ι → Bool) (ι → Bool) ℂ) (a b : ι → Bool) :
    pauliCoeff (H₁ + H₂) a b = pauliCoeff H₁ a b + pauliCoeff H₂ a b := by
  simp [pauliCoeff, Matrix.trace_add, mul_add]

/-- `pauliCoeff` respects subtraction. -/
theorem pauliCoeff_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₁ H₂ : Matrix (ι → Bool) (ι → Bool) ℂ) (a b : ι → Bool) :
    pauliCoeff (H₁ - H₂) a b = pauliCoeff H₁ a b - pauliCoeff H₂ a b := by
  simp [pauliCoeff, Matrix.trace_sub, mul_sub]

/-- `pauliCoeff` respects negation. -/
theorem pauliCoeff_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix (ι → Bool) (ι → Bool) ℂ) (a b : ι → Bool) :
    pauliCoeff (-H) a b = -pauliCoeff H a b := by
  simp [pauliCoeff, Matrix.trace_neg]

/-- `pauliCoeff` respects scalar multiplication. -/
theorem pauliCoeff_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) (H : Matrix (ι → Bool) (ι → Bool) ℂ) (a b : ι → Bool) :
    pauliCoeff (c • H) a b = c * pauliCoeff H a b := by
  simp [pauliCoeff, Matrix.trace_smul, smul_eq_mul]
  ring

/-- `pauliCoeff` distributes over finite sums. -/
theorem pauliCoeff_sum {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (f : α → Matrix (ι → Bool) (ι → Bool) ℂ) (a b : ι → Bool) :
    pauliCoeff (∑ x ∈ s, f x) a b = ∑ x ∈ s, pauliCoeff (f x) a b := by
  simp [pauliCoeff, Matrix.trace_sum, Finset.mul_sum]

/-- `pauliCoeff` of the identity matrix `1 = pauliString 0 0`. -/
@[simp]
theorem pauliCoeff_one {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → Bool) :
    pauliCoeff (1 : Matrix (ι → Bool) (ι → Bool) ℂ) a b = if a = 0 ∧ b = 0 then 1 else 0 := by
  have h1 : (1 : Matrix (ι → Bool) (ι → Bool) ℂ) = pauliString 0 0 := by
    simp [pauliString, pauliXPow_zero, pauliZPow_zero]
  rw [h1, pauliCoeff_pauliString]

/-- `pauliCoeff` of `pauliZPow c = pauliString 0 c`. -/
@[simp]
theorem pauliCoeff_pauliZPow {ι : Type*} [Fintype ι] [DecidableEq ι] (c a b : ι → Bool) :
    pauliCoeff (pauliZPow c) a b = if a = 0 ∧ b = c then 1 else 0 := by
  have h : pauliZPow c = pauliString 0 c := by simp [pauliString, pauliXPow_zero]
  rw [h, pauliCoeff_pauliString]

/-- `pauliCoeff` of `pauliXPow c = pauliString c 0`. -/
@[simp]
theorem pauliCoeff_pauliXPow {ι : Type*} [Fintype ι] [DecidableEq ι] (c a b : ι → Bool) :
    pauliCoeff (pauliXPow c) a b = if a = c ∧ b = 0 then 1 else 0 := by
  have h : pauliXPow c = pauliString c 0 := by simp [pauliString, pauliZPow_zero]
  rw [h, pauliCoeff_pauliString]

/-- Exact Pauli-basis reconstruction: every `n`-qubit matrix equals the sum of its Pauli
coefficients times `pauliString a b`. -/
theorem pauli_reconstruction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix (ι → Bool) (ι → Bool) ℂ) :
    H = ∑ a : ι → Bool, ∑ b : ι → Bool, pauliCoeff H a b • pauliString a b := by
  ext y z
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pauliCoeff, pauliString_apply]
  have htr : ∀ a b : ι → Bool,
      ((pauliString a b)ᴴ * H).trace =
        ∑ w : ι → Bool, (signVal (b ⬝ᵥ w) : ℂ) * H (w + a) w := by
    intro a b
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_pauliString_apply]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hinner : ∀ u : ι → Bool,
        (if w = u + a then (signVal (b ⬝ᵥ w) : ℂ) else 0) * H u w =
          if u = w + a then (signVal (b ⬝ᵥ w) : ℂ) * H (w + a) w else 0 := by
      intro u
      have hiff : w = u + a ↔ u = w + a := by
        constructor <;> intro h
        · rw [h, add_assoc, boolVec_add_self, add_zero]
        · rw [h, add_assoc, boolVec_add_self, add_zero]
      split_ifs with h1 h2 h3
      · rw [h2]
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h3) h1
      · simp
    simp [hinner]
  simp_rw [htr]
  have houter : ∀ a : ι → Bool,
      (∑ b : ι → Bool,
        ((2 : ℂ) ^ Fintype.card ι)⁻¹ *
          (∑ w : ι → Bool, (signVal (b ⬝ᵥ w) : ℂ) * H (w + a) w) *
          if z = y + a then (signVal (b ⬝ᵥ z) : ℂ) else 0) =
      if a = y + z then H y z else 0 := by
    intro a
    by_cases ha : z = y + a
    · have ha' : a = y + z := by
        rw [ha, ← add_assoc, boolVec_add_self, zero_add]
      have hlhs :
          (∑ b : ι → Bool,
            ((2 : ℂ) ^ Fintype.card ι)⁻¹ *
              (∑ w : ι → Bool, (signVal (b ⬝ᵥ w) : ℂ) * H (w + a) w) *
              if z = y + a then (signVal (b ⬝ᵥ z) : ℂ) else 0) =
          ∑ b : ι → Bool,
            ((2 : ℂ) ^ Fintype.card ι)⁻¹ *
              (∑ w : ι → Bool, (signVal (b ⬝ᵥ w) : ℂ) * H (w + a) w) *
              (signVal (b ⬝ᵥ z) : ℂ) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        split_ifs
        rfl
      rw [hlhs]
      have hrhs : (if a = y + z then H y z else 0) = H y z := by
        split_ifs
        rfl
      rw [hrhs]
      have hswap :
          (∑ b : ι → Bool,
            ((2 : ℂ) ^ Fintype.card ι)⁻¹ *
              (∑ w : ι → Bool, (signVal (b ⬝ᵥ w) : ℂ) * H (w + a) w) *
              (signVal (b ⬝ᵥ z) : ℂ)) =
          ((2 : ℂ) ^ Fintype.card ι)⁻¹ *
            ∑ w : ι → Bool,
              H (w + a) w * (∑ b : ι → Bool, (signVal ((w + z) ⬝ᵥ b) : ℂ)) := by
        rw [Finset.mul_sum]
        calc
          ∑ b : ι → Bool,
              ((2 : ℂ) ^ Fintype.card ι)⁻¹ *
                (∑ w : ι → Bool, (signVal (b ⬝ᵥ w) : ℂ) * H (w + a) w) *
                (signVal (b ⬝ᵥ z) : ℂ)
              = ∑ b : ι → Bool, ∑ w : ι → Bool,
                  ((2 : ℂ) ^ Fintype.card ι)⁻¹ *
                    (H (w + a) w * (signVal ((w + z) ⬝ᵥ b) : ℂ)) := by
                refine Finset.sum_congr rfl fun b _ ↦ ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun w _ ↦ ?_
                have hs : (signVal (b ⬝ᵥ w) : ℂ) * (signVal (b ⬝ᵥ z) : ℂ) =
                    (signVal ((w + z) ⬝ᵥ b) : ℂ) := by
                  have hdot : (w + z) ⬝ᵥ b = ((b ⬝ᵥ w) ^^ (b ⬝ᵥ z)) := by
                    rw [add_dotProduct, dotProduct_comm w b, dotProduct_comm z b]
                    rfl
                  rw [hdot, signVal_xor]
                  push_cast
                  rfl
                calc
                  ((2 : ℂ) ^ Fintype.card ι)⁻¹ * ((signVal (b ⬝ᵥ w) : ℂ) * H (w + a) w) *
                      (signVal (b ⬝ᵥ z) : ℂ)
                      = ((2 : ℂ) ^ Fintype.card ι)⁻¹ *
                          (H (w + a) w * ((signVal (b ⬝ᵥ w) : ℂ) * (signVal (b ⬝ᵥ z) : ℂ))) := by
                        ring
                  _ = ((2 : ℂ) ^ Fintype.card ι)⁻¹ *
                        (H (w + a) w * (signVal ((w + z) ⬝ᵥ b) : ℂ)) := by rw [hs]
          _ = ∑ w : ι → Bool, ∑ b : ι → Bool,
                ((2 : ℂ) ^ Fintype.card ι)⁻¹ *
                  (H (w + a) w * (signVal ((w + z) ⬝ᵥ b) : ℂ)) := Finset.sum_comm
          _ = ∑ w : ι → Bool, ((2 : ℂ) ^ Fintype.card ι)⁻¹ *
                (H (w + a) w * ∑ b : ι → Bool, (signVal ((w + z) ⬝ᵥ b) : ℂ)) := by
                refine Finset.sum_congr rfl fun w _ ↦ ?_
                rw [← Finset.mul_sum, ← Finset.mul_sum]
      rw [hswap]
      have hsumw : ∀ w : ι → Bool,
          H (w + a) w * (∑ b : ι → Bool, (signVal ((w + z) ⬝ᵥ b) : ℂ)) =
            if w = z then H y z * (2 : ℂ) ^ Fintype.card ι else 0 := by
        intro w
        rw [sum_signVal_dotProduct]
        by_cases hw : w = z
        · have hza : w + a = y := by
            rw [hw, ha', add_comm y z, ← add_assoc, boolVec_add_self, zero_add]
          rw [hw, boolVec_add_self]
          simp [hza, ← hw]
        · have hne : w + z ≠ 0 := fun h ↦ hw (boolVec_add_eq_zero.mp h)
          simp [hw, hne]
      rw [Finset.sum_congr rfl fun w _ ↦ hsumw w]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hpow : ((2 : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hpow]
    · have ha' : a ≠ y + z := by
        intro heq
        apply ha
        rw [heq, ← add_assoc, boolVec_add_self, zero_add]
      simp [ha, ha']
  rw [Finset.sum_congr rfl fun a _ ↦ houter a]
  simp

/-- Uniqueness of Pauli-basis coefficients: if `H = ∑ a b, c a b • pauliString a b`, then
`pauliCoeff H a b = c a b`. -/
theorem pauliCoeff_eq_of_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix (ι → Bool) (ι → Bool) ℂ} {c : (ι → Bool) → (ι → Bool) → ℂ}
    (hH : H = ∑ a : ι → Bool, ∑ b : ι → Bool, c a b • pauliString a b) (a b : ι → Bool) :
    pauliCoeff H a b = c a b := by
  rw [hH, pauliCoeff_sum]
  simp only [pauliCoeff_sum, pauliCoeff_smul, pauliCoeff_pauliString, mul_ite, mul_one, mul_zero]
  have hinner : ∀ x : ι → Bool,
      (∑ x_1 : ι → Bool, if a = x ∧ b = x_1 then c x x_1 else 0) =
        if a = x then c x b else 0 := by
    intro x
    by_cases hx : a = x
    · subst hx
      simp
    · simp [hx]
  rw [Finset.sum_congr rfl fun x _ ↦ hinner x]
  simp

/-- Master bitflip gauge transformation law on Pauli coefficients (Sec. 2.1 Eq. (3),
Sec. 4.1 Eq. (14), Sec. 4.2.3): conjugating any qubit operator `H` by `pauliXPow y` multiplies
each Pauli coefficient `(a, b)` by `(-1)^(y · b)`. -/
theorem pauliCoeff_gaugeTransform_pauliXPow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → Bool) (H : Matrix (ι → Bool) (ι → Bool) ℂ) (a b : ι → Bool) :
    pauliCoeff (gaugeTransform (pauliXPow y) H) a b =
      (signVal (y ⬝ᵥ b) : ℂ) * pauliCoeff H a b := by
  rw [pauliCoeff, pauliCoeff, gaugeTransform, (pauliXPow_isHermitian y).eq]
  have htr : ((pauliString a b)ᴴ * (pauliXPow y * H * pauliXPow y)).trace =
      ((pauliXPow y * (pauliString a b)ᴴ * pauliXPow y) * H).trace := by
    calc
      ((pauliString a b)ᴴ * (pauliXPow y * H * pauliXPow y)).trace
          = ((pauliString a b)ᴴ * (pauliXPow y * H) * pauliXPow y).trace := by
              simp [Matrix.mul_assoc]
      _ = (pauliXPow y * ((pauliString a b)ᴴ * (pauliXPow y * H))).trace :=
            Matrix.trace_mul_comm _ _
      _ = ((pauliXPow y * (pauliString a b)ᴴ * pauliXPow y) * H).trace := by
            simp [Matrix.mul_assoc]
  have hconj : pauliXPow y * (pauliString a b)ᴴ * pauliXPow y =
      (signVal (y ⬝ᵥ b) : ℂ) • (pauliString a b)ᴴ := by
    rw [pauliString, Matrix.conjTranspose_mul, (pauliXPow_isHermitian a).eq,
      (pauliZPow_isHermitian b).eq]
    have hcomm : pauliXPow y * pauliZPow b =
        (signVal (y ⬝ᵥ b) : ℂ) • (pauliZPow b * pauliXPow y) := by
      rw [pauliZPow_mul_pauliXPow, smul_smul]
      have hs : (signVal (y ⬝ᵥ b) : ℂ) * (signVal (y ⬝ᵥ b) : ℂ) = 1 := by
        exact_mod_cast signVal_mul_self (y ⬝ᵥ b)
      rw [hs, one_smul]
    calc
      pauliXPow y * (pauliZPow b * pauliXPow a) * pauliXPow y
          = (pauliXPow y * pauliZPow b) * (pauliXPow a * pauliXPow y) := by
              simp [Matrix.mul_assoc]
      _ = ((signVal (y ⬝ᵥ b) : ℂ) • (pauliZPow b * pauliXPow y)) *
            (pauliXPow a * pauliXPow y) := by rw [hcomm]
      _ = (signVal (y ⬝ᵥ b) : ℂ) •
            (pauliZPow b * (pauliXPow y * pauliXPow a * pauliXPow y)) := by
              simp [Matrix.mul_assoc]
      _ = (signVal (y ⬝ᵥ b) : ℂ) • (pauliZPow b * pauliXPow a) := by
            rw [pauliXPow_mul, pauliXPow_mul, add_comm y a, add_assoc,
              boolVec_add_self, add_zero]
  rw [htr, hconj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  ring

/-- Single-qubit Pauli `X_i` acting on site `i : ι`. -/
noncomputable def singleQubitX {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  pauliXPow (fun j ↦ decide (j = i))

/-- Single-qubit Pauli `Z_i` acting on site `i : ι`. -/
noncomputable def singleQubitZ {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  pauliZPow (fun j ↦ decide (j = i))

/-- Single-qubit Pauli `Y_i = i X_i Z_i` acting on site `i : ι` (matches `Cslib.Quantum.pauliY`). -/
noncomputable def singleQubitY {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  Complex.I • pauliString (fun j ↦ decide (j = i)) (fun j ↦ decide (j = i))

/-- `singleQubitX i` as a `pauliXPow` mask supported at site `i`. -/
theorem singleQubitX_eq_pauliXPow {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    singleQubitX i = pauliXPow (fun j ↦ decide (j = i)) := by
  rw [singleQubitX]

/-- `singleQubitZ i` as a `pauliZPow` mask supported at site `i`. -/
theorem singleQubitZ_eq_pauliZPow {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    singleQubitZ i = pauliZPow (fun j ↦ decide (j = i)) := by
  rw [singleQubitZ]

/-- `singleQubitY i` as `i • pauliString` supported at site `i`. -/
theorem singleQubitY_eq_smul_pauliString {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    singleQubitY i =
      Complex.I • pauliString (fun j ↦ decide (j = i)) (fun j ↦ decide (j = i)) := by
  rw [singleQubitY]

/-- Entrywise evaluation of `singleQubitX i`. -/
theorem singleQubitX_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (x y : ι → Bool) :
    singleQubitX i x y = if y = x + (fun j ↦ decide (j = i)) then 1 else 0 := by
  rw [singleQubitX, pauliXPow_apply]

/-- Entrywise evaluation of `singleQubitZ i`. -/
theorem singleQubitZ_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (x y : ι → Bool) :
    singleQubitZ i x y = if x = y then (signVal (y i) : ℂ) else 0 := by
  rw [singleQubitZ, pauliZPow_apply, dotProduct_indicator_left]

/-- `singleQubitX i` is Hermitian. -/
theorem singleQubitX_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    (singleQubitX i).IsHermitian := by
  rw [singleQubitX]
  exact pauliXPow_isHermitian _

/-- `singleQubitZ i` is Hermitian. -/
theorem singleQubitZ_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    (singleQubitZ i).IsHermitian := by
  rw [singleQubitZ]
  exact pauliZPow_isHermitian _

/-- `singleQubitY i` is Hermitian. -/
theorem singleQubitY_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    (singleQubitY i).IsHermitian := by
  rw [singleQubitY, Matrix.IsHermitian, Matrix.conjTranspose_smul, pauliString,
    Matrix.conjTranspose_mul, (pauliXPow_isHermitian _).eq, (pauliZPow_isHermitian _).eq,
    pauliZPow_mul_pauliXPow]
  have hdot : (fun j : ι ↦ decide (j = i)) ⬝ᵥ (fun j : ι ↦ decide (j = i)) = true := by
    simpa using dotProduct_indicator_left i (fun j ↦ decide (j = i))
  rw [hdot, signVal_true, smul_smul]
  simp

/-- `singleQubitX i * singleQubitX i = 1`. -/
@[simp]
theorem singleQubitX_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    singleQubitX i * singleQubitX i = 1 := by
  rw [singleQubitX]
  exact pauliXPow_mul_self _

/-- `singleQubitZ i * singleQubitZ i = 1`. -/
@[simp]
theorem singleQubitZ_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    singleQubitZ i * singleQubitZ i = 1 := by
  rw [singleQubitZ]
  exact pauliZPow_mul_self _

/-- `singleQubitY i * singleQubitY i = 1`. -/
@[simp]
theorem singleQubitY_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    singleQubitY i * singleQubitY i = 1 := by
  let e : ι → Bool := fun j ↦ decide (j = i)
  have hdot : e ⬝ᵥ e = true := by
    simpa [e] using dotProduct_indicator_left i e
  have hcomm : pauliZPow e * pauliXPow e = -(pauliXPow e * pauliZPow e) := by
    rw [pauliZPow_mul_pauliXPow, hdot, signVal_true]
    simp
  change (Complex.I • (pauliXPow e * pauliZPow e)) * (Complex.I • (pauliXPow e * pauliZPow e)) = 1
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
  calc
    (-1 : ℂ) • ((pauliXPow e * pauliZPow e) * (pauliXPow e * pauliZPow e))
        = (-1 : ℂ) • (pauliXPow e * (pauliZPow e * pauliXPow e) * pauliZPow e) := by
            simp [Matrix.mul_assoc]
    _ = (-1 : ℂ) • (pauliXPow e * (-(pauliXPow e * pauliZPow e)) * pauliZPow e) := by
            rw [hcomm]
    _ = (pauliXPow e * pauliXPow e) * (pauliZPow e * pauliZPow e) := by
            simp [Matrix.mul_assoc]
    _ = 1 := by
            rw [pauliXPow_mul_self, pauliZPow_mul_self, Matrix.mul_one]

/-- Pairwise commutativity of `singleQubitZ`. -/
theorem singleQubitZ_commute {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    Commute (singleQubitZ i) (singleQubitZ j) := by
  rw [Commute, SemiconjBy, singleQubitZ, singleQubitZ, pauliZPow_mul, pauliZPow_mul, add_comm]

/-- Pairwise commutativity of `singleQubitX`. -/
theorem singleQubitX_commute {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    Commute (singleQubitX i) (singleQubitX j) := by
  rw [Commute, SemiconjBy, singleQubitX, singleQubitX, pauliXPow_mul, pauliXPow_mul, add_comm]

/-- Product of `singleQubitZ i` over a finset `S` equals `pauliZPow (fun j ↦ decide (j ∈ S))`. -/
theorem noncommProd_singleQubitZ {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    S.noncommProd singleQubitZ (by intro i _ j _ _; exact singleQubitZ_commute i j) =
      pauliZPow (fun j ↦ decide (j ∈ S)) := by
  induction S using Finset.induction_on with
  | empty =>
    have h0 : (fun j : ι ↦ decide (j ∈ (∅ : Finset ι))) = 0 := by ext j; rfl
    rw [h0, pauliZPow_zero]
    simp
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem s a singleQubitZ
      (by intro i _ j _ _; exact singleQubitZ_commute i j) ha, ih, singleQubitZ, pauliZPow_mul]
    congr 1
    ext j
    change xor (decide (j = a)) (decide (j ∈ s)) = decide (j ∈ insert a s)
    by_cases hja : j = a
    · subst hja; simp [ha]
    · simp [hja]

/-- Product of `singleQubitX i` over a finset `S` equals `pauliXPow (fun j ↦ decide (j ∈ S))`. -/
theorem noncommProd_singleQubitX {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    S.noncommProd singleQubitX (by intro i _ j _ _; exact singleQubitX_commute i j) =
      pauliXPow (fun j ↦ decide (j ∈ S)) := by
  induction S using Finset.induction_on with
  | empty =>
    have h0 : (fun j : ι ↦ decide (j ∈ (∅ : Finset ι))) = 0 := by ext j; rfl
    rw [h0, pauliXPow_zero]
    simp
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem s a singleQubitX
      (by intro i _ j _ _; exact singleQubitX_commute i j) ha, ih, singleQubitX, pauliXPow_mul]
    congr 1
    ext j
    change xor (decide (j = a)) (decide (j ∈ s)) = decide (j ∈ insert a s)
    by_cases hja : j = a
    · subst hja; simp [ha]
    · simp [hja]

/-- Intrinsic `r`-locality predicate for a multi-qubit operator `H`: every nonzero term in its
canonical Pauli-basis expansion has weight at most `r`. -/
def IsLocalQubitOp {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℕ)
    (H : Matrix (ι → Bool) (ι → Bool) ℂ) : Prop :=
  ∀ a b : ι → Bool, pauliCoeff H a b ≠ 0 → pauliWeight a b ≤ r

/-- Characterization of `IsLocalQubitOp`. -/
theorem isLocalQubitOp_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    {H : Matrix (ι → Bool) (ι → Bool) ℂ} :
    IsLocalQubitOp r H ↔ ∀ a b : ι → Bool, pauliCoeff H a b ≠ 0 → pauliWeight a b ≤ r := by
  rw [IsLocalQubitOp]

/-- Exact `r`-locality predicate: `H` is `r`-local and has at least one nonzero Pauli term of
weight `r`. -/
def HasExactQubitLocality {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℕ)
    (H : Matrix (ι → Bool) (ι → Bool) ℂ) : Prop :=
  IsLocalQubitOp r H ∧ ∃ a b : ι → Bool, pauliCoeff H a b ≠ 0 ∧ pauliWeight a b = r

/-- Characterization of `HasExactQubitLocality`. -/
theorem hasExactQubitLocality_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    {H : Matrix (ι → Bool) (ι → Bool) ℂ} :
    HasExactQubitLocality r H ↔
      IsLocalQubitOp r H ∧ ∃ a b : ι → Bool, pauliCoeff H a b ≠ 0 ∧ pauliWeight a b = r := by
  rw [HasExactQubitLocality]

/-- Number of nonzero Pauli-basis terms of `H`. -/
noncomputable def pauliSupportCount {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix (ι → Bool) (ι → Bool) ℂ) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : (ι → Bool) × (ι → Bool) ↦ pauliCoeff H p.1 p.2 ≠ 0).card

/-- Cardinality characterization of `pauliSupportCount` against any decidable predicate `P`
matching the nonzero Pauli support. -/
theorem pauliSupportCount_eq_card_filter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix (ι → Bool) (ι → Bool) ℂ) (P : (ι → Bool) × (ι → Bool) → Prop) [DecidablePred P]
    (hP : ∀ p, pauliCoeff H p.1 p.2 ≠ 0 ↔ P p) :
    pauliSupportCount H = (Finset.univ.filter P).card := by
  classical
  rw [pauliSupportCount]
  congr 1
  ext p
  simp [hP]

/-- Zero operator is `r`-local for any `r`. -/
theorem isLocalQubitOp_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℕ) :
    IsLocalQubitOp r (0 : Matrix (ι → Bool) (ι → Bool) ℂ) := by
  intro a b h
  simp at h

/-- Identity operator is `r`-local for any `r`. -/
theorem isLocalQubitOp_one {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℕ) :
    IsLocalQubitOp r (1 : Matrix (ι → Bool) (ι → Bool) ℂ) := by
  intro a b h
  rw [pauliCoeff_one] at h
  have hab : a = 0 ∧ b = 0 := by
    by_contra hne
    exact h (ite_eq_right fun hc ↦ absurd hc hne)
  rcases hab with ⟨rfl, rfl⟩
  simp

/-- Monotonicity of `IsLocalQubitOp` in `r`. -/
theorem isLocalQubitOp_mono {ι : Type*} [Fintype ι] [DecidableEq ι] {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) {H : Matrix (ι → Bool) (ι → Bool) ℂ} (hH : IsLocalQubitOp r₁ H) :
    IsLocalQubitOp r₂ H :=
  fun a b hab ↦ le_trans (hH a b hab) hr

/-- Closure of `IsLocalQubitOp r` under addition. -/
theorem isLocalQubitOp_add {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    {H₁ H₂ : Matrix (ι → Bool) (ι → Bool) ℂ}
    (h₁ : IsLocalQubitOp r H₁) (h₂ : IsLocalQubitOp r H₂) :
    IsLocalQubitOp r (H₁ + H₂) := by
  intro a b h
  rw [pauliCoeff_add] at h
  by_cases h1 : pauliCoeff H₁ a b = 0
  · rw [h1, zero_add] at h
    exact h₂ a b h
  · exact h₁ a b h1

/-- Closure of `IsLocalQubitOp r` under subtraction. -/
theorem isLocalQubitOp_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    {H₁ H₂ : Matrix (ι → Bool) (ι → Bool) ℂ}
    (h₁ : IsLocalQubitOp r H₁) (h₂ : IsLocalQubitOp r H₂) :
    IsLocalQubitOp r (H₁ - H₂) := by
  intro a b h
  rw [pauliCoeff_sub] at h
  by_cases h1 : pauliCoeff H₁ a b = 0
  · rw [h1, zero_sub, neg_ne_zero] at h
    exact h₂ a b h
  · exact h₁ a b h1

/-- Closure of `IsLocalQubitOp r` under scalar multiplication. -/
theorem isLocalQubitOp_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (c : ℂ) {H : Matrix (ι → Bool) (ι → Bool) ℂ} (hH : IsLocalQubitOp r H) :
    IsLocalQubitOp r (c • H) := by
  intro a b h
  rw [pauliCoeff_smul] at h
  exact hH a b (right_ne_zero_of_mul h)

/-- Closure of `IsLocalQubitOp r` under finite sums. -/
theorem isLocalQubitOp_sum {ι α : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (s : Finset α) (f : α → Matrix (ι → Bool) (ι → Bool) ℂ)
    (hf : ∀ x ∈ s, IsLocalQubitOp r (f x)) :
    IsLocalQubitOp r (∑ x ∈ s, f x) := by
  intro a b h
  rw [pauliCoeff_sum] at h
  obtain ⟨x, hx, hfx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact hf x hx a b hfx

/-- A single `pauliString a b` is `r`-local whenever `pauliWeight a b ≤ r`. -/
theorem isLocalQubitOp_pauliString {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (a b : ι → Bool) (h : pauliWeight a b ≤ r) :
    IsLocalQubitOp r (pauliString a b) := by
  intro a' b' hne
  rw [pauliCoeff_pauliString] at hne
  have heq : a' = a ∧ b' = b := by
    by_contra hc
    exact hne (ite_eq_right fun h1 ↦ absurd h1 hc)
  rcases heq with ⟨rfl, rfl⟩
  exact h

/-- `singleQubitX i` is 1-local. -/
theorem isLocalQubitOp_singleQubitX {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    IsLocalQubitOp 1 (singleQubitX i) := by
  have h : singleQubitX i = pauliString (fun j ↦ decide (j = i)) 0 := by
    simp [singleQubitX, pauliString, pauliZPow_zero]
  rw [h]
  refine isLocalQubitOp_pauliString _ _ ?_
  have hf : (Finset.univ.filter fun j : ι ↦ decide (j = i) || (0 : ι → Bool) j) = {i} := by
    ext j; simp
  rw [pauliWeight, hf]
  simp

/-- `singleQubitZ i` is 1-local. -/
theorem isLocalQubitOp_singleQubitZ {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    IsLocalQubitOp 1 (singleQubitZ i) := by
  have h : singleQubitZ i = pauliString 0 (fun j ↦ decide (j = i)) := by
    simp [singleQubitZ, pauliString, pauliXPow_zero]
  rw [h]
  refine isLocalQubitOp_pauliString _ _ ?_
  have hf : (Finset.univ.filter fun j : ι ↦ (0 : ι → Bool) j || decide (j = i)) = {i} := by
    ext j; simp
  rw [pauliWeight, hf]
  simp

/-- `singleQubitY i` is 1-local. -/
theorem isLocalQubitOp_singleQubitY {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    IsLocalQubitOp 1 (singleQubitY i) := by
  rw [singleQubitY]
  refine isLocalQubitOp_smul _ (isLocalQubitOp_pauliString _ _ ?_)
  have hf : (Finset.univ.filter fun j : ι ↦ decide (j = i) || decide (j = i)) = {i} := by
    ext j; simp
  rw [pauliWeight, hf]
  simp

/-- Product of two `singleQubitZ` operators is 2-local. -/
theorem isLocalQubitOp_singleQubitZ_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    IsLocalQubitOp 2 (singleQubitZ i * singleQubitZ j) := by
  rw [singleQubitZ, singleQubitZ, pauliZPow_mul]
  have h : pauliZPow ((fun k ↦ decide (k = i)) + fun k ↦ decide (k = j)) =
      pauliString 0 ((fun k ↦ decide (k = i)) + fun k ↦ decide (k = j)) := by
    simp [pauliString, pauliXPow_zero]
  rw [h]
  refine isLocalQubitOp_pauliString _ _ ?_
  have hsub : (Finset.univ.filter fun k : ι ↦
      (0 : ι → Bool) k || ((fun k ↦ decide (k = i)) + fun k ↦ decide (k = j)) k) ⊆ {i, j} := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply,
      Finset.mem_insert, Finset.mem_singleton] at hk ⊢
    by_contra hne
    push Not at hne
    have hval : ((fun k ↦ decide (k = i)) + fun k ↦ decide (k = j)) k = false := by
      change xor (decide (k = i)) (decide (k = j)) = false
      simp [hne.1, hne.2]
    rw [hval] at hk
    exact Bool.false_ne_true hk
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- Bitflip gauge transforms preserve the exact Pauli support predicate. -/
theorem pauliCoeff_gaugeTransform_pauliXPow_ne_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → Bool) (H : Matrix (ι → Bool) (ι → Bool) ℂ) (a b : ι → Bool) :
    pauliCoeff (gaugeTransform (pauliXPow y) H) a b ≠ 0 ↔ pauliCoeff H a b ≠ 0 := by
  rw [pauliCoeff_gaugeTransform_pauliXPow]
  have hs : (signVal (y ⬝ᵥ b) : ℂ) ≠ 0 := by
    cases y ⬝ᵥ b <;> simp [signVal_false, signVal_true]
  exact ⟨right_ne_zero_of_mul, fun h ↦ mul_ne_zero hs h⟩

/-- Bitflip gauge transforms preserve `r`-locality. -/
theorem isLocalQubitOp_gaugeTransform_pauliXPow_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → Bool) (r : ℕ) (H : Matrix (ι → Bool) (ι → Bool) ℂ) :
    IsLocalQubitOp r (gaugeTransform (pauliXPow y) H) ↔ IsLocalQubitOp r H := by
  simp only [IsLocalQubitOp, pauliCoeff_gaugeTransform_pauliXPow_ne_zero_iff]

/-- Bitflip gauge transforms preserve exact `r`-locality. -/
theorem hasExactQubitLocality_gaugeTransform_pauliXPow_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → Bool) (r : ℕ) (H : Matrix (ι → Bool) (ι → Bool) ℂ) :
    HasExactQubitLocality r (gaugeTransform (pauliXPow y) H) ↔ HasExactQubitLocality r H := by
  simp only [HasExactQubitLocality, isLocalQubitOp_gaugeTransform_pauliXPow_iff,
    pauliCoeff_gaugeTransform_pauliXPow_ne_zero_iff]

/-- Bitflip gauge transforms preserve the number of nonzero Pauli terms. -/
theorem pauliSupportCount_gaugeTransform_pauliXPow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → Bool) (H : Matrix (ι → Bool) (ι → Bool) ℂ) :
    pauliSupportCount (gaugeTransform (pauliXPow y) H) = pauliSupportCount H := by
  classical
  simp only [pauliSupportCount]
  congr 1
  ext p
  simp [pauliCoeff_gaugeTransform_pauliXPow_ne_zero_iff]

end QubitPauliBasis

end Papers.arxiv_2606_28234
