module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Dubey, "Quantum Entanglement Halves
   the Oblivious Update Bandwidth", arXiv:2605.19248, https://arxiv.org/abs/2605.19248. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.WeylHeisenbergTorsion.Defs
public import PaperLib.InformationTheory.QuantumChannel.Channel
public import PaperLib.InformationTheory.QuantumChannel.Instrument
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.InformationTheory.UnitaryDesign.WeylHeisenberg

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder


/-!
# Qudit CSS Stabilizer Projectors and Pauli Syndrome Shifts

Quantum-level formalization of multi-qudit Weyl--Heisenberg (Pauli) operators, CSS parity-check
pairs `H_X * H_Zᵀ = 0`, commuting joint stabilizer eigenspace projectors, the projective syndrome
measurement observable `cssObservable`, unitary Pauli encoding channels `quditPauliChannel`, and
the exact Pauli syndrome-shift laws.

## Main declarations

- `Papers.arxiv_2605_19248.quditPauliOp`, `Papers.arxiv_2605_19248.quditPauliChannel`:
  multi-qudit Weyl--Heisenberg operators on `Fin n_q → ZMod q` and unitary Pauli channels.
- `Papers.arxiv_2605_19248.IsCSSParityPair`, `Papers.arxiv_2605_19248.projX`,
  `Papers.arxiv_2605_19248.projZ`, `Papers.arxiv_2605_19248.cssProjector`,
  `Papers.arxiv_2605_19248.cssObservable`: commuting CSS eigenspace projectors and the joint
  stabilizer `QuantumObservable`.
- `Papers.arxiv_2605_19248.prob_quditPauliChannel_cssObservable`,
  `Papers.arxiv_2605_19248.prob_quditPauliChannel_cssObservable_of_codespace`,
  `Papers.arxiv_2605_19248.prob_quditPauliChannel_cssEncoding`:
  exact Pauli syndrome-shift law and Section 5 encoding extraction.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.19248v2`), Section 5 (encoding equations and
stabilizer-measurement correspondence) and Section 7 (`[[n_q, n_q - α]]_q` CSS projectors).
-/

public section

namespace Papers.arxiv_2605_19248

noncomputable section

open Matrix WeylHeisenberg QuantumInformation
open scoped ComplexOrder

/-! ### 1. Multi-qudit Weyl--Heisenberg operators and Pauli channels -/

section MultiQuditPauli

private lemma piKronecker_smul {ι : Type*} [Fintype ι] {α : ι → Type*}
    (c : ι → ℂ) (M : ∀ i, Matrix (α i) (α i) ℂ) :
    Matrix.piKronecker (fun i ↦ c i • M i) = (∏ i, c i) • Matrix.piKronecker M := by
  ext σ τ
  simp [Matrix.piKronecker_apply, Finset.prod_mul_distrib]

/-- Multi-qudit Weyl--Heisenberg (Pauli) operator `⨂ᵢ X(x i) Z(z i)` on `Fin n_q → ZMod q`. -/
def quditPauliOp {q n_q : ℕ} [NeZero q] (x z : Fin n_q → ZMod q) :
    Matrix (Fin n_q → ZMod q) (Fin n_q → ZMod q) ℂ :=
  Matrix.piKronecker fun i ↦ Matrix.weylHeisenberg (x i) (z i)

/-- Definitional unfolding of `quditPauliOp`. -/
theorem quditPauliOp_def {q n_q : ℕ} [NeZero q] (x z : Fin n_q → ZMod q) :
    quditPauliOp x z = Matrix.piKronecker fun i ↦ Matrix.weylHeisenberg (x i) (z i) := by
  rfl

/-- Entrywise formula for `quditPauliOp`. -/
@[simp, grind =]
theorem quditPauliOp_apply {q n_q : ℕ} [NeZero q] (x z σ τ : Fin n_q → ZMod q) :
    quditPauliOp x z σ τ = ∏ i, Matrix.weylHeisenberg (x i) (z i) (σ i) (τ i) := by
  exact Matrix.piKronecker_apply _ σ τ

/-- The zero-exponent multi-qudit Pauli operator is the identity matrix. -/
@[simp]
theorem quditPauliOp_zero {q n_q : ℕ} [NeZero q] :
    quditPauliOp (q := q) (0 : Fin n_q → ZMod q) 0 = 1 := by
  rw [quditPauliOp_def]
  simp_rw [Pi.zero_apply, Matrix.weylHeisenberg_zero_zero]
  exact Matrix.piKronecker_one

/-- Product law for multi-qudit Pauli operators:
`W(x, z) * W(x', z') = ω^{x' ⬝ᵥ z} • W(x + x', z + z')`. -/
theorem quditPauliOp_mul {q n_q : ℕ} [NeZero q] (x z x' z' : Fin n_q → ZMod q) :
    quditPauliOp x z * quditPauliOp x' z' =
      WeylHeisenberg.rootOfUnity (x' ⬝ᵥ z) • quditPauliOp (x + x') (z + z') := by
  rw [quditPauliOp_def, quditPauliOp_def, Matrix.piKronecker_mul]
  simp_rw [Matrix.weylHeisenberg_mul]
  rw [piKronecker_smul, WeylHeisenberg.rootOfUnity_prod]
  rfl

/-- Symplectic commutation law for multi-qudit Pauli operators. -/
theorem quditPauliOp_mul_comm {q n_q : ℕ} [NeZero q] (x z x' z' : Fin n_q → ZMod q) :
    quditPauliOp x z * quditPauliOp x' z' =
      WeylHeisenberg.rootOfUnity (x' ⬝ᵥ z - x ⬝ᵥ z') •
        (quditPauliOp x' z' * quditPauliOp x z) := by
  rw [quditPauliOp_mul, quditPauliOp_mul, smul_smul, ← WeylHeisenberg.rootOfUnity_add,
    sub_add_cancel, add_comm x' x, add_comm z' z]

/-- Conjugate transpose of a multi-qudit Pauli operator. -/
theorem quditPauliOp_conjTranspose {q n_q : ℕ} [NeZero q] (x z : Fin n_q → ZMod q) :
    (quditPauliOp x z)ᴴ =
      WeylHeisenberg.rootOfUnity (x ⬝ᵥ z) • quditPauliOp (-x) (-z) := by
  rw [quditPauliOp_def, Matrix.piKronecker_conjTranspose]
  simp_rw [Matrix.weylHeisenberg_conjTranspose]
  rw [piKronecker_smul, WeylHeisenberg.rootOfUnity_prod]
  rfl

/-- Left unitary cancellation `(quditPauliOp x z)ᴴ * quditPauliOp x z = 1`. -/
@[simp]
theorem quditPauliOp_conjTranspose_mul_self {q n_q : ℕ} [NeZero q]
    (x z : Fin n_q → ZMod q) :
    (quditPauliOp x z)ᴴ * quditPauliOp x z = 1 := by
  rw [quditPauliOp_conjTranspose, smul_mul_assoc, quditPauliOp_mul, smul_smul,
    ← WeylHeisenberg.rootOfUnity_add]
  simp [dotProduct_neg]

/-- Right unitary cancellation `quditPauliOp x z * (quditPauliOp x z)ᴴ = 1`. -/
@[simp]
theorem quditPauliOp_mul_conjTranspose_self {q n_q : ℕ} [NeZero q]
    (x z : Fin n_q → ZMod q) :
    quditPauliOp x z * (quditPauliOp x z)ᴴ = 1 := by
  rw [quditPauliOp_conjTranspose, mul_smul_comm, quditPauliOp_mul, smul_smul,
    ← WeylHeisenberg.rootOfUnity_add]
  simp [neg_dotProduct]

/-- Trace of a multi-qudit Pauli operator: `q ^ n_q` at `(0, 0)` and `0` otherwise. -/
theorem trace_quditPauliOp {q n_q : ℕ} [NeZero q] (x z : Fin n_q → ZMod q) :
    (quditPauliOp x z).trace = if x = 0 ∧ z = 0 then ((q ^ n_q : ℕ) : ℂ) else 0 := by
  rw [quditPauliOp_def, Matrix.trace_piKronecker]
  simp_rw [Matrix.trace_weylHeisenberg]
  by_cases h : x = 0 ∧ z = 0
  · rcases h with ⟨rfl, rfl⟩
    simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin n_q, ¬(x i = 0 ∧ z i = 0) := by
      by_contra hall
      push Not at hall
      exact h ⟨funext fun i ↦ (hall i).1, funext fun i ↦ (hall i).2⟩
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Unitary quantum channel `ρ ↦ quditPauliOp x z * ρ * (quditPauliOp x z)ᴴ` on `n_q` qudits. -/
def quditPauliChannel {q n_q : ℕ} [NeZero q] (x z : Fin n_q → ZMod q) :
    QuantumChannel (Fin n_q → ZMod q) (Fin n_q → ZMod q) :=
  QuantumChannel.ofSchrodingerKraus
    (fun _ : Unit ↦ CStarMatrix.ofMatrix (quditPauliOp x z)) <| by
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
      apply CStarMatrix.ofMatrix.symm.injective
      rw [CStarMatrix.ofMatrix_symm_mul, ← CStarMatrix.star_eq_conjTranspose,
        CStarMatrix.ofMatrix_symm_star]
      exact quditPauliOp_conjTranspose_mul_self x z

/-- Evaluation of `quditPauliChannel x z` on a matrix `ρ`. -/
@[simp, grind =]
theorem quditPauliChannel_apply {q n_q : ℕ} [NeZero q] (x z : Fin n_q → ZMod q)
    (ρ : CStarMatrix (Fin n_q → ZMod q) (Fin n_q → ZMod q) ℂ) :
    quditPauliChannel x z ρ =
      CStarMatrix.ofMatrix (quditPauliOp x z) * ρ *
        (CStarMatrix.ofMatrix (quditPauliOp x z)).conjTranspose := by
  simp [quditPauliChannel]

/-- Every multi-qudit Pauli channel is unital. -/
theorem quditPauliChannel_one {q n_q : ℕ} [NeZero q] (x z : Fin n_q → ZMod q) :
    quditPauliChannel x z 1 = 1 := by
  rw [quditPauliChannel_apply, mul_one]
  apply CStarMatrix.ofMatrix.symm.injective
  rw [CStarMatrix.ofMatrix_symm_mul, ← CStarMatrix.star_eq_conjTranspose,
    CStarMatrix.ofMatrix_symm_star]
  exact quditPauliOp_mul_conjTranspose_self x z

/-- Trace cyclicity for `quditPauliChannel` against a matrix observable `M`. -/
theorem trace_quditPauliChannel_mul {q n_q : ℕ} [NeZero q] (x z : Fin n_q → ZMod q)
    (ρ : CStarMatrix (Fin n_q → ZMod q) (Fin n_q → ZMod q) ℂ)
    (M : Matrix (Fin n_q → ZMod q) (Fin n_q → ZMod q) ℂ) :
    CStarMatrix.trace (quditPauliChannel x z ρ * CStarMatrix.ofMatrix M) =
      CStarMatrix.trace (ρ * CStarMatrix.ofMatrix
        ((quditPauliOp x z)ᴴ * M * quditPauliOp x z)) := by
  rw [quditPauliChannel_apply]
  simp only [CStarMatrix.trace_def, CStarMatrix.ofMatrix_symm_mul,
    ← CStarMatrix.star_eq_conjTranspose, CStarMatrix.ofMatrix_symm_star]
  change (quditPauliOp x z * CStarMatrix.ofMatrix.symm ρ * (quditPauliOp x z)ᴴ * M).trace =
    (CStarMatrix.ofMatrix.symm ρ * ((quditPauliOp x z)ᴴ * M * quditPauliOp x z)).trace
  rw [Matrix.mul_assoc (quditPauliOp x z) (CStarMatrix.ofMatrix.symm ρ),
    Matrix.mul_assoc (quditPauliOp x z), Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

end MultiQuditPauli

/-! ### 2. CSS parity checks, stabilizer projectors, and projective observable -/

section CSSProjectors

/-- CSS dual-containment condition `H_X * H_Zᵀ = 0` for parity-check matrices over `ZMod q`. -/
def IsCSSParityPair {q r_x r_z n_q : ℕ}
    (H_X : Matrix (Fin r_z) (Fin n_q) (ZMod q))
    (H_Z : Matrix (Fin r_x) (Fin n_q) (ZMod q)) : Prop :=
  H_X * H_Zᵀ = 0

/-- Definitional expansion of `IsCSSParityPair`. -/
theorem isCSSParityPair_def {q r_x r_z n_q : ℕ}
    (H_X : Matrix (Fin r_z) (Fin n_q) (ZMod q))
    (H_Z : Matrix (Fin r_x) (Fin n_q) (ZMod q)) :
    IsCSSParityPair H_X H_Z = (H_X * H_Zᵀ = 0) := by
  rfl

/-- Characterization of `IsCSSParityPair`. -/
@[simp, grind =]
theorem isCSSParityPair_iff {q r_x r_z n_q : ℕ}
    (H_X : Matrix (Fin r_z) (Fin n_q) (ZMod q))
    (H_Z : Matrix (Fin r_x) (Fin n_q) (ZMod q)) :
    IsCSSParityPair H_X H_Z ↔ H_X * H_Zᵀ = 0 := by
  rfl

private lemma sum_rootOfUnity_mul {q : ℕ} [NeZero q] (c : ZMod q) :
    ∑ a : ZMod q, WeylHeisenberg.rootOfUnity (c * a) = if c = 0 then (q : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc; simp [ZMod.card q]
  · simp only [hc, ↓reduceIte]
    have hshift : WeylHeisenberg.rootOfUnity c *
        ∑ a : ZMod q, WeylHeisenberg.rootOfUnity (c * a) =
        ∑ a : ZMod q, WeylHeisenberg.rootOfUnity (c * a) := by
      calc WeylHeisenberg.rootOfUnity c * ∑ a : ZMod q, WeylHeisenberg.rootOfUnity (c * a)
          = ∑ a : ZMod q, WeylHeisenberg.rootOfUnity (c * (a + 1)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← WeylHeisenberg.rootOfUnity_add]
            congr 1; ring
        _ = ∑ b : ZMod q, WeylHeisenberg.rootOfUnity (c * b) :=
            Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
    have hsub : (WeylHeisenberg.rootOfUnity c - 1) *
        ∑ a : ZMod q, WeylHeisenberg.rootOfUnity (c * a) = 0 := by linear_combination hshift
    have hne : WeylHeisenberg.rootOfUnity c - 1 ≠ 0 :=
      sub_ne_zero.mpr (mt (WeylHeisenberg.rootOfUnity_eq_one_iff c).mp hc)
    exact (mul_eq_zero.mp hsub).resolve_left hne

private lemma sum_rootOfUnity_dotProduct {q r : ℕ} [NeZero q] (v : Fin r → ZMod q) :
    ∑ α : Fin r → ZMod q, WeylHeisenberg.rootOfUnity (α ⬝ᵥ v) =
      if v = 0 then ((q ^ r : ℕ) : ℂ) else 0 := by
  have hprod : ∀ α : Fin r → ZMod q,
      WeylHeisenberg.rootOfUnity (α ⬝ᵥ v) =
        ∏ i : Fin r, WeylHeisenberg.rootOfUnity (v i * α i) := fun α ↦ by
    rw [dotProduct, ← WeylHeisenberg.rootOfUnity_prod]
    exact Finset.prod_congr rfl fun i _ ↦ congrArg WeylHeisenberg.rootOfUnity (mul_comm (α i) (v i))
  simp_rw [hprod, ← Fintype.prod_sum fun i a ↦ WeylHeisenberg.rootOfUnity (v i * a),
    sum_rootOfUnity_mul]
  by_cases hv : v = 0
  · subst hv; simp
  · simp only [hv, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hi0 : v i ≠ 0 := hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi0])

/-- Eigenspace projector `P_X(s_Z)` onto the `Z`-syndrome `s_Z` of the `X`-stabilizers `H_X`. -/
def projX {q r_z n_q : ℕ} [NeZero q]
    (H_X : Matrix (Fin r_z) (Fin n_q) (ZMod q)) (s_Z : Fin r_z → ZMod q) :
    Matrix (Fin n_q → ZMod q) (Fin n_q → ZMod q) ℂ :=
  ((q ^ r_z : ℕ) : ℂ)⁻¹ •
    ∑ α : Fin r_z → ZMod q,
      WeylHeisenberg.rootOfUnity (α ⬝ᵥ s_Z) • quditPauliOp (α ᵥ* H_X) 0

/-- Definitional unfolding of `projX`. -/
theorem projX_def {q r_z n_q : ℕ} [NeZero q]
    (H_X : Matrix (Fin r_z) (Fin n_q) (ZMod q)) (s_Z : Fin r_z → ZMod q) :
    projX H_X s_Z = ((q ^ r_z : ℕ) : ℂ)⁻¹ •
      ∑ α : Fin r_z → ZMod q,
        WeylHeisenberg.rootOfUnity (α ⬝ᵥ s_Z) • quditPauliOp (α ᵥ* H_X) 0 := by
  rfl

/-- Eigenspace projector `P_Z(s_X)` onto the `X`-syndrome `s_X` of the `Z`-stabilizers `H_Z`. -/
def projZ {q r_x n_q : ℕ} [NeZero q]
    (H_Z : Matrix (Fin r_x) (Fin n_q) (ZMod q)) (s_X : Fin r_x → ZMod q) :
    Matrix (Fin n_q → ZMod q) (Fin n_q → ZMod q) ℂ :=
  ((q ^ r_x : ℕ) : ℂ)⁻¹ •
    ∑ β : Fin r_x → ZMod q,
      WeylHeisenberg.rootOfUnity (-(β ⬝ᵥ s_X)) • quditPauliOp 0 (β ᵥ* H_Z)

/-- Definitional unfolding of `projZ`. -/
theorem projZ_def {q r_x n_q : ℕ} [NeZero q]
    (H_Z : Matrix (Fin r_x) (Fin n_q) (ZMod q)) (s_X : Fin r_x → ZMod q) :
    projZ H_Z s_X = ((q ^ r_x : ℕ) : ℂ)⁻¹ •
      ∑ β : Fin r_x → ZMod q,
        WeylHeisenberg.rootOfUnity (-(β ⬝ᵥ s_X)) • quditPauliOp 0 (β ᵥ* H_Z) := by
  rfl

/-- `projX H_X s_Z` is Hermitian. -/
theorem projX_conjTranspose {q r_z n_q : ℕ} [NeZero q]
    (H_X : Matrix (Fin r_z) (Fin n_q) (ZMod q)) (s_Z : Fin r_z → ZMod q) :
    (projX H_X s_Z)ᴴ = projX H_X s_Z := by
  rw [projX_def, conjTranspose_smul, conjTranspose_sum]
  have hstar : star (((q ^ r_z : ℕ) : ℂ)⁻¹) = ((q ^ r_z : ℕ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_natCast]
  rw [hstar]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg (Fin r_z → ZMod q)) _ _ fun α ↦ ?_
  rw [conjTranspose_smul, quditPauliOp_conjTranspose, WeylHeisenberg.rootOfUnity_star]
  simp [neg_vecMul]

/-- `projZ H_Z s_X` is Hermitian. -/
theorem projZ_conjTranspose {q r_x n_q : ℕ} [NeZero q]
    (H_Z : Matrix (Fin r_x) (Fin n_q) (ZMod q)) (s_X : Fin r_x → ZMod q) :
    (projZ H_Z s_X)ᴴ = projZ H_Z s_X := by
  rw [projZ_def, conjTranspose_smul, conjTranspose_sum]
  have hstar : star (((q ^ r_x : ℕ) : ℂ)⁻¹) = ((q ^ r_x : ℕ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_natCast]
  rw [hstar]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg (Fin r_x → ZMod q)) _ _ fun β ↦ ?_
  rw [conjTranspose_smul, quditPauliOp_conjTranspose, WeylHeisenberg.rootOfUnity_star]
  simp [neg_vecMul]

/-- Orthogonality and idempotence of `projX H_X`. -/
theorem projX_mul {q r_z n_q : ℕ} [NeZero q]
    (H_X : Matrix (Fin r_z) (Fin n_q) (ZMod q)) (s_Z s_Z' : Fin r_z → ZMod q) :
    projX H_X s_Z * projX H_X s_Z' = if s_Z = s_Z' then projX H_X s_Z else 0 := by
  have hq : ((q ^ r_z : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero r_z (NeZero.ne q))
  rw [projX_def, projX_def, smul_mul_assoc, mul_smul_comm, smul_smul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul, quditPauliOp_mul,
    smul_smul, dotProduct_zero, WeylHeisenberg.rootOfUnity_zero, mul_one, add_zero,
    ← add_vecMul, ← WeylHeisenberg.rootOfUnity_add]
  have hreidx : ∑ α : Fin r_z → ZMod q, ∑ β : Fin r_z → ZMod q,
      WeylHeisenberg.rootOfUnity (α ⬝ᵥ s_Z + β ⬝ᵥ s_Z') • quditPauliOp ((α + β) ᵥ* H_X) 0 =
      ∑ γ : Fin r_z → ZMod q,
        (∑ α : Fin r_z → ZMod q, WeylHeisenberg.rootOfUnity (α ⬝ᵥ (s_Z - s_Z'))) •
          (WeylHeisenberg.rootOfUnity (γ ⬝ᵥ s_Z') • quditPauliOp (γ ᵥ* H_X) 0) := by
    calc ∑ α : Fin r_z → ZMod q, ∑ β : Fin r_z → ZMod q,
          WeylHeisenberg.rootOfUnity (α ⬝ᵥ s_Z + β ⬝ᵥ s_Z') • quditPauliOp ((α + β) ᵥ* H_X) 0
        = ∑ α : Fin r_z → ZMod q, ∑ γ : Fin r_z → ZMod q,
            WeylHeisenberg.rootOfUnity (α ⬝ᵥ s_Z + (γ - α) ⬝ᵥ s_Z') •
              quditPauliOp (γ ᵥ* H_X) 0 := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          exact Fintype.sum_equiv (Equiv.addLeft α) _ _ fun β ↦ by simp
      _ = ∑ γ : Fin r_z → ZMod q, ∑ α : Fin r_z → ZMod q,
            (WeylHeisenberg.rootOfUnity (α ⬝ᵥ (s_Z - s_Z')) *
              WeylHeisenberg.rootOfUnity (γ ⬝ᵥ s_Z')) • quditPauliOp (γ ᵥ* H_X) 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
          rw [← WeylHeisenberg.rootOfUnity_add]
          congr 2
          simp only [sub_dotProduct, dotProduct_sub]
          ring
      _ = _ := by
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          simp_rw [← smul_smul, ← Finset.sum_smul]
  rw [hreidx]
  simp_rw [sum_rootOfUnity_dotProduct, sub_eq_zero]
  by_cases hs : s_Z = s_Z'
  · subst hs
    simp only [↓reduceIte]
    rw [← Finset.smul_sum, smul_smul, mul_assoc, inv_mul_cancel₀ hq, mul_one, ← projX_def]
  · simp [hs]

/-- Orthogonality and idempotence of `projZ H_Z`. -/
theorem projZ_mul {q r_x n_q : ℕ} [NeZero q]
    (H_Z : Matrix (Fin r_x) (Fin n_q) (ZMod q)) (s_X s_X' : Fin r_x → ZMod q) :
    projZ H_Z s_X * projZ H_Z s_X' = if s_X = s_X' then projZ H_Z s_X else 0 := by
  have hq : ((q ^ r_x : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero r_x (NeZero.ne q))
  rw [projZ_def, projZ_def, smul_mul_assoc, mul_smul_comm, smul_smul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul, quditPauliOp_mul,
    smul_smul, zero_dotProduct, WeylHeisenberg.rootOfUnity_zero, mul_one, add_zero,
    ← add_vecMul, ← WeylHeisenberg.rootOfUnity_add]
  have hreidx : ∑ α : Fin r_x → ZMod q, ∑ β : Fin r_x → ZMod q,
      WeylHeisenberg.rootOfUnity (-(α ⬝ᵥ s_X) + -(β ⬝ᵥ s_X')) • quditPauliOp 0 ((α + β) ᵥ* H_Z) =
      ∑ γ : Fin r_x → ZMod q,
        (∑ α : Fin r_x → ZMod q, WeylHeisenberg.rootOfUnity (α ⬝ᵥ (s_X' - s_X))) •
          (WeylHeisenberg.rootOfUnity (-(γ ⬝ᵥ s_X')) • quditPauliOp 0 (γ ᵥ* H_Z)) := by
    calc ∑ α : Fin r_x → ZMod q, ∑ β : Fin r_x → ZMod q,
          WeylHeisenberg.rootOfUnity (-(α ⬝ᵥ s_X) + -(β ⬝ᵥ s_X')) •
            quditPauliOp 0 ((α + β) ᵥ* H_Z)
        = ∑ α : Fin r_x → ZMod q, ∑ γ : Fin r_x → ZMod q,
            WeylHeisenberg.rootOfUnity (-(α ⬝ᵥ s_X) + -((γ - α) ⬝ᵥ s_X')) •
              quditPauliOp 0 (γ ᵥ* H_Z) := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          exact Fintype.sum_equiv (Equiv.addLeft α) _ _ fun β ↦ by simp
      _ = ∑ γ : Fin r_x → ZMod q, ∑ α : Fin r_x → ZMod q,
            (WeylHeisenberg.rootOfUnity (α ⬝ᵥ (s_X' - s_X)) *
              WeylHeisenberg.rootOfUnity (-(γ ⬝ᵥ s_X'))) • quditPauliOp 0 (γ ᵥ* H_Z) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
          rw [← WeylHeisenberg.rootOfUnity_add]
          congr 2
          simp only [sub_dotProduct, dotProduct_sub]
          ring
      _ = _ := by
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          simp_rw [← smul_smul, ← Finset.sum_smul]
  rw [hreidx]
  simp_rw [sum_rootOfUnity_dotProduct, sub_eq_zero, eq_comm (a := s_X')]
  by_cases hs : s_X = s_X'
  · subst hs
    simp only [↓reduceIte]
    rw [← Finset.smul_sum, smul_smul, mul_assoc, inv_mul_cancel₀ hq, mul_one, ← projZ_def]
  · simp [hs]

/-- Completeness of `projX`: `∑ s_Z, projX H_X s_Z = 1`. -/
theorem sum_projX {q r_z n_q : ℕ} [NeZero q]
    (H_X : Matrix (Fin r_z) (Fin n_q) (ZMod q)) :
    ∑ s_Z : Fin r_z → ZMod q, projX H_X s_Z = 1 := by
  have hq : ((q ^ r_z : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero r_z (NeZero.ne q))
  simp_rw [projX_def]
  rw [← Finset.smul_sum, Finset.sum_comm]
  have hinner : ∀ α : Fin r_z → ZMod q,
      ∑ s_Z : Fin r_z → ZMod q,
        WeylHeisenberg.rootOfUnity (α ⬝ᵥ s_Z) • quditPauliOp (α ᵥ* H_X) 0 =
        (if α = 0 then ((q ^ r_z : ℕ) : ℂ) else 0) • quditPauliOp (α ᵥ* H_X) 0 := fun α ↦ by
    rw [← Finset.sum_smul]
    congr 1
    simpa [dotProduct_comm] using sum_rootOfUnity_dotProduct α
  simp_rw [hinner, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, Matrix.zero_vecMul, quditPauliOp_zero]
  rw [smul_smul, inv_mul_cancel₀ hq, one_smul]

/-- Completeness of `projZ`: `∑ s_X, projZ H_Z s_X = 1`. -/
theorem sum_projZ {q r_x n_q : ℕ} [NeZero q]
    (H_Z : Matrix (Fin r_x) (Fin n_q) (ZMod q)) :
    ∑ s_X : Fin r_x → ZMod q, projZ H_Z s_X = 1 := by
  have hq : ((q ^ r_x : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero r_x (NeZero.ne q))
  simp_rw [projZ_def]
  rw [← Finset.smul_sum, Finset.sum_comm]
  have hinner : ∀ β : Fin r_x → ZMod q,
      ∑ s_X : Fin r_x → ZMod q,
        WeylHeisenberg.rootOfUnity (-(β ⬝ᵥ s_X)) • quditPauliOp 0 (β ᵥ* H_Z) =
        (if β = 0 then ((q ^ r_x : ℕ) : ℂ) else 0) • quditPauliOp 0 (β ᵥ* H_Z) := fun β ↦ by
    rw [← Finset.sum_smul]
    congr 1
    simpa [dotProduct_comm, neg_dotProduct] using sum_rootOfUnity_dotProduct (-β)
  simp_rw [hinner, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, Matrix.zero_vecMul, quditPauliOp_zero]
  rw [smul_smul, inv_mul_cancel₀ hq, one_smul]

/-- Dual-containment inner-product identity `(α ᵥ* H_X) ⬝ᵥ (β ᵥ* H_Z) = 0`. -/
theorem vecMul_dotProduct_vecMul_eq_zero {q r_x r_z n_q : ℕ}
    {H_X : Matrix (Fin r_z) (Fin n_q) (ZMod q)}
    {H_Z : Matrix (Fin r_x) (Fin n_q) (ZMod q)}
    (hCSS : IsCSSParityPair H_X H_Z) (α : Fin r_z → ZMod q) (β : Fin r_x → ZMod q) :
    (α ᵥ* H_X) ⬝ᵥ (β ᵥ* H_Z) = 0 := by
  have htr : H_Zᵀ *ᵥ β = β ᵥ* H_Z := by
    ext j
    simp [mulVec, vecMul, dotProduct, mul_comm]
  rw [← htr, ← dotProduct_mulVec, mulVec_mulVec, (isCSSParityPair_iff H_X H_Z).mp hCSS,
    zero_mulVec, dotProduct_zero]

/-- Under `IsCSSParityPair H_X H_Z`, every `X`-stabilizer projector commutes with every
`Z`-stabilizer projector. -/
theorem commute_projX_projZ {q r_x r_z n_q : ℕ} [NeZero q]
    {H_X : Matrix (Fin r_z) (Fin n_q) (ZMod q)}
    {H_Z : Matrix (Fin r_x) (Fin n_q) (ZMod q)}
    (hCSS : IsCSSParityPair H_X H_Z)
    (s_Z : Fin r_z → ZMod q) (s_X : Fin r_x → ZMod q) :
    Commute (projX H_X s_Z) (projZ H_Z s_X) := by
  rw [projX_def, projZ_def]
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  refine Commute.sum_left _ _ _ fun α _ ↦ Commute.sum_right _ _ _ fun β _ ↦ ?_
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  rw [Commute, SemiconjBy, quditPauliOp_mul_comm]
  simp [vecMul_dotProduct_vecMul_eq_zero hCSS α β]

/-- Joint CSS stabilizer projector `projZ H_Z s.1 * projX H_X s.2` for syndrome `s = (s_X, s_Z)`.
-/
def cssProjector {q r_x r_z n_q : ℕ} [NeZero q]
    (H_X : Matrix (Fin r_z) (Fin n_q) (ZMod q))
    (H_Z : Matrix (Fin r_x) (Fin n_q) (ZMod q))
    (s : (Fin r_x → ZMod q) × (Fin r_z → ZMod q)) :
    Matrix (Fin n_q → ZMod q) (Fin n_q → ZMod q) ℂ :=
  projZ H_Z s.1 * projX H_X s.2

/-- Definitional unfolding of `cssProjector`. -/
theorem cssProjector_def {q r_x r_z n_q : ℕ} [NeZero q]
    (H_X : Matrix (Fin r_z) (Fin n_q) (ZMod q))
    (H_Z : Matrix (Fin r_x) (Fin n_q) (ZMod q))
    (s : (Fin r_x → ZMod q) × (Fin r_z → ZMod q)) :
    cssProjector H_X H_Z s = projZ H_Z s.1 * projX H_X s.2 := by
  rfl

/-- Joint CSS stabilizer projectors are Hermitian when `H_X * H_Zᵀ = 0`. -/
theorem cssProjector_conjTranspose {q r_x r_z n_q : ℕ} [NeZero q]
    {H_X : Matrix (Fin r_z) (Fin n_q) (ZMod q)}
    {H_Z : Matrix (Fin r_x) (Fin n_q) (ZMod q)}
    (hCSS : IsCSSParityPair H_X H_Z) (s : (Fin r_x → ZMod q) × (Fin r_z → ZMod q)) :
    (cssProjector H_X H_Z s)ᴴ = cssProjector H_X H_Z s := by
  rw [cssProjector_def, conjTranspose_mul, projX_conjTranspose, projZ_conjTranspose,
    (commute_projX_projZ hCSS s.2 s.1).eq]

/-- Orthogonality and idempotence of joint CSS stabilizer projectors when `H_X * H_Zᵀ = 0`. -/
theorem cssProjector_mul {q r_x r_z n_q : ℕ} [NeZero q]
    {H_X : Matrix (Fin r_z) (Fin n_q) (ZMod q)}
    {H_Z : Matrix (Fin r_x) (Fin n_q) (ZMod q)}
    (hCSS : IsCSSParityPair H_X H_Z) (s s' : (Fin r_x → ZMod q) × (Fin r_z → ZMod q)) :
    cssProjector H_X H_Z s * cssProjector H_X H_Z s' =
      if s = s' then cssProjector H_X H_Z s else 0 := by
  rw [cssProjector_def, cssProjector_def]
  have hcomm := (commute_projX_projZ hCSS s.2 s'.1).eq
  calc projZ H_Z s.1 * projX H_X s.2 * (projZ H_Z s'.1 * projX H_X s'.2)
      = projZ H_Z s.1 * (projX H_X s.2 * projZ H_Z s'.1) * projX H_X s'.2 := by
        simp only [Matrix.mul_assoc]
    _ = (projZ H_Z s.1 * projZ H_Z s'.1) * (projX H_X s.2 * projX H_X s'.2) := by
        rw [hcomm]; simp only [Matrix.mul_assoc]
    _ = (if s.1 = s'.1 then projZ H_Z s.1 else 0) *
          (if s.2 = s'.2 then projX H_X s.2 else 0) := by
        rw [projZ_mul, projX_mul]
    _ = if s = s' then cssProjector H_X H_Z s else 0 := by
        by_cases h1 : s.1 = s'.1 <;> by_cases h2 : s.2 = s'.2 <;>
          simp [Prod.ext_iff, h1, h2, cssProjector_def]

/-- Every joint CSS stabilizer projector is positive semidefinite in `CStarMatrix`. -/
theorem cssProjector_nonneg {q r_x r_z n_q : ℕ} [NeZero q]
    {H_X : Matrix (Fin r_z) (Fin n_q) (ZMod q)}
    {H_Z : Matrix (Fin r_x) (Fin n_q) (ZMod q)}
    (hCSS : IsCSSParityPair H_X H_Z) (s : (Fin r_x → ZMod q) × (Fin r_z → ZMod q)) :
    0 ≤ CStarMatrix.ofMatrix (cssProjector H_X H_Z s) := by
  rw [CStarMatrix.nonneg_iff_posSemidef]
  have hsq : (cssProjector H_X H_Z s)ᴴ * cssProjector H_X H_Z s = cssProjector H_X H_Z s := by
    rw [cssProjector_conjTranspose hCSS s, cssProjector_mul hCSS s s]
    simp
  rw [← hsq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Completeness of joint CSS stabilizer projectors: `∑ s, cssProjector H_X H_Z s = 1`. -/
theorem sum_cssProjector {q r_x r_z n_q : ℕ} [NeZero q]
    (H_X : Matrix (Fin r_z) (Fin n_q) (ZMod q))
    (H_Z : Matrix (Fin r_x) (Fin n_q) (ZMod q)) :
    ∑ s : (Fin r_x → ZMod q) × (Fin r_z → ZMod q), cssProjector H_X H_Z s = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [cssProjector_def, ← Finset.mul_sum, sum_projX, mul_one, sum_projZ]

/-- Joint projective stabilizer measurement `QuantumObservable` for a CSS parity-check pair. -/
def cssObservable {q r_x r_z n_q : ℕ} [NeZero q]
    {H_X : Matrix (Fin r_z) (Fin n_q) (ZMod q)}
    {H_Z : Matrix (Fin r_x) (Fin n_q) (ZMod q)}
    (hCSS : IsCSSParityPair H_X H_Z) :
    QuantumObservable (Fin n_q → ZMod q) ((Fin r_x → ZMod q) × (Fin r_z → ZMod q)) :=
  QuantumObservable.mk
    (fun s ↦ CStarMatrix.ofMatrix (cssProjector H_X H_Z s))
    (cssProjector_nonneg hCSS)
    (by
      apply CStarMatrix.ofMatrix.symm.injective
      change ∑ s, cssProjector H_X H_Z s = 1
      exact sum_cssProjector H_X H_Z)

/-- Pointwise evaluation of `cssObservable hCSS`. -/
@[simp, grind =]
theorem cssObservable_apply {q r_x r_z n_q : ℕ} [NeZero q]
    {H_X : Matrix (Fin r_z) (Fin n_q) (ZMod q)}
    {H_Z : Matrix (Fin r_x) (Fin n_q) (ZMod q)}
    (hCSS : IsCSSParityPair H_X H_Z) (s : (Fin r_x → ZMod q) × (Fin r_z → ZMod q)) :
    cssObservable hCSS s = CStarMatrix.ofMatrix (cssProjector H_X H_Z s) := by
  rfl

end CSSProjectors

/-! ### 3. Pauli conjugation and syndrome shift under encoding channels -/

section SyndromeShift

private lemma conj_quditPauliOp_left {q n_q : ℕ} [NeZero q] (x z u : Fin n_q → ZMod q) :
    (quditPauliOp x z)ᴴ * quditPauliOp u 0 * quditPauliOp x z =
      WeylHeisenberg.rootOfUnity (-(u ⬝ᵥ z)) • quditPauliOp u 0 := by
  have hcomm : quditPauliOp u 0 * quditPauliOp x z =
      WeylHeisenberg.rootOfUnity (-(u ⬝ᵥ z)) • (quditPauliOp x z * quditPauliOp u 0) := by
    rw [quditPauliOp_mul_comm]
    simp
  rw [Matrix.mul_assoc, hcomm, mul_smul_comm, ← Matrix.mul_assoc,
    quditPauliOp_conjTranspose_mul_self, one_mul]

private lemma conj_quditPauliOp_right {q n_q : ℕ} [NeZero q] (x z v : Fin n_q → ZMod q) :
    (quditPauliOp x z)ᴴ * quditPauliOp 0 v * quditPauliOp x z =
      WeylHeisenberg.rootOfUnity (x ⬝ᵥ v) • quditPauliOp 0 v := by
  have hcomm : quditPauliOp 0 v * quditPauliOp x z =
      WeylHeisenberg.rootOfUnity (x ⬝ᵥ v) • (quditPauliOp x z * quditPauliOp 0 v) := by
    rw [quditPauliOp_mul_comm]
    simp
  rw [Matrix.mul_assoc, hcomm, mul_smul_comm, ← Matrix.mul_assoc,
    quditPauliOp_conjTranspose_mul_self, one_mul]

/-- Pauli conjugation shifts the `Z`-syndrome projector `projX H_X s_Z` by `-H_X *ᵥ z`. -/
theorem conj_projX {q r_z n_q : ℕ} [NeZero q]
    (H_X : Matrix (Fin r_z) (Fin n_q) (ZMod q)) (x z : Fin n_q → ZMod q)
    (s_Z : Fin r_z → ZMod q) :
    (quditPauliOp x z)ᴴ * projX H_X s_Z * quditPauliOp x z =
      projX H_X (s_Z - H_X *ᵥ z) := by
  rw [projX_def, projX_def, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, conj_quditPauliOp_left, smul_smul,
    ← WeylHeisenberg.rootOfUnity_add]
  congr 2
  rw [← dotProduct_mulVec, dotProduct_sub]
  ring

/-- Pauli conjugation shifts the `X`-syndrome projector `projZ H_Z s_X` by `-H_Z *ᵥ x`. -/
theorem conj_projZ {q r_x n_q : ℕ} [NeZero q]
    (H_Z : Matrix (Fin r_x) (Fin n_q) (ZMod q)) (x z : Fin n_q → ZMod q)
    (s_X : Fin r_x → ZMod q) :
    (quditPauliOp x z)ᴴ * projZ H_Z s_X * quditPauliOp x z =
      projZ H_Z (s_X - H_Z *ᵥ x) := by
  rw [projZ_def, projZ_def, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, conj_quditPauliOp_right, smul_smul,
    ← WeylHeisenberg.rootOfUnity_add]
  congr 2
  rw [dotProduct_comm x (β ᵥ* H_Z), ← dotProduct_mulVec, dotProduct_sub]
  ring

/-- Pauli conjugation shifts the joint CSS projector by `(-H_Z *ᵥ x, -H_X *ᵥ z)`. -/
theorem conj_cssProjector {q r_x r_z n_q : ℕ} [NeZero q]
    (H_X : Matrix (Fin r_z) (Fin n_q) (ZMod q))
    (H_Z : Matrix (Fin r_x) (Fin n_q) (ZMod q))
    (x z : Fin n_q → ZMod q) (s : (Fin r_x → ZMod q) × (Fin r_z → ZMod q)) :
    (quditPauliOp x z)ᴴ * cssProjector H_X H_Z s * quditPauliOp x z =
      cssProjector H_X H_Z (s.1 - H_Z *ᵥ x, s.2 - H_X *ᵥ z) := by
  rw [cssProjector_def]
  have hins : (quditPauliOp x z)ᴴ * (projZ H_Z s.1 * projX H_X s.2) * quditPauliOp x z =
      ((quditPauliOp x z)ᴴ * projZ H_Z s.1 * quditPauliOp x z) *
        ((quditPauliOp x z)ᴴ * projX H_X s.2 * quditPauliOp x z) := by
    calc (quditPauliOp x z)ᴴ * (projZ H_Z s.1 * projX H_X s.2) * quditPauliOp x z
        = (quditPauliOp x z)ᴴ * projZ H_Z s.1 * 1 * projX H_X s.2 * quditPauliOp x z := by
          simp only [mul_one, Matrix.mul_assoc]
      _ = (quditPauliOp x z)ᴴ * projZ H_Z s.1 *
            (quditPauliOp x z * (quditPauliOp x z)ᴴ) * projX H_X s.2 * quditPauliOp x z := by
          rw [quditPauliOp_mul_conjTranspose_self]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hins, conj_projZ, conj_projX, cssProjector_def]

/-- Exact syndrome-shift law for `cssObservable` under any multi-qudit Pauli channel. -/
theorem prob_quditPauliChannel_cssObservable {q r_x r_z n_q : ℕ} [NeZero q]
    {H_X : Matrix (Fin r_z) (Fin n_q) (ZMod q)}
    {H_Z : Matrix (Fin r_x) (Fin n_q) (ZMod q)}
    (hCSS : IsCSSParityPair H_X H_Z) (x z : Fin n_q → ZMod q)
    (ρ : CStarMatrix (Fin n_q → ZMod q) (Fin n_q → ZMod q) ℂ)
    (s : (Fin r_x → ZMod q) × (Fin r_z → ZMod q)) :
    (cssObservable hCSS).prob (quditPauliChannel x z ρ) s =
      (cssObservable hCSS).prob ρ (s.1 - H_Z *ᵥ x, s.2 - H_X *ᵥ z) := by
  rw [QuantumObservable.prob_apply, cssObservable_apply, trace_quditPauliChannel_mul,
    conj_cssProjector, QuantumObservable.prob_apply, cssObservable_apply]

/-- For any state `ρ₀` supported in the CSS codespace, applying `quditPauliChannel x z` yields
syndrome `(H_Z *ᵥ x, H_X *ᵥ z)` with probability `1`. -/
theorem prob_quditPauliChannel_cssObservable_of_codespace {q r_x r_z n_q : ℕ} [NeZero q]
    {H_X : Matrix (Fin r_z) (Fin n_q) (ZMod q)}
    {H_Z : Matrix (Fin r_x) (Fin n_q) (ZMod q)}
    (hCSS : IsCSSParityPair H_X H_Z) (x z : Fin n_q → ZMod q)
    {ρ₀ : CStarMatrix (Fin n_q → ZMod q) (Fin n_q → ZMod q) ℂ}
    (hρ₀ : (cssObservable hCSS).prob ρ₀ (0, 0) = 1) :
    (cssObservable hCSS).prob (quditPauliChannel x z ρ₀) (H_Z *ᵥ x, H_X *ᵥ z) = 1 := by
  rw [prob_quditPauliChannel_cssObservable, sub_self, sub_self]
  exact hρ₀

/-- Any density matrix satisfying `P(0, 0) * ρ₀ = ρ₀` has codespace probability `1`. -/
theorem prob_cssObservable_zero_of_proj_mul_eq_self {q r_x r_z n_q : ℕ} [NeZero q]
    {H_X : Matrix (Fin r_z) (Fin n_q) (ZMod q)}
    {H_Z : Matrix (Fin r_x) (Fin n_q) (ZMod q)}
    (hCSS : IsCSSParityPair H_X H_Z)
    {ρ₀ : CStarMatrix (Fin n_q → ZMod q) (Fin n_q → ZMod q) ℂ}
    (hρ₀ : CStarMatrix.IsDensityMatrix ρ₀)
    (hproj : CStarMatrix.ofMatrix (cssProjector H_X H_Z (0, 0)) * ρ₀ = ρ₀) :
    (cssObservable hCSS).prob ρ₀ (0, 0) = 1 := by
  rw [QuantumObservable.prob_apply, cssObservable_apply, CStarMatrix.trace_mul_comm, hproj]
  exact hρ₀.trace_eq_one

/-- For any codespace density matrix `ρ₀`, every syndrome `s ≠ (H_Z *ᵥ x, H_X *ᵥ z)` has
measurement probability `0` after `quditPauliChannel x z`. -/
theorem prob_quditPauliChannel_cssObservable_eq_zero_of_ne {q r_x r_z n_q : ℕ} [NeZero q]
    {H_X : Matrix (Fin r_z) (Fin n_q) (ZMod q)}
    {H_Z : Matrix (Fin r_x) (Fin n_q) (ZMod q)}
    (hCSS : IsCSSParityPair H_X H_Z) (x z : Fin n_q → ZMod q)
    {ρ₀ : CStarMatrix (Fin n_q → ZMod q) (Fin n_q → ZMod q) ℂ}
    (hρ₀ : CStarMatrix.IsDensityMatrix ρ₀)
    (hcode : (cssObservable hCSS).prob ρ₀ (0, 0) = 1)
    {s : (Fin r_x → ZMod q) × (Fin r_z → ZMod q)}
    (hs : s ≠ (H_Z *ᵥ x, H_X *ᵥ z)) :
    (cssObservable hCSS).prob (quditPauliChannel x z ρ₀) s = 0 := by
  let t : (Fin r_x → ZMod q) × (Fin r_z → ZMod q) := (H_Z *ᵥ x, H_X *ᵥ z)
  have hdens := (quditPauliChannel x z).map_isDensityMatrix hρ₀
  have hsum := (cssObservable hCSS).sum_prob_eq_one hdens
  have hnonneg : ∀ y, 0 ≤ (cssObservable hCSS).prob (quditPauliChannel x z ρ₀) y :=
    fun y ↦ (cssObservable hCSS).prob_nonneg hdens y
  have hsplit : (cssObservable hCSS).prob (quditPauliChannel x z ρ₀) t +
      ∑ y ∈ Finset.univ.erase t,
        (cssObservable hCSS).prob (quditPauliChannel x z ρ₀) y = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ t)]
    exact hsum
  have ht : (cssObservable hCSS).prob (quditPauliChannel x z ρ₀) t = 1 :=
    prob_quditPauliChannel_cssObservable_of_codespace hCSS x z hcode
  rw [ht] at hsplit
  have hrest0 : ∑ y ∈ Finset.univ.erase t,
      (cssObservable hCSS).prob (quditPauliChannel x z ρ₀) y = 0 := by
    linear_combination hsplit
  exact Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦ hnonneg y) |>.mp hrest0 s
    (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩)

/-- Encoding equations `\label{eq:encoding}`, `\label{eq:sx}`, and `\label{eq:sz}` of Section 5:
for a `[[k, k - 2]]_q` CSS pair `(H_X, H_Z)` with nonzero entries and any helper shares
`t₁ t₂ : Fin k → ZMod q`, encoding `x i = t₁ i / H_Z 0 i` and `z i = t₂ i / H_X 0 i` extracts
the joint syndrome `(∑ i, t₁ i, ∑ i, t₂ i)` with probability `1` from any codespace state `ρ₀`. -/
theorem prob_quditPauliChannel_cssEncoding {q k : ℕ} [Fact (Nat.Prime q)]
    {H_X H_Z : Matrix (Fin 1) (Fin k) (ZMod q)} (hCSS : IsCSSParityPair H_X H_Z)
    (hHX : ∀ i, H_X 0 i ≠ 0) (hHZ : ∀ i, H_Z 0 i ≠ 0)
    (t₁ t₂ : Fin k → ZMod q)
    {ρ₀ : CStarMatrix (Fin k → ZMod q) (Fin k → ZMod q) ℂ}
    (hρ₀ : (cssObservable hCSS).prob ρ₀ (0, 0) = 1) :
    (cssObservable hCSS).prob
      (quditPauliChannel (fun i ↦ t₁ i / H_Z 0 i) (fun i ↦ t₂ i / H_X 0 i) ρ₀)
      (fun _ ↦ ∑ i, t₁ i, fun _ ↦ ∑ i, t₂ i) = 1 := by
  have hx : H_Z *ᵥ (fun i ↦ t₁ i / H_Z 0 i) = fun _ ↦ ∑ i, t₁ i := by
    ext i
    fin_cases i
    simp only [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_div_cancel₀ (t₁ j) (hHZ j)
  have hz : H_X *ᵥ (fun i ↦ t₂ i / H_X 0 i) = fun _ ↦ ∑ i, t₂ i := by
    ext i
    fin_cases i
    simp only [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_div_cancel₀ (t₂ j) (hHX j)
  rw [← hx, ← hz]
  exact prob_quditPauliChannel_cssObservable_of_codespace hCSS _ _ hρ₀

end SyndromeShift

end

end Papers.arxiv_2605_19248
