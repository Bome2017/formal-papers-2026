module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengyuan Yang, Charles Yuan, "The
   Time-Space Complexity of Checking Multiple Assertions in Quantum Programs", arXiv:2607.11665,
   https://arxiv.org/abs/2607.11665. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Papers.arxiv_2607_11665.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Shared Proof Ingredients (Section 4) and Prior Assertion Schemes (Appendix A)

This module formalizes:
1. **Appendix A** (`app:A`): equivalence of checker unitaries with projective measurements
   (`Proq`, Appendix A.1), projector expressibility of statistical assertions (Appendix A.2),
   and circuit realizations for logical-OR and NDD runtime assertion circuits (Appendix A.3).
2. **Section 4** (`sec:shared`): the lower-bound transfer from assertion-checking strategies
   to finite-dimensional unitary transition systems:
   - Lemma `lem:ancilla-evolution` (`induced_ancilla_evolution`)
   - Lemma `lem:reduction` (`strategy_to_uts_reduction`)
   - Lemma `lem:answer-separation` (`answer_separation`)
-/

public section

namespace Papers.arxiv_2607_11665

open Matrix Finset Cslib.Quantum
open scoped Kronecker

/-! ### Appendix A.1: Projection-based runtime assertions (`Proq`) -/

/-- Unnormalized conditional program state `(I ⊗ ⟨b|) σ (I ⊗ |b⟩)` after measuring a single
ancilla qubit in computational basis state `b : Bool`. -/
def ancillaPostBlock {ι : Type*} (σ : Matrix (ι × Bool) (ι × Bool) ℂ) (b : Bool) :
    Matrix ι ι ℂ :=
  σ.submatrix (fun i => (i, b)) (fun j => (j, b))

@[simp]
theorem ancillaPostBlock_apply {ι : Type*} (σ : Matrix (ι × Bool) (ι × Bool) ℂ)
    (b : Bool) (i j : ι) :
    ancillaPostBlock σ b i j = σ (i, b) (j, b) := by
  rfl

private theorem checker_conj_zero_expand {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : IsProjector P) (ρ : Matrix ι ι ℂ) :
    singleAncillaChecker P * (ρ ⊗ₖ pureState (ket false)) * (singleAncillaChecker P)ᴴ =
      (P * ρ * P) ⊗ₖ pureState (ket false) +
      (P * ρ * (1 - P)) ⊗ₖ (pureState (ket false) * pauliX) +
      ((1 - P) * ρ * P) ⊗ₖ (pauliX * pureState (ket false)) +
      ((1 - P) * ρ * (1 - P)) ⊗ₖ (pauliX * pureState (ket false) * pauliX) := by
  rw [(singleAncillaChecker_isHermitian hP).eq, singleAncillaChecker_eq]
  simp only [add_mul, mul_add, ← Matrix.mul_kronecker_mul, one_mul, mul_one]
  abel

/-- Applying `singleAncillaChecker P` to `ρ ⊗ |0⟩⟨0|` and conditioning on ancilla outcome `0`
yields `P ρ P` (Appendix A.1, `main.tex:628-632`). -/
theorem proq_checker_postBlock_false {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : IsProjector P) (ρ : Matrix ι ι ℂ) :
    ancillaPostBlock
      (singleAncillaChecker P * (ρ ⊗ₖ pureState (ket false)) * (singleAncillaChecker P)ᴴ)
      false = P * ρ * P := by
  rw [checker_conj_zero_expand hP ρ]
  ext i j
  simp [ancillaPostBlock_apply, Matrix.mul_apply, pureState_apply, ket_apply, pauliX_apply]

/-- Applying `singleAncillaChecker P` to `ρ ⊗ |0⟩⟨0|` and conditioning on ancilla outcome `1`
yields `(I - P) ρ (I - P)` (Appendix A.1, `main.tex:628-632`). -/
theorem proq_checker_postBlock_true {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : IsProjector P) (ρ : Matrix ι ι ℂ) :
    ancillaPostBlock
      (singleAncillaChecker P * (ρ ⊗ₖ pureState (ket false)) * (singleAncillaChecker P)ᴴ)
      true = (1 - P) * ρ * (1 - P) := by
  rw [checker_conj_zero_expand hP ρ]
  ext i j
  simp [ancillaPostBlock_apply, Matrix.mul_apply, pureState_apply, ket_apply, pauliX_apply]

/-- Outcome probability `Pr[a = 0] = Tr(P ρ)` (Appendix A.1, `main.tex:630`). -/
theorem proq_checker_prob_false {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : IsProjector P) (ρ : Matrix ι ι ℂ) :
    (ancillaPostBlock
      (singleAncillaChecker P * (ρ ⊗ₖ pureState (ket false)) * (singleAncillaChecker P)ᴴ)
      false).trace = (P * ρ).trace := by
  rw [proq_checker_postBlock_false hP ρ, Matrix.trace_mul_comm (P * ρ) P, ← Matrix.mul_assoc,
    hP.mul_self]

/-- Outcome probability `Pr[a = 1] = Tr((I - P) ρ) = 1 - Tr(P ρ)` for a density matrix `ρ`
(Appendix A.1, `main.tex:630`). -/
theorem proq_checker_prob_true {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : IsProjector P) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    (ancillaPostBlock
      (singleAncillaChecker P * (ρ ⊗ₖ pureState (ket false)) * (singleAncillaChecker P)ᴴ)
      true).trace = ((1 - P) * ρ).trace ∧
    ((1 - P) * ρ).trace = 1 - (P * ρ).trace := by
  constructor
  · rw [proq_checker_postBlock_true hP ρ, Matrix.trace_mul_comm ((1 - P) * ρ) (1 - P),
      ← Matrix.mul_assoc, hP.one_sub.mul_self]
  · rw [sub_mul, one_mul, Matrix.trace_sub, hρ.trace_eq_one]

/-! ### Appendix A.2 & A.3: Statistical assertions and runtime assertion circuits -/

/-- Uniform superposition state `|+^{⊗ n}⟩ = 2^{-n/2} ∑_x |x⟩`. -/
noncomputable def ketUniformSuperposition (n : ℕ) : EuclideanSpace ℂ (Fin n → Bool) :=
  WithLp.toLp 2 fun _ => ((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ)

theorem norm_ketUniformSuperposition (n : ℕ) : ‖ketUniformSuperposition n‖ = 1 := by
  have hsq : ‖ketUniformSuperposition n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by simp
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    simp only [ketUniformSuperposition, WithLp.ofLp_toLp, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, inv_pow, Real.sq_sqrt hpos.le, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hcard]
    exact mul_inv_cancel₀ hpos.ne'
  nlinarith [norm_nonneg (ketUniformSuperposition n)]

/-- Classical-value assertion projector `|t⟩⟨t|` is an orthogonal projector (Appendix A.2). -/
theorem statistical_classical_isProjector (n : ℕ) (t : Fin n → Bool) :
    IsProjector (pureState (ket t)) :=
  IsProjector.pureState (norm_ket t)

/-- Uniform superposition assertion projector `|+^{⊗ n}⟩⟨+^{⊗ n}|` is an orthogonal projector
(Appendix A.2, `main.tex:651`). -/
theorem statistical_superposition_isProjector (n : ℕ) :
    IsProjector (pureState (ketUniformSuperposition n)) :=
  IsProjector.pureState (norm_ketUniformSuperposition n)

/-- Support projector `∑_j |ψ_j⟩⟨ψ_j|` of an orthonormal family is an orthogonal projector
(covers entanglement assertions in Appendix A.2 and mixed/approximate assertions in A.3). -/
theorem orthonormal_sum_pureState_isProjector {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ψ : κ → EuclideanSpace ℂ ι} (hψ : Orthonormal ℂ ψ) :
    IsProjector (∑ j : κ, pureState (ψ j)) := by
  classical
  have hmul_pair : ∀ a b : κ,
      pureState (ψ a) * pureState (ψ b) = if a = b then pureState (ψ a) else 0 := by
    intro a b
    ext i j
    simp only [Matrix.mul_apply, pureState_apply]
    have hinner : ∑ k : ι, star ((ψ a).ofLp k) * (ψ b).ofLp k = inner ℂ (ψ a) (ψ b) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [RCLike.inner_apply, RCLike.star_def, mul_comm]
    have hcalc : ∑ k : ι,
        (ψ a).ofLp i * star ((ψ a).ofLp k) * ((ψ b).ofLp k * star ((ψ b).ofLp j)) =
        (ψ a).ofLp i * inner ℂ (ψ a) (ψ b) * star ((ψ b).ofLp j) := by
      rw [← hinner, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hcalc]
    by_cases hab : a = b
    · subst hab
      have h1 : inner ℂ (ψ a) (ψ a) = (1 : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, hψ.1 a]; simp
      simp only [h1, mul_one, ↓reduceIte, pureState_apply]
    · have h0 : inner ℂ (ψ a) (ψ b) = 0 := hψ.2 hab
      simp only [h0, mul_zero, zero_mul, hab, ↓reduceIte, Matrix.zero_apply]
  rw [isProjector_iff]
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    calc ∑ b : κ, pureState (ψ a) * pureState (ψ b)
        = ∑ b : κ, (if a = b then pureState (ψ a) else 0) :=
            Finset.sum_congr rfl fun b _ => hmul_pair a b
      _ = pureState (ψ a) := by simp
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ => (IsProjector.pureState (hψ.1 j)).isHermitian.eq

/-- Entanglement assertion projector `∑_{x ∈ R} |x⟩⟨x|` is an orthogonal projector
(Appendix A.2, `main.tex:653`). -/
theorem statistical_entanglement_isProjector {k : ℕ} (R : Finset (Fin k → Bool)) :
    IsProjector (∑ x ∈ R, pureState (ket x)) := by
  have hsum : ∑ x ∈ R, pureState (ket x) = ∑ x : R, pureState (ket x.1) :=
    (Finset.sum_coe_sort R (fun x => pureState (ket x))).symm
  rw [hsum]
  refine orthonormal_sum_pureState_isProjector ⟨fun x => norm_ket x.1, fun x y hxy => ?_⟩
  change inner ℂ (ket x.1) (ket y.1) = 0
  have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hz : z = x.1
  · subst hz; simp [ket_apply, hxy]
  · simp [ket_apply, hz]

/-- Logical-OR assertion unitary `P ⊗ X + (I - P) ⊗ I` (flips ancilla on pass) transforms into
`singleAncillaChecker P` upon applying an `X` gate on the ancilla (Appendix A.3(a),
`main.tex:678-708`). -/
theorem logicalOR_with_X_eq_checker {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) :
    (P ⊗ₖ pauliX + (1 - P) ⊗ₖ (1 : Matrix Bool Bool ℂ)) *
      ((1 : Matrix ι ι ℂ) ⊗ₖ pauliX) = singleAncillaChecker P := by
  rw [add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    mul_one, mul_one, pauliX_mul_self, one_mul, singleAncillaChecker_eq]

/-- NDD reflection unitary `V = 2P - I` is unitary for any orthogonal projector `P`
(Appendix A.3(b), `main.tex:711`). -/
theorem ndd_reflection_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : IsProjector P) :
    (2 : ℂ) • P - 1 ∈ Matrix.unitaryGroup ι ℂ := by
  have hH : ((2 : ℂ) • P - 1).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hP.isHermitian.eq]
    simp
  have hsq : ((2 : ℂ) • P - 1) * ((2 : ℂ) • P - 1) = 1 := by
    calc ((2 : ℂ) • P - 1) * ((2 : ℂ) • P - 1)
        = (4 : ℂ) • (P * P) - (2 : ℂ) • P - (2 : ℂ) • P + 1 := by
            rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
              one_mul, mul_one]
            norm_num
            abel
      _ = 1 := by
            rw [hP.mul_self]
            ext i j
            simp
            ring
  exact hH.mem_unitaryGroup_of_mul_self hsq

/-- NDD circuit identity: `(I ⊗ H)(ctrl-V)(I ⊗ H) = P ⊗ I + (I - P) ⊗ X` for `V = 2P - I`
(Appendix A.3(b), Figure `fig:NDD`, `main.tex:710-724`). -/
theorem ndd_circuit_eq_checker {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) :
    let V : Matrix ι ι ℂ := (2 : ℂ) • P - 1
    let ctrlV : Matrix (ι × Bool) (ι × Bool) ℂ :=
      (1 : Matrix ι ι ℂ) ⊗ₖ pureState (ket false) + V ⊗ₖ pureState (ket true)
    ((1 : Matrix ι ι ℂ) ⊗ₖ Gate.hadamardMatrix) * ctrlV *
      ((1 : Matrix ι ι ℂ) ⊗ₖ Gate.hadamardMatrix) = singleAncillaChecker P := by
  intro V ctrlV
  have hsq2 : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hH0 : Gate.hadamardMatrix * pureState (ket false) * Gate.hadamardMatrix =
      ((2 : ℂ)⁻¹) • ((1 : Matrix Bool Bool ℂ) + pauliX) := by
    ext a b
    simp only [Matrix.mul_apply, Gate.hadamardMatrix, pureState_apply, ket_apply,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, pauliX_apply, Fintype.sum_bool,
      smul_eq_mul]
    cases a <;> cases b <;> simp [hsq2]
  have hH1 : Gate.hadamardMatrix * pureState (ket true) * Gate.hadamardMatrix =
      ((2 : ℂ)⁻¹) • ((1 : Matrix Bool Bool ℂ) - pauliX) := by
    ext a b
    simp only [Matrix.mul_apply, Gate.hadamardMatrix, pureState_apply, ket_apply,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, pauliX_apply, Fintype.sum_bool,
      smul_eq_mul]
    cases a <;> cases b <;> simp [hsq2]
  have hmul :
      ((1 : Matrix ι ι ℂ) ⊗ₖ Gate.hadamardMatrix) * ctrlV *
        ((1 : Matrix ι ι ℂ) ⊗ₖ Gate.hadamardMatrix) =
      (1 : Matrix ι ι ℂ) ⊗ₖ (Gate.hadamardMatrix * pureState (ket false) * Gate.hadamardMatrix) +
      V ⊗ₖ (Gate.hadamardMatrix * pureState (ket true) * Gate.hadamardMatrix) := by
    simp only [ctrlV, mul_add, add_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one]
  rw [hmul, hH0, hH1, singleAncillaChecker_eq]
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [V, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, pauliX_apply, smul_eq_mul]
  ring

/-! ### Section 4: Induced ancilla evolution and lower-bound transfer -/

/-- Ancilla-only unitary induced by a single `BlockOp` on bit `b : Bool`
(proof of Lemma `lem:ancilla-evolution`, `main.tex:396`). -/
noncomputable def inducedAncillaOp (m : ℕ) (b : Bool) :
    BlockOp m → Matrix.unitaryGroup (Fin m → Bool) ℂ
  | .checker a => if b then ⟨ancillaBitFlip m a, ancillaBitFlip_mem_unitaryGroup m a⟩ else 1
  | .ancillaUnitary V => V

@[simp]
theorem inducedAncillaOp_checker_false (m : ℕ) (a : Fin m) :
    inducedAncillaOp m false (.checker a) = 1 := by
  rfl

@[simp]
theorem inducedAncillaOp_checker_true (m : ℕ) (a : Fin m) :
    inducedAncillaOp m true (.checker a) =
      ⟨ancillaBitFlip m a, ancillaBitFlip_mem_unitaryGroup m a⟩ := by
  rfl

@[simp]
theorem inducedAncillaOp_ancillaUnitary (m : ℕ) (b : Bool)
    (V : Matrix.unitaryGroup (Fin m → Bool) ℂ) :
    inducedAncillaOp m b (.ancillaUnitary V) = V := by
  rfl

/-- Ancilla-only unitary induced by an assertion-handling block `ops` on bit `b : Bool`. -/
noncomputable def inducedAncillaBlock (m : ℕ) (ops : List (BlockOp m)) (b : Bool) :
    Matrix.unitaryGroup (Fin m → Bool) ℂ :=
  ops.foldl (fun acc op => inducedAncillaOp m b op * acc) 1

@[simp]
theorem inducedAncillaBlock_nil (m : ℕ) (b : Bool) :
    inducedAncillaBlock m [] b = 1 := by
  rfl

@[simp]
theorem inducedAncillaBlock_cons (m : ℕ) (op : BlockOp m) (ops : List (BlockOp m)) (b : Bool) :
    inducedAncillaBlock m (op :: ops) b =
      inducedAncillaBlock m ops b * inducedAncillaOp m b op := by
  have hgen : ∀ (l : List (BlockOp m)) (init : Matrix.unitaryGroup (Fin m → Bool) ℂ),
      l.foldl (fun acc o => inducedAncillaOp m b o * acc) init =
        l.foldl (fun acc o => inducedAncillaOp m b o * acc) 1 * init := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons]
      rw [ih (inducedAncillaOp m b x * init), ih (inducedAncillaOp m b x * 1), mul_one, mul_assoc]
  simpa [inducedAncillaBlock] using hgen ops (inducedAncillaOp m b op)

/-- Ancilla-only unitary `W^i_b` determined solely by instrumentation `I`
(Lemma `lem:ancilla-evolution`, `main.tex:388-396`). -/
noncomputable def inducedAncillaUnitary {n : ℕ} (I : Instrumentation n) (i : Fin n) (b : Bool) :
    Matrix.unitaryGroup (Fin I.ancillas → Bool) ℂ :=
  if i ∈ I.enabled then inducedAncillaBlock I.ancillas (I.block i) b else 1

theorem inducedAncillaUnitary_eq {n : ℕ} (I : Instrumentation n) (i : Fin n) (b : Bool) :
    inducedAncillaUnitary I i b =
      if i ∈ I.enabled then inducedAncillaBlock I.ancillas (I.block i) b else 1 := by
  rfl

/-- The one-round unitary transition system induced by instrumentation `I`
(proof of Lemma `lem:reduction`, `main.tex:418-420`). -/
noncomputable def inducedUTS {n : ℕ} (I : Instrumentation n) :
    UnitaryTransitionSystem n (Fin I.ancillas → Bool) where
  trans := inducedAncillaUnitary I
  init := ket (zeroBits I.ancillas)
  init_norm := norm_ket (zeroBits I.ancillas)

@[simp]
theorem inducedUTS_trans {n : ℕ} (I : Instrumentation n) (i : Fin n) (b : Bool) :
    (inducedUTS I).trans i b = inducedAncillaUnitary I i b := by
  rfl

@[simp]
theorem inducedUTS_init {n : ℕ} (I : Instrumentation n) :
    (inducedUTS I).init = ket (zeroBits I.ancillas) := by
  rfl

/-- The `T`-round unitary transition system induced by a `T`-round strategy `S`. -/
noncomputable def inducedMultiUTS {n T : ℕ} (S : Strategy n T) :
    MultiRoundUTS n T (fun t => Fin (S.rounds t).ancillas → Bool) where
  rounds t := inducedUTS (S.rounds t)

@[simp]
theorem inducedMultiUTS_rounds {n T : ℕ} (S : Strategy n T) (t : Fin T) :
    (inducedMultiUTS S).rounds t = inducedUTS (S.rounds t) := by
  rfl

/-- On a deterministic pass (`b = false`) or fail (`b = true`) program state `|φ⟩`,
applying block `ops` to `|φ⟩ ⊗ |ξ⟩` preserves `|φ⟩` and applies `inducedAncillaBlock m ops b`
to `|ξ⟩`. -/
theorem applyBlock_prodState_deterministic {q m : ℕ}
    {P : Matrix (Fin q → Bool) (Fin q → Bool) ℂ}
    {φ : EuclideanSpace ℂ (Fin q → Bool)} {b : Bool}
    (hb : (b = false → Matrix.toEuclideanCLM (n := Fin q → Bool) (𝕜 := ℂ) P φ = φ) ∧
          (b = true → Matrix.toEuclideanCLM (n := Fin q → Bool) (𝕜 := ℂ) P φ = 0))
    (ops : List (BlockOp m)) (ξ : EuclideanSpace ℂ (Fin m → Bool)) :
    applyBlock P ops (prodState φ ξ) =
      prodState φ (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
        (inducedAncillaBlock m ops b).1 ξ) := by
  induction ops generalizing ξ with
  | nil =>
    simp [applyBlock_nil, inducedAncillaBlock_nil]
  | cons op ops ih =>
    rw [applyBlock_cons, inducedAncillaBlock_cons]
    have hstep :
        Matrix.toEuclideanCLM (n := (Fin q → Bool) × (Fin m → Bool)) (𝕜 := ℂ)
          (applyBlockOp P op) (prodState φ ξ) =
        prodState φ (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
          (inducedAncillaOp m b op).1 ξ) := by
      cases op with
      | checker a =>
        cases b
        · simp only [applyBlockOp_checker, inducedAncillaOp, Bool.false_eq_true, ↓reduceIte,
            OneMemClass.coe_one, map_one, one_apply_eq_self]
          exact toEuclideanCLM_checkerUnitary_pass (hb.1 rfl) m a ξ
        · simp only [applyBlockOp_checker, inducedAncillaOp, ↓reduceIte]
          exact toEuclideanCLM_checkerUnitary_fail (hb.2 rfl) m a ξ
      | ancillaUnitary V =>
        simp only [applyBlockOp_ancillaUnitary, inducedAncillaOp]
        rw [toEuclideanCLM_kronecker_prodState, map_one, one_apply_eq_self]
    rw [hstep, ih]
    have hcoe : (inducedAncillaBlock m ops b * inducedAncillaOp m b op).1 =
        (inducedAncillaBlock m ops b).1 * (inducedAncillaOp m b op).1 := rfl
    rw [hcoe, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

/-- Inductive form of Lemma `lem:ancilla-evolution`: after `k ≤ n` assertion positions,
`execStep I Q k = |φ_k⟩ ⊗ (W^k_{F_k} ⋯ W^1_{F_1}) |0^m⟩`. -/
theorem execStep_deterministic {q n : ℕ} (I : Instrumentation n) (Q : QuantumProgram q n)
    {F : Fin n → Bool} (hF : HasDeterministicFailurePattern Q F) (k : ℕ) (hk : k ≤ n) :
    execStep I Q k =
      prodState (bareStep Q k)
        (Matrix.toEuclideanCLM (n := Fin I.ancillas → Bool) (𝕜 := ℂ)
          (segmentUnitary (inducedUTS I) 0 k (by omega) (fun j => F ⟨j.1, by omega⟩)).1
          (ket (zeroBits I.ancillas))) := by
  induction k with
  | zero =>
    simp [execStep_zero, bareStep_zero, segmentUnitary_zero]
  | succ k ih =>
    have hlt : k < n := by omega
    have hle : k ≤ n := by omega
    have ihk := ih hle
    rw [execStep_succ_of_lt I Q hlt, ihk, toEuclideanCLM_kronecker_prodState,
      map_one, one_apply_eq_self]
    have hbare : Matrix.toEuclideanCLM (n := Fin q → Bool) (𝕜 := ℂ)
        (Q.segments ⟨k, Nat.lt_succ_of_lt hlt⟩).1 (bareStep Q k) = bareStep Q (k + 1) :=
      (bareStep_succ_of_le Q hle).symm
    rw [hbare]
    have hdet := (hasDeterministicFailurePattern_iff Q F).mp hF ⟨k, hlt⟩
    rw [bareStateBefore_eq] at hdet
    have hseg : segmentUnitary (inducedUTS I) 0 (k + 1) (by omega)
        (fun j => F ⟨j.1, by omega⟩) =
        inducedAncillaUnitary I ⟨k, hlt⟩ (F ⟨k, hlt⟩) *
          segmentUnitary (inducedUTS I) 0 k (by omega) (fun j => F ⟨j.1, by omega⟩) := by
      simpa [inducedUTS, zero_add] using
        segmentUnitary_succ (inducedUTS I) 0 k (by omega) (fun j : Fin (k + 1) => F ⟨j.1, by omega⟩)
    have hseg_coe : (segmentUnitary (inducedUTS I) 0 (k + 1) (by omega)
        (fun j => F ⟨j.1, by omega⟩)).1 =
        (inducedAncillaUnitary I ⟨k, hlt⟩ (F ⟨k, hlt⟩)).1 *
          (segmentUnitary (inducedUTS I) 0 k (by omega) (fun j => F ⟨j.1, by omega⟩)).1 :=
      congrArg Subtype.val hseg
    rw [hseg_coe, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    by_cases hen : (⟨k, hlt⟩ : Fin n) ∈ I.enabled
    · simp only [hen, ↓reduceIte, inducedAncillaUnitary]
      exact applyBlock_prodState_deterministic hdet (I.block ⟨k, hlt⟩) _
    · simp only [hen, ↓reduceIte, inducedAncillaUnitary, OneMemClass.coe_one, map_one,
        one_apply_eq_self]

/-- **Lemma `lem:ancilla-evolution` (Induced Ancilla Evolution, `main.tex:388-403`)**:
For every instrumentation `I` with `m = I.ancillas`, the ancilla-only unitaries
`W^i_0, W^i_1 = inducedAncillaUnitary I i 0/1` depend solely on `I`, and for every program `Q`
with deterministic failure pattern `F`, the state of `I(Q)` immediately after the `i`-th
assertion position is `|φ_i⟩ ⊗ (W^i_{F_i} ⋯ W^1_{F_1}) |0^m⟩`. -/
theorem induced_ancilla_evolution {n : ℕ} (I : Instrumentation n) :
    ∃ W : Fin n → Bool → Matrix.unitaryGroup (Fin I.ancillas → Bool) ℂ,
      (∀ i b, W i b = inducedAncillaUnitary I i b) ∧
      ∀ (q : ℕ) (Q : QuantumProgram q n) (F : Fin n → Bool),
        HasDeterministicFailurePattern Q F →
        ∀ i : Fin n,
          execStateAfter I Q i =
            prodState (bareStateBefore Q i)
              (Matrix.toEuclideanCLM (n := Fin I.ancillas → Bool) (𝕜 := ℂ)
                (segmentUnitary (inducedUTS I) 0 (i.1 + 1) (by omega)
                  (fun j => F ⟨j.1, by omega⟩)).1
                (ket (zeroBits I.ancillas))) := by
  refine ⟨inducedAncillaUnitary I, fun _ _ => rfl, fun q Q F hF i => ?_⟩
  rw [execStateAfter_eq_execStep, bareStateBefore_eq]
  exact execStep_deterministic I Q hF (i.1 + 1) i.2

/-- Final state of `I(Q)` on a program with deterministic failure pattern `F` factors as the
final bare program state tensored with the final state of `inducedUTS I` on input `F`
(proof of Lemma `lem:reduction`, `main.tex:426`). -/
theorem execFinalState_deterministic {q n : ℕ} (I : Instrumentation n) (Q : QuantumProgram q n)
    {F : Fin n → Bool} (hF : HasDeterministicFailurePattern Q F) :
    execFinalState I Q = prodState (bareFinalState Q) (finalState (inducedUTS I) F) := by
  rw [execFinalState_eq, execStep_deterministic I Q hF n (le_refl n),
    toEuclideanCLM_kronecker_prodState, map_one, one_apply_eq_self]
  have hbare : Matrix.toEuclideanCLM (n := Fin q → Bool) (𝕜 := ℂ)
      (Q.segments ⟨n, Nat.lt_succ_self n⟩).1 (bareStep Q n) = bareFinalState Q := by
    rw [bareFinalState_eq]
    exact (bareStep_succ_of_le Q (le_refl n)).symm
  rw [hbare, finalState_eq, inputOperator_eq]
  rfl

/-- Trivial 1-qubit program witnessing any prescribed deterministic failure pattern
`x : Fin n → Bool` (footnote to Lemma `lem:reduction`, `main.tex:424-425`). -/
noncomputable def witnessProgram {n : ℕ} (x : Fin n → Bool) : QuantumProgram 1 n where
  init := ket (zeroBits 1)
  init_norm := norm_ket (zeroBits 1)
  segments _ := 1
  projectors i := pureState (ket (fun _ => x i))
  isProjector i := IsProjector.pureState (norm_ket (fun _ => x i))

theorem bareStep_witnessProgram {n : ℕ} (x : Fin n → Bool) (k : ℕ) :
    bareStep (witnessProgram x) k = ket (zeroBits 1) := by
  induction k with
  | zero => rw [bareStep_zero]; rfl
  | succ k ih =>
    by_cases h : k ≤ n
    · rw [bareStep_succ_of_le _ h]
      change Matrix.toEuclideanCLM (n := Fin 1 → Bool) (𝕜 := ℂ) 1
        (bareStep (witnessProgram x) k) = _
      rw [map_one, one_apply_eq_self, ih]
    · rw [bareStep_succ_of_gt _ h, ih]

/-- For every bit-string `x : Fin n → Bool`, `witnessProgram x` has deterministic failure
pattern `x` (footnote to Lemma `lem:reduction`, `main.tex:424-425`). -/
theorem hasDeterministicFailurePattern_witnessProgram {n : ℕ} (x : Fin n → Bool) :
    HasDeterministicFailurePattern (witnessProgram x) x := by
  rw [hasDeterministicFailurePattern_iff]
  intro i
  have hbare : bareStateBefore (witnessProgram x) i = ket (zeroBits 1) := by
    rw [bareStateBefore_eq]
    exact bareStep_witnessProgram x (i.1 + 1)
  rw [hbare]
  constructor
  · intro hfalse
    ext y
    simp only [witnessProgram, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
      pureState_apply, ket_apply]
    rw [Finset.sum_eq_single (zeroBits 1)]
    · have heq : (fun _ : Fin 1 => x i) = zeroBits 1 := by
        ext j; simp [zeroBits_apply, hfalse]
      simp [heq]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro htrue
    ext y
    simp only [witnessProgram, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
      pureState_apply, ket_apply, WithLp.ofLp_zero, Pi.zero_apply]
    rw [Finset.sum_eq_single (zeroBits 1)]
    · have hne : zeroBits 1 ≠ (fun _ : Fin 1 => x i) := by
        intro heq
        have h0 := congrFun heq ⟨0, Nat.zero_lt_one⟩
        simp [zeroBits_apply, htrue] at h0
      simp [hne]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Lemma `lem:reduction` (Strategy-to-Transition-System Reduction, `main.tex:406-432`)**:
If a `T`-round strategy `S` solves any bit-string task `task` (in particular `ListAll`,
`ExistFail`, or `FirstFail`), then the induced `T`-round unitary transition system
`inducedMultiUTS S` has round-`t` Hilbert space dimension `2^{S_t}` and solves `task`
on every input `x : Fin n → Bool`. -/
theorem strategy_to_uts_reduction {n T : ℕ} (S : Strategy n T) {α : Type*}
    (task : (Fin n → Bool) → α) (hS : S.SolvesTask task) :
    (∀ t : Fin T, Fintype.card (Fin (S.rounds t).ancillas → Bool) = 2 ^ (S.rounds t).ancillas) ∧
    (inducedMultiUTS S).SolvesTask task := by
  refine ⟨fun t => by simp, ?_⟩
  rw [Strategy.solvesTask_iff] at hS
  rw [MultiRoundUTS.solvesTask_iff]
  rcases hS with ⟨dec, hdec⟩
  refine ⟨fun r => dec (fun t => restrictReadout (S.rounds t) (r t)), ?_⟩
  intro x r hr
  have hQ := hasDeterministicFailurePattern_witnessProgram x
  have hpos : 0 < S.transcriptProb (witnessProgram x)
      (fun t => restrictReadout (S.rounds t) (r t)) := by
    rw [Strategy.transcriptProb_eq]
    refine Finset.prod_pos fun t _ => ?_
    rw [execFinalState_deterministic (S.rounds t) (witnessProgram x) hQ,
      readoutProb_prodState (S.rounds t) (norm_bareFinalState (witnessProgram x))]
    have hmem : r t ∈ Finset.univ.filter
        (fun y => restrictReadout (S.rounds t) y = restrictReadout (S.rounds t) (r t)) := by
      simp
    have hrt : (finalState (inducedUTS (S.rounds t)) x).ofLp (r t) ≠ 0 := hr t
    have hterm : 0 < ‖(finalState (inducedUTS (S.rounds t)) x).ofLp (r t)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hrt)
    have hle : ‖(finalState (inducedUTS (S.rounds t)) x).ofLp (r t)‖ ^ 2 ≤
        measureProb (finalState (inducedUTS (S.rounds t)) x)
          (Finset.univ.filter
            (fun y => restrictReadout (S.rounds t) y = restrictReadout (S.rounds t) (r t))) := by
      rw [measureProb]
      exact Finset.single_le_sum
        (f := fun y => ‖(finalState (inducedUTS (S.rounds t)) x).ofLp y‖ ^ 2)
        (fun y _ => sq_nonneg _) hmem
    exact lt_of_lt_of_le hterm hle
  exact hdec 1 (witnessProgram x) x hQ _ hpos

/-- Specialization of Lemma `lem:reduction` to `ListAll`. -/
theorem strategy_to_uts_reduction_list {n T : ℕ} (S : Strategy n T)
    (hS : S.SolvesTask (@taskList n)) : (inducedMultiUTS S).SolvesTask (@taskList n) :=
  (strategy_to_uts_reduction S taskList hS).2

/-- Specialization of Lemma `lem:reduction` to `ExistFail`. -/
theorem strategy_to_uts_reduction_exist {n T : ℕ} (S : Strategy n T)
    (hS : S.SolvesTask (@taskExist n)) : (inducedMultiUTS S).SolvesTask (@taskExist n) :=
  (strategy_to_uts_reduction S taskExist hS).2

/-- Specialization of Lemma `lem:reduction` to `FirstFail`. -/
theorem strategy_to_uts_reduction_first {n T : ℕ} (S : Strategy n T)
    (hS : S.SolvesTask (@taskFirst n)) : (inducedMultiUTS S).SolvesTask (@taskFirst n) :=
  (strategy_to_uts_reduction S taskFirst hS).2

/-- **Lemma `lem:answer-separation` (Answer Separation, `main.tex:440-448`)**:
If a `T`-round unitary transition system solves `task` and `u, v : Fin n → Bool` have
different correct answers, then there exists a round `t : Fin T` in which `|ψ^t(u)⟩` and
`|ψ^t(v)⟩` are supported on disjoint sets of computational basis states, and in particular
`⟨ψ^t(u) | ψ^t(v)⟩ = 0`. -/
theorem answer_separation {n T : ℕ} {ι : Fin T → Type*}
    [∀ t, Fintype (ι t)] [∀ t, DecidableEq (ι t)]
    (U : MultiRoundUTS n T ι) {α : Type*} (task : (Fin n → Bool) → α)
    (hU : U.SolvesTask task) {u v : Fin n → Bool} (hne : task u ≠ task v) :
    ∃ t : Fin T,
      (∀ k : ι t,
        (finalState (U.rounds t) u).ofLp k = 0 ∨ (finalState (U.rounds t) v).ofLp k = 0) ∧
      inner ℂ (finalState (U.rounds t) u) (finalState (U.rounds t) v) = 0 := by
  rw [MultiRoundUTS.solvesTask_iff] at hU
  rcases hU with ⟨dec, hdec⟩
  have hdisj : ∃ t : Fin T, ∀ k : ι t,
      (finalState (U.rounds t) u).ofLp k = 0 ∨ (finalState (U.rounds t) v).ofLp k = 0 := by
    by_contra hall
    push Not at hall
    choose r hr using hall
    have hru : dec r = task u := hdec u r (fun t => (hr t).1)
    have hrv : dec r = task v := hdec v r (fun t => (hr t).2)
    exact hne (hru.symm.trans hrv)
  rcases hdisj with ⟨t, ht⟩
  refine ⟨t, ht, ?_⟩
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases ht k with hu | hv
  · simp [RCLike.inner_apply, hu]
  · simp [RCLike.inner_apply, hv]

end Papers.arxiv_2607_11665
