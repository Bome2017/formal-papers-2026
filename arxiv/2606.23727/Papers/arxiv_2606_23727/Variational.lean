module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ammar Daskin, "Pauli-Z Moment Matrices in
   the Variational Quantum Power Method: Goemans-Williamson Rounding, Qubit Locking, and a
   Correlation-Based Circuit-Cutting Heuristic", arXiv:2606.23727,
   https://arxiv.org/abs/2606.23727. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import Papers.arxiv_2606_23727.MomentMatrix
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variational Quantum Algorithms: QAOA Certification, VQPM, and Qubit Locking

This module formalizes Section 3 of *Certifying Quantum Optimization and Circuit Cutting by
Using Quantum--Classical Moment Duality* (`arXiv:2606.23727`, `main.tex`).

## Main definitions

* `Papers.arxiv_2606_23727.plusState`, `Papers.arxiv_2606_23727.qaoaCostUnitary`,
  `Papers.arxiv_2606_23727.qaoaMixerUnitary`, `Papers.arxiv_2606_23727.qaoaState`:
  depth-1 QAOA state preparation `|ψ(γ, β)⟩ = e^{-iβ H_M} e^{-iγ H_C} |+⟩^{⊗n}` (Section 3.1).
* `Papers.arxiv_2606_23727.c4Ends`: the 4-cycle graph `C_4` (Section 3.2).
* `Papers.arxiv_2606_23727.hadamard`, `Papers.arxiv_2606_23727.ctrlUnitary`: control-qubit
  quantum power iteration operators (Section 3.3.1, Eq. `eq:qpistate`).
* `Papers.arxiv_2606_23727.qubitProj`, `Papers.arxiv_2606_23727.outcomeProb`,
  `Papers.arxiv_2606_23727.lockQubit`: projective qubit-locking channel `M_i^c` (Section 3.3.4).
* `Papers.arxiv_2606_23727.realProductState`, `Papers.arxiv_2606_23727.majorityOutcome`,
  `Papers.arxiv_2606_23727.ActsTriviallyOn`: real pure product states and single-qubit
  Hamiltonian decompositions for Lemma 3.1 (`lem:leakage`).

## Main results

* `Papers.arxiv_2606_23727.qaoa_performance_certificate`: universal per-state GW certificate
  for every depth-1 QAOA state (Section 3.1, Eq. `eq:qaoa-cert`).
* `Papers.arxiv_2606_23727.qaoa_c4_optimal_correlations`: exact `C_4` QAOA (`p = 1`)
  correlations at `(γ*, β*) = (π/4, π/8)` (`⟨Z_i⟩ = 0`, edge `⟨Z_i Z_j⟩ = -1/2`, non-edge
  `⟨Z_0 Z_2⟩ = 1/4`, `E_QAOA = 3`, `F = 8/3`, Section 3.2).
* `Papers.arxiv_2606_23727.qpi_circuit_state` and
  `Papers.arxiv_2606_23727.norm_one_sub_exp_I_mul`: quantum power iteration output state and
  eigenvalue magnitude `|1 - e^{iλ}| = 2 |sin(λ/2)|` (Section 3.3.1).
* `Papers.arxiv_2606_23727.cutValue_flip` and `Papers.arxiv_2606_23727.cutValue_eq_qubo`:
  Max-Cut `ℤ₂` spin-flip invariance and QUBO encoding (Sections 3.3.2 & 3.3.4).
* `Papers.arxiv_2606_23727.isDensityMatrix_lockQubit`,
  `Papers.arxiv_2606_23727.quantumMomentMatrix_lockQubit_zero_entry`,
  `Papers.arxiv_2606_23727.quantumMomentMatrix_lockQubit_row_entry`, and
  `Papers.arxiv_2606_23727.locked_momentMatrix_literal_eq_counterexample`: feasibility
  retention under locking, exact locked moment-matrix formulas, and counterexample to the
  sign-omitted form of the displayed equation at `main.tex:473`.
* `Papers.arxiv_2606_23727.energy_leakage_under_locking`: Lemma 3.1 (`lem:leakage`),
  bounding energy leakage under majority-outcome qubit locking.
-/

public section

open Matrix Real
open scoped Kronecker ComplexOrder

namespace Papers.arxiv_2606_23727

section QAOA

/-- The uniform superposition `|+⟩^{⊗n}` over all `V`-bit computational basis strings. -/
noncomputable def plusState (V : Type*) [Fintype V] : EuclideanSpace ℂ (V → Bool) :=
  WithLp.toLp 2 (fun _ ↦ (((Real.sqrt (2 ^ Fintype.card V))⁻¹ : ℝ) : ℂ))

/-- The uniform superposition `|+⟩^{⊗n}` is a unit vector. -/
theorem norm_plusState (V : Type*) [Fintype V] [DecidableEq V] : ‖plusState V‖ = 1 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card V := by positivity
  have hsq : ‖plusState V‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [plusState, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (le_of_lt hpos),
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (ne_of_gt hpos)
  nlinarith [norm_nonneg (plusState V)]

/-- Single-qubit `X`-rotation matrix `e^{-iβ X} = cos(β) I - i sin(β) X`. -/
noncomputable def rxMatrix (β : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦ if b = c then (Real.cos β : ℂ) else -Complex.I * (Real.sin β : ℂ)

/-- Multi-qubit QAOA mixing unitary `e^{-iβ ∑_k X_k} = ⨂_k (cos β · I - i sin β · X)`. -/
noncomputable def qaoaMixerUnitary (V : Type*) [Fintype V] (β : ℝ) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  Matrix.of fun y z ↦ ∏ k : V, rxMatrix β (y k) (z k)

/-- Single-qubit `X`-rotation `rxMatrix β` is unitary. -/
theorem rxMatrix_mem_unitaryGroup (β : ℝ) : rxMatrix β ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext b c
  rw [star_eq_conjTranspose, Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]
  have hcs : ((Real.cos β : ℂ) ^ 2 + (Real.sin β : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq β
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  cases b <;> cases c <;>
    simp only [conjTranspose_apply, rxMatrix, of_apply, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, Complex.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal] <;>
    grind

/-- Multi-qubit QAOA mixer `qaoaMixerUnitary V β` is unitary. -/
theorem qaoaMixerUnitary_mem_unitaryGroup (V : Type*) [Fintype V] [DecidableEq V] (β : ℝ) :
    qaoaMixerUnitary V β ∈ unitaryGroup (V → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext y z
  rw [star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
  have hterm :
      (∑ x : V → Bool, (qaoaMixerUnitary V β)ᴴ y x * qaoaMixerUnitary V β x z) =
        ∏ k : V, ∑ b : Bool, (rxMatrix β)ᴴ (y k) b * rxMatrix β b (z k) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [conjTranspose_apply, qaoaMixerUnitary, of_apply, star_prod,
      ← Finset.prod_mul_distrib]
  rw [hterm]
  have h1 : ∀ k : V, ∑ b : Bool, (rxMatrix β)ᴴ (y k) b * rxMatrix β b (z k) =
      if y k = z k then 1 else 0 := fun k ↦ by
    have hu := congrFun (congrFun ((Matrix.mem_unitaryGroup_iff').mp
      (rxMatrix_mem_unitaryGroup β)) (y k)) (z k)
    simpa [star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply] using hu
  simp_rw [h1]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨k, hk⟩ : ∃ k, y k ≠ z k := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

variable {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]

/-- Cost phase-separation unitary `e^{-iγ H_C}` for Max-Cut, diagonal in the computational basis
with entries `e^{-iγ Cut(z)}`. -/
noncomputable def qaoaCostUnitary (ends : ι → V × V) (w : ι → ℝ) (γ : ℝ) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  diagonal fun z ↦ Complex.exp (-Complex.I * (γ : ℂ) *
    (Cslib.Algorithms.Lean.MaxCut.cutValue ends w z : ℂ))

/-- The depth-1 QAOA state `|ψ(γ, β)⟩ = e^{-iβ H_M} e^{-iγ H_C} |+⟩^{⊗n}` (Section 3.1). -/
noncomputable def qaoaState (ends : ι → V × V) (w : ι → ℝ) (γ β : ℝ) :
    EuclideanSpace ℂ (V → Bool) :=
  WithLp.toLp 2 ((qaoaMixerUnitary V β * qaoaCostUnitary ends w γ) *ᵥ (plusState V).ofLp)

/-- `qaoaCostUnitary` is unitary. -/
theorem qaoaCostUnitary_mem_unitaryGroup (ends : ι → V × V) (w : ι → ℝ) (γ : ℝ) :
    qaoaCostUnitary ends w γ ∈ unitaryGroup (V → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext y z
  rw [qaoaCostUnitary, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
    Matrix.one_apply]
  split_ifs with h
  · subst h
    simp only [diagonal_apply_eq, Pi.star_apply, Complex.star_def, ← Complex.exp_conj]
    rw [← Complex.exp_add]
    have hsum :
        (starRingEnd ℂ) (-Complex.I * (γ : ℂ) *
            (Cslib.Algorithms.Lean.MaxCut.cutValue ends w y : ℂ)) +
          -Complex.I * (γ : ℂ) * (Cslib.Algorithms.Lean.MaxCut.cutValue ends w y : ℂ) = 0 := by
      simp [Complex.conj_I, Complex.conj_ofReal]
    rw [hsum, Complex.exp_zero]
  · simp [diagonal_apply_ne _ h]

/-- Every depth-1 QAOA state `|ψ(γ, β)⟩` is normalized. -/
theorem norm_qaoaState (ends : ι → V × V) (w : ι → ℝ) (γ β : ℝ) :
    ‖qaoaState ends w γ β‖ = 1 := by
  have hU : qaoaMixerUnitary V β * qaoaCostUnitary ends w γ ∈ unitaryGroup (V → Bool) ℂ :=
    (unitaryGroup (V → Bool) ℂ).mul_mem
      (qaoaMixerUnitary_mem_unitaryGroup V β) (qaoaCostUnitary_mem_unitaryGroup ends w γ)
  have hnorm := (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp hU (plusState V)
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (qaoaMixerUnitary V β * qaoaCostUnitary ends w γ)
    (plusState V)‖ = 1
  rw [hnorm, norm_plusState]

/-- Every depth-1 QAOA pure state defines a valid density matrix. -/
theorem isDensityMatrix_qaoaState (ends : ι → V × V) (w : ι → ℝ) (γ β : ℝ) :
    Cslib.Quantum.IsDensityMatrix (Cslib.Quantum.pureState (qaoaState ends w γ β)) :=
  Cslib.Quantum.isDensityMatrix_pureState (norm_qaoaState ends w γ β)

/-- **QAOA Performance Certificate (Section 3.1, Eq. `eq:qaoa-cert`)**: For arbitrary QAOA angles
`(γ, β)` and non-negative edge weights, the Pauli-`Z` moment matrix is SoS-feasible and the
GW-rounded cut value satisfies `F(γ, β) ≥ α_GW · E_QAOA(γ, β)`. -/
theorem qaoa_performance_certificate (ends : ι → V × V) {w : ι → ℝ} (hw : ∀ e, 0 ≤ w e)
    (γ β : ℝ) :
    let ρ := Cslib.Quantum.pureState (qaoaState ends w γ β)
    quantumMomentMatrix ρ ∈ SoSCone V ∧
      Real.goemansWilliamsonConstant * quantumEnergy ends w ρ ≤ gwRoundedObjective ends w ρ := by
  have hρ := isDensityMatrix_qaoaState ends w γ β
  exact ⟨quantumMomentMatrix_mem_SoSCone hρ,
    goemansWilliamsonConstant_mul_quantumEnergy_le_gwRoundedObjective ends hw hρ⟩

/-- The 4-cycle `C_4` with edges `(0,1), (1,2), (2,3), (3,0)` (Section 3.2). -/
def c4Ends : Fin 4 → Fin 4 × Fin 4 :=
  ![(0, 1), (1, 2), (2, 3), (3, 0)]

/-- Closed-form evaluation of `(qaoaState c4Ends 1 (π/4) (π/8)).ofLp` on all 16 basis states. -/
private theorem qaoaState_c4_apply (y : Fin 4 → Bool) :
    (qaoaState c4Ends (fun _ ↦ 1) (Real.pi / 4) (Real.pi / 8)).ofLp y =
      if y 0 = y 1 ∧ y 1 = y 2 ∧ y 2 = y 3 then Complex.I / 8
      else if y 0 ≠ y 1 ∧ y 1 ≠ y 2 ∧ y 2 ≠ y 3 then (-2 + Complex.I / 2) / 4
      else if y 0 = y 2 ∧ y 1 = y 3 then (-2 + Complex.I / 2) / 4
      else if (y 0 ≠ y 2) ∧ (y 1 ≠ y 3) then (-1 - Complex.I / 2) / 4
      else -1 / 8 := by
  have hsc : Real.sin (Real.pi / 8) ^ 2 + Real.cos (Real.pi / 8) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  have h2sc : 2 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) = Real.sqrt 2 / 2 := by
    have h := Real.sin_two_mul (Real.pi / 8)
    have hpi : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
    rw [hpi, Real.sin_pi_div_four] at h
    linarith
  have hcs2 : Real.cos (Real.pi / 8) ^ 2 - Real.sin (Real.pi / 8) ^ 2 = Real.sqrt 2 / 2 := by
    have h := Real.cos_two_mul' (Real.pi / 8)
    have hpi : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
    rw [hpi, Real.cos_pi_div_four] at h
    linarith
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h16 : Real.sqrt ((2 : ℝ) ^ Fintype.card (Fin 4)) = 4 := by
    rw [Fintype.card_fin]
    have : ((2 : ℝ) ^ 4) = 4 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hexp0 : Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (0 : ℂ)) = 1 := by simp
  have hexp2 : Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (2 : ℂ)) = -Complex.I := by
    have : -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (2 : ℂ) = -(((Real.pi : ℂ) / 2) * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have hexp4 : Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (4 : ℂ)) = -1 := by
    have : -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (4 : ℂ) = -((Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hmul :
      (qaoaState c4Ends (fun _ ↦ 1) (Real.pi / 4) (Real.pi / 8)).ofLp y =
        (4 : ℂ)⁻¹ * ∑ z : Fin 4 → Bool,
          (∏ k : Fin 4, rxMatrix (Real.pi / 8) (y k) (z k)) *
          Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ) *
            (Cslib.Algorithms.Lean.MaxCut.cutValue c4Ends (fun _ ↦ 1) z : ℂ)) := by
    rw [qaoaState]
    change ((qaoaMixerUnitary (Fin 4) (Real.pi / 8) *
      qaoaCostUnitary c4Ends (fun _ ↦ 1) (Real.pi / 4)) *ᵥ (plusState (Fin 4)).ofLp) y = _
    rw [← Matrix.mulVec_mulVec, qaoaCostUnitary]
    simp only [qaoaMixerUnitary, plusState, h16, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_eq_single z (fun x _ hx ↦ by simp [Matrix.diagonal_apply_ne _ hx.symm])
      (by simp)]
    simp only [Matrix.diagonal_apply_eq, Complex.ofReal_inv, Complex.ofReal_ofNat]
    ring
  rw [hmul]
  have hsum4 : ∀ f : (Fin 4 → Bool) → ℂ,
      (∑ z : Fin 4 → Bool, f z) =
        ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, f ![b0, b1, b2, b3] := by
    intro f
    let e : (Bool × Bool × Bool × Bool) ≃ (Fin 4 → Bool) :=
      { toFun := fun ⟨b0, b1, b2, b3⟩ ↦ ![b0, b1, b2, b3]
        invFun := fun z ↦ (z 0, z 1, z 2, z 3)
        left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
        right_inv := fun z ↦ by
          ext i
          fin_cases i <;> rfl }
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl)]
    simp [e, Fintype.sum_prod_type]
  rw [hsum4]
  have hcs_c : (Real.cos (Real.pi / 8) : ℂ) ^ 2 + (Real.sin (Real.pi / 8) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (Real.pi / 8)
  have h2sc_c :
      2 * (Real.sin (Real.pi / 8) : ℂ) * (Real.cos (Real.pi / 8) : ℂ) =
        (Real.sqrt 2 : ℂ) / 2 := by
    exact_mod_cast h2sc
  have hcs2_c :
      (Real.cos (Real.pi / 8) : ℂ) ^ 2 - (Real.sin (Real.pi / 8) : ℂ) ^ 2 =
        (Real.sqrt 2 : ℂ) / 2 := by
    exact_mod_cast hcs2
  have hsq2_c : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast hsq2
  have h4cs : (Real.cos (Real.pi / 8) : ℂ) ^ 4 + (Real.sin (Real.pi / 8) : ℂ) ^ 4 = 3 / 4 := by
    grind
  have hc2s2 : (Real.cos (Real.pi / 8) : ℂ) ^ 2 * (Real.sin (Real.pi / 8) : ℂ) ^ 2 = 1 / 8 := by
    grind
  have hc3s :
      (Real.cos (Real.pi / 8) : ℂ) ^ 3 * (Real.sin (Real.pi / 8) : ℂ) -
        (Real.cos (Real.pi / 8) : ℂ) * (Real.sin (Real.pi / 8) : ℂ) ^ 3 = 1 / 4 := by
    grind
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by grind
  have hI4 : Complex.I ^ 4 = 1 := by grind
  have hI5 : Complex.I ^ 5 = Complex.I := by grind
  cases h0 : y 0 <;> cases h1 : y 1 <;> cases h2 : y 2 <;> cases h3 : y 3 <;>
    simp only [Fin.prod_univ_four, Fintype.sum_bool, rxMatrix, Matrix.of_apply,
      Cslib.Algorithms.Lean.MaxCut.cutValue, c4Ends, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, h0, h1, h2, h3, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte, ne_eq, not_true_eq_false, not_false_eq_true,
      and_self, and_false, and_true, add_zero, zero_add,
      Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_add, hexp0,
      show (1 : ℂ) + 1 = 2 by norm_num, hexp2,
      show (2 : ℂ) + 1 + 1 = 4 by norm_num, hexp4] <;>
    (ring_nf; simp only [hI2, hI3, hI4, hI5]; grind)

/-- **Exact `C_4` QAOA (`p = 1`) Computation (Section 3.2, `main.tex:372-386`)**: At optimal
angles `(γ*, β*) = (π/4, π/8)`, the single-qubit expectations vanish, all edge correlations equal
`-1/2`, the opposite-vertex non-edge correlations equal `+1/4` (correcting the `0` entry in
`main.tex:372-380`), `E_QAOA = 3`, and `F(π/4, π/8) = 8/3`. -/
theorem qaoa_c4_optimal_correlations :
    let ρ := Cslib.Quantum.pureState (qaoaState c4Ends (fun _ ↦ 1) (Real.pi / 4) (Real.pi / 8))
    (∀ i : Fin 4, quantumMomentMatrix ρ none (some i) = 0) ∧
    (∀ e : Fin 4, correlationSubmatrix ρ (c4Ends e).1 (c4Ends e).2 = -1 / 2) ∧
    correlationSubmatrix ρ 0 2 = 1 / 4 ∧
    correlationSubmatrix ρ 1 3 = 1 / 4 ∧
    quantumEnergy c4Ends (fun _ ↦ 1) ρ = 3 ∧
    gwRoundedObjective c4Ends (fun _ ↦ 1) ρ = 8 / 3 := by
  intro ρ
  have hsum4 : ∀ f : (Fin 4 → Bool) → ℂ,
      (∑ z : Fin 4 → Bool, f z) =
        ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, f ![b0, b1, b2, b3] := by
    intro f
    let e : (Bool × Bool × Bool × Bool) ≃ (Fin 4 → Bool) :=
      { toFun := fun ⟨b0, b1, b2, b3⟩ ↦ ![b0, b1, b2, b3]
        invFun := fun z ↦ (z 0, z 1, z 2, z 3)
        left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
        right_inv := fun z ↦ by
          ext i
          fin_cases i <;> rfl }
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl)]
    simp [e, Fintype.sum_prod_type]
  have hdiag : ∀ z : Fin 4 → Bool,
      ρ z z =
        if z 0 = z 1 ∧ z 1 = z 2 ∧ z 2 = z 3 then (1 / 64 : ℂ)
        else if z 0 ≠ z 1 ∧ z 1 ≠ z 2 ∧ z 2 ≠ z 3 then (17 / 64 : ℂ)
        else if z 0 = z 2 ∧ z 1 = z 3 then (17 / 64 : ℂ)
        else if (z 0 ≠ z 2) ∧ (z 1 ≠ z 3) then (5 / 64 : ℂ)
        else (1 / 64 : ℂ) := by
    intro z
    change Cslib.Quantum.pureState
      (qaoaState c4Ends (fun _ ↦ 1) (Real.pi / 4) (Real.pi / 8)) z z = _
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    rw [Cslib.Quantum.pureState_apply, qaoaState_c4_apply]
    split_ifs <;> (simp only [Complex.star_def, map_div₀, map_add, map_sub, map_neg, map_ofNat,
      map_one, Complex.conj_I]; grind)
  have hZ : ∀ i : Fin 4, quantumMomentMatrix ρ none (some i) = 0 := by
    intro i
    rw [quantumMomentMatrix_none_some, trace_mul_pauliZAt_eq, hsum4]
    fin_cases i <;>
      simp [hdiag, Cslib.BitString.signVal_false, Cslib.BitString.signVal_true] <;>
      norm_num
  have hEdge : ∀ e : Fin 4, correlationSubmatrix ρ (c4Ends e).1 (c4Ends e).2 = -1 / 2 := by
    intro e
    rw [correlationSubmatrix_apply, trace_mul_pauliZAt_mul_eq, hsum4]
    fin_cases e <;>
      simp [c4Ends, hdiag, Cslib.BitString.signVal_false,
        Cslib.BitString.signVal_true] <;> norm_num
  have h02 : correlationSubmatrix ρ 0 2 = 1 / 4 := by
    rw [correlationSubmatrix_apply, trace_mul_pauliZAt_mul_eq, hsum4]
    simp [hdiag, Cslib.BitString.signVal_false, Cslib.BitString.signVal_true]
    norm_num
  have h13 : correlationSubmatrix ρ 1 3 = 1 / 4 := by
    rw [correlationSubmatrix_apply, trace_mul_pauliZAt_mul_eq, hsum4]
    simp [hdiag, Cslib.BitString.signVal_false, Cslib.BitString.signVal_true]
    norm_num
  have hTr : ρ.trace = 1 := (isDensityMatrix_qaoaState _ _ _ _).trace_eq_one
  have hE : quantumEnergy c4Ends (fun _ ↦ 1) ρ = 3 := by
    rw [quantumEnergy_eq_sosObjective _ _ hTr, sosObjective_eq]
    have hq : ∀ e : Fin 4,
        quantumMomentMatrix ρ (some (c4Ends e).1) (some (c4Ends e).2) = -1 / 2 := fun e ↦ by
      rw [quantumMomentMatrix_some_some, ← correlationSubmatrix_apply]
      exact hEdge e
    simp_rw [hq]
    norm_num
  have hF : gwRoundedObjective c4Ends (fun _ ↦ 1) ρ = 8 / 3 := by
    rw [gwRoundedObjective_eq]
    simp_rw [hEdge]
    have harccos : Real.arccos (-1 / 2) = 2 * Real.pi / 3 := by
      have h12 : Real.arccos (1 / 2) = Real.pi / 3 := by
        rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.arccos_neg, h12]
      ring
    simp_rw [harccos, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  exact ⟨hZ, hEdge, h02, h13, hE, hF⟩

end QAOA

section VQPM

variable {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]

/-- Single-qubit Hadamard gate `H = (1/√2) [[1, 1], [1, -1]]`. -/
noncomputable def hadamard : Matrix Bool Bool ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • Matrix.of fun b c ↦ if b && c then -1 else 1

/-- Controlled unitary `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ U` on control qubit `Bool` and target `κ`. -/
def ctrlUnitary {κ : Type*} [DecidableEq κ] (U : Matrix κ κ ℂ) :
    Matrix (Bool × κ) (Bool × κ) ℂ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then
      if p.1 then U p.2 q.2 else (1 : Matrix κ κ ℂ) p.2 q.2
    else 0

/-- **Quantum Power Iteration State (Section 3.3.1, Eq. `eq:qpistate`)**: Applying
`(H ⊗ I) · ctrl-U · (H ⊗ I)` to `|0⟩ ⊗ |ψ₀⟩` yields
`(1/2) [|0⟩ ⊗ (I + U)|ψ₀⟩ + |1⟩ ⊗ (I - U)|ψ₀⟩]`. -/
theorem qpi_circuit_state {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Matrix κ κ ℂ) (ψ : EuclideanSpace ℂ κ) :
    ((hadamard ⊗ₖ (1 : Matrix κ κ ℂ)) * ctrlUnitary U *
        (hadamard ⊗ₖ (1 : Matrix κ κ ℂ))) *ᵥ
      (Cslib.Quantum.prodState (Cslib.Quantum.ket false) ψ).ofLp =
    ((2 : ℂ)⁻¹ • (Cslib.Quantum.prodState (Cslib.Quantum.ket false)
        (WithLp.toLp 2 (((1 : Matrix κ κ ℂ) + U) *ᵥ ψ.ofLp)) +
      Cslib.Quantum.prodState (Cslib.Quantum.ket true)
        (WithLp.toLp 2 (((1 : Matrix κ κ ℂ) - U) *ᵥ ψ.ofLp)))).ofLp := by
  have hsq2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv]
    have : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [this]
  have hstep1 :
      (hadamard ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ
        (Cslib.Quantum.prodState (Cslib.Quantum.ket false) ψ).ofLp =
      fun p : Bool × κ ↦ (Real.sqrt 2 : ℂ)⁻¹ * ψ.ofLp p.2 := by
    rw [Cslib.Quantum.kronecker_mulVec_prodState, Matrix.one_mulVec]
    ext ⟨b, k⟩
    simp only [hadamard, Matrix.mulVec, dotProduct, Fintype.sum_bool, Cslib.Quantum.ket_apply]
    cases b <;> simp
  have hstep2 :
      ctrlUnitary U *ᵥ (fun p : Bool × κ ↦ (Real.sqrt 2 : ℂ)⁻¹ * ψ.ofLp p.2) =
      fun p : Bool × κ ↦
        (Real.sqrt 2 : ℂ)⁻¹ * if p.1 then (U *ᵥ ψ.ofLp) p.2 else ψ.ofLp p.2 := by
    ext ⟨b, k⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, ctrlUnitary,
      Matrix.of_apply]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      rw [zero_add, Finset.sum_eq_single k (fun x _ hx ↦ by simp [Matrix.one_apply_ne (Ne.symm hx)])
        (by simp)]
      simp [Matrix.one_apply_eq]
    · simp only [Bool.true_eq_false, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      rw [add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hstep1, hstep2]
  ext ⟨b, k⟩
  have hsum_one : ∀ c : ℂ, ∀ f : κ → ℂ,
      (∑ x : κ, c * (1 : Matrix κ κ ℂ) k x * f x) = c * f k := fun c f ↦ by
    rw [Finset.sum_eq_single k (fun x _ hx ↦ by simp [Matrix.one_apply_ne (Ne.symm hx)])
      (by simp)]
    simp [Matrix.one_apply_eq]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
    Matrix.kroneckerMap_apply, hadamard, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply,
    Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply, Matrix.add_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec, Pi.sub_apply]
  cases b
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, mul_one, zero_mul, add_zero, one_mul]
    rw [hsum_one, hsum_one]
    have hfac :
        (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * ∑ x, U k x * ψ.ofLp x) +
          (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * ψ.ofLp k) =
        ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * (ψ.ofLp k + ∑ x, U k x * ψ.ofLp x) := by
      ring
    rw [hfac, hsq2]
  · simp only [Bool.true_and, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
      mul_one, mul_neg, zero_mul, zero_add, one_mul]
    rw [hsum_one, hsum_one]
    have hfac :
        -(Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * ∑ x, U k x * ψ.ofLp x) +
          (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * ψ.ofLp k) =
        ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * (ψ.ofLp k - ∑ x, U k x * ψ.ofLp x) := by
      ring
    rw [hfac, hsq2]

/-- Eigenvalue magnitude of `I - e^{iλ}` in quantum power iteration:
`‖1 - e^{iλ}‖ = 2 |sin(λ / 2)|` (Section 3.3.1, `main.tex:428`). -/
theorem norm_one_sub_exp_I_mul (lam : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * (lam : ℂ))‖ = 2 * |Real.sin (lam / 2)| := by
  have hsq : ‖(1 : ℂ) - Complex.exp (Complex.I * (lam : ℂ))‖ ^ 2 =
      (2 * |Real.sin (lam / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : ((1 : ℂ) - Complex.exp (Complex.I * (lam : ℂ))).re = 1 - Real.cos lam := by
      rw [Complex.sub_re, Complex.one_re, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    have him : ((1 : ℂ) - Complex.exp (Complex.I * (lam : ℂ))).im = -Real.sin lam := by
      rw [Complex.sub_im, Complex.one_im, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
      ring
    rw [hre, him, mul_pow, sq_abs]
    have hcs := Real.cos_sq_add_sin_sq lam
    have hcos : Real.cos lam = 1 - 2 * Real.sin (lam / 2) ^ 2 := by
      have h := Real.cos_two_mul (lam / 2)
      have h2 : 2 * (lam / 2) = lam := by ring
      rw [h2] at h
      have hcs2 := Real.cos_sq_add_sin_sq (lam / 2)
      linarith
    nlinarith
  have h1 : 0 ≤ ‖(1 : ℂ) - Complex.exp (Complex.I * (lam : ℂ))‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * |Real.sin (lam / 2)| := by positivity
  nlinarith

omit [Fintype V] [DecidableEq V] in
/-- **Global `ℤ₂` Spin-Flip Symmetry of Max-Cut (Section 3.3.4, `main.tex:468`)**: Flipping all
spins preserves the cut weight, so every cut has an equivalent representative with any designated
qubit fixed to `true` (`|1⟩`). -/
theorem cutValue_flip (ends : ι → V × V) (w : ι → ℝ) (side : V → Bool) :
    Cslib.Algorithms.Lean.MaxCut.cutValue ends w (fun i ↦ !side i) =
      Cslib.Algorithms.Lean.MaxCut.cutValue ends w side := by
  rw [Cslib.Algorithms.Lean.MaxCut.cutValue, Cslib.Algorithms.Lean.MaxCut.cutValue]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  cases side (ends e).1 <;> cases side (ends e).2 <;> simp

omit [Fintype V] [DecidableEq V] in
/-- **Max-Cut QUBO Identity (Section 3.3.2, `main.tex:432-436`)**: For binary spins
`x_i ∈ {0, 1}`, `Cut(x) = ∑_e w_e (x_{u_e} + x_{v_e} - 2 x_{u_e} x_{v_e})`. -/
theorem cutValue_eq_qubo (ends : ι → V × V) (w : ι → ℝ) (x : V → Bool) :
    Cslib.Algorithms.Lean.MaxCut.cutValue ends w x =
      ∑ e, w e * (Cslib.BitString.bitVal ℝ (x (ends e).1) +
        Cslib.BitString.bitVal ℝ (x (ends e).2) -
        2 * Cslib.BitString.bitVal ℝ (x (ends e).1) *
          Cslib.BitString.bitVal ℝ (x (ends e).2)) := by
  rw [Cslib.Algorithms.Lean.MaxCut.cutValue]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  cases x (ends e).1 <;> cases x (ends e).2 <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, ne_eq, not_true_eq_false,
      not_false_eq_true, Cslib.BitString.bitVal_false, Cslib.BitString.bitVal_true] <;> ring

end VQPM

section QubitLocking

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Computational-basis projector `Π_i^c = |c⟩⟨c|_i ⊗ I_{\ i}` onto outcome `c` of qubit `i`
(Section 3.3.4, Eq. `main.tex:463-464`). -/
def qubitProj (i : V) (c : Bool) : Matrix (V → Bool) (V → Bool) ℂ :=
  diagonal fun z ↦ if z i = c then 1 else 0

/-- Measurement probability `P_c^{(i)} = Re Tr(ρ Π_i^c)` of outcome `c` on qubit `i`. -/
noncomputable def outcomeProb (ρ : Matrix (V → Bool) (V → Bool) ℂ) (i : V) (c : Bool) : ℝ :=
  (ρ * qubitProj i c).trace.re

/-- Projective qubit-locking channel `M_i^c(ρ) = (Π_i^c ρ Π_i^c) / Tr(ρ Π_i^c)`
(Section 3.3.4, Eq. `main.tex:462`). -/
noncomputable def lockQubit (ρ : Matrix (V → Bool) (V → Bool) ℂ) (i : V) (c : Bool) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  ((outcomeProb ρ i c : ℂ)⁻¹) • (qubitProj i c * ρ * qubitProj i c)

omit [DecidableEq V] in
/-- `qubitProj i c` is Hermitian. -/
theorem qubitProj_isHermitian (i : V) (c : Bool) : (qubitProj i c).IsHermitian := by
  classical
  refine isHermitian_diagonal_of_self_adjoint _ ?_
  ext z
  simp only [Pi.star_apply]
  split_ifs <;> simp

/-- `qubitProj i c` is idempotent: `(Π_i^c)² = Π_i^c`. -/
theorem qubitProj_mul_self (i : V) (c : Bool) : qubitProj i c * qubitProj i c = qubitProj i c := by
  rw [qubitProj, diagonal_mul_diagonal]
  congr 1
  ext z
  split_ifs <;> simp

omit [DecidableEq V] in
/-- `qubitProj i c` is positive semidefinite. -/
theorem qubitProj_posSemidef (i : V) (c : Bool) : (qubitProj i c).PosSemidef := by
  classical
  have hsq : (qubitProj i c)ᴴ * qubitProj i c = qubitProj i c := by
    rw [(qubitProj_isHermitian i c).eq, qubitProj_mul_self]
  rw [← hsq]
  exact Matrix.posSemidef_conjTranspose_mul_self (qubitProj i c)

/-- Pauli-`Z` representation of the projector: `Π_i^c = (1/2) (I + s_c Z_i)` where
`s_false = +1` (`|0⟩`) and `s_true = -1` (`|1⟩`). -/
theorem qubitProj_eq_half_add_pauliZ (i : V) (c : Bool) :
    qubitProj i c =
      ((1 / 2 : ℝ) : ℂ) • (1 + (Cslib.BitString.signVal c : ℂ) • pauliZAt i) := by
  ext y z
  rw [qubitProj, diagonal_apply]
  change (if y = z then if y i = c then (1 : ℂ) else 0 else 0) =
    ((1 / 2 : ℝ) : ℂ) * ((1 : Matrix (V → Bool) (V → Bool) ℂ) y z +
      (Cslib.BitString.signVal c : ℂ) * pauliZAt i y z)
  rw [pauliZAt_apply]
  by_cases hyz : y = z
  · subst hyz
    simp only [↓reduceIte, Matrix.one_apply_eq]
    cases y i <;> cases c <;>
      simp [Cslib.BitString.signVal_false, Cslib.BitString.signVal_true] <;> norm_num
  · simp [hyz, Matrix.one_apply_ne hyz]

/-- `qubitProj i c` commutes with every `pauliZAt j`. -/
theorem qubitProj_mul_pauliZAt_comm (i j : V) (c : Bool) :
    qubitProj i c * pauliZAt j = pauliZAt j * qubitProj i c := by
  ext y z
  rw [Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single z (fun w _ hw ↦ by simp [pauliZAt_apply, hw]) (by simp),
    Finset.sum_eq_single y (fun w _ hw ↦ by simp [pauliZAt_apply, hw.symm]) (by simp),
    qubitProj, diagonal_apply, pauliZAt_apply, pauliZAt_apply]
  by_cases hyz : y = z
  · subst hyz; simp [mul_comm]
  · simp [hyz]

/-- `qubitProj i c * pauliZAt i = s_c • qubitProj i c`. -/
theorem qubitProj_mul_pauliZAt_self (i : V) (c : Bool) :
    qubitProj i c * pauliZAt i = (Cslib.BitString.signVal c : ℂ) • qubitProj i c := by
  ext y z
  rw [qubitProj, Matrix.smul_apply, diagonal_apply, Matrix.mul_apply,
    Finset.sum_eq_single z (fun w _ hw ↦ by simp [pauliZAt_apply, hw]) (by simp),
    diagonal_apply, pauliZAt_apply]
  by_cases hyz : y = z
  · subst hyz
    simp only [↓reduceIte, smul_eq_mul]
    by_cases hyc : y i = c
    · simp [hyc]
    · simp [hyc]
  · simp [hyz]

/-- Outcome probability expressed via `⟨Z_i⟩_ρ`: `P_c^{(i)} = (1 + s_c ⟨Z_i⟩_ρ) / 2`. -/
theorem outcomeProb_eq (ρ : Matrix (V → Bool) (V → Bool) ℂ) (hTr : ρ.trace = 1)
    (i : V) (c : Bool) :
    outcomeProb ρ i c =
      (1 + Cslib.BitString.signVal c * quantumMomentMatrix ρ none (some i)) / 2 := by
  rw [outcomeProb, qubitProj_eq_half_add_pauliZ, Matrix.mul_smul, trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, trace_add,
    trace_smul, smul_eq_mul, hTr, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul,
    quantumMomentMatrix_none_some]
  ring

/-- **Probability Imbalance Identity (Section 3.3.4, Eq. `main.tex:458`)**:
`|P_0^{(i)} - P_1^{(i)}| = |⟨Z_i⟩_ρ|`. -/
theorem abs_outcomeProb_sub_eq {ρ : Matrix (V → Bool) (V → Bool) ℂ} (hTr : ρ.trace = 1) (i : V) :
    |outcomeProb ρ i false - outcomeProb ρ i true| = |quantumMomentMatrix ρ none (some i)| := by
  rw [outcomeProb_eq ρ hTr i false, outcomeProb_eq ρ hTr i true,
    Cslib.BitString.signVal_false, Cslib.BitString.signVal_true]
  ring_nf

/-- Locking a valid density matrix onto an outcome with positive probability produces a valid
density matrix (`M_i^c(ρ)` is PSD with unit trace). -/
theorem isDensityMatrix_lockQubit {ρ : Matrix (V → Bool) (V → Bool) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (i : V) (c : Bool)
    (hpos : 0 < outcomeProb ρ i c) :
    Cslib.Quantum.IsDensityMatrix (lockQubit ρ i c) := by
  refine ⟨?_, ?_⟩
  · rw [lockQubit]
    have hconj : (qubitProj i c * ρ * qubitProj i c).PosSemidef := by
      have h := hρ.posSemidef.mul_mul_conjTranspose_same (qubitProj i c)
      simpa [(qubitProj_isHermitian i c).eq] using h
    have hinv : (0 : ℂ) ≤ ((outcomeProb ρ i c : ℂ)⁻¹) := by
      rw [← Complex.ofReal_inv]
      exact Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr (le_of_lt hpos), rfl⟩
    exact hconj.smul hinv
  · rw [lockQubit, trace_smul, smul_eq_mul,
      Matrix.mul_assoc (qubitProj i c) ρ (qubitProj i c),
      trace_mul_comm (qubitProj i c) (ρ * qubitProj i c),
      Matrix.mul_assoc ρ (qubitProj i c) (qubitProj i c), qubitProj_mul_self]
    have htr : (ρ * qubitProj i c).trace = (outcomeProb ρ i c : ℂ) := by
      apply Complex.ext
      · rfl
      · simp [trace_mul_im_eq_zero_of_isHermitian hρ.posSemidef.isHermitian
          (qubitProj_isHermitian i c)]
    rw [htr]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hpos))

/-- Feasibility retention under locking: `Φ(M_i^c(ρ)) ∈ SoSCone V` (Section 3.3.5). -/
theorem quantumMomentMatrix_lockQubit_mem_SoSCone {ρ : Matrix (V → Bool) (V → Bool) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (i : V) (c : Bool)
    (hpos : 0 < outcomeProb ρ i c) :
    quantumMomentMatrix (lockQubit ρ i c) ∈ SoSCone V :=
  quantumMomentMatrix_mem_SoSCone (isDensityMatrix_lockQubit hρ i c hpos)

/-- Exact first-row entry of the locked moment matrix (Section 3.3.5):
`Y^{locked}_{0,j} = (Y_{0,j} + s_i Y_{i,j}) / (1 + s_i Y_{0,i})`. -/
theorem quantumMomentMatrix_lockQubit_zero_entry {ρ : Matrix (V → Bool) (V → Bool) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (i j : V) (c : Bool) :
    quantumMomentMatrix (lockQubit ρ i c) none (some j) =
      (quantumMomentMatrix ρ none (some j) +
        Cslib.BitString.signVal c * quantumMomentMatrix ρ (some i) (some j)) /
      (1 + Cslib.BitString.signVal c * quantumMomentMatrix ρ none (some i)) := by
  rw [quantumMomentMatrix_none_some, lockQubit, smul_mul_assoc, trace_smul, smul_eq_mul,
    ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  have htr :
      (qubitProj i c * ρ * qubitProj i c * pauliZAt j).trace =
        (ρ * (qubitProj i c * pauliZAt j)).trace := by
    calc
      (qubitProj i c * ρ * qubitProj i c * pauliZAt j).trace
          = (qubitProj i c * (ρ * (qubitProj i c * pauliZAt j))).trace := by
            simp only [Matrix.mul_assoc]
      _ = (ρ * (qubitProj i c * pauliZAt j) * qubitProj i c).trace :=
            trace_mul_comm _ _
      _ = (ρ * (qubitProj i c * (pauliZAt j * qubitProj i c))).trace := by
            simp only [Matrix.mul_assoc]
      _ = (ρ * (qubitProj i c * pauliZAt j)).trace := by
            rw [← qubitProj_mul_pauliZAt_comm,
              ← Matrix.mul_assoc (qubitProj i c) (qubitProj i c) (pauliZAt j),
              qubitProj_mul_self]
  rw [htr, qubitProj_eq_half_add_pauliZ, smul_mul_assoc, Matrix.mul_smul, trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul, add_mul, Matrix.one_mul, smul_mul_assoc, Matrix.mul_add,
    Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul,
    ← quantumMomentMatrix_none_some, ← quantumMomentMatrix_some_some,
    outcomeProb_eq ρ hρ.trace_eq_one i c]
  rw [inv_div]
  ring

/-- Exact `i`-th row entry of the locked moment matrix (Section 3.3.5):
`Y^{locked}_{i,j} = s_i · Y^{locked}_{0,j} = (s_i Y_{0,j} + Y_{i,j}) / (1 + s_i Y_{0,i})`. -/
theorem quantumMomentMatrix_lockQubit_row_entry (ρ : Matrix (V → Bool) (V → Bool) ℂ)
    (i j : V) (c : Bool) :
    quantumMomentMatrix (lockQubit ρ i c) (some i) (some j) =
      Cslib.BitString.signVal c * quantumMomentMatrix (lockQubit ρ i c) none (some j) := by
  rw [quantumMomentMatrix_some_some, quantumMomentMatrix_none_some, lockQubit, smul_mul_assoc,
    smul_mul_assoc, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have htr :
      (qubitProj i c * ρ * qubitProj i c * (pauliZAt i * pauliZAt j)).trace =
        (Cslib.BitString.signVal c : ℂ) *
          (qubitProj i c * ρ * qubitProj i c * pauliZAt j).trace := by
    calc
      (qubitProj i c * ρ * qubitProj i c * (pauliZAt i * pauliZAt j)).trace
          = (qubitProj i c * ρ * ((qubitProj i c * pauliZAt i) * pauliZAt j)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (qubitProj i c * ρ *
            (((Cslib.BitString.signVal c : ℂ) • qubitProj i c) * pauliZAt j)).trace := by
            rw [qubitProj_mul_pauliZAt_self]
      _ = (Cslib.BitString.signVal c : ℂ) *
            (qubitProj i c * ρ * qubitProj i c * pauliZAt j).trace := by
            simp only [smul_mul_assoc, Matrix.mul_smul, trace_smul, smul_eq_mul, Matrix.mul_assoc]
  rw [htr, Complex.re_ofReal_mul]
  ring

/-- **Counterexample to the sign-omitted displayed equation at `main.tex:473`**: On the single-qubit
state `|+⟩⟨+|`, locking qubit `0` to outcome `true` (`|1⟩`, `s_0 = -1`) satisfies
`0 < P_1^{(0)} = 1/2` and `Y^{locked}_{1,1} = 1`, whereas the literal right-hand side
`(Y_{0,1} + s_0 Y_{1,1}) / (1 + s_0 Y_{0,1})` evaluates to `-1 ≠ 1`. -/
theorem locked_momentMatrix_literal_eq_counterexample :
    let ρ := Cslib.Quantum.pureState (plusState (Fin 1))
    let Y := quantumMomentMatrix ρ
    let Y_locked := quantumMomentMatrix (lockQubit ρ 0 true)
    Cslib.Quantum.IsDensityMatrix ρ ∧
      0 < outcomeProb ρ 0 true ∧
      Y_locked (some 0) (some 0) = 1 ∧
      (Y none (some 0) + Cslib.BitString.signVal true * Y (some 0) (some 0)) /
        (1 + Cslib.BitString.signVal true * Y none (some 0)) = -1 ∧
      Y_locked (some 0) (some 0) ≠
        (Y none (some 0) + Cslib.BitString.signVal true * Y (some 0) (some 0)) /
          (1 + Cslib.BitString.signVal true * Y none (some 0)) := by
  intro ρ Y Y_locked
  have hρ : Cslib.Quantum.IsDensityMatrix ρ :=
    Cslib.Quantum.isDensityMatrix_pureState (norm_plusState (Fin 1))
  have hY00 : quantumMomentMatrix ρ none (some 0) = 0 := by
    rw [quantumMomentMatrix_none_some, trace_mul_pauliZAt_eq]
    have hsum : ∀ f : (Fin 1 → Bool) → ℂ, (∑ z : Fin 1 → Bool, f z) = f ![false] + f ![true] := by
      intro f
      let e : Bool ≃ (Fin 1 → Bool) :=
        { toFun := fun b ↦ ![b]
          invFun := fun z ↦ z 0
          left_inv := fun _ ↦ rfl
          right_inv := fun z ↦ by ext i; fin_cases i; rfl }
      rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_bool, add_comm]
      rfl
    rw [hsum]
    simp [ρ, Cslib.Quantum.pureState_apply, plusState, Cslib.BitString.signVal_false,
      Cslib.BitString.signVal_true]
  have hY11 : quantumMomentMatrix ρ (some 0) (some 0) = 1 :=
    quantumMomentMatrix_diag hρ.trace_eq_one (some 0)
  have hpos : 0 < outcomeProb ρ 0 true := by
    rw [outcomeProb_eq ρ hρ.trace_eq_one 0 true, hY00]
    norm_num
  have hLockedDiag : Y_locked (some 0) (some 0) = 1 :=
    quantumMomentMatrix_diag (isDensityMatrix_lockQubit hρ 0 true hpos).trace_eq_one (some 0)
  have hRHS :
      (Y none (some 0) + Cslib.BitString.signVal true * Y (some 0) (some 0)) /
        (1 + Cslib.BitString.signVal true * Y none (some 0)) = -1 := by
    change (quantumMomentMatrix ρ none (some 0) +
        Cslib.BitString.signVal true * quantumMomentMatrix ρ (some 0) (some 0)) /
      (1 + Cslib.BitString.signVal true * quantumMomentMatrix ρ none (some 0)) = -1
    rw [hY00, hY11, Cslib.BitString.signVal_true]
    norm_num
  exact ⟨hρ, hpos, hLockedDiag, hRHS, by rw [hLockedDiag, hRHS]; norm_num⟩

/-- Pure product state `|ψ⟩ = ⨂_k (c_k |0⟩_k + s_k |1⟩_k)` with real single-qubit amplitudes
(Lemma 3.1, `lem:leakage`). -/
noncomputable def realProductState (c s : V → ℝ) : EuclideanSpace ℂ (V → Bool) :=
  WithLp.toLp 2 fun z ↦ ∏ k : V, if z k then (s k : ℂ) else (c k : ℂ)

/-- Majority computational-basis outcome of qubit `i` in `realProductState c s`: returns `true`
(`|1⟩`) iff `s_i² > c_i²`, otherwise `false` (`|0⟩`). -/
noncomputable def majorityOutcome (c s : V → ℝ) (i : V) : Bool :=
  @decide (c i ^ 2 < s i ^ 2) (Classical.propDecidable _)

/-- Predicate expressing that an operator `H` acts as the identity on qubit `i` (i.e., contains no
non-trivial operator on qubit `i`, as `H_{\ i}` in Lemma 3.1). -/
def ActsTriviallyOn (i : V) (H : Matrix (V → Bool) (V → Bool) ℂ) : Prop :=
  ∀ y z : V → Bool, H y z = if y i = z i then
    H (Function.update y i false) (Function.update z i false) else 0

omit [Fintype V] in
/-- Defining characterization of `ActsTriviallyOn i H`. -/
theorem actsTriviallyOn_iff (i : V) (H : Matrix (V → Bool) (V → Bool) ℂ) :
    ActsTriviallyOn i H ↔
      ∀ y z : V → Bool, H y z = if y i = z i then
        H (Function.update y i false) (Function.update z i false) else 0 :=
  Iff.rfl

/-- A normalized real product state has unit `L²` norm. -/
theorem norm_realProductState {c s : V → ℝ} (hnorm : ∀ k, c k ^ 2 + s k ^ 2 = 1) :
    ‖realProductState c s‖ = 1 := by
  have hsq : ‖realProductState c s‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm :
        (∑ z : V → Bool, ‖(realProductState c s).ofLp z‖ ^ 2) =
          ∏ k : V, ∑ b : Bool, (if b then s k ^ 2 else c k ^ 2) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      change ‖∏ k : V, (if z k then (s k : ℂ) else (c k : ℂ))‖ ^ 2 = _
      rw [norm_prod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      cases z k <;> simp [Complex.norm_real]
    rw [hterm]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    rw [Fintype.sum_bool]
    simpa [add_comm] using hnorm k
  nlinarith [norm_nonneg (realProductState c s)]

/-- Single-qubit Pauli-`Z` expectation in a normalized real product state is `c_k² - s_k²`. -/
theorem quantumMomentMatrix_realProductState_none_some {c s : V → ℝ}
    (hnorm : ∀ k, c k ^ 2 + s k ^ 2 = 1) (k : V) :
    quantumMomentMatrix (Cslib.Quantum.pureState (realProductState c s)) none (some k) =
      c k ^ 2 - s k ^ 2 := by
  rw [quantumMomentMatrix_none_some, trace_mul_pauliZAt_eq]
  have hprod :
      (∑ z : V → Bool,
          Cslib.Quantum.pureState (realProductState c s) z z *
            (Cslib.BitString.signVal (z k) : ℂ)) =
        ∏ m : V, ∑ b : Bool,
          ((if b then (s m : ℂ) ^ 2 else (c m : ℂ) ^ 2) *
            (if m = k then (Cslib.BitString.signVal b : ℂ) else 1)) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [Cslib.Quantum.pureState_apply, realProductState, star_prod]
    rw [Finset.prod_mul_distrib]
    congr 1
    · rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      cases z m <;> simp [sq]
    · rw [Finset.prod_eq_single k (fun m _ hm ↦ by simp [hm]) (by simp)]
      simp
  rw [hprod, Finset.prod_eq_single k]
  · rw [Fintype.sum_bool]
    have hval :
        ((s k : ℂ) ^ 2 * (Cslib.BitString.signVal true : ℂ) +
          (c k : ℂ) ^ 2 * (Cslib.BitString.signVal false : ℂ)) =
          ((c k ^ 2 - s k ^ 2 : ℝ) : ℂ) := by
      simp [Cslib.BitString.signVal_false, Cslib.BitString.signVal_true]
      ring
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [hval, Complex.ofReal_re]
  · intro m _ hm
    rw [Fintype.sum_bool]
    simp only [hm, ↓reduceIte, mul_one]
    have hm1 : (s m : ℂ) ^ 2 + (c m : ℂ) ^ 2 = 1 := by
      exact_mod_cast (add_comm (c m ^ 2) (s m ^ 2) ▸ hnorm m)
    exact hm1
  · simp

/-- Two-qubit Pauli-`Z` expectation on distinct qubits `i ≠ j` factorizes on a product state. -/
theorem quantumMomentMatrix_realProductState_some_some_ne {c s : V → ℝ}
    (hnorm : ∀ k, c k ^ 2 + s k ^ 2 = 1) {i j : V} (hij : i ≠ j) :
    quantumMomentMatrix (Cslib.Quantum.pureState (realProductState c s)) (some i) (some j) =
      (c i ^ 2 - s i ^ 2) * (c j ^ 2 - s j ^ 2) := by
  rw [quantumMomentMatrix_some_some, trace_mul_pauliZAt_mul_eq]
  have hprod :
      (∑ z : V → Bool,
          Cslib.Quantum.pureState (realProductState c s) z z *
            ((Cslib.BitString.signVal (z i) * Cslib.BitString.signVal (z j) : ℝ) : ℂ)) =
        ∏ m : V, ∑ b : Bool,
          ((if b then (s m : ℂ) ^ 2 else (c m : ℂ) ^ 2) *
            (if m = i then (Cslib.BitString.signVal b : ℂ) else 1) *
            (if m = j then (Cslib.BitString.signVal b : ℂ) else 1)) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [Cslib.Quantum.pureState_apply, realProductState, star_prod, Complex.ofReal_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    have hp1 :
        (∏ m : V, (if z m then (s m : ℂ) else (c m : ℂ)) *
            star (if z m then (s m : ℂ) else (c m : ℂ))) =
          ∏ m : V, (if z m then (s m : ℂ) ^ 2 else (c m : ℂ) ^ 2) := by
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      cases z m <;> simp [sq]
    have hpi :
        (∏ m : V, if m = i then (Cslib.BitString.signVal (z m) : ℂ) else 1) =
          (Cslib.BitString.signVal (z i) : ℂ) := by
      rw [Finset.prod_eq_single i (fun m _ hm ↦ by simp [hm]) (by simp)]
      simp
    have hpj :
        (∏ m : V, if m = j then (Cslib.BitString.signVal (z m) : ℂ) else 1) =
          (Cslib.BitString.signVal (z j) : ℂ) := by
      rw [Finset.prod_eq_single j (fun m _ hm ↦ by simp [hm]) (by simp)]
      simp
    rw [hp1, hpi, hpj, mul_assoc]
  rw [hprod]
  have hpair :
      (∏ m : V, ∑ b : Bool,
          ((if b then (s m : ℂ) ^ 2 else (c m : ℂ) ^ 2) *
            (if m = i then (Cslib.BitString.signVal b : ℂ) else 1) *
            (if m = j then (Cslib.BitString.signVal b : ℂ) else 1))) =
        ((c i : ℂ) ^ 2 - (s i : ℂ) ^ 2) * ((c j : ℂ) ^ 2 - (s j : ℂ) ^ 2) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest :
        (∏ m ∈ (Finset.univ.erase i).erase j, ∑ b : Bool,
            ((if b then (s m : ℂ) ^ 2 else (c m : ℂ) ^ 2) *
              (if m = i then (Cslib.BitString.signVal b : ℂ) else 1) *
              (if m = j then (Cslib.BitString.signVal b : ℂ) else 1))) = 1 := by
      refine Finset.prod_eq_one fun m hm ↦ ?_
      have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
      have hmi : m ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
      rw [Fintype.sum_bool]
      simp only [hmi, hmj, ↓reduceIte, mul_one, Bool.false_eq_true]
      exact_mod_cast (add_comm (c m ^ 2) (s m ^ 2) ▸ hnorm m)
    rw [hrest, mul_one]
    congr 1
    · rw [Fintype.sum_bool]
      simp [hij, Cslib.BitString.signVal_false, Cslib.BitString.signVal_true]
      ring
    · rw [Fintype.sum_bool]
      simp [hij.symm, Cslib.BitString.signVal_false, Cslib.BitString.signVal_true]
      ring
  rw [hpair]
  have hcast :
      ((c i : ℂ) ^ 2 - (s i : ℂ) ^ 2) * ((c j : ℂ) ^ 2 - (s j : ℂ) ^ 2) =
        (((c i ^ 2 - s i ^ 2) * (c j ^ 2 - s j ^ 2) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, Complex.ofReal_re]

/-- The expectation of any operator acting trivially on qubit `i` is unchanged when qubit `i`
of a product state is locked to an outcome `b` with positive probability. -/
theorem trace_lockQubit_eq_of_actsTriviallyOn {c s : V → ℝ}
    (hnorm : ∀ k, c k ^ 2 + s k ^ 2 = 1) (i : V) (b : Bool)
    (hpos : 0 < outcomeProb (Cslib.Quantum.pureState (realProductState c s)) i b)
    {H : Matrix (V → Bool) (V → Bool) ℂ} (hH : ActsTriviallyOn i H) :
    (lockQubit (Cslib.Quantum.pureState (realProductState c s)) i b * H).trace =
      (Cslib.Quantum.pureState (realProductState c s) * H).trace := by
  let ρ := Cslib.Quantum.pureState (realProductState c s)
  have hρ : Cslib.Quantum.IsDensityMatrix ρ :=
    Cslib.Quantum.isDensityMatrix_pureState (norm_realProductState hnorm)
  have hprob : outcomeProb ρ i b = if b then s i ^ 2 else c i ^ 2 := by
    rw [outcomeProb_eq ρ hρ.trace_eq_one i b,
      quantumMomentMatrix_realProductState_none_some hnorm i]
    have hi := hnorm i
    cases b <;> simp [Cslib.BitString.signVal_false, Cslib.BitString.signVal_true] <;> linarith
  let rest : (V → Bool) → ℂ := fun z ↦
    ∏ k ∈ Finset.univ.erase i, if z k then (s k : ℂ) else (c k : ℂ)
  have hrest_upd : ∀ (z : V → Bool) (a : Bool), rest (Function.update z i a) = rest z := by
    intro z a
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  have hρ_eq : ∀ y z : V → Bool, y i = z i →
      ρ y z = (if y i then (s i : ℂ) ^ 2 else (c i : ℂ) ^ 2) * (rest y * star (rest z)) := by
    intro y z hyz
    simp only [ρ, Cslib.Quantum.pureState_apply, realProductState]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), star_mul]
    dsimp only [rest]
    rw [hyz]
    cases z i <;> simp [sq] <;> ring
  let splitEquiv : (Bool × ({k : V // k ≠ i} → Bool)) ≃ (V → Bool) :=
    { toFun := fun ⟨a, f⟩ k ↦ if hk : k = i then a else f ⟨k, hk⟩
      invFun := fun z ↦ (z i, fun ⟨k, _⟩ ↦ z k)
      left_inv := fun ⟨a, f⟩ ↦ by
        ext
        · simp
        · rename_i k
          simp [k.2]
      right_inv := fun z ↦ by
        ext k
        by_cases hk : k = i <;> simp [hk] }
  let embed : ({k : V // k ≠ i} → Bool) → (V → Bool) := fun f ↦ splitEquiv (false, f)
  have hupd_split : ∀ (a : Bool) (f : {k : V // k ≠ i} → Bool),
      Function.update (splitEquiv (a, f)) i false = embed f := by
    intro a f
    ext k
    by_cases hk : k = i
    · subst hk; simp [embed, splitEquiv]
    · simp [embed, splitEquiv, hk]
  have hrest_split : ∀ (a : Bool) (f : {k : V // k ≠ i} → Bool),
      rest (splitEquiv (a, f)) = rest (embed f) := by
    intro a f
    rw [← hrest_upd (splitEquiv (a, f)) false, hupd_split]
  let S : ℂ := ∑ f : {k : V // k ≠ i} → Bool, ∑ g : {k : V // k ≠ i} → Bool,
    rest (embed f) * star (rest (embed g)) * H (embed g) (embed f)
  have hraw : (ρ * H).trace = S := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    rw [← Fintype.sum_equiv splitEquiv _ _ (fun _ ↦ rfl)]
    simp_rw [← Fintype.sum_equiv splitEquiv _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hsplit : ∀ (a : Bool) (f : {k : V // k ≠ i} → Bool),
        (∑ a' : Bool, ∑ g : {k : V // k ≠ i} → Bool,
            ρ (splitEquiv (a, f)) (splitEquiv (a', g)) *
              H (splitEquiv (a', g)) (splitEquiv (a, f))) =
          (if a then (s i : ℂ) ^ 2 else (c i : ℂ) ^ 2) *
            ∑ g : {k : V // k ≠ i} → Bool,
              rest (embed f) * star (rest (embed g)) * H (embed g) (embed f) := by
      intro a f
      rw [Finset.sum_eq_single a]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        have h1 : splitEquiv (a, f) i = a := by simp [splitEquiv]
        have h2 : splitEquiv (a, g) i = a := by simp [splitEquiv]
        rw [hρ_eq _ _ (by rw [h1, h2]), h1, hH _ _, h1, h2]
        simp only [↓reduceIte, hupd_split, hrest_split]
        ring
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun g _ ↦ ?_
        have h1 : splitEquiv (a, f) i = a := by simp [splitEquiv]
        have h2 : splitEquiv (a', g) i = a' := by simp [splitEquiv]
        rw [hH _ _, h1, h2]
        simp [ha']
      · simp
    simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul, Fintype.sum_bool]
    have hcs : ((s i : ℂ) ^ 2 + (c i : ℂ) ^ 2) = 1 := by
      exact_mod_cast (add_comm (c i ^ 2) (s i ^ 2) ▸ hnorm i)
    simp [hcs, S]
  have hlock : (lockQubit ρ i b * H).trace = S := by
    rw [lockQubit, smul_mul_assoc, trace_smul, smul_eq_mul, Matrix.trace]
    have hproj_entry : ∀ y z : V → Bool,
        (qubitProj i b * ρ * qubitProj i b) y z =
          if y i = b ∧ z i = b then ρ y z else 0 := by
      intro y z
      have hq : ∀ u v : V → Bool,
          qubitProj i b u v = if u = v then (if u i = b then 1 else 0) else 0 :=
        fun u v ↦ by rw [qubitProj, diagonal_apply]
      rw [Matrix.mul_apply, Finset.sum_eq_single z (fun w _ hw ↦ by
        rw [hq, ite_eq_right (fun h ↦ (hw h).elim), mul_zero]) (by simp)]
      rw [Matrix.mul_apply, Finset.sum_eq_single y (fun w _ hw ↦ by
        rw [hq, ite_eq_right (fun h ↦ (hw h.symm).elim), zero_mul]) (by simp)]
      rw [hq, hq]
      simp only [↓reduceIte]
      by_cases hy : y i = b <;> by_cases hz : z i = b <;> simp [hy, hz]
    have hdiag_expand :
        (∑ y : V → Bool, ((qubitProj i b * ρ * qubitProj i b) * H).diag y) =
          ∑ y : V → Bool, ∑ z : V → Bool,
            (if y i = b ∧ z i = b then ρ y z else 0) * H z y := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [hproj_entry]
    rw [hdiag_expand]
    rw [← Fintype.sum_equiv splitEquiv _ _ (fun _ ↦ rfl)]
    simp_rw [← Fintype.sum_equiv splitEquiv _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b]
    · have hinner : ∀ f : {k : V // k ≠ i} → Bool,
          (∑ a' : Bool, ∑ g : {k : V // k ≠ i} → Bool,
              (if splitEquiv (b, f) i = b ∧ splitEquiv (a', g) i = b then
                ρ (splitEquiv (b, f)) (splitEquiv (a', g)) else 0) *
                H (splitEquiv (a', g)) (splitEquiv (b, f))) =
            (if b then (s i : ℂ) ^ 2 else (c i : ℂ) ^ 2) *
              ∑ g : {k : V // k ≠ i} → Bool,
                rest (embed f) * star (rest (embed g)) * H (embed g) (embed f) := by
        intro f
        rw [Finset.sum_eq_single b]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          have h1 : splitEquiv (b, f) i = b := by simp [splitEquiv]
          have h2 : splitEquiv (b, g) i = b := by simp [splitEquiv]
          rw [h1, h2]
          simp only [and_self, ↓reduceIte]
          rw [hρ_eq _ _ (by rw [h1, h2]), h1, hH _ _, h1, h2]
          simp only [↓reduceIte, hupd_split, hrest_split]
          ring
        · intro a' _ ha'
          refine Finset.sum_eq_zero fun g _ ↦ ?_
          have h2 : splitEquiv (a', g) i = a' := by simp [splitEquiv]
          rw [h2]
          simp [ha']
        · simp
      simp_rw [hinner, ← Finset.mul_sum]
      rw [← mul_assoc]
      have hprob_c : (outcomeProb ρ i b : ℂ) = if b then (s i : ℂ) ^ 2 else (c i : ℂ) ^ 2 := by
        rw [hprob]
        cases b <;> simp
      rw [← hprob_c, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)), one_mul]
    · intro a _ ha
      refine Finset.sum_eq_zero fun f _ ↦ Finset.sum_eq_zero fun a' _ ↦
        Finset.sum_eq_zero fun g _ ↦ ?_
      have h1 : splitEquiv (a, f) i = a := by simp [splitEquiv]
      rw [h1]
      simp [ha]
    · simp
  rw [hlock, hraw]

/-- **Lemma 3.1 (Energy Leakage Under Locking, `lem:leakage`, `main.tex:477-488`)**: For a
normalized pure product state `|ψ⟩ = ⨂_k (c_k|0⟩_k + s_k|1⟩_k)` with real amplitudes and
Hamiltonian `H = H_{\ i} + Z_i K_i` where `K_i = ∑_{j ≠ i} q_j Z_j` and `H_{\ i}` acts trivially
on qubit `i`, locking qubit `i` to its majority outcome changes the expected energy by at most
`(1 - |⟨Z_i⟩|) ∑_{j ≠ i} |q_j|`, and by at most `(1 - p_diff) ∑_{j ≠ i} |q_j|` whenever
`|⟨Z_i⟩| ≥ p_diff`. -/
theorem energy_leakage_under_locking {c s : V → ℝ} (hnorm : ∀ k, c k ^ 2 + s k ^ 2 = 1)
    (i : V) (q : V → ℝ) {H_rest : Matrix (V → Bool) (V → Bool) ℂ}
    (hRest : ActsTriviallyOn i H_rest) :
    let ρ := Cslib.Quantum.pureState (realProductState c s)
    let ρ_lock := lockQubit ρ i (majorityOutcome c s i)
    let K_i : Matrix (V → Bool) (V → Bool) ℂ :=
      ∑ j ∈ Finset.univ.erase i, (q j : ℂ) • pauliZAt j
    let H := H_rest + pauliZAt i * K_i
    |(ρ_lock * H).trace.re - (ρ * H).trace.re| ≤
      (1 - |(ρ * pauliZAt i).trace.re|) * ∑ j ∈ Finset.univ.erase i, |q j| ∧
    ∀ p_diff : ℝ, p_diff ≤ |(ρ * pauliZAt i).trace.re| →
      |(ρ_lock * H).trace.re - (ρ * H).trace.re| ≤
        (1 - p_diff) * ∑ j ∈ Finset.univ.erase i, |q j| := by
  intro ρ ρ_lock K_i H
  have hρ : Cslib.Quantum.IsDensityMatrix ρ :=
    Cslib.Quantum.isDensityMatrix_pureState (norm_realProductState hnorm)
  have hZ_i : (ρ * pauliZAt i).trace.re = c i ^ 2 - s i ^ 2 := by
    simpa [quantumMomentMatrix_none_some] using
      quantumMomentMatrix_realProductState_none_some hnorm i
  have hmaj_pos : 0 < outcomeProb ρ i (majorityOutcome c s i) := by
    rw [outcomeProb_eq ρ hρ.trace_eq_one i (majorityOutcome c s i), quantumMomentMatrix_none_some,
      hZ_i]
    have hi := hnorm i
    by_cases hlt : c i ^ 2 < s i ^ 2
    · have hm : majorityOutcome c s i = true := by simp [majorityOutcome, hlt]
      rw [hm, Cslib.BitString.signVal_true]
      linarith
    · have hm : majorityOutcome c s i = false := by simp [majorityOutcome, hlt]
      rw [hm, Cslib.BitString.signVal_false]
      linarith
  have hrest_eq : (ρ_lock * H_rest).trace.re = (ρ * H_rest).trace.re :=
    congrArg Complex.re (trace_lockQubit_eq_of_actsTriviallyOn hnorm i _ hmaj_pos hRest)
  have hdiff :
      (ρ_lock * H).trace.re - (ρ * H).trace.re =
        (Cslib.BitString.signVal (majorityOutcome c s i) - (c i ^ 2 - s i ^ 2)) *
          ∑ j ∈ Finset.univ.erase i, q j * (c j ^ 2 - s j ^ 2) := by
    have hlockH :
        (ρ_lock * H).trace.re =
          (ρ_lock * H_rest).trace.re +
            Cslib.BitString.signVal (majorityOutcome c s i) *
              ∑ j ∈ Finset.univ.erase i, q j * (c j ^ 2 - s j ^ 2) := by
      have hK : (ρ_lock * (pauliZAt i * K_i)).trace.re =
          Cslib.BitString.signVal (majorityOutcome c s i) *
            ∑ j ∈ Finset.univ.erase i, q j * (c j ^ 2 - s j ^ 2) := by
        simp only [K_i, trace_sum, Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        rw [Matrix.mul_smul, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
        have hrow := quantumMomentMatrix_lockQubit_row_entry ρ i j (majorityOutcome c s i)
        have hzero := quantumMomentMatrix_lockQubit_zero_entry hρ i j (majorityOutcome c s i)
        have hZj := quantumMomentMatrix_realProductState_none_some hnorm j
        have hZi := quantumMomentMatrix_realProductState_none_some hnorm i
        have hZij := quantumMomentMatrix_realProductState_some_some_ne hnorm hji
        have hden :
            1 + Cslib.BitString.signVal (majorityOutcome c s i) * (c i ^ 2 - s i ^ 2) ≠ 0 := by
          have := outcomeProb_eq ρ hρ.trace_eq_one i (majorityOutcome c s i)
          rw [quantumMomentMatrix_none_some, hZ_i] at this
          linarith
        have hval :
            (ρ_lock * (pauliZAt i * pauliZAt j)).trace.re =
              Cslib.BitString.signVal (majorityOutcome c s i) * (c j ^ 2 - s j ^ 2) := by
          rw [← quantumMomentMatrix_some_some, hrow, hzero, hZi, hZj, hZij]
          field_simp [hden]
        rw [hval]
        ring
      rw [show H = H_rest + pauliZAt i * K_i from rfl, Matrix.mul_add, trace_add,
        Complex.add_re, hK]
    have hrawH :
        (ρ * H).trace.re =
          (ρ * H_rest).trace.re +
            (c i ^ 2 - s i ^ 2) * ∑ j ∈ Finset.univ.erase i, q j * (c j ^ 2 - s j ^ 2) := by
      have hK : (ρ * (pauliZAt i * K_i)).trace.re =
          (c i ^ 2 - s i ^ 2) * ∑ j ∈ Finset.univ.erase i, q j * (c j ^ 2 - s j ^ 2) := by
        simp only [K_i, trace_sum, Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        rw [Matrix.mul_smul, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
          ← quantumMomentMatrix_some_some,
          quantumMomentMatrix_realProductState_some_some_ne hnorm hji]
        ring
      rw [show H = H_rest + pauliZAt i * K_i from rfl, Matrix.mul_add, trace_add,
        Complex.add_re, hK]
    rw [hlockH, hrawH, hrest_eq]
    ring
  have habs_sign :
      |Cslib.BitString.signVal (majorityOutcome c s i) - (c i ^ 2 - s i ^ 2)| =
        1 - |(ρ * pauliZAt i).trace.re| := by
    rw [hZ_i]
    have hi := hnorm i
    have hci : 0 ≤ c i ^ 2 := sq_nonneg _
    have hsi : 0 ≤ s i ^ 2 := sq_nonneg _
    by_cases hlt : c i ^ 2 < s i ^ 2
    · have hm : majorityOutcome c s i = true := by simp [majorityOutcome, hlt]
      rw [hm, Cslib.BitString.signVal_true, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      ring
    · have hm : majorityOutcome c s i = false := by simp [majorityOutcome, hlt]
      rw [hm, Cslib.BitString.signVal_false, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
  have hsum_le :
      |∑ j ∈ Finset.univ.erase i, q j * (c j ^ 2 - s j ^ 2)| ≤
        ∑ j ∈ Finset.univ.erase i, |q j| := by
    calc
      |∑ j ∈ Finset.univ.erase i, q j * (c j ^ 2 - s j ^ 2)|
          ≤ ∑ j ∈ Finset.univ.erase i, |q j * (c j ^ 2 - s j ^ 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i, |q j| := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          have h1 : |c j ^ 2 - s j ^ 2| ≤ 1 := by
            rw [abs_le]
            have hj := hnorm j
            constructor <;> nlinarith [sq_nonneg (c j), sq_nonneg (s j)]
          nlinarith [abs_nonneg (q j)]
  have h1 :
      |(ρ_lock * H).trace.re - (ρ * H).trace.re| ≤
        (1 - |(ρ * pauliZAt i).trace.re|) * ∑ j ∈ Finset.univ.erase i, |q j| := by
    rw [hdiff, abs_mul, habs_sign]
    have hnonneg : 0 ≤ 1 - |(ρ * pauliZAt i).trace.re| := by
      rw [hZ_i]
      have hi := hnorm i
      rw [sub_nonneg, abs_le]
      constructor <;> nlinarith [sq_nonneg (c i), sq_nonneg (s i)]
    exact mul_le_mul_of_nonneg_left hsum_le hnonneg
  refine ⟨h1, fun p_diff hp ↦ ?_⟩
  have hqnonneg : 0 ≤ ∑ j ∈ Finset.univ.erase i, |q j| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  exact le_trans h1 (mul_le_mul_of_nonneg_right (by linarith) hqnonneg)

/-- **Joint Non-Vacuity Witness for Lemma 3.1 (`lem:leakage`)**: On `2` qubits with non-zero
Hermitian `H_rest = Z₁` acting trivially on qubit `0`, non-basis normalized real product state
`c = ![√3 / 2, √2 / 2]`, `s = ![1 / 2, √2 / 2]`, and coupling `q = ![0, 1]`, all hypotheses of
`energy_leakage_under_locking` hold jointly with `p_diff = 1 / 2`. -/
theorem leakage_nonvacuity_witness :
    let c : Fin 2 → ℝ := ![Real.sqrt 3 / 2, Real.sqrt 2 / 2]
    let s : Fin 2 → ℝ := ![1 / 2, Real.sqrt 2 / 2]
    let H_rest : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := pauliZAt (1 : Fin 2)
    (∀ k : Fin 2, c k ^ 2 + s k ^ 2 = 1) ∧
      ActsTriviallyOn (0 : Fin 2) H_rest ∧
      H_rest ≠ 0 ∧
      (1 / 2 : ℝ) ≤
        |(Cslib.Quantum.pureState (realProductState c s) * pauliZAt (0 : Fin 2)).trace.re| := by
  intro c s H_rest
  have hnorm : ∀ k : Fin 2, c k ^ 2 + s k ^ 2 = 1 := fun k ↦ by
    fin_cases k <;> simp [c, s, div_pow] <;> norm_num
  have htriv : ActsTriviallyOn (0 : Fin 2) H_rest := by
    intro y z
    by_cases hyz : y = z
    · subst hyz
      simp [H_rest, pauliZAt_apply]
    · by_cases h0 : y 0 = z 0
      · have hne : Function.update y 0 false ≠ Function.update z 0 false := by
          intro heq
          apply hyz
          ext k
          fin_cases k
          · exact h0
          · have := congrFun heq 1
            simpa using this
        simp [H_rest, pauliZAt_apply, hyz, h0, hne]
      · simp [H_rest, pauliZAt_apply, hyz, h0]
  have hne0 : H_rest ≠ 0 := by
    intro h
    have := congrFun (congrFun h (fun _ ↦ false)) (fun _ ↦ false)
    simp [H_rest, pauliZAt_apply, Cslib.BitString.signVal_false] at this
  have hZ0 : (Cslib.Quantum.pureState (realProductState c s) * pauliZAt (0 : Fin 2)).trace.re =
      1 / 2 := by
    have h := quantumMomentMatrix_realProductState_none_some hnorm (0 : Fin 2)
    rw [quantumMomentMatrix_none_some] at h
    rw [h]
    simp [c, s, div_pow]
    norm_num
  refine ⟨hnorm, htriv, hne0, ?_⟩
  rw [hZ0]
  norm_num

end QubitLocking

end Papers.arxiv_2606_23727
