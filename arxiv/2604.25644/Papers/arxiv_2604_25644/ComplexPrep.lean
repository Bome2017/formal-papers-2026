module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Berti, Francesco Ghisoni,
   "Efficient Complex-Valued State Preparation on Bucket Brigade QRAM", arXiv:2604.25644v1,
   https://arxiv.org/abs/2604.25644v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25644.MagnitudePrep

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Step Complex State Preparation and Finite-Precision Error Analysis

This module formalizes Section 5.2 (Algorithm `alg:complex`, Theorem `thm:state_prep_complex`,
and the finite-precision/synthesis hybrid error bound of Equation `eq:prec_corr`) and the unified
summary of Theorem `thm:main_informal` from *Efficient Complex-Valued State Preparation on Bucket
Brigade QRAM* (`arXiv:2604.25644v1`) by Alessandro Berti and Francesco Ghisoni.

## Main definitions

* `Papers.arxiv_2604_25644.phaseEncodingCircuit`: Step 2 phase-encoding circuit (BBQRAM
  retrieval, controlled-`P` cascade on `(w_φ, v)`, reverse BBQRAM uncomputation).
* `Papers.arxiv_2604_25644.complexPrepCircuit`: complete two-step Algorithm `alg:complex`
  circuit on `k + 2t + 1` QPU qubits (`2k + 2` BBQRAM queries, zero reversible arithmetic).
* `Papers.arxiv_2604_25644.exactCtrlPhaseUnitary`,
  `Papers.arxiv_2604_25644.exactComplexPrepUnitary`: exact continuous-angle/phase unitary
  procedure `E_A` of Theorem `thm:state_prep_complex`.

## Main results

* `Papers.arxiv_2604_25644.phaseEncodingCircuit_eval_ket`: exact action of Step 2 on clean
  basis states.
* `Papers.arxiv_2604_25644.complex_state_prep_exact`,
  `Papers.arxiv_2604_25644.complex_state_prep_circuit_exact_grid`: Theorem
  `thm:state_prep_complex` (exact unitary action, bipartite equivalence, QPU qubit count
  `k + 2t + 1`, and memory footprint `2tK`).
* `Papers.arxiv_2604_25644.complex_state_prep_hybrid_error_bound`: Equation `eq:prec_corr`
  (exact hybrid error bound `k(δ_θ / 2 + ε_y) + δ_φ + ε_φ` over arbitrary stored-angle/phase
  errors and cascade synthesis errors).
* `Papers.arxiv_2604_25644.complex_state_prep_circuit_fixed_point_bound`,
  `Papers.arxiv_2604_25644.complex_state_prep_target_accuracy`: quantitative nearest-grid
  fixed-point bound `(k + π) / 2^t` (`t ≥ 2`) and target accuracy `≤ η` for `t = O(log((k+1)/η))`.
* `Papers.arxiv_2604_25644.main_state_preparation_summary`: unified formal statement matching
  Theorem `thm:main_informal`.
-/

public section

namespace Papers.arxiv_2604_25644

open Cslib Cslib.Quantum Matrix Finset BigOperators Filter

/-! ### Step 2 phase encoding and full Algorithm `alg:complex` circuit -/

/-- Step 2 phase-encoding circuit (Algorithm `alg:complex`): BBQRAM retrieval of `(θ_z, φ̄_z)`,
`t`-gate controlled-`P` cascade from `w_φ` to `v`, and reverse BBQRAM uncomputation. -/
noncomputable def phaseEncodingCircuit {t k : ℕ} (Q : BBQRAM k (t + t)) :
    Circuit (t + t + 1 + k) :=
  [bbqramQuery Q (queryWireEmb t t k)] ++
  cascadeCircuit phaseGate (phaseIncrement t) (wAuxEmb t t k) (vWire t t k)
    (wAuxEmb_ne_vWire t t k) ++
  [bbqramQuery Q (queryWireEmb t t k)]

/-- Step 2 contains exactly `t + 2` gates (`2` BBQRAM queries and `t` controlled-`P` gates). -/
@[simp]
theorem phaseEncodingCircuit_length {t k : ℕ} (Q : BBQRAM k (t + t)) :
    (phaseEncodingCircuit Q).length = t + 2 := by
  simp only [phaseEncodingCircuit, List.length_append, List.length_cons, List.length_nil,
    cascadeCircuit_length]
  omega

/-- Full two-step Algorithm `alg:complex` circuit on `k + 2t + 1` QPU qubits:
`k` magnitude-preparation iterations followed by `phaseEncodingCircuit`. -/
noncomputable def complexPrepCircuit {t k : ℕ} (Q : BBQRAM k (t + t)) :
    Circuit (t + t + 1 + k) :=
  magnitudeLoopCircuit Q k ++ phaseEncodingCircuit Q

/-- Total gate count of Algorithm `alg:complex`: `k(t + 3) + (t + 2)` (`2k + 2` BBQRAM queries,
`k · t` controlled `R_y` gates, `t` controlled `P` gates, `k` left circular shifts, zero reversible
arithmetic). -/
@[simp]
theorem complexPrepCircuit_length {t k : ℕ} (Q : BBQRAM k (t + t)) :
    (complexPrepCircuit Q).length = k * (t + 3) + (t + 2) := by
  simp [complexPrepCircuit]

/-- Exact action of `phaseEncodingCircuit` on any clean basis state
`|0⟩_{w_θ} |0⟩_{w_φ} |v⟩_v |z⟩_a`: applies `e^{i φ̃_z}` when `v = true` (and `1` when `v = false`)
and uncomputes `(w_θ, w_φ)`. -/
theorem phaseEncodingCircuit_eval_ket {t k : ℕ} (Q : BBQRAM k (t + t)) (v : Bool)
    (z : Fin (2 ^ k)) :
    let a := (BitString.equivFin k).symm z
    let φ := phaseDecode t (BitString.sndBits (Q.cell z))
    Circuit.eval (phaseEncodingCircuit Q)
        (ket (packRegs (0 : BitString t) (0 : BitString t) v a)) =
      (if v then Complex.exp (Complex.I * (φ : ℂ)) else 1) •
        ket (packRegs (0 : BitString t) (0 : BitString t) v a) := by
  intro a φ
  simp only [phaseEncodingCircuit, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
  rw [bbqramQuery_packRegs_eval_ket, zero_add, zero_add, cascadeCircuit_phase_eval_ket,
    packRegs_vWire, packRegs_comp_wAuxEmb, ← phaseDecode_eq_fixedPointValue]
  change (bbqramQuery Q (queryWireEmb t t k)).eval
      ((if v then Complex.exp (Complex.I * (φ : ℂ)) else 1) •
        ket (packRegs (BitString.fstBits (Q.cell z)) (BitString.sndBits (Q.cell z)) v a)) = _
  rw [map_smul, bbqramQuery_packRegs_eval_ket, BitString.add_self, BitString.add_self]

/-! ### Exact continuous-phase unitary and Theorem `thm:state_prep_complex` -/

/-- Diagonal matrix of the exact continuous-phase address-controlled `P` gate on `t + t + 1 + k`
qubits: multiplies `|y⟩` by `e^{i φ(a)}` when `y_v = true` and by `1` otherwise. -/
noncomputable def exactCtrlPhaseMatrix {t k : ℕ} (φ : Fin (2 ^ k) → ℝ) :
    Matrix (BitString (t + t + 1 + k)) (BitString (t + t + 1 + k)) ℂ :=
  Matrix.diagonal fun y ↦
    if y (vWire t t k) then
      Complex.exp (Complex.I * (φ (BitString.equivFin k (y ∘ addrEmb t t k)) : ℂ))
    else 1

private theorem exactCtrlPhaseMatrix_mul {t k : ℕ} (φ₁ φ₂ : Fin (2 ^ k) → ℝ) :
    exactCtrlPhaseMatrix (t := t) φ₁ * exactCtrlPhaseMatrix φ₂ =
      exactCtrlPhaseMatrix (fun z ↦ φ₁ z + φ₂ z) := by
  rw [exactCtrlPhaseMatrix, exactCtrlPhaseMatrix, exactCtrlPhaseMatrix,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext y
  cases y (vWire t t k)
  · simp
  · simp [← Complex.exp_add, mul_add]

private theorem exactCtrlPhaseMatrix_zero {t k : ℕ} :
    exactCtrlPhaseMatrix (t := t) (k := k) (fun _ ↦ 0) = 1 := by
  ext y x
  simp only [exactCtrlPhaseMatrix, Matrix.diagonal_apply, Matrix.one_apply, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, ite_self]

private theorem exactCtrlPhaseMatrix_conjTranspose {t k : ℕ} (φ : Fin (2 ^ k) → ℝ) :
    (exactCtrlPhaseMatrix (t := t) φ)ᴴ = exactCtrlPhaseMatrix (fun z ↦ -φ z) := by
  ext y x
  simp only [Matrix.conjTranspose_apply, exactCtrlPhaseMatrix, Matrix.diagonal_apply]
  by_cases hxy : y = x
  · subst hxy
    simp only [↓reduceIte]
    cases y (vWire t t k)
    · simp
    · simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal, Complex.ofReal_neg, neg_mul, mul_neg]
  · have hyx : x ≠ y := Ne.symm hxy
    simp [hxy, hyx]

/-- Exact continuous-phase address-controlled `P` unitary in `Matrix.unitaryGroup`. -/
noncomputable def exactCtrlPhaseUnitary {t k : ℕ} (φ : Fin (2 ^ k) → ℝ) :
    unitaryGroup (BitString (t + t + 1 + k)) ℂ :=
  ⟨exactCtrlPhaseMatrix φ, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      exactCtrlPhaseMatrix_conjTranspose, exactCtrlPhaseMatrix_mul]
    have hzero : (fun z ↦ -φ z + φ z) = fun _ ↦ 0 := by funext z; ring
    rw [hzero, exactCtrlPhaseMatrix_zero]⟩

/-- Action of `exactCtrlPhaseUnitary φ` on any `packRegs` basis state. -/
theorem exactCtrlPhaseUnitary_eval_ket {t k : ℕ} (φ : Fin (2 ^ k) → ℝ)
    (wθ wφ : BitString t) (v : Bool) (z : Fin (2 ^ k)) :
    unitaryEquiv (exactCtrlPhaseUnitary (t := t) φ)
        (ket (packRegs wθ wφ v ((BitString.equivFin k).symm z))) =
      (if v then Complex.exp (Complex.I * (φ z : ℂ)) else 1) •
        ket (packRegs wθ wφ v ((BitString.equivFin k).symm z)) := by
  ext y
  simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, PiLp.smul_apply, smul_eq_mul]
  change exactCtrlPhaseMatrix φ y (packRegs wθ wφ v ((BitString.equivFin k).symm z)) = _
  simp only [exactCtrlPhaseMatrix, Matrix.diagonal_apply]
  by_cases hy : y = packRegs wθ wφ v ((BitString.equivFin k).symm z)
  · subst hy
    simp only [↓reduceIte, packRegs_vWire, packRegs_comp_addrEmb, Equiv.apply_symm_apply]
  · simp [hy]

/-- Exact unitary procedure `E_A` of Theorem `thm:state_prep_complex` on `k + 2t + 1` QPU qubits:
`k` amplitude-splitting iterations followed by the phase layer `Φ`. -/
noncomputable def exactComplexPrepUnitary {m n t : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) :
    unitaryGroup (BitString (t + t + 1 + (m + n))) ℂ :=
  exactCtrlPhaseUnitary (t := t) (fun z ↦ (complexAngleTree A).phi z) *
    (exactMagnitudeIterUnitary (t := t) (s := t) (exactAngleTable A)) ^ (m + n)

private theorem unitaryEquiv_pow_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (h : ℕ) (ψ : EuclideanSpace ℂ ι) :
    unitaryEquiv (U ^ h) ψ = (unitaryEquiv U)^[h] ψ := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ', unitaryEquiv_mul, ih, Function.iterate_succ_apply']

/-- **Theorem `thm:state_prep_complex` (Efficient state preparation for complex matrices, exact
unitary form)**: for every nonzero `A ∈ ℂ^{2^m × 2^n}` with `k = m + n ≥ 1`, the two-step unitary
procedure `E_A` maps `|0⟩^t_{w_θ} |0⟩^t_{w_φ} |0⟩_v |0^{k-1}1⟩_a` to
`|0⟩^t_{w_θ} |0⟩^t_{w_φ} |1⟩_v |A⟩_a` (equivalently `(1 / ‖A‖_F) ∑_{i,j} a_{i,j} |i⟩^m |j⟩^n`
under `rowMajorBitEquiv`), using `k + 2t + 1` QPU qubits and `K` BBQRAM cells of `2t` bits. -/
theorem complex_state_prep_exact {m n t : ℕ} (hk : 1 ≤ m + n)
    {A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ} (hA : A ≠ 0) :
    unitaryEquiv (exactComplexPrepUnitary (t := t) A)
        (initialPrepState (t := t) (s := t) hk) =
      embedCleanAddr (t := t) (s := t) true (matrixAmplitudeEncoding A) ∧
    (∀ y : BitString (m + n),
      (matrixAmplitudeEncoding A).ofLp y =
        (bipartiteMatrixAmplitudeEncoding A).ofLp (rowMajorBitEquiv m n y)) ∧
    (t + t + 1 + (m + n) = (m + n) + 2 * t + 1) ∧
    (complexAngleTreeBBQRAM (t := t) A).cellCount = 2 ^ (m + n) ∧
    (complexAngleTreeBBQRAM (t := t) A).memoryBits = (t + t) * 2 ^ (m + n) := by
  refine ⟨?_, matrixAmplitudeEncoding_eq_bipartite A, by omega,
    BBQRAM.cellCount_eq _, BBQRAM.memoryBits_eq _⟩
  rw [exactComplexPrepUnitary, unitaryEquiv_mul, unitaryEquiv_pow_eq]
  have hmag := (routing_marker_invariant_exact (t := t) (s := t) hk hA).2
  rw [hmag]
  have hexp := map_leafMagnitudeState
    (unitaryEquiv (exactCtrlPhaseUnitary (t := t)
      (fun z ↦ (complexAngleTree A).phi z))).toLinearIsometry.toLinearMap A
  change (unitaryEquiv (exactCtrlPhaseUnitary (t := t)
    (fun z ↦ (complexAngleTree A).phi z))).toLinearIsometry.toLinearMap
    (leafMagnitudeState (t := t) (s := t) A) = _
  rw [hexp, Finset.smul_sum]
  rw [← sum_smul_ket_packRegs_eq_embedCleanAddr true (matrixAmplitudeEncoding A) _ fun _ ↦ rfl]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  change (((frobeniusNorm A)⁻¹ : ℝ) : ℂ) • ((Real.sqrt (segmentTree A (m + n) z.val) : ℂ) •
      unitaryEquiv (exactCtrlPhaseUnitary (t := t) (fun z ↦ (complexAngleTree A).phi z))
        (ket (packRegs (0 : BitString t) (0 : BitString t) true
          ((BitString.equivFin (m + n)).symm z)))) = _
  rw [exactCtrlPhaseUnitary_eval_ket, ite_eq_left rfl, smul_smul, smul_smul,
    matrixAmplitudeEncoding_apply, Equiv.apply_symm_apply, segmentTree_leaf,
    Real.sqrt_sq (norm_nonneg _), complexAngleTree_phi]
  congr 1
  rw [mul_assoc, polar_decomposition]

/-- Concrete BBQRAM circuit form of **Theorem `thm:state_prep_complex`** (Algorithm `alg:complex`):
when the `2t`-bit cells of `Q` decode exact angles `θ_z` and phases `φ̄_z`, `complexPrepCircuit Q`
prepares `|0⟩^t_{w_θ} |0⟩^t_{w_φ} |1⟩_v |A⟩_a` with exact gate count `k(t + 3) + (t + 2)`
(`2k + 2` BBQRAM queries, `k · t` controlled `R_y`, `t` controlled `P`, `k` circular shifts,
zero reversible arithmetic). -/
theorem complex_state_prep_circuit_exact_grid {m n t : ℕ} (hk : 1 ≤ m + n)
    {A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ} (hA : A ≠ 0) (encθ encφ : ℝ → BitString t)
    (hθ : ∀ z : Fin (2 ^ (m + n)), 1 ≤ z.val →
      magnitudeDecode t (angleMemoryCellWith encθ A z) = precomputedAngle A z.val)
    (hφ : ∀ z : Fin (2 ^ (m + n)),
      Complex.exp (Complex.I * (phaseDecode t (encφ ((complexAngleTree A).phi z)) : ℂ)) =
        Complex.exp (Complex.I * ((complexAngleTree A).phi z : ℂ))) :
    let Q : BBQRAM (m + n) (t + t) := ⟨complexMemoryCellWith encθ encφ A⟩
    Circuit.eval (complexPrepCircuit Q) (initialPrepState (t := t) (s := t) hk) =
      embedCleanAddr (t := t) (s := t) true (matrixAmplitudeEncoding A) ∧
    (complexPrepCircuit Q).length = (m + n) * (t + 3) + (t + 2) := by
  intro Q
  have hQθ : ∀ z : Fin (2 ^ (m + n)), 1 ≤ z.val →
      magnitudeDecode t (BitString.fstBits (Q.cell z)) = precomputedAngle A z.val := by
    intro z hz
    have hcell : BitString.fstBits (Q.cell z) = angleMemoryCellWith encθ A z :=
      complexMemoryCellWith_fstBits encθ encφ A z
    rw [hcell]
    exact hθ z hz
  have hQφ : ∀ z : Fin (2 ^ (m + n)),
      BitString.sndBits (Q.cell z) = encφ ((complexAngleTree A).phi z) := fun z ↦
    complexMemoryCellWith_sndBits encθ encφ A z
  refine ⟨?_, complexPrepCircuit_length Q⟩
  rw [complexPrepCircuit, Circuit.eval_append,
    (routing_marker_invariant_circuit hk hA Q hQθ).2]
  have hexp := map_leafMagnitudeState
    (phaseEncodingCircuit Q).eval.toLinearIsometry.toLinearMap A
  change (phaseEncodingCircuit Q).eval.toLinearIsometry.toLinearMap
    (leafMagnitudeState (t := t) (s := t) A) = _
  rw [hexp, Finset.smul_sum]
  rw [← sum_smul_ket_packRegs_eq_embedCleanAddr true (matrixAmplitudeEncoding A) _ fun _ ↦ rfl]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  change (((frobeniusNorm A)⁻¹ : ℝ) : ℂ) • ((Real.sqrt (segmentTree A (m + n) z.val) : ℂ) •
      Circuit.eval (phaseEncodingCircuit Q)
        (ket (packRegs (0 : BitString t) (0 : BitString t) true
          ((BitString.equivFin (m + n)).symm z)))) = _
  rw [phaseEncodingCircuit_eval_ket, ite_eq_left rfl, hQφ z, hφ z,
    smul_smul, smul_smul, matrixAmplitudeEncoding_apply, Equiv.apply_symm_apply, segmentTree_leaf,
    Real.sqrt_sq (norm_nonneg _), complexAngleTree_phi]
  congr 1
  rw [mul_assoc, polar_decomposition]

/-! ### Finite-precision and synthesis error analysis (Equation `eq:prec_corr`) -/

private theorem ry_diff_sq_bound (α β : ℝ) :
    (Real.cos (α / 2) - Real.cos (β / 2)) ^ 2 + (Real.sin (α / 2) - Real.sin (β / 2)) ^ 2 ≤
      (|α - β| / 2) ^ 2 := by
  have htrig : (Real.cos (α / 2) - Real.cos (β / 2)) ^ 2 +
      (Real.sin (α / 2) - Real.sin (β / 2)) ^ 2 =
      4 * Real.sin ((α - β) / 4) ^ 2 := by
    have hcos_sub : Real.cos (α / 2) * Real.cos (β / 2) + Real.sin (α / 2) * Real.sin (β / 2) =
        Real.cos ((α - β) / 2) := by
      rw [show (α - β) / 2 = α / 2 - β / 2 by ring, Real.cos_sub]
    have hhalf : Real.cos ((α - β) / 2) = 1 - 2 * Real.sin ((α - β) / 4) ^ 2 := by
      have := Real.cos_two_mul ((α - β) / 4)
      have hsc := Real.sin_sq_add_cos_sq ((α - β) / 4)
      rw [show 2 * ((α - β) / 4) = (α - β) / 2 by ring] at this
      linarith
    have h1 := Real.sin_sq_add_cos_sq (α / 2)
    have h2 := Real.sin_sq_add_cos_sq (β / 2)
    nlinarith
  rw [htrig]
  have hsin : |Real.sin ((α - β) / 4)| ≤ |(α - β) / 4| := Real.abs_sin_le_abs
  have hsq : Real.sin ((α - β) / 4) ^ 2 ≤ ((α - β) / 4) ^ 2 := by
    rw [← sq_abs (Real.sin _), ← sq_abs ((α - β) / 4)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  have hrhs : (|α - β| / 2) ^ 2 = 4 * ((α - β) / 4) ^ 2 := by
    rw [div_pow, sq_abs]; ring
  linarith

private theorem complex_rot2_norm_sq (a b : ℝ) (u w : ℂ) :
    ‖(a : ℂ) * u - (b : ℂ) * w‖ ^ 2 + ‖(b : ℂ) * u + (a : ℂ) * w‖ ^ 2 =
      (a ^ 2 + b ^ 2) * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- Operator-norm perturbation bound for `exactCtrlRyUnitary`: if `|θ' z - θ z| ≤ δ_θ` for every
address `z`, then `‖exactCtrlRyUnitary θ' ψ - exactCtrlRyUnitary θ ψ‖ ≤ (δ_θ / 2) ‖ψ‖`. -/
theorem exactCtrlRyUnitary_sub_norm_le {t s k : ℕ} {θ' θ : Fin (2 ^ k) → ℝ} {δθ : ℝ}
    (hδ : 0 ≤ δθ) (hbound : ∀ z, |θ' z - θ z| ≤ δθ) (ψ : Qubits (t + s + 1 + k)) :
    ‖unitaryEquiv (exactCtrlRyUnitary (t := t) (s := s) θ') ψ -
        unitaryEquiv (exactCtrlRyUnitary (t := t) (s := s) θ) ψ‖ ≤ (δθ / 2) * ‖ψ‖ := by
  have hsq :
      ‖unitaryEquiv (exactCtrlRyUnitary (t := t) (s := s) θ') ψ -
          unitaryEquiv (exactCtrlRyUnitary (t := t) (s := s) θ) ψ‖ ^ 2 ≤
        ((δθ / 2) * ‖ψ‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [← (regEquiv t s k).symm.sum_comp, ← (regEquiv t s k).symm.sum_comp]
    simp only [regEquiv_symm_apply, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun wθ _ ↦ Finset.sum_le_sum fun wAux _ ↦ ?_
    have hswap : ∀ f : Bool → BitString k → ℝ,
        ∑ b : Bool, ∑ a : BitString k, f b a = ∑ a : BitString k, (f false a + f true a) := by
      intro f
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ by simp [add_comm]
    rw [hswap, hswap]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    set z := BitString.equivFin k a
    set u := ψ.ofLp (packRegs wθ wAux false a)
    set w := ψ.ofLp (packRegs wθ wAux true a)
    have hf : (unitaryEquiv (exactCtrlRyUnitary (t := t) (s := s) θ') ψ -
        unitaryEquiv (exactCtrlRyUnitary (t := t) (s := s) θ) ψ).ofLp (packRegs wθ wAux false a) =
        ((Real.cos (θ' z / 2) - Real.cos (θ z / 2) : ℝ) : ℂ) * u -
        ((Real.sin (θ' z / 2) - Real.sin (θ z / 2) : ℝ) : ℂ) * w := by
      simp only [PiLp.sub_apply, exactCtrlRyUnitary_apply_packRegs, Bool.false_eq_true, ↓reduceIte,
        Complex.ofReal_sub]
      ring
    have ht : (unitaryEquiv (exactCtrlRyUnitary (t := t) (s := s) θ') ψ -
        unitaryEquiv (exactCtrlRyUnitary (t := t) (s := s) θ) ψ).ofLp (packRegs wθ wAux true a) =
        ((Real.sin (θ' z / 2) - Real.sin (θ z / 2) : ℝ) : ℂ) * u +
        ((Real.cos (θ' z / 2) - Real.cos (θ z / 2) : ℝ) : ℂ) * w := by
      simp only [PiLp.sub_apply, exactCtrlRyUnitary_apply_packRegs, ↓reduceIte, Complex.ofReal_sub]
      ring
    rw [hf, ht, complex_rot2_norm_sq, ← mul_add]
    have hcoeff : (Real.cos (θ' z / 2) - Real.cos (θ z / 2)) ^ 2 +
        (Real.sin (θ' z / 2) - Real.sin (θ z / 2)) ^ 2 ≤ (δθ / 2) ^ 2 := by
      refine le_trans (ry_diff_sq_bound (θ' z) (θ z)) ?_
      have hdiv : |θ' z - θ z| / 2 ≤ δθ / 2 := by linarith [hbound z]
      exact pow_le_pow_left₀ (by positivity) hdiv 2
    exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have hrhs : 0 ≤ (δθ / 2) * ‖ψ‖ := by positivity
  nlinarith [norm_nonneg (unitaryEquiv (exactCtrlRyUnitary (t := t) (s := s) θ') ψ -
    unitaryEquiv (exactCtrlRyUnitary (t := t) (s := s) θ) ψ)]

/-- Operator-norm perturbation bound for `exactCtrlPhaseUnitary`: if `d_{2π}(φ' z, φ z) ≤ δ_φ`
for every address `z`, then `‖exactCtrlPhaseUnitary φ' ψ - exactCtrlPhaseUnitary φ ψ‖ ≤ δ_φ ‖ψ‖`. -/
theorem exactCtrlPhaseUnitary_sub_norm_le {t k : ℕ} {φ' φ : Fin (2 ^ k) → ℝ} {δφ : ℝ}
    (hδ : 0 ≤ δφ) (hbound : ∀ z, circleDist (φ' z) (φ z) ≤ δφ) (ψ : Qubits (t + t + 1 + k)) :
    ‖unitaryEquiv (exactCtrlPhaseUnitary (t := t) φ') ψ -
        unitaryEquiv (exactCtrlPhaseUnitary (t := t) φ) ψ‖ ≤ δφ * ‖ψ‖ := by
  have hsq :
      ‖unitaryEquiv (exactCtrlPhaseUnitary (t := t) φ') ψ -
          unitaryEquiv (exactCtrlPhaseUnitary (t := t) φ) ψ‖ ^ 2 ≤ (δφ * ‖ψ‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have heval : ∀ α : Fin (2 ^ k) → ℝ,
        (unitaryEquiv (exactCtrlPhaseUnitary (t := t) α) ψ).ofLp y =
          (if y (vWire t t k) then
            Complex.exp (Complex.I * (α (BitString.equivFin k (y ∘ addrEmb t t k)) : ℂ))
           else 1) * ψ.ofLp y := by
      intro α
      simp only [unitaryEquiv_apply, mulVec, dotProduct]
      change ∑ x, exactCtrlPhaseMatrix α y x * ψ.ofLp x = _
      simp only [exactCtrlPhaseMatrix, Matrix.diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp only [PiLp.sub_apply, heval]
    cases y (vWire t t k)
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      positivity
    · simp only [↓reduceIte, ← sub_mul, norm_mul, mul_pow]
      set z := BitString.equivFin k (y ∘ addrEmb t t k)
      have hcd : ‖Complex.exp (Complex.I * (φ' z : ℂ)) - Complex.exp (Complex.I * (φ z : ℂ))‖ ≤
          δφ := le_trans (norm_exp_I_sub_exp_I_le_circleDist _ _) (hbound z)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hcd 2) (sq_nonneg _)
  have hrhs : 0 ≤ δφ * ‖ψ‖ := mul_nonneg hδ (norm_nonneg _)
  nlinarith [norm_nonneg (unitaryEquiv (exactCtrlPhaseUnitary (t := t) φ') ψ -
    unitaryEquiv (exactCtrlPhaseUnitary (t := t) φ) ψ)]

/-- General unitary telescoping (hybrid-argument) error bound: if `U'` is an isometry and at every
step `r < h` the one-step error on the exact trajectory `U^[r] ψ₀` is at most `ε`, then
`‖U'^[h] ψ₀ - U^[h] ψ₀‖ ≤ h * ε`. -/
theorem isometry_iterate_sub_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U' U : E ≃ₗᵢ[ℂ] E) (ψ₀ : E) (h : ℕ) (ε : ℝ)
    (hstep : ∀ r < h, ‖U' (U^[r] ψ₀) - U (U^[r] ψ₀)‖ ≤ ε) :
    ‖(U' : E → E)^[h] ψ₀ - (U : E → E)^[h] ψ₀‖ ≤ (h : ℝ) * ε := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have htri : ‖U' ((U' : E → E)^[h] ψ₀) - U ((U : E → E)^[h] ψ₀)‖ ≤
        ‖U' ((U' : E → E)^[h] ψ₀) - U' ((U : E → E)^[h] ψ₀)‖ +
        ‖U' ((U : E → E)^[h] ψ₀) - U ((U : E → E)^[h] ψ₀)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hiso : ‖U' ((U' : E → E)^[h] ψ₀) - U' ((U : E → E)^[h] ψ₀)‖ =
        ‖(U' : E → E)^[h] ψ₀ - (U : E → E)^[h] ψ₀‖ := by
      rw [← map_sub, U'.norm_map]
    have hprev := ih fun r hr ↦ hstep r (Nat.lt_succ_of_lt hr)
    have hcur := hstep h (Nat.lt_succ_self h)
    rw [Nat.cast_succ, add_mul, one_mul]
    linarith

/-- On any intermediate routing-marker state `routingMarkerState A hh`, the concrete
`magnitudeIterCircuit Q` agrees identically with `exactMagnitudeIterUnitary` evaluated at the
stored `t`-bit angles of `Q`. -/
theorem magnitudeIterCircuit_eq_exact_on_routingMarker {m n t s : ℕ} (hk : 1 ≤ m + n)
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) (Q : BBQRAM (m + n) (t + s))
    {h : ℕ} (hh : h < m + n) :
    Circuit.eval (magnitudeIterCircuit Q) (routingMarkerState (t := t) (s := s) A hh) =
      unitaryEquiv (exactMagnitudeIterUnitary (t := t) (s := s)
        (fun z ↦ magnitudeDecode t (BitString.fstBits (Q.cell z))))
        (routingMarkerState (t := t) (s := s) A hh) := by
  have h1 := map_routingMarkerState
    (magnitudeIterCircuit Q).eval.toLinearIsometry.toLinearMap A hh
  have h2 := map_routingMarkerState
    (unitaryEquiv (exactMagnitudeIterUnitary (t := t) (s := s)
      (fun z ↦ magnitudeDecode t (BitString.fstBits (Q.cell z))))).toLinearIsometry.toLinearMap
    A hh
  change (magnitudeIterCircuit Q).eval.toLinearIsometry.toLinearMap _ =
    (unitaryEquiv (exactMagnitudeIterUnitary (t := t) (s := s)
      (fun z ↦ magnitudeDecode t (BitString.fstBits (Q.cell z))))).toLinearIsometry.toLinearMap _
  rw [h1, h2]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  set z : Fin (2 ^ (m + n)) :=
    ⟨2 ^ h + p.val, lt_of_lt_of_le (by rw [pow_succ]; omega)
      (Nat.pow_le_pow_right (by norm_num) hh)⟩
  change Circuit.eval (magnitudeIterCircuit Q) _ =
    unitaryEquiv (exactMagnitudeIterUnitary (t := t) (s := s) _) _
  rw [magnitudeIterCircuit_eval_ket hk Q z, exactMagnitudeIterUnitary_eval_ket hk _ z]

/-- On the leaf magnitude state `leafMagnitudeState A`, the concrete `phaseEncodingCircuit Q`
agrees identically with `exactCtrlPhaseUnitary` evaluated at the stored `t`-bit phases of `Q`. -/
theorem phaseEncodingCircuit_eq_exact_on_leafMagnitude {m n t : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) (Q : BBQRAM (m + n) (t + t)) :
    Circuit.eval (phaseEncodingCircuit Q) (leafMagnitudeState (t := t) (s := t) A) =
      unitaryEquiv (exactCtrlPhaseUnitary (t := t)
        (fun z ↦ phaseDecode t (BitString.sndBits (Q.cell z))))
        (leafMagnitudeState (t := t) (s := t) A) := by
  have h1 := map_leafMagnitudeState
    (phaseEncodingCircuit Q).eval.toLinearIsometry.toLinearMap A
  have h2 := map_leafMagnitudeState
    (unitaryEquiv (exactCtrlPhaseUnitary (t := t)
      (fun z ↦ phaseDecode t (BitString.sndBits (Q.cell z))))).toLinearIsometry.toLinearMap A
  change (phaseEncodingCircuit Q).eval.toLinearIsometry.toLinearMap _ =
    (unitaryEquiv (exactCtrlPhaseUnitary (t := t)
      (fun z ↦ phaseDecode t (BitString.sndBits (Q.cell z))))).toLinearIsometry.toLinearMap _
  rw [h1, h2]
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  congr 1
  change Circuit.eval (phaseEncodingCircuit Q) _ =
    unitaryEquiv (exactCtrlPhaseUnitary (t := t) _) _
  rw [phaseEncodingCircuit_eval_ket, exactCtrlPhaseUnitary_eval_ket]

/-- **Equation `eq:prec_corr` (Finite-precision and cascade-synthesis hybrid error bound)**:
for any nonzero `A ∈ ℂ^{2^m × 2^n}` (`k = m + n ≥ 1`), any BBQRAM `Q : BBQRAM k (t + t)` whose
stored angles and phases satisfy `|θ̃_z - θ_z| ≤ δ_θ` and `d_{2π}(φ̃_z, φ̄_z) ≤ δ_φ`, and any
synthesized cascade unitaries `Ũ_y, Ũ_φ` within operator-norm errors `ε_y, ε_φ` of the exact `R_y`
and `P` cascades, the two-step state-preparation procedure prepares `|A⟩` within Euclidean distance
`k · (δ_θ / 2 + ε_y) + δ_φ + ε_φ`. -/
theorem complex_state_prep_hybrid_error_bound {m n t : ℕ} (hk : 1 ≤ m + n)
    {A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ} (hA : A ≠ 0)
    (Q : BBQRAM (m + n) (t + t))
    {δθ δφ εy εφ : ℝ} (hδθ : 0 ≤ δθ) (hδφ : 0 ≤ δφ)
    (hθ : ∀ z : Fin (2 ^ (m + n)),
      |magnitudeDecode t (BitString.fstBits (Q.cell z)) - exactAngleTable A z| ≤ δθ)
    (hφ : ∀ z : Fin (2 ^ (m + n)),
      circleDist (phaseDecode t (BitString.sndBits (Q.cell z))) ((complexAngleTree A).phi z) ≤ δφ)
    (UySynth UφSynth : unitaryGroup (BitString (t + t + 1 + (m + n))) ℂ)
    (hUy : ∀ ψ : Qubits (t + t + 1 + (m + n)),
      ‖unitaryEquiv UySynth ψ -
        Circuit.eval (cascadeCircuit ryGate (magnitudeIncrement t) (wThetaEmb t t (m + n))
          (vWire t t (m + n)) (wThetaEmb_ne_vWire t t (m + n))) ψ‖ ≤ εy * ‖ψ‖)
    (hUφ : ∀ ψ : Qubits (t + t + 1 + (m + n)),
      ‖unitaryEquiv UφSynth ψ -
        Circuit.eval (cascadeCircuit phaseGate (phaseIncrement t) (wAuxEmb t t (m + n))
          (vWire t t (m + n)) (wAuxEmb_ne_vWire t t (m + n))) ψ‖ ≤ εφ * ‖ψ‖) :
    let qGate := (bbqramQuery Q (queryWireEmb t t (m + n))).matrix
    let shiftGate := (leftCircularShiftGate t t (m + n)).matrix
    let iterApprox := shiftGate * qGate * UySynth * qGate
    let phaseApprox := qGate * UφSynth * qGate
    ‖unitaryEquiv (phaseApprox * iterApprox ^ (m + n))
          (initialPrepState (t := t) (s := t) hk) -
        embedCleanAddr (t := t) (s := t) true (matrixAmplitudeEncoding A)‖ ≤
      ((m + n : ℕ) : ℝ) * (δθ / 2 + εy) + δφ + εφ := by
  intro qGate shiftGate iterApprox phaseApprox
  set θExact : Fin (2 ^ (m + n)) → ℝ := exactAngleTable A
  set φExact : Fin (2 ^ (m + n)) → ℝ := fun z ↦ (complexAngleTree A).phi z
  set θStored : Fin (2 ^ (m + n)) → ℝ := fun z ↦ magnitudeDecode t (BitString.fstBits (Q.cell z))
  set φStored : Fin (2 ^ (m + n)) → ℝ := fun z ↦ phaseDecode t (BitString.sndBits (Q.cell z))
  set UiterExact := exactMagnitudeIterUnitary (t := t) (s := t) θExact
  set UphaseExact := exactCtrlPhaseUnitary (t := t) φExact
  set ψ₀ : Qubits (t + t + 1 + (m + n)) := initialPrepState (t := t) (s := t) hk
  have hnorm0 : ‖ψ₀‖ = 1 := norm_initialPrepState hk
  have hexact_full :
      unitaryEquiv (UphaseExact * UiterExact ^ (m + n)) ψ₀ =
        embedCleanAddr (t := t) (s := t) true (matrixAmplitudeEncoding A) :=
    (complex_state_prep_exact (t := t) hk hA).1
  rw [← hexact_full, unitaryEquiv_mul phaseApprox, unitaryEquiv_mul UphaseExact,
    unitaryEquiv_pow_eq, unitaryEquiv_pow_eq]
  have hstep_mag : ∀ r < m + n,
      ‖unitaryEquiv iterApprox ((unitaryEquiv UiterExact)^[r] ψ₀) -
        unitaryEquiv UiterExact ((unitaryEquiv UiterExact)^[r] ψ₀)‖ ≤ δθ / 2 + εy := by
    intro r hr
    set ψr := (unitaryEquiv UiterExact)^[r] ψ₀
    have hψr_eq : ψr = routingMarkerState (t := t) (s := t) A hr :=
      (routing_marker_invariant_exact (t := t) (s := t) hk hA).1 r hr
    have hnorm_r : ‖ψr‖ = 1 := by
      have hpow : ψr = unitaryEquiv (UiterExact ^ r) ψ₀ := (unitaryEquiv_pow_eq _ _ _).symm
      rw [hpow, (unitaryEquiv _).norm_map, hnorm0]
    have hcircuit_eq : Circuit.eval (magnitudeIterCircuit Q) ψr =
        unitaryEquiv (exactMagnitudeIterUnitary (t := t) (s := t) θStored) ψr := by
      rw [hψr_eq]
      exact magnitudeIterCircuit_eq_exact_on_routingMarker hk A Q hr
    have hsynth : ‖unitaryEquiv iterApprox ψr - Circuit.eval (magnitudeIterCircuit Q) ψr‖ ≤ εy := by
      have hdecomp :
          Circuit.eval (magnitudeIterCircuit Q) ψr =
            unitaryEquiv shiftGate (unitaryEquiv qGate
              (Circuit.eval (cascadeCircuit ryGate (magnitudeIncrement t) (wThetaEmb t t (m + n))
                (vWire t t (m + n)) (wThetaEmb_ne_vWire t t (m + n)))
                (unitaryEquiv qGate ψr))) :=
        magnitudeIterCircuit_eval_eq Q ψr
      have happrox :
          unitaryEquiv iterApprox ψr =
            unitaryEquiv shiftGate (unitaryEquiv qGate
              (unitaryEquiv UySynth (unitaryEquiv qGate ψr))) := by
        simp only [iterApprox, unitaryEquiv_mul]
      rw [happrox, hdecomp, ← map_sub, (unitaryEquiv shiftGate).norm_map,
        ← map_sub, (unitaryEquiv qGate).norm_map]
      calc ‖unitaryEquiv UySynth (unitaryEquiv qGate ψr) -
              Circuit.eval (cascadeCircuit ryGate (magnitudeIncrement t) (wThetaEmb t t (m + n))
                (vWire t t (m + n)) (wThetaEmb_ne_vWire t t (m + n)))
                (unitaryEquiv qGate ψr)‖
          ≤ εy * ‖unitaryEquiv qGate ψr‖ := hUy _
        _ = εy := by rw [(unitaryEquiv qGate).norm_map, hnorm_r, mul_one]
    have hquant :
        ‖unitaryEquiv (exactMagnitudeIterUnitary (t := t) (s := t) θStored) ψr -
          unitaryEquiv UiterExact ψr‖ ≤ δθ / 2 := by
      rw [exactMagnitudeIterUnitary_eval_eq, exactMagnitudeIterUnitary_eval_eq,
        ← map_sub, (leftCircularShiftGate t t (m + n)).eval.norm_map]
      calc ‖unitaryEquiv (exactCtrlRyUnitary (t := t) (s := t) θStored) ψr -
              unitaryEquiv (exactCtrlRyUnitary (t := t) (s := t) θExact) ψr‖
          ≤ (δθ / 2) * ‖ψr‖ := exactCtrlRyUnitary_sub_norm_le hδθ hθ ψr
        _ = δθ / 2 := by rw [hnorm_r, mul_one]
    have htri := norm_sub_le_norm_sub_add_norm_sub (unitaryEquiv iterApprox ψr)
      (Circuit.eval (magnitudeIterCircuit Q) ψr) (unitaryEquiv UiterExact ψr)
    rw [← hcircuit_eq] at hquant
    linarith
  have hmag_err :
      ‖(unitaryEquiv iterApprox)^[m + n] ψ₀ - (unitaryEquiv UiterExact)^[m + n] ψ₀‖ ≤
        ((m + n : ℕ) : ℝ) * (δθ / 2 + εy) :=
    isometry_iterate_sub_norm_le (unitaryEquiv iterApprox) (unitaryEquiv UiterExact)
      ψ₀ (m + n) (δθ / 2 + εy) hstep_mag
  set ψk := (unitaryEquiv UiterExact)^[m + n] ψ₀
  have hψk_eq : ψk = leafMagnitudeState (t := t) (s := t) A :=
    (routing_marker_invariant_exact (t := t) (s := t) hk hA).2
  have hnorm_k : ‖ψk‖ = 1 := by
    have hpow : ψk = unitaryEquiv (UiterExact ^ (m + n)) ψ₀ := (unitaryEquiv_pow_eq _ _ _).symm
    rw [hpow, (unitaryEquiv _).norm_map, hnorm0]
  have hphase_circ_eq : Circuit.eval (phaseEncodingCircuit Q) ψk =
      unitaryEquiv (exactCtrlPhaseUnitary (t := t) φStored) ψk := by
    rw [hψk_eq]
    exact phaseEncodingCircuit_eq_exact_on_leafMagnitude A Q
  have hphase_synth :
      ‖unitaryEquiv phaseApprox ψk - Circuit.eval (phaseEncodingCircuit Q) ψk‖ ≤ εφ := by
    have hdecomp :
        Circuit.eval (phaseEncodingCircuit Q) ψk =
          unitaryEquiv qGate
            (Circuit.eval (cascadeCircuit phaseGate (phaseIncrement t) (wAuxEmb t t (m + n))
              (vWire t t (m + n)) (wAuxEmb_ne_vWire t t (m + n)))
              (unitaryEquiv qGate ψk)) := by
      simp only [phaseEncodingCircuit, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
      rfl
    have happrox :
        unitaryEquiv phaseApprox ψk =
          unitaryEquiv qGate (unitaryEquiv UφSynth (unitaryEquiv qGate ψk)) := by
      simp only [phaseApprox, unitaryEquiv_mul]
    rw [happrox, hdecomp, ← map_sub, (unitaryEquiv qGate).norm_map]
    calc ‖unitaryEquiv UφSynth (unitaryEquiv qGate ψk) -
            Circuit.eval (cascadeCircuit phaseGate (phaseIncrement t) (wAuxEmb t t (m + n))
              (vWire t t (m + n)) (wAuxEmb_ne_vWire t t (m + n)))
              (unitaryEquiv qGate ψk)‖
        ≤ εφ * ‖unitaryEquiv qGate ψk‖ := hUφ _
      _ = εφ := by rw [(unitaryEquiv qGate).norm_map, hnorm_k, mul_one]
  have hphase_quant :
      ‖unitaryEquiv (exactCtrlPhaseUnitary (t := t) φStored) ψk -
        unitaryEquiv UphaseExact ψk‖ ≤ δφ := by
    calc ‖unitaryEquiv (exactCtrlPhaseUnitary (t := t) φStored) ψk -
            unitaryEquiv UphaseExact ψk‖
        ≤ δφ * ‖ψk‖ := exactCtrlPhaseUnitary_sub_norm_le hδφ hφ ψk
      _ = δφ := by rw [hnorm_k, mul_one]
  have hphase_step :
      ‖unitaryEquiv phaseApprox ψk - unitaryEquiv UphaseExact ψk‖ ≤ δφ + εφ := by
    have htri := norm_sub_le_norm_sub_add_norm_sub (unitaryEquiv phaseApprox ψk)
      (Circuit.eval (phaseEncodingCircuit Q) ψk) (unitaryEquiv UphaseExact ψk)
    rw [← hphase_circ_eq] at hphase_quant
    linarith
  have htri_final := norm_sub_le_norm_sub_add_norm_sub
    (unitaryEquiv phaseApprox ((unitaryEquiv iterApprox)^[m + n] ψ₀))
    (unitaryEquiv phaseApprox ψk) (unitaryEquiv UphaseExact ψk)
  have hiso_phase :
      ‖unitaryEquiv phaseApprox ((unitaryEquiv iterApprox)^[m + n] ψ₀) -
        unitaryEquiv phaseApprox ψk‖ =
      ‖(unitaryEquiv iterApprox)^[m + n] ψ₀ - ψk‖ := by
    rw [← map_sub, (unitaryEquiv phaseApprox).norm_map]
  linarith

/-- **Quantitative nearest-grid fixed-point Theorem `thm:state_prep_complex`**:
for EVERY nonzero complex matrix `A ∈ ℂ^{2^m × 2^n}` (`k = m + n ≥ 1`) and EVERY bit precision
`t ≥ 2`, the concrete `complexPrepCircuit (complexAngleTreeBBQRAM A)` on `k + 2t + 1` QPU qubits
(with `2k + 2` BBQRAM queries, `2tK` memory bits, and zero reversible arithmetic) prepares `|A⟩`
within Euclidean distance `(k + π) / 2^t`. -/
theorem complex_state_prep_circuit_fixed_point_bound {m n t : ℕ} (hk : 1 ≤ m + n) (ht : 2 ≤ t)
    {A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ} (hA : A ≠ 0) :
    ‖Circuit.eval (complexPrepCircuit (complexAngleTreeBBQRAM (t := t) A))
          (initialPrepState (t := t) (s := t) hk) -
        embedCleanAddr (t := t) (s := t) true (matrixAmplitudeEncoding A)‖ ≤
      (((m + n : ℕ) : ℝ) + Real.pi) / (2 : ℝ) ^ t := by
  set Q := complexAngleTreeBBQRAM (t := t) A
  have hδθ_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (1 - (t : ℤ)) := (zpow_pos (by norm_num) _).le
  have hδφ_nn : (0 : ℝ) ≤ Real.pi / (2 : ℝ) ^ t := by positivity
  have hθ : ∀ z : Fin (2 ^ (m + n)),
      |magnitudeDecode t (BitString.fstBits (Q.cell z)) - exactAngleTable A z| ≤
        (2 : ℝ) ^ (1 - (t : ℤ)) := by
    intro z
    rw [complexAngleTreeBBQRAM_cell_fstBits]
    by_cases hz0 : z.val = 0
    · rw [angleMemoryCell_zero A hz0, exactAngleTable_zero A hz0, magnitudeDecode_zero,
        sub_self, abs_zero]
      exact hδθ_nn
    · rw [angleMemoryCell_of_ne_zero A hz0, exactAngleTable_of_ne_zero A hz0]
      exact abs_magnitudeDecode_nearestMagnitudeBits_sub_le ht (precomputedAngle_mem_Icc A z.val)
  have hφ : ∀ z : Fin (2 ^ (m + n)),
      circleDist (phaseDecode t (BitString.sndBits (Q.cell z))) ((complexAngleTree A).phi z) ≤
        Real.pi / (2 : ℝ) ^ t := by
    intro z
    rw [complexAngleTreeBBQRAM_cell_sndBits]
    exact circleDist_phaseDecode_nearestPhaseBits_le t _
  set Uy := Circuit.matrix (cascadeCircuit ryGate (magnitudeIncrement t) (wThetaEmb t t (m + n))
    (vWire t t (m + n)) (wThetaEmb_ne_vWire t t (m + n)))
  set Uφ := Circuit.matrix (cascadeCircuit phaseGate (phaseIncrement t) (wAuxEmb t t (m + n))
    (vWire t t (m + n)) (wAuxEmb_ne_vWire t t (m + n)))
  have hUy : ∀ ψ, ‖unitaryEquiv Uy ψ - Circuit.eval (cascadeCircuit ryGate (magnitudeIncrement t)
      (wThetaEmb t t (m + n)) (vWire t t (m + n)) (wThetaEmb_ne_vWire t t (m + n))) ψ‖ ≤
      0 * ‖ψ‖ := by
    intro ψ; simp [Uy, Circuit.eval]
  have hUφ : ∀ ψ, ‖unitaryEquiv Uφ ψ - Circuit.eval (cascadeCircuit phaseGate (phaseIncrement t)
      (wAuxEmb t t (m + n)) (vWire t t (m + n)) (wAuxEmb_ne_vWire t t (m + n))) ψ‖ ≤
      0 * ‖ψ‖ := by
    intro ψ; simp [Uφ, Circuit.eval]
  have hbound := complex_state_prep_hybrid_error_bound hk hA Q hδθ_nn hδφ_nn hθ hφ Uy Uφ hUy hUφ
  have hcirc_eq :
      Circuit.eval (complexPrepCircuit Q) (initialPrepState (t := t) (s := t) hk) =
        unitaryEquiv
          (((bbqramQuery Q (queryWireEmb t t (m + n))).matrix * Uφ *
              (bbqramQuery Q (queryWireEmb t t (m + n))).matrix) *
            ((leftCircularShiftGate t t (m + n)).matrix *
              (bbqramQuery Q (queryWireEmb t t (m + n))).matrix * Uy *
              (bbqramQuery Q (queryWireEmb t t (m + n))).matrix) ^ (m + n))
          (initialPrepState (t := t) (s := t) hk) := by
    have hphase :
        Circuit.matrix (phaseEncodingCircuit Q) =
          (bbqramQuery Q (queryWireEmb t t (m + n))).matrix * Uφ *
            (bbqramQuery Q (queryWireEmb t t (m + n))).matrix := by
      simp only [phaseEncodingCircuit, Circuit.matrix_append, Circuit.matrix_cons,
        Circuit.matrix_nil, one_mul, mul_assoc, Uφ]
    rw [Circuit.eval, complexPrepCircuit, Circuit.matrix_append, magnitudeLoopCircuit_matrix,
      magnitudeIterCircuit_matrix, hphase]
  rw [hcirc_eq]
  refine le_trans hbound ?_
  have hhalf : (2 : ℝ) ^ (1 - (t : ℤ)) / 2 = 1 / (2 : ℝ) ^ t := by
    rw [show 1 - (t : ℤ) = (1 : ℤ) - (t : ℤ) by rfl,
      zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast]
    field_simp
  rw [add_zero, add_zero, hhalf]
  ring_nf
  exact le_rfl

/-- Target-accuracy corollary of Equation `eq:prec_corr`: for every nonzero `A ∈ ℂ^{2^m × 2^n}`
(`k = m + n ≥ 1`) and every target state error `η > 0`, choosing
`t = max 2 (Nat.clog 2 ⌈(k + π) / η⌉₊)` (`O(log((k + 1) / η))`) yields Euclidean preparation
error at most `η` on the concrete `complexPrepCircuit`. -/
theorem complex_state_prep_target_accuracy {m n : ℕ} (hk : 1 ≤ m + n)
    {A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ} (hA : A ≠ 0) {η : ℝ} (hη : 0 < η) :
    let t := max 2 (Nat.clog 2 ⌈(((m + n : ℕ) : ℝ) + Real.pi) / η⌉₊)
    ‖Circuit.eval (complexPrepCircuit (complexAngleTreeBBQRAM (t := t) A))
          (initialPrepState (t := t) (s := t) hk) -
        embedCleanAddr (t := t) (s := t) true (matrixAmplitudeEncoding A)‖ ≤ η := by
  intro t
  have ht2 : 2 ≤ t := le_max_left _ _
  refine le_trans (complex_state_prep_circuit_fixed_point_bound hk ht2 hA) ?_
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ t := pow_pos (by norm_num) t
  rw [div_le_iff₀ hpow_pos]
  have hceil : (((m + n : ℕ) : ℝ) + Real.pi) / η ≤
      (⌈(((m + n : ℕ) : ℝ) + Real.pi) / η⌉₊ : ℝ) := Nat.le_ceil _
  have hclog : ⌈(((m + n : ℕ) : ℝ) + Real.pi) / η⌉₊ ≤ 2 ^ t := by
    calc ⌈(((m + n : ℕ) : ℝ) + Real.pi) / η⌉₊
        ≤ 2 ^ (Nat.clog 2 ⌈(((m + n : ℕ) : ℝ) + Real.pi) / η⌉₊) :=
          Nat.le_pow_clog (by norm_num) _
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  have hclog' : (⌈(((m + n : ℕ) : ℝ) + Real.pi) / η⌉₊ : ℝ) ≤ (2 : ℝ) ^ t := by
    exact_mod_cast hclog
  have hdiv : (((m + n : ℕ) : ℝ) + Real.pi) / η ≤ (2 : ℝ) ^ t := le_trans hceil hclog'
  exact (div_le_iff₀ hη).mp hdiv |>.trans_eq (mul_comm _ _)

/-- **Theorem `thm:main_informal` (Unified formal summary)**: combines exact complex state
preparation (`thm:state_prep_complex`), quantitative nearest-grid fixed-point precision (`t ≥ 2`),
`O(log_2^2 (MN))` BBQRAM query time (`lem:bbqram_cost`), `k + 2t + 1` QPU qubits, `O(MN)` BBQRAM
cells of width `2t` bits, and `O(MN)` segment-tree preprocessing size with zero reversible
arithmetic on the QPU. -/
theorem main_state_preparation_summary {m n t : ℕ} (hk : 1 ≤ m + n) (ht : 2 ≤ t)
    {A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ} (hA : A ≠ 0) :
    unitaryEquiv (exactComplexPrepUnitary (t := t) A)
        (initialPrepState (t := t) (s := t) hk) =
      embedCleanAddr (t := t) (s := t) true (matrixAmplitudeEncoding A) ∧
    ‖Circuit.eval (complexPrepCircuit (complexAngleTreeBBQRAM (t := t) A))
          (initialPrepState (t := t) (s := t) hk) -
        embedCleanAddr (t := t) (s := t) true (matrixAmplitudeEncoding A)‖ ≤
      (((m + n : ℕ) : ℝ) + Real.pi) / (2 : ℝ) ^ t ∧
    ((fun k : ℕ ↦ (complexQueryTime k : ℝ)) =O[atTop]
      (fun k : ℕ ↦ (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ 2)) ∧
    (t + t + 1 + (m + n) = (m + n) + 2 * t + 1) ∧
    (complexAngleTreeBBQRAM (t := t) A).cellCount = 2 ^ (m + n) ∧
    (complexAngleTreeBBQRAM (t := t) A).memoryBits = (t + t) * 2 ^ (m + n) ∧
    ((fun k : ℕ ↦ (segmentTreeNodeCount k : ℝ)) =O[atTop] (fun k : ℕ ↦ ((2 ^ k : ℕ) : ℝ))) :=
  ⟨(complex_state_prep_exact (t := t) hk hA).1,
   complex_state_prep_circuit_fixed_point_bound hk ht hA,
   complexQueryTime_isBigO_sq_log2,
   by omega,
   BBQRAM.cellCount_eq _,
   BBQRAM.memoryBits_eq _,
   segmentTreeNodeCount_isBigO⟩

end Papers.arxiv_2604_25644

