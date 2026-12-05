module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinonso Onah, Kristel Michielsen,
   "Polynomial Time Quantum Approximation Schemes for Constrained Optimisation",
   arXiv:2608.01121 (v1), https://arxiv.org/abs/2608.01121v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01121.Defs
public import Papers.arxiv_2608_01121.OFMKernel
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Matrix.UnitaryGroup.SchurHorn

/-!
# Dephased Reference Model, Fejér Filter, and Factorized Success Bounds (`arXiv:2608.01121v1`)

This module formalizes the dephased reference model, unistochastic mixer Markov chain, wrapped
phase separation, Fejér off-peak decay bound, and factorized optimal-set success guarantees from
Section 2.2 and Appendix C.3--C.5 of Onah and Michielsen
(`arXiv:2608.01121v1`).

## Main declarations

1. **Cost-basis dephasing channel**:
   - `costDephasingChannel`: integral twirling channel averaging `exp(-i φ H_C) ρ exp(i φ H_C)`
     over `φ ∈ [0, 2π]`.
   - `trace_costDephasingChannel`, `costDephasingChannel_diag`, `isHermitian_costDephasingChannel`,
     `costDephasingChannel_int_apply`, `costDephasingChannel_int_eq_compBasisMeas`, and
     specializations to `K.energy` (`OFMKernel`).
2. **Mixer transition matrix properties**:
   - `localMixerTransitionMat`, `localMixerTransitionMat_mem_doublyStochastic`,
     `mixerTransitionMat_mem_doublyStochastic`, `mixerTransitionMat_mulVec_const`,
     `mixerTransitionMat_mulVec_uniform`, `mixerTransitionMat_zero`, and
     `mixerTransitionMat_eq_prod_local`.
3. **Mixer envelope probability**:
   - `ofmInitialProbVec`, `isProbDist_ofmInitialProbVec`, `mixerEnvelope_ofmInitialProbVec`,
     `optEnvelopeWeight_ofmInitialProbVec`, and `isProbDist_mixerEnvelope`.
4. **Wrapped phase gap and Fejér off-peak decay**:
   - `torusDist` bounds, symmetry, and zero-distance characterization;
   - `wrappedPhaseGap_pos_int`, `countable_wrappedPhaseGap_eq_zero`,
     `volume_wrappedPhaseGap_eq_zero`, and `exists_pos_wrappedPhaseGap_of_small`;
   - `paperFejer_zero`, `paperFejer_nonneg`, `paperFejer_le`, `paperFejer_eq_sum_exp`,
     `paperFejer_eq_sin_div`, `paperFejer_eq_of_torusDist_zero`, and
     `paperFejer_le_fejerOffPeakBound`.
5. **Factorized reference success bounds**:
   - `isProbDist_factorizedRefDist`, `factorizedRefDist_optMass_ge`,
     `factorizedRefDist_mixerEnvelope_optMass_ge`, and `factorizedRefDist_ofmKernel_optMass_ge`;
   - `fejerSuccessBound_ge_of_invPoly`, `factorizedRefDist_optMass_ge_invPoly`, and
     `factorizedRefDist_optMass_omega`;
   - `fejerSuccessBound_ge_one_sub_of_depth`, `factorizedRefDist_optMass_ge_one_sub_of_depth`,
     `fejerDepth_sufficient_of_invPoly`, and `exists_fejerDepth_order_sqrt`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_2608_01121

/-! ### Section 1: Cost-Basis Dephasing Channel -/

section DephasingChannel

private lemma costDephasingIntegrand_eq {X : Type*} [Fintype X] [DecidableEq X]
    (E : X → ℝ) (ρ : Matrix X X ℂ) (i j : X) (φ : ℝ) :
    (Matrix.diagonal (fun x ↦ Complex.exp (-Complex.I * (φ : ℂ) * (E x : ℂ))) * ρ *
      (Matrix.diagonal (fun x ↦ Complex.exp (-Complex.I * (φ : ℂ) * (E x : ℂ))))ᴴ) i j =
      Complex.exp (Complex.I * ((E j - E i : ℝ) : ℂ) * (φ : ℂ)) * ρ i j := by
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, map_mul, map_neg,
    Complex.conj_I, Complex.conj_ofReal, neg_neg]
  have hexp :
      Complex.exp (-Complex.I * (φ : ℂ) * (E i : ℂ)) *
          Complex.exp (Complex.I * (φ : ℂ) * (E j : ℂ)) =
        Complex.exp (Complex.I * ((E j - E i : ℝ) : ℂ) * (φ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    Complex.exp (-Complex.I * (φ : ℂ) * (E i : ℂ)) * ρ i j *
        Complex.exp (Complex.I * (φ : ℂ) * (E j : ℂ))
      = (Complex.exp (-Complex.I * (φ : ℂ) * (E i : ℂ)) *
          Complex.exp (Complex.I * (φ : ℂ) * (E j : ℂ))) * ρ i j := by ring
    _ = Complex.exp (Complex.I * ((E j - E i : ℝ) : ℂ) * (φ : ℂ)) * ρ i j := by rw [hexp]

private lemma continuous_costDephasingIntegrand {X : Type*} [Fintype X] [DecidableEq X]
    (E : X → ℝ) (ρ : Matrix X X ℂ) (i j : X) :
    Continuous fun φ : ℝ ↦
      (Matrix.diagonal (fun x ↦ Complex.exp (-Complex.I * (φ : ℂ) * (E x : ℂ))) * ρ *
        (Matrix.diagonal (fun x ↦ Complex.exp (-Complex.I * (φ : ℂ) * (E x : ℂ))))ᴴ) i j := by
  simp_rw [costDephasingIntegrand_eq]
  fun_prop

/-- Cost-basis dephasing channel `T(ρ) = (2π)⁻¹ ∫_0^{2π} e^{-i φ H_C} ρ e^{i φ H_C} dφ` on
`Matrix X X ℂ` with diagonal energy spectrum `E : X → ℝ`. -/
noncomputable def costDephasingChannel {X : Type*} [Fintype X] [DecidableEq X]
    (E : X → ℝ) : Module.End ℂ (Matrix X X ℂ) where
  toFun ρ := Matrix.of fun i j ↦ ((2 * Real.pi : ℂ)⁻¹) *
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (Matrix.diagonal (fun x ↦ Complex.exp (-Complex.I * (φ : ℂ) * (E x : ℂ))) * ρ *
        (Matrix.diagonal (fun x ↦ Complex.exp (-Complex.I * (φ : ℂ) * (E x : ℂ))))ᴴ) i j
  map_add' ρ σ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply]
    have hpt : ∀ φ : ℝ,
        (Matrix.diagonal (fun x ↦ Complex.exp (-Complex.I * (φ : ℂ) * (E x : ℂ))) * (ρ + σ) *
          (Matrix.diagonal (fun x ↦ Complex.exp (-Complex.I * (φ : ℂ) * (E x : ℂ))))ᴴ) i j =
          (Matrix.diagonal (fun x ↦ Complex.exp (-Complex.I * (φ : ℂ) * (E x : ℂ))) * ρ *
            (Matrix.diagonal (fun x ↦ Complex.exp (-Complex.I * (φ : ℂ) * (E x : ℂ))))ᴴ) i j +
          (Matrix.diagonal (fun x ↦ Complex.exp (-Complex.I * (φ : ℂ) * (E x : ℂ))) * σ *
            (Matrix.diagonal (fun x ↦ Complex.exp (-Complex.I * (φ : ℂ) * (E x : ℂ))))ᴴ)
            i j := by
      intro φ
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
    simp_rw [hpt]
    rw [intervalIntegral.integral_add
        ((continuous_costDephasingIntegrand E ρ i j).intervalIntegrable _ _)
        ((continuous_costDephasingIntegrand E σ i j).intervalIntegrable _ _),
      mul_add]
  map_smul' c ρ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hpt : ∀ φ : ℝ,
        (Matrix.diagonal (fun x ↦ Complex.exp (-Complex.I * (φ : ℂ) * (E x : ℂ))) * (c • ρ) *
          (Matrix.diagonal (fun x ↦ Complex.exp (-Complex.I * (φ : ℂ) * (E x : ℂ))))ᴴ) i j =
          c * (Matrix.diagonal (fun x ↦ Complex.exp (-Complex.I * (φ : ℂ) * (E x : ℂ))) * ρ *
            (Matrix.diagonal (fun x ↦ Complex.exp (-Complex.I * (φ : ℂ) * (E x : ℂ))))ᴴ)
            i j := by
      intro φ
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    simp_rw [hpt, intervalIntegral.integral_const_mul]
    ring

/-- Entrywise evaluation of `costDephasingChannel`. -/
@[simp]
lemma costDephasingChannel_apply {X : Type*} [Fintype X] [DecidableEq X]
    (E : X → ℝ) (ρ : Matrix X X ℂ) (i j : X) :
    (costDephasingChannel E ρ) i j = ((2 * Real.pi : ℂ)⁻¹) *
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (Matrix.diagonal (fun x ↦ Complex.exp (-Complex.I * (φ : ℂ) * (E x : ℂ))) * ρ *
          (Matrix.diagonal (fun x ↦ Complex.exp (-Complex.I * (φ : ℂ) * (E x : ℂ))))ᴴ) i j := by
  rfl

/-- Scalar-exponential form of each matrix entry of `costDephasingChannel`. -/
lemma costDephasingChannel_apply_eq {X : Type*} [Fintype X] [DecidableEq X]
    (E : X → ℝ) (ρ : Matrix X X ℂ) (i j : X) :
    (costDephasingChannel E ρ) i j = ((2 * Real.pi : ℂ)⁻¹) *
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((E j - E i : ℝ) : ℂ) * (φ : ℂ))) * ρ i j := by
  rw [costDephasingChannel_apply]
  simp_rw [costDephasingIntegrand_eq, intervalIntegral.integral_mul_const]
  ring

/-- Entries between degenerate energy levels `E i = E j` are preserved by
`costDephasingChannel E`. -/
theorem costDephasingChannel_apply_of_eq {X : Type*} [Fintype X] [DecidableEq X]
    (E : X → ℝ) (ρ : Matrix X X ℂ) {i j : X} (hij : E i = E j) :
    (costDephasingChannel E ρ) i j = ρ i j := by
  simp only [costDephasingChannel_apply_eq, hij, sub_self, Complex.ofReal_zero, mul_zero,
    zero_mul, Complex.exp_zero, intervalIntegral.integral_const, sub_zero, Complex.real_smul,
    mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  calc
    ((2 * Real.pi : ℂ)⁻¹) * (2 * Real.pi : ℂ) * ρ i j
      = 1 * ρ i j := by rw [inv_mul_cancel₀ hpi]
    _ = ρ i j := one_mul _

/-- Diagonal entries of a matrix are preserved by `costDephasingChannel E`. -/
theorem costDephasingChannel_diag {X : Type*} [Fintype X] [DecidableEq X]
    (E : X → ℝ) (ρ : Matrix X X ℂ) (i : X) :
    (costDephasingChannel E ρ) i i = ρ i i :=
  costDephasingChannel_apply_of_eq E ρ rfl

/-- The cost-basis dephasing channel preserves the trace. -/
theorem trace_costDephasingChannel {X : Type*} [Fintype X] [DecidableEq X]
    (E : X → ℝ) (ρ : Matrix X X ℂ) :
    (costDephasingChannel E ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact costDephasingChannel_diag E ρ i

/-- The cost-basis dephasing channel preserves Hermiticity. -/
theorem isHermitian_costDephasingChannel {X : Type*} [Fintype X] [DecidableEq X]
    (E : X → ℝ) {ρ : Matrix X X ℂ} (hρ : ρ.IsHermitian) :
    (costDephasingChannel E ρ).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, costDephasingChannel_apply_eq, costDephasingChannel_apply_eq]
  have hstar_pi : starRingEnd ℂ ((2 * Real.pi : ℂ)⁻¹) = ((2 * Real.pi : ℂ)⁻¹) := by
    rw [map_inv₀]
    congr 1
    exact_mod_cast (Complex.conj_ofReal (2 * Real.pi))
  have hstar_rho : starRingEnd ℂ (ρ j i) = ρ i j := by
    have hij := congrFun (congrFun hρ.eq i) j
    simpa [Matrix.conjTranspose_apply] using hij
  have hstar_int :
      starRingEnd ℂ (∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((E i - E j : ℝ) : ℂ) * (φ : ℂ))) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * ((E j - E i : ℝ) : ℂ) * (φ : ℂ)) := by
    have hint : IntervalIntegrable
        (fun φ : ℝ ↦ Complex.exp (Complex.I * ((E i - E j : ℝ) : ℂ) * (φ : ℂ)))
        volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun φ : ℝ ↦
        Complex.exp (Complex.I * ((E i - E j : ℝ) : ℂ) * (φ : ℂ))).intervalIntegrable _ _
    have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm
      Complex.conjCLE.toContinuousLinearMap hint
    change (Complex.conjCLE.toContinuousLinearMap (∫ φ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((E i - E j : ℝ) : ℂ) * (φ : ℂ)))) = _
    rw [← hcomm]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    change starRingEnd ℂ (Complex.exp (Complex.I * ((E i - E j : ℝ) : ℂ) * (φ : ℂ))) = _
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  rw [Complex.star_def, map_mul, map_mul, hstar_pi, hstar_int, hstar_rho]

/-- Fourier orthogonality integral `∫_0^{2π} exp(i k φ) dφ = 2π δ_{k, 0}` for integer `k`. -/
theorem integral_exp_I_mul_int (k : ℤ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · have hc : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hk)
    have hmul :
        (∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ))) =
          ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((Complex.I * (k : ℂ)) * (φ : ℂ)) := rfl
    rw [hmul, integral_exp_mul_complex hc]
    have hexp : Complex.exp (Complex.I * (k : ℂ) * (2 * (Real.pi : ℂ))) = 1 := by
      have harg : Complex.I * (k : ℂ) * (2 * (Real.pi : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hexp]

/-- For integer-valued energy spectra `E x = (e x : ℝ)`, `costDephasingChannel E` projects onto
diagonal blocks of equal integer energy. -/
theorem costDephasingChannel_int_apply {X : Type*} [Fintype X] [DecidableEq X]
    (e : X → ℤ) (ρ : Matrix X X ℂ) (i j : X) :
    (costDephasingChannel (fun x ↦ (e x : ℝ)) ρ) i j = if e i = e j then ρ i j else 0 := by
  by_cases hij : e i = e j
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hij hn)]
    exact costDephasingChannel_apply_of_eq (fun x ↦ (e x : ℝ)) ρ (congrArg Int.cast hij)
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hij), costDephasingChannel_apply_eq]
    have hsub : ((e j : ℝ) - (e i : ℝ) : ℝ) = ((e j - e i : ℤ) : ℝ) := by push_cast; ring
    have hne : e j - e i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
    simp_rw [hsub, Complex.ofReal_intCast, integral_exp_I_mul_int (e j - e i),
      ite_eq_right_iff.mpr (fun hp ↦ absurd hp hne), mul_zero, zero_mul]

/-- When an integer spectrum `e : X → ℤ` is injective, `costDephasingChannel` reduces to
computational-basis projective measurement `compBasisMeas`. -/
theorem costDephasingChannel_int_eq_compBasisMeas {X : Type*} [Fintype X] [DecidableEq X]
    (e : X → ℤ) (he : Function.Injective e) (ρ : Matrix X X ℂ) :
    costDephasingChannel (fun x ↦ (e x : ℝ)) ρ = compBasisMeas X ρ := by
  ext i j
  rw [costDephasingChannel_int_apply, compBasisMeas_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · have hij' : e i ≠ e j := fun h ↦ hij (he h)
    simp [hij, hij']

/-- Specialization of `costDephasingChannel` to the OFM kernel energy `K.energy` expressed in
terms of `unitaryChannel (ceProblemUnitaryMat K φ)`. -/
theorem costDephasingChannel_energy_eq_ceProblemUnitaryMat {m nLoc : ℕ}
    (K : OFMKernel m nLoc) (ρ : Matrix (Fin m → Fin nLoc) (Fin m → Fin nLoc) ℂ)
    (x y : Fin m → Fin nLoc) :
    (costDephasingChannel K.energy ρ) x y = ((2 * Real.pi : ℂ)⁻¹) *
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (unitaryChannel (ceProblemUnitaryMat K φ) ρ) x y := by
  rw [costDephasingChannel_apply]
  congr 1
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  rw [unitaryChannel_apply, ceProblemUnitaryMat_def]

/-- Trace preservation of the cost-basis dephasing channel for an OFM kernel energy. -/
theorem trace_costDephasingChannel_energy {m nLoc : ℕ} (K : OFMKernel m nLoc)
    (ρ : Matrix (Fin m → Fin nLoc) (Fin m → Fin nLoc) ℂ) :
    (costDephasingChannel K.energy ρ).trace = ρ.trace :=
  trace_costDephasingChannel K.energy ρ

/-- Diagonal preservation of the cost-basis dephasing channel for an OFM kernel energy. -/
theorem costDephasingChannel_energy_diag {m nLoc : ℕ} (K : OFMKernel m nLoc)
    (ρ : Matrix (Fin m → Fin nLoc) (Fin m → Fin nLoc) ℂ) (x : Fin m → Fin nLoc) :
    (costDephasingChannel K.energy ρ) x x = ρ x x :=
  costDephasingChannel_diag K.energy ρ x

/-- Computational-basis measurement statistics are invariant under `costDephasingChannel K.energy`.
-/
theorem measProbDist_costDephasingChannel_energy {m nLoc : ℕ} (K : OFMKernel m nLoc)
    (ρ : Matrix (Fin m → Fin nLoc) (Fin m → Fin nLoc) ℂ) :
    measProbDist (costDephasingChannel K.energy ρ) = measProbDist ρ := by
  ext x
  rw [measProbDist_apply, measProbDist_apply, costDephasingChannel_energy_diag]

/-- Hermiticity preservation of `costDephasingChannel K.energy`. -/
theorem isHermitian_costDephasingChannel_energy {m nLoc : ℕ} (K : OFMKernel m nLoc)
    {ρ : Matrix (Fin m → Fin nLoc) (Fin m → Fin nLoc) ℂ} (hρ : ρ.IsHermitian) :
    (costDephasingChannel K.energy ρ).IsHermitian :=
  isHermitian_costDephasingChannel K.energy hρ

/-- For an OFM kernel whose energy `K.energy` takes integer values `e x`, `costDephasingChannel`
annihilates coherences between distinct energy levels. -/
theorem costDephasingChannel_energy_int_apply {m nLoc : ℕ} (K : OFMKernel m nLoc)
    (e : (Fin m → Fin nLoc) → ℤ) (he : ∀ x, K.energy x = (e x : ℝ))
    (ρ : Matrix (Fin m → Fin nLoc) (Fin m → Fin nLoc) ℂ) (x y : Fin m → Fin nLoc) :
    (costDephasingChannel K.energy ρ) x y = if e x = e y then ρ x y else 0 := by
  have hfun : K.energy = fun z ↦ (e z : ℝ) := funext he
  rw [hfun]
  exact costDephasingChannel_int_apply e ρ x y

/-- For an OFM kernel with injective integer energy spectrum `e`, `costDephasingChannel K.energy`
equals computational-basis projective measurement. -/
theorem costDephasingChannel_energy_int_eq_compBasisMeas {m nLoc : ℕ} (K : OFMKernel m nLoc)
    (e : (Fin m → Fin nLoc) → ℤ) (he : ∀ x, K.energy x = (e x : ℝ))
    (hinj : Function.Injective e)
    (ρ : Matrix (Fin m → Fin nLoc) (Fin m → Fin nLoc) ℂ) :
    costDephasingChannel K.energy ρ = compBasisMeas (Fin m → Fin nLoc) ρ := by
  have hfun : K.energy = fun z ↦ (e z : ℝ) := funext he
  rw [hfun]
  exact costDephasingChannel_int_eq_compBasisMeas e hinj ρ

end DephasingChannel

/-! ### Section 2: Mixer Transition Matrix Properties -/

section MixerProperties

/-- Local single-block mixer transition matrix `M_β^{(loc)}(i | j) = |⟨i | exp(-i β H̃_XY) | j⟩|²`
on `Fin nLoc`. -/
noncomputable def localMixerTransitionMat (nLoc : ℕ) (β : ℝ) :
    Matrix (Fin nLoc) (Fin nLoc) ℝ :=
  Matrix.of fun i j ↦ ‖blockXYMixerUnitary nLoc β i j‖ ^ 2

/-- Definitional unfolding of `localMixerTransitionMat`. -/
lemma localMixerTransitionMat_def (nLoc : ℕ) (β : ℝ) :
    localMixerTransitionMat nLoc β = Matrix.of fun i j ↦ ‖blockXYMixerUnitary nLoc β i j‖ ^ 2 := by
  rfl

/-- Entrywise evaluation of `localMixerTransitionMat`. -/
@[simp]
lemma localMixerTransitionMat_apply (nLoc : ℕ) (β : ℝ) (i j : Fin nLoc) :
    localMixerTransitionMat nLoc β i j = ‖blockXYMixerUnitary nLoc β i j‖ ^ 2 := by
  rfl

/-- Each single-block mixer transition matrix `localMixerTransitionMat nLoc β` is doubly
stochastic. -/
theorem localMixerTransitionMat_mem_doublyStochastic (nLoc : ℕ) (β : ℝ) :
    localMixerTransitionMat nLoc β ∈ doublyStochastic ℝ (Fin nLoc) := by
  rw [localMixerTransitionMat_def]
  exact Matrix.of_norm_sq_mem_doublyStochastic (blockXYMixerUnitary_mem_unitaryGroup nLoc β)

/-- Every entry of `localMixerTransitionMat nLoc β` is nonnegative. -/
theorem localMixerTransitionMat_nonneg (nLoc : ℕ) (β : ℝ) (i j : Fin nLoc) :
    0 ≤ localMixerTransitionMat nLoc β i j :=
  nonneg_of_mem_doublyStochastic (localMixerTransitionMat_mem_doublyStochastic nLoc β)

/-- Every row of `localMixerTransitionMat nLoc β` sums to `1`. -/
theorem sum_row_localMixerTransitionMat (nLoc : ℕ) (β : ℝ) (i : Fin nLoc) :
    ∑ j : Fin nLoc, localMixerTransitionMat nLoc β i j = 1 :=
  sum_row_of_mem_doublyStochastic (localMixerTransitionMat_mem_doublyStochastic nLoc β) i

/-- Every column of `localMixerTransitionMat nLoc β` sums to `1`. -/
theorem sum_col_localMixerTransitionMat (nLoc : ℕ) (β : ℝ) (j : Fin nLoc) :
    ∑ i : Fin nLoc, localMixerTransitionMat nLoc β i j = 1 :=
  sum_col_of_mem_doublyStochastic (localMixerTransitionMat_mem_doublyStochastic nLoc β) j

/-- The full CE--QAOA mixer transition matrix `mixerTransitionMat m nLoc β` is doubly stochastic.
-/
theorem mixerTransitionMat_mem_doublyStochastic (m nLoc : ℕ) (β : ℝ) :
    mixerTransitionMat m nLoc β ∈ doublyStochastic ℝ (Fin m → Fin nLoc) := by
  have hM : mixerTransitionMat m nLoc β =
      Matrix.of fun z y ↦ ‖ceMixerUnitaryMat m nLoc β z y‖ ^ 2 := by
    ext z y
    rw [mixerTransitionMat_apply, Matrix.of_apply]
  rw [hM]
  exact Matrix.of_norm_sq_mem_doublyStochastic (ceMixerUnitaryMat_mem_unitaryGroup m nLoc β)

/-- Every entry of `mixerTransitionMat m nLoc β` is nonnegative. -/
theorem mixerTransitionMat_nonneg (m nLoc : ℕ) (β : ℝ) (z y : Fin m → Fin nLoc) :
    0 ≤ mixerTransitionMat m nLoc β z y :=
  nonneg_of_mem_doublyStochastic (mixerTransitionMat_mem_doublyStochastic m nLoc β)

/-- Every row of `mixerTransitionMat m nLoc β` sums to `1`. -/
theorem sum_row_mixerTransitionMat (m nLoc : ℕ) (β : ℝ) (z : Fin m → Fin nLoc) :
    ∑ y : Fin m → Fin nLoc, mixerTransitionMat m nLoc β z y = 1 :=
  sum_row_of_mem_doublyStochastic (mixerTransitionMat_mem_doublyStochastic m nLoc β) z

/-- Every column of `mixerTransitionMat m nLoc β` sums to `1`. -/
theorem sum_col_mixerTransitionMat (m nLoc : ℕ) (β : ℝ) (y : Fin m → Fin nLoc) :
    ∑ z : Fin m → Fin nLoc, mixerTransitionMat m nLoc β z y = 1 :=
  sum_col_of_mem_doublyStochastic (mixerTransitionMat_mem_doublyStochastic m nLoc β) y

/-- The mixer transition matrix preserves every constant vector. -/
theorem mixerTransitionMat_mulVec_const (m nLoc : ℕ) (β c : ℝ) :
    mixerTransitionMat m nLoc β *ᵥ (fun _ ↦ c) = fun _ ↦ c := by
  ext z
  simp only [Matrix.mulVec, dotProduct, mul_comm _ c, ← Finset.mul_sum,
    sum_row_mixerTransitionMat, mul_one]

/-- The mixer transition matrix preserves the uniform word distribution `1 / nLoc ^ m`. -/
theorem mixerTransitionMat_mulVec_uniform (m nLoc : ℕ) (β : ℝ) :
    mixerTransitionMat m nLoc β *ᵥ (fun _ ↦ ((nLoc : ℝ) ^ m)⁻¹) =
      fun _ ↦ ((nLoc : ℝ) ^ m)⁻¹ :=
  mixerTransitionMat_mulVec_const m nLoc β ((nLoc : ℝ) ^ m)⁻¹

/-- Tensor-product factorization of `mixerTransitionMat` into local block transition matrices. -/
theorem mixerTransitionMat_eq_prod_local (m nLoc : ℕ) (β : ℝ) (z y : Fin m → Fin nLoc) :
    mixerTransitionMat m nLoc β z y = ∏ b : Fin m, localMixerTransitionMat nLoc β (z b) (y b) := by
  rw [mixerTransitionMat_apply, ceMixerUnitaryMat_apply, norm_prod, ← Finset.prod_pow]
  rfl

/-- At angle `β = 0`, the single-block mixer unitary is the identity matrix. -/
theorem blockXYMixerUnitary_zero (nLoc : ℕ) : blockXYMixerUnitary nLoc 0 = 1 := by
  rw [blockXYMixerUnitary_def, Complex.ofReal_zero, mul_zero, neg_zero, zero_smul,
    NormedSpace.exp_zero]

/-- At angle `β = 0`, the local mixer transition matrix is the identity matrix. -/
theorem localMixerTransitionMat_zero (nLoc : ℕ) : localMixerTransitionMat nLoc 0 = 1 := by
  ext i j
  rw [localMixerTransitionMat_apply, blockXYMixerUnitary_zero, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- At angle `β = 0`, the total CE--QAOA mixer unitary is the identity matrix. -/
theorem ceMixerUnitaryMat_zero (m nLoc : ℕ) : ceMixerUnitaryMat m nLoc 0 = 1 := by
  ext z y
  rw [ceMixerUnitaryMat_apply, blockXYMixerUnitary_zero, Matrix.one_apply]
  by_cases hzy : z = y
  · subst hzy
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hzy]
    obtain ⟨b, hb⟩ : ∃ b : Fin m, z b ≠ y b := by
      by_contra h
      push Not at h
      exact hzy (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb])

/-- At angle `β = 0`, the mixer transition matrix is the identity matrix. -/
theorem mixerTransitionMat_zero (m nLoc : ℕ) : mixerTransitionMat m nLoc 0 = 1 := by
  ext z y
  rw [mixerTransitionMat_apply, ceMixerUnitaryMat_zero, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

end MixerProperties

/-! ### Section 3: Mixer Envelope Probability Distribution -/

section MixerEnvelopeProb

/-- Initial diagonal probability distribution `v^(0)(x) = |⟨x | s_0⟩|² = ‖ofmInitialVec m nLoc x‖²`
on word space `Fin m → Fin nLoc`. -/
noncomputable def ofmInitialProbVec (m nLoc : ℕ) : (Fin m → Fin nLoc) → ℝ :=
  fun x ↦ ‖ofmInitialVec m nLoc x‖ ^ 2

/-- Definitional unfolding of `ofmInitialProbVec`. -/
lemma ofmInitialProbVec_def (m nLoc : ℕ) :
    ofmInitialProbVec m nLoc = fun x ↦ ‖ofmInitialVec m nLoc x‖ ^ 2 := by
  rfl

/-- Entrywise evaluation of `ofmInitialProbVec`. -/
@[simp]
lemma ofmInitialProbVec_apply (m nLoc : ℕ) (x : Fin m → Fin nLoc) :
    ofmInitialProbVec m nLoc x = ‖ofmInitialVec m nLoc x‖ ^ 2 := by
  rfl

/-- Closed-form value `ofmInitialProbVec m nLoc x = (nLoc ^ m)⁻¹`. -/
theorem ofmInitialProbVec_eq_inv_pow (m nLoc : ℕ) (x : Fin m → Fin nLoc) :
    ofmInitialProbVec m nLoc x = ((nLoc : ℝ) ^ m)⁻¹ := by
  rw [ofmInitialProbVec_apply, ofmInitialVec_apply, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, inv_pow, Real.sq_sqrt (by positivity)]

/-- For `0 < nLoc`, `ofmInitialProbVec m nLoc` is a probability distribution on `Fin m → Fin nLoc`.
-/
theorem isProbDist_ofmInitialProbVec {m nLoc : ℕ} (hn : 0 < nLoc) :
    ProbabilityTheory.IsProbDist (ofmInitialProbVec m nLoc) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun x ↦ sq_nonneg _, ?_⟩
  simp_rw [ofmInitialProbVec_eq_inv_pow]
  have hpow : (0 : ℝ) < (nLoc : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr hn) m
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]
  exact mul_inv_cancel₀ hpow.ne'

/-- Starting from the uniform initial probability distribution `ofmInitialProbVec m nLoc`, every
iterated mixer envelope remains equal to `ofmInitialProbVec m nLoc`. -/
theorem mixerEnvelope_ofmInitialProbVec {m nLoc p : ℕ} (β : Fin p → ℝ) :
    mixerEnvelope (ofmInitialProbVec m nLoc) β = ofmInitialProbVec m nLoc := by
  induction p with
  | zero => rw [mixerEnvelope_zero]
  | succ p ih =>
    rw [mixerEnvelope_succ, ih]
    have hfun : ofmInitialProbVec m nLoc = fun _ ↦ ((nLoc : ℝ) ^ m)⁻¹ :=
      funext (ofmInitialProbVec_eq_inv_pow m nLoc)
    rw [hfun]
    exact mixerTransitionMat_mulVec_uniform m nLoc (β (Fin.last p))

/-- For the uniform initial distribution `ofmInitialProbVec m nLoc`, the optimal-set
mixer-envelope weight reduces to `|ΩStar| * (nLoc ^ m)⁻¹`. -/
theorem optEnvelopeWeight_ofmInitialProbVec {m nLoc p : ℕ}
    (ΩStar : Finset (Fin m → Fin nLoc)) (β : Fin p → ℝ) :
    optEnvelopeWeight ΩStar (ofmInitialProbVec m nLoc) β =
      (ΩStar.card : ℝ) * ((nLoc : ℝ) ^ m)⁻¹ := by
  rw [optEnvelopeWeight_def, mixerEnvelope_ofmInitialProbVec]
  simp_rw [ofmInitialProbVec_eq_inv_pow, Finset.sum_const, nsmul_eq_mul]

/-- Multiplication by any doubly stochastic matrix preserves finite probability distributions. -/
theorem isProbDist_mulVec_of_mem_doublyStochastic {X : Type*} [Fintype X] [DecidableEq X]
    {M : Matrix X X ℝ} (hM : M ∈ doublyStochastic ℝ X) {v : X → ℝ}
    (hv : ProbabilityTheory.IsProbDist v) :
    ProbabilityTheory.IsProbDist (M *ᵥ v) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun z ↦ ?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun y _ ↦
      mul_nonneg (nonneg_of_mem_doublyStochastic hM) (hv.nonneg y)
  · rw [sum_mulVec_of_mem_doublyStochastic hM, hv.sum_eq_one]

/-- Every mixer envelope `mixerEnvelope v₀ β` generated from a probability distribution `v₀` is a
probability distribution. -/
theorem isProbDist_mixerEnvelope {m nLoc p : ℕ} {v₀ : (Fin m → Fin nLoc) → ℝ}
    (hv₀ : ProbabilityTheory.IsProbDist v₀) (β : Fin p → ℝ) :
    ProbabilityTheory.IsProbDist (mixerEnvelope v₀ β) := by
  induction p with
  | zero =>
    rw [mixerEnvelope_zero]
    exact hv₀
  | succ p ih =>
    rw [mixerEnvelope_succ]
    exact isProbDist_mulVec_of_mem_doublyStochastic
      (mixerTransitionMat_mem_doublyStochastic m nLoc (β (Fin.last p)))
      (ih (fun i ↦ β i.castSucc))

/-- Pointwise nonnegativity of `mixerEnvelope v₀ β` when `v₀` is a probability distribution. -/
theorem mixerEnvelope_nonneg {m nLoc p : ℕ} {v₀ : (Fin m → Fin nLoc) → ℝ}
    (hv₀ : ProbabilityTheory.IsProbDist v₀) (β : Fin p → ℝ) (z : Fin m → Fin nLoc) :
    0 ≤ mixerEnvelope v₀ β z :=
  (isProbDist_mixerEnvelope hv₀ β).nonneg z

/-- Total mass of `mixerEnvelope v₀ β` equals `1` when `v₀` is a probability distribution. -/
theorem sum_mixerEnvelope_eq_one {m nLoc p : ℕ} {v₀ : (Fin m → Fin nLoc) → ℝ}
    (hv₀ : ProbabilityTheory.IsProbDist v₀) (β : Fin p → ℝ) :
    ∑ z : Fin m → Fin nLoc, mixerEnvelope v₀ β z = 1 :=
  (isProbDist_mixerEnvelope hv₀ β).sum_eq_one

end MixerEnvelopeProb

/-! ### Section 4: Wrapped Phase Gap and Fejér Kernel Bounds -/

section PhaseGapAndFejer

/-- The circle distance `torusDist φ ψ` is nonnegative. -/
theorem torusDist_nonneg (φ ψ : ℝ) : 0 ≤ torusDist φ ψ := by
  rw [torusDist_def]
  exact mul_nonneg (norm_nonneg _) (by positivity)

/-- The circle distance `torusDist φ ψ` is at most `π`. -/
theorem torusDist_le_pi (φ ψ : ℝ) : torusDist φ ψ ≤ Real.pi := by
  rw [torusDist_def]
  have hnorm : ‖(((φ - ψ) / (2 * Real.pi) : ℝ) : UnitAddCircle)‖ ≤ 1 / 2 := by
    simpa [abs_one] using AddCircle.norm_le_half_period (p := (1 : ℝ)) one_ne_zero
      (x := (((φ - ψ) / (2 * Real.pi) : ℝ) : UnitAddCircle))
  calc
    ‖(((φ - ψ) / (2 * Real.pi) : ℝ) : UnitAddCircle)‖ * (2 * Real.pi)
      ≤ (1 / 2) * (2 * Real.pi) := mul_le_mul_of_nonneg_right hnorm (by positivity)
    _ = Real.pi := by ring

/-- The circle distance from any angle to itself vanishes. -/
theorem torusDist_self (φ : ℝ) : torusDist φ φ = 0 := by
  simp [torusDist_def]

/-- The circle distance is symmetric in its two arguments. -/
theorem torusDist_symm (φ ψ : ℝ) : torusDist φ ψ = torusDist ψ φ := by
  rw [torusDist_def, torusDist_def]
  have hneg : ((ψ - φ) / (2 * Real.pi) : ℝ) = -((φ - ψ) / (2 * Real.pi)) := by ring
  rw [hneg, AddCircle.coe_neg, norm_neg]

/-- Shifting the second argument of `torusDist` to `0` preserves distance. -/
theorem torusDist_sub_zero (φ ψ : ℝ) : torusDist (φ - ψ) 0 = torusDist φ ψ := by
  simp [torusDist_def]

/-- Two real angles have zero circle distance if and only if they differ by an integer multiple of
`2π`. -/
theorem torusDist_eq_zero_iff (φ ψ : ℝ) :
    torusDist φ ψ = 0 ↔ ∃ k : ℤ, φ - ψ = (k : ℝ) * (2 * Real.pi) := by
  rw [torusDist_def]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [mul_eq_zero, or_iff_left hpi, norm_eq_zero, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hk' : (k : ℝ) = (φ - ψ) / (2 * Real.pi) := by simpa [zsmul_eq_mul] using hk
    rw [hk', div_mul_cancel₀ _ hpi]
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    simp only [zsmul_eq_mul, mul_one, hk, mul_div_cancel_right₀ _ hpi]

/-- When `|φ - ψ| ≤ π`, the circle distance `torusDist φ ψ` equals `|φ - ψ|`. -/
theorem torusDist_eq_abs_of_abs_le_pi {φ ψ : ℝ} (h : |φ - ψ| ≤ Real.pi) :
    torusDist φ ψ = |φ - ψ| := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hle : |(φ - ψ) / (2 * Real.pi)| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_div, abs_of_pos hpi, abs_one]
    exact (div_le_div_iff₀ hpi zero_lt_two).mpr (by linarith)
  have hnorm : ‖(((φ - ψ) / (2 * Real.pi) : ℝ) : UnitAddCircle)‖ = |(φ - ψ) / (2 * Real.pi)| :=
    (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr hle
  rw [torusDist_def, hnorm, abs_div, abs_of_pos hpi, div_mul_cancel₀ _ hpi.ne']

/-- The wrapped phase gap is always nonnegative. -/
theorem wrappedPhaseGap_nonneg {X : Type*} [Fintype X] [DecidableEq X]
    (ΩStar : Finset X) (γ : ℝ) (E : X → ℝ) (EStar : ℝ) :
    0 ≤ wrappedPhaseGap ΩStar γ E EStar := by
  rw [wrappedPhaseGap_def]
  split_ifs with h
  · exact Finset.le_inf' h _ fun y _ ↦ torusDist_nonneg _ _
  · exact Real.pi_pos.le

/-- The wrapped phase gap is always at most `π`. -/
theorem wrappedPhaseGap_le_pi {X : Type*} [Fintype X] [DecidableEq X]
    (ΩStar : Finset X) (γ : ℝ) (E : X → ℝ) (EStar : ℝ) :
    wrappedPhaseGap ΩStar γ E EStar ≤ Real.pi := by
  rw [wrappedPhaseGap_def]
  split_ifs with h
  · obtain ⟨y, hy⟩ := h
    exact (Finset.inf'_le _ hy).trans (torusDist_le_pi _ _)
  · exact le_rfl

/-- For every suboptimal element `y ∉ ΩStar`, `wrappedPhaseGap` is bounded above by the circle
distance `torusDist (γ * E y) (γ * EStar)`. -/
theorem wrappedPhaseGap_le_torusDist {X : Type*} [Fintype X] [DecidableEq X]
    (ΩStar : Finset X) (γ : ℝ) (E : X → ℝ) (EStar : ℝ) {y : X} (hy : y ∉ ΩStar) :
    wrappedPhaseGap ΩStar γ E EStar ≤ torusDist (γ * E y) (γ * EStar) := by
  have hy' : y ∈ Finset.univ \ ΩStar := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
  have hne : (Finset.univ \ ΩStar).Nonempty := ⟨y, hy'⟩
  rw [wrappedPhaseGap_def, dite_eq_left hne]
  exact Finset.inf'_le _ hy'

/-- When every element lies in `ΩStar`, the wrapped phase gap takes the default value `π`. -/
theorem wrappedPhaseGap_eq_pi_of_not_nonempty {X : Type*} [Fintype X] [DecidableEq X]
    (ΩStar : Finset X) (γ : ℝ) (E : X → ℝ) (EStar : ℝ)
    (h : ¬ (Finset.univ \ ΩStar).Nonempty) :
    wrappedPhaseGap ΩStar γ E EStar = Real.pi := by
  rw [wrappedPhaseGap_def, dite_eq_right h]

/-- Explicit integer-spectrum lower bound on `wrappedPhaseGap`: if `e : X → ℤ` avoids `eStar`
outside `ΩStar` and `|e y - eStar| ≤ B` with `1 ≤ B`, then `γ = π / B` yields
`π / B ≤ wrappedPhaseGap ΩStar γ e eStar` (and hence `0 < wrappedPhaseGap`). -/
theorem wrappedPhaseGap_int_ge {X : Type*} [Fintype X] [DecidableEq X]
    (ΩStar : Finset X) (e : X → ℤ) (eStar B : ℤ) (hB : 1 ≤ B)
    (hsep : ∀ y ∉ ΩStar, e y ≠ eStar) (hbd : ∀ y, |e y - eStar| ≤ B) :
    Real.pi / (B : ℝ) ≤
      wrappedPhaseGap ΩStar (Real.pi / (B : ℝ)) (fun x ↦ (e x : ℝ)) (eStar : ℝ) := by
  have hBR : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hBpos : (0 : ℝ) < (B : ℝ) := by linarith
  rw [wrappedPhaseGap_def]
  split_ifs with hne
  · refine Finset.le_inf' hne _ fun y hy ↦ ?_
    have hy' : y ∉ ΩStar := (Finset.mem_sdiff.mp hy).2
    have hdiff_ne : e y - eStar ≠ 0 := sub_ne_zero.mpr (hsep y hy')
    have hone : (1 : ℤ) ≤ |e y - eStar| := Int.one_le_abs hdiff_ne
    have hleB : (|e y - eStar| : ℝ) ≤ (B : ℝ) := by exact_mod_cast hbd y
    have hge1 : (1 : ℝ) ≤ (|e y - eStar| : ℝ) := by exact_mod_cast hone
    have habs :
        |(Real.pi / (B : ℝ)) * (e y : ℝ) - (Real.pi / (B : ℝ)) * (eStar : ℝ)| =
          (Real.pi / (B : ℝ)) * (|e y - eStar| : ℝ) := by
      have hfac :
          (Real.pi / (B : ℝ)) * (e y : ℝ) - (Real.pi / (B : ℝ)) * (eStar : ℝ) =
            (Real.pi / (B : ℝ)) * ((e y - eStar : ℤ) : ℝ) := by
        push_cast
        ring
      rw [hfac, abs_mul, abs_of_pos (div_pos Real.pi_pos hBpos)]
      congr 2
      push_cast
      rfl
    have hlepi :
        |(Real.pi / (B : ℝ)) * (e y : ℝ) - (Real.pi / (B : ℝ)) * (eStar : ℝ)| ≤ Real.pi := by
      rw [habs]
      calc
        (Real.pi / (B : ℝ)) * (|e y - eStar| : ℝ)
          ≤ (Real.pi / (B : ℝ)) * (B : ℝ) := mul_le_mul_of_nonneg_left hleB (by positivity)
        _ = Real.pi := div_mul_cancel₀ _ hBpos.ne'
    rw [torusDist_eq_abs_of_abs_le_pi hlepi, habs]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hge1 (div_nonneg Real.pi_pos.le hBpos.le)
  · exact div_le_self Real.pi_pos.le hBR

/-- For integer spectra separated outside `ΩStar` with bound `|e y - eStar| ≤ B` (`1 ≤ B`),
the choice `γ = π / B` achieves strictly positive wrapped phase gap. -/
theorem wrappedPhaseGap_pos_int {X : Type*} [Fintype X] [DecidableEq X]
    (ΩStar : Finset X) (e : X → ℤ) (eStar B : ℤ) (hB : 1 ≤ B)
    (hsep : ∀ y ∉ ΩStar, e y ≠ eStar) (hbd : ∀ y, |e y - eStar| ≤ B) :
    0 < wrappedPhaseGap ΩStar (Real.pi / (B : ℝ)) (fun x ↦ (e x : ℝ)) (eStar : ℝ) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hB)
  exact lt_of_lt_of_le (div_pos Real.pi_pos hBpos)
    (wrappedPhaseGap_int_ge ΩStar e eStar B hB hsep hbd)

/-- For any spectrum `E : X → ℝ` avoiding `EStar` outside `ΩStar`, the set of cost angles `γ`
where `wrappedPhaseGap ΩStar γ E EStar = 0` is countable. -/
theorem countable_wrappedPhaseGap_eq_zero {X : Type*} [Fintype X] [DecidableEq X]
    (ΩStar : Finset X) (E : X → ℝ) (EStar : ℝ) (hsep : ∀ y ∉ ΩStar, E y ≠ EStar) :
    {γ : ℝ | wrappedPhaseGap ΩStar γ E EStar = 0}.Countable := by
  have hsub :
      {γ : ℝ | wrappedPhaseGap ΩStar γ E EStar = 0} ⊆
        ⋃ y ∈ (Finset.univ \ ΩStar),
          Set.range (fun k : ℤ ↦ (k : ℝ) * (2 * Real.pi) / (E y - EStar)) := by
    intro γ hγ
    simp only [Set.mem_ofPred_eq] at hγ
    by_cases hne : (Finset.univ \ ΩStar).Nonempty
    · rw [wrappedPhaseGap_def, dite_eq_left hne] at hγ
      obtain ⟨y, hy, hymin⟩ := (Finset.univ \ ΩStar).exists_mem_eq_inf' hne
        (fun y ↦ torusDist (γ * E y) (γ * EStar))
      have hzero : torusDist (γ * E y) (γ * EStar) = 0 := hymin.symm.trans hγ
      obtain ⟨k, hk⟩ := (torusDist_eq_zero_iff (γ * E y) (γ * EStar)).mp hzero
      have hdiff : E y - EStar ≠ 0 := sub_ne_zero.mpr (hsep y (Finset.mem_sdiff.mp hy).2)
      refine Set.mem_biUnion hy ⟨k, ?_⟩
      have hmul : γ * (E y - EStar) = (k : ℝ) * (2 * Real.pi) := by linarith
      exact ((eq_div_iff hdiff).mpr hmul).symm
    · rw [wrappedPhaseGap_eq_pi_of_not_nonempty _ _ _ _ hne] at hγ
      exact absurd hγ Real.pi_ne_zero
  refine Set.Countable.mono hsub ?_
  exact (Finset.univ \ ΩStar).countable_toSet.biUnion fun _ _ ↦ Set.countable_range _

/-- For any spectrum `E : X → ℝ` avoiding `EStar` outside `ΩStar`, the set of angles `γ` with
zero wrapped phase gap has Lebesgue measure zero. -/
theorem volume_wrappedPhaseGap_eq_zero {X : Type*} [Fintype X] [DecidableEq X]
    (ΩStar : Finset X) (E : X → ℝ) (EStar : ℝ) (hsep : ∀ y ∉ ΩStar, E y ≠ EStar) :
    MeasureTheory.volume {γ : ℝ | wrappedPhaseGap ΩStar γ E EStar = 0} = 0 :=
  (countable_wrappedPhaseGap_eq_zero ΩStar E EStar hsep).measure_zero _

/-- For any spectrum `E : X → ℝ` avoiding `EStar` outside `ΩStar`, every sufficiently small
positive angle `γ` yields a strictly positive wrapped phase gap. -/
theorem exists_pos_wrappedPhaseGap_of_small {X : Type*} [Fintype X] [DecidableEq X]
    (ΩStar : Finset X) (E : X → ℝ) (EStar : ℝ) (hsep : ∀ y ∉ ΩStar, E y ≠ EStar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → 0 < wrappedPhaseGap ΩStar γ E EStar := by
  by_cases hne : (Finset.univ \ ΩStar).Nonempty
  · let M : ℝ := (Finset.univ \ ΩStar).sup' hne fun y ↦ |E y - EStar|
    have ⟨y₀, hy₀⟩ := hne
    have hy₀_pos : 0 < |E y₀ - EStar| :=
      abs_pos.mpr (sub_ne_zero.mpr (hsep y₀ (Finset.mem_sdiff.mp hy₀).2))
    have hMpos : 0 < M := lt_of_lt_of_le hy₀_pos (Finset.le_sup' (fun y ↦ |E y - EStar|) hy₀)
    refine ⟨Real.pi / M, div_pos Real.pi_pos hMpos, fun γ hγ0 hγM ↦ ?_⟩
    rw [wrappedPhaseGap_def, dite_eq_left hne]
    refine (Finset.lt_inf'_iff hne).mpr fun y hy ↦ ?_
    have hy_pos : 0 < |E y - EStar| :=
      abs_pos.mpr (sub_ne_zero.mpr (hsep y (Finset.mem_sdiff.mp hy).2))
    have hy_le : |E y - EStar| ≤ M := Finset.le_sup' (fun y ↦ |E y - EStar|) hy
    have hlepi : |γ * E y - γ * EStar| ≤ Real.pi := by
      have hfac : γ * E y - γ * EStar = γ * (E y - EStar) := by ring
      rw [hfac, abs_mul, abs_of_pos hγ0]
      calc
        γ * |E y - EStar| ≤ (Real.pi / M) * M := mul_le_mul hγM hy_le (abs_nonneg _) (by positivity)
        _ = Real.pi := div_mul_cancel₀ _ hMpos.ne'
    rw [torusDist_eq_abs_of_abs_le_pi hlepi]
    have hfac : γ * E y - γ * EStar = γ * (E y - EStar) := by ring
    rw [hfac, abs_mul, abs_of_pos hγ0]
    exact mul_pos hγ0 hy_pos
  · refine ⟨1, zero_lt_one, fun γ _ _ ↦ ?_⟩
    rw [wrappedPhaseGap_eq_pi_of_not_nonempty _ _ _ _ hne]
    exact Real.pi_pos

/-- At the origin `ϑ = 0`, the paper Fejér kernel evaluates to `p + 1`. -/
theorem paperFejer_zero (p : ℕ) : paperFejer p 0 = (p + 1 : ℝ) := by
  rw [paperFejer_def, zero_div, AddCircle.coe_zero, PaperLib.AddCircle.fejerKernel_zero_right]
  push_cast
  ring

/-- The paper Fejér kernel is everywhere nonnegative. -/
theorem paperFejer_nonneg (p : ℕ) (ϑ : ℝ) : 0 ≤ paperFejer p ϑ := by
  rw [paperFejer_def]
  exact PaperLib.AddCircle.fejerKernel_nonneg _ _

/-- Uniform upper bound `paperFejer p ϑ ≤ p + 1`. -/
theorem paperFejer_le (p : ℕ) (ϑ : ℝ) : paperFejer p ϑ ≤ (p + 1 : ℝ) := by
  rw [paperFejer_def]
  have hle := PaperLib.AddCircle.fejerKernel_le (p + 1) ((ϑ / (2 * Real.pi) : ℝ) : UnitAddCircle)
  exact_mod_cast hle

/-- Complex exponential-sum representation `F_p(ϑ) = (p + 1)⁻¹ |∑_{r=0}^p exp(i r ϑ)|²`. -/
theorem paperFejer_eq_sum_exp (p : ℕ) (ϑ : ℝ) :
    paperFejer p ϑ = (p + 1 : ℝ)⁻¹ *
      ‖∑ r ∈ Finset.range (p + 1), Complex.exp (Complex.I * (r : ℂ) * (ϑ : ℂ))‖ ^ 2 := by
  rw [paperFejer_def, PaperLib.AddCircle.fejerKernel_def]
  have hterm : ∀ r : ℕ,
      (fourier (T := (1 : ℝ)) (r : ℤ)
        ((ϑ / (2 * Real.pi) : ℝ) : UnitAddCircle) : ℂ) =
        Complex.exp (Complex.I * (r : ℂ) * (ϑ : ℂ)) := by
    intro r
    rw [fourier_coe_apply]
    congr 1
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    push_cast
    field_simp [hpi]
  have hsum :
      (∑ r ∈ Finset.range (p + 1),
        (fourier (T := (1 : ℝ)) (r : ℤ)
          ((ϑ / (2 * Real.pi) : ℝ) : UnitAddCircle) : ℂ)) =
        ∑ r ∈ Finset.range (p + 1), Complex.exp (Complex.I * (r : ℂ) * (ϑ : ℂ)) :=
    Finset.sum_congr rfl fun r _ ↦ hterm r
  rw [hsum]
  push_cast
  rfl

/-- Sine-ratio closed form `F_p(ϑ) = (p + 1)⁻¹ (sin((p + 1)ϑ / 2) / sin(ϑ / 2))²` whenever
`sin(ϑ / 2) ≠ 0`. -/
theorem paperFejer_eq_sin_div (p : ℕ) {ϑ : ℝ} (hsin : Real.sin (ϑ / 2) ≠ 0) :
    paperFejer p ϑ =
      ((p + 1 : ℝ)⁻¹) * (Real.sin ((p + 1 : ℝ) * ϑ / 2) / Real.sin (ϑ / 2)) ^ 2 := by
  have ht1 : Real.pi * (ϑ / (2 * Real.pi)) = ϑ / 2 := by
    field_simp [Real.pi_ne_zero]
  have ht2 : ((p + 1 : ℕ) : ℝ) * Real.pi * (ϑ / (2 * Real.pi)) = (p + 1 : ℝ) * ϑ / 2 := by
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [paperFejer_def,
    PaperLib.AddCircle.fejerKernel_coe_of_sin_ne_zero (Nat.succ_pos p) (ht1 ▸ hsin), ht1, ht2]
  push_cast
  rw [div_eq_inv_mul]

/-- Whenever `torusDist ϑ 0 = 0`, the paper Fejér kernel attains its peak value `p + 1`. -/
theorem paperFejer_eq_of_torusDist_zero (p : ℕ) {ϑ : ℝ} (h : torusDist ϑ 0 = 0) :
    paperFejer p ϑ = (p + 1 : ℝ) := by
  rw [torusDist_def, sub_zero] at h
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hcoe : ((ϑ / (2 * Real.pi) : ℝ) : UnitAddCircle) = 0 :=
    norm_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hpi)
  rw [paperFejer_def, hcoe, PaperLib.AddCircle.fejerKernel_zero_right]
  push_cast
  ring

/-- Whenever `torusDist φ ψ = 0`, `paperFejer p (φ - ψ)` attains its peak value `p + 1`. -/
theorem paperFejer_sub_eq_of_torusDist_zero (p : ℕ) {φ ψ : ℝ} (h : torusDist φ ψ = 0) :
    paperFejer p (φ - ψ) = (p + 1 : ℝ) :=
  paperFejer_eq_of_torusDist_zero p ((torusDist_sub_zero φ ψ).trans h)

/-- Off-peak Fejér bound (`F_p(ϑ) ≤ ((p + 1) sin²(δ / 2))⁻¹`) whenever `0 < δ ≤ torusDist ϑ 0`.
-/
theorem paperFejer_le_fejerOffPeakBound (p : ℕ) {δ ϑ : ℝ} (hδ : 0 < δ)
    (hϑ : δ ≤ torusDist ϑ 0) :
    0 < Real.sin (δ / 2) ∧ paperFejer p ϑ ≤ fejerOffPeakBound p δ := by
  have hδpi : δ ≤ Real.pi := hϑ.trans (torusDist_le_pi ϑ 0)
  have hsin_pos : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hδ) (by linarith [Real.pi_pos])
  refine ⟨hsin_pos, ?_⟩
  set x : UnitAddCircle := ((ϑ / (2 * Real.pi) : ℝ) : UnitAddCircle)
  set y := AddCircle.equivIoc (1 : ℝ) (-1 / 2) x
  set t : ℝ := y.1
  have ht_coe : (t : UnitAddCircle) = x :=
    AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := -1 / 2) (y := x)
  have ht_mem : t ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := y.2
  have ht_abs : |t| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_one, abs_le]
    exact ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
  have hnorm : ‖x‖ = |t| := by
    rw [← ht_coe, (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr ht_abs]
  have hdist : torusDist ϑ 0 = 2 * Real.pi * |t| := by
    rw [torusDist_def, sub_zero]
    change ‖x‖ * (2 * Real.pi) = 2 * Real.pi * |t|
    rw [hnorm, mul_comm]
  have harg_le : δ / 2 ≤ Real.pi * |t| := by linarith
  have harg_pi2 : Real.pi * |t| ≤ Real.pi / 2 := by
    have hle : |t| ≤ 1 / 2 := by simpa using ht_abs
    linarith [mul_le_mul_of_nonneg_left hle Real.pi_pos.le]
  have hsin_le : Real.sin (δ / 2) ≤ Real.sin (Real.pi * |t|) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) harg_pi2 harg_le
  have hsin_sq : Real.sin (δ / 2) ^ 2 ≤ Real.sin (Real.pi * t) ^ 2 := by
    have hsq_abs : Real.sin (Real.pi * |t|) ^ 2 = Real.sin (Real.pi * t) ^ 2 := by
      rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]
      · rw [h, mul_neg, Real.sin_neg, neg_sq]
    rw [← hsq_abs]
    exact pow_le_pow_left₀ hsin_pos.le hsin_le 2
  have hden_pos : 0 < (p + 1 : ℝ) * Real.sin (δ / 2) ^ 2 := by positivity
  rw [fejerOffPeakBound_def, ← one_div, le_div_iff₀' hden_pos]
  calc
    (p + 1 : ℝ) * Real.sin (δ / 2) ^ 2 * paperFejer p ϑ
      ≤ (p + 1 : ℝ) * Real.sin (Real.pi * t) ^ 2 * paperFejer p ϑ := by
        gcongr
        exact paperFejer_nonneg p ϑ
    _ = ((p + 1 : ℕ) : ℝ) * Real.sin (Real.pi * t) ^ 2 *
          PaperLib.AddCircle.fejerKernel (p + 1) (t : UnitAddCircle) := by
        rw [paperFejer_def, ht_coe]
        push_cast
        rfl
    _ = Real.sin (((p + 1 : ℕ) : ℝ) * Real.pi * t) ^ 2 :=
        PaperLib.AddCircle.mul_sin_sq_fejerKernel_coe (p + 1) t
    _ ≤ 1 := Real.sin_sq_le_one _

end PhaseGapAndFejer

/-! ### Section 5: Factorized Reference Success Bounds and Finite-Depth Consequences -/

section FactorizedSuccessBounds

/-- Strict positivity of the normalizing denominator of `factorizedRefDist` whenever `W` puts
strictly positive mass on `ΩStar` and optimal phases align (`torusDist = 0`). -/
theorem factorizedRefDist_den_pos {X : Type*} [Fintype X]
    (ΩStar : Finset X) {W : X → ℝ} (hW : ProbabilityTheory.IsProbDist W)
    (p : ℕ) (γ : ℝ) (E : X → ℝ) (EStar : ℝ)
    (hpeak : ∀ x ∈ ΩStar, torusDist (γ * E x) (γ * EStar) = 0)
    (hpos : 0 < ∑ x ∈ ΩStar, W x) :
    0 < ∑ y : X, W y * paperFejer p (γ * E y - γ * EStar) := by
  have hopt :
      ∑ x ∈ ΩStar, W x * paperFejer p (γ * E x - γ * EStar) =
        (p + 1 : ℝ) * ∑ x ∈ ΩStar, W x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [paperFejer_sub_eq_of_torusDist_zero p (hpeak x hx), mul_comm]
  have hle :
      ∑ x ∈ ΩStar, W x * paperFejer p (γ * E x - γ * EStar) ≤
        ∑ y : X, W y * paperFejer p (γ * E y - γ * EStar) := by
    refine Finset.sum_le_univ_sum_of_nonneg fun y ↦ ?_
    exact mul_nonneg (hW.nonneg y) (paperFejer_nonneg p _)
  have hopt_pos : 0 < (p + 1 : ℝ) * ∑ x ∈ ΩStar, W x := by positivity
  exact lt_of_lt_of_le (hopt ▸ hopt_pos) hle

/-- The factorized reference distribution `factorizedRefDist W p γ E EStar` is a probability
distribution whenever `W` is a probability distribution with positive mass on `ΩStar`. -/
theorem isProbDist_factorizedRefDist {X : Type*} [Fintype X]
    (ΩStar : Finset X) {W : X → ℝ} (hW : ProbabilityTheory.IsProbDist W)
    (p : ℕ) (γ : ℝ) (E : X → ℝ) (EStar : ℝ)
    (hpeak : ∀ x ∈ ΩStar, torusDist (γ * E x) (γ * EStar) = 0)
    (hpos : 0 < ∑ x ∈ ΩStar, W x) :
    ProbabilityTheory.IsProbDist (factorizedRefDist W p γ E EStar) := by
  have hden : 0 < ∑ y : X, W y * paperFejer p (γ * E y - γ * EStar) :=
    factorizedRefDist_den_pos ΩStar hW p γ E EStar hpeak hpos
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun z ↦ ?_, ?_⟩
  · rw [factorizedRefDist_apply]
    exact div_nonneg (mul_nonneg (hW.nonneg z) (paperFejer_nonneg p _)) hden.le
  · simp_rw [factorizedRefDist_apply, ← Finset.sum_div]
    exact div_self hden.ne'

/-- Dimension-free Fejér reference success lower bound on `ΩStar`:
`((p + 1) C_β) / ((p + 1) C_β + M_p(δ) (1 - C_β)) ≤ Pr_p^{ref}[ΩStar]`. -/
theorem factorizedRefDist_optMass_ge {X : Type*} [Fintype X] [DecidableEq X]
    (ΩStar : Finset X) {W : X → ℝ} (hW : ProbabilityTheory.IsProbDist W)
    (p : ℕ) (γ : ℝ) (E : X → ℝ) (EStar δ : ℝ) (hδ : 0 < δ)
    (hpeak : ∀ x ∈ ΩStar, torusDist (γ * E x) (γ * EStar) = 0)
    (hgap : δ ≤ wrappedPhaseGap ΩStar γ E EStar)
    (hpos : 0 < ∑ x ∈ ΩStar, W x) :
    ((p + 1 : ℝ) * ∑ x ∈ ΩStar, W x) /
        ((p + 1 : ℝ) * ∑ x ∈ ΩStar, W x +
          fejerOffPeakBound p δ * (1 - ∑ x ∈ ΩStar, W x)) ≤
      ∑ x ∈ ΩStar, factorizedRefDist W p γ E EStar x := by
  have hden_pos : 0 < ∑ y : X, W y * paperFejer p (γ * E y - γ * EStar) :=
    factorizedRefDist_den_pos ΩStar hW p γ E EStar hpeak hpos
  have hnum :
      ∑ x ∈ ΩStar, factorizedRefDist W p γ E EStar x =
        ((p + 1 : ℝ) * ∑ x ∈ ΩStar, W x) /
          ∑ y : X, W y * paperFejer p (γ * E y - γ * EStar) := by
    simp_rw [factorizedRefDist_apply, ← Finset.sum_div]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [paperFejer_sub_eq_of_torusDist_zero p (hpeak x hx), mul_comm]
  have hsplit :
      (∑ y : X, W y * paperFejer p (γ * E y - γ * EStar)) =
        (p + 1 : ℝ) * ∑ x ∈ ΩStar, W x +
          ∑ y ∈ Finset.univ \ ΩStar, W y * paperFejer p (γ * E y - γ * EStar) := by
    have hs := Finset.sum_sdiff (Finset.subset_univ ΩStar)
      (f := fun y ↦ W y * paperFejer p (γ * E y - γ * EStar))
    rw [← hs, add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [paperFejer_sub_eq_of_torusDist_zero p (hpeak x hx), mul_comm]
  have hsub_mass : ∑ y ∈ Finset.univ \ ΩStar, W y = 1 - ∑ x ∈ ΩStar, W x := by
    have hs := Finset.sum_sdiff (Finset.subset_univ ΩStar) (f := W)
    linarith [hW.sum_eq_one]
  have hsub_le :
      ∑ y ∈ Finset.univ \ ΩStar, W y * paperFejer p (γ * E y - γ * EStar) ≤
        fejerOffPeakBound p δ * (1 - ∑ x ∈ ΩStar, W x) := by
    calc
      ∑ y ∈ Finset.univ \ ΩStar, W y * paperFejer p (γ * E y - γ * EStar)
        ≤ ∑ y ∈ Finset.univ \ ΩStar, W y * fejerOffPeakBound p δ := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          have hy' : y ∉ ΩStar := (Finset.mem_sdiff.mp hy).2
          have hdist : δ ≤ torusDist (γ * E y - γ * EStar) 0 := by
            rw [torusDist_sub_zero]
            exact hgap.trans (wrappedPhaseGap_le_torusDist ΩStar γ E EStar hy')
          exact mul_le_mul_of_nonneg_left
            (paperFejer_le_fejerOffPeakBound p hδ hdist).2 (hW.nonneg y)
      _ = fejerOffPeakBound p δ * ∑ y ∈ Finset.univ \ ΩStar, W y := by
          rw [← Finset.sum_mul, mul_comm]
      _ = fejerOffPeakBound p δ * (1 - ∑ x ∈ ΩStar, W x) := by rw [hsub_mass]
  have hden_le :
      ∑ y : X, W y * paperFejer p (γ * E y - γ * EStar) ≤
        (p + 1 : ℝ) * ∑ x ∈ ΩStar, W x + fejerOffPeakBound p δ * (1 - ∑ x ∈ ΩStar, W x) := by
    linarith [hsplit, hsub_le]
  rw [hnum]
  exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le

/-- Specialization of `isProbDist_factorizedRefDist` to the mixer envelope `W = mixerEnvelope v₀ β`.
-/
theorem isProbDist_factorizedRefDist_mixerEnvelope {m nLoc p : ℕ}
    (ΩStar : Finset (Fin m → Fin nLoc)) {v₀ : (Fin m → Fin nLoc) → ℝ}
    (hv₀ : ProbabilityTheory.IsProbDist v₀) (β : Fin p → ℝ)
    (γ : ℝ) (E : (Fin m → Fin nLoc) → ℝ) (EStar : ℝ)
    (hpeak : ∀ x ∈ ΩStar, torusDist (γ * E x) (γ * EStar) = 0)
    (hpos : 0 < optEnvelopeWeight ΩStar v₀ β) :
    ProbabilityTheory.IsProbDist
      (factorizedRefDist (mixerEnvelope v₀ β) p γ E EStar) := by
  rw [optEnvelopeWeight_def] at hpos
  exact isProbDist_factorizedRefDist ΩStar (isProbDist_mixerEnvelope hv₀ β) p γ E EStar hpeak hpos

/-- Specialization of `factorizedRefDist_optMass_ge` to the mixer envelope `W = mixerEnvelope v₀ β`
with optimal-set weight `C_β = optEnvelopeWeight ΩStar v₀ β`. -/
theorem factorizedRefDist_mixerEnvelope_optMass_ge {m nLoc p : ℕ}
    (ΩStar : Finset (Fin m → Fin nLoc)) {v₀ : (Fin m → Fin nLoc) → ℝ}
    (hv₀ : ProbabilityTheory.IsProbDist v₀) (β : Fin p → ℝ)
    (γ : ℝ) (E : (Fin m → Fin nLoc) → ℝ) (EStar δ : ℝ) (hδ : 0 < δ)
    (hpeak : ∀ x ∈ ΩStar, torusDist (γ * E x) (γ * EStar) = 0)
    (hgap : δ ≤ wrappedPhaseGap ΩStar γ E EStar)
    (hpos : 0 < optEnvelopeWeight ΩStar v₀ β) :
    ((p + 1 : ℝ) * optEnvelopeWeight ΩStar v₀ β) /
        ((p + 1 : ℝ) * optEnvelopeWeight ΩStar v₀ β +
          fejerOffPeakBound p δ * (1 - optEnvelopeWeight ΩStar v₀ β)) ≤
      ∑ x ∈ ΩStar, factorizedRefDist (mixerEnvelope v₀ β) p γ E EStar x := by
  rw [optEnvelopeWeight_def] at hpos ⊢
  exact factorizedRefDist_optMass_ge ΩStar (isProbDist_mixerEnvelope hv₀ β) p γ E EStar δ
    hδ hpeak hgap hpos

/-- Every optimal word `x ∈ K.optSet` has total diagonal energy equal to `K.optCost`. -/
theorem OFMKernel.energy_eq_optCost_of_mem_optSet {m nLoc : ℕ} (K : OFMKernel m nLoc)
    {x : Fin m → Fin nLoc} (hx : x ∈ K.optSet) : K.energy x = K.optCost := by
  rw [OFMKernel.mem_optSet] at hx
  rw [OFMKernel.energy_apply, K.hPen_eq_zero_of_feasible x hx.1,
    K.hPenPrime_eq_zero_of_feasible x hx.1, hx.2, Nat.cast_zero, zero_add, add_zero]

/-- Every optimal word `x ∈ K.optSet` of an OFM kernel has zero wrapped phase separation from
`γ * K.optCost`. -/
theorem torusDist_energy_optCost_eq_zero {m nLoc : ℕ} (K : OFMKernel m nLoc) (γ : ℝ)
    {x : Fin m → Fin nLoc} (hx : x ∈ K.optSet) :
    torusDist (γ * K.energy x) (γ * K.optCost) = 0 := by
  rw [K.energy_eq_optCost_of_mem_optSet hx, torusDist_self]

/-- Specialization of `factorizedRefDist_mixerEnvelope_optMass_ge` directly to an OFM kernel `K`,
its optimal set `K.optSet`, energy `K.energy`, and minimum cost `K.optCost`. -/
theorem factorizedRefDist_ofmKernel_optMass_ge {m nLoc p : ℕ} (K : OFMKernel m nLoc)
    {v₀ : (Fin m → Fin nLoc) → ℝ} (hv₀ : ProbabilityTheory.IsProbDist v₀) (β : Fin p → ℝ)
    (γ δ : ℝ) (hδ : 0 < δ) (hgap : δ ≤ wrappedPhaseGap K.optSet γ K.energy K.optCost)
    (hpos : 0 < optEnvelopeWeight K.optSet v₀ β) :
    ((p + 1 : ℝ) * optEnvelopeWeight K.optSet v₀ β) /
        ((p + 1 : ℝ) * optEnvelopeWeight K.optSet v₀ β +
          fejerOffPeakBound p δ * (1 - optEnvelopeWeight K.optSet v₀ β)) ≤
      ∑ x ∈ K.optSet, factorizedRefDist (mixerEnvelope v₀ β) p γ K.energy K.optCost x :=
  factorizedRefDist_mixerEnvelope_optMass_ge K.optSet hv₀ β γ K.energy K.optCost δ hδ
    (fun _ hx ↦ torusDist_energy_optCost_eq_zero K γ hx) hgap hpos

/-- Monotonicity of the Fejér success lower bound under instance-dependent bounds
`c₀ n^{-a} ≤ C_β ≤ 1` and `c₁ ≤ sin²(δ / 2)`. -/
theorem fejerSuccessBound_ge_of_invPoly (p n : ℕ) (c₀ c₁ a δ C_β : ℝ)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (_ha : 0 ≤ a) (hn : 0 < n) (_hδ : 0 < δ)
    (hsin : c₁ ≤ Real.sin (δ / 2) ^ 2) (hC : c₀ * (n : ℝ) ^ (-a) ≤ C_β) (hC1 : C_β ≤ 1) :
    ((p + 1 : ℝ) * c₀ * (n : ℝ) ^ (-a)) /
        ((p + 1 : ℝ) * c₀ * (n : ℝ) ^ (-a) + ((p + 1 : ℝ) * c₁)⁻¹) ≤
      (p + 1 : ℝ) * C_β /
        ((p + 1 : ℝ) * C_β + fejerOffPeakBound p δ * (1 - C_β)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrpow : 0 < (n : ℝ) ^ (-a) := Real.rpow_pos_of_pos hnR (-a)
  have hp1 : (0 : ℝ) < (p + 1 : ℝ) := by positivity
  have hApos : 0 < (p + 1 : ℝ) * c₀ * (n : ℝ) ^ (-a) := by positivity
  have hAA' : (p + 1 : ℝ) * c₀ * (n : ℝ) ^ (-a) ≤ (p + 1 : ℝ) * C_β := by
    calc
      (p + 1 : ℝ) * c₀ * (n : ℝ) ^ (-a) = (p + 1 : ℝ) * (c₀ * (n : ℝ) ^ (-a)) := by ring
      _ ≤ (p + 1 : ℝ) * C_β := mul_le_mul_of_nonneg_left hC hp1.le
  have hCpos : 0 < C_β := lt_of_lt_of_le (mul_pos hc₀ hrpow) hC
  have hBpos : 0 < ((p + 1 : ℝ) * c₁)⁻¹ := by positivity
  have hM : fejerOffPeakBound p δ ≤ ((p + 1 : ℝ) * c₁)⁻¹ := by
    rw [fejerOffPeakBound_def]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hsin hp1.le)
  have hMpos : 0 ≤ fejerOffPeakBound p δ := by
    rw [fejerOffPeakBound_def]
    positivity
  have hBB' : fejerOffPeakBound p δ * (1 - C_β) ≤ ((p + 1 : ℝ) * c₁)⁻¹ := by
    calc
      fejerOffPeakBound p δ * (1 - C_β)
        ≤ fejerOffPeakBound p δ * 1 := mul_le_mul_of_nonneg_left (by linarith) hMpos
      _ = fejerOffPeakBound p δ := mul_one _
      _ ≤ ((p + 1 : ℝ) * c₁)⁻¹ := hM
  have hden1 : 0 < (p + 1 : ℝ) * c₀ * (n : ℝ) ^ (-a) + ((p + 1 : ℝ) * c₁)⁻¹ := by positivity
  have hB'nonneg : 0 ≤ fejerOffPeakBound p δ * (1 - C_β) := mul_nonneg hMpos (by linarith)
  have hden2 : 0 < (p + 1 : ℝ) * C_β + fejerOffPeakBound p δ * (1 - C_β) := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hcross :
      ((p + 1 : ℝ) * c₀ * (n : ℝ) ^ (-a)) * (fejerOffPeakBound p δ * (1 - C_β)) ≤
        ((p + 1 : ℝ) * C_β) * ((p + 1 : ℝ) * c₁)⁻¹ :=
    mul_le_mul hAA' hBB' hB'nonneg (mul_nonneg hp1.le hCpos.le)
  linarith

/-- Inverse-polynomial optimal-mass lower bound on `factorizedRefDist` under `c₀ n^{-a} ≤ C_β`
and `c₁ ≤ sin²(δ / 2)`. -/
theorem factorizedRefDist_optMass_ge_invPoly {X : Type*} [Fintype X] [DecidableEq X]
    (ΩStar : Finset X) {W : X → ℝ} (hW : ProbabilityTheory.IsProbDist W)
    (p n : ℕ) (γ : ℝ) (E : X → ℝ) (EStar δ c₀ c₁ a : ℝ)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (ha : 0 ≤ a) (hn : 0 < n) (hδ : 0 < δ)
    (hpeak : ∀ x ∈ ΩStar, torusDist (γ * E x) (γ * EStar) = 0)
    (hgap : δ ≤ wrappedPhaseGap ΩStar γ E EStar)
    (hsin : c₁ ≤ Real.sin (δ / 2) ^ 2)
    (hC : c₀ * (n : ℝ) ^ (-a) ≤ ∑ x ∈ ΩStar, W x) :
    ((p + 1 : ℝ) * c₀ * (n : ℝ) ^ (-a)) /
        ((p + 1 : ℝ) * c₀ * (n : ℝ) ^ (-a) + ((p + 1 : ℝ) * c₁)⁻¹) ≤
      ∑ x ∈ ΩStar, factorizedRefDist W p γ E EStar x := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpos : 0 < ∑ x ∈ ΩStar, W x :=
    lt_of_lt_of_le (mul_pos hc₀ (Real.rpow_pos_of_pos hnR (-a))) hC
  have hC1 : ∑ x ∈ ΩStar, W x ≤ 1 := by
    rw [← hW.sum_eq_one]
    exact Finset.sum_le_univ_sum_of_nonneg hW.nonneg
  exact (fejerSuccessBound_ge_of_invPoly p n c₀ c₁ a δ (∑ x ∈ ΩStar, W x)
    hc₀ hc₁ ha hn hδ hsin hC hC1).trans
    (factorizedRefDist_optMass_ge ΩStar hW p γ E EStar δ hδ hpeak hgap hpos)

/-- For `1 ≤ n` and fixed `p, c₀, c₁ > 0`, the inverse-polynomial Fejér lower bound implies
`c_eff * n^{-a} ≤ q₀` with positive constant `c_eff` independent of `n`. -/
theorem factorizedRefDist_optMass_omega {X : Type*} [Fintype X] [DecidableEq X]
    (ΩStar : Finset X) {W : X → ℝ} (hW : ProbabilityTheory.IsProbDist W)
    (p n : ℕ) (γ : ℝ) (E : X → ℝ) (EStar δ c₀ c₁ a : ℝ)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (ha : 0 ≤ a) (hn : 1 ≤ n) (hδ : 0 < δ)
    (hpeak : ∀ x ∈ ΩStar, torusDist (γ * E x) (γ * EStar) = 0)
    (hgap : δ ≤ wrappedPhaseGap ΩStar γ E EStar)
    (hsin : c₁ ≤ Real.sin (δ / 2) ^ 2)
    (hC : c₀ * (n : ℝ) ^ (-a) ≤ ∑ x ∈ ΩStar, W x) :
    (((p + 1 : ℝ) * c₀) / ((p + 1 : ℝ) * c₀ + ((p + 1 : ℝ) * c₁)⁻¹)) * (n : ℝ) ^ (-a) ≤
      ∑ x ∈ ΩStar, factorizedRefDist W p γ E EStar x := by
  have hq0 := factorizedRefDist_optMass_ge_invPoly ΩStar hW p n γ E EStar δ c₀ c₁ a
    hc₀ hc₁ ha hn hδ hpeak hgap hsin hC
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrpow_le : (n : ℝ) ^ (-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (neg_nonpos.mpr ha)
  have hrpow_pos : 0 < (n : ℝ) ^ (-a) := Real.rpow_pos_of_pos (by linarith) (-a)
  have hden_le :
      (p + 1 : ℝ) * c₀ * (n : ℝ) ^ (-a) + ((p + 1 : ℝ) * c₁)⁻¹ ≤
        (p + 1 : ℝ) * c₀ + ((p + 1 : ℝ) * c₁)⁻¹ := by
    have hp0 : 0 ≤ (p + 1 : ℝ) * c₀ := by positivity
    linarith [mul_le_of_le_one_right hp0 hrpow_le]
  have hden_pos : 0 < (p + 1 : ℝ) * c₀ * (n : ℝ) ^ (-a) + ((p + 1 : ℝ) * c₁)⁻¹ := by positivity
  have hceff :
      (((p + 1 : ℝ) * c₀) / ((p + 1 : ℝ) * c₀ + ((p + 1 : ℝ) * c₁)⁻¹)) * (n : ℝ) ^ (-a) =
        ((p + 1 : ℝ) * c₀ * (n : ℝ) ^ (-a)) / ((p + 1 : ℝ) * c₀ + ((p + 1 : ℝ) * c₁)⁻¹) := by
    ring
  rw [hceff]
  exact (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le).trans hq0

/-- Sufficient filter order `(p + 1)² ≥ ((1 - ε) / ε) * ((1 - C_β) / C_β) * (sin²(δ / 2))⁻¹`
for achieving target reference success probability `1 - ε`. -/
theorem fejerSuccessBound_ge_one_sub_of_depth (p : ℕ) (ε C_β δ : ℝ)
    (hε0 : 0 < ε) (_hε1 : ε ≤ 1) (hC0 : 0 < C_β) (hC1 : C_β ≤ 1)
    (hsin : 0 < Real.sin (δ / 2) ^ 2)
    (hdepth : ((1 - ε) / ε) * ((1 - C_β) / C_β) * (Real.sin (δ / 2) ^ 2)⁻¹ ≤ (p + 1 : ℝ) ^ 2) :
    1 - ε ≤ (p + 1 : ℝ) * C_β /
      ((p + 1 : ℝ) * C_β + fejerOffPeakBound p δ * (1 - C_β)) := by
  have hp1 : (0 : ℝ) < (p + 1 : ℝ) := by positivity
  have hMnonneg : 0 ≤ fejerOffPeakBound p δ := by
    rw [fejerOffPeakBound_def]
    positivity
  have hden : 0 < (p + 1 : ℝ) * C_β + fejerOffPeakBound p δ * (1 - C_β) := by
    have : 0 ≤ fejerOffPeakBound p δ * (1 - C_β) := mul_nonneg hMnonneg (by linarith)
    positivity
  rw [le_div_iff₀ hden]
  have hsin_nz : Real.sin (δ / 2) ≠ 0 := fun h ↦ by simp [h] at hsin
  have hmul := mul_le_mul_of_nonneg_right hdepth
    (mul_nonneg (mul_nonneg hε0.le hC0.le) hsin.le)
  have hleft :
      (((1 - ε) / ε) * ((1 - C_β) / C_β) * (Real.sin (δ / 2) ^ 2)⁻¹) *
          (ε * C_β * Real.sin (δ / 2) ^ 2) =
        (1 - ε) * (1 - C_β) := by
    field_simp [hε0.ne', hC0.ne', hsin_nz]
  rw [hleft] at hmul
  have hscale :
      (1 - ε) * fejerOffPeakBound p δ * (1 - C_β) ≤ ε * ((p + 1 : ℝ) * C_β) := by
    have hdiv := div_le_div_of_nonneg_right hmul (mul_pos hp1 hsin).le
    have hsimp_l :
        ((1 - ε) * (1 - C_β)) / ((p + 1 : ℝ) * Real.sin (δ / 2) ^ 2) =
          (1 - ε) * fejerOffPeakBound p δ * (1 - C_β) := by
      rw [fejerOffPeakBound_def]
      ring
    have hsimp_r :
        ((p + 1 : ℝ) ^ 2 * (ε * C_β * Real.sin (δ / 2) ^ 2)) /
            ((p + 1 : ℝ) * Real.sin (δ / 2) ^ 2) =
          ε * ((p + 1 : ℝ) * C_β) := by
      field_simp [hp1.ne', hsin_nz]
    rwa [hsimp_l, hsimp_r] at hdiv
  linarith

/-- Sufficient filter order `(p + 1)² ≥ ((1 - ε) / ε) * ((1 - C_β) / C_β) * (sin²(δ / 2))⁻¹`
guarantees `1 - ε ≤ Pr_p^{ref}[ΩStar]`. -/
theorem factorizedRefDist_optMass_ge_one_sub_of_depth {X : Type*} [Fintype X] [DecidableEq X]
    (ΩStar : Finset X) {W : X → ℝ} (hW : ProbabilityTheory.IsProbDist W)
    (p : ℕ) (γ : ℝ) (E : X → ℝ) (EStar δ ε : ℝ) (hδ : 0 < δ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hpeak : ∀ x ∈ ΩStar, torusDist (γ * E x) (γ * EStar) = 0)
    (hgap : δ ≤ wrappedPhaseGap ΩStar γ E EStar)
    (hpos : 0 < ∑ x ∈ ΩStar, W x)
    (hdepth : ((1 - ε) / ε) * ((1 - ∑ x ∈ ΩStar, W x) / ∑ x ∈ ΩStar, W x) *
        (Real.sin (δ / 2) ^ 2)⁻¹ ≤ (p + 1 : ℝ) ^ 2) :
    1 - ε ≤ ∑ x ∈ ΩStar, factorizedRefDist W p γ E EStar x := by
  have hC1 : ∑ x ∈ ΩStar, W x ≤ 1 := by
    rw [← hW.sum_eq_one]
    exact Finset.sum_le_univ_sum_of_nonneg hW.nonneg
  have hδpi : δ ≤ Real.pi := hgap.trans (wrappedPhaseGap_le_pi ΩStar γ E EStar)
  have hsin_pos : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hδ) (by linarith [Real.pi_pos])
  exact (fejerSuccessBound_ge_one_sub_of_depth p ε (∑ x ∈ ΩStar, W x) δ
    hε0 hε1 hpos hC1 (pow_pos hsin_pos 2) hdepth).trans
    (factorizedRefDist_optMass_ge ΩStar hW p γ E EStar δ hδ hpeak hgap hpos)

/-- Under `c₀ n^{-a} ≤ C_β ≤ 1` and `c₁ ≤ sin²(δ / 2)`, a filter order satisfying
`p + 1 ≥ √((1 - ε) / (ε c₀ c₁)) * n^{a/2}` achieves the `1 - ε` success bound. -/
theorem fejerDepth_sufficient_of_invPoly (p n : ℕ) (ε c₀ c₁ a δ C_β : ℝ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hn : 0 < n)
    (hC : c₀ * (n : ℝ) ^ (-a) ≤ C_β) (hC1 : C_β ≤ 1) (hsin : c₁ ≤ Real.sin (δ / 2) ^ 2)
    (hp : Real.sqrt ((1 - ε) / (ε * c₀ * c₁)) * (n : ℝ) ^ (a / 2) ≤ (p + 1 : ℝ)) :
    1 - ε ≤ (p + 1 : ℝ) * C_β /
      ((p + 1 : ℝ) * C_β + fejerOffPeakBound p δ * (1 - C_β)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrpow_neg : 0 < (n : ℝ) ^ (-a) := Real.rpow_pos_of_pos hnR (-a)
  have hrpow_half : 0 ≤ (n : ℝ) ^ (a / 2) := (Real.rpow_pos_of_pos hnR (a / 2)).le
  have hC0 : 0 < C_β := lt_of_lt_of_le (mul_pos hc₀ hrpow_neg) hC
  have hsin0 : 0 < Real.sin (δ / 2) ^ 2 := lt_of_lt_of_le hc₁ hsin
  have hsq :
      ((1 - ε) / (ε * c₀ * c₁)) * (n : ℝ) ^ a ≤ (p + 1 : ℝ) ^ 2 := by
    have hK0 : 0 ≤ Real.sqrt ((1 - ε) / (ε * c₀ * c₁)) * (n : ℝ) ^ (a / 2) :=
      mul_nonneg (Real.sqrt_nonneg _) hrpow_half
    have hpow := pow_le_pow_left₀ hK0 hp 2
    have harg0 : 0 ≤ (1 - ε) / (ε * c₀ * c₁) := div_nonneg (by linarith) (by positivity)
    have hrpow2 : ((n : ℝ) ^ (a / 2)) ^ 2 = (n : ℝ) ^ a := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (a / 2)) 2, ← Real.rpow_mul hnR.le]
      norm_num
    rw [mul_pow, Real.sq_sqrt harg0, hrpow2] at hpow
    exact hpow
  have hinv_C : (1 - C_β) / C_β ≤ (c₀ * (n : ℝ) ^ (-a))⁻¹ := by
    calc
      (1 - C_β) / C_β ≤ 1 / C_β := div_le_div_of_nonneg_right (by linarith) hC0.le
      _ = C_β⁻¹ := one_div C_β
      _ ≤ (c₀ * (n : ℝ) ^ (-a))⁻¹ := inv_anti₀ (mul_pos hc₀ hrpow_neg) hC
  have hinv_sin : (Real.sin (δ / 2) ^ 2)⁻¹ ≤ c₁⁻¹ := inv_anti₀ hc₁ hsin
  have hrpow_inv : ((n : ℝ) ^ (-a))⁻¹ = (n : ℝ) ^ a := by
    rw [Real.rpow_neg hnR.le, inv_inv]
  have hbound :
      ((1 - ε) / ε) * ((1 - C_β) / C_β) * (Real.sin (δ / 2) ^ 2)⁻¹ ≤
        ((1 - ε) / (ε * c₀ * c₁)) * (n : ℝ) ^ a := by
    have hnonneg1 : 0 ≤ (1 - ε) / ε := div_nonneg (by linarith) hε0.le
    have hnonneg2 : 0 ≤ (1 - C_β) / C_β := div_nonneg (by linarith) hC0.le
    calc
      ((1 - ε) / ε) * ((1 - C_β) / C_β) * (Real.sin (δ / 2) ^ 2)⁻¹
        ≤ ((1 - ε) / ε) * (c₀ * (n : ℝ) ^ (-a))⁻¹ * c₁⁻¹ := by
          gcongr
      _ = ((1 - ε) / (ε * c₀ * c₁)) * (n : ℝ) ^ a := by
          rw [mul_inv, hrpow_inv]
          ring
  exact fejerSuccessBound_ge_one_sub_of_depth p ε C_β δ hε0 hε1 hC0 hC1 hsin0 (hbound.trans hsq)

/-- Explicit `p = O(n^{a/2})` depth sufficiency witness: for fixed `0 < ε ≤ 1` and constants
`c₀, c₁ > 0`, `a ≥ 0`, there exists `C > 0` such that every size-`n` instance (`1 ≤ n`) with
`c₀ n^{-a} ≤ C_β ≤ 1` and `c₁ ≤ sin²(δ / 2)` attains reference success at least `1 - ε` at some
depth `p ≤ C * n^{a/2}`. -/
theorem exists_fejerDepth_order_sqrt (ε c₀ c₁ a : ℝ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (C_β δ : ℝ),
      1 ≤ n → c₀ * (n : ℝ) ^ (-a) ≤ C_β → C_β ≤ 1 → c₁ ≤ Real.sin (δ / 2) ^ 2 →
      ∃ p : ℕ, (p : ℝ) ≤ C * (n : ℝ) ^ (a / 2) ∧
        1 - ε ≤ (p + 1 : ℝ) * C_β /
          ((p + 1 : ℝ) * C_β + fejerOffPeakBound p δ * (1 - C_β)) := by
  let K : ℝ := Real.sqrt ((1 - ε) / (ε * c₀ * c₁))
  refine ⟨K + 1, by positivity, fun n C_β δ hn hC hC1 hsin ↦ ?_⟩
  let p : ℕ := Nat.ceil (K * (n : ℝ) ^ (a / 2))
  refine ⟨p, ?_, ?_⟩
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hrpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (a / 2) := Real.one_le_rpow hn1 (by linarith)
    have hK0 : 0 ≤ K * (n : ℝ) ^ (a / 2) := mul_nonneg (Real.sqrt_nonneg _) (by positivity)
    have hlt : (p : ℝ) < K * (n : ℝ) ^ (a / 2) + 1 := Nat.ceil_lt_add_one hK0
    linarith
  · have hle : K * (n : ℝ) ^ (a / 2) ≤ (p : ℝ) := Nat.le_ceil _
    exact fejerDepth_sufficient_of_invPoly p n ε c₀ c₁ a δ C_β hε0 hε1 hc₀ hc₁
      (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) hC hC1 hsin (by linarith)

end FactorizedSuccessBounds

end Papers.arxiv_2608_01121
