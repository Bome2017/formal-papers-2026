module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Joye, Marco Merkli, "The contact
   temperature of arbitrary quantum states", arXiv:2606.31969 (v1),
   https://arxiv.org/abs/2606.31969. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import Papers.arxiv_2606_31969.StochasticChannel

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Projection
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Dual Thermal Channels, Perron–Frobenius Spectral Gap, Free Energy, and Landauer's Bound

Formalization of Hilbert–Schmidt duality, Perron–Frobenius peripheral simplicity and coherence
decay, homogeneous channels and detailed balance, free-energy monotonicity, and Landauer's bound for
reduced thermal quantum channels (`\dim \mathcal{H} = d < \infty`, `\dim \mathcal{H}_{\mathrm{R}}
\le \infty`) under standard Lean axioms, from Joye and Merkli, *The contact temperature of arbitrary
quantum states* (`arXiv:2606.31969v1`), Section 5 (`\label{secRedQChannels}`, L868–1031).

## Main declarations

- **Dual channel and Hilbert–Schmidt intertwining**: `dualThermalChannel`,
  `dualStochasticMatrix`,
  `transpose_channelStochasticMatrix_apply_eq_adjointMap`,
  `adjointMap_reducedThermalChannel_eq`,
  `spectrum_adjointMap_reducedThermalChannel_eq`, and
  `transpose_channelStochasticMatrix_eq_dualStochasticMatrix`.
- **Perron–Frobenius spectral gap**: `norm_sq_coherenceEigenvalue_le`, peripheral
  simplicity, one-dimensional Gibbs eigenspace, and strict contraction on `diagSubspace`,
  `offDiagSubspace`, and full `Matrix (Fin d) (Fin d) ℂ` under both `Matrix.IsPrimitive` and strict
  positivity `∀ j j', 0 < G j j'` for `reducedThermalChannel` and
  `dualThermalChannel`.
- **Homogeneous channels and detailed balance**: `IsHomogeneousChannel`,
  equivalence with `G = F`, detailed balance, real diagonal spectrum in `(-1, 1]`,
  and shell-uniform transition probabilities.
- **Free energy and Landauer's bound**: `freeEnergy`, Klein's inequality,
  `relativeEntropy_systemGibbs`, `freeEnergy_map_le` and
  `freeEnergy_reducedThermalChannel_le`, and
  `landauer_bound_of_isPositiveMap` and `landauer_bound_reducedThermalChannel`.

## Source correspondence

- `\label{Gadj}`,
  `\label{matelGF}`: `dualThermalChannel`, `dualStochasticMatrix`, `dualStochasticMatrix_eq_tsum`,
  `diagSubspace_invariant_dualThermalChannel`, `offDiagSubspace_invariant_dualThermalChannel`,
  `transpose_channelStochasticMatrix_apply_eq_adjointMap`, `adjointMap_reducedThermalChannel_eq`,
  `spectrum_adjointMap_reducedThermalChannel_eq`,
  `transpose_channelStochasticMatrix_eq_dualStochasticMatrix`.
- `\label{c-lem}`, `\label{30}`: `norm_sq_coherenceEigenvalue_le`,
  `rootMultiplicity_one_restrict_diagSubspace_of_isPrimitive`,
  `restrict_diagSubspace_eq_self_iff_of_isPrimitive`,
  `norm_lt_one_of_mem_spectrum_restrict_diagSubspace_of_isPrimitive`,
  `rootMultiplicity_one_restrict_diagSubspace_of_pos`,
  `restrict_diagSubspace_eq_self_iff_of_pos`,
  `norm_lt_one_of_mem_spectrum_restrict_diagSubspace_of_pos`,
  `rootMultiplicity_one_dualThermalChannel_restrict_diagSubspace_of_pos`,
  `dualThermalChannel_restrict_diagSubspace_eq_self_iff_of_pos`,
  `norm_lt_one_of_mem_spectrum_dualThermalChannel_restrict_diagSubspace_of_pos`,
  `norm_coherenceEigenvalue_lt_one_of_isPrimitive`,
  `spectrum_restrict_offDiagSubspace_subset_ball_of_isPrimitive`,
  `spectrum_restrict_offDiagSubspace_subset_ball_of_pos`,
  `spectrum_dualThermalChannel_restrict_offDiagSubspace_subset_ball_of_pos`,
  `rootMultiplicity_one_reducedThermalChannel_of_isPrimitive`,
  `reducedThermalChannel_eq_self_iff_of_isPrimitive`,
  `norm_lt_one_of_mem_spectrum_reducedThermalChannel_of_isPrimitive`,
  `rootMultiplicity_one_reducedThermalChannel_of_pos`,
  `reducedThermalChannel_eq_self_iff_of_pos`,
  `norm_lt_one_of_mem_spectrum_reducedThermalChannel_of_pos`,
  `rootMultiplicity_one_dualThermalChannel_of_pos`,
  `dualThermalChannel_eq_self_iff_of_pos`,
  `norm_lt_one_of_mem_spectrum_dualThermalChannel_of_pos`.
- `\label{homog}`, `\label{newip}`: `IsHomogeneousChannel`,
  `IsHomogeneousChannel.channelStochasticMatrix_eq`,
  `isHomogeneousChannel_iff_channelStochasticMatrix_eq`,
  `detailed_balance_of_isHomogeneousChannel`,
  `isSymm_symmetrized_channelStochasticMatrix`,
  `mem_Ioc_of_mem_spectrum_restrict_diagSubspace_of_isPrimitive`,
  `mem_Ioc_of_mem_spectrum_restrict_diagSubspace_of_pos`,
  `channelStochasticMatrix_eq_dualStochasticMatrix_of_shell_uniform`,
  `isHomogeneousChannel_of_shell_uniform`.
- `\label{lem4}`, `\label{lb}`: `freeEnergy`, `klein_inequality_nonneg`,
  `klein_inequality_eq_zero_iff`, `relativeEntropy_systemGibbs`, `freeEnergy_map_le`,
  `freeEnergy_reducedThermalChannel_le`, `freeEnergy_dualThermalChannel_le`,
  `landauer_bound_of_isPositiveMap`, `landauer_bound_reducedThermalChannel`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Polynomial Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Kronecker LinearPMap Matrix lp

namespace Papers.arxiv_2606_31969

private lemma matrix_eq_sum_single' {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    X = ∑ i : Fin d, ∑ j : Fin d, X i j • Matrix.single i j (1 : ℂ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb; simp [hjb]
    · simp
  · intro i _ hia; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hia]
  · simp

private lemma adjointMap_single_apply {d : ℕ}
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) (a b k l : Fin d) :
    Matrix.adjointMap Φ (Matrix.single a b (1 : ℂ)) k l = Φ (Matrix.single l k (1 : ℂ)) b a := by
  rw [Matrix.adjointMap_apply]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb; simp [hjb.symm]
    · simp
  · intro i _ hia; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hia.symm]
  · simp

private lemma isPrimitive_of_pos {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hpos : ∀ i j : n, 0 < A i j) : A.IsPrimitive :=
  ⟨fun i j ↦ (hpos i j).le, 1, zero_lt_one, fun i j ↦ by simpa [pow_one] using hpos i j⟩

/-! ### 1. Dual Thermal Channel and Hilbert–Schmidt Adjoint Intertwining -/

section DualChannelAndIntertwining

variable {d : ℕ} {κ H_tot : Type*} [NormedAddCommGroup H_tot] [InnerProductSpace ℂ H_tot]

/-- Dual reduced thermal quantum channel `\Psi(X) = \mathrm{Tr}_{\mathrm{R}}(V^* (X \otimes
\tau_\beta) V)`, obtained by replacing `V` with `V^* = V.symm`. -/
def dualThermalChannel (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (ηR : κ → ℝ)
    (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  reducedThermalChannel ψtot ηR V.symm β

theorem dualThermalChannel_def (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (ηR : κ → ℝ)
    (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ) :
    dualThermalChannel ψtot ηR V β = reducedThermalChannel ψtot ηR V.symm β := by rfl

@[simp, grind =]
theorem dualThermalChannel_apply (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (ηR : κ → ℝ)
    (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    dualThermalChannel ψtot ηR V β X i j =
      ∑' s : κ, (reservoirGibbsWeight ηR β s : ℂ) *
        ∑' r : κ,
          (thermalKrausBlock ψtot V.symm r s * X * (thermalKrausBlock ψtot V.symm r s)ᴴ) i j := by
  rw [dualThermalChannel_def, reducedThermalChannel_apply]

/-- Complete positivity of `dualThermalChannel` on each finite amplification
`Matrix.idTensorMap (Fin n)`. -/
theorem isPositiveMap_idTensorMap_dualThermalChannel
    (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (ηR : κ → ℝ) (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ)
    (n : ℕ) :
    Matrix.IsPositiveMap (Matrix.idTensorMap (Fin n) (dualThermalChannel ψtot ηR V β)) :=
  isPositiveMap_idTensorMap_reducedThermalChannel ψtot ηR V.symm β n

/-- Complete positivity (`Matrix.IsCompletelyPositiveMap`) of `dualThermalChannel`. -/
theorem isCompletelyPositiveMap_dualThermalChannel
    (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (ηR : κ → ℝ) (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ) :
    Matrix.IsCompletelyPositiveMap (dualThermalChannel ψtot ηR V β) :=
  isCompletelyPositiveMap_reducedThermalChannel ψtot ηR V.symm β

/-- Positivity of `dualThermalChannel`. -/
theorem isPositiveMap_dualThermalChannel (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot)
    (ηR : κ → ℝ) (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ) :
    Matrix.IsPositiveMap (dualThermalChannel ψtot ηR V β) :=
  isPositiveMap_reducedThermalChannel ψtot ηR V.symm β

/-- Trace preservation of `dualThermalChannel` under finite reservoir partition function. -/
theorem isTracePreservingMap_dualThermalChannel [Nonempty κ]
    (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) {ηR : κ → ℝ} (V : H_tot ≃ₗᵢ[ℂ] H_tot) {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r))) :
    Matrix.IsTracePreservingMap (dualThermalChannel ψtot ηR V β) :=
  isTracePreservingMap_reducedThermalChannel ψtot V.symm hZ

/-- `dualThermalChannel` is a quantum channel (CPTP map) under finite reservoir partition
function. -/
theorem isQuantumChannel_dualThermalChannel [Nonempty κ]
    (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) {ηR : κ → ℝ} (V : H_tot ≃ₗᵢ[ℂ] H_tot) {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r))) :
    Matrix.IsQuantumChannel (dualThermalChannel ψtot ηR V β) :=
  isQuantumChannel_reducedThermalChannel ψtot V.symm hZ

/-- Invariance of `systemGibbs ε β` under `dualThermalChannel` when `V` conserves total energy. -/
theorem dualThermalChannel_systemGibbs [Nonempty κ] {ε : Fin d → ℝ} {ηR : κ → ℝ}
    {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r)))
    (hV : IsEnergyConservingUnitary ε ηR ψtot V) :
    dualThermalChannel ψtot ηR V β (systemGibbs ε β) = systemGibbs ε β :=
  reducedThermalChannel_systemGibbs hZ hV.symm

/-- Invariance of `diagSubspace d` under `dualThermalChannel` when system energies are simple and
`V` conserves total energy. -/
theorem diagSubspace_invariant_dualThermalChannel {ε : Fin d → ℝ} (hε : Function.Injective ε)
    {ηR : κ → ℝ} {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot}
    (hV : IsEnergyConservingUnitary ε ηR ψtot V) (β : ℝ) :
    ∀ X ∈ diagSubspace d, dualThermalChannel ψtot ηR V β X ∈ diagSubspace d :=
  diagSubspace_invariant_reducedThermalChannel hε hV.symm β

/-- Invariance of `offDiagSubspace d` under `dualThermalChannel` when system energies are simple and
`V` conserves total energy. -/
theorem offDiagSubspace_invariant_dualThermalChannel {ε : Fin d → ℝ} (hε : Function.Injective ε)
    {ηR : κ → ℝ} {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot}
    (hV : IsEnergyConservingUnitary ε ηR ψtot V) (β : ℝ) :
    ∀ X ∈ offDiagSubspace d, dualThermalChannel ψtot ηR V β X ∈ offDiagSubspace d :=
  offDiagSubspace_invariant_reducedThermalChannel hε hV.symm β

/-- Associated stochastic matrix `F` of `dualThermalChannel`. -/
def dualStochasticMatrix (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (ηR : κ → ℝ)
    (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  channelStochasticMatrix ψtot ηR V.symm β

theorem dualStochasticMatrix_def (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (ηR : κ → ℝ)
    (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ) :
    dualStochasticMatrix ψtot ηR V β = channelStochasticMatrix ψtot ηR V.symm β := by rfl

@[simp, grind =]
theorem dualStochasticMatrix_apply (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (ηR : κ → ℝ)
    (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ) (j j' : Fin d) :
    dualStochasticMatrix ψtot ηR V β j j' =
      RCLike.re (dualThermalChannel ψtot ηR V β (Matrix.single j' j' 1) j j) := by
  rw [dualStochasticMatrix_def, channelStochasticMatrix_apply, dualThermalChannel_def]

/-- Explicit series formula `F_{j,j'} = \sum_s \frac{e^{-\beta \eta_s}}{Z_{\beta,\mathrm{R}}}
\sum_r |V_{j's, jr}|^2` in terms of `V`. -/
theorem dualStochasticMatrix_eq_tsum (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (ηR : κ → ℝ)
    (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ) (j j' : Fin d) :
    dualStochasticMatrix ψtot ηR V β j j' =
      ∑' s : κ, reservoirGibbsWeight ηR β s *
        ∑' r : κ, ‖⟪ψtot (j', s), V (ψtot (j, r))⟫_ℂ‖ ^ 2 := by
  rw [dualStochasticMatrix_def, channelStochasticMatrix_eq_tsum]
  refine tsum_congr fun s ↦ congrArg _ (tsum_congr fun r ↦ ?_)
  rw [← V.inner_map_map (ψtot (j, r)) (V.symm (ψtot (j', s))), V.apply_symm_apply,
    ← inner_conj_symm, RCLike.norm_conj]

/-- Hilbert–Schmidt adjoint formula `(G^{\mathsf{T}})_{k,l} = \mathrm{Re}([\Phi^*(|\psi_l\rangle
\langle\psi_l|)]_{k,k})`. -/
theorem transpose_channelStochasticMatrix_apply_eq_adjointMap
    (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (ηR : κ → ℝ) (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ)
    (k l : Fin d) :
    (channelStochasticMatrix ψtot ηR V β)ᵀ k l =
      RCLike.re
        (Matrix.adjointMap (reducedThermalChannel ψtot ηR V β) (Matrix.single l l 1) k k) := by
  rw [Matrix.transpose_apply, channelStochasticMatrix_apply, adjointMap_single_apply]

/-- Hilbert–Schmidt adjoint intertwining `\Phi^*(X) = e^{\beta H} \Psi(e^{-\beta H} X)` under
energy conservation. -/
theorem adjointMap_reducedThermalChannel_eq {ε : Fin d → ℝ} {ηR : κ → ℝ}
    {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot}
    (hV : IsEnergyConservingUnitary ε ηR ψtot V) (β : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.adjointMap (reducedThermalChannel ψtot ηR V β) X =
      Matrix.diagonal (fun j ↦ (Real.exp (β * ε j) : ℂ)) *
        dualThermalChannel ψtot ηR V β
          (Matrix.diagonal (fun j ↦ (Real.exp (-β * ε j) : ℂ)) * X) := by
  have hsel := (isEnergyConservingUnitary_iff ε ηR ψtot V).mp hV
  have hsingle (i j : Fin d) :
      Matrix.adjointMap (reducedThermalChannel ψtot ηR V β) (Matrix.single i j (1 : ℂ)) =
        Matrix.diagonal (fun m ↦ (Real.exp (β * ε m) : ℂ)) *
          dualThermalChannel ψtot ηR V β
            (Matrix.diagonal (fun m ↦ (Real.exp (-β * ε m) : ℂ)) * Matrix.single i j (1 : ℂ)) := by
    ext k l
    have hD_single : Matrix.diagonal (fun m ↦ (Real.exp (-β * ε m) : ℂ)) *
        Matrix.single i j (1 : ℂ) = (Real.exp (-β * ε i) : ℂ) • Matrix.single i j (1 : ℂ) := by
      ext a b; rw [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
      split_ifs with hab
      · rcases hab with ⟨rfl, rfl⟩; rfl
      · simp
    rw [adjointMap_single_apply, hD_single, map_smul, Matrix.diagonal_mul, Matrix.smul_apply,
      smul_eq_mul, dualThermalChannel_def, reducedThermalChannel_apply_swap,
      reducedThermalChannel_apply, ← mul_assoc,
      ← (summable_outer_kraus ψtot ηR V.symm β (Matrix.single i j (1 : ℂ)) k l).tsum_mul_left]
    refine tsum_congr fun r ↦ ?_
    rw [← mul_assoc, ← ((summable_kraus_sandwich_inner ψtot V.symm
      (Matrix.single i j (1 : ℂ)) r k l).1.of_norm.tsum_mul_left _)]
    refine tsum_congr fun s ↦ ?_
    rw [thermalKrausBlock_single_sandwich_apply, thermalKrausBlock_single_sandwich_apply]
    have h1 : ⟪ψtot (k, s), V.symm (ψtot (i, r))⟫_ℂ = star ⟪ψtot (i, r), V (ψtot (k, s))⟫_ℂ := by
      rw [← V.inner_map_map (ψtot (k, s)) (V.symm (ψtot (i, r))), V.apply_symm_apply,
        ← inner_conj_symm, RCLike.star_def]
    have h2 : star ⟪ψtot (l, s), V.symm (ψtot (j, r))⟫_ℂ = ⟪ψtot (j, r), V (ψtot (l, s))⟫_ℂ := by
      rw [← V.inner_map_map (ψtot (l, s)) (V.symm (ψtot (j, r))), V.apply_symm_apply,
        ← inner_conj_symm, RCLike.star_def, starRingEnd_self_apply]
    rw [h1, h2]
    by_cases hik : ε i + ηR r = ε k + ηR s
    · have hw : reservoirGibbsWeight ηR β s =
          Real.exp (β * ε k) * Real.exp (-β * ε i) * reservoirGibbsWeight ηR β r := by
        rw [reservoirGibbsWeight_apply, reservoirGibbsWeight_apply, mul_div_assoc']
        congr 1; rw [← Real.exp_add, ← Real.exp_add]
        congr 1; linear_combination β * hik
      have hcoe := congrArg Complex.ofReal hw
      simp only [Complex.ofReal_mul] at hcoe
      rw [hcoe]; ring
    · rw [hsel (i, r) (k, s) hik]; simp
  conv_lhs => rw [matrix_eq_sum_single' X]
  conv_rhs => rw [matrix_eq_sum_single' X]
  simp only [map_sum, map_smul, Finset.mul_sum, Matrix.mul_smul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsingle]

/-- Equality of spectra `\sigma(\Phi^*) = \sigma(\Psi)` under energy conservation. -/
theorem spectrum_adjointMap_reducedThermalChannel_eq {ε : Fin d → ℝ} {ηR : κ → ℝ}
    {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot}
    (hV : IsEnergyConservingUnitary ε ηR ψtot V) (β : ℝ) :
    spectrum ℂ (Matrix.adjointMap (reducedThermalChannel ψtot ηR V β)) =
      spectrum ℂ (dualThermalChannel ψtot ηR V β) := by
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun j ↦ (Real.exp (-β * ε j) : ℂ)
  let Dinv : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun j ↦ (Real.exp (β * ε j) : ℂ)
  have hDD : Dinv * D = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq, ← Complex.ofReal_mul, ← Real.exp_add]
      have h0 : β * ε i + -β * ε i = 0 := by ring
      rw [h0, Real.exp_zero, Complex.ofReal_one]
    · simp [D, Dinv, hij]
  have hDD' : D * Dinv = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq, ← Complex.ofReal_mul, ← Real.exp_add]
      have h0 : -β * ε i + β * ε i = 0 := by ring
      rw [h0, Real.exp_zero, Complex.ofReal_one]
    · simp [D, Dinv, hij]
  let e : Matrix (Fin d) (Fin d) ℂ ≃ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
    { toFun := fun X ↦ D * X
      map_add' := fun X Y ↦ Matrix.mul_add D X Y
      map_smul' := fun c X ↦ Matrix.mul_smul D c X
      invFun := fun Y ↦ Dinv * Y
      left_inv := fun X ↦ by dsimp only; rw [← Matrix.mul_assoc, hDD, Matrix.one_mul]
      right_inv := fun Y ↦ by dsimp only; rw [← Matrix.mul_assoc, hDD', Matrix.one_mul] }
  have hconj : Matrix.adjointMap (reducedThermalChannel ψtot ηR V β) =
      e.symm.conj (dualThermalChannel ψtot ηR V β) := by
    ext X i j; exact congrArg (fun Z : Matrix (Fin d) (Fin d) ℂ ↦ Z i j)
      (adjointMap_reducedThermalChannel_eq hV β X)
  rw [hconj]
  exact AlgEquiv.spectrum_eq (LinearEquiv.conjAlgEquiv ℂ e.symm)
    (dualThermalChannel ψtot ηR V β)

/-- Matrix intertwining `G^{\mathsf{T}} = D^{-1} F D` (`D = \mathrm{diag}(e^{-\beta \varepsilon})`)
between `channelStochasticMatrix` and `dualStochasticMatrix` under energy conservation. -/
theorem transpose_channelStochasticMatrix_eq_dualStochasticMatrix {ε : Fin d → ℝ} {ηR : κ → ℝ}
    {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot}
    (hV : IsEnergyConservingUnitary ε ηR ψtot V) (β : ℝ) :
    (channelStochasticMatrix ψtot ηR V β)ᵀ =
      Matrix.diagonal (fun j ↦ Real.exp (β * ε j)) *
        dualStochasticMatrix ψtot ηR V β *
        Matrix.diagonal (fun j ↦ Real.exp (-β * ε j)) := by
  ext k l
  rw [transpose_channelStochasticMatrix_apply_eq_adjointMap,
    adjointMap_reducedThermalChannel_eq hV]
  have hD_single : Matrix.diagonal (fun m ↦ (Real.exp (-β * ε m) : ℂ)) *
      Matrix.single l l (1 : ℂ) = (Real.exp (-β * ε l) : ℂ) • Matrix.single l l (1 : ℂ) := by
    ext a b; rw [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    split_ifs with hab
    · rcases hab with ⟨rfl, rfl⟩; rfl
    · simp
  rw [hD_single, map_smul, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul,
    dualThermalChannel_def, ← coe_channelStochasticMatrix_apply, ← dualStochasticMatrix_def,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, RCLike.re_eq_complex_re, Complex.ofReal_re]
  symm
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

end DualChannelAndIntertwining

/-! ### 2. Perron–Frobenius Spectral Gap on Diagonal, Off-Diagonal, and Full Matrix Spaces -/

section PerronFrobeniusGap

variable {d : ℕ} {κ H_tot : Type*} [NormedAddCommGroup H_tot] [InnerProductSpace ℂ H_tot]

/-- Cauchy–Schwarz bound `|z_{k,l}|^2 \le G_{k,k} G_{l,l}` relating the off-diagonal coherence
multipliers to the diagonal entries of `channelStochasticMatrix`. -/
theorem norm_sq_coherenceEigenvalue_le (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (ηR : κ → ℝ)
    (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ) (k l : Fin d) :
    ‖coherenceEigenvalue ψtot ηR V β k l‖ ^ 2 ≤
      channelStochasticMatrix ψtot ηR V β k k * channelStochasticMatrix ψtot ηR V β l l := by
  set z := coherenceEigenvalue ψtot ηR V β k l
  set gkk := channelStochasticMatrix ψtot ηR V β k k
  set gll := channelStochasticMatrix ψtot ηR V β l l
  have hgkk_nn : 0 ≤ gkk := channelStochasticMatrix_nonneg ψtot ηR V β k k
  have hgll_nn : 0 ≤ gll := channelStochasticMatrix_nonneg ψtot ηR V β l l
  have hquad {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
      2 * u * v * ‖z‖ ≤ u ^ 2 * gkk + v ^ 2 * gll := by
    have hsum_diag (m : Fin d) : Summable fun s : κ ↦
        reservoirGibbsWeight ηR β s * ∑' r : κ, ‖⟪ψtot (m, r), V (ψtot (m, s))⟫_ℂ‖ ^ 2 := by
      refine ((summable_reservoirGibbsWeight ηR β).mul_right 1).of_nonneg_of_le
        (fun s ↦ mul_nonneg (reservoirGibbsWeight_nonneg ηR β s)
          (tsum_nonneg fun _ ↦ sq_nonneg _)) fun s ↦
        mul_le_mul_of_nonneg_left ?_ (reservoirGibbsWeight_nonneg ηR β s)
      simpa [V.norm_map, ψtot.orthonormal.norm_eq_one] using
        (summable_norm_sq_kraus_row ψtot (V (ψtot (m, s))) m).2
    have hnorm_z : ‖z‖ ≤ ∑' s : κ, reservoirGibbsWeight ηR β s *
        ∑' r : κ, ‖⟪ψtot (k, r), V (ψtot (k, s))⟫_ℂ * star ⟪ψtot (l, r), V (ψtot (l, s))⟫_ℂ‖ := by
      have hs_out := (summable_outer_kraus ψtot ηR V β (Matrix.single k l 1) k l).norm
      have hs_dom : Summable fun s : κ ↦ reservoirGibbsWeight ηR β s *
          ∑' r : κ, ‖⟪ψtot (k, r), V (ψtot (k, s))⟫_ℂ *
            star ⟪ψtot (l, r), V (ψtot (l, s))⟫_ℂ‖ :=
        ((summable_reservoirGibbsWeight ηR β).mul_right 1).of_nonneg_of_le
          (fun s ↦ mul_nonneg (reservoirGibbsWeight_nonneg ηR β s)
            (tsum_nonneg fun _ ↦ norm_nonneg _)) fun s ↦
          mul_le_mul_of_nonneg_left (summable_kraus_pair ψtot V k l k l s).2
            (reservoirGibbsWeight_nonneg ηR β s)
      rw [show z = reducedThermalChannel ψtot ηR V β (Matrix.single k l 1) k l from
        coherenceEigenvalue_def ψtot ηR V β k l, reducedThermalChannel_apply]
      refine (norm_tsum_le_tsum_norm hs_out).trans
        (Summable.tsum_le_tsum (fun s ↦ ?_) hs_out hs_dom)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (reservoirGibbsWeight_nonneg ηR β s)]
      refine mul_le_mul_of_nonneg_left ?_ (reservoirGibbsWeight_nonneg ηR β s)
      simp_rw [thermalKrausBlock_single_sandwich_apply]
      exact norm_tsum_le_tsum_norm (summable_kraus_pair ψtot V k l k l s).1
    have hinner_le (s : κ) :
        2 * u * v * (∑' r : κ,
          ‖⟪ψtot (k, r), V (ψtot (k, s))⟫_ℂ * star ⟪ψtot (l, r), V (ψtot (l, s))⟫_ℂ‖) ≤
          u ^ 2 * (∑' r : κ, ‖⟪ψtot (k, r), V (ψtot (k, s))⟫_ℂ‖ ^ 2) +
            v ^ 2 * (∑' r : κ, ‖⟪ψtot (l, r), V (ψtot (l, s))⟫_ℂ‖ ^ 2) := by
      have hk := (summable_norm_sq_kraus_row ψtot (V (ψtot (k, s))) k).1
      have hl := (summable_norm_sq_kraus_row ψtot (V (ψtot (l, s))) l).1
      rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
        ← (hk.mul_left (u ^ 2)).tsum_add (hl.mul_left (v ^ 2))]
      refine Summable.tsum_le_tsum (fun r ↦ ?_)
        ((summable_kraus_pair ψtot V k l k l s).1.mul_left (2 * u * v))
        ((hk.mul_left (u ^ 2)).add (hl.mul_left (v ^ 2)))
      rw [norm_mul, norm_star]
      nlinarith [sq_nonneg (u * ‖⟪ψtot (k, r), V (ψtot (k, s))⟫_ℂ‖ -
        v * ‖⟪ψtot (l, r), V (ψtot (l, s))⟫_ℂ‖)]
    have hdom_s := ((hsum_diag k).mul_left (u ^ 2)).add ((hsum_diag l).mul_left (v ^ 2))
    have hlhs_s : Summable fun s : κ ↦ 2 * u * v * (reservoirGibbsWeight ηR β s *
        ∑' r : κ, ‖⟪ψtot (k, r), V (ψtot (k, s))⟫_ℂ *
          star ⟪ψtot (l, r), V (ψtot (l, s))⟫_ℂ‖) := by
      refine hdom_s.of_nonneg_of_le (fun s ↦ mul_nonneg (by positivity)
        (mul_nonneg (reservoirGibbsWeight_nonneg ηR β s)
          (tsum_nonneg fun _ ↦ norm_nonneg _))) fun s ↦ ?_
      have hs := mul_le_mul_of_nonneg_left (hinner_le s) (reservoirGibbsWeight_nonneg ηR β s)
      linarith
    calc 2 * u * v * ‖z‖
        ≤ 2 * u * v * ∑' s : κ, reservoirGibbsWeight ηR β s *
            ∑' r : κ, ‖⟪ψtot (k, r), V (ψtot (k, s))⟫_ℂ *
              star ⟪ψtot (l, r), V (ψtot (l, s))⟫_ℂ‖ :=
          mul_le_mul_of_nonneg_left hnorm_z (by positivity)
      _ = ∑' s : κ, 2 * u * v * (reservoirGibbsWeight ηR β s *
            ∑' r : κ, ‖⟪ψtot (k, r), V (ψtot (k, s))⟫_ℂ *
              star ⟪ψtot (l, r), V (ψtot (l, s))⟫_ℂ‖) := tsum_mul_left.symm
      _ ≤ ∑' s : κ, (u ^ 2 * (reservoirGibbsWeight ηR β s *
              ∑' r : κ, ‖⟪ψtot (k, r), V (ψtot (k, s))⟫_ℂ‖ ^ 2) +
            v ^ 2 * (reservoirGibbsWeight ηR β s *
              ∑' r : κ, ‖⟪ψtot (l, r), V (ψtot (l, s))⟫_ℂ‖ ^ 2)) := by
          refine Summable.tsum_le_tsum (fun s ↦ ?_) hlhs_s hdom_s
          have hs := mul_le_mul_of_nonneg_left (hinner_le s) (reservoirGibbsWeight_nonneg ηR β s)
          linarith
      _ = u ^ 2 * gkk + v ^ 2 * gll := by
          rw [((hsum_diag k).mul_left (u ^ 2)).tsum_add ((hsum_diag l).mul_left (v ^ 2)),
            tsum_mul_left, tsum_mul_left, ← channelStochasticMatrix_eq_tsum,
            ← channelStochasticMatrix_eq_tsum]
  rcases eq_or_lt_of_le hgll_nn with hgll0 | hgll_pos
  · have h0 := hquad (norm_nonneg z) (by positivity : 0 ≤ gkk + 1)
    rw [← hgll0, mul_zero, add_zero] at h0
    have hz0 : ‖z‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖z‖]
    linarith [mul_nonneg hgkk_nn hgll_nn]
  · have h1 := hquad hgll_nn (norm_nonneg z)
    nlinarith

private def diagSubspaceEquiv (d : ℕ) : (Fin d → ℂ) ≃ₗ[ℂ] diagSubspace d where
  toFun v := ⟨Matrix.diagonal v, mem_diagSubspace_iff.mpr fun _ _ hij ↦
    Matrix.diagonal_apply_ne _ hij⟩
  map_add' u v := Subtype.ext <| by simp [Matrix.diagonal_add]
  map_smul' c v := Subtype.ext <| by simp [Matrix.diagonal_smul]
  invFun X := fun j ↦ (X : Matrix (Fin d) (Fin d) ℂ) j j
  left_inv v := by ext j; simp
  right_inv X := Subtype.ext <| Matrix.ext fun i j ↦ by
    dsimp only
    by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.diagonal_apply_ne _ hij, (mem_diagSubspace_iff.mp X.2) i j hij]

private lemma conj_restrict_diagSubspace_eq_toLin' {ε : Fin d → ℝ} (hε : Function.Injective ε)
    {ηR : κ → ℝ} {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot}
    (hV : IsEnergyConservingUnitary ε ηR ψtot V) (β : ℝ) :
    (diagSubspaceEquiv d).symm.conj
        ((reducedThermalChannel ψtot ηR V β).restrict
          (diagSubspace_invariant_reducedThermalChannel hε hV β)) =
      ((channelStochasticMatrix ψtot ηR V β).map Complex.ofReal).toLin' := by
  apply LinearMap.ext; intro v; ext j
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_symm, Matrix.toLin'_apply]
  change (↑((reducedThermalChannel ψtot ηR V β).restrict
    (diagSubspace_invariant_reducedThermalChannel hε hV β) (diagSubspaceEquiv d v)) :
    Matrix (Fin d) (Fin d) ℂ) j j = _
  rw [LinearMap.restrict_apply]
  change reducedThermalChannel ψtot ηR V β (Matrix.diagonal v) j j = _
  rw [reducedThermalChannel_diagonal hε hV β v, Matrix.diagonal_apply_eq]

private lemma charpoly_restrict_diagSubspace {ε : Fin d → ℝ} (hε : Function.Injective ε)
    {ηR : κ → ℝ} {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot}
    (hV : IsEnergyConservingUnitary ε ηR ψtot V) (β : ℝ) :
    ((reducedThermalChannel ψtot ηR V β).restrict
      (diagSubspace_invariant_reducedThermalChannel hε hV β)).charpoly =
      ((channelStochasticMatrix ψtot ηR V β).map Complex.ofReal).charpoly := by
  rw [← LinearEquiv.charpoly_conj (diagSubspaceEquiv d).symm,
    conj_restrict_diagSubspace_eq_toLin' hε hV β, Matrix.charpoly_toLin']

private lemma spectrum_restrict_diagSubspace_eq {ε : Fin d → ℝ} (hε : Function.Injective ε)
    {ηR : κ → ℝ} {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot}
    (hV : IsEnergyConservingUnitary ε ηR ψtot V) (β : ℝ) :
    spectrum ℂ ((reducedThermalChannel ψtot ηR V β).restrict
      (diagSubspace_invariant_reducedThermalChannel hε hV β)) =
      spectrum ℂ ((channelStochasticMatrix ψtot ηR V β).map Complex.ofReal) := by
  ext μ
  rw [Module.End.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly,
    charpoly_restrict_diagSubspace hε hV β]

private lemma population_systemGibbs_pos [NeZero d] (ε : Fin d → ℝ) (β : ℝ) (j : Fin d) :
    0 < population (systemGibbs ε β) j := by
  rw [population_systemGibbs]
  have hsum_pos : 0 < ∑ k : Fin d, Real.exp (-β * ε k) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨0, Finset.mem_univ 0⟩
  exact div_pos (Real.exp_pos _) hsum_pos

private abbrev OffDiagIdx (d : ℕ) : Type := {p : Fin d × Fin d // p.1 ≠ p.2}

private def offDiagSubspaceEquiv (d : ℕ) : (OffDiagIdx d → ℂ) ≃ₗ[ℂ] offDiagSubspace d where
  toFun w :=
    ⟨∑ p : OffDiagIdx d, w p • Matrix.single p.1.1 p.1.2 (1 : ℂ),
      mem_offDiagSubspace_iff.mpr fun j ↦ by
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        rw [ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ (p.2 (h1.trans h2.symm)).elim, mul_zero]⟩
  map_add' u v := Subtype.ext <| by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := Subtype.ext <| by simp [Finset.smul_sum, mul_smul]
  invFun X := fun p ↦ (X : Matrix (Fin d) (Fin d) ℂ) p.1.1 p.1.2
  left_inv w := by
    ext p
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp
      rw [ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ (hqp (Subtype.ext (Prod.ext h1 h2))).elim,
        mul_zero]
    · simp
  right_inv X := Subtype.ext <| Matrix.ext fun i j ↦ by
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [(mem_offDiagSubspace_iff.mp X.2) i]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ (p.2 (h1.trans h2.symm)).elim, mul_zero]
    · rw [Finset.sum_eq_single ⟨(i, j), hij⟩]
      · simp
      · intro p _ hp
        rw [ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ (hp (Subtype.ext (Prod.ext h1 h2))).elim,
          mul_zero]
      · simp

private lemma conj_restrict_offDiagSubspace_eq_toLin' {ε : Fin d → ℝ} (hε : Function.Injective ε)
    (hBohr : HasDistinctNonzeroBohrEnergies ε) {ηR : κ → ℝ}
    {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot}
    (hV : IsEnergyConservingUnitary ε ηR ψtot V) (β : ℝ) :
    (offDiagSubspaceEquiv d).symm.conj
        ((reducedThermalChannel ψtot ηR V β).restrict
          (offDiagSubspace_invariant_reducedThermalChannel hε hV β)) =
      (Matrix.diagonal fun p : OffDiagIdx d ↦
        coherenceEigenvalue ψtot ηR V β p.1.1 p.1.2).toLin' := by
  apply LinearMap.ext; intro w; ext p
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_symm, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  change (↑((reducedThermalChannel ψtot ηR V β).restrict
    (offDiagSubspace_invariant_reducedThermalChannel hε hV β) (offDiagSubspaceEquiv d w)) :
    Matrix (Fin d) (Fin d) ℂ) p.1.1 p.1.2 = _
  rw [LinearMap.restrict_apply]
  change (reducedThermalChannel ψtot ηR V β
    (∑ q : OffDiagIdx d, w q • Matrix.single q.1.1 q.1.2 (1 : ℂ))) p.1.1 p.1.2 = _
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single p]
  · rw [reducedThermalChannel_single_eq_smul hε hBohr hV β p.2]
    simp [mul_comm]
  · intro q _ hqp
    rw [reducedThermalChannel_single_eq_smul hε hBohr hV β q.2, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul,
      ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ (hqp (Subtype.ext (Prod.ext h1 h2))).elim,
      mul_zero, mul_zero]
  · simp

private lemma charpoly_restrict_offDiagSubspace {ε : Fin d → ℝ} (hε : Function.Injective ε)
    (hBohr : HasDistinctNonzeroBohrEnergies ε) {ηR : κ → ℝ}
    {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot}
    (hV : IsEnergyConservingUnitary ε ηR ψtot V) (β : ℝ) :
    ((reducedThermalChannel ψtot ηR V β).restrict
      (offDiagSubspace_invariant_reducedThermalChannel hε hV β)).charpoly =
      ∏ p : OffDiagIdx d,
        (Polynomial.X - Polynomial.C (coherenceEigenvalue ψtot ηR V β p.1.1 p.1.2)) := by
  rw [← LinearEquiv.charpoly_conj (offDiagSubspaceEquiv d).symm,
    conj_restrict_offDiagSubspace_eq_toLin' hε hBohr hV β, Matrix.charpoly_toLin',
    Matrix.charpoly_diagonal]

private lemma mem_spectrum_restrict_offDiagSubspace_iff {ε : Fin d → ℝ}
    (hε : Function.Injective ε) (hBohr : HasDistinctNonzeroBohrEnergies ε) {ηR : κ → ℝ}
    {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot}
    (hV : IsEnergyConservingUnitary ε ηR ψtot V) (β : ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ ((reducedThermalChannel ψtot ηR V β).restrict
      (offDiagSubspace_invariant_reducedThermalChannel hε hV β)) ↔
      ∃ j k : Fin d, j ≠ k ∧ μ = coherenceEigenvalue ψtot ηR V β j k := by
  rw [Module.End.mem_spectrum_iff_isRoot_charpoly,
    charpoly_restrict_offDiagSubspace hε hBohr hV β, Polynomial.IsRoot.def, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨⟨⟨j, k⟩, hjk⟩, _, h0⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at h0
    exact ⟨j, k, hjk, h0⟩
  · rintro ⟨j, k, hjk, rfl⟩
    exact ⟨⟨(j, k), hjk⟩, Finset.mem_univ _, by simp⟩

private lemma charpoly_reducedThermalChannel_eq_mul {ε : Fin d → ℝ} (hε : Function.Injective ε)
    {ηR : κ → ℝ} {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot}
    (hV : IsEnergyConservingUnitary ε ηR ψtot V) (β : ℝ) :
    (reducedThermalChannel ψtot ηR V β).charpoly =
      ((reducedThermalChannel ψtot ηR V β).restrict
        (diagSubspace_invariant_reducedThermalChannel hε hV β)).charpoly *
      ((reducedThermalChannel ψtot ηR V β).restrict
        (offDiagSubspace_invariant_reducedThermalChannel hε hV β)).charpoly := by
  let hD := diagSubspace_invariant_reducedThermalChannel hε hV β
  let hO := offDiagSubspace_invariant_reducedThermalChannel hε hV β
  let e := Submodule.prodEquivOfIsCompl (diagSubspace d) (offDiagSubspace d)
    (isCompl_diagSubspace_offDiagSubspace d)
  have hconj : e.symm.conj (reducedThermalChannel ψtot ηR V β) =
      ((reducedThermalChannel ψtot ηR V β).restrict hD).prodMap
        ((reducedThermalChannel ψtot ηR V β).restrict hO) := by
    apply LinearMap.ext; rintro ⟨xD, xO⟩
    apply e.injective
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, LinearMap.prodMap_apply]
    simp only [e, Submodule.coe_prodEquivOfIsCompl', map_add, LinearMap.restrict_apply]
  rw [← LinearEquiv.charpoly_conj e.symm, hconj, LinearMap.charpoly_prodMap]

/-- Algebraic simplicity (`rootMultiplicity 1 = 1`) of the peripheral eigenvalue `1` of
`\Phi|_{\mathcal{D}}` when `channelStochasticMatrix` is primitive. -/
theorem rootMultiplicity_one_restrict_diagSubspace_of_isPrimitive [NeZero d] [Nonempty κ]
    {ε : Fin d → ℝ} (hε : Function.Injective ε) {ηR : κ → ℝ}
    {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r)))
    (hV : IsEnergyConservingUnitary ε ηR ψtot V)
    (hprim : (channelStochasticMatrix ψtot ηR V β).IsPrimitive) :
    ((reducedThermalChannel ψtot ηR V β).restrict
      (diagSubspace_invariant_reducedThermalChannel hε hV β)).charpoly.rootMultiplicity 1 = 1 := by
  have hGv : channelStochasticMatrix ψtot ηR V β *ᵥ population (systemGibbs ε β) =
      (1 : ℝ) • population (systemGibbs ε β) := by
    rw [one_smul]; exact channelStochasticMatrix_mulVec_population_systemGibbs hZ hV
  have hreal := hprim.isIrreducible.rootMultiplicity_charpoly_eq_one
    (population_systemGibbs_pos ε β) hGv
  have hmap : (channelStochasticMatrix ψtot ηR V β).map Complex.ofReal =
      (channelStochasticMatrix ψtot ηR V β).map (algebraMap ℝ ℂ) := rfl
  rw [charpoly_restrict_diagSubspace hε hV β, hmap,
    Matrix.charpoly_map _ (algebraMap ℝ ℂ),
    show (1 : ℂ) = algebraMap ℝ ℂ 1 from (map_one _).symm,
    ← Polynomial.eq_rootMultiplicity_map (RingHom.injective (algebraMap ℝ ℂ)) 1]
  exact hreal

/-- On `diagSubspace d`, the fixed-point space of `reducedThermalChannel` under a primitive
`channelStochasticMatrix` is one-dimensional and spanned by `systemGibbs ε β`. -/
theorem restrict_diagSubspace_eq_self_iff_of_isPrimitive [NeZero d] [Nonempty κ]
    {ε : Fin d → ℝ} (hε : Function.Injective ε) {ηR : κ → ℝ}
    {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r)))
    (hV : IsEnergyConservingUnitary ε ηR ψtot V)
    (hprim : (channelStochasticMatrix ψtot ηR V β).IsPrimitive) (X : diagSubspace d) :
    (reducedThermalChannel ψtot ηR V β).restrict
      (diagSubspace_invariant_reducedThermalChannel hε hV β) X = X ↔
      ∃ c : ℂ, (X : Matrix (Fin d) (Fin d) ℂ) = c • systemGibbs ε β := by
  constructor
  · intro hfix
    have hdiag : (X : Matrix (Fin d) (Fin d) ℂ) = Matrix.diagonal fun j ↦ (X : Matrix _ _ ℂ) j j :=
      Matrix.ext fun i j ↦ by
        by_cases hij : i = j
        · subst hij; simp
        · rw [(mem_diagSubspace_iff.mp X.2) i j hij, Matrix.diagonal_apply_ne _ hij]
    have hfix_val : reducedThermalChannel ψtot ηR V β (X : Matrix (Fin d) (Fin d) ℂ) = X := by
      simpa only [LinearMap.restrict_apply] using congrArg Subtype.val hfix
    have hvec : (channelStochasticMatrix ψtot ηR V β).map Complex.ofReal *ᵥ
        (fun j ↦ (X : Matrix _ _ ℂ) j j) = ((1 : ℝ) : ℂ) • fun j ↦ (X : Matrix _ _ ℂ) j j := by
      ext j
      have hj := congrArg (fun Z : Matrix (Fin d) (Fin d) ℂ ↦ Z j j) hfix_val
      conv_lhs at hj => rw [hdiag]
      rw [reducedThermalChannel_diagonal hε hV, Matrix.diagonal_apply_eq] at hj
      simpa using hj
    have hGv : channelStochasticMatrix ψtot ηR V β *ᵥ population (systemGibbs ε β) =
        (1 : ℝ) • population (systemGibbs ε β) := by
      rw [one_smul]; exact channelStochasticMatrix_mulVec_population_systemGibbs hZ hV
    obtain ⟨c, hc⟩ := hprim.isIrreducible.exists_eq_smul_of_map_mulVec_eq_smul
      (population_systemGibbs_pos ε β) hGv hvec
    refine ⟨c, ?_⟩
    rw [hdiag, hc]
    ext i j; by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, Pi.smul_apply, population_systemGibbs]
      simp
    · simp [hij]
  · rintro ⟨c, hc⟩
    apply Subtype.ext
    change reducedThermalChannel ψtot ηR V β (X : Matrix (Fin d) (Fin d) ℂ) = X
    rw [hc, map_smul, reducedThermalChannel_systemGibbs hZ hV]

/-- Every eigenvalue `\mu \neq 1` of `\Phi|_{\mathcal{D}}` has modulus strictly less than `1` when
`channelStochasticMatrix` is primitive. -/
theorem norm_lt_one_of_mem_spectrum_restrict_diagSubspace_of_isPrimitive [NeZero d] [Nonempty κ]
    {ε : Fin d → ℝ} (hε : Function.Injective ε) {ηR : κ → ℝ}
    {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r)))
    (hV : IsEnergyConservingUnitary ε ηR ψtot V)
    (hprim : (channelStochasticMatrix ψtot ηR V β).IsPrimitive) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((reducedThermalChannel ψtot ηR V β).restrict
      (diagSubspace_invariant_reducedThermalChannel hε hV β))) (hμ1 : μ ≠ 1) :
    ‖μ‖ < 1 := by
  rw [spectrum_restrict_diagSubspace_eq hε hV β] at hμ
  have hGv : channelStochasticMatrix ψtot ηR V β *ᵥ population (systemGibbs ε β) =
      (1 : ℝ) • population (systemGibbs ε β) := by
    rw [one_smul]; exact channelStochasticMatrix_mulVec_population_systemGibbs hZ hV
  exact hprim.norm_lt_of_mem_spectrum (population_systemGibbs_pos ε β) hGv hμ
    (by simpa using hμ1)

/-- Algebraic simplicity of `1` for `\Phi|_{\mathcal{D}}` when all entries of
`channelStochasticMatrix` are strictly positive. -/
theorem rootMultiplicity_one_restrict_diagSubspace_of_pos [NeZero d] [Nonempty κ]
    {ε : Fin d → ℝ} (hε : Function.Injective ε) {ηR : κ → ℝ}
    {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r)))
    (hV : IsEnergyConservingUnitary ε ηR ψtot V)
    (hpos : ∀ j j' : Fin d, 0 < channelStochasticMatrix ψtot ηR V β j j') :
    ((reducedThermalChannel ψtot ηR V β).restrict
      (diagSubspace_invariant_reducedThermalChannel hε hV β)).charpoly.rootMultiplicity 1 = 1 :=
  rootMultiplicity_one_restrict_diagSubspace_of_isPrimitive hε hZ hV (isPrimitive_of_pos hpos)

/-- Uniqueness up to scalar multiples of the Gibbs fixed point on `diagSubspace d` when all entries
of `channelStochasticMatrix` are strictly positive. -/
theorem restrict_diagSubspace_eq_self_iff_of_pos [NeZero d] [Nonempty κ]
    {ε : Fin d → ℝ} (hε : Function.Injective ε) {ηR : κ → ℝ}
    {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r)))
    (hV : IsEnergyConservingUnitary ε ηR ψtot V)
    (hpos : ∀ j j' : Fin d, 0 < channelStochasticMatrix ψtot ηR V β j j') (X : diagSubspace d) :
    (reducedThermalChannel ψtot ηR V β).restrict
      (diagSubspace_invariant_reducedThermalChannel hε hV β) X = X ↔
      ∃ c : ℂ, (X : Matrix (Fin d) (Fin d) ℂ) = c • systemGibbs ε β :=
  restrict_diagSubspace_eq_self_iff_of_isPrimitive hε hZ hV (isPrimitive_of_pos hpos) X

/-- Strict peripheral spectral gap on `diagSubspace d` when all entries of
`channelStochasticMatrix` are strictly positive. -/
theorem norm_lt_one_of_mem_spectrum_restrict_diagSubspace_of_pos [NeZero d] [Nonempty κ]
    {ε : Fin d → ℝ} (hε : Function.Injective ε) {ηR : κ → ℝ}
    {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r)))
    (hV : IsEnergyConservingUnitary ε ηR ψtot V)
    (hpos : ∀ j j' : Fin d, 0 < channelStochasticMatrix ψtot ηR V β j j') {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((reducedThermalChannel ψtot ηR V β).restrict
      (diagSubspace_invariant_reducedThermalChannel hε hV β))) (hμ1 : μ ≠ 1) :
    ‖μ‖ < 1 :=
  norm_lt_one_of_mem_spectrum_restrict_diagSubspace_of_isPrimitive hε hZ hV
    (isPrimitive_of_pos hpos) hμ hμ1

/-- Algebraic simplicity of `1` for `\Psi|_{\mathcal{D}}` when all entries of
`dualStochasticMatrix` are strictly positive. -/
theorem rootMultiplicity_one_dualThermalChannel_restrict_diagSubspace_of_pos [NeZero d]
    [Nonempty κ] {ε : Fin d → ℝ} (hε : Function.Injective ε) {ηR : κ → ℝ}
    {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r)))
    (hV : IsEnergyConservingUnitary ε ηR ψtot V)
    (hpos : ∀ j j' : Fin d, 0 < dualStochasticMatrix ψtot ηR V β j j') :
    ((dualThermalChannel ψtot ηR V β).restrict
      (diagSubspace_invariant_dualThermalChannel hε hV β)).charpoly.rootMultiplicity 1 = 1 :=
  rootMultiplicity_one_restrict_diagSubspace_of_pos hε hZ hV.symm hpos

/-- Uniqueness up to scalar multiples of the Gibbs fixed point of `\Psi|_{\mathcal{D}}` when all
entries of `dualStochasticMatrix` are strictly positive. -/
theorem dualThermalChannel_restrict_diagSubspace_eq_self_iff_of_pos [NeZero d] [Nonempty κ]
    {ε : Fin d → ℝ} (hε : Function.Injective ε) {ηR : κ → ℝ}
    {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r)))
    (hV : IsEnergyConservingUnitary ε ηR ψtot V)
    (hpos : ∀ j j' : Fin d, 0 < dualStochasticMatrix ψtot ηR V β j j') (X : diagSubspace d) :
    (dualThermalChannel ψtot ηR V β).restrict
      (diagSubspace_invariant_dualThermalChannel hε hV β) X = X ↔
      ∃ c : ℂ, (X : Matrix (Fin d) (Fin d) ℂ) = c • systemGibbs ε β :=
  restrict_diagSubspace_eq_self_iff_of_pos hε hZ hV.symm hpos X

/-- Strict peripheral spectral gap on `diagSubspace d` for `dualThermalChannel` when all entries of
`dualStochasticMatrix` are strictly positive. -/
theorem norm_lt_one_of_mem_spectrum_dualThermalChannel_restrict_diagSubspace_of_pos [NeZero d]
    [Nonempty κ] {ε : Fin d → ℝ} (hε : Function.Injective ε) {ηR : κ → ℝ}
    {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r)))
    (hV : IsEnergyConservingUnitary ε ηR ψtot V)
    (hpos : ∀ j j' : Fin d, 0 < dualStochasticMatrix ψtot ηR V β j j') {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((dualThermalChannel ψtot ηR V β).restrict
      (diagSubspace_invariant_dualThermalChannel hε hV β))) (hμ1 : μ ≠ 1) :
    ‖μ‖ < 1 :=
  norm_lt_one_of_mem_spectrum_restrict_diagSubspace_of_pos hε hZ hV.symm hpos hμ hμ1

/-- Strict contraction `|z_{k,l}| < 1` (`k \neq l`) of every off-diagonal coherence eigenvalue when
`channelStochasticMatrix` is primitive. -/
theorem norm_coherenceEigenvalue_lt_one_of_isPrimitive [Nonempty κ]
    {ε : Fin d → ℝ} (hε : Function.Injective ε) (hBohr : HasDistinctNonzeroBohrEnergies ε)
    {ηR : κ → ℝ} {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r)))
    (hV : IsEnergyConservingUnitary ε ηR ψtot V)
    (hprim : (channelStochasticMatrix ψtot ηR V β).IsPrimitive) {k l : Fin d} (hkl : k ≠ l) :
    ‖coherenceEigenvalue ψtot ηR V β k l‖ < 1 := by
  have : NeZero d := ⟨Nat.ne_of_gt (k.pos)⟩
  have hle := norm_coherenceEigenvalue_le_one hε hBohr hZ hV hkl
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  let G := channelStochasticMatrix ψtot ηR V β
  have hcs : 1 ≤ G k k * G l l := by
    have h := norm_sq_coherenceEigenvalue_le ψtot ηR V β k l
    rwa [heq, one_pow] at h
  have hgkk_le : G k k ≤ 1 := by
    rw [← sum_channelStochasticMatrix_col ψtot V hZ k]
    exact Finset.single_le_sum (fun j _ ↦ channelStochasticMatrix_nonneg ψtot ηR V β j k)
      (Finset.mem_univ k)
  have hgll_le : G l l ≤ 1 := by
    rw [← sum_channelStochasticMatrix_col ψtot V hZ l]
    exact Finset.single_le_sum (fun j _ ↦ channelStochasticMatrix_nonneg ψtot ηR V β j l)
      (Finset.mem_univ l)
  have hgkk_eq : G k k = 1 := by
    nlinarith [channelStochasticMatrix_nonneg ψtot ηR V β k k,
      channelStochasticMatrix_nonneg ψtot ηR V β l l]
  have hcol_zero : ∀ j : Fin d, j ≠ k → G j k = 0 := by
    intro j hjk
    by_contra hne
    have hj_pos : 0 < G j k := lt_of_le_of_ne (channelStochasticMatrix_nonneg ψtot ηR V β j k)
      (Ne.symm hne)
    have hsum := sum_channelStochasticMatrix_col ψtot V hZ k
    have hgt : G k k + G j k ≤ ∑ m : Fin d, G m k := by
      have hpair : ∑ m ∈ ({k, j} : Finset (Fin d)), G m k = G k k + G j k :=
        Finset.sum_pair hjk.symm
      rw [← hpair]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun m _ _ ↦ channelStochasticMatrix_nonneg ψtot ηR V β m k
    linarith
  have hGe_k : G *ᵥ Pi.single k (1 : ℝ) = (1 : ℝ) • Pi.single k (1 : ℝ) := by
    ext j
    rw [one_smul]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single k]
    · by_cases hjk : j = k
      · subst hjk; simp [hgkk_eq]
      · simp [Pi.single_eq_of_ne hjk, hcol_zero j hjk]
    · intro m _ hmk; simp [Pi.single_eq_of_ne hmk]
    · simp
  have hGv : G *ᵥ population (systemGibbs ε β) = (1 : ℝ) • population (systemGibbs ε β) := by
    rw [one_smul]; exact channelStochasticMatrix_mulVec_population_systemGibbs hZ hV
  obtain ⟨c, hc⟩ := hprim.isIrreducible.exists_eq_smul_of_mulVec_eq_smul
    (population_systemGibbs_pos ε β) hGv hGe_k
  have hck : 1 = c * population (systemGibbs ε β) k := by
    simpa using congrFun hc k
  have hcl : 0 = c * population (systemGibbs ε β) l := by
    simpa [Pi.single_eq_of_ne hkl.symm] using congrFun hc l
  have hc_ne : c ≠ 0 := fun hc0 ↦ by rw [hc0, zero_mul] at hck; exact one_ne_zero hck
  exact mul_ne_zero hc_ne (population_systemGibbs_pos ε β l).ne' hcl.symm

/-- Open unit-disk inclusion `\sigma(\Phi|_{\mathcal{O}}) \subseteq \{z \in \mathbb{C} : |z| < 1\}`
under primitive `channelStochasticMatrix` and distinct nonzero Bohr energies. -/
theorem spectrum_restrict_offDiagSubspace_subset_ball_of_isPrimitive [Nonempty κ]
    {ε : Fin d → ℝ} (hε : Function.Injective ε) (hBohr : HasDistinctNonzeroBohrEnergies ε)
    {ηR : κ → ℝ} {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r)))
    (hV : IsEnergyConservingUnitary ε ηR ψtot V)
    (hprim : (channelStochasticMatrix ψtot ηR V β).IsPrimitive) :
    spectrum ℂ ((reducedThermalChannel ψtot ηR V β).restrict
      (offDiagSubspace_invariant_reducedThermalChannel hε hV β)) ⊆ Metric.ball (0 : ℂ) 1 := by
  intro μ hμ
  obtain ⟨j, k, hjk, rfl⟩ := (mem_spectrum_restrict_offDiagSubspace_iff hε hBohr hV β μ).mp hμ
  simpa [Metric.mem_ball, dist_zero_right] using
    norm_coherenceEigenvalue_lt_one_of_isPrimitive hε hBohr hZ hV hprim hjk

/-- Open unit-disk inclusion `\sigma(\Phi|_{\mathcal{O}}) \subseteq \{z \in \mathbb{C} : |z| < 1\}`
when all entries of `channelStochasticMatrix` are strictly positive. -/
theorem spectrum_restrict_offDiagSubspace_subset_ball_of_pos [Nonempty κ]
    {ε : Fin d → ℝ} (hε : Function.Injective ε) (hBohr : HasDistinctNonzeroBohrEnergies ε)
    {ηR : κ → ℝ} {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r)))
    (hV : IsEnergyConservingUnitary ε ηR ψtot V)
    (hpos : ∀ j j' : Fin d, 0 < channelStochasticMatrix ψtot ηR V β j j') :
    spectrum ℂ ((reducedThermalChannel ψtot ηR V β).restrict
      (offDiagSubspace_invariant_reducedThermalChannel hε hV β)) ⊆ Metric.ball (0 : ℂ) 1 :=
  spectrum_restrict_offDiagSubspace_subset_ball_of_isPrimitive hε hBohr hZ hV
    (isPrimitive_of_pos hpos)

/-- Open unit-disk inclusion `\sigma(\Psi|_{\mathcal{O}}) \subseteq \{z \in \mathbb{C} : |z| < 1\}`
for `dualThermalChannel` when all entries of `dualStochasticMatrix` are strictly positive. -/
theorem spectrum_dualThermalChannel_restrict_offDiagSubspace_subset_ball_of_pos [Nonempty κ]
    {ε : Fin d → ℝ} (hε : Function.Injective ε) (hBohr : HasDistinctNonzeroBohrEnergies ε)
    {ηR : κ → ℝ} {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r)))
    (hV : IsEnergyConservingUnitary ε ηR ψtot V)
    (hpos : ∀ j j' : Fin d, 0 < dualStochasticMatrix ψtot ηR V β j j') :
    spectrum ℂ ((dualThermalChannel ψtot ηR V β).restrict
      (offDiagSubspace_invariant_dualThermalChannel hε hV β)) ⊆ Metric.ball (0 : ℂ) 1 :=
  spectrum_restrict_offDiagSubspace_subset_ball_of_pos hε hBohr hZ hV.symm hpos

/-- Algebraic simplicity (`rootMultiplicity 1 = 1`) of the eigenvalue `1` of the full channel
`reducedThermalChannel` under primitive `channelStochasticMatrix` and distinct nonzero Bohr
energies. -/
theorem rootMultiplicity_one_reducedThermalChannel_of_isPrimitive [NeZero d] [Nonempty κ]
    {ε : Fin d → ℝ} (hε : Function.Injective ε) (hBohr : HasDistinctNonzeroBohrEnergies ε)
    {ηR : κ → ℝ} {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r)))
    (hV : IsEnergyConservingUnitary ε ηR ψtot V)
    (hprim : (channelStochasticMatrix ψtot ηR V β).IsPrimitive) :
    (reducedThermalChannel ψtot ηR V β).charpoly.rootMultiplicity 1 = 1 := by
  have hO_zero : ((reducedThermalChannel ψtot ηR V β).restrict
      (offDiagSubspace_invariant_reducedThermalChannel hε hV β)).charpoly.rootMultiplicity 1 =
      0 := by
    refine Polynomial.rootMultiplicity_eq_zero fun hroot ↦ ?_
    have hmem := (Module.End.mem_spectrum_iff_isRoot_charpoly _ (1 : ℂ)).mpr hroot
    have hlt := spectrum_restrict_offDiagSubspace_subset_ball_of_isPrimitive hε hBohr hZ hV hprim
      hmem
    simp [Metric.mem_ball] at hlt
  rw [charpoly_reducedThermalChannel_eq_mul hε hV β,
    Polynomial.rootMultiplicity_mul
      ((LinearMap.charpoly_monic _).mul (LinearMap.charpoly_monic _)).ne_zero,
    rootMultiplicity_one_restrict_diagSubspace_of_isPrimitive hε hZ hV hprim, hO_zero, add_zero]

/-- On the full matrix algebra `Matrix (Fin d) (Fin d) ℂ`, the fixed points of
`reducedThermalChannel` under primitive `channelStochasticMatrix` and distinct nonzero Bohr
energies are precisely scalar multiples of `systemGibbs ε β`. -/
theorem reducedThermalChannel_eq_self_iff_of_isPrimitive [NeZero d] [Nonempty κ]
    {ε : Fin d → ℝ} (hε : Function.Injective ε) (hBohr : HasDistinctNonzeroBohrEnergies ε)
    {ηR : κ → ℝ} {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r)))
    (hV : IsEnergyConservingUnitary ε ηR ψtot V)
    (hprim : (channelStochasticMatrix ψtot ηR V β).IsPrimitive)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    reducedThermalChannel ψtot ηR V β X = X ↔ ∃ c : ℂ, X = c • systemGibbs ε β := by
  constructor
  · intro hfix
    let Xd : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun j ↦ X j j
    let Xo : Matrix (Fin d) (Fin d) ℂ := X - Xd
    have hXd : Xd ∈ diagSubspace d :=
      mem_diagSubspace_iff.mpr fun _ _ hij ↦ Matrix.diagonal_apply_ne _ hij
    have hXo : Xo ∈ offDiagSubspace d := mem_offDiagSubspace_iff.mpr fun j ↦ by simp [Xo, Xd]
    have hsum : Xd + Xo = X := add_sub_cancel Xd X
    have hsplit : (reducedThermalChannel ψtot ηR V β Xd - Xd) +
        (reducedThermalChannel ψtot ηR V β Xo - Xo) = 0 := by
      calc (reducedThermalChannel ψtot ηR V β Xd - Xd) +
            (reducedThermalChannel ψtot ηR V β Xo - Xo)
          = reducedThermalChannel ψtot ηR V β (Xd + Xo) - (Xd + Xo) := by
              rw [map_add]; abel
        _ = 0 := by rw [hsum, hfix, sub_self]
    have hmemD : reducedThermalChannel ψtot ηR V β Xd - Xd ∈ diagSubspace d :=
      (diagSubspace d).sub_mem
        (diagSubspace_invariant_reducedThermalChannel hε hV β Xd hXd) hXd
    have hmemO : reducedThermalChannel ψtot ηR V β Xo - Xo ∈ offDiagSubspace d :=
      (offDiagSubspace d).sub_mem
        (offDiagSubspace_invariant_reducedThermalChannel hε hV β Xo hXo) hXo
    have hXo_zero : Xo = 0 := by
      have hsubO : reducedThermalChannel ψtot ηR V β Xo - Xo = 0 := by
        have hbot : reducedThermalChannel ψtot ηR V β Xo - Xo ∈
            diagSubspace d ⊓ offDiagSubspace d :=
          ⟨by
            have : reducedThermalChannel ψtot ηR V β Xo - Xo =
                -(reducedThermalChannel ψtot ηR V β Xd - Xd) := eq_neg_of_add_eq_zero_right hsplit
            rw [this]; exact (diagSubspace d).neg_mem hmemD, hmemO⟩
        rwa [(isCompl_diagSubspace_offDiagSubspace d).inf_eq_bot, Submodule.mem_bot] at hbot
      have hfixO : (reducedThermalChannel ψtot ηR V β).restrict
          (offDiagSubspace_invariant_reducedThermalChannel hε hV β) ⟨Xo, hXo⟩ = ⟨Xo, hXo⟩ :=
        Subtype.ext (sub_eq_zero.mp hsubO)
      by_contra hne
      have hev : (1 : ℂ) ∈ spectrum ℂ ((reducedThermalChannel ψtot ηR V β).restrict
          (offDiagSubspace_invariant_reducedThermalChannel hε hV β)) := by
        rw [← Module.End.hasEigenvalue_iff_mem_spectrum]
        refine Module.End.hasEigenvalue_of_hasEigenvector (x := ⟨Xo, hXo⟩) ⟨?_, ?_⟩
        · rw [Module.End.mem_eigenspace_iff, one_smul]; exact hfixO
        · exact fun h0 ↦ hne (congrArg Subtype.val h0)
      have hlt := spectrum_restrict_offDiagSubspace_subset_ball_of_isPrimitive hε hBohr hZ hV
        hprim hev
      simp [Metric.mem_ball] at hlt
    have hXd_eq : X = Xd := by rw [← hsum, hXo_zero, add_zero]
    rw [hXd_eq] at hfix ⊢
    exact (restrict_diagSubspace_eq_self_iff_of_isPrimitive hε hZ hV hprim ⟨Xd, hXd⟩).mp
      (Subtype.ext hfix)
  · rintro ⟨c, rfl⟩
    rw [map_smul, reducedThermalChannel_systemGibbs hZ hV]

/-- Strict peripheral spectral gap `‖μ‖ < 1` for all eigenvalues `\mu \neq 1` of the full channel
`reducedThermalChannel` under primitive `channelStochasticMatrix` and distinct nonzero Bohr
energies. -/
theorem norm_lt_one_of_mem_spectrum_reducedThermalChannel_of_isPrimitive [NeZero d] [Nonempty κ]
    {ε : Fin d → ℝ} (hε : Function.Injective ε) (hBohr : HasDistinctNonzeroBohrEnergies ε)
    {ηR : κ → ℝ} {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r)))
    (hV : IsEnergyConservingUnitary ε ηR ψtot V)
    (hprim : (channelStochasticMatrix ψtot ηR V β).IsPrimitive) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (reducedThermalChannel ψtot ηR V β)) (hμ1 : μ ≠ 1) :
    ‖μ‖ < 1 := by
  rw [Module.End.mem_spectrum_iff_isRoot_charpoly, charpoly_reducedThermalChannel_eq_mul hε hV β,
    Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero, ← Polynomial.IsRoot.def,
    ← Polynomial.IsRoot.def, ← Module.End.mem_spectrum_iff_isRoot_charpoly,
    ← Module.End.mem_spectrum_iff_isRoot_charpoly] at hμ
  rcases hμ with hD | hO
  · exact norm_lt_one_of_mem_spectrum_restrict_diagSubspace_of_isPrimitive hε hZ hV hprim hD hμ1
  · have hlt := spectrum_restrict_offDiagSubspace_subset_ball_of_isPrimitive hε hBohr hZ hV hprim hO
    simpa [Metric.mem_ball, dist_zero_right] using hlt

/-- Algebraic simplicity of `1` for `reducedThermalChannel` when all entries of
`channelStochasticMatrix` are strictly positive. -/
theorem rootMultiplicity_one_reducedThermalChannel_of_pos [NeZero d] [Nonempty κ]
    {ε : Fin d → ℝ} (hε : Function.Injective ε) (hBohr : HasDistinctNonzeroBohrEnergies ε)
    {ηR : κ → ℝ} {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r)))
    (hV : IsEnergyConservingUnitary ε ηR ψtot V)
    (hpos : ∀ j j' : Fin d, 0 < channelStochasticMatrix ψtot ηR V β j j') :
    (reducedThermalChannel ψtot ηR V β).charpoly.rootMultiplicity 1 = 1 :=
  rootMultiplicity_one_reducedThermalChannel_of_isPrimitive hε hBohr hZ hV (isPrimitive_of_pos hpos)

/-- Uniqueness up to scalar multiples of the Gibbs fixed point of `reducedThermalChannel` when all
entries of `channelStochasticMatrix` are strictly positive. -/
theorem reducedThermalChannel_eq_self_iff_of_pos [NeZero d] [Nonempty κ]
    {ε : Fin d → ℝ} (hε : Function.Injective ε) (hBohr : HasDistinctNonzeroBohrEnergies ε)
    {ηR : κ → ℝ} {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r)))
    (hV : IsEnergyConservingUnitary ε ηR ψtot V)
    (hpos : ∀ j j' : Fin d, 0 < channelStochasticMatrix ψtot ηR V β j j')
    (X : Matrix (Fin d) (Fin d) ℂ) :
    reducedThermalChannel ψtot ηR V β X = X ↔ ∃ c : ℂ, X = c • systemGibbs ε β :=
  reducedThermalChannel_eq_self_iff_of_isPrimitive hε hBohr hZ hV (isPrimitive_of_pos hpos) X

/-- Strict peripheral spectral gap `‖μ‖ < 1` for all eigenvalues `\mu \neq 1` of
`reducedThermalChannel` when all entries of `channelStochasticMatrix` are strictly positive. -/
theorem norm_lt_one_of_mem_spectrum_reducedThermalChannel_of_pos [NeZero d] [Nonempty κ]
    {ε : Fin d → ℝ} (hε : Function.Injective ε) (hBohr : HasDistinctNonzeroBohrEnergies ε)
    {ηR : κ → ℝ} {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r)))
    (hV : IsEnergyConservingUnitary ε ηR ψtot V)
    (hpos : ∀ j j' : Fin d, 0 < channelStochasticMatrix ψtot ηR V β j j') {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (reducedThermalChannel ψtot ηR V β)) (hμ1 : μ ≠ 1) :
    ‖μ‖ < 1 :=
  norm_lt_one_of_mem_spectrum_reducedThermalChannel_of_isPrimitive hε hBohr hZ hV
    (isPrimitive_of_pos hpos) hμ hμ1

/-- Algebraic simplicity of `1` for `dualThermalChannel` when all entries of `dualStochasticMatrix`
are strictly positive. -/
theorem rootMultiplicity_one_dualThermalChannel_of_pos [NeZero d] [Nonempty κ]
    {ε : Fin d → ℝ} (hε : Function.Injective ε) (hBohr : HasDistinctNonzeroBohrEnergies ε)
    {ηR : κ → ℝ} {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r)))
    (hV : IsEnergyConservingUnitary ε ηR ψtot V)
    (hpos : ∀ j j' : Fin d, 0 < dualStochasticMatrix ψtot ηR V β j j') :
    (dualThermalChannel ψtot ηR V β).charpoly.rootMultiplicity 1 = 1 :=
  rootMultiplicity_one_reducedThermalChannel_of_pos hε hBohr hZ hV.symm hpos

/-- Uniqueness up to scalar multiples of the Gibbs fixed point of `dualThermalChannel` when all
entries of `dualStochasticMatrix` are strictly positive. -/
theorem dualThermalChannel_eq_self_iff_of_pos [NeZero d] [Nonempty κ]
    {ε : Fin d → ℝ} (hε : Function.Injective ε) (hBohr : HasDistinctNonzeroBohrEnergies ε)
    {ηR : κ → ℝ} {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r)))
    (hV : IsEnergyConservingUnitary ε ηR ψtot V)
    (hpos : ∀ j j' : Fin d, 0 < dualStochasticMatrix ψtot ηR V β j j')
    (X : Matrix (Fin d) (Fin d) ℂ) :
    dualThermalChannel ψtot ηR V β X = X ↔ ∃ c : ℂ, X = c • systemGibbs ε β :=
  reducedThermalChannel_eq_self_iff_of_pos hε hBohr hZ hV.symm hpos X

/-- Strict peripheral spectral gap `‖μ‖ < 1` for all eigenvalues `\mu \neq 1` of
`dualThermalChannel` when all entries of `dualStochasticMatrix` are strictly positive. -/
theorem norm_lt_one_of_mem_spectrum_dualThermalChannel_of_pos [NeZero d] [Nonempty κ]
    {ε : Fin d → ℝ} (hε : Function.Injective ε) (hBohr : HasDistinctNonzeroBohrEnergies ε)
    {ηR : κ → ℝ} {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r)))
    (hV : IsEnergyConservingUnitary ε ηR ψtot V)
    (hpos : ∀ j j' : Fin d, 0 < dualStochasticMatrix ψtot ηR V β j j') {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (dualThermalChannel ψtot ηR V β)) (hμ1 : μ ≠ 1) :
    ‖μ‖ < 1 :=
  norm_lt_one_of_mem_spectrum_reducedThermalChannel_of_pos hε hBohr hZ hV.symm hpos hμ hμ1

end PerronFrobeniusGap

/-! ### 3. Homogeneous Thermal Channels, Detailed Balance, and Real Diagonal Spectrum -/

section HomogeneousChannels

variable {d : ℕ} {κ H_tot : Type*} [NormedAddCommGroup H_tot] [InnerProductSpace ℂ H_tot]

/-- A reduced thermal channel `\Phi` is *homogeneous* if `\Phi` and its dual channel `\Psi` agree on
all diagonal system operators (`\Phi|_{\mathcal{D}} = \Psi|_{\mathcal{D}}`). -/
def IsHomogeneousChannel (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (ηR : κ → ℝ)
    (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ) : Prop :=
  ∀ X ∈ diagSubspace d,
    reducedThermalChannel ψtot ηR V β X = dualThermalChannel ψtot ηR V β X

theorem isHomogeneousChannel_def (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (ηR : κ → ℝ)
    (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ) :
    IsHomogeneousChannel ψtot ηR V β =
      ∀ X ∈ diagSubspace d,
        reducedThermalChannel ψtot ηR V β X = dualThermalChannel ψtot ηR V β X := by rfl

@[simp, grind =]
theorem isHomogeneousChannel_iff {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {ηR : κ → ℝ}
    {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ} :
    IsHomogeneousChannel ψtot ηR V β ↔
      ∀ X ∈ diagSubspace d,
        reducedThermalChannel ψtot ηR V β X = dualThermalChannel ψtot ηR V β X := by rfl

/-- Homogeneity of `reducedThermalChannel` implies `G = F` (`channelStochasticMatrix =
dualStochasticMatrix`). -/
theorem IsHomogeneousChannel.channelStochasticMatrix_eq
    {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {ηR : κ → ℝ} {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ}
    (hhom : IsHomogeneousChannel ψtot ηR V β) :
    channelStochasticMatrix ψtot ηR V β = dualStochasticMatrix ψtot ηR V β := by
  ext j j'
  have hmem : Matrix.single j' j' (1 : ℂ) ∈ diagSubspace d :=
    mem_diagSubspace_iff.mpr fun a b hab ↦ by
      rw [Matrix.single_apply]
      exact ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ (hab (h1.symm.trans h2)).elim
  rw [channelStochasticMatrix_apply, dualStochasticMatrix_apply, hhom _ hmem]

/-- Under simple system energies and energy conservation, `IsHomogeneousChannel` is equivalent to
equality `G = F` of the associated stochastic matrices. -/
theorem isHomogeneousChannel_iff_channelStochasticMatrix_eq {ε : Fin d → ℝ}
    (hε : Function.Injective ε) {ηR : κ → ℝ} {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot}
    {V : H_tot ≃ₗᵢ[ℂ] H_tot} (hV : IsEnergyConservingUnitary ε ηR ψtot V) (β : ℝ) :
    IsHomogeneousChannel ψtot ηR V β ↔
      channelStochasticMatrix ψtot ηR V β = dualStochasticMatrix ψtot ηR V β := by
  refine ⟨IsHomogeneousChannel.channelStochasticMatrix_eq, fun hGF X hX ↦ ?_⟩
  have hdiag : X = Matrix.diagonal fun j ↦ X j j := Matrix.ext fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · rw [(mem_diagSubspace_iff.mp hX) i j hij, Matrix.diagonal_apply_ne _ hij]
  rw [hdiag, reducedThermalChannel_diagonal hε hV β, dualThermalChannel_def,
    reducedThermalChannel_diagonal hε hV.symm β, ← dualStochasticMatrix_def, hGF]

/-- Detailed balance `D^{-1} G = G^{\mathsf{T}} D^{-1}`
(`D = \mathrm{diag}(e^{-\beta \varepsilon})`) for an energy-conserving homogeneous thermal
channel. -/
theorem detailed_balance_of_isHomogeneousChannel {ε : Fin d → ℝ} {ηR : κ → ℝ}
    {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot}
    (hV : IsEnergyConservingUnitary ε ηR ψtot V) {β : ℝ}
    (hhom : IsHomogeneousChannel ψtot ηR V β) :
    Matrix.diagonal (fun j ↦ Real.exp (β * ε j)) * channelStochasticMatrix ψtot ηR V β =
      (channelStochasticMatrix ψtot ηR V β)ᵀ * Matrix.diagonal (fun j ↦ Real.exp (β * ε j)) := by
  have hinv : Matrix.diagonal (fun j ↦ Real.exp (-β * ε j)) *
      Matrix.diagonal (fun j ↦ Real.exp (β * ε j)) = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
        ← Real.exp_add]
      have h0 : -β * ε i + β * ε i = 0 := by ring
      rw [h0, Real.exp_zero]
    · simp [hij]
  rw [transpose_channelStochasticMatrix_eq_dualStochasticMatrix hV β,
    ← hhom.channelStochasticMatrix_eq]
  simp only [Matrix.mul_assoc, hinv, Matrix.mul_one]

/-- Real symmetry of the similarity-transformed matrix `D^{-1/2} G D^{1/2}` for an
energy-conserving homogeneous thermal channel. -/
theorem isSymm_symmetrized_channelStochasticMatrix {ε : Fin d → ℝ} {ηR : κ → ℝ}
    {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot}
    (hV : IsEnergyConservingUnitary ε ηR ψtot V) {β : ℝ}
    (hhom : IsHomogeneousChannel ψtot ηR V β) :
    (Matrix.diagonal (fun j ↦ Real.exp (β * ε j / 2)) *
      channelStochasticMatrix ψtot ηR V β *
      Matrix.diagonal (fun j ↦ Real.exp (-β * ε j / 2))).IsSymm := by
  have hGT := transpose_channelStochasticMatrix_eq_dualStochasticMatrix hV β
  rw [← hhom.channelStochasticMatrix_eq] at hGT
  ext i j
  have hij := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) hGT
  simp only [Matrix.transpose_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
  rw [hij]
  calc Real.exp (β * ε j / 2) *
          (Real.exp (β * ε i) * channelStochasticMatrix ψtot ηR V β i j * Real.exp (-β * ε j)) *
          Real.exp (-β * ε i / 2)
      = channelStochasticMatrix ψtot ηR V β i j *
          ((Real.exp (β * ε i) * Real.exp (-β * ε i / 2)) *
            (Real.exp (β * ε j / 2) * Real.exp (-β * ε j))) := by ring
    _ = channelStochasticMatrix ψtot ηR V β i j *
          (Real.exp (β * ε i / 2) * Real.exp (-β * ε j / 2)) := by
        have he1 : β * ε i + -β * ε i / 2 = β * ε i / 2 := by ring
        have he2 : β * ε j / 2 + -β * ε j = -β * ε j / 2 := by ring
        rw [← Real.exp_add, ← Real.exp_add, he1, he2]
    _ = _ := by ring

private lemma im_eq_zero_of_mem_spectrum_real_symm {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (S.map Complex.ofReal)) : μ.im = 0 := by
  obtain ⟨z, hz, hSz⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have hdot : star z ⬝ᵥ (S.map Complex.ofReal *ᵥ z) = μ * (star z ⬝ᵥ z) := by
    rw [hSz, dotProduct_smul, smul_eq_mul]
  have hself : star (star z ⬝ᵥ (S.map Complex.ofReal *ᵥ z)) =
      star z ⬝ᵥ (S.map Complex.ofReal *ᵥ z) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Finset.mul_sum,
      star_sum, star_mul, RCLike.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hji : S i j = S j i := by
      simpa [Matrix.transpose_apply] using congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M j i) hS
    rw [hji]; ring
  have hstar_zz : star (star z ⬝ᵥ z) = star z ⬝ᵥ z := by
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star]
  rw [hdot, star_mul, hstar_zz] at hself
  have hzz_ne : star z ⬝ᵥ z ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i, z i ≠ 0 := Function.ne_iff.mp hz
    intro h0
    have hre := congrArg Complex.re h0
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at hre
    have hterm (i : Fin d) : (star (z i) * z i).re = ‖z i‖ ^ 2 := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
    simp_rw [hterm] at hre
    have hpos : 0 < ‖z i₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi₀)
    have hle : ‖z i₀‖ ^ 2 ≤ ∑ i : Fin d, ‖z i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i : Fin d ↦ ‖z i‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i₀)
    linarith
  have hsub : (star μ - μ) * (star z ⬝ᵥ z) = 0 := by linear_combination hself
  have hμ_conj : star μ = μ := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hzz_ne)
  have him := congrArg Complex.im hμ_conj
  simp only [RCLike.star_def, Complex.conj_im] at him
  linarith

/-- For a homogeneous energy-conserving channel with simple system energies and primitive
`channelStochasticMatrix`, every eigenvalue of `\Phi|_{\mathcal{D}}` is real and lies in `(-1, 1]`.
-/
theorem mem_Ioc_of_mem_spectrum_restrict_diagSubspace_of_isPrimitive [Nonempty κ]
    {ε : Fin d → ℝ} (hε : Function.Injective ε) {ηR : κ → ℝ}
    {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r)))
    (hV : IsEnergyConservingUnitary ε ηR ψtot V)
    (hhom : IsHomogeneousChannel ψtot ηR V β)
    (hprim : (channelStochasticMatrix ψtot ηR V β).IsPrimitive) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((reducedThermalChannel ψtot ηR V β).restrict
      (diagSubspace_invariant_reducedThermalChannel hε hV β))) :
    μ.im = 0 ∧ μ.re ∈ Set.Ioc (-1 : ℝ) 1 := by
  by_cases hd : d = 0
  · subst hd
    have : Subsingleton (Module.End ℂ (diagSubspace 0)) := by infer_instance
    exact (spectrum.notMem_iff.mpr (isUnit_of_subsingleton _) hμ).elim
  · have : NeZero d := ⟨hd⟩
    let G := channelStochasticMatrix ψtot ηR V β
    let S := Matrix.diagonal (fun j ↦ Real.exp (β * ε j / 2)) * G *
      Matrix.diagonal (fun j ↦ Real.exp (-β * ε j / 2))
    have hμG : μ ∈ spectrum ℂ (G.map Complex.ofReal) := by
      rwa [spectrum_restrict_diagSubspace_eq hε hV β] at hμ
    have hμS : μ ∈ spectrum ℂ (S.map Complex.ofReal) := by
      let Dh : Matrix (Fin d) (Fin d) ℂ :=
        Matrix.diagonal fun j ↦ (Real.exp (-β * ε j / 2) : ℂ)
      let Dhi : Matrix (Fin d) (Fin d) ℂ :=
        Matrix.diagonal fun j ↦ (Real.exp (β * ε j / 2) : ℂ)
      have h2 : Dh * Dhi = 1 := by
        ext i j; by_cases hij : i = j
        · subst hij
          simp only [Dh, Dhi, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
            Matrix.one_apply_eq, ← Complex.ofReal_mul, ← Real.exp_add]
          have h0 : -β * ε i / 2 + β * ε i / 2 = 0 := by ring
          rw [h0, Real.exp_zero, Complex.ofReal_one]
        · simp [Dh, Dhi, hij]
      have hS_eq : S.map Complex.ofReal = Dhi * (G.map Complex.ofReal * Dh) := by
        ext i j
        simp only [S, Dh, Dhi, Matrix.map_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
          Complex.ofReal_mul, mul_assoc]
      have hcp : (S.map Complex.ofReal).charpoly = (G.map Complex.ofReal).charpoly := by
        rw [hS_eq, Matrix.charpoly_mul_comm, Matrix.mul_assoc, h2, Matrix.mul_one]
      rwa [Matrix.mem_spectrum_iff_isRoot_charpoly, hcp,
        ← Matrix.mem_spectrum_iff_isRoot_charpoly]
    have him : μ.im = 0 := im_eq_zero_of_mem_spectrum_real_symm
      (isSymm_symmetrized_channelStochasticMatrix hV hhom) hμS
    refine ⟨him, ?_⟩
    by_cases hμ1 : μ = 1
    · subst hμ1; simp [Set.mem_Ioc]
    · have hlt := norm_lt_one_of_mem_spectrum_restrict_diagSubspace_of_isPrimitive hε hZ hV hprim
        hμ hμ1
      have hμ_eq : μ = (μ.re : ℂ) := Complex.ext rfl (by simp [him])
      rw [hμ_eq, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hlt
      exact ⟨hlt.1, hlt.2.le⟩

/-- For a homogeneous energy-conserving channel with simple system energies and strictly positive
`channelStochasticMatrix`, every eigenvalue of `\Phi|_{\mathcal{D}}` is real and lies in `(-1, 1]`.
-/
theorem mem_Ioc_of_mem_spectrum_restrict_diagSubspace_of_pos [Nonempty κ]
    {ε : Fin d → ℝ} (hε : Function.Injective ε) {ηR : κ → ℝ}
    {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r)))
    (hV : IsEnergyConservingUnitary ε ηR ψtot V)
    (hhom : IsHomogeneousChannel ψtot ηR V β)
    (hpos : ∀ j j' : Fin d, 0 < channelStochasticMatrix ψtot ηR V β j j') {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((reducedThermalChannel ψtot ηR V β).restrict
      (diagSubspace_invariant_reducedThermalChannel hε hV β))) :
    μ.im = 0 ∧ μ.re ∈ Set.Ioc (-1 : ℝ) 1 :=
  mem_Ioc_of_mem_spectrum_restrict_diagSubspace_of_isPrimitive hε hZ hV hhom
    (isPrimitive_of_pos hpos) hμ

/-- If `V` permits only energy-conserving transitions and with equal probability `p_E(E)` on each
total-energy shell `E = \varepsilon_j + \eta_r = \varepsilon_{j'} + \eta_s`, then `V` is
energy-conserving and `channelStochasticMatrix = dualStochasticMatrix`. -/
theorem channelStochasticMatrix_eq_dualStochasticMatrix_of_shell_uniform
    {ε : Fin d → ℝ} {ηR : κ → ℝ} {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot}
    {V : H_tot ≃ₗᵢ[ℂ] H_tot} (β : ℝ)
    (hunif : ∃ p_E : ℝ → ℝ, ∀ (j j' : Fin d) (r s : κ),
      ‖⟪ψtot (j, r), V (ψtot (j', s))⟫_ℂ‖ ^ 2 =
        if ε j + ηR r = ε j' + ηR s then p_E (ε j + ηR r) else 0) :
    IsEnergyConservingUnitary ε ηR ψtot V ∧
      channelStochasticMatrix ψtot ηR V β = dualStochasticMatrix ψtot ηR V β := by
  obtain ⟨p_E, hp⟩ := hunif
  refine ⟨(isEnergyConservingUnitary_iff ε ηR ψtot V).mpr fun ⟨j, r⟩ ⟨j', s⟩ hne ↦ ?_, ?_⟩
  · have hsq := hp j j' r s
    simp only [hne, ↓reduceIte] at hsq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · ext j j'
    rw [channelStochasticMatrix_eq_tsum, dualStochasticMatrix_eq_tsum]
    refine tsum_congr fun s ↦ congrArg _ (tsum_congr fun r ↦ ?_)
    rw [hp j j' r s, hp j' j s r]
    by_cases he : ε j + ηR r = ε j' + ηR s
    · simp [he]
    · have he' : ε j' + ηR s ≠ ε j + ηR r := Ne.symm he
      simp [he, he']

/-- If all system energies are simple and `V` has shell-uniform energy-conserving transition
probabilities, then `reducedThermalChannel` is homogeneous (`IsHomogeneousChannel`). -/
theorem isHomogeneousChannel_of_shell_uniform {ε : Fin d → ℝ} (hε : Function.Injective ε)
    {ηR : κ → ℝ} {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot} (β : ℝ)
    (hunif : ∃ p_E : ℝ → ℝ, ∀ (j j' : Fin d) (r s : κ),
      ‖⟪ψtot (j, r), V (ψtot (j', s))⟫_ℂ‖ ^ 2 =
        if ε j + ηR r = ε j' + ηR s then p_E (ε j + ηR r) else 0) :
    IsHomogeneousChannel ψtot ηR V β := by
  obtain ⟨hV, hGF⟩ := channelStochasticMatrix_eq_dualStochasticMatrix_of_shell_uniform β hunif
  exact (isHomogeneousChannel_iff_channelStochasticMatrix_eq hε hV β).mpr hGF

end HomogeneousChannels

/-! ### 4. Free Energy Functional, Klein's Inequality, Monotonicity, and Landauer's Bound -/

section FreeEnergyAndLandauer

variable {d : ℕ} {κ H_tot : Type*} [NormedAddCommGroup H_tot] [InnerProductSpace ℂ H_tot]

/-- Dimensionless free-energy functional `\mathcal{F}_\beta(\rho) = \beta\,\mathrm{Re}\,\mathrm{Tr}
(\rho H) - S(\rho)` on `d × d` system matrices. -/
def freeEnergy (ε : Fin d → ℝ) (β : ℝ) (ρ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  β * RCLike.re (ρ * systemHamiltonianMatrix ε).trace - ρ.vonNeumannEntropy

theorem freeEnergy_def (ε : Fin d → ℝ) (β : ℝ) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    freeEnergy ε β ρ =
      β * RCLike.re (ρ * systemHamiltonianMatrix ε).trace - ρ.vonNeumannEntropy := by rfl

@[simp, grind =]
theorem freeEnergy_apply (ε : Fin d → ℝ) (β : ℝ) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    freeEnergy ε β ρ =
      β * RCLike.re (ρ * systemHamiltonianMatrix ε).trace - ρ.vonNeumannEntropy := by rfl

/-- Klein's inequality: quantum relative entropy `S(\rho | \sigma)` between density matrices is
nonnegative. -/
theorem klein_inequality_nonneg {ρ σ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) :
    0 ≤ Matrix.relativeEntropy ρ σ :=
  hρ.relativeEntropy_nonneg hσ

/-- Equality case of Klein's inequality: for density matrices `\rho` and `\sigma`,
`S(\rho | \sigma) = 0` if and only if `\rho = \sigma`. -/
theorem klein_inequality_eq_zero_iff {ρ σ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) :
    Matrix.relativeEntropy ρ σ = 0 ↔ ρ = σ :=
  hρ.relativeEntropy_eq_zero_iff hσ

private lemma isHermitian_systemHamiltonianMatrix (ε : Fin d → ℝ) :
    (systemHamiltonianMatrix ε).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.conjTranspose_apply]
  · have hji : j ≠ i := Ne.symm hij
    simp [Matrix.conjTranspose_apply, hij, hji]

private lemma systemGibbs_eq_gibbsDensity_inv (ε : Fin d → ℝ) (β : ℝ) :
    systemGibbs ε β = Matrix.gibbsDensity (systemHamiltonianMatrix ε) β⁻¹ := by
  rw [systemGibbs_def, ← systemHamiltonianMatrix_def, Matrix.gibbsDensity_smul_one]

/-- Exact identity `S(\rho | \gamma_\beta) = \mathcal{F}_\beta(\rho) + \ln Z_\beta` relating
relative entropy with respect to `systemGibbs ε β` and `freeEnergy`. -/
theorem relativeEntropy_systemGibbs (ε : Fin d → ℝ) (β : ℝ) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsDensityMatrix) :
    Matrix.relativeEntropy ρ (systemGibbs ε β) =
      ((freeEnergy ε β ρ + Real.log (∑ j : Fin d, Real.exp (-β * ε j)) : ℝ) : EReal) := by
  rw [systemGibbs_eq_gibbsDensity_inv,
    (isHermitian_systemHamiltonianMatrix ε).relativeEntropy_gibbsDensity_inv β hρ,
    freeEnergy_def]
  have hexp : NormedSpace.exp (-(β • systemHamiltonianMatrix ε)) =
      Matrix.diagonal fun j : Fin d ↦ (Real.exp (-β * ε j) : ℂ) := by
    have harg : -(β • systemHamiltonianMatrix ε) =
        Matrix.diagonal fun j : Fin d ↦ ((-β * ε j : ℝ) : ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [systemHamiltonianMatrix_def, hij, Complex.real_smul]
    rw [harg, Matrix.exp_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Pi.coe_exp, Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
    · simp [hij]
  have htr : RCLike.re (NormedSpace.exp (-(β • systemHamiltonianMatrix ε))).trace =
      ∑ j : Fin d, Real.exp (-β * ε j) := by
    rw [hexp]
    change ((Matrix.diagonal fun j : Fin d ↦ (Real.exp (-β * ε j) : ℂ)).trace).re = _
    rw [Matrix.trace, Complex.re_sum]
    simp only [Matrix.diag_apply, Matrix.diagonal_apply_eq, Complex.ofReal_re]
  rw [htr]

/-- Monotonicity `\mathcal{F}_\beta(\Phi(\rho)) \le \mathcal{F}_\beta(\rho)` of `freeEnergy` for any
positive, trace-preserving map `\Phi` leaving `systemGibbs ε β` invariant. -/
theorem freeEnergy_map_le (ε : Fin d → ℝ) (β : ℝ)
    {Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    (hΦp : Matrix.IsPositiveMap Φ) (hΦt : Matrix.IsTracePreservingMap Φ)
    (hGibbs : Φ (systemGibbs ε β) = systemGibbs ε β) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsDensityMatrix) :
    freeEnergy ε β (Φ ρ) ≤ freeEnergy ε β ρ := by
  rw [freeEnergy_def, freeEnergy_def]
  rw [systemGibbs_eq_gibbsDensity_inv] at hGibbs
  exact (isHermitian_systemHamiltonianMatrix ε).re_trace_mul_sub_vonNeumannEntropy_map_le
    β hΦp hΦt hGibbs hρ

/-- Free-energy monotonicity `\mathcal{F}_\beta(\Phi(\rho)) \le \mathcal{F}_\beta(\rho)` for an
energy-conserving `reducedThermalChannel`. -/
theorem freeEnergy_reducedThermalChannel_le [Nonempty κ] {ε : Fin d → ℝ} {ηR : κ → ℝ}
    {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r)))
    (hV : IsEnergyConservingUnitary ε ηR ψtot V) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsDensityMatrix) :
    freeEnergy ε β (reducedThermalChannel ψtot ηR V β ρ) ≤ freeEnergy ε β ρ :=
  freeEnergy_map_le ε β (isPositiveMap_reducedThermalChannel ψtot ηR V β)
    (isTracePreservingMap_reducedThermalChannel ψtot V hZ)
    (reducedThermalChannel_systemGibbs hZ hV) hρ

/-- Free-energy monotonicity `\mathcal{F}_\beta(\Psi(\rho)) \le \mathcal{F}_\beta(\rho)` for an
energy-conserving `dualThermalChannel`. -/
theorem freeEnergy_dualThermalChannel_le [Nonempty κ] {ε : Fin d → ℝ} {ηR : κ → ℝ}
    {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r)))
    (hV : IsEnergyConservingUnitary ε ηR ψtot V) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsDensityMatrix) :
    freeEnergy ε β (dualThermalChannel ψtot ηR V β ρ) ≤ freeEnergy ε β ρ :=
  freeEnergy_reducedThermalChannel_le hZ hV.symm hρ

/-- Landauer's bound `\beta (\mathrm{Re}\,\mathrm{Tr}(\Phi(\rho) H) -
\mathrm{Re}\,\mathrm{Tr}(\rho H)) \le S(\Phi(\rho)) - S(\rho)` for any positive, trace-preserving,
Gibbs-preserving map `\Phi`. -/
theorem landauer_bound_of_isPositiveMap (ε : Fin d → ℝ) (β : ℝ)
    {Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    (hΦp : Matrix.IsPositiveMap Φ) (hΦt : Matrix.IsTracePreservingMap Φ)
    (hGibbs : Φ (systemGibbs ε β) = systemGibbs ε β) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsDensityMatrix) :
    β * (RCLike.re (Φ ρ * systemHamiltonianMatrix ε).trace -
        RCLike.re (ρ * systemHamiltonianMatrix ε).trace) ≤
      (Φ ρ).vonNeumannEntropy - ρ.vonNeumannEntropy := by
  have hfe := freeEnergy_map_le ε β hΦp hΦt hGibbs hρ
  rw [freeEnergy_def, freeEnergy_def] at hfe
  linarith

/-- Landauer's bound `\beta (\mathrm{Re}\,\mathrm{Tr}(\Phi(\rho) H) -
\mathrm{Re}\,\mathrm{Tr}(\rho H)) \le S(\Phi(\rho)) - S(\rho)` for an energy-conserving
`reducedThermalChannel`. -/
theorem landauer_bound_reducedThermalChannel [Nonempty κ] {ε : Fin d → ℝ} {ηR : κ → ℝ}
    {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r)))
    (hV : IsEnergyConservingUnitary ε ηR ψtot V) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsDensityMatrix) :
    β * (RCLike.re (reducedThermalChannel ψtot ηR V β ρ * systemHamiltonianMatrix ε).trace -
        RCLike.re (ρ * systemHamiltonianMatrix ε).trace) ≤
      (reducedThermalChannel ψtot ηR V β ρ).vonNeumannEntropy - ρ.vonNeumannEntropy :=
  landauer_bound_of_isPositiveMap ε β (isPositiveMap_reducedThermalChannel ψtot ηR V β)
    (isTracePreservingMap_reducedThermalChannel ψtot V hZ)
    (reducedThermalChannel_systemGibbs hZ hV) hρ

end FreeEnergyAndLandauer

end Papers.arxiv_2606_31969

end
