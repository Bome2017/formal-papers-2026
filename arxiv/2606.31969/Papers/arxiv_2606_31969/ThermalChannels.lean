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
public import Papers.arxiv_2606_31969.ContactTemperature
public import Papers.arxiv_2606_31969.JointShellProcess
public import Papers.arxiv_2606_31969.ThermalFreeEnergy

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.MetricSpace.Basic
import Papers.arxiv_2606_31969.TheoremOne

/-!
# Thermometer Channels, Entropy Production, Spectral Gap, and Contact-Temperature Convergence

Formalization of Section 5.1 (`\label{76}`, and Remark L1045) of Joye and Merkli, *The contact
temperature of arbitrary quantum
states* (`arXiv:2606.31969v1`):

- **Bridge `thermometerChannel` ↔ `reducedThermalChannel`**: identification of `IsThermalProcess`,
  `thermometerChannel`, and `thermometerStochasticMatrix` with `IsEnergyConservingUnitary`,
  `reducedThermalChannel`, and `channelStochasticMatrix`; positivity of the uniform transition
  matrix `thermometerStochasticMatrix = upperTransitionMatrix`; and homogeneity of the uniform
  thermometer channel.
- **Landauer's bound and entropy monotonicity**: Landauer entropy-production inequality
  `\label{76}`, non-decrease of von Neumann entropy for `0 < β ≤ β_c(ρ)`,
  and strict entropy growth for `0 < β < β_c(ρ)` and for the ground state (Remark L1045).
- **Theorem 5**: diagonal/off-diagonal decomposition, homogeneity, algebraic
  simplicity of `1`, uniqueness of the Gibbs fixed point, explicit rank-one projection
  `gibbsProjection`, strictly positive real diagonal spectrum in `(0, 1]`, and strict contraction
  of all non-unit eigenvalues and off-diagonal coherence multipliers.
- **Exponential convergence and asymptotic contact temperature**: quantitative exponential
  convergence `(thermometerChannel)^[k] ρ → systemGibbs ε β` and convergence
  `stateContactTemperature ε ((thermometerChannel)^[k] ρ) → β`.

## Main declarations

- `isEnergyConservingUnitary_of_isThermalProcess`, `thermometerChannel_eq_reducedThermalChannel`,
  `thermometerStochasticMatrix_eq_channelStochasticMatrix`,
  `thermometerStochasticMatrix_eq_upperTransitionMatrix`, `isUniformThermalProcess_implies_pos`,
  `isHomogeneousChannel_thermometerChannel`.
- `landauer_bound_thermometerChannel`, `vonNeumannEntropy_le_thermometerChannel`,
  `vonNeumannEntropy_lt_thermometerChannel`,
  `vonNeumannEntropy_lt_thermometerChannel_eigenstateDensity_zero`.
- `diagSubspace_invariant_thermometerChannel`, `offDiagSubspace_invariant_thermometerChannel`,
  `rootMultiplicity_one_thermometerChannel`, `thermometerChannel_eq_self_iff`, `gibbsProjection`,
  `mem_Ioc_zero_one_of_mem_spectrum_restrict_diagSubspace_thermometerChannel`,
  `spectrum_restrict_offDiagSubspace_subset_ball_thermometerChannel`,
  `norm_lt_one_of_mem_spectrum_thermometerChannel`.
- `exists_entrywise_exp_bound_iterate_thermometerChannel`,
  `exists_exp_bound_iterate_thermometerChannel`, `tendsto_iterate_thermometerChannel`,
  `eventually_nonExtremal_iterate_thermometerChannel`,
  `eventually_extendedHeatFlow_iterate_stateContactTemperature`,
  `tendsto_stateContactTemperature_iterate_thermometerChannel`,
  `thermalChannels_concrete_joint_witness`.

## Source correspondence

Corresponds to Section 5.1 (`\label{76}`–`\label{51.1}`) of `arXiv:2606.31969v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Polynomial Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix NNReal lp

namespace Papers.arxiv_2606_31969

/-! ### 1. Bridge Between `thermometerChannel` and `reducedThermalChannel` -/

section ChannelBridge

private lemma matrix_eq_sum_single_unit {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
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

private lemma summable_boltzmann_prod_iff {m_B : ℕ} [NeZero m_B] (η : ℕ → ℝ) (β : ℝ) :
    (Summable fun p : ℕ × Fin m_B ↦ Real.exp (-β * η p.1)) ↔
      Summable fun k : ℕ ↦ Real.exp (-β * η k) := by
  refine ⟨fun hp ↦ ?_, fun hk ↦ ?_⟩
  · exact hp.comp_injective (i := fun k : ℕ ↦ (k, (0 : Fin m_B)))
      fun _ _ h ↦ (Prod.mk.inj h).1
  · rw [summable_prod_of_nonneg fun _ ↦ (Real.exp_pos _).le]
    refine ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact hk.mul_left (m_B : ℝ)

private lemma reservoirPartition_eq_bathPartition {m_B : ℕ} [NeZero m_B] (η : ℕ → ℝ) (β : ℝ) :
    reservoirPartition (fun p : ℕ × Fin m_B ↦ η p.1) β = bathPartition m_B η β := by
  rw [reservoirPartition_def, bathPartition_def]
  by_cases hk : Summable fun k : ℕ ↦ Real.exp (-β * η k)
  · have hp : Summable fun p : ℕ × Fin m_B ↦ Real.exp (-β * η p.1) :=
      (summable_boltzmann_prod_iff η β).mpr hk
    rw [hp.tsum_prod]
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      tsum_mul_left]
  · have hnp : ¬ Summable fun p : ℕ × Fin m_B ↦ Real.exp (-β * η p.1) :=
      fun hp ↦ hk ((summable_boltzmann_prod_iff η β).mp hp)
    rw [tsum_eq_zero_of_not_summable hnp, tsum_eq_zero_of_not_summable hk, mul_zero]

private lemma reservoirGibbsWeight_eq_bathGibbsWeight {m_B : ℕ} [NeZero m_B] (η : ℕ → ℝ) (β : ℝ)
    (p : ℕ × Fin m_B) :
    reservoirGibbsWeight (fun q : ℕ × Fin m_B ↦ η q.1) β p = bathGibbsWeight m_B η β p.1 := by
  rw [reservoirGibbsWeight_apply, bathGibbsWeight_def, reservoirPartition_eq_bathPartition]

section EnergyConservingBridge

variable {d m_B : ℕ} {H_AB : Type*} [NormedAddCommGroup H_AB] [InnerProductSpace ℂ H_AB]

/-- Equivalence between `IsThermalProcess` and `IsEnergyConservingUnitary` on the product
thermometer basis `ψAB`. -/
theorem isThermalProcess_iff_isEnergyConservingUnitary (ε : Fin d → ℝ) (η : ℕ → ℝ)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) (U : H_AB ≃ₗᵢ[ℂ] H_AB) :
    IsThermalProcess ε η ψAB U ↔
      IsEnergyConservingUnitary ε (fun p : ℕ × Fin m_B ↦ η p.1) ψAB U := by
  rw [isThermalProcess_iff_inner_eq_zero, isEnergyConservingUnitary_iff]

/-- Every thermal process `U` is an energy-conserving unitary for the bipartite thermometer
Hamiltonian. -/
theorem isEnergyConservingUnitary_of_isThermalProcess {ε : Fin d → ℝ} {η : ℕ → ℝ}
    {ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB} {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsThermalProcess ε η ψAB U) :
    IsEnergyConservingUnitary ε (fun p : ℕ × Fin m_B ↦ η p.1) ψAB U :=
  (isThermalProcess_iff_isEnergyConservingUnitary ε η ψAB U).mp hU

/-- Every energy-conserving unitary for the bipartite thermometer Hamiltonian is a thermal
process. -/
theorem isThermalProcess_of_isEnergyConservingUnitary {ε : Fin d → ℝ} {η : ℕ → ℝ}
    {ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB} {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hV : IsEnergyConservingUnitary ε (fun p : ℕ × Fin m_B ↦ η p.1) ψAB U) :
    IsThermalProcess ε η ψAB U :=
  (isThermalProcess_iff_isEnergyConservingUnitary ε η ψAB U).mpr hV

end EnergyConservingBridge

section ChannelAndStochasticBridge

variable {d m_B : ℕ} {H_AB : Type*} [NormedAddCommGroup H_AB] [InnerProductSpace ℂ H_AB]
  [CompleteSpace H_AB]

/-- Identification of `thermometerChannel` with `reducedThermalChannel` for `[NeZero m_B]`. -/
theorem thermometerChannel_eq_reducedThermalChannel [NeZero m_B]
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) (η : ℕ → ℝ)
    (U : H_AB ≃ₗᵢ[ℂ] H_AB) (β : ℝ) :
    thermometerChannel ψAB η U β =
      reducedThermalChannel ψAB (fun p : ℕ × Fin m_B ↦ η p.1) U β := by
  have hsingle (a b : Fin d) :
      thermometerChannel ψAB η U β (Matrix.single a b (1 : ℂ)) =
        reducedThermalChannel ψAB (fun p : ℕ × Fin m_B ↦ η p.1) U β
          (Matrix.single a b (1 : ℂ)) := by
    ext i j
    rw [thermometerChannel_apply_eq_tsum, reducedThermalChannel_apply_swap]
    refine tsum_congr fun r ↦ ?_
    have hadj : ⟪ψAB (i, r), (U.toLinearIsometry.toContinuousLinearMap ∘L
          jointProductState ψAB (Matrix.single a b (1 : ℂ)) η β ∘L
          U.symm.toLinearIsometry.toContinuousLinearMap) (ψAB (j, r))⟫_ℂ =
        ⟪U.symm (ψAB (i, r)), jointProductState ψAB (Matrix.single a b (1 : ℂ)) η β
          (U.symm (ψAB (j, r)))⟫_ℂ := by
      change ⟪ψAB (i, r), U (jointProductState ψAB (Matrix.single a b (1 : ℂ)) η β
        (U.symm (ψAB (j, r))))⟫_ℂ = _
      rw [← U.inner_map_map (U.symm (ψAB (i, r))) _, U.apply_symm_apply]
    rw [hadj]
    refine ((hasSum_inner_jointProductState_single ψAB a b η β
      (U.symm (ψAB (i, r))) (U.symm (ψAB (j, r)))).tsum_eq.symm.trans (tsum_congr fun s ↦ ?_))
    have h1 : ⟪U.symm (ψAB (i, r)), ψAB (a, s)⟫_ℂ = ⟪ψAB (i, r), U (ψAB (a, s))⟫_ℂ := by
      rw [← U.inner_map_map (U.symm (ψAB (i, r))) (ψAB (a, s)), U.apply_symm_apply]
    have h2 : ⟪ψAB (b, s), U.symm (ψAB (j, r))⟫_ℂ = star ⟪ψAB (j, r), U (ψAB (b, s))⟫_ℂ := by
      rw [← U.inner_map_map (ψAB (b, s)) (U.symm (ψAB (j, r))), U.apply_symm_apply,
        ← inner_conj_symm, RCLike.star_def]
    rw [h1, h2, reservoirGibbsWeight_eq_bathGibbsWeight,
      thermalKrausBlock_single_sandwich_apply, mul_assoc]
  ext X i j
  conv_lhs => rw [matrix_eq_sum_single_unit X]
  conv_rhs => rw [matrix_eq_sum_single_unit X]
  simp only [map_sum, map_smul, hsingle]

/-- Identification of `thermometerStochasticMatrix` with `channelStochasticMatrix` for
`[NeZero m_B]`. -/
theorem thermometerStochasticMatrix_eq_channelStochasticMatrix [NeZero m_B]
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) (η : ℕ → ℝ)
    (U : H_AB ≃ₗᵢ[ℂ] H_AB) (β : ℝ) :
    thermometerStochasticMatrix ψAB η U β =
      channelStochasticMatrix ψAB (fun p : ℕ × Fin m_B ↦ η p.1) U β := by
  ext j j'
  rw [thermometerStochasticMatrix_apply, channelStochasticMatrix_apply,
    thermometerChannel_eq_reducedThermalChannel, eigenstateDensity_def]

/-- Under `(S)` and uniformity `(G)` at `0 < β`, `thermometerStochasticMatrix` equals
`upperTransitionMatrix ε β`. -/
theorem thermometerStochasticMatrix_eq_upperTransitionMatrix [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsUniformThermalProcess ε η l ψAB U) {β : ℝ} (hβ : 0 < β) :
    thermometerStochasticMatrix ψAB η U β = upperTransitionMatrix ε β := by
  ext j j'
  rw [thermometerStochasticMatrix_eq_of_uniform hS hε ψAB hU hβ j j', upperTransitionMatrix_apply,
    lastIdx_def]

/-- Under `(S)` and uniformity `(G)` at `0 < β`, every entry of `thermometerStochasticMatrix` is
strictly positive. -/
theorem isUniformThermalProcess_implies_pos [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsUniformThermalProcess ε η l ψAB U) {β : ℝ} (hβ : 0 < β) (j j' : Fin d) :
    0 < thermometerStochasticMatrix ψAB η U β j j' := by
  rw [thermometerStochasticMatrix_eq_upperTransitionMatrix hS hε ψAB hU hβ,
    upperTransitionMatrix_apply]
  have hsum_nn : 0 ≤ ∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
      ((s.1 + 1 : ℝ)⁻¹) * (Real.exp (-β * ε s) - Real.exp (-β * ε ⟨s.1 + 1, h.2⟩)) else 0 := by
    refine Finset.sum_nonneg fun s _ ↦ ?_
    split_ifs with hs
    · refine mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_))
      have hlt : ε s < ε ⟨s.1 + 1, hs.2⟩ := hS.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self s.1))
      nlinarith
    · exact le_rfl
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  exact mul_pos (Real.exp_pos _) (add_pos_of_nonneg_of_pos hsum_nn (by positivity))

/-- Under `(S)` and uniformity `(G)` at `0 < β`, every entry of `channelStochasticMatrix` is
strictly positive. -/
theorem channelStochasticMatrix_pos_of_uniform [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsUniformThermalProcess ε η l ψAB U) {β : ℝ} (hβ : 0 < β) (j j' : Fin d) :
    0 < channelStochasticMatrix ψAB (fun p : ℕ × Fin m_B ↦ η p.1) U β j j' := by
  rw [← thermometerStochasticMatrix_eq_channelStochasticMatrix]
  exact isUniformThermalProcess_implies_pos hS hε ψAB hU hβ j j'

omit [CompleteSpace H_AB] in
/-- Under `(S)` and uniformity `(G)`, `thermometerChannel` is a homogeneous channel
(`IsHomogeneousChannel`). -/
theorem isHomogeneousChannel_thermometerChannel [NeZero d]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsUniformThermalProcess ε η l ψAB U) (β : ℝ) :
    IsHomogeneousChannel ψAB (fun p : ℕ × Fin m_B ↦ η p.1) U β := by
  classical
  obtain ⟨hN, hη, _⟩ := isCommensurateSpectrum_iff.mp hS
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let p_E : ℝ → ℝ := fun E ↦
    if h : ∃ ℓ : ℕ, E = ε 0 + (ℓ : ℝ) / N then (shellDegeneracy l m_B h.choose : ℝ)⁻¹ else 0
  refine isHomogeneousChannel_of_shell_uniform hS.strictMono.injective β ⟨p_E, fun j j' r s ↦ ?_⟩
  by_cases he : ε j + η r.1 = ε j' + η s.1
  · rw [ite_eq_left he]
    let ℓ : ℕ := l j + r.1
    have hE : ε j + η r.1 = ε 0 + (ℓ : ℝ) / N := by
      rw [hε j, hη r.1, add_assoc, ← add_div]
      congr 1; simp [ℓ, Nat.cast_add]
    have hℓ_eq : l j' + s.1 = ℓ := by
      have hE' : ε j' + η s.1 = ε 0 + ((l j' + s.1 : ℕ) : ℝ) / N := by
        rw [hε j', hη s.1, add_assoc, ← add_div]
        congr 1; simp [Nat.cast_add]
      have hdiv := add_left_cancel (hE.symm.trans (he.trans hE'))
      exact_mod_cast ((div_left_inj₀ hN_ne).mp hdiv).symm
    have hex : ∃ ℓ' : ℕ, ε j + η r.1 = ε 0 + (ℓ' : ℝ) / N := ⟨ℓ, hE⟩
    have hch : hex.choose = ℓ := by
      have hdiv := add_left_cancel (hex.choose_spec.symm.trans hE)
      exact_mod_cast (div_left_inj₀ hN_ne).mp hdiv
    have hp_val : p_E (ε j + η r.1) = (shellDegeneracy l m_B ℓ : ℝ)⁻¹ := by
      simp only [p_E, dite_eq_left hex, hch]
    rw [hp_val]
    exact hU.norm_inner_sq_eq ℓ ⟨(j, r), rfl⟩ ⟨(j', s), hℓ_eq⟩
  · rw [ite_eq_right he, hU.isThermalProcess.inner_basis_eq_zero_of_ne he, norm_zero,
      zero_pow two_ne_zero]

/-- On `diagSubspace d`, `thermometerChannel` coincides with its dual channel (adjoint unitary
`U.symm`) under `(S)` and `(G)`. -/
theorem thermometerChannel_dual_eq_on_diagSubspace [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsUniformThermalProcess ε η l ψAB U) (β : ℝ)
    {X : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ diagSubspace d) :
    thermometerChannel ψAB η U β X = thermometerChannel ψAB η U.symm β X := by
  rw [thermometerChannel_eq_reducedThermalChannel, thermometerChannel_eq_reducedThermalChannel,
    ← dualThermalChannel_def]
  exact (isHomogeneousChannel_iff.mp (isHomogeneousChannel_thermometerChannel hS hε ψAB hU β))
    X hX

end ChannelAndStochasticBridge

end ChannelBridge

/-! ### 2. Landauer's Bound and Entropy Monotonicity -/

section LandauerAndEntropy

variable {d m_B : ℕ} {H_AB : Type*} [NormedAddCommGroup H_AB] [InnerProductSpace ℂ H_AB]
  [CompleteSpace H_AB]

private lemma two_le_and_ne_lastIdx_of_upperHeatFlow_zero_pos [NeZero d] {ε : Fin d → ℝ}
    (hε : StrictMono ε) {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix)
    (hQ0 : 0 < upperHeatFlow ε (population ρ) 0) :
    2 ≤ d ∧ ρ ≠ eigenstateDensity (lastIdx d) := by
  have hd2 : 2 ≤ d := by
    by_contra hd1
    have hd_eq : d = 1 := by have := NeZero.pos d; omega
    subst hd_eq
    have hzero : upperHeatFlow ε (population ρ) 0 = 0 := by
      rw [upperHeatFlow_def]
      exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        have hjk : j = k := Subsingleton.elim j k
        simp [hjk]
    linarith
  refine ⟨hd2, fun hlast ↦ ?_⟩
  rw [hlast] at hQ0
  have hext := extendedHeatFlow_eigenstateDensity_lastIdx_neg hd2 hε 0
  rw [extendedHeatFlow_of_nonpos _ _ le_rfl, ← upperHeatFlow_zero_eq_lowerHeatFlow_zero] at hext
  linarith

private lemma upperHeatFlow_stateContactTemperature_eq_zero [NeZero d] {ε : Fin d → ℝ}
    (hε : StrictMono ε) {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix)
    (h0 : ρ ≠ eigenstateDensity 0) (hQ0 : 0 < upperHeatFlow ε (population ρ) 0) :
    (∀ j, 0 ≤ population ρ j) ∧ (∃ j : Fin d, j.1 + 1 < d ∧ 0 < population ρ j) ∧
      upperHeatFlow ε (population ρ) (stateContactTemperature ε ρ) = 0 := by
  have hlast := (two_le_and_ne_lastIdx_of_upperHeatFlow_zero_pos hε hρ hQ0).2
  have hne := (isNonExtremalPopulations_population_iff hρ).mpr ⟨h0, hlast⟩
  have hlt := exists_lt_last_pos_of_isNonExtremalPopulations hne
  have hgt := exists_pos_idx_pos_of_isNonExtremalPopulations hne
  have hp0 := (isNonExtremalPopulations_iff.mp hne).1
  have hct_pos : 0 < stateContactTemperature ε ρ := by
    rw [stateContactTemperature_def]
    exact (existsUnique_pos_upperHeatFlow_eq_zero hε hp0 hlt hgt hQ0).2.2
  have hct_root : upperHeatFlow ε (population ρ) (stateContactTemperature ε ρ) = 0 := by
    have h := extendedHeatFlow_stateContactTemperature hε hρ h0 hlast
    rwa [extendedHeatFlow_of_pos _ _ hct_pos] at h
  exact ⟨hp0, hlt, hct_root⟩

/-- **Landauer's bound**: for any thermal process `U`, density matrix `ρ`, and
`0 < β`, `β * energyFlowA ε η ψAB U ρ β ≤ S(Φ_β(ρ)) - S(ρ)`. -/
theorem landauer_bound_thermometerChannel [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsThermalProcess ε η ψAB U) {β : ℝ} (hβ : 0 < β)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix) :
    β * energyFlowA ε η ψAB U ρ β ≤
      (thermometerChannel ψAB η U β ρ).vonNeumannEntropy - ρ.vonNeumannEntropy := by
  rw [energyFlowA_eq_trace_thermometerChannel, thermometerChannel_eq_reducedThermalChannel]
  have hZ : Summable (fun p : ℕ × Fin m_B ↦ Real.exp (-β * η p.1)) :=
    (summable_boltzmann_prod_iff η β).mpr (hS.summable_boltzmann hβ)
  exact landauer_bound_reducedThermalChannel hZ (isEnergyConservingUnitary_of_isThermalProcess hU)
    hρ

/-- **Entropy monotonicity**: under `(S)`, uniformity `(G)`, positive initial
heat flow `0 < upperHeatFlow ε (population ρ) 0`, and `0 < β ≤ stateContactTemperature ε ρ`,
the von Neumann entropy does not decrease: `S(ρ) ≤ S(Φ_β(ρ))`. -/
theorem vonNeumannEntropy_le_thermometerChannel [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsUniformThermalProcess ε η l ψAB U) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsDensityMatrix) (h0 : ρ ≠ eigenstateDensity 0)
    (hQ0 : 0 < upperHeatFlow ε (population ρ) 0)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ stateContactTemperature ε ρ) :
    ρ.vonNeumannEntropy ≤ (thermometerChannel ψAB η U β ρ).vonNeumannEntropy := by
  obtain ⟨hp0, hlt, hct_root⟩ :=
    upperHeatFlow_stateContactTemperature_eq_zero hS.strictMono hρ h0 hQ0
  have hQ_nn : 0 ≤ upperHeatFlow ε (population ρ) β := by
    rw [← hct_root]
    exact (strictAnti_upperHeatFlow hS.strictMono hp0 hlt).antitone hβ_le
  have hflow_nn : 0 ≤ energyFlowA ε η ψAB U ρ β := by
    rwa [energyFlowA_eq_upperHeatFlow_of_uniform hS hε ψAB hU ρ hβ_pos]
  have hlb := landauer_bound_thermometerChannel hS ψAB hU.isThermalProcess hβ_pos hρ
  nlinarith

/-- **Strict entropy growth (Remark L1045)**: under `(S)`, uniformity `(G)`, positive initial heat
flow `0 < upperHeatFlow ε (population ρ) 0`, and `0 < β < stateContactTemperature ε ρ`,
von Neumann entropy increases strictly: `S(ρ) < S(Φ_β(ρ))`. -/
theorem vonNeumannEntropy_lt_thermometerChannel [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsUniformThermalProcess ε η l ψAB U) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsDensityMatrix) (h0 : ρ ≠ eigenstateDensity 0)
    (hQ0 : 0 < upperHeatFlow ε (population ρ) 0)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < stateContactTemperature ε ρ) :
    ρ.vonNeumannEntropy < (thermometerChannel ψAB η U β ρ).vonNeumannEntropy := by
  obtain ⟨hp0, hlt, hct_root⟩ :=
    upperHeatFlow_stateContactTemperature_eq_zero hS.strictMono hρ h0 hQ0
  have hQ_pos : 0 < upperHeatFlow ε (population ρ) β := by
    rw [← hct_root]
    exact strictAnti_upperHeatFlow hS.strictMono hp0 hlt hβ_lt
  have hflow_pos : 0 < energyFlowA ε η ψAB U ρ β := by
    rwa [energyFlowA_eq_upperHeatFlow_of_uniform hS hε ψAB hU ρ hβ_pos]
  have hlb := landauer_bound_thermometerChannel hS ψAB hU.isThermalProcess hβ_pos hρ
  nlinarith

/-- **Strict entropy growth for the ground state (Remark L1045)**: when `2 ≤ d`, the pure ground
state `eigenstateDensity 0` experiences strictly positive heat flow and strictly increasing von
Neumann entropy for every `β > 0`. -/
theorem vonNeumannEntropy_lt_thermometerChannel_eigenstateDensity_zero [NeZero d] [NeZero m_B]
    (hd : 2 ≤ d) {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsUniformThermalProcess ε η l ψAB U) {β : ℝ} (hβ : 0 < β) :
    (eigenstateDensity (0 : Fin d)).vonNeumannEntropy <
      (thermometerChannel ψAB η U β (eigenstateDensity (0 : Fin d))).vonNeumannEntropy := by
  have hQ_pos : 0 < upperHeatFlow ε (population (eigenstateDensity (0 : Fin d))) β := by
    have h := extendedHeatFlow_eigenstateDensity_zero_pos hd hS.strictMono β
    rwa [extendedHeatFlow_of_pos _ _ hβ] at h
  have hflow_pos : 0 < energyFlowA ε η ψAB U (eigenstateDensity (0 : Fin d)) β := by
    rwa [energyFlowA_eq_upperHeatFlow_of_uniform hS hε ψAB hU _ hβ]
  have hlb := landauer_bound_thermometerChannel hS ψAB hU.isThermalProcess hβ
    (isDensityMatrix_eigenstateDensity (0 : Fin d))
  nlinarith

end LandauerAndEntropy

/-! ### 3. Theorem 5: Spectral Structure and Rank-One Projection -/

section TheoremFive

variable {d m_B : ℕ} {H_AB : Type*} [NormedAddCommGroup H_AB] [InnerProductSpace ℂ H_AB]
  [CompleteSpace H_AB]

/-- Under `(S)` and any thermal process `U`, `thermometerChannel` leaves `diagSubspace d`
invariant. -/
theorem diagSubspace_invariant_thermometerChannel [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsThermalProcess ε η ψAB U) (β : ℝ) :
    ∀ X ∈ diagSubspace d, thermometerChannel ψAB η U β X ∈ diagSubspace d := by
  intro X hX
  rw [thermometerChannel_eq_reducedThermalChannel]
  exact diagSubspace_invariant_reducedThermalChannel hS.strictMono.injective
    (isEnergyConservingUnitary_of_isThermalProcess hU) β X hX

/-- Under `(S)` and any thermal process `U`, `thermometerChannel` leaves `offDiagSubspace d`
invariant. -/
theorem offDiagSubspace_invariant_thermometerChannel [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsThermalProcess ε η ψAB U) (β : ℝ) :
    ∀ X ∈ offDiagSubspace d, thermometerChannel ψAB η U β X ∈ offDiagSubspace d := by
  intro X hX
  rw [thermometerChannel_eq_reducedThermalChannel]
  exact offDiagSubspace_invariant_reducedThermalChannel hS.strictMono.injective
    (isEnergyConservingUnitary_of_isThermalProcess hU) β X hX

/-- Rank-one projection `X ↦ Tr(X) • γ_β` onto the Gibbs stationary state `systemGibbs ε β`
(corresponding to `|v_β⟩⟨1|` on the diagonal population subspace). -/
def gibbsProjection {d : ℕ} (ε : Fin d → ℝ) (β : ℝ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun X := X.trace • systemGibbs ε β
  map_add' X Y := by rw [Matrix.trace_add, add_smul]
  map_smul' c X := by rw [RingHom.id_apply, Matrix.trace_smul, smul_eq_mul, mul_smul]

theorem gibbsProjection_def {d : ℕ} (ε : Fin d → ℝ) (β : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) :
    gibbsProjection ε β X = X.trace • systemGibbs ε β := by rfl

@[simp, grind =]
theorem gibbsProjection_apply {d : ℕ} (ε : Fin d → ℝ) (β : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) :
    gibbsProjection ε β X = X.trace • systemGibbs ε β := by rfl

/-- `gibbsProjection ε β` is idempotent: `P_β^2 = P_β`. -/
@[simp]
theorem gibbsProjection_comp_self {d : ℕ} [NeZero d] (ε : Fin d → ℝ) (β : ℝ) :
    (gibbsProjection ε β).comp (gibbsProjection ε β) = gibbsProjection ε β := by
  ext X i j
  simp only [LinearMap.comp_apply, gibbsProjection_apply, Matrix.trace_smul,
    (isDensityMatrix_systemGibbs ε β).trace, smul_eq_mul, mul_one]

/-- `gibbsProjection ε β` maps into the fixed-point space of `thermometerChannel`. -/
theorem thermometerChannel_comp_gibbsProjection [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsThermalProcess ε η ψAB U) {β : ℝ} (hβ : 0 < β) :
    (thermometerChannel ψAB η U β).comp (gibbsProjection ε β) = gibbsProjection ε β := by
  ext X i j
  simp only [LinearMap.comp_apply, gibbsProjection_apply, map_smul,
    thermometerChannel_systemGibbs ε ψAB hU (hS.summable_boltzmann hβ)]

/-- `gibbsProjection ε β` left-intertwines `thermometerChannel` by trace preservation. -/
theorem gibbsProjection_comp_thermometerChannel [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) (U : H_AB ≃ₗᵢ[ℂ] H_AB)
    {β : ℝ} (hβ : 0 < β) :
    (gibbsProjection ε β).comp (thermometerChannel ψAB η U β) = gibbsProjection ε β := by
  ext X i j
  simp only [LinearMap.comp_apply, gibbsProjection_apply,
    isTracePreservingMap_thermometerChannel ψAB U (hS.summable_boltzmann hβ) X]

/-- On diagonal matrices `Matrix.diagonal v`, `gibbsProjection ε β` reduces to the rank-one matrix
`vecMulVec (population (systemGibbs ε β)) 1` acting on `v`. -/
theorem gibbsProjection_diagonal_eq_vecMulVec {d : ℕ} (ε : Fin d → ℝ) (β : ℝ) (v : Fin d → ℂ) :
    gibbsProjection ε β (Matrix.diagonal v) =
      Matrix.diagonal
        ((Matrix.vecMulVec (population (systemGibbs ε β)) (fun _ : Fin d ↦ (1 : ℝ))).map
          Complex.ofReal *ᵥ v) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [gibbsProjection_apply, Matrix.smul_apply, systemGibbs_apply, ite_eq_left rfl,
      Matrix.diagonal_apply_eq, Matrix.trace_diagonal, Matrix.mulVec, dotProduct, smul_eq_mul,
      ← population_systemGibbs]
    simp [Matrix.vecMulVec_apply, Finset.sum_mul, mul_comm]
  · simp [gibbsProjection_apply, systemGibbs_apply, hij]

/-- Theorem 5(b), simplicity: under `(S)`, `(G)`, distinct nonzero Bohr energies, and `0 < β`,
the eigenvalue `1` of `thermometerChannel` has algebraic multiplicity `1`. -/
theorem rootMultiplicity_one_thermometerChannel [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (hBohr : HasDistinctNonzeroBohrEnergies ε)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsUniformThermalProcess ε η l ψAB U) {β : ℝ} (hβ : 0 < β) :
    (thermometerChannel ψAB η U β).charpoly.rootMultiplicity 1 = 1 := by
  rw [thermometerChannel_eq_reducedThermalChannel]
  have hZ : Summable (fun p : ℕ × Fin m_B ↦ Real.exp (-β * η p.1)) :=
    (summable_boltzmann_prod_iff η β).mpr (hS.summable_boltzmann hβ)
  exact rootMultiplicity_one_reducedThermalChannel_of_pos hS.strictMono.injective hBohr hZ
    (isEnergyConservingUnitary_of_isThermalProcess hU.isThermalProcess)
    (channelStochasticMatrix_pos_of_uniform hS hε ψAB hU hβ)

/-- Theorem 5(b), fixed-point space: the fixed points of `thermometerChannel` are precisely scalar
multiples of `systemGibbs ε β`. -/
theorem thermometerChannel_eq_self_iff [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (hBohr : HasDistinctNonzeroBohrEnergies ε)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsUniformThermalProcess ε η l ψAB U) {β : ℝ} (hβ : 0 < β)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    thermometerChannel ψAB η U β X = X ↔ ∃ c : ℂ, X = c • systemGibbs ε β := by
  rw [thermometerChannel_eq_reducedThermalChannel]
  have hZ : Summable (fun p : ℕ × Fin m_B ↦ Real.exp (-β * η p.1)) :=
    (summable_boltzmann_prod_iff η β).mpr (hS.summable_boltzmann hβ)
  exact reducedThermalChannel_eq_self_iff_of_pos hS.strictMono.injective hBohr hZ
    (isEnergyConservingUnitary_of_isThermalProcess hU.isThermalProcess)
    (channelStochasticMatrix_pos_of_uniform hS hε ψAB hU hβ) X

/-- The range of `gibbsProjection ε β` coincides with the `1`-eigenspace of `thermometerChannel`.
-/
theorem range_gibbsProjection_eq_eigenspace [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (hBohr : HasDistinctNonzeroBohrEnergies ε)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsUniformThermalProcess ε η l ψAB U) {β : ℝ} (hβ : 0 < β) :
    LinearMap.range (gibbsProjection ε β) =
      Module.End.eigenspace (thermometerChannel ψAB η U β) 1 := by
  ext X
  rw [LinearMap.mem_range, Module.End.mem_eigenspace_iff, one_smul,
    thermometerChannel_eq_self_iff hS hε hBohr ψAB hU hβ]
  constructor
  · rintro ⟨Y, rfl⟩
    exact ⟨Y.trace, rfl⟩
  · rintro ⟨c, rfl⟩
    refine ⟨c • systemGibbs ε β, ?_⟩
    rw [gibbsProjection_apply, Matrix.trace_smul, (isDensityMatrix_systemGibbs ε β).trace,
      smul_eq_mul, mul_one]

private lemma upperTransitionMatrix_eigenvalue_re_pos [NeZero d] {ε : Fin d → ℝ}
    (hε : StrictMono ε) {β : ℝ} (hβ : 0 < β) {μ : ℂ}
    (hμ : ∃ z : Fin d → ℂ, z ≠ 0 ∧ (upperTransitionMatrix ε β).map Complex.ofReal *ᵥ z = μ • z) :
    0 < μ.re := by
  obtain ⟨z, hz, hGz⟩ := hμ
  let w : Fin d → ℂ := fun j ↦ (Real.exp (β * ε j) : ℂ) * z j
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hz
    ext j
    have hj := congrFun h0 j
    simp only [w, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero] at hj
    exact hj.resolve_left (Real.exp_pos _).ne'
  let c : Fin d → ℝ := fun s ↦
    if h : s.1 + 1 < d then
      ((s.1 + 1 : ℝ)⁻¹) * (Real.exp (-β * ε s) - Real.exp (-β * ε ⟨s.1 + 1, h⟩))
    else ((d : ℝ)⁻¹) * Real.exp (-β * ε (lastIdx d))
  have hc_pos : ∀ s : Fin d, 0 < c s := fun s ↦ by
    dsimp only [c]
    split_ifs with hs
    · have hlt : ε s < ε ⟨s.1 + 1, hs⟩ := hε (Fin.lt_def.mpr (Nat.lt_succ_self s.1))
      exact mul_pos (by positivity) (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith)))
    · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
      positivity
  have hG_expand : ∀ j j' : Fin d,
      upperTransitionMatrix ε β j j' =
        Real.exp (β * ε j') *
          ∑ s : Fin d, if j.1 ≤ s.1 ∧ j'.1 ≤ s.1 then c s else 0 := by
    intro j j'
    rw [upperTransitionMatrix_apply]
    congr 1
    have hsplit : (∑ s : Fin d, if j.1 ≤ s.1 ∧ j'.1 ≤ s.1 then c s else 0) =
        (∑ s ∈ Finset.univ.erase (lastIdx d), if j.1 ≤ s.1 ∧ j'.1 ≤ s.1 then c s else 0) +
          (if j.1 ≤ (lastIdx d).1 ∧ j'.1 ≤ (lastIdx d).1 then c (lastIdx d) else 0) := by
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (lastIdx d))]
    rw [hsplit]
    have hlast_c : (if j.1 ≤ (lastIdx d).1 ∧ j'.1 ≤ (lastIdx d).1 then c (lastIdx d) else 0) =
        ((d : ℝ)⁻¹) * Real.exp (-β * ε (lastIdx d)) := by
      have hj_le : j.1 ≤ (lastIdx d).1 := by
        rw [val_lastIdx]; exact Nat.le_sub_one_of_lt j.isLt
      have hj'_le : j'.1 ≤ (lastIdx d).1 := by
        rw [val_lastIdx]; exact Nat.le_sub_one_of_lt j'.isLt
      have hnot : ¬((lastIdx d).1 + 1 < d) := by
        rw [val_lastIdx]; have := NeZero.pos d; omega
      simp only [hj_le, hj'_le, and_self, ↓reduceIte, c, dite_eq_right hnot]
    rw [hlast_c]
    conv_lhs => rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (lastIdx d))]
    have hlast_zero : (if h : (max j j').1 ≤ (lastIdx d).1 ∧ (lastIdx d).1 + 1 < d then
        ((lastIdx d).1 + 1 : ℝ)⁻¹ *
          (Real.exp (-β * ε (lastIdx d)) - Real.exp (-β * ε ⟨(lastIdx d).1 + 1, h.2⟩))
        else 0) = 0 := by
      have hnot : ¬((lastIdx d).1 + 1 < d) := by
        rw [val_lastIdx]; have := NeZero.pos d; omega
      exact dite_eq_right fun h ↦ hnot h.2
    rw [hlast_zero, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_lt : s.1 + 1 < d := by
      have hne : s ≠ lastIdx d := (Finset.mem_erase.mp hs).1
      have hne_val : s.1 ≠ d - 1 := fun hv ↦ hne (Fin.ext (hv.trans (val_lastIdx d).symm))
      have hslt := s.isLt
      omega
    have hmax_iff : ((max j j').1 ≤ s.1 ∧ s.1 + 1 < d) ↔ j.1 ≤ s.1 ∧ j'.1 ≤ s.1 := by
      simp only [Fin.val_max, max_le_iff, hs_lt, and_true]
    by_cases hjj : j.1 ≤ s.1 ∧ j'.1 ≤ s.1
    · have hm : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d := hmax_iff.mpr hjj
      simp only [dite_eq_left hm, ite_eq_left hjj, c, dite_eq_left hs_lt]
    · have hm : ¬((max j j').1 ≤ s.1 ∧ s.1 + 1 < d) := mt hmax_iff.mp hjj
      simp only [dite_eq_right hm, ite_eq_right hjj]
  have hlhs_eq :
      (∑ j : Fin d, star (w j) * (((upperTransitionMatrix ε β).map Complex.ofReal *ᵥ z) j)) =
        ((∑ s : Fin d, c s * ‖∑ j : Fin d, if j.1 ≤ s.1 then w j else 0‖ ^ 2 : ℝ) : ℂ) := by
    have hstep :
        (∑ j : Fin d, star (w j) * (((upperTransitionMatrix ε β).map Complex.ofReal *ᵥ z) j)) =
          ∑ s : Fin d, (c s : ℂ) *
            ((∑ j : Fin d, if j.1 ≤ s.1 then star (w j) else 0) *
              (∑ j' : Fin d, if j'.1 ≤ s.1 then w j' else 0)) := by
      calc (∑ j : Fin d, star (w j) * (((upperTransitionMatrix ε β).map Complex.ofReal *ᵥ z) j))
          = ∑ j : Fin d, ∑ j' : Fin d, ∑ s : Fin d,
              if j.1 ≤ s.1 ∧ j'.1 ≤ s.1 then
                (c s : ℂ) * (star (w j) * w j') else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j' _ ↦ ?_
            rw [hG_expand j j', Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum,
              Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            by_cases hs : j.1 ≤ s.1 ∧ j'.1 ≤ s.1
            · rw [ite_eq_left hs, ite_eq_left hs]
              dsimp only [w]
              ring
            · rw [ite_eq_right hs, ite_eq_right hs]; simp
        _ = ∑ j : Fin d, ∑ s : Fin d, ∑ j' : Fin d,
              if j.1 ≤ s.1 ∧ j'.1 ≤ s.1 then (c s : ℂ) * (star (w j) * w j') else 0 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ s : Fin d, ∑ j : Fin d, ∑ j' : Fin d,
              if j.1 ≤ s.1 ∧ j'.1 ≤ s.1 then (c s : ℂ) * (star (w j) * w j') else 0 :=
            Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
            by_cases hj : j.1 ≤ s.1 <;> by_cases hj' : j'.1 ≤ s.1 <;> simp [hj, hj']
    rw [hstep, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hconj : (∑ j : Fin d, if j.1 ≤ s.1 then star (w j) else 0) =
        star (∑ j : Fin d, if j.1 ≤ s.1 then w j else 0) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    rw [hconj, Complex.star_def, Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
  have hrhs_eq :
      (∑ j : Fin d, star (w j) * (μ • z) j) =
        μ * ((∑ j : Fin d, Real.exp (-β * ε j) * ‖w j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow]
    have hz_eq : z j = (Real.exp (-β * ε j) : ℂ) * w j := by
      dsimp only [w]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
        show -β * ε j + β * ε j = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_mul]
    rw [hz_eq, Complex.star_def]
    calc starRingEnd ℂ (w j) * (μ * ((Real.exp (-β * ε j) : ℂ) * w j))
        = μ * ((Real.exp (-β * ε j) : ℂ) * (starRingEnd ℂ (w j) * w j)) := by ring
      _ = μ * ((Real.exp (-β * ε j) : ℂ) * (‖w j‖ : ℂ) ^ 2) := by rw [Complex.conj_mul']
  have heq_re := congrArg Complex.re ((hlhs_eq.symm.trans (by rw [hGz])).trans hrhs_eq)
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at heq_re
  have hden_pos : 0 < ∑ j : Fin d, Real.exp (-β * ε j) * ‖w j‖ ^ 2 := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw_ne
    refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      ⟨j₀, Finset.mem_univ j₀, mul_pos (Real.exp_pos _) (sq_pos_of_pos (norm_pos_iff.mpr hj₀))⟩
  have hnum_pos : 0 < ∑ s : Fin d, c s * ‖∑ j : Fin d, if j.1 ≤ s.1 then w j else 0‖ ^ 2 := by
    let S_ne : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ w j ≠ 0
    have hS_ne : S_ne.Nonempty := by
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw_ne
      exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
    let s₀ : Fin d := S_ne.min' hS_ne
    have hs₀_mem : s₀ ∈ S_ne := Finset.min'_mem S_ne hS_ne
    have hs₀_ne : w s₀ ≠ 0 := (Finset.mem_filter.mp hs₀_mem).2
    have hsum_s₀ : (∑ j : Fin d, if j.1 ≤ s₀.1 then w j else 0) = w s₀ := by
      rw [Finset.sum_eq_single s₀]
      · simp
      · intro j _ hjs
        by_cases hj : j.1 ≤ s₀.1
        · have hj_lt : j < s₀ := Fin.lt_def.mpr (lt_of_le_of_ne hj (fun h ↦ hjs (Fin.ext h)))
          have hnot : j ∉ S_ne := fun hm ↦ not_lt.mpr (Finset.min'_le S_ne j hm) hj_lt
          have hw0 : w j = 0 := by
            by_contra hne
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
          simp [hj, hw0]
        · simp [hj]
      · exact fun h ↦ (h (Finset.mem_univ s₀)).elim
    refine Finset.sum_pos' (fun s _ ↦ mul_nonneg (hc_pos s).le (sq_nonneg _))
      ⟨s₀, Finset.mem_univ s₀, ?_⟩
    rw [hsum_s₀]
    exact mul_pos (hc_pos s₀) (sq_pos_of_pos (norm_pos_iff.mpr hs₀_ne))
  nlinarith

/-- Theorem 5(b), diagonal spectrum: every eigenvalue `μ` of `thermometerChannel` restricted to
`diagSubspace d` is real and lies strictly in `(0, 1]`. -/
theorem mem_Ioc_zero_one_of_mem_spectrum_restrict_diagSubspace_thermometerChannel [NeZero d]
    [NeZero m_B] {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsUniformThermalProcess ε η l ψAB U) {β : ℝ} (hβ : 0 < β) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((thermometerChannel ψAB η U β).restrict
      (diagSubspace_invariant_thermometerChannel hS ψAB hU.isThermalProcess β))) :
    μ.im = 0 ∧ μ.re ∈ Set.Ioc 0 1 := by
  let hD_th := diagSubspace_invariant_thermometerChannel hS ψAB hU.isThermalProcess β
  let hD_red := diagSubspace_invariant_reducedThermalChannel hS.strictMono.injective
    (isEnergyConservingUnitary_of_isThermalProcess hU.isThermalProcess) β
  have heq_op : (thermometerChannel ψAB η U β).restrict hD_th =
      (reducedThermalChannel ψAB (fun p : ℕ × Fin m_B ↦ η p.1) U β).restrict hD_red := by
    ext ⟨X, hX⟩
    simp [LinearMap.restrict_apply, thermometerChannel_eq_reducedThermalChannel]
  have hμ' : μ ∈ spectrum ℂ
      ((reducedThermalChannel ψAB (fun p : ℕ × Fin m_B ↦ η p.1) U β).restrict hD_red) := by
    rwa [← heq_op]
  have hZ : Summable (fun p : ℕ × Fin m_B ↦ Real.exp (-β * η p.1)) :=
    (summable_boltzmann_prod_iff η β).mpr (hS.summable_boltzmann hβ)
  have hIoc := mem_Ioc_of_mem_spectrum_restrict_diagSubspace_of_pos hS.strictMono.injective hZ
    (isEnergyConservingUnitary_of_isThermalProcess hU.isThermalProcess)
    (isHomogeneousChannel_thermometerChannel hS hε ψAB hU β)
    (channelStochasticMatrix_pos_of_uniform hS hε ψAB hU hβ) hμ'
  refine ⟨hIoc.1, ?_, hIoc.2.2⟩
  obtain ⟨⟨X, hXD⟩, hX_vec⟩ :=
    (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hμ).exists_hasEigenvector
  let z : Fin d → ℂ := fun j ↦ X j j
  have hz_ne : z ≠ 0 := by
    intro hz0
    apply hX_vec.2
    ext i j
    by_cases hij : i = j
    · subst hij; exact congrFun hz0 i
    · exact (mem_diagSubspace_iff.mp hXD) i j hij
  have hX_diag : X = Matrix.diagonal z := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [z]
    · rw [(mem_diagSubspace_iff.mp hXD) i j hij, Matrix.diagonal_apply_ne _ hij]
  have hGz : (upperTransitionMatrix ε β).map Complex.ofReal *ᵥ z = μ • z := by
    have hfix := congrArg Subtype.val hX_vec.apply_eq_smul
    simp only [LinearMap.restrict_apply, SetLike.val_smul,
      thermometerChannel_eq_reducedThermalChannel] at hfix
    rw [hX_diag, reducedThermalChannel_diagonal hS.strictMono.injective
        (isEnergyConservingUnitary_of_isThermalProcess hU.isThermalProcess) β z,
      ← thermometerStochasticMatrix_eq_channelStochasticMatrix,
      thermometerStochasticMatrix_eq_upperTransitionMatrix hS hε ψAB hU hβ] at hfix
    ext j
    have hj := congrFun (congrFun hfix j) j
    simpa [Matrix.diagonal_apply_eq] using hj
  exact upperTransitionMatrix_eigenvalue_re_pos hS.strictMono hβ ⟨z, hz_ne, hGz⟩

/-- Theorem 5(b), off-diagonal spectrum: under `(S)`, `(G)`, distinct nonzero Bohr energies, and
`0 < β`, every eigenvalue of `thermometerChannel` on `offDiagSubspace d` lies in the open unit
disk `{z ∈ ℂ | ‖z‖ < 1}`. -/
theorem spectrum_restrict_offDiagSubspace_subset_ball_thermometerChannel [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (hBohr : HasDistinctNonzeroBohrEnergies ε)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsUniformThermalProcess ε η l ψAB U) {β : ℝ} (hβ : 0 < β) :
    spectrum ℂ ((thermometerChannel ψAB η U β).restrict
      (offDiagSubspace_invariant_thermometerChannel hS ψAB hU.isThermalProcess β)) ⊆
      Metric.ball (0 : ℂ) 1 := by
  let hO_th := offDiagSubspace_invariant_thermometerChannel hS ψAB hU.isThermalProcess β
  let hO_red := offDiagSubspace_invariant_reducedThermalChannel hS.strictMono.injective
    (isEnergyConservingUnitary_of_isThermalProcess hU.isThermalProcess) β
  have heq_op : (thermometerChannel ψAB η U β).restrict hO_th =
      (reducedThermalChannel ψAB (fun p : ℕ × Fin m_B ↦ η p.1) U β).restrict hO_red := by
    ext ⟨X, hX⟩
    simp [LinearMap.restrict_apply, thermometerChannel_eq_reducedThermalChannel]
  rw [heq_op]
  have hZ : Summable (fun p : ℕ × Fin m_B ↦ Real.exp (-β * η p.1)) :=
    (summable_boltzmann_prod_iff η β).mpr (hS.summable_boltzmann hβ)
  exact spectrum_restrict_offDiagSubspace_subset_ball_of_pos hS.strictMono.injective hBohr hZ
    (isEnergyConservingUnitary_of_isThermalProcess hU.isThermalProcess)
    (channelStochasticMatrix_pos_of_uniform hS hε ψAB hU hβ)

/-- Theorem 5(b), full spectral gap: every eigenvalue `μ ≠ 1` of `thermometerChannel` satisfies
`‖μ‖ < 1`. -/
theorem norm_lt_one_of_mem_spectrum_thermometerChannel [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (hBohr : HasDistinctNonzeroBohrEnergies ε)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsUniformThermalProcess ε η l ψAB U) {β : ℝ} (hβ : 0 < β) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (thermometerChannel ψAB η U β)) (hμ1 : μ ≠ 1) :
    ‖μ‖ < 1 := by
  rw [thermometerChannel_eq_reducedThermalChannel] at hμ
  have hZ : Summable (fun p : ℕ × Fin m_B ↦ Real.exp (-β * η p.1)) :=
    (summable_boltzmann_prod_iff η β).mpr (hS.summable_boltzmann hβ)
  exact norm_lt_one_of_mem_spectrum_reducedThermalChannel_of_pos hS.strictMono.injective hBohr hZ
    (isEnergyConservingUnitary_of_isThermalProcess hU.isThermalProcess)
    (channelStochasticMatrix_pos_of_uniform hS hε ψAB hU hβ) hμ hμ1

/-- Every off-diagonal coherence eigenvalue of `thermometerChannel` has modulus strictly less than
`1`. -/
theorem norm_coherenceEigenvalue_lt_one_thermometerChannel [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (hBohr : HasDistinctNonzeroBohrEnergies ε)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsUniformThermalProcess ε η l ψAB U) {β : ℝ} (hβ : 0 < β) {j k : Fin d}
    (hjk : j ≠ k) :
    ‖coherenceEigenvalue ψAB (fun p : ℕ × Fin m_B ↦ η p.1) U β j k‖ < 1 := by
  have hZ : Summable (fun p : ℕ × Fin m_B ↦ Real.exp (-β * η p.1)) :=
    (summable_boltzmann_prod_iff η β).mpr (hS.summable_boltzmann hβ)
  have hprim : (channelStochasticMatrix ψAB (fun p : ℕ × Fin m_B ↦ η p.1) U β).IsPrimitive :=
    ⟨fun a b ↦ (channelStochasticMatrix_pos_of_uniform hS hε ψAB hU hβ a b).le, 1, zero_lt_one,
      fun a b ↦ by simpa [pow_one] using channelStochasticMatrix_pos_of_uniform hS hε ψAB hU hβ a b⟩
  exact norm_coherenceEigenvalue_lt_one_of_isPrimitive hS.strictMono.injective hBohr hZ
    (isEnergyConservingUnitary_of_isThermalProcess hU.isThermalProcess) hprim hjk

end TheoremFive

/-! ### 4. Exponential Convergence and Contact-Temperature Convergence -/

section ConvergenceAndContactTemp

variable {d m_B : ℕ} {H_AB : Type*} [NormedAddCommGroup H_AB] [InnerProductSpace ℂ H_AB]
  [CompleteSpace H_AB]

omit [CompleteSpace H_AB] in
private lemma iterate_reducedThermalChannel_diagonal {ε : Fin d → ℝ}
    (hε_inj : Function.Injective ε) {ηR : (ℕ × Fin m_B) → ℝ}
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hV : IsEnergyConservingUnitary ε ηR ψAB U) (β : ℝ) (v : Fin d → ℂ) (k : ℕ) :
    (reducedThermalChannel ψAB ηR U β)^[k] (Matrix.diagonal v) =
      Matrix.diagonal (((channelStochasticMatrix ψAB ηR U β ^ k).map Complex.ofReal) *ᵥ v) := by
  induction k generalizing v with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero]
    have hone : (1 : Matrix (Fin d) (Fin d) ℝ).map Complex.ofReal = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hone, Matrix.one_mulVec]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, reducedThermalChannel_diagonal hε_inj hV β]
    congr 1
    have hmap : (channelStochasticMatrix ψAB ηR U β ^ (k + 1)).map Complex.ofReal =
        (channelStochasticMatrix ψAB ηR U β).map Complex.ofReal *
          (channelStochasticMatrix ψAB ηR U β ^ k).map Complex.ofReal := by
      rw [pow_succ']
      ext i j
      simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [hmap, Matrix.mulVec_mulVec]

omit [CompleteSpace H_AB] in
private lemma iterate_reducedThermalChannel_single {ε : Fin d → ℝ}
    (hε_inj : Function.Injective ε) (hBohr : HasDistinctNonzeroBohrEnergies ε)
    {ηR : (ℕ × Fin m_B) → ℝ} (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    {U : H_AB ≃ₗᵢ[ℂ] H_AB} (hV : IsEnergyConservingUnitary ε ηR ψAB U) (β : ℝ)
    {a b : Fin d} (hab : a ≠ b) (k : ℕ) :
    (reducedThermalChannel ψAB ηR U β)^[k] (Matrix.single a b (1 : ℂ)) =
      (coherenceEigenvalue ψAB ηR U β a b) ^ k • Matrix.single a b (1 : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_smul,
      reducedThermalChannel_single_eq_smul hε_inj hBohr hV β hab, smul_smul, pow_succ]

private lemma norm_entry_le_one_of_isDensityMatrix {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsDensityMatrix) (i j : Fin d) : ‖ρ i j‖ ≤ 1 := by
  by_cases hij : i = j
  · subst hij
    have hdiag : ρ i i = (population ρ i : ℂ) := by
      apply Complex.ext
      · rw [population_apply, Complex.ofReal_re]
      · exact Complex.conj_eq_iff_im.mp (by simpa using hρ.isHermitian.apply i i)
    rw [hdiag, Complex.norm_real, Real.norm_of_nonneg (population_nonneg hρ.posSemidef i)]
    calc population ρ i ≤ ∑ m : Fin d, population ρ m :=
          Finset.single_le_sum (fun m _ ↦ population_nonneg hρ.posSemidef m) (Finset.mem_univ i)
      _ = 1 := sum_population_eq_one hρ
  · by_cases hz : ρ i j = 0
    · simp [hz]
    · have hnorm_pos : 0 < ‖ρ i j‖ := norm_pos_iff.mpr hz
      let u : ℂ := -(star (ρ i j) / (‖ρ i j‖ : ℂ))
      let v : Fin d → ℂ := Pi.single i (1 : ℂ) + Pi.single j u
      have hv := (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp
        hρ.posSemidef).2 v)).1
      have hdot : ∀ (m : Fin d) (c : ℂ) (w : Fin d → ℂ),
          (fun l ↦ star (Pi.single m c l)) ⬝ᵥ w = star c * w m := fun m c w ↦ by
        rw [dotProduct, Finset.sum_eq_single m]
        · simp
        · intro l _ hlm; simp [Pi.single_eq_of_ne hlm]
        · intro hm; exact (hm (Finset.mem_univ m)).elim
      have hmv : star v ⬝ᵥ ρ.mulVec v =
          ρ i i + u * ρ i j + star u * ρ j i + star u * u * ρ j j := by
        simp only [v, star_add, Pi.star_def, Matrix.mulVec_add, Matrix.mulVec_single_one,
          dotProduct_add, add_dotProduct]
        have hmul_u : ρ.mulVec (Pi.single j u) = u • ρ.mulVec (Pi.single j 1) := by simp
        rw [hmul_u, Matrix.mulVec_single_one, hdot i 1, hdot i 1, hdot j u, hdot j u]
        simp only [Pi.smul_apply, smul_eq_mul, star_one, one_mul, Matrix.col_apply]
        ring
      have hne : (‖ρ i j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
      have hu_mul : u * ρ i j = -(‖ρ i j‖ : ℂ) := by
        dsimp only [u]
        rw [neg_mul, div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', sq,
          mul_div_cancel_right₀ _ hne]
      have hsu_mul : star u * ρ j i = -(‖ρ i j‖ : ℂ) := by
        have hji : ρ j i = star (ρ i j) := (hρ.isHermitian.apply j i).symm
        rw [hji, ← star_mul, mul_comm, hu_mul, Complex.star_def, map_neg, Complex.conj_ofReal]
      have hsu_u : star u * u = 1 := by
        dsimp only [u]
        rw [star_neg, neg_mul_neg, star_div₀, star_star, Complex.star_def, Complex.conj_ofReal,
          div_mul_div_comm, Complex.mul_conj', sq, div_self (mul_ne_zero hne hne)]
      rw [hmv, hu_mul, hsu_mul, hsu_u, one_mul] at hv
      have hre : (ρ i i + -(‖ρ i j‖ : ℂ) + -(‖ρ i j‖ : ℂ) + ρ j j).re =
          population ρ i + population ρ j - 2 * ‖ρ i j‖ := by
        simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, population_apply]
        ring
      rw [hre] at hv
      have hsum_pair : population ρ i + population ρ j ≤ 1 := by
        have hpair : ∑ m ∈ ({i, j} : Finset (Fin d)), population ρ m =
            population ρ i + population ρ j := Finset.sum_pair hij
        rw [← hpair, ← sum_population_eq_one hρ]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun m _ _ ↦ population_nonneg hρ.posSemidef m
      linarith

/-- **Entrywise quantitative exponential convergence**: under `(S)`, `(G)`, distinct
nonzero Bohr energies, and `0 < β`, there exist `r ∈ (0, 1)` and `C > 0` such that for every
density matrix `ρ` and every `k : ℕ`, every matrix entry of `(Φ_β)^[k] ρ - γ_β` has norm at most
`C * r ^ k`. -/
theorem exists_entrywise_exp_bound_iterate_thermometerChannel [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (hBohr : HasDistinctNonzeroBohrEnergies ε)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsUniformThermalProcess ε η l ψAB U) {β : ℝ} (hβ : 0 < β) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0,
      ∀ ρ : Matrix (Fin d) (Fin d) ℂ, ρ.IsDensityMatrix → ∀ k : ℕ, ∀ i j : Fin d,
        ‖((thermometerChannel ψAB η U β)^[k] ρ - systemGibbs ε β) i j‖ ≤ C * r ^ k := by
  let ηR : ℕ × Fin m_B → ℝ := fun p ↦ η p.1
  let G := channelStochasticMatrix ψAB ηR U β
  let vβ : Fin d → ℝ := population (systemGibbs ε β)
  let hZ : Summable (fun p : ℕ × Fin m_B ↦ Real.exp (-β * η p.1)) :=
    (summable_boltzmann_prod_iff η β).mpr (hS.summable_boltzmann hβ)
  have hV : IsEnergyConservingUnitary ε ηR ψAB U :=
    isEnergyConservingUnitary_of_isThermalProcess hU.isThermalProcess
  have hG_pos : ∀ j j' : Fin d, 0 < G j j' :=
    channelStochasticMatrix_pos_of_uniform hS hε ψAB hU hβ
  have hG_prim : G.IsPrimitive :=
    ⟨fun a b ↦ (hG_pos a b).le, 1, zero_lt_one, fun a b ↦ by simpa [pow_one] using hG_pos a b⟩
  have hvβ_pos : ∀ j : Fin d, 0 < vβ j := fun j ↦ by
    dsimp only [vβ]
    rw [population_systemGibbs]
    exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)
  have hGv : G *ᵥ vβ = (1 : ℝ) • vβ := by
    rw [one_smul]; exact channelStochasticMatrix_mulVec_population_systemGibbs hZ hV
  have hG1 : Gᵀ *ᵥ (fun _ : Fin d ↦ (1 : ℝ)) = (1 : ℝ) • fun _ : Fin d ↦ (1 : ℝ) := by
    rw [one_smul]; exact transpose_channelStochasticMatrix_mulVec_one ψAB U hZ
  have hvβ1 : (fun _ : Fin d ↦ (1 : ℝ)) ⬝ᵥ vβ = 1 := by
    simpa [vβ, dotProduct, one_mul] using sum_population_eq_one (isDensityMatrix_systemGibbs ε β)
  obtain ⟨ρ₁, hρ₁, C₁, hC₁, hexp_G, _⟩ :=
    hG_prim.exists_norm_pow_sub_vecMulVec_le zero_lt_one hvβ_pos hGv hG1 hvβ1
  let z := coherenceEigenvalue ψAB ηR U β
  let OffIdx := {p : Fin d × Fin d // p.1 ≠ p.2}
  let ρ₂_nn : ℝ≥0 := Finset.univ.sup fun p : OffIdx ↦ ‖z p.1.1 p.1.2‖₊
  have hρ₂_lt : ρ₂_nn < 1 := by
    rw [Finset.sup_lt_iff zero_lt_one]
    intro p _
    exact_mod_cast norm_coherenceEigenvalue_lt_one_thermometerChannel hS hε hBohr ψAB hU hβ p.2
  let ρ₂ : ℝ := ρ₂_nn
  let r : ℝ := max ρ₁ ρ₂
  have hr_pos : 0 < r := lt_of_lt_of_le hρ₁.1 (le_max_left _ _)
  have hr_lt : r < 1 := max_lt hρ₁.2 hρ₂_lt
  let C : ℝ := max (max C₁ 2) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨r, ⟨hr_pos, hr_lt⟩, C, hC_pos, fun ρ hρ k i j ↦ ?_⟩
  rw [thermometerChannel_eq_reducedThermalChannel]
  let Φ := reducedThermalChannel ψAB ηR U β
  let vρ : Fin d → ℂ := fun m ↦ ρ m m
  let ρD : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal vρ
  let ρO : Matrix (Fin d) (Fin d) ℂ := ρ - ρD
  have hρ_split : ρ = ρD + ρO := (add_sub_cancel ρD ρ).symm
  have hρO_sum : ρO = ∑ p : OffIdx, ρ p.1.1 p.1.2 • Matrix.single p.1.1 p.1.2 (1 : ℂ) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, ρO, ρD, vρ,
      Matrix.sub_apply]
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.diagonal_apply_eq, sub_self]
      symm
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [ite_eq_right (fun ⟨h1, h2⟩ ↦ p.2 (h1.trans h2.symm)), mul_zero]
    · rw [Matrix.diagonal_apply_ne _ hab, sub_zero, Finset.sum_eq_single ⟨(a, b), hab⟩]
      · simp
      · intro p _ hp
        rw [ite_eq_right (fun ⟨h1, h2⟩ ↦ hp (Subtype.ext (Prod.ext h1 h2))), mul_zero]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
  have hΦO : Φ^[k] ρO =
      ∑ p : OffIdx, (ρ p.1.1 p.1.2 * (z p.1.1 p.1.2) ^ k) • Matrix.single p.1.1 p.1.2 (1 : ℂ) := by
    conv_lhs => rw [← pow_apply_eq_iterate, hρO_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_smul, pow_apply_eq_iterate,
      iterate_reducedThermalChannel_single hS.strictMono.injective hBohr ψAB hV β p.2 k,
      smul_smul]
  have hΦD : Φ^[k] ρD = Matrix.diagonal (((G ^ k).map Complex.ofReal) *ᵥ vρ) :=
    iterate_reducedThermalChannel_diagonal hS.strictMono.injective ψAB hV β vρ k
  have hγ_diag : systemGibbs ε β =
      Matrix.diagonal
        ((Matrix.vecMulVec vβ (fun _ : Fin d ↦ (1 : ℝ))).map Complex.ofReal *ᵥ vρ) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      have htr : ∑ m : Fin d, vρ m = 1 := by
        simpa [Matrix.trace, vρ] using hρ.trace
      rw [systemGibbs_apply, ite_eq_left rfl, ← population_systemGibbs, Matrix.diagonal_apply_eq]
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.vecMulVec_apply, mul_one,
        ← Finset.mul_sum, htr]
      dsimp only [vβ]
    · simp [systemGibbs_apply, hab]
  rw [hρ_split, ← pow_apply_eq_iterate, map_add, pow_apply_eq_iterate, pow_apply_eq_iterate,
    hΦD, hΦO, hγ_diag]
  have hdiff_ij :
      (Matrix.diagonal (((G ^ k).map Complex.ofReal) *ᵥ vρ) +
          ∑ p : OffIdx, (ρ p.1.1 p.1.2 * (z p.1.1 p.1.2) ^ k) • Matrix.single p.1.1 p.1.2 (1 : ℂ) -
          Matrix.diagonal ((Matrix.vecMulVec vβ (fun _ : Fin d ↦ (1 : ℝ))).map
            Complex.ofReal *ᵥ vρ)) i j =
        (if i = j then
          (((G ^ k - Matrix.vecMulVec vβ (fun _ : Fin d ↦ (1 : ℝ))).map Complex.ofReal) *ᵥ vρ) i
        else (z i j) ^ k * ρ i j) := by
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      have hsum0 : (∑ p : OffIdx, (ρ p.1.1 p.1.2 * (z p.1.1 p.1.2) ^ k) *
          if p.1.1 = i ∧ p.1.2 = i then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by
          rw [ite_eq_right (fun ⟨h1, h2⟩ ↦ p.2 (h1.trans h2.symm)), mul_zero]
      rw [ite_eq_left rfl, hsum0, add_zero, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.sub_apply, Complex.ofReal_sub,
        sub_mul, Finset.sum_sub_distrib]
    · rw [ite_eq_right hij, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij,
        zero_add, sub_zero, Finset.sum_eq_single ⟨(i, j), hij⟩]
      · simp [mul_comm]
      · intro p _ hp
        rw [ite_eq_right (fun ⟨h1, h2⟩ ↦ hp (Subtype.ext (Prod.ext h1 h2))), mul_zero]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
  rw [hdiff_ij]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    by_cases hk : k = 0
    · subst hk
      have h1_le : (((1 : Matrix (Fin d) (Fin d) ℝ) -
          Matrix.vecMulVec vβ (fun _ : Fin d ↦ (1 : ℝ))).map Complex.ofReal *ᵥ vρ) i =
          vρ i - (vβ i : ℂ) := by
        have htr : ∑ m : Fin d, vρ m = 1 := by simpa [Matrix.trace, vρ] using hρ.trace
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.sub_apply,
          Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply,
          Matrix.vecMulVec_apply, mul_one, ← Finset.mul_sum, htr]
        congr 1
        rw [Finset.sum_eq_single i]
        · simp
        · intro m _ hmi; simp [hmi.symm]
        · exact fun h ↦ (h (Finset.mem_univ i)).elim
      rw [pow_zero, h1_le, pow_zero, mul_one]
      have hv_le1 : ‖vρ i‖ ≤ 1 := norm_entry_le_one_of_isDensityMatrix hρ i i
      have hvβ_le1 : ‖(vβ i : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (hvβ_pos i).le]
        calc vβ i ≤ ∑ m : Fin d, vβ m :=
              Finset.single_le_sum (fun m _ ↦ (hvβ_pos m).le) (Finset.mem_univ i)
          _ = 1 := by simpa [dotProduct, one_mul] using hvβ1
      calc ‖vρ i - (vβ i : ℂ)‖ ≤ ‖vρ i‖ + ‖(vβ i : ℂ)‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add hv_le1 hvβ_le1
        _ = 2 := by norm_num
        _ ≤ C := (le_max_right C₁ 2).trans (le_max_left _ 1)
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hG_ent := (hexp_G k hk1).2
      simp only [inv_one, one_smul] at hG_ent
      have hsum_vρ : ∑ m : Fin d, ‖vρ m‖ = 1 := by
        have hv_eq : ∀ m : Fin d, ‖vρ m‖ = population ρ m := fun m ↦ by
          have hdiag : vρ m = (population ρ m : ℂ) := by
            apply Complex.ext
            · dsimp only [vρ]; rw [population_apply, Complex.ofReal_re]
            · exact Complex.conj_eq_iff_im.mp (by simpa [vρ] using hρ.isHermitian.apply m m)
          rw [hdiag, Complex.norm_real, Real.norm_of_nonneg (population_nonneg hρ.posSemidef m)]
        simp_rw [hv_eq]
        exact sum_population_eq_one hρ
      have hmul_le :
          ‖((G ^ k - Matrix.vecMulVec vβ (fun _ : Fin d ↦ (1 : ℝ))).map Complex.ofReal *ᵥ vρ) i‖
            ≤ C₁ * ρ₁ ^ k := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
        calc ‖∑ m : Fin d, ((G ^ k - Matrix.vecMulVec vβ (fun _ : Fin d ↦ (1 : ℝ))) i m : ℂ) * vρ m‖
            ≤ ∑ m : Fin d,
                ‖((G ^ k - Matrix.vecMulVec vβ (fun _ : Fin d ↦ (1 : ℝ))) i m : ℂ) * vρ m‖ :=
              norm_sum_le _ _
          _ ≤ ∑ m : Fin d, (C₁ * ρ₁ ^ k) * ‖vρ m‖ := by
              refine Finset.sum_le_sum fun m _ ↦ ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right (hG_ent i m) (norm_nonneg _)
          _ = (C₁ * ρ₁ ^ k) * ∑ m : Fin d, ‖vρ m‖ := (Finset.mul_sum _ _ _).symm
          _ = C₁ * ρ₁ ^ k := by rw [hsum_vρ, mul_one]
      calc ‖((G ^ k - Matrix.vecMulVec vβ (fun _ : Fin d ↦ (1 : ℝ))).map Complex.ofReal *ᵥ vρ) i‖
          ≤ C₁ * ρ₁ ^ k := hmul_le
        _ ≤ C * r ^ k := by
            refine mul_le_mul ((le_max_left C₁ 2).trans (le_max_left _ 1))
              (pow_le_pow_left₀ hρ₁.1.le (le_max_left _ _) k) (pow_nonneg hρ₁.1.le k) hC_pos.le
  · rw [ite_eq_right hij, norm_mul, norm_pow]
    have hz_le : ‖z i j‖ ≤ ρ₂ := by
      have hnn : ‖z i j‖₊ ≤ ρ₂_nn := Finset.le_sup (f := fun p : OffIdx ↦ ‖z p.1.1 p.1.2‖₊)
        (Finset.mem_univ (⟨(i, j), hij⟩ : OffIdx))
      exact hnn
    calc ‖z i j‖ ^ k * ‖ρ i j‖
        ≤ ρ₂ ^ k * 1 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz_le k)
          (norm_entry_le_one_of_isDensityMatrix hρ i j) (norm_nonneg _)
          (pow_nonneg ρ₂_nn.coe_nonneg k)
      _ = 1 * ρ₂ ^ k := by ring
      _ ≤ C * r ^ k := mul_le_mul (le_max_right _ 1)
          (pow_le_pow_left₀ ρ₂_nn.coe_nonneg (le_max_right _ _) k)
          (pow_nonneg ρ₂_nn.coe_nonneg k) hC_pos.le

section L2OperatorConvergence

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_le_card_mul_entry_bound {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ)
    {a : ℝ} (ha : 0 ≤ a) (hM : ∀ i j : Fin d, ‖M i j‖ ≤ a) :
    ‖M‖ ≤ (d : ℝ) * a := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  have hi_sq : ∀ i : Fin d, ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M x) i‖ ^ 2 ≤
      a ^ 2 * ((d : ℝ) * ‖x‖ ^ 2) := fun i ↦ by
    have hsum_le : ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M x) i‖ ≤
        a * ∑ j : Fin d, ‖x j‖ := by
      simp only [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      calc ‖∑ j : Fin d, M i j * x j‖
          ≤ ∑ j : Fin d, ‖M i j * x j‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin d, a * ‖x j‖ := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM i j) (norm_nonneg _)
        _ = a * ∑ j : Fin d, ‖x j‖ := (Finset.mul_sum _ _ _).symm
    have hcs : (∑ j : Fin d, ‖x j‖) ^ 2 ≤ (d : ℝ) * ‖x‖ ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
        (f := fun j : Fin d ↦ ‖x j‖)
      simpa [Finset.card_univ, Fintype.card_fin, EuclideanSpace.norm_sq_eq] using h
    calc ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M x) i‖ ^ 2
        ≤ (a * ∑ j : Fin d, ‖x j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
      _ = a ^ 2 * (∑ j : Fin d, ‖x j‖) ^ 2 := by ring
      _ ≤ a ^ 2 * ((d : ℝ) * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hcs (sq_nonneg a)
  calc ∑ i : Fin d, ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M x) i‖ ^ 2
      ≤ ∑ _i : Fin d, a ^ 2 * ((d : ℝ) * ‖x‖ ^ 2) := Finset.sum_le_sum fun i _ ↦ hi_sq i
    _ = ((d : ℝ) * a * ‖x‖) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Quantitative exponential convergence**: under `(S)`, `(G)`, distinct nonzero
Bohr energies, and `0 < β`, there exist `r ∈ (0, 1)` and `C > 0` such that for every density
matrix `ρ` and every `k : ℕ`, `‖(thermometerChannel ψAB η U β)^[k] ρ - systemGibbs ε β‖ ≤ C * r ^ k`
in the `ℓ²` operator norm. -/
theorem exists_exp_bound_iterate_thermometerChannel [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (hBohr : HasDistinctNonzeroBohrEnergies ε)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsUniformThermalProcess ε η l ψAB U) {β : ℝ} (hβ : 0 < β) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0,
      ∀ ρ : Matrix (Fin d) (Fin d) ℂ, ρ.IsDensityMatrix → ∀ k : ℕ,
        ‖(thermometerChannel ψAB η U β)^[k] ρ - systemGibbs ε β‖ ≤ C * r ^ k := by
  obtain ⟨r, hr, C₀, hC₀, hbound⟩ :=
    exists_entrywise_exp_bound_iterate_thermometerChannel hS hε hBohr ψAB hU hβ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  refine ⟨r, hr, (d : ℝ) * C₀, mul_pos hd_pos hC₀, fun ρ hρ k ↦ ?_⟩
  have hle := l2_opNorm_le_card_mul_entry_bound
    ((thermometerChannel ψAB η U β)^[k] ρ - systemGibbs ε β)
    (mul_nonneg hC₀.le (pow_nonneg hr.1.le k)) (hbound ρ hρ k)
  linarith

end L2OperatorConvergence

/-- **Convergence to the system Gibbs state**: for every density matrix `ρ`,
`(thermometerChannel ψAB η U β)^[k] ρ → systemGibbs ε β` as `k → ∞`. -/
theorem tendsto_iterate_thermometerChannel [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (hBohr : HasDistinctNonzeroBohrEnergies ε)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsUniformThermalProcess ε η l ψAB U) {β : ℝ} (hβ : 0 < β)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix) :
    Tendsto (fun k : ℕ ↦ (thermometerChannel ψAB η U β)^[k] ρ) atTop (𝓝 (systemGibbs ε β)) := by
  obtain ⟨r, hr, C, hC, hbound⟩ :=
    exists_entrywise_exp_bound_iterate_thermometerChannel hS hε hBohr ψAB hU hβ
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hlim0 : Tendsto (fun k : ℕ ↦ C * r ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).const_mul C
  have hsub0 : Tendsto (fun k : ℕ ↦ ((thermometerChannel ψAB η U β)^[k] ρ) i j -
      systemGibbs ε β i j) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k ↦ hbound ρ hρ k i j) hlim0
  simpa only [sub_add_cancel, zero_add] using
    hsub0.add (tendsto_const_nhds (x := systemGibbs ε β i j))

/-- Iterates of `thermometerChannel` preserve density-matrix membership for `0 < β`. -/
theorem isDensityMatrix_iterate_thermometerChannel [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) (U : H_AB ≃ₗᵢ[ℂ] H_AB)
    {β : ℝ} (hβ : 0 < β) {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix) (k : ℕ) :
    ((thermometerChannel ψAB η U β)^[k] ρ).IsDensityMatrix := by
  induction k with
  | zero => exact hρ
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.map_of_isPositiveMap (isPositiveMap_thermometerChannel ψAB η U β)
      (isTracePreservingMap_thermometerChannel ψAB U (hS.summable_boltzmann hβ))

/-- For sufficiently large `k`, every energy-level population of `(thermometerChannel)^[k] ρ` is
strictly positive. -/
theorem eventually_pos_population_iterate_thermometerChannel [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (hBohr : HasDistinctNonzeroBohrEnergies ε)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsUniformThermalProcess ε η l ψAB U) {β : ℝ} (hβ : 0 < β)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix) :
    ∀ᶠ k : ℕ in atTop, ∀ j : Fin d,
      0 < population ((thermometerChannel ψAB η U β)^[k] ρ) j := by
  have hlim := tendsto_iterate_thermometerChannel hS hε hBohr ψAB hU hβ hρ
  rw [Filter.eventually_all]
  intro j
  have hj_lim : Tendsto (fun k : ℕ ↦ population ((thermometerChannel ψAB η U β)^[k] ρ) j)
      atTop (𝓝 (population (systemGibbs ε β) j)) := by
    have hjj : Tendsto (fun k : ℕ ↦ ((thermometerChannel ψAB η U β)^[k] ρ) j j) atTop
        (𝓝 (systemGibbs ε β j j)) :=
      ((continuous_apply_apply j j).tendsto _).comp hlim
    simp_rw [population_apply]
    exact Complex.continuous_re.continuousAt.tendsto.comp hjj
  have hpos_lim : 0 < population (systemGibbs ε β) j := by
    rw [population_systemGibbs]
    exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)
  exact hj_lim.eventually (eventually_gt_nhds hpos_lim)

private lemma isNonExtremalPopulations_of_pos {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {p : Fin d → ℝ} (hpos : ∀ j : Fin d, 0 < p j) (hsum : ∑ j : Fin d, p j = 1) :
    IsNonExtremalPopulations p := by
  have h0_ne_last : (0 : Fin d) ≠ lastIdx d := fun h ↦ by
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, val_lastIdx] at hv
    omega
  rw [isNonExtremalPopulations_iff]
  refine ⟨fun j ↦ (hpos j).le, hsum, ?_, ?_⟩
  · have hsplit := Finset.add_sum_erase Finset.univ p (Finset.mem_univ (0 : Fin d))
    have hle : p (lastIdx d) ≤ ∑ j ∈ Finset.univ.erase (0 : Fin d), p j :=
      Finset.single_le_sum (fun j _ ↦ (hpos j).le)
        (Finset.mem_erase.mpr ⟨h0_ne_last.symm, Finset.mem_univ _⟩)
    linarith [hpos (lastIdx d)]
  · have hsplit := Finset.add_sum_erase Finset.univ p (Finset.mem_univ (lastIdx d))
    have hle : p 0 ≤ ∑ j ∈ Finset.univ.erase (lastIdx d), p j :=
      Finset.single_le_sum (fun j _ ↦ (hpos j).le)
        (Finset.mem_erase.mpr ⟨h0_ne_last, Finset.mem_univ _⟩)
    linarith [hpos 0]

/-- When `2 ≤ d`, `(thermometerChannel)^[k] ρ` eventually lies in the non-extremal state space
(`IsNonExtremalPopulations`). -/
theorem eventually_nonExtremal_iterate_thermometerChannel [NeZero d] [NeZero m_B]
    (hd : 2 ≤ d) {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (hBohr : HasDistinctNonzeroBohrEnergies ε)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsUniformThermalProcess ε η l ψAB U) {β : ℝ} (hβ : 0 < β)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix) :
    ∀ᶠ k : ℕ in atTop,
      IsNonExtremalPopulations (population ((thermometerChannel ψAB η U β)^[k] ρ)) :=
  (eventually_pos_population_iterate_thermometerChannel hS hε hBohr ψAB hU hβ hρ).mono fun k hk ↦
    isNonExtremalPopulations_of_pos hd hk
      (sum_population_eq_one (isDensityMatrix_iterate_thermometerChannel hS ψAB U hβ hρ k))

/-- Eventually along the iteration `(thermometerChannel)^[k] ρ`, `stateContactTemperature` is the
exact root of `extendedHeatFlow = 0`. -/
theorem eventually_extendedHeatFlow_iterate_stateContactTemperature [NeZero d] [NeZero m_B]
    (hd : 2 ≤ d) {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (hBohr : HasDistinctNonzeroBohrEnergies ε)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsUniformThermalProcess ε η l ψAB U) {β : ℝ} (hβ : 0 < β)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix) :
    ∀ᶠ k : ℕ in atTop,
      let ρk := (thermometerChannel ψAB η U β)^[k] ρ
      extendedHeatFlow ε (population ρk) (stateContactTemperature ε ρk) = 0 := by
  refine (eventually_nonExtremal_iterate_thermometerChannel hd hS hε hBohr ψAB hU hβ hρ).mono
    fun k hk ↦ ?_
  have hdm := isDensityMatrix_iterate_thermometerChannel hS ψAB U hβ hρ k
  obtain ⟨h0, hlast⟩ := (isNonExtremalPopulations_population_iff hdm).mp hk
  exact extendedHeatFlow_stateContactTemperature hS.strictMono hdm h0 hlast

/-- **Convergence of contact temperature**: for `2 ≤ d` and every density matrix
`ρ`, the contact temperature along the thermal-channel trajectory converges to the bath inverse
temperature `β`: `stateContactTemperature ε ((thermometerChannel ψAB η U β)^[k] ρ) → β`. -/
theorem tendsto_stateContactTemperature_iterate_thermometerChannel [NeZero d] [NeZero m_B]
    (hd : 2 ≤ d) {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (hBohr : HasDistinctNonzeroBohrEnergies ε)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsUniformThermalProcess ε η l ψAB U) {β : ℝ} (hβ : 0 < β)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix) :
    Tendsto (fun k : ℕ ↦ stateContactTemperature ε ((thermometerChannel ψAB η U β)^[k] ρ))
      atTop (𝓝 β) := by
  obtain ⟨U_loc, -, βMap, hU_open, hγU, -, -, -, hβMap_γ, hβMap_an, -, -, hct_eq⟩ :=
    exists_analyticOnNhd_matrix_contactTemperature_systemGibbs hd hS.strictMono hβ
  have hlim_raw := tendsto_iterate_thermometerChannel hS hε hBohr ψAB hU hβ hρ
  have hlim : Tendsto (fun k : ℕ ↦ (fun i j ↦ ((thermometerChannel ψAB η U β)^[k] ρ) i j))
      atTop (𝓝 (fun i j ↦ systemGibbs ε β i j)) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro j
    exact ((continuous_apply_apply i j).tendsto _).comp hlim_raw
  have hev_mem : ∀ᶠ k : ℕ in atTop,
      (fun i j ↦ ((thermometerChannel ψAB η U β)^[k] ρ) i j) ∈ U_loc :=
    hlim.eventually (hU_open.mem_nhds hγU)
  have hev_eq : (fun k ↦ stateContactTemperature ε ((thermometerChannel ψAB η U β)^[k] ρ))
      =ᶠ[atTop] fun k ↦ βMap (fun i j ↦ ((thermometerChannel ψAB η U β)^[k] ρ) i j) :=
    hev_mem.mono fun k hk ↦
      hct_eq _ (isDensityMatrix_iterate_thermometerChannel hS ψAB U hβ hρ k) hk
  have hcont : ContinuousAt βMap (fun i j ↦ systemGibbs ε β i j) :=
    (hβMap_an _ hγU).continuousAt
  refine Tendsto.congr' (hev_eq.mono fun _ h ↦ h.symm) ?_
  have hcomp := hcont.tendsto.comp hlim
  rwa [hβMap_γ] at hcomp

end ConvergenceAndContactTemp

/-! ### 5. Unconditional Non-Degenerate Joint-Hypothesis Witness for Section 5 & Section 5.1 -/

section JointWitness

/-- Unconditional concrete non-degenerate joint-hypothesis witness (`d = 2`, `m_B = 1`, `N = 1`,
`ε = ![0, 1]`, `ρ = diag(3/4, 1/4)`, `β = 1`, `JointSpace 2 1`) jointly inhabiting `(S)`,
distinct nonzero Bohr energies, an infinite-reservoir energy-conserving uniform thermal process
`U`, non-identity homogeneous reduced thermal channel `Φ_β`, strict entropy growth
`S(ρ) < S(Φ_β(ρ))`, Theorem 5 (`rootMultiplicity 1 = 1`, unique Gibbs fixed point, rank-one
projection eigenspace, spectral gap), exponential convergence `(Φ_β)^[k] ρ → γ_β`, and
`β_c((Φ_β)^[k] ρ) → β`. -/
theorem thermalChannels_concrete_joint_witness :
    let ε : Fin 2 → ℝ := ![0, 1]
    let η : ℕ → ℝ := fun k ↦ (k : ℝ)
    let ηR : ℕ × Fin 1 → ℝ := fun p ↦ η p.1
    let l : Fin 2 → ℕ := ![0, 1]
    let ρ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal fun j ↦ ((![(3 / 4 : ℝ), 1 / 4] j) : ℂ)
    let β : ℝ := 1
    IsCommensurateSpectrum ε η 1 ∧
      HasDistinctNonzeroBohrEnergies ε ∧
      ρ.IsDensityMatrix ∧
      ρ ≠ eigenstateDensity 0 ∧
      0 < upperHeatFlow ε (population ρ) 0 ∧
      β < stateContactTemperature ε ρ ∧
      ∃ U : JointSpace 2 1 ≃ₗᵢ[ℂ] JointSpace 2 1,
        IsUniformThermalProcess ε η l (jointBasis 2 1) U ∧
        IsEnergyConservingUnitary ε ηR (jointBasis 2 1) U ∧
        reducedThermalChannel (jointBasis 2 1) ηR U β ≠ LinearMap.id ∧
        IsHomogeneousChannel (jointBasis 2 1) ηR U β ∧
        ρ.vonNeumannEntropy < (thermometerChannel (jointBasis 2 1) η U β ρ).vonNeumannEntropy ∧
        (thermometerChannel (jointBasis 2 1) η U β).charpoly.rootMultiplicity 1 = 1 ∧
        (∀ X : Matrix (Fin 2) (Fin 2) ℂ,
          thermometerChannel (jointBasis 2 1) η U β X = X ↔
            ∃ c : ℂ, X = c • systemGibbs ε β) ∧
        LinearMap.range (gibbsProjection ε β) =
          Module.End.eigenspace (thermometerChannel (jointBasis 2 1) η U β) 1 ∧
        (∀ μ : ℂ, μ ∈ spectrum ℂ (thermometerChannel (jointBasis 2 1) η U β) →
          μ ≠ 1 → ‖μ‖ < 1) ∧
        Tendsto (fun k : ℕ ↦ (thermometerChannel (jointBasis 2 1) η U β)^[k] ρ)
          atTop (𝓝 (systemGibbs ε β)) ∧
        Tendsto
          (fun k ↦ stateContactTemperature ε ((thermometerChannel (jointBasis 2 1) η U β)^[k] ρ))
          atTop (𝓝 β) := by
  intro ε η ηR l ρ β
  obtain ⟨hS, -, hN, -, -, hcomm⟩ := finTwo_commensurate_spec
  have hBohr : HasDistinctNonzeroBohrEnergies ε := hasDistinctNonzeroBohrEnergies_finTwo
  have hρ : ρ.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
    ⟨Matrix.PosSemidef.diagonal fun j ↦ by
      rw [Pi.zero_apply, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨by fin_cases j <;> norm_num, rfl⟩,
    by simp [ρ, Matrix.trace, Fin.sum_univ_two]; norm_num⟩
  have hpop0 : population ρ 0 = 3 / 4 := by simp [ρ, population_apply]
  have hpop1 : population ρ 1 = 1 / 4 := by simp [ρ, population_apply]
  have hρ_ne0 : ρ ≠ eigenstateDensity 0 := fun h ↦ by
    have := congrArg (fun M ↦ population M 0) h
    rw [hpop0, population_eigenstateDensity, ite_eq_left rfl] at this
    norm_num at this
  have hρ_ne_last : ρ ≠ eigenstateDensity (lastIdx 2) := fun h ↦ by
    have := congrArg (fun M ↦ population M (lastIdx 2)) h
    have h1 : (lastIdx 2 : Fin 2) = 1 := Fin.ext (val_lastIdx 2)
    rw [h1, hpop1, ← h1, population_eigenstateDensity, ite_eq_left rfl] at this
    norm_num at this
  have hQ_eq (t : ℝ) :
      upperHeatFlow ε (population ρ) t = (Real.exp (-t) * (3 / 4) - 1 / 4) / 2 := by
    rw [upperHeatFlow_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, zero_add]
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.zero_lt_one, ↓reduceIte, lt_self_iff_false, add_zero, mul_one,
      ε, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, hpop0, hpop1]
    have hsum : (∑ m : Fin 2, if m < (1 : Fin 2) then (1 : ℝ) - ![0, 1] m else 0) = 1 := by
      rw [Fin.sum_univ_two]; simp
    rw [hsum]; norm_num
  have hQ0 : 0 < upperHeatFlow ε (population ρ) 0 := by
    rw [hQ_eq 0, neg_zero, Real.exp_zero]; norm_num
  have hβ_lt : β < stateContactTemperature ε ρ := by
    have hne := (isNonExtremalPopulations_population_iff hρ).mpr ⟨hρ_ne0, hρ_ne_last⟩
    have hanti := strictAnti_extendedHeatFlow hS.strictMono (isNonExtremalPopulations_iff.mp hne).1
      (exists_lt_last_pos_of_isNonExtremalPopulations hne)
      (exists_pos_idx_pos_of_isNonExtremalPopulations hne)
    by_contra! hle
    have h1 := hanti.antitone hle
    rw [extendedHeatFlow_stateContactTemperature hS.strictMono hρ hρ_ne0 hρ_ne_last,
      extendedHeatFlow_of_pos _ _ zero_lt_one, hQ_eq 1] at h1
    have hexp : (1 / 3 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 1) Real.exp_one_lt_three
    linarith
  obtain ⟨U, hU⟩ := exists_uniformThermalProcess hN
    (isCommensurateSpectrum_iff.mp hS).2.1 hcomm (jointBasis 2 1)
  have hV := isEnergyConservingUnitary_of_isThermalProcess hU.isThermalProcess
  have hne_id : reducedThermalChannel (jointBasis 2 1) ηR U β ≠ LinearMap.id := fun hid ↦ by
    have h00 := congrArg (fun T ↦ (T (Matrix.single (0 : Fin 2) 0 (1 : ℂ)) 1 1).re) hid
    have hpos10 := isUniformThermalProcess_implies_pos hS hcomm (jointBasis 2 1) hU zero_lt_one 1 0
    rw [thermometerStochasticMatrix_apply, thermometerChannel_eq_reducedThermalChannel,
      eigenstateDensity_def] at hpos10
    change 0 < (reducedThermalChannel (jointBasis 2 1) ηR U β
      (Matrix.single (0 : Fin 2) 0 (1 : ℂ)) 1 1).re at hpos10
    have hzero10 : ((LinearMap.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
      (Matrix.single (0 : Fin 2) 0 (1 : ℂ)) 1 1).re = 0 := by simp
    linarith
  exact ⟨hS, hBohr, hρ, hρ_ne0, hQ0, hβ_lt, ⟨U, hU, hV, hne_id,
    isHomogeneousChannel_thermometerChannel hS hcomm (jointBasis 2 1) hU β,
    vonNeumannEntropy_lt_thermometerChannel hS hcomm (jointBasis 2 1) hU hρ hρ_ne0 hQ0
      zero_lt_one hβ_lt,
    rootMultiplicity_one_thermometerChannel hS hcomm hBohr (jointBasis 2 1) hU zero_lt_one,
    thermometerChannel_eq_self_iff hS hcomm hBohr (jointBasis 2 1) hU zero_lt_one,
    range_gibbsProjection_eq_eigenspace hS hcomm hBohr (jointBasis 2 1) hU zero_lt_one,
    fun _ hμ hμ1 ↦
      norm_lt_one_of_mem_spectrum_thermometerChannel hS hcomm hBohr (jointBasis 2 1) hU
        zero_lt_one hμ hμ1,
    tendsto_iterate_thermometerChannel hS hcomm hBohr (jointBasis 2 1) hU zero_lt_one hρ,
    tendsto_stateContactTemperature_iterate_thermometerChannel (by decide : 2 ≤ 2) hS hcomm
      hBohr (jointBasis 2 1) hU zero_lt_one hρ⟩⟩

end JointWitness

end Papers.arxiv_2606_31969

end
