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

public import Papers.arxiv_2606_31969.HeatFlowMonotonicity
public import Papers.arxiv_2606_31969.JointShellProcess

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Infinite-Bath Heat Flow Theorem (Theorem 1), Remarks, and Appendix A.1

Formalization of Theorem 1 (`\label{Qunbounded}`, Remarks
(i)–(iv)) and Appendix A.1 (`\label{013}`–`\label{016}`) from Joye and Merkli, *The contact
temperature of arbitrary quantum states* (`arXiv:2606.31969v1`); see
`Papers.arxiv-2606.31969.TransitionSpectrum` and `Papers.arxiv-2606.31969.TransitionAsymptotics`
for Proposition 1, its remarks, and the Appendix A.2 `G⁻(β)` lemma.

## Main declarations

- **Theorem 1 and zero-temperature limit**:
  `thermometerStochasticMatrix_eq_upperTransitionMatrix_of_uniform`,
  `integral_infiniteHaarShellMeasure_thermometerStochasticMatrix_eq_upperTransitionMatrix`,
  `energyFlowA_eq_upperHeatFlow_of_uniform`,
  `integral_infiniteHaarShellMeasure_energyFlowA_eq_upperHeatFlow`,
  `tendsto_energyFlowA_nhdsWithin_zero_of_uniform`,
  `tendsto_integral_energyFlowA_nhdsWithin_zero`,
  `energyFlowA_eq_of_uniform_independent_of_bath`,
  `integral_infiniteHaarShellMeasure_energyFlowA_independent_of_bath`.
- **Remarks (i)–(iv)**: `upperHeatFlow_eq_sub_split`, `upperHeatFlow_add_const`,
  `upperHeatFlow_inflow_nonneg`, `upperHeatFlow_outflow_nonneg`,
  `upperHeatFlow_inflow_congr_ne_lastIdx`, `upperHeatFlow_inflow_update_lastIdx`,
  `upperHeatFlow_outflow_congr_ne_zero`, `upperHeatFlow_outflow_update_zero`,
  `upperHeatFlow_inflow_pos_iff`, `upperHeatFlow_inflow_eq_zero_iff`,
  `upperHeatFlow_outflow_pos_iff`, `upperHeatFlow_outflow_eq_zero_iff`,
  `upperHeatFlow_inflow_population_pos_iff`, `upperHeatFlow_inflow_population_eq_zero_iff`,
  `upperHeatFlow_outflow_population_pos_iff`, `upperHeatFlow_outflow_population_eq_zero_iff`,
  `upperHeatFlow_inflow_eigenstateDensity_zero_pos`,
  `upperHeatFlow_outflow_eigenstateDensity_zero_eq_zero`,
  `upperHeatFlow_inflow_eigenstateDensity_lastIdx_eq_zero`,
  `upperHeatFlow_outflow_eigenstateDensity_lastIdx_pos`,
  `upperHeatFlow_pos_of_strictAnti_exp_mul`, `upperHeatFlow_neg_of_strictMono_exp_mul`,
  `upperHeatFlow_eq_zero_of_const_exp_mul`, `upperHeatFlow_systemGibbs`.
- **Appendix A.1 & Joint Witness**: `upperTransitionMatrix_entry_eq_shift`,
  `iteratedDeriv_F1_zero_eq`, `iteratedDeriv_F2_zero_eq`, `iteratedDeriv_F1_zero_eq_F2`,
  `tendsto_F1_atTop_eq_tendsto_F2_atTop`, `theoremOne_concrete_joint_witness`.

## Source correspondence

Corresponds to Section 2.4 (`\label{Qunbounded}`–`\label{qa0}`, Remarks (i)–(iv)) and Appendix A.1
(`\label{013}`–`\label{016}`) of `arXiv:2606.31969v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Topology
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2606_31969

/-! ### Private Helpers -/

private lemma hasDerivAt_exp_neg_mul' (a β : ℝ) :
    HasDerivAt (fun x ↦ Real.exp (-x * a)) (-a * Real.exp (-β * a)) β := by
  convert ((hasDerivAt_neg β).mul_const a).exp using 1; ring

private lemma sum_ite_lt_one' {d : ℕ} (k : Fin d) :
    (∑ m : Fin d, if m < k then (1 : ℝ) else 0) = (k.1 : ℝ) := by
  have hbij : (∑ m : Fin d, if m < k then (1 : ℝ) else 0) = ∑ _ ∈ Finset.range k.1, (1 : ℝ) := by
    rw [← Finset.sum_filter]
    exact Finset.sum_bij' (fun m _ ↦ m.1)
      (fun n hn ↦ ⟨n, lt_trans (Finset.mem_range.mp hn) k.isLt⟩)
      (fun m hm ↦ Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hm).2))
      (fun n hn ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_range.mp hn)⟩)
      (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  rw [hbij, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private lemma gap_ite_nonneg' {d : ℕ} {ε : Fin d → ℝ} (hε : StrictMono ε) (m k : Fin d) :
    0 ≤ if m < k then ε k - ε m else 0 := by
  split_ifs with h <;> [exact (sub_pos.mpr (hε h)).le; rfl]

private lemma sum_gap_pos' {d : ℕ} [NeZero d] {ε : Fin d → ℝ} (hε : StrictMono ε)
    {k : Fin d} (hk : (0 : Fin d) < k) :
    0 < ∑ l : Fin d, if l < k then ε k - ε l else 0 :=
  Finset.sum_pos' (fun l _ ↦ gap_ite_nonneg' hε l k)
    ⟨0, Finset.mem_univ 0, by rw [ite_eq_left hk]; exact sub_pos.mpr (hε hk)⟩

/-- Shifted-exponent representation of `upperTransitionMatrix ε β j j'`, depending only on energy
differences `ε s - ε j'`. -/
theorem upperTransitionMatrix_entry_eq_shift {d : ℕ} [NeZero d]
    (ε : Fin d → ℝ) (β : ℝ) (j j' : Fin d) :
    upperTransitionMatrix ε β j j' =
      (∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then (s.1 + 1 : ℝ)⁻¹ *
        (Real.exp (-β * (ε s - ε j')) - Real.exp (-β * (ε ⟨s.1 + 1, h.2⟩ - ε j'))) else 0) +
      (d : ℝ)⁻¹ * Real.exp (-β * (ε (lastIdx d) - ε j')) := by
  have hexp : ∀ x : ℝ, Real.exp (β * ε j') * Real.exp (-β * x) = Real.exp (-β * (x - ε j')) :=
    fun x ↦ by rw [← Real.exp_add]; congr 1; ring
  rw [upperTransitionMatrix_apply, mul_add, Finset.mul_sum]; congr 1
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d
    · rw [dite_eq_left h, dite_eq_left h, mul_left_comm, mul_sub, hexp, hexp]
    · rw [dite_eq_right h, dite_eq_right h, mul_zero]
  · rw [mul_left_comm, hexp]

/-! ### 1. Theorem 1, Split Heat Flow, Zero-Temperature Limit, and Remarks -/

section TheoremOne

variable {d m_B : ℕ} {H_AB : Type*} [NormedAddCommGroup H_AB] [InnerProductSpace ℂ H_AB]
  [CompleteSpace H_AB]

/-- Under `(S)` and uniformity `(G)`, `thermometerStochasticMatrix` equals `upperTransitionMatrix`
for every `0 < β`. -/
theorem thermometerStochasticMatrix_eq_upperTransitionMatrix_of_uniform [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsUniformThermalProcess ε η l ψAB U) {β : ℝ} (hβ : 0 < β) :
    thermometerStochasticMatrix ψAB η U β = upperTransitionMatrix ε β := by
  ext j j'
  rw [thermometerStochasticMatrix_eq_of_uniform hS hε ψAB hU hβ j j',
    upperTransitionMatrix_apply, lastIdx_def]

/-- Under `(S)` and Haar randomness `(R)`, the expected entry of `thermometerStochasticMatrix`
equals `upperTransitionMatrix ε β j j'` for every `0 < β`. -/
theorem integral_infiniteHaarShellMeasure_thermometerStochasticMatrix_eq_upperTransitionMatrix
    [NeZero d] [NeZero m_B] {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ}
    (hS : IsCommensurateSpectrum ε η N) {l : Fin d → ℕ}
    (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {β : ℝ} (hβ : 0 < β) (j j' : Fin d) :
    (∫ V, thermometerStochasticMatrix ψAB η (unitaryOfShellUnitaries ψAB l V) β j j'
      ∂infiniteHaarShellMeasure l m_B) = upperTransitionMatrix ε β j j' := by
  rw [integral_infiniteHaarShellMeasure_thermometerStochasticMatrix hS hε ψAB hβ j j',
    upperTransitionMatrix_apply, lastIdx_def]

/-- **Theorem 1 under `(G)`**: for `0 < β`, `energyFlowA` equals
`upperHeatFlow ε (population ρ) β`. -/
theorem energyFlowA_eq_upperHeatFlow_of_uniform [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsUniformThermalProcess ε η l ψAB U) (ρ : Matrix (Fin d) (Fin d) ℂ)
    {β : ℝ} (hβ : 0 < β) :
    energyFlowA ε η ψAB U ρ β = upperHeatFlow ε (population ρ) β := by
  rw [energyFlowA_eq_stochasticMatrix hS.strictMono.injective η ψAB hU.isThermalProcess ρ β,
    thermometerStochasticMatrix_eq_upperTransitionMatrix_of_uniform hS hε ψAB hU hβ]
  exact sum_upperTransitionMatrix_eq_upperHeatFlow ε (population ρ) β

/-- **Theorem 1 under `(R)`**: for `0 < β`, the Haar expectation of
`energyFlowA` equals `upperHeatFlow ε (population ρ) β`. -/
theorem integral_infiniteHaarShellMeasure_energyFlowA_eq_upperHeatFlow [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (ρ : Matrix (Fin d) (Fin d) ℂ) {β : ℝ} (hβ : 0 < β) :
    (∫ V, energyFlowA ε η ψAB (unitaryOfShellUnitaries ψAB l V) ρ β
      ∂infiniteHaarShellMeasure l m_B) = upperHeatFlow ε (population ρ) β := by
  rw [integral_infiniteHaarShellMeasure_energyFlowA hS hε ψAB ρ hβ,
    ← sum_upperTransitionMatrix_eq_upperHeatFlow ε (population ρ) β]
  simp_rw [upperTransitionMatrix_apply, lastIdx_def]

/-- Zero-temperature limit `β → 0⁺` of `energyFlowA` under uniformity `(G)`. -/
theorem tendsto_energyFlowA_nhdsWithin_zero_of_uniform [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsUniformThermalProcess ε η l ψAB U) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hsum : ∑ j : Fin d, population ρ j = 1) :
    Tendsto (fun β ↦ energyFlowA ε η ψAB U ρ β) (𝓝[>] 0)
      (𝓝 (∑ j : Fin d, ε j * (1 / (d : ℝ) - population ρ j))) := by
  have hev : (fun β ↦ energyFlowA ε η ψAB U ρ β) =ᶠ[𝓝[>] 0] upperHeatFlow ε (population ρ) :=
    eventually_nhdsWithin_of_forall fun β hβ ↦
      energyFlowA_eq_upperHeatFlow_of_uniform hS hε ψAB hU ρ hβ
  rw [← upperHeatFlow_zero_of_sum_eq_one ε hsum]
  exact ((analyticOnNhd_upperHeatFlow ε (population ρ) 0
    (Set.mem_univ 0)).continuousAt.continuousWithinAt.tendsto).congr' hev.symm

/-- Zero-temperature limit `β → 0⁺` of the Haar-averaged `energyFlowA` under `(R)`.
-/
theorem tendsto_integral_energyFlowA_nhdsWithin_zero [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hsum : ∑ j : Fin d, population ρ j = 1) :
    Tendsto
      (fun β ↦ ∫ V, energyFlowA ε η ψAB (unitaryOfShellUnitaries ψAB l V) ρ β
        ∂infiniteHaarShellMeasure l m_B)
      (𝓝[>] 0) (𝓝 (∑ j : Fin d, ε j * (1 / (d : ℝ) - population ρ j))) := by
  have hev : (fun β ↦ ∫ V, energyFlowA ε η ψAB (unitaryOfShellUnitaries ψAB l V) ρ β
      ∂infiniteHaarShellMeasure l m_B) =ᶠ[𝓝[>] 0] upperHeatFlow ε (population ρ) :=
    eventually_nhdsWithin_of_forall fun β hβ ↦
      integral_infiniteHaarShellMeasure_energyFlowA_eq_upperHeatFlow hS hε ψAB ρ hβ
  rw [← upperHeatFlow_zero_of_sum_eq_one ε hsum]
  exact ((analyticOnNhd_upperHeatFlow ε (population ρ) 0
    (Set.mem_univ 0)).continuousAt.continuousWithinAt.tendsto).congr' hev.symm

/-- Bath-parameter independence of `energyFlowA` under `(S)` and `(G)` (Theorem 1, Remark (i)). -/
theorem energyFlowA_eq_of_uniform_independent_of_bath [NeZero d] {m_B₁ m_B₂ : ℕ}
    [NeZero m_B₁] [NeZero m_B₂] {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {ε : Fin d → ℝ} {η₁ η₂ : ℕ → ℝ} {N₁ N₂ : ℕ}
    (hS₁ : IsCommensurateSpectrum ε η₁ N₁) (hS₂ : IsCommensurateSpectrum ε η₂ N₂)
    {l₁ l₂ : Fin d → ℕ}
    (hε₁ : ∀ s : Fin d, ε s = ε 0 + (l₁ s : ℝ) / N₁)
    (hε₂ : ∀ s : Fin d, ε s = ε 0 + (l₂ s : ℝ) / N₂)
    (ψ₁ : HilbertBasis (Fin d × (ℕ × Fin m_B₁)) ℂ H₁)
    (ψ₂ : HilbertBasis (Fin d × (ℕ × Fin m_B₂)) ℂ H₂)
    {U₁ : H₁ ≃ₗᵢ[ℂ] H₁} {U₂ : H₂ ≃ₗᵢ[ℂ] H₂}
    (hU₁ : IsUniformThermalProcess ε η₁ l₁ ψ₁ U₁)
    (hU₂ : IsUniformThermalProcess ε η₂ l₂ ψ₂ U₂)
    (ρ : Matrix (Fin d) (Fin d) ℂ) {β : ℝ} (hβ : 0 < β) :
    energyFlowA ε η₁ ψ₁ U₁ ρ β = energyFlowA ε η₂ ψ₂ U₂ ρ β := by
  rw [energyFlowA_eq_upperHeatFlow_of_uniform hS₁ hε₁ ψ₁ hU₁ ρ hβ,
    energyFlowA_eq_upperHeatFlow_of_uniform hS₂ hε₂ ψ₂ hU₂ ρ hβ]

/-- Bath-parameter independence of the Haar-averaged `energyFlowA` under `(S)` and `(R)`
(Theorem 1, Remark (i)). -/
theorem integral_infiniteHaarShellMeasure_energyFlowA_independent_of_bath [NeZero d]
    {m_B₁ m_B₂ : ℕ} [NeZero m_B₁] [NeZero m_B₂] {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {ε : Fin d → ℝ} {η₁ η₂ : ℕ → ℝ} {N₁ N₂ : ℕ}
    (hS₁ : IsCommensurateSpectrum ε η₁ N₁) (hS₂ : IsCommensurateSpectrum ε η₂ N₂)
    {l₁ l₂ : Fin d → ℕ}
    (hε₁ : ∀ s : Fin d, ε s = ε 0 + (l₁ s : ℝ) / N₁)
    (hε₂ : ∀ s : Fin d, ε s = ε 0 + (l₂ s : ℝ) / N₂)
    (ψ₁ : HilbertBasis (Fin d × (ℕ × Fin m_B₁)) ℂ H₁)
    (ψ₂ : HilbertBasis (Fin d × (ℕ × Fin m_B₂)) ℂ H₂)
    (ρ : Matrix (Fin d) (Fin d) ℂ) {β : ℝ} (hβ : 0 < β) :
    (∫ V, energyFlowA ε η₁ ψ₁ (unitaryOfShellUnitaries ψ₁ l₁ V) ρ β
      ∂infiniteHaarShellMeasure l₁ m_B₁) =
    (∫ V, energyFlowA ε η₂ ψ₂ (unitaryOfShellUnitaries ψ₂ l₂ V) ρ β
      ∂infiniteHaarShellMeasure l₂ m_B₂) := by
  rw [integral_infiniteHaarShellMeasure_energyFlowA_eq_upperHeatFlow hS₁ hε₁ ψ₁ ρ hβ,
    integral_infiniteHaarShellMeasure_energyFlowA_eq_upperHeatFlow hS₂ hε₂ ψ₂ ρ hβ]

end TheoremOne

section HeatFlowRemarks

/-- Split form separating `upperHeatFlow ε p β` into its positive-direction
inflow and outflow sums. -/
theorem upperHeatFlow_eq_sub_split {d : ℕ} (ε p : Fin d → ℝ) (β : ℝ) :
    upperHeatFlow ε p β =
      (∑ k : Fin d, ∑ j : Fin d, if j < k then
        (Real.exp (-β * (ε k - ε j)) * p j / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
          ∑ l : Fin d, if l < k then (ε k - ε l) else 0 else 0) -
      (∑ k : Fin d, if 0 < k.1 then
        (p k / (k.1 + 1 : ℝ)) * ∑ l : Fin d, if l < k then (ε k - ε l) else 0 else 0) := by
  rw [upperHeatFlow_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub : ∀ j : Fin d, (if j < k then
      ((Real.exp (-β * (ε k - ε j)) * p j - p k) / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
        ∑ l : Fin d, if l < k then (ε k - ε l) else 0 else 0) =
      (if j < k then
        (Real.exp (-β * (ε k - ε j)) * p j / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
          ∑ l : Fin d, if l < k then (ε k - ε l) else 0 else 0) -
      (if j < k then (1 : ℝ) else 0) * ((p k / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
        ∑ l : Fin d, if l < k then (ε k - ε l) else 0) := fun j ↦ by split_ifs <;> ring
  simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_ite_lt_one']
  congr 1
  by_cases hk : 0 < k.1
  · rw [ite_eq_left hk]; have hk0 : (k.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'; field_simp [hk0]
  · rw [ite_eq_right hk, Nat.eq_zero_of_not_pos hk]; simp

/-- Energy-shift invariance of `upperHeatFlow` (Theorem 1, Remark (i)). -/
theorem upperHeatFlow_add_const {d : ℕ} (ε p : Fin d → ℝ) (α β : ℝ) :
    upperHeatFlow (fun j ↦ ε j + α) p β = upperHeatFlow ε p β := by
  rw [upperHeatFlow_apply, upperHeatFlow_apply]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjk : j < k
  · rw [ite_eq_left hjk, ite_eq_left hjk, show (ε k + α) - (ε j + α) = ε k - ε j by ring]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> ring
  · rw [ite_eq_right hjk, ite_eq_right hjk]

/-- Nonnegativity of the first (inflow) term of `\label{qabeta}` when `ε` is strictly increasing
and `p ≥ 0` (Theorem 1, Remark (ii)). -/
theorem upperHeatFlow_inflow_nonneg {d : ℕ} {ε p : Fin d → ℝ}
    (hε : StrictMono ε) (hp : ∀ j, 0 ≤ p j) (β : ℝ) :
    0 ≤ ∑ k : Fin d, ∑ j : Fin d, if j < k then
      (Real.exp (-β * (ε k - ε j)) * p j / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
        ∑ l : Fin d, if l < k then (ε k - ε l) else 0 else 0 :=
  Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ by
    by_cases hjk : j < k
    · rw [ite_eq_left hjk]
      exact mul_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le (hp j)) (by positivity))
        (Finset.sum_nonneg fun l _ ↦ gap_ite_nonneg' hε l k)
    · rw [ite_eq_right hjk]

/-- Nonnegativity of the second (outflow) term of `\label{qabeta}` when `ε` is strictly increasing
and `p ≥ 0` (Theorem 1, Remark (ii)). -/
theorem upperHeatFlow_outflow_nonneg {d : ℕ} {ε p : Fin d → ℝ}
    (hε : StrictMono ε) (hp : ∀ j, 0 ≤ p j) :
    0 ≤ ∑ k : Fin d, if 0 < k.1 then
      (p k / (k.1 + 1 : ℝ)) * ∑ l : Fin d, if l < k then (ε k - ε l) else 0 else 0 :=
  Finset.sum_nonneg fun k _ ↦ by
    by_cases hk : 0 < k.1
    · rw [ite_eq_left hk]
      exact mul_nonneg (div_nonneg (hp k) (by positivity))
        (Finset.sum_nonneg fun l _ ↦ gap_ite_nonneg' hε l k)
    · rw [ite_eq_right hk]

/-- Independence of the inflow term in `\label{qabeta}` from `p (lastIdx d)`: two vectors
agreeing on all indices `j ≠ lastIdx d` yield identical inflow (Theorem 1, Remark (iii)). -/
theorem upperHeatFlow_inflow_congr_ne_lastIdx {d : ℕ} [NeZero d] (ε : Fin d → ℝ)
    {p q : Fin d → ℝ} (hpq : ∀ j : Fin d, j ≠ lastIdx d → p j = q j) (β : ℝ) :
    (∑ k : Fin d, ∑ j : Fin d, if j < k then
      (Real.exp (-β * (ε k - ε j)) * p j / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
        ∑ l : Fin d, if l < k then (ε k - ε l) else 0 else 0) =
    ∑ k : Fin d, ∑ j : Fin d, if j < k then
      (Real.exp (-β * (ε k - ε j)) * q j / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
        ∑ l : Fin d, if l < k then (ε k - ε l) else 0 else 0 := by
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjk : j < k
  · have hjne : j ≠ lastIdx d := fun h ↦ by
      have hk := k.isLt
      have hjv : j.1 < k.1 := hjk
      rw [h, val_lastIdx] at hjv
      omega
    rw [ite_eq_left hjk, ite_eq_left hjk, hpq j hjne]
  · rw [ite_eq_right hjk, ite_eq_right hjk]

/-- Changing `p (lastIdx d)` to any value `c` leaves the inflow term of `\label{qabeta}`
unchanged (Theorem 1, Remark (iii)). -/
theorem upperHeatFlow_inflow_update_lastIdx {d : ℕ} [NeZero d] (ε p : Fin d → ℝ)
    (β c : ℝ) :
    (∑ k : Fin d, ∑ j : Fin d, if j < k then
      (Real.exp (-β * (ε k - ε j)) * Function.update p (lastIdx d) c j /
        ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
        ∑ l : Fin d, if l < k then (ε k - ε l) else 0 else 0) =
    ∑ k : Fin d, ∑ j : Fin d, if j < k then
      (Real.exp (-β * (ε k - ε j)) * p j / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
        ∑ l : Fin d, if l < k then (ε k - ε l) else 0 else 0 :=
  upperHeatFlow_inflow_congr_ne_lastIdx ε (fun _ hj ↦ Function.update_of_ne hj c p) β

/-- Independence of the outflow term in `\label{qabeta}` from `p 0`: two vectors agreeing on
all indices `k ≠ 0` yield identical outflow (Theorem 1, Remark (iii)). -/
theorem upperHeatFlow_outflow_congr_ne_zero {d : ℕ} [NeZero d] (ε : Fin d → ℝ)
    {p q : Fin d → ℝ} (hpq : ∀ k : Fin d, k ≠ 0 → p k = q k) :
    (∑ k : Fin d, if 0 < k.1 then
      (p k / (k.1 + 1 : ℝ)) * ∑ l : Fin d, if l < k then (ε k - ε l) else 0 else 0) =
    ∑ k : Fin d, if 0 < k.1 then
      (q k / (k.1 + 1 : ℝ)) * ∑ l : Fin d, if l < k then (ε k - ε l) else 0 else 0 := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : 0 < k.1
  · have hk0 : k ≠ 0 := fun h ↦ by simp [h] at hk
    rw [ite_eq_left hk, ite_eq_left hk, hpq k hk0]
  · rw [ite_eq_right hk, ite_eq_right hk]

/-- Changing `p 0` to any value `c` leaves the outflow term of `\label{qabeta}` unchanged
(Theorem 1, Remark (iii)). -/
theorem upperHeatFlow_outflow_update_zero {d : ℕ} [NeZero d] (ε p : Fin d → ℝ) (c : ℝ) :
    (∑ k : Fin d, if 0 < k.1 then
      (Function.update p 0 c k / (k.1 + 1 : ℝ)) *
        ∑ l : Fin d, if l < k then (ε k - ε l) else 0 else 0) =
    ∑ k : Fin d, if 0 < k.1 then
      (p k / (k.1 + 1 : ℝ)) * ∑ l : Fin d, if l < k then (ε k - ε l) else 0 else 0 :=
  upperHeatFlow_outflow_congr_ne_zero ε (fun _ hk ↦ Function.update_of_ne hk c p)

/-- For any probability vector `p` (`p ≥ 0`, `∑ j, p j = 1`) and strictly increasing energies
`ε`, the inflow term in `\label{qabeta}` is strictly positive iff `p (lastIdx d) < 1`
(Theorem 1, Remark (iii)). -/
theorem upperHeatFlow_inflow_pos_iff {d : ℕ} [NeZero d] {ε p : Fin d → ℝ}
    (hε : StrictMono ε) (hp0 : ∀ j : Fin d, 0 ≤ p j) (hpsum : ∑ j : Fin d, p j = 1)
    (β : ℝ) :
    (0 < ∑ k : Fin d, ∑ j : Fin d, if j < k then
      (Real.exp (-β * (ε k - ε j)) * p j / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
        ∑ l : Fin d, if l < k then (ε k - ε l) else 0 else 0) ↔
      p (lastIdx d) < 1 := by
  refine ⟨fun hpos ↦ ?_, fun hlast ↦ ?_⟩
  · by_contra hnot
    have hge : 1 ≤ p (lastIdx d) := not_lt.mp hnot
    have herase : ∑ j ∈ Finset.univ.erase (lastIdx d), p j = 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ p (Finset.mem_univ (lastIdx d))
      have hnn_erase : 0 ≤ ∑ j ∈ Finset.univ.erase (lastIdx d), p j :=
        Finset.sum_nonneg fun j _ ↦ hp0 j
      linarith
    have hzero : ∀ j : Fin d, j ≠ lastIdx d → p j = 0 := fun j hj ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hp0 k).mp herase j
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    have hsum0 : (∑ k : Fin d, ∑ j : Fin d, if j < k then
        (Real.exp (-β * (ε k - ε j)) * p j / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
          ∑ l : Fin d, if l < k then (ε k - ε l) else 0 else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hjk : j < k
      · have hjne : j ≠ lastIdx d := fun h ↦ by
          have hk := k.isLt
          have hjv : j.1 < k.1 := hjk
          rw [h, val_lastIdx] at hjv
          omega
        rw [ite_eq_left hjk, hzero j hjne, mul_zero, zero_div, zero_mul]
      · rw [ite_eq_right hjk]
    linarith
  · have hex : ∃ j₀ : Fin d, j₀ ≠ lastIdx d ∧ 0 < p j₀ := by
      by_contra! hzero
      have h1 : ∑ j ∈ Finset.univ.erase (lastIdx d), p j = 0 :=
        Finset.sum_eq_zero fun j hj ↦
          le_antisymm (hzero j (Finset.mem_erase.mp hj).1) (hp0 j)
      linarith [Finset.add_sum_erase Finset.univ p (Finset.mem_univ (lastIdx d))]
    obtain ⟨j₀, hj₀_ne, hj₀_pos⟩ := hex
    have hj₀_lt : j₀ < lastIdx d := by
      rw [Fin.lt_def, val_lastIdx]
      have hjv := j₀.isLt
      have hjne : j₀.1 ≠ d - 1 := fun h ↦ hj₀_ne (Fin.ext (h.trans (val_lastIdx d).symm))
      omega
    have hlast_pos : (0 : Fin d) < lastIdx d := lt_of_le_of_lt (Fin.zero_le j₀) hj₀_lt
    have hnn : ∀ k j : Fin d, 0 ≤ if j < k then
        (Real.exp (-β * (ε k - ε j)) * p j / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
          ∑ l : Fin d, if l < k then (ε k - ε l) else 0 else 0 := fun k j ↦ by
      by_cases hjk : j < k
      · rw [ite_eq_left hjk]
        exact mul_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le (hp0 j)) (by positivity))
          (Finset.sum_nonneg fun l _ ↦ gap_ite_nonneg' hε l k)
      · rw [ite_eq_right hjk]
    refine Finset.sum_pos' (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ hnn k j)
      ⟨lastIdx d, Finset.mem_univ _,
        Finset.sum_pos' (fun j _ ↦ hnn (lastIdx d) j) ⟨j₀, Finset.mem_univ _, ?_⟩⟩
    rw [ite_eq_left hj₀_lt]
    have hlast_val_pos : (0 : ℝ) < ((lastIdx d).1 : ℝ) :=
      Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) hj₀_lt)
    exact mul_pos (div_pos (mul_pos (Real.exp_pos _) hj₀_pos)
      (mul_pos (by positivity) hlast_val_pos)) (sum_gap_pos' hε hlast_pos)

/-- For any probability vector `p` (`p ≥ 0`, `∑ j, p j = 1`) and strictly increasing energies
`ε`, the inflow term in `\label{qabeta}` vanishes iff `p (lastIdx d) = 1`
(Theorem 1, Remark (iii)). -/
theorem upperHeatFlow_inflow_eq_zero_iff {d : ℕ} [NeZero d] {ε p : Fin d → ℝ}
    (hε : StrictMono ε) (hp0 : ∀ j : Fin d, 0 ≤ p j) (hpsum : ∑ j : Fin d, p j = 1)
    (β : ℝ) :
    (∑ k : Fin d, ∑ j : Fin d, if j < k then
      (Real.exp (-β * (ε k - ε j)) * p j / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
        ∑ l : Fin d, if l < k then (ε k - ε l) else 0 else 0) = 0 ↔
      p (lastIdx d) = 1 := by
  have hnn := upperHeatFlow_inflow_nonneg hε hp0 β
  have hle : p (lastIdx d) ≤ 1 :=
    (Finset.single_le_sum (fun j _ ↦ hp0 j) (Finset.mem_univ (lastIdx d))).trans_eq hpsum
  rw [← not_iff_not]
  exact ⟨fun hne ↦ ne_of_lt ((upperHeatFlow_inflow_pos_iff hε hp0 hpsum β).mp
      (lt_of_le_of_ne hnn (Ne.symm hne))),
    fun hne ↦ ne_of_gt ((upperHeatFlow_inflow_pos_iff hε hp0 hpsum β).mpr
      (lt_of_le_of_ne hle hne))⟩

/-- For any probability vector `p` (`p ≥ 0`, `∑ j, p j = 1`) and strictly increasing energies
`ε`, the outflow term in `\label{qabeta}` is strictly positive iff `p 0 < 1`
(Theorem 1, Remark (iii)). -/
theorem upperHeatFlow_outflow_pos_iff {d : ℕ} [NeZero d] {ε p : Fin d → ℝ}
    (hε : StrictMono ε) (hp0 : ∀ j : Fin d, 0 ≤ p j) (hpsum : ∑ j : Fin d, p j = 1) :
    (0 < ∑ k : Fin d, if 0 < k.1 then
      (p k / (k.1 + 1 : ℝ)) * ∑ l : Fin d, if l < k then (ε k - ε l) else 0 else 0) ↔
      p 0 < 1 := by
  refine ⟨fun hpos ↦ ?_, fun hfirst ↦ ?_⟩
  · by_contra hnot
    have hge : 1 ≤ p 0 := not_lt.mp hnot
    have herase : ∑ k ∈ Finset.univ.erase (0 : Fin d), p k = 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ p (Finset.mem_univ (0 : Fin d))
      have hnn_erase : 0 ≤ ∑ k ∈ Finset.univ.erase (0 : Fin d), p k :=
        Finset.sum_nonneg fun k _ ↦ hp0 k
      linarith
    have hzero : ∀ k : Fin d, k ≠ 0 → p k = 0 := fun k hk ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ hp0 m).mp herase k
        (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
    have hsum0 : (∑ k : Fin d, if 0 < k.1 then
        (p k / (k.1 + 1 : ℝ)) * ∑ l : Fin d, if l < k then (ε k - ε l) else 0 else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : 0 < k.1
      · have hk0 : k ≠ 0 := fun h ↦ by simp [h] at hk
        rw [ite_eq_left hk, hzero k hk0, zero_div, zero_mul]
      · rw [ite_eq_right hk]
    linarith
  · have hex : ∃ k₀ : Fin d, k₀ ≠ 0 ∧ 0 < p k₀ := by
      by_contra! hzero
      have h1 : ∑ k ∈ Finset.univ.erase (0 : Fin d), p k = 0 :=
        Finset.sum_eq_zero fun k hk ↦
          le_antisymm (hzero k (Finset.mem_erase.mp hk).1) (hp0 k)
      linarith [Finset.add_sum_erase Finset.univ p (Finset.mem_univ (0 : Fin d))]
    obtain ⟨k₀, hk₀_ne, hk₀_pos⟩ := hex
    have hk₀_pos_idx : 0 < k₀.1 := Nat.pos_of_ne_zero fun h ↦ hk₀_ne (Fin.ext h)
    have hnn : ∀ k : Fin d, 0 ≤ if 0 < k.1 then
        (p k / (k.1 + 1 : ℝ)) * ∑ l : Fin d, if l < k then (ε k - ε l) else 0 else 0 :=
      fun k ↦ by
        by_cases hk : 0 < k.1
        · rw [ite_eq_left hk]
          exact mul_nonneg (div_nonneg (hp0 k) (by positivity))
            (Finset.sum_nonneg fun l _ ↦ gap_ite_nonneg' hε l k)
        · rw [ite_eq_right hk]
    refine Finset.sum_pos' (fun k _ ↦ hnn k) ⟨k₀, Finset.mem_univ k₀, ?_⟩
    rw [ite_eq_left hk₀_pos_idx]
    exact mul_pos (div_pos hk₀_pos (by positivity))
      (sum_gap_pos' hε (Fin.pos_iff_ne_zero.mpr hk₀_ne))

/-- For any probability vector `p` (`p ≥ 0`, `∑ j, p j = 1`) and strictly increasing energies
`ε`, the outflow term in `\label{qabeta}` vanishes iff `p 0 = 1`
(Theorem 1, Remark (iii)). -/
theorem upperHeatFlow_outflow_eq_zero_iff {d : ℕ} [NeZero d] {ε p : Fin d → ℝ}
    (hε : StrictMono ε) (hp0 : ∀ j : Fin d, 0 ≤ p j) (hpsum : ∑ j : Fin d, p j = 1) :
    (∑ k : Fin d, if 0 < k.1 then
      (p k / (k.1 + 1 : ℝ)) * ∑ l : Fin d, if l < k then (ε k - ε l) else 0 else 0) = 0 ↔
      p 0 = 1 := by
  have hnn := upperHeatFlow_outflow_nonneg hε hp0
  have hle : p 0 ≤ 1 :=
    (Finset.single_le_sum (fun j _ ↦ hp0 j) (Finset.mem_univ (0 : Fin d))).trans_eq hpsum
  rw [← not_iff_not]
  exact ⟨fun hne ↦ ne_of_lt ((upperHeatFlow_outflow_pos_iff hε hp0 hpsum).mp
      (lt_of_le_of_ne hnn (Ne.symm hne))),
    fun hne ↦ ne_of_gt ((upperHeatFlow_outflow_pos_iff hε hp0 hpsum).mpr
      (lt_of_le_of_ne hle hne))⟩

/-- Density-matrix form of Remark (iii): for any `ρ.IsDensityMatrix` and strictly increasing `ε`,
the inflow term of `\label{qabeta}` is strictly positive iff `ρ ≠ eigenstateDensity (lastIdx d)`.
-/
theorem upperHeatFlow_inflow_population_pos_iff {d : ℕ} [NeZero d] {ε : Fin d → ℝ}
    (hε : StrictMono ε) {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix) (β : ℝ) :
    (0 < ∑ k : Fin d, ∑ j : Fin d, if j < k then
      (Real.exp (-β * (ε k - ε j)) * population ρ j / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
        ∑ l : Fin d, if l < k then (ε k - ε l) else 0 else 0) ↔
      ρ ≠ eigenstateDensity (lastIdx d) := by
  have hpos := upperHeatFlow_inflow_pos_iff hε (population_nonneg hρ.posSemidef)
    (sum_population_eq_one hρ) β
  have hle : population ρ (lastIdx d) ≤ 1 :=
    (Finset.single_le_sum (fun j _ ↦ population_nonneg hρ.posSemidef j)
      (Finset.mem_univ (lastIdx d))).trans_eq (sum_population_eq_one hρ)
  rw [hpos, ne_eq, eq_eigenstateDensity_iff_population_eq_one hρ (lastIdx d)]
  exact hle.lt_iff_ne

/-- Density-matrix form of Remark (iii): for any `ρ.IsDensityMatrix` and strictly increasing `ε`,
the inflow term of `\label{qabeta}` vanishes iff `ρ = eigenstateDensity (lastIdx d)`. -/
theorem upperHeatFlow_inflow_population_eq_zero_iff {d : ℕ} [NeZero d] {ε : Fin d → ℝ}
    (hε : StrictMono ε) {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix) (β : ℝ) :
    (∑ k : Fin d, ∑ j : Fin d, if j < k then
      (Real.exp (-β * (ε k - ε j)) * population ρ j / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
        ∑ l : Fin d, if l < k then (ε k - ε l) else 0 else 0) = 0 ↔
      ρ = eigenstateDensity (lastIdx d) := by
  rw [upperHeatFlow_inflow_eq_zero_iff hε (population_nonneg hρ.posSemidef)
    (sum_population_eq_one hρ) β, eq_eigenstateDensity_iff_population_eq_one hρ (lastIdx d)]

/-- Density-matrix form of Remark (iii): for any `ρ.IsDensityMatrix` and strictly increasing `ε`,
the outflow term of `\label{qabeta}` is strictly positive iff `ρ ≠ eigenstateDensity 0`. -/
theorem upperHeatFlow_outflow_population_pos_iff {d : ℕ} [NeZero d] {ε : Fin d → ℝ}
    (hε : StrictMono ε) {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix) :
    (0 < ∑ k : Fin d, if 0 < k.1 then
      (population ρ k / (k.1 + 1 : ℝ)) * ∑ l : Fin d, if l < k then (ε k - ε l) else 0 else 0) ↔
      ρ ≠ eigenstateDensity 0 := by
  have hpos := upperHeatFlow_outflow_pos_iff hε (population_nonneg hρ.posSemidef)
    (sum_population_eq_one hρ)
  have hle : population ρ 0 ≤ 1 :=
    (Finset.single_le_sum (fun j _ ↦ population_nonneg hρ.posSemidef j)
      (Finset.mem_univ (0 : Fin d))).trans_eq (sum_population_eq_one hρ)
  rw [hpos, ne_eq, eq_eigenstateDensity_iff_population_eq_one hρ 0]
  exact hle.lt_iff_ne

/-- Density-matrix form of Remark (iii): for any `ρ.IsDensityMatrix` and strictly increasing `ε`,
the outflow term of `\label{qabeta}` vanishes iff `ρ = eigenstateDensity 0`. -/
theorem upperHeatFlow_outflow_population_eq_zero_iff {d : ℕ} [NeZero d] {ε : Fin d → ℝ}
    (hε : StrictMono ε) {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix) :
    (∑ k : Fin d, if 0 < k.1 then
      (population ρ k / (k.1 + 1 : ℝ)) * ∑ l : Fin d, if l < k then (ε k - ε l) else 0 else 0) = 0 ↔
      ρ = eigenstateDensity 0 := by
  rw [upperHeatFlow_outflow_eq_zero_iff hε (population_nonneg hρ.posSemidef)
    (sum_population_eq_one hρ), eq_eigenstateDensity_iff_population_eq_one hρ 0]

/-- For the ground state `eigenstateDensity 0` (`d ≥ 2`), the inflow term of `\label{qabeta}` is
strictly positive (Theorem 1, Remark (iii)). -/
theorem upperHeatFlow_inflow_eigenstateDensity_zero_pos {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {ε : Fin d → ℝ} (hε : StrictMono ε) (β : ℝ) :
    0 < ∑ k : Fin d, ∑ j : Fin d, if j < k then
      (Real.exp (-β * (ε k - ε j)) * population (eigenstateDensity 0) j /
        ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
        ∑ l : Fin d, if l < k then (ε k - ε l) else 0 else 0 := by
  let k₁ : Fin d := ⟨1, by omega⟩
  have hzk : (0 : Fin d) < k₁ := Fin.lt_def.mpr Nat.zero_lt_one
  have hnn : ∀ k j : Fin d, 0 ≤ if j < k then
      (Real.exp (-β * (ε k - ε j)) * population (eigenstateDensity 0) j /
        ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
        ∑ l : Fin d, if l < k then (ε k - ε l) else 0 else 0 := fun k j ↦ by
    by_cases hjk : j < k
    · rw [ite_eq_left hjk]
      refine mul_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le ?_) (by positivity))
        (Finset.sum_nonneg fun l _ ↦ gap_ite_nonneg' hε l k)
      rw [population_eigenstateDensity]; split_ifs <;> norm_num
    · rw [ite_eq_right hjk]
  refine Finset.sum_pos' (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ hnn k j)
    ⟨k₁, Finset.mem_univ k₁, Finset.sum_pos' (fun j _ ↦ hnn k₁ j) ⟨0, Finset.mem_univ 0, ?_⟩⟩
  rw [ite_eq_left hzk, population_eigenstateDensity, ite_eq_left rfl, mul_one]
  exact mul_pos (div_pos (Real.exp_pos _) (by simp [k₁])) (sum_gap_pos' hε hzk)

/-- For the ground state `eigenstateDensity 0`, the outflow term of `\label{qabeta}` vanishes
identically (Theorem 1, Remark (iii)). -/
theorem upperHeatFlow_outflow_eigenstateDensity_zero_eq_zero {d : ℕ} [NeZero d] (ε : Fin d → ℝ) :
    (∑ k : Fin d, if 0 < k.1 then
      (population (eigenstateDensity 0) k / (k.1 + 1 : ℝ)) *
        ∑ l : Fin d, if l < k then (ε k - ε l) else 0 else 0) = 0 :=
  Finset.sum_eq_zero fun k _ ↦ by
    by_cases hk : 0 < k.1
    · rw [ite_eq_left hk, population_eigenstateDensity,
        ite_eq_right (fun h : k = 0 ↦ by simp [h] at hk), zero_div, zero_mul]
    · rw [ite_eq_right hk]

/-- For the highest energy eigenstate `eigenstateDensity (lastIdx d)`, the inflow term of
`\label{qabeta}` vanishes identically (Theorem 1, Remark (iii)). -/
theorem upperHeatFlow_inflow_eigenstateDensity_lastIdx_eq_zero {d : ℕ} [NeZero d]
    (ε : Fin d → ℝ) (β : ℝ) :
    (∑ k : Fin d, ∑ j : Fin d, if j < k then
      (Real.exp (-β * (ε k - ε j)) * population (eigenstateDensity (lastIdx d)) j /
        ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
        ∑ l : Fin d, if l < k then (ε k - ε l) else 0 else 0) = 0 :=
  Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ by
    by_cases hjk : j < k
    · have hjne : j ≠ lastIdx d := fun h ↦ by
        have := k.isLt; have hjv : j.1 < k.1 := hjk; rw [h, val_lastIdx] at hjv; omega
      rw [ite_eq_left hjk, population_eigenstateDensity, ite_eq_right hjne, mul_zero, zero_div,
        zero_mul]
    · rw [ite_eq_right hjk]

/-- For the highest energy eigenstate `eigenstateDensity (lastIdx d)` (`d ≥ 2`), the outflow term
of `\label{qabeta}` is strictly positive (Theorem 1, Remark (iii)). -/
theorem upperHeatFlow_outflow_eigenstateDensity_lastIdx_pos {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {ε : Fin d → ℝ} (hε : StrictMono ε) :
    0 < ∑ k : Fin d, if 0 < k.1 then
      (population (eigenstateDensity (lastIdx d)) k / (k.1 + 1 : ℝ)) *
        ∑ l : Fin d, if l < k then (ε k - ε l) else 0 else 0 := by
  have hlast_pos : 0 < (lastIdx d).1 := by rw [val_lastIdx]; omega
  refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨lastIdx d, Finset.mem_univ _, ?_⟩
  · by_cases hk : 0 < k.1
    · rw [ite_eq_left hk]
      refine mul_nonneg (div_nonneg ?_ (by positivity))
        (Finset.sum_nonneg fun l _ ↦ gap_ite_nonneg' hε l k)
      rw [population_eigenstateDensity]; split_ifs <;> norm_num
    · rw [ite_eq_right hk]
  · rw [ite_eq_left hlast_pos, population_eigenstateDensity, ite_eq_left rfl]
    exact mul_pos (div_pos zero_lt_one (by positivity)) (sum_gap_pos' hε (Fin.lt_def.mpr hlast_pos))

private lemma upperHeatFlow_eq_exp_weighted_diff {d : ℕ} (ε p : Fin d → ℝ) (β : ℝ) :
    upperHeatFlow ε p β =
      ∑ k : Fin d, ∑ j : Fin d, if j < k then
        ((Real.exp (-β * ε k) * (Real.exp (β * ε j) * p j - Real.exp (β * ε k) * p k)) /
          ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
          ∑ l : Fin d, if l < k then (ε k - ε l) else 0 else 0 := by
  rw [upperHeatFlow_apply]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjk : j < k
  · rw [ite_eq_left hjk, ite_eq_left hjk]
    have hnum : Real.exp (-β * (ε k - ε j)) * p j - p k =
        Real.exp (-β * ε k) * (Real.exp (β * ε j) * p j - Real.exp (β * ε k) * p k) := by
      have hexp : Real.exp (-β * (ε k - ε j)) = Real.exp (-β * ε k) * Real.exp (β * ε j) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-β * ε k) * Real.exp (β * ε k) = 1 := by
        rw [← Real.exp_add, show -β * ε k + β * ε k = 0 by ring, Real.exp_zero]
      calc Real.exp (-β * (ε k - ε j)) * p j - p k
        _ = Real.exp (-β * ε k) * Real.exp (β * ε j) * p j -
            (Real.exp (-β * ε k) * Real.exp (β * ε k)) * p k := by rw [hexp, h2, one_mul]
        _ = Real.exp (-β * ε k) * (Real.exp (β * ε j) * p j - Real.exp (β * ε k) * p k) := by ring
    rw [hnum]
  · rw [ite_eq_right hjk, ite_eq_right hjk]

/-- Sign criterion (Theorem 1, Remark (iv)): if `k ↦ exp(β ε_k) p_k` is strictly decreasing, then
`upperHeatFlow ε p β > 0` for `d ≥ 2`. -/
theorem upperHeatFlow_pos_of_strictAnti_exp_mul {d : ℕ} (hd : 2 ≤ d)
    {ε p : Fin d → ℝ} (hε : StrictMono ε) {β : ℝ}
    (hp : StrictAnti (fun k ↦ Real.exp (β * ε k) * p k)) :
    0 < upperHeatFlow ε p β := by
  have : NeZero d := ⟨by omega⟩
  rw [upperHeatFlow_eq_exp_weighted_diff]
  let k₁ : Fin d := ⟨1, by omega⟩
  have hzk : (0 : Fin d) < k₁ := Fin.lt_def.mpr Nat.zero_lt_one
  have hnn : ∀ k j : Fin d, 0 ≤ if j < k then
      ((Real.exp (-β * ε k) * (Real.exp (β * ε j) * p j - Real.exp (β * ε k) * p k)) /
        ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
        ∑ l : Fin d, if l < k then (ε k - ε l) else 0 else 0 := fun k j ↦ by
    by_cases hjk : j < k
    · rw [ite_eq_left hjk]
      exact mul_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hp hjk).le))
        (by positivity)) (Finset.sum_nonneg fun l _ ↦ gap_ite_nonneg' hε l k)
    · rw [ite_eq_right hjk]
  refine Finset.sum_pos' (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ hnn k j)
    ⟨k₁, Finset.mem_univ k₁, Finset.sum_pos' (fun j _ ↦ hnn k₁ j) ⟨0, Finset.mem_univ 0, ?_⟩⟩
  rw [ite_eq_left hzk]
  exact mul_pos (div_pos (mul_pos (Real.exp_pos _) (sub_pos.mpr (hp hzk))) (by simp [k₁]))
    (sum_gap_pos' hε hzk)

/-- Sign criterion (Theorem 1, Remark (iv)): if `k ↦ exp(β ε_k) p_k` is strictly increasing, then
`upperHeatFlow ε p β < 0` for `d ≥ 2`. -/
theorem upperHeatFlow_neg_of_strictMono_exp_mul {d : ℕ} (hd : 2 ≤ d)
    {ε p : Fin d → ℝ} (hε : StrictMono ε) {β : ℝ}
    (hp : StrictMono (fun k ↦ Real.exp (β * ε k) * p k)) :
    upperHeatFlow ε p β < 0 := by
  have hpos := upperHeatFlow_pos_of_strictAnti_exp_mul hd hε
    (show StrictAnti (fun k ↦ Real.exp (β * ε k) * (-p k)) from fun a b hab ↦ by
      have hlt := hp hab; dsimp only at hlt ⊢; linarith)
  have hneg : upperHeatFlow ε (fun k ↦ -p k) β = -upperHeatFlow ε p β := by
    rw [upperHeatFlow_apply, upperHeatFlow_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : j < k
    · rw [ite_eq_left hjk, ite_eq_left hjk]; ring
    · rw [ite_eq_right hjk, ite_eq_right hjk, neg_zero]
  linarith

/-- Sign criterion (Theorem 1, Remark (iv)): if `k ↦ exp(β ε_k) p_k` is constant, then
`upperHeatFlow ε p β = 0`. -/
theorem upperHeatFlow_eq_zero_of_const_exp_mul {d : ℕ} (ε p : Fin d → ℝ) {β : ℝ}
    (hp : ∀ j k : Fin d, Real.exp (β * ε j) * p j = Real.exp (β * ε k) * p k) :
    upperHeatFlow ε p β = 0 := by
  rw [upperHeatFlow_eq_exp_weighted_diff]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hjk : j < k
  · rw [ite_eq_left hjk, hp j k, sub_self, mul_zero, zero_div, zero_mul]
  · rw [ite_eq_right hjk]

/-- Equilibrium vanishing `upperHeatFlow ε (population (systemGibbs ε β)) β = 0` (Theorem 1,
Remark (iv)). -/
theorem upperHeatFlow_systemGibbs {d : ℕ} (ε : Fin d → ℝ) (β : ℝ) :
    upperHeatFlow ε (population (systemGibbs ε β)) β = 0 := by
  refine upperHeatFlow_eq_zero_of_const_exp_mul ε (population (systemGibbs ε β)) fun j k ↦ ?_
  have hprod : ∀ i : Fin d,
      Real.exp (β * ε i) * (Real.exp (-β * ε i) / ∑ r : Fin d, Real.exp (-β * ε r)) =
        (∑ r : Fin d, Real.exp (-β * ε r))⁻¹ := fun i ↦ by
    have h1 : Real.exp (β * ε i) * Real.exp (-β * ε i) = 1 := by
      rw [← Real.exp_add, show β * ε i + -β * ε i = 0 by ring, Real.exp_zero]
    rw [mul_div_assoc', h1, one_div]
  simp only [population_systemGibbs, hprod j, hprod k]

end HeatFlowRemarks

/-! ### 2. Appendix A.1: Telescoping Higher-Derivative Identity at `β = 0` -/

section AppendixA1

private lemma sum_Ico_telescoping_deriv (A B : ℕ → ℝ) (a : ℕ) :
    ∀ b : ℕ, a ≤ b →
      (∑ s ∈ Finset.Ico a b, A s * (B s - B (s + 1))) + A b * B b =
        A a * B a + ∑ k ∈ Finset.Ioc a b, (A k - A (k - 1)) * B k := by
  intro b hab; induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab' ih =>
    have hIoc : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [Finset.sum_Ico_succ_top hab', hIoc, Finset.sum_insert (by simp), Nat.add_sub_cancel]
    linarith

private lemma prefix_avg_diff {d : ℕ} (ε : Fin d → ℝ) {k : ℕ} (hk0 : 0 < k) (hk : k < d) :
    (k + 1 : ℝ)⁻¹ * (∑ j : Fin d, if j.1 ≤ k then ε j else 0) -
      ((k - 1 : ℕ) + 1 : ℝ)⁻¹ * (∑ j : Fin d, if j.1 ≤ k - 1 then ε j else 0) =
      ((k + 1 : ℝ) * (k : ℝ))⁻¹ *
        ∑ m : Fin d, if m < ⟨k, hk⟩ then (ε ⟨k, hk⟩ - ε m) else 0 := by
  have hk_cast : ((k - 1 : ℕ) + 1 : ℝ) = (k : ℝ) := by rw [Nat.cast_sub hk0, Nat.cast_one]; ring
  have hsplit : (∑ j : Fin d, if j.1 ≤ k then ε j else 0) =
      ε ⟨k, hk⟩ + ∑ j : Fin d, if j.1 ≤ k - 1 then ε j else 0 := by
    have h1 : ∀ j : Fin d, (if j.1 ≤ k then ε j else 0) =
        (if j = ⟨k, hk⟩ then ε ⟨k, hk⟩ else 0) + (if j.1 ≤ k - 1 then ε j else 0) := fun j ↦ by
      by_cases hjk : j.1 ≤ k
      · by_cases heq : j = ⟨k, hk⟩
        · subst heq; rw [ite_eq_left hjk, ite_eq_left rfl, ite_eq_right (by dsimp; omega), add_zero]
        · have hjv : j.1 ≠ k := fun h ↦ heq (Fin.ext h)
          rw [ite_eq_left hjk, ite_eq_right heq, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right hjk, ite_eq_right (fun h ↦ hjk (by simp [h])), ite_eq_right (by omega),
          add_zero]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left trivial]
  have hlt : (∑ j : Fin d, if j.1 ≤ k - 1 then ε j else 0) =
      ∑ m : Fin d, if m < ⟨k, hk⟩ then ε m else 0 := Finset.sum_congr rfl fun m _ ↦ by
    have heqv : m.1 ≤ k - 1 ↔ m < ⟨k, hk⟩ := by rw [Fin.lt_def]; dsimp; omega
    by_cases hm : m.1 ≤ k - 1 <;> [rw [ite_eq_left hm, ite_eq_left (heqv.mp hm)];
      rw [ite_eq_right hm, ite_eq_right (mt heqv.mpr hm)]]
  have hsub : (∑ m : Fin d, if m < ⟨k, hk⟩ then (ε ⟨k, hk⟩ - ε m) else 0) =
      (k : ℝ) * ε ⟨k, hk⟩ - ∑ m : Fin d, if m < ⟨k, hk⟩ then ε m else 0 := by
    have h1 : ∀ m : Fin d, (if m < ⟨k, hk⟩ then (ε ⟨k, hk⟩ - ε m) else 0) =
        (if m < ⟨k, hk⟩ then (1 : ℝ) else 0) * ε ⟨k, hk⟩ -
          (if m < ⟨k, hk⟩ then ε m else 0) := fun m ↦ by split_ifs <;> ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_ite_lt_one']
  rw [hk_cast, hsplit, hlt, hsub]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk_ne, hk1_ne]; ring

private lemma hasDerivAt_shifted_exp_sum {d : ℕ} [NeZero d] (ε : Fin d → ℝ)
    (ν : ℕ) (j j' : Fin d) (β : ℝ) :
    HasDerivAt (fun y ↦
      (∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then (s.1 + 1 : ℝ)⁻¹ *
        ((-(ε s - ε j')) ^ ν * Real.exp (-y * (ε s - ε j')) -
          (-(ε ⟨s.1 + 1, h.2⟩ - ε j')) ^ ν * Real.exp (-y * (ε ⟨s.1 + 1, h.2⟩ - ε j')))
        else 0) +
      (d : ℝ)⁻¹ * (-(ε (lastIdx d) - ε j')) ^ ν * Real.exp (-y * (ε (lastIdx d) - ε j')))
      ((∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then (s.1 + 1 : ℝ)⁻¹ *
        ((-(ε s - ε j')) ^ (ν + 1) * Real.exp (-β * (ε s - ε j')) -
          (-(ε ⟨s.1 + 1, h.2⟩ - ε j')) ^ (ν + 1) * Real.exp (-β * (ε ⟨s.1 + 1, h.2⟩ - ε j')))
        else 0) +
      (d : ℝ)⁻¹ * (-(ε (lastIdx d) - ε j')) ^ (ν + 1) *
        Real.exp (-β * (ε (lastIdx d) - ε j'))) β := by
  refine (HasDerivAt.fun_sum fun s _ ↦ ?_).add ?_
  · by_cases h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d
    · simp_rw [dite_eq_left h]
      convert (((hasDerivAt_exp_neg_mul' (ε s - ε j') β).const_mul ((-(ε s - ε j')) ^ ν)).sub
        ((hasDerivAt_exp_neg_mul' (ε ⟨s.1 + 1, h.2⟩ - ε j') β).const_mul
          ((-(ε ⟨s.1 + 1, h.2⟩ - ε j')) ^ ν))).const_mul (s.1 + 1 : ℝ)⁻¹ using 1
      rw [pow_succ, pow_succ]; ring
    · simp_rw [dite_eq_right h]; exact hasDerivAt_const β 0
  · convert (hasDerivAt_exp_neg_mul' (ε (lastIdx d) - ε j') β).const_mul
      ((d : ℝ)⁻¹ * (-(ε (lastIdx d) - ε j')) ^ ν) using 1
    rw [pow_succ]; ring

private lemma iteratedDeriv_F1_beta {d : ℕ} [NeZero d] (ε p : Fin d → ℝ)
    {ν : ℕ} (hν : 1 ≤ ν) (β : ℝ) :
    iteratedDeriv ν
        (fun x ↦ (∑ j : Fin d, ∑ j' : Fin d, ε j * upperTransitionMatrix ε x j j' * p j') -
          ∑ j : Fin d, ε j * p j) β =
      ∑ j : Fin d, ∑ j' : Fin d, ε j * p j' *
        ((∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then (s.1 + 1 : ℝ)⁻¹ *
          ((-(ε s - ε j')) ^ ν * Real.exp (-β * (ε s - ε j')) -
            (-(ε ⟨s.1 + 1, h.2⟩ - ε j')) ^ ν * Real.exp (-β * (ε ⟨s.1 + 1, h.2⟩ - ε j')))
        else 0) +
        (d : ℝ)⁻¹ * (-(ε (lastIdx d) - ε j')) ^ ν * Real.exp (-β * (ε (lastIdx d) - ε j'))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hν; clear hν
  induction m generalizing β with
  | zero =>
    rw [zero_add, iteratedDeriv_one]
    exact ((HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun j' _ ↦
      ((hasDerivAt_shifted_exp_sum ε 0 j j' β).const_mul (ε j * p j')).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by
          dsimp
          rw [upperTransitionMatrix_entry_eq_shift]
          simp only [pow_zero, one_mul, Fin.val_max]
          ring)).sub_const _).deriv
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, iteratedDeriv_succ, funext ih]
    exact (HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun j' _ ↦
      (hasDerivAt_shifted_exp_sum ε (m + 1) j j' β).const_mul (ε j * p j')).deriv

/-- Appendix A.1 (`\label{013}`–`\label{015}`): `ν`-th derivative (`ν ≥ 1`) of the transition
matrix heat flow `F₁(β) = ε ⬝ G⁺(β) p - ε ⬝ p` at `β = 0`, proved directly via the telescoping
`sum_k` derivation. -/
theorem iteratedDeriv_F1_zero_eq {d : ℕ} [NeZero d] (ε p : Fin d → ℝ)
    {ν : ℕ} (hν : 1 ≤ ν) :
    iteratedDeriv ν
        (fun β ↦ (∑ j : Fin d, ∑ j' : Fin d, ε j * upperTransitionMatrix ε β j j' * p j') -
          ∑ j : Fin d, ε j * p j) 0 =
      ∑ k : Fin d, ∑ j : Fin d, if j < k then
        (((-(ε k - ε j)) ^ ν * p j) / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
          ∑ m : Fin d, if m < k then (ε k - ε m) else 0 else 0 := by
  rw [iteratedDeriv_F1_beta ε p hν 0]; simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun j' _ ↦ ?_).trans Finset.sum_comm
  let A : ℕ → ℝ := fun k ↦ (k + 1 : ℝ)⁻¹ * ∑ j : Fin d, if j.1 ≤ k then ε j else 0
  let B : ℕ → ℝ := fun k ↦ if h : k < d then (-(ε ⟨k, h⟩ - ε j')) ^ ν else 0
  have hd_pos : 0 < d := NeZero.pos d
  have hm : ∀ j : Fin d, ε j * p j' *
      ((∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
        (s.1 + 1 : ℝ)⁻¹ * ((-(ε s - ε j')) ^ ν - (-(ε ⟨s.1 + 1, h.2⟩ - ε j')) ^ ν) else 0) +
      (d : ℝ)⁻¹ * (-(ε (lastIdx d) - ε j')) ^ ν) =
      p j' * ((∑ s : Fin d, if j'.1 ≤ s.1 ∧ s.1 < d - 1 then
        (s.1 + 1 : ℝ)⁻¹ * (if j.1 ≤ s.1 then ε j else 0) * (B s.1 - B (s.1 + 1)) else 0) +
      ((d : ℝ)⁻¹ * ε j) * B (d - 1)) := fun j ↦ by
    rw [mul_add, Finset.mul_sum]
    conv_rhs => rw [mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d
      · have h1 : j'.1 ≤ s.1 ∧ s.1 < d - 1 := by simp only [Fin.val_max] at h; omega
        have hjs : j.1 ≤ s.1 := by simp only [Fin.val_max] at h; omega
        rw [dite_eq_left h, ite_eq_left h1, ite_eq_left hjs]
        simp only [B, dite_eq_left s.isLt, dite_eq_left h.2]; ring
      · by_cases h1 : j'.1 ≤ s.1 ∧ s.1 < d - 1
        · have hnot : ¬(j.1 ≤ s.1) := fun hjs ↦ h ⟨by simp only [Fin.val_max]; omega, by omega⟩
          rw [dite_eq_right h, ite_eq_left h1, ite_eq_right hnot]; ring
        · rw [dite_eq_right h, ite_eq_right h1, mul_zero, mul_zero]
    · simp only [B, dite_eq_left (Nat.sub_lt hd_pos Nat.one_pos), lastIdx_def]; ring
  have hsum_j : (∑ j : Fin d, p j' *
      ((∑ s : Fin d, if j'.1 ≤ s.1 ∧ s.1 < d - 1 then
        (s.1 + 1 : ℝ)⁻¹ * (if j.1 ≤ s.1 then ε j else 0) * (B s.1 - B (s.1 + 1)) else 0) +
      ((d : ℝ)⁻¹ * ε j) * B (d - 1))) =
      p j' * ((∑ s ∈ Finset.Ico j'.1 (d - 1), A s * (B s - B (s + 1))) +
        A (d - 1) * B (d - 1)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]; congr 1; congr 1
    · rw [Finset.sum_comm]
      have hs_eq : ∀ s : Fin d, (∑ j : Fin d, if j'.1 ≤ s.1 ∧ s.1 < d - 1 then
          (s.1 + 1 : ℝ)⁻¹ * (if j.1 ≤ s.1 then ε j else 0) * (B s.1 - B (s.1 + 1)) else 0) =
          if j'.1 ≤ s.1 ∧ s.1 < d - 1 then A s.1 * (B s.1 - B (s.1 + 1)) else 0 := fun s ↦ by
        by_cases hs : j'.1 ≤ s.1 ∧ s.1 < d - 1
        · simp_rw [ite_eq_left hs, ← Finset.sum_mul, ← Finset.mul_sum, A]
        · simp_rw [ite_eq_right hs, Finset.sum_const_zero]
      simp_rw [hs_eq, ← Finset.sum_filter]
      exact Finset.sum_bij' (fun s _ ↦ s.1)
        (fun s hs ↦ ⟨s, by have := (Finset.mem_Ico.mp hs).2; omega⟩)
        (fun s hs ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hs).2)
        (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hs⟩)
        (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · simp_rw [← Finset.sum_mul, ← Finset.mul_sum, A]
      have hsum_all : (∑ j : Fin d, if j.1 ≤ d - 1 then ε j else 0) = ∑ j : Fin d, ε j :=
        Finset.sum_congr rfl fun j _ ↦ ite_eq_left (Nat.le_sub_one_of_lt j.isLt)
      have hcast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
        rw [Nat.cast_sub hd_pos, Nat.cast_one]; ring
      rw [hsum_all, hcast]
  have hBa : B j'.1 = 0 := by
    simp only [B, dite_eq_left j'.isLt, sub_self, neg_zero, zero_pow (by omega : ν ≠ 0)]
  simp_rw [hm]
  rw [hsum_j, sum_Ico_telescoping_deriv A B j'.1 (d - 1) (Nat.le_sub_one_of_lt j'.isLt),
    hBa, mul_zero, zero_add]
  have hIoc_fin : (∑ k ∈ Finset.Ioc j'.1 (d - 1), (A k - A (k - 1)) * B k) =
      ∑ k : Fin d, if j' < k then (((-(ε k - ε j')) ^ ν) / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
        ∑ m : Fin d, if m < k then (ε k - ε m) else 0 else 0 := by
    have hdite_k : ∀ k : Fin d, (if j' < k then
        (((-(ε k - ε j')) ^ ν) / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
          ∑ m : Fin d, if m < k then (ε k - ε m) else 0 else 0) =
        if j'.1 < k.1 ∧ k.1 ≤ d - 1 then (A k.1 - A (k.1 - 1)) * B k.1 else 0 := fun k ↦ by
      by_cases hjk : j' < k
      · rw [ite_eq_left hjk, ite_eq_left ⟨hjk, Nat.le_sub_one_of_lt k.isLt⟩]
        have hdiff := prefix_avg_diff ε (lt_of_le_of_lt (Nat.zero_le _) hjk) k.isLt
        simp only [A, B, dite_eq_left k.isLt]
        rw [hdiff, show (⟨k.1, k.isLt⟩ : Fin d) = k from rfl, div_eq_mul_inv]; ring
      · rw [ite_eq_right hjk, ite_eq_right fun h : j'.1 < k.1 ∧ k.1 ≤ d - 1 ↦ hjk h.1]
    simp_rw [hdite_k, ← Finset.sum_filter]; symm
    exact Finset.sum_bij' (fun k _ ↦ k.1)
      (fun k hk ↦ ⟨k, by have := (Finset.mem_Ioc.mp hk).2; omega⟩)
      (fun k hk ↦ Finset.mem_Ioc.mpr (Finset.mem_filter.mp hk).2)
      (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ioc.mp hk⟩)
      (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  rw [hIoc_fin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    by_cases hjk : j' < k
    · rw [ite_eq_left hjk, ite_eq_left hjk]; ring
    · rw [ite_eq_right hjk, ite_eq_right hjk, mul_zero]

/-- Appendix A.1: `ν`-th derivative (`ν ≥ 1`) of `upperHeatFlow ε p` at `β = 0`.
-/
theorem iteratedDeriv_F2_zero_eq {d : ℕ} (ε p : Fin d → ℝ) {ν : ℕ} (hν : 1 ≤ ν) :
    iteratedDeriv ν (upperHeatFlow ε p) 0 =
      ∑ k : Fin d, ∑ j : Fin d, if j < k then
        (((-(ε k - ε j)) ^ ν * p j) / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) *
          ∑ m : Fin d, if m < k then (ε k - ε m) else 0 else 0 := by
  simpa using iteratedDeriv_upperHeatFlow ε p hν 0

/-- Appendix A.1 coincidence: for every `ν ≥ 1`, the `ν`-th derivatives at `β = 0` of
`F₁(β) = ε ⬝ G⁺(β) p - ε ⬝ p` and `F₂(β) = upperHeatFlow ε p β` agree term-by-term. -/
theorem iteratedDeriv_F1_zero_eq_F2 {d : ℕ} [NeZero d] (ε p : Fin d → ℝ)
    {ν : ℕ} (hν : 1 ≤ ν) :
    iteratedDeriv ν
        (fun β ↦ (∑ j : Fin d, ∑ j' : Fin d, ε j * upperTransitionMatrix ε β j j' * p j') -
          ∑ j : Fin d, ε j * p j) 0 =
      iteratedDeriv ν (upperHeatFlow ε p) 0 := by
  rw [iteratedDeriv_F1_zero_eq ε p hν, iteratedDeriv_F2_zero_eq ε p hν]

/-- Appendix A.1 `β → +∞` asymptotic coincidence: both `F₁(β)` and `F₂(β) = upperHeatFlow ε p β`
converge as `β → +∞` to the same asymptotic limit. -/
theorem tendsto_F1_atTop_eq_tendsto_F2_atTop {d : ℕ} [NeZero d]
    {ε : Fin d → ℝ} (hε : StrictMono ε) (p : Fin d → ℝ) :
    Tendsto
        (fun β ↦ (∑ j : Fin d, ∑ j' : Fin d, ε j * upperTransitionMatrix ε β j j' * p j') -
          ∑ j : Fin d, ε j * p j)
        atTop
        (𝓝 (-(∑ k : Fin d, ∑ j : Fin d, if j < k then
          (p k / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) * ∑ l : Fin d, if l < k then (ε k - ε l) else 0
        else 0))) ∧
      Tendsto (upperHeatFlow ε p) atTop
        (𝓝 (-(∑ k : Fin d, ∑ j : Fin d, if j < k then
          (p k / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) * ∑ l : Fin d, if l < k then (ε k - ε l) else 0
        else 0))) := by
  have hF2 : Tendsto (upperHeatFlow ε p) atTop
      (𝓝 (-(∑ k : Fin d, ∑ j : Fin d, if j < k then
        (p k / ((k.1 + 1 : ℝ) * (k.1 : ℝ))) * ∑ l : Fin d, if l < k then (ε k - ε l) else 0
      else 0))) :=
    (tendsto_extendedHeatFlow_atTop hε p).congr'
      ((eventually_gt_atTop 0).mono fun β hβ ↦ extendedHeatFlow_of_pos ε p hβ)
  exact ⟨hF2.congr fun β ↦ (sum_upperTransitionMatrix_eq_upperHeatFlow ε p β).symm, hF2⟩

end AppendixA1

/-! ### 3. Unconditional Non-Degenerate Joint-Hypothesis Witness for Theorem 1 -/

section JointWitness

/-- Unconditional concrete non-degenerate joint-hypothesis witness (`d = 3`, `m_B = 2`, `N = 2`,
`ε = ![0, 1/2, 2]`, `ρ = diag(1/2, 1/3, 1/6)`, `β = 1`, `JointSpace 3 2`) jointly inhabiting
`(S)`, `(ND)`, `ρ.IsDensityMatrix`, non-extremality, `(G)`, `(R)`, Theorem 1 under both `(G)` and
`(R)` (for `β = 1` and the `β → 0⁺` limit `1 / 3`), and energy conservation `Q_A + Q_B = 0`. -/
theorem theoremOne_concrete_joint_witness :
    let ε : Fin 3 → ℝ := ![0, 1 / 2, 2]
    let η : ℕ → ℝ := fun k ↦ (k : ℝ) / 2
    let l : Fin 3 → ℕ := ![0, 1, 4]
    let ρ : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.diagonal fun j ↦ ((![(1 / 2 : ℝ), 1 / 3, 1 / 6] j) : ℂ)
    let β : ℝ := 1
    IsCommensurateSpectrum ε η 2 ∧
      StrictMono ε ∧
      (∀ s : Fin 3, ε s = ε 0 + (l s : ℝ) / (2 : ℕ)) ∧
      ρ.IsDensityMatrix ∧
      IsNonExtremalPopulations (population ρ) ∧
      ρ ≠ eigenstateDensity 0 ∧
      ρ ≠ eigenstateDensity (lastIdx 3) ∧
      ρ ≠ (3⁻¹ : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
      (0 : ℝ) < β ∧
      IsProbabilityMeasure (infiniteHaarShellMeasure l 2) ∧
      (∃ U : JointSpace 3 2 ≃ₗᵢ[ℂ] JointSpace 3 2,
        IsUniformThermalProcess ε η l (jointBasis 3 2) U ∧
        IsThermalProcess ε η (jointBasis 3 2) U ∧
        energyFlowA ε η (jointBasis 3 2) U ρ β = upperHeatFlow ε (population ρ) β ∧
        Tendsto (fun t ↦ energyFlowA ε η (jointBasis 3 2) U ρ t) (𝓝[>] 0)
          (𝓝 (∑ j : Fin 3, ε j * (1 / (3 : ℝ) - population ρ j))) ∧
        energyFlowA ε η (jointBasis 3 2) U ρ β + energyFlowB η (jointBasis 3 2) U ρ β = 0) ∧
      (∫ V, energyFlowA ε η (jointBasis 3 2)
          (unitaryOfShellUnitaries (jointBasis 3 2) l V) ρ β
          ∂infiniteHaarShellMeasure l 2) = upperHeatFlow ε (population ρ) β ∧
      Tendsto
        (fun t ↦ ∫ V, energyFlowA ε η (jointBasis 3 2)
            (unitaryOfShellUnitaries (jointBasis 3 2) l V) ρ t
            ∂infiniteHaarShellMeasure l 2)
        (𝓝[>] 0) (𝓝 (∑ j : Fin 3, ε j * (1 / (3 : ℝ) - population ρ j))) ∧
      (∑ j : Fin 3, ε j * (1 / (3 : ℝ) - population ρ j)) = 1 / 3 := by
  intro ε η l ρ β
  obtain ⟨hS, hε_mono, hN, _, _, hcomm⟩ := finThree_commensurate_spec
  have hρ : ρ.IsDensityMatrix := by
    refine Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩
    · dsimp only [ρ]
      apply Matrix.PosSemidef.diagonal
      intro j
      rw [Pi.zero_apply, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
      refine ⟨?_, rfl⟩
      fin_cases j <;> norm_num
    · have hd0 : ρ 0 0 = (1 / 2 : ℂ) := by dsimp only [ρ]; simp
      have hd1 : ρ 1 1 = (1 / 3 : ℂ) := by dsimp only [ρ]; simp
      have hd2 : ρ 2 2 = (1 / 6 : ℂ) := by dsimp only [ρ]; simp
      rw [Matrix.trace, Fin.sum_univ_three]
      rw [Matrix.diag_apply, Matrix.diag_apply, Matrix.diag_apply, hd0, hd1, hd2]
      norm_num
  have hpop0 : population ρ 0 = 1 / 2 := by
    dsimp only [ρ]; rw [population_apply]; simp
  have hpop1 : population ρ 1 = 1 / 3 := by
    dsimp only [ρ]; rw [population_apply]; simp
  have hpop2 : population ρ 2 = 1 / 6 := by
    dsimp only [ρ]; rw [population_apply]; simp
  have hpsum : ∑ j : Fin 3, population ρ j = 1 := sum_population_eq_one hρ
  have hne_pop : IsNonExtremalPopulations (population ρ) := by
    rw [isNonExtremalPopulations_iff]
    refine ⟨population_nonneg hρ.posSemidef, hpsum, ?_, ?_⟩
    · rw [hpop0]; norm_num
    · rw [lastIdx_def]; change population ρ 2 < 1
      rw [hpop2]; norm_num
  obtain ⟨hρ_ne0, hρ_ne_last⟩ := (isNonExtremalPopulations_population_iff hρ).mp hne_pop
  have hρ_ne_mix : ρ ≠ (3⁻¹ : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    intro h
    have h0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ (M 0 0).re) h
    have hlhs : (ρ 0 0).re = 1 / 2 := by simpa [population_apply] using hpop0
    have hrhs : (((3⁻¹ : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) 0 0).re = 3⁻¹ := by
      simp [Complex.real_smul]
    linarith
  have hβ : (0 : ℝ) < β := zero_lt_one
  have hprob : IsProbabilityMeasure (infiniteHaarShellMeasure l 2) := inferInstance
  obtain ⟨U, hU⟩ := exists_uniformThermalProcess hN
    (isCommensurateSpectrum_iff.mp hS).2.1 hcomm (jointBasis 3 2)
  have hlim0 : ∑ j : Fin 3, ε j * (1 / (3 : ℝ) - population ρ j) = 1 / 3 := by
    rw [Fin.sum_univ_three, hpop0, hpop1, hpop2]
    simp only [ε, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  exact ⟨hS, hε_mono, hcomm, hρ, hne_pop, hρ_ne0, hρ_ne_last, hρ_ne_mix, hβ, hprob,
    ⟨U, hU, hU.isThermalProcess,
      energyFlowA_eq_upperHeatFlow_of_uniform hS hcomm (jointBasis 3 2) hU ρ hβ,
      tendsto_energyFlowA_nhdsWithin_zero_of_uniform hS hcomm (jointBasis 3 2) hU hpsum,
      energyFlowA_add_energyFlowB hS (jointBasis 3 2) hU.isThermalProcess hρ hβ⟩,
    integral_infiniteHaarShellMeasure_energyFlowA_eq_upperHeatFlow hS hcomm (jointBasis 3 2) ρ hβ,
    tendsto_integral_energyFlowA_nhdsWithin_zero hS hcomm (jointBasis 3 2) hpsum, hlim0⟩

end JointWitness

end Papers.arxiv_2606_31969

end
