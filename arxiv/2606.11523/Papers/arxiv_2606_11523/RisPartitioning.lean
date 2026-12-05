module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Saif, Shahrokh Valaee, "Maximizing
   Connectivity of Uplink RIS-Assisted UAV Networks", arXiv:2606.11523 (v1),
   https://arxiv.org/abs/2606.11523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11523.LinkSelection

import Mathlib.Tactic.Positivity

/-!
# RIS Partitioning Subproblem, Closed-Form Solution, and Sum-SINR Optimality

Formalization of Section IV-B (`\eqref{RISp}` and Proposition 2 `\label{closed}`) of Mohammed Saif
and Shahrokh Valaee, *Maximizing Connectivity of Uplink RIS-Assisted UAV Networks*
(`arXiv:2606.11523v1`), built on `Papers.arxiv_2606_11523.LinkSelection`:

1. **RIS partitioning subproblem (`\eqref{RISp}`) and quadratic SINR structure**: feasible RIS
   allocations `IsRisPartitionFeasible` over a selected UAV subset `S`, the $\boldsymbol{\alpha}$-
   dependent augmented network `risPartitionNetwork` ($\mathbf{L}'(\boldsymbol{\alpha})$) and
   its `\eqref{RISp}` Fiedler objective `risPartitionObjective`
   ($\lambda_2(\mathbf{L}'(\boldsymbol{\alpha}))$), total expected sum-SINR `sumExpectedSinr`,
   and the decomposition
   $$\mathrm{SINR}_k(\alpha_k) = c_k + d_k \alpha_k^2$$
   into `sinrDirectBase` $c_k \ge 0$ and `sinrQuadCoeff` $d_k \ge 0$.
2. **Minimum required partition fraction (`\eqref{closed}`)**: `risPartitionMinAlpha` with exact
   SINR threshold equivalence `expectedSinr_ge_threshold_iff` and exact equality
   $\mathrm{SINR}_k(\alpha_k^*) = \mathcal{R}_k \gamma_{\mathrm{th}}$ in the active-constraint
   regime (`expectedSinr_at_risPartitionMinAlpha`).
3. **Closed-form partition, sum-SINR optimality, and single-link Fiedler optimality
   (Proposition 2)**:
   feasibility of `closedFormPartition`, general simplex quadratic maximization over `S` whenever
   `kStar ∈ S` maximizes the vertex marginal gain $k \mapsto d_k (2 m_k + \Delta)$
   (`closedFormPartition_maximizes_sumExpectedSinr`), specialization to symmetric channels where
   the most reliable UAV $k^* = \arg\max_{k \in S} \mathcal{R}_k$ maximizes sum-SINR
   (`closedFormPartition_mostReliable_maximizes_of_uniform`), and exact Fiedler-value
   maximization of `risPartitionObjective` when $|S| = 1$
   (`closedFormPartition_singleton_maximizes_risPartitionObjective`).
4. **Concrete active-regime witness**: non-degenerate instantiation on `sampleChannel`.

## Main declarations

- `Papers.arxiv_2606_11523.sinrDirectBase`, `Papers.arxiv_2606_11523.sinrQuadCoeff`,
  `Papers.arxiv_2606_11523.expectedSinr_eq_directBase_add_quadCoeff`
- `Papers.arxiv_2606_11523.IsRisPartitionFeasible`,
  `Papers.arxiv_2606_11523.risPartitionNetwork`,
  `Papers.arxiv_2606_11523.risPartitionObjective`,
  `Papers.arxiv_2606_11523.sumExpectedSinr`
- `Papers.arxiv_2606_11523.risPartitionMinAlpha`,
  `Papers.arxiv_2606_11523.risPartitionMinAlpha_nonneg`,
  `Papers.arxiv_2606_11523.expectedSinr_ge_threshold_iff`,
  `Papers.arxiv_2606_11523.expectedSinr_at_risPartitionMinAlpha`
- `Papers.arxiv_2606_11523.closedFormPartition`,
  `Papers.arxiv_2606_11523.closedFormPartition_feasible`,
  `Papers.arxiv_2606_11523.closedFormPartition_maximizes_sumExpectedSinr`,
  `Papers.arxiv_2606_11523.closedFormPartition_mostReliable_maximizes_of_uniform`,
  `Papers.arxiv_2606_11523.closedFormPartition_singleton_maximizes_risPartitionObjective`

## Source correspondence

Corresponds to `Globecom2027.tex`, Section IV-B, lines 415–451
(`\eqref{RISp}`, Proposition 2, `\eqref{closed}`).

## Formalization Notes

1. When $|S| \ge 2$, maximizing the surrogate `sumExpectedSinr` via `\eqref{closed}` does not in
   general maximize the `\eqref{RISp}` spectral objective
   $\lambda_2(\mathbf{L}'(\boldsymbol{\alpha}))$, even on symmetric channels (see `Errata.lean`
   and `README.md#formalization-notes` Item 3).
2. On heterogeneous channels, maximizing `sumExpectedSinr` places the residual budget on the UAV
   maximizing $d_k(2 m_k + \Delta)$ rather than $\arg\max_k \mathcal{R}_k$; furthermore, the
   residual sum in `\eqref{closed}` ranges over $S \setminus \{k^*\}$ rather than
   $1, \dots, K_{\mathrm{RIS}} - 1$, and negative radicands clamp to $0$.
-/

@[expose] public section

namespace Papers.arxiv_2606_11523

/-! ### 1. RIS Partitioning Subproblem and Quadratic SINR Decomposition -/

/-- Direct-link baseline term $c_k = p \beta_{m,k}^{\mathrm{MK}} / (\tilde{\gamma}_k + N_0)$ in
the expected SINR formula `\eqref{appro1}`. -/
noncomputable def sinrDirectBase (C : UplinkRisChannel) (m : Fin C.numUes)
    (k : Fin C.numUavs) : ℝ :=
  C.transmitPower * C.directPathLoss m k / (interferencePower C m k + C.noisePower)

/-- Definitional unfolding of `sinrDirectBase`. -/
lemma sinrDirectBase_def (C : UplinkRisChannel) (m : Fin C.numUes) (k : Fin C.numUavs) :
    sinrDirectBase C m k =
      C.transmitPower * C.directPathLoss m k / (interferencePower C m k + C.noisePower) := rfl

/-- Nonnegativity of `sinrDirectBase`. -/
theorem sinrDirectBase_nonneg (C : UplinkRisChannel) (m : Fin C.numUes) (k : Fin C.numUavs) :
    0 ≤ sinrDirectBase C m k := by
  rw [sinrDirectBase_def]
  exact div_nonneg (mul_nonneg C.transmitPower_pos.le (C.directPathLoss_nonneg m k))
    (interferencePlusNoise_pos C m k).le

/-- Quadratic RIS-gain coefficient
$d_k = p \beta_m^{\mathrm{MR}} \beta_k^{\mathrm{RK}} N^2 z / (\tilde{\gamma}_k + N_0)$
in the expected SINR formula `\eqref{appro1}`. -/
noncomputable def sinrQuadCoeff (C : UplinkRisChannel) (m : Fin C.numUes)
    (k : Fin C.numUavs) (zNak : ℝ) : ℝ :=
  C.transmitPower *
    (C.ueRisPathLoss m * C.risUavPathLoss k * (C.numRisElements : ℝ) ^ 2 * zNak) /
    (interferencePower C m k + C.noisePower)

/-- Definitional unfolding of `sinrQuadCoeff`. -/
lemma sinrQuadCoeff_def (C : UplinkRisChannel) (m : Fin C.numUes) (k : Fin C.numUavs)
    (zNak : ℝ) :
    sinrQuadCoeff C m k zNak =
      C.transmitPower *
        (C.ueRisPathLoss m * C.risUavPathLoss k * (C.numRisElements : ℝ) ^ 2 * zNak) /
        (interferencePower C m k + C.noisePower) := rfl

/-- Nonnegativity of `sinrQuadCoeff` whenever `0 ≤ zNak`. -/
theorem sinrQuadCoeff_nonneg (C : UplinkRisChannel) (m : Fin C.numUes) (k : Fin C.numUavs)
    {zNak : ℝ} (hz : 0 ≤ zNak) :
    0 ≤ sinrQuadCoeff C m k zNak := by
  rw [sinrQuadCoeff_def]
  refine div_nonneg ?_ (interferencePlusNoise_pos C m k).le
  exact mul_nonneg C.transmitPower_pos.le
    (mul_nonneg (mul_nonneg (mul_nonneg (C.ueRisPathLoss_nonneg m) (C.risUavPathLoss_nonneg k))
      (sq_nonneg _)) hz)

/-- Strict positivity of `sinrQuadCoeff` when the UE-RIS path-loss, RIS-UAV path-loss, number
of RIS elements, and Nakagami factor `zNak` are all positive. -/
theorem sinrQuadCoeff_pos (C : UplinkRisChannel) (m : Fin C.numUes) (k : Fin C.numUavs)
    {zNak : ℝ} (hm : 0 < C.ueRisPathLoss m) (hk : 0 < C.risUavPathLoss k)
    (hN : 0 < C.numRisElements) (hz : 0 < zNak) :
    0 < sinrQuadCoeff C m k zNak := by
  rw [sinrQuadCoeff_def]
  have hp := C.transmitPower_pos
  have hden := interferencePlusNoise_pos C m k
  have hNR : (0 : ℝ) < C.numRisElements := Nat.cast_pos.mpr hN
  positivity

/-- Quadratic decomposition of expected SINR:
`expectedSinr C m k zNak α = sinrDirectBase C m k + sinrQuadCoeff C m k zNak * α ^ 2`. -/
theorem expectedSinr_eq_directBase_add_quadCoeff (C : UplinkRisChannel) (m : Fin C.numUes)
    (k : Fin C.numUavs) (zNak α : ℝ) :
    expectedSinr C m k zNak α = sinrDirectBase C m k + sinrQuadCoeff C m k zNak * α ^ 2 := by
  rw [expectedSinr_def, sinrDirectBase_def, sinrQuadCoeff_def]
  ring

/-- Feasibility predicate for the RIS partitioning subproblem `\eqref{RISp}` over a selected UAV
subset `S`: each `k ∈ S` satisfies $0 \le \alpha_k \le 1$ and
$\mathrm{SINR}_k(\alpha_k) \ge \mathcal{R}_k \gamma_{\mathrm{th}}$, $\alpha_k = 0$ outside `S`,
and $\sum_{k \in S} \alpha_k \le 1$. -/
def IsRisPartitionFeasible (C : UplinkRisChannel) (m : Fin C.numUes)
    (S : Finset (Fin C.numUavs)) (zNak γTh : ℝ) (R α : Fin C.numUavs → ℝ) : Prop :=
  (∀ k ∈ S, 0 ≤ α k ∧ α k ≤ 1 ∧ R k * γTh ≤ expectedSinr C m k zNak (α k)) ∧
    (∀ k ∉ S, α k = 0) ∧ ∑ k ∈ S, α k ≤ 1

/-- Definitional unfolding of `IsRisPartitionFeasible`. -/
lemma isRisPartitionFeasible_def (C : UplinkRisChannel) (m : Fin C.numUes)
    (S : Finset (Fin C.numUavs)) (zNak γTh : ℝ) (R α : Fin C.numUavs → ℝ) :
    IsRisPartitionFeasible C m S zNak γTh R α =
      ((∀ k ∈ S, 0 ≤ α k ∧ α k ≤ 1 ∧ R k * γTh ≤ expectedSinr C m k zNak (α k)) ∧
        (∀ k ∉ S, α k = 0) ∧ ∑ k ∈ S, α k ≤ 1) := rfl

/-- Partition-dependent augmented network $\mathcal{G}'(\boldsymbol{\alpha})$ in `\eqref{RISp}`,
adding the star of RIS-assisted links from UE `m` to each `k ∈ S` with SNR-based edge weight
`expectedSinr C m k zNak (α k)`. -/
noncomputable def risPartitionNetwork (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    (m : Fin C.numUes) (S : Finset (Fin C.numUavs)) {zNak : ℝ} (hz : 0 ≤ zNak)
    (α : Fin C.numUavs → ℝ) :
    ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs) :=
  augmentNetwork N_base
    (risLinkStarNetwork m S (fun k ↦ expectedSinr C m k zNak (α k))
      (fun k _ ↦ expectedSinr_nonneg C m k hz (α k)))

/-- Definitional unfolding of `risPartitionNetwork`. -/
lemma risPartitionNetwork_def (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    (m : Fin C.numUes) (S : Finset (Fin C.numUavs)) {zNak : ℝ} (hz : 0 ≤ zNak)
    (α : Fin C.numUavs → ℝ) :
    risPartitionNetwork C N_base m S hz α =
      augmentNetwork N_base
        (risLinkStarNetwork m S (fun k ↦ expectedSinr C m k zNak (α k))
          (fun k _ ↦ expectedSinr_nonneg C m k hz (α k))) := rfl

/-- Spectral connectivity objective $\lambda_2(\mathbf{L}'(\boldsymbol{\alpha}))$ of the RIS
partitioning subproblem `\eqref{RISp}` (`Globecom2027.tex`, line 421). -/
noncomputable def risPartitionObjective (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    (m : Fin C.numUes) (S : Finset (Fin C.numUavs)) {zNak : ℝ} (hz : 0 ≤ zNak)
    (α : Fin C.numUavs → ℝ) : ℝ :=
  (risPartitionNetwork C N_base m S hz α).algebraicConnectivity

/-- Definitional unfolding of `risPartitionObjective`. -/
lemma risPartitionObjective_def (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    (m : Fin C.numUes) (S : Finset (Fin C.numUavs)) {zNak : ℝ} (hz : 0 ≤ zNak)
    (α : Fin C.numUavs → ℝ) :
    risPartitionObjective C N_base m S hz α =
      (risPartitionNetwork C N_base m S hz α).algebraicConnectivity := rfl

/-- For any RIS partition `α`, `risPartitionObjective` is at least
`N_base.algebraicConnectivity`. -/
theorem risPartitionObjective_ge_base (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    (m : Fin C.numUes) (S : Finset (Fin C.numUavs)) {zNak : ℝ} (hz : 0 ≤ zNak)
    (α : Fin C.numUavs → ℝ) :
    N_base.algebraicConnectivity ≤ risPartitionObjective C N_base m S hz α :=
  fiedlerValue_augmentNetwork_ge N_base _

/-- Pointwise monotonicity of `risPartitionObjective` on `S`: increasing `α k` (`0 ≤ α₁ k ≤ α₂ k`
for all `k ∈ S`) increases every RIS edge conductance and hence increases
$\lambda_2(\mathbf{L}'(\boldsymbol{\alpha}))$. -/
theorem risPartitionObjective_mono (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    (m : Fin C.numUes) (S : Finset (Fin C.numUavs)) {zNak : ℝ} (hz : 0 ≤ zNak)
    {α₁ α₂ : Fin C.numUavs → ℝ}
    (h0 : ∀ k ∈ S, 0 ≤ α₁ k) (hle : ∀ k ∈ S, α₁ k ≤ α₂ k) :
    risPartitionObjective C N_base m S hz α₁ ≤ risPartitionObjective C N_base m S hz α₂ := by
  refine ElectricalNetwork.ResistorNetwork.algebraicConnectivity_mono fun x y ↦ ?_
  rcases x with m₁ | k₁ <;> rcases y with m₂ | k₂
  · simp [risPartitionNetwork_def]
  · simp only [risPartitionNetwork_def, augmentNetwork_conductance,
      risLinkStarNetwork_conductance_inl_inr]
    split_ifs with h
    · exact add_le_add le_rfl (expectedSinr_mono C m k₂ hz (h0 k₂ h.2) (hle k₂ h.2))
    · exact le_rfl
  · simp only [risPartitionNetwork_def, augmentNetwork_conductance,
      risLinkStarNetwork_conductance_inr_inl]
    split_ifs with h
    · exact add_le_add le_rfl (expectedSinr_mono C m k₁ hz (h0 k₁ h.2) (hle k₁ h.2))
    · exact le_rfl
  · simp [risPartitionNetwork_def]

/-- Sum of expected SINRs across the selected RIS-assisted UAVs `S`:
$\sum_{k \in S} \mathrm{SINR}_k(\alpha_k)$. -/
noncomputable def sumExpectedSinr (C : UplinkRisChannel) (m : Fin C.numUes)
    (S : Finset (Fin C.numUavs)) (zNak : ℝ) (α : Fin C.numUavs → ℝ) : ℝ :=
  ∑ k ∈ S, expectedSinr C m k zNak (α k)

/-- Definitional unfolding of `sumExpectedSinr`. -/
lemma sumExpectedSinr_def (C : UplinkRisChannel) (m : Fin C.numUes)
    (S : Finset (Fin C.numUavs)) (zNak : ℝ) (α : Fin C.numUavs → ℝ) :
    sumExpectedSinr C m S zNak α = ∑ k ∈ S, expectedSinr C m k zNak (α k) := rfl

/-- Nonnegativity of `sumExpectedSinr` whenever `0 ≤ zNak`. -/
theorem sumExpectedSinr_nonneg (C : UplinkRisChannel) (m : Fin C.numUes)
    (S : Finset (Fin C.numUavs)) {zNak : ℝ} (hz : 0 ≤ zNak) (α : Fin C.numUavs → ℝ) :
    0 ≤ sumExpectedSinr C m S zNak α := by
  rw [sumExpectedSinr_def]
  exact Finset.sum_nonneg fun k _ ↦ expectedSinr_nonneg C m k hz (α k)

/-- Quadratic expansion of `sumExpectedSinr` as baseline sum plus quadratic form. -/
theorem sumExpectedSinr_eq_sum_base_add_quad (C : UplinkRisChannel) (m : Fin C.numUes)
    (S : Finset (Fin C.numUavs)) (zNak : ℝ) (α : Fin C.numUavs → ℝ) :
    sumExpectedSinr C m S zNak α =
      ∑ k ∈ S, sinrDirectBase C m k + ∑ k ∈ S, sinrQuadCoeff C m k zNak * α k ^ 2 := by
  rw [sumExpectedSinr_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact expectedSinr_eq_directBase_add_quadCoeff C m k zNak (α k)

/-! ### 2. Minimum Required Partition Fraction (`\eqref{closed}`) -/

/-- Minimum RIS partition fraction required to meet the reliability-scaled SINR threshold
$\mathcal{R}_k \gamma_{\mathrm{th}}$ in `\eqref{closed}`:
$$m_k = \sqrt{\frac{\mathcal{R}_k \gamma_{\mathrm{th}}(\tilde{\gamma}_k + N_0) -
p \beta_{m,k}^{\mathrm{MK}}}{p \beta_m^{\mathrm{MR}} \beta_k^{\mathrm{RK}} N^2 z}}.$$
Lean's `Real.sqrt` maps negative radicands to `0`, clamping automatically when the direct link
already satisfies the threshold. -/
noncomputable def risPartitionMinAlpha (C : UplinkRisChannel) (m : Fin C.numUes)
    (k : Fin C.numUavs) (zNak γTh Rk : ℝ) : ℝ :=
  Real.sqrt
    ((Rk * γTh * (interferencePower C m k + C.noisePower) -
        C.transmitPower * C.directPathLoss m k) /
      (C.transmitPower * C.ueRisPathLoss m * C.risUavPathLoss k *
        (C.numRisElements : ℝ) ^ 2 * zNak))

/-- Definitional unfolding of `risPartitionMinAlpha`. -/
lemma risPartitionMinAlpha_def (C : UplinkRisChannel) (m : Fin C.numUes) (k : Fin C.numUavs)
    (zNak γTh Rk : ℝ) :
    risPartitionMinAlpha C m k zNak γTh Rk =
      Real.sqrt
        ((Rk * γTh * (interferencePower C m k + C.noisePower) -
            C.transmitPower * C.directPathLoss m k) /
          (C.transmitPower * C.ueRisPathLoss m * C.risUavPathLoss k *
            (C.numRisElements : ℝ) ^ 2 * zNak)) := rfl

/-- Nonnegativity of `risPartitionMinAlpha`. -/
theorem risPartitionMinAlpha_nonneg (C : UplinkRisChannel) (m : Fin C.numUes) (k : Fin C.numUavs)
    (zNak γTh Rk : ℝ) :
    0 ≤ risPartitionMinAlpha C m k zNak γTh Rk :=
  Real.sqrt_nonneg _

private lemma pos_parts_of_risGain_prod_pos (C : UplinkRisChannel) (m : Fin C.numUes)
    (k : Fin C.numUavs) {zNak : ℝ}
    (hprod : 0 < C.ueRisPathLoss m * C.risUavPathLoss k * (C.numRisElements : ℝ) ^ 2 * zNak) :
    0 < C.ueRisPathLoss m ∧ 0 < C.risUavPathLoss k ∧ 0 < C.numRisElements ∧ 0 < zNak := by
  have hm_nn := C.ueRisPathLoss_nonneg m
  have hk_nn := C.risUavPathLoss_nonneg k
  have hN_nn : (0 : ℝ) ≤ (C.numRisElements : ℝ) ^ 2 := sq_nonneg _
  have hz : 0 < zNak := by
    by_contra hle
    have hz_le : zNak ≤ 0 := not_lt.mp hle
    have h1 : 0 ≤ C.ueRisPathLoss m * C.risUavPathLoss k * (C.numRisElements : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg hm_nn hk_nn) hN_nn
    linarith [mul_nonpos_of_nonneg_of_nonpos h1 hz_le]
  have hm : 0 < C.ueRisPathLoss m := by
    rcases lt_or_eq_of_le hm_nn with h | h
    · exact h
    · simp [← h] at hprod
  have hk : 0 < C.risUavPathLoss k := by
    rcases lt_or_eq_of_le hk_nn with h | h
    · exact h
    · simp [← h] at hprod
  have hN : 0 < C.numRisElements := by
    by_contra hle
    have hN0 : C.numRisElements = 0 := Nat.eq_zero_of_not_pos hle
    simp [hN0] at hprod
  exact ⟨hm, hk, hN, hz⟩

/-- Exact equivalence between the SINR constraint
$\mathcal{R}_k \gamma_{\mathrm{th}} \le \mathrm{SINR}_k(\alpha)$ and the lower bound
`risPartitionMinAlpha C m k zNak γTh Rk ≤ α` for nonnegative `α`. -/
theorem expectedSinr_ge_threshold_iff (C : UplinkRisChannel) (m : Fin C.numUes)
    (k : Fin C.numUavs) {zNak : ℝ} (γTh Rk : ℝ)
    (hm : 0 < C.ueRisPathLoss m) (hk : 0 < C.risUavPathLoss k)
    (hN : 0 < C.numRisElements) (hz : 0 < zNak) {α : ℝ} (hα : 0 ≤ α) :
    Rk * γTh ≤ expectedSinr C m k zNak α ↔ risPartitionMinAlpha C m k zNak γTh Rk ≤ α := by
  have hD : 0 < interferencePower C m k + C.noisePower := interferencePlusNoise_pos C m k
  have hp := C.transmitPower_pos
  have hNR : (0 : ℝ) < C.numRisElements := Nat.cast_pos.mpr hN
  have hB :
      0 < C.transmitPower * C.ueRisPathLoss m * C.risUavPathLoss k *
        (C.numRisElements : ℝ) ^ 2 * zNak := by positivity
  rw [expectedSinr_def, risPartitionMinAlpha_def, Real.sqrt_le_iff]
  have hstep1 :
      Rk * γTh ≤
          C.transmitPower *
            (C.directPathLoss m k +
              C.ueRisPathLoss m * C.risUavPathLoss k * α ^ 2 * (C.numRisElements : ℝ) ^ 2 *
                zNak) /
            (interferencePower C m k + C.noisePower) ↔
        (Rk * γTh * (interferencePower C m k + C.noisePower) -
            C.transmitPower * C.directPathLoss m k) /
          (C.transmitPower * C.ueRisPathLoss m * C.risUavPathLoss k *
            (C.numRisElements : ℝ) ^ 2 * zNak) ≤ α ^ 2 := by
    rw [le_div_iff₀ hD, div_le_iff₀ hB]
    constructor <;> intro h <;> linarith
  exact hstep1.trans ⟨fun h ↦ ⟨hα, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- Evaluating `expectedSinr` at `risPartitionMinAlpha` always satisfies the threshold
$\mathcal{R}_k \gamma_{\mathrm{th}} \le \mathrm{SINR}_k(m_k)$. -/
theorem expectedSinr_at_risPartitionMinAlpha_ge (C : UplinkRisChannel) (m : Fin C.numUes)
    (k : Fin C.numUavs) {zNak : ℝ} (γTh Rk : ℝ)
    (hm : 0 < C.ueRisPathLoss m) (hk : 0 < C.risUavPathLoss k)
    (hN : 0 < C.numRisElements) (hz : 0 < zNak) :
    Rk * γTh ≤ expectedSinr C m k zNak (risPartitionMinAlpha C m k zNak γTh Rk) :=
  (expectedSinr_ge_threshold_iff C m k γTh Rk hm hk hN hz
    (risPartitionMinAlpha_nonneg C m k zNak γTh Rk)).2 le_rfl

/-- Active-constraint equality in Proposition 2: whenever the direct link does not already exceed
the threshold (`p β_{m,k}^{MK} ≤ R_k γ_th (γ̃_k + N_0)`), evaluating `expectedSinr` at
`risPartitionMinAlpha` achieves exact equality $\mathrm{SINR}_k(\alpha_k^*) = \mathcal{R}_k
\gamma_{\mathrm{th}}$. -/
theorem expectedSinr_at_risPartitionMinAlpha (C : UplinkRisChannel) (m : Fin C.numUes)
    (k : Fin C.numUavs) {zNak : ℝ} (γTh Rk : ℝ)
    (hm : 0 < C.ueRisPathLoss m) (hk : 0 < C.risUavPathLoss k)
    (hN : 0 < C.numRisElements) (hz : 0 < zNak)
    (hact :
      C.transmitPower * C.directPathLoss m k ≤
        Rk * γTh * (interferencePower C m k + C.noisePower)) :
    expectedSinr C m k zNak (risPartitionMinAlpha C m k zNak γTh Rk) = Rk * γTh := by
  have hD : 0 < interferencePower C m k + C.noisePower := interferencePlusNoise_pos C m k
  have hp := C.transmitPower_pos
  have hNR : (0 : ℝ) < C.numRisElements := Nat.cast_pos.mpr hN
  have hB :
      0 < C.transmitPower * C.ueRisPathLoss m * C.risUavPathLoss k *
        (C.numRisElements : ℝ) ^ 2 * zNak := by positivity
  have hrad :
      0 ≤ (Rk * γTh * (interferencePower C m k + C.noisePower) -
            C.transmitPower * C.directPathLoss m k) /
          (C.transmitPower * C.ueRisPathLoss m * C.risUavPathLoss k *
            (C.numRisElements : ℝ) ^ 2 * zNak) :=
    div_nonneg (sub_nonneg.mpr hact) hB.le
  rw [expectedSinr_def, risPartitionMinAlpha_def]
  have hsq :
      (Real.sqrt
        ((Rk * γTh * (interferencePower C m k + C.noisePower) -
            C.transmitPower * C.directPathLoss m k) /
          (C.transmitPower * C.ueRisPathLoss m * C.risUavPathLoss k *
            (C.numRisElements : ℝ) ^ 2 * zNak))) ^ 2 =
        (Rk * γTh * (interferencePower C m k + C.noisePower) -
            C.transmitPower * C.directPathLoss m k) /
          (C.transmitPower * C.ueRisPathLoss m * C.risUavPathLoss k *
            (C.numRisElements : ℝ) ^ 2 * zNak) :=
    Real.sq_sqrt hrad
  have hD_ne : interferencePower C m k + C.noisePower ≠ 0 := hD.ne'
  have hB_ne :
      C.transmitPower * C.ueRisPathLoss m * C.risUavPathLoss k *
        (C.numRisElements : ℝ) ^ 2 * zNak ≠ 0 := hB.ne'
  calc C.transmitPower *
        (C.directPathLoss m k +
          C.ueRisPathLoss m * C.risUavPathLoss k *
            (Real.sqrt
              ((Rk * γTh * (interferencePower C m k + C.noisePower) -
                  C.transmitPower * C.directPathLoss m k) /
                (C.transmitPower * C.ueRisPathLoss m * C.risUavPathLoss k *
                  (C.numRisElements : ℝ) ^ 2 * zNak))) ^ 2 *
            (C.numRisElements : ℝ) ^ 2 * zNak) /
        (interferencePower C m k + C.noisePower)
      = (C.transmitPower * C.directPathLoss m k +
          (C.transmitPower * C.ueRisPathLoss m * C.risUavPathLoss k *
            (C.numRisElements : ℝ) ^ 2 * zNak) *
            ((Rk * γTh * (interferencePower C m k + C.noisePower) -
                C.transmitPower * C.directPathLoss m k) /
              (C.transmitPower * C.ueRisPathLoss m * C.risUavPathLoss k *
                (C.numRisElements : ℝ) ^ 2 * zNak))) /
          (interferencePower C m k + C.noisePower) := by
          rw [hsq]
          ring
    _ = (Rk * γTh * (interferencePower C m k + C.noisePower)) /
          (interferencePower C m k + C.noisePower) := by
          rw [mul_div_cancel₀ _ hB_ne]
          ring
    _ = Rk * γTh := mul_div_cancel_right₀ _ hD_ne

/-! ### 3. Closed-Form Optimal Partition (`\eqref{closed}`) and Sum-SINR Maximality -/

/-- Closed-form RIS partition `\eqref{closed}` from Proposition 2: each selected UAV `k ∈ S`
other than `kStar` receives its minimal required fraction `risPartitionMinAlpha`, `kStar`
receives the remaining budget `1 - ∑ j ∈ S.erase kStar, m_j`, and unselected UAVs receive `0`. -/
noncomputable def closedFormPartition (C : UplinkRisChannel) (m : Fin C.numUes)
    (S : Finset (Fin C.numUavs)) (zNak γTh : ℝ) (R : Fin C.numUavs → ℝ)
    (kStar : Fin C.numUavs) : Fin C.numUavs → ℝ :=
  fun k ↦
    if k ∈ S then
      if k = kStar then
        1 - ∑ j ∈ S.erase kStar, risPartitionMinAlpha C m j zNak γTh (R j)
      else
        risPartitionMinAlpha C m k zNak γTh (R k)
    else 0

/-- Definitional unfolding of `closedFormPartition`. -/
lemma closedFormPartition_def (C : UplinkRisChannel) (m : Fin C.numUes)
    (S : Finset (Fin C.numUavs)) (zNak γTh : ℝ) (R : Fin C.numUavs → ℝ)
    (kStar k : Fin C.numUavs) :
    closedFormPartition C m S zNak γTh R kStar k =
      if k ∈ S then
        if k = kStar then
          1 - ∑ j ∈ S.erase kStar, risPartitionMinAlpha C m j zNak γTh (R j)
        else
          risPartitionMinAlpha C m k zNak γTh (R k)
      else 0 := rfl

/-- Outside `S`, `closedFormPartition` evaluates to `0`. -/
@[simp, grind =]
lemma closedFormPartition_of_not_mem (C : UplinkRisChannel) (m : Fin C.numUes)
    (S : Finset (Fin C.numUavs)) (zNak γTh : ℝ) (R : Fin C.numUavs → ℝ)
    (kStar : Fin C.numUavs) {k : Fin C.numUavs} (hk : k ∉ S) :
    closedFormPartition C m S zNak γTh R kStar k = 0 := by
  simp [closedFormPartition_def, hk]

/-- At `kStar ∈ S`, `closedFormPartition` assigns the residual budget
`1 - ∑ j ∈ S.erase kStar, risPartitionMinAlpha ...`. -/
@[simp, grind =]
lemma closedFormPartition_self (C : UplinkRisChannel) (m : Fin C.numUes)
    (S : Finset (Fin C.numUavs)) (zNak γTh : ℝ) (R : Fin C.numUavs → ℝ)
    {kStar : Fin C.numUavs} (hkStar : kStar ∈ S) :
    closedFormPartition C m S zNak γTh R kStar kStar =
      1 - ∑ j ∈ S.erase kStar, risPartitionMinAlpha C m j zNak γTh (R j) := by
  simp [closedFormPartition_def, hkStar]

/-- At `k ∈ S` with `k ≠ kStar`, `closedFormPartition` equals `risPartitionMinAlpha`. -/
@[simp, grind =]
lemma closedFormPartition_of_mem_ne (C : UplinkRisChannel) (m : Fin C.numUes)
    (S : Finset (Fin C.numUavs)) (zNak γTh : ℝ) (R : Fin C.numUavs → ℝ)
    {kStar k : Fin C.numUavs} (hk : k ∈ S) (hne : k ≠ kStar) :
    closedFormPartition C m S zNak γTh R kStar k =
      risPartitionMinAlpha C m k zNak γTh (R k) := by
  simp [closedFormPartition_def, hk, hne]

/-- The closed-form partition fully utilizes the RIS element budget across `S`:
$\sum_{k \in S} \alpha^*_k = 1$. -/
theorem sum_closedFormPartition (C : UplinkRisChannel) (m : Fin C.numUes)
    (S : Finset (Fin C.numUavs)) (zNak γTh : ℝ) (R : Fin C.numUavs → ℝ)
    {kStar : Fin C.numUavs} (hkStar : kStar ∈ S) :
    ∑ k ∈ S, closedFormPartition C m S zNak γTh R kStar k = 1 := by
  rw [← Finset.add_sum_erase S _ hkStar, closedFormPartition_self C m S zNak γTh R hkStar]
  have hrest :
      ∑ k ∈ S.erase kStar, closedFormPartition C m S zNak γTh R kStar k =
        ∑ k ∈ S.erase kStar, risPartitionMinAlpha C m k zNak γTh (R k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact closedFormPartition_of_mem_ne C m S zNak γTh R
      (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)
  rw [hrest]
  ring

/-- Feasibility and full budget utilization of `closedFormPartition` whenever `kStar ∈ S`,
the cascaded RIS gains on `S` are positive, and the minimal required fractions satisfy
$\sum_{j \in S} m_j \le 1$. -/
theorem closedFormPartition_feasible (C : UplinkRisChannel) (m : Fin C.numUes)
    (S : Finset (Fin C.numUavs)) (zNak γTh : ℝ) (R : Fin C.numUavs → ℝ)
    {kStar : Fin C.numUavs} (hkStar : kStar ∈ S)
    (hpos : ∀ k ∈ S,
      0 < C.ueRisPathLoss m * C.risUavPathLoss k * (C.numRisElements : ℝ) ^ 2 * zNak)
    (hsum_le : ∑ j ∈ S, risPartitionMinAlpha C m j zNak γTh (R j) ≤ 1) :
    IsRisPartitionFeasible C m S zNak γTh R
      (closedFormPartition C m S zNak γTh R kStar) ∧
      ∑ k ∈ S, closedFormPartition C m S zNak γTh R kStar k = 1 := by
  have hsum_eq := sum_closedFormPartition C m S zNak γTh R hkStar
  refine ⟨⟨?_, ?_, hsum_eq.le⟩, hsum_eq⟩
  · intro k hk
    obtain ⟨hm_pos, hk_pos, hN_pos, hz_pos⟩ :=
      pos_parts_of_risGain_prod_pos C m k (hpos k hk)
    by_cases hkk : k = kStar
    · subst hkk
      have hsplit :
          risPartitionMinAlpha C m k zNak γTh (R k) +
              ∑ j ∈ S.erase k, risPartitionMinAlpha C m j zNak γTh (R j) =
            ∑ j ∈ S, risPartitionMinAlpha C m j zNak γTh (R j) :=
        Finset.add_sum_erase S (fun j ↦ risPartitionMinAlpha C m j zNak γTh (R j)) hk
      have hm_le_val :
          risPartitionMinAlpha C m k zNak γTh (R k) ≤
            closedFormPartition C m S zNak γTh R k k := by
        rw [closedFormPartition_self C m S zNak γTh R hk]
        linarith
      have h0 : 0 ≤ closedFormPartition C m S zNak γTh R k k :=
        (risPartitionMinAlpha_nonneg C m k zNak γTh (R k)).trans hm_le_val
      have h1 : closedFormPartition C m S zNak γTh R k k ≤ 1 := by
        rw [closedFormPartition_self C m S zNak γTh R hk]
        have hsum_erase_nn :
            0 ≤ ∑ j ∈ S.erase k, risPartitionMinAlpha C m j zNak γTh (R j) :=
          Finset.sum_nonneg fun j _ ↦ risPartitionMinAlpha_nonneg C m j zNak γTh (R j)
        linarith
      have hsinr :
          R k * γTh ≤
            expectedSinr C m k zNak (closedFormPartition C m S zNak γTh R k k) :=
        (expectedSinr_ge_threshold_iff C m k γTh (R k) hm_pos hk_pos hN_pos hz_pos h0).2
          hm_le_val
      exact ⟨h0, h1, hsinr⟩
    · rw [closedFormPartition_of_mem_ne C m S zNak γTh R hk hkk]
      have h0 := risPartitionMinAlpha_nonneg C m k zNak γTh (R k)
      have hle_sum :
          risPartitionMinAlpha C m k zNak γTh (R k) ≤
            ∑ j ∈ S, risPartitionMinAlpha C m j zNak γTh (R j) :=
        Finset.single_le_sum
          (fun j _ ↦ risPartitionMinAlpha_nonneg C m j zNak γTh (R j)) hk
      have h1 : risPartitionMinAlpha C m k zNak γTh (R k) ≤ 1 := hle_sum.trans hsum_le
      have hsinr :=
        expectedSinr_at_risPartitionMinAlpha_ge C m k γTh (R k) hm_pos hk_pos hN_pos hz_pos
      exact ⟨h0, h1, hsinr⟩
  · intro k hk
    exact closedFormPartition_of_not_mem C m S zNak γTh R kStar hk

/-- **Simplex quadratic maximization theorem (`\eqref{RISp}`–`\eqref{closed}`)**:
let $m_k = \mathrm{risPartitionMinAlpha}$, $\Delta = 1 - \sum_{j \in S} m_j$, and
$d_k = \mathrm{sinrQuadCoeff}$. For any $k^* \in S$ maximizing the vertex marginal gain
$k \mapsto d_k (2 m_k + \Delta)$ over $S$ and any feasible partition $\alpha$ satisfying
`IsRisPartitionFeasible`, the closed-form allocation `closedFormPartition ... kStar` maximizes
`sumExpectedSinr`. -/
theorem closedFormPartition_maximizes_sumExpectedSinr (C : UplinkRisChannel) (m : Fin C.numUes)
    (S : Finset (Fin C.numUavs)) (zNak γTh : ℝ) (R : Fin C.numUavs → ℝ)
    {kStar : Fin C.numUavs} (hkStar : kStar ∈ S)
    (hpos : ∀ k ∈ S,
      0 < C.ueRisPathLoss m * C.risUavPathLoss k * (C.numRisElements : ℝ) ^ 2 * zNak)
    (hmax : ∀ k ∈ S,
      sinrQuadCoeff C m k zNak *
          (2 * risPartitionMinAlpha C m k zNak γTh (R k) +
            (1 - ∑ j ∈ S, risPartitionMinAlpha C m j zNak γTh (R j))) ≤
        sinrQuadCoeff C m kStar zNak *
          (2 * risPartitionMinAlpha C m kStar zNak γTh (R kStar) +
            (1 - ∑ j ∈ S, risPartitionMinAlpha C m j zNak γTh (R j))))
    {α : Fin C.numUavs → ℝ} (hfeas : IsRisPartitionFeasible C m S zNak γTh R α) :
    sumExpectedSinr C m S zNak α ≤
      sumExpectedSinr C m S zNak (closedFormPartition C m S zNak γTh R kStar) := by
  let minA : Fin C.numUavs → ℝ := fun k ↦ risPartitionMinAlpha C m k zNak γTh (R k)
  let slack : ℝ := 1 - ∑ j ∈ S, minA j
  let quadC : Fin C.numUavs → ℝ := fun k ↦ sinrQuadCoeff C m k zNak
  have hmin_le_alpha : ∀ k ∈ S, minA k ≤ α k := fun k hk ↦ by
    obtain ⟨hm_pos, hk_pos, hN_pos, hz_pos⟩ :=
      pos_parts_of_risGain_prod_pos C m k (hpos k hk)
    obtain ⟨h0, _, hsinr⟩ := hfeas.1 k hk
    exact (expectedSinr_ge_threshold_iff C m k γTh (R k) hm_pos hk_pos hN_pos hz_pos h0).1 hsinr
  have hquad_nn : ∀ k ∈ S, 0 ≤ quadC k := fun k hk ↦ by
    obtain ⟨_, _, _, hz_pos⟩ := pos_parts_of_risGain_prod_pos C m k (hpos k hk)
    exact sinrQuadCoeff_nonneg C m k hz_pos.le
  have hdelta_nn : ∀ k ∈ S, 0 ≤ α k - minA k := fun k hk ↦ sub_nonneg.mpr (hmin_le_alpha k hk)
  have hsum_delta_le : ∑ k ∈ S, (α k - minA k) ≤ slack := by
    rw [Finset.sum_sub_distrib]
    exact sub_le_sub_right hfeas.2.2 (∑ k ∈ S, minA k)
  have hslack_nn : 0 ≤ slack := by
    have hsum_nn : 0 ≤ ∑ k ∈ S, (α k - minA k) := Finset.sum_nonneg hdelta_nn
    exact hsum_nn.trans hsum_delta_le
  have hterm_le : ∀ k ∈ S,
      quadC k * (α k ^ 2 - minA k ^ 2) ≤
        (α k - minA k) * (quadC kStar * (2 * minA kStar + slack)) := fun k hk ↦ by
    have hdk_le : α k - minA k ≤ slack :=
      (Finset.single_le_sum hdelta_nn hk).trans hsum_delta_le
    have hdk_nn := hdelta_nn k hk
    have hqk_nn := hquad_nn k hk
    have hid : quadC k * (α k ^ 2 - minA k ^ 2) =
        (α k - minA k) * (quadC k * (2 * minA k + (α k - minA k))) := by ring
    have h1 :
        (α k - minA k) * (quadC k * (2 * minA k + (α k - minA k))) ≤
          (α k - minA k) * (quadC k * (2 * minA k + slack)) := by
      refine mul_le_mul_of_nonneg_left ?_ hdk_nn
      exact mul_le_mul_of_nonneg_left (by linarith) hqk_nn
    have h2 :
        (α k - minA k) * (quadC k * (2 * minA k + slack)) ≤
          (α k - minA k) * (quadC kStar * (2 * minA kStar + slack)) :=
      mul_le_mul_of_nonneg_left (hmax k hk) hdk_nn
    linarith
  have hgain_alpha :
      ∑ k ∈ S, quadC k * (α k ^ 2 - minA k ^ 2) ≤
        slack * (quadC kStar * (2 * minA kStar + slack)) := by
    have hsum1 :
        ∑ k ∈ S, quadC k * (α k ^ 2 - minA k ^ 2) ≤
          ∑ k ∈ S, (α k - minA k) * (quadC kStar * (2 * minA kStar + slack)) :=
      Finset.sum_le_sum hterm_le
    rw [← Finset.sum_mul] at hsum1
    have hstar_nn : 0 ≤ quadC kStar * (2 * minA kStar + slack) := by
      have hqstar := hquad_nn kStar hkStar
      have hmstar : 0 ≤ minA kStar := risPartitionMinAlpha_nonneg C m kStar zNak γTh (R kStar)
      nlinarith
    exact hsum1.trans (mul_le_mul_of_nonneg_right hsum_delta_le hstar_nn)
  have hgain_opt :
      ∑ k ∈ S, quadC k * ((closedFormPartition C m S zNak γTh R kStar k) ^ 2 - minA k ^ 2) =
        slack * (quadC kStar * (2 * minA kStar + slack)) := by
    rw [← Finset.add_sum_erase S _ hkStar, closedFormPartition_self C m S zNak γTh R hkStar]
    have hrest_zero :
        ∑ k ∈ S.erase kStar,
          quadC k * ((closedFormPartition C m S zNak γTh R kStar k) ^ 2 - minA k ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [closedFormPartition_of_mem_ne C m S zNak γTh R
        (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)]
      change quadC k * (minA k ^ 2 - minA k ^ 2) = 0
      ring
    have hsplit_min :
        minA kStar + ∑ j ∈ S.erase kStar, minA j = ∑ j ∈ S, minA j :=
      Finset.add_sum_erase S minA hkStar
    have hopt_star :
        1 - ∑ j ∈ S.erase kStar, risPartitionMinAlpha C m j zNak γTh (R j) =
          minA kStar + slack := by
      change 1 - ∑ j ∈ S.erase kStar, minA j = minA kStar + (1 - ∑ j ∈ S, minA j)
      linarith
    rw [hrest_zero, add_zero, hopt_star]
    ring
  have hquad_cmp :
      ∑ k ∈ S, quadC k * α k ^ 2 ≤
        ∑ k ∈ S, quadC k * (closedFormPartition C m S zNak γTh R kStar k) ^ 2 := by
    have hdiff :
        ∑ k ∈ S, quadC k * (α k ^ 2 - minA k ^ 2) =
          ∑ k ∈ S, quadC k * α k ^ 2 - ∑ k ∈ S, quadC k * minA k ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hdiff_opt :
        ∑ k ∈ S, quadC k * ((closedFormPartition C m S zNak γTh R kStar k) ^ 2 - minA k ^ 2) =
          ∑ k ∈ S, quadC k * (closedFormPartition C m S zNak γTh R kStar k) ^ 2 -
            ∑ k ∈ S, quadC k * minA k ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  rw [sumExpectedSinr_eq_sum_base_add_quad, sumExpectedSinr_eq_sum_base_add_quad]
  exact add_le_add_right hquad_cmp _

/-- Existence of a marginal-gain maximizer `kStar ∈ S` giving a closed-form optimal partition
whenever `S` is nonempty and the minimal allocation sum is at most `1`. -/
theorem exists_closedFormPartition_maximizes_sumExpectedSinr (C : UplinkRisChannel)
    (m : Fin C.numUes) (S : Finset (Fin C.numUavs)) (hS : S.Nonempty) (zNak γTh : ℝ)
    (R : Fin C.numUavs → ℝ)
    (hpos : ∀ k ∈ S,
      0 < C.ueRisPathLoss m * C.risUavPathLoss k * (C.numRisElements : ℝ) ^ 2 * zNak)
    (hsum_le : ∑ j ∈ S, risPartitionMinAlpha C m j zNak γTh (R j) ≤ 1) :
    ∃ kStar ∈ S,
      IsRisPartitionFeasible C m S zNak γTh R
          (closedFormPartition C m S zNak γTh R kStar) ∧
        (∀ α, IsRisPartitionFeasible C m S zNak γTh R α →
          sumExpectedSinr C m S zNak α ≤
            sumExpectedSinr C m S zNak (closedFormPartition C m S zNak γTh R kStar)) := by
  let g : Fin C.numUavs → ℝ := fun k ↦
    sinrQuadCoeff C m k zNak *
      (2 * risPartitionMinAlpha C m k zNak γTh (R k) +
        (1 - ∑ j ∈ S, risPartitionMinAlpha C m j zNak γTh (R j)))
  obtain ⟨kStar, hkStar, hkStar_max⟩ := Finset.exists_max_image S g hS
  refine ⟨kStar, hkStar,
    (closedFormPartition_feasible C m S zNak γTh R hkStar hpos hsum_le).1, fun α hfeas ↦ ?_⟩
  exact closedFormPartition_maximizes_sumExpectedSinr C m S zNak γTh R hkStar hpos hkStar_max
    hfeas

/-- Under uniform direct path-loss, RIS-UAV path-loss, and interference power across `S`
(with `0 ≤ γTh`), the most reliable UAV `kStar ∈ S` (`∀ k ∈ S, R k ≤ R kStar`) maximizes the
vertex marginal gain $k \mapsto d_k (2 m_k + \Delta)$. -/
theorem vertexMarginalGain_le_of_uniform (C : UplinkRisChannel) (m : Fin C.numUes)
    (S : Finset (Fin C.numUavs)) (zNak γTh : ℝ) (R : Fin C.numUavs → ℝ)
    {kStar : Fin C.numUavs} (hkStar : kStar ∈ S) (hγ : 0 ≤ γTh)
    (hpos : ∀ k ∈ S,
      0 < C.ueRisPathLoss m * C.risUavPathLoss k * (C.numRisElements : ℝ) ^ 2 * zNak)
    (hdirect : ∀ k ∈ S, C.directPathLoss m k = C.directPathLoss m kStar)
    (hris : ∀ k ∈ S, C.risUavPathLoss k = C.risUavPathLoss kStar)
    (hintf : ∀ k ∈ S, interferencePower C m k = interferencePower C m kStar)
    (hR_max : ∀ k ∈ S, R k ≤ R kStar) :
    ∀ k ∈ S,
      sinrQuadCoeff C m k zNak *
          (2 * risPartitionMinAlpha C m k zNak γTh (R k) +
            (1 - ∑ j ∈ S, risPartitionMinAlpha C m j zNak γTh (R j))) ≤
        sinrQuadCoeff C m kStar zNak *
          (2 * risPartitionMinAlpha C m kStar zNak γTh (R kStar) +
            (1 - ∑ j ∈ S, risPartitionMinAlpha C m j zNak γTh (R j))) := by
  intro k hk
  obtain ⟨hm_pos, hk_pos, hN_pos, hz_pos⟩ :=
    pos_parts_of_risGain_prod_pos C m kStar (hpos kStar hkStar)
  have hd_eq : sinrQuadCoeff C m k zNak = sinrQuadCoeff C m kStar zNak := by
    rw [sinrQuadCoeff_def, sinrQuadCoeff_def, hris k hk, hintf k hk]
  have hd_nn : 0 ≤ sinrQuadCoeff C m kStar zNak :=
    sinrQuadCoeff_nonneg C m kStar hz_pos.le
  have hm_le :
      risPartitionMinAlpha C m k zNak γTh (R k) ≤
        risPartitionMinAlpha C m kStar zNak γTh (R kStar) := by
    rw [risPartitionMinAlpha_def, risPartitionMinAlpha_def, hdirect k hk, hris k hk, hintf k hk]
    refine Real.sqrt_le_sqrt ?_
    have hp := C.transmitPower_pos
    have hNR : (0 : ℝ) < C.numRisElements := Nat.cast_pos.mpr hN_pos
    have hB :
        0 < C.transmitPower * C.ueRisPathLoss m * C.risUavPathLoss kStar *
          (C.numRisElements : ℝ) ^ 2 * zNak := by positivity
    refine div_le_div_of_nonneg_right ?_ hB.le
    refine sub_le_sub_right ?_ _
    refine mul_le_mul_of_nonneg_right ?_ (interferencePlusNoise_pos C m kStar).le
    exact mul_le_mul_of_nonneg_right (hR_max k hk) hγ
  rw [hd_eq]
  refine mul_le_mul_of_nonneg_left ?_ hd_nn
  linarith

/-- **Symmetric-channel optimality of Proposition 2 (`\eqref{closed}`)**:
when all selected UAVs in `S` share common direct path-loss, RIS-UAV path-loss, and interference
power (with `0 ≤ γTh`), choosing $k^* = \arg\max_{k \in S} \mathcal{R}_k$ in
`closedFormPartition` maximizes `sumExpectedSinr` over all feasible partitions `α`. -/
theorem closedFormPartition_mostReliable_maximizes_of_uniform (C : UplinkRisChannel)
    (m : Fin C.numUes) (S : Finset (Fin C.numUavs)) (zNak γTh : ℝ) (R : Fin C.numUavs → ℝ)
    {kStar : Fin C.numUavs} (hkStar : kStar ∈ S) (hγ : 0 ≤ γTh)
    (hpos : ∀ k ∈ S,
      0 < C.ueRisPathLoss m * C.risUavPathLoss k * (C.numRisElements : ℝ) ^ 2 * zNak)
    (hdirect : ∀ k ∈ S, C.directPathLoss m k = C.directPathLoss m kStar)
    (hris : ∀ k ∈ S, C.risUavPathLoss k = C.risUavPathLoss kStar)
    (hintf : ∀ k ∈ S, interferencePower C m k = interferencePower C m kStar)
    (hR_max : ∀ k ∈ S, R k ≤ R kStar)
    {α : Fin C.numUavs → ℝ} (hfeas : IsRisPartitionFeasible C m S zNak γTh R α) :
    sumExpectedSinr C m S zNak α ≤
      sumExpectedSinr C m S zNak (closedFormPartition C m S zNak γTh R kStar) :=
  closedFormPartition_maximizes_sumExpectedSinr C m S zNak γTh R hkStar hpos
    (vertexMarginalGain_le_of_uniform C m S zNak γTh R hkStar hγ hpos hdirect hris hintf hR_max)
    hfeas

/-- **Single-link (`|S| = 1`) optimality for the `\eqref{RISp}` spectral objective**:
when `S = {kStar}` is a singleton, `closedFormPartition` assigns the full RIS budget
$\alpha^*_{k^*} = 1$ to `kStar` and therefore maximizes
$\lambda_2(\mathbf{L}'(\boldsymbol{\alpha}))$ (`risPartitionObjective`) over all feasible
partitions `α` (whereas for `|S| ≥ 2`, maximizing `sumExpectedSinr` can strictly fail to maximize
`risPartitionObjective`; see `Errata.lean`). -/
theorem closedFormPartition_singleton_maximizes_risPartitionObjective (C : UplinkRisChannel)
    (N_base : ElectricalNetwork.ResistorNetwork (Fin C.numUes ⊕ Fin C.numUavs))
    (m : Fin C.numUes) (kStar : Fin C.numUavs) {zNak : ℝ} (hz : 0 ≤ zNak) (γTh : ℝ)
    (R : Fin C.numUavs → ℝ) {α : Fin C.numUavs → ℝ}
    (hfeas : IsRisPartitionFeasible C m {kStar} zNak γTh R α) :
    risPartitionObjective C N_base m {kStar} hz α ≤
      risPartitionObjective C N_base m {kStar} hz
        (closedFormPartition C m {kStar} zNak γTh R kStar) := by
  refine risPartitionObjective_mono C N_base m {kStar} hz
    (fun k hk ↦ (hfeas.1 k hk).1) fun k hk ↦ ?_
  have hk_eq : k = kStar := Finset.mem_singleton.mp hk
  subst hk_eq
  rw [closedFormPartition_self C m {k} zNak γTh R (Finset.mem_singleton_self k),
    Finset.erase_singleton, Finset.sum_empty, sub_zero]
  exact (hfeas.1 k hk).2.1

/-! ### 4. Concrete Active-Regime Witness on `sampleChannel` -/

/-- Non-degenerate active-regime witness on `sampleChannel`: selecting UAVs `{0, 1}` for UE `0`
with `zNak = 1 / 2`, `γTh = 1`, and reliabilities `1, 2, 0` makes UAV `1` the unique most reliable
UAV, yields feasible `closedFormPartition`, achieves exact SINR equality for UAV `0`, and
maximizes `sumExpectedSinr` over all feasible allocations. -/
theorem sampleChannel_closedFormPartition_optimal :
    let ue0 : Fin sampleChannel.numUes := ⟨0, by simp⟩
    let uav0 : Fin sampleChannel.numUavs := ⟨0, by simp⟩
    let uav1 : Fin sampleChannel.numUavs := ⟨1, by simp⟩
    let S : Finset (Fin sampleChannel.numUavs) := {uav0, uav1}
    let R : Fin sampleChannel.numUavs → ℝ :=
      fun k ↦ if k = uav0 then 1 else if k = uav1 then 2 else 0
    let opt := closedFormPartition sampleChannel ue0 S (1 / 2) 1 R uav1
    IsRisPartitionFeasible sampleChannel ue0 S (1 / 2) 1 R opt ∧
      ∑ k ∈ S, opt k = 1 ∧
      expectedSinr sampleChannel ue0 uav0 (1 / 2) (opt uav0) = R uav0 * 1 ∧
      ∀ α, IsRisPartitionFeasible sampleChannel ue0 S (1 / 2) 1 R α →
        sumExpectedSinr sampleChannel ue0 S (1 / 2) α ≤
          sumExpectedSinr sampleChannel ue0 S (1 / 2) opt := by
  intro ue0 uav0 uav1 S R opt
  have hkStar : uav1 ∈ S := Finset.mem_insert_of_mem (Finset.mem_singleton_self uav1)
  have hne01 : uav0 ≠ uav1 := by simp [uav0, uav1]
  have hue : sampleChannel.ueRisPathLoss ue0 = 1 / 10 :=
    sampleChannel_ueRisPathLoss ⟨0, by decide⟩
  have hris_val : ∀ k : Fin sampleChannel.numUavs, sampleChannel.risUavPathLoss k = 1 / 10 :=
    fun k ↦ sampleChannel_risUavPathLoss ⟨k.1, by simpa using k.2⟩
  have hdir_val :
      ∀ k : Fin sampleChannel.numUavs, sampleChannel.directPathLoss ue0 k = 1 / 100 :=
    fun k ↦ sampleChannel_directPathLoss ⟨0, by decide⟩ ⟨k.1, by simpa using k.2⟩
  have hpos :
      ∀ k ∈ S,
        0 < sampleChannel.ueRisPathLoss ue0 * sampleChannel.risUavPathLoss k *
          (sampleChannel.numRisElements : ℝ) ^ 2 * (1 / 2 : ℝ) := by
    intro k _
    rw [hue, hris_val k, sampleChannel_numRisElements]
    norm_num
  have hintf :
      ∀ k : Fin sampleChannel.numUavs, interferencePower sampleChannel ue0 k = 1 / 500 :=
    fun k ↦ by
      rw [interferencePower_def]
      let ue1 : Fin sampleChannel.numUes := ⟨1, by simp⟩
      have huniv : (Finset.univ : Finset (Fin sampleChannel.numUes)) = {ue0, ue1} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
          Fin.ext_iff, ue0, ue1]
        have hx : x.1 < 2 := by simpa using x.2
        omega
      have hue01 : ue0 ≠ ue1 := by simp [ue0, ue1]
      rw [huniv, Finset.sum_pair hue01]
      have hd1 : sampleChannel.directPathLoss ue1 k = 1 / 100 :=
        sampleChannel_directPathLoss ⟨1, by decide⟩ ⟨k.1, by simpa using k.2⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hue01.symm), sampleChannel_transmitPower, hd1]
      norm_num
  have hR0 : R uav0 = 1 := by
    dsimp only [R]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hR1 : R uav1 = 2 := by
    dsimp only [R]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne01.symm),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hmin0_lt : risPartitionMinAlpha sampleChannel ue0 uav0 (1 / 2) 1 (R uav0) < 1 / 2 := by
    rw [risPartitionMinAlpha_def, hintf uav0, hdir_val uav0, hue, hris_val uav0,
      sampleChannel_transmitPower, sampleChannel_noisePower, sampleChannel_numRisElements, hR0,
      Real.sqrt_lt' (by norm_num)]
    norm_num
  have hmin1_lt : risPartitionMinAlpha sampleChannel ue0 uav1 (1 / 2) 1 (R uav1) < 1 / 2 := by
    rw [risPartitionMinAlpha_def, hintf uav1, hdir_val uav1, hue, hris_val uav1,
      sampleChannel_transmitPower, sampleChannel_noisePower, sampleChannel_numRisElements, hR1,
      Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsum_le : ∑ j ∈ S, risPartitionMinAlpha sampleChannel ue0 j (1 / 2) 1 (R j) ≤ 1 := by
    have hS_eq : S = {uav0, uav1} := rfl
    rw [hS_eq, Finset.sum_pair hne01]
    linarith
  have hfeas_sum :=
    closedFormPartition_feasible sampleChannel ue0 S (1 / 2) 1 R hkStar hpos hsum_le
  have hact0 :
      sampleChannel.transmitPower * sampleChannel.directPathLoss ue0 uav0 ≤
        R uav0 * 1 * (interferencePower sampleChannel ue0 uav0 + sampleChannel.noisePower) := by
    rw [hintf uav0, hdir_val uav0, sampleChannel_transmitPower, sampleChannel_noisePower, hR0]
    norm_num
  have hopt0 : opt uav0 = risPartitionMinAlpha sampleChannel ue0 uav0 (1 / 2) 1 (R uav0) :=
    closedFormPartition_of_mem_ne sampleChannel ue0 S (1 / 2) 1 R
      (Finset.mem_insert_self uav0 {uav1}) hne01
  have heq0 : expectedSinr sampleChannel ue0 uav0 (1 / 2) (opt uav0) = R uav0 * 1 := by
    rw [hopt0]
    exact expectedSinr_at_risPartitionMinAlpha sampleChannel ue0 uav0 1 (R uav0)
      (by rw [hue]; norm_num) (by rw [hris_val uav0]; norm_num)
      (by rw [sampleChannel_numRisElements]; decide) (by norm_num) hact0
  refine ⟨hfeas_sum.1, hfeas_sum.2, heq0, fun α hα ↦ ?_⟩
  exact closedFormPartition_mostReliable_maximizes_of_uniform sampleChannel ue0 S (1 / 2) 1 R
    hkStar (by norm_num) hpos
    (fun k _ ↦ by rw [hdir_val k, hdir_val uav1])
    (fun k _ ↦ by rw [hris_val k, hris_val uav1])
    (fun k _ ↦ by rw [hintf k, hintf uav1])
    (fun k hk ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · rw [hR0, hR1]; norm_num
      · exact le_rfl)
    hα

end Papers.arxiv_2606_11523
