module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lusine Poghosyan, Anna Manucharyan,
   Mikayel Aramyan, Naira Hovakimyan, and Tigran Bakaryan, "Distributed MPC For Coordinated
   Path-Following", arXiv:2603.24748 (v1, DistributedMPCForCoordinated.tex),
   https://arxiv.org/abs/2603.24748v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2603_24748.SpectralContraction

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Closed-Loop Exponential Convergence and Constrained Feasibility of Distributed MPC

This module formalizes Section 3 (`\subsection{Unconstrained Case}` and `\subsection{Original
Problem}`) of `DistributedMPCForCoordinated.tex`
(`arXiv:2603.24748v1`), establishing:

1. **Consensus mode (`λ₀ = 0`) decomposition**: `(Q₀^h)^k = P + q^k F` with `q = 1 - h b^h ∈ (0, 1)`
   and vanishing bottom row of `P`, yielding exponential decay of the consensus rate mode
   `\dot{\bar{\delta}}_{1,1}^k`.
2. **Disagreement-mode bound (`\eqref{eq:disagreement_mode_bound}`) and Lemma 2**:
uniform-in-time pairwise disagreement bound
   `|\delta_{i,1}^\ell - \delta_{j,1}^\ell| \le`
   `S_1^h \max\{\|\Delta^0\|_\infty, \|\dot{\Delta}^0\|_\infty\} + S_2^h d` (for all `ℓ : ℕ`).
3. **Theorem 1**: exponential synchronization and pace-keeping
   convergence of the unconstrained `K = 1` DMPC scheme under Assumptions 1–2 (`\ref{ass:graph}`
   and `\ref{ass:tracking}`).
4. **Theorem 2**: recursive feasibility of the rate and control
   constraints (`Problem \ref{Discrete}`), equivalence of the constrained and unconstrained
   minimizers, and exponential convergence for sufficiently small step `h > 0`, initial conditions,
   and path-following disturbance amplitude `d > 0`.
5. **Non-vacuity on `pathGraphThree` (`P₃`)**: explicit joint instantiation of all hypotheses of
   `theorem_main` on a concrete non-regular connected graph with nontrivial states and disturbances.

## Main declarations

- `consensusProj`, `consensusDecay`, `modeMatrix_zero_pow_eq`, `consensusProj_row_one`.
- `modalState_nonzero_norm_le` (`\eqref{eq:disagreement_mode_bound}`).
- `uniform_delta_difference_bound` (Lemma 2).
- `theorem_unconstraint` (Theorem 1).
- `constrained_mpcCost_le_of_unconstrained_admissible` (`Problem \ref{Discrete}`).
- `theorem_main` (Theorem 2).
- `pathGraphThree_joint_hypotheses_nonvacuous`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_24748

open Finset Filter Matrix SimpleGraph
open scoped Matrix.Norms.Operator Topology

/-! ### 1. Consensus Mode (`λ₀ = 0`) Spectral Decomposition -/

section ConsensusMode

/-- Spectral projection `P = (1 - q)⁻¹ (Q₀^h - q I)` onto the `1`-eigenspace of the consensus
mode matrix `Q₀^h` (`λ₀ = 0`), with identically zero second row. -/
noncomputable def consensusProj (w₁ w₂ w₃ h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦
    if r = 0 then
      if c = 0 then 1 else (h - (h ^ 2 / 2) * gainB w₁ w₂ w₃ h) / (h * gainB w₁ w₂ w₃ h)
    else 0

/-- Complementary spectral projection `F = (1 - q)⁻¹ (I - Q₀^h)` onto the `q`-eigenspace of
`Q₀^h` (`q = 1 - h b^h`). -/
noncomputable def consensusDecay (w₁ w₂ w₃ h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦
    if r = 0 then
      if c = 0 then 0 else -(h - (h ^ 2 / 2) * gainB w₁ w₂ w₃ h) / (h * gainB w₁ w₂ w₃ h)
    else
      if c = 0 then 0 else 1

/-- Exact identity `1 - h b^h = (w₃ - (w₁ h⁴)/4) / quadDenom w₁ w₂ w₃ h`. -/
theorem one_sub_h_mul_gainB_eq_div {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) (h : ℝ) :
    1 - h * gainB w₁ w₂ w₃ h =
      (w₃ - w₁ * (h ^ 4 / 4)) / quadDenom w₁ w₂ w₃ h := by
  have hden := (quadDenom_pos hw₁ hw₂ hw₃ h).ne'
  rw [gainB_def]
  simp only [quadDenom_def] at hden ⊢
  field_simp [hden]
  ring

/-- When `w₁, w₂, w₃ > 0`, `h > 0`, and `w₁ h⁴ < 4 w₃`, the consensus eigenvalue
`q = 1 - h b^h` satisfies `0 < q < 1`. -/
theorem one_sub_h_mul_gainB_mem_Ioo {w₁ w₂ w₃ h : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) (hh0 : 0 < h) (hh4 : w₁ * h ^ 4 < 4 * w₃) :
    0 < 1 - h * gainB w₁ w₂ w₃ h ∧ 1 - h * gainB w₁ w₂ w₃ h < 1 := by
  refine ⟨?_, ?_⟩
  · rw [one_sub_h_mul_gainB_eq_div hw₁ hw₂ hw₃]
    exact div_pos (by linarith) (quadDenom_pos hw₁ hw₂ hw₃ h)
  · have hb := gainB_pos hw₁ hw₂ hw₃ hh0
    have : 0 < h * gainB w₁ w₂ w₃ h := mul_pos hh0 hb
    linarith

/-- The second row of `consensusProj w₁ w₂ w₃ h` is identically zero. -/
theorem consensusProj_row_one (w₁ w₂ w₃ h : ℝ) (c : Fin 2) :
    consensusProj w₁ w₂ w₃ h 1 c = 0 := by
  simp [consensusProj]

/-- Resolution of the identity `P + F = I` for the consensus mode. -/
theorem consensusProj_add_consensusDecay (w₁ w₂ w₃ h : ℝ) :
    consensusProj w₁ w₂ w₃ h + consensusDecay w₁ w₂ w₃ h = 1 := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [consensusProj, consensusDecay]; ring

/-- Idempotence `P * P = P`. -/
theorem consensusProj_mul_consensusProj (w₁ w₂ w₃ h : ℝ) :
    consensusProj w₁ w₂ w₃ h * consensusProj w₁ w₂ w₃ h = consensusProj w₁ w₂ w₃ h := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [consensusProj, Matrix.mul_apply]

/-- Orthogonality `P * F = 0`. -/
theorem consensusProj_mul_consensusDecay (w₁ w₂ w₃ h : ℝ) :
    consensusProj w₁ w₂ w₃ h * consensusDecay w₁ w₂ w₃ h = 0 := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [consensusProj, consensusDecay, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Orthogonality `F * P = 0`. -/
theorem consensusDecay_mul_consensusProj (w₁ w₂ w₃ h : ℝ) :
    consensusDecay w₁ w₂ w₃ h * consensusProj w₁ w₂ w₃ h = 0 := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [consensusProj, consensusDecay, Matrix.mul_apply]

/-- Idempotence `F * F = F` of the complementary consensus spectral projector. -/
theorem consensusDecay_mul_consensusDecay (w₁ w₂ w₃ h : ℝ) :
    consensusDecay w₁ w₂ w₃ h * consensusDecay w₁ w₂ w₃ h = consensusDecay w₁ w₂ w₃ h := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [consensusDecay, Matrix.mul_apply, Fin.sum_univ_two]

/-- Spectral decomposition `Q₀^h = P + (1 - h b^h) • F` when `h * b^h ≠ 0`. -/
theorem modeMatrix_zero_eq {w₁ w₂ w₃ h : ℝ} (hhb : h * gainB w₁ w₂ w₃ h ≠ 0) :
    modeMatrix w₁ w₂ w₃ 0 h =
      consensusProj w₁ w₂ w₃ h + (1 - h * gainB w₁ w₂ w₃ h) • consensusDecay w₁ w₂ w₃ h := by
  have hh0 : h ≠ 0 := left_ne_zero_of_mul hhb
  have hb0 : gainB w₁ w₂ w₃ h ≠ 0 := right_ne_zero_of_mul hhb
  ext r c
  fin_cases r <;> fin_cases c
  · simp [modeMatrix_apply_zero_zero, consensusProj, consensusDecay]
  · simp [modeMatrix_apply_zero_one, consensusProj, consensusDecay]
    field_simp [hh0, hb0]
    ring
  · simp [modeMatrix_apply_one_zero, consensusProj, consensusDecay]
  · simp [modeMatrix_apply_one_one, consensusProj, consensusDecay]

/-- **Consensus mode power decomposition (`\eqref{eq:Q_power_decomp_thm_refined}`)**:
For all `k : ℕ`, `(Q₀^h)^k = P + q^k F` where `q = 1 - h b^h`. -/
theorem modeMatrix_zero_pow_eq {w₁ w₂ w₃ h : ℝ} (hhb : h * gainB w₁ w₂ w₃ h ≠ 0) (k : ℕ) :
    modeMatrix w₁ w₂ w₃ 0 h ^ k =
      consensusProj w₁ w₂ w₃ h +
        (1 - h * gainB w₁ w₂ w₃ h) ^ k • consensusDecay w₁ w₂ w₃ h := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, one_smul, consensusProj_add_consensusDecay]
  | succ k ih =>
    rw [pow_succ, ih, modeMatrix_zero_eq hhb, add_mul, mul_add, mul_add,
      consensusProj_mul_consensusProj, mul_smul_comm, consensusProj_mul_consensusDecay,
      smul_zero, smul_mul_assoc, consensusDecay_mul_consensusProj, smul_zero,
      mul_smul_comm, smul_mul_assoc, consensusDecay_mul_consensusDecay,
      smul_smul, ← pow_succ']
    abel

end ConsensusMode

/-! ### 2. Geometric Convolution and Norm Helper Lemmas -/

section Helpers

private lemma geom_sum_rpow_le {q e r : ℝ}
    (hq0 : 0 ≤ q) (hqr : q ≤ r) (he0 : 0 < e) (her : e < r) (k : ℕ) :
    ∑ m ∈ Finset.range k, q ^ (k - 1 - m) * e ^ (m + 1) ≤ (e / (r - e)) * r ^ k := by
  have hr0 : 0 < r := lt_trans he0 her
  have hterm : ∀ m ∈ Finset.range k,
      q ^ (k - 1 - m) * e ^ (m + 1) ≤ r ^ k * (e / r) * (e / r) ^ m := by
    intro m hm
    have hm_lt : m < k := Finset.mem_range.mp hm
    have hq_pow : q ^ (k - 1 - m) ≤ r ^ (k - 1 - m) := pow_le_pow_left₀ hq0 hqr _
    have hexp : k - 1 - m + (m + 1) = k := by omega
    have hr_split : r ^ (k - 1 - m) * e ^ (m + 1) = r ^ k * (e / r) * (e / r) ^ m := by
      calc r ^ (k - 1 - m) * e ^ (m + 1)
          = r ^ (k - 1 - m) * (r ^ (m + 1) * (e / r) ^ (m + 1)) := by
              rw [div_pow, mul_div_cancel₀ _ (pow_pos hr0 (m + 1)).ne']
        _ = (r ^ (k - 1 - m) * r ^ (m + 1)) * (e / r) ^ (m + 1) := by ring
        _ = r ^ (k - 1 - m + (m + 1)) * (e / r) ^ (m + 1) := by rw [← pow_add]
        _ = r ^ k * (e / r) * (e / r) ^ m := by rw [hexp, pow_succ']; ring
    calc q ^ (k - 1 - m) * e ^ (m + 1)
        ≤ r ^ (k - 1 - m) * e ^ (m + 1) :=
          mul_le_mul_of_nonneg_right hq_pow (pow_nonneg he0.le _)
      _ = r ^ k * (e / r) * (e / r) ^ m := hr_split
  calc ∑ m ∈ Finset.range k, q ^ (k - 1 - m) * e ^ (m + 1)
      ≤ ∑ m ∈ Finset.range k, r ^ k * (e / r) * (e / r) ^ m := Finset.sum_le_sum hterm
    _ = r ^ k * (e / r) * ∑ m ∈ Finset.range k, (e / r) ^ m := by rw [← Finset.mul_sum]
    _ ≤ r ^ k * (e / r) * (1 / (1 - e / r)) := by
        have hρ0 : 0 ≤ e / r := div_nonneg he0.le hr0.le
        have hρ1 : e / r < 1 := (div_lt_one hr0).mpr her
        have hsum_le : ∑ m ∈ Finset.range k, (e / r) ^ m ≤ 1 / (1 - e / r) := by
          rw [geom_sum_eq hρ1.ne]
          have hneg : ((e / r) ^ k - 1) / (e / r - 1) = (1 - (e / r) ^ k) / (1 - e / r) := by
            rw [← neg_div_neg_eq]
            ring
          rw [hneg]
          refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hρ1.le)
          linarith [pow_nonneg hρ0 k]
        exact mul_le_mul_of_nonneg_left hsum_le
          (mul_nonneg (pow_nonneg hr0.le k) hρ0)
    _ = (e / (r - e)) * r ^ k := by
        have hsub : r - e ≠ 0 := by linarith
        have hsub1 : 1 - e / r ≠ 0 := by
          have : e / r < 1 := (div_lt_one hr0).mpr her
          linarith
        field_simp [hr0.ne', hsub, hsub1]

private lemma sum_abs_row_le_linfty_opNorm {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    ∑ j : Fin N, |M i j| ≤ ‖M‖ := by
  have h1 : (∑ j : Fin N, ‖M i j‖₊) ≤ Finset.univ.sup fun r ↦ ∑ j : Fin N, ‖M r j‖₊ :=
    Finset.le_sup (f := fun r : Fin N ↦ ∑ j : Fin N, ‖M r j‖₊) (Finset.mem_univ i)
  have h2 : ((∑ j : Fin N, ‖M i j‖₊ : NNReal) : ℝ) ≤
      ((Finset.univ.sup fun r ↦ ∑ j : Fin N, ‖M r j‖₊ : NNReal) : ℝ) :=
    NNReal.coe_le_coe.mpr h1
  simpa [Matrix.linfty_opNorm_def, Real.norm_eq_abs] using h2

private lemma modalState_zero_norm_le {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (w₁ w₂ w₃ h : ℝ) (δ0 dδ0 : Fin N → ℝ) (α : ℕ → Fin N → ℝ) (s : Fin N) :
    ‖modalState G w₁ w₂ w₃ h δ0 dδ0 α 0 s‖ ≤
      ‖randomWalkEigenmatrixInv G‖ * max ‖δ0‖ ‖dδ0‖ := by
  have hnonneg : 0 ≤ ‖randomWalkEigenmatrixInv G‖ * max ‖δ0‖ ‖dδ0‖ :=
    mul_nonneg (norm_nonneg _) (le_trans (norm_nonneg _) (le_max_left _ _))
  refine (pi_norm_le_iff_of_nonneg hnonneg).mpr fun r ↦ ?_
  fin_cases r
  · simp only [Fin.zero_eta, modalState_apply_zero, modalDelta_def, unconstrainedDelta_zero]
    calc ‖(randomWalkEigenmatrixInv G *ᵥ δ0) s‖
        ≤ ‖randomWalkEigenmatrixInv G *ᵥ δ0‖ := norm_le_pi_norm _ s
      _ ≤ ‖randomWalkEigenmatrixInv G‖ * ‖δ0‖ := Matrix.linfty_opNorm_mulVec _ _
      _ ≤ ‖randomWalkEigenmatrixInv G‖ * max ‖δ0‖ ‖dδ0‖ :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)
  · simp only [Fin.mk_one, modalState_apply_one, modalRateDelta_def, unconstrainedRateDelta_zero]
    calc ‖(randomWalkEigenmatrixInv G *ᵥ dδ0) s‖
        ≤ ‖randomWalkEigenmatrixInv G *ᵥ dδ0‖ := norm_le_pi_norm _ s
      _ ≤ ‖randomWalkEigenmatrixInv G‖ * ‖dδ0‖ := Matrix.linfty_opNorm_mulVec _ _
      _ ≤ ‖randomWalkEigenmatrixInv G‖ * max ‖δ0‖ ‖dδ0‖ :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)

private lemma abs_modalAlpha_le {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {α : ℕ → Fin N → ℝ} {d ν h : ℝ}
    (hα : ∀ (k : ℕ) (i : Fin N), |α k i| ≤ d * Real.exp (-ν * (k : ℝ) * h))
    (k : ℕ) (s : Fin N) :
    |modalAlpha G α k s| ≤ ‖randomWalkEigenmatrixInv G‖ * d * Real.exp (-ν * (k : ℝ) * h) := by
  have hd_nonneg : 0 ≤ d * Real.exp (-ν * (k : ℝ) * h) :=
    le_trans (abs_nonneg _) (hα k s)
  have hα_norm : ‖α k‖ ≤ d * Real.exp (-ν * (k : ℝ) * h) :=
    (pi_norm_le_iff_of_nonneg hd_nonneg).mpr fun i ↦ by simpa [Real.norm_eq_abs] using hα k i
  calc |modalAlpha G α k s|
      = ‖(randomWalkEigenmatrixInv G *ᵥ α k) s‖ := by simp [modalAlpha_def, Real.norm_eq_abs]
    _ ≤ ‖randomWalkEigenmatrixInv G *ᵥ α k‖ := norm_le_pi_norm _ s
    _ ≤ ‖randomWalkEigenmatrixInv G‖ * ‖α k‖ := Matrix.linfty_opNorm_mulVec _ _
    _ ≤ ‖randomWalkEigenmatrixInv G‖ * (d * Real.exp (-ν * (k : ℝ) * h)) :=
        mul_le_mul_of_nonneg_left hα_norm (norm_nonneg _)
    _ = ‖randomWalkEigenmatrixInv G‖ * d * Real.exp (-ν * (k : ℝ) * h) := by ring

private lemma disturbanceVec_norm_pos {w₁ w₂ w₃ h : ℝ} :
    0 < ‖disturbanceVec w₁ w₂ w₃ h‖ + 1 := by
  linarith [norm_nonneg (disturbanceVec w₁ w₂ w₃ h)]

end Helpers

/-! ### 3. Disagreement-Mode Bound, Lemma 2, and Theorem 1 -/

section UnconstrainedConvergence

/-- **Disagreement-mode bound (`\eqref{eq:disagreement_mode_bound}`)**:
For any connected graph `G` on `Fin N` (`2 ≤ N`) and step `h > 0` satisfying `w₁ h⁴ < 4 w₃`,
there exist `r_h ∈ (0, 1)` (with `e^{-ν h} < r_h` and `1 - h b^h < r_h`) and constants
`A₁ > 0`, `A₂ > 0` independent of `(δ0, dδ0, d, k, s)` such that every non-consensus mode
`s.val ≠ 0` satisfies
`‖x_s^k‖_∞ ≤ (A₁ max{‖Δ^0‖_∞, ‖Δ̇^0‖_∞} + A₂ d) r_h^k`. -/
theorem modalState_nonzero_norm_le {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hN : 2 ≤ N) (hG : G.Connected) {w₁ w₂ w₃ ν h : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃)
    (hν : 0 < ν) (hh0 : 0 < h) (hh4 : w₁ * h ^ 4 < 4 * w₃) :
    ∃ r_h : ℝ, 0 < r_h ∧ r_h < 1 ∧
      Real.exp (-ν * h) < r_h ∧ 1 - h * gainB w₁ w₂ w₃ h < r_h ∧
      ∃ A₁ > 0, ∃ A₂ > 0,
        ∀ (δ0 dδ0 : Fin N → ℝ) (α : ℕ → Fin N → ℝ) (d : ℝ), 0 < d →
          (∀ (k : ℕ) (i : Fin N), |α k i| ≤ d * Real.exp (-ν * (k : ℝ) * h)) →
          ∀ (s : Fin N), s.val ≠ 0 → ∀ k : ℕ,
            ‖modalState G w₁ w₂ w₃ h δ0 dδ0 α k s‖ ≤
              (A₁ * max ‖δ0‖ ‖dδ0‖ + A₂ * d) * r_h ^ k := by
  let nonZeroModes : Finset (Fin N) := Finset.univ.filter fun s : Fin N ↦ s.val ≠ 0
  have hne : nonZeroModes.Nonempty := by
    refine ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp
  let ρMax : ℝ := nonZeroModes.sup' hne fun s ↦
    mat2SpectralRadius (modeMatrix w₁ w₂ w₃ (randomWalkEigenvalues G s) h)
  have hρMax_nonneg : 0 ≤ ρMax := by
    obtain ⟨s₀, hs₀⟩ := hne
    exact le_trans (mat2SpectralRadius_nonneg _)
      (Finset.le_sup'
        (fun s ↦ mat2SpectralRadius (modeMatrix w₁ w₂ w₃ (randomWalkEigenvalues G s) h)) hs₀)
  have hρMax_lt_one : ρMax < 1 := by
    rw [Finset.sup'_lt_iff]
    intro s hs
    have hs_ne : s.val ≠ 0 := (Finset.mem_filter.mp hs).2
    exact modeMatrix_spectralRadius_lt_one hw₁ hw₂ hw₃
      (randomWalkEigenvalues_pos_of_ne_zero G hN hG hs_ne)
      (randomWalkEigenvalues_le_two G s) hh0 hh4
  have hexp_lt_one : Real.exp (-ν * h) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith)
  have hq_mem := one_sub_h_mul_gainB_mem_Ioo hw₁ hw₂ hw₃ hh0 hh4
  let m₀ : ℝ := max ρMax (max (Real.exp (-ν * h)) (1 - h * gainB w₁ w₂ w₃ h))
  have hm₀_nonneg : 0 ≤ m₀ := le_trans hρMax_nonneg (le_max_left _ _)
  have hm₀_lt_one : m₀ < 1 :=
    max_lt hρMax_lt_one (max_lt hexp_lt_one hq_mem.2)
  let r_h : ℝ := (m₀ + 1) / 2
  have hr_pos : 0 < r_h := by dsimp only [r_h]; linarith
  have hr_lt_one : r_h < 1 := by dsimp only [r_h]; linarith
  have hm₀_lt_r : m₀ < r_h := by dsimp only [r_h]; linarith
  have hρMax_lt_r : ρMax < r_h := lt_of_le_of_lt (le_max_left _ _) hm₀_lt_r
  have hexp_lt_r : Real.exp (-ν * h) < r_h :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hm₀_lt_r
  have hq_lt_r : 1 - h * gainB w₁ w₂ w₃ h < r_h :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hm₀_lt_r
  have hspec_r : ∀ s : Fin N, s.val ≠ 0 →
      mat2SpectralRadius (modeMatrix w₁ w₂ w₃ (randomWalkEigenvalues G s) h) < r_h := by
    intro s hs
    have hmem : s ∈ nonZeroModes := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩
    exact lt_of_le_of_lt
      (Finset.le_sup'
        (fun s' ↦ mat2SpectralRadius (modeMatrix w₁ w₂ w₃ (randomWalkEigenvalues G s') h)) hmem)
      hρMax_lt_r
  obtain ⟨C, hC_pos, hC_pow⟩ :=
    exists_uniform_const_modeMatrix_pow_le G w₁ w₂ w₃ h r_h hr_pos hspec_r
  have hVinv_pos := linfty_opNorm_randomWalkEigenmatrixInv_pos G hN hG
  let A₁ : ℝ := C * ‖randomWalkEigenmatrixInv G‖
  let A₂ : ℝ := C * (‖disturbanceVec w₁ w₂ w₃ h‖ + 1) * ‖randomWalkEigenmatrixInv G‖ *
    (Real.exp (-ν * h) / (r_h - Real.exp (-ν * h)))
  have hA₁_pos : 0 < A₁ := mul_pos hC_pos hVinv_pos
  have hA₂_pos : 0 < A₂ := by
    refine mul_pos (mul_pos (mul_pos hC_pos disturbanceVec_norm_pos) hVinv_pos) ?_
    exact div_pos (Real.exp_pos _) (by linarith)
  refine ⟨r_h, hr_pos, hr_lt_one, hexp_lt_r, hq_lt_r, A₁, hA₁_pos, A₂, hA₂_pos, ?_⟩
  intro δ0 dδ0 α d hd hα s hs k
  rw [modalState_eq_pow_add_sum G hN hG]
  let Q := modeMatrix w₁ w₂ w₃ (randomWalkEigenvalues G s) h
  let B := disturbanceVec w₁ w₂ w₃ h
  have hterm0 : ‖(Q ^ k) *ᵥ modalState G w₁ w₂ w₃ h δ0 dδ0 α 0 s‖ ≤
      A₁ * max ‖δ0‖ ‖dδ0‖ * r_h ^ k := by
    calc ‖(Q ^ k) *ᵥ modalState G w₁ w₂ w₃ h δ0 dδ0 α 0 s‖
        ≤ ‖Q ^ k‖ * ‖modalState G w₁ w₂ w₃ h δ0 dδ0 α 0 s‖ :=
          Matrix.linfty_opNorm_mulVec _ _
      _ ≤ (C * r_h ^ k) * (‖randomWalkEigenmatrixInv G‖ * max ‖δ0‖ ‖dδ0‖) :=
          mul_le_mul (hC_pow s hs k) (modalState_zero_norm_le G w₁ w₂ w₃ h δ0 dδ0 α s)
            (norm_nonneg _) (mul_nonneg hC_pos.le (pow_nonneg hr_pos.le k))
      _ = A₁ * max ‖δ0‖ ‖dδ0‖ * r_h ^ k := by dsimp only [A₁]; ring
  have hsum_bound :
      ‖∑ m ∈ Finset.range k, modalAlpha G α (m + 1) s • ((Q ^ (k - 1 - m)) *ᵥ B)‖ ≤
        A₂ * d * r_h ^ k := by
    have heach : ∀ m ∈ Finset.range k,
        ‖modalAlpha G α (m + 1) s • ((Q ^ (k - 1 - m)) *ᵥ B)‖ ≤
          C * (‖B‖ + 1) * ‖randomWalkEigenmatrixInv G‖ * d *
            (r_h ^ (k - 1 - m) * (Real.exp (-ν * h)) ^ (m + 1)) := by
      intro m _
      rw [norm_smul, Real.norm_eq_abs]
      have hαm := abs_modalAlpha_le G hα (m + 1) s
      have hexp_eq : Real.exp (-ν * ((m + 1 : ℕ) : ℝ) * h) = (Real.exp (-ν * h)) ^ (m + 1) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [hexp_eq] at hαm
      have hQmB : ‖(Q ^ (k - 1 - m)) *ᵥ B‖ ≤ C * r_h ^ (k - 1 - m) * (‖B‖ + 1) := by
        calc ‖(Q ^ (k - 1 - m)) *ᵥ B‖
            ≤ ‖Q ^ (k - 1 - m)‖ * ‖B‖ := Matrix.linfty_opNorm_mulVec _ _
          _ ≤ (C * r_h ^ (k - 1 - m)) * (‖B‖ + 1) :=
              mul_le_mul (hC_pow s hs (k - 1 - m)) (by linarith) (norm_nonneg _)
                (mul_nonneg hC_pos.le (pow_nonneg hr_pos.le _))
      calc |modalAlpha G α (m + 1) s| * ‖(Q ^ (k - 1 - m)) *ᵥ B‖
          ≤ (‖randomWalkEigenmatrixInv G‖ * d * (Real.exp (-ν * h)) ^ (m + 1)) *
              (C * r_h ^ (k - 1 - m) * (‖B‖ + 1)) :=
            mul_le_mul hαm hQmB (norm_nonneg _)
              (mul_nonneg (mul_nonneg (norm_nonneg _) hd.le) (pow_nonneg (Real.exp_pos _).le _))
        _ = C * (‖B‖ + 1) * ‖randomWalkEigenmatrixInv G‖ * d *
              (r_h ^ (k - 1 - m) * (Real.exp (-ν * h)) ^ (m + 1)) := by ring
    calc ‖∑ m ∈ Finset.range k, modalAlpha G α (m + 1) s • ((Q ^ (k - 1 - m)) *ᵥ B)‖
        ≤ ∑ m ∈ Finset.range k, ‖modalAlpha G α (m + 1) s • ((Q ^ (k - 1 - m)) *ᵥ B)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range k,
            C * (‖B‖ + 1) * ‖randomWalkEigenmatrixInv G‖ * d *
              (r_h ^ (k - 1 - m) * (Real.exp (-ν * h)) ^ (m + 1)) :=
          Finset.sum_le_sum heach
      _ = C * (‖B‖ + 1) * ‖randomWalkEigenmatrixInv G‖ * d *
            ∑ m ∈ Finset.range k, r_h ^ (k - 1 - m) * (Real.exp (-ν * h)) ^ (m + 1) := by
          rw [← Finset.mul_sum]
      _ ≤ C * (‖B‖ + 1) * ‖randomWalkEigenmatrixInv G‖ * d *
            ((Real.exp (-ν * h) / (r_h - Real.exp (-ν * h))) * r_h ^ k) :=
          mul_le_mul_of_nonneg_left
            (geom_sum_rpow_le hr_pos.le le_rfl (Real.exp_pos _) hexp_lt_r k)
            (mul_nonneg (mul_nonneg (mul_nonneg hC_pos.le (by linarith [norm_nonneg B]))
              (norm_nonneg _)) hd.le)
      _ = A₂ * d * r_h ^ k := by dsimp only [A₂, B]; ring
  calc ‖(Q ^ k) *ᵥ modalState G w₁ w₂ w₃ h δ0 dδ0 α 0 s +
          ∑ m ∈ Finset.range k, modalAlpha G α (m + 1) s • ((Q ^ (k - 1 - m)) *ᵥ B)‖
      ≤ ‖(Q ^ k) *ᵥ modalState G w₁ w₂ w₃ h δ0 dδ0 α 0 s‖ +
          ‖∑ m ∈ Finset.range k, modalAlpha G α (m + 1) s • ((Q ^ (k - 1 - m)) *ᵥ B)‖ :=
        norm_add_le _ _
    _ ≤ A₁ * max ‖δ0‖ ‖dδ0‖ * r_h ^ k + A₂ * d * r_h ^ k := add_le_add hterm0 hsum_bound
    _ = (A₁ * max ‖δ0‖ ‖dδ0‖ + A₂ * d) * r_h ^ k := by ring

/-- **Lemma 2**:
Under Assumptions 1–2 (`\ref{ass:graph}` and `\ref{ass:tracking}`), for sufficiently small `h > 0`
(specifically `w₁ h⁴ < 4 w₃`), there exist constants `S₁^h > 0` and `S₂^h > 0` independent of
`(δ0, dδ0, d)` such that for every `i, j : Fin N` and every `ℓ : ℕ`,
`|\delta_{i,1}^\ell - \delta_{j,1}^\ell| \le`
`S_1^h \max\{\|\Delta^0\|_\infty, \|\dot{\Delta}^0\|_\infty\} + S_2^h d` holds uniformly in `ℓ`. -/
theorem uniform_delta_difference_bound {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hN : 2 ≤ N) (hG : G.Connected) {w₁ w₂ w₃ ν h : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃)
    (hν : 0 < ν) (hh0 : 0 < h) (hh4 : w₁ * h ^ 4 < 4 * w₃) :
    ∃ S₁ > 0, ∃ S₂ > 0,
      ∀ (δ0 dδ0 : Fin N → ℝ) (α : ℕ → Fin N → ℝ) (d : ℝ), 0 < d →
        (∀ (k : ℕ) (i : Fin N), |α k i| ≤ d * Real.exp (-ν * (k : ℝ) * h)) →
        ∀ (i j : Fin N) (ℓ : ℕ),
          |unconstrainedDelta G w₁ w₂ w₃ h δ0 dδ0 α ℓ i -
            unconstrainedDelta G w₁ w₂ w₃ h δ0 dδ0 α ℓ j| ≤
            S₁ * max ‖δ0‖ ‖dδ0‖ + S₂ * d := by
  obtain ⟨r_h, hr_pos, hr_lt_one, _, _, A₁, hA₁_pos, A₂, hA₂_pos, hmode⟩ :=
    modalState_nonzero_norm_le G hN hG hw₁ hw₂ hw₃ hν hh0 hh4
  have hV_pos := linfty_opNorm_randomWalkEigenmatrix_pos G hN hG
  refine ⟨2 * ‖randomWalkEigenmatrix G‖ * A₁, by positivity,
    2 * ‖randomWalkEigenmatrix G‖ * A₂, by positivity, ?_⟩
  intro δ0 dδ0 α d hd hα i j ℓ
  have hrecon :
      unconstrainedDelta G w₁ w₂ w₃ h δ0 dδ0 α ℓ =
        randomWalkEigenmatrix G *ᵥ modalDelta G w₁ w₂ w₃ h δ0 dδ0 α ℓ := by
    rw [modalDelta_def, Matrix.mulVec_mulVec, randomWalkEigenmatrix_mul_inv G hN hG,
      Matrix.one_mulVec]
  rw [hrecon, sub_mulVec_randomWalkEigenmatrix G hN hG]
  have hr_pow_le : r_h ^ ℓ ≤ 1 := pow_le_one₀ hr_pos.le hr_lt_one.le
  have hbound_each : ∀ s ∈ Finset.univ.filter (fun s : Fin N ↦ s.val ≠ 0),
      |(randomWalkEigenmatrix G i s - randomWalkEigenmatrix G j s) *
          modalDelta G w₁ w₂ w₃ h δ0 dδ0 α ℓ s| ≤
        (|randomWalkEigenmatrix G i s| + |randomWalkEigenmatrix G j s|) *
          (A₁ * max ‖δ0‖ ‖dδ0‖ + A₂ * d) := by
    intro s hs
    have hs_ne : s.val ≠ 0 := (Finset.mem_filter.mp hs).2
    rw [abs_mul]
    have hδs : |modalDelta G w₁ w₂ w₃ h δ0 dδ0 α ℓ s| ≤ A₁ * max ‖δ0‖ ‖dδ0‖ + A₂ * d := by
      have h0 : |modalDelta G w₁ w₂ w₃ h δ0 dδ0 α ℓ s| ≤
          ‖modalState G w₁ w₂ w₃ h δ0 dδ0 α ℓ s‖ := by
        simpa [modalState_apply_zero, Real.norm_eq_abs] using
          norm_le_pi_norm (modalState G w₁ w₂ w₃ h δ0 dδ0 α ℓ s) 0
      have h1 := h0.trans (hmode δ0 dδ0 α d hd hα s hs_ne ℓ)
      have hcoeff_nonneg : 0 ≤ A₁ * max ‖δ0‖ ‖dδ0‖ + A₂ * d := by
        have : 0 ≤ max ‖δ0‖ ‖dδ0‖ := le_trans (norm_nonneg _) (le_max_left _ _)
        positivity
      exact h1.trans (mul_le_of_le_one_right hcoeff_nonneg hr_pow_le)
    exact mul_le_mul (abs_sub _ _) hδs (abs_nonneg _) (by positivity)
  have hsum_V :
      ∑ s ∈ Finset.univ.filter (fun s : Fin N ↦ s.val ≠ 0),
        (|randomWalkEigenmatrix G i s| + |randomWalkEigenmatrix G j s|) ≤
          2 * ‖randomWalkEigenmatrix G‖ := by
    calc ∑ s ∈ Finset.univ.filter (fun s : Fin N ↦ s.val ≠ 0),
          (|randomWalkEigenmatrix G i s| + |randomWalkEigenmatrix G j s|)
        ≤ ∑ s : Fin N, (|randomWalkEigenmatrix G i s| + |randomWalkEigenmatrix G j s|) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
      _ = (∑ s : Fin N, |randomWalkEigenmatrix G i s|) +
            (∑ s : Fin N, |randomWalkEigenmatrix G j s|) := Finset.sum_add_distrib
      _ ≤ ‖randomWalkEigenmatrix G‖ + ‖randomWalkEigenmatrix G‖ :=
          add_le_add (sum_abs_row_le_linfty_opNorm _ i) (sum_abs_row_le_linfty_opNorm _ j)
      _ = 2 * ‖randomWalkEigenmatrix G‖ := by ring
  calc |∑ s ∈ Finset.univ.filter (fun s : Fin N ↦ s.val ≠ 0),
          (randomWalkEigenmatrix G i s - randomWalkEigenmatrix G j s) *
            modalDelta G w₁ w₂ w₃ h δ0 dδ0 α ℓ s|
      ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin N ↦ s.val ≠ 0),
          |(randomWalkEigenmatrix G i s - randomWalkEigenmatrix G j s) *
            modalDelta G w₁ w₂ w₃ h δ0 dδ0 α ℓ s| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin N ↦ s.val ≠ 0),
          (|randomWalkEigenmatrix G i s| + |randomWalkEigenmatrix G j s|) *
            (A₁ * max ‖δ0‖ ‖dδ0‖ + A₂ * d) :=
        Finset.sum_le_sum hbound_each
    _ = (∑ s ∈ Finset.univ.filter (fun s : Fin N ↦ s.val ≠ 0),
          (|randomWalkEigenmatrix G i s| + |randomWalkEigenmatrix G j s|)) *
          (A₁ * max ‖δ0‖ ‖dδ0‖ + A₂ * d) := by rw [← Finset.sum_mul]
    _ ≤ (2 * ‖randomWalkEigenmatrix G‖) * (A₁ * max ‖δ0‖ ‖dδ0‖ + A₂ * d) := by
        have hcoeff_nonneg : 0 ≤ A₁ * max ‖δ0‖ ‖dδ0‖ + A₂ * d := by
          have : 0 ≤ max ‖δ0‖ ‖dδ0‖ := le_trans (norm_nonneg _) (le_max_left _ _)
          positivity
        exact mul_le_mul_of_nonneg_right hsum_V hcoeff_nonneg
    _ = (2 * ‖randomWalkEigenmatrix G‖ * A₁) * max ‖δ0‖ ‖dδ0‖ +
          (2 * ‖randomWalkEigenmatrix G‖ * A₂) * d := by ring

/-- **Theorem 1**:
Suppose Assumptions 1–2 (`\ref{ass:graph}` and `\ref{ass:tracking}`) hold. Then for sufficiently
small `h > 0`, there exist `r_h ∈ (0, 1)`, `M_0^h > 0`, and `\dot{M}_0^h > 0` such that for all
steps `k + 1` (`k : ℕ`, corresponding to `k ≥ 1` in 1-indexed notation) and all `i, j : Fin N`:
`|\delta_{i,0}^{k+1} - \delta_{j,0}^{k+1}| \le M_0^h r_h^{k+1}` and
`|\dot{\delta}_{i,0}^{k+1}| \le \dot{M}_0^h r_h^{k+1}`.
In particular, `\delta_{i,0}^{k+1} - \delta_{j,0}^{k+1} \to 0` and `\dot{\delta}_{i,0}^{k+1} \to 0`
as `k \to \infty`. -/
theorem theorem_unconstraint {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hN : 2 ≤ N) (hG : G.Connected) {w₁ w₂ w₃ ν : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) (hν : 0 < ν) :
    ∃ h₀ > 0, ∀ h : ℝ, 0 < h → h < h₀ →
      ∀ (δ0 dδ0 : Fin N → ℝ) (α : ℕ → Fin N → ℝ) (d : ℝ), 0 < d →
        (∀ (k : ℕ) (i : Fin N), |α k i| ≤ d * Real.exp (-ν * (k : ℝ) * h)) →
        ∃ r_h : ℝ, 0 < r_h ∧ r_h < 1 ∧ ∃ M₀ > 0, ∃ dM₀ > 0,
          (∀ (k : ℕ) (i j : Fin N),
            |unconstrainedStepDelta0 G w₁ w₂ w₃ h δ0 dδ0 α k i -
              unconstrainedStepDelta0 G w₁ w₂ w₃ h δ0 dδ0 α k j| ≤ M₀ * r_h ^ (k + 1) ∧
            |unconstrainedStepRate0 G w₁ w₂ w₃ h δ0 dδ0 α k i| ≤ dM₀ * r_h ^ (k + 1)) ∧
          (∀ i j : Fin N,
            Tendsto (fun k : ℕ ↦
              unconstrainedStepDelta0 G w₁ w₂ w₃ h δ0 dδ0 α k i -
                unconstrainedStepDelta0 G w₁ w₂ w₃ h δ0 dδ0 α k j) atTop (𝓝 0)) ∧
          (∀ i : Fin N,
            Tendsto (fun k : ℕ ↦
              unconstrainedStepRate0 G w₁ w₂ w₃ h δ0 dδ0 α k i) atTop (𝓝 0)) := by
  refine ⟨min 1 (w₃ / (w₁ + 1)), lt_min zero_lt_one (div_pos hw₃ (by linarith)),
    fun h hh0 hhlt ↦ ?_⟩
  have hh_lt_one : h < 1 := lt_of_lt_of_le hhlt (min_le_left _ _)
  have hh_lt_ratio : h < w₃ / (w₁ + 1) := lt_of_lt_of_le hhlt (min_le_right _ _)
  have hh4_le_h : h ^ 4 ≤ h := by
    have hh2 : h ^ 2 ≤ h := by nlinarith
    have hh3 : h ^ 3 ≤ h := by nlinarith
    nlinarith
  have hh4 : w₁ * h ^ 4 < 4 * w₃ := by
    have h1 : h * (w₁ + 1) < w₃ := (lt_div_iff₀ (by linarith)).mp hh_lt_ratio
    nlinarith
  obtain ⟨r_h, hr_pos, hr_lt_one, hexp_lt_r, hq_lt_r, A₁, hA₁_pos, A₂, hA₂_pos, hmode⟩ :=
    modalState_nonzero_norm_le G hN hG hw₁ hw₂ hw₃ hν hh0 hh4
  intro δ0 dδ0 α d hd hα
  have hq_mem := one_sub_h_mul_gainB_mem_Ioo hw₁ hw₂ hw₃ hh0 hh4
  have hhb_ne : h * gainB w₁ w₂ w₃ h ≠ 0 := (mul_pos hh0 (gainB_pos hw₁ hw₂ hw₃ hh0)).ne'
  have hV_pos := linfty_opNorm_randomWalkEigenmatrix_pos G hN hG
  have hVinv_pos := linfty_opNorm_randomWalkEigenmatrixInv_pos G hN hG
  let s₀ : Fin N := ⟨0, by omega⟩
  let F := consensusDecay w₁ w₂ w₃ h
  let B := disturbanceVec w₁ w₂ w₃ h
  let C_init : ℝ := A₁ * max ‖δ0‖ ‖dδ0‖ + A₂ * d
  have hC_init_pos : 0 < C_init := by
    have : 0 ≤ max ‖δ0‖ ‖dδ0‖ := le_trans (norm_nonneg _) (le_max_left _ _)
    positivity
  let M_cons : ℝ :=
    (‖F‖ + 1) * ‖randomWalkEigenmatrixInv G‖ * max ‖δ0‖ ‖dδ0‖ +
      (‖F‖ + 1) * (‖B‖ + 1) * ‖randomWalkEigenmatrixInv G‖ * d *
        (Real.exp (-ν * h) / (r_h - Real.exp (-ν * h))) + 1
  have hM_cons_pos : 0 < M_cons := by
    have h1 : 0 ≤ max ‖δ0‖ ‖dδ0‖ := le_trans (norm_nonneg _) (le_max_left _ _)
    have h2 : 0 ≤ Real.exp (-ν * h) / (r_h - Real.exp (-ν * h)) :=
      div_nonneg (Real.exp_pos _).le (by linarith)
    have hF0 : 0 ≤ ‖F‖ := norm_nonneg F
    have hB0 : 0 ≤ ‖B‖ := norm_nonneg B
    positivity
  have hcons_rate : ∀ k : ℕ, |modalRateDelta G w₁ w₂ w₃ h δ0 dδ0 α k s₀| ≤ M_cons * r_h ^ k := by
    intro k
    have hcoord1 : modalRateDelta G w₁ w₂ w₃ h δ0 dδ0 α k s₀ =
        modalState G w₁ w₂ w₃ h δ0 dδ0 α k s₀ 1 :=
      (modalState_apply_one G w₁ w₂ w₃ h δ0 dδ0 α k s₀).symm
    rw [hcoord1, modalState_eq_pow_add_sum G hN hG, Pi.add_apply, Finset.sum_apply,
      randomWalkEigenvalues_zero_eq_zero G hN, modeMatrix_zero_pow_eq hhb_ne,
      Matrix.add_mulVec, Pi.add_apply]
    have hP0 : (consensusProj w₁ w₂ w₃ h *ᵥ modalState G w₁ w₂ w₃ h δ0 dδ0 α 0 s₀) 1 = 0 := by
      simp [Matrix.mulVec, dotProduct, consensusProj_row_one]
    rw [hP0, zero_add]
    have hF_init :
        |(((1 - h * gainB w₁ w₂ w₃ h) ^ k • F) *ᵥ modalState G w₁ w₂ w₃ h δ0 dδ0 α 0 s₀) 1| ≤
          (‖F‖ + 1) * ‖randomWalkEigenmatrixInv G‖ * max ‖δ0‖ ‖dδ0‖ * r_h ^ k := by
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (pow_nonneg hq_mem.1.le k)]
      have hq_pow : (1 - h * gainB w₁ w₂ w₃ h) ^ k ≤ r_h ^ k :=
        pow_le_pow_left₀ hq_mem.1.le hq_lt_r.le k
      have hFv : |(F *ᵥ modalState G w₁ w₂ w₃ h δ0 dδ0 α 0 s₀) 1| ≤
          (‖F‖ + 1) * ‖randomWalkEigenmatrixInv G‖ * max ‖δ0‖ ‖dδ0‖ := by
        calc |(F *ᵥ modalState G w₁ w₂ w₃ h δ0 dδ0 α 0 s₀) 1|
            = ‖(F *ᵥ modalState G w₁ w₂ w₃ h δ0 dδ0 α 0 s₀) 1‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖F *ᵥ modalState G w₁ w₂ w₃ h δ0 dδ0 α 0 s₀‖ := norm_le_pi_norm _ 1
          _ ≤ ‖F‖ * ‖modalState G w₁ w₂ w₃ h δ0 dδ0 α 0 s₀‖ := Matrix.linfty_opNorm_mulVec _ _
          _ ≤ (‖F‖ + 1) * (‖randomWalkEigenmatrixInv G‖ * max ‖δ0‖ ‖dδ0‖) :=
              mul_le_mul (by linarith) (modalState_zero_norm_le G w₁ w₂ w₃ h δ0 dδ0 α s₀)
                (norm_nonneg _) (by linarith [norm_nonneg F])
          _ = (‖F‖ + 1) * ‖randomWalkEigenmatrixInv G‖ * max ‖δ0‖ ‖dδ0‖ := by ring
      calc (1 - h * gainB w₁ w₂ w₃ h) ^ k *
              |(F *ᵥ modalState G w₁ w₂ w₃ h δ0 dδ0 α 0 s₀) 1|
          ≤ r_h ^ k * ((‖F‖ + 1) * ‖randomWalkEigenmatrixInv G‖ * max ‖δ0‖ ‖dδ0‖) :=
            mul_le_mul hq_pow hFv (abs_nonneg _) (pow_nonneg hr_pos.le k)
        _ = (‖F‖ + 1) * ‖randomWalkEigenmatrixInv G‖ * max ‖δ0‖ ‖dδ0‖ * r_h ^ k := by ring
    have hF_sum :
        |∑ m ∈ Finset.range k,
            (modalAlpha G α (m + 1) s₀ •
              (modeMatrix w₁ w₂ w₃ 0 h ^ (k - 1 - m) *ᵥ B)) 1| ≤
          (‖F‖ + 1) * (‖B‖ + 1) * ‖randomWalkEigenmatrixInv G‖ * d *
            (Real.exp (-ν * h) / (r_h - Real.exp (-ν * h))) * r_h ^ k := by
      have heach : ∀ m ∈ Finset.range k,
          |(modalAlpha G α (m + 1) s₀ •
              (modeMatrix w₁ w₂ w₃ 0 h ^ (k - 1 - m) *ᵥ B)) 1| ≤
            (‖F‖ + 1) * (‖B‖ + 1) * ‖randomWalkEigenmatrixInv G‖ * d *
              ((1 - h * gainB w₁ w₂ w₃ h) ^ (k - 1 - m) * (Real.exp (-ν * h)) ^ (m + 1)) := by
        intro m _
        rw [Pi.smul_apply, smul_eq_mul, abs_mul,
          modeMatrix_zero_pow_eq hhb_ne, Matrix.add_mulVec, Pi.add_apply]
        have hPB0 : (consensusProj w₁ w₂ w₃ h *ᵥ B) 1 = 0 := by
          simp [Matrix.mulVec, dotProduct, consensusProj_row_one]
        rw [hPB0, zero_add, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, abs_mul,
          abs_of_nonneg (pow_nonneg hq_mem.1.le _)]
        have hαm := abs_modalAlpha_le G hα (m + 1) s₀
        have hexp_eq : Real.exp (-ν * ((m + 1 : ℕ) : ℝ) * h) = (Real.exp (-ν * h)) ^ (m + 1) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        rw [hexp_eq] at hαm
        have hFB : |(F *ᵥ B) 1| ≤ (‖F‖ + 1) * (‖B‖ + 1) := by
          calc |(F *ᵥ B) 1|
              = ‖(F *ᵥ B) 1‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖F *ᵥ B‖ := norm_le_pi_norm _ 1
            _ ≤ ‖F‖ * ‖B‖ := Matrix.linfty_opNorm_mulVec _ _
            _ ≤ (‖F‖ + 1) * (‖B‖ + 1) :=
                mul_le_mul (by linarith) (by linarith) (norm_nonneg _) (by linarith [norm_nonneg F])
        calc |modalAlpha G α (m + 1) s₀| *
                ((1 - h * gainB w₁ w₂ w₃ h) ^ (k - 1 - m) * |(F *ᵥ B) 1|)
            ≤ (‖randomWalkEigenmatrixInv G‖ * d * (Real.exp (-ν * h)) ^ (m + 1)) *
                ((1 - h * gainB w₁ w₂ w₃ h) ^ (k - 1 - m) * ((‖F‖ + 1) * (‖B‖ + 1))) :=
              mul_le_mul hαm
                (mul_le_mul_of_nonneg_left hFB (pow_nonneg hq_mem.1.le _))
                (mul_nonneg (pow_nonneg hq_mem.1.le _) (abs_nonneg _))
                (mul_nonneg (mul_nonneg (norm_nonneg _) hd.le) (pow_nonneg (Real.exp_pos _).le _))
          _ = (‖F‖ + 1) * (‖B‖ + 1) * ‖randomWalkEigenmatrixInv G‖ * d *
                ((1 - h * gainB w₁ w₂ w₃ h) ^ (k - 1 - m) * (Real.exp (-ν * h)) ^ (m + 1)) := by
              ring
      calc |∑ m ∈ Finset.range k,
              (modalAlpha G α (m + 1) s₀ •
                (modeMatrix w₁ w₂ w₃ 0 h ^ (k - 1 - m) *ᵥ B)) 1|
          ≤ ∑ m ∈ Finset.range k,
              |(modalAlpha G α (m + 1) s₀ •
                (modeMatrix w₁ w₂ w₃ 0 h ^ (k - 1 - m) *ᵥ B)) 1| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.range k,
              (‖F‖ + 1) * (‖B‖ + 1) * ‖randomWalkEigenmatrixInv G‖ * d *
                ((1 - h * gainB w₁ w₂ w₃ h) ^ (k - 1 - m) * (Real.exp (-ν * h)) ^ (m + 1)) :=
            Finset.sum_le_sum heach
        _ = (‖F‖ + 1) * (‖B‖ + 1) * ‖randomWalkEigenmatrixInv G‖ * d *
              ∑ m ∈ Finset.range k,
                (1 - h * gainB w₁ w₂ w₃ h) ^ (k - 1 - m) * (Real.exp (-ν * h)) ^ (m + 1) := by
            rw [← Finset.mul_sum]
        _ ≤ (‖F‖ + 1) * (‖B‖ + 1) * ‖randomWalkEigenmatrixInv G‖ * d *
              ((Real.exp (-ν * h) / (r_h - Real.exp (-ν * h))) * r_h ^ k) :=
            mul_le_mul_of_nonneg_left
              (geom_sum_rpow_le hq_mem.1.le hq_lt_r.le (Real.exp_pos _) hexp_lt_r k)
              (mul_nonneg (mul_nonneg (mul_nonneg (by linarith [norm_nonneg F])
                (by linarith [norm_nonneg B])) (norm_nonneg _)) hd.le)
        _ = (‖F‖ + 1) * (‖B‖ + 1) * ‖randomWalkEigenmatrixInv G‖ * d *
              (Real.exp (-ν * h) / (r_h - Real.exp (-ν * h))) * r_h ^ k := by ring
    calc |(((1 - h * gainB w₁ w₂ w₃ h) ^ k • F) *ᵥ modalState G w₁ w₂ w₃ h δ0 dδ0 α 0 s₀) 1 +
            ∑ m ∈ Finset.range k,
              (modalAlpha G α (m + 1) s₀ •
                (modeMatrix w₁ w₂ w₃ 0 h ^ (k - 1 - m) *ᵥ B)) 1|
        ≤ |(((1 - h * gainB w₁ w₂ w₃ h) ^ k • F) *ᵥ modalState G w₁ w₂ w₃ h δ0 dδ0 α 0 s₀) 1| +
            |∑ m ∈ Finset.range k,
              (modalAlpha G α (m + 1) s₀ •
                (modeMatrix w₁ w₂ w₃ 0 h ^ (k - 1 - m) *ᵥ B)) 1| :=
          abs_add_le _ _
      _ ≤ _ := add_le_add hF_init hF_sum
      _ ≤ M_cons * r_h ^ k := by
          dsimp only [M_cons]
          have hrk : 0 ≤ r_h ^ k := pow_nonneg hr_pos.le k
          nlinarith
  let dM₁ : ℝ := ‖randomWalkEigenmatrix G‖ * max C_init M_cons
  let M₁ : ℝ := 2 * ‖randomWalkEigenmatrix G‖ * C_init
  have hdM₁_pos : 0 < dM₁ := mul_pos hV_pos (lt_of_lt_of_le hC_init_pos (le_max_left _ _))
  have hM₁_pos : 0 < M₁ := mul_pos (mul_pos (by norm_num) hV_pos) hC_init_pos
  have hrate1 : ∀ (k : ℕ) (i : Fin N),
      |unconstrainedRateDelta G w₁ w₂ w₃ h δ0 dδ0 α k i| ≤ dM₁ * r_h ^ k := by
    intro k i
    have hrecon :
        unconstrainedRateDelta G w₁ w₂ w₃ h δ0 dδ0 α k =
          randomWalkEigenmatrix G *ᵥ modalRateDelta G w₁ w₂ w₃ h δ0 dδ0 α k := by
      rw [modalRateDelta_def, Matrix.mulVec_mulVec, randomWalkEigenmatrix_mul_inv G hN hG,
        Matrix.one_mulVec]
    have hmodal_norm : ‖modalRateDelta G w₁ w₂ w₃ h δ0 dδ0 α k‖ ≤ max C_init M_cons * r_h ^ k := by
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg (le_trans hC_init_pos.le (le_max_left _ _))
        (pow_nonneg hr_pos.le k))).mpr fun s ↦ ?_
      rw [Real.norm_eq_abs]
      by_cases hs : s.val = 0
      · have hs_eq : s = s₀ := Fin.ext hs
        rw [hs_eq]
        exact (hcons_rate k).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr_pos.le k))
      · have h1 : |modalRateDelta G w₁ w₂ w₃ h δ0 dδ0 α k s| ≤
            ‖modalState G w₁ w₂ w₃ h δ0 dδ0 α k s‖ := by
          simpa [modalState_apply_one, Real.norm_eq_abs] using
            norm_le_pi_norm (modalState G w₁ w₂ w₃ h δ0 dδ0 α k s) 1
        exact (h1.trans (hmode δ0 dδ0 α d hd hα s hs k)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr_pos.le k))
    calc |unconstrainedRateDelta G w₁ w₂ w₃ h δ0 dδ0 α k i|
        = ‖(randomWalkEigenmatrix G *ᵥ modalRateDelta G w₁ w₂ w₃ h δ0 dδ0 α k) i‖ := by
          rw [hrecon, Real.norm_eq_abs]
      _ ≤ ‖randomWalkEigenmatrix G *ᵥ modalRateDelta G w₁ w₂ w₃ h δ0 dδ0 α k‖ :=
          norm_le_pi_norm _ i
      _ ≤ ‖randomWalkEigenmatrix G‖ * ‖modalRateDelta G w₁ w₂ w₃ h δ0 dδ0 α k‖ :=
          Matrix.linfty_opNorm_mulVec _ _
      _ ≤ ‖randomWalkEigenmatrix G‖ * (max C_init M_cons * r_h ^ k) :=
          mul_le_mul_of_nonneg_left hmodal_norm (norm_nonneg _)
      _ = dM₁ * r_h ^ k := by dsimp only [dM₁]; ring
  have hdelta1 : ∀ (k : ℕ) (i j : Fin N),
      |unconstrainedDelta G w₁ w₂ w₃ h δ0 dδ0 α k i -
        unconstrainedDelta G w₁ w₂ w₃ h δ0 dδ0 α k j| ≤ M₁ * r_h ^ k := by
    intro k i j
    have hrecon :
        unconstrainedDelta G w₁ w₂ w₃ h δ0 dδ0 α k =
          randomWalkEigenmatrix G *ᵥ modalDelta G w₁ w₂ w₃ h δ0 dδ0 α k := by
      rw [modalDelta_def, Matrix.mulVec_mulVec, randomWalkEigenmatrix_mul_inv G hN hG,
        Matrix.one_mulVec]
    rw [hrecon, sub_mulVec_randomWalkEigenmatrix G hN hG]
    have heach : ∀ s ∈ Finset.univ.filter (fun s : Fin N ↦ s.val ≠ 0),
        |(randomWalkEigenmatrix G i s - randomWalkEigenmatrix G j s) *
            modalDelta G w₁ w₂ w₃ h δ0 dδ0 α k s| ≤
          (|randomWalkEigenmatrix G i s| + |randomWalkEigenmatrix G j s|) * (C_init * r_h ^ k) := by
      intro s hs
      have hs_ne : s.val ≠ 0 := (Finset.mem_filter.mp hs).2
      rw [abs_mul]
      have hδs : |modalDelta G w₁ w₂ w₃ h δ0 dδ0 α k s| ≤ C_init * r_h ^ k := by
        have h0 : |modalDelta G w₁ w₂ w₃ h δ0 dδ0 α k s| ≤
            ‖modalState G w₁ w₂ w₃ h δ0 dδ0 α k s‖ := by
          simpa [modalState_apply_zero, Real.norm_eq_abs] using
            norm_le_pi_norm (modalState G w₁ w₂ w₃ h δ0 dδ0 α k s) 0
        exact h0.trans (hmode δ0 dδ0 α d hd hα s hs_ne k)
      exact mul_le_mul (abs_sub _ _) hδs (abs_nonneg _) (by positivity)
    have hsum_V :
        ∑ s ∈ Finset.univ.filter (fun s : Fin N ↦ s.val ≠ 0),
          (|randomWalkEigenmatrix G i s| + |randomWalkEigenmatrix G j s|) ≤
            2 * ‖randomWalkEigenmatrix G‖ := by
      calc ∑ s ∈ Finset.univ.filter (fun s : Fin N ↦ s.val ≠ 0),
            (|randomWalkEigenmatrix G i s| + |randomWalkEigenmatrix G j s|)
          ≤ ∑ s : Fin N, (|randomWalkEigenmatrix G i s| + |randomWalkEigenmatrix G j s|) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ by positivity
        _ = (∑ s : Fin N, |randomWalkEigenmatrix G i s|) +
              (∑ s : Fin N, |randomWalkEigenmatrix G j s|) := Finset.sum_add_distrib
        _ ≤ ‖randomWalkEigenmatrix G‖ + ‖randomWalkEigenmatrix G‖ :=
            add_le_add (sum_abs_row_le_linfty_opNorm _ i) (sum_abs_row_le_linfty_opNorm _ j)
        _ = 2 * ‖randomWalkEigenmatrix G‖ := by ring
    calc |∑ s ∈ Finset.univ.filter (fun s : Fin N ↦ s.val ≠ 0),
            (randomWalkEigenmatrix G i s - randomWalkEigenmatrix G j s) *
              modalDelta G w₁ w₂ w₃ h δ0 dδ0 α k s|
        ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin N ↦ s.val ≠ 0),
            |(randomWalkEigenmatrix G i s - randomWalkEigenmatrix G j s) *
              modalDelta G w₁ w₂ w₃ h δ0 dδ0 α k s| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin N ↦ s.val ≠ 0),
            (|randomWalkEigenmatrix G i s| + |randomWalkEigenmatrix G j s|) * (C_init * r_h ^ k) :=
          Finset.sum_le_sum heach
      _ = (∑ s ∈ Finset.univ.filter (fun s : Fin N ↦ s.val ≠ 0),
            (|randomWalkEigenmatrix G i s| + |randomWalkEigenmatrix G j s|)) *
              (C_init * r_h ^ k) := by
          rw [← Finset.sum_mul]
      _ ≤ (2 * ‖randomWalkEigenmatrix G‖) * (C_init * r_h ^ k) :=
          mul_le_mul_of_nonneg_right hsum_V (mul_nonneg hC_init_pos.le (pow_nonneg hr_pos.le k))
      _ = M₁ * r_h ^ k := by dsimp only [M₁]; ring
  let M₀ : ℝ := M₁ / r_h + 2 * d
  let dM₀ : ℝ := dM₁ / r_h
  have hM₀_pos : 0 < M₀ := by positivity
  have hdM₀_pos : 0 < dM₀ := div_pos hdM₁_pos hr_pos
  have hstep : ∀ (k : ℕ) (i j : Fin N),
      |unconstrainedStepDelta0 G w₁ w₂ w₃ h δ0 dδ0 α k i -
        unconstrainedStepDelta0 G w₁ w₂ w₃ h δ0 dδ0 α k j| ≤ M₀ * r_h ^ (k + 1) ∧
      |unconstrainedStepRate0 G w₁ w₂ w₃ h δ0 dδ0 α k i| ≤ dM₀ * r_h ^ (k + 1) := by
    intro k i j
    refine ⟨?_, ?_⟩
    · simp only [unconstrainedStepDelta0_def]
      have hdiff :
          (unconstrainedDelta G w₁ w₂ w₃ h δ0 dδ0 α k i - α (k + 1) i) -
            (unconstrainedDelta G w₁ w₂ w₃ h δ0 dδ0 α k j - α (k + 1) j) =
          (unconstrainedDelta G w₁ w₂ w₃ h δ0 dδ0 α k i -
            unconstrainedDelta G w₁ w₂ w₃ h δ0 dδ0 α k j) - α (k + 1) i + α (k + 1) j := by ring
      rw [hdiff]
      have hαi : |α (k + 1) i| ≤ d * r_h ^ (k + 1) := by
        refine (hα (k + 1) i).trans ?_
        have hexp_eq : Real.exp (-ν * ((k + 1 : ℕ) : ℝ) * h) = (Real.exp (-ν * h)) ^ (k + 1) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        rw [hexp_eq]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Real.exp_pos _).le hexp_lt_r.le (k + 1)) hd.le
      have hαj : |α (k + 1) j| ≤ d * r_h ^ (k + 1) := by
        refine (hα (k + 1) j).trans ?_
        have hexp_eq : Real.exp (-ν * ((k + 1 : ℕ) : ℝ) * h) = (Real.exp (-ν * h)) ^ (k + 1) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        rw [hexp_eq]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Real.exp_pos _).le hexp_lt_r.le (k + 1)) hd.le
      calc |(unconstrainedDelta G w₁ w₂ w₃ h δ0 dδ0 α k i -
              unconstrainedDelta G w₁ w₂ w₃ h δ0 dδ0 α k j) - α (k + 1) i + α (k + 1) j|
          ≤ |(unconstrainedDelta G w₁ w₂ w₃ h δ0 dδ0 α k i -
              unconstrainedDelta G w₁ w₂ w₃ h δ0 dδ0 α k j) - α (k + 1) i| + |α (k + 1) j| :=
            abs_add_le _ _
        _ ≤ |unconstrainedDelta G w₁ w₂ w₃ h δ0 dδ0 α k i -
              unconstrainedDelta G w₁ w₂ w₃ h δ0 dδ0 α k j| + |α (k + 1) i| + |α (k + 1) j| := by
            linarith [abs_sub (unconstrainedDelta G w₁ w₂ w₃ h δ0 dδ0 α k i -
              unconstrainedDelta G w₁ w₂ w₃ h δ0 dδ0 α k j) (α (k + 1) i)]
        _ ≤ M₁ * r_h ^ k + d * r_h ^ (k + 1) + d * r_h ^ (k + 1) :=
            add_le_add (add_le_add (hdelta1 k i j) hαi) hαj
        _ = M₀ * r_h ^ (k + 1) := by
            dsimp only [M₀]
            rw [pow_succ']
            field_simp [hr_pos.ne']
            ring
    · simp only [unconstrainedStepRate0_def]
      calc |unconstrainedRateDelta G w₁ w₂ w₃ h δ0 dδ0 α k i|
          ≤ dM₁ * r_h ^ k := hrate1 k i
        _ = dM₀ * r_h ^ (k + 1) := by
            dsimp only [dM₀]
            rw [pow_succ']
            field_simp [hr_pos.ne']
  refine ⟨r_h, hr_pos, hr_lt_one, M₀, hM₀_pos, dM₀, hdM₀_pos, hstep, ?_, ?_⟩
  · intro i j
    have htend : Tendsto (fun k : ℕ ↦ M₀ * r_h ^ (k + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt_one).comp
        (tendsto_add_atTop_nat 1) |>.const_mul M₀
    exact squeeze_zero_norm (fun k ↦ by simpa [Real.norm_eq_abs] using (hstep k i j).1) htend
  · intro i
    have htend : Tendsto (fun k : ℕ ↦ dM₀ * r_h ^ (k + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt_one).comp
        (tendsto_add_atTop_nat 1) |>.const_mul dM₀
    exact squeeze_zero_norm (fun k ↦ by simpa [Real.norm_eq_abs] using (hstep k i i).2) htend

end UnconstrainedConvergence

/-! ### 4. Theorem 2: Constrained Feasibility and Convergence -/

section ConstrainedConvergence

private lemma abs_unconstrainedControlLaw_le_of_margin {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hN : 2 ≤ N) (hG : G.Connected)
    {w₁ w₂ w₃ h S₁ S₂ margin rBar uMax d : ℝ}
    (ha_pos : 0 < gainA w₁ w₂ w₃ h) (hb_pos : 0 < gainB w₁ w₂ w₃ h)
    (hmargin_u : margin ≤ uMax - gainB w₁ w₂ w₃ h * rBar)
    (hbudget : gainA w₁ w₂ w₃ h * (S₁ + S₂ * d) + gainA w₁ w₂ w₃ h * d ≤ margin)
    {δ dδ αNext : Fin N → ℝ} (i : Fin N)
    (hδ_diff : ∀ j ∈ G.neighborFinset i, |δ i - δ j| ≤ S₁ + S₂ * d)
    (hr_abs : |dδ i| ≤ rBar) (hα_abs : |αNext i| ≤ d) :
    |unconstrainedControlLaw w₁ w₂ w₃ h (G.neighborFinset i) (δ i) (dδ i) (αNext i) δ| ≤ uMax := by
  have hNi_ne := connected_neighborFinset_nonempty_fin hG hN i
  have hcard_pos : (0 : ℝ) < (G.neighborFinset i).card := Nat.cast_pos.mpr hNi_ne.card_pos
  have hsum_le :
      ∑ j ∈ G.neighborFinset i, |δ i - δ j| ≤ ((G.neighborFinset i).card : ℝ) * (S₁ + S₂ * d) := by
    calc ∑ j ∈ G.neighborFinset i, |δ i - δ j|
        ≤ ∑ _j ∈ G.neighborFinset i, (S₁ + S₂ * d) := Finset.sum_le_sum hδ_diff
      _ = ((G.neighborFinset i).card : ℝ) * (S₁ + S₂ * d) := by simp [nsmul_eq_mul, mul_add]
  have hη_le :
      gainA w₁ w₂ w₃ h * ((G.neighborFinset i).card : ℝ)⁻¹ *
        ∑ j ∈ G.neighborFinset i, |δ i - δ j| ≤
        gainA w₁ w₂ w₃ h * (S₁ + S₂ * d) := by
    calc gainA w₁ w₂ w₃ h * ((G.neighborFinset i).card : ℝ)⁻¹ *
          ∑ j ∈ G.neighborFinset i, |δ i - δ j|
        ≤ gainA w₁ w₂ w₃ h * ((G.neighborFinset i).card : ℝ)⁻¹ *
            (((G.neighborFinset i).card : ℝ) * (S₁ + S₂ * d)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = gainA w₁ w₂ w₃ h * (S₁ + S₂ * d) := by field_simp [hcard_pos.ne']
  simp only [unconstrainedControlLaw_def]
  have htri :
      |-gainA w₁ w₂ w₃ h * (((G.neighborFinset i).card : ℝ)⁻¹ *
          ∑ j ∈ G.neighborFinset i, (δ i - δ j)) -
        gainB w₁ w₂ w₃ h * dδ i + gainA w₁ w₂ w₃ h * αNext i| ≤
      |-gainA w₁ w₂ w₃ h * (((G.neighborFinset i).card : ℝ)⁻¹ *
          ∑ j ∈ G.neighborFinset i, (δ i - δ j))| +
        |gainB w₁ w₂ w₃ h * dδ i| + |gainA w₁ w₂ w₃ h * αNext i| := by
    have h1 := abs_add_le
      (-gainA w₁ w₂ w₃ h * (((G.neighborFinset i).card : ℝ)⁻¹ *
        ∑ j ∈ G.neighborFinset i, (δ i - δ j)) - gainB w₁ w₂ w₃ h * dδ i)
      (gainA w₁ w₂ w₃ h * αNext i)
    have h2 := abs_sub
      (-gainA w₁ w₂ w₃ h * (((G.neighborFinset i).card : ℝ)⁻¹ *
        ∑ j ∈ G.neighborFinset i, (δ i - δ j)))
      (gainB w₁ w₂ w₃ h * dδ i)
    linarith
  have hterm1 :
      |-gainA w₁ w₂ w₃ h * (((G.neighborFinset i).card : ℝ)⁻¹ *
          ∑ j ∈ G.neighborFinset i, (δ i - δ j))| ≤
        gainA w₁ w₂ w₃ h * ((G.neighborFinset i).card : ℝ)⁻¹ *
          ∑ j ∈ G.neighborFinset i, |δ i - δ j| := by
    rw [abs_mul, abs_neg, abs_mul, abs_of_pos ha_pos,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    calc gainA w₁ w₂ w₃ h * (((G.neighborFinset i).card : ℝ)⁻¹ *
            |∑ j ∈ G.neighborFinset i, (δ i - δ j)|)
        ≤ gainA w₁ w₂ w₃ h * (((G.neighborFinset i).card : ℝ)⁻¹ *
            ∑ j ∈ G.neighborFinset i, |δ i - δ j|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (inv_nonneg.mpr (Nat.cast_nonneg _))) ha_pos.le
      _ = gainA w₁ w₂ w₃ h * ((G.neighborFinset i).card : ℝ)⁻¹ *
            ∑ j ∈ G.neighborFinset i, |δ i - δ j| := by ring
  have hterm2 : |gainB w₁ w₂ w₃ h * dδ i| ≤ gainB w₁ w₂ w₃ h * rBar := by
    rw [abs_mul, abs_of_pos hb_pos]
    exact mul_le_mul_of_nonneg_left hr_abs hb_pos.le
  have hterm3 : |gainA w₁ w₂ w₃ h * αNext i| ≤ gainA w₁ w₂ w₃ h * d := by
    rw [abs_mul, abs_of_pos ha_pos]
    exact mul_le_mul_of_nonneg_left hα_abs ha_pos.le
  linarith

private lemma unconstrainedRate_step_mem_Icc_of_margin {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hN : 2 ≤ N) (hG : G.Connected)
    {w₁ w₂ w₃ h S₁ S₂ margin dMin dMax d : ℝ}
    (ha_pos : 0 < gainA w₁ w₂ w₃ h) (hb_pos : 0 < gainB w₁ w₂ w₃ h)
    (hq0 : 0 < 1 - h * gainB w₁ w₂ w₃ h) (hh0 : 0 < h)
    (hmargin_r : margin ≤ gainB w₁ w₂ w₃ h * min dMax (-dMin))
    (hbudget : gainA w₁ w₂ w₃ h * (S₁ + S₂ * d) + gainA w₁ w₂ w₃ h * d ≤ margin)
    {δ dδ αNext : Fin N → ℝ} (i : Fin N)
    (hδ_diff : ∀ j ∈ G.neighborFinset i, |δ i - δ j| ≤ S₁ + S₂ * d)
    (hr_mem : dMin ≤ dδ i ∧ dδ i ≤ dMax) (hα_abs : |αNext i| ≤ d) :
    dMin ≤
        dδ i + h * unconstrainedControlLaw w₁ w₂ w₃ h
          (G.neighborFinset i) (δ i) (dδ i) (αNext i) δ ∧
      dδ i + h * unconstrainedControlLaw w₁ w₂ w₃ h
          (G.neighborFinset i) (δ i) (dδ i) (αNext i) δ ≤
        dMax := by
  have hNi_ne := connected_neighborFinset_nonempty_fin hG hN i
  have hcard_pos : (0 : ℝ) < (G.neighborFinset i).card := Nat.cast_pos.mpr hNi_ne.card_pos
  have hsum_le :
      ∑ j ∈ G.neighborFinset i, |δ i - δ j| ≤ ((G.neighborFinset i).card : ℝ) * (S₁ + S₂ * d) := by
    calc ∑ j ∈ G.neighborFinset i, |δ i - δ j|
        ≤ ∑ _j ∈ G.neighborFinset i, (S₁ + S₂ * d) := Finset.sum_le_sum hδ_diff
      _ = ((G.neighborFinset i).card : ℝ) * (S₁ + S₂ * d) := by simp [nsmul_eq_mul, mul_add]
  have hη_le :
      gainA w₁ w₂ w₃ h * ((G.neighborFinset i).card : ℝ)⁻¹ *
        ∑ j ∈ G.neighborFinset i, |δ i - δ j| ≤
        gainA w₁ w₂ w₃ h * (S₁ + S₂ * d) := by
    calc gainA w₁ w₂ w₃ h * ((G.neighborFinset i).card : ℝ)⁻¹ *
          ∑ j ∈ G.neighborFinset i, |δ i - δ j|
        ≤ gainA w₁ w₂ w₃ h * ((G.neighborFinset i).card : ℝ)⁻¹ *
            (((G.neighborFinset i).card : ℝ) * (S₁ + S₂ * d)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = gainA w₁ w₂ w₃ h * (S₁ + S₂ * d) := by field_simp [hcard_pos.ne']
  set ξ : ℝ :=
    -gainA w₁ w₂ w₃ h * (((G.neighborFinset i).card : ℝ)⁻¹ *
      ∑ j ∈ G.neighborFinset i, (δ i - δ j)) + gainA w₁ w₂ w₃ h * αNext i
  have hdecomp :
      dδ i + h * unconstrainedControlLaw w₁ w₂ w₃ h (G.neighborFinset i) (δ i) (dδ i) (αNext i) δ =
        (1 - h * gainB w₁ w₂ w₃ h) * dδ i + h * ξ := by
    simp only [unconstrainedControlLaw_def, ξ]
    ring
  have hξ_abs : |ξ| ≤ gainB w₁ w₂ w₃ h * min dMax (-dMin) := by
    have h1 : |ξ| ≤
        |-gainA w₁ w₂ w₃ h * (((G.neighborFinset i).card : ℝ)⁻¹ *
          ∑ j ∈ G.neighborFinset i, (δ i - δ j))| + |gainA w₁ w₂ w₃ h * αNext i| :=
      abs_add_le _ _
    have h2 :
        |-gainA w₁ w₂ w₃ h * (((G.neighborFinset i).card : ℝ)⁻¹ *
          ∑ j ∈ G.neighborFinset i, (δ i - δ j))| ≤
        gainA w₁ w₂ w₃ h * ((G.neighborFinset i).card : ℝ)⁻¹ *
          ∑ j ∈ G.neighborFinset i, |δ i - δ j| := by
      rw [abs_mul, abs_neg, abs_mul, abs_of_pos ha_pos,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      calc gainA w₁ w₂ w₃ h * (((G.neighborFinset i).card : ℝ)⁻¹ *
              |∑ j ∈ G.neighborFinset i, (δ i - δ j)|)
          ≤ gainA w₁ w₂ w₃ h * (((G.neighborFinset i).card : ℝ)⁻¹ *
              ∑ j ∈ G.neighborFinset i, |δ i - δ j|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                (inv_nonneg.mpr (Nat.cast_nonneg _))) ha_pos.le
        _ = gainA w₁ w₂ w₃ h * ((G.neighborFinset i).card : ℝ)⁻¹ *
              ∑ j ∈ G.neighborFinset i, |δ i - δ j| := by ring
    have h3 : |gainA w₁ w₂ w₃ h * αNext i| ≤ gainA w₁ w₂ w₃ h * d := by
      rw [abs_mul, abs_of_pos ha_pos]
      exact mul_le_mul_of_nonneg_left hα_abs ha_pos.le
    linarith
  have hξ_bounds :
      gainB w₁ w₂ w₃ h * dMin ≤ ξ ∧ ξ ≤ gainB w₁ w₂ w₃ h * dMax := by
    rw [abs_le] at hξ_abs
    refine ⟨?_, ?_⟩
    · have : min dMax (-dMin) ≤ -dMin := min_le_right _ _
      nlinarith [hb_pos.le]
    · have : min dMax (-dMin) ≤ dMax := min_le_left _ _
      nlinarith [hb_pos.le]
  rw [hdecomp]
  refine ⟨?_, ?_⟩
  · nlinarith [hr_mem.1, hξ_bounds.1]
  · nlinarith [hr_mem.2, hξ_bounds.2]

/-- Whenever a one-step horizon-`1` trajectory `(δ, dδ, u)` uses the unconstrained optimal
action `u 0 = unconstrainedControlLaw ...`, it globally minimizes `mpcCost` among all one-step
trajectories (`Problem \ref{Discrete}`), hence a fortiori among all admissible trajectories in
`inAdmissibleSet`. -/
theorem constrained_mpcCost_le_of_unconstrained_admissible {N : ℕ} {w₁ w₂ w₃ h : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃)
    {N_i : Finset (Fin N)} (hN_i : N_i.Nonempty)
    (δPrev dδPrev α : ℝ) (δOthers : Fin N → Fin 2 → ℝ)
    (δ dδ : Fin 2 → ℝ) (u : Fin 1 → ℝ)
    (hdyn : satisfiesHorizonDynamics h (δPrev - α) dδPrev δ dδ u)
    (hu : u 0 = unconstrainedControlLaw w₁ w₂ w₃ h N_i δPrev dδPrev α (fun j ↦ δOthers j 1))
    (δ' dδ' : Fin 2 → ℝ) (u' : Fin 1 → ℝ)
    (hdyn' : satisfiesHorizonDynamics h (δPrev - α) dδPrev δ' dδ' u') :
    mpcCost w₁ w₂ w₃ N_i δ dδ u δOthers ≤ mpcCost w₁ w₂ w₃ N_i δ' dδ' u' δOthers := by
  rw [mpcCost_horizonOne_eq_unconstrainedCostK1 w₁ w₂ w₃ h N_i δPrev dδPrev α δ dδ u δOthers hdyn,
    mpcCost_horizonOne_eq_unconstrainedCostK1 w₁ w₂ w₃ h N_i δPrev dδPrev α δ' dδ' u' δOthers hdyn',
    hu]
  linarith [unconstrainedCostK1_minimizer (h := h) hw₁ hw₂ hw₃ hN_i
    δPrev dδPrev α (fun j ↦ δOthers j 1) (u' 0)]

/-- **Theorem 2**:
Suppose Assumptions 1–2 (`\ref{ass:graph}` and `\ref{ass:tracking}`) hold, the physical rate and
acceleration bounds satisfy `\dot{\gamma}_{i,\min} < 1 < \dot{\gamma}_{i,\max}` and
`\ddot{\gamma}_{i,\max} > 0` (`\eqref{gammadotconst}`–`\eqref{gammaddotconst}`), and the initial
predicted rates satisfy `\dot{\delta}_{i,\min} \le \dot{\delta}_{i,1}^0 \le \dot{\delta}_{i,\max}`.
Then for sufficiently small `h > 0`, there exist constants `\nu_h > 0` and `d_h > 0` such that,
whenever `\max\{\|\Delta^0\|_\infty, \|\dot{\Delta}^0\|_\infty\} < \nu_h` and `0 < d < d_h`,
the unconstrained `K = 1` DMPC solution satisfies all rate and input constraints of
`Problem \ref{Discrete}` (`inAdmissibleSet`) for every `k ≥ 1` and `i = 1, …, N` (hence solves
`Problem \ref{Discrete}` globally at every step) and achieves the exponential convergence bounds
`\eqref{eq:teo1}`. -/
theorem theorem_main {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hN : 2 ≤ N) (hG : G.Connected) {w₁ w₂ w₃ ν : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) (hν : 0 < ν)
    (γdotMin γdotMax γddotMax : Fin N → ℝ)
    (hγdotMin : ∀ i : Fin N, γdotMin i < 1)
    (hγdotMax : ∀ i : Fin N, 1 < γdotMax i)
    (hγddotMax : ∀ i : Fin N, 0 < γddotMax i) :
    ∃ h₀ > 0, ∀ h : ℝ, 0 < h → h < h₀ →
      ∃ ν_h > 0, ∃ d_h > 0,
        ∀ (δ0 dδ0 : Fin N → ℝ) (α : ℕ → Fin N → ℝ) (d : ℝ),
          (∀ i : Fin N, devRateMin (γdotMin i) ≤ dδ0 i ∧ dδ0 i ≤ devRateMax (γdotMax i)) →
          max ‖δ0‖ ‖dδ0‖ < ν_h →
          0 < d →
          d < d_h →
          (∀ (k : ℕ) (i : Fin N), |α k i| ≤ d * Real.exp (-ν * (k : ℝ) * h)) →
          (∀ (k : ℕ) (i : Fin N),
            devRateMin (γdotMin i) ≤ unconstrainedRateDelta G w₁ w₂ w₃ h δ0 dδ0 α (k + 1) i ∧
            unconstrainedRateDelta G w₁ w₂ w₃ h δ0 dδ0 α (k + 1) i ≤ devRateMax (γdotMax i) ∧
            |unconstrainedControl G w₁ w₂ w₃ h δ0 dδ0 α k i| ≤ γddotMax i ∧
            inAdmissibleSet (devRateMin (γdotMin i)) (devRateMax (γdotMax i)) (γddotMax i)
              (fun τ : Fin 2 ↦ if τ = 0 then unconstrainedStepRate0 G w₁ w₂ w₃ h δ0 dδ0 α k i
                else unconstrainedRateDelta G w₁ w₂ w₃ h δ0 dδ0 α (k + 1) i)
              (fun _ : Fin 1 ↦ unconstrainedControl G w₁ w₂ w₃ h δ0 dδ0 α k i)) ∧
          (∃ r_h : ℝ, 0 < r_h ∧ r_h < 1 ∧ ∃ M₀ > 0, ∃ dM₀ > 0,
            ∀ (k : ℕ) (i j : Fin N),
              |unconstrainedStepDelta0 G w₁ w₂ w₃ h δ0 dδ0 α k i -
                unconstrainedStepDelta0 G w₁ w₂ w₃ h δ0 dδ0 α k j| ≤ M₀ * r_h ^ (k + 1) ∧
              |unconstrainedStepRate0 G w₁ w₂ w₃ h δ0 dδ0 α k i| ≤ dM₀ * r_h ^ (k + 1)) := by
  have hNonempty : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let rBar : Fin N → ℝ := fun i ↦
    max |devRateMin (γdotMin i)| (devRateMax (γdotMax i))
  let rSym : Fin N → ℝ := fun i ↦
    min (devRateMax (γdotMax i)) (-devRateMin (γdotMin i))
  have hrBar_pos : ∀ i : Fin N, 0 < rBar i := by
    intro i
    have : 0 < devRateMax (γdotMax i) := by
      simp only [devRateMax_def]
      linarith [hγdotMax i]
    exact lt_of_lt_of_le this (le_max_right _ _)
  have hrSym_pos : ∀ i : Fin N, 0 < rSym i := by
    intro i
    refine lt_min ?_ ?_
    · simp only [devRateMax_def]; linarith [hγdotMax i]
    · simp only [devRateMin_def]; linarith [hγdotMin i]
  let hAgent : Fin N → ℝ := fun i ↦
    γddotMax i * w₃ / (2 * (w₂ + w₁ / 2) * rBar i + 1)
  have hhAgent_pos : ∀ i : Fin N, 0 < hAgent i := fun i ↦
    div_pos (mul_pos (hγddotMax i) hw₃) (by positivity [hrBar_pos i])
  let hMinAgent : ℝ := Finset.univ.inf' Finset.univ_nonempty hAgent
  have hhMinAgent_pos : 0 < hMinAgent :=
    (Finset.lt_inf'_iff _).mpr fun i _ ↦ hhAgent_pos i
  obtain ⟨h₁, hh₁_pos, hthm1⟩ := theorem_unconstraint G hN hG hw₁ hw₂ hw₃ hν
  let h₀ : ℝ := min (min 1 (w₃ / (w₁ + 1))) (min hMinAgent h₁)
  have hh₀_pos : 0 < h₀ :=
    lt_min (lt_min zero_lt_one (div_pos hw₃ (by linarith))) (lt_min hhMinAgent_pos hh₁_pos)
  refine ⟨h₀, hh₀_pos, fun h hh0 hhlt ↦ ?_⟩
  have hh_lt_one : h < 1 := lt_of_lt_of_le hhlt (le_trans (min_le_left _ _) (min_le_left _ _))
  have hh_lt_ratio : h < w₃ / (w₁ + 1) :=
    lt_of_lt_of_le hhlt (le_trans (min_le_left _ _) (min_le_right _ _))
  have hh_lt_agent : h < hMinAgent :=
    lt_of_lt_of_le hhlt (le_trans (min_le_right _ _) (min_le_left _ _))
  have hh_lt_h₁ : h < h₁ :=
    lt_of_lt_of_le hhlt (le_trans (min_le_right _ _) (min_le_right _ _))
  have hh4_le_h : h ^ 4 ≤ h := by
    have hh2 : h ^ 2 ≤ h := by nlinarith
    have hh3 : h ^ 3 ≤ h := by nlinarith
    nlinarith
  have hh4 : w₁ * h ^ 4 < 4 * w₃ := by
    have h1 : h * (w₁ + 1) < w₃ := (lt_div_iff₀ (by linarith)).mp hh_lt_ratio
    nlinarith
  have hq_mem := one_sub_h_mul_gainB_mem_Ioo hw₁ hw₂ hw₃ hh0 hh4
  have ha_pos := gainA_pos hw₁ hw₂ hw₃ hh0.ne'
  have hb_pos := gainB_pos hw₁ hw₂ hw₃ hh0
  have hb_rBar_lt : ∀ i : Fin N, gainB w₁ w₂ w₃ h * rBar i < γddotMax i := by
    intro i
    have hh_i : h < hAgent i := lt_of_lt_of_le hh_lt_agent (Finset.inf'_le _ (Finset.mem_univ i))
    have hh3_le_h : h ^ 3 ≤ h := by
      have hh2 : h ^ 2 ≤ h := by nlinarith
      nlinarith
    have hden_ge : w₃ ≤ quadDenom w₁ w₂ w₃ h := by
      simp only [quadDenom_def]
      have : 0 < h ^ 2 := sq_pos_of_ne_zero hh0.ne'
      have : 0 < h ^ 4 := pow_pos hh0 4
      nlinarith
    have hb_le : gainB w₁ w₂ w₃ h ≤ ((w₂ + w₁ / 2) / w₃) * h := by
      rw [gainB_def]
      calc (w₂ * h + w₁ * (h ^ 3 / 2)) / quadDenom w₁ w₂ w₃ h
          ≤ (w₂ * h + w₁ * (h / 2)) / quadDenom w₁ w₂ w₃ h :=
            div_le_div_of_nonneg_right (by nlinarith) (quadDenom_pos hw₁ hw₂ hw₃ h).le
        _ ≤ (w₂ * h + w₁ * (h / 2)) / w₃ :=
            div_le_div_of_nonneg_left (by positivity) hw₃ hden_ge
        _ = ((w₂ + w₁ / 2) / w₃) * h := by ring
    have hmul : h * (2 * (w₂ + w₁ / 2) * rBar i + 1) < γddotMax i * w₃ :=
      (lt_div_iff₀ (by positivity [hrBar_pos i])).mp hh_i
    have hdiv : ((w₂ + w₁ / 2) / w₃) * h * rBar i < γddotMax i := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ hw₃]
      have hnonneg : 0 ≤ (w₂ + w₁ / 2) * rBar i * h := mul_nonneg (by positivity) hh0.le
      linarith
    calc gainB w₁ w₂ w₃ h * rBar i
        ≤ ((w₂ + w₁ / 2) / w₃) * h * rBar i :=
          mul_le_mul_of_nonneg_right hb_le (hrBar_pos i).le
      _ < γddotMax i := hdiv
  obtain ⟨S₁, hS₁_pos, S₂, hS₂_pos, hunif⟩ :=
    uniform_delta_difference_bound G hN hG hw₁ hw₂ hw₃ hν hh0 hh4
  let marginAgent : Fin N → ℝ := fun i ↦
    min (γddotMax i - gainB w₁ w₂ w₃ h * rBar i) (gainB w₁ w₂ w₃ h * rSym i)
  have hmarginAgent_pos : ∀ i : Fin N, 0 < marginAgent i := fun i ↦
    lt_min (sub_pos.mpr (hb_rBar_lt i)) (mul_pos hb_pos (hrSym_pos i))
  let margin : ℝ := Finset.univ.inf' Finset.univ_nonempty marginAgent
  have hmargin_pos : 0 < margin :=
    (Finset.lt_inf'_iff _).mpr fun i _ ↦ hmarginAgent_pos i
  let ν_h : ℝ := margin / (2 * gainA w₁ w₂ w₃ h * S₁)
  let d_h : ℝ := margin / (2 * gainA w₁ w₂ w₃ h * (S₂ + 1))
  have hν_pos : 0 < ν_h := div_pos hmargin_pos (by positivity)
  have hd_pos : 0 < d_h := div_pos hmargin_pos (by positivity)
  refine ⟨ν_h, hν_pos, d_h, hd_pos, fun δ0 dδ0 α d hdδ0_init hinit_lt hd0 hd_lt hα ↦ ?_⟩
  have hbudget :
      gainA w₁ w₂ w₃ h * (S₁ * max ‖δ0‖ ‖dδ0‖ + S₂ * d) + gainA w₁ w₂ w₃ h * d ≤ margin := by
    have h1 : gainA w₁ w₂ w₃ h * S₁ * max ‖δ0‖ ‖dδ0‖ < margin / 2 := by
      have hmul : max ‖δ0‖ ‖dδ0‖ * (2 * gainA w₁ w₂ w₃ h * S₁) < margin :=
        (lt_div_iff₀ (by positivity)).mp hinit_lt
      linarith
    have h2 : gainA w₁ w₂ w₃ h * (S₂ + 1) * d < margin / 2 := by
      have hmul : d * (2 * gainA w₁ w₂ w₃ h * (S₂ + 1)) < margin :=
        (lt_div_iff₀ (by positivity)).mp hd_lt
      linarith
    linarith
  have hα_le_d : ∀ (k : ℕ) (i : Fin N), |α k i| ≤ d := by
    intro k i
    refine (hα k i).trans ?_
    have hexp_le_one : Real.exp (-ν * (k : ℝ) * h) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ ν * (k : ℝ) * h := mul_nonneg (mul_nonneg hν.le (Nat.cast_nonneg k)) hh0.le
      linarith
    exact mul_le_of_le_one_right hd0.le hexp_le_one
  have hrate_abs_le_rBar : ∀ {i : Fin N} {x : ℝ},
      devRateMin (γdotMin i) ≤ x ∧ x ≤ devRateMax (γdotMax i) → |x| ≤ rBar i := by
    intro i x hx
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have : -rBar i ≤ -|devRateMin (γdotMin i)| := neg_le_neg (le_max_left _ _)
      linarith [neg_abs_le (devRateMin (γdotMin i))]
    · exact hx.2.trans (le_max_right _ _)
  have hind : ∀ k : ℕ,
      (∀ i : Fin N,
        devRateMin (γdotMin i) ≤ unconstrainedRateDelta G w₁ w₂ w₃ h δ0 dδ0 α k i ∧
        unconstrainedRateDelta G w₁ w₂ w₃ h δ0 dδ0 α k i ≤ devRateMax (γdotMax i)) ∧
      (∀ i : Fin N,
        |unconstrainedControl G w₁ w₂ w₃ h δ0 dδ0 α k i| ≤ γddotMax i) := by
    intro k
    induction k with
    | zero =>
      have h0 : ∀ i : Fin N,
          devRateMin (γdotMin i) ≤ unconstrainedRateDelta G w₁ w₂ w₃ h δ0 dδ0 α 0 i ∧
          unconstrainedRateDelta G w₁ w₂ w₃ h δ0 dδ0 α 0 i ≤ devRateMax (γdotMax i) := fun i ↦ by
        simpa [unconstrainedRateDelta_zero] using hdδ0_init i
      refine ⟨h0, fun i ↦ ?_⟩
      have hmargin_i : margin ≤ marginAgent i := Finset.inf'_le _ (Finset.mem_univ i)
      simpa [unconstrainedControl_def, unconstrainedControlVec_apply] using
        abs_unconstrainedControlLaw_le_of_margin G hN hG ha_pos hb_pos
          (hmargin_i.trans (min_le_left _ _)) hbudget i
          (fun j _ ↦ hunif δ0 dδ0 α d hd0 hα i j 0)
          (hrate_abs_le_rBar (h0 i)) (hα_le_d 1 i)
    | succ k ih =>
      have hrate_succ : ∀ i : Fin N,
          devRateMin (γdotMin i) ≤ unconstrainedRateDelta G w₁ w₂ w₃ h δ0 dδ0 α (k + 1) i ∧
          unconstrainedRateDelta G w₁ w₂ w₃ h δ0 dδ0 α (k + 1) i ≤ devRateMax (γdotMax i) := by
        intro i
        have hmargin_i : margin ≤ marginAgent i := Finset.inf'_le _ (Finset.mem_univ i)
        simpa [unconstrainedRateDelta_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          unconstrainedControl_def, unconstrainedControlVec_apply] using
          unconstrainedRate_step_mem_Icc_of_margin G hN hG ha_pos hb_pos hq_mem.1 hh0
            (hmargin_i.trans (min_le_right _ _)) hbudget i
            (fun j _ ↦ hunif δ0 dδ0 α d hd0 hα i j k)
            (ih.1 i) (hα_le_d (k + 1) i)
      refine ⟨hrate_succ, fun i ↦ ?_⟩
      have hmargin_i : margin ≤ marginAgent i := Finset.inf'_le _ (Finset.mem_univ i)
      simpa [unconstrainedControl_def, unconstrainedControlVec_apply] using
        abs_unconstrainedControlLaw_le_of_margin G hN hG ha_pos hb_pos
          (hmargin_i.trans (min_le_left _ _)) hbudget i
          (fun j _ ↦ hunif δ0 dδ0 α d hd0 hα i j (k + 1))
          (hrate_abs_le_rBar (hrate_succ i)) (hα_le_d (k + 2) i)
  have hfeas : ∀ (k : ℕ) (i : Fin N),
      devRateMin (γdotMin i) ≤ unconstrainedRateDelta G w₁ w₂ w₃ h δ0 dδ0 α (k + 1) i ∧
      unconstrainedRateDelta G w₁ w₂ w₃ h δ0 dδ0 α (k + 1) i ≤ devRateMax (γdotMax i) ∧
      |unconstrainedControl G w₁ w₂ w₃ h δ0 dδ0 α k i| ≤ γddotMax i ∧
      inAdmissibleSet (devRateMin (γdotMin i)) (devRateMax (γdotMax i)) (γddotMax i)
        (fun τ : Fin 2 ↦ if τ = 0 then unconstrainedStepRate0 G w₁ w₂ w₃ h δ0 dδ0 α k i
          else unconstrainedRateDelta G w₁ w₂ w₃ h δ0 dδ0 α (k + 1) i)
        (fun _ : Fin 1 ↦ unconstrainedControl G w₁ w₂ w₃ h δ0 dδ0 α k i) := by
    intro k i
    have hk0 := (hind k).1 i
    have hk1 := (hind (k + 1)).1 i
    have hu := (hind k).2 i
    refine ⟨hk1.1, hk1.2, hu, ?_⟩
    refine ⟨fun τ ↦ ?_, fun τ ↦ ?_⟩
    · fin_cases τ
      · simpa [unconstrainedStepRate0_def] using hk0
      · simpa using hk1
    · fin_cases τ
      · exact hu
  obtain ⟨r_h, hr_pos, hr_lt_one, M₀, hM₀_pos, dM₀, hdM₀_pos, hstep, _, _⟩ :=
    hthm1 h hh0 hh_lt_h₁ δ0 dδ0 α d hd0 hα
  exact ⟨hfeas, r_h, hr_pos, hr_lt_one, M₀, hM₀_pos, dM₀, hdM₀_pos, hstep⟩

end ConstrainedConvergence

/-! ### 5. Joint Non-Vacuity Witness on `pathGraphThree` (`P₃`) -/

section NonVacuity

/-- Concrete non-vacuity check on the non-regular connected path graph `pathGraphThree` (`P₃` on
`Fin 3`): there exist `h > 0`, `ν_h > 0`, `d_h > 0`, nontrivial initial deviations `δ0 ≠ 0`,
`dδ0 ≠ 0`, and a strictly nonzero exponentially decaying path-following correction `α` satisfying
all hypotheses of `theorem_main` simultaneously. -/
theorem pathGraphThree_joint_hypotheses_nonvacuous :
    ∃ (h ν_h d_h : ℝ) (δ0 dδ0 : Fin 3 → ℝ) (α : ℕ → Fin 3 → ℝ),
      0 < h ∧ 0 < ν_h ∧ 0 < d_h ∧ δ0 ≠ 0 ∧ dδ0 ≠ 0 ∧ α 0 0 ≠ 0 ∧
      (∀ i : Fin 3, devRateMin (1 / 2) ≤ dδ0 i ∧ dδ0 i ≤ devRateMax (3 / 2)) ∧
      max ‖δ0‖ ‖dδ0‖ < ν_h ∧
      (∀ (k : ℕ) (i : Fin 3), |α k i| ≤ (d_h / 2) * Real.exp (-1 * (k : ℝ) * h)) := by
  obtain ⟨h₀, hh₀_pos, hmain⟩ :=
    theorem_main pathGraphThree (by omega) connected_pathGraphThree
      zero_lt_one zero_lt_one zero_lt_one zero_lt_one
      (fun _ ↦ 1 / 2) (fun _ ↦ 3 / 2) (fun _ ↦ 1)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ zero_lt_one)
  let h : ℝ := h₀ / 2
  have hh0 : 0 < h := by dsimp only [h]; linarith
  have hhlt : h < h₀ := by dsimp only [h]; linarith
  obtain ⟨ν_h, hν_pos, d_h, hd_pos, _⟩ := hmain h hh0 hhlt
  let ε : ℝ := min (ν_h / 4) (1 / 4)
  have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
  let δ0 : Fin 3 → ℝ := fun i ↦ if i = 0 then ε else 0
  let dδ0 : Fin 3 → ℝ := fun i ↦ if i = 1 then ε else 0
  let α : ℕ → Fin 3 → ℝ := fun k _ ↦ (d_h / 2) * Real.exp (-1 * (k : ℝ) * h)
  have hδ0_ne : δ0 ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [δ0] at this
    linarith
  have hdδ0_ne : dδ0 ≠ 0 := by
    intro h0
    have := congrFun h0 1
    simp [dδ0] at this
    linarith
  have hα00 : α 0 0 ≠ 0 := by
    simp [α]
    linarith
  have hδ0_norm : ‖δ0‖ ≤ ε := by
    refine (pi_norm_le_iff_of_nonneg hε_pos.le).mpr fun i ↦ ?_
    fin_cases i <;> simp [δ0, Real.norm_eq_abs, abs_of_pos hε_pos, hε_pos.le]
  have hdδ0_norm : ‖dδ0‖ ≤ ε := by
    refine (pi_norm_le_iff_of_nonneg hε_pos.le).mpr fun i ↦ ?_
    fin_cases i <;> simp [dδ0, Real.norm_eq_abs, abs_of_pos hε_pos, hε_pos.le]
  refine ⟨h, ν_h, d_h, δ0, dδ0, α, hh0, hν_pos, hd_pos, hδ0_ne, hdδ0_ne, hα00, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [devRateMin_def, devRateMax_def, dδ0] <;>
      constructor <;> linarith [show ε ≤ 1 / 4 from min_le_right _ _]
  · have hε_lt : ε < ν_h := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    exact lt_of_le_of_lt (max_le hδ0_norm hdδ0_norm) hε_lt
  · intro k _
    simp only [α]
    exact le_of_eq (abs_of_pos (mul_pos (by linarith) (Real.exp_pos _)))

end NonVacuity

end Papers.arxiv_2603_24748
