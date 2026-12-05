module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wing-Chau Ng, Scott Yam, "On the Bit Error
   Rate Fluctuation Induced by Multipath Interference in the Coherent Regime for Intra Data
   Center Applications", arXiv:2603.20995 (v1), https://arxiv.org/abs/2603.20995v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_20995/README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2603_20995.PhasorModel

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

/-!
# Phase-Offset-Induced PAM-4 Constellation Dilation, Contraction, and BER Fluctuation Bounds

This module formalizes the mathematical analysis of Section 2.1 and Section 3 of Wing-Chau Ng and
Scott Yam, *On the Bit Error Rate Fluctuation Induced by Multipath Interference in the Coherent
Regime for Intra Data Center Applications* (`arXiv:2603.20995v1`), under standard Lean axioms.

## Main declarations

- **Equally-spaced modulated PAM-4 reference curves
  (`Papers.arxiv_2603_20995.mpiReferenceLevel`)**:
  - `Papers.arxiv_2603_20995.mpiReferenceLevel`,
    `Papers.arxiv_2603_20995.mpiReferenceLevel_def`,
    `Papers.arxiv_2603_20995.mpiReferenceLevel_succ_sub`.
- **Mean-field MPI-impaired PAM-4 constellation levels
  (`Papers.arxiv_2603_20995.mpiConstellationLevel`)**:
  - `Papers.arxiv_2603_20995.mpiConstellationLevel`,
    `Papers.arxiv_2603_20995.mpiConstellationLevel_def`,
    `Papers.arxiv_2603_20995.mpiConstellationLevel_eq_receivedSignal`,
    `Papers.arxiv_2603_20995.mpiConstellationLevel_two`,
    `Papers.arxiv_2603_20995.mpiConstellationLevel_three`.
- **Self-amplitude modulation increment (`Papers.arxiv_2603_20995.samIncrement`)**:
  - `Papers.arxiv_2603_20995.samIncrement`, `Papers.arxiv_2603_20995.samIncrement_def`,
    `Papers.arxiv_2603_20995.samIncrement_zero`, `Papers.arxiv_2603_20995.samIncrement_one`,
    `Papers.arxiv_2603_20995.samIncrement_two`, `Papers.arxiv_2603_20995.samIncrement_pos`,
    `Papers.arxiv_2603_20995.samIncrement_nonneg`,
    `Papers.arxiv_2603_20995.samIncrement_eq_inv_add_sqrt`,
    `Papers.arxiv_2603_20995.samIncrement_strictAnti`,
    `Papers.arxiv_2603_20995.samIncrement_le_samIncrement_zero`,
    `Papers.arxiv_2603_20995.samIncrement_lt_inv_two_sqrt`.
- **Constellation dilation and contraction (`Papers.arxiv_2603_20995.mpiAdjacentDistance`)**:
  - `Papers.arxiv_2603_20995.mpiAdjacentDistance`,
    `Papers.arxiv_2603_20995.mpiAdjacentDistance_def`,
    `Papers.arxiv_2603_20995.mpiAdjacentDistance_eq`,
    `Papers.arxiv_2603_20995.mpiAdjacentDistance_two_eq`,
    `Papers.arxiv_2603_20995.mpiAdjacentDistance_zero_zero`,
    `Papers.arxiv_2603_20995.mpiAdjacentDistance_two_zero_zero`,
    `Papers.arxiv_2603_20995.one_lt_mpiAdjacentDistance_zero_zero`,
    `Papers.arxiv_2603_20995.mpiAdjacentDistance_pi_div_two_zero`,
    `Papers.arxiv_2603_20995.mpiAdjacentDistance_pi_zero`,
    `Papers.arxiv_2603_20995.mpiAdjacentDistance_two_pi_zero`,
    `Papers.arxiv_2603_20995.mpiAdjacentDistance_pi_zero_lt_one`,
    `Papers.arxiv_2603_20995.mpiAdjacentDistance_pi_zero_le`,
    `Papers.arxiv_2603_20995.mpiAdjacentDistance_le_zero_zero`,
    `Papers.arxiv_2603_20995.mpiAdjacentDistance_mem_Icc`,
    `Papers.arxiv_2603_20995.mpiAdjacentDistance_pos_of_rho_le`,
    `Papers.arxiv_2603_20995.mpiConstellationLevel_strictMono_of_rho_le`.
- **Principal phase-offset grid and coherent-regime BER fluctuation bounds**:
  - `Papers.arxiv_2603_20995.principalPhaseOffset`,
    `Papers.arxiv_2603_20995.principalPhaseOffset_def`,
    `Papers.arxiv_2603_20995.principalPhaseOffset_zero`,
    `Papers.arxiv_2603_20995.principalPhaseOffset_one`,
    `Papers.arxiv_2603_20995.principalPhaseOffset_two`,
    `Papers.arxiv_2603_20995.principalPhaseOffset_three`,
    `Papers.arxiv_2603_20995.principalPhaseOffset_four`,
    `Papers.arxiv_2603_20995.strictMono_principalPhaseOffset`,
    `Papers.arxiv_2603_20995.principalPhaseOffset_mem_Icc`,
    `Papers.arxiv_2603_20995.strictAnti_mpiEnvelope_principalPhaseOffset`,
    `Papers.arxiv_2603_20995.strictAnti_mpiAdjacentDistance_principalPhaseOffset`,
    `Papers.arxiv_2603_20995.eyeErrorProb`, `Papers.arxiv_2603_20995.eyeErrorProb_def`,
    `Papers.arxiv_2603_20995.pam4CoherentBer`, `Papers.arxiv_2603_20995.pam4CoherentBer_def`,
    `Papers.arxiv_2603_20995.eyeErrorProb_zero_le`,
    `Papers.arxiv_2603_20995.eyeErrorProb_le_pi`,
    `Papers.arxiv_2603_20995.pam4CoherentBer_zero_le`,
    `Papers.arxiv_2603_20995.pam4CoherentBer_le_pi`,
    `Papers.arxiv_2603_20995.pam4CoherentBer_mem_Icc`,
    `Papers.arxiv_2603_20995.strictMono_pam4CoherentBer_principalPhaseOffset`.
- **Decorrelation-regime ($L \gg L_c$) phase-averaging invariance**:
  - `Papers.arxiv_2603_20995.periodic_mpiEnvelope`,
    `Papers.arxiv_2603_20995.intervalIntegral_mpiEnvelope_eq_zero`,
    `Papers.arxiv_2603_20995.phaseAvg_mpiConstellationLevel`,
    `Papers.arxiv_2603_20995.phaseAvg_mpiAdjacentDistance`,
    `Papers.arxiv_2603_20995.intervalIntegral_comp_mpiEnvelope_eq`,
    `Papers.arxiv_2603_20995.intervalIntegral_pam4CoherentBer_eq`.
- **Link-level methods and benchmark instantiations**:
  - `Papers.arxiv_2603_20995.OpticalMpiLink.constellationLevel`,
    `Papers.arxiv_2603_20995.OpticalMpiLink.constellationLevel_def`,
    `Papers.arxiv_2603_20995.OpticalMpiLink.adjacentDistance`,
    `Papers.arxiv_2603_20995.OpticalMpiLink.adjacentDistance_def`,
    `Papers.arxiv_2603_20995.OpticalMpiLink.coherentBer`,
    `Papers.arxiv_2603_20995.OpticalMpiLink.coherentBer_def`,
    `Papers.arxiv_2603_20995.OpticalMpiLink.adjacentDistance_mem_Icc`,
    `Papers.arxiv_2603_20995.OpticalMpiLink.coherentBer_mem_Icc`,
    `Papers.arxiv_2603_20995.paperNominalLink_adjacentDistance_dilation`,
    `Papers.arxiv_2603_20995.paperNominalLink_adjacentDistance_contraction`,
    `Papers.arxiv_2603_20995.paperNominalLink_adjacentDistance_pos`,
    `Papers.arxiv_2603_20995.paperBenchmarkLink_adjacentDistance_dilation`,
    `Papers.arxiv_2603_20995.paperBenchmarkLink_adjacentDistance_contraction`,
    `Papers.arxiv_2603_20995.paperBenchmarkLink_adjacentDistance_pos`.

## Source correspondence

From `OPTICAmeetings.tex` (`arXiv:2603.20995v1`):

- Section 2.1 and Figure 1:
  `Papers.arxiv_2603_20995.mpiReferenceLevel`,
  `Papers.arxiv_2603_20995.mpiReferenceLevel_succ_sub`,
  `Papers.arxiv_2603_20995.mpiConstellationLevel`,
  `Papers.arxiv_2603_20995.mpiConstellationLevel_two`,
  `Papers.arxiv_2603_20995.mpiConstellationLevel_three`,
  `Papers.arxiv_2603_20995.samIncrement`,
  `Papers.arxiv_2603_20995.mpiAdjacentDistance`,
  `Papers.arxiv_2603_20995.mpiAdjacentDistance_eq`,
  `Papers.arxiv_2603_20995.mpiAdjacentDistance_two_eq`,
  `Papers.arxiv_2603_20995.mpiAdjacentDistance_two_zero_zero`,
  `Papers.arxiv_2603_20995.mpiAdjacentDistance_two_pi_zero`,
  `Papers.arxiv_2603_20995.one_lt_mpiAdjacentDistance_zero_zero`,
  `Papers.arxiv_2603_20995.mpiAdjacentDistance_pi_zero_lt_one`,
  `Papers.arxiv_2603_20995.mpiAdjacentDistance_mem_Icc`.
- Section 3 and Figure 2:
  `Papers.arxiv_2603_20995.principalPhaseOffset`,
  `Papers.arxiv_2603_20995.strictAnti_mpiAdjacentDistance_principalPhaseOffset`,
  `Papers.arxiv_2603_20995.eyeErrorProb`,
  `Papers.arxiv_2603_20995.pam4CoherentBer`,
  `Papers.arxiv_2603_20995.pam4CoherentBer_mem_Icc`,
  `Papers.arxiv_2603_20995.strictMono_pam4CoherentBer_principalPhaseOffset`,
  `Papers.arxiv_2603_20995.intervalIntegral_mpiEnvelope_eq_zero`,
  `Papers.arxiv_2603_20995.phaseAvg_mpiConstellationLevel`,
  `Papers.arxiv_2603_20995.phaseAvg_mpiAdjacentDistance`,
  `Papers.arxiv_2603_20995.intervalIntegral_pam4CoherentBer_eq`,
  `Papers.arxiv_2603_20995.paperBenchmarkLink_adjacentDistance_pos`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_20995

open MeasureTheory intervalIntegral

/-! ### 1. Equally-spaced modulated PAM-4 reference curves (Section 2.1, Figure 1) -/

/-- Equally-spaced PAM-4 reference curve `d(i) + Vb + 2 * ρ * B(Φ, Δθ)` from Section 2.1 and
Figure 1, obtained by common-mode modulation of the shifted PAM-4 constellation without
self-amplitude modulation. -/
noncomputable def mpiReferenceLevel (Vb : ℝ) (i : Fin 4) (ρ Φ Δθ : ℝ) : ℝ :=
  pam4Level i + Vb + 2 * ρ * mpiEnvelope Φ Δθ

/-- Definitional unfolding of `Papers.arxiv_2603_20995.mpiReferenceLevel`. -/
theorem mpiReferenceLevel_def (Vb : ℝ) (i : Fin 4) (ρ Φ Δθ : ℝ) :
    mpiReferenceLevel Vb i ρ Φ Δθ = pam4Level i + Vb + 2 * ρ * mpiEnvelope Φ Δθ := rfl

/-- Without self-amplitude modulation, adjacent levels of
`Papers.arxiv_2603_20995.mpiReferenceLevel` preserve constant unit Euclidean spacing `1` for
all phase offsets `Φ` and phase-noise differences `Δθ`. -/
@[simp] theorem mpiReferenceLevel_succ_sub (Vb : ℝ) (k : Fin 3) (ρ Φ Δθ : ℝ) :
    mpiReferenceLevel Vb k.succ ρ Φ Δθ - mpiReferenceLevel Vb k.castSucc ρ Φ Δθ = 1 := by
  rw [mpiReferenceLevel_def, mpiReferenceLevel_def]
  have h := pam4Level_succ_sub k
  linarith

/-! ### 2. Mean-field MPI-impaired PAM-4 constellation levels (Section 2.1) -/

/-- Mean-field MPI-impaired PAM-4 constellation level
`R_i = d(i) + Vb + 2 * ρ * √(Vb + d(i)) * √Vb * B(Φ, Δθ)` from Section 2.1, when the
cross-amplitude modulation factor `√(Vb + d(t - τ))` averages to `√Vb`. -/
noncomputable def mpiConstellationLevel (Vb : ℝ) (i : Fin 4) (ρ Φ Δθ : ℝ) : ℝ :=
  pam4Level i + Vb + 2 * ρ * Real.sqrt (Vb + pam4Level i) * Real.sqrt Vb * mpiEnvelope Φ Δθ

/-- Definitional unfolding of `Papers.arxiv_2603_20995.mpiConstellationLevel`. -/
theorem mpiConstellationLevel_def (Vb : ℝ) (i : Fin 4) (ρ Φ Δθ : ℝ) :
    mpiConstellationLevel Vb i ρ Φ Δθ =
      pam4Level i + Vb +
        2 * ρ * Real.sqrt (Vb + pam4Level i) * Real.sqrt Vb * mpiEnvelope Φ Δθ := rfl

/-- `Papers.arxiv_2603_20995.mpiConstellationLevel` coincides with the general
`Papers.arxiv_2603_20995.receivedSignal` of Section 2 when the delayed symbol equals the
zero-mean average `0` and additive receiver noise is `0`. -/
theorem mpiConstellationLevel_eq_receivedSignal (Vb : ℝ) (i : Fin 4) (ρ Φ θ θDelayed : ℝ) :
    mpiConstellationLevel Vb i ρ Φ (θ - θDelayed) =
      receivedSignal Vb (pam4Level i) 0 ρ Φ θ θDelayed 0 := by
  rw [mpiConstellationLevel_def, receivedSignal_def, mpiBiasFluctuation_def, add_zero, add_zero]

/-- Explicit Section 2.1 formula for the received level `R₂` of transmitted PAM-4 symbol `"0.5"`
(`i = 2`): `R₂ = 1 / 2 + Vb + 2 * ρ * √(Vb + 1 / 2) * √Vb * B(Φ, Δθ)`. -/
theorem mpiConstellationLevel_two (Vb ρ Φ Δθ : ℝ) :
    mpiConstellationLevel Vb 2 ρ Φ Δθ =
      (1 / 2 : ℝ) + Vb +
        2 * ρ * Real.sqrt (Vb + 1 / 2) * Real.sqrt Vb * mpiEnvelope Φ Δθ := by
  rw [mpiConstellationLevel_def, pam4Level_two]

/-- Explicit Section 2.1 formula for the received level `R₃` of transmitted PAM-4 symbol `"1.5"`
(`i = 3`): `R₃ = 3 / 2 + Vb + 2 * ρ * √(Vb + 3 / 2) * √Vb * B(Φ, Δθ)`. -/
theorem mpiConstellationLevel_three (Vb ρ Φ Δθ : ℝ) :
    mpiConstellationLevel Vb 3 ρ Φ Δθ =
      (3 / 2 : ℝ) + Vb +
        2 * ρ * Real.sqrt (Vb + 3 / 2) * Real.sqrt Vb * mpiEnvelope Φ Δθ := by
  rw [mpiConstellationLevel_def, pam4Level_three]

/-! ### 3. Self-amplitude modulation increment across adjacent PAM-4 symbols -/

/-- Self-amplitude modulation square-root increment
`√(Vb + pam4Level k.succ) - √(Vb + pam4Level k.castSucc)` across the `k`-th PAM-4 eye
(`k : Fin 3`). -/
noncomputable def samIncrement (Vb : ℝ) (k : Fin 3) : ℝ :=
  Real.sqrt (Vb + pam4Level k.succ) - Real.sqrt (Vb + pam4Level k.castSucc)

/-- Definitional unfolding of `Papers.arxiv_2603_20995.samIncrement`. -/
theorem samIncrement_def (Vb : ℝ) (k : Fin 3) :
    samIncrement Vb k =
      Real.sqrt (Vb + pam4Level k.succ) - Real.sqrt (Vb + pam4Level k.castSucc) := rfl

/-- Evaluation of `Papers.arxiv_2603_20995.samIncrement` on the lower PAM-4 eye (`k = 0`,
between levels `-3 / 2` and `-1 / 2`). -/
@[simp] theorem samIncrement_zero (Vb : ℝ) :
    samIncrement Vb 0 = Real.sqrt (Vb - 1 / 2) - Real.sqrt (Vb - 3 / 2) := by
  rw [samIncrement_def]
  change Real.sqrt (Vb + pam4Level 1) - Real.sqrt (Vb + pam4Level 0) = _
  rw [pam4Level_one, pam4Level_zero, ← sub_eq_add_neg, ← sub_eq_add_neg]

/-- Evaluation of `Papers.arxiv_2603_20995.samIncrement` on the middle PAM-4 eye (`k = 1`,
between levels `-1 / 2` and `1 / 2`). -/
@[simp] theorem samIncrement_one (Vb : ℝ) :
    samIncrement Vb 1 = Real.sqrt (Vb + 1 / 2) - Real.sqrt (Vb - 1 / 2) := by
  rw [samIncrement_def]
  change Real.sqrt (Vb + pam4Level 2) - Real.sqrt (Vb + pam4Level 1) = _
  rw [pam4Level_two, pam4Level_one, ← sub_eq_add_neg]

/-- Evaluation of `Papers.arxiv_2603_20995.samIncrement` on the upper PAM-4 eye (`k = 2`,
between levels `1 / 2` and `3 / 2`, used in Section 2.1). -/
@[simp] theorem samIncrement_two (Vb : ℝ) :
    samIncrement Vb 2 = Real.sqrt (Vb + 3 / 2) - Real.sqrt (Vb + 1 / 2) := by
  rw [samIncrement_def]
  change Real.sqrt (Vb + pam4Level 3) - Real.sqrt (Vb + pam4Level 2) = _
  rw [pam4Level_three, pam4Level_two]

/-- For every `Vb ≥ 3 / 2` and `k : Fin 3`, `Papers.arxiv_2603_20995.samIncrement Vb k` is
strictly positive. -/
theorem samIncrement_pos {Vb : ℝ} (hVb : 3 / 2 ≤ Vb) (k : Fin 3) :
    0 < samIncrement Vb k := by
  rw [samIncrement_def, sub_pos]
  have hnonneg : 0 ≤ Vb + pam4Level k.castSucc :=
    bias_add_pam4Level_nonneg hVb k.castSucc
  have hstep : pam4Level k.castSucc < pam4Level k.succ :=
    pam4Level_strictMono Fin.castSucc_lt_succ
  have hlt : Vb + pam4Level k.castSucc < Vb + pam4Level k.succ := by linarith
  exact Real.sqrt_lt_sqrt hnonneg hlt

/-- For every `Vb ≥ 3 / 2` and `k : Fin 3`, `Papers.arxiv_2603_20995.samIncrement Vb k` is
nonnegative. -/
theorem samIncrement_nonneg {Vb : ℝ} (hVb : 3 / 2 ≤ Vb) (k : Fin 3) :
    0 ≤ samIncrement Vb k :=
  (samIncrement_pos hVb k).le

/-- Rationalized conjugate identity for `Papers.arxiv_2603_20995.samIncrement`:
`samIncrement Vb k = 1 / (√(Vb + pam4Level k.succ) + √(Vb + pam4Level k.castSucc))` whenever
`3 / 2 ≤ Vb`. -/
theorem samIncrement_eq_inv_add_sqrt {Vb : ℝ} (hVb : 3 / 2 ≤ Vb) (k : Fin 3) :
    samIncrement Vb k =
      1 / (Real.sqrt (Vb + pam4Level k.succ) + Real.sqrt (Vb + pam4Level k.castSucc)) := by
  have h1 : 0 ≤ Vb + pam4Level k.succ := bias_add_pam4Level_nonneg hVb k.succ
  have h2 : 0 ≤ Vb + pam4Level k.castSucc := bias_add_pam4Level_nonneg hVb k.castSucc
  have hstep : pam4Level k.castSucc < pam4Level k.succ :=
    pam4Level_strictMono Fin.castSucc_lt_succ
  have hlt : Vb + pam4Level k.castSucc < Vb + pam4Level k.succ := by linarith
  have hpos : 0 < Real.sqrt (Vb + pam4Level k.succ) :=
    Real.sqrt_pos.mpr (lt_of_le_of_lt h2 hlt)
  have hsum_pos :
      0 < Real.sqrt (Vb + pam4Level k.succ) + Real.sqrt (Vb + pam4Level k.castSucc) :=
    add_pos_of_pos_of_nonneg hpos (Real.sqrt_nonneg _)
  rw [samIncrement_def, eq_div_iff hsum_pos.ne']
  calc
    (Real.sqrt (Vb + pam4Level k.succ) - Real.sqrt (Vb + pam4Level k.castSucc)) *
        (Real.sqrt (Vb + pam4Level k.succ) + Real.sqrt (Vb + pam4Level k.castSucc)) =
        Real.sqrt (Vb + pam4Level k.succ) * Real.sqrt (Vb + pam4Level k.succ) -
          Real.sqrt (Vb + pam4Level k.castSucc) * Real.sqrt (Vb + pam4Level k.castSucc) := by
      ring
    _ = (Vb + pam4Level k.succ) - (Vb + pam4Level k.castSucc) := by
      rw [Real.mul_self_sqrt h1, Real.mul_self_sqrt h2]
    _ = pam4Level k.succ - pam4Level k.castSucc := by ring
    _ = 1 := pam4Level_succ_sub k

/-- By strict concavity of the square root, `Papers.arxiv_2603_20995.samIncrement Vb` is
strictly decreasing across the three PAM-4 eyes (`k = 0, 1, 2`) whenever `3 / 2 ≤ Vb`. -/
theorem samIncrement_strictAnti {Vb : ℝ} (hVb : 3 / 2 ≤ Vb) :
    StrictAnti (samIncrement Vb) := by
  intro j k hjk
  rw [samIncrement_eq_inv_add_sqrt hVb j, samIncrement_eq_inv_add_sqrt hVb k]
  have hj1 : 0 ≤ Vb + pam4Level j.succ := bias_add_pam4Level_nonneg hVb j.succ
  have hj2 : 0 ≤ Vb + pam4Level j.castSucc := bias_add_pam4Level_nonneg hVb j.castSucc
  have hstep_j : pam4Level j.castSucc < pam4Level j.succ :=
    pam4Level_strictMono Fin.castSucc_lt_succ
  have hlt_j : Vb + pam4Level j.castSucc < Vb + pam4Level j.succ := by linarith
  have hsum_j_pos :
      0 < Real.sqrt (Vb + pam4Level j.succ) + Real.sqrt (Vb + pam4Level j.castSucc) :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (lt_of_le_of_lt hj2 hlt_j))
      (Real.sqrt_nonneg _)
  have hsucc : pam4Level j.succ < pam4Level k.succ :=
    pam4Level_strictMono (Fin.succ_lt_succ_iff.mpr hjk)
  have hcast : pam4Level j.castSucc < pam4Level k.castSucc :=
    pam4Level_strictMono (Fin.castSucc_lt_castSucc_iff.mpr hjk)
  have hlt1 : Real.sqrt (Vb + pam4Level j.succ) < Real.sqrt (Vb + pam4Level k.succ) :=
    Real.sqrt_lt_sqrt hj1 (by linarith)
  have hlt2 : Real.sqrt (Vb + pam4Level j.castSucc) < Real.sqrt (Vb + pam4Level k.castSucc) :=
    Real.sqrt_lt_sqrt hj2 (by linarith)
  exact one_div_lt_one_div_of_lt hsum_j_pos (add_lt_add hlt1 hlt2)

/-- The lower PAM-4 eye (`k = 0`) has the largest self-amplitude modulation increment among all
three PAM-4 eyes. -/
theorem samIncrement_le_samIncrement_zero {Vb : ℝ} (hVb : 3 / 2 ≤ Vb) (k : Fin 3) :
    samIncrement Vb k ≤ samIncrement Vb 0 :=
  (samIncrement_strictAnti hVb).antitone (Fin.zero_le k)

/-- Upper bound `samIncrement Vb k < 1 / (2 * √(Vb - 3 / 2))` for `3 / 2 < Vb`. -/
theorem samIncrement_lt_inv_two_sqrt {Vb : ℝ} (hVb : 3 / 2 < Vb) (k : Fin 3) :
    samIncrement Vb k < 1 / (2 * Real.sqrt (Vb - 3 / 2)) := by
  have hle : samIncrement Vb k ≤ samIncrement Vb 0 :=
    samIncrement_le_samIncrement_zero hVb.le k
  refine lt_of_le_of_lt hle ?_
  rw [samIncrement_eq_inv_add_sqrt hVb.le 0]
  change 1 / (Real.sqrt (Vb + pam4Level 1) + Real.sqrt (Vb + pam4Level 0)) < _
  rw [pam4Level_one, pam4Level_zero]
  have h0 : 0 < Real.sqrt (Vb - 3 / 2) := Real.sqrt_pos.mpr (by linarith)
  have hlt : Real.sqrt (Vb - 3 / 2) < Real.sqrt (Vb + -(1 / 2)) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hrew : Vb + -(3 / 2 : ℝ) = Vb - 3 / 2 := by ring
  rw [hrew]
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-! ### 4. Constellation dilation and contraction (Section 2.1 "Q.E.D.") -/

/-- Euclidean distance `R_{k+1} - R_k` between adjacent mean-field MPI-impaired PAM-4
constellation levels across the `k`-th eye (`k : Fin 3`). -/
noncomputable def mpiAdjacentDistance (Vb : ℝ) (k : Fin 3) (ρ Φ Δθ : ℝ) : ℝ :=
  mpiConstellationLevel Vb k.succ ρ Φ Δθ - mpiConstellationLevel Vb k.castSucc ρ Φ Δθ

/-- Definitional unfolding of `Papers.arxiv_2603_20995.mpiAdjacentDistance`. -/
theorem mpiAdjacentDistance_def (Vb : ℝ) (k : Fin 3) (ρ Φ Δθ : ℝ) :
    mpiAdjacentDistance Vb k ρ Φ Δθ =
      mpiConstellationLevel Vb k.succ ρ Φ Δθ -
        mpiConstellationLevel Vb k.castSucc ρ Φ Δθ := rfl

/-- Section 2.1 adjacent-level Euclidean distance formula for every PAM-4 eye `k : Fin 3`:
`R_{k+1} - R_k = 1 + 2 * ρ * √Vb * samIncrement Vb k * B(Φ, Δθ)`. -/
theorem mpiAdjacentDistance_eq (Vb : ℝ) (k : Fin 3) (ρ Φ Δθ : ℝ) :
    mpiAdjacentDistance Vb k ρ Φ Δθ =
      1 + 2 * ρ * Real.sqrt Vb * samIncrement Vb k * mpiEnvelope Φ Δθ := by
  rw [mpiAdjacentDistance_def, mpiConstellationLevel_def, mpiConstellationLevel_def,
    samIncrement_def]
  have h := pam4Level_succ_sub k
  linarith

/-- Explicit Section 2.1 Euclidean distance formula between transmitted symbols `"0.5"` (`R₂`)
and `"1.5"` (`R₃`, eye index `k = 2`):
`R₃ - R₂ = 1 + 2 * ρ * √Vb * (√(Vb + 3 / 2) - √(Vb + 1 / 2)) * B(Φ, Δθ)`. -/
theorem mpiAdjacentDistance_two_eq (Vb ρ Φ Δθ : ℝ) :
    mpiAdjacentDistance Vb 2 ρ Φ Δθ =
      1 + 2 * ρ * Real.sqrt Vb *
        (Real.sqrt (Vb + 3 / 2) - Real.sqrt (Vb + 1 / 2)) * mpiEnvelope Φ Δθ := by
  rw [mpiAdjacentDistance_eq, samIncrement_two]

/-- Constellation dilation formula at `Φ = 0` and `Δθ = 0` for any PAM-4 eye `k : Fin 3`:
`mpiAdjacentDistance Vb k ρ 0 0 = 1 + 2 * ρ * √Vb * samIncrement Vb k`. -/
@[simp] theorem mpiAdjacentDistance_zero_zero (Vb : ℝ) (k : Fin 3) (ρ : ℝ) :
    mpiAdjacentDistance Vb k ρ 0 0 = 1 + 2 * ρ * Real.sqrt Vb * samIncrement Vb k := by
  rw [mpiAdjacentDistance_eq, mpiEnvelope_zero_zero, mul_one]

/-- Section 2.1 constellation dilation formula for `R₃ - R₂` (`k = 2`) at `Φ = 0`, `Δθ = 0`:
`R₃ - R₂ = 1 + 2 * ρ * √Vb * (√(Vb + 3 / 2) - √(Vb + 1 / 2))`. -/
theorem mpiAdjacentDistance_two_zero_zero (Vb ρ : ℝ) :
    mpiAdjacentDistance Vb 2 ρ 0 0 =
      1 + 2 * ρ * Real.sqrt Vb * (Real.sqrt (Vb + 3 / 2) - Real.sqrt (Vb + 1 / 2)) := by
  rw [mpiAdjacentDistance_zero_zero, samIncrement_two]

/-- Strict constellation dilation at `Φ = 0`, `Δθ = 0`: whenever `3 / 2 ≤ Vb` and `0 < ρ`,
every adjacent PAM-4 Euclidean distance strictly exceeds the undistorted unit spacing `1`. -/
theorem one_lt_mpiAdjacentDistance_zero_zero {Vb ρ : ℝ} (hVb : 3 / 2 ≤ Vb) (hρ : 0 < ρ)
    (k : Fin 3) :
    1 < mpiAdjacentDistance Vb k ρ 0 0 := by
  rw [mpiAdjacentDistance_zero_zero]
  have hVb_pos : 0 < Real.sqrt Vb := Real.sqrt_pos.mpr (by linarith)
  have hsam_pos : 0 < samIncrement Vb k := samIncrement_pos hVb k
  linarith [mul_pos (mul_pos (by positivity : 0 < 2 * ρ) hVb_pos) hsam_pos]

/-- At `Φ = π / 2` and `Δθ = 0`, the MPI cosine envelope vanishes and every PAM-4 eye opening
equals the undistorted unit distance `1`. -/
@[simp] theorem mpiAdjacentDistance_pi_div_two_zero (Vb : ℝ) (k : Fin 3) (ρ : ℝ) :
    mpiAdjacentDistance Vb k ρ (Real.pi / 2) 0 = 1 := by
  rw [mpiAdjacentDistance_eq, mpiEnvelope_pi_div_two_zero, mul_zero, add_zero]

/-- Constellation contraction formula at `Φ = π` and `Δθ = 0` for any PAM-4 eye `k : Fin 3`:
`mpiAdjacentDistance Vb k ρ π 0 = 1 - 2 * ρ * √Vb * samIncrement Vb k`. -/
@[simp] theorem mpiAdjacentDistance_pi_zero (Vb : ℝ) (k : Fin 3) (ρ : ℝ) :
    mpiAdjacentDistance Vb k ρ Real.pi 0 = 1 - 2 * ρ * Real.sqrt Vb * samIncrement Vb k := by
  rw [mpiAdjacentDistance_eq, mpiEnvelope_pi_zero]
  ring

/-- Section 2.1 constellation contraction formula for `R₃ - R₂` (`k = 2`) at `Φ = π`, `Δθ = 0`:
`R₃ - R₂ = 1 - 2 * ρ * √Vb * (√(Vb + 3 / 2) - √(Vb + 1 / 2))`. -/
theorem mpiAdjacentDistance_two_pi_zero (Vb ρ : ℝ) :
    mpiAdjacentDistance Vb 2 ρ Real.pi 0 =
      1 - 2 * ρ * Real.sqrt Vb * (Real.sqrt (Vb + 3 / 2) - Real.sqrt (Vb + 1 / 2)) := by
  rw [mpiAdjacentDistance_pi_zero, samIncrement_two]

/-- Strict constellation contraction at `Φ = π`, `Δθ = 0`: whenever `3 / 2 ≤ Vb` and `0 < ρ`,
every adjacent PAM-4 Euclidean distance is strictly smaller than the undistorted unit spacing
`1`. -/
theorem mpiAdjacentDistance_pi_zero_lt_one {Vb ρ : ℝ} (hVb : 3 / 2 ≤ Vb) (hρ : 0 < ρ)
    (k : Fin 3) :
    mpiAdjacentDistance Vb k ρ Real.pi 0 < 1 := by
  rw [mpiAdjacentDistance_pi_zero]
  have hVb_pos : 0 < Real.sqrt Vb := Real.sqrt_pos.mpr (by linarith)
  have hsam_pos : 0 < samIncrement Vb k := samIncrement_pos hVb k
  linarith [mul_pos (mul_pos (by positivity : 0 < 2 * ρ) hVb_pos) hsam_pos]

/-- Section 2.1 worst-case lower bound: for all `Φ, Δθ ∈ ℝ`, when `3 / 2 ≤ Vb` and `0 ≤ ρ`,
the adjacent Euclidean distance is bounded below by the `Φ = π`, `Δθ = 0` contraction value. -/
theorem mpiAdjacentDistance_pi_zero_le {Vb ρ : ℝ} (hVb : 3 / 2 ≤ Vb) (hρ : 0 ≤ ρ)
    (k : Fin 3) (Φ Δθ : ℝ) :
    mpiAdjacentDistance Vb k ρ Real.pi 0 ≤ mpiAdjacentDistance Vb k ρ Φ Δθ := by
  rw [mpiAdjacentDistance_pi_zero, mpiAdjacentDistance_eq]
  have hcoef : 0 ≤ 2 * ρ * Real.sqrt Vb * samIncrement Vb k := by
    have hsam := samIncrement_nonneg hVb k
    positivity
  have hcos : -1 ≤ mpiEnvelope Φ Δθ := neg_one_le_mpiEnvelope Φ Δθ
  nlinarith

/-- Section 2.1 best-case upper bound: for all `Φ, Δθ ∈ ℝ`, when `3 / 2 ≤ Vb` and `0 ≤ ρ`,
the adjacent Euclidean distance is bounded above by the `Φ = 0`, `Δθ = 0` dilation value. -/
theorem mpiAdjacentDistance_le_zero_zero {Vb ρ : ℝ} (hVb : 3 / 2 ≤ Vb) (hρ : 0 ≤ ρ)
    (k : Fin 3) (Φ Δθ : ℝ) :
    mpiAdjacentDistance Vb k ρ Φ Δθ ≤ mpiAdjacentDistance Vb k ρ 0 0 := by
  rw [mpiAdjacentDistance_zero_zero, mpiAdjacentDistance_eq]
  have hcoef : 0 ≤ 2 * ρ * Real.sqrt Vb * samIncrement Vb k := by
    have hsam := samIncrement_nonneg hVb k
    positivity
  have hcos : mpiEnvelope Φ Δθ ≤ 1 := mpiEnvelope_le_one Φ Δθ
  nlinarith

/-- For all `Φ, Δθ ∈ ℝ`, when `3 / 2 ≤ Vb` and `0 ≤ ρ`, the adjacent Euclidean distance lies in
the closed interval `[mpiAdjacentDistance Vb k ρ π 0, mpiAdjacentDistance Vb k ρ 0 0]` spanned
by the `Φ = π` contraction and `Φ = 0` dilation extremes. -/
theorem mpiAdjacentDistance_mem_Icc {Vb ρ : ℝ} (hVb : 3 / 2 ≤ Vb) (hρ : 0 ≤ ρ)
    (k : Fin 3) (Φ Δθ : ℝ) :
    mpiAdjacentDistance Vb k ρ Φ Δθ ∈
      Set.Icc (mpiAdjacentDistance Vb k ρ Real.pi 0) (mpiAdjacentDistance Vb k ρ 0 0) :=
  ⟨mpiAdjacentDistance_pi_zero_le hVb hρ k Φ Δθ,
    mpiAdjacentDistance_le_zero_zero hVb hρ k Φ Δθ⟩

/-- Whenever `3 / 2 < Vb`, `0 ≤ ρ`, and `ρ ≤ √(Vb - 3 / 2) / √Vb`, every adjacent PAM-4 eye
opening remains strictly positive for all phase offsets `Φ` and phase-noise differences `Δθ`. -/
theorem mpiAdjacentDistance_pos_of_rho_le {Vb ρ : ℝ} (hVb : 3 / 2 < Vb) (hρ : 0 ≤ ρ)
    (hρ_bound : ρ ≤ Real.sqrt (Vb - 3 / 2) / Real.sqrt Vb) (k : Fin 3) (Φ Δθ : ℝ) :
    0 < mpiAdjacentDistance Vb k ρ Φ Δθ := by
  refine lt_of_lt_of_le ?_ (mpiAdjacentDistance_pi_zero_le hVb.le hρ k Φ Δθ)
  rw [mpiAdjacentDistance_pi_zero]
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · norm_num
  · have hVb_sqrt : 0 < Real.sqrt Vb := Real.sqrt_pos.mpr (by linarith)
    have hsub_sqrt : 0 < Real.sqrt (Vb - 3 / 2) := Real.sqrt_pos.mpr (by linarith)
    have hsam_lt : samIncrement Vb k < 1 / (2 * Real.sqrt (Vb - 3 / 2)) :=
      samIncrement_lt_inv_two_sqrt hVb k
    have hρ_mul : 2 * ρ * Real.sqrt Vb ≤ 2 * Real.sqrt (Vb - 3 / 2) := by
      have h1 := mul_le_mul_of_nonneg_right hρ_bound hVb_sqrt.le
      rw [div_mul_cancel₀ _ hVb_sqrt.ne'] at h1
      linarith
    have hprod_lt : (2 * ρ * Real.sqrt Vb) * samIncrement Vb k < 1 := by
      calc
        (2 * ρ * Real.sqrt Vb) * samIncrement Vb k
          ≤ (2 * Real.sqrt (Vb - 3 / 2)) * samIncrement Vb k :=
            mul_le_mul_of_nonneg_right hρ_mul (samIncrement_nonneg hVb.le k)
        _ < (2 * Real.sqrt (Vb - 3 / 2)) * (1 / (2 * Real.sqrt (Vb - 3 / 2))) :=
            mul_lt_mul_of_pos_left hsam_lt (by positivity)
        _ = 1 := mul_one_div_cancel (by positivity)
    linarith

/-- Whenever `3 / 2 < Vb`, `0 ≤ ρ`, and `ρ ≤ √(Vb - 3 / 2) / √Vb`, the four MPI-impaired PAM-4
constellation levels remain strictly increasing (`R₀ < R₁ < R₂ < R₃`) for all `Φ, Δθ ∈ ℝ`. -/
theorem mpiConstellationLevel_strictMono_of_rho_le {Vb ρ : ℝ} (hVb : 3 / 2 < Vb) (hρ : 0 ≤ ρ)
    (hρ_bound : ρ ≤ Real.sqrt (Vb - 3 / 2) / Real.sqrt Vb) (Φ Δθ : ℝ) :
    StrictMono (fun i : Fin 4 ↦ mpiConstellationLevel Vb i ρ Φ Δθ) := by
  have hstep (k : Fin 3) :
      mpiConstellationLevel Vb k.castSucc ρ Φ Δθ <
        mpiConstellationLevel Vb k.succ ρ Φ Δθ := by
    have hpos := mpiAdjacentDistance_pos_of_rho_le hVb hρ hρ_bound k Φ Δθ
    rw [mpiAdjacentDistance_def, sub_pos] at hpos
    exact hpos
  have h01 : mpiConstellationLevel Vb 0 ρ Φ Δθ < mpiConstellationLevel Vb 1 ρ Φ Δθ :=
    hstep 0
  have h12 : mpiConstellationLevel Vb 1 ρ Φ Δθ < mpiConstellationLevel Vb 2 ρ Φ Δθ :=
    hstep 1
  have h23 : mpiConstellationLevel Vb 2 ρ Φ Δθ < mpiConstellationLevel Vb 3 ρ Φ Δθ :=
    hstep 2
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all <;> linarith

/-! ### 5. Principal phase-offset grid `{0, π/4, π/2, 3π/4, π}` and coherent BER bounds -/

/-- The five parameterized phase offsets `Φ_m = m * (π / 4)` (`m : Fin 5`) taking values
`0, π / 4, π / 2, 3 * π / 4, π` across one principal half-period of cosine in Section 3. -/
noncomputable def principalPhaseOffset (m : Fin 5) : ℝ := (m : ℝ) * (Real.pi / 4)

/-- Definitional unfolding of `Papers.arxiv_2603_20995.principalPhaseOffset`. -/
theorem principalPhaseOffset_def (m : Fin 5) :
    principalPhaseOffset m = (m : ℝ) * (Real.pi / 4) := rfl

/-- Evaluation of `Papers.arxiv_2603_20995.principalPhaseOffset` at index `0` (`0`). -/
@[simp] theorem principalPhaseOffset_zero : principalPhaseOffset 0 = 0 := by
  simp [principalPhaseOffset_def]

/-- Evaluation of `Papers.arxiv_2603_20995.principalPhaseOffset` at index `1` (`π / 4`). -/
@[simp] theorem principalPhaseOffset_one : principalPhaseOffset 1 = Real.pi / 4 := by
  simp [principalPhaseOffset_def]

/-- Evaluation of `Papers.arxiv_2603_20995.principalPhaseOffset` at index `2` (`π / 2`). -/
@[simp] theorem principalPhaseOffset_two : principalPhaseOffset 2 = Real.pi / 2 := by
  rw [principalPhaseOffset_def]
  norm_num
  ring

/-- Evaluation of `Papers.arxiv_2603_20995.principalPhaseOffset` at index `3` (`3 * π / 4`). -/
@[simp] theorem principalPhaseOffset_three : principalPhaseOffset 3 = 3 * Real.pi / 4 := by
  rw [principalPhaseOffset_def]
  norm_num
  ring

/-- Evaluation of `Papers.arxiv_2603_20995.principalPhaseOffset` at index `4` (`π`). -/
@[simp] theorem principalPhaseOffset_four : principalPhaseOffset 4 = Real.pi := by
  rw [principalPhaseOffset_def]
  norm_num
  ring

/-- `Papers.arxiv_2603_20995.principalPhaseOffset` is strictly increasing on `Fin 5`. -/
theorem strictMono_principalPhaseOffset : StrictMono principalPhaseOffset := by
  intro a b hab
  rw [principalPhaseOffset_def, principalPhaseOffset_def]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) (by positivity)

/-- Every `Papers.arxiv_2603_20995.principalPhaseOffset m` lies in the principal cosine domain
`[0, π]`. -/
theorem principalPhaseOffset_mem_Icc (m : Fin 5) :
    principalPhaseOffset m ∈ Set.Icc 0 Real.pi := by
  have hm0 : principalPhaseOffset 0 ≤ principalPhaseOffset m :=
    strictMono_principalPhaseOffset.monotone (Fin.zero_le m)
  have hm4 : principalPhaseOffset m ≤ principalPhaseOffset 4 :=
    strictMono_principalPhaseOffset.monotone (Fin.le_last m)
  rw [principalPhaseOffset_zero] at hm0
  rw [principalPhaseOffset_four] at hm4
  exact ⟨hm0, hm4⟩

/-- At zero phase-noise differential (`Δθ = 0`), `Papers.arxiv_2603_20995.mpiEnvelope` is
strictly decreasing across the five principal phase offsets `{0, π/4, π/2, 3π/4, π}`. -/
theorem strictAnti_mpiEnvelope_principalPhaseOffset :
    StrictAnti (fun m : Fin 5 ↦ mpiEnvelope (principalPhaseOffset m) 0) := by
  intro a b hab
  dsimp
  rw [mpiEnvelope_def, mpiEnvelope_def, add_zero, add_zero]
  exact Real.strictAntiOn_cos (principalPhaseOffset_mem_Icc a)
    (principalPhaseOffset_mem_Icc b) (strictMono_principalPhaseOffset hab)

/-- At zero phase-noise differential (`Δθ = 0`), whenever `3 / 2 ≤ Vb` and `0 < ρ`, the adjacent
Euclidean distance `Papers.arxiv_2603_20995.mpiAdjacentDistance` is strictly decreasing across
the five principal phase offsets `{0, π/4, π/2, 3π/4, π}` for every PAM-4 eye `k : Fin 3`. -/
theorem strictAnti_mpiAdjacentDistance_principalPhaseOffset {Vb ρ : ℝ}
    (hVb : 3 / 2 ≤ Vb) (hρ : 0 < ρ) (k : Fin 3) :
    StrictAnti (fun m : Fin 5 ↦ mpiAdjacentDistance Vb k ρ (principalPhaseOffset m) 0) := by
  intro a b hab
  dsimp
  rw [mpiAdjacentDistance_eq, mpiAdjacentDistance_eq]
  have hVb_pos : 0 < Real.sqrt Vb := Real.sqrt_pos.mpr (by linarith)
  have hsam_pos : 0 < samIncrement Vb k := samIncrement_pos hVb k
  have hcoef : 0 < 2 * ρ * Real.sqrt Vb * samIncrement Vb k :=
    mul_pos (mul_pos (by positivity) hVb_pos) hsam_pos
  have henv := strictAnti_mpiEnvelope_principalPhaseOffset hab
  dsimp at henv
  linarith [mul_lt_mul_of_pos_left henv hcoef]

/-- Decision-eye error probability `Q(ΔR_k / (2 * σ))` for the `k`-th PAM-4 eye under an additive
noise tail function `Q : ℝ → ℝ` (e.g. Gaussian `Q`-function) at noise scale `σ` after midpoint
threshold tracking. -/
noncomputable def eyeErrorProb (Q : ℝ → ℝ) (σ Vb : ℝ) (k : Fin 3) (ρ Φ Δθ : ℝ) : ℝ :=
  Q (mpiAdjacentDistance Vb k ρ Φ Δθ / (2 * σ))

/-- Definitional unfolding of `Papers.arxiv_2603_20995.eyeErrorProb`. -/
theorem eyeErrorProb_def (Q : ℝ → ℝ) (σ Vb : ℝ) (k : Fin 3) (ρ Φ Δθ : ℝ) :
    eyeErrorProb Q σ Vb k ρ Φ Δθ =
      Q (mpiAdjacentDistance Vb k ρ Φ Δθ / (2 * σ)) := rfl

/-- Average Gray-coded PAM-4 bit error rate `(1 / 4) * ∑ k : Fin 3, eyeErrorProb Q σ Vb k ρ Φ Δθ`
across the three PAM-4 eyes (where each adjacent symbol transition flips exactly `1` of `2` Gray
bits by `Papers.arxiv_2603_20995.pam4GrayDecode_adjacent_hamming_one`). -/
noncomputable def pam4CoherentBer (Q : ℝ → ℝ) (σ Vb ρ Φ Δθ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ k : Fin 3, eyeErrorProb Q σ Vb k ρ Φ Δθ

/-- Definitional unfolding of `Papers.arxiv_2603_20995.pam4CoherentBer`. -/
theorem pam4CoherentBer_def (Q : ℝ → ℝ) (σ Vb ρ Φ Δθ : ℝ) :
    pam4CoherentBer Q σ Vb ρ Φ Δθ =
      (1 / 4 : ℝ) * ∑ k : Fin 3, eyeErrorProb Q σ Vb k ρ Φ Δθ := rfl

/-- For any antitone noise tail `Q` and `0 < σ`, `3 / 2 ≤ Vb`, `0 ≤ ρ`, the `k`-th eye error
probability at any `(Φ, Δθ)` is lower-bounded by its `Φ = 0`, `Δθ = 0` constellation-dilation
value. -/
theorem eyeErrorProb_zero_le {Q : ℝ → ℝ} (hQ : Antitone Q) {σ Vb ρ : ℝ}
    (hσ : 0 < σ) (hVb : 3 / 2 ≤ Vb) (hρ : 0 ≤ ρ) (k : Fin 3) (Φ Δθ : ℝ) :
    eyeErrorProb Q σ Vb k ρ 0 0 ≤ eyeErrorProb Q σ Vb k ρ Φ Δθ := by
  rw [eyeErrorProb_def, eyeErrorProb_def]
  apply hQ
  exact div_le_div_of_nonneg_right (mpiAdjacentDistance_le_zero_zero hVb hρ k Φ Δθ) (by positivity)

/-- For any antitone noise tail `Q` and `0 < σ`, `3 / 2 ≤ Vb`, `0 ≤ ρ`, the `k`-th eye error
probability at any `(Φ, Δθ)` is upper-bounded by its `Φ = π`, `Δθ = 0` constellation-contraction
value. -/
theorem eyeErrorProb_le_pi {Q : ℝ → ℝ} (hQ : Antitone Q) {σ Vb ρ : ℝ}
    (hσ : 0 < σ) (hVb : 3 / 2 ≤ Vb) (hρ : 0 ≤ ρ) (k : Fin 3) (Φ Δθ : ℝ) :
    eyeErrorProb Q σ Vb k ρ Φ Δθ ≤ eyeErrorProb Q σ Vb k ρ Real.pi 0 := by
  rw [eyeErrorProb_def, eyeErrorProb_def]
  apply hQ
  exact div_le_div_of_nonneg_right (mpiAdjacentDistance_pi_zero_le hVb hρ k Φ Δθ) (by positivity)

/-- Coherent-regime BER lower bound (Section 2.1 & Section 3): for any antitone noise tail `Q`
and `0 < σ`, `3 / 2 ≤ Vb`, `0 ≤ ρ`, the PAM-4 BER at `(Φ, Δθ)` is bounded below by the
`Φ = 0`, `Δθ = 0` constellation-dilation curve. -/
theorem pam4CoherentBer_zero_le {Q : ℝ → ℝ} (hQ : Antitone Q) {σ Vb ρ : ℝ}
    (hσ : 0 < σ) (hVb : 3 / 2 ≤ Vb) (hρ : 0 ≤ ρ) (Φ Δθ : ℝ) :
    pam4CoherentBer Q σ Vb ρ 0 0 ≤ pam4CoherentBer Q σ Vb ρ Φ Δθ := by
  rw [pam4CoherentBer_def, pam4CoherentBer_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k _ ↦ eyeErrorProb_zero_le hQ hσ hVb hρ k Φ Δθ) (by positivity)

/-- Coherent-regime BER upper bound (Section 2.1 & Section 3): for any antitone noise tail `Q`
and `0 < σ`, `3 / 2 ≤ Vb`, `0 ≤ ρ`, the PAM-4 BER at `(Φ, Δθ)` is bounded above by the
`Φ = π`, `Δθ = 0` constellation-contraction curve. -/
theorem pam4CoherentBer_le_pi {Q : ℝ → ℝ} (hQ : Antitone Q) {σ Vb ρ : ℝ}
    (hσ : 0 < σ) (hVb : 3 / 2 ≤ Vb) (hρ : 0 ≤ ρ) (Φ Δθ : ℝ) :
    pam4CoherentBer Q σ Vb ρ Φ Δθ ≤ pam4CoherentBer Q σ Vb ρ Real.pi 0 := by
  rw [pam4CoherentBer_def, pam4CoherentBer_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k _ ↦ eyeErrorProb_le_pi hQ hσ hVb hρ k Φ Δθ) (by positivity)

/-- For all `Φ, Δθ ∈ ℝ`, the coherent-regime PAM-4 BER fluctuates within the closed interval
`[pam4CoherentBer Q σ Vb ρ 0 0, pam4CoherentBer Q σ Vb ρ π 0]` bounded by the `Φ = 0` and
`Φ = π` extreme phase offsets. -/
theorem pam4CoherentBer_mem_Icc {Q : ℝ → ℝ} (hQ : Antitone Q) {σ Vb ρ : ℝ}
    (hσ : 0 < σ) (hVb : 3 / 2 ≤ Vb) (hρ : 0 ≤ ρ) (Φ Δθ : ℝ) :
    pam4CoherentBer Q σ Vb ρ Φ Δθ ∈
      Set.Icc (pam4CoherentBer Q σ Vb ρ 0 0) (pam4CoherentBer Q σ Vb ρ Real.pi 0) :=
  ⟨pam4CoherentBer_zero_le hQ hσ hVb hρ Φ Δθ, pam4CoherentBer_le_pi hQ hσ hVb hρ Φ Δθ⟩

/-- Section 3 phase-offset ordering theorem: for any strictly antitone noise tail `Q` and
`0 < σ`, `3 / 2 ≤ Vb`, `0 < ρ`, the coherent-regime PAM-4 BER at `Δθ = 0` is strictly increasing
across the five simulated principal phase offsets `{0, π/4, π/2, 3π/4, π}`. -/
theorem strictMono_pam4CoherentBer_principalPhaseOffset {Q : ℝ → ℝ} (hQ : StrictAnti Q)
    {σ Vb ρ : ℝ} (hσ : 0 < σ) (hVb : 3 / 2 ≤ Vb) (hρ : 0 < ρ) :
    StrictMono (fun m : Fin 5 ↦ pam4CoherentBer Q σ Vb ρ (principalPhaseOffset m) 0) := by
  intro a b hab
  dsimp
  rw [pam4CoherentBer_def, pam4CoherentBer_def]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ ?_
  rw [eyeErrorProb_def, eyeErrorProb_def]
  apply hQ
  exact div_lt_div_of_pos_right
    (strictAnti_mpiAdjacentDistance_principalPhaseOffset hVb hρ k hab) (by positivity)

/-! ### 6. Decorrelation-regime (`L ≫ L_c`) phase-averaging invariance (Section 3) -/

private lemma periodic_cos : Function.Periodic Real.cos (2 * Real.pi) :=
  Real.cos_add_two_pi

/-- For every fixed phase offset `Φ`, the MPI cosine envelope `Δθ ↦ mpiEnvelope Φ Δθ` is
`2π`-periodic. -/
theorem periodic_mpiEnvelope (Φ : ℝ) : Function.Periodic (mpiEnvelope Φ) (2 * Real.pi) := by
  intro θ
  rw [mpiEnvelope_def, mpiEnvelope_def, ← add_assoc]
  exact Real.cos_add_two_pi (Φ + θ)

/-- Over a full `[0, 2π]` phase-noise cycle in the decorrelation regime, the integral of
`Papers.arxiv_2603_20995.mpiEnvelope Φ` vanishes identically for every initial phase offset
`Φ`. -/
@[simp] theorem intervalIntegral_mpiEnvelope_eq_zero (Φ : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), mpiEnvelope Φ θ) = 0 := by
  calc
    (∫ θ in (0 : ℝ)..(2 * Real.pi), mpiEnvelope Φ θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (θ + Φ) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [mpiEnvelope_def, add_comm]
    _ = ∫ θ in Φ..(Φ + 2 * Real.pi), Real.cos θ := by
      rw [intervalIntegral.integral_comp_add_right (fun θ ↦ Real.cos θ) Φ, zero_add, add_comm]
    _ = ∫ θ in (0 : ℝ)..(0 + 2 * Real.pi), Real.cos θ :=
      periodic_cos.intervalIntegral_add_eq Φ 0
    _ = Real.sin (2 * Real.pi) - Real.sin 0 := by
      rw [zero_add, integral_cos]
    _ = 0 := by simp

/-- In the decorrelation regime (uniform phase-noise averaging over `[0, 2π]`), the mean of
`Papers.arxiv_2603_20995.mpiConstellationLevel Vb i ρ Φ` equals the undistorted level
`pam4Level i + Vb`, independently of `Φ` and `ρ`. -/
theorem phaseAvg_mpiConstellationLevel (Vb : ℝ) (i : Fin 4) (ρ Φ : ℝ) :
    (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), mpiConstellationLevel Vb i ρ Φ θ) =
      pam4Level i + Vb := by
  have hcont : Continuous (mpiEnvelope Φ) := by
    have hfun : mpiEnvelope Φ = fun θ ↦ Real.cos (Φ + θ) := funext (mpiEnvelope_def Φ)
    rw [hfun]
    fun_prop
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ pam4Level i + Vb) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have hint2 :
      IntervalIntegrable
        (fun θ : ℝ ↦
          (2 * ρ * Real.sqrt (Vb + pam4Level i) * Real.sqrt Vb) * mpiEnvelope Φ θ)
        volume 0 (2 * Real.pi) :=
    (hcont.intervalIntegrable 0 (2 * Real.pi)).const_mul _
  have hrew :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), mpiConstellationLevel Vb i ρ Φ θ) =
        (∫ _ in (0 : ℝ)..(2 * Real.pi), (pam4Level i + Vb)) +
          (2 * ρ * Real.sqrt (Vb + pam4Level i) * Real.sqrt Vb) *
            (∫ θ in (0 : ℝ)..(2 * Real.pi), mpiEnvelope Φ θ) := by
    calc
      (∫ θ in (0 : ℝ)..(2 * Real.pi), mpiConstellationLevel Vb i ρ Φ θ) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((pam4Level i + Vb) +
              (2 * ρ * Real.sqrt (Vb + pam4Level i) * Real.sqrt Vb) * mpiEnvelope Φ θ) := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [mpiConstellationLevel_def]
      _ = (∫ _ in (0 : ℝ)..(2 * Real.pi), (pam4Level i + Vb)) +
            (∫ θ in (0 : ℝ)..(2 * Real.pi),
              (2 * ρ * Real.sqrt (Vb + pam4Level i) * Real.sqrt Vb) * mpiEnvelope Φ θ) :=
        intervalIntegral.integral_add hint1 hint2
      _ = (∫ _ in (0 : ℝ)..(2 * Real.pi), (pam4Level i + Vb)) +
            (2 * ρ * Real.sqrt (Vb + pam4Level i) * Real.sqrt Vb) *
              (∫ θ in (0 : ℝ)..(2 * Real.pi), mpiEnvelope Φ θ) := by
        rw [intervalIntegral.integral_const_mul]
  rw [hrew, intervalIntegral_mpiEnvelope_eq_zero, mul_zero, add_zero,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    inv_mul_cancel_left₀ (by positivity)]

/-- In the decorrelation regime (uniform phase-noise averaging over `[0, 2π]`), the mean adjacent
Euclidean distance `Papers.arxiv_2603_20995.mpiAdjacentDistance Vb k ρ Φ` equals `1`,
independently of `Φ` and `ρ`. -/
theorem phaseAvg_mpiAdjacentDistance (Vb : ℝ) (k : Fin 3) (ρ Φ : ℝ) :
    (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), mpiAdjacentDistance Vb k ρ Φ θ) = 1 := by
  have hcont : Continuous (mpiEnvelope Φ) := by
    have hfun : mpiEnvelope Φ = fun θ ↦ Real.cos (Φ + θ) := funext (mpiEnvelope_def Φ)
    rw [hfun]
    fun_prop
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have hint2 :
      IntervalIntegrable
        (fun θ : ℝ ↦ (2 * ρ * Real.sqrt Vb * samIncrement Vb k) * mpiEnvelope Φ θ)
        volume 0 (2 * Real.pi) :=
    (hcont.intervalIntegrable 0 (2 * Real.pi)).const_mul _
  have hrew :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), mpiAdjacentDistance Vb k ρ Φ θ) =
        (∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ)) +
          (2 * ρ * Real.sqrt Vb * samIncrement Vb k) *
            (∫ θ in (0 : ℝ)..(2 * Real.pi), mpiEnvelope Φ θ) := by
    calc
      (∫ θ in (0 : ℝ)..(2 * Real.pi), mpiAdjacentDistance Vb k ρ Φ θ) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((1 : ℝ) +
              (2 * ρ * Real.sqrt Vb * samIncrement Vb k) * mpiEnvelope Φ θ) := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [mpiAdjacentDistance_eq]
      _ = (∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ)) +
            (∫ θ in (0 : ℝ)..(2 * Real.pi),
              (2 * ρ * Real.sqrt Vb * samIncrement Vb k) * mpiEnvelope Φ θ) :=
        intervalIntegral.integral_add hint1 hint2
      _ = (∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ)) +
            (2 * ρ * Real.sqrt Vb * samIncrement Vb k) *
              (∫ θ in (0 : ℝ)..(2 * Real.pi), mpiEnvelope Φ θ) := by
        rw [intervalIntegral.integral_const_mul]
  rw [hrew, intervalIntegral_mpiEnvelope_eq_zero, mul_zero, add_zero,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    inv_mul_cancel₀ (by positivity)]

/-- Decorrelation-regime phase-invariance principle: for any observable `g : ℝ → ℝ` of the MPI
cosine envelope `mpiEnvelope Φ θ`, its integral over a full `[0, 2π]` phase-noise period is
independent of the initial phase offset `Φ`. -/
theorem intervalIntegral_comp_mpiEnvelope_eq (g : ℝ → ℝ) (Φ : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), g (mpiEnvelope Φ θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g (mpiEnvelope 0 θ) := by
  have hper : Function.Periodic (fun θ : ℝ ↦ g (Real.cos θ)) (2 * Real.pi) :=
    periodic_cos.comp g
  calc
    (∫ θ in (0 : ℝ)..(2 * Real.pi), g (mpiEnvelope Φ θ)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g (Real.cos (θ + Φ)) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [mpiEnvelope_def, add_comm]
    _ = ∫ θ in Φ..(Φ + 2 * Real.pi), g (Real.cos θ) := by
      rw [intervalIntegral.integral_comp_add_right (fun θ ↦ g (Real.cos θ)) Φ,
        zero_add, add_comm]
    _ = ∫ θ in (0 : ℝ)..(0 + 2 * Real.pi), g (Real.cos θ) :=
      hper.intervalIntegral_add_eq Φ 0
    _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), g (mpiEnvelope 0 θ) := by
      rw [zero_add]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [mpiEnvelope_def, zero_add]

/-- Section 3 decorrelation-regime BER invariance theorem (`L = 10 L_c`): when the phase-noise
difference `Δθ` walks uniformly over `[0, 2π]`, the phase-averaged PAM-4 BER
`∫ θ in 0..2π, pam4CoherentBer Q σ Vb ρ Φ θ` is completely independent of the initial phase
offset `Φ` ("All `Φ`'s yield the same BER result"). -/
theorem intervalIntegral_pam4CoherentBer_eq (Q : ℝ → ℝ) (σ Vb ρ Φ₁ Φ₂ : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), pam4CoherentBer Q σ Vb ρ Φ₁ θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), pam4CoherentBer Q σ Vb ρ Φ₂ θ := by
  let g : ℝ → ℝ := fun b ↦
    (1 / 4 : ℝ) * ∑ k : Fin 3,
      Q ((1 + 2 * ρ * Real.sqrt Vb * samIncrement Vb k * b) / (2 * σ))
  have hg (Φ : ℝ) :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), pam4CoherentBer Q σ Vb ρ Φ θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g (mpiEnvelope Φ θ) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp [g]
    rw [pam4CoherentBer_def]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [eyeErrorProb_def, mpiAdjacentDistance_eq]
  rw [hg Φ₁, hg Φ₂, intervalIntegral_comp_mpiEnvelope_eq g Φ₁,
    intervalIntegral_comp_mpiEnvelope_eq g Φ₂]

/-! ### 7. Link-level (`OpticalMpiLink`) constellation & BER methods and benchmark checks -/

namespace OpticalMpiLink

/-- Mean-field MPI-impaired PAM-4 constellation level on link `L` at time `t` and phase-noise
difference `Δθ`. -/
noncomputable def constellationLevel (L : OpticalMpiLink) (i : Fin 4) (Δθ t : ℝ) : ℝ :=
  mpiConstellationLevel L.bias i L.mpiAmp (L.phaseOffset t) Δθ

/-- Definitional unfolding of `Papers.arxiv_2603_20995.OpticalMpiLink.constellationLevel`. -/
theorem constellationLevel_def (L : OpticalMpiLink) (i : Fin 4) (Δθ t : ℝ) :
    L.constellationLevel i Δθ t =
      mpiConstellationLevel L.bias i L.mpiAmp (L.phaseOffset t) Δθ := rfl

/-- Adjacent PAM-4 Euclidean distance on link `L` across the `k`-th eye at time `t` and
phase-noise difference `Δθ`. -/
noncomputable def adjacentDistance (L : OpticalMpiLink) (k : Fin 3) (Δθ t : ℝ) : ℝ :=
  mpiAdjacentDistance L.bias k L.mpiAmp (L.phaseOffset t) Δθ

/-- Definitional unfolding of `Papers.arxiv_2603_20995.OpticalMpiLink.adjacentDistance`. -/
theorem adjacentDistance_def (L : OpticalMpiLink) (k : Fin 3) (Δθ t : ℝ) :
    L.adjacentDistance k Δθ t =
      mpiAdjacentDistance L.bias k L.mpiAmp (L.phaseOffset t) Δθ := rfl

/-- Instantaneous coherent-regime PAM-4 BER on link `L` under noise tail `Q` and noise scale `σ`
at time `t` and phase-noise difference `Δθ`. -/
noncomputable def coherentBer (L : OpticalMpiLink) (Q : ℝ → ℝ) (σ Δθ t : ℝ) : ℝ :=
  pam4CoherentBer Q σ L.bias L.mpiAmp (L.phaseOffset t) Δθ

/-- Definitional unfolding of `Papers.arxiv_2603_20995.OpticalMpiLink.coherentBer`. -/
theorem coherentBer_def (L : OpticalMpiLink) (Q : ℝ → ℝ) (σ Δθ t : ℝ) :
    L.coherentBer Q σ Δθ t =
      pam4CoherentBer Q σ L.bias L.mpiAmp (L.phaseOffset t) Δθ := rfl

/-- Every adjacent eye distance on link `L` is bracketed by the `Φ = π` contraction and `Φ = 0`
dilation values. -/
theorem adjacentDistance_mem_Icc (L : OpticalMpiLink) (k : Fin 3) (Δθ t : ℝ) :
    L.adjacentDistance k Δθ t ∈
      Set.Icc (mpiAdjacentDistance L.bias k L.mpiAmp Real.pi 0)
        (mpiAdjacentDistance L.bias k L.mpiAmp 0 0) :=
  mpiAdjacentDistance_mem_Icc L.hBias.le L.hMpiAmp k (L.phaseOffset t) Δθ

/-- For any antitone noise tail `Q` and `0 < σ`, the instantaneous coherent-regime PAM-4 BER on
link `L` is bracketed by the `Φ = 0` dilation and `Φ = π` contraction BER bounds. -/
theorem coherentBer_mem_Icc (L : OpticalMpiLink) {Q : ℝ → ℝ} (hQ : Antitone Q)
    {σ : ℝ} (hσ : 0 < σ) (Δθ t : ℝ) :
    L.coherentBer Q σ Δθ t ∈
      Set.Icc (pam4CoherentBer Q σ L.bias L.mpiAmp 0 0)
        (pam4CoherentBer Q σ L.bias L.mpiAmp Real.pi 0) :=
  pam4CoherentBer_mem_Icc hQ hσ L.hBias.le L.hMpiAmp (L.phaseOffset t) Δθ

end OpticalMpiLink

/-- On `Papers.arxiv_2603_20995.paperNominalLink` (`Vb = 7 / 2`, `ρ = 1 / 10`), every PAM-4 eye
exhibits strict constellation dilation (`> 1`) at `Φ = 0`, `Δθ = 0`. -/
theorem paperNominalLink_adjacentDistance_dilation (k : Fin 3) :
    1 < mpiAdjacentDistance paperNominalLink.bias k paperNominalLink.mpiAmp 0 0 :=
  one_lt_mpiAdjacentDistance_zero_zero paperNominalLink.hBias.le (by norm_num) k

/-- On `Papers.arxiv_2603_20995.paperNominalLink` (`Vb = 7 / 2`, `ρ = 1 / 10`), every PAM-4 eye
exhibits strict constellation contraction (`< 1`) at `Φ = π`, `Δθ = 0`. -/
theorem paperNominalLink_adjacentDistance_contraction (k : Fin 3) :
    mpiAdjacentDistance paperNominalLink.bias k paperNominalLink.mpiAmp Real.pi 0 < 1 :=
  mpiAdjacentDistance_pi_zero_lt_one paperNominalLink.hBias.le (by norm_num) k

/-- On `Papers.arxiv_2603_20995.paperNominalLink` (`Vb = 7 / 2`, `ρ = 1 / 10`), every PAM-4 eye
remains strictly open (`0 < ΔR_k`) for all `Φ, Δθ ∈ ℝ`. -/
theorem paperNominalLink_adjacentDistance_pos (k : Fin 3) (Φ Δθ : ℝ) :
    0 < mpiAdjacentDistance paperNominalLink.bias k paperNominalLink.mpiAmp Φ Δθ := by
  refine mpiAdjacentDistance_pos_of_rho_le paperNominalLink.hBias paperNominalLink.hMpiAmp ?_
    k Φ Δθ
  rw [paperNominalLink_bias, paperNominalLink_mpiAmp]
  have hsqrt_pos : 0 < Real.sqrt (7 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  rw [le_div_iff₀ hsqrt_pos]
  have hsq : ((1 / 10 : ℝ) * Real.sqrt (7 / 2)) ^ 2 ≤ (Real.sqrt (7 / 2 - 3 / 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq

/-- On `Papers.arxiv_2603_20995.paperBenchmarkLink` (`Vb = 7 / 2`, `SIR = 18` dB), every PAM-4
eye exhibits strict constellation dilation (`> 1`) at `Φ = 0`, `Δθ = 0`. -/
theorem paperBenchmarkLink_adjacentDistance_dilation (k : Fin 3) :
    1 < mpiAdjacentDistance paperBenchmarkLink.bias k paperBenchmarkLink.mpiAmp 0 0 :=
  one_lt_mpiAdjacentDistance_zero_zero paperBenchmarkLink.hBias.le (mpiAmpOfSirDB_pos 18) k

/-- On `Papers.arxiv_2603_20995.paperBenchmarkLink` (`Vb = 7 / 2`, `SIR = 18` dB), every PAM-4
eye exhibits strict constellation contraction (`< 1`) at `Φ = π`, `Δθ = 0`. -/
theorem paperBenchmarkLink_adjacentDistance_contraction (k : Fin 3) :
    mpiAdjacentDistance paperBenchmarkLink.bias k paperBenchmarkLink.mpiAmp Real.pi 0 < 1 :=
  mpiAdjacentDistance_pi_zero_lt_one paperBenchmarkLink.hBias.le (mpiAmpOfSirDB_pos 18) k

/-- On `Papers.arxiv_2603_20995.paperBenchmarkLink` (`Vb = 7 / 2`, `SIR = 18` dB), every PAM-4
eye remains strictly open (`0 < ΔR_k`) for all `Φ, Δθ ∈ ℝ`. -/
theorem paperBenchmarkLink_adjacentDistance_pos (k : Fin 3) (Φ Δθ : ℝ) :
    0 < mpiAdjacentDistance paperBenchmarkLink.bias k paperBenchmarkLink.mpiAmp Φ Δθ := by
  refine mpiAdjacentDistance_pos_of_rho_le paperBenchmarkLink.hBias paperBenchmarkLink.hMpiAmp ?_
    k Φ Δθ
  rw [paperBenchmarkLink_bias]
  have hlt : paperBenchmarkLink.mpiAmp ≤ 1 / 7 := paperBenchmarkLink_mpiAmp_lt.le
  refine hlt.trans ?_
  have hsqrt_pos : 0 < Real.sqrt (7 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  rw [le_div_iff₀ hsqrt_pos]
  have hsq : ((1 / 7 : ℝ) * Real.sqrt (7 / 2)) ^ 2 ≤ (Real.sqrt (7 / 2 - 3 / 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq

end Papers.arxiv_2603_20995

end
