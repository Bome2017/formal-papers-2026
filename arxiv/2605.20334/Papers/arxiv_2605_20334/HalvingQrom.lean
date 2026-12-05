module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danial Motlagh, Matthew Pocrnic, "Halving
   the cost of QROM", arXiv:2605.20334, https://arxiv.org/abs/2605.20334. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20334.SelectCopyPhase
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Parametric Bit-Packet QROM, Halving Analysis, Appendix A Rescaling, and Witnesses

This module formalizes Section II.D (`sec:halving_qrom`, Equation (6) `eq:bit_batch_load`, the
`α = 1` and `α = b` (Eq. (7)) specializations, and asymptotic halving against SelectSwap (Eq. (8))),
the Appendix A rescaling `λ' = λ ⌊b / μ⌋` (Equation (A7), `main.tex:308-312`), and concrete
intended-domain non-vacuity witnesses for `arXiv:2605.20334`.

## Main definitions

- `Papers.arxiv_2605_20334.bitBatchFormula`: parametric Toffoli cost of Equation (6)
  (`eq:bit_batch_load`).
- `Papers.arxiv_2605_20334.selectSwapFormula`: prior SelectSwap Toffoli cost
  `2 (N / λ) + 4 b (λ - 1)`.

## Main results

- `Papers.arxiv_2605_20334.parametric_bit_packet_qrom`: Section II.D, Equation (6) for
  power-of-two `(N, b, λ, α)`.
- `Papers.arxiv_2605_20334.bitBatchFormula_one`,
  `Papers.arxiv_2605_20334.halving_qrom_alpha_eq_b`: `α = 1` and `α = b` (Eq. (7))
  specializations.
- `Papers.arxiv_2605_20334.halving_cost_lt_selectSwap`,
  `Papers.arxiv_2605_20334.halving_ratio_tendsto`: finite-`N` dominance and asymptotic
  `(1 + 1 / b) / 2` cost ratio against SelectSwap (Eq. (8)).
- `Papers.arxiv_2605_20334.rescaled_dirty_ancilla_bound`,
  `Papers.arxiv_2605_20334.rescaled_formula_eq_bitBatchFormula`: Appendix A rescaling bounds
  and reduction back to Equation (6) (Eq. (A7)).
- `Papers.arxiv_2605_20334.nonvacuity_thm_mu_bit_qrom`,
  `Papers.arxiv_2605_20334.nonvacuity_phase_lookup`: concrete non-degenerate witnesses.
-/

public section

namespace Papers.arxiv_2605_20334

open Cslib.Quantum

/-! ### Section II.D: Parametric bit-packet QROM and halving the cost of QROM -/

/-- The parametric Toffoli cost formula of Section II.D, Equation (6) (`eq:bit_batch_load`,
`main.tex:261`): `(1 + 1/α)(N/λ) + (b + b/α)(αλ - 1) + (α + 1)(αλ - 3)`. -/
def bitBatchFormula (N b lam α : ℚ) : ℚ :=
  (1 + 1 / α) * (N / lam) + (b + b / α) * (α * lam - 1) + (α + 1) * (α * lam - 3)

/-- Prior state-of-the-art SelectSwap Toffoli cost (`main.tex:155, 222`):
`2 (N / λ) + 4 b (λ - 1)`. -/
def selectSwapFormula (N b lam : ℚ) : ℚ :=
  2 * (N / lam) + 4 * b * (lam - 1)

/-- Setting `α = 1` in Equation (6) recovers the Section II.B SelectCopy cost
`2 (N / λ) + 2 b (λ - 1) + 2 λ - 6` (`main.tex:263`). -/
theorem bitBatchFormula_one (N b lam : ℚ) :
    bitBatchFormula N b lam 1 = 2 * (N / lam) + 2 * b * (lam - 1) + 2 * lam - 6 := by
  unfold bitBatchFormula
  ring

/-- Setting `α = b` in Equation (6) yields Equation (7): `(1 + 1/b)(N/λ) + 2(b + 1)(bλ - 2)`
(`main.tex:265`). -/
theorem bitBatchFormula_self (N b lam : ℚ) (hb : b ≠ 0) :
    bitBatchFormula N b lam b = (1 + 1 / b) * (N / lam) + 2 * (b + 1) * (b * lam - 2) := by
  unfold bitBatchFormula
  field_simp [hb]
  ring

/-- **Section II.D, Equation (6) (`eq:bit_batch_load`, `main.tex:261`)**:
For power-of-two parameters `N = 2 ^ k_N`, `b = 2 ^ k_b`, `λ = 2 ^ k_λ`, `α = 2 ^ k_α` with
`k_α ≤ k_b` and `1 ≤ k_α + k_λ < k_N`, running the sequential bit-packet QROM with packet size
`μ = b / α = 2 ^ (k_b - k_α)` and SelectCopy depth `α * λ = 2 ^ (k_α + k_λ)` realizes Equation (1)
using `b * λ - b / α` dirty ancillas and Toffoli cost `≤ bitBatchFormula N b λ α`
(exact equality in controlled-`\textsc{Sel}` mode). -/
theorem parametric_bit_packet_qrom {k_N k_b k_lam k_α : ℕ}
    (f : Fin (2 ^ k_N) → (Fin (2 ^ k_b) → Bool)) (hasCtrl : Bool)
    (hαb : k_α ≤ k_b) (hkr : 1 ≤ k_α + k_lam) (hN : k_α + k_lam < k_N) :
    let μ := 2 ^ (k_b - k_α)
    let C := bitPacketQromCircuit f μ (k_α + k_lam) hasCtrl hkr
    (toffoliCount C : ℚ) ≤
      bitBatchFormula (2 ^ k_N : ℕ) (2 ^ k_b : ℕ) (2 ^ k_lam : ℕ) (2 ^ k_α : ℕ) ∧
    (hasCtrl = true →
      (toffoliCount C : ℚ) =
        bitBatchFormula (2 ^ k_N : ℕ) (2 ^ k_b : ℕ) (2 ^ k_lam : ℕ) (2 ^ k_α : ℕ)) ∧
    dirtyAncillaCount μ (k_α + k_lam) = 2 ^ k_b * 2 ^ k_lam - 2 ^ k_b / 2 ^ k_α ∧
    RealizesOn C (ValidQromInput (2 ^ k_N) (2 ^ k_b) μ (k_α + k_lam) hasCtrl) (fun _ ↦ 1)
      (qromTargetState f μ (k_α + k_lam) hasCtrl) := by
  have hμpos : 0 < 2 ^ (k_b - k_α) := by positivity
  have hμle : 2 ^ (k_b - k_α) ≤ 2 ^ k_b := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
  have hNpow : 2 ^ (k_α + k_lam) < 2 ^ k_N := Nat.pow_lt_pow_right (by omega) hN
  have hμdvd : 2 ^ (k_b - k_α) ∣ 2 ^ k_b := ⟨2 ^ k_α, by rw [← pow_add, Nat.sub_add_cancel hαb]⟩
  have hαdvd : 2 ^ k_α ∣ 2 ^ k_b := ⟨2 ^ (k_b - k_α), by rw [← pow_add, Nat.add_sub_of_le hαb]⟩
  have hlamdvd : 2 ^ (k_α + k_lam) ∣ 2 ^ k_N :=
    ⟨2 ^ (k_N - (k_α + k_lam)), by rw [← pow_add, Nat.add_sub_of_le (by omega)]⟩
  have hdiv_b : 2 ^ k_b / 2 ^ (k_b - k_α) = 2 ^ k_α := by
    have h1 : 2 ^ k_b = 2 ^ (k_b - k_α) * 2 ^ k_α := by rw [← pow_add, Nat.sub_add_cancel hαb]
    rw [h1, Nat.mul_div_cancel_left _ hμpos]
  have hdiv_bα : 2 ^ k_b / 2 ^ k_α = 2 ^ (k_b - k_α) := by
    have h1 : 2 ^ k_b = 2 ^ k_α * 2 ^ (k_b - k_α) := by rw [← pow_add, Nat.add_sub_of_le hαb]
    rw [h1, Nat.mul_div_cancel_left _ (by positivity)]
  have hceil_b : ceilDiv (2 ^ k_b) (2 ^ (k_b - k_α)) = 2 ^ k_α := by
    rw [ceilDiv_eq_div_of_dvd hμpos hμdvd, hdiv_b]
  have hmod_b : 2 ^ k_b % 2 ^ (k_b - k_α) = 0 := Nat.mod_eq_zero_of_dvd hμdvd
  have hceil_N : ceilDiv (2 ^ k_N) (2 ^ (k_α + k_lam)) = 2 ^ (k_N - (k_α + k_lam)) := by
    rw [ceilDiv_eq_div_of_dvd (by positivity) hlamdvd]
    have h1 : 2 ^ k_N = 2 ^ (k_α + k_lam) * 2 ^ (k_N - (k_α + k_lam)) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [h1, Nat.mul_div_cancel_left _ (by positivity)]
  have hdirty : dirtyAncillaCount (2 ^ (k_b - k_α)) (k_α + k_lam) =
      2 ^ k_b * 2 ^ k_lam - 2 ^ k_b / 2 ^ k_α := by
    rw [dirtyAncillaCount_eq_mul, hdiv_bα, Nat.mul_sub_left_distrib, mul_one, ← pow_add,
      show k_b - k_α + (k_α + k_lam) = k_b + k_lam by omega, pow_add]
  have hform_eq : (qromToffoliFormula (2 ^ k_N) (2 ^ k_b) (2 ^ (k_b - k_α))
        (2 ^ (k_α + k_lam)) : ℚ) =
      bitBatchFormula (2 ^ k_N : ℕ) (2 ^ k_b : ℕ) (2 ^ k_lam : ℕ) (2 ^ k_α : ℕ) := by
    rw [qromToffoliFormula_eq_sum]
    unfold bitBatchFormula
    rw [hceil_b, hdiv_b, ← Int.natCast_emod, hmod_b, hceil_N]
    have hqN : (2 : ℚ) ^ (k_N - (k_α + k_lam)) =
        (2 : ℚ) ^ k_N / ((2 : ℚ) ^ k_α * (2 : ℚ) ^ k_lam) := by
      rw [eq_div_iff (by positivity)]
      rw [← pow_add, ← pow_add, Nat.sub_add_cancel (by omega)]
    have hqμ : (2 : ℚ) ^ (k_b - k_α) = (2 : ℚ) ^ k_b / (2 : ℚ) ^ k_α := by
      rw [eq_div_iff (by positivity)]
      rw [← pow_add, Nat.sub_add_cancel hαb]
    have hqlam : (2 : ℚ) ^ (k_α + k_lam) = (2 : ℚ) ^ k_α * (2 : ℚ) ^ k_lam := pow_add _ _ _
    push_cast
    rw [hqN, hqμ, hqlam]
    have hα0 : (2 : ℚ) ^ k_α ≠ 0 := by positivity
    have hlam0 : (2 : ℚ) ^ k_lam ≠ 0 := by positivity
    field_simp [hα0, hlam0]
    ring
  refine ⟨?_, ?_, hdirty, realizesOn_bitPacketQromCircuit f hasCtrl hμpos hkr hNpow⟩
  · have hleZ := toffoliCount_bitPacketQromCircuit_le_formula f hasCtrl hμpos hkr hNpow
    have hleQ : (toffoliCount (bitPacketQromCircuit f (2 ^ (k_b - k_α)) (k_α + k_lam) hasCtrl hkr) :
        ℚ) ≤ (qromToffoliFormula (2 ^ k_N) (2 ^ k_b) (2 ^ (k_b - k_α))
          (2 ^ (k_α + k_lam)) : ℚ) := by
      exact_mod_cast hleZ
    rwa [hform_eq] at hleQ
  · rintro rfl
    have heqZ := toffoliCount_controlled_bitPacketQromCircuit_eq f hμpos hμle hkr hNpow
    have heqQ : (toffoliCount (bitPacketQromCircuit f (2 ^ (k_b - k_α)) (k_α + k_lam) true hkr) :
        ℚ) = (qromToffoliFormula (2 ^ k_N) (2 ^ k_b) (2 ^ (k_b - k_α))
          (2 ^ (k_α + k_lam)) : ℚ) := by
      exact_mod_cast heqZ
    rwa [hform_eq] at heqQ

/-- **Section 2.4, `α = b` specialization (`main.tex:265`, Fig. 3)**: Single-bit packet QROM
(`μ = 1`) uses `b * λ - 1` dirty ancillas and Toffoli cost
`(1 + 1 / b) * (N / λ) + 2 * (b + 1) * (b * λ - 2)`. -/
theorem halving_qrom_alpha_eq_b {k_N k_b k_lam : ℕ}
    (f : Fin (2 ^ k_N) → (Fin (2 ^ k_b) → Bool)) (hasCtrl : Bool)
    (hkr : 1 ≤ k_b + k_lam) (hN : k_b + k_lam < k_N) :
    let C := bitPacketQromCircuit f 1 (k_b + k_lam) hasCtrl hkr
    (toffoliCount C : ℚ) ≤
      (1 + 1 / (2 ^ k_b : ℕ)) * ((2 ^ k_N : ℕ) / (2 ^ k_lam : ℕ)) +
        2 * ((2 ^ k_b : ℕ) + 1) * ((2 ^ k_b : ℕ) * (2 ^ k_lam : ℕ) - 2) ∧
    (hasCtrl = true →
      (toffoliCount C : ℚ) =
        (1 + 1 / (2 ^ k_b : ℕ)) * ((2 ^ k_N : ℕ) / (2 ^ k_lam : ℕ)) +
          2 * ((2 ^ k_b : ℕ) + 1) * ((2 ^ k_b : ℕ) * (2 ^ k_lam : ℕ) - 2)) ∧
    dirtyAncillaCount 1 (k_b + k_lam) = 2 ^ k_b * 2 ^ k_lam - 1 ∧
    RealizesOn C (ValidQromInput (2 ^ k_N) (2 ^ k_b) 1 (k_b + k_lam) hasCtrl) (fun _ ↦ 1)
      (qromTargetState f 1 (k_b + k_lam) hasCtrl) := by
  have h := parametric_bit_packet_qrom f hasCtrl (le_refl k_b) hkr hN
  have hsub : 2 ^ (k_b - k_b) = 1 := by simp
  have hb0 : ((2 ^ k_b : ℕ) : ℚ) ≠ 0 := by positivity
  have hself := bitBatchFormula_self (2 ^ k_N : ℕ) (2 ^ k_b : ℕ) (2 ^ k_lam : ℕ) hb0
  dsimp only at h
  rw [Nat.div_self (show 0 < 2 ^ k_b by positivity)] at h
  have hcast : ∀ μ, μ = 1 →
      ((toffoliCount (bitPacketQromCircuit f μ (k_b + k_lam) hasCtrl hkr) : ℚ) ≤
          bitBatchFormula (2 ^ k_N : ℕ) (2 ^ k_b : ℕ) (2 ^ k_lam : ℕ) (2 ^ k_b : ℕ) ∧
        (hasCtrl = true →
          (toffoliCount (bitPacketQromCircuit f μ (k_b + k_lam) hasCtrl hkr) : ℚ) =
            bitBatchFormula (2 ^ k_N : ℕ) (2 ^ k_b : ℕ) (2 ^ k_lam : ℕ) (2 ^ k_b : ℕ)) ∧
        dirtyAncillaCount μ (k_b + k_lam) = 2 ^ k_b * 2 ^ k_lam - 1 ∧
        RealizesOn (bitPacketQromCircuit f μ (k_b + k_lam) hasCtrl hkr)
          (ValidQromInput (2 ^ k_N) (2 ^ k_b) μ (k_b + k_lam) hasCtrl) (fun _ ↦ 1)
          (qromTargetState f μ (k_b + k_lam) hasCtrl)) →
      (toffoliCount (bitPacketQromCircuit f 1 (k_b + k_lam) hasCtrl hkr) : ℚ) ≤
        (1 + 1 / (2 ^ k_b : ℕ)) * ((2 ^ k_N : ℕ) / (2 ^ k_lam : ℕ)) +
          2 * ((2 ^ k_b : ℕ) + 1) * ((2 ^ k_b : ℕ) * (2 ^ k_lam : ℕ) - 2) ∧
      (hasCtrl = true →
        (toffoliCount (bitPacketQromCircuit f 1 (k_b + k_lam) hasCtrl hkr) : ℚ) =
          (1 + 1 / (2 ^ k_b : ℕ)) * ((2 ^ k_N : ℕ) / (2 ^ k_lam : ℕ)) +
            2 * ((2 ^ k_b : ℕ) + 1) * ((2 ^ k_b : ℕ) * (2 ^ k_lam : ℕ) - 2)) ∧
      dirtyAncillaCount 1 (k_b + k_lam) = 2 ^ k_b * 2 ^ k_lam - 1 ∧
      RealizesOn (bitPacketQromCircuit f 1 (k_b + k_lam) hasCtrl hkr)
        (ValidQromInput (2 ^ k_N) (2 ^ k_b) 1 (k_b + k_lam) hasCtrl) (fun _ ↦ 1)
        (qromTargetState f 1 (k_b + k_lam) hasCtrl) := by
    rintro _ rfl h'
    exact ⟨hself ▸ h'.1, fun hc ↦ hself ▸ h'.2.1 hc, h'.2.2.1, h'.2.2.2⟩
  exact hcast (2 ^ (k_b - k_b)) hsub h

/-- Explicit finite-`N` dominance over SelectSwap (`main.tex:267-270`): whenever `b ≥ 2`, `λ ≥ 1`,
and `N > 2 * b * λ * (b + 1) * (b * λ - 2) / (b - 1)`, the `α = b` bit-packet QROM uses strictly
fewer Toffoli gates than SelectSwap. -/
theorem halving_cost_lt_selectSwap {N b lam : ℚ} (hb : 2 ≤ b) (hlam : 1 ≤ lam)
    (hN : 2 * b * lam * (b + 1) * (b * lam - 2) < (b - 1) * N) :
    bitBatchFormula N b lam b < selectSwapFormula N b lam := by
  have hb0 : b ≠ 0 := by linarith
  have hlam0 : 0 < lam := by linarith
  rw [bitBatchFormula_self N b lam hb0]
  unfold selectSwapFormula
  have hdiff : (2 * (N / lam) + 4 * b * (lam - 1)) -
      ((1 + 1 / b) * (N / lam) + 2 * (b + 1) * (b * lam - 2)) =
      ((b - 1) * N - 2 * b * lam * (b + 1) * (b * lam - 2)) / (b * lam) + 4 * b * (lam - 1) := by
    field_simp [hb0, ne_of_gt hlam0]
    ring
  have hpos1 : 0 < ((b - 1) * N - 2 * b * lam * (b + 1) * (b * lam - 2)) / (b * lam) :=
    div_pos (by linarith) (by positivity)
  have hpos2 : 0 ≤ 4 * b * (lam - 1) := by nlinarith
  linarith

/-- Asymptotic halving ratio (`main.tex:267-270`): for any fixed `b ≥ 1` and `λ ≥ 1`, the ratio of
the `α = b` bit-packet QROM Toffoli cost to the SelectSwap Toffoli cost tends to `(1 + 1 / b) / 2`
as `N → ∞`. -/
theorem halving_ratio_tendsto {b lam : ℕ} (hb : 1 ≤ b) (hlam : 1 ≤ lam) :
    Filter.Tendsto
      (fun N : ℕ ↦
        ((bitBatchFormula N b lam b : ℚ) : ℝ) / ((selectSwapFormula N b lam : ℚ) : ℝ))
      Filter.atTop (nhds ((1 + 1 / (b : ℝ)) / 2)) := by
  have hbQ : (b : ℚ) ≠ 0 := by positivity
  have hbR : (b : ℝ) ≠ 0 := by positivity
  have hlamR : (lam : ℝ) ≠ 0 := by positivity
  set c₁ : ℝ := 2 * ((b : ℝ) + 1) * ((b : ℝ) * (lam : ℝ) - 2)
  set c₂ : ℝ := 4 * (b : ℝ) * ((lam : ℝ) - 1)
  have heq : ∀ᶠ N : ℕ in Filter.atTop,
      ((bitBatchFormula N b lam b : ℚ) : ℝ) / ((selectSwapFormula N b lam : ℚ) : ℝ) =
        ((1 + 1 / (b : ℝ)) / (lam : ℝ) + c₁ / (N : ℝ)) /
          (2 / (lam : ℝ) + c₂ / (N : ℝ)) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with N hN
    have hNR : (N : ℝ) ≠ 0 := by positivity
    rw [bitBatchFormula_self N b lam hbQ]
    unfold selectSwapFormula
    push_cast
    field_simp [hNR, hlamR, hbR]
    ring
  rw [Filter.tendsto_congr' heq]
  have hnum : Filter.Tendsto (fun N : ℕ ↦ (1 + 1 / (b : ℝ)) / (lam : ℝ) + c₁ / (N : ℝ))
      Filter.atTop (nhds ((1 + 1 / (b : ℝ)) / (lam : ℝ))) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_const_div_atTop_nhds_zero_nat c₁)
  have hden : Filter.Tendsto (fun N : ℕ ↦ 2 / (lam : ℝ) + c₂ / (N : ℝ))
      Filter.atTop (nhds (2 / (lam : ℝ))) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_const_div_atTop_nhds_zero_nat c₂)
  have hlim := hnum.div hden (by positivity)
  have hsimp : (1 + 1 / (b : ℝ)) / (lam : ℝ) / (2 / (lam : ℝ)) = (1 + 1 / (b : ℝ)) / 2 := by
    field_simp [hlamR]
  rwa [hsimp] at hlim

/-! ### Appendix A: Rescaling `λ' = λ ⌊b / μ⌋` (`main.tex:308-312`) -/

/-- Dirty ancilla budget under rescaling `λ' = λ ⌊b / μ⌋` (`main.tex:308`):
`(λ ⌊b / μ⌋ - 1) * μ ≤ λ * b - μ`, using at most `b - μ` additional dirty qubits relative to
`b * (λ - 1)`. -/
theorem rescaled_dirty_ancilla_bound {b μ lam : ℕ} (hμ : 0 < μ) (hμb : μ ≤ b) (hlam : 1 ≤ lam) :
    (lam * (b / μ) - 1) * μ ≤ lam * b - μ ∧
    (lam * (b / μ) - 1) * μ ≤ b * (lam - 1) + (b - μ) := by
  have hmul : μ * (b / μ) ≤ b := Nat.mul_div_le b μ
  have h1 : lam * (b / μ) * μ ≤ lam * b := by
    calc lam * (b / μ) * μ = lam * (μ * (b / μ)) := by ring
      _ ≤ lam * b := Nat.mul_le_mul_left lam hmul
  have hge1 : 1 ≤ lam * (b / μ) := by
    have : 1 ≤ b / μ := Nat.div_pos hμb hμ
    exact Nat.mul_le_mul hlam this
  have hsub : (lam * (b / μ) - 1) * μ = lam * (b / μ) * μ - μ := by
    rw [Nat.sub_mul, one_mul]
  have h2 : lam * b - μ = b * (lam - 1) + (b - μ) := by
    have : lam * b = b * (lam - 1) + b := by
      cases lam with
      | zero => omega
      | succ l => simp only [Nat.add_sub_cancel]; ring
    omega
  rw [hsub]
  exact ⟨Nat.sub_le_sub_right h1 μ, by rw [← h2]; exact Nat.sub_le_sub_right h1 μ⟩

/-- **Appendix A rescaled cost formula (Equation (A7), `main.tex:310-312`)**: when
`λ' = λ ⌊b / μ⌋ = 2 ^ k'` with `1 < λ' < N`, Theorem 1 instantiated at `λ'` achieves the exact
rescaled Toffoli cost `qromToffoliFormula N b μ (λ * (b / μ))`, and when `N, b, μ, λ` are powers
of two with `α = b / μ`, this simplifies identically to Equation (6) (`bitBatchFormula`). -/
theorem rescaled_formula_eq_bitBatchFormula {k_N k_b k_μ k_lam : ℕ}
    (hμb : k_μ ≤ k_b) (hN : (k_b - k_μ) + k_lam < k_N) :
    (qromToffoliFormula (2 ^ k_N) (2 ^ k_b) (2 ^ k_μ)
        (2 ^ k_lam * (2 ^ k_b / 2 ^ k_μ)) : ℚ) =
      bitBatchFormula (2 ^ k_N : ℕ) (2 ^ k_b : ℕ) (2 ^ k_lam : ℕ) (2 ^ (k_b - k_μ) : ℕ) := by
  have hμpos : 0 < 2 ^ k_μ := by positivity
  have hμdvd : 2 ^ k_μ ∣ 2 ^ k_b := ⟨2 ^ (k_b - k_μ), by rw [← pow_add, Nat.add_sub_of_le hμb]⟩
  have hdiv_b : 2 ^ k_b / 2 ^ k_μ = 2 ^ (k_b - k_μ) := by
    have h1 : 2 ^ k_b = 2 ^ k_μ * 2 ^ (k_b - k_μ) := by rw [← pow_add, Nat.add_sub_of_le hμb]
    rw [h1, Nat.mul_div_cancel_left _ hμpos]
  have hlam' : 2 ^ k_lam * (2 ^ k_b / 2 ^ k_μ) = 2 ^ ((k_b - k_μ) + k_lam) := by
    rw [hdiv_b, ← pow_add, Nat.add_comm]
  have hceil_b : ceilDiv (2 ^ k_b) (2 ^ k_μ) = 2 ^ (k_b - k_μ) := by
    rw [ceilDiv_eq_div_of_dvd hμpos hμdvd, hdiv_b]
  have hmod_b : 2 ^ k_b % 2 ^ k_μ = 0 := Nat.mod_eq_zero_of_dvd hμdvd
  have hlamdvd : 2 ^ ((k_b - k_μ) + k_lam) ∣ 2 ^ k_N :=
    ⟨2 ^ (k_N - ((k_b - k_μ) + k_lam)), by rw [← pow_add, Nat.add_sub_of_le (by omega)]⟩
  have hceil_N : ceilDiv (2 ^ k_N) (2 ^ ((k_b - k_μ) + k_lam)) =
      2 ^ (k_N - ((k_b - k_μ) + k_lam)) := by
    rw [ceilDiv_eq_div_of_dvd (by positivity) hlamdvd]
    have h1 : 2 ^ k_N = 2 ^ ((k_b - k_μ) + k_lam) * 2 ^ (k_N - ((k_b - k_μ) + k_lam)) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [h1, Nat.mul_div_cancel_left _ (by positivity)]
  rw [hlam', qromToffoliFormula_eq_sum]
  unfold bitBatchFormula
  rw [hceil_b, hdiv_b, ← Int.natCast_emod, hmod_b, hceil_N]
  have hqN : (2 : ℚ) ^ (k_N - ((k_b - k_μ) + k_lam)) =
      (2 : ℚ) ^ k_N / ((2 : ℚ) ^ (k_b - k_μ) * (2 : ℚ) ^ k_lam) := by
    rw [eq_div_iff (by positivity)]
    rw [← pow_add, ← pow_add, Nat.sub_add_cancel (by omega)]
  have hqμ : (2 : ℚ) ^ k_μ = (2 : ℚ) ^ k_b / (2 : ℚ) ^ (k_b - k_μ) := by
    rw [eq_div_iff (by positivity)]
    rw [← pow_add, Nat.add_sub_of_le hμb]
  have hqlam : (2 : ℚ) ^ ((k_b - k_μ) + k_lam) =
      (2 : ℚ) ^ (k_b - k_μ) * (2 : ℚ) ^ k_lam := pow_add _ _ _
  push_cast
  rw [hqN, hqμ, hqlam]
  have hα0 : (2 : ℚ) ^ (k_b - k_μ) ≠ 0 := by positivity
  have hlam0 : (2 : ℚ) ^ k_lam ≠ 0 := by positivity
  field_simp [hα0, hlam0]
  ring

/-! ### Intended-domain non-vacuity witnesses -/

/-- Concrete non-degenerate intended-domain witness for Theorem 1 (`thm_mu_bit_qrom`):
`N = 16`, `b = 5`, `μ = 2`, `k_r = 2` (`λ = 4`), with non-constant lookup table `f`,
non-zero address `x = 13` (`q = 3, r = 1`), and non-zero dirty ancilla state `φ`, showing
`ValidQromInput` is inhabited, output genuinely flips from `false` to `true`, dirty ancillas
are preserved, and the circuit satisfies the exact Theorem 1 Toffoli bound. -/
theorem nonvacuity_thm_mu_bit_qrom :
    ∃ (f : Fin 16 → (Fin 5 → Bool)) (x : Fin (QromLayout.width 16 5 2 2 false) → Bool),
      ValidQromInput 16 5 2 2 false x ∧
      natOfMSB x (QromLayout.fullAddr 16 5 2 2 false) = 13 ∧
      x (QromLayout.dirtyWire 16 5 2 2 false 1 (le_refl 1) (by omega) 0 (by omega)) = true ∧
      qromTargetState f 2 2 false x (QromLayout.outWire 16 5 2 2 false 0) = true ∧
      qromTargetState f 2 2 false x
        (QromLayout.dirtyWire 16 5 2 2 false 1 (le_refl 1) (by omega) 0 (by omega)) = true ∧
      (toffoliCount (bitPacketQromCircuit f 2 2 false (by omega)) : ℤ) ≤
        qromToffoliFormula 16 5 2 4 := by
  let f : Fin 16 → (Fin 5 → Bool) := fun a j ↦ a.val.testBit j.val
  let x : Fin (QromLayout.width 16 5 2 2 false) → Bool := fun w ↦
    if w.val < 4 then (13 : ℕ).testBit (3 - w.val)
    else if w.val = QromLayout.dirtyStart 16 5 2 then true
    else false
  have hqbits : quotientBits 16 2 = 2 := by decide
  have hfull_len : (QromLayout.fullAddr 16 5 2 2 false).length = 4 := by
    simp [QromLayout.fullAddr_eq_append, hqbits]
  have haddr13 : natOfMSB x (QromLayout.fullAddr 16 5 2 2 false) = 13 := by
    refine natOfMSB_of_testBit x (QromLayout.fullAddr 16 5 2 2 false) 13
      (by rw [hfull_len]; decide) fun i hi ↦ ?_
    have hi4 : i < 4 := by rwa [← hfull_len]
    have hval : ((QromLayout.fullAddr 16 5 2 2 false)[i]'hi).val = i := by
      have hl : (QromLayout.qAddr 16 5 2 2 false).length = 2 := by
        simp [QromLayout.length_qAddr, hqbits]
      have hcat := QromLayout.fullAddr_eq_append 16 5 2 2 false
      by_cases hi2 : i < 2
      · have h1 : (QromLayout.fullAddr 16 5 2 2 false)[i]'hi =
            (QromLayout.qAddr 16 5 2 2 false)[i]'(by omega) := by
          simp only [hcat]
          exact List.getElem_append_left (by omega)
        rw [h1]
        simp [QromLayout.qAddr_eq_ofFn, QromLayout.val_qWire]
      · have h1 : (QromLayout.fullAddr 16 5 2 2 false)[i]'hi =
            (QromLayout.rAddr 16 5 2 2 false)[i - 2]'(by
              simp [QromLayout.length_rAddr]; omega) := by
          have hge : (QromLayout.qAddr 16 5 2 2 false).length ≤ i := by omega
          simp only [hcat, List.getElem_append_right hge, hl]
        rw [h1]
        simp only [QromLayout.rAddr_eq_ofFn, List.getElem_ofFn, QromLayout.val_rWire,
          QromLayout.rStart_eq_quotientBits, hqbits]
        omega
    dsimp only [x]
    rw [hval, hfull_len]
    simp only [hi4, ↓reduceIte]
  refine ⟨f, x, ?_, haddr13, ?_, ?_, ?_, ?_⟩
  · refine ⟨by rw [haddr13]; omega, fun t ↦ ?_, fun a ↦ ?_⟩
    · simp only [x, QromLayout.val_outWire, QromLayout.dirtyStart_eq_outStart_add,
        QromLayout.outStart_eq_rStart_add, QromLayout.rStart_eq_quotientBits, hqbits]
      have ht := t.isLt
      split_ifs <;> first | rfl | omega
    · simp only [x, QromLayout.val_ancWire, QromLayout.ancStart_eq_dirtyStart_add,
        QromLayout.dirtyStart_eq_outStart_add, QromLayout.outStart_eq_rStart_add,
        QromLayout.rStart_eq_quotientBits, dirtyAncillaCount_eq_mul, hqbits]
      split_ifs <;> first | rfl | omega
  · simp only [x, QromLayout.val_dirtyWire, QromLayout.dirtyStart_eq_outStart_add,
      QromLayout.outStart_eq_rStart_add, QromLayout.rStart_eq_quotientBits, hqbits]
    decide
  · have hO : QromLayout.outStart 16 2 ≤ (QromLayout.outWire 16 5 2 2 false 0).val ∧
        (QromLayout.outWire 16 5 2 2 false 0).val < QromLayout.dirtyStart 16 5 2 := by
      simp [QromLayout.val_outWire, QromLayout.dirtyStart_eq_outStart_add]
    have hx0 : x (QromLayout.outWire 16 5 2 2 false 0) = false := by
      simp only [x, QromLayout.val_outWire, QromLayout.dirtyStart_eq_outStart_add,
        QromLayout.outStart_eq_rStart_add, QromLayout.rStart_eq_quotientBits, hqbits,
        Fin.val_zero]
      rfl
    rw [qromTargetState_of_out _ _ _ _ _ _ hO, haddr13, hx0, effCtrl_false]
    simp only [QromLayout.val_outWire, Nat.add_sub_cancel_left, fBit_eq_dite, f]
    decide
  · have hnotO : ¬ (QromLayout.outStart 16 2 ≤
        (QromLayout.dirtyWire 16 5 2 2 false 1 (le_refl 1) (by omega) 0 (by omega)).val ∧
        (QromLayout.dirtyWire 16 5 2 2 false 1 (le_refl 1) (by omega) 0 (by omega)).val <
          QromLayout.dirtyStart 16 5 2) := by
      simp [QromLayout.val_dirtyWire]
    rw [qromTargetState_of_not_out _ _ _ _ _ _ hnotO]
    simp only [x, QromLayout.val_dirtyWire, QromLayout.dirtyStart_eq_outStart_add,
      QromLayout.outStart_eq_rStart_add, QromLayout.rStart_eq_quotientBits, hqbits]
    rfl
  · exact (thm_mu_bit_qrom f (by omega) (by omega) (by omega)).1

/-- Concrete non-degenerate witness for Section II.B measurement-based uncomputation
(`phase_lookup_uncomputation`) at `N = 8, k_r = 2 (λ' = 4)`, showing non-trivial `-1` phase
kickback on a valid basis state with a non-zero dirty ancilla qubit. -/
theorem nonvacuity_phase_lookup :
    ∃ (g : Fin 8 → Bool) (x : Fin (QromLayout.width 8 0 1 2 false) → Bool),
      ValidQromInput 8 0 1 2 false x ∧
      natOfMSB x (QromLayout.fullAddr 8 0 1 2 false) = 5 ∧
      g ⟨5, by omega⟩ = true ∧
      x (QromLayout.dirtyWire 8 0 1 2 false 1 (le_refl 1) (by omega) 0 (by omega)) = true ∧
      (toffoliCount (phaseLookupCircuit g 2 false) : ℤ) ≤ 6 := by
  let g : Fin 8 → Bool := fun a ↦ a.val.testBit 0
  let x : Fin (QromLayout.width 8 0 1 2 false) → Bool := fun w ↦
    if w.val < 3 then (5 : ℕ).testBit (2 - w.val)
    else if w.val = QromLayout.dirtyStart 8 0 2 then true
    else false
  have hqbits : quotientBits 8 2 = 1 := by decide
  have hfull_len : (QromLayout.fullAddr 8 0 1 2 false).length = 3 := by
    simp [QromLayout.fullAddr_eq_append, hqbits]
  have haddr5 : natOfMSB x (QromLayout.fullAddr 8 0 1 2 false) = 5 := by
    refine natOfMSB_of_testBit x (QromLayout.fullAddr 8 0 1 2 false) 5
      (by rw [hfull_len]; decide) fun i hi ↦ ?_
    have hi3 : i < 3 := by rwa [← hfull_len]
    have hval : ((QromLayout.fullAddr 8 0 1 2 false)[i]'hi).val = i := by
      have hl : (QromLayout.qAddr 8 0 1 2 false).length = 1 := by
        simp [QromLayout.length_qAddr, hqbits]
      have hcat := QromLayout.fullAddr_eq_append 8 0 1 2 false
      by_cases hi1 : i < 1
      · have h1 : (QromLayout.fullAddr 8 0 1 2 false)[i]'hi =
            (QromLayout.qAddr 8 0 1 2 false)[i]'(by omega) := by
          simp only [hcat]
          exact List.getElem_append_left (by omega)
        rw [h1]
        simp [QromLayout.qAddr_eq_ofFn, QromLayout.val_qWire]
      · have h1 : (QromLayout.fullAddr 8 0 1 2 false)[i]'hi =
            (QromLayout.rAddr 8 0 1 2 false)[i - 1]'(by
              simp [QromLayout.length_rAddr]; omega) := by
          have hge : (QromLayout.qAddr 8 0 1 2 false).length ≤ i := by omega
          simp only [hcat, List.getElem_append_right hge, hl]
        rw [h1]
        simp only [QromLayout.rAddr_eq_ofFn, List.getElem_ofFn, QromLayout.val_rWire,
          QromLayout.rStart_eq_quotientBits, hqbits]
        omega
    dsimp only [x]
    rw [hval, hfull_len]
    simp only [hi3, ↓reduceIte]
  refine ⟨g, x, ?_, haddr5, by decide, ?_, ?_⟩
  · refine ⟨by rw [haddr5]; omega, fun t ↦ Fin.elim0 t, fun a ↦ ?_⟩
    simp only [x, QromLayout.val_ancWire, QromLayout.ancStart_eq_dirtyStart_add,
      QromLayout.dirtyStart_eq_outStart_add, QromLayout.outStart_eq_rStart_add,
      QromLayout.rStart_eq_quotientBits, dirtyAncillaCount_eq_mul, hqbits]
    split_ifs <;> first | rfl | omega
  · simp only [x, QromLayout.val_dirtyWire, QromLayout.dirtyStart_eq_outStart_add,
      QromLayout.outStart_eq_rStart_add, QromLayout.rStart_eq_quotientBits, hqbits]
    decide
  · have h := (phase_lookup_uncomputation (k_r := 2) g false (by omega) (by omega)).1
    have hc : ceilDiv 8 (2 ^ 2) = 2 := by decide
    rw [hc] at h
    norm_num at h
    exact_mod_cast h

end Papers.arxiv_2605_20334
