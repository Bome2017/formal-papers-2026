module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Kwaśnicki, Marcin Napiórkowski,
   Sören Petrat, Michał Pietruszka, "Dynamics of low energy wave packets in the one-dimensional
   quantum Heisenberg ferromagnet", arXiv:2610.17883 (v1), https://arxiv.org/abs/2610.17883.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17883.EigenvalueComparison
public import Papers.arxiv_2610_17883.OneBodyReduction

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Packet Assumptions, Short-Time Duhamel Bound, Optimality Heuristics, and `K = 0` Exact Overlap

This module formalizes Remark 4.1, Proposition 4.2, Section 1.3 Optimality Heuristics
(`\eqref{est_pre}`, `\eqref{est}`,
`\eqref{first_moment}`), Remark 4.3, and a joint non-vacuity
witness for `WavePacketAssumptions` from `arXiv:2610.17883v1`.

## Main declarations

- `Papers.arxiv_2610_17883.remark_4_1`, `wavePacketAssumptions_nonvacuous`:
  verification of `\eqref{eq:coefficient_l2_bound}`,
  `\eqref{eq:first_packet_condition_verification}`, and
  `\eqref{eq:second_packet_condition_verification}` (Remark 4.1) and joint non-vacuity of
  `WavePacketAssumptions` on `SpinChainSpace 1 L 1`.
- `Papers.arxiv_2610_17883.shortTimeDefectVec`, `shortTimeDefectState`,
  `heisenbergHam_sub_freePairEnergy_twoMagnonBasisState`, `norm_sq_shortTimeDefectState`,
  `norm_wavePacketExact_sub_free_le_integral`, `prop_short_times`:
  boundary-defect state `B_K`, `\eqref{eq:hamminusE}`, `‖B_K‖^2 = 4 / L`, Duhamel bound
  `\eqref{shorttime1}`, and Proposition 4.2 (`\eqref{norm_diff_short}`).
- `Papers.arxiv_2610_17883.norm_sq_exp_sub_phase_eq`, `norm_sq_exp_sub_phase_bounds`,
  `inner_sub_energy_eq`, `heisenbergHam_optimality_est_pre`, `heisenbergHam_optimality_est`,
  `heisenbergHam_optimality_first_moment`:
  exact identity `\eqref{est_pre}`, bounds `\eqref{est}`, and first moment `\eqref{first_moment}`
  from Section 1.3, stated generally for self-adjoint operators and instantiated for
  `heisenbergHam`.
- `Papers.arxiv_2610_17883.kZeroNormEigState`, `norm_kZeroNormEigState`,
  `heisenbergHam_kZeroNormEigState`, `norm_singleModeState_kZero`, `spinOneBodyEigVal_zero_eq`,
  `exact_energy_diff_one_dim_K_zero`, `exact_delta_one_dim_K_zero`:
  exact `K = 0` Bethe eigenstates, energy difference `\eqref{exact_energy_diff_one_dim_K_zero}`,
  and overlap defect `\eqref{exact_delta_1_d_details}` from Remark 4.3.

## Source correspondence

- `Spin_waves_dynamics_12102026_v3_MK_SP_MN.tex`:
  Section 1.3 (lines 331–378: `\eqref{def:Psi}`–`\eqref{first_moment}`),
  Remark 4.1 (`\label{rem_end_of_proof}`, lines 1685–1858),
  Proposition 4.2 (`\label{prop:shorttimes}`, lines 1876–1996), and
  Remark 4.3 (`\label{remark_asymptotic_bound}`, lines 2000–2025).

## Formalization Notes

None for the results formalized in this file.
-/

public section

namespace Papers.arxiv_2610_17883

open scoped BigOperators InnerProductSpace Matrix

/-! ### Private Helpers -/

section Helpers

private lemma neg_one_zpow_mul_self_h (K : ℤ) : ((-1 : ℂ) ^ K) * ((-1 : ℂ) ^ K) = 1 := by
  rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show K + K = 2 * K by ring, zpow_mul]; norm_num

private lemma star_neg_one_zpow_h (K : ℤ) : starRingEnd ℂ ((-1 : ℂ) ^ K) = (-1 : ℂ) ^ K := by
  rw [map_zpow₀, map_neg, map_one]

private lemma norm_neg_one_zpow_h (K : ℤ) : ‖(-1 : ℂ) ^ K‖ = 1 := by
  rw [norm_zpow, norm_neg, norm_one, one_zpow]

private lemma isSelfAdjoint_sub_ofReal_id {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (E₀ : ℝ) :
    IsSelfAdjoint (H - Complex.ofReal E₀ • ContinuousLinearMap.id ℂ E) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', map_sub,
    ContinuousLinearMap.isSelfAdjoint_iff'.mp hH, ← ContinuousLinearMap.star_eq_adjoint,
    star_smul, Complex.star_def, Complex.conj_ofReal, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_id]

private lemma exp_neg_I_smul_adjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (t : ℝ) :
    ContinuousLinearMap.adjoint (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) =
      NormedSpace.exp ((Complex.I * (t : ℂ)) • H) := by
  rw [← ContinuousLinearMap.star_eq_adjoint, NormedSpace.star_exp, star_smul, hH.star_eq]
  congr 1; simp

private lemma exp_neg_I_smul_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (t : ℝ) (x y : E) :
    ⟪NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) x,
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, exp_neg_I_smul_adjoint hH t,
    ← ContinuousLinearMap.exp_add_smul_apply]
  have h0 : Complex.I * (t : ℂ) + -Complex.I * (t : ℂ) = 0 := by ring
  rw [h0, zero_smul, NormedSpace.exp_zero]; rfl

private lemma exp_neg_I_smul_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (t : ℝ) (x : E) :
    ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) x‖ = ‖x‖ := by
  have h := exp_neg_I_smul_inner hH t x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have hsq : ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) x‖ ^ 2 = ‖x‖ ^ 2 :=
    Complex.ofReal_injective (by simpa using h)
  nlinarith [norm_nonneg (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) x), norm_nonneg x]

private lemma card_relMomentaSet_two_mul_le (L : ℕ) (K : ℤ) :
    2 * (relMomentaSet L K).card ≤ L := by
  have h := (finrank_oneBodySpace L K).symm.trans (finrank_oneBodySpace_eq L K)
  rw [h]; split_ifs <;> omega

private lemma mem_relMomentaSet_rep_h {L : ℕ} {K : ℤ} {k : ℚ} (hk : k ∈ relMomentaSet L K) :
    (Even K ∧ ∃ m : ℕ, 2 * m < L ∧ k = (m : ℚ)) ∨
      (¬ Even K ∧ ∃ m : ℕ, 2 * m + 1 < L ∧ k = (m : ℚ) + 1 / 2) := by
  rw [relMomentaSet_def] at hk
  by_cases hL : Even L <;> by_cases hK : Even K <;>
    simp only [hL, hK, ↓reduceIte, Finset.mem_image, Finset.mem_range] at hk <;>
    rcases hk with ⟨m, hm, rfl⟩
  · exact Or.inl ⟨hK, m, by omega, rfl⟩
  · exact Or.inr ⟨hK, m, by omega, rfl⟩
  · exact Or.inl ⟨hK, m, by omega, rfl⟩
  · rcases Nat.not_even_iff_odd.mp hL with ⟨q, rfl⟩; exact Or.inr ⟨hK, m, by omega, rfl⟩

private lemma mem_relMomentaSet_erase_zero_ge_half {L : ℕ} {K : ℤ} {k : ℚ}
    (hk : k ∈ (relMomentaSet L K).erase 0) : (1 / 2 : ℝ) ≤ (k : ℝ) := by
  obtain ⟨hk0, hkm⟩ := Finset.mem_erase.mp hk
  rcases mem_relMomentaSet_rep_h hkm with ⟨_, m, _, rfl⟩ | ⟨_, m, _, rfl⟩
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero fun h0 ↦ hk0 (by simp [h0])
    have hmr : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    push_cast; linarith
  · have hmr : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast; linarith

private lemma filter_relMomentaSet_card_le {L : ℕ} (hL : 1 ≤ L) (K : ℤ) {ε : ℝ} (hε : 0 ≤ ε) :
    (((relMomentaSet L K).filter fun k : ℚ ↦ (k : ℝ) / (L : ℝ) ≤ ε).card : ℝ) ≤
      ε * (L : ℝ) + 1 := by
  classical
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  let N : ℕ := Nat.floor (ε * (L : ℝ)) + 1
  have hN_le : (N : ℝ) ≤ ε * (L : ℝ) + 1 := by
    dsimp [N]; push_cast; linarith [Nat.floor_le (mul_nonneg hε hLpos.le)]
  have hcard : ((relMomentaSet L K).filter fun k : ℚ ↦ (k : ℝ) / (L : ℝ) ≤ ε).card ≤ N := by
    by_cases hK : Even K
    · refine (Finset.card_le_card (t := (Finset.range N).image fun m : ℕ ↦ (m : ℚ)) ?_).trans
        (Finset.card_image_le.trans (by simp))
      intro k hk; obtain ⟨hkm, hkle⟩ := Finset.mem_filter.mp hk
      rcases mem_relMomentaSet_rep_h hkm with ⟨_, m, _, rfl⟩ | ⟨hKn, _, _, _⟩
      · refine Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr ?_, rfl⟩
        have hm_le : (m : ℝ) ≤ ε * (L : ℝ) := by simpa using (div_le_iff₀ hLpos).mp hkle
        have hfl : m ≤ Nat.floor (ε * (L : ℝ)) := Nat.le_floor hm_le
        omega
      · exact absurd hK hKn
    · refine (Finset.card_le_card
        (t := (Finset.range N).image fun m : ℕ ↦ (m : ℚ) + 1 / 2) ?_).trans
        (Finset.card_image_le.trans (by simp))
      intro k hk; obtain ⟨hkm, hkle⟩ := Finset.mem_filter.mp hk
      rcases mem_relMomentaSet_rep_h hkm with ⟨hKe, _, _, _⟩ | ⟨_, m, _, rfl⟩
      · exact absurd hKe hK
      · refine Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr ?_, rfl⟩
        have hm_le : (m : ℝ) ≤ ε * (L : ℝ) := by
          have := (div_le_iff₀ hLpos).mp hkle; push_cast at this; linarith
        have hfl : m ≤ Nat.floor (ε * (L : ℝ)) := Nat.le_floor hm_le
        omega
  exact (Nat.cast_le.mpr hcard).trans hN_le

private lemma inner_eigenvec_cosModeVec {L : ℕ} (hL : 3 ≤ L) {K : ℤ} {k : ℚ}
    (hk : k ∈ relMomentaSet L K) {f : EuclideanSpace ℂ (Fin (L - 1))}
    (hf : f ∈ OneBodySpace L K) {lam : ℝ}
    (heig : oneBodyHamOp L K f = Complex.ofReal lam • f) :
    ((lam - freePairEnergy L 1 K k : ℝ) : ℂ) * ⟪f, cosModeVec L k⟫_ℂ =
      2 * (wavePacketGamma L K k : ℂ) * starRingEnd ℂ (f.ofLp ⟨0, by omega⟩) := by
  have hlhs : ⟪f, oneBodyHamOp L K (cosModeVec L k) -
        Complex.ofReal (freePairEnergy L 1 K k) • cosModeVec L k⟫_ℂ =
      ((lam - freePairEnergy L 1 K k : ℝ) : ℂ) * ⟪f, cosModeVec L k⟫_ℂ := by
    rw [inner_sub_right, inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (oneBodyHamOp_isSelfAdjoint L K),
      heig, inner_smul_left, Complex.conj_ofReal, Complex.ofReal_sub]; ring
  rw [← hlhs, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hsum_eq :
      ∑ i : Fin (L - 1),
          (oneBodyHamOp L K (cosModeVec L k) -
            Complex.ofReal (freePairEnergy L 1 K k) • cosModeVec L k).ofLp i * star (f.ofLp i) =
        (wavePacketGamma L K k : ℂ) * ∑ i : Fin (L - 1), starRingEnd ℂ (f.ofLp i) *
          ((if i.1 = 0 then (1 : ℂ) else 0) +
            (-1 : ℂ) ^ K * (if i.1 + 1 = L - 1 then 1 else 0)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((oneBodyHamOp L K (cosModeVec L k)).ofLp i -
          (freePairEnergy L 1 K k : ℂ) * (cosModeVec L k).ofLp i) * starRingEnd ℂ (f.ofLp i) = _
    rw [oneBodyHamOp_cosModeVec_sub hL hk i]; ring
  change (∑ i : Fin (L - 1),
      (oneBodyHamOp L K (cosModeVec L k) -
        Complex.ofReal (freePairEnergy L 1 K k) • cosModeVec L k).ofLp i * star (f.ofLp i)) = _
  rw [hsum_eq]
  let i0 : Fin (L - 1) := ⟨0, by omega⟩
  let ilast : Fin (L - 1) := ⟨L - 2, by omega⟩
  have hne : i0 ≠ ilast := Fin.ne_of_val_ne (by dsimp [i0, ilast]; omega)
  have hsum : (∑ i : Fin (L - 1), starRingEnd ℂ (f.ofLp i) *
        ((if i.1 = 0 then (1 : ℂ) else 0) +
          (-1 : ℂ) ^ K * (if i.1 + 1 = L - 1 then 1 else 0))) =
      2 * starRingEnd ℂ (f.ofLp i0) := by
    rw [Finset.sum_eq_add i0 ilast hne (fun i _ hi ↦ by
      have h0 : i.1 ≠ 0 := fun h ↦ hi.1 (Fin.ext h)
      have hl : i.1 + 1 ≠ L - 1 := fun h ↦ hi.2 (Fin.ext (by dsimp [ilast]; omega))
      simp [h0, hl]) (by simp) (by simp)]
    have hi0_0 : i0.1 = 0 := rfl
    have h1_ne : 1 ≠ L - 1 := by omega
    have hilast_ne0 : ilast.1 ≠ 0 := by dsimp [ilast]; omega
    have hilast_last : ilast.1 + 1 = L - 1 := by dsimp [ilast]; omega
    have hrev : ilast = i0.rev := Fin.ext (by rw [Fin.val_rev]; dsimp [i0, ilast]; omega)
    have hsym : f.ofLp ilast = (-1 : ℂ) ^ K * f.ofLp i0 := by
      rw [hrev, mem_oneBodySpace_iff_rev.mp hf i0]
    simp only [hi0_0, zero_add, h1_ne, hilast_ne0, hilast_last, ↓reduceIte, mul_zero, add_zero,
      mul_one, hsym, map_mul, star_neg_one_zpow_h]
    linear_combination starRingEnd ℂ (f.ofLp i0) * neg_one_zpow_mul_self_h K
  rw [hsum]; ring

end Helpers

/-! ### 1. Remark 4.1 and Joint Non-Vacuity -/

section Remark41

/-- **Remark 4.1**: verification of the wave-packet coefficient
estimates `\eqref{eq:coefficient_l2_bound}`, `\eqref{eq:first_packet_condition_verification}`,
and `\eqref{eq:second_packet_condition_verification}` for normalized packets supported on
`k / L ≤ ε` with `|K| / L ≤ ε ≤ ε₀ < 1 / 3`. -/
theorem remark_4_1 (K : ℤ) {ε₀ : ℝ} (hε₀0 : 0 < ε₀) (hε₀ : ε₀ < 1 / 3) :
    ∃ (C : ℝ) (L₀ : ℕ), 4 ≤ L₀ ∧ 0 < C ∧
      ∀ {L : ℕ} [NeZero L] {ε : ℝ} {c : ℚ → ℂ},
        L₀ ≤ L → 0 < ε → ε ≤ ε₀ → |(K : ℝ)| / (L : ℝ) ≤ ε →
        ‖wavePacketInit L K c‖ = 1 →
        (∀ k ∈ relMomentaSet L K, (k : ℝ) / (L : ℝ) > ε → c k = 0) →
        (∑ k ∈ relMomentaSet L K, ‖c k‖ ^ 2 ≤ C) ∧
        (∑ k ∈ relMomentaSet L K, ‖c k * (wavePacketGamma L K k : ℂ)‖ ^ 2 ≤ C * ε ^ 4) ∧
        (∑ k ∈ (relMomentaSet L K).erase 0,
          ‖c k * ((wavePacketGamma L K k / wavePacketTildeEPrime L K k : ℝ) : ℂ)‖ ^ 2 ≤
          C * ε ^ 2) := by
  have h12 : 0 < 1 - 2 * ε₀ := by linarith
  let Cnorm : ℝ := 2 / (1 - 2 * ε₀)
  let Cgamma : ℝ := (81 * Real.pi ^ 4 / 4) * Cnorm
  let Cratio : ℝ := (3 / 2 * (Real.pi * |(K : ℝ)| / 2 + 1)) ^ 2 * Cnorm
  let C : ℝ := max Cnorm (max Cgamma Cratio)
  let L₀ : ℕ := max 4 (Nat.ceil (4 / (1 - 2 * ε₀)))
  have hCnorm_pos : 0 < Cnorm := div_pos two_pos h12
  refine ⟨C, L₀, le_max_left _ _, lt_of_lt_of_le hCnorm_pos (le_max_left _ _),
    fun {L} _ {ε} {c} hLge hε0 hεle hKε hnorm hsupp ↦ ?_⟩
  have hL4 : 4 ≤ L := le_trans (le_max_left _ _) hLge
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLceil : 4 / (1 - 2 * ε₀) ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hLge))
  have h2L : 2 / (L : ℝ) ≤ (1 - 2 * ε₀) / 2 := by
    rw [div_le_iff₀ hLpos]; linarith [(div_le_iff₀ h12).mp hLceil]
  let I : Finset ℚ := (relMomentaSet L K).filter fun k : ℚ ↦ (k : ℝ) / (L : ℝ) ≤ ε
  have hsum_c : ∑ k ∈ relMomentaSet L K, c k = ∑ k ∈ I, c k := by
    rw [← Finset.sum_filter_add_sum_filter_not (relMomentaSet L K)
      (fun k : ℚ ↦ (k : ℝ) / (L : ℝ) ≤ ε)]
    have h0 : ∑ k ∈ (relMomentaSet L K).filter (fun k : ℚ ↦ ¬ (k : ℝ) / (L : ℝ) ≤ ε), c k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ hsupp k (Finset.mem_filter.mp hk).1
        (lt_of_not_ge (Finset.mem_filter.mp hk).2)
    rw [h0, add_zero]
  have hsum_sq : ∑ k ∈ relMomentaSet L K, ‖c k‖ ^ 2 = ∑ k ∈ I, ‖c k‖ ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (relMomentaSet L K)
      (fun k : ℚ ↦ (k : ℝ) / (L : ℝ) ≤ ε)]
    have h0 : ∑ k ∈ (relMomentaSet L K).filter (fun k : ℚ ↦ ¬ (k : ℝ) / (L : ℝ) ≤ ε),
        ‖c k‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [hsupp k (Finset.mem_filter.mp hk).1 (lt_of_not_ge (Finset.mem_filter.mp hk).2)]; simp
    rw [h0, add_zero]
  let S : ℝ := ∑ k ∈ relMomentaSet L K, ‖c k‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs : ‖∑ k ∈ relMomentaSet L K, c k‖ ^ 2 ≤ (I.card : ℝ) * S := by
    rw [hsum_c, show S = ∑ k ∈ I, ‖c k‖ ^ 2 from hsum_sq]
    calc ‖∑ k ∈ I, c k‖ ^ 2
        ≤ (∑ k ∈ I, (1 : ℝ) * ‖c k‖) ^ 2 := by
          simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le I c) 2
      _ ≤ (∑ _k ∈ I, (1 : ℝ) ^ 2) * ∑ k ∈ I, ‖c k‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq I _ _
      _ = (I.card : ℝ) * ∑ k ∈ I, ‖c k‖ ^ 2 := by simp
  have hM_le : (I.card : ℝ) ≤ ε * (L : ℝ) + 1 :=
    filter_relMomentaSet_card_le (by omega) K hε0.le
  have h2ML : (2 / (L : ℝ)) * (I.card : ℝ) ≤ 2 * ε₀ + 2 / (L : ℝ) := by
    have h1 : (2 / (L : ℝ)) * (I.card : ℝ) ≤ (2 / (L : ℝ)) * (ε * (L : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hM_le (by positivity)
    have h2 : (2 / (L : ℝ)) * (ε * (L : ℝ) + 1) = 2 * ε + 2 / (L : ℝ) := by
      field_simp [hLpos.ne']
    linarith
  have hnorm_id := norm_sq_wavePacketInit (by omega : 2 ≤ L) K c
  rw [hnorm, one_pow] at hnorm_id
  have hzero_nn : (0 : ℝ) ≤ if Even K then ‖c 0‖ ^ 2 else 0 := by split_ifs <;> positivity
  have hS_le_Cnorm : S ≤ Cnorm := by
    have hbound1 : (2 / (L : ℝ)) * ‖∑ k ∈ relMomentaSet L K, c k‖ ^ 2 ≤
        (2 * ε₀ + 2 / (L : ℝ)) * S :=
      (mul_le_mul_of_nonneg_left hcs (by positivity)).trans (by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2ML hS_nn)
    have hcoef_le : (1 - 2 * ε₀) / 2 * S ≤ 1 := by
      have : S - (2 / (L : ℝ)) * ‖∑ k ∈ relMomentaSet L K, c k‖ ^ 2 ≤ 1 := by linarith
      nlinarith
    exact (le_div_iff₀ h12).mpr (by linarith)
  have ha_le_eps : |Real.pi * (K : ℝ) / (2 * (L : ℝ))| ≤ Real.pi / 2 * ε := by
    rw [show Real.pi * (K : ℝ) / (2 * (L : ℝ)) = (Real.pi / 2) * ((K : ℝ) / (L : ℝ)) by ring,
      abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2), abs_div, abs_of_pos hLpos]
    exact mul_le_mul_of_nonneg_left hKε (by positivity)
  have hgamma_pt : ∀ k ∈ relMomentaSet L K, (k : ℝ) / (L : ℝ) ≤ ε →
      |wavePacketGamma L K k| ≤ (9 * Real.pi ^ 2 / 2) * ε ^ 2 := fun k hk hkle ↦ by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by
      rcases mem_relMomentaSet_rep_h hk with ⟨_, m, _, rfl⟩ | ⟨_, m, _, rfl⟩ <;> positivity
    have hb_le : |Real.pi * (k : ℝ) / (L : ℝ)| ≤ Real.pi * ε := by
      rw [show Real.pi * (k : ℝ) / (L : ℝ) = Real.pi * ((k : ℝ) / (L : ℝ)) by ring,
        abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hkle Real.pi_pos.le
    rw [wavePacketGamma_def, Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_two,
      show (Real.pi * (K : ℝ) / (L : ℝ) + 2 * Real.pi * (k : ℝ) / (L : ℝ)) / 2 =
        Real.pi * (K : ℝ) / (2 * (L : ℝ)) + Real.pi * (k : ℝ) / (L : ℝ) by ring,
      show (Real.pi * (K : ℝ) / (L : ℝ) - 2 * Real.pi * (k : ℝ) / (L : ℝ)) / 2 =
        Real.pi * (K : ℝ) / (2 * (L : ℝ)) - Real.pi * (k : ℝ) / (L : ℝ) by ring]
    have h1 := Real.abs_sin_le_abs.trans ((abs_add_le _ _).trans (add_le_add ha_le_eps hb_le))
    have h2 := Real.abs_sin_le_abs.trans ((abs_sub _ _).trans (add_le_add ha_le_eps hb_le))
    have hmul := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    linarith [show 2 * ((Real.pi / 2 * ε + Real.pi * ε) * (Real.pi / 2 * ε + Real.pi * ε)) =
      (9 * Real.pi ^ 2 / 2) * ε ^ 2 by ring]
  have h2_bound : ∑ k ∈ relMomentaSet L K, ‖c k * (wavePacketGamma L K k : ℂ)‖ ^ 2 ≤
      C * ε ^ 4 := by
    have hstep : ∑ k ∈ relMomentaSet L K, ‖c k * (wavePacketGamma L K k : ℂ)‖ ^ 2 ≤
        (81 * Real.pi ^ 4 / 4) * ε ^ 4 * S := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
      by_cases hkle : (k : ℝ) / (L : ℝ) ≤ ε
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        have hsq := pow_le_pow_left₀ (abs_nonneg _) (hgamma_pt k hk hkle) 2
        rw [show ((9 * Real.pi ^ 2 / 2) * ε ^ 2) ^ 2 = (81 * Real.pi ^ 4 / 4) * ε ^ 4 by ring]
          at hsq
        nlinarith [sq_nonneg ‖c k‖]
      · rw [hsupp k hk (lt_of_not_ge hkle)]; simp
    calc ∑ k ∈ relMomentaSet L K, ‖c k * (wavePacketGamma L K k : ℂ)‖ ^ 2
        ≤ (81 * Real.pi ^ 4 / 4) * ε ^ 4 * Cnorm :=
          hstep.trans (mul_le_mul_of_nonneg_left hS_le_Cnorm (by positivity))
      _ = Cgamma * ε ^ 4 := by dsimp [Cgamma]; ring
      _ ≤ C * ε ^ 4 :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
  have hcosK : (1 / 2 : ℝ) ≤ Real.cos (Real.pi * (K : ℝ) / (L : ℝ)) := by
    have harg : |Real.pi * (K : ℝ) / (L : ℝ)| ≤ Real.pi / 3 := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hLpos,
        show Real.pi * |(K : ℝ)| / (L : ℝ) = Real.pi * (|(K : ℝ)| / (L : ℝ)) by ring]
      nlinarith [Real.pi_pos]
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, harg.trans (by linarith [Real.pi_pos])⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ harg
  have hratio_pt : ∀ k ∈ (relMomentaSet L K).erase 0, (k : ℝ) / (L : ℝ) ≤ ε →
      |wavePacketGamma L K k / wavePacketTildeEPrime L K k| ≤
        (3 / 2 * (Real.pi * |(K : ℝ)| / 2 + 1)) * ε := fun k hk hkle ↦ by
    have hk_half : (1 / 2 : ℝ) ≤ (k : ℝ) := mem_relMomentaSet_erase_zero_ge_half hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    set a : ℝ := Real.pi * (K : ℝ) / (2 * (L : ℝ))
    set x : ℝ := Real.pi * (k : ℝ) / (L : ℝ)
    have hx_pos : 0 < x := by positivity
    have hx_lt_pi3 : x < Real.pi / 3 := by
      have : (k : ℝ) / (L : ℝ) < 1 / 3 := lt_of_le_of_lt (hkle.trans hεle) hε₀
      rw [show x = Real.pi * ((k : ℝ) / (L : ℝ)) by dsimp [x]; ring]; nlinarith [Real.pi_pos]
    have hcosx : (1 / 2 : ℝ) ≤ Real.cos x := by
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨hx_pos.le, by linarith [Real.pi_pos]⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
        hx_lt_pi3.le
    have hsinx_pos : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith [Real.pi_pos])
    have hsin2x_ge : Real.sin x ≤ Real.sin (2 * x) := by rw [Real.sin_two_mul]; nlinarith
    have hsinx_ge : 2 * (k : ℝ) / (L : ℝ) ≤ Real.sin x := by
      have hj := Real.mul_le_sin hx_pos.le (by linarith [Real.pi_pos] : x ≤ Real.pi / 2)
      rwa [show 2 / Real.pi * x = 2 * (k : ℝ) / (L : ℝ) by
        dsimp [x]; field_simp [Real.pi_ne_zero, hLpos.ne']] at hj
    have hsina_add : |Real.sin (a + x)| / Real.sin x ≤ Real.pi * |(K : ℝ)| / 2 + 1 := by
      rw [div_le_iff₀ hsinx_pos, Real.sin_add]
      have htri : |Real.sin a * Real.cos x + Real.cos a * Real.sin x| ≤
          |Real.sin a| * |Real.cos x| + |Real.cos a| * |Real.sin x| := by
        simpa only [abs_mul] using abs_add_le (Real.sin a * Real.cos x) (Real.cos a * Real.sin x)
      have h1 : |Real.sin a| ≤ Real.pi * |(K : ℝ)| / (2 * (L : ℝ)) := by
        refine Real.abs_sin_le_abs.trans ?_
        dsimp [a]; rw [abs_div, abs_mul, abs_of_pos Real.pi_pos,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * (L : ℝ))]
      have h2 : |Real.sin a| * |Real.cos x| ≤ Real.pi * |(K : ℝ)| / 2 * Real.sin x := by
        have hstep1 : |Real.sin a| * |Real.cos x| ≤ Real.pi * |(K : ℝ)| / (2 * (L : ℝ)) :=
          (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one x)).trans h1
        have hstep2 : Real.pi * |(K : ℝ)| / (2 * (L : ℝ)) ≤
            Real.pi * |(K : ℝ)| / 2 * (2 * (k : ℝ) / (L : ℝ)) := by
          rw [show Real.pi * |(K : ℝ)| / 2 * (2 * (k : ℝ) / (L : ℝ)) =
              (2 * (k : ℝ)) * (Real.pi * |(K : ℝ)| / (2 * (L : ℝ))) by ring]
          exact le_mul_of_one_le_left (by positivity) (by linarith)
        exact hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_left hsinx_ge (by positivity)))
      have h3 : |Real.cos a| * |Real.sin x| ≤ Real.sin x := by
        rw [abs_of_pos hsinx_pos]; exact mul_le_of_le_one_left hsinx_pos.le (Real.abs_cos_le_one a)
      linarith
    have hsina_sub : |Real.sin (a - x)| ≤ 3 * Real.pi / 2 * ε := by
      refine Real.abs_sin_le_abs.trans ((abs_sub a x).trans ?_)
      have hx_le : |x| ≤ Real.pi * ε := by
        rw [abs_of_pos hx_pos, show x = Real.pi * ((k : ℝ) / (L : ℝ)) by dsimp [x]; ring]
        exact mul_le_mul_of_nonneg_left hkle Real.pi_pos.le
      linarith
    have hgamma_eq : |wavePacketGamma L K k| = 2 * |Real.sin (a + x)| * |Real.sin (a - x)| := by
      rw [wavePacketGamma_def, Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_two,
        show (Real.pi * (K : ℝ) / (L : ℝ) + 2 * Real.pi * (k : ℝ) / (L : ℝ)) / 2 = a + x by
          dsimp [a, x]; ring,
        show (Real.pi * (K : ℝ) / (L : ℝ) - 2 * Real.pi * (k : ℝ) / (L : ℝ)) / 2 = a - x by
          dsimp [a, x]; ring]
    have hden_ge : 2 * Real.pi * Real.sin x ≤ |wavePacketTildeEPrime L K k| := by
      rw [wavePacketTildeEPrime_def,
        show 2 * Real.pi * (k : ℝ) / (L : ℝ) = 2 * x by dsimp [x]; ring]
      have hsin2x_pos : 0 < Real.sin (2 * x) := lt_of_lt_of_le hsinx_pos hsin2x_ge
      rw [abs_of_pos (by positivity)]
      calc 2 * Real.pi * Real.sin x
          = (4 * Real.pi * (1 / 2)) * Real.sin x := by ring
        _ ≤ (4 * Real.pi * Real.cos (Real.pi * (K : ℝ) / (L : ℝ))) * Real.sin x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcosK (by positivity))
              hsinx_pos.le
        _ ≤ (4 * Real.pi * Real.cos (Real.pi * (K : ℝ) / (L : ℝ))) * Real.sin (2 * x) :=
            mul_le_mul_of_nonneg_left hsin2x_ge (by positivity)
    rw [abs_div, hgamma_eq]
    calc 2 * |Real.sin (a + x)| * |Real.sin (a - x)| / |wavePacketTildeEPrime L K k|
        ≤ 2 * |Real.sin (a + x)| * |Real.sin (a - x)| / (2 * Real.pi * Real.sin x) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      _ = (Real.pi)⁻¹ * (|Real.sin (a + x)| / Real.sin x) * |Real.sin (a - x)| := by
          field_simp [Real.pi_ne_zero, hsinx_pos.ne']
      _ ≤ (Real.pi)⁻¹ * (Real.pi * |(K : ℝ)| / 2 + 1) * (3 * Real.pi / 2 * ε) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsina_add (by positivity))
            hsina_sub (abs_nonneg _) (by positivity)
      _ = (3 / 2 * (Real.pi * |(K : ℝ)| / 2 + 1)) * ε := by field_simp [Real.pi_ne_zero]
  have h3_bound : ∑ k ∈ (relMomentaSet L K).erase 0,
      ‖c k * ((wavePacketGamma L K k / wavePacketTildeEPrime L K k : ℝ) : ℂ)‖ ^ 2 ≤
      C * ε ^ 2 := by
    have hsub : ∑ k ∈ (relMomentaSet L K).erase 0,
        ‖c k * ((wavePacketGamma L K k / wavePacketTildeEPrime L K k : ℝ) : ℂ)‖ ^ 2 ≤
        (3 / 2 * (Real.pi * |(K : ℝ)| / 2 + 1)) ^ 2 * ε ^ 2 *
          ∑ k ∈ (relMomentaSet L K).erase 0, ‖c k‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
      by_cases hkle : (k : ℝ) / (L : ℝ) ≤ ε
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        have hsq := pow_le_pow_left₀ (abs_nonneg _) (hratio_pt k hk hkle) 2
        rw [mul_pow] at hsq; nlinarith [sq_nonneg ‖c k‖]
      · rw [hsupp k (Finset.mem_of_mem_erase hk) (lt_of_not_ge hkle)]; simp
    have herase_le : ∑ k ∈ (relMomentaSet L K).erase 0, ‖c k‖ ^ 2 ≤ S :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 _) (fun _ _ _ ↦ sq_nonneg _)
    calc ∑ k ∈ (relMomentaSet L K).erase 0,
          ‖c k * ((wavePacketGamma L K k / wavePacketTildeEPrime L K k : ℝ) : ℂ)‖ ^ 2
        ≤ (3 / 2 * (Real.pi * |(K : ℝ)| / 2 + 1)) ^ 2 * ε ^ 2 * Cnorm :=
          hsub.trans (mul_le_mul_of_nonneg_left (herase_le.trans hS_le_Cnorm) (by positivity))
      _ = Cratio * ε ^ 2 := by dsimp [Cratio]; ring
      _ ≤ C * ε ^ 2 :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
  exact ⟨hS_le_Cnorm.trans (le_max_left _ _), h2_bound, h3_bound⟩

/-- **Joint non-vacuity of `WavePacketAssumptions`**: for every total momentum `K : ℤ` and every
`ε > 0`, there exists `L₀ ≥ 4` such that for every chain length `L ≥ L₀`, an explicit normalized
single-mode two-spin-wave state in `SpinChainSpace 1 L 1` satisfies `WavePacketAssumptions L K c ε`.
-/
theorem wavePacketAssumptions_nonvacuous (K : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∃ c : ℚ → ℂ, WavePacketAssumptions L K c ε := by
  obtain ⟨C, L₁, hL₁, hCpos, hrem⟩ := remark_4_1 K (ε₀ := 1 / 4) (by norm_num) (by norm_num)
  let δ : ℝ := min (1 / 4) (ε / (C + 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le_div : δ ≤ ε / (C + 1) := min_le_right _ _
  let L₀ : ℕ := max L₁ (Nat.ceil ((|(K : ℝ)| + 1) / δ) + 1)
  refine ⟨L₀, le_trans hL₁ (le_max_left _ _), fun L _ hLge ↦ ?_⟩
  have hL4 : 4 ≤ L := le_trans (le_trans hL₁ (le_max_left _ _)) hLge
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  let k₀ : ℚ := if Even K then (1 : ℚ) else 1 / 2
  have hk₀_mem : k₀ ∈ relMomentaSet L K := by
    rw [relMomentaSet_def]
    by_cases hLe : Even L
    · rcases hLe with ⟨q, rfl⟩
      by_cases hK : Even K <;>
        simp only [k₀, Even.add_self, hK, ↓reduceIte, Finset.mem_image, Finset.mem_range]
      · exact ⟨1, by omega, by simp⟩
      · exact ⟨0, by omega, by simp⟩
    · rcases Nat.not_even_iff_odd.mp hLe with ⟨q, rfl⟩
      by_cases hK : Even K <;>
        simp only [k₀, Nat.not_even_iff_odd.mpr ⟨q, rfl⟩, hK, ↓reduceIte, Finset.mem_image,
          Finset.mem_range]
      · exact ⟨1, by omega, by simp⟩
      · exact ⟨0, by omega, by simp⟩
  have hk₀_ne0 : k₀ ≠ 0 := by dsimp [k₀]; split_ifs <;> norm_num
  have hk₀_le1 : (k₀ : ℝ) ≤ 1 := by dsimp [k₀]; split_ifs <;> norm_num
  have hden_pos : 0 < 1 - 2 / (L : ℝ) := by
    have hLreal : (4 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL4
    rw [sub_pos, div_lt_one hLpos]; linarith
  let N : ℝ := (Real.sqrt (1 - 2 / (L : ℝ)))⁻¹
  let c : ℚ → ℂ := fun k ↦ if k = k₀ then (N : ℂ) else 0
  have hnorm_init : ‖wavePacketInit L K c‖ = 1 := by
    have hsq := norm_sq_wavePacketInit (by omega : 2 ≤ L) K c
    have hc0 : c 0 = 0 := by simp [c, hk₀_ne0.symm]
    have hsum1 : ∑ k ∈ relMomentaSet L K, ‖c k‖ ^ 2 = N ^ 2 := by
      rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [c, hk]) (fun h ↦ absurd hk₀_mem h)]
      simp [c]
    have hsum2 : ∑ k ∈ relMomentaSet L K, c k = (N : ℂ) := by
      rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [c, hk]) (fun h ↦ absurd hk₀_mem h)]
      simp [c]
    rw [hc0, norm_zero, zero_pow two_ne_zero, ite_self, zero_add, hsum1, hsum2, Complex.norm_real,
      Real.norm_eq_abs, sq_abs] at hsq
    have hNsq : (1 - 2 / (L : ℝ)) * N ^ 2 = 1 := by
      dsimp [N]; rw [inv_pow, Real.sq_sqrt hden_pos.le, mul_inv_cancel₀ hden_pos.ne']
    have h1 : ‖wavePacketInit L K c‖ ^ 2 = 1 := by linarith
    nlinarith [norm_nonneg (wavePacketInit L K c)]
  have hL_ge_div : (|(K : ℝ)| + 1) / δ ≤ (L : ℝ) := by
    have h1 : Nat.ceil ((|(K : ℝ)| + 1) / δ) ≤ L :=
      le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hLge)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  have hK1_le : (|(K : ℝ)| + 1) / (L : ℝ) ≤ δ := by
    rw [div_le_iff₀ hLpos]; linarith [(div_le_iff₀ hδ_pos).mp hL_ge_div]
  have hKδ : |(K : ℝ)| / (L : ℝ) ≤ δ :=
    le_trans (div_le_div_of_nonneg_right (by linarith) hLpos.le) hK1_le
  have hk₀_le_δ : (k₀ : ℝ) / (L : ℝ) ≤ δ :=
    le_trans (div_le_div_of_nonneg_right (by linarith [abs_nonneg (K : ℝ)]) hLpos.le) hK1_le
  have hsupp : ∀ k ∈ relMomentaSet L K, (k : ℝ) / (L : ℝ) > δ → c k = 0 := fun k _ hgt ↦ by
    have hne : k ≠ k₀ := fun heq ↦ by subst heq; linarith
    simp [c, hne]
  obtain ⟨_, hgam, hrat⟩ :=
    hrem (le_trans (le_max_left _ _) hLge) hδ_pos hδ_le_quarter hKδ hnorm_init hsupp
  refine ⟨c, (wavePacketAssumptions_def L K c ε).mpr ⟨hnorm_init, ?_, ?_⟩⟩
  · have hCδ4 : C * δ ^ 4 ≤ ε ^ 4 := by
      have h1 : δ ^ 4 ≤ (ε / (C + 1)) ^ 4 := pow_le_pow_left₀ hδ_pos.le hδ_le_div 4
      have h2 : C / (C + 1) ^ 4 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith [sq_nonneg C]
      calc C * δ ^ 4 ≤ C * (ε / (C + 1)) ^ 4 := mul_le_mul_of_nonneg_left h1 hCpos.le
        _ = (C / (C + 1) ^ 4) * ε ^ 4 := by rw [div_pow]; ring
        _ ≤ 1 * ε ^ 4 := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = ε ^ 4 := one_mul _
    exact hgam.trans hCδ4
  · have hCδ2 : C * δ ^ 2 ≤ ε ^ 2 := by
      have h1 : δ ^ 2 ≤ (ε / (C + 1)) ^ 2 := pow_le_pow_left₀ hδ_pos.le hδ_le_div 2
      have h2 : C / (C + 1) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      calc C * δ ^ 2 ≤ C * (ε / (C + 1)) ^ 2 := mul_le_mul_of_nonneg_left h1 hCpos.le
        _ = (C / (C + 1) ^ 2) * ε ^ 2 := by rw [div_pow]; ring
        _ ≤ 1 * ε ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = ε ^ 2 := one_mul _
    exact hrat.trans hCδ2

end Remark41

/-! ### 2. Proposition 4.2 (`\label{prop:shorttimes}`, `\eqref{norm_diff_short}`) -/

section Proposition42

/-- Relative boundary-defect vector `b_K(X) = (δ_{X,1} + (-1)^K δ_{X,L-1}) / L` from the proof of
Proposition 4.2 (line 1924). -/
noncomputable def shortTimeDefectVec (L : ℕ) (K : ℤ) : EuclideanSpace ℂ (Fin (L - 1)) :=
  WithLp.toLp 2 fun i : Fin (L - 1) ↦
    ((if i.1 = 0 then (1 : ℂ) else 0) +
      (-1 : ℂ) ^ K * (if i.1 + 1 = L - 1 then 1 else 0)) / (L : ℂ)

theorem shortTimeDefectVec_def (L : ℕ) (K : ℤ) :
    shortTimeDefectVec L K = WithLp.toLp 2 fun i : Fin (L - 1) ↦
      ((if i.1 = 0 then (1 : ℂ) else 0) +
        (-1 : ℂ) ^ K * (if i.1 + 1 = L - 1 then 1 else 0)) / (L : ℂ) := by rfl

@[simp]
theorem shortTimeDefectVec_apply (L : ℕ) (K : ℤ) (i : Fin (L - 1)) :
    (shortTimeDefectVec L K).ofLp i =
      ((if i.1 = 0 then (1 : ℂ) else 0) +
        (-1 : ℂ) ^ K * (if i.1 + 1 = L - 1 then 1 else 0)) / (L : ℂ) := by rfl

/-- `b_K` satisfies the reflection symmetry `\mathcal{H}_{K,L}^{(1)}`. -/
theorem shortTimeDefectVec_mem_oneBodySpace {L : ℕ} (hL : 3 ≤ L) (K : ℤ) :
    shortTimeDefectVec L K ∈ OneBodySpace L K := by
  rw [mem_oneBodySpace_iff_rev]; intro i; simp only [shortTimeDefectVec_apply]
  have hi := i.2
  have hrev0 : i.rev.1 = 0 ↔ i.1 + 1 = L - 1 := by rw [Fin.val_rev]; omega
  have hrevl : i.rev.1 + 1 = L - 1 ↔ i.1 = 0 := by rw [Fin.val_rev]; omega
  simp only [hrev0, hrevl]
  have hsq := neg_one_zpow_mul_self_h K
  have h1_ne : 1 ≠ L - 1 := by omega
  by_cases h0 : i.1 = 0 <;> by_cases hl : i.1 + 1 = L - 1
  · omega
  · simp only [h0, zero_add, h1_ne, ↓reduceIte, mul_zero, add_zero, mul_one]; ring
  · simp only [h0, hl, ↓reduceIte, zero_add, mul_one, mul_zero, add_zero]
    rw [mul_div_assoc', hsq]
  · simp [h0, hl]

/-- Many-body boundary-defect state `B_K = \mathcal{U}_K b_K` from Proposition 4.2 (line 1925). -/
noncomputable def shortTimeDefectState (L : ℕ) [NeZero L] (K : ℤ) : SpinChainSpace 1 L 1 :=
  oneBodyAnsatzMap L K (shortTimeDefectVec L K)

theorem shortTimeDefectState_def (L : ℕ) [NeZero L] (K : ℤ) :
    shortTimeDefectState L K = oneBodyAnsatzMap L K (shortTimeDefectVec L K) := by rfl

/-- Boundary-defect action `\eqref{eq:hamminusE}`:
`(H_Λ - E_{K,k}) Ψ_{K,k}^0 = Γ_{K,k} B_K` for `L ≥ 3` and `k ∈ \mathcal{K}_K`. -/
theorem heisenbergHam_sub_freePairEnergy_twoMagnonBasisState {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    {K : ℤ} {k : ℚ} (hk : k ∈ relMomentaSet L K) :
    (heisenbergHam 1 L 1 - Complex.ofReal (freePairEnergy L 1 K k) •
        ContinuousLinearMap.id ℂ (SpinChainSpace 1 L 1)) (twoMagnonBasisState L 1 K k) =
      Complex.ofReal (wavePacketGamma L K k) • shortTimeDefectState L K := by
  have hmem : ((L : ℂ)⁻¹ • cosModeVec L k) ∈ OneBodySpace L K :=
    (OneBodySpace L K).smul_mem _ (cosModeVec_mem_oneBodySpace hk)
  rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    twoMagnonBasisState_eq_oneBodyAnsatzMap hk, heisenbergHam_oneBodyAnsatzMap hL hmem,
    shortTimeDefectState_def, ← map_smul, ← map_sub, ← map_smul]
  congr 1; ext i
  simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    map_smul, shortTimeDefectVec_apply]
  have h1 := oneBodyHamOp_cosModeVec_sub hL hk i
  rw [div_eq_inv_mul]; linear_combination (L : ℂ)⁻¹ * h1

/-- Exact squared norm `‖B_K‖^2 = 4 / L` from Proposition 4.2 (line 1941). -/
theorem norm_sq_shortTimeDefectState {L : ℕ} [NeZero L] (hL : 3 ≤ L) (K : ℤ) :
    ‖shortTimeDefectState L K‖ ^ 2 = 4 / (L : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [shortTimeDefectState_def, norm_sq_oneBodyAnsatzMap (shortTimeDefectVec_mem_oneBodySpace hL K),
    EuclideanSpace.norm_sq_eq]
  let i0 : Fin (L - 1) := ⟨0, by omega⟩
  let ilast : Fin (L - 1) := ⟨L - 2, by omega⟩
  have hne : i0 ≠ ilast := Fin.ne_of_val_ne (by dsimp [i0, ilast]; omega)
  rw [Finset.sum_eq_add i0 ilast hne (fun i _ hi ↦ by
    have h0 : i.1 ≠ 0 := fun h ↦ hi.1 (Fin.ext h)
    have hl : i.1 + 1 ≠ L - 1 := fun h ↦ hi.2 (Fin.ext (by dsimp [ilast]; omega))
    simp [shortTimeDefectVec_apply, h0, hl]) (by simp) (by simp)]
  have hi0_0 : i0.1 = 0 := rfl
  have h1_ne : 1 ≠ L - 1 := by omega
  have hilast_ne0 : ilast.1 ≠ 0 := by dsimp [ilast]; omega
  have hilast_last : ilast.1 + 1 = L - 1 := by dsimp [ilast]; omega
  simp only [shortTimeDefectVec_apply, hi0_0, zero_add, h1_ne, hilast_ne0, hilast_last,
    ↓reduceIte, mul_zero, add_zero, mul_one, norm_div, norm_one, norm_neg_one_zpow_h,
    Complex.norm_natCast]
  field_simp [hLpos.ne']; ring

private lemma hasDerivAt_wavePacketFree {L : ℕ} [NeZero L] (K : ℤ) (c : ℚ → ℂ) (s : ℝ) :
    HasDerivAt (wavePacketFree L K c)
      (∑ k ∈ relMomentaSet L K,
        (c k * Complex.exp (-Complex.I * (freePairEnergy L 1 K k : ℂ) * (s : ℂ)) *
          (-Complex.I * (freePairEnergy L 1 K k : ℂ))) • twoMagnonBasisState L 1 K k) s := by
  have hfun : wavePacketFree L K c = fun u : ℝ ↦
      ∑ k ∈ relMomentaSet L K,
        (c k * Complex.exp (-Complex.I * (freePairEnergy L 1 K k : ℂ) * (u : ℂ))) •
          twoMagnonBasisState L 1 K k := funext fun u ↦ wavePacketFree_def L K c u
  rw [hfun]; refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have harg : HasDerivAt (fun u : ℝ ↦ -Complex.I * (freePairEnergy L 1 K k : ℂ) * (u : ℂ))
      (-Complex.I * (freePairEnergy L 1 K k : ℂ) * 1) s :=
    (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-Complex.I * (freePairEnergy L 1 K k : ℂ))
  have hexp : HasDerivAt
      (fun u : ℝ ↦ c k * Complex.exp (-Complex.I * (freePairEnergy L 1 K k : ℂ) * (u : ℂ)))
      (c k * (Complex.exp (-Complex.I * (freePairEnergy L 1 K k : ℂ) * (s : ℂ)) *
        (-Complex.I * (freePairEnergy L 1 K k : ℂ)))) s := by
    simpa [mul_one] using (harg.cexp).const_mul (c k)
  simpa [mul_assoc] using hexp.smul_const (twoMagnonBasisState L 1 K k)

private lemma hasDerivAt_duhamel_integrand {L : ℕ} [NeZero L] (hL : 3 ≤ L) (K : ℤ)
    (c : ℚ → ℂ) (t s : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ NormedSpace.exp ((-Complex.I * ((t - u : ℝ) : ℂ)) • heisenbergHam 1 L 1)
        (wavePacketFree L K c u))
      (NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • heisenbergHam 1 L 1)
        ((Complex.I * ∑ k ∈ relMomentaSet L K,
          c k * (wavePacketGamma L K k : ℂ) *
            Complex.exp (-Complex.I * (freePairEnergy L 1 K k : ℂ) * (s : ℂ))) •
          shortTimeDefectState L K)) s := by
  let H : SpinChainSpace 1 L 1 →L[ℂ] SpinChainSpace 1 L 1 := heisenbergHam 1 L 1
  let A : SpinChainSpace 1 L 1 →L[ℂ] SpinChainSpace 1 L 1 := Complex.I • H
  have hrewrite : ∀ u : ℝ,
      ((-Complex.I * ((t - u : ℝ) : ℂ)) • H) = (u - t : ℝ) • A := fun u ↦ by
    dsimp [A]; rw [← Complex.coe_smul, smul_smul]; congr 1; push_cast; ring
  let B : (SpinChainSpace 1 L 1 →L[ℂ] SpinChainSpace 1 L 1) →L[ℝ]
      SpinChainSpace 1 L 1 →L[ℝ] SpinChainSpace 1 L 1 :=
    LinearMap.mkContinuous₂
      { toFun := fun T ↦
          { toFun := fun x ↦ T x
            map_add' := map_add T
            map_smul' := fun r x ↦ by
              change T (r • x) = r • T x
              rw [← Complex.coe_smul, map_smul, Complex.coe_smul] }
        map_add' := fun T₁ T₂ ↦ by ext x; rfl
        map_smul' := fun r T ↦ by ext x; rfl } 1
      (fun T x ↦ by simpa using T.le_opNorm x)
  have hexp_op : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((u - t : ℝ) • A))
      (NormedSpace.exp ((s - t : ℝ) • A) * A) s := by
    have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) A (s - t)).scomp s
      ((hasDerivAt_id' s).sub_const t)
    simpa [Function.comp_def] using h1
  have hcomb := B.hasDerivAt_of_bilinear (x := s) (fun _ ↦ hexp_op)
    (fun _ ↦ hasDerivAt_wavePacketFree K c s)
  have hfun_eq :
      (fun u : ℝ ↦ NormedSpace.exp ((-Complex.I * ((t - u : ℝ) : ℂ)) • H)
        (wavePacketFree L K c u)) =
      (fun u : ℝ ↦ B (NormedSpace.exp ((u - t : ℝ) • A)) (wavePacketFree L K c u)) :=
    funext fun u ↦ by rw [hrewrite u]; rfl
  rw [hfun_eq]
  convert hcomb using 1
  rw [hrewrite s]
  change NormedSpace.exp ((s - t : ℝ) • A) _ =
    NormedSpace.exp ((s - t : ℝ) • A) _ +
      NormedSpace.exp ((s - t : ℝ) • A) (A (wavePacketFree L K c s))
  rw [← map_add]
  congr 1
  conv_rhs => rw [add_comm]
  rw [wavePacketFree_def, show A = Complex.I • H from rfl, smul_apply, map_sum,
    Finset.smul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hdefect := heisenbergHam_sub_freePairEnergy_twoMagnonBasisState hL hk
  rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply] at hdefect
  have hH_eq : H (twoMagnonBasisState L 1 K k) =
      Complex.ofReal (wavePacketGamma L K k) • shortTimeDefectState L K +
        Complex.ofReal (freePairEnergy L 1 K k) • twoMagnonBasisState L 1 K k :=
    eq_add_of_sub_eq hdefect
  rw [map_smul, hH_eq, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, add_assoc]
  have hcancel :
      (Complex.I * (c k * Complex.exp (-Complex.I * (freePairEnergy L 1 K k : ℂ) * (s : ℂ))) *
          (freePairEnergy L 1 K k : ℂ)) • twoMagnonBasisState L 1 K k +
        (c k * Complex.exp (-Complex.I * (freePairEnergy L 1 K k : ℂ) * (s : ℂ)) *
          (-Complex.I * (freePairEnergy L 1 K k : ℂ))) • twoMagnonBasisState L 1 K k = 0 := by
    rw [← add_smul, show Complex.I * (c k *
        Complex.exp (-Complex.I * (freePairEnergy L 1 K k : ℂ) * (s : ℂ))) *
        (freePairEnergy L 1 K k : ℂ) + c k *
        Complex.exp (-Complex.I * (freePairEnergy L 1 K k : ℂ) * (s : ℂ)) *
        (-Complex.I * (freePairEnergy L 1 K k : ℂ)) = 0 by ring, zero_smul]
  rw [hcancel, add_zero]; congr 1; ring

/-- Duhamel integral bound `\eqref{shorttime1}` from Proposition 4.2 (line 1981):
`‖Ψ_K^t - Ψ_K^{t,\mathrm{free}}‖ ≤ (2 / √L) ∫_0^t |∑ c_{K,k} Γ_{K,k} e^{-i E_{K,k} s}| ds`. -/
theorem norm_wavePacketExact_sub_free_le_integral {L : ℕ} [NeZero L] (hL : 3 ≤ L) (K : ℤ)
    (c : ℚ → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖wavePacketExact L K c t - wavePacketFree L K c t‖ ≤
      (2 / Real.sqrt (L : ℝ)) *
        ∫ s in (0 : ℝ)..t,
          ‖∑ k ∈ relMomentaSet L K,
            c k * (wavePacketGamma L K k : ℂ) *
              Complex.exp (-Complex.I * (freePairEnergy L 1 K k : ℂ) * (s : ℂ))‖ := by
  let g : ℝ → ℂ := fun s ↦ ∑ k ∈ relMomentaSet L K,
    c k * (wavePacketGamma L K k : ℂ) *
      Complex.exp (-Complex.I * (freePairEnergy L 1 K k : ℂ) * (s : ℂ))
  let F : ℝ → SpinChainSpace 1 L 1 := fun s ↦
    NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • heisenbergHam 1 L 1)
      (wavePacketFree L K c s)
  let F' : ℝ → SpinChainSpace 1 L 1 := fun s ↦
    NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • heisenbergHam 1 L 1)
      ((Complex.I * g s) • shortTimeDefectState L K)
  have hcont_g : Continuous g := by fun_prop
  have hcont_exp : Continuous fun s : ℝ ↦
      NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • heisenbergHam 1 L 1) := by
    let A : SpinChainSpace 1 L 1 →L[ℂ] SpinChainSpace 1 L 1 := Complex.I • heisenbergHam 1 L 1
    have hfun : (fun s : ℝ ↦ NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) •
          heisenbergHam 1 L 1)) = (fun s : ℝ ↦ NormedSpace.exp ((s - t : ℝ) • A)) :=
      funext fun s ↦ by dsimp [A]; rw [← Complex.coe_smul, smul_smul]; congr 2; push_cast; ring
    rw [hfun]
    exact continuous_iff_continuousAt.mpr fun s ↦ by
      have hd := (hasDerivAt_exp_smul_const (𝕂 := ℝ) A (s - t)).scomp s
        ((hasDerivAt_id' s).sub_const t)
      exact hd.continuousAt
  have hcont_F' : Continuous F' :=
    hcont_exp.clm_apply ((continuous_const.mul hcont_g).smul continuous_const)
  have hftc : ∫ s in (0 : ℝ)..t, F' s = F t - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_duhamel_integrand hL K c t s)
      (hcont_F'.intervalIntegrable 0 t)
  have hFt : F t = wavePacketFree L K c t := by dsimp [F]; simp [NormedSpace.exp_zero]
  have hF0 : F 0 = wavePacketExact L K c t := by
    dsimp [F]; rw [sub_zero, wavePacketExact_def]; congr 1
    rw [wavePacketFree_def, wavePacketInit_def]
    exact Finset.sum_congr rfl fun k _ ↦ by simp
  have hdiff : wavePacketExact L K c t - wavePacketFree L K c t = -(∫ s in (0 : ℝ)..t, F' s) := by
    rw [hftc, hFt, hF0]; abel
  have hnorm_F' : ∀ s : ℝ, ‖F' s‖ = (2 / Real.sqrt (L : ℝ)) * ‖g s‖ := fun s ↦ by
    dsimp [F']
    rw [exp_neg_I_smul_norm (heisenbergHam_isSelfAdjoint 1 L 1) (t - s),
      norm_smul, norm_mul, Complex.norm_I, one_mul]
    have hBK : ‖shortTimeDefectState L K‖ = 2 / Real.sqrt (L : ℝ) := by
      have hsq := norm_sq_shortTimeDefectState hL K
      have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsq2 : (2 / Real.sqrt (L : ℝ)) ^ 2 = 4 / (L : ℝ) := by
        rw [div_pow, Real.sq_sqrt hLpos.le]; norm_num
      nlinarith [norm_nonneg (shortTimeDefectState L K),
        show (0 : ℝ) ≤ 2 / Real.sqrt (L : ℝ) by positivity]
    rw [hBK]; ring
  rw [hdiff, norm_neg]
  calc ‖∫ s in (0 : ℝ)..t, F' s‖
      ≤ ∫ s in (0 : ℝ)..t, ‖F' s‖ := intervalIntegral.norm_integral_le_integral_norm ht
    _ = ∫ s in (0 : ℝ)..t, (2 / Real.sqrt (L : ℝ)) * ‖g s‖ := by simp_rw [hnorm_F']
    _ = (2 / Real.sqrt (L : ℝ)) * ∫ s in (0 : ℝ)..t, ‖g s‖ :=
        intervalIntegral.integral_const_mul _ _

/-- **Proposition 4.2 (`\label{prop:shorttimes}`, `\eqref{norm_diff_short}`)**:
under `WavePacketAssumptions L K c ε`, for `L ≥ 3` and `t ≥ 0`,
`‖Ψ_K^t - Ψ_K^{t,\mathrm{free}}‖^2 ≤ 2 t^2 ε^4`. -/
theorem prop_short_times {L : ℕ} [NeZero L] (hL : 3 ≤ L) {K : ℤ} {c : ℚ → ℂ} {ε : ℝ}
    (hA : WavePacketAssumptions L K c ε) {t : ℝ} (ht : 0 ≤ t) :
    ‖wavePacketExact L K c t - wavePacketFree L K c t‖ ^ 2 ≤ 2 * t ^ 2 * ε ^ 4 := by
  rw [wavePacketAssumptions_def] at hA
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  let g : ℝ → ℂ := fun s ↦ ∑ k ∈ relMomentaSet L K,
    c k * (wavePacketGamma L K k : ℂ) *
      Complex.exp (-Complex.I * (freePairEnergy L 1 K k : ℂ) * (s : ℂ))
  have hg_bound : ∀ s : ℝ, ‖g s‖ ≤ Real.sqrt ((L : ℝ) / 2 * ε ^ 4) := fun s ↦ by
    have hsq : ‖g s‖ ^ 2 ≤ (L : ℝ) / 2 * ε ^ 4 := by
      have hterm : ∀ k ∈ relMomentaSet L K,
          ‖c k * (wavePacketGamma L K k : ℂ) *
            Complex.exp (-Complex.I * (freePairEnergy L 1 K k : ℂ) * (s : ℂ))‖ =
          ‖c k * (wavePacketGamma L K k : ℂ)‖ := fun k _ ↦ by
        rw [norm_mul, show -Complex.I * (freePairEnergy L 1 K k : ℂ) * (s : ℂ) =
            ((-(freePairEnergy L 1 K k * s) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hcs : ‖g s‖ ^ 2 ≤ ((relMomentaSet L K).card : ℝ) *
          ∑ k ∈ relMomentaSet L K, ‖c k * (wavePacketGamma L K k : ℂ)‖ ^ 2 := by
        calc ‖g s‖ ^ 2
            ≤ (∑ k ∈ relMomentaSet L K, (1 : ℝ) * ‖c k * (wavePacketGamma L K k : ℂ)‖) ^ 2 := by
              refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
              refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k hk ↦ ?_)
              rw [one_mul, hterm k hk]
          _ ≤ (∑ _k ∈ relMomentaSet L K, (1 : ℝ) ^ 2) *
                ∑ k ∈ relMomentaSet L K, ‖c k * (wavePacketGamma L K k : ℂ)‖ ^ 2 :=
              Finset.sum_mul_sq_le_sq_mul_sq _ _ _
          _ = ((relMomentaSet L K).card : ℝ) *
                ∑ k ∈ relMomentaSet L K, ‖c k * (wavePacketGamma L K k : ℂ)‖ ^ 2 := by simp
      have hcard : ((relMomentaSet L K).card : ℝ) ≤ (L : ℝ) / 2 := by
        have h : 2 * ((relMomentaSet L K).card : ℝ) ≤ (L : ℝ) := by
          exact_mod_cast card_relMomentaSet_two_mul_le L K
        linarith
      have hsum_nn : 0 ≤ ∑ k ∈ relMomentaSet L K, ‖c k * (wavePacketGamma L K k : ℂ)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      exact hcs.trans ((mul_le_mul_of_nonneg_right hcard hsum_nn).trans
        (mul_le_mul_of_nonneg_left hA.2.1 (by positivity)))
    exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hsq
  have hcont_g : Continuous fun s : ℝ ↦ ‖g s‖ := by fun_prop
  have hint_le : ∫ s in (0 : ℝ)..t, ‖g s‖ ≤ t * Real.sqrt ((L : ℝ) / 2 * ε ^ 4) := by
    have h1 := intervalIntegral.integral_mono_on ht (hcont_g.intervalIntegrable 0 t)
      intervalIntegrable_const (μ := MeasureTheory.volume) fun s _ ↦ hg_bound s
    simpa [intervalIntegral.integral_const, smul_eq_mul] using h1
  have hnorm_le : ‖wavePacketExact L K c t - wavePacketFree L K c t‖ ≤
      (2 / Real.sqrt (L : ℝ)) * (t * Real.sqrt ((L : ℝ) / 2 * ε ^ 4)) :=
    (norm_wavePacketExact_sub_free_le_integral hL K c ht).trans
      (mul_le_mul_of_nonneg_left hint_le (by positivity))
  have hsq_le := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hrhs : ((2 / Real.sqrt (L : ℝ)) * (t * Real.sqrt ((L : ℝ) / 2 * ε ^ 4))) ^ 2 =
      2 * t ^ 2 * ε ^ 4 := by
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hLpos.le, Real.sq_sqrt (by positivity)]
    field_simp [hLpos.ne']
  rwa [hrhs] at hsq_le

end Proposition42

/-! ### 3. Section 1.3 Optimality Heuristics (`\eqref{est_pre}`–`\eqref{first_moment}`) -/

section OptimalityHeuristics

/-- **Section 1.3, `\eqref{est_pre}`**: exact phase-mismatch norm identity for a normalized
superposition `Ψ = √(1 - δ^2) Ψ_eig + δ Ψ_rest` under a self-adjoint Hamiltonian `H`. -/
theorem norm_sq_exp_sub_phase_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {Ψeig Ψrest : E} {lam E₀ δ : ℝ}
    (hEig : H Ψeig = Complex.ofReal lam • Ψeig) (hNormEig : ‖Ψeig‖ = 1)
    (hNormRest : ‖Ψrest‖ = 1) (hOrth : ⟪Ψeig, Ψrest⟫_ℂ = 0)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (t : ℝ) :
    let Ψ : E := Complex.ofReal (Real.sqrt (1 - δ ^ 2)) • Ψeig + Complex.ofReal δ • Ψrest
    ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) Ψ -
        Complex.exp (-Complex.I * (E₀ : ℂ) * (t : ℂ)) • Ψ‖ ^ 2 =
      2 * (1 - (1 - δ ^ 2) * Real.cos ((lam - E₀) * t) -
        δ ^ 2 * (⟪Ψrest, NormedSpace.exp ((-Complex.I * (t : ℂ)) •
          (H - Complex.ofReal E₀ • ContinuousLinearMap.id ℂ E)) Ψrest⟫_ℂ).re) := by
  intro Ψ
  have h1sub : 0 ≤ 1 - δ ^ 2 := by nlinarith
  have hOrth' : ⟪Ψrest, Ψeig⟫_ℂ = 0 := by rw [← inner_conj_symm, hOrth, map_zero]
  have hNormΨ_sq : ‖Ψ‖ ^ 2 = 1 := by
    have hinner : ⟪Ψ, Ψ⟫_ℂ = 1 := by
      dsimp only [Ψ]
      rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right,
        inner_smul_right, hOrth, hOrth', inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
        hNormEig, hNormRest]
      simp only [Complex.conj_ofReal, mul_zero, add_zero, zero_add, map_one, one_pow, mul_one]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt h1sub,
        ← Complex.ofReal_add]
      norm_cast; ring
    rw [inner_self_eq_norm_sq_to_K] at hinner
    exact Complex.ofReal_injective (by simpa using hinner)
  let H' : E →L[ℂ] E := H - Complex.ofReal E₀ • ContinuousLinearMap.id ℂ E
  have hH'_sa : IsSelfAdjoint H' := isSelfAdjoint_sub_ofReal_id hH E₀
  have hH'_eig : H' Ψeig = Complex.ofReal (lam - E₀) • Ψeig := by
    dsimp only [H']
    rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, hEig, ← sub_smul, Complex.ofReal_sub]
  have hexp_eig : NormedSpace.exp ((-Complex.I * (t : ℂ)) • H') Ψeig =
      Complex.exp (-Complex.I * ((lam - E₀ : ℝ) : ℂ) * (t : ℂ)) • Ψeig := by
    have happly : ((-Complex.I * (t : ℂ)) • H') Ψeig =
        (-Complex.I * ((lam - E₀ : ℝ) : ℂ) * (t : ℂ)) • Ψeig := by
      rw [smul_apply, hH'_eig, smul_smul]; congr 1; ring
    rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul _ happly, Complex.exp_eq_exp_ℂ]
  have hexp_eig_adj : NormedSpace.exp ((Complex.I * (t : ℂ)) • H') Ψeig =
      Complex.exp (Complex.I * ((lam - E₀ : ℝ) : ℂ) * (t : ℂ)) • Ψeig := by
    have happly : ((Complex.I * (t : ℂ)) • H') Ψeig =
        (Complex.I * ((lam - E₀ : ℝ) : ℂ) * (t : ℂ)) • Ψeig := by
      rw [smul_apply, hH'_eig, smul_smul]; congr 1; ring
    rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul _ happly, Complex.exp_eq_exp_ℂ]
  have hexp_shift : Complex.exp (Complex.I * (E₀ : ℂ) * (t : ℂ)) •
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) Ψ =
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • H') Ψ := by
    have hcomm : Commute ((Complex.I * (E₀ : ℂ) * (t : ℂ)) • ContinuousLinearMap.id ℂ E)
        ((-Complex.I * (t : ℂ)) • H) := by
      rw [Commute, SemiconjBy]; ext x; simp [smul_smul, mul_comm]
    have hsum : (Complex.I * (E₀ : ℂ) * (t : ℂ)) • ContinuousLinearMap.id ℂ E +
        (-Complex.I * (t : ℂ)) • H = (-Complex.I * (t : ℂ)) • H' := by
      dsimp only [H']; ext x
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, sub_apply, smul_sub,
        smul_smul]
      rw [sub_eq_add_neg, add_comm, ← neg_smul]; congr 2; ring
    have hexp_id : NormedSpace.exp ((Complex.I * (E₀ : ℂ) * (t : ℂ)) •
        ContinuousLinearMap.id ℂ E) =
        Complex.exp (Complex.I * (E₀ : ℂ) * (t : ℂ)) • ContinuousLinearMap.id ℂ E := by
      ext x
      have h1 : ((Complex.I * (E₀ : ℂ) * (t : ℂ)) • ContinuousLinearMap.id ℂ E) x =
          (Complex.I * (E₀ : ℂ) * (t : ℂ)) • x := by simp
      rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul _ h1, Complex.exp_eq_exp_ℂ]; simp
    rw [← hsum, NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hcomm
      (by simp [NormedSpace.expSeries_radius_eq_top])
      (by simp [NormedSpace.expSeries_radius_eq_top])]
    rw [hexp_id]; simp
  have hphase_norm : ‖Complex.exp (-Complex.I * (E₀ : ℂ) * (t : ℂ))‖ = 1 := by
    rw [show -Complex.I * (E₀ : ℂ) * (t : ℂ) = ((-(E₀ * t) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hsub_sq : ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) Ψ -
        Complex.exp (-Complex.I * (E₀ : ℂ) * (t : ℂ)) • Ψ‖ ^ 2 =
      2 - 2 * (⟪Ψ, NormedSpace.exp ((-Complex.I * (t : ℂ)) • H') Ψ⟫_ℂ).re := by
    rw [norm_sub_sq (𝕜 := ℂ), exp_neg_I_smul_norm hH t Ψ, norm_smul, hphase_norm, one_mul,
      hNormΨ_sq]
    have hcross : ⟪NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) Ψ,
          Complex.exp (-Complex.I * (E₀ : ℂ) * (t : ℂ)) • Ψ⟫_ℂ =
        starRingEnd ℂ ⟪Ψ, NormedSpace.exp ((-Complex.I * (t : ℂ)) • H') Ψ⟫_ℂ := by
      have hconj : starRingEnd ℂ (Complex.exp (Complex.I * (E₀ : ℂ) * (t : ℂ))) =
          Complex.exp (-Complex.I * (E₀ : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_conj]; congr 1; simp
      rw [← hexp_shift, inner_smul_right, inner_smul_right, map_mul, hconj, inner_conj_symm]
    rw [RCLike.re_eq_complex_re, hcross, Complex.conj_re]; ring
  have hinner_exp : ⟪Ψ, NormedSpace.exp ((-Complex.I * (t : ℂ)) • H') Ψ⟫_ℂ =
      ((1 - δ ^ 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((lam - E₀ : ℝ) : ℂ) * (t : ℂ)) +
        ((δ ^ 2 : ℝ) : ℂ) * ⟪Ψrest, NormedSpace.exp ((-Complex.I * (t : ℂ)) • H') Ψrest⟫_ℂ := by
    have hcross1 : ⟪Ψeig, NormedSpace.exp ((-Complex.I * (t : ℂ)) • H') Ψrest⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left, exp_neg_I_smul_adjoint hH'_sa t,
        hexp_eig_adj, inner_smul_left, hOrth, mul_zero]
    have hcross2 : ⟪Ψrest, NormedSpace.exp ((-Complex.I * (t : ℂ)) • H') Ψeig⟫_ℂ = 0 := by
      rw [hexp_eig, inner_smul_right, hOrth', mul_zero]
    have hdiag1 : ⟪Ψeig, NormedSpace.exp ((-Complex.I * (t : ℂ)) • H') Ψeig⟫_ℂ =
        Complex.exp (-Complex.I * ((lam - E₀ : ℝ) : ℂ) * (t : ℂ)) := by
      rw [hexp_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, hNormEig]; simp
    dsimp only [Ψ]
    rw [map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      hdiag1, hcross1, hcross2]
    simp only [Complex.conj_ofReal, mul_zero, add_zero, zero_add]
    rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt h1sub]; push_cast; ring
  have hre : (⟪Ψ, NormedSpace.exp ((-Complex.I * (t : ℂ)) • H') Ψ⟫_ℂ).re =
      (1 - δ ^ 2) * Real.cos ((lam - E₀) * t) +
        δ ^ 2 * (⟪Ψrest, NormedSpace.exp ((-Complex.I * (t : ℂ)) • H') Ψrest⟫_ℂ).re := by
    rw [hinner_exp, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      show -Complex.I * ((lam - E₀ : ℝ) : ℂ) * (t : ℂ) =
        ((-((lam - E₀) * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  rw [hsub_sq, hre]; ring

/-- **Section 1.3, `\eqref{est}`**: two-sided phase-mismatch bounds
`4 (1 - δ^2) sin^2((λ - E₀) t / 2) ≤ ‖e^{-i t H} Ψ - e^{-i t E₀} Ψ‖^2 ≤ (λ - E₀)^2 t^2 + 4 δ^2`.
-/
theorem norm_sq_exp_sub_phase_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {Ψeig Ψrest : E} {lam E₀ δ : ℝ}
    (hEig : H Ψeig = Complex.ofReal lam • Ψeig) (hNormEig : ‖Ψeig‖ = 1)
    (hNormRest : ‖Ψrest‖ = 1) (hOrth : ⟪Ψeig, Ψrest⟫_ℂ = 0)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (t : ℝ) :
    let Ψ : E := Complex.ofReal (Real.sqrt (1 - δ ^ 2)) • Ψeig + Complex.ofReal δ • Ψrest
    4 * (1 - δ ^ 2) * Real.sin ((lam - E₀) * t / 2) ^ 2 ≤
        ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) Ψ -
          Complex.exp (-Complex.I * (E₀ : ℂ) * (t : ℂ)) • Ψ‖ ^ 2 ∧
      ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) Ψ -
          Complex.exp (-Complex.I * (E₀ : ℂ) * (t : ℂ)) • Ψ‖ ^ 2 ≤
        (lam - E₀) ^ 2 * t ^ 2 + 4 * δ ^ 2 := by
  intro Ψ
  rw [norm_sq_exp_sub_phase_eq hH hEig hNormEig hNormRest hOrth hδ0 hδ1 t]
  let H' : E →L[ℂ] E := H - Complex.ofReal E₀ • ContinuousLinearMap.id ℂ E
  have hH'_sa : IsSelfAdjoint H' := isSelfAdjoint_sub_ofReal_id hH E₀
  set r : ℝ := (⟪Ψrest, NormedSpace.exp ((-Complex.I * (t : ℂ)) • H') Ψrest⟫_ℂ).re
  have hr_abs : |r| ≤ 1 := by
    calc |r| ≤ ‖⟪Ψrest, NormedSpace.exp ((-Complex.I * (t : ℂ)) • H') Ψrest⟫_ℂ‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ‖Ψrest‖ * ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • H') Ψrest‖ :=
          norm_inner_le_norm _ _
      _ = 1 := by rw [exp_neg_I_smul_norm hH'_sa t Ψrest, hNormRest, mul_one]
  obtain ⟨hr_lo, hr_hi⟩ := abs_le.mp hr_abs
  have h1cos : 1 - Real.cos ((lam - E₀) * t) = 2 * Real.sin ((lam - E₀) * t / 2) ^ 2 := by
    have h2 := Real.cos_two_mul ((lam - E₀) * t / 2)
    rw [show 2 * ((lam - E₀) * t / 2) = (lam - E₀) * t by ring] at h2
    linarith [Real.sin_sq_add_cos_sq ((lam - E₀) * t / 2)]
  have hsin_sq : Real.sin ((lam - E₀) * t / 2) ^ 2 ≤ ((lam - E₀) * t / 2) ^ 2 := by
    rw [← sq_abs (Real.sin _), ← sq_abs ((lam - E₀) * t / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  have hδ_sq_nn : 0 ≤ δ ^ 2 := sq_nonneg δ
  have h1sub_nn : 0 ≤ 1 - δ ^ 2 := by nlinarith
  constructor
  · nlinarith
  · have hstep1 : 2 * (1 - (1 - δ ^ 2) * Real.cos ((lam - E₀) * t) - δ ^ 2 * r) ≤
        4 * (1 - δ ^ 2) * Real.sin ((lam - E₀) * t / 2) ^ 2 + 4 * δ ^ 2 := by nlinarith
    have hstep2 : 4 * (1 - δ ^ 2) * Real.sin ((lam - E₀) * t / 2) ^ 2 ≤
        4 * ((lam - E₀) * t / 2) ^ 2 := by
      calc 4 * (1 - δ ^ 2) * Real.sin ((lam - E₀) * t / 2) ^ 2
          ≤ 4 * Real.sin ((lam - E₀) * t / 2) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ ≤ 4 * ((lam - E₀) * t / 2) ^ 2 := by linarith
    linarith [show 4 * ((lam - E₀) * t / 2) ^ 2 = (lam - E₀) ^ 2 * t ^ 2 by ring]

/-- **Section 1.3, `\eqref{first_moment}`**: exact first-moment energy expectation identity
`⟪Ψ, (H - E₀) Ψ⟫ = (1 - δ^2)(λ - E₀) + δ^2 ⟪Ψ_rest, (H - E₀) Ψ_rest⟫`. -/
theorem inner_sub_energy_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {Ψeig Ψrest : E} {lam E₀ δ : ℝ}
    (hEig : H Ψeig = Complex.ofReal lam • Ψeig) (hNormEig : ‖Ψeig‖ = 1)
    (hOrth : ⟪Ψeig, Ψrest⟫_ℂ = 0) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    let Ψ : E := Complex.ofReal (Real.sqrt (1 - δ ^ 2)) • Ψeig + Complex.ofReal δ • Ψrest
    ⟪Ψ, (H - Complex.ofReal E₀ • ContinuousLinearMap.id ℂ E) Ψ⟫_ℂ =
      (((1 - δ ^ 2) * (lam - E₀) : ℝ) : ℂ) +
        ((δ ^ 2 : ℝ) : ℂ) *
          ⟪Ψrest, (H - Complex.ofReal E₀ • ContinuousLinearMap.id ℂ E) Ψrest⟫_ℂ := by
  intro Ψ
  have h1sub : 0 ≤ 1 - δ ^ 2 := by nlinarith
  have hOrth' : ⟪Ψrest, Ψeig⟫_ℂ = 0 := by rw [← inner_conj_symm, hOrth, map_zero]
  let H' : E →L[ℂ] E := H - Complex.ofReal E₀ • ContinuousLinearMap.id ℂ E
  have hH'_sa : IsSelfAdjoint H' := isSelfAdjoint_sub_ofReal_id hH E₀
  have hH'_eig : H' Ψeig = Complex.ofReal (lam - E₀) • Ψeig := by
    dsimp only [H']
    rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, hEig, ← sub_smul, Complex.ofReal_sub]
  have hcross1 : ⟪Ψeig, H' Ψrest⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hH'_sa, hH'_eig, inner_smul_left, hOrth, mul_zero]
  have hcross2 : ⟪Ψrest, H' Ψeig⟫_ℂ = 0 := by
    rw [hH'_eig, inner_smul_right, hOrth', mul_zero]
  have hdiag1 : ⟪Ψeig, H' Ψeig⟫_ℂ = ((lam - E₀ : ℝ) : ℂ) := by
    rw [hH'_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, hNormEig]; simp
  change ⟪Ψ, H' Ψ⟫_ℂ =
    (((1 - δ ^ 2) * (lam - E₀) : ℝ) : ℂ) + ((δ ^ 2 : ℝ) : ℂ) * ⟪Ψrest, H' Ψrest⟫_ℂ
  dsimp only [Ψ]
  rw [map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
    hdiag1, hcross1, hcross2]
  simp only [Complex.conj_ofReal, mul_zero, add_zero, zero_add]
  rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt h1sub]; push_cast; ring

/-- Specialization of `\eqref{est_pre}` to the Heisenberg Hamiltonian `heisenbergHam d L twoS`. -/
theorem heisenbergHam_optimality_est_pre (d L twoS : ℕ) [NeZero L]
    {Ψeig Ψrest : SpinChainSpace d L twoS} {lam E₀ δ : ℝ}
    (hEig : heisenbergHam d L twoS Ψeig = Complex.ofReal lam • Ψeig) (hNormEig : ‖Ψeig‖ = 1)
    (hNormRest : ‖Ψrest‖ = 1) (hOrth : ⟪Ψeig, Ψrest⟫_ℂ = 0)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (t : ℝ) :
    let Ψ : SpinChainSpace d L twoS :=
      Complex.ofReal (Real.sqrt (1 - δ ^ 2)) • Ψeig + Complex.ofReal δ • Ψrest
    ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • heisenbergHam d L twoS) Ψ -
        Complex.exp (-Complex.I * (E₀ : ℂ) * (t : ℂ)) • Ψ‖ ^ 2 =
      2 * (1 - (1 - δ ^ 2) * Real.cos ((lam - E₀) * t) -
        δ ^ 2 * (⟪Ψrest, NormedSpace.exp ((-Complex.I * (t : ℂ)) •
          (heisenbergHam d L twoS -
            Complex.ofReal E₀ • ContinuousLinearMap.id ℂ (SpinChainSpace d L twoS)))
            Ψrest⟫_ℂ).re) :=
  norm_sq_exp_sub_phase_eq (heisenbergHam_isSelfAdjoint d L twoS) hEig hNormEig hNormRest hOrth
    hδ0 hδ1 t

/-- Specialization of `\eqref{est}` to the Heisenberg Hamiltonian `heisenbergHam d L twoS`. -/
theorem heisenbergHam_optimality_est (d L twoS : ℕ) [NeZero L]
    {Ψeig Ψrest : SpinChainSpace d L twoS} {lam E₀ δ : ℝ}
    (hEig : heisenbergHam d L twoS Ψeig = Complex.ofReal lam • Ψeig) (hNormEig : ‖Ψeig‖ = 1)
    (hNormRest : ‖Ψrest‖ = 1) (hOrth : ⟪Ψeig, Ψrest⟫_ℂ = 0)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (t : ℝ) :
    let Ψ : SpinChainSpace d L twoS :=
      Complex.ofReal (Real.sqrt (1 - δ ^ 2)) • Ψeig + Complex.ofReal δ • Ψrest
    4 * (1 - δ ^ 2) * Real.sin ((lam - E₀) * t / 2) ^ 2 ≤
        ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • heisenbergHam d L twoS) Ψ -
          Complex.exp (-Complex.I * (E₀ : ℂ) * (t : ℂ)) • Ψ‖ ^ 2 ∧
      ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • heisenbergHam d L twoS) Ψ -
          Complex.exp (-Complex.I * (E₀ : ℂ) * (t : ℂ)) • Ψ‖ ^ 2 ≤
        (lam - E₀) ^ 2 * t ^ 2 + 4 * δ ^ 2 :=
  norm_sq_exp_sub_phase_bounds (heisenbergHam_isSelfAdjoint d L twoS) hEig hNormEig hNormRest hOrth
    hδ0 hδ1 t

/-- Specialization of `\eqref{first_moment}` to `heisenbergHam d L twoS`. -/
theorem heisenbergHam_optimality_first_moment (d L twoS : ℕ) [NeZero L]
    {Ψeig Ψrest : SpinChainSpace d L twoS} {lam E₀ δ : ℝ}
    (hEig : heisenbergHam d L twoS Ψeig = Complex.ofReal lam • Ψeig) (hNormEig : ‖Ψeig‖ = 1)
    (hOrth : ⟪Ψeig, Ψrest⟫_ℂ = 0) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    let Ψ : SpinChainSpace d L twoS :=
      Complex.ofReal (Real.sqrt (1 - δ ^ 2)) • Ψeig + Complex.ofReal δ • Ψrest
    ⟪Ψ, (heisenbergHam d L twoS -
        Complex.ofReal E₀ • ContinuousLinearMap.id ℂ (SpinChainSpace d L twoS)) Ψ⟫_ℂ =
      (((1 - δ ^ 2) * (lam - E₀) : ℝ) : ℂ) +
        ((δ ^ 2 : ℝ) : ℂ) * ⟪Ψrest, (heisenbergHam d L twoS -
          Complex.ofReal E₀ • ContinuousLinearMap.id ℂ (SpinChainSpace d L twoS)) Ψrest⟫_ℂ :=
  inner_sub_energy_eq (heisenbergHam_isSelfAdjoint d L twoS) hEig hNormEig hOrth hδ0 hδ1

end OptimalityHeuristics

/-! ### 4. Remark 4.3 -/

section Remark43

private lemma mem_relMomentaSet_zero_of_lt {L k : ℕ} (h2k : 2 * k + 1 < L) :
    (k : ℚ) ∈ relMomentaSet L 0 := by
  rw [relMomentaSet_def]
  have h0e : Even (0 : ℤ) := Even.zero
  by_cases hLe : Even L
  · rcases hLe with ⟨q, rfl⟩
    simp only [Even.add_self, h0e, ↓reduceIte, Finset.mem_image, Finset.mem_range]
    exact ⟨k, by omega, rfl⟩
  · rcases Nat.not_even_iff_odd.mp hLe with ⟨q, rfl⟩
    simp only [Nat.not_even_iff_odd.mpr ⟨q, rfl⟩, h0e, ↓reduceIte, Finset.mem_image,
      Finset.mem_range]
    exact ⟨k, by omega, rfl⟩

private lemma succ_mem_Icc_card_zero {L k : ℕ} (h2k : 2 * k + 1 < L) :
    k + 1 ∈ Finset.Icc 1 (relMomentaSet L 0).card := by
  rw [Finset.mem_Icc]; refine ⟨by omega, ?_⟩
  have hcard := (finrank_oneBodySpace L 0).symm.trans (finrank_oneBodySpace_eq L 0)
  rw [hcard]; have h0e : Even (0 : ℤ) := Even.zero
  by_cases hLe : Even L
  · rcases hLe with ⟨q, rfl⟩; simp only [Even.add_self, h0e, ↓reduceIte]; omega
  · rcases Nat.not_even_iff_odd.mp hLe with ⟨q, rfl⟩
    simp only [Nat.not_even_iff_odd.mpr ⟨q, rfl⟩, ↓reduceIte]; omega

private lemma hDeltaAlpha_one_eq {L n : ℕ} (hL : 4 ≤ L) (hn2 : 2 ≤ n) (hnL : n < L - 1) :
    hDeltaAlpha L 1 n = (n : ℝ) * Real.pi / ((L : ℝ) - 1) := by
  have hLreal : (4 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  have hcos_eq : Real.cos (hDeltaAlpha L 1 n) = Real.cos ((n : ℝ) * Real.pi / ((L : ℝ) - 1)) := by
    have h1 := hDeltaEigVal_of_two_le (L := L) 1 (n := ⟨n, hnL⟩) hn2
    have h2 := hDeltaEigVal_one_eq hL ⟨n, hnL⟩
    linarith
  have hα_mem : hDeltaAlpha L 1 n ∈ Set.Icc 0 Real.pi :=
    ⟨(hDeltaAlpha_pos hL one_pos le_rfl (Or.inl ⟨hn2, by omega⟩)).le,
      (hDeltaAlpha_lt_pi hL one_pos le_rfl (Or.inl ⟨hn2, by omega⟩)).le⟩
  have hn_lt : (n : ℝ) < (L : ℝ) - 1 := by
    have := Nat.cast_lt (α := ℝ).mpr hnL
    rwa [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one] at this
  have hgrid_mem : (n : ℝ) * Real.pi / ((L : ℝ) - 1) ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, (div_le_iff₀ hL1).mpr (by nlinarith [Real.pi_pos])⟩
  exact Real.strictAntiOn_cos.injOn hα_mem hgrid_mem hcos_eq

private lemma norm_sq_spinOneBodyEigVec_zero_at_zero {L k : ℕ} (hL : 4 ≤ L) (hk1 : 1 ≤ k)
    (h2k : 2 * k + 1 < L) :
    ‖(spinOneBodyEigVec L 0 (k + 1)).ofLp ⟨0, by omega⟩‖ ^ 2 =
      2 / ((L : ℝ) - 1) * Real.cos (Real.pi * (k : ℝ) / ((L : ℝ) - 1)) ^ 2 := by
  have hLreal : (4 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  have hidx : eigModeIndex 0 (k + 1) = 2 * k := by
    rw [eigModeIndex_def, ite_eq_left Even.zero]; omega
  have hlt : eigModeIndex 0 (k + 1) < L - 1 := by rw [hidx]; omega
  rw [spinOneBodyEigVec_ofLp_of_lt hlt, Complex.norm_real, Real.norm_eq_abs, deltaParam_zero,
    abs_hDeltaEigVecNorm_ofLp, div_pow, sq_abs]
  set n : Fin (L - 1) := ⟨eigModeIndex 0 (k + 1), hlt⟩
  have hn_val : n.1 = 2 * k := hidx
  have hn2 : 2 ≤ n.1 := by omega
  have hα : hDeltaAlpha L 1 n.1 = (n.1 : ℝ) * Real.pi / ((L : ℝ) - 1) :=
    hDeltaAlpha_one_eq hL hn2 n.2
  have hα_pos : 0 < hDeltaAlpha L 1 n.1 := by
    rw [hα]
    have hn_pos : (0 : ℝ) < (n.1 : ℝ) := by exact_mod_cast (by omega : 0 < n.1)
    positivity
  have hα_lt_pi : hDeltaAlpha L 1 n.1 < Real.pi := by
    rw [hα, div_lt_iff₀ hL1]
    have hn_lt : (n.1 : ℝ) < (L : ℝ) - 1 := by
      have := Nat.cast_lt (α := ℝ).mpr n.2
      rwa [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one] at this
    nlinarith [Real.pi_pos]
  have hnorm_sq : ‖WithLp.toLp 2 (hDeltaEigVec L 1 n)‖ ^ 2 = ((L : ℝ) - 1) / 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hpt : ∀ i : Fin (L - 1),
        ‖(WithLp.toLp 2 (hDeltaEigVec L 1 n)).ofLp i‖ ^ 2 =
          (Real.cos ((n.1 : ℝ) * Real.pi / 2 + hDeltaAlpha L 1 n.1 * siteCoord L i)) ^ 2 :=
      fun i ↦ by rw [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, hDeltaEigVec_of_two_le 1 hn2]
    simp_rw [hpt]
    rw [sum_sq_regular_cos hL n.1 hα_pos hα_lt_pi, hα,
      show ((L : ℝ) - 1) * ((n.1 : ℝ) * Real.pi / ((L : ℝ) - 1)) = (n.1 : ℝ) * Real.pi by
        field_simp [hL1.ne'], Real.sin_nat_mul_pi, mul_zero, zero_div, add_zero]
  have hval0 : hDeltaEigVec L 1 n ⟨0, by omega⟩ =
      Real.cos (Real.pi * (k : ℝ) / ((L : ℝ) - 1)) := by
    rw [hDeltaEigVec_of_two_le 1 hn2, hα]; dsimp only
    rw [siteCoord_def]; congr 1
    simp only [hn_val, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, zero_add]
    field_simp [hL1.ne']; ring
  rw [hnorm_sq, hval0]; field_simp [hL1.ne']

/-- Exact normalized `K = 0` physical eigenstate `\widetilde{Ψ}_{λ_{0,k+1}}` in
`SpinChainSpace 1 L 1` from Remark 4.3. -/
noncomputable def kZeroNormEigState (L : ℕ) [NeZero L] (k : ℕ) : SpinChainSpace 1 L 1 :=
  oneBodyAnsatzMap L 0 (Complex.ofReal (Real.sqrt (2 * (L : ℝ)))⁻¹ • spinOneBodyEigVec L 0 (k + 1))

theorem kZeroNormEigState_def (L : ℕ) [NeZero L] (k : ℕ) :
    kZeroNormEigState L k =
      oneBodyAnsatzMap L 0
        (Complex.ofReal (Real.sqrt (2 * (L : ℝ)))⁻¹ • spinOneBodyEigVec L 0 (k + 1)) := by rfl

/-- Normalization `‖\widetilde{Ψ}_{λ_{0,k+1}}‖ = 1` for `L ≥ 4`, `2 k + 1 < L`. -/
theorem norm_kZeroNormEigState {L k : ℕ} [NeZero L] (hL : 4 ≤ L) (h2k : 2 * k + 1 < L) :
    ‖kZeroNormEigState L k‖ = 1 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmem := succ_mem_Icc_card_zero h2k
  have hobs : spinOneBodyEigVec L 0 (k + 1) ∈ OneBodySpace L 0 :=
    spinOneBodyEigVec_mem_oneBodySpace (by omega) (Finset.mem_Icc.mp hmem).1
      (Finset.mem_Icc.mp hmem).2
  have hnorm_f : ‖spinOneBodyEigVec L 0 (k + 1)‖ ^ 2 = 1 := by
    have h := spinOneBodyEigVec_inner_eq hL (by rw [deltaParam_zero]; exact one_pos) hmem hmem
    simp only [↓reduceIte, inner_self_eq_norm_sq_to_K] at h
    exact Complex.ofReal_injective (by simpa using h)
  have hsq : ‖kZeroNormEigState L k‖ ^ 2 = 1 := by
    rw [kZeroNormEigState_def, norm_sq_oneBodyAnsatzMap ((OneBodySpace L 0).smul_mem _ hobs),
      norm_smul, mul_pow, hnorm_f, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      inv_pow, Real.sq_sqrt (by positivity)]
    field_simp [hLpos.ne']
  nlinarith [norm_nonneg (kZeroNormEigState L k)]

/-- Eigenvalue equation `H_Λ \widetilde{Ψ}_{λ_{0,k+1}} = λ_{0,k+1} \widetilde{Ψ}_{λ_{0,k+1}}`. -/
theorem heisenbergHam_kZeroNormEigState {L k : ℕ} [NeZero L] (hL : 4 ≤ L) (h2k : 2 * k + 1 < L) :
    heisenbergHam 1 L 1 (kZeroNormEigState L k) =
      Complex.ofReal (spinOneBodyEigVal L 0 (k + 1)) • kZeroNormEigState L k := by
  have hmem := succ_mem_Icc_card_zero h2k
  have hobs : spinOneBodyEigVec L 0 (k + 1) ∈ OneBodySpace L 0 :=
    spinOneBodyEigVec_mem_oneBodySpace (by omega) (Finset.mem_Icc.mp hmem).1
      (Finset.mem_Icc.mp hmem).2
  rw [kZeroNormEigState_def, heisenbergHam_oneBodyAnsatzMap (by omega)
    ((OneBodySpace L 0).smul_mem _ hobs), map_smul,
    oneBodyHamOp_spinOneBodyEigVec hL (by rw [deltaParam_zero]; exact one_pos)
      (Finset.mem_Icc.mp hmem).1 (Finset.mem_Icc.mp hmem).2,
    smul_comm, map_smul]

/-- Exact normalization of a single `K = 0` two-spin-wave mode with `c₀ = (1 - 2 / L)^(-1/2)`
from Remark 4.3 (line 2013): `‖c₀ Ψ_{0,k}^0‖ = 1`. -/
theorem norm_singleModeState_kZero {L k : ℕ} [NeZero L] (hL : 4 ≤ L) (hk1 : 1 ≤ k)
    (h2k : 2 * k + 1 < L) :
    let c₀ : ℝ := (1 - 2 / (L : ℝ)) ^ (-(1 / 2 : ℝ))
    ‖Complex.ofReal c₀ • twoMagnonBasisState L 1 0 (k : ℚ)‖ = 1 := by
  intro c₀
  have hLreal : (4 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hden_pos : 0 < 1 - 2 / (L : ℝ) := by rw [sub_pos, div_lt_one hLpos]; linarith
  have hk_mem : (k : ℚ) ∈ relMomentaSet L 0 := mem_relMomentaSet_zero_of_lt h2k
  have hk_ne0 : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  let c : ℚ → ℂ := fun q ↦ if q = (k : ℚ) then (c₀ : ℂ) else 0
  have hinit : wavePacketInit L 0 c = Complex.ofReal c₀ • twoMagnonBasisState L 1 0 (k : ℚ) := by
    rw [wavePacketInit_def,
      Finset.sum_eq_single (k : ℚ) (fun q _ hq ↦ by simp [c, hq]) (fun h ↦ absurd hk_mem h)]
    simp [c]
  have hsq := norm_sq_wavePacketInit (by omega : 2 ≤ L) 0 c
  rw [hinit] at hsq
  have hc0 : c 0 = 0 := by simp [c, hk_ne0.symm]
  have hsum1 : ∑ q ∈ relMomentaSet L 0, ‖c q‖ ^ 2 = c₀ ^ 2 := by
    rw [Finset.sum_eq_single (k : ℚ) (fun q _ hq ↦ by simp [c, hq]) (fun h ↦ absurd hk_mem h)]
    simp [c]
  have hsum2 : ∑ q ∈ relMomentaSet L 0, c q = (c₀ : ℂ) := by
    rw [Finset.sum_eq_single (k : ℚ) (fun q _ hq ↦ by simp [c, hq]) (fun h ↦ absurd hk_mem h)]
    simp [c]
  rw [hc0, norm_zero, zero_pow two_ne_zero, ite_self, zero_add, hsum1, hsum2, Complex.norm_real,
    Real.norm_eq_abs, sq_abs] at hsq
  have hc₀_sq : c₀ ^ 2 = (1 - 2 / (L : ℝ))⁻¹ := by
    dsimp [c₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul hden_pos.le]
    norm_num; exact Real.rpow_neg_one _
  have h1 : ‖Complex.ofReal c₀ • twoMagnonBasisState L 1 0 (k : ℚ)‖ ^ 2 = 1 := by
    rw [hsq, show c₀ ^ 2 - 2 / (L : ℝ) * c₀ ^ 2 = (1 - 2 / (L : ℝ)) * c₀ ^ 2 by ring,
      hc₀_sq, mul_inv_cancel₀ hden_pos.ne']
  nlinarith [norm_nonneg (Complex.ofReal c₀ • twoMagnonBasisState L 1 0 (k : ℚ))]

/-- Exact `K = 0` eigenvalue `λ_{0,k+1} = 2 (1 - cos(2π k / (L - 1)))` (Remark 4.3, line 2013). -/
theorem spinOneBodyEigVal_zero_eq {L k : ℕ} (hL : 4 ≤ L) (h2k : 2 * k + 1 < L) :
    spinOneBodyEigVal L 0 (k + 1) =
      2 * (1 - Real.cos (2 * Real.pi * (k : ℝ) / ((L : ℝ) - 1))) := by
  have hidx : eigModeIndex 0 (k + 1) = 2 * k := by
    rw [eigModeIndex_def, ite_eq_left Even.zero]; omega
  have hlt : eigModeIndex 0 (k + 1) < L - 1 := by rw [hidx]; omega
  rw [spinOneBodyEigVal_of_lt hlt, deltaParam_zero,
    hDeltaEigVal_one_eq hL ⟨eigModeIndex 0 (k + 1), hlt⟩]
  simp only [hidx, Nat.cast_mul, Nat.cast_ofNat]; ring_nf

/-- **Remark 4.3, `\eqref{exact_energy_diff_one_dim_K_zero}`**: exact energy difference
`E_{0,k} - λ_{0,k+1} = -4 sin(p_{k,L} + ε_{k,L}) sin(ε_{k,L})` for `K = 0`, `L ≥ 4`,
`2 k + 1 < L`. -/
theorem exact_energy_diff_one_dim_K_zero {L k : ℕ} (hL : 4 ≤ L) (h2k : 2 * k + 1 < L) :
    freePairEnergy L 1 0 (k : ℚ) - spinOneBodyEigVal L 0 (k + 1) =
      -4 * Real.sin (2 * Real.pi * (k : ℝ) / (L : ℝ) +
          Real.pi * (k : ℝ) / ((L : ℝ) * ((L : ℝ) - 1))) *
        Real.sin (Real.pi * (k : ℝ) / ((L : ℝ) * ((L : ℝ) - 1))) := by
  have hLreal : (4 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL
  have hLne : (L : ℝ) ≠ 0 := by linarith
  have hL1ne : (L : ℝ) - 1 ≠ 0 := by linarith
  rw [freePairEnergy_half_spin, spinOneBodyEigVal_zero_eq hL h2k]
  simp only [Int.cast_zero, mul_zero, zero_div, Real.cos_zero, one_mul, Rat.cast_natCast]
  set p : ℝ := 2 * Real.pi * (k : ℝ) / (L : ℝ)
  set e : ℝ := Real.pi * (k : ℝ) / ((L : ℝ) * ((L : ℝ) - 1))
  have harg : 2 * Real.pi * (k : ℝ) / ((L : ℝ) - 1) = p + 2 * e := by
    dsimp [p, e]; field_simp [hLne, hL1ne]; ring
  rw [harg, show 2 * (1 - Real.cos p) - 2 * (1 - Real.cos (p + 2 * e)) =
      2 * (Real.cos (p + 2 * e) - Real.cos p) by ring, Real.cos_sub_cos,
    show (p + 2 * e + p) / 2 = p + e by ring, show (p + 2 * e - p) / 2 = e by ring]; ring

/-- **Remark 4.3, `\eqref{exact_delta_1_d_details}`**: exact overlap defect `δ_k^2 = 1 - |a|^2`
for the `K = 0` single-mode state `(1 - 2/L)^(-1/2) Ψ_{0,k}^0` and the exact Bethe eigenstate
`kZeroNormEigState L k` (`L ≥ 4`, `1 ≤ k`, `2 k + 1 < L`). -/
theorem exact_delta_one_dim_K_zero {L k : ℕ} [NeZero L] (hL : 4 ≤ L) (hk1 : 1 ≤ k)
    (h2k : 2 * k + 1 < L) :
    let c₀ : ℝ := (1 - 2 / (L : ℝ)) ^ (-(1 / 2 : ℝ))
    let a : ℂ := ⟪kZeroNormEigState L k, Complex.ofReal c₀ • twoMagnonBasisState L 1 0 (k : ℚ)⟫_ℂ
    let p : ℝ := 2 * Real.pi * (k : ℝ) / (L : ℝ)
    let e : ℝ := Real.pi * (k : ℝ) / ((L : ℝ) * ((L : ℝ) - 1))
    1 - ‖a‖ ^ 2 =
      1 - (Real.sin (p / 2) ^ 2 / (((L : ℝ) - 1) * ((L : ℝ) - 2))) *
        ((Real.sin e)⁻¹ - (Real.sin (p + e))⁻¹) ^ 2 := by
  intro c₀ a p e
  have hLreal : (4 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hL1pos : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  have hL2pos : (0 : ℝ) < (L : ℝ) - 2 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2k_le : 2 * (k : ℝ) ≤ (L : ℝ) - 2 := by
    have := Nat.cast_le (α := ℝ).mpr (by omega : 2 * k ≤ L - 2)
    rwa [Nat.cast_sub (by omega : 2 ≤ L), Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat] at this
  have hden_pos : 0 < 1 - 2 / (L : ℝ) := by rw [sub_pos, div_lt_one hLpos]; linarith
  have he_pos : 0 < e := by dsimp [e]; positivity
  have he_lt_pi : e < Real.pi := by
    have hnum : (k : ℝ) < (L : ℝ) * ((L : ℝ) - 1) := by nlinarith
    dsimp [e]; rw [div_lt_iff₀ (mul_pos hLpos hL1pos)]; nlinarith [Real.pi_pos]
  have hpe_pos : 0 < p + e := by dsimp [p, e]; positivity
  have hpe_lt_pi : p + e < Real.pi := by
    have hpe_eq : p + e = Real.pi * ((k : ℝ) * (2 * (L : ℝ) - 1)) / ((L : ℝ) * ((L : ℝ) - 1)) := by
      dsimp [p, e]; field_simp [hLpos.ne', hL1pos.ne']; ring
    have hnum : (k : ℝ) * (2 * (L : ℝ) - 1) < (L : ℝ) * ((L : ℝ) - 1) := by nlinarith
    rw [hpe_eq, div_lt_iff₀ (mul_pos hLpos hL1pos)]; nlinarith [Real.pi_pos]
  have hsine_pos : 0 < Real.sin e := Real.sin_pos_of_pos_of_lt_pi he_pos he_lt_pi
  have hsinpe_pos : 0 < Real.sin (p + e) := Real.sin_pos_of_pos_of_lt_pi hpe_pos hpe_lt_pi
  have hEdiff : spinOneBodyEigVal L 0 (k + 1) - freePairEnergy L 1 0 (k : ℚ) =
      4 * Real.sin (p + e) * Real.sin e := by linarith [exact_energy_diff_one_dim_K_zero hL h2k]
  have hEdiff_ne : spinOneBodyEigVal L 0 (k + 1) - freePairEnergy L 1 0 (k : ℚ) ≠ 0 := by
    rw [hEdiff]; positivity
  have hmem := succ_mem_Icc_card_zero h2k
  have hk_mem : (k : ℚ) ∈ relMomentaSet L 0 := mem_relMomentaSet_zero_of_lt h2k
  have hobs : spinOneBodyEigVec L 0 (k + 1) ∈ OneBodySpace L 0 :=
    spinOneBodyEigVec_mem_oneBodySpace (by omega) (Finset.mem_Icc.mp hmem).1
      (Finset.mem_Icc.mp hmem).2
  have heig : oneBodyHamOp L 0 (spinOneBodyEigVec L 0 (k + 1)) =
      Complex.ofReal (spinOneBodyEigVal L 0 (k + 1)) • spinOneBodyEigVec L 0 (k + 1) :=
    oneBodyHamOp_spinOneBodyEigVec hL (by rw [deltaParam_zero]; exact one_pos)
      (Finset.mem_Icc.mp hmem).1 (Finset.mem_Icc.mp hmem).2
  have hoverlap := inner_eigenvec_cosModeVec (by omega) hk_mem hobs heig
  have ha_eq : a =
      ((Real.sqrt (2 * (L : ℝ)) * c₀ / (L : ℝ) : ℝ) : ℂ) *
        ⟪spinOneBodyEigVec L 0 (k + 1), cosModeVec L (k : ℚ)⟫_ℂ := by
    dsimp only [a]
    rw [kZeroNormEigState_def, twoMagnonBasisState_eq_oneBodyAnsatzMap hk_mem, ← map_smul,
      smul_smul, inner_oneBodyAnsatzMap ((OneBodySpace L 0).smul_mem _ hobs)
        ((OneBodySpace L 0).smul_mem _ (cosModeVec_mem_oneBodySpace hk_mem)),
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← mul_assoc]
    congr 1
    have hsqrt_ne : Real.sqrt (2 * (L : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h2L : (2 * (L : ℝ) : ℂ) * ((Real.sqrt (2 * (L : ℝ)) : ℂ)⁻¹) =
        (Real.sqrt (2 * (L : ℝ)) : ℂ) := by
      have : (Real.sqrt (2 * (L : ℝ)) : ℂ) * (Real.sqrt (2 * (L : ℝ)) : ℂ) = 2 * (L : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
      have hne_c : (Real.sqrt (2 * (L : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hsqrt_ne
      field_simp [hne_c]; linear_combination -this
    push_cast
    calc (2 * (L : ℂ)) * (Real.sqrt (2 * (L : ℝ)) : ℂ)⁻¹ * ((c₀ : ℂ) * (L : ℂ)⁻¹)
        = (Real.sqrt (2 * (L : ℝ)) : ℂ) * ((c₀ : ℂ) * (L : ℂ)⁻¹) := by
          rw [show (2 * (L : ℂ)) * (Real.sqrt (2 * (L : ℝ)) : ℂ)⁻¹ =
            (Real.sqrt (2 * (L : ℝ)) : ℂ) from by simpa using h2L]
      _ = (Real.sqrt (2 * (L : ℝ)) : ℂ) * (c₀ : ℂ) / (L : ℂ) := by ring
  have hinner_norm_sq :
      ‖⟪spinOneBodyEigVec L 0 (k + 1), cosModeVec L (k : ℚ)⟫_ℂ‖ ^ 2 =
        4 * (wavePacketGamma L 0 (k : ℚ)) ^ 2 *
          ‖(spinOneBodyEigVec L 0 (k + 1)).ofLp ⟨0, by omega⟩‖ ^ 2 /
          (spinOneBodyEigVal L 0 (k + 1) - freePairEnergy L 1 0 (k : ℚ)) ^ 2 := by
    have hn := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hoverlap
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj,
      show ‖(2 : ℂ)‖ = 2 by norm_num, mul_pow, sq_abs] at hn
    rw [eq_div_iff (pow_ne_zero 2 hEdiff_ne)]; linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
  have hc₀_sq : c₀ ^ 2 = (L : ℝ) / ((L : ℝ) - 2) := by
    dsimp [c₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul hden_pos.le]; norm_num
    rw [Real.rpow_neg_one, show 1 - 2 / (L : ℝ) = ((L : ℝ) - 2) / (L : ℝ) by
      field_simp [hLpos.ne'], inv_div]
  have hgamma : wavePacketGamma L 0 (k : ℚ) = 2 * Real.sin (p / 2) ^ 2 := by
    rw [wavePacketGamma_def]
    simp only [Int.cast_zero, mul_zero, zero_div, Real.cos_zero, Rat.cast_natCast]
    have h2 := Real.cos_two_mul (p / 2); rw [show 2 * (p / 2) = p by ring] at h2
    linarith [Real.sin_sq_add_cos_sq (p / 2)]
  have htrig : Real.sin (p + e) - Real.sin e =
      2 * Real.sin (p / 2) * Real.cos (Real.pi * (k : ℝ) / ((L : ℝ) - 1)) := by
    rw [Real.sin_sub_sin, show (p + e - e) / 2 = p / 2 by ring,
      show (p + e + e) / 2 = Real.pi * (k : ℝ) / ((L : ℝ) - 1) by
        dsimp [p, e]; field_simp [hLpos.ne', hL1pos.ne']; ring]
  have ha_sq : ‖a‖ ^ 2 =
      (Real.sin (p / 2) ^ 2 / (((L : ℝ) - 1) * ((L : ℝ) - 2))) *
        ((Real.sin e)⁻¹ - (Real.sin (p + e))⁻¹) ^ 2 := by
    rw [ha_eq, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      div_pow, mul_pow, Real.sq_sqrt (by positivity), hc₀_sq, hinner_norm_sq,
      norm_sq_spinOneBodyEigVec_zero_at_zero hL hk1 h2k, hEdiff, hgamma]
    have hinv_sub : (Real.sin e)⁻¹ - (Real.sin (p + e))⁻¹ =
        (2 * Real.sin (p / 2) * Real.cos (Real.pi * (k : ℝ) / ((L : ℝ) - 1))) /
          (Real.sin e * Real.sin (p + e)) := by
      rw [← htrig]; field_simp [hsine_pos.ne', hsinpe_pos.ne']
    rw [hinv_sub]
    field_simp [hLpos.ne', hL1pos.ne', hL2pos.ne', hsine_pos.ne', hsinpe_pos.ne']; ring
  rw [ha_sq]

end Remark43

end Papers.arxiv_2610_17883
