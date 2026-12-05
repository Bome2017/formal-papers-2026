module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubeyb Gurdogan, Georg Menz, "A Sharp
   Signal-to-Noise Threshold for Quasi-Maximum Likelihood Breakpoint Estimation",
   arXiv:2609.12271, https://arxiv.org/abs/2609.12271. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2609_12271.Assumptions
public import Papers.arxiv_2609_12271.LogDetGap

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Sharpness of the Global Signal-to-Noise Threshold and Ridge Calibration Counterexamples

Deterministic three-level sharpness construction, exact separation and spectral invariants,
piecewise calculus and Jensen-gap energy comparison for the limiting QML objective, benchmark
parameter verification, ridge-threshold equality counterexamples, and a non-SLLN finite-SNR witness
under standard Lean axioms, following Section 2 and Subsection 4.3 of Hubeyb Gurdogan and Georg
Menz, *A Sharp Signal-to-Noise Threshold for Quasi-Maximum Likelihood Breakpoint Estimation*
(`arXiv:2609.12271`).

## Main declarations

- `sharpSeries`, `sharpBlockLimit`, `tendsto_empSecondMoment_sharpSeries_left`,
  `tendsto_empSecondMoment_sharpSeries_mid`, `tendsto_empSecondMoment_sharpSeries_right`,
  `tendsto_empSecondMoment_sharpSeries`
- `withinSeparation_sharpSeries_theta`, `betweenSeparation_sharpSeries_theta`,
  `between_div_within_sharpSeries_theta`, `withinSeparation_sharpSeries_half`,
  `betweenSeparation_sharpSeries_half`, `between_div_within_sharpSeries_half`,
  `spectralCeiling_sharpSeries_theta`, `spectralFloor_sharpSeries_theta`,
  `hasBoundedSecondMoment_sharpSeries`, `hasPosDefSecondMoment_sharpSeries`,
  `isDominantBreakpoint_sharpSeries_theta`, `hasOptWeakSignalSep_sharpSeries_theta`,
  `not_isDominantBreakpoint_sharpSeries_half`
- `sharpLimitLeft`, `sharpLimitRight`, `sharpLimitQmlObj`, `continuousOn_sharpLimitQmlObj`,
  `tendsto_qmlObj_sharpSeries`, `strictMonoOn_sharpLimitQmlObj_Ico`,
  `strictAntiOn_sharpLimitQmlObj_Ioc`, `strictConcaveOn_sharpLimitQmlObj_Icc`,
  `sharpLimitQmlObj_half_sub_theta_eq_jensenGapLogDet`, `sharpLimitQmlObj_half_lt_theta`,
  `sharpLimitQmlObj_half_lt_of_ne`, `sharp_threshold_counterexample_for_ratio`,
  `sharpLimitQmlObj_three_tenths_lt`
- `hasOptWeakSignalSep_counterexample_series`, `hasOptAposterioriSignalSep_counterexample_series`,
  `not_hasWeakSignalSep_at_ridge_threshold`, `not_hasAposterioriSignalSep_at_ridge_threshold`,
  `finite_snr_witness_sharpSeries`

## Source correspondence

`main.tex` (`arXiv:2609.12271`):
`rem:ridge_regularization_and_SNR`, `fig:illustration_optimality`, `prop:sharp-A4-fixed-theta`,
`eq:triangular-array-sharpA4`, `equ:optimality_signal_and_noise`,
`equ:optimality_signal_and_noise_at_05`, `equ:counterexample_conditions`,
`equ:counterexample_energy`, `rem:sharp-A4-fixed-theta`, `eq:Jinfty-explicit-prop18`,
`eq:J-right`, `eq:Jprime-right`, `eq:case2-derivative`, `eq:case2-key`, `eq:case2-concavity`,
`eq:Jpp-middle`, `equ:optimal_energy_gap`, `eq:diff-gap`, `eq:gap-upper-simple`,
`eq:gap-lower-simple`, `eq:final-diff-bound`.

## Formalization Notes

- Statement discrepancy in `rem:ridge_regularization_and_SNR` (`main.tex` L510 and L527): the
  displayed ridge bounds write weak inequalities `\varepsilon \ge \max\{0, \dots\}` for `(A3*)` to
  imply `(A3)` and `(A4*)` to imply `(A4)`. On `sharpSeries (1 / 5) 1 2` at `\theta = 1 / 5`, both
  `(A3*)` and `(A4*)` hold together with `(A1)` and `(PD)`, while choosing `\varepsilon` equal to
  the displayed positive threshold (`\varepsilon = 2` for `(A3)` and `\varepsilon = 4` for `(A4)`)
  yields equality rather than the strict inequality required by `(A3)` and `(A4)`
  (`not_hasWeakSignalSep_at_ridge_threshold`, `not_hasAposterioriSignalSep_at_ridge_threshold`).
-/

public section
noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2609_12271

/-! ### 1. Deterministic Three-Level Series and Empirical Block Limits -/

/-- Deterministic three-level scalar time series taking values `√(1 + K + r)` on `[0, θ)`,
`√(1 + K)` on `[θ, 1 / 2)`, and `1` on `[1 / 2, 1)`. -/
def sharpSeries (θ K r : ℝ) (n : ℕ) (t : Fin n) : Fin 1 → ℝ :=
  if (t : ℕ) < Nat.floor (θ * (n : ℝ)) then fun _ ↦ Real.sqrt (1 + K + r)
  else if (t : ℕ) < Nat.floor ((1 / 2 : ℝ) * (n : ℝ)) then fun _ ↦ Real.sqrt (1 + K)
  else fun _ ↦ 1

theorem sharpSeries_def (θ K r : ℝ) (n : ℕ) (t : Fin n) :
    sharpSeries θ K r n t =
      if (t : ℕ) < Nat.floor (θ * (n : ℝ)) then fun _ ↦ Real.sqrt (1 + K + r)
      else if (t : ℕ) < Nat.floor ((1 / 2 : ℝ) * (n : ℝ)) then fun _ ↦ Real.sqrt (1 + K)
      else fun _ ↦ 1 := by rfl

@[simp, grind =] theorem sharpSeries_apply (θ K r : ℝ) (n : ℕ) (t : Fin n) (i : Fin 1) :
    sharpSeries θ K r n t i =
      if (t : ℕ) < Nat.floor (θ * (n : ℝ)) then Real.sqrt (1 + K + r)
      else if (t : ℕ) < Nat.floor ((1 / 2 : ℝ) * (n : ℝ)) then Real.sqrt (1 + K)
      else 1 := by rw [sharpSeries_def]; split_ifs <;> rfl

/-- Asymptotic scalar second-moment limit on macroscopic interval `(a, b)` for
`sharpSeries θ K r`. -/
def sharpBlockLimit (θ K r a b : ℝ) : ℝ :=
  1 + (K * (min b (1 / 2) - min a (1 / 2)) + r * (min b θ - min a θ)) / (b - a)

theorem sharpBlockLimit_def (θ K r a b : ℝ) : sharpBlockLimit θ K r a b =
    1 + (K * (min b (1 / 2) - min a (1 / 2)) + r * (min b θ - min a θ)) / (b - a) := by rfl

private lemma continuous_entry_fin1 : Continuous fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0 :=
  (continuous_apply (0 : Fin 1)).comp
    (continuous_apply (0 : Fin 1) : Continuous fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0)

private lemma frobenius_norm_fin1 (M : Matrix (Fin 1) (Fin 1) ℝ) :
    open scoped Matrix.Norms.Frobenius in ‖M‖ = |M 0 0| := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma spectralNorm_fin1 (M : Matrix (Fin 1) (Fin 1) ℝ) :
    Matrix.spectralNorm M = |M 0 0| := by
  open scoped Matrix.Norms.Frobenius in
  refine le_antisymm ((Matrix.spectralNorm_le_frobenius_norm M).trans_eq (frobenius_norm_fin1 M)) ?_
  have h := Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm M
  rwa [Fintype.card_fin, Nat.cast_one, Real.sqrt_one, one_mul, ← Matrix.spectralNorm_eq_l2OpNorm,
    frobenius_norm_fin1] at h

private lemma min_and_maxEigenvalue_smul_one (x : ℝ)
    (hH : (x • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHermitian) :
    hH.minEigenvalue = x ∧ hH.maxEigenvalue = x := by
  have heig : ∀ i : Fin 1, hH.eigenvalues i = x := fun i ↦ by
    have hv := hH.mulVec_eigenvectorBasis i; rw [Matrix.smul_mulVec, Matrix.one_mulVec] at hv
    have hne : (hH.eigenvectorBasis i).ofLp ≠ 0 := fun h0 ↦ (zero_ne_one (α := ℝ)) <| by
      simpa [show hH.eigenvectorBasis i = 0 from WithLp.ofLp_injective 2 h0]
        using hH.eigenvectorBasis.norm_eq_one i
    exact (smul_left_injective ℝ hne hv).symm
  obtain ⟨i, hi⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
  obtain ⟨j, hj⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
  exact ⟨hi.symm.trans (heig i), hj.symm.trans (heig j)⟩

private lemma empSecondMoment_const_block {y : ∀ n : ℕ, Fin n → Fin 1 → ℝ} {n : ℕ} {a b u : ℝ}
    (hu : 0 ≤ u) (hne : (macroBlock n a b).Nonempty)
    (hval : ∀ t ∈ macroBlock n a b, y n t = fun _ ↦ Real.sqrt u) :
    empSecondMoment y n a b = u • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hcard : ((macroBlock n a b).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
  have hterm : ∀ t ∈ macroBlock n a b,
      Matrix.vecMulVec (y n t) (y n t) = u • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun t ht ↦ by
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j, hval t ht]
    simp [Matrix.vecMulVec_apply, Real.mul_self_sqrt hu]
  rw [empSecondMoment_eq_inv_card_smul_sum, Finset.sum_congr rfl hterm, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcard, one_smul]

private lemma tendsto_empSecondMoment_union {q : ℕ} (y : ∀ n : ℕ, Fin n → Fin q → ℝ)
    {a c b : ℝ} {M₁ M₂ : Matrix (Fin q) (Fin q) ℝ} (ha : 0 ≤ a) (hac : a < c) (hcb : c < b)
    (hb : b ≤ 1) (h₁ : Tendsto (fun n ↦ empSecondMoment y n a c) atTop (𝓝 M₁))
    (h₂ : Tendsto (fun n ↦ empSecondMoment y n c b) atTop (𝓝 M₂)) :
    Tendsto (fun n ↦ empSecondMoment y n a b) atTop
      (𝓝 (((c - a) / (b - a)) • M₁ + ((b - c) / (b - a)) • M₂)) := by
  have hba : b - a ≠ 0 := (sub_pos.mpr (hac.trans hcb)).ne'
  have hcL := tendsto_card_macroBlock_div ha hac.le (hcb.le.trans hb)
  have hcR := tendsto_card_macroBlock_div (ha.trans hac.le) hcb.le hb
  have hsum : Tendsto (fun n : ℕ ↦ ((macroBlock n a c).card : ℝ) / n +
      ((macroBlock n c b).card : ℝ) / n) atTop (𝓝 (b - a)) := by
    simpa [sub_add_sub_cancel'] using hcL.add hcR
  have hwL : Tendsto (fun n : ℕ ↦ (((macroBlock n a c).card : ℝ) / n) /
      (((macroBlock n a c).card : ℝ) / n + ((macroBlock n c b).card : ℝ) / n))
      atTop (𝓝 ((c - a) / (b - a))) := hcL.div hsum hba
  have hwR : Tendsto (fun n : ℕ ↦ (((macroBlock n c b).card : ℝ) / n) /
      (((macroBlock n a c).card : ℝ) / n + ((macroBlock n c b).card : ℝ) / n))
      atTop (𝓝 ((b - c) / (b - a))) := hcR.div hsum hba
  refine ((hwL.smul h₁).add (hwR.smul h₂)).congr' ?_
  filter_upwards [macroBlock_nonempty_eventually ha hac (hcb.le.trans hb),
    macroBlock_nonempty_eventually (ha.trans hac.le) hcb hb, eventually_ge_atTop 1]
    with n hnL hnR hn1
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htot : ((macroBlock n a c).card : ℝ) + (macroBlock n c b).card ≠ 0 :=
    (add_pos (Nat.cast_pos.mpr hnL.card_pos) (Nat.cast_pos.mpr hnR.card_pos)).ne'
  rw [empSecondMoment_union y n hac.le hcb.le hnL hnR]
  congr 2 <;> field_simp [hn0, htot]

/-- Block-limit formula for `empSecondMoment (sharpSeries θ K r)` inside `[0, θ]`. -/
theorem tendsto_empSecondMoment_sharpSeries_left {θ K r a b : ℝ}
    (hK : 0 < K) (hKr : K < r) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ θ) (hθ : θ ≤ 1) :
    Tendsto (fun n ↦ empSecondMoment (sharpSeries θ K r) n a b) atTop
      (𝓝 ((1 + K + r) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [macroBlock_nonempty_eventually ha hab (hb.trans hθ)] with n hne
  refine (empSecondMoment_const_block (by linarith) hne fun t ht ↦ ?_).symm
  have hlt := lt_floor_of_mem_macroBlock_of_inLeftRegime (inLeftRegime_iff.mpr ⟨ha, hab, hb⟩) ht
  ext i; rw [sharpSeries_apply]; split_ifs; rfl

/-- Block-limit formula for `empSecondMoment (sharpSeries θ K r)` inside `[θ, 1 / 2]`. -/
theorem tendsto_empSecondMoment_sharpSeries_mid (θ K r : ℝ) {a b : ℝ}
    (hθ0 : 0 ≤ θ) (hK : 0 < K) (ha : θ ≤ a) (hab : a < b) (hb : b ≤ 1 / 2) :
    Tendsto (fun n ↦ empSecondMoment (sharpSeries θ K r) n a b) atTop
      (𝓝 ((1 + K) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [macroBlock_nonempty_eventually (hθ0.trans ha) hab (hb.trans (by norm_num))]
    with n hne
  refine (empSecondMoment_const_block (by linarith) hne fun t ht ↦ ?_).symm
  have hge := floor_le_of_mem_macroBlock_of_inRightRegime
    (inRightRegime_iff.mpr ⟨ha, hab, hb.trans (by norm_num)⟩) ht
  have hlt := lt_floor_of_mem_macroBlock_of_inLeftRegime
    (inLeftRegime_iff.mpr ⟨hθ0.trans ha, hab, hb⟩) ht
  ext i; rw [sharpSeries_apply]; split_ifs with h1
  · exact absurd h1 (not_lt_of_ge hge)
  · rfl

/-- Block-limit formula for `empSecondMoment (sharpSeries θ K r)` inside `[1 / 2, 1]`. -/
theorem tendsto_empSecondMoment_sharpSeries_right (θ K r : ℝ) {a b : ℝ}
    (hθ : θ ≤ 1 / 2) (ha : 1 / 2 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Tendsto (fun n ↦ empSecondMoment (sharpSeries θ K r) n a b) atTop
      (𝓝 (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  rw [← one_smul ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ)]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [macroBlock_nonempty_eventually (by linarith) hab hb] with n hne
  refine (empSecondMoment_const_block zero_le_one hne fun t ht ↦ ?_).symm
  have hge2 := floor_le_of_mem_macroBlock_of_inRightRegime (inRightRegime_iff.mpr ⟨ha, hab, hb⟩) ht
  have hge1 := (Nat.floor_mono (mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg n))).trans hge2
  ext i; rw [sharpSeries_apply]; split_ifs with h1 h2
  · exact absurd h1 (not_lt_of_ge hge1)
  · exact absurd h2 (not_lt_of_ge hge2)
  · exact Real.sqrt_one.symm

private lemma tendsto_empSecondMoment_sharpSeries_of_theta_le {θ K r a b : ℝ}
    (hθ : θ ∈ Ioo 0 (1 / 2)) (hK : 0 < K) (ha : θ ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Tendsto (fun n ↦ empSecondMoment (sharpSeries θ K r) n a b) atTop
      (𝓝 (sharpBlockLimit θ K r a b • (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  by_cases hb2 : b ≤ 1 / 2
  · have hlim : sharpBlockLimit θ K r a b = 1 + K := by
      rw [sharpBlockLimit_def, min_eq_left hb2, min_eq_left (hab.le.trans hb2),
        min_eq_right (ha.trans hab.le), min_eq_right ha]; field_simp [hba]; ring
    rw [hlim]; exact tendsto_empSecondMoment_sharpSeries_mid θ K r hθ.1.le hK ha hab hb2
  · push Not at hb2
    by_cases ha2 : 1 / 2 ≤ a
    · have hlim : sharpBlockLimit θ K r a b = 1 := by
        rw [sharpBlockLimit_def, min_eq_right hb2.le, min_eq_right ha2,
          min_eq_right (ha.trans hab.le), min_eq_right ha]; simp
      rw [hlim, one_smul]; exact tendsto_empSecondMoment_sharpSeries_right θ K r hθ.2.le ha2 hab hb
    · push Not at ha2
      have hu := tendsto_empSecondMoment_union (sharpSeries θ K r) (hθ.1.le.trans ha) ha2 hb2 hb
        (tendsto_empSecondMoment_sharpSeries_mid θ K r hθ.1.le hK ha ha2 le_rfl)
        (tendsto_empSecondMoment_sharpSeries_right θ K r hθ.2.le le_rfl hb2 hb)
      have hcomb : ((1 / 2 - a) / (b - a)) • ((1 + K) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) +
          ((b - 1 / 2) / (b - a)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
          sharpBlockLimit θ K r a b • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        rw [smul_smul, ← add_smul]; refine congrArg (· • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ?_
        rw [sharpBlockLimit_def, min_eq_right hb2.le, min_eq_left ha2.le,
          min_eq_right (ha.trans hab.le), min_eq_right ha]; field_simp [hba]; ring
      rwa [hcomb] at hu

/-- General block-limit formula for `empSecondMoment (sharpSeries θ K r)` on any `0 ≤ a < b ≤ 1`. -/
theorem tendsto_empSecondMoment_sharpSeries {θ K r a b : ℝ}
    (hθ : θ ∈ Ioo 0 (1 / 2)) (hK : 0 < K) (hKr : K < r) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Tendsto (fun n ↦ empSecondMoment (sharpSeries θ K r) n a b) atTop
      (𝓝 (sharpBlockLimit θ K r a b • (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hθ1 : θ ≤ 1 := hθ.2.le.trans (by norm_num)
  by_cases hbθ : b ≤ θ
  · have hlim : sharpBlockLimit θ K r a b = 1 + K + r := by
      rw [sharpBlockLimit_def, min_eq_left (hbθ.trans hθ.2.le),
        min_eq_left ((hab.le.trans hbθ).trans hθ.2.le), min_eq_left hbθ,
        min_eq_left (hab.le.trans hbθ)]; field_simp [hba]; ring
    rw [hlim]; exact tendsto_empSecondMoment_sharpSeries_left hK hKr ha hab hbθ hθ1
  · push Not at hbθ
    by_cases haθ : θ ≤ a
    · exact tendsto_empSecondMoment_sharpSeries_of_theta_le hθ hK haθ hab hb
    · push Not at haθ
      have hbθ0 : b - θ ≠ 0 := (sub_pos.mpr hbθ).ne'
      have hu := tendsto_empSecondMoment_union (sharpSeries θ K r) ha haθ hbθ hb
        (tendsto_empSecondMoment_sharpSeries_left hK hKr ha haθ le_rfl hθ1)
        (tendsto_empSecondMoment_sharpSeries_of_theta_le hθ hK le_rfl hbθ hb)
      have hcomb : ((θ - a) / (b - a)) • ((1 + K + r) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) +
          ((b - θ) / (b - a)) • (sharpBlockLimit θ K r θ b • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
          sharpBlockLimit θ K r a b • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        rw [smul_smul, smul_smul, ← add_smul]
        refine congrArg (· • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ?_
        rw [sharpBlockLimit_def θ K r θ b, sharpBlockLimit_def θ K r a b,
          min_eq_right hbθ.le, min_eq_left hθ.2.le, min_eq_left (haθ.le.trans hθ.2.le),
          min_eq_left haθ.le, min_self]
        field_simp [hba, hbθ0]; ring
      rwa [hcomb] at hu

/-! ### 2. Separation and Spectral Invariants -/

private lemma one_le_sharpBlockLimit {θ K r a b : ℝ} (hK : 0 < K) (hKr : K < r) (hab : a < b) :
    1 ≤ sharpBlockLimit θ K r a b := by
  have hr : 0 < r := hK.trans hKr
  have h1 := sub_nonneg.mpr (min_le_min_right (1 / 2) hab.le)
  have h2 := sub_nonneg.mpr (min_le_min_right θ hab.le)
  rw [sharpBlockLimit_def]
  exact le_add_of_nonneg_right (div_nonneg (by positivity) (sub_pos.mpr hab).le)

private lemma sharpBlockLimit_inLeft_theta (θ K r : ℝ) {a b : ℝ}
    (hθ : θ ∈ Ioo 0 (1 / 2)) (h : InLeftRegime θ a b) :
    sharpBlockLimit θ K r a b = 1 + K + r := by
  obtain ⟨_, hab, hb⟩ := inLeftRegime_iff.mp h
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [sharpBlockLimit_def, min_eq_left (hb.trans hθ.2.le),
    min_eq_left ((hab.le.trans hb).trans hθ.2.le), min_eq_left hb, min_eq_left (hab.le.trans hb)]
  field_simp [hba]; ring

private lemma sharpBlockLimit_inRight_theta (θ K r : ℝ) {a b : ℝ}
    (hK : 0 < K) (h : InRightRegime θ a b) :
    1 ≤ sharpBlockLimit θ K r a b ∧ sharpBlockLimit θ K r a b ≤ 1 + K := by
  obtain ⟨ha, hab, _⟩ := inRightRegime_iff.mp h
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [sharpBlockLimit_def, min_eq_right (ha.trans hab.le), min_eq_right ha, sub_self, mul_zero,
    add_zero, mul_div_assoc]
  have h0 : 0 ≤ (min b (1 / 2) - min a (1 / 2)) / (b - a) :=
    div_nonneg (sub_nonneg.mpr (min_le_min_right _ hab.le)) hba.le
  have h1 : (min b (1 / 2) - min a (1 / 2)) / (b - a) ≤ 1 := (div_le_one hba).mpr (by
    rcases le_total a (1 / 2) with ha2 | ha2
    · rw [min_eq_left ha2]; linarith [min_le_left b (1 / 2)]
    · rw [min_eq_right ha2, min_eq_right (ha2.trans hab.le)]; linarith)
  exact ⟨by nlinarith, by nlinarith⟩

private lemma sharpBlockLimit_inLeft_half (θ K r : ℝ) {a b : ℝ}
    (hK : 0 < K) (hKr : K < r) (h : InLeftRegime (1 / 2) a b) :
    1 + K ≤ sharpBlockLimit θ K r a b ∧ sharpBlockLimit θ K r a b ≤ 1 + K + r := by
  obtain ⟨_, hab, hb⟩ := inLeftRegime_iff.mp h
  have hba : 0 < b - a := sub_pos.mpr hab
  have hr : 0 < r := hK.trans hKr
  rw [sharpBlockLimit_def, min_eq_left hb, min_eq_left (hab.le.trans hb), add_div,
    mul_div_cancel_right₀ K hba.ne', mul_div_assoc, ← add_assoc]
  have h0 : 0 ≤ (min b θ - min a θ) / (b - a) :=
    div_nonneg (sub_nonneg.mpr (min_le_min_right _ hab.le)) hba.le
  have h1 : (min b θ - min a θ) / (b - a) ≤ 1 := (div_le_one hba).mpr (by
    rcases le_total a θ with haθ | haθ
    · rw [min_eq_left haθ]; linarith [min_le_left b θ]
    · rw [min_eq_right haθ, min_eq_right (haθ.trans hab.le)]; linarith)
  exact ⟨by nlinarith, by nlinarith⟩

private lemma sharpBlockLimit_inRight_half (θ K r : ℝ) {a b : ℝ}
    (hθ : θ ∈ Ioo 0 (1 / 2)) (h : InRightRegime (1 / 2) a b) :
    sharpBlockLimit θ K r a b = 1 := by
  obtain ⟨ha, hab, _⟩ := inRightRegime_iff.mp h
  rw [sharpBlockLimit_def, min_eq_right (ha.trans hab.le), min_eq_right ha,
    min_eq_right (hθ.2.le.trans (ha.trans hab.le)), min_eq_right (hθ.2.le.trans ha)]; simp

private lemma sharpBlockLimit_theta_half (θ K r : ℝ) (hθ : θ ∈ Ioo 0 (1 / 2)) :
    sharpBlockLimit θ K r θ (1 / 2) = 1 + K := by
  rw [sharpBlockLimit_def, min_self, min_eq_left hθ.2.le, min_eq_right hθ.2.le, min_self,
    sub_self, mul_zero, add_zero, mul_div_cancel_right₀ K (sub_pos.mpr hθ.2).ne']

private lemma tendsto_frobenius_diff_sharpSeries {θ K r : ℝ} (a₁ b₁ a₂ b₂ : ℝ)
    (hθ : θ ∈ Ioo 0 (1 / 2)) (hK : 0 < K) (hKr : K < r)
    (ha₁ : 0 ≤ a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ ≤ 1)
    (ha₂ : 0 ≤ a₂) (hab₂ : a₂ < b₂) (hb₂ : b₂ ≤ 1) :
    open scoped Matrix.Norms.Frobenius in
    Tendsto (fun n ↦ ‖empSecondMoment (sharpSeries θ K r) n a₁ b₁ -
        empSecondMoment (sharpSeries θ K r) n a₂ b₂‖) atTop
      (𝓝 |sharpBlockLimit θ K r a₁ b₁ - sharpBlockLimit θ K r a₂ b₂|) := by
  have hsub := (tendsto_empSecondMoment_sharpSeries hθ hK hKr ha₁ hab₁ hb₁).sub
    (tendsto_empSecondMoment_sharpSeries hθ hK hKr ha₂ hab₂ hb₂)
  have hentry := ((continuous_abs.comp continuous_entry_fin1).continuousAt
    (x := sharpBlockLimit θ K r a₁ b₁ • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
      sharpBlockLimit θ K r a₂ b₂ • (1 : Matrix (Fin 1) (Fin 1) ℝ))).tendsto
  simp only [Function.comp_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at hentry
  open scoped Matrix.Norms.Frobenius in
  exact (hentry.comp hsub).congr fun n ↦ (frobenius_norm_fin1 _).symm

private lemma withinSeparation_sharpSeries_eq {θ K r ν c : ℝ}
    (hθ : θ ∈ Ioo 0 (1 / 2)) (hK : 0 < K) (hKr : K < r) (hν : ν ∈ Ioo 0 1)
    (hub : ∀ a₁ b₁ a₂ b₂, SameRegimePairs ν a₁ b₁ a₂ b₂ →
      |sharpBlockLimit θ K r a₁ b₁ - sharpBlockLimit θ K r a₂ b₂| ≤ c)
    (hwit : ∃ a₁ b₁ a₂ b₂, SameRegimePairs ν a₁ b₁ a₂ b₂ ∧
      |sharpBlockLimit θ K r a₁ b₁ - sharpBlockLimit θ K r a₂ b₂| = c) :
    withinSeparation (sharpSeries θ K r) ν = (c : EReal) := by
  have hmem : ∀ {a b}, InLeftRegime ν a b ∨ InRightRegime ν a b → 0 ≤ a ∧ a < b ∧ b ≤ 1 := by
    rintro a b (h | h)
    · obtain ⟨ha, hab, hb⟩ := inLeftRegime_iff.mp h; exact ⟨ha, hab, hb.trans hν.2.le⟩
    · obtain ⟨ha, hab, hb⟩ := inRightRegime_iff.mp h; exact ⟨hν.1.le.trans ha, hab, hb⟩
  refine le_antisymm (withinSeparation_le _ fun a₁ b₁ a₂ b₂ hsr ↦ ?_) ?_
  · obtain ⟨m₁, m₂⟩ : (InLeftRegime ν a₁ b₁ ∨ InRightRegime ν a₁ b₁) ∧
        (InLeftRegime ν a₂ b₂ ∨ InRightRegime ν a₂ b₂) := by
      rcases sameRegimePairs_iff.mp hsr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨.inl h1, .inl h2⟩
      · exact ⟨.inr h1, .inr h2⟩
    obtain ⟨ha₁, hab₁, hb₁⟩ := hmem m₁; obtain ⟨ha₂, hab₂, hb₂⟩ := hmem m₂
    rw [(EReal.tendsto_coe.mpr (tendsto_frobenius_diff_sharpSeries a₁ b₁ a₂ b₂ hθ hK hKr
      ha₁ hab₁ hb₁ ha₂ hab₂ hb₂)).limsup_eq, EReal.coe_le_coe_iff]
    exact hub a₁ b₁ a₂ b₂ hsr
  · obtain ⟨a₁, b₁, a₂, b₂, hsr, heq⟩ := hwit
    obtain ⟨m₁, m₂⟩ : (InLeftRegime ν a₁ b₁ ∨ InRightRegime ν a₁ b₁) ∧
        (InLeftRegime ν a₂ b₂ ∨ InRightRegime ν a₂ b₂) := by
      rcases sameRegimePairs_iff.mp hsr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨.inl h1, .inl h2⟩
      · exact ⟨.inr h1, .inr h2⟩
    obtain ⟨ha₁, hab₁, hb₁⟩ := hmem m₁; obtain ⟨ha₂, hab₂, hb₂⟩ := hmem m₂
    have hge := withinSeparation_ge (sharpSeries θ K r) hsr
    rwa [(EReal.tendsto_coe.mpr (tendsto_frobenius_diff_sharpSeries a₁ b₁ a₂ b₂ hθ hK hKr
      ha₁ hab₁ hb₁ ha₂ hab₂ hb₂)).limsup_eq, heq] at hge

private lemma betweenSeparation_sharpSeries_eq {θ K r ν c : ℝ}
    (hθ : θ ∈ Ioo 0 (1 / 2)) (hK : 0 < K) (hKr : K < r) (hν : ν ∈ Ioo 0 1)
    (hlb : ∀ a₁ b₁ a₂ b₂, CrossRegimePairs ν a₁ b₁ a₂ b₂ →
      c ≤ |sharpBlockLimit θ K r a₁ b₁ - sharpBlockLimit θ K r a₂ b₂|)
    (hwit : ∃ a₁ b₁ a₂ b₂, CrossRegimePairs ν a₁ b₁ a₂ b₂ ∧
      |sharpBlockLimit θ K r a₁ b₁ - sharpBlockLimit θ K r a₂ b₂| = c) :
    betweenSeparation (sharpSeries θ K r) ν = (c : EReal) := by
  refine le_antisymm ?_ (betweenSeparation_ge _ fun a₁ b₁ a₂ b₂ hcr ↦ ?_)
  · obtain ⟨a₁, b₁, a₂, b₂, hcr, heq⟩ := hwit
    obtain ⟨h1, h2⟩ := crossRegimePairs_iff.mp hcr
    obtain ⟨ha₁, hab₁, hb₁⟩ := inLeftRegime_iff.mp h1
    obtain ⟨ha₂, hab₂, hb₂⟩ := inRightRegime_iff.mp h2
    have hle := betweenSeparation_le (sharpSeries θ K r) hcr
    rwa [(EReal.tendsto_coe.mpr (tendsto_frobenius_diff_sharpSeries a₁ b₁ a₂ b₂ hθ hK hKr
      ha₁ hab₁ (hb₁.trans hν.2.le) (hν.1.le.trans ha₂) hab₂ hb₂)).liminf_eq, heq] at hle
  · obtain ⟨h1, h2⟩ := crossRegimePairs_iff.mp hcr
    obtain ⟨ha₁, hab₁, hb₁⟩ := inLeftRegime_iff.mp h1
    obtain ⟨ha₂, hab₂, hb₂⟩ := inRightRegime_iff.mp h2
    rw [(EReal.tendsto_coe.mpr (tendsto_frobenius_diff_sharpSeries a₁ b₁ a₂ b₂ hθ hK hKr
      ha₁ hab₁ (hb₁.trans hν.2.le) (hν.1.le.trans ha₂) hab₂ hb₂)).liminf_eq, EReal.coe_le_coe_iff]
    exact hlb a₁ b₁ a₂ b₂ hcr

/-- Exact within-regime separation `Δ_within(θ) = K` for `sharpSeries θ K r`. -/
theorem withinSeparation_sharpSeries_theta {θ K r : ℝ}
    (hθ : θ ∈ Ioo 0 (1 / 2)) (hK : 0 < K) (hKr : K < r) :
    withinSeparation (sharpSeries θ K r) θ = (K : EReal) := by
  refine withinSeparation_sharpSeries_eq hθ hK hKr ⟨hθ.1, hθ.2.trans (by norm_num)⟩
    (fun a₁ b₁ a₂ b₂ hsr ↦ ?_) ⟨θ, 1 / 2, 1 / 2, 1, sameRegimePairs_iff.mpr
      (.inr ⟨inRightRegime_iff.mpr ⟨le_rfl, hθ.2, by norm_num⟩,
        inRightRegime_iff.mpr ⟨hθ.2.le, by norm_num, le_rfl⟩⟩), ?_⟩
  · rcases sameRegimePairs_iff.mp hsr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [sharpBlockLimit_inLeft_theta θ K r hθ h1,
        sharpBlockLimit_inLeft_theta θ K r hθ h2, hK.le]
    · obtain ⟨hl₁, hu₁⟩ := sharpBlockLimit_inRight_theta θ K r hK h1
      obtain ⟨hl₂, hu₂⟩ := sharpBlockLimit_inRight_theta θ K r hK h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [sharpBlockLimit_theta_half θ K r hθ, sharpBlockLimit_inRight_half θ K r hθ
      (inRightRegime_iff.mpr ⟨le_rfl, by norm_num, le_rfl⟩), add_sub_cancel_left, abs_of_pos hK]

/-- Exact between-regime separation `Δ_between(θ) = r` for `sharpSeries θ K r`. -/
theorem betweenSeparation_sharpSeries_theta {θ K r : ℝ}
    (hθ : θ ∈ Ioo 0 (1 / 2)) (hK : 0 < K) (hKr : K < r) :
    betweenSeparation (sharpSeries θ K r) θ = (r : EReal) := by
  refine betweenSeparation_sharpSeries_eq hθ hK hKr ⟨hθ.1, hθ.2.trans (by norm_num)⟩
    (fun a₁ b₁ a₂ b₂ hcr ↦ ?_) ⟨0, θ, θ, 1 / 2, crossRegimePairs_iff.mpr
      ⟨inLeftRegime_iff.mpr ⟨le_rfl, hθ.1, le_rfl⟩,
        inRightRegime_iff.mpr ⟨le_rfl, hθ.2, by norm_num⟩⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := crossRegimePairs_iff.mp hcr
    obtain ⟨_, hu₂⟩ := sharpBlockLimit_inRight_theta θ K r hK h2
    rw [sharpBlockLimit_inLeft_theta θ K r hθ h1]
    exact (by linarith : r ≤ 1 + K + r - sharpBlockLimit θ K r a₂ b₂).trans (le_abs_self _)
  · rw [sharpBlockLimit_inLeft_theta θ K r hθ (inLeftRegime_iff.mpr ⟨le_rfl, hθ.1, le_rfl⟩),
      sharpBlockLimit_theta_half θ K r hθ, add_sub_cancel_left, abs_of_pos (hK.trans hKr)]

/-- Signal-to-noise ratio `Δ_between(θ) / Δ_within(θ) = r / K` for `sharpSeries θ K r` at `θ`. -/
theorem between_div_within_sharpSeries_theta {θ K r : ℝ}
    (hθ : θ ∈ Ioo 0 (1 / 2)) (hK : 0 < K) (hKr : K < r) :
    (betweenSeparation (sharpSeries θ K r) θ).toReal /
      (withinSeparation (sharpSeries θ K r) θ).toReal = r / K := by
  rw [betweenSeparation_sharpSeries_theta hθ hK hKr,
    withinSeparation_sharpSeries_theta hθ hK hKr, EReal.toReal_coe, EReal.toReal_coe]

/-- Exact within-regime separation `Δ_within(1 / 2) = r` for `sharpSeries θ K r`. -/
theorem withinSeparation_sharpSeries_half {θ K r : ℝ}
    (hθ : θ ∈ Ioo 0 (1 / 2)) (hK : 0 < K) (hKr : K < r) :
    withinSeparation (sharpSeries θ K r) (1 / 2) = (r : EReal) := by
  refine withinSeparation_sharpSeries_eq hθ hK hKr ⟨by norm_num, by norm_num⟩
    (fun a₁ b₁ a₂ b₂ hsr ↦ ?_) ⟨0, θ, θ, 1 / 2, sameRegimePairs_iff.mpr
      (.inl ⟨inLeftRegime_iff.mpr ⟨le_rfl, hθ.1, hθ.2.le⟩,
        inLeftRegime_iff.mpr ⟨hθ.1.le, hθ.2, le_rfl⟩⟩), ?_⟩
  · rcases sameRegimePairs_iff.mp hsr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨hl₁, hu₁⟩ := sharpBlockLimit_inLeft_half θ K r hK hKr h1
      obtain ⟨hl₂, hu₂⟩ := sharpBlockLimit_inLeft_half θ K r hK hKr h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simp [sharpBlockLimit_inRight_half θ K r hθ h1,
        sharpBlockLimit_inRight_half θ K r hθ h2, (hK.trans hKr).le]
  · rw [sharpBlockLimit_inLeft_theta θ K r hθ (inLeftRegime_iff.mpr ⟨le_rfl, hθ.1, le_rfl⟩),
      sharpBlockLimit_theta_half θ K r hθ, add_sub_cancel_left, abs_of_pos (hK.trans hKr)]

/-- Exact between-regime separation `Δ_between(1 / 2) = K` for `sharpSeries θ K r`. -/
theorem betweenSeparation_sharpSeries_half {θ K r : ℝ}
    (hθ : θ ∈ Ioo 0 (1 / 2)) (hK : 0 < K) (hKr : K < r) :
    betweenSeparation (sharpSeries θ K r) (1 / 2) = (K : EReal) := by
  refine betweenSeparation_sharpSeries_eq hθ hK hKr ⟨by norm_num, by norm_num⟩
    (fun a₁ b₁ a₂ b₂ hcr ↦ ?_) ⟨θ, 1 / 2, 1 / 2, 1, crossRegimePairs_iff.mpr
      ⟨inLeftRegime_iff.mpr ⟨hθ.1.le, hθ.2, le_rfl⟩,
        inRightRegime_iff.mpr ⟨le_rfl, by norm_num, le_rfl⟩⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := crossRegimePairs_iff.mp hcr
    obtain ⟨hl₁, _⟩ := sharpBlockLimit_inLeft_half θ K r hK hKr h1
    rw [sharpBlockLimit_inRight_half θ K r hθ h2]
    exact (by linarith : K ≤ sharpBlockLimit θ K r a₁ b₁ - 1).trans (le_abs_self _)
  · rw [sharpBlockLimit_theta_half θ K r hθ, sharpBlockLimit_inRight_half θ K r hθ
      (inRightRegime_iff.mpr ⟨le_rfl, by norm_num, le_rfl⟩), add_sub_cancel_left, abs_of_pos hK]

/-- Signal-to-noise ratio `Δ_between(1 / 2) / Δ_within(1 / 2) = K / r` at `1 / 2`. -/
theorem between_div_within_sharpSeries_half {θ K r : ℝ}
    (hθ : θ ∈ Ioo 0 (1 / 2)) (hK : 0 < K) (hKr : K < r) :
    (betweenSeparation (sharpSeries θ K r) (1 / 2)).toReal /
      (withinSeparation (sharpSeries θ K r) (1 / 2)).toReal = K / r := by
  rw [betweenSeparation_sharpSeries_half hθ hK hKr,
    withinSeparation_sharpSeries_half hθ hK hKr, EReal.toReal_coe, EReal.toReal_coe]

/-- Exact spectral ceiling `M = 1 + K + r` for `sharpSeries θ K r` at `θ`. -/
theorem spectralCeiling_sharpSeries_theta {θ K r : ℝ}
    (hθ : θ ∈ Ioo 0 (1 / 2)) (hK : 0 < K) (hKr : K < r) :
    spectralCeiling (sharpSeries θ K r) θ = ((1 + K + r : ℝ) : EReal) := by
  have hθ1 : θ ≤ 1 := hθ.2.le.trans (by norm_num)
  refine le_antisymm (spectralCeiling_le _ fun a b hba ↦ ?_) ?_
  · rcases hba.inLeft_or_inRight with hL | hR
    · obtain ⟨ha, hab, hb⟩ := inLeftRegime_iff.mp hL
      have ht := tendsto_spectralNorm_of_tendsto (tendsto_empSecondMoment_sharpSeries hθ hK hKr
        ha hab (hb.trans hθ1))
      rw [(EReal.tendsto_coe.mpr ht).limsup_eq, EReal.coe_le_coe_iff, spectralNorm_fin1]
      simp [sharpBlockLimit_inLeft_theta θ K r hθ hL, abs_of_pos (by linarith : 0 < 1 + K + r)]
    · obtain ⟨ha, hab, hb⟩ := inRightRegime_iff.mp hR
      have ht := tendsto_spectralNorm_of_tendsto (tendsto_empSecondMoment_sharpSeries hθ hK hKr
        (hθ.1.le.trans ha) hab hb)
      obtain ⟨hl, hu⟩ := sharpBlockLimit_inRight_theta θ K r hK hR
      rw [(EReal.tendsto_coe.mpr ht).limsup_eq, EReal.coe_le_coe_iff, spectralNorm_fin1]
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      rw [abs_of_pos (by linarith)]; linarith
  · have hge := spectralCeiling_ge (sharpSeries θ K r) (isBreakAnchored_zero_left hθ.1)
    have ht := tendsto_spectralNorm_of_tendsto (tendsto_empSecondMoment_sharpSeries hθ hK hKr
      le_rfl hθ.1 hθ1)
    rw [(EReal.tendsto_coe.mpr ht).limsup_eq, spectralNorm_fin1] at hge
    simpa [sharpBlockLimit_inLeft_theta θ K r hθ (inLeftRegime_iff.mpr ⟨le_rfl, hθ.1, le_rfl⟩),
      abs_of_pos (by linarith : 0 < 1 + K + r)] using hge

/-- Exact spectral floor `m = 1` for `sharpSeries θ K r` at `θ`. -/
theorem spectralFloor_sharpSeries_theta {θ K r : ℝ}
    (hθ : θ ∈ Ioo 0 (1 / 2)) (hK : 0 < K) (hKr : K < r) :
    spectralFloor (sharpSeries θ K r) θ = (1 : EReal) := by
  have hlim_min : ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ 1 →
      Filter.liminf (fun n ↦ ((isHermitian_empSecondMoment (sharpSeries θ K r) n a b).minEigenvalue
        : EReal)) atTop = (sharpBlockLimit θ K r a b : EReal) := fun {a b} ha hab hb ↦ by
    have hH : ((sharpBlockLimit θ K r a b) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHermitian :=
      Matrix.isHermitian_one.smul (star_trivial _)
    have ht := tendsto_minEigenvalue_of_tendsto
      (fun n ↦ isHermitian_empSecondMoment (sharpSeries θ K r) n a b) hH
      (tendsto_empSecondMoment_sharpSeries hθ hK hKr ha hab hb)
    rw [(EReal.tendsto_coe.mpr ht).liminf_eq, (min_and_maxEigenvalue_smul_one _ hH).1]
  refine le_antisymm ?_ (spectralFloor_ge _ fun a b hcut ↦ ?_)
  · have hle := spectralFloor_le (sharpSeries θ K r)
      (isRegimeCut_iff.mpr (.inr (.inr ⟨hθ.2, by norm_num, rfl⟩)))
    rwa [hlim_min (by norm_num) (by norm_num) le_rfl, sharpBlockLimit_inRight_half θ K r hθ
      (inRightRegime_iff.mpr ⟨le_rfl, by norm_num, le_rfl⟩), EReal.coe_one] at hle
  · rcases hcut.inLeft_or_inRight with hL | hR
    · obtain ⟨ha, hab, hb⟩ := inLeftRegime_iff.mp hL
      rw [hlim_min ha hab (hb.trans (hθ.2.le.trans (by norm_num))), ← EReal.coe_one,
        EReal.coe_le_coe_iff]
      exact one_le_sharpBlockLimit hK hKr hab
    · obtain ⟨ha, hab, hb⟩ := inRightRegime_iff.mp hR
      rw [hlim_min (hθ.1.le.trans ha) hab hb, ← EReal.coe_one, EReal.coe_le_coe_iff]
      exact one_le_sharpBlockLimit hK hKr hab

/-- `sharpSeries θ K r` satisfies Assumption `(A1)` (`HasBoundedSecondMoment`) at `θ`. -/
theorem hasBoundedSecondMoment_sharpSeries {θ K r : ℝ}
    (hθ : θ ∈ Ioo 0 (1 / 2)) (hK : 0 < K) (hKr : K < r) :
    HasBoundedSecondMoment (sharpSeries θ K r) θ := by
  rw [hasBoundedSecondMoment_iff, spectralCeiling_sharpSeries_theta hθ hK hKr]
  exact EReal.coe_lt_top _

/-- `sharpSeries θ K r` satisfies Assumption `(PD)` (`HasPosDefSecondMoment`) at `θ`. -/
theorem hasPosDefSecondMoment_sharpSeries {θ K r : ℝ}
    (hθ : θ ∈ Ioo 0 (1 / 2)) (hK : 0 < K) (hKr : K < r) :
    HasPosDefSecondMoment (sharpSeries θ K r) θ := by
  rw [hasPosDefSecondMoment_iff, spectralFloor_sharpSeries_theta hθ hK hKr]; exact zero_lt_one

/-- `θ` is the unique dominant breakpoint (`IsDominantBreakpoint`) of `sharpSeries θ K r`. -/
theorem isDominantBreakpoint_sharpSeries_theta {θ K r : ℝ}
    (hθ : θ ∈ Ioo 0 (1 / 2)) (hK : 0 < K) (hKr : K < r) :
    IsDominantBreakpoint (sharpSeries θ K r) θ := by
  rw [isDominantBreakpoint_iff, withinSeparation_sharpSeries_theta hθ hK hKr,
    betweenSeparation_sharpSeries_theta hθ hK hKr, EReal.coe_lt_coe_iff]; exact hKr

/-- `sharpSeries θ K r` satisfies Assumption `(A3*)` (`HasOptWeakSignalSep`) at `θ`. -/
theorem hasOptWeakSignalSep_sharpSeries_theta {θ K r : ℝ}
    (hθ : θ ∈ Ioo 0 (1 / 2)) (hK : 0 < K) (hKr : K < r) :
    HasOptWeakSignalSep (sharpSeries θ K r) θ :=
  (hasOptWeakSignalSep_iff_isDominantBreakpoint _ θ).mpr
    (isDominantBreakpoint_sharpSeries_theta hθ hK hKr)

/-- The secondary structural change `1 / 2` is not a dominant breakpoint of `sharpSeries θ K r`. -/
theorem not_isDominantBreakpoint_sharpSeries_half {θ K r : ℝ}
    (hθ : θ ∈ Ioo 0 (1 / 2)) (hK : 0 < K) (hKr : K < r) :
    ¬ IsDominantBreakpoint (sharpSeries θ K r) (1 / 2) := by
  rw [isDominantBreakpoint_iff, withinSeparation_sharpSeries_half hθ hK hKr,
    betweenSeparation_sharpSeries_half hθ hK hKr, EReal.coe_lt_coe_iff]; exact not_lt_of_gt hKr

/-! ### 3. Limiting QML Objective, Calculus Regimes, and Jensen Energy Gap -/

/-- Limiting left-segment second moment `Σ_{0:ν}` for `sharpSeries θ K r`. -/
def sharpLimitLeft (θ K r ν : ℝ) : ℝ :=
  if ν ≤ θ then 1 + K + r
  else if ν ≤ 1 / 2 then (θ * (1 + K + r) + (ν - θ) * (1 + K)) / ν
  else (θ * (1 + K + r) + (1 / 2 - θ) * (1 + K) + (ν - 1 / 2)) / ν

/-- Limiting right-segment second moment `Σ_{ν:1}` for `sharpSeries θ K r`. -/
def sharpLimitRight (θ K r ν : ℝ) : ℝ :=
  if ν < θ then ((θ - ν) * (1 + K + r) + (1 / 2 - θ) * (1 + K) + (1 - 1 / 2)) / (1 - ν)
  else if ν < 1 / 2 then ((1 / 2 - ν) * (1 + K) + (1 - 1 / 2)) / (1 - ν)
  else 1

/-- Limiting QML objective `J_∞(ν)` for `sharpSeries θ K r`. -/
def sharpLimitQmlObj (θ K r ε ν : ℝ) : ℝ :=
  ν * Real.log (sharpLimitLeft θ K r ν + ε) +
    (1 - ν) * Real.log (sharpLimitRight θ K r ν + ε)

theorem sharpLimitLeft_def (θ K r ν : ℝ) : sharpLimitLeft θ K r ν =
    if ν ≤ θ then 1 + K + r
    else if ν ≤ 1 / 2 then (θ * (1 + K + r) + (ν - θ) * (1 + K)) / ν
    else (θ * (1 + K + r) + (1 / 2 - θ) * (1 + K) + (ν - 1 / 2)) / ν := by rfl

theorem sharpLimitRight_def (θ K r ν : ℝ) : sharpLimitRight θ K r ν =
    if ν < θ then ((θ - ν) * (1 + K + r) + (1 / 2 - θ) * (1 + K) + (1 - 1 / 2)) / (1 - ν)
    else if ν < 1 / 2 then ((1 / 2 - ν) * (1 + K) + (1 - 1 / 2)) / (1 - ν)
    else 1 := by rfl

theorem sharpLimitQmlObj_def (θ K r ε ν : ℝ) : sharpLimitQmlObj θ K r ε ν =
    ν * Real.log (sharpLimitLeft θ K r ν + ε) +
      (1 - ν) * Real.log (sharpLimitRight θ K r ν + ε) := by rfl

private lemma sharpBlockLimit_zero_eq_sharpLimitLeft {θ K r ν : ℝ}
    (hθ : θ ∈ Ioo 0 (1 / 2)) (hν : ν ∈ Ioo 0 1) :
    sharpBlockLimit θ K r 0 ν = sharpLimitLeft θ K r ν := by
  have hν0 : ν ≠ 0 := hν.1.ne'
  rw [sharpBlockLimit_def, sharpLimitLeft_def, min_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2),
    min_eq_left hθ.1.le, sub_zero, sub_zero]
  split_ifs with h1 h2
  · rw [min_eq_left (h1.trans hθ.2.le), min_eq_left h1]; field_simp [hν0]; ring
  · push Not at h1; rw [min_eq_left h2, min_eq_right h1.le]; field_simp [hν0]; ring
  · push Not at h1 h2; rw [min_eq_right h2.le, min_eq_right h1.le]; field_simp [hν0]; ring

private lemma sharpBlockLimit_one_eq_sharpLimitRight {θ K r ν : ℝ}
    (hθ : θ ∈ Ioo 0 (1 / 2)) (hν : ν ∈ Ioo 0 1) :
    sharpBlockLimit θ K r ν 1 = sharpLimitRight θ K r ν := by
  have h1ν : 1 - ν ≠ 0 := (sub_pos.mpr hν.2).ne'
  rw [sharpBlockLimit_def, sharpLimitRight_def, min_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1),
    min_eq_right (hθ.2.le.trans (by norm_num))]
  split_ifs with h1 h2
  · rw [min_eq_left (h1.le.trans hθ.2.le), min_eq_left h1.le]; field_simp [h1ν]; ring
  · push Not at h1; rw [min_eq_left h2.le, min_eq_right h1]; field_simp [h1ν]; ring
  · push Not at h1 h2; rw [min_eq_right h2, min_eq_right h1]; simp

private lemma eqOn_sharpLimitQmlObj_Icc_left (θ K r ε : ℝ) (hθ : θ ∈ Ioo 0 (1 / 2)) :
    EqOn (sharpLimitQmlObj θ K r ε)
      (fun ν ↦ ν * Real.log (1 + K + r + ε) +
        (1 - ν) * Real.log ((1 + K + r + ε) + (-((1 - θ) * r + K / 2)) / (1 - ν)))
      (Icc 0 θ) := fun ν hν ↦ by
  have h1ν : 1 - ν ≠ 0 := by linarith [hν.2, hθ.2]
  rw [sharpLimitQmlObj_def, sharpLimitLeft_def, sharpLimitRight_def]
  congr 1
  · split_ifs with h1 h2
    · rfl
    · exact absurd hν.2 h1
    · exact absurd hν.2 h1
  · split_ifs with h1 h2
    · congr 2; field_simp [h1ν]; ring
    · have hνθ : ν = θ := le_antisymm hν.2 (not_lt.mp h1)
      subst hνθ; congr 2; field_simp [h1ν]; ring
    · exfalso; linarith [hν.2, hθ.2]

private lemma eqOn_sharpLimitQmlObj_Icc_mid (θ K r ε : ℝ) (hθ : θ ∈ Ioo 0 (1 / 2)) :
    EqOn (sharpLimitQmlObj θ K r ε)
      (fun ν ↦ ν * Real.log ((1 + K + ε) + (θ * r) / ν) +
        (1 - ν) * Real.log ((1 + K + ε) + (-K / 2) / (1 - ν)))
      (Icc θ (1 / 2)) := fun ν hν ↦ by
  have hν0 : ν ≠ 0 := (hθ.1.trans_le hν.1).ne'
  have h1ν : 1 - ν ≠ 0 := by linarith [hν.2]
  rw [sharpLimitQmlObj_def, sharpLimitLeft_def, sharpLimitRight_def]
  congr 1
  · split_ifs with h1 h2
    · have hνθ : ν = θ := le_antisymm h1 hν.1
      subst hνθ; congr 2; field_simp [hν0]; ring
    · congr 2; field_simp [hν0]; ring
    · exact absurd hν.2 h2
  · split_ifs with h1 h2
    · exfalso; linarith [hν.1]
    · congr 2; field_simp [h1ν]; ring
    · have hν2 : ν = 1 / 2 := le_antisymm hν.2 (not_lt.mp h2)
      subst hν2; congr 2; field_simp [h1ν]; ring

private lemma eqOn_sharpLimitQmlObj_Icc_right (θ K r ε : ℝ) (hθ : θ ∈ Ioo 0 (1 / 2)) :
    EqOn (sharpLimitQmlObj θ K r ε)
      (fun ν ↦ ν * Real.log ((1 + ε) + (θ * r + K / 2) / ν) + (1 - ν) * Real.log (1 + ε))
      (Icc (1 / 2) 1) := fun ν hν ↦ by
  have hν0 : ν ≠ 0 := by linarith [hν.1]
  rw [sharpLimitQmlObj_def, sharpLimitLeft_def, sharpLimitRight_def]
  congr 1
  · split_ifs with h1 h2
    · exfalso; linarith [hθ.2, hν.1]
    · have hν2 : ν = 1 / 2 := le_antisymm h2 hν.1
      subst hν2; congr 2; field_simp [hν0]; ring
    · congr 2; field_simp [hν0]; ring
  · split_ifs with h1 h2
    · exfalso; linarith [hθ.2, hν.1]
    · exfalso; linarith [hν.1]
    · rfl

private lemma hasDerivAt_perspective_log {B C u : ℝ} (hu : 0 < u) (hpos : 0 < B * u + C) :
    HasDerivAt (fun x : ℝ ↦ x * Real.log (B + C / x))
      (Real.log (B + C / u) - C / (B * u + C)) u ∧
    HasDerivAt (fun x : ℝ ↦ Real.log (B + C / x) - C / (B * x + C))
      (-C ^ 2 / (u * (B * u + C) ^ 2)) u := by
  have hBu : B + C / u = (B * u + C) / u := by field_simp [hu.ne']
  have hdiv_pos : 0 < B + C / u := by rw [hBu]; exact div_pos hpos hu
  have hd_in : HasDerivAt (fun x : ℝ ↦ B + C / x) (-C / u ^ 2) u := by
    simpa [div_eq_mul_inv, neg_div, mul_neg] using
      ((hasDerivAt_inv hu.ne').const_mul C).const_add B
  have hd_log : HasDerivAt (fun x : ℝ ↦ Real.log (B + C / x)) ((-C / u ^ 2) / (B + C / u)) u :=
    hd_in.log hdiv_pos.ne'
  refine ⟨((hasDerivAt_id u).mul hd_log).congr_deriv ?_, ?_⟩
  · simp only [id_eq, one_mul]; rw [hBu]; field_simp [hu.ne', hpos.ne']; ring
  · have hd_lin : HasDerivAt (fun x : ℝ ↦ B * x + C) B u := by
      simpa using ((hasDerivAt_id u).const_mul B).add_const C
    have hd_rat : HasDerivAt (fun x : ℝ ↦ C / (B * x + C)) (C * (-B / (B * u + C) ^ 2)) u := by
      simpa [div_eq_mul_inv] using (hd_lin.inv hpos.ne').const_mul C
    refine (hd_log.sub hd_rat).congr_deriv ?_
    rw [hBu]; field_simp [hu.ne', hpos.ne']; ring

/-- Continuity of `sharpLimitQmlObj θ K r ε` on `[0, 1]` for `0 ≤ ε`. -/
theorem continuousOn_sharpLimitQmlObj {θ K r ε : ℝ}
    (hθ : θ ∈ Ioo 0 (1 / 2)) (hK : 0 < K) (hKr : K < r) (hε : 0 ≤ ε) :
    ContinuousOn (sharpLimitQmlObj θ K r ε) (Icc 0 1) := by
  have hr : 0 < r := hK.trans hKr
  have hθ0 : 0 < θ := hθ.1
  have hunion : Icc (0 : ℝ) 1 = Icc 0 θ ∪ (Icc θ (1 / 2) ∪ Icc (1 / 2) 1) := by
    rw [Icc_union_Icc_eq_Icc hθ.2.le (by norm_num),
      Icc_union_Icc_eq_Icc hθ.1.le (by linarith [hθ.2])]
  rw [hunion, continuousOn_union_iff_of_isClosed isClosed_Icc (isClosed_Icc.union isClosed_Icc),
    continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
  refine ⟨?_, ?_, ?_⟩
  · refine ContinuousOn.congr (fun ν hν ↦ ?_) (eqOn_sharpLimitQmlObj_Icc_left θ K r ε hθ)
    have h1ν : 0 < 1 - ν := by linarith [hν.2, hθ.2]
    have hpos : 0 < (1 + K + r + ε) * (1 - ν) + (-((1 - θ) * r + K / 2)) := by
      have : (1 + K + r + ε) * (1 - ν) + (-((1 - θ) * r + K / 2)) =
          (θ - ν) * r + (1 / 2 - ν) * K + (1 - ν) * (1 + ε) := by ring
      rw [this]; nlinarith [hν.2, hθ.2]
    exact (((hasDerivAt_id ν).mul_const _).add
      (((hasDerivAt_perspective_log h1ν hpos).1.comp ν
        ((hasDerivAt_id ν).const_sub 1)))).continuousAt.continuousWithinAt
  · refine ContinuousOn.congr (fun ν hν ↦ ?_) (eqOn_sharpLimitQmlObj_Icc_mid θ K r ε hθ)
    have hν0 : 0 < ν := hθ.1.trans_le hν.1
    have h1ν : 0 < 1 - ν := by linarith [hν.2]
    have hpL : 0 < (1 + K + ε) * ν + θ * r := by positivity
    have hpR : 0 < (1 + K + ε) * (1 - ν) + (-K / 2) := by
      have : (1 + K + ε) * (1 - ν) + (-K / 2) = (1 - ν) * (1 + ε) + (1 / 2 - ν) * K := by ring
      rw [this]; nlinarith [hν.2]
    exact ((hasDerivAt_perspective_log hν0 hpL).1.add
      ((hasDerivAt_perspective_log h1ν hpR).1.comp ν
        ((hasDerivAt_id ν).const_sub 1))).continuousAt.continuousWithinAt
  · refine ContinuousOn.congr (fun ν hν ↦ ?_) (eqOn_sharpLimitQmlObj_Icc_right θ K r ε hθ)
    have hν0 : 0 < ν := by linarith [hν.1]
    have hpL : 0 < (1 + ε) * ν + (θ * r + K / 2) := by positivity
    exact ((hasDerivAt_perspective_log hν0 hpL).1.add
      (((hasDerivAt_id ν).const_sub 1).mul_const _)).continuousAt.continuousWithinAt

/-- Pointwise convergence `qmlObj (sharpSeries θ K r) ε n ν → sharpLimitQmlObj θ K r ε ν` on
`(0, 1)`. -/
theorem tendsto_qmlObj_sharpSeries {θ K r ε ν : ℝ}
    (hθ : θ ∈ Ioo 0 (1 / 2)) (hK : 0 < K) (hKr : K < r) (hε : 0 < ε) (hν : ν ∈ Ioo 0 1) :
    Tendsto (fun n ↦ qmlObj (sharpSeries θ K r) ε n ν) atTop (𝓝 (sharpLimitQmlObj θ K r ε ν)) := by
  have hL_pos : 0 < sharpLimitLeft θ K r ν + ε := by
    have := one_le_sharpBlockLimit (θ := θ) hK hKr hν.1
    rw [sharpBlockLimit_zero_eq_sharpLimitLeft hθ hν] at this; linarith
  have hR_pos : 0 < sharpLimitRight θ K r ν + ε := by
    have := one_le_sharpBlockLimit (θ := θ) hK hKr hν.2
    rw [sharpBlockLimit_one_eq_sharpLimitRight hθ hν] at this; linarith
  have hlog : ∀ {u : ℝ}, 0 < u → ∀ {A : ℕ → Matrix (Fin 1) (Fin 1) ℝ},
      Tendsto A atTop (𝓝 (u • (1 : Matrix (Fin 1) (Fin 1) ℝ))) →
      Tendsto (fun n ↦ Real.log (A n).det) atTop (𝓝 (Real.log u)) := fun {u} hu {A} hA ↦ by
    have hc := (continuous_entry_fin1.continuousAt
      (x := u • (1 : Matrix (Fin 1) (Fin 1) ℝ))).tendsto
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hc
    exact (Real.continuousAt_log hu.ne').tendsto.comp
      ((hc.comp hA).congr fun n ↦ (Matrix.det_fin_one (A n)).symm)
  have htL := (tendsto_empSecondMoment_sharpSeries hθ hK hKr le_rfl hν.1 hν.2.le).add
    (tendsto_const_nhds (x := ε • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
  rw [sharpBlockLimit_zero_eq_sharpLimitLeft hθ hν, ← add_smul] at htL
  have htR := (tendsto_empSecondMoment_sharpSeries hθ hK hKr hν.1.le hν.2 le_rfl).add
    (tendsto_const_nhds (x := ε • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
  rw [sharpBlockLimit_one_eq_sharpLimitRight hθ hν, ← add_smul] at htR
  simp_rw [qmlObj_def, sharpLimitQmlObj_def]
  exact ((hlog hL_pos htL).const_mul ν).add ((hlog hR_pos htR).const_mul (1 - ν))

private lemma log_sub_log_lt_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    Real.log x - Real.log y < (x - y) / y := by
  have h := Real.log_lt_sub_one_of_pos (div_pos hx hy)
    (fun h1 ↦ hne ((div_eq_one_iff_eq hy.ne').mp h1))
  rw [Real.log_div hx.ne' hy.ne'] at h
  linarith [show x / y - 1 = (x - y) / y by field_simp [hy.ne']]

/-- Strict monotonicity of `sharpLimitQmlObj θ K r ε` on `[1 / 2, 1)`. -/
theorem strictMonoOn_sharpLimitQmlObj_Ico {θ K r ε : ℝ}
    (hθ : θ ∈ Ioo 0 (1 / 2)) (hK : 0 < K) (hKr : K < r) (hε : 0 < ε) :
    StrictMonoOn (sharpLimitQmlObj θ K r ε) (Ico (1 / 2) 1) := by
  let α := θ * r + K / 2
  have hα : 0 < α := by dsimp [α]; nlinarith [hθ.1, hK, hKr]
  let g : ℝ → ℝ := fun ν ↦ ν * Real.log ((1 + ε) + α / ν) + (1 - ν) * Real.log (1 + ε)
  have hcont_g : ContinuousOn g (Icc (1 / 2) 1) :=
    ((continuousOn_sharpLimitQmlObj hθ hK hKr hε.le).mono
      (Icc_subset_Icc (by norm_num) le_rfl)).congr (eqOn_sharpLimitQmlObj_Icc_right θ K r ε hθ).symm
  have hg : StrictMonoOn g (Icc (1 / 2) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont_g fun ν hν ↦ by
      rw [interior_Icc] at hν
      have hν0 : 0 < ν := by linarith [hν.1]
      have hpos : 0 < (1 + ε) * ν + α := by nlinarith
      have hd : HasDerivAt g (Real.log ((1 + ε) + α / ν) - α / ((1 + ε) * ν + α) -
          Real.log (1 + ε)) ν :=
        ((hasDerivAt_perspective_log hν0 hpos).1.add
          ((((hasDerivAt_id ν).const_sub 1).mul_const (Real.log (1 + ε))))).congr_deriv (by ring)
      rw [hd.deriv]
      set y := (1 + ε) + α / ν
      have hy : 1 + ε < y := by dsimp [y]; linarith [div_pos hα hν0]
      have hlt := log_sub_log_lt_div (by linarith : 0 < 1 + ε) (by linarith : 0 < y) hy.ne
      have hrat : (1 + ε - y) / y = -(α / ((1 + ε) * ν + α)) := by
        dsimp [y]; field_simp [hν0.ne', hpos.ne']; ring
      linarith
  intro x hx y hy hxy
  rw [eqOn_sharpLimitQmlObj_Icc_right θ K r ε hθ (Ico_subset_Icc_self hx),
    eqOn_sharpLimitQmlObj_Icc_right θ K r ε hθ (Ico_subset_Icc_self hy)]
  exact hg (Ico_subset_Icc_self hx) (Ico_subset_Icc_self hy) hxy

/-- Strict antitonicity of `sharpLimitQmlObj θ K r ε` on `(0, θ]`. -/
theorem strictAntiOn_sharpLimitQmlObj_Ioc {θ K r ε : ℝ}
    (hθ : θ ∈ Ioo 0 (1 / 2)) (hK : 0 < K) (hKr : K < r) (hε : 0 < ε) :
    StrictAntiOn (sharpLimitQmlObj θ K r ε) (Ioc 0 θ) := by
  let B := 1 + K + r + ε
  let β := (1 - θ) * r + K / 2
  have hβ : 0 < β := by dsimp [β]; nlinarith [hθ.2, hK, hKr]
  let g : ℝ → ℝ := fun ν ↦ ν * Real.log B + (1 - ν) * Real.log (B + (-β) / (1 - ν))
  have hcont_g : ContinuousOn g (Icc 0 θ) :=
    ((continuousOn_sharpLimitQmlObj hθ hK hKr hε.le).mono
      (Icc_subset_Icc le_rfl (by linarith [hθ.2]))).congr
      (eqOn_sharpLimitQmlObj_Icc_left θ K r ε hθ).symm
  have hg : StrictAntiOn g (Icc 0 θ) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont_g fun ν hν ↦ by
      rw [interior_Icc] at hν
      have h1ν : 0 < 1 - ν := by linarith [hν.2, hθ.2]
      have hpos : 0 < B * (1 - ν) + (-β) := by
        have : B * (1 - ν) + (-β) = (θ - ν) * r + (1 / 2 - ν) * K + (1 - ν) * (1 + ε) := by
          dsimp [B, β]; ring
        rw [this]; nlinarith [hν.2, hθ.2, hK, hKr, hε]
      have hd : HasDerivAt g (Real.log B - Real.log (B + (-β) / (1 - ν)) -
          β / (B * (1 - ν) + (-β))) ν :=
        (((hasDerivAt_id ν).mul_const (Real.log B)).add
          ((hasDerivAt_perspective_log h1ν hpos).1.comp ν
            ((hasDerivAt_id ν).const_sub 1))).congr_deriv (by simp only [one_mul]; ring)
      rw [hd.deriv]
      set y := B + (-β) / (1 - ν)
      have hy_pos : 0 < y := by
        have : y = (B * (1 - ν) + (-β)) / (1 - ν) := by dsimp [y]; field_simp [h1ν.ne']
        rw [this]; exact div_pos hpos h1ν
      have hy_lt : y < B := by dsimp [y]; rw [neg_div]; linarith [div_pos hβ h1ν]
      have hlt := log_sub_log_lt_div (by dsimp [B]; linarith : 0 < B) hy_pos hy_lt.ne'
      have hrat : (B - y) / y = β / (B * (1 - ν) + (-β)) := by
        dsimp [y]; field_simp [h1ν.ne', hpos.ne']; ring
      linarith
  intro x hx y hy hxy
  rw [eqOn_sharpLimitQmlObj_Icc_left θ K r ε hθ (Ioc_subset_Icc_self hx),
    eqOn_sharpLimitQmlObj_Icc_left θ K r ε hθ (Ioc_subset_Icc_self hy)]
  exact hg (Ioc_subset_Icc_self hx) (Ioc_subset_Icc_self hy) hxy

/-- Strict concavity of `sharpLimitQmlObj θ K r ε` on `[θ, 1 / 2]`. -/
theorem strictConcaveOn_sharpLimitQmlObj_Icc {θ K r ε : ℝ}
    (hθ : θ ∈ Ioo 0 (1 / 2)) (hK : 0 < K) (hKr : K < r) (hε : 0 < ε) :
    StrictConcaveOn ℝ (Icc θ (1 / 2)) (sharpLimitQmlObj θ K r ε) := by
  let B := 1 + K + ε
  let CL := θ * r
  let CR := -K / 2
  have hCL : CL ≠ 0 := (mul_pos hθ.1 (hK.trans hKr)).ne'
  let g : ℝ → ℝ := fun ν ↦ ν * Real.log (B + CL / ν) + (1 - ν) * Real.log (B + CR / (1 - ν))
  let g' : ℝ → ℝ := fun ν ↦ (Real.log (B + CL / ν) - CL / (B * ν + CL)) -
    (Real.log (B + CR / (1 - ν)) - CR / (B * (1 - ν) + CR))
  let U : Set ℝ := {x : ℝ | 0 < x ∧ x < 1 ∧ 0 < B * x + CL ∧ 0 < B * (1 - x) + CR}
  have hU_open : IsOpen U := (isOpen_lt continuous_const continuous_id).inter <|
    (isOpen_lt continuous_id continuous_const).inter <|
    (isOpen_lt continuous_const (by fun_prop : Continuous fun x : ℝ ↦ B * x + CL)).inter
      (isOpen_lt continuous_const (by fun_prop : Continuous fun x : ℝ ↦ B * (1 - x) + CR))
  have hd1_on : ∀ x ∈ U, HasDerivAt g (g' x) x := fun x ⟨hx0, hx1, hpL, hpR⟩ ↦
    ((hasDerivAt_perspective_log hx0 hpL).1.add
      ((hasDerivAt_perspective_log (sub_pos.mpr hx1) hpR).1.comp x
        ((hasDerivAt_id x).const_sub 1))).congr_deriv (by dsimp [g']; ring)
  have hcont_g : ContinuousOn g (Icc θ (1 / 2)) :=
    ((continuousOn_sharpLimitQmlObj hθ hK hKr hε.le).mono
      (Icc_subset_Icc hθ.1.le (by norm_num))).congr (eqOn_sharpLimitQmlObj_Icc_mid θ K r ε hθ).symm
  refine (strictConcaveOn_of_deriv2_neg (convex_Icc _ _) hcont_g fun ν hν ↦ ?_).congr
    (eqOn_sharpLimitQmlObj_Icc_mid θ K r ε hθ).symm
  rw [interior_Icc] at hν
  have hνU : ν ∈ U := ⟨hθ.1.trans hν.1, hν.2.trans (by norm_num),
    by dsimp [B, CL]; nlinarith [hθ.1, hν.1, hK, hKr, hε],
    by have : B * (1 - ν) + CR = (1 - ν) * (1 + ε) + (1 / 2 - ν) * K := by dsimp [B, CR]; ring
       rw [this]; nlinarith [hν.2, hK, hε]⟩
  obtain ⟨hν0, hν1, hpL, hpR⟩ := hνU
  have hd2_g' : HasDerivAt g' (-CL ^ 2 / (ν * (B * ν + CL) ^ 2) -
      CR ^ 2 / ((1 - ν) * (B * (1 - ν) + CR) ^ 2)) ν :=
    ((hasDerivAt_perspective_log hν0 hpL).2.sub
      ((hasDerivAt_perspective_log (sub_pos.mpr hν1) hpR).2.comp ν
        ((hasDerivAt_id ν).const_sub 1))).congr_deriv (by ring)
  have hd2 : HasDerivAt (deriv g) (-CL ^ 2 / (ν * (B * ν + CL) ^ 2) -
      CR ^ 2 / ((1 - ν) * (B * (1 - ν) + CR) ^ 2)) ν :=
    hd2_g'.congr_of_eventuallyEq (Filter.eventually_of_mem
      (hU_open.mem_nhds ⟨hν0, hν1, hpL, hpR⟩) fun x hx ↦ (hd1_on x hx).deriv)
  change deriv (deriv g) ν < 0
  rw [hd2.deriv, neg_div]
  have ht1 : 0 < CL ^ 2 / (ν * (B * ν + CL) ^ 2) :=
    div_pos (sq_pos_of_ne_zero hCL) (mul_pos hν0 (sq_pos_of_pos hpL))
  have ht2 : 0 ≤ CR ^ 2 / ((1 - ν) * (B * (1 - ν) + CR) ^ 2) :=
    div_nonneg (sq_nonneg CR) (mul_nonneg (sub_pos.mpr hν1).le (sq_nonneg _))
  linarith

private lemma min_lt_of_strictConcaveOn_Icc {f : ℝ → ℝ} {a b x : ℝ}
    (hf : StrictConcaveOn ℝ (Icc a b) f) (hx : x ∈ Ioo a b) : min (f a) (f b) < f x := by
  have hab : a < b := hx.1.trans hx.2
  have hba : 0 < b - a := sub_pos.mpr hab
  set t := (x - a) / (b - a)
  have ht0 : 0 < t := div_pos (sub_pos.mpr hx.1) hba
  have ht1 : 0 < 1 - t := sub_pos.mpr ((div_lt_one hba).mpr (sub_lt_sub_right hx.2 a))
  have hcomb : (1 - t) • a + t • b = x := by
    simp only [smul_eq_mul]; dsimp [t]; field_simp [hba.ne']; ring
  have hconc := hf.2 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.ne ht1 ht0 (sub_add_cancel 1 t)
  rw [hcomb] at hconc; simp only [smul_eq_mul] at hconc
  calc min (f a) (f b) = (1 - t) * min (f a) (f b) + t * min (f a) (f b) := by ring
    _ ≤ (1 - t) * f a + t * f b := add_le_add
        (mul_le_mul_of_nonneg_left (min_le_left _ _) ht1.le)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) ht0.le)
    _ < f x := hconc

/-- Exact Jensen-gap decomposition of
`sharpLimitQmlObj θ K r ε (1 / 2) - sharpLimitQmlObj θ K r ε θ` on `1 × 1` matrices. -/
theorem sharpLimitQmlObj_half_sub_theta_eq_jensenGapLogDet {θ K r ε : ℝ}
    (hθ : θ ∈ Ioo 0 (1 / 2)) :
    let A := (1 + K + r + ε) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let B := (1 + K + ε) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let C := (1 + ε) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    sharpLimitQmlObj θ K r ε (1 / 2) - sharpLimitQmlObj θ K r ε θ =
      (1 / 2 : ℝ) * jensenGapLogDet B A (2 * θ) -
        (1 - θ) * jensenGapLogDet B C (1 / (2 * (1 - θ))) := by
  dsimp only
  have h1θ : 1 - θ ≠ 0 := by linarith [hθ.2]
  have hL_half : sharpLimitLeft θ K r (1 / 2) =
      (θ * (1 + K + r) + (1 / 2 - θ) * (1 + K)) / (1 / 2) := by
    rw [sharpLimitLeft_def]; split_ifs with h1 h2
    · exfalso; linarith [hθ.2]
    · rfl
    · exfalso; linarith
  have hR_half : sharpLimitRight θ K r (1 / 2) = 1 := by
    rw [sharpLimitRight_def]; split_ifs with h1 h2
    · exfalso; linarith [hθ.2]
    · exfalso; linarith
    · rfl
  have hL_theta : sharpLimitLeft θ K r θ = 1 + K + r := by simp [sharpLimitLeft_def]
  have hR_theta : sharpLimitRight θ K r θ = ((1 / 2 - θ) * (1 + K) + (1 - 1 / 2)) / (1 - θ) := by
    rw [sharpLimitRight_def]; split_ifs with h1 h2
    · exfalso; exact lt_irrefl θ h1
    · rfl
    · exfalso; exact h2 hθ.2
  rw [sharpLimitQmlObj_def, sharpLimitQmlObj_def, jensenGapLogDet_def, jensenGapLogDet_def,
    hL_half, hR_half, hL_theta, hR_theta]
  simp only [smul_smul, ← add_smul, Matrix.det_fin_one, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one]
  have harg1 : (θ * (1 + K + r) + (1 / 2 - θ) * (1 + K)) / (1 / 2) + ε =
      (1 - 2 * θ) * (1 + K + ε) + 2 * θ * (1 + K + r + ε) := by ring
  have harg2 : ((1 / 2 - θ) * (1 + K) + (1 - 1 / 2)) / (1 - θ) + ε =
      (1 - 1 / (2 * (1 - θ))) * (1 + K + ε) + 1 / (2 * (1 - θ)) * (1 + ε) := by
    field_simp [h1θ]; ring
  rw [harg1, harg2]; field_simp [h1θ]; ring

/-- Energy gap `sharpLimitQmlObj θ K r ε (1 / 2) < sharpLimitQmlObj θ K r ε θ` below the
ridge-optimized threshold `1 / (2 √(θ (1 - θ)))`. -/
theorem sharpLimitQmlObj_half_lt_theta {θ K r ε : ℝ}
    (hθ : θ ∈ Ioo 0 (1 / 2)) (hK : 0 < K) (hKr : K < r)
    (hratio : r / K < 1 / (2 * Real.sqrt (θ * (1 - θ)))) (hε : 0 < ε) :
    sharpLimitQmlObj θ K r ε (1 / 2) < sharpLimitQmlObj θ K r ε θ := by
  open scoped Matrix.Norms.Frobenius in
  have hr : 0 < r := hK.trans hKr
  let A := (1 + K + r + ε) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let B := (1 + K + ε) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let C := (1 + ε) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hA : A.PosDef := Matrix.PosDef.one.smul (by linarith)
  have hB : B.PosDef := Matrix.PosDef.one.smul (by linarith)
  have hC : C.PosDef := Matrix.PosDef.one.smul (by linarith)
  have hlam : 2 * θ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have h1θ : 0 < 1 - θ := by linarith [hθ.2]
  have hmu : 1 / (2 * (1 - θ)) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith [hθ.2])⟩
  have hgap_up := jensenGapLogDet_le_of_eigenvalue_bounds hB hA hlam
    (μMin := 1 + K + ε) (by linarith)
    (by rw [(min_and_maxEigenvalue_smul_one _ hB.isHermitian).1])
    (by rw [(min_and_maxEigenvalue_smul_one _ hA.isHermitian).1]; linarith)
  have hgap_lo := jensenGapLogDet_ge_of_eigenvalue_bounds hB hC hmu
    (μMax := 1 + K + ε) (by linarith)
    (by rw [(min_and_maxEigenvalue_smul_one _ hB.isHermitian).2])
    (by rw [(min_and_maxEigenvalue_smul_one _ hC.isHermitian).2]; linarith)
  have hBA : ‖B - A‖ ^ 2 = r ^ 2 := by rw [frobenius_norm_fin1]; simp [B, A]
  have hBC : ‖B - C‖ ^ 2 = K ^ 2 := by rw [frobenius_norm_fin1]; simp [B, C]
  rw [hBA] at hgap_up; rw [hBC] at hgap_lo
  have hdiff_le : sharpLimitQmlObj θ K r ε (1 / 2) - sharpLimitQmlObj θ K r ε θ ≤
      (1 - 2 * θ) / (2 * (1 + K + ε) ^ 2) * (θ * r ^ 2 - K ^ 2 / (4 * (1 - θ))) := by
    rw [sharpLimitQmlObj_half_sub_theta_eq_jensenGapLogDet hθ]
    have hcomb : (1 / 2 : ℝ) * (2 * θ * (1 - 2 * θ) / (2 * (1 + K + ε) ^ 2) * r ^ 2) -
        (1 - θ) * (1 / (2 * (1 - θ)) * (1 - 1 / (2 * (1 - θ))) /
          (2 * (1 + K + ε) ^ 2) * K ^ 2) =
        (1 - 2 * θ) / (2 * (1 + K + ε) ^ 2) * (θ * r ^ 2 - K ^ 2 / (4 * (1 - θ))) := by
      field_simp [h1θ.ne', (by linarith : (1 + K + ε : ℝ) ≠ 0)]; ring
    nlinarith
  have hsq_lt : θ * r ^ 2 < K ^ 2 / (4 * (1 - θ)) := by
    have hrt : 0 < 2 * Real.sqrt (θ * (1 - θ)) :=
      sqrt_theta_one_sub_theta_pos ⟨hθ.1, hθ.2.trans (by norm_num)⟩
    have hmul : 2 * Real.sqrt (θ * (1 - θ)) * r < K := by
      have := (div_lt_div_iff₀ hK hrt).mp hratio; linarith
    have hpow : (2 * Real.sqrt (θ * (1 - θ)) * r) ^ 2 < K ^ 2 :=
      pow_lt_pow_left₀ hmul (by positivity) two_ne_zero
    have hexp : (2 * Real.sqrt (θ * (1 - θ)) * r) ^ 2 = 4 * (θ * (1 - θ)) * r ^ 2 := by
      calc (2 * Real.sqrt (θ * (1 - θ)) * r) ^ 2
          = 4 * Real.sqrt (θ * (1 - θ)) ^ 2 * r ^ 2 := by ring
        _ = 4 * (θ * (1 - θ)) * r ^ 2 := by rw [Real.sq_sqrt (mul_nonneg hθ.1.le h1θ.le)]
    rw [hexp] at hpow
    exact (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have hneg : (1 - 2 * θ) / (2 * (1 + K + ε) ^ 2) * (θ * r ^ 2 - K ^ 2 / (4 * (1 - θ))) < 0 :=
    mul_neg_of_pos_of_neg (div_pos (by linarith [hθ.2]) (by positivity)) (sub_neg.mpr hsq_lt)
  linarith

/-- Below the threshold `r / K < 1 / (2 √(θ (1 - θ)))`, for every ridge `ε > 0`, `1 / 2` is the
unique strict minimizer of `sharpLimitQmlObj θ K r ε` on `(0, 1)`. -/
theorem sharpLimitQmlObj_half_lt_of_ne {θ K r ε ν : ℝ}
    (hθ : θ ∈ Ioo 0 (1 / 2)) (hK : 0 < K) (hKr : K < r)
    (hratio : r / K < 1 / (2 * Real.sqrt (θ * (1 - θ)))) (hε : 0 < ε)
    (hν : ν ∈ Ioo 0 1) (hne : ν ≠ 1 / 2) :
    sharpLimitQmlObj θ K r ε (1 / 2) < sharpLimitQmlObj θ K r ε ν := by
  have hgap := sharpLimitQmlObj_half_lt_theta hθ hK hKr hratio hε
  rcases lt_trichotomy ν (1 / 2) with hlt | rfl | hgt
  · rcases le_or_gt ν θ with hleθ | hgtθ
    · rcases eq_or_lt_of_le hleθ with rfl | hltθ
      · exact hgap
      · exact hgap.trans ((strictAntiOn_sharpLimitQmlObj_Ioc hθ hK hKr hε)
          ⟨hν.1, hltθ.le⟩ ⟨hθ.1, le_rfl⟩ hltθ)
    · have hmin := min_lt_of_strictConcaveOn_Icc
        (strictConcaveOn_sharpLimitQmlObj_Icc hθ hK hKr hε) ⟨hgtθ, hlt⟩
      rwa [min_eq_right hgap.le] at hmin
  · exact absurd rfl hne
  · exact (strictMonoOn_sharpLimitQmlObj_Ico hθ hK hKr hε)
      ⟨le_rfl, by norm_num⟩ ⟨hgt.le, hν.2⟩ hgt

/-! ### 4. Sharp Threshold Parameterization and Benchmark Verification -/

/-- Exactness of the ridge-optimized global threshold: for every `θ ∈ (0, 1 / 2)` and every ratio
`s ∈ (1, 1 / (2 √(θ (1 - θ))))`, `sharpSeries θ 1 s` has unique dominant breakpoint `θ`, fails
dominance at `1 / 2`, achieves `Δ_between(θ) / Δ_within(θ) = s`, and has `1 / 2` as the unique
global minimizer of its limiting QML objective for every `ε > 0`. -/
theorem sharp_threshold_counterexample_for_ratio {θ s : ℝ}
    (hθ : θ ∈ Ioo 0 (1 / 2)) (hs : s ∈ Ioo 1 (1 / (2 * Real.sqrt (θ * (1 - θ))))) :
    IsDominantBreakpoint (sharpSeries θ 1 s) θ ∧
      ¬ IsDominantBreakpoint (sharpSeries θ 1 s) (1 / 2) ∧
      (betweenSeparation (sharpSeries θ 1 s) θ).toReal /
        (withinSeparation (sharpSeries θ 1 s) θ).toReal = s ∧
      ∀ ε > 0, (∀ ν ∈ Ioo 0 1,
          Tendsto (fun n ↦ qmlObj (sharpSeries θ 1 s) ε n ν) atTop
            (𝓝 (sharpLimitQmlObj θ 1 s ε ν))) ∧
        ∀ ν ∈ Ioo 0 1, ν ≠ 1 / 2 →
          sharpLimitQmlObj θ 1 s ε (1 / 2) < sharpLimitQmlObj θ 1 s ε ν :=
  ⟨isDominantBreakpoint_sharpSeries_theta hθ one_pos hs.1,
   not_isDominantBreakpoint_sharpSeries_half hθ one_pos hs.1,
   (between_div_within_sharpSeries_theta hθ one_pos hs.1).trans (div_one s),
   fun _ hε ↦ ⟨fun _ hν ↦ tendsto_qmlObj_sharpSeries hθ one_pos hs.1 hε hν,
     fun _ hν hne ↦ sharpLimitQmlObj_half_lt_of_ne hθ one_pos hs.1
       (by simpa only [div_one] using hs.2) hε hν hne⟩⟩

/-- Concrete verification of the illustrated counterexample parameters
`(θ, K, r, ε) = (3 / 10, 1, 21 / 20, 1 / 10)`. -/
theorem sharpLimitQmlObj_three_tenths_lt :
    (21 / 20 : ℝ) < 1 / (2 * Real.sqrt ((3 / 10 : ℝ) * (1 - 3 / 10))) ∧
      sharpLimitQmlObj (3 / 10) 1 (21 / 20) (1 / 10) (1 / 2) <
        sharpLimitQmlObj (3 / 10) 1 (21 / 20) (1 / 10) (3 / 10) := by
  have hrt_pos : 0 < 2 * Real.sqrt ((3 / 10 : ℝ) * (1 - 3 / 10)) :=
    sqrt_theta_one_sub_theta_pos ⟨by norm_num, by norm_num⟩
  have hratio : (21 / 20 : ℝ) < 1 / (2 * Real.sqrt ((3 / 10 : ℝ) * (1 - 3 / 10))) := by
    rw [lt_div_iff₀ hrt_pos]
    have hsq : ((21 / 20 : ℝ) * (2 * Real.sqrt ((3 / 10 : ℝ) * (1 - 3 / 10)))) ^ 2 < 1 ^ 2 := by
      calc ((21 / 20 : ℝ) * (2 * Real.sqrt ((3 / 10 : ℝ) * (1 - 3 / 10)))) ^ 2
          = (441 / 100 : ℝ) * Real.sqrt (21 / 100 : ℝ) ^ 2 := by norm_num; ring
        _ = (441 / 100 : ℝ) * (21 / 100) := by rw [Real.sq_sqrt (by norm_num)]
        _ < 1 ^ 2 := by norm_num
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq
  exact ⟨hratio, sharpLimitQmlObj_half_lt_theta ⟨by norm_num, by norm_num⟩
    one_pos (by norm_num) (by simpa only [div_one] using hratio) (by norm_num)⟩

/-! ### 5. Ridge Threshold Equality Counterexamples and Finite-SNR Witness -/

private lemma two_mul_sqrt_one_fifth :
    2 * Real.sqrt ((1 / 5 : ℝ) * (1 - 1 / 5)) = 4 / 5 := by
  have h : (1 / 5 : ℝ) * (1 - 1 / 5) = (2 / 5 : ℝ) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]; norm_num

/-- `sharpSeries (1 / 5) 1 2` satisfies Assumption `(A3*)` (`HasOptWeakSignalSep`) at
`θ = 1 / 5`. -/
theorem hasOptWeakSignalSep_counterexample_series :
    HasOptWeakSignalSep (sharpSeries (1 / 5) 1 2) (1 / 5) :=
  hasOptWeakSignalSep_sharpSeries_theta ⟨by norm_num, by norm_num⟩ one_pos one_lt_two

/-- `sharpSeries (1 / 5) 1 2` satisfies Assumption `(A4*)` (`HasOptAposterioriSignalSep`) at
`θ = 1 / 5`. -/
theorem hasOptAposterioriSignalSep_counterexample_series :
    HasOptAposterioriSignalSep (sharpSeries (1 / 5) 1 2) (1 / 5) := by
  have hθ : (1 / 5 : ℝ) ∈ Ioo 0 (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [hasOptAposterioriSignalSep_def, withinSeparation_sharpSeries_theta hθ one_pos one_lt_two,
    betweenSeparation_sharpSeries_theta hθ one_pos one_lt_two, two_mul_sqrt_one_fifth]
  norm_cast; norm_num

/-- Counterexample to the weak inequality in the `(A3*) → (A3)` ridge calibration display:
at `θ = 1 / 5`, `sharpSeries (1 / 5) 1 2` satisfies `(A1)`, `(PD)`, and `(A3*)`, while choosing
`ε` equal to the displayed threshold (`ε = 2`) violates the strict inequality of `(A3)`. -/
theorem not_hasWeakSignalSep_at_ridge_threshold :
    let y₀ := sharpSeries (1 / 5) 1 2
    let θ₀ : ℝ := 1 / 5
    ¬ HasWeakSignalSep y₀ θ₀ (max 0
      (((spectralCeiling y₀ θ₀).toReal * (withinSeparation y₀ θ₀).toReal -
        (spectralFloor y₀ θ₀).toReal * (betweenSeparation y₀ θ₀).toReal) /
        ((betweenSeparation y₀ θ₀).toReal - (withinSeparation y₀ θ₀).toReal))) := by
  dsimp only
  have hθ : (1 / 5 : ℝ) ∈ Ioo 0 (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [hasWeakSignalSep_def, spectralCeiling_sharpSeries_theta hθ one_pos one_lt_two,
    spectralFloor_sharpSeries_theta hθ one_pos one_lt_two,
    withinSeparation_sharpSeries_theta hθ one_pos one_lt_two,
    betweenSeparation_sharpSeries_theta hθ one_pos one_lt_two]
  simp only [EReal.toReal_coe, EReal.toReal_one]
  have hm : max (0 : ℝ) (((1 + 1 + 2) * 1 - 1 * 2) / (2 - 1)) = 2 := by norm_num
  rw [hm, ← EReal.coe_one]; norm_cast

/-- Counterexample to the weak inequality in the `(A4*) → (A4)` ridge calibration display:
at `θ = 1 / 5`, `sharpSeries (1 / 5) 1 2` satisfies `(A1)`, `(PD)`, and `(A4*)`, while choosing
`ε` equal to the displayed threshold (`ε = 4`) violates the strict inequality of `(A4)`. -/
theorem not_hasAposterioriSignalSep_at_ridge_threshold :
    let y₀ := sharpSeries (1 / 5) 1 2
    let θ₀ : ℝ := 1 / 5
    ¬ HasAposterioriSignalSep y₀ θ₀ (max 0
      (((spectralCeiling y₀ θ₀).toReal * (withinSeparation y₀ θ₀).toReal -
        (2 * Real.sqrt (θ₀ * (1 - θ₀))) *
          (spectralFloor y₀ θ₀).toReal * (betweenSeparation y₀ θ₀).toReal) /
        ((2 * Real.sqrt (θ₀ * (1 - θ₀))) *
          (betweenSeparation y₀ θ₀).toReal - (withinSeparation y₀ θ₀).toReal))) := by
  dsimp only
  have hθ : (1 / 5 : ℝ) ∈ Ioo 0 (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [hasAposterioriSignalSep_def, spectralCeiling_sharpSeries_theta hθ one_pos one_lt_two,
    spectralFloor_sharpSeries_theta hθ one_pos one_lt_two,
    withinSeparation_sharpSeries_theta hθ one_pos one_lt_two,
    betweenSeparation_sharpSeries_theta hθ one_pos one_lt_two, two_mul_sqrt_one_fifth]
  simp only [EReal.toReal_coe, EReal.toReal_one]
  have hm : max (0 : ℝ) (((1 + 1 + 2) * 1 - 4 / 5 * 1 * 2) / (4 / 5 * 2 - 1)) = 4 := by norm_num
  rw [hm, ← EReal.coe_one]; norm_cast; norm_num

/-- Genuine non-SLLN finite-SNR witness: at `(θ, K, r, ε) = (1 / 5, 1, 2, 5)`,
`sharpSeries (1 / 5) 1 2` satisfies `(A1)`, `(PD)`, `(A3)`, and `(A4)` with positive
within-regime fluctuation `Δ_within = 1`, and therefore fails the regimewise SLLN `(A2)` for every
pair of candidate covariance matrices. -/
theorem finite_snr_witness_sharpSeries :
    let y₀ := sharpSeries (1 / 5) 1 2
    HasBoundedSecondMoment y₀ (1 / 5) ∧
      HasPosDefSecondMoment y₀ (1 / 5) ∧
      HasWeakSignalSep y₀ (1 / 5) 5 ∧
      HasAposterioriSignalSep y₀ (1 / 5) 5 ∧
      withinSeparation y₀ (1 / 5) = 1 ∧
      ∀ SigmaLe SigmaGt : Matrix (Fin 1) (Fin 1) ℝ,
        ¬ HasRegimeSLLN y₀ (1 / 5) SigmaLe SigmaGt := by
  dsimp only
  have hθ : (1 / 5 : ℝ) ∈ Ioo 0 (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hθ1 : (1 / 5 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hM := hasBoundedSecondMoment_sharpSeries hθ one_pos one_lt_two
  have hPD := hasPosDefSecondMoment_sharpSeries hθ one_pos one_lt_two
  have hW := withinSeparation_sharpSeries_theta hθ one_pos one_lt_two
  have hA4 : HasAposterioriSignalSep (sharpSeries (1 / 5) 1 2) (1 / 5) 5 := by
    refine hasAposterioriSignalSep_of_hasOptAposterioriSignalSep_of_lt _ hθ1 hM
      hasOptAposterioriSignalSep_counterexample_series ?_
    rw [spectralCeiling_sharpSeries_theta hθ one_pos one_lt_two,
      spectralFloor_sharpSeries_theta hθ one_pos one_lt_two, hW,
      betweenSeparation_sharpSeries_theta hθ one_pos one_lt_two, two_mul_sqrt_one_fifth]
    simp only [EReal.toReal_coe, EReal.toReal_one]; norm_num
  refine ⟨hM, hPD, hasWeakSignalSep_of_hasAposterioriSignalSep _ (by norm_num) hA4, hA4,
    by simpa using hW, fun SigmaLe SigmaGt hSLLN ↦ ?_⟩
  have h0 := withinSeparation_eq_zero_of_hasRegimeSLLN _ hθ1 hSLLN
  rw [hW] at h0; norm_cast at h0

end Papers.arxiv_2609_12271
