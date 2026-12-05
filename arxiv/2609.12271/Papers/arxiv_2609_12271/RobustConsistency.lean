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

public import Papers.arxiv_2609_12271.LogDetGap
public import Papers.arxiv_2609_12271.Sharpness
public import Papers.arxiv_2609_12271.WindowStability

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Robust QML Breakpoint Consistency Under Finite Signal-to-Noise Ratio

Pathwise consistency of ridge-regularized and positive-definite quasi-maximum-likelihood (QML)
breakpoint estimators without any regimewise law of large numbers under standard Lean axioms,
following Section 2, Subsection 2.6, and Subsection 4.2 of Hubeyb Gurdogan and Georg Menz, *A Sharp
Signal-to-Noise Threshold for Quasi-Maximum Likelihood Breakpoint Estimation* (`arXiv:2609.12271`).

## Main declarations

- `rightCuspContrast`, `rightCuspContrast_def`, `leftCuspContrast`, `leftCuspContrast_def`,
  `rightCuspContrast_self`, `leftCuspContrast_self`, `leftCuspContrast_eq_rightCuspContrast_one_sub`
- `geometricSnrFactor_at_half`, `one_le_geometricSnrFactor`, `one_lt_geometricSnrFactor_iff`,
  `tendsto_geometricSnrFactor_zero_right`, `tendsto_geometricSnrFactor_one_left`
- `qmlFloorRemainder`, `qmlFloorRemainder_def`, `qmlObj_sub_eq_two_jensenGap_right`,
  `qmlObj_sub_eq_two_jensenGap_left`, `tendsto_qmlFloorRemainder_zero`,
  `eventually_abs_qmlObj_sub_le`, `liminf_qmlObj_sub_ge_rightCuspContrast`,
  `liminf_qmlObj_sub_ge_leftCuspContrast`
- `liminf_qmlObj_sub_local_explicit`, `exists_local_cusp_qmlObj_of_hasWeakSignalSep`
- `liminf_qmlObj_sub_global_explicit`, `exists_global_cusp_qmlObj_of_hasAposterioriSignalSep`,
  `tendsto_trimmed_qml_of_hasAposterioriSignalSep`, `tendsto_trimmed_qml_zero_ridge`,
  `liminf_qmlObj_sub_at_one_ge`, `liminf_qmlObj_sub_at_zero_ge`,
  `tendsto_untrimmed_qml_of_hasAposterioriSignalSep`
- `tendsto_untrimmed_qml_sharpSeries_finite_snr`,
  `exists_consistent_untrimmed_qml_sharpSeries_without_slln`

## Source correspondence

`main.tex` (`arXiv:2609.12271`):
`thm:QML-robust`, `equ:minimizer_a4`, `subsec:heuristic-eps`, `equ:curcial_estimate_robust_QML`,
`rem:centering_bias`, `sec:proof_consistency_finite_signal_to_noise`,
`equ:decomp_empirical_second_moments`, `eq:two-gap`, `eq:two-gap-remainder`, `eq:block_sandwich`,
`eq:remainder_vanishes`, `eq:jn-lower-pre`, `eq:two-gap-left`, `eq:const_local`,
`eq:normalized_A4`, `eq:const_global`, `eq:grid_true_split_theta`, `eq:two-gap-endpoint`,
`eq:endpoint_block_convergence`, `eq:endpoint_positive_gap`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2609_12271

/-! ### 1. Heuristic Cusp Contrasts and Centering Bias -/

/-- Right-of-break normalized signal-minus-noise cusp contrast
`(θ / ν) * S - ((1 - ν) / (1 - θ)) * W`. -/
def rightCuspContrast (θ S W ν : ℝ) : ℝ := (θ / ν) * S - ((1 - ν) / (1 - θ)) * W

theorem rightCuspContrast_def (θ S W ν : ℝ) :
    rightCuspContrast θ S W ν = (θ / ν) * S - ((1 - ν) / (1 - θ)) * W := by rfl

/-- Left-of-break normalized signal-minus-noise cusp contrast
`((1 - θ) / (1 - ν)) * S - (ν / θ) * W`. -/
def leftCuspContrast (θ S W ν : ℝ) : ℝ := ((1 - θ) / (1 - ν)) * S - (ν / θ) * W

theorem leftCuspContrast_def (θ S W ν : ℝ) :
    leftCuspContrast θ S W ν = ((1 - θ) / (1 - ν)) * S - (ν / θ) * W := by rfl

/-- At `ν = θ ∈ (0, 1)`, `rightCuspContrast θ S W θ` equals `S - W`. -/
theorem rightCuspContrast_self {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (S W : ℝ) :
    rightCuspContrast θ S W θ = S - W := by
  rw [rightCuspContrast_def, div_self hθ.1.ne', div_self (sub_pos.mpr hθ.2).ne', one_mul, one_mul]

/-- At `ν = θ ∈ (0, 1)`, `leftCuspContrast θ S W θ` equals `S - W`. -/
theorem leftCuspContrast_self {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (S W : ℝ) :
    leftCuspContrast θ S W θ = S - W := by
  rw [leftCuspContrast_def, div_self (sub_pos.mpr hθ.2).ne', div_self hθ.1.ne', one_mul, one_mul]

/-- Reflection identity relating `leftCuspContrast` at `(θ, ν)` to `rightCuspContrast` at
`(1 - θ, 1 - ν)`. -/
theorem leftCuspContrast_eq_rightCuspContrast_one_sub (θ S W ν : ℝ) :
    leftCuspContrast θ S W ν = rightCuspContrast (1 - θ) S W (1 - ν) := by
  simp only [leftCuspContrast_def, rightCuspContrast_def, sub_sub_cancel]

/-- At a balanced split `θ = 1 / 2`, the geometric signal-to-noise threshold factor equals `1`. -/
theorem geometricSnrFactor_at_half :
    1 / (2 * Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2))) = 1 := by
  rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- On `(0, 1)`, the geometric signal-to-noise threshold factor is at least `1`. -/
theorem one_le_geometricSnrFactor {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    1 ≤ 1 / (2 * Real.sqrt (θ * (1 - θ))) := by
  rw [le_div_iff₀ (sqrt_theta_one_sub_theta_pos hθ), one_mul]
  exact sqrt_theta_one_sub_theta_le_one θ

/-- On `(0, 1)`, the geometric signal-to-noise threshold factor strictly exceeds `1` if and only if
`θ ≠ 1 / 2`. -/
theorem one_lt_geometricSnrFactor_iff {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    1 < 1 / (2 * Real.sqrt (θ * (1 - θ))) ↔ θ ≠ 1 / 2 := by
  rw [lt_div_iff₀ (sqrt_theta_one_sub_theta_pos hθ), one_mul]
  have hsq_id : (2 * Real.sqrt (θ * (1 - θ))) ^ 2 = 1 - (2 * θ - 1) ^ 2 := by
    nlinarith [Real.sq_sqrt (mul_nonneg hθ.1.le (sub_nonneg.mpr hθ.2.le))]
  refine ⟨fun hlt h ↦ ?_, fun hne ↦ ?_⟩
  · subst h
    have h1 : 2 * Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 := by
      rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    linarith
  · have hpos : 0 < (2 * θ - 1) ^ 2 := sq_pos_of_ne_zero fun h0 ↦ hne (by linarith)
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by linarith [hsq_id])

/-- As `θ ↓ 0`, the geometric signal-to-noise threshold factor `1 / (2 √(θ (1 - θ)))` diverges to
`+∞`. -/
theorem tendsto_geometricSnrFactor_zero_right :
    Filter.Tendsto (fun θ : ℝ ↦ 1 / (2 * Real.sqrt (θ * (1 - θ))))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  refine Filter.tendsto_atTop.mpr fun B ↦ ?_
  set M := max B 1
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right B 1)
  have hBM : B ≤ M := le_max_left B 1
  have hδ : 0 < min (1 / 2 : ℝ) (1 / (8 * M ^ 2)) := lt_min (by norm_num) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hδ] with θ hθ
  have hθ1 : θ ∈ Set.Ioo 0 1 := ⟨hθ.1, hθ.2.trans_le ((min_le_left _ _).trans (by norm_num))⟩
  refine hBM.trans ((le_div_iff₀ (sqrt_theta_one_sub_theta_pos hθ1)).mpr ?_)
  have hprod : θ * (1 - θ) ≤ 1 / (8 * M ^ 2) := by
    nlinarith [hθ.2.le.trans (min_le_right (1 / 2 : ℝ) (1 / (8 * M ^ 2))), hθ1.1, hθ1.2]
  have h1 : (M * (2 * Real.sqrt (θ * (1 - θ)))) ^ 2 = 4 * M ^ 2 * (θ * (1 - θ)) := by
    rw [show (M * (2 * Real.sqrt (θ * (1 - θ)))) ^ 2 =
      4 * M ^ 2 * Real.sqrt (θ * (1 - θ)) ^ 2 by ring,
      Real.sq_sqrt (mul_nonneg hθ1.1.le (sub_nonneg.mpr hθ1.2.le))]
  have h2 : 4 * M ^ 2 * (1 / (8 * M ^ 2)) = 1 / 2 := by field_simp [hM.ne']; norm_num
  have hsq : (M * (2 * Real.sqrt (θ * (1 - θ)))) ^ 2 ≤ 1 ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hprod (show 0 ≤ 4 * M ^ 2 by positivity)]
  exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one hsq

/-- As `θ ↑ 1`, the geometric signal-to-noise threshold factor `1 / (2 √(θ (1 - θ)))` diverges to
`+∞`. -/
theorem tendsto_geometricSnrFactor_one_left :
    Filter.Tendsto (fun θ : ℝ ↦ 1 / (2 * Real.sqrt (θ * (1 - θ))))
      (nhdsWithin 1 (Set.Iio 1)) Filter.atTop := by
  have hid : Filter.Tendsto (fun θ : ℝ ↦ θ) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
    nhdsWithin_le_nhds
  have hsub : Filter.Tendsto (fun θ : ℝ ↦ 1 - θ)
      (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hid
    · filter_upwards [self_mem_nhdsWithin] with θ (hθ : θ < 1)
      exact sub_pos.mpr hθ
  refine (tendsto_geometricSnrFactor_zero_right.comp hsub).congr fun θ ↦ ?_
  simp only [Function.comp_apply, sub_sub_cancel, mul_comm (1 - θ) θ]

/-! ### 2. Two-Gap Decomposition and Fixed-Candidate Lower Bounds -/

section RobustSection

variable {q : ℕ} (y : ∀ n : ℕ, Fin n → Fin q → ℝ)

/-- Floor-weight remainder in the finite-sample two-gap decomposition of
`qmlObj y ε n ν - qmlObj y ε n θ`. -/
def qmlFloorRemainder (ε : ℝ) (n : ℕ) (θ ν : ℝ) : ℝ :=
  (ν - (Nat.floor (ν * (n : ℝ)) : ℝ) / (n : ℝ)) *
      (Real.log (empSecondMoment y n 0 ν + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det -
        Real.log (empSecondMoment y n ν 1 + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det) -
    (θ - (Nat.floor (θ * (n : ℝ)) : ℝ) / (n : ℝ)) *
      (Real.log (empSecondMoment y n 0 θ + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det -
        Real.log (empSecondMoment y n θ 1 + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det)

theorem qmlFloorRemainder_def (ε : ℝ) (n : ℕ) (θ ν : ℝ) :
    qmlFloorRemainder y ε n θ ν =
      (ν - (Nat.floor (ν * (n : ℝ)) : ℝ) / (n : ℝ)) *
          (Real.log (empSecondMoment y n 0 ν + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det -
            Real.log (empSecondMoment y n ν 1 + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det) -
        (θ - (Nat.floor (θ * (n : ℝ)) : ℝ) / (n : ℝ)) *
          (Real.log (empSecondMoment y n 0 θ + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det -
            Real.log (empSecondMoment y n θ 1 + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det) := by rfl

private lemma empSecondMoment_add_ridge_union (ε : ℝ) {n : ℕ} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hc1 : c ≤ 1)
    (hk1 : Nat.floor (a * (n : ℝ)) < Nat.floor (b * (n : ℝ)))
    (hk2 : Nat.floor (b * (n : ℝ)) < Nat.floor (c * (n : ℝ))) :
    let ka : ℝ := (Nat.floor (a * (n : ℝ)) : ℝ); let kb : ℝ := (Nat.floor (b * (n : ℝ)) : ℝ)
    let kc : ℝ := (Nat.floor (c * (n : ℝ)) : ℝ); let t := (kc - kb) / (kc - ka)
    (1 - t) • (empSecondMoment y n a b + ε • (1 : Matrix (Fin q) (Fin q) ℝ)) +
      t • (empSecondMoment y n b c + ε • (1 : Matrix (Fin q) (Fin q) ℝ)) =
      empSecondMoment y n a c + ε • (1 : Matrix (Fin q) (Fin q) ℝ) := by
  dsimp only
  have hcab := card_macroBlock (n := n) (a := a) (b := b) (hbc.trans hc1)
  have hcbc := card_macroBlock (n := n) (a := b) (b := c) hc1
  have hu := empSecondMoment_union y n hab hbc
    (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
  rw [hcab, hcbc, Nat.cast_sub hk1.le, Nat.cast_sub hk2.le] at hu
  set ka : ℝ := (Nat.floor (a * (n : ℝ)) : ℝ); set kb : ℝ := (Nat.floor (b * (n : ℝ)) : ℝ)
  set kc : ℝ := (Nat.floor (c * (n : ℝ)) : ℝ)
  have hca0 : kc - ka ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Nat.cast_lt.mpr (hk1.trans hk2)))
  have h1t : 1 - (kc - kb) / (kc - ka) = (kb - ka) / (kc - ka) := by field_simp [hca0]; ring
  have hsum : (kb - ka) + (kc - kb) = kc - ka := by ring
  have hw : (kb - ka) / (kc - ka) + (kc - kb) / (kc - ka) = 1 := by field_simp [hca0]; ring
  rw [hsum] at hu; rw [h1t, smul_add, smul_add, add_add_add_comm, ← hu, ← add_smul, hw, one_smul]

private lemma empSecondMoment_add_ridge_union_swap (ε : ℝ) {n : ℕ} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hc1 : c ≤ 1)
    (hk1 : Nat.floor (a * (n : ℝ)) < Nat.floor (b * (n : ℝ)))
    (hk2 : Nat.floor (b * (n : ℝ)) < Nat.floor (c * (n : ℝ))) :
    let ka : ℝ := (Nat.floor (a * (n : ℝ)) : ℝ); let kb : ℝ := (Nat.floor (b * (n : ℝ)) : ℝ)
    let kc : ℝ := (Nat.floor (c * (n : ℝ)) : ℝ); let t := (kb - ka) / (kc - ka)
    (1 - t) • (empSecondMoment y n b c + ε • (1 : Matrix (Fin q) (Fin q) ℝ)) +
      t • (empSecondMoment y n a b + ε • (1 : Matrix (Fin q) (Fin q) ℝ)) =
      empSecondMoment y n a c + ε • (1 : Matrix (Fin q) (Fin q) ℝ) := by
  dsimp only
  have hu := empSecondMoment_add_ridge_union y ε hab hbc hc1 hk1 hk2; dsimp only at hu
  set ka : ℝ := (Nat.floor (a * (n : ℝ)) : ℝ); set kb : ℝ := (Nat.floor (b * (n : ℝ)) : ℝ)
  set kc : ℝ := (Nat.floor (c * (n : ℝ)) : ℝ)
  have hca0 : kc - ka ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Nat.cast_lt.mpr (hk1.trans hk2)))
  have h1t : 1 - (kb - ka) / (kc - ka) = (kc - kb) / (kc - ka) := by field_simp [hca0]; ring
  have h1t' : 1 - (kc - kb) / (kc - ka) = (kb - ka) / (kc - ka) := by field_simp [hca0]; ring
  rw [h1t'] at hu; rw [h1t, add_comm, hu]

/-- Exact finite-sample right-of-break two-gap identity for `qmlObj y ε n ν - qmlObj y ε n θ`
whenever `0 < ⌊θ n⌋ < ⌊ν n⌋ < n`. -/
theorem qmlObj_sub_eq_two_jensenGap_right (ε : ℝ) {n : ℕ} {θ ν : ℝ}
    (h0θ : 0 ≤ θ) (hθν : θ ≤ ν) (hν1 : ν ≤ 1) (hk0 : 0 < Nat.floor (θ * (n : ℝ)))
    (hk1 : Nat.floor (θ * (n : ℝ)) < Nat.floor (ν * (n : ℝ))) (hk2 : Nat.floor (ν * (n : ℝ)) < n) :
    let kθ : ℝ := (Nat.floor (θ * (n : ℝ)) : ℝ); let kν : ℝ := (Nat.floor (ν * (n : ℝ)) : ℝ)
    let A := empSecondMoment y n 0 θ + ε • (1 : Matrix (Fin q) (Fin q) ℝ)
    let B := empSecondMoment y n θ ν + ε • (1 : Matrix (Fin q) (Fin q) ℝ)
    let C := empSecondMoment y n ν 1 + ε • (1 : Matrix (Fin q) (Fin q) ℝ)
    let lam1 := (kν - kθ) / kν; let lam2 := ((n : ℝ) - kν) / ((n : ℝ) - kθ)
    qmlObj y ε n ν - qmlObj y ε n θ = (kν / (n : ℝ)) * jensenGapLogDet A B lam1 -
      (((n : ℝ) - kθ) / (n : ℝ)) * jensenGapLogDet B C lam2 + qmlFloorRemainder y ε n θ ν := by
  dsimp only
  have hAB := empSecondMoment_add_ridge_union y ε h0θ hθν hν1 (by simpa using hk0) hk1
  have hBC := empSecondMoment_add_ridge_union y ε hθν hν1 le_rfl hk1 (by simpa using hk2)
  simp only [zero_mul, Nat.floor_zero, Nat.cast_zero, sub_zero, one_mul, Nat.floor_natCast]
    at hAB hBC
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkν0 : (Nat.floor (ν * (n : ℝ)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnkθ0 : (n : ℝ) - (Nat.floor (θ * (n : ℝ)) : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Nat.cast_lt.mpr (hk1.trans hk2)))
  rw [jensenGapLogDet_def, jensenGapLogDet_def, hAB, hBC, qmlObj_def, qmlObj_def,
    qmlFloorRemainder_def]
  set X : ℝ := (Nat.floor (θ * (n : ℝ)) : ℝ); set Y : ℝ := (Nat.floor (ν * (n : ℝ)) : ℝ)
  field_simp [hn0, hkν0, hnkθ0]; ring

/-- Exact finite-sample left-of-break two-gap identity for `qmlObj y ε n ν - qmlObj y ε n θ`
whenever `0 < ⌊ν n⌋ < ⌊θ n⌋ < n`. -/
theorem qmlObj_sub_eq_two_jensenGap_left (ε : ℝ) {n : ℕ} {θ ν : ℝ}
    (h0ν : 0 ≤ ν) (hνθ : ν ≤ θ) (hθ1 : θ ≤ 1) (hk0 : 0 < Nat.floor (ν * (n : ℝ)))
    (hk1 : Nat.floor (ν * (n : ℝ)) < Nat.floor (θ * (n : ℝ))) (hk2 : Nat.floor (θ * (n : ℝ)) < n) :
    let kν : ℝ := (Nat.floor (ν * (n : ℝ)) : ℝ); let kθ : ℝ := (Nat.floor (θ * (n : ℝ)) : ℝ)
    let A' := empSecondMoment y n 0 ν + ε • (1 : Matrix (Fin q) (Fin q) ℝ)
    let B' := empSecondMoment y n ν θ + ε • (1 : Matrix (Fin q) (Fin q) ℝ)
    let C' := empSecondMoment y n θ 1 + ε • (1 : Matrix (Fin q) (Fin q) ℝ)
    let mu1 := ((n : ℝ) - kθ) / ((n : ℝ) - kν); let mu2 := kν / kθ
    qmlObj y ε n ν - qmlObj y ε n θ = (((n : ℝ) - kν) / (n : ℝ)) * jensenGapLogDet B' C' mu1 -
      (kθ / (n : ℝ)) * jensenGapLogDet B' A' mu2 + qmlFloorRemainder y ε n θ ν := by
  dsimp only
  have hBC := empSecondMoment_add_ridge_union y ε hνθ hθ1 le_rfl hk1 (by simpa using hk2)
  have hBA := empSecondMoment_add_ridge_union_swap y ε h0ν hνθ hθ1 (by simpa using hk0) hk1
  simp only [zero_mul, Nat.floor_zero, Nat.cast_zero, sub_zero, one_mul, Nat.floor_natCast]
    at hBC hBA
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkθ0 : (Nat.floor (θ * (n : ℝ)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnkν0 : (n : ℝ) - (Nat.floor (ν * (n : ℝ)) : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Nat.cast_lt.mpr (hk1.trans hk2)))
  rw [jensenGapLogDet_def, jensenGapLogDet_def, hBC, hBA, qmlObj_def, qmlObj_def,
    qmlFloorRemainder_def]
  set X : ℝ := (Nat.floor (ν * (n : ℝ)) : ℝ); set Y : ℝ := (Nat.floor (θ * (n : ℝ)) : ℝ)
  field_simp [hn0, hkθ0, hnkν0]; ring

private lemma eventually_log_det_zero_one_abs_le [NeZero q] {θ ε u : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hM : HasBoundedSecondMoment y θ) (hW : withinSeparation y θ < ⊤)
    (hε : 0 ≤ ε) (hreg : 0 < ε ∨ HasPosDefSecondMoment y θ) (hu : u ∈ Set.Ioo 0 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      |Real.log (empSecondMoment y n 0 u + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det| ≤ C ∧
        |Real.log (empSecondMoment y n u 1 + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det| ≤ C := by
  have hmε := pos_toReal_floor_add_ridge y hθ hM hε hreg
  refine ⟨(q : ℝ) * max
    |Real.log (2 * ((spectralCeiling y θ).toReal + (withinSeparation y θ).toReal + ε))|
    |Real.log (((spectralFloor y θ).toReal + ε) / 2)|,
    mul_nonneg (Nat.cast_nonneg q) (le_trans (abs_nonneg _) (le_max_left _ _)), ?_⟩
  filter_upwards [eventually_ridge_sandwich_zero_and_one y hθ hM hW hε hreg hu] with n hbar
  exact ⟨(posDef_and_log_det_abs_le_of_eig_sandwich
      (posSemidef_empSecondMoment y n 0 u) (half_pos hmε) hbar.1.1 hbar.1.2.le).2.2,
    (posDef_and_log_det_abs_le_of_eig_sandwich
      (posSemidef_empSecondMoment y n u 1) (half_pos hmε) hbar.2.1 hbar.2.2.le).2.2⟩

private lemma tendsto_floor_err_mul_log_det_diff_zero [NeZero q] {θ ε u : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hM : HasBoundedSecondMoment y θ) (hW : withinSeparation y θ < ⊤)
    (hε : 0 ≤ ε) (hreg : 0 < ε ∨ HasPosDefSecondMoment y θ) (hu : u ∈ Set.Ioo 0 1) :
    Filter.Tendsto (fun n : ℕ ↦ (u - (Nat.floor (u * (n : ℝ)) : ℝ) / (n : ℝ)) *
      (Real.log (empSecondMoment y n 0 u + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det -
        Real.log (empSecondMoment y n u 1 + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det))
      Filter.atTop (nhds 0) := by
  obtain ⟨C, _, hC⟩ := eventually_log_det_zero_one_abs_le y hθ hM hW hε hreg hu
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have herr : Filter.Tendsto (fun n : ℕ ↦ |u - (Nat.floor (u * (n : ℝ)) : ℝ) / (n : ℝ)| * (2 * C))
      Filter.atTop (nhds 0) := by
    simpa using (((tendsto_const_nhds (x := u)).sub (tendsto_floor_mul_div hu.1.le)).abs).mul_const
      (2 * C)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ herr
  filter_upwards [hC] with n hn; rw [sub_zero, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hn.1, hn.2])) (abs_nonneg _)

/-- For every fixed `ν ∈ (0, 1)`, the floor-weight remainder `qmlFloorRemainder y ε n θ ν`
converges to `0` as `n → ∞`. -/
theorem tendsto_qmlFloorRemainder_zero [NeZero q] {θ ε ν : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hM : HasBoundedSecondMoment y θ) (hW : withinSeparation y θ < ⊤)
    (hε : 0 ≤ ε) (hreg : 0 < ε ∨ HasPosDefSecondMoment y θ) (hν : ν ∈ Set.Ioo 0 1) :
    Filter.Tendsto (fun n ↦ qmlFloorRemainder y ε n θ ν) Filter.atTop (nhds 0) := by
  simpa only [qmlFloorRemainder_def, sub_zero] using
    (tendsto_floor_err_mul_log_det_diff_zero y hθ hM hW hε hreg hν).sub
      (tendsto_floor_err_mul_log_det_diff_zero y hθ hM hW hε hreg hθ)

/-- Eventual uniform bound on `|qmlObj y ε n ν - qmlObj y ε n θ|` for any fixed `ν ∈ (0, 1)`. -/
theorem eventually_abs_qmlObj_sub_le [NeZero q] {θ ε ν : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hM : HasBoundedSecondMoment y θ) (hW : withinSeparation y θ < ⊤)
    (hε : 0 ≤ ε) (hreg : 0 < ε ∨ HasPosDefSecondMoment y θ) (hν : ν ∈ Set.Ioo 0 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in Filter.atTop, |qmlObj y ε n ν - qmlObj y ε n θ| ≤ B := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := eventually_log_det_zero_one_abs_le y hθ hM hW hε hreg hν
  obtain ⟨C₂, hC₂0, hC₂⟩ := eventually_log_det_zero_one_abs_le y hθ hM hW hε hreg hθ
  refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, ?_⟩
  filter_upwards [hC₁, hC₂] with n hn₁ hn₂
  have hq : ∀ {u B₀ : ℝ} (hu : u ∈ Set.Ioo 0 1),
      |Real.log (empSecondMoment y n 0 u + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det| ≤ B₀ →
      |Real.log (empSecondMoment y n u 1 + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).det| ≤ B₀ →
      |qmlObj y ε n u| ≤ B₀ := fun {u B₀} hu h1 h2 ↦ by
    rw [qmlObj_def]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hu.1, abs_of_pos (sub_pos.mpr hu.2)]; nlinarith [hu.1, hu.2]
  exact (abs_sub _ _).trans (add_le_add (hq hν hn₁.1 hn₁.2) (hq hθ hn₂.1 hn₂.2))

private lemma ereal_coe_le_liminf_of_forall_pos {g : ℕ → ℝ} {c : ℝ}
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n in Filter.atTop, c - η ≤ g n) :
    (c : EReal) ≤ Filter.liminf (fun n ↦ (g n : EReal)) Filter.atTop := by
  have hle : ∀ η : ℝ, 0 < η → ((c - η : ℝ) : EReal) ≤
      Filter.liminf (fun n ↦ (g n : EReal)) Filter.atTop := fun η hη ↦
    (Filter.liminf_const ((c - η : ℝ) : EReal) (f := Filter.atTop)).symm.trans_le
      (Filter.liminf_le_liminf ((h η hη).mono fun _ hn ↦ EReal.coe_le_coe_iff.mpr hn))
  set L := Filter.liminf (fun n ↦ (g n : EReal)) Filter.atTop; by_contra! hlt
  have hbot : L ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (EReal.coe_ne_bot (c - 1)).bot_lt (hle 1 one_pos))
  have htop : L ≠ ⊤ := (hlt.trans (EReal.coe_lt_top c)).ne
  set r := L.toReal; have hL : L = (r : EReal) := (EReal.coe_toReal htop hbot).symm
  have hlt_real : r < c := EReal.coe_lt_coe_iff.mp (hL ▸ hlt)
  linarith [EReal.coe_le_coe_iff.mp (hL ▸ hle ((c - r) / 2) (half_pos (sub_pos.mpr hlt_real)))]

private lemma real_le_liminf_of_ereal_le {f : ℕ → ℝ} {c B : ℝ}
    (hB : ∀ᶠ n in Filter.atTop, f n ≤ B)
    (hlim : (c : EReal) ≤ Filter.liminf (fun n ↦ (f n : EReal)) Filter.atTop) :
    c ≤ Filter.liminf f Filter.atTop := by
  have hcob := Filter.IsCoboundedUnder.of_frequently_le hB.frequently
  by_contra! hlt; set η := (c - Filter.liminf f Filter.atTop) / 2
  have hev := (Filter.eventually_lt_of_lt_liminf
    ((EReal.coe_lt_coe_iff.mpr (by dsimp [η]; linarith : c - η < c)).trans_le hlim)).mono
    fun _ hn ↦ (EReal.coe_lt_coe_iff.mp hn).le
  have hge := Filter.le_liminf_of_le hcob hev; dsimp [η] at hge; linarith

private lemma liminf_sub_add_tendsto_zero_ge {u v r : ℕ → ℝ} (g : ℕ → ℝ) {a b : ℝ}
    (hu : (a : EReal) ≤ Filter.liminf (fun n ↦ (u n : EReal)) Filter.atTop)
    (hv : Filter.limsup (fun n ↦ (v n : EReal)) Filter.atTop ≤ (b : EReal))
    (hr : Filter.Tendsto r Filter.atTop (nhds 0))
    (hfg : ∀ᶠ n in Filter.atTop, u n - v n + r n ≤ g n) :
    ((a - b : ℝ) : EReal) ≤ Filter.liminf (fun n ↦ (g n : EReal)) Filter.atTop := by
  refine ereal_coe_le_liminf_of_forall_pos fun η hη ↦ ?_
  filter_upwards [Filter.eventually_lt_of_lt_liminf
      ((EReal.coe_lt_coe_iff.mpr (by linarith : a - η / 3 < a)).trans_le hu),
    Filter.eventually_lt_of_limsup_lt
      (hv.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith : b < b + η / 3))),
    hr.eventually (lt_mem_nhds (by linarith : -(η / 3) < 0)), hfg] with n hnu hnv hnr hnfg
  rw [EReal.coe_lt_coe_iff] at hnu hnv; linarith

private lemma liminf_add_tendsto_zero_ge {u r : ℕ → ℝ} (g : ℕ → ℝ) {a : ℝ}
    (hu : (a : EReal) ≤ Filter.liminf (fun n ↦ (u n : EReal)) Filter.atTop)
    (hr : Filter.Tendsto r Filter.atTop (nhds 0))
    (hfg : ∀ᶠ n in Filter.atTop, u n + r n ≤ g n) :
    (a : EReal) ≤ Filter.liminf (fun n ↦ (g n : EReal)) Filter.atTop := by
  have h0 : Filter.limsup (fun _ : ℕ ↦ ((0 : ℝ) : EReal)) Filter.atTop ≤ (0 : EReal) := by
    simp [Filter.limsup_const]
  simpa only [sub_zero] using liminf_sub_add_tendsto_zero_ge g hu h0 hr
    (hfg.mono fun _ hn ↦ by simpa only [sub_zero] using hn)

private lemma jensenGapLogDet_add_ridge_ge {P₁ P₂ : Matrix (Fin q) (Fin q) ℝ}
    (hP₁ : P₁.PosSemidef) (hP₂ : P₂.PosSemidef) {ε t μMax : ℝ}
    (hA : (P₁ + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).PosDef)
    (hB : (P₂ + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).PosDef)
    (ht : t ∈ Set.Icc 0 1) (hμMax : 0 < μMax)
    (h₁ : Matrix.spectralNorm P₁ + ε ≤ μMax) (h₂ : Matrix.spectralNorm P₂ + ε ≤ μMax) :
    open scoped Matrix.Norms.Frobenius in
    t * (1 - t) / (2 * μMax ^ 2) * ‖P₁ - P₂‖ ^ 2 ≤
      jensenGapLogDet (P₁ + ε • (1 : Matrix (Fin q) (Fin q) ℝ))
        (P₂ + ε • (1 : Matrix (Fin q) (Fin q) ℝ)) t := by
  open scoped Matrix.Norms.Frobenius in
  rcases eq_or_ne q 0 with rfl | hq
  · simp [jensenGapLogDet_def, Subsingleton.elim P₁ P₂]
  · have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hq)
    have hq_up : ∀ {P : Matrix (Fin q) (Fin q) ℝ} (hP : P.PosSemidef),
        Matrix.spectralNorm P + ε ≤ μMax → ∀ z : Fin q → ℝ,
          z ⬝ᵥ (P + ε • (1 : Matrix (Fin q) (Fin q) ℝ)) *ᵥ z ≤ μMax * (z ⬝ᵥ z) :=
      fun {P} hP hup z ↦ by
        open scoped Matrix.Norms.L2Operator in
        rw [Matrix.spectralNorm_eq_l2OpNorm, hP.l2_opNorm_eq_maxEigenvalue] at hup
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul]
        have hzz : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (z i)
        nlinarith [hP.isHermitian.dotProduct_le_maxEigenvalue_mul z]
    have hmain := jensenGapLogDet_ge hA hB ht hμMax fun s hs z ↦ by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left (hq_up hP₁ h₁ z) (sub_nonneg.mpr hs.2.le),
        mul_le_mul_of_nonneg_left (hq_up hP₂ h₂ z) hs.1.le]
    rwa [add_sub_add_right_eq_sub] at hmain

private lemma jensenGapLogDet_add_ridge_le [NeZero q] {P₁ P₂ : Matrix (Fin q) (Fin q) ℝ}
    (hP₁ : P₁.PosSemidef) (hP₂ : P₂.PosSemidef) (ε : ℝ) {t μMin : ℝ}
    (ht : t ∈ Set.Icc 0 1) (hμMin : 0 < μMin)
    (h₁ : μMin ≤ hP₁.isHermitian.minEigenvalue + ε)
    (h₂ : μMin ≤ hP₂.isHermitian.minEigenvalue + ε) :
    open scoped Matrix.Norms.Frobenius in
    jensenGapLogDet (P₁ + ε • (1 : Matrix (Fin q) (Fin q) ℝ))
        (P₂ + ε • (1 : Matrix (Fin q) (Fin q) ℝ)) t ≤
      t * (1 - t) / (2 * μMin ^ 2) * ‖P₁ - P₂‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  have hA := (posDef_and_log_det_abs_le_of_eig_sandwich hP₁ hμMin h₁
    (μMax := Matrix.spectralNorm P₁ + ε) le_rfl).1
  have hB := (posDef_and_log_det_abs_le_of_eig_sandwich hP₂ hμMin h₂
    (μMax := Matrix.spectralNorm P₂ + ε) le_rfl).1
  have hq_lo : ∀ {P : Matrix (Fin q) (Fin q) ℝ} (hP : P.PosSemidef),
      μMin ≤ hP.isHermitian.minEigenvalue + ε → ∀ z : Fin q → ℝ,
        μMin * (z ⬝ᵥ z) ≤ z ⬝ᵥ (P + ε • (1 : Matrix (Fin q) (Fin q) ℝ)) *ᵥ z :=
    fun {P} hP hlo z ↦ by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      have hzz : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (z i)
      nlinarith [hP.isHermitian.minEigenvalue_mul_dotProduct_le z]
  have hmain := jensenGapLogDet_le hA hB ht hμMin fun s hs z ↦ by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (hq_lo hP₁ h₁ z) (sub_nonneg.mpr hs.2.le),
      mul_le_mul_of_nonneg_left (hq_lo hP₂ h₂ z) hs.1.le]
  rwa [add_sub_add_right_eq_sub] at hmain

private lemma liminf_weighted_jensenGap_add_ridge_ge
    {P₁ P₂ : ℕ → Matrix (Fin q) (Fin q) ℝ} (hP₁ : ∀ n, (P₁ n).PosSemidef)
    (hP₂ : ∀ n, (P₂ n).PosSemidef) {wOut t : ℕ → ℝ} {w₀ M ε dB : ℝ}
    (hw₀ : 0 < w₀) (hMε : 0 < M + ε) (hdB : 0 ≤ dB) (hwOut : ∀ᶠ n in Filter.atTop, 0 ≤ wOut n)
    (ht : ∀ᶠ n in Filter.atTop, t n ∈ Set.Icc 0 1)
    (hw_tend : Filter.Tendsto (fun n ↦ wOut n * (t n * (1 - t n))) Filter.atTop (nhds w₀))
    (hpd : ∀ᶠ n in Filter.atTop, (P₁ n + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).PosDef ∧
      (P₂ n + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).PosDef)
    (hop₁ : Filter.limsup (fun n ↦ (Matrix.spectralNorm (P₁ n) : EReal)) Filter.atTop ≤ (M : EReal))
    (hop₂ : Filter.limsup (fun n ↦ (Matrix.spectralNorm (P₂ n) : EReal)) Filter.atTop ≤ (M : EReal))
    (hfrob : open scoped Matrix.Norms.Frobenius in
      (dB : EReal) ≤ Filter.liminf (fun n ↦ (‖P₁ n - P₂ n‖ : EReal)) Filter.atTop) :
    ((w₀ / (2 * (M + ε) ^ 2) * dB ^ 2 : ℝ) : EReal) ≤ Filter.liminf (fun n ↦
      ((wOut n * jensenGapLogDet (P₁ n + ε • (1 : Matrix (Fin q) (Fin q) ℝ))
        (P₂ n + ε • (1 : Matrix (Fin q) (Fin q) ℝ)) (t n) : ℝ) : EReal)) Filter.atTop := by
  open scoped Matrix.Norms.Frobenius in
  rcases eq_or_lt_of_le hdB with rfl | hdB_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, EReal.coe_zero]
    exact (Filter.liminf_const (0 : EReal) (f := Filter.atTop)).symm.trans_le
      (Filter.liminf_le_liminf (by
        filter_upwards [hwOut, ht, hpd] with n hwn htn hpdn
        exact EReal.coe_nonneg.mpr (mul_nonneg hwn (jensenGapLogDet_nonneg hpdn.1 hpdn.2 htn))))
  · set F : ℝ → ℝ := fun δ ↦ (w₀ - δ) / (2 * (M + ε + δ) ^ 2) * (dB - δ) ^ 2
    have hF0 : F 0 = w₀ / (2 * (M + ε) ^ 2) * dB ^ 2 := by simp [F]
    have hF_cont : ContinuousAt F 0 := by
      dsimp [F]; refine ContinuousAt.mul (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
        (by fun_prop); positivity
    refine ereal_coe_le_liminf_of_forall_pos fun η hη ↦ ?_
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hF_cont.eventually
      (lt_mem_nhds (show w₀ / (2 * (M + ε) ^ 2) * dB ^ 2 - η < F 0 by rw [hF0]; linarith)))
    set δ := min (min (r / 2) (w₀ / 2)) (dB / 2)
    have hδ : 0 < δ := lt_min (lt_min (half_pos hr_pos) (half_pos hw₀)) (half_pos hdB_pos)
    have hδr : δ < r :=
      (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_pos))
    have hFδ : w₀ / (2 * (M + ε) ^ 2) * dB ^ 2 - η < F δ :=
      hr_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ]; exact hδr)
    have hop₁_ev := Filter.eventually_lt_of_limsup_lt
      (hop₁.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith : M < M + δ)))
    have hop₂_ev := Filter.eventually_lt_of_limsup_lt
      (hop₂.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith : M < M + δ)))
    have hfrob_ev := Filter.eventually_lt_of_lt_liminf
      ((EReal.coe_lt_coe_iff.mpr (by linarith : dB - δ < dB)).trans_le hfrob)
    filter_upwards [hwOut, ht, hpd, hw_tend.eventually (lt_mem_nhds (by linarith : w₀ - δ < w₀)),
      hop₁_ev, hop₂_ev, hfrob_ev] with n hwn htn hpdn hwt h1 h2 hf
    rw [EReal.coe_lt_coe_iff] at h1 h2 hf
    have hmul := mul_le_mul_of_nonneg_left (jensenGapLogDet_add_ridge_ge (hP₁ n) (hP₂ n)
      hpdn.1 hpdn.2 htn (by linarith : 0 < M + ε + δ) (by linarith) (by linarith)) hwn
    have hm1 := min_le_left (min (r / 2) (w₀ / 2)) (dB / 2)
    have hm2 := min_le_right (r / 2) (w₀ / 2)
    have hm3 := min_le_right (min (r / 2) (w₀ / 2)) (dB / 2)
    have hden_pos : 0 < 2 * (M + ε + δ) ^ 2 := by positivity
    have hstep : F δ ≤ wOut n * (t n * (1 - t n) / (2 * (M + ε + δ) ^ 2) * ‖P₁ n - P₂ n‖ ^ 2) :=
      (mul_le_mul (div_le_div_of_nonneg_right hwt.le hden_pos.le)
        (pow_le_pow_left₀ (by linarith) hf.le 2) (sq_nonneg _)
        (div_nonneg (by linarith) hden_pos.le)).trans_eq (by ring)
    exact hFδ.le.trans (hstep.trans hmul)

private lemma limsup_weighted_jensenGap_add_ridge_le [NeZero q]
    {P₁ P₂ : ℕ → Matrix (Fin q) (Fin q) ℝ} (hP₁ : ∀ n, (P₁ n).PosSemidef)
    (hP₂ : ∀ n, (P₂ n).PosSemidef) {wOut t : ℕ → ℝ} {w₀ m ε dW : ℝ}
    (hw₀ : 0 ≤ w₀) (hmε : 0 < m + ε) (hwOut : ∀ᶠ n in Filter.atTop, 0 ≤ wOut n)
    (ht : ∀ᶠ n in Filter.atTop, t n ∈ Set.Icc 0 1)
    (hw_tend : Filter.Tendsto (fun n ↦ wOut n * (t n * (1 - t n))) Filter.atTop (nhds w₀))
    (hmin₁ : (m : EReal) ≤
      Filter.liminf (fun n ↦ ((hP₁ n).isHermitian.minEigenvalue : EReal)) Filter.atTop)
    (hmin₂ : (m : EReal) ≤
      Filter.liminf (fun n ↦ ((hP₂ n).isHermitian.minEigenvalue : EReal)) Filter.atTop)
    (hfrob : open scoped Matrix.Norms.Frobenius in
      Filter.limsup (fun n ↦ (‖P₁ n - P₂ n‖ : EReal)) Filter.atTop ≤ (dW : EReal)) :
    Filter.limsup (fun n ↦ ((wOut n * jensenGapLogDet (P₁ n + ε • (1 : Matrix (Fin q) (Fin q) ℝ))
      (P₂ n + ε • (1 : Matrix (Fin q) (Fin q) ℝ)) (t n) : ℝ) : EReal)) Filter.atTop ≤
      ((w₀ / (2 * (m + ε) ^ 2) * dW ^ 2 : ℝ) : EReal) := by
  open scoped Matrix.Norms.Frobenius in
  set G : ℝ → ℝ := fun δ ↦ (w₀ + δ) / (2 * (m + ε - δ) ^ 2) * (dW + δ) ^ 2
  have hG0 : G 0 = w₀ / (2 * (m + ε) ^ 2) * dW ^ 2 := by simp [G]
  have hG_cont : ContinuousAt G 0 := by
    dsimp [G]; refine ContinuousAt.mul (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
      (by fun_prop); rw [sub_zero]; positivity
  refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
  rw [EReal.coe_lt_coe_iff] at hz
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
    (hG_cont.eventually (gt_mem_nhds (show G 0 < z by rw [hG0]; exact hz)))
  set δ := min (r / 2) ((m + ε) / 2)
  have hδ : 0 < δ := lt_min (half_pos hr_pos) (half_pos hmε)
  have hGz : G δ < z := hr_sub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ]
    exact (min_le_left _ _).trans_lt (half_lt_self hr_pos))
  have hm_right := min_le_right (r / 2) ((m + ε) / 2)
  have hmδ : 0 < m + ε - δ := by linarith
  have hm₁_ev := Filter.eventually_lt_of_lt_liminf
    ((EReal.coe_lt_coe_iff.mpr (by linarith : m - δ < m)).trans_le hmin₁)
  have hm₂_ev := Filter.eventually_lt_of_lt_liminf
    ((EReal.coe_lt_coe_iff.mpr (by linarith : m - δ < m)).trans_le hmin₂)
  have hfrob_ev := Filter.eventually_lt_of_limsup_lt
    (hfrob.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith : dW < dW + δ)))
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hwOut, ht, hw_tend.eventually (gt_mem_nhds (by linarith : w₀ < w₀ + δ)),
    hm₁_ev, hm₂_ev, hfrob_ev] with n hwn htn hwt hm1 hm2 hf
  rw [EReal.coe_lt_coe_iff] at hm1 hm2 hf
  have hmul := mul_le_mul_of_nonneg_left
    (jensenGapLogDet_add_ridge_le (hP₁ n) (hP₂ n) ε htn hmδ (by linarith) (by linarith)) hwn
  have hden_pos : 0 < 2 * (m + ε - δ) ^ 2 := by positivity
  have hstep : wOut n * (t n * (1 - t n) / (2 * (m + ε - δ) ^ 2) * ‖P₁ n - P₂ n‖ ^ 2) ≤ G δ :=
    (by ring : wOut n * (t n * (1 - t n) / (2 * (m + ε - δ) ^ 2) * ‖P₁ n - P₂ n‖ ^ 2) =
      (wOut n * (t n * (1 - t n))) / (2 * (m + ε - δ) ^ 2) * ‖P₁ n - P₂ n‖ ^ 2).trans_le
      (mul_le_mul (div_le_div_of_nonneg_right hwt.le hden_pos.le)
        (pow_le_pow_left₀ (norm_nonneg _) hf.le 2) (sq_nonneg _)
        (div_nonneg (by positivity) hden_pos.le))
  exact EReal.coe_le_coe_iff.mpr ((hmul.trans hstep).trans hGz.le)

private lemma sep_toReal_facts [NeZero q] {θ ε : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hM : HasBoundedSecondMoment y θ) (hW : withinSeparation y θ < ⊤)
    (hε : 0 ≤ ε) (hreg : 0 < ε ∨ HasPosDefSecondMoment y θ) :
    spectralCeiling y θ < ⊤ ∧ 0 < (spectralFloor y θ).toReal + ε ∧
      0 < (spectralCeiling y θ).toReal + ε ∧
      spectralFloor y θ = ((spectralFloor y θ).toReal : EReal) ∧
      spectralCeiling y θ = ((spectralCeiling y θ).toReal : EReal) ∧
      betweenSeparation y θ = ((betweenSeparation y θ).toReal : EReal) ∧
      withinSeparation y θ = ((withinSeparation y θ).toReal : EReal) := by
  have hMc : spectralCeiling y θ < ⊤ := (hasBoundedSecondMoment_def y θ).mp hM
  have hmε := pos_toReal_floor_add_ridge y hθ hM hε hreg
  have hm_eq := ereal_eq_toReal_of_nonneg_lt_top (spectralFloor_nonneg y θ)
    (spectralFloor_lt_top y hθ hMc)
  have hM_eq := ereal_eq_toReal_of_nonneg_lt_top (spectralCeiling_nonneg y hθ) hMc
  have hm_le_M := EReal.coe_le_coe_iff.mp (hm_eq ▸ hM_eq ▸ spectralFloor_le_spectralCeiling y hθ)
  exact ⟨hMc, hmε, by linarith, hm_eq, hM_eq, ereal_eq_toReal_of_nonneg_lt_top
    (betweenSeparation_nonneg y θ) (betweenSeparation_lt_top y hθ hMc),
    ereal_eq_toReal_of_nonneg_lt_top (withinSeparation_nonneg y hθ) hW⟩

private lemma eventually_posDef_of_isRegimeCut [NeZero q] {θ ε a b : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hM : HasBoundedSecondMoment y θ)
    (hε : 0 ≤ ε) (hreg : 0 < ε ∨ HasPosDefSecondMoment y θ) (hcut : IsRegimeCut θ a b) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (empSecondMoment y n a b + ε • (1 : Matrix (Fin q) (Fin q) ℝ)).PosDef := by
  have hMc : spectralCeiling y θ < ⊤ := (hasBoundedSecondMoment_def y θ).mp hM
  set m := (spectralFloor y θ).toReal
  have hmε := pos_toReal_floor_add_ridge y hθ hM hε hreg
  have hm_eq := ereal_eq_toReal_of_nonneg_lt_top (spectralFloor_nonneg y θ)
    (spectralFloor_lt_top y hθ hMc)
  filter_upwards [Filter.eventually_lt_of_lt_liminf
    ((show ((m - (m + ε) / 2 : ℝ) : EReal) < spectralFloor y θ by
      rw [hm_eq, EReal.coe_lt_coe_iff]; linarith).trans_le (spectralFloor_le y hcut))] with n hn
  rw [EReal.coe_lt_coe_iff] at hn
  exact (posDef_and_log_det_abs_le_of_eig_sandwich (posSemidef_empSecondMoment y n a b)
    (half_pos hmε) (by linarith) (μMax := Matrix.spectralNorm (empSecondMoment y n a b) + ε)
    le_rfl).1

private lemma floor_lt_of_nonempty {n : ℕ} {a b : ℝ} (hb : b ≤ 1)
    (hne : (macroBlock n a b).Nonempty) :
    Nat.floor (a * (n : ℝ)) < Nat.floor (b * (n : ℝ)) := by
  have hpos := hne.card_pos; rw [card_macroBlock hb] at hpos; omega

private lemma tendsto_sub_floor_div {u : ℝ} (hu : 0 ≤ u) :
    Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) - (Nat.floor (u * (n : ℝ)) : ℝ)) / (n : ℝ))
      Filter.atTop (nhds (1 - u)) := by
  refine (((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_floor_mul_div hu)).congr
    fun _ ↦ rfl).congr' ((Filter.eventually_ge_atTop 1).mono fun n hn1 ↦ ?_)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only; set X : ℝ := (Nat.floor (u * (n : ℝ)) : ℝ); field_simp [hn0]

private lemma tendsto_div_nhds {f g : ℕ → ℝ} {a b : ℝ}
    (hf : Filter.Tendsto f Filter.atTop (nhds a))
    (hg : Filter.Tendsto g Filter.atTop (nhds b)) (hb : b ≠ 0) :
    Filter.Tendsto (fun n ↦ f n / g n) Filter.atTop (nhds (a / b)) :=
  (hf.div hg hb).congr fun _ ↦ rfl

private lemma tendsto_ratio_jensen_weight_div {p r : ℕ → ℝ} {x z : ℝ}
    (hp : Filter.Tendsto (fun n : ℕ ↦ p n / (n : ℝ)) Filter.atTop (nhds x))
    (hr : Filter.Tendsto (fun n : ℕ ↦ r n / (n : ℝ)) Filter.atTop (nhds z)) (hz : z ≠ 0)
    (hev : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ p n ∧ p n ≤ r n ∧ 0 < r n ∧ 0 < n) :
    (∀ᶠ n : ℕ in Filter.atTop, p n / r n ∈ Set.Icc 0 1) ∧
      Filter.Tendsto (fun n : ℕ ↦ (r n / (n : ℝ)) * ((p n / r n) * (1 - p n / r n)))
        Filter.atTop (nhds ((x / z) * (z - x))) := by
  refine ⟨hev.mono fun n ⟨hp0, hpr, hr0, _⟩ ↦ ⟨div_nonneg hp0 hr0.le, (div_le_one hr0).mpr hpr⟩, ?_⟩
  have h1 : Filter.Tendsto (fun n : ℕ ↦ p n / r n) Filter.atTop (nhds (x / z)) := by
    refine (tendsto_div_nhds hp hr hz).congr' (hev.mono fun n ⟨_, _, hr0, hn_pos⟩ ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    dsimp only; field_simp [hn0, hr0.ne']
  have hm : Filter.Tendsto (fun n : ℕ ↦ (r n / (n : ℝ)) * ((p n / r n) * (1 - p n / r n)))
      Filter.atTop (nhds (z * ((x / z) * (1 - x / z)))) :=
    (hr.mul (h1.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h1))).congr fun _ ↦ rfl
  have heq : z * ((x / z) * (1 - x / z)) = (x / z) * (z - x) := by field_simp [hz]
  rwa [heq] at hm

private lemma tendsto_ratio_jensen_weight_sub {p r : ℕ → ℝ} {x z : ℝ}
    (hp : Filter.Tendsto (fun n : ℕ ↦ p n / (n : ℝ)) Filter.atTop (nhds x))
    (hr : Filter.Tendsto (fun n : ℕ ↦ r n / (n : ℝ)) Filter.atTop (nhds z)) (hz : z ≠ 0)
    (hev : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ p n ∧ p n ≤ r n ∧ 0 < r n ∧ 0 < n) :
    (∀ᶠ n : ℕ in Filter.atTop, (r n - p n) / r n ∈ Set.Icc 0 1) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (r n / (n : ℝ)) * (((r n - p n) / r n) * (1 - (r n - p n) / r n)))
        Filter.atTop (nhds ((x / z) * (z - x))) := by
  obtain ⟨_, hm⟩ := tendsto_ratio_jensen_weight_div hp hr hz hev
  refine ⟨hev.mono fun n ⟨hp0, hpr, hr0, _⟩ ↦
    ⟨div_nonneg (sub_nonneg.mpr hpr) hr0.le, (div_le_one hr0).mpr (sub_le_self _ hp0)⟩, ?_⟩
  refine hm.congr' (hev.mono fun n ⟨_, _, hr0, _⟩ ↦ ?_)
  dsimp only; rw [sub_div, div_self hr0.ne', sub_sub_cancel, mul_comm (p n / r n)]

/-- Fixed-candidate right-of-break asymptotic lower bound for `qmlObj y ε n ν - qmlObj y ε n θ`
when `ν ∈ (θ, 1)`. -/
theorem liminf_qmlObj_sub_ge_rightCuspContrast [NeZero q] {θ ε ν : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hM : HasBoundedSecondMoment y θ) (hW : withinSeparation y θ < ⊤)
    (hε : 0 ≤ ε) (hreg : 0 < ε ∨ HasPosDefSecondMoment y θ) (hν : ν ∈ Set.Ioo θ 1) :
    let S := (betweenSeparation y θ).toReal ^ 2 / ((spectralCeiling y θ).toReal + ε) ^ 2
    let W := (withinSeparation y θ).toReal ^ 2 / ((spectralFloor y θ).toReal + ε) ^ 2
    (((1 / 2 : ℝ) * rightCuspContrast θ S W ν * (ν - θ) : ℝ) : EReal) ≤
      Filter.liminf (fun n ↦ (qmlObj y ε n ν - qmlObj y ε n θ : EReal)) Filter.atTop := by
  intro S W; simp_rw [← EReal.coe_sub]
  obtain ⟨_, hmε, hMε, hm_eq, hM_eq, hdB_eq, hdW_eq⟩ := sep_toReal_facts y hθ hM hW hε hreg
  have hν_Ioo : ν ∈ Set.Ioo 0 1 := ⟨hθ.1.trans hν.1, hν.2⟩
  have hev_ord : ∀ᶠ n : ℕ in Filter.atTop, 0 < Nat.floor (θ * (n : ℝ)) ∧
      Nat.floor (θ * (n : ℝ)) < Nat.floor (ν * (n : ℝ)) ∧ Nat.floor (ν * (n : ℝ)) < n := by
    filter_upwards [macroBlock_nonempty_eventually le_rfl hθ.1 hθ.2.le,
      macroBlock_nonempty_eventually hθ.1.le hν.1 hν.2.le,
      macroBlock_nonempty_eventually hν_Ioo.1.le hν.2 le_rfl] with n h1 h2 h3
    exact ⟨by simpa using floor_lt_of_nonempty hθ.2.le h1, floor_lt_of_nonempty hν.2.le h2,
      by simpa using floor_lt_of_nonempty le_rfl h3⟩
  obtain ⟨hlam1_Icc, hw1_tend⟩ := tendsto_ratio_jensen_weight_sub
    (tendsto_floor_mul_div hθ.1.le) (tendsto_floor_mul_div hν_Ioo.1.le) hν_Ioo.1.ne'
    (hev_ord.mono fun n hn ↦ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr hn.2.1.le,
      Nat.cast_pos.mpr (hn.1.trans hn.2.1), by omega⟩)
  obtain ⟨hlam2_Icc, hw2_tend⟩ := tendsto_ratio_jensen_weight_div
    (tendsto_sub_floor_div hν_Ioo.1.le) (tendsto_sub_floor_div hθ.1.le) (sub_pos.mpr hθ.2).ne'
    (hev_ord.mono fun n hn ↦ by
      have hk1 : (Nat.floor (θ * (n : ℝ)) : ℝ) < Nat.floor (ν * (n : ℝ)) := Nat.cast_lt.mpr hn.2.1
      have hk2 : (Nat.floor (ν * (n : ℝ)) : ℝ) < n := Nat.cast_lt.mpr hn.2.2
      exact ⟨by linarith, by linarith, by linarith, by omega⟩)
  rw [sub_sub_sub_cancel_left] at hw2_tend
  have hbaθν : IsBreakAnchored θ θ ν := isBreakAnchored_iff.mpr (.inr ⟨rfl, hν.1, hν.2.le⟩)
  have hcutν1 : IsRegimeCut θ ν 1 := isRegimeCut_iff.mpr (.inr (.inr ⟨hν.1, hν.2, rfl⟩))
  have hG1 := liminf_weighted_jensenGap_add_ridge_ge
    (fun n ↦ posSemidef_empSecondMoment y n 0 θ) (fun n ↦ posSemidef_empSecondMoment y n θ ν)
    (mul_pos (div_pos hθ.1 hν_Ioo.1) (sub_pos.mpr hν.1)) hMε
    (EReal.toReal_nonneg (betweenSeparation_nonneg y θ))
    (Filter.Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    hlam1_Icc hw1_tend
    ((eventually_posDef_of_isRegimeCut y hθ hM hε hreg
      (isBreakAnchored_zero_left hθ.1).isRegimeCut).and
      (eventually_posDef_of_isRegimeCut y hθ hM hε hreg hbaθν.isRegimeCut))
    (hM_eq ▸ spectralCeiling_ge y (isBreakAnchored_zero_left hθ.1))
    (hM_eq ▸ spectralCeiling_ge y hbaθν)
    (hdB_eq ▸ betweenSeparation_le y (crossRegimePairs_iff.mpr
      ⟨inLeftRegime_iff.mpr ⟨le_rfl, hθ.1, le_rfl⟩,
       inRightRegime_iff.mpr ⟨le_rfl, hν.1, hν.2.le⟩⟩))
  have hG2 := limsup_weighted_jensenGap_add_ridge_le
    (fun n ↦ posSemidef_empSecondMoment y n θ ν) (fun n ↦ posSemidef_empSecondMoment y n ν 1)
    (mul_nonneg (div_nonneg (sub_nonneg.mpr hν.2.le) (sub_nonneg.mpr hθ.2.le))
      (sub_nonneg.mpr hν.1.le)) hmε
    (hev_ord.mono fun n hn ↦ div_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr (hn.2.1.trans hn.2.2).le)) (Nat.cast_nonneg _))
    hlam2_Icc hw2_tend
    (hm_eq ▸ spectralFloor_le y hbaθν.isRegimeCut) (hm_eq ▸ spectralFloor_le y hcutν1)
    (hdW_eq ▸ withinSeparation_ge y (sameRegimePairs_iff.mpr
      (.inr ⟨inRightRegime_iff.mpr ⟨le_rfl, hν.1, hν.2.le⟩,
        inRightRegime_iff.mpr ⟨hν.1.le, hν.2, le_rfl⟩⟩)))
  refine le_trans ?_ (liminf_sub_add_tendsto_zero_ge (fun n ↦ qmlObj y ε n ν - qmlObj y ε n θ)
    hG1 hG2 (tendsto_qmlFloorRemainder_zero y hθ hM hW hε hreg hν_Ioo)
    (hev_ord.mono fun n hn ↦ (qmlObj_sub_eq_two_jensenGap_right y ε hθ.1.le hν.1.le hν.2.le
      hn.1 hn.2.1 hn.2.2).ge))
  rw [EReal.coe_le_coe_iff, rightCuspContrast_def]; dsimp [S, W]
  exact le_of_eq (by field_simp [hν_Ioo.1.ne', (sub_pos.mpr hθ.2).ne', hmε.ne', hMε.ne'])

/-- Fixed-candidate left-of-break asymptotic lower bound for `qmlObj y ε n ν - qmlObj y ε n θ`
when `ν ∈ (0, θ)`. -/
theorem liminf_qmlObj_sub_ge_leftCuspContrast [NeZero q] {θ ε ν : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hM : HasBoundedSecondMoment y θ) (hW : withinSeparation y θ < ⊤)
    (hε : 0 ≤ ε) (hreg : 0 < ε ∨ HasPosDefSecondMoment y θ) (hν : ν ∈ Set.Ioo 0 θ) :
    let S := (betweenSeparation y θ).toReal ^ 2 / ((spectralCeiling y θ).toReal + ε) ^ 2
    let W := (withinSeparation y θ).toReal ^ 2 / ((spectralFloor y θ).toReal + ε) ^ 2
    (((1 / 2 : ℝ) * leftCuspContrast θ S W ν * (θ - ν) : ℝ) : EReal) ≤
      Filter.liminf (fun n ↦ (qmlObj y ε n ν - qmlObj y ε n θ : EReal)) Filter.atTop := by
  intro S W; simp_rw [← EReal.coe_sub]
  obtain ⟨_, hmε, hMε, hm_eq, hM_eq, hdB_eq, hdW_eq⟩ := sep_toReal_facts y hθ hM hW hε hreg
  have hν_Ioo : ν ∈ Set.Ioo 0 1 := ⟨hν.1, hν.2.trans hθ.2⟩
  have hev_ord : ∀ᶠ n : ℕ in Filter.atTop, 0 < Nat.floor (ν * (n : ℝ)) ∧
      Nat.floor (ν * (n : ℝ)) < Nat.floor (θ * (n : ℝ)) ∧ Nat.floor (θ * (n : ℝ)) < n := by
    filter_upwards [macroBlock_nonempty_eventually le_rfl hν.1 hν_Ioo.2.le,
      macroBlock_nonempty_eventually hν.1.le hν.2 hθ.2.le,
      macroBlock_nonempty_eventually hθ.1.le hθ.2 le_rfl] with n h1 h2 h3
    exact ⟨by simpa using floor_lt_of_nonempty hν_Ioo.2.le h1, floor_lt_of_nonempty hθ.2.le h2,
      by simpa using floor_lt_of_nonempty le_rfl h3⟩
  obtain ⟨hmu1_Icc, hw1_tend⟩ := tendsto_ratio_jensen_weight_div
    (tendsto_sub_floor_div hθ.1.le) (tendsto_sub_floor_div hν.1.le) (sub_pos.mpr hν_Ioo.2).ne'
    (hev_ord.mono fun n hn ↦ by
      have hk1 : (Nat.floor (ν * (n : ℝ)) : ℝ) < Nat.floor (θ * (n : ℝ)) := Nat.cast_lt.mpr hn.2.1
      have hk2 : (Nat.floor (θ * (n : ℝ)) : ℝ) < n := Nat.cast_lt.mpr hn.2.2
      exact ⟨by linarith, by linarith, by linarith, by omega⟩)
  rw [sub_sub_sub_cancel_left] at hw1_tend
  obtain ⟨hmu2_Icc, hw2_tend⟩ := tendsto_ratio_jensen_weight_div
    (tendsto_floor_mul_div hν.1.le) (tendsto_floor_mul_div hθ.1.le) hθ.1.ne'
    (hev_ord.mono fun n hn ↦ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr hn.2.1.le,
      Nat.cast_pos.mpr (hn.1.trans hn.2.1), by omega⟩)
  have hcut0ν : IsRegimeCut θ 0 ν := isRegimeCut_iff.mpr (.inr (.inl ⟨rfl, hν.1, hν.2⟩))
  have hbaνθ : IsBreakAnchored θ ν θ := isBreakAnchored_iff.mpr (.inl ⟨hν.1.le, hν.2, rfl⟩)
  have hG1 := liminf_weighted_jensenGap_add_ridge_ge
    (fun n ↦ posSemidef_empSecondMoment y n ν θ) (fun n ↦ posSemidef_empSecondMoment y n θ 1)
    (mul_pos (div_pos (sub_pos.mpr hθ.2) (sub_pos.mpr hν_Ioo.2)) (sub_pos.mpr hν.2)) hMε
    (EReal.toReal_nonneg (betweenSeparation_nonneg y θ))
    (hev_ord.mono fun n hn ↦ div_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr (hn.2.1.trans hn.2.2).le)) (Nat.cast_nonneg _))
    hmu1_Icc hw1_tend
    ((eventually_posDef_of_isRegimeCut y hθ hM hε hreg hbaνθ.isRegimeCut).and
      (eventually_posDef_of_isRegimeCut y hθ hM hε hreg
        (isBreakAnchored_right_one hθ.2).isRegimeCut))
    (hM_eq ▸ spectralCeiling_ge y hbaνθ)
    (hM_eq ▸ spectralCeiling_ge y (isBreakAnchored_right_one hθ.2))
    (hdB_eq ▸ betweenSeparation_le y (crossRegimePairs_iff.mpr
      ⟨inLeftRegime_iff.mpr ⟨hν.1.le, hν.2, le_rfl⟩,
       inRightRegime_iff.mpr ⟨le_rfl, hθ.2, le_rfl⟩⟩))
  have hG2 := limsup_weighted_jensenGap_add_ridge_le
    (fun n ↦ posSemidef_empSecondMoment y n ν θ) (fun n ↦ posSemidef_empSecondMoment y n 0 ν)
    (mul_nonneg (div_nonneg hν.1.le hθ.1.le) (sub_nonneg.mpr hν.2.le)) hmε
    (Filter.Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    hmu2_Icc hw2_tend
    (hm_eq ▸ spectralFloor_le y hbaνθ.isRegimeCut) (hm_eq ▸ spectralFloor_le y hcut0ν)
    (hdW_eq ▸ withinSeparation_ge y (sameRegimePairs_iff.mpr
      (.inl ⟨inLeftRegime_iff.mpr ⟨hν.1.le, hν.2, le_rfl⟩,
        inLeftRegime_iff.mpr ⟨le_rfl, hν.1, hν.2.le⟩⟩)))
  refine le_trans ?_ (liminf_sub_add_tendsto_zero_ge (fun n ↦ qmlObj y ε n ν - qmlObj y ε n θ)
    hG1 hG2 (tendsto_qmlFloorRemainder_zero y hθ hM hW hε hreg hν_Ioo)
    (hev_ord.mono fun n hn ↦ (qmlObj_sub_eq_two_jensenGap_left y ε hν.1.le hν.2.le hθ.2.le
      hn.1 hn.2.1 hn.2.2).ge))
  rw [EReal.coe_le_coe_iff, leftCuspContrast_def]; dsimp [S, W]
  exact le_of_eq (by field_simp [hθ.1.ne', (sub_pos.mpr hν_Ioo.2).ne', hmε.ne', hMε.ne'])

/-! ### 3. Local Cusp Minimum Under Weak Signal Separation -/

private lemma cusp_pointwise_from_contrasts [NeZero q] {θ ε c ν : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hM : HasBoundedSecondMoment y θ) (hW : withinSeparation y θ < ⊤)
    (hε : 0 ≤ ε) (hreg : 0 < ε ∨ HasPosDefSecondMoment y θ) (hν : ν ∈ Set.Ioo 0 1)
    (hR : θ < ν → 2 * c ≤ rightCuspContrast θ
      ((betweenSeparation y θ).toReal ^ 2 / ((spectralCeiling y θ).toReal + ε) ^ 2)
      ((withinSeparation y θ).toReal ^ 2 / ((spectralFloor y θ).toReal + ε) ^ 2) ν)
    (hL : ν < θ → 2 * c ≤ leftCuspContrast θ
      ((betweenSeparation y θ).toReal ^ 2 / ((spectralCeiling y θ).toReal + ε) ^ 2)
      ((withinSeparation y θ).toReal ^ 2 / ((spectralFloor y θ).toReal + ε) ^ 2) ν) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ qmlObj y ε n ν - qmlObj y ε n θ) ∧
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n ↦ qmlObj y ε n ν - qmlObj y ε n θ) ∧
      ((c * |ν - θ| : ℝ) : EReal) ≤
        Filter.liminf (fun n ↦ (qmlObj y ε n ν - qmlObj y ε n θ : EReal)) Filter.atTop ∧
      c * |ν - θ| ≤ Filter.liminf (fun n ↦ qmlObj y ε n ν - qmlObj y ε n θ) Filter.atTop := by
  obtain ⟨B, _, hB⟩ := eventually_abs_qmlObj_sub_le y hθ hM hW hε hreg hν
  have her : ((c * |ν - θ| : ℝ) : EReal) ≤
      Filter.liminf (fun n ↦ (qmlObj y ε n ν - qmlObj y ε n θ : EReal)) Filter.atTop := by
    rcases lt_trichotomy ν θ with hlt | rfl | hgt
    · refine le_trans ?_ (liminf_qmlObj_sub_ge_leftCuspContrast y hθ hM hW hε hreg ⟨hν.1, hlt⟩)
      rw [EReal.coe_le_coe_iff, abs_of_neg (sub_neg.mpr hlt), neg_sub]
      nlinarith [hL hlt, sub_pos.mpr hlt]
    · simp [Filter.liminf_const]
    · refine le_trans ?_ (liminf_qmlObj_sub_ge_rightCuspContrast y hθ hM hW hε hreg ⟨hgt, hν.2⟩)
      rw [EReal.coe_le_coe_iff, abs_of_pos (sub_pos.mpr hgt)]
      nlinarith [hR hgt, sub_pos.mpr hgt]
  exact ⟨⟨B, hB.mono fun _ h ↦ (abs_le.mp h).2⟩, ⟨-B, hB.mono fun _ h ↦ (abs_le.mp h).1⟩, her,
    real_le_liminf_of_ereal_le (hB.mono fun _ h ↦ (abs_le.mp h).2)
      (by simpa only [EReal.coe_sub] using her)⟩

/-- Explicit local cusp sharpness `c = (S - W) / 4 > 0` around `θ` under Assumptions `(A1)` and
`(A3)`. -/
theorem liminf_qmlObj_sub_local_explicit [NeZero q] {θ ε : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hε : 0 ≤ ε) (hreg : 0 < ε ∨ HasPosDefSecondMoment y θ)
    (hA1 : HasBoundedSecondMoment y θ) (hA3 : HasWeakSignalSep y θ ε) :
    let S := (betweenSeparation y θ).toReal ^ 2 / ((spectralCeiling y θ).toReal + ε) ^ 2
    let W := (withinSeparation y θ).toReal ^ 2 / ((spectralFloor y θ).toReal + ε) ^ 2
    let c := (S - W) / 4
    0 < c ∧ ∃ δ_bar > 0, ∀ ν ∈ Set.Ioo (θ - δ_bar) (θ + δ_bar) ∩ Set.Ioo 0 1,
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ qmlObj y ε n ν - qmlObj y ε n θ) ∧
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n ↦ qmlObj y ε n ν - qmlObj y ε n θ) ∧
      ((c * |ν - θ| : ℝ) : EReal) ≤
        Filter.liminf (fun n ↦ (qmlObj y ε n ν - qmlObj y ε n θ : EReal)) Filter.atTop ∧
      c * |ν - θ| ≤ Filter.liminf (fun n ↦ qmlObj y ε n ν - qmlObj y ε n θ) Filter.atTop := by
  intro S W c
  have hW_lt := withinSeparation_lt_top_of_hasWeakSignalSep y hθ hε hreg hA3
  obtain ⟨hMc, hmε, hMε, _, _, _, _⟩ := sep_toReal_facts y hθ hA1 hW_lt hε hreg
  have hsep := (hasWeakSignalSep_iff y hθ hMc hW_lt hmε).mp hA3
  have hratio : (withinSeparation y θ).toReal / ((spectralFloor y θ).toReal + ε) <
      (betweenSeparation y θ).toReal / ((spectralCeiling y θ).toReal + ε) := by
    rw [div_lt_div_iff₀ hmε hMε]
    linarith [(div_lt_iff₀' hmε).mp (by rwa [mul_comm, ← mul_div_assoc] at hsep)]
  have hSW : W < S := by
    dsimp [W, S]; rw [← div_pow, ← div_pow]
    exact pow_lt_pow_left₀ hratio
      (div_nonneg (EReal.toReal_nonneg (withinSeparation_nonneg y hθ)) hmε.le) two_ne_zero
  have hcontR : ContinuousAt (rightCuspContrast θ S W) θ := by
    rw [show rightCuspContrast θ S W = fun ν ↦ (θ / ν) * S - ((1 - ν) / (1 - θ)) * W from rfl]
    exact ContinuousAt.sub (ContinuousAt.mul (continuousAt_const.div continuousAt_id hθ.1.ne')
      continuousAt_const) (ContinuousAt.mul ((continuousAt_const.sub continuousAt_id).div
      continuousAt_const (sub_pos.mpr hθ.2).ne') continuousAt_const)
  have hcontL : ContinuousAt (leftCuspContrast θ S W) θ := by
    rw [show leftCuspContrast θ S W = fun ν ↦ ((1 - θ) / (1 - ν)) * S - (ν / θ) * W from rfl]
    exact ContinuousAt.sub (ContinuousAt.mul (continuousAt_const.div
      (continuousAt_const.sub continuousAt_id) (sub_pos.mpr hθ.2).ne') continuousAt_const)
      (ContinuousAt.mul (continuousAt_id.div continuousAt_const hθ.1.ne') continuousAt_const)
  obtain ⟨δ_bar, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp
    ((hcontR.eventually (lt_mem_nhds (show (S - W) / 2 < rightCuspContrast θ S W θ by
        rw [rightCuspContrast_self hθ]; linarith))).and
     (hcontL.eventually (lt_mem_nhds (show (S - W) / 2 < leftCuspContrast θ S W θ by
        rw [leftCuspContrast_self hθ]; linarith))))
  refine ⟨by dsimp [c]; linarith, δ_bar, hδ_pos, fun ν ⟨hν_loc, hν⟩ ↦ ?_⟩
  obtain ⟨hTR, hTL⟩ := hδ_ball (show ν ∈ Metric.ball θ δ_bar by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hν_loc.1], by linarith [hν_loc.2]⟩)
  exact cusp_pointwise_from_contrasts y hθ hA1 hW_lt hε hreg hν
    (fun _ ↦ by dsimp [c, S, W] at hTR ⊢; linarith)
    (fun _ ↦ by dsimp [c, S, W] at hTL ⊢; linarith)

/-- Asymptotic local cusp minimum for the QML objective around `θ` under Assumptions `(A1)` and
`(A3)`. -/
theorem exists_local_cusp_qmlObj_of_hasWeakSignalSep [NeZero q] {θ ε : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hε : 0 ≤ ε) (hreg : 0 < ε ∨ HasPosDefSecondMoment y θ)
    (hA1 : HasBoundedSecondMoment y θ) (hA3 : HasWeakSignalSep y θ ε) :
    ∃ δ_bar > 0, ∃ c > 0, ∀ ν ∈ Set.Ioo (θ - δ_bar) (θ + δ_bar) ∩ Set.Ioo 0 1,
      ((c * |ν - θ| : ℝ) : EReal) ≤
        Filter.liminf (fun n ↦ (qmlObj y ε n ν - qmlObj y ε n θ : EReal)) Filter.atTop ∧
      c * |ν - θ| ≤ Filter.liminf (fun n ↦ qmlObj y ε n ν - qmlObj y ε n θ) Filter.atTop := by
  obtain ⟨hc, δ_bar, hδ, hmain⟩ := liminf_qmlObj_sub_local_explicit y hθ hε hreg hA1 hA3
  exact ⟨δ_bar, hδ, _, hc, fun ν hν ↦ ⟨(hmain ν hν).2.2.1, (hmain ν hν).2.2.2⟩⟩

/-! ### 4. Global Cusp Minimum and QML Consistency Under `(A4)` -/

private lemma rightCuspContrast_ge_of_pos_noise {θ S W ν : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hS : 0 ≤ S) (hW : 0 < W) (hν : ν ∈ Set.Ioo θ 1) :
    (2 * Real.sqrt (θ * (1 - θ) * S * W) - W) / (1 - θ) ≤ rightCuspContrast θ S W ν := by
  have hν0 : 0 < ν := hθ.1.trans hν.1
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have ha : 0 ≤ (θ * S) / ν := div_nonneg (mul_nonneg hθ.1.le hS) hν0.le
  have hb : 0 ≤ (ν * W) / (1 - θ) := div_nonneg (mul_nonneg hν0.le hW.le) h1θ.le
  have hamgm : 2 * Real.sqrt (((θ * S) / ν) * ((ν * W) / (1 - θ))) ≤
      (θ * S) / ν + (ν * W) / (1 - θ) := by
    nlinarith [sq_nonneg (Real.sqrt ((θ * S) / ν) - Real.sqrt ((ν * W) / (1 - θ))),
      Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_mul ha ((ν * W) / (1 - θ))]
  have hprod : ((θ * S) / ν) * ((ν * W) / (1 - θ)) =
      (θ * (1 - θ) * S * W) / (1 - θ) ^ 2 := by field_simp [hν0.ne', h1θ.ne']
  rw [hprod, Real.sqrt_div (mul_nonneg (mul_nonneg (mul_nonneg hθ.1.le h1θ.le) hS) hW.le),
    Real.sqrt_sq h1θ.le] at hamgm
  have hdecomp : rightCuspContrast θ S W ν = (θ * S) / ν + (ν * W) / (1 - θ) - W / (1 - θ) := by
    rw [rightCuspContrast_def]; field_simp [hν0.ne', h1θ.ne']; ring
  rw [hdecomp, sub_div, mul_div_assoc]; linarith

/-- Explicit global cusp sharpness across all `ν ∈ (0, 1)` under Assumptions `(A1)` and `(A4)`. -/
theorem liminf_qmlObj_sub_global_explicit [NeZero q] {θ ε : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hε : 0 ≤ ε) (hreg : 0 < ε ∨ HasPosDefSecondMoment y θ)
    (hA1 : HasBoundedSecondMoment y θ) (hA4 : HasAposterioriSignalSep y θ ε) :
    let S := (betweenSeparation y θ).toReal ^ 2 / ((spectralCeiling y θ).toReal + ε) ^ 2
    let W := (withinSeparation y θ).toReal ^ 2 / ((spectralFloor y θ).toReal + ε) ^ 2
    let c := if W = 0 then (1 / 2) * min θ (1 - θ) * S
      else (2 * Real.sqrt (θ * (1 - θ) * S * W) - W) / (2 * max θ (1 - θ))
    0 < c ∧ ∀ ν ∈ Set.Ioo 0 1,
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ qmlObj y ε n ν - qmlObj y ε n θ) ∧
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n ↦ qmlObj y ε n ν - qmlObj y ε n θ) ∧
      ((c * |ν - θ| : ℝ) : EReal) ≤
        Filter.liminf (fun n ↦ (qmlObj y ε n ν - qmlObj y ε n θ : EReal)) Filter.atTop ∧
      c * |ν - θ| ≤ Filter.liminf (fun n ↦ qmlObj y ε n ν - qmlObj y ε n θ) Filter.atTop := by
  intro S W c
  have hW_lt := withinSeparation_lt_top_of_hasAposterioriSignalSep y hθ hε hreg hA4
  obtain ⟨hMc, hmε, hMε, _, _, _, _⟩ := sep_toReal_facts y hθ hA1 hW_lt hε hreg
  have hrt_pos : 0 < 2 * Real.sqrt (θ * (1 - θ)) := sqrt_theta_one_sub_theta_pos hθ
  have hrt0 := (Real.sqrt_pos.mpr (mul_pos hθ.1 (sub_pos.mpr hθ.2))).ne'
  have hsep := (hasAposterioriSignalSep_iff y hθ hMc hW_lt hmε).mp hA4
  have hratio : (withinSeparation y θ).toReal / ((spectralFloor y θ).toReal + ε) <
      (2 * Real.sqrt (θ * (1 - θ))) *
        ((betweenSeparation y θ).toReal / ((spectralCeiling y θ).toReal + ε)) := by
    have hmul := mul_lt_mul_of_pos_left hsep (mul_pos hrt_pos hmε)
    have h1 : (2 * Real.sqrt (θ * (1 - θ)) * ((spectralFloor y θ).toReal + ε)) *
        (1 / (2 * Real.sqrt (θ * (1 - θ))) *
          (((spectralCeiling y θ).toReal + ε) / ((spectralFloor y θ).toReal + ε)) *
          (withinSeparation y θ).toReal) =
        ((spectralCeiling y θ).toReal + ε) * (withinSeparation y θ).toReal := by
      field_simp [hrt0, hmε.ne']
    rw [h1] at hmul; rw [mul_div_assoc', div_lt_div_iff₀ hmε hMε]; linarith
  have hnorm_A4 : W < 4 * θ * (1 - θ) * S := by
    have hsq := pow_lt_pow_left₀ hratio
      (div_nonneg (EReal.toReal_nonneg (withinSeparation_nonneg y hθ)) hmε.le) two_ne_zero
    have hrhs : ((2 * Real.sqrt (θ * (1 - θ))) *
        ((betweenSeparation y θ).toReal / ((spectralCeiling y θ).toReal + ε))) ^ 2 =
        4 * θ * (1 - θ) * S := by
      dsimp [S]; rw [mul_pow, mul_pow, div_pow,
        Real.sq_sqrt (mul_nonneg hθ.1.le (sub_nonneg.mpr hθ.2.le))]; ring
    rwa [div_pow, hrhs] at hsq
  have hS0 : 0 ≤ S := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hW0 : 0 ≤ W := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hmin_pos : 0 < min θ (1 - θ) := lt_min hθ.1 (sub_pos.mpr hθ.2)
  have hmax_pos : 0 < max θ (1 - θ) := hθ.1.trans_le (le_max_left _ _)
  have hc_and_contrast : 0 < c ∧
      (∀ ν ∈ Set.Ioo θ 1, 2 * c ≤ rightCuspContrast θ S W ν) ∧
      (∀ ν ∈ Set.Ioo 0 θ, 2 * c ≤ leftCuspContrast θ S W ν) := by
    dsimp [c]; split_ifs with hW_zero
    · have hS_pos : 0 < S :=
        pos_of_mul_pos_right (hW_zero ▸ hnorm_A4) (by nlinarith [hθ.1, hθ.2])
      refine ⟨by positivity, fun ν hν ↦ ?_, fun ν hν ↦ ?_⟩
      · rw [rightCuspContrast_def, hW_zero, mul_zero, sub_zero]
        nlinarith [min_le_left θ (1 - θ),
          (le_div_iff₀ (hθ.1.trans hν.1)).mpr (by nlinarith [hθ.1, hν.2] : θ * ν ≤ θ)]
      · rw [leftCuspContrast_def, hW_zero, mul_zero, sub_zero]
        nlinarith [min_le_right θ (1 - θ), (le_div_iff₀ (sub_pos.mpr (hν.2.trans hθ.2))).mpr
          (by nlinarith [hν.1, hθ.2] : (1 - θ) * (1 - ν) ≤ 1 - θ)]
    · have hW_pos : 0 < W := lt_of_le_of_ne hW0 (Ne.symm hW_zero)
      set d := 2 * Real.sqrt (θ * (1 - θ) * S * W) - W
      have hd_pos : 0 < d := by
        dsimp [d]; rw [sub_pos]; refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
        rw [mul_pow, Real.sq_sqrt (by nlinarith [hθ.1, hθ.2])]; nlinarith
      refine ⟨div_pos hd_pos (by positivity), fun ν hν ↦ ?_, fun ν hν ↦ ?_⟩
      · exact (by ring : 2 * (d / (2 * max θ (1 - θ))) = d / max θ (1 - θ)).trans_le
          ((div_le_div_of_nonneg_left hd_pos.le (sub_pos.mpr hθ.2) (le_max_right _ _)).trans
            (rightCuspContrast_ge_of_pos_noise hθ hS0 hW_pos hν))
      · rw [leftCuspContrast_eq_rightCuspContrast_one_sub]
        have h1 := rightCuspContrast_ge_of_pos_noise (θ := 1 - θ) (ν := 1 - ν)
          ⟨sub_pos.mpr hθ.2, by linarith [hθ.1]⟩ hS0 hW_pos ⟨by linarith [hν.2], by linarith [hν.1]⟩
        rw [sub_sub_cancel, show (1 - θ) * θ = θ * (1 - θ) by ring] at h1
        exact (by ring : 2 * (d / (2 * max θ (1 - θ))) = d / max θ (1 - θ)).trans_le
          ((div_le_div_of_nonneg_left hd_pos.le hθ.1 (le_max_left _ _)).trans h1)
  exact ⟨hc_and_contrast.1, fun ν hν ↦ cusp_pointwise_from_contrasts y hθ hA1 hW_lt hε hreg hν
    (fun hgt ↦ hc_and_contrast.2.1 ν ⟨hgt, hν.2⟩) (fun hlt ↦ hc_and_contrast.2.2 ν ⟨hν.1, hlt⟩)⟩

/-- Asymptotic global cusp minimum across all `ν ∈ (0, 1)` under Assumptions `(A1)` and `(A4)`. -/
theorem exists_global_cusp_qmlObj_of_hasAposterioriSignalSep [NeZero q] {θ ε : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hε : 0 ≤ ε) (hreg : 0 < ε ∨ HasPosDefSecondMoment y θ)
    (hA1 : HasBoundedSecondMoment y θ) (hA4 : HasAposterioriSignalSep y θ ε) :
    ∃ c > 0, ∀ ν ∈ Set.Ioo 0 1,
      ((c * |ν - θ| : ℝ) : EReal) ≤
        Filter.liminf (fun n ↦ (qmlObj y ε n ν - qmlObj y ε n θ : EReal)) Filter.atTop ∧
      c * |ν - θ| ≤ Filter.liminf (fun n ↦ qmlObj y ε n ν - qmlObj y ε n θ) Filter.atTop := by
  obtain ⟨hc, hmain⟩ := liminf_qmlObj_sub_global_explicit y hθ hε hreg hA1 hA4
  exact ⟨_, hc, fun ν hν ↦ ⟨(hmain ν hν).2.2.1, (hmain ν hν).2.2.2⟩⟩

private lemma exists_subseq_tendsto_ne_of_not_tendsto_Icc {a b θ : ℝ} {u : ℕ → ℝ}
    (hu : ∀ᶠ n in Filter.atTop, u n ∈ Set.Icc a b)
    (hnot : ¬ Filter.Tendsto u Filter.atTop (nhds θ)) :
    ∃ ν_bar ∈ Set.Icc a b, ν_bar ≠ θ ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ Filter.Tendsto (u ∘ σ) Filter.atTop (nhds ν_bar) := by
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨r, hr_pos, hfreq⟩ := hnot
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hu
  let φ : ℕ → ℕ := fun k ↦ Nat.recOn k (Classical.choose (hfreq N₀))
    (fun _ m ↦ Classical.choose (hfreq (m + 1)))
  have hφ_step : ∀ k, φ k < φ (k + 1) := fun k ↦ (Classical.choose_spec (hfreq (φ k + 1))).1
  have hφ_ge : ∀ k, N₀ ≤ φ k := fun k ↦ Nat.recOn k (Classical.choose_spec (hfreq N₀)).1
    (fun k ih ↦ ih.trans (hφ_step k).le)
  have hφ_dist : ∀ k, r ≤ dist (u (φ k)) θ := fun k ↦ by
    cases k <;> [exact (Classical.choose_spec (hfreq N₀)).2;
      exact (Classical.choose_spec (hfreq (φ _ + 1))).2]
  obtain ⟨ν_bar, hν_mem, ψ, hψ_mono, hψ_tend⟩ :=
    isCompact_Icc.tendsto_subseq (x := u ∘ φ) (fun k ↦ hN₀ (φ k) (hφ_ge k))
  refine ⟨ν_bar, hν_mem, ?_, φ ∘ ψ, (strictMono_nat_of_lt_succ hφ_step).comp hψ_mono, hψ_tend⟩
  rintro rfl; obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hψ_tend r hr_pos
  exact (hM M le_rfl).not_ge (hφ_dist (ψ M))

private lemma tendsto_if_mem_range_subseq {σ : ℕ → ℕ} (hσ : StrictMono σ)
    {u ref : ℕ → ℝ} {L : ℝ} [DecidablePred (· ∈ Set.range σ)]
    (hu : Filter.Tendsto (u ∘ σ) Filter.atTop (nhds L))
    (href : Filter.Tendsto ref Filter.atTop (nhds L)) :
    (∀ m, (if σ m ∈ Set.range σ then u (σ m) else ref (σ m)) = u (σ m)) ∧
      Filter.Tendsto (fun n ↦ if n ∈ Set.range σ then u n else ref n) Filter.atTop (nhds L) := by
  refine ⟨fun m ↦ by simp, Filter.tendsto_def.mpr fun U hU ↦ ?_⟩
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hu.eventually hU)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (href.eventually hU)
  refine Filter.eventually_atTop.mpr ⟨max N₁ (σ M), fun n hn ↦ ?_⟩
  change (if n ∈ Set.range σ then u n else ref n) ∈ U; split_ifs with hr
  · obtain ⟨m, rfl⟩ := hr; exact hM m (hσ.le_iff_le.mp ((le_max_right N₁ (σ M)).trans hn))
  · exact hN₁ n ((le_max_left N₁ (σ M)).trans hn)

private lemma false_of_subseq_liminf_pos {θ ε c : ℝ} (hc : 0 < c)
    {θ_hat ν : ℕ → ℝ} {σ : ℕ → ℕ} (hσ : StrictMono σ) (hν_eq : ∀ m, ν (σ m) = θ_hat (σ m))
    (hmin_le : ∀ᶠ n : ℕ in Filter.atTop,
      qmlObj y ε n (θ_hat n) ≤ qmlObj y ε n ((Nat.floor (θ * (n : ℝ)) : ℝ) / (n : ℝ)))
    (hgrid_θ : Filter.Tendsto
      (fun n : ℕ ↦ qmlObj y ε n ((Nat.floor (θ * (n : ℝ)) : ℝ) / (n : ℝ)) - qmlObj y ε n θ)
      Filter.atTop (nhds 0))
    (hlim : (c : EReal) ≤
      Filter.liminf (fun n ↦ (qmlObj y ε n (ν n) - qmlObj y ε n θ : EReal)) Filter.atTop) :
    False := by
  simp_rw [← EReal.coe_sub] at hlim
  have hev_lo := Filter.eventually_lt_of_lt_liminf
    ((EReal.coe_lt_coe_iff.mpr (half_lt_self hc)).trans_le hlim)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hmin_le.and (hev_lo.and (hgrid_θ.eventually (gt_mem_nhds (by positivity : 0 < c / 4)))))
  obtain ⟨h1, h2, h3⟩ := hN (σ N) (hσ.id_le N)
  rw [EReal.coe_lt_coe_iff, hν_eq N] at h2; linarith

private lemma false_of_subseq_tendsto_interior_ne [NeZero q] {θ ε c ν_bar : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hM : HasBoundedSecondMoment y θ) (hW : withinSeparation y θ < ⊤)
    (hε : 0 ≤ ε) (hreg : 0 < ε ∨ HasPosDefSecondMoment y θ)
    (hc : 0 < c) (hν_Ioo : ν_bar ∈ Set.Ioo 0 1) (hν_ne : ν_bar ≠ θ)
    (hcusp : ((c * |ν_bar - θ| : ℝ) : EReal) ≤
      Filter.liminf (fun n ↦ (qmlObj y ε n ν_bar - qmlObj y ε n θ : EReal)) Filter.atTop)
    {θ_hat : ℕ → ℝ} {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hσ_tend : Filter.Tendsto (θ_hat ∘ σ) Filter.atTop (nhds ν_bar))
    (hmin_le : ∀ᶠ n : ℕ in Filter.atTop,
      qmlObj y ε n (θ_hat n) ≤ qmlObj y ε n ((Nat.floor (θ * (n : ℝ)) : ℝ) / (n : ℝ)))
    (hgrid_θ : Filter.Tendsto
      (fun n : ℕ ↦ qmlObj y ε n ((Nat.floor (θ * (n : ℝ)) : ℝ) / (n : ℝ)) - qmlObj y ε n θ)
      Filter.atTop (nhds 0)) :
    False := by
  classical
  obtain ⟨hν_eq, hν_tend⟩ :=
    tendsto_if_mem_range_subseq hσ hσ_tend (tendsto_const_nhds (x := ν_bar))
  have hlim := liminf_add_tendsto_zero_ge (u := fun n ↦ qmlObj y ε n ν_bar - qmlObj y ε n θ)
    (fun n ↦ qmlObj y ε n (if n ∈ Set.range σ then θ_hat n else ν_bar) - qmlObj y ε n θ)
    (by simpa only [EReal.coe_sub] using hcusp)
    (tendsto_qmlObj_sub_of_tendsto y hθ hM hW hε hreg hν_Ioo hν_tend)
    (Filter.Eventually.of_forall fun n ↦ by linarith)
  simp_rw [EReal.coe_sub] at hlim
  exact false_of_subseq_liminf_pos y (mul_pos hc (abs_pos.mpr (sub_ne_zero.mpr hν_ne)))
    hσ hν_eq hmin_le hgrid_θ hlim

private lemma floor_theta_mem_fullGrid_eventually {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    ∀ᶠ n : ℕ in Filter.atTop, ((Nat.floor (θ * (n : ℝ)) : ℝ) / (n : ℝ)) ∈ fullGrid n := by
  filter_upwards [macroBlock_nonempty_eventually le_rfl hθ.1 hθ.2.le,
    macroBlock_nonempty_eventually hθ.1.le hθ.2 le_rfl] with n h1 h2
  have a1 : 0 < Nat.floor (θ * (n : ℝ)) := by simpa using floor_lt_of_nonempty hθ.2.le h1
  have a2 : Nat.floor (θ * (n : ℝ)) < n := by simpa using floor_lt_of_nonempty le_rfl h2
  rw [fullGrid_def]; exact ⟨Nat.floor (θ * (n : ℝ)), by omega, by omega, rfl⟩

/-- Consistency of every trimmed QML breakpoint estimator on `trimmedGrid n δ` for
`δ ∈ (0, min θ (1 - θ))` under Assumptions `(A1)` and `(A4)`. -/
theorem tendsto_trimmed_qml_of_hasAposterioriSignalSep [NeZero q] {θ ε δ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hε : 0 ≤ ε) (hreg : 0 < ε ∨ HasPosDefSecondMoment y θ)
    (hA1 : HasBoundedSecondMoment y θ) (hA4 : HasAposterioriSignalSep y θ ε)
    (hδ : δ ∈ Set.Ioo 0 (min θ (1 - θ))) {θ_hat : ℕ → ℝ}
    (hmin : ∀ᶠ n in Filter.atTop,
      θ_hat n ∈ trimmedGrid n δ ∧ IsMinOn (qmlObj y ε n) (trimmedGrid n δ) (θ_hat n)) :
    Filter.Tendsto θ_hat Filter.atTop (nhds θ) := by
  have hW_lt := withinSeparation_lt_top_of_hasAposterioriSignalSep y hθ hε hreg hA4
  obtain ⟨c, hc_pos, hcusp⟩ := exists_global_cusp_qmlObj_of_hasAposterioriSignalSep y hθ hε hreg
    hA1 hA4
  have hθ_tend := tendsto_floor_mul_div hθ.1.le
  have hθ_trim : ∀ᶠ n : ℕ in Filter.atTop,
      ((Nat.floor (θ * (n : ℝ)) : ℝ) / (n : ℝ)) ∈ trimmedGrid n δ := by
    filter_upwards [floor_theta_mem_fullGrid_eventually hθ, hθ_tend.eventually
      (Ioo_mem_nhds (hδ.2.trans_le (min_le_left _ _))
        (show θ < 1 - δ by linarith [hδ.2.trans_le (min_le_right θ (1 - θ))]))] with n hg hIoo
    rw [trimmedGrid_def, Set.mem_inter_iff]; exact ⟨hg, hIoo.1.le, hIoo.2.le⟩
  by_contra hnot
  obtain ⟨ν_bar, hν_Icc, hν_ne, σ, hσ_mono, hσ_tend⟩ :=
    exists_subseq_tendsto_ne_of_not_tendsto_Icc
      (hmin.mono fun n hn ↦ ((trimmedGrid_def n δ ▸ hn.1 : _ ∧ _).2)) hnot
  have hν_Ioo : ν_bar ∈ Set.Ioo 0 1 := ⟨hδ.1.trans_le hν_Icc.1, by linarith [hδ.1, hν_Icc.2]⟩
  exact false_of_subseq_tendsto_interior_ne y hθ hA1 hW_lt hε hreg hc_pos hν_Ioo hν_ne
    (hcusp ν_bar hν_Ioo).1 hσ_mono hσ_tend
    (by filter_upwards [hmin, hθ_trim] with n hm ht using hm.2 ht)
    (tendsto_qmlObj_sub_of_tendsto y hθ hA1 hW_lt hε hreg hθ hθ_tend)

/-- Unregularized (`ε = 0`) consistency of every trimmed QML breakpoint estimator under
Assumptions `(PD)`, `(A1)`, and `(A4)`. -/
theorem tendsto_trimmed_qml_zero_ridge [NeZero q] {θ δ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hPD : HasPosDefSecondMoment y θ)
    (hA1 : HasBoundedSecondMoment y θ) (hA4 : HasAposterioriSignalSep y θ 0)
    (hδ : δ ∈ Set.Ioo 0 (min θ (1 - θ))) {θ_hat : ℕ → ℝ}
    (hmin : ∀ᶠ n in Filter.atTop,
      θ_hat n ∈ trimmedGrid n δ ∧ IsMinOn (qmlObj y 0 n) (trimmedGrid n δ) (θ_hat n)) :
    Filter.Tendsto θ_hat Filter.atTop (nhds θ) :=
  tendsto_trimmed_qml_of_hasAposterioriSignalSep y hθ le_rfl (Or.inr hPD) hA1 hA4 hδ hmin

private lemma floor_mul_eq_of_mem_fullGrid {n : ℕ} {u : ℝ} (hu : u ∈ fullGrid n) :
    (Nat.floor (u * (n : ℝ)) : ℝ) / (n : ℝ) = u ∧ 1 ≤ Nat.floor (u * (n : ℝ)) ∧
      Nat.floor (u * (n : ℝ)) < n := by
  rw [fullGrid_def] at hu; obtain ⟨k, hk1, hk2, rfl⟩ := hu
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [div_mul_cancel₀ _ hn_pos.ne', Nat.floor_natCast]; exact ⟨rfl, hk1, by omega⟩

private lemma tendsto_qmlFloorRemainder_of_mem_fullGrid [NeZero q] {θ ε : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hM : HasBoundedSecondMoment y θ) (hW : withinSeparation y θ < ⊤)
    (hε : 0 < ε) {ν : ℕ → ℝ} (hgrid : ∀ᶠ n in Filter.atTop, ν n ∈ fullGrid n) :
    Filter.Tendsto (fun n ↦ qmlFloorRemainder y ε n θ (ν n)) Filter.atTop (nhds 0) := by
  have hθ_err := (tendsto_floor_err_mul_log_det_diff_zero y hθ hM hW hε.le (Or.inl hε) hθ).neg
  rw [neg_zero] at hθ_err
  exact hθ_err.congr' (hgrid.mono fun n hn ↦ by
    dsimp only
    rw [qmlFloorRemainder_def, (floor_mul_eq_of_mem_fullGrid hn).1, sub_self, zero_mul, zero_sub])

private lemma endpoint_norm_perturbation {Pmov Plim Q : ℕ → Matrix (Fin q) (Fin q) ℝ} {M dB : ℝ}
    (hop_diff : Filter.Tendsto (fun n ↦ Matrix.spectralNorm (Pmov n - Plim n))
      Filter.atTop (nhds 0))
    (hop_lim : Filter.limsup (fun n ↦ (Matrix.spectralNorm (Plim n) : EReal))
      Filter.atTop ≤ (M : EReal))
    (hfrob_lim : open scoped Matrix.Norms.Frobenius in
      (dB : EReal) ≤ Filter.liminf (fun n ↦ (‖Plim n - Q n‖ : EReal)) Filter.atTop) :
    Filter.limsup (fun n ↦ (Matrix.spectralNorm (Pmov n) : EReal)) Filter.atTop ≤ (M : EReal) ∧
      (open scoped Matrix.Norms.Frobenius in
        (dB : EReal) ≤ Filter.liminf (fun n ↦ (‖Pmov n - Q n‖ : EReal)) Filter.atTop) := by
  open scoped Matrix.Norms.Frobenius in
  refine ⟨?_, ?_⟩
  · have hpt : ∀ n, (Matrix.spectralNorm (Pmov n) : EReal) ≤
        (Matrix.spectralNorm (Pmov n - Plim n) : EReal) +
          (Matrix.spectralNorm (Plim n) : EReal) := fun n ↦ by
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      have h := Matrix.spectralNorm_add_le (Pmov n - Plim n) (Plim n); rwa [sub_add_cancel] at h
    refine ((Filter.limsup_le_limsup (Filter.Eventually.of_forall hpt)).trans
      (limsup_ereal_add_le_of_nonneg
        (fun _ ↦ EReal.coe_nonneg.mpr (Matrix.spectralNorm_nonneg _))
        (fun _ ↦ EReal.coe_nonneg.mpr (Matrix.spectralNorm_nonneg _)))).trans ?_
    rw [(EReal.tendsto_coe.mpr hop_diff).limsup_eq, EReal.coe_zero, zero_add]; exact hop_lim
  · have hbound : ∀ n, ‖Pmov n - Plim n‖ ≤
        Real.sqrt q * Matrix.spectralNorm (Pmov n - Plim n) := fun n ↦ by
      open scoped Matrix.Norms.L2Operator in
      have h1 := Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm (Pmov n - Plim n)
      rwa [Fintype.card_fin, ← Matrix.spectralNorm_eq_l2OpNorm] at h1
    have hlim0 : Filter.Tendsto (fun n ↦ Real.sqrt q * Matrix.spectralNorm (Pmov n - Plim n))
        Filter.atTop (nhds 0) := by
      have h := hop_diff.const_mul (Real.sqrt q); rw [mul_zero] at h; exact h.congr fun _ ↦ rfl
    have hneg0 : Filter.Tendsto (fun n ↦ -‖Pmov n - Plim n‖) Filter.atTop (nhds 0) := by
      have h := (squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim0).neg
      rw [neg_zero] at h; exact h.congr fun _ ↦ rfl
    exact liminf_add_tendsto_zero_ge (fun n ↦ ‖Pmov n - Q n‖) hfrob_lim hneg0
      (Filter.Eventually.of_forall fun n ↦ by
        have htri := norm_add_le (Plim n - Pmov n) (Pmov n - Q n)
        rw [sub_add_sub_cancel, norm_sub_rev (Plim n) (Pmov n)] at htri; linarith)

private lemma tendsto_endpoint_rem_sub_jensenGap_zero
    {B C M_lim : ℕ → Matrix (Fin q) (Fin q) ℝ} {t num2 w2 rem : ℕ → ℝ} {C₀ d₂ : ℝ}
    (hcomb : ∀ᶠ n in Filter.atTop, (1 - t n) • B n + t n • C n = M_lim n)
    (ht_nonneg : ∀ᶠ n in Filter.atTop, 0 ≤ t n)
    (ht_eq : ∀ᶠ n in Filter.atTop, t n = num2 n / w2 n)
    (hlog_diff : Filter.Tendsto (fun n ↦ |Real.log (B n).det - Real.log (M_lim n).det|)
      Filter.atTop (nhds 0))
    (hM_bd : ∀ᶠ n in Filter.atTop, |Real.log (M_lim n).det| ≤ C₀)
    (hnum0 : Filter.Tendsto num2 Filter.atTop (nhds 0))
    (hw2 : Filter.Tendsto w2 Filter.atTop (nhds d₂)) (hd₂ : d₂ ≠ 0)
    (hnumC : Filter.Tendsto (fun n ↦ num2 n * |Real.log (C n).det|) Filter.atTop (nhds 0))
    (hrem0 : Filter.Tendsto rem Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ rem n - w2 n * jensenGapLogDet (B n) (C n) (t n))
      Filter.atTop (nhds 0) := by
  have ht0 : Filter.Tendsto t Filter.atTop (nhds 0) := by
    have h := tendsto_div_nhds hnum0 hw2 hd₂; rw [zero_div] at h
    exact h.congr' (Filter.EventuallyEq.symm ht_eq)
  have htC : Filter.Tendsto (fun n ↦ t n * |Real.log (C n).det|) Filter.atTop (nhds 0) := by
    have h := tendsto_div_nhds hnumC hw2 hd₂; rw [zero_div] at h
    exact h.congr' (ht_eq.mono fun n hn ↦ by dsimp only; rw [hn, div_mul_eq_mul_div])
  have hfirst : Filter.Tendsto (fun n ↦ Real.log (M_lim n).det - Real.log (B n).det)
      Filter.atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by rw [sub_zero, Real.norm_eq_abs, abs_sub_comm]) hlog_diff
  have ht0_mul : Filter.Tendsto (fun n ↦ |t n| * (C₀ + 1)) Filter.atTop (nhds 0) := by
    have h := (ht0.abs).mul_const (C₀ + 1); rw [abs_zero, zero_mul] at h
    exact h.congr fun _ ↦ rfl
  have htB : Filter.Tendsto (fun n ↦ t n * Real.log (B n).det) Filter.atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht0_mul
    filter_upwards [hM_bd, hlog_diff.eventually (gt_mem_nhds one_pos)] with n hnM hnd
    rw [sub_zero, Real.norm_eq_abs, abs_mul]
    have htri := abs_add_le (Real.log (B n).det - Real.log (M_lim n).det) (Real.log (M_lim n).det)
    rw [sub_add_cancel] at htri; exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have htC_signed : Filter.Tendsto (fun n ↦ t n * Real.log (C n).det) Filter.atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htC
    filter_upwards [ht_nonneg] with n h; rw [sub_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg h]
  have hsum := (hfirst.add htB).sub htC_signed; rw [add_zero, sub_zero] at hsum
  have hgap : Filter.Tendsto (fun n ↦ jensenGapLogDet (B n) (C n) (t n))
      Filter.atTop (nhds 0) := hsum.congr' (hcomb.mono fun n hn ↦ by
    dsimp only; rw [jensenGapLogDet_def, hn]; ring)
  have hw_gap : Filter.Tendsto (fun n ↦ w2 n * jensenGapLogDet (B n) (C n) (t n))
      Filter.atTop (nhds 0) := by
    have h := hw2.mul hgap; rw [mul_zero] at h; exact h.congr fun _ ↦ rfl
  have hout := hrem0.sub hw_gap; rw [sub_zero] at hout; exact hout.congr fun _ ↦ rfl

/-- Right-endpoint asymptotic positive gap for `qmlObj y ε n (ν n) - qmlObj y ε n θ` along any
grid sequence `fullGrid n ∋ ν n → 1` when `0 < ε`. -/
theorem liminf_qmlObj_sub_at_one_ge [NeZero q] {θ ε : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hM : HasBoundedSecondMoment y θ) (hW : withinSeparation y θ < ⊤)
    (hε : 0 < ε) {ν : ℕ → ℝ} (hgrid : ∀ᶠ n in Filter.atTop, ν n ∈ fullGrid n)
    (hν : Filter.Tendsto ν Filter.atTop (nhds 1)) :
    let M := (spectralCeiling y θ).toReal; let dB := (betweenSeparation y θ).toReal
    (((θ * (1 - θ)) / (2 * (M + ε) ^ 2) * dB ^ 2 : ℝ) : EReal) ≤
      Filter.liminf (fun n ↦ (qmlObj y ε n (ν n) - qmlObj y ε n θ : EReal)) Filter.atTop := by
  intro M dB; simp_rw [← EReal.coe_sub]
  obtain ⟨_, _, hMε, _, hM_eq, hdB_eq, _⟩ := sep_toReal_facts y hθ hM hW hε.le (Or.inl hε)
  have hkθ_lim := tendsto_floor_mul_div hθ.1.le
  have hkν_lim : Filter.Tendsto (fun n : ℕ ↦ (Nat.floor (ν n * (n : ℝ)) : ℝ) / (n : ℝ))
      Filter.atTop (nhds 1) :=
    hν.congr' (hgrid.mono fun n hn ↦ (floor_mul_eq_of_mem_fullGrid hn).1.symm)
  have hev_ord : ∀ᶠ n : ℕ in Filter.atTop, θ < ν n ∧ ν n < 1 ∧ 0 < Nat.floor (θ * (n : ℝ)) ∧
      Nat.floor (θ * (n : ℝ)) < Nat.floor (ν n * (n : ℝ)) ∧ Nat.floor (ν n * (n : ℝ)) < n := by
    filter_upwards [hgrid, macroBlock_nonempty_eventually le_rfl hθ.1 hθ.2.le,
      hkθ_lim.eventually (gt_mem_nhds (by linarith [hθ.2] : θ < (θ + 1) / 2)),
      hν.eventually (lt_mem_nhds (by linarith [hθ.2] : (θ + 1) / 2 < 1))] with n hg h0 hkθ_lt hν_gt
    obtain ⟨heq, _, hkn⟩ := floor_mul_eq_of_mem_fullGrid hg
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    exact ⟨by linarith [hθ.2], (fullGrid_subset_Ioo n hg).2,
      by simpa using floor_lt_of_nonempty hθ.2.le h0,
      Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hn_pos).mp (by rw [heq]; linarith)), hkn⟩
  obtain ⟨hlam1_Icc, hw1_tend⟩ := tendsto_ratio_jensen_weight_sub hkθ_lim hkν_lim one_ne_zero
    (hev_ord.mono fun n hn ↦ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr hn.2.2.2.1.le,
      Nat.cast_pos.mpr (hn.2.2.1.trans hn.2.2.2.1), by omega⟩)
  rw [div_one] at hw1_tend
  have hpert := endpoint_norm_perturbation
    (tendsto_spectralNorm_empSecondMoment_theta_right_one y hθ hM hW hgrid hν)
    (hM_eq ▸ spectralCeiling_ge y (isBreakAnchored_right_one hθ.2))
    (by open scoped Matrix.Norms.Frobenius in
      simpa only [norm_sub_rev (empSecondMoment y _ θ 1)] using
        (hdB_eq ▸ betweenSeparation_le y (crossRegimePairs_endpoints hθ)))
  have hG1 := liminf_weighted_jensenGap_add_ridge_ge
    (fun n ↦ posSemidef_empSecondMoment y n 0 θ) (fun n ↦ posSemidef_empSecondMoment y n θ (ν n))
    (mul_pos hθ.1 (sub_pos.mpr hθ.2)) hMε (EReal.toReal_nonneg (betweenSeparation_nonneg y θ))
    (Filter.Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    hlam1_Icc hw1_tend
    (Filter.Eventually.of_forall fun n ↦
      ⟨empSecondMoment_add_ridge_posDef y n 0 θ hε,
       empSecondMoment_add_ridge_posDef y n θ (ν n) hε⟩)
    (hM_eq ▸ spectralCeiling_ge y (isBreakAnchored_zero_left hθ.1)) hpert.1
    (by open scoped Matrix.Norms.Frobenius in
      simpa only [norm_sub_rev (empSecondMoment y _ θ _)] using hpert.2)
  let lam2 : ℕ → ℝ := fun n ↦
    ((n : ℝ) - (Nat.floor (ν n * (n : ℝ)) : ℝ)) / ((n : ℝ) - (Nat.floor (θ * (n : ℝ)) : ℝ))
  have hlam2_eq : ∀ᶠ n : ℕ in Filter.atTop,
      lam2 n = (1 - ν n) / (((n : ℝ) - (Nat.floor (θ * (n : ℝ)) : ℝ)) / (n : ℝ)) := by
    filter_upwards [hgrid, hev_ord] with n hg hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnk0 : (n : ℝ) - (Nat.floor (θ * (n : ℝ)) : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt (Nat.cast_lt.mpr (hn.2.2.2.1.trans hn.2.2.2.2)))
    rw [← (floor_mul_eq_of_mem_fullGrid hg).1]; dsimp [lam2]
    set X : ℝ := (Nat.floor (θ * (n : ℝ)) : ℝ); set Y : ℝ := (Nat.floor (ν n * (n : ℝ)) : ℝ)
    field_simp [hn0, hnk0]
  have h1ν : Filter.Tendsto (fun n : ℕ ↦ 1 - ν n) Filter.atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hν; rw [sub_self] at h
    exact h.congr fun _ ↦ rfl
  obtain ⟨Cθ, _, hCθ⟩ := eventually_log_det_zero_one_abs_le y hθ hM hW hε.le (Or.inl hε) hθ
  have hrem := tendsto_endpoint_rem_sub_jensenGap_zero
    (hev_ord.mono fun n hn ↦ by
      simpa only [one_mul, Nat.floor_natCast] using empSecondMoment_add_ridge_union y ε
        hn.1.le hn.2.1.le le_rfl hn.2.2.2.1 (by simpa using hn.2.2.2.2))
    (hev_ord.mono fun n hn ↦ by
      have hk1 : (Nat.floor (θ * (n : ℝ)) : ℝ) < Nat.floor (ν n * (n : ℝ)) :=
        Nat.cast_lt.mpr hn.2.2.2.1
      have hk2 : (Nat.floor (ν n * (n : ℝ)) : ℝ) < n := Nat.cast_lt.mpr hn.2.2.2.2
      exact div_nonneg (by linarith) (by linarith))
    hlam2_eq (tendsto_abs_log_det_empSecondMoment_theta_right_one y hθ hM hW hε hgrid hν)
    (hCθ.mono fun _ h ↦ h.2) h1ν (tendsto_sub_floor_div hθ.1.le) (sub_pos.mpr hθ.2).ne'
    (tendsto_one_sub_mul_abs_log_det_right_zero y hθ hM hW hε hgrid hν)
    (tendsto_qmlFloorRemainder_of_mem_fullGrid y hθ hM hW hε hgrid)
  exact liminf_add_tendsto_zero_ge (fun n ↦ qmlObj y ε n (ν n) - qmlObj y ε n θ) hG1 hrem
    (hev_ord.mono fun n hn ↦ by
      have hid := qmlObj_sub_eq_two_jensenGap_right y ε hθ.1.le hn.1.le hn.2.1.le
        hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2
      dsimp only at hid; linarith)

/-- Left-endpoint asymptotic positive gap for `qmlObj y ε n (ν n) - qmlObj y ε n θ` along any
grid sequence `fullGrid n ∋ ν n → 0` when `0 < ε`. -/
theorem liminf_qmlObj_sub_at_zero_ge [NeZero q] {θ ε : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hM : HasBoundedSecondMoment y θ) (hW : withinSeparation y θ < ⊤)
    (hε : 0 < ε) {ν : ℕ → ℝ} (hgrid : ∀ᶠ n in Filter.atTop, ν n ∈ fullGrid n)
    (hν : Filter.Tendsto ν Filter.atTop (nhds 0)) :
    let M := (spectralCeiling y θ).toReal; let dB := (betweenSeparation y θ).toReal
    (((θ * (1 - θ)) / (2 * (M + ε) ^ 2) * dB ^ 2 : ℝ) : EReal) ≤
      Filter.liminf (fun n ↦ (qmlObj y ε n (ν n) - qmlObj y ε n θ : EReal)) Filter.atTop := by
  intro M dB; simp_rw [← EReal.coe_sub]
  obtain ⟨_, _, hMε, _, hM_eq, hdB_eq, _⟩ := sep_toReal_facts y hθ hM hW hε.le (Or.inl hε)
  have hkθ_lim := tendsto_floor_mul_div hθ.1.le
  have hkν_lim : Filter.Tendsto (fun n : ℕ ↦ (Nat.floor (ν n * (n : ℝ)) : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) :=
    hν.congr' (hgrid.mono fun n hn ↦ (floor_mul_eq_of_mem_fullGrid hn).1.symm)
  have hev_ord : ∀ᶠ n : ℕ in Filter.atTop, 0 < ν n ∧ ν n < θ ∧ 0 < Nat.floor (ν n * (n : ℝ)) ∧
      Nat.floor (ν n * (n : ℝ)) < Nat.floor (θ * (n : ℝ)) ∧ Nat.floor (θ * (n : ℝ)) < n := by
    filter_upwards [hgrid, macroBlock_nonempty_eventually hθ.1.le hθ.2 le_rfl,
      hkθ_lim.eventually (lt_mem_nhds (half_lt_self hθ.1)),
      hν.eventually (gt_mem_nhds (half_pos hθ.1))] with n hg h1 hkθ_gt hν_lt
    obtain ⟨heq, hk1, _⟩ := floor_mul_eq_of_mem_fullGrid hg
    have a2 : Nat.floor (θ * (n : ℝ)) < n := by simpa using floor_lt_of_nonempty le_rfl h1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    exact ⟨(fullGrid_subset_Ioo n hg).1, by linarith [hθ.1], by omega,
      Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hn_pos).mp (by rw [heq]; linarith)), a2⟩
  have hnkν : Filter.Tendsto
      (fun n : ℕ ↦ ((n : ℝ) - (Nat.floor (ν n * (n : ℝ)) : ℝ)) / (n : ℝ))
      Filter.atTop (nhds 1) := by
    have h0 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hkν_lim).congr fun _ ↦ rfl
    rw [sub_zero] at h0; refine h0.congr' (hev_ord.mono fun n hn ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only; set Y : ℝ := (Nat.floor (ν n * (n : ℝ)) : ℝ); field_simp [hn0]
  obtain ⟨hmu1_Icc, hw1_tend⟩ := tendsto_ratio_jensen_weight_div
    (tendsto_sub_floor_div hθ.1.le) hnkν one_ne_zero
    (hev_ord.mono fun n hn ↦ by
      have hk1 : (Nat.floor (ν n * (n : ℝ)) : ℝ) < Nat.floor (θ * (n : ℝ)) :=
        Nat.cast_lt.mpr hn.2.2.2.1
      have hk2 : (Nat.floor (θ * (n : ℝ)) : ℝ) < n := Nat.cast_lt.mpr hn.2.2.2.2
      exact ⟨by linarith, by linarith, by linarith, by omega⟩)
  rw [div_one, sub_sub_cancel, mul_comm] at hw1_tend
  have hpert := endpoint_norm_perturbation
    (tendsto_spectralNorm_empSecondMoment_left_zero_theta y hθ hM hW hgrid hν)
    (hM_eq ▸ spectralCeiling_ge y (isBreakAnchored_zero_left hθ.1))
    (hdB_eq ▸ betweenSeparation_le y (crossRegimePairs_endpoints hθ))
  have hG1 := liminf_weighted_jensenGap_add_ridge_ge
    (fun n ↦ posSemidef_empSecondMoment y n (ν n) θ) (fun n ↦ posSemidef_empSecondMoment y n θ 1)
    (mul_pos hθ.1 (sub_pos.mpr hθ.2)) hMε (EReal.toReal_nonneg (betweenSeparation_nonneg y θ))
    (hev_ord.mono fun n hn ↦ div_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr (hn.2.2.2.1.trans hn.2.2.2.2).le)) (Nat.cast_nonneg _))
    hmu1_Icc hw1_tend
    (Filter.Eventually.of_forall fun n ↦
      ⟨empSecondMoment_add_ridge_posDef y n (ν n) θ hε,
       empSecondMoment_add_ridge_posDef y n θ 1 hε⟩)
    hpert.1 (hM_eq ▸ spectralCeiling_ge y (isBreakAnchored_right_one hθ.2)) hpert.2
  let mu2 : ℕ → ℝ := fun n ↦ (Nat.floor (ν n * (n : ℝ)) : ℝ) / (Nat.floor (θ * (n : ℝ)) : ℝ)
  have hmu2_eq : ∀ᶠ n : ℕ in Filter.atTop,
      mu2 n = ν n / ((Nat.floor (θ * (n : ℝ)) : ℝ) / (n : ℝ)) := by
    filter_upwards [hgrid, hev_ord] with n hg hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk0 : (Nat.floor (θ * (n : ℝ)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← (floor_mul_eq_of_mem_fullGrid hg).1]; dsimp [mu2]
    set X : ℝ := (Nat.floor (θ * (n : ℝ)) : ℝ); set Y : ℝ := (Nat.floor (ν n * (n : ℝ)) : ℝ)
    field_simp [hn0, hk0]
  obtain ⟨Cθ, _, hCθ⟩ := eventually_log_det_zero_one_abs_le y hθ hM hW hε.le (Or.inl hε) hθ
  have hrem := tendsto_endpoint_rem_sub_jensenGap_zero
    (hev_ord.mono fun n hn ↦ by
      simpa only [zero_mul, Nat.floor_zero, Nat.cast_zero, sub_zero] using
        empSecondMoment_add_ridge_union_swap y ε hn.1.le hn.2.1.le hθ.2.le
          (by simpa using hn.2.2.1) hn.2.2.2.1)
    (hev_ord.mono fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    hmu2_eq (tendsto_abs_log_det_empSecondMoment_left_zero_theta y hθ hM hW hε hgrid hν)
    (hCθ.mono fun _ h ↦ h.1) hν hkθ_lim hθ.1.ne'
    (tendsto_mul_abs_log_det_left_zero y hθ hM hW hε hgrid hν)
    (tendsto_qmlFloorRemainder_of_mem_fullGrid y hθ hM hW hε hgrid)
  exact liminf_add_tendsto_zero_ge (fun n ↦ qmlObj y ε n (ν n) - qmlObj y ε n θ) hG1 hrem
    (hev_ord.mono fun n hn ↦ by
      have hid := qmlObj_sub_eq_two_jensenGap_left y ε hn.1.le hn.2.1.le hθ.2.le
        hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2
      dsimp only at hid; linarith)

/-- Untrimmed consistency of every ridge-regularized (`0 < ε`) QML breakpoint estimator on
`fullGrid n` under Assumptions `(A1)` and `(A4)`. -/
theorem tendsto_untrimmed_qml_of_hasAposterioriSignalSep [NeZero q] {θ ε : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (hε : 0 < ε)
    (hA1 : HasBoundedSecondMoment y θ) (hA4 : HasAposterioriSignalSep y θ ε) {θ_hat : ℕ → ℝ}
    (hmin : ∀ᶠ n in Filter.atTop,
      θ_hat n ∈ fullGrid n ∧ IsMinOn (qmlObj y ε n) (fullGrid n) (θ_hat n)) :
    Filter.Tendsto θ_hat Filter.atTop (nhds θ) := by
  classical
  have hW_lt := withinSeparation_lt_top_of_hasAposterioriSignalSep y hθ hε.le (Or.inl hε) hA4
  obtain ⟨hMc, hmε, _, _, _, _, _⟩ := sep_toReal_facts y hθ hA1 hW_lt hε.le (Or.inl hε)
  have hdB_pos : 0 < (betweenSeparation y θ).toReal :=
    lt_of_le_of_lt (mul_nonneg (mul_nonneg (div_nonneg zero_le_one
      (sqrt_theta_one_sub_theta_pos hθ).le) (div_nonneg (add_nonneg
      (EReal.toReal_nonneg (spectralCeiling_nonneg y hθ)) hε.le) hmε.le))
      (EReal.toReal_nonneg (withinSeparation_nonneg y hθ)))
      ((hasAposterioriSignalSep_iff y hθ hMc hW_lt hmε).mp hA4)
  have hend_pos : 0 < ((θ * (1 - θ)) / (2 * ((spectralCeiling y θ).toReal + ε) ^ 2) *
      (betweenSeparation y θ).toReal ^ 2) := by
    have hM0 := EReal.toReal_nonneg (spectralCeiling_nonneg y hθ)
    have h1θ := sub_pos.mpr hθ.2; have hθ0 := hθ.1; positivity
  obtain ⟨c, hc_pos, hcusp⟩ := exists_global_cusp_qmlObj_of_hasAposterioriSignalSep y hθ hε.le
    (Or.inl hε) hA1 hA4
  have hmin_le : ∀ᶠ n : ℕ in Filter.atTop,
      qmlObj y ε n (θ_hat n) ≤ qmlObj y ε n ((Nat.floor (θ * (n : ℝ)) : ℝ) / (n : ℝ)) := by
    filter_upwards [hmin, floor_theta_mem_fullGrid_eventually hθ] with n hm hg using hm.2 hg
  have hgrid_θ := tendsto_qmlObj_sub_of_tendsto y hθ hA1 hW_lt hε.le (Or.inl hε) hθ
    (tendsto_floor_mul_div hθ.1.le)
  by_contra hnot
  obtain ⟨ν_bar, hν_Icc, hν_ne, σ, hσ_mono, hσ_tend⟩ :=
    exists_subseq_tendsto_ne_of_not_tendsto_Icc
      (hmin.mono fun n hn ↦ ⟨(fullGrid_subset_Ioo n hn.1).1.le, (fullGrid_subset_Ioo n hn.1).2.le⟩)
      hnot
  rcases eq_or_lt_of_le hν_Icc.1 with rfl | h0_lt
  · obtain ⟨hν_eq, hν_tend⟩ := tendsto_if_mem_range_subseq hσ_mono hσ_tend
      tendsto_one_div_atTop_nhds_zero_nat
    have hν_grid : ∀ᶠ n : ℕ in Filter.atTop,
        (if n ∈ Set.range σ then θ_hat n else 1 / (n : ℝ)) ∈ fullGrid n := by
      filter_upwards [hmin, Filter.eventually_ge_atTop 2] with n hm hn2
      split_ifs; · exact hm.1
      · rw [fullGrid_def]; exact ⟨1, le_rfl, by omega, by simp⟩
    exact false_of_subseq_liminf_pos y hend_pos hσ_mono hν_eq hmin_le hgrid_θ
      (liminf_qmlObj_sub_at_zero_ge y hθ hA1 hW_lt hε hν_grid hν_tend)
  · rcases eq_or_lt_of_le hν_Icc.2 with rfl | hlt_1
    · have href1 : Filter.Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / (n : ℝ))
          Filter.atTop (nhds 1) := by
        have h0 := ((tendsto_const_nhds (x := (1 : ℝ))).sub
          tendsto_one_div_atTop_nhds_zero_nat).congr fun _ ↦ rfl
        rw [sub_zero] at h0; refine h0.congr' ((Filter.eventually_ge_atTop 1).mono fun n hn1 ↦ ?_)
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp only; rw [Nat.cast_sub hn1, Nat.cast_one, sub_div, div_self hn0]
      obtain ⟨hν_eq, hν_tend⟩ := tendsto_if_mem_range_subseq hσ_mono hσ_tend href1
      have hν_grid : ∀ᶠ n : ℕ in Filter.atTop,
          (if n ∈ Set.range σ then θ_hat n else ((n - 1 : ℕ) : ℝ) / (n : ℝ)) ∈ fullGrid n := by
        filter_upwards [hmin, Filter.eventually_ge_atTop 2] with n hm hn2
        split_ifs; · exact hm.1
        · rw [fullGrid_def]; exact ⟨n - 1, by omega, le_rfl, rfl⟩
      exact false_of_subseq_liminf_pos y hend_pos hσ_mono hν_eq hmin_le hgrid_θ
        (liminf_qmlObj_sub_at_one_ge y hθ hA1 hW_lt hε hν_grid hν_tend)
    · exact false_of_subseq_tendsto_interior_ne y hθ hA1 hW_lt hε.le (Or.inl hε) hc_pos
        ⟨h0_lt, hlt_1⟩ hν_ne (hcusp ν_bar ⟨h0_lt, hlt_1⟩).1 hσ_mono hσ_tend hmin_le hgrid_θ

end RobustSection

/-! ### 5. Non-SLLN Finite-SNR Consistency Witness -/

/-- On the deterministic non-SLLN series `sharpSeries (1 / 5) 1 2` with ridge `ε = 5`, every
untrimmed QML breakpoint estimator on `fullGrid n` converges to the true dominant breakpoint
`1 / 5`. -/
theorem tendsto_untrimmed_qml_sharpSeries_finite_snr {θ_hat : ℕ → ℝ}
    (hmin : ∀ᶠ n in Filter.atTop, θ_hat n ∈ fullGrid n ∧
      IsMinOn (qmlObj (sharpSeries (1 / 5) 1 2) 5 n) (fullGrid n) (θ_hat n)) :
    Filter.Tendsto θ_hat Filter.atTop (nhds (1 / 5)) := by
  obtain ⟨hA1, _, _, hA4, _, _⟩ := finite_snr_witness_sharpSeries
  exact tendsto_untrimmed_qml_of_hasAposterioriSignalSep (sharpSeries (1 / 5) 1 2)
    ⟨by norm_num, by norm_num⟩ (by norm_num) hA1 hA4 hmin

/-- Joint non-SLLN finite-SNR consistency witness: `sharpSeries (1 / 5) 1 2` has positive
within-regime fluctuation `Δ_within = 1` and fails `HasRegimeSLLN` for every pair of candidate
matrices, yet admits an untrimmed QML breakpoint estimator sequence on `fullGrid n` at `ε = 5`
that converges to `1 / 5`. -/
theorem exists_consistent_untrimmed_qml_sharpSeries_without_slln :
    let y₀ := sharpSeries (1 / 5) 1 2
    withinSeparation y₀ (1 / 5) = 1 ∧
      (∀ SigmaLe SigmaGt : Matrix (Fin 1) (Fin 1) ℝ,
        ¬ HasRegimeSLLN y₀ (1 / 5) SigmaLe SigmaGt) ∧
      (∀ θ_hat : ℕ → ℝ,
        (∀ᶠ n in Filter.atTop, θ_hat n ∈ fullGrid n ∧
          IsMinOn (qmlObj y₀ 5 n) (fullGrid n) (θ_hat n)) →
        Filter.Tendsto θ_hat Filter.atTop (nhds (1 / 5))) ∧
      ∃ θ_hat : ℕ → ℝ,
        (∀ n : ℕ, 2 ≤ n → θ_hat n ∈ fullGrid n ∧
          IsMinOn (qmlObj y₀ 5 n) (fullGrid n) (θ_hat n)) ∧
        Filter.Tendsto θ_hat Filter.atTop (nhds (1 / 5)) := by
  dsimp only
  obtain ⟨_, _, _, _, hW, hnoSLLN⟩ := finite_snr_witness_sharpSeries
  classical
  let θ_hat : ℕ → ℝ := fun n ↦
    if hn : 2 ≤ n then
      Classical.choose (exists_isMinOn_qmlObj_fullGrid (sharpSeries (1 / 5) 1 2) 5 hn)
    else 1 / 5
  have hθ_hat : ∀ n : ℕ, 2 ≤ n → θ_hat n ∈ fullGrid n ∧
      IsMinOn (qmlObj (sharpSeries (1 / 5) 1 2) 5 n) (fullGrid n) (θ_hat n) := fun n hn ↦ by
    simp only [θ_hat, hn, ↓reduceDIte]
    exact Classical.choose_spec (exists_isMinOn_qmlObj_fullGrid (sharpSeries (1 / 5) 1 2) 5 hn)
  exact ⟨hW, hnoSLLN, fun _ hmin ↦ tendsto_untrimmed_qml_sharpSeries_finite_snr hmin,
    θ_hat, hθ_hat, tendsto_untrimmed_qml_sharpSeries_finite_snr
      ((Filter.eventually_ge_atTop 2).mono hθ_hat)⟩

end Papers.arxiv_2609_12271
