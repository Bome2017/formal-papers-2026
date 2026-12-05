module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qianqian Li, Qiao Xin, Huicheng Yin, "Global small data radial symmetric solutions of 3D
semilinear Euler-Poisson-Darboux equations", arXiv:2608.29258, https://arxiv.org/abs/2608.29258v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_29258.Defs
public import Papers.arxiv_2608_29258.WeightedSpace

import PaperLib.Analysis.HeisenbergHeat.WeightedPicard
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2608_29258.KernelEstimates
import Papers.arxiv_2608_29258.NonlinearCharBounds
import Papers.arxiv_2608_29258.NonlinearKernel

/-!
# Weighted Nonlinear Estimates (`arXiv:2608.29258`, Section 4)

Weighted pointwise, norm, and contraction estimates (`Proposition \ref{prop:nonlinear}`,
`\eqref{qq:47}`, `\eqref{qq:48}`, `\eqref{qq:49}`) for the nonlinear Riemann operator
`nonlinOp` on `WeightedRadialSpace κ` (`X_κ`), building on `NonlinearKernel` and
`NonlinearCharBounds`.

## Main declarations

* `nonlinOp_weighted_pointwise_bound`: pointwise weighted estimate `\eqref{qq:47}`.
* `nonlinOp_sub_weighted_pointwise_bound`: pointwise weighted difference estimate.
* `nonlinOpSpace`, `nonlinOpSpace_apply`: `X_κ`-valued nonlinear operator `T : X_κ → X_κ`.
* `nonlinear_weighted_estimates`: **Proposition `prop:nonlinear`** (`\eqref{qq:47}`,
  `\eqref{qq:48}`, `\eqref{qq:49}`).

## Source correspondence

* `Li-XinQ-Yin_F2_.tex` (§4):
  - `\label{prop:nonlinear}` (`\eqref{qq:47}`, `\eqref{qq:48}`, `\eqref{qq:49}`):
    `nonlinOp_weighted_pointwise_bound`, `nonlinOp_sub_weighted_pointwise_bound`,
    `nonlinOpSpace`, `nonlinear_weighted_estimates`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2608_29258

/-! ### 1. Characteristic Boundary Estimates (§4, Prop. 4.4) -/

section BoundaryBounds

private lemma boundary_char_bound {μ p κ : ℝ} (hμ_lo : 14 / 5 ≤ μ) (hμ_hi : μ < 3)
    (hp_lo : 5 / 3 < p) (hp_hi : p ≤ 1 + 2 / μ) (hκ : IsAdmissibleKappa μ p κ) :
    ∃ C > 0, ∀ (H : ℝ → ℝ → ℝ) (M : ℝ), 0 ≤ M →
      ContinuousOn (Function.uncurry H) (Ici (1 : ℝ) ×ˢ univ) →
      (∀ s ρ, 1 ≤ s → s ≤ |ρ| → H s ρ = 0) →
      (∀ s q, 1 ≤ s → 0 ≤ q → q ≤ s →
        |H s q| ≤ M * q * s ^ (-nonlinearBeta μ p) *
          weightA s q ^ (-p) * weightB s q ^ (-p * (κ - 1))) →
      ∀ (U L : ℝ), 1 ≤ U → U ≤ L →
        ∫ s in (1 : ℝ)..U, |H s (L - s)| ≤ C * M * (1 + L) ^ (-κ) := by
  let β := nonlinearBeta μ p; let m := p * (κ - 1); let δ := p + β - 1 - κ
  have hβ := nonlinearBeta_mem_Ioc hμ_lo hp_lo hp_hi
  obtain ⟨hκ_lo, hκ_hi⟩ := (isAdmissibleKappa_def μ p κ).mp hκ
  have hp1 : 0 < p - 1 := by linarith
  have h2β : 2 - β < (p - 1) * κ := by rwa [div_lt_iff₀ hp1, mul_comm] at hκ_lo
  have hδ_pos : 0 < δ := by have := hκ_hi.trans_le (min_le_left _ _); dsimp [δ]; linarith
  let C_m : ℝ := if m = 1 then δ⁻¹ else |1 - m|⁻¹
  have hCm_pos : 0 < C_m := by
    dsimp only [C_m]; split_ifs with hm
    · positivity
    · exact inv_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hm)))
  let C : ℝ := (2 : ℝ) ^ (2 * β - 1) * C_m
  refine ⟨C, by positivity, fun H M hM hH_cont hH_van hH_bd U L hU hUL ↦ ?_⟩
  have h1L : 1 ≤ 1 + L := by linarith
  rcases le_or_gt U (L / 2) with hU_le | hU_gt
  · have hzero : ∀ s ∈ Set.uIcc (1 : ℝ) U, |H s (L - s)| = 0 := fun s hs ↦ by
      rw [Set.uIcc_of_le hU] at hs
      rw [hH_van s (L - s) hs.1 (le_abs.mpr (Or.inl (by linarith [hs.2]))), abs_zero]
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]; positivity
  · let mid : ℝ := max 1 (L / 2)
    have hmid1 : 1 ≤ mid := le_max_left _ _; have hmidU : mid ≤ U := max_le hU hU_gt.le
    have hcont_H : ContinuousOn (fun s : ℝ ↦ |H s (L - s)|) (Icc 1 U) :=
      (hH_cont.comp (by fun_prop : Continuous fun s : ℝ ↦ (s, L - s)).continuousOn
        (s := Icc 1 U) fun _ hs ↦ ⟨hs.1, trivial⟩).abs
    have hiL : IntervalIntegrable (fun s : ℝ ↦ |H s (L - s)|) volume 1 mid :=
      (hcont_H.mono ((Set.uIcc_of_le hmid1).subset.trans (Icc_subset_Icc_right hmidU))
        ).intervalIntegrable
    have hiR : IntervalIntegrable (fun s : ℝ ↦ |H s (L - s)|) volume mid U :=
      (hcont_H.mono ((Set.uIcc_of_le hmidU).subset.trans (Icc_subset_Icc_left hmid1))
        ).intervalIntegrable
    have hadj := intervalIntegral.integral_add_adjacent_intervals hiL hiR
    have hleft : ∫ s in (1 : ℝ)..mid, |H s (L - s)| = 0 := by
      rcases le_or_gt (L / 2) 1 with hL2 | hL2
      · rw [show mid = 1 from max_eq_left hL2, intervalIntegral.integral_same]
      · rw [intervalIntegral.integral_congr fun s hs ↦ ?_, intervalIntegral.integral_zero]
        rw [Set.uIcc_of_le hmid1] at hs
        rw [hH_van s (L - s) hs.1
          (le_abs.mpr (Or.inl (by linarith [hs.2, max_eq_right hL2.le]))), abs_zero]
    have hpt : ∀ s ∈ Icc mid U, |H s (L - s)| ≤
        (2 : ℝ) ^ (2 * β) * M * (1 + L) ^ (1 - p - β) * (1 + (2 * s - L)) ^ (-m) := fun s hs ↦ by
      have hs_ge_L2 : L / 2 ≤ s := (le_max_right 1 (L / 2)).trans hs.1
      have hHb := hH_bd s (L - s) (hmid1.trans hs.1) (by linarith [hs.2]) (by linarith)
      have hA_eq : weightA s (L - s) = 1 + L := by rw [weightA_def]; ring
      have hB_eq : weightB s (L - s) = 1 + (2 * s - L) := by rw [weightB_def]; ring
      have hs_pow : s ^ (-β) ≤ (2 : ℝ) ^ (2 * β) * (1 + L) ^ (-β) := by
        have h1 : s ^ (-β) ≤ (L / 2) ^ (-β) :=
          Real.rpow_le_rpow_of_nonpos (by linarith [hU.trans hUL]) hs_ge_L2
            (by dsimp [β]; linarith [hβ.1])
        rw [div_eq_mul_inv, Real.mul_rpow (by linarith [hU.trans hUL]) (by norm_num),
          Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv, mul_comm] at h1
        have h3 := rpow_le_two_rpow_one_add (hU.trans hUL) (by dsimp [β]; linarith [hβ.1] : -β ≤ 0)
        rw [neg_neg] at h3
        calc s ^ (-β) ≤ (2 : ℝ) ^ β * ((2 : ℝ) ^ β * (1 + L) ^ (-β)) :=
              h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
          _ = (2 : ℝ) ^ (2 * β) * (1 + L) ^ (-β) := by
              rw [← mul_assoc, ← Real.rpow_add two_pos, show β + β = 2 * β by ring]
      have h1L_pow : (1 + L) * (1 + L) ^ (-β) * (1 + L) ^ (-p) = (1 + L) ^ (1 - p - β) := by
        conv_lhs => arg 1; arg 1; rw [← Real.rpow_one (1 + L)]
        rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; congr 1; ring
      have h12s_nn : 0 ≤ (1 + (2 * s - L)) ^ (-m) :=
        Real.rpow_nonneg (by linarith [hs_ge_L2]) _
      have hs_nn : 0 ≤ s ^ (-β) := Real.rpow_nonneg (by linarith [hmid1.trans hs.1]) _
      have hLs : L - s ≤ 1 + L := by linarith [hmid1.trans hs.1]
      calc |H s (L - s)|
          ≤ M * (L - s) * s ^ (-β) * (1 + L) ^ (-p) * (1 + (2 * s - L)) ^ (-m) := by
            simpa [hA_eq, hB_eq, m] using hHb
        _ ≤ M * (1 + L) * ((2 : ℝ) ^ (2 * β) * (1 + L) ^ (-β)) * (1 + L) ^ (-p) *
              (1 + (2 * s - L)) ^ (-m) := by gcongr
        _ = (2 : ℝ) ^ (2 * β) * M * (1 + L) ^ (1 - p - β) * (1 + (2 * s - L)) ^ (-m) := by
            rw [← h1L_pow]; ring
    have hc_rhs : ContinuousOn (fun s : ℝ ↦
        (2 : ℝ) ^ (2 * β) * M * (1 + L) ^ (1 - p - β) * (1 + (2 * s - L)) ^ (-m)) (Icc mid U) :=
      continuousOn_const.mul (((by fun_prop : Continuous fun s : ℝ ↦ 1 + (2 * s - L)).continuousOn
        ).rpow_const fun s hs ↦ Or.inl (by linarith [(le_max_right 1 (L / 2)).trans hs.1]))
    have hmono1 := intervalIntegral.integral_mono_on hmidU
      (((hcont_H.mono ((Set.uIcc_of_le hmidU).subset.trans (Icc_subset_Icc_left hmid1))
        )).intervalIntegrable (μ := volume))
      ((hc_rhs.mono (Set.uIcc_of_le hmidU).subset).intervalIntegrable (μ := volume)) hpt
    rw [intervalIntegral.integral_const_mul] at hmono1
    have hint_2s : IntervalIntegrable (fun s : ℝ ↦ (1 + (2 * s - L)) ^ (-m)) volume (L / 2) L :=
      ((((by fun_prop : Continuous fun s : ℝ ↦ 1 + (2 * s - L)).continuousOn.rpow_const
        fun s hs ↦ Or.inl (by linarith [hs.1]))).mono
        (Set.uIcc_of_le (by linarith [hU.trans hUL] : L / 2 ≤ L)).subset).intervalIntegrable
    have hmono2 := intervalIntegral.integral_mono_interval (le_max_right _ _) hmidU hUL
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
        Real.rpow_nonneg (by linarith [hs.1]) _) hint_2s
    have hsub_θ : (∫ s in (L / 2)..L, (1 + (2 * s - L)) ^ (-m)) =
        (1 / 2 : ℝ) * ∫ x in (1 : ℝ)..(1 + L), x ^ (-m) := by
      have hm := intervalIntegral.mul_integral_comp_mul_sub (f := fun θ : ℝ ↦ (1 + θ) ^ (-m))
        (a := L / 2) (b := L) (c := (2 : ℝ)) (d := L)
      rw [show 2 * (L / 2) - L = 0 by ring, show 2 * L - L = L by ring] at hm
      have hadd := intervalIntegral.integral_comp_add_right (fun x : ℝ ↦ x ^ (-m)) (1 : ℝ)
        (a := (0 : ℝ)) (b := L)
      simp only [zero_add, add_comm L 1] at hadd
      have hadd' : (∫ θ in (0 : ℝ)..L, (1 + θ) ^ (-m)) = ∫ x in (1 : ℝ)..(1 + L), x ^ (-m) := by
        rw [← hadd]; exact intervalIntegral.integral_congr fun θ _ ↦ by rw [add_comm]
      linarith
    have hpow_int : (1 + L) ^ (1 - p - β) * ∫ x in (1 : ℝ)..(1 + L), x ^ (-m) ≤
        C_m * (1 + L) ^ (-κ) := by
      dsimp only [C_m]; split_ifs with hm1
      · have hlog : Real.log (1 + L) ≤ δ⁻¹ * (1 + L) ^ δ := by
          rw [le_inv_mul_iff₀ hδ_pos, ← Real.log_rpow (by linarith : 0 < 1 + L)]
          linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < 1 + L) δ)]
        rw [intervalIntegral.integral_congr fun _ _ ↦ by rw [hm1, Real.rpow_neg_one],
          integral_inv_of_pos zero_lt_one (by linarith), div_one]
        calc (1 + L) ^ (1 - p - β) * Real.log (1 + L)
            ≤ (1 + L) ^ (1 - p - β) * (δ⁻¹ * (1 + L) ^ δ) := by gcongr
          _ = δ⁻¹ * (1 + L) ^ (-κ) := by
              rw [mul_left_comm, ← Real.rpow_add (by linarith)]; congr 2; dsimp [δ]; ring
      · have h0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (1 + L) := by
          rw [Set.uIcc_of_le h1L]; exact fun h ↦ by linarith [h.1]
        have heval := integral_rpow (a := (1 : ℝ)) (b := 1 + L) (r := -m)
          (Or.inr ⟨fun h ↦ hm1 (by linarith), h0⟩)
        rw [Real.one_rpow, show -m + 1 = 1 - m by ring] at heval
        rcases lt_or_gt_of_ne hm1 with hmlt | hmgt
        · rw [abs_of_pos (by linarith : 0 < 1 - m)]
          have hint_le : ∫ x in (1 : ℝ)..(1 + L), x ^ (-m) ≤ (1 - m)⁻¹ * (1 + L) ^ (1 - m) := by
            rw [heval]; exact (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one)
              (by linarith)).trans_eq (by ring)
          calc (1 + L) ^ (1 - p - β) * ∫ x in (1 : ℝ)..(1 + L), x ^ (-m)
              ≤ (1 + L) ^ (1 - p - β) * ((1 - m)⁻¹ * (1 + L) ^ (1 - m)) := by gcongr
            _ = (1 - m)⁻¹ * (1 + L) ^ (1 - p - β + (1 - m)) := by
                rw [mul_left_comm, ← Real.rpow_add (by linarith)]
            _ ≤ (1 - m)⁻¹ * (1 + L) ^ (-κ) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le h1L (by dsimp [m]; linarith)) (by positivity)
        · rw [abs_of_neg (by linarith : 1 - m < 0), neg_sub]
          have hint_le : ∫ x in (1 : ℝ)..(1 + L), x ^ (-m) ≤ (m - 1)⁻¹ := by
            rw [heval, show 1 - m = -(m - 1) by ring, div_neg, ← neg_div, neg_sub]
            exact (div_le_div_of_nonneg_right (sub_le_self 1 (Real.rpow_nonneg (by linarith) _))
              (by linarith)).trans_eq (one_div _)
          calc (1 + L) ^ (1 - p - β) * ∫ x in (1 : ℝ)..(1 + L), x ^ (-m)
              ≤ (m - 1)⁻¹ * (1 + L) ^ (1 - p - β) := (mul_le_mul_of_nonneg_left hint_le
                (by positivity)).trans_eq (mul_comm _ _)
            _ ≤ (m - 1)⁻¹ * (1 + L) ^ (-κ) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le h1L (by dsimp [δ] at hδ_pos; linarith))
                  (by positivity)
    have h2eq : (2 : ℝ) ^ (2 * β) * (1 / 2 : ℝ) = (2 : ℝ) ^ (2 * β - 1) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one, one_div],
        ← Real.rpow_add two_pos]; congr 1
    calc ∫ s in (1 : ℝ)..U, |H s (L - s)|
        = ∫ s in mid..U, |H s (L - s)| := by rw [← hadj, hleft, zero_add]
      _ ≤ (2 : ℝ) ^ (2 * β) * M * (1 + L) ^ (1 - p - β) *
            ((1 / 2 : ℝ) * ∫ x in (1 : ℝ)..(1 + L), x ^ (-m)) :=
          hmono1.trans (by gcongr; exact hmono2.trans_eq hsub_θ)
      _ = (2 : ℝ) ^ (2 * β - 1) * M *
            ((1 + L) ^ (1 - p - β) * ∫ x in (1 : ℝ)..(1 + L), x ^ (-m)) := by
          rw [← h2eq]; ring
      _ ≤ (2 : ℝ) ^ (2 * β - 1) * M * (C_m * (1 + L) ^ (-κ)) :=
          mul_le_mul_of_nonneg_left hpow_int (by positivity)
      _ = C * M * (1 + L) ^ (-κ) := by dsimp [C]; ring

private lemma boundary_deriv_bound {μ p κ : ℝ} (hμ_lo : 14 / 5 ≤ μ) (hμ_hi : μ < 3)
    (hp_lo : 5 / 3 < p) (hp_hi : p ≤ 1 + 2 / μ) (hκ : IsAdmissibleKappa μ p κ) :
    ∃ C > 0, ∀ (H : ℝ → ℝ → ℝ) (M : ℝ), 0 ≤ M →
      ContinuousOn (Function.uncurry H) (Ici (1 : ℝ) ×ˢ univ) →
      (∀ s ρ, 1 ≤ s → s ≤ |ρ| → H s ρ = 0) →
      (∀ s ρ, H s (-ρ) = -H s ρ) →
      (∀ s q, 1 ≤ s → 0 ≤ q → q ≤ s →
        |H s q| ≤ M * q * s ^ (-nonlinearBeta μ p) *
          weightA s q ^ (-p) * weightB s q ^ (-p * (κ - 1))) →
      ∀ (t r : ℝ), 1 ≤ t → 0 ≤ r → r ≤ t →
        (4 : ℝ) ^ (liouvilleLambda μ) * |∫ s in (1 : ℝ)..t, (H s (t - s + r) + H s (t - s - r))| ≤
          C * M * (1 + r) * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
  let β := nonlinearBeta μ p; let lam := liouvilleLambda μ
  have hβ := nonlinearBeta_mem_Ioc hμ_lo hp_lo hp_hi
  obtain ⟨hκ_lo, _⟩ := (isAdmissibleKappa_def μ p κ).mp hκ
  have hκ_gt1 : 1 < κ := (one_lt_two_sub_beta_div hμ_lo hμ_hi hp_lo hp_hi).trans hκ_lo
  have h2β : 2 - β < (p - 1) * κ := by rwa [div_lt_iff₀ (by linarith), mul_comm] at hκ_lo
  have hpβ2 : 0 < p + β - 2 := by have := two_lt_p_add_beta hμ_lo hp_lo; linarith
  obtain ⟨Cb, hCb0, hCb⟩ := boundary_char_bound hμ_lo hμ_hi hp_lo hp_hi hκ
  let C_B : ℝ := max (Cb + (2 : ℝ) ^ (p + β - 2) / (p + β - 2)) ((2 : ℝ) ^ κ / (p + β - 2))
  let C : ℝ := (4 : ℝ) ^ lam * 3 * max Cb C_B
  refine ⟨C, by positivity, fun H M hM hH_cont hH_van hH_odd hH_bd t r ht hr0 hrt ↦ ?_⟩
  let A₀ : ℝ := t + r; let B₀ : ℝ := t - r
  have hA_eq : weightA t r = 1 + A₀ := by rw [weightA_def]; ring
  have hB_eq : weightB t r = 1 + B₀ := by rw [weightB_def]; ring
  have hcont_p : ContinuousOn (fun s : ℝ ↦ H s (A₀ - s)) (Icc 1 t) :=
    hH_cont.comp (by fun_prop : Continuous fun s : ℝ ↦ (s, A₀ - s)).continuousOn
      (s := Icc 1 t) fun _ hs ↦ ⟨hs.1, trivial⟩
  have hcont_m : ContinuousOn (fun s : ℝ ↦ H s (B₀ - s)) (Icc 1 t) :=
    hH_cont.comp (by fun_prop : Continuous fun s : ℝ ↦ (s, B₀ - s)).continuousOn
      (s := Icc 1 t) fun _ hs ↦ ⟨hs.1, trivial⟩
  have htri_int : |∫ s in (1 : ℝ)..t, (H s (t - s + r) + H s (t - s - r))| ≤
      (∫ s in (1 : ℝ)..t, |H s (A₀ - s)|) + ∫ s in (1 : ℝ)..t, |H s (B₀ - s)| := by
    have hadd : (fun s : ℝ ↦ H s (t - s + r) + H s (t - s - r)) =
        fun s ↦ H s (A₀ - s) + H s (B₀ - s) := funext fun s ↦ by
      dsimp only [A₀, B₀]
      rw [show t - s + r = t + r - s by ring, show t - s - r = t - r - s by ring]
    rw [hadd, intervalIntegral.integral_add
      (hcont_p.mono (Set.uIcc_of_le ht).subset).intervalIntegrable
      (hcont_m.mono (Set.uIcc_of_le ht).subset).intervalIntegrable]
    exact (abs_add_le _ _).trans (add_le_add (intervalIntegral.abs_integral_le_integral_abs ht)
      (intervalIntegral.abs_integral_le_integral_abs ht))
  have hbd_A : ∫ s in (1 : ℝ)..t, |H s (A₀ - s)| ≤ Cb * M * weightA t r ^ (-κ) := by
    rw [hA_eq]; exact hCb H M hM hH_cont hH_van hH_bd t A₀ ht (by dsimp [A₀]; linarith)
  have hbd_B : ∫ s in (1 : ℝ)..t, |H s (B₀ - s)| ≤ C_B * M * weightB t r ^ (-κ) := by
    have hB_ge1 : 1 ≤ weightB t r := one_le_weightB hrt
    have hB_pos : 0 < weightB t r := weightB_pos hrt
    have hH_tail : ∀ s : ℝ, 1 ≤ s → B₀ ≤ s →
        |H s (B₀ - s)| ≤ M * weightB t r ^ (-p * (κ - 1)) * s ^ (1 - p - β) := fun s hs1 hsB ↦ by
      have hodd_eq : |H s (B₀ - s)| = |H s (s - B₀)| := by
        rw [show B₀ - s = -(s - B₀) by ring, hH_odd, abs_neg]
      have hHb := hH_bd s (s - B₀) hs1 (by linarith) (by dsimp [B₀]; linarith)
      have hApow : weightA s (s - B₀) ^ (-p) ≤ s ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by rw [weightA_def]; linarith) (by linarith)
      have hBeq' : weightB s (s - B₀) = weightB t r := by
        rw [weightB_def, weightB_def]; dsimp [B₀]; ring
      have hs_pow : s * s ^ (-β) * s ^ (-p) = s ^ (1 - p - β) := by
        conv_lhs => arg 1; arg 1; rw [← Real.rpow_one s]
        rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; congr 1; ring
      have hB_nn : 0 ≤ weightB t r ^ (-p * (κ - 1)) := by positivity
      have hA_nn : 0 ≤ weightA s (s - B₀) ^ (-p) :=
        Real.rpow_nonneg (weightA_pos hs1 (by linarith)).le _
      rw [hodd_eq]
      calc |H s (s - B₀)|
          ≤ M * (s - B₀) * s ^ (-β) * weightA s (s - B₀) ^ (-p) *
              weightB t r ^ (-p * (κ - 1)) := by simpa [hBeq'] using hHb
        _ ≤ M * s * s ^ (-β) * s ^ (-p) * weightB t r ^ (-p * (κ - 1)) := by
            gcongr; dsimp [B₀]; linarith
        _ = M * weightB t r ^ (-p * (κ - 1)) * s ^ (1 - p - β) := by
            rw [mul_assoc M s, mul_assoc M (s * _), hs_pow]; ring
    have hpow_tail : ∀ a : ℝ, 1 ≤ a → a ≤ t →
        ∫ s in a..t, s ^ (1 - p - β) ≤ (p + β - 2)⁻¹ * a ^ (2 - p - β) := fun a ha hat ↦ by
      have h0 : (0 : ℝ) ∉ Set.uIcc a t := by
        rw [Set.uIcc_of_le hat]; exact fun h ↦ by linarith [h.1]
      rw [integral_rpow (Or.inr ⟨by linarith, h0⟩), show 1 - p - β + 1 = -(p + β - 2) by ring,
        div_neg, ← neg_div, neg_sub, show -(p + β - 2) = 2 - p - β by ring]
      exact (div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg (by linarith) _))
        hpβ2.le).trans_eq (by ring)
    rcases le_or_gt B₀ 1 with hB_le | hB_gt
    · have hB_le1 := Real.rpow_le_one_of_one_le_of_nonpos hB_ge1 (by nlinarith : -p * (κ - 1) ≤ 0)
      have h1 := intervalIntegral.integral_mono_on ht
        (hcont_m.abs.mono (Set.uIcc_of_le ht).subset).intervalIntegrable
        ((ii_rpow ht zero_lt_one).const_mul M) fun s hs ↦
          (hH_tail s hs.1 (hB_le.trans hs.1)).trans
            (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM hB_le1)
              (Real.rpow_nonneg (by linarith [hs.1]) _))
      rw [intervalIntegral.integral_const_mul] at h1
      have hpow1 := hpow_tail 1 le_rfl ht; rw [Real.one_rpow, mul_one] at hpow1
      have h2w : (1 : ℝ) ≤ (2 : ℝ) ^ κ * weightB t r ^ (-κ) := by
        have hpow := Real.rpow_le_rpow_of_nonpos hB_pos
          (by rw [hB_eq]; linarith : weightB t r ≤ 2) (by linarith : -κ ≤ 0)
        calc (1 : ℝ) = (2 : ℝ) ^ κ * (2 : ℝ) ^ (-κ) := by
              rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
          _ ≤ (2 : ℝ) ^ κ * weightB t r ^ (-κ) := by gcongr
      have := le_max_right (Cb + (2 : ℝ) ^ (p + β - 2) / (p + β - 2)) ((2 : ℝ) ^ κ / (p + β - 2))
      have hnn : 0 ≤ weightB t r ^ (-κ) := by positivity
      calc ∫ s in (1 : ℝ)..t, |H s (B₀ - s)|
          ≤ M * (p + β - 2)⁻¹ := h1.trans (mul_le_mul_of_nonneg_left hpow1 hM)
        _ ≤ M * (p + β - 2)⁻¹ * ((2 : ℝ) ^ κ * weightB t r ^ (-κ)) :=
            le_mul_of_one_le_right (by positivity) h2w
        _ ≤ C_B * M * weightB t r ^ (-κ) := by
            rw [show M * (p + β - 2)⁻¹ * ((2 : ℝ) ^ κ * weightB t r ^ (-κ)) =
              ((2 : ℝ) ^ κ / (p + β - 2)) * M * weightB t r ^ (-κ) by ring]; gcongr
    · have hBt : B₀ ≤ t := by dsimp [B₀]; linarith
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((hcont_m.abs.mono ((Set.uIcc_of_le hB_gt.le).subset.trans
          (Icc_subset_Icc_right hBt))).intervalIntegrable (μ := volume))
        ((hcont_m.abs.mono ((Set.uIcc_of_le hBt).subset.trans
          (Icc_subset_Icc_left hB_gt.le))).intervalIntegrable (μ := volume))
      have hleft : ∫ s in (1 : ℝ)..B₀, |H s (B₀ - s)| ≤ Cb * M * weightB t r ^ (-κ) := by
        rw [hB_eq]; exact hCb H M hM hH_cont hH_van hH_bd B₀ B₀ hB_gt.le le_rfl
      have hright := intervalIntegral.integral_mono_on hBt
        ((hcont_m.abs.mono ((Set.uIcc_of_le hBt).subset.trans
          (Icc_subset_Icc_left hB_gt.le))).intervalIntegrable (μ := volume))
        ((ii_rpow hBt (by linarith)).const_mul (M * weightB t r ^ (-p * (κ - 1))))
        fun s hs ↦ hH_tail s (hB_gt.le.trans hs.1) hs.1
      rw [intervalIntegral.integral_const_mul] at hright
      have hB2 := rpow_le_two_rpow_one_add (ξ := B₀) (a := 2 - p - β) hB_gt.le (by linarith)
      rw [show -(2 - p - β) = p + β - 2 by ring, ← hB_eq] at hB2
      have hcomb : weightB t r ^ (-p * (κ - 1)) * weightB t r ^ (2 - p - β) ≤
          weightB t r ^ (-κ) := by
        rw [← Real.rpow_add hB_pos]; exact Real.rpow_le_rpow_of_exponent_le hB_ge1 (by nlinarith)
      have hB_nn : 0 ≤ weightB t r ^ (-p * (κ - 1)) := by positivity
      have hright' : ∫ s in B₀..t, |H s (B₀ - s)| ≤
          ((2 : ℝ) ^ (p + β - 2) / (p + β - 2)) * M * weightB t r ^ (-κ) := by
        calc ∫ s in B₀..t, |H s (B₀ - s)|
            ≤ M * weightB t r ^ (-p * (κ - 1)) * ((p + β - 2)⁻¹ * B₀ ^ (2 - p - β)) :=
              hright.trans (mul_le_mul_of_nonneg_left (hpow_tail B₀ hB_gt.le hBt) (by positivity))
          _ ≤ ((2 : ℝ) ^ (p + β - 2) / (p + β - 2)) * M *
                (weightB t r ^ (-p * (κ - 1)) * weightB t r ^ (2 - p - β)) := by
              rw [show ((2 : ℝ) ^ (p + β - 2) / (p + β - 2)) * M *
                (weightB t r ^ (-p * (κ - 1)) * weightB t r ^ (2 - p - β)) =
                M * weightB t r ^ (-p * (κ - 1)) *
                  ((p + β - 2)⁻¹ * ((2 : ℝ) ^ (p + β - 2) * weightB t r ^ (2 - p - β))) by ring]
              gcongr
          _ ≤ ((2 : ℝ) ^ (p + β - 2) / (p + β - 2)) * M * weightB t r ^ (-κ) := by gcongr
      have := le_max_left (Cb + (2 : ℝ) ^ (p + β - 2) / (p + β - 2)) ((2 : ℝ) ^ κ / (p + β - 2))
      have hnn : 0 ≤ weightB t r ^ (-κ) := by positivity
      calc ∫ s in (1 : ℝ)..t, |H s (B₀ - s)|
          = (∫ s in (1 : ℝ)..B₀, |H s (B₀ - s)|) + ∫ s in B₀..t, |H s (B₀ - s)| := hadj.symm
        _ ≤ (Cb + (2 : ℝ) ^ (p + β - 2) / (p + β - 2)) * M * weightB t r ^ (-κ) := by
            linarith [hleft, hright']
        _ ≤ C_B * M * weightB t r ^ (-κ) := by gcongr
  have hA_pos : 0 < weightA t r := weightA_pos ht hr0
  have hB_pos : 0 < weightB t r := weightB_pos hrt
  have hB_ge1 : 1 ≤ weightB t r := one_le_weightB hrt
  have hAB_le : weightB t r ≤ weightA t r := by rw [weightA_def, weightB_def]; linarith
  have hA_neg_k : weightA t r ^ (-κ) ≤ (1 + r) * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
    have hpow : weightA t r ^ (-κ) = (weightA t r)⁻¹ * weightA t r ^ (1 - κ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hA_pos]; congr 1; ring
    have hB_cmp := Real.rpow_le_rpow_of_nonpos hB_pos hAB_le (by linarith : 1 - κ ≤ 0)
    have hnn : 0 ≤ (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by positivity
    calc weightA t r ^ (-κ) ≤ 1 * ((weightA t r)⁻¹ * weightB t r ^ (1 - κ)) := by
          rw [hpow, one_mul]; gcongr
      _ ≤ (1 + r) * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
          rw [mul_assoc (1 + r)]; exact mul_le_mul_of_nonneg_right (by linarith) hnn
  have hB_neg_k : weightB t r ^ (-κ) ≤ 2 * (1 + r) * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
    have hpow : weightB t r ^ (-κ) = (weightB t r)⁻¹ * weightB t r ^ (1 - κ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hB_pos]; congr 1; ring
    have hmul_le : weightA t r * (weightB t r)⁻¹ ≤ 2 * (1 + r) := by
      rw [show weightA t r = weightB t r + 2 * r by rw [weightA_def, weightB_def]; ring,
        add_mul, mul_inv_cancel₀ hB_pos.ne']
      linarith [mul_le_of_le_one_right (by linarith : 0 ≤ 2 * r) (inv_le_one_of_one_le₀ hB_ge1)]
    have hnn : 0 ≤ (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by positivity
    calc weightB t r ^ (-κ)
        = (weightA t r * (weightB t r)⁻¹) * ((weightA t r)⁻¹ * weightB t r ^ (1 - κ)) := by
          rw [hpow]; field_simp [hA_pos.ne']
      _ ≤ 2 * (1 + r) * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
          rw [mul_assoc (2 * (1 + r))]; exact mul_le_mul_of_nonneg_right hmul_le hnn
  have hnn1 : 0 ≤ weightA t r ^ (-κ) := by positivity
  have hnn2 : 0 ≤ weightB t r ^ (-κ) := by positivity
  have hKmax1 := le_max_left Cb C_B; have hKmax2 := le_max_right Cb C_B
  calc (4 : ℝ) ^ lam * |∫ s in (1 : ℝ)..t, (H s (t - s + r) + H s (t - s - r))|
      ≤ (4 : ℝ) ^ lam * (Cb * M * weightA t r ^ (-κ) + C_B * M * weightB t r ^ (-κ)) := by
        gcongr; exact htri_int.trans (add_le_add hbd_A hbd_B)
    _ ≤ (4 : ℝ) ^ lam * (max Cb C_B * M * (weightA t r ^ (-κ) + weightB t r ^ (-κ))) := by
        gcongr; nlinarith [mul_nonneg hM hnn1, mul_nonneg hM hnn2]
    _ ≤ (4 : ℝ) ^ lam * (max Cb C_B * M *
          (3 * (1 + r) * (weightA t r)⁻¹ * weightB t r ^ (1 - κ))) := by
        gcongr; linarith
    _ = C * M * (1 + r) * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by dsimp [C]; ring

end BoundaryBounds

/-! ### 2. Master Inhomogeneous Estimate and Proposition `prop:nonlinear` (§4) -/

section MainResults

private lemma inhom_weighted_estimate {μ p κ : ℝ} (hμ_lo : 14 / 5 ≤ μ) (hμ_hi : μ < 3)
    (hp_lo : 5 / 3 < p) (hp_hi : p ≤ 1 + 2 / μ) (hκ : IsAdmissibleKappa μ p κ) :
    ∃ C > 0, ∀ (w_op : ℝ × ℝ → ℝ) (H : ℝ → ℝ → ℝ) (M : ℝ), 0 ≤ M →
      ContinuousOn (Function.uncurry H) (Ici (1 : ℝ) ×ˢ univ) →
      (∀ s ρ, H s (-ρ) = -H s ρ) →
      (∀ s ρ, 1 ≤ s → s ≤ |ρ| → H s ρ = 0) →
      (∀ s q, 1 ≤ s → 0 ≤ q → q ≤ s →
        |H s q| ≤ M * q * s ^ (-nonlinearBeta μ p) *
          weightA s q ^ (-p) * weightB s q ^ (-p * (κ - 1))) →
      ∀ (t r : ℝ), 1 ≤ t → 0 ≤ r → r ≤ t →
        ((epdConst (liouvilleLambda μ))⁻¹ * (r * w_op (t, r)) =
          (∫ s in (1 : ℝ)..t, ∫ q in |t - s - r|..(t - s + r),
            epdKernel (liouvilleLambda μ) t s (r - q) * H s q) +
          ∫ s in (1 : ℝ)..max 1 (t - r), ∫ q in (0 : ℝ)..(t - s - r),
            (epdKernel (liouvilleLambda μ) t s (r - q) -
              epdKernel (liouvilleLambda μ) t s (r + q)) * H s q) →
        ((epdConst (liouvilleLambda μ))⁻¹ * deriv (fun y ↦ y * w_op (t, y)) r =
          (4 : ℝ) ^ (liouvilleLambda μ) * (∫ s in (1 : ℝ)..t, (H s (t - s + r) + H s (t - s - r))) +
          (∫ s in (1 : ℝ)..t, ∫ q in |t - s - r|..(t - s + r),
            deriv (fun y ↦ epdKernel (liouvilleLambda μ) t s y) (r - q) * H s q) +
          ∫ s in (1 : ℝ)..max 1 (t - r), ∫ q in (0 : ℝ)..(t - s - r),
            (deriv (fun y ↦ epdKernel (liouvilleLambda μ) t s y) (r - q) -
              deriv (fun y ↦ epdKernel (liouvilleLambda μ) t s y) (r + q)) * H s q) →
        (r = 0 → |w_op (t, 0)| = |deriv (fun y ↦ y * w_op (t, y)) 0|) →
        |w_op (t, r)| + (1 + r)⁻¹ * |deriv (fun y ↦ y * w_op (t, y)) r| ≤
          C * M * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
  let lam := liouvilleLambda μ
  have hlam := liouvilleLambda_mem_Ico hμ_lo hμ_hi
  obtain ⟨CKo, hCKo, hK_out⟩ :=
    characteristic_kernel_outer_bounds (by linarith [hlam.1] : 0 < lam) hlam.2
  obtain ⟨CKi, hCKi, hK_in⟩ :=
    characteristic_kernel_inner_bounds (by linarith [hlam.1] : 0 < lam) hlam.2
  obtain ⟨C₁, hC₁, hbd₁⟩ := outer_char_bound hμ_lo hμ_hi hp_lo hp_hi hκ hCKo le_rfl
    (epdKernel lam) (epdKernel_continuousOn_triple lam).1
    fun t r s q ht hr0 hrt hs1 hst hq0 hqs hq_lo hq_hi ↦
      (hK_out t r s q ht hr0 hrt hs1 hst hq0 hqs hq_lo hq_hi).1
  obtain ⟨C₄, hC₄, hbd₄⟩ := outer_char_bound hμ_lo hμ_hi hp_lo hp_hi hκ hCKo (by linarith)
    (fun t s y ↦ deriv (fun z ↦ epdKernel lam t s z) y) (epdKernel_continuousOn_triple lam).2
    fun t r s q ht hr0 hrt hs1 hst hq0 hqs hq_lo hq_hi ↦
      (hK_out t r s q ht hr0 hrt hs1 hst hq0 hqs hq_lo hq_hi).2
  obtain ⟨Ci, hCi, hbd_in⟩ := inner_char_bound hμ_lo hμ_hi hp_lo hp_hi hκ hCKi
  obtain ⟨C₃, hC₃, hbd₃⟩ := boundary_deriv_bound hμ_lo hμ_hi hp_lo hp_hi hκ
  let C : ℝ := 2 * epdConst lam * max (C₁ + Ci) (C₃ + C₄ + Ci)
  have hc_pos : 0 < epdConst lam := epdConst_pos lam
  refine ⟨C, by positivity, fun w_op H M hM hH_cont hH_odd hH_van hH_bd t r ht hr0 hrt
      hrep hderiv_rep hzero ↦ ?_⟩
  have hA_nn : 0 ≤ (weightA t r)⁻¹ := inv_nonneg.mpr (weightA_pos ht hr0).le
  have hB_nn : 0 ≤ weightB t r ^ (1 - κ) := Real.rpow_nonneg (weightB_pos hrt).le _
  have h1r : 0 < 1 + r := by linarith
  have hK_c := epdKernel_continuousOn_triple lam
  have hderiv_div : (1 + r)⁻¹ * |deriv (fun y ↦ y * w_op (t, y)) r| ≤
      epdConst lam * (C₃ + C₄ + Ci) * M * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
    have hmul_eq : deriv (fun y ↦ y * w_op (t, y)) r =
        epdConst lam * ((epdConst lam)⁻¹ * deriv (fun y ↦ y * w_op (t, y)) r) := by
      field_simp [hc_pos.ne']
    have hb3 := hbd₃ H M hM hH_cont hH_van hH_odd hH_bd t r ht hr0 hrt
    have hb4 : |∫ s in (1 : ℝ)..t, ∫ q in |t - s - r|..(t - s + r),
          deriv (fun y ↦ epdKernel lam t s y) (r - q) * H s q| ≤
        C₄ * M * (1 + r) * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) :=
      (hbd₄ H M hM hH_cont hH_van hH_bd t r ht hr0 hrt).trans (by gcongr; linarith)
    have hb5 := hbd_in (fun t s r q ↦ deriv (fun y ↦ epdKernel lam t s y) (r - q) -
        deriv (fun y ↦ epdKernel lam t s y) (r + q)) H M hM hH_cont hH_van hH_bd t r 1 r
      ht hr0 hrt zero_le_one hr0 (fun _ ↦ by
        obtain ⟨hm1, hm2⟩ := inner_mapsTo_triple ht hr0 hrt
        exact (hK_c.2.comp (by fun_prop : Continuous fun q : ℝ × ℝ ↦ (t, (q.2, r - q.1))
          ).continuousOn hm1).sub (hK_c.2.comp
            (by fun_prop : Continuous fun q : ℝ × ℝ ↦ (t, (q.2, r + q.1))).continuousOn hm2))
      fun s q hs1 hsr hq0 hqm ↦ by
        rw [one_mul, add_comm q r]
        exact (abs_sub _ _).trans (hK_in t r s q hr0 hs1 hsr hq0 hqm).2
    have hderiv_le : |deriv (fun y ↦ y * w_op (t, y)) r| ≤
        epdConst lam * (C₃ + C₄ + Ci) * M * (1 + r) * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
      conv_lhs => rw [hmul_eq]
      rw [hderiv_rep, abs_mul, abs_of_pos hc_pos]
      have hb3' : |4 ^ lam * ∫ s in (1 : ℝ)..t, (H s (t - s + r) + H s (t - s - r))| ≤
          C₃ * M * (1 + r) * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
        simpa [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) lam)] using hb3
      have htri_rhs := add_le_add (add_le_add hb3' hb4) hb5
      exact (mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans htri_rhs))
        hc_pos.le).trans_eq (by ring)
    calc (1 + r)⁻¹ * |deriv (fun y ↦ y * w_op (t, y)) r|
        ≤ (1 + r)⁻¹ * (epdConst lam * (C₃ + C₄ + Ci) * M * (1 + r) *
            (weightA t r)⁻¹ * weightB t r ^ (1 - κ)) :=
          mul_le_mul_of_nonneg_left hderiv_le (by positivity)
      _ = epdConst lam * (C₃ + C₄ + Ci) * M * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
          field_simp [h1r.ne']
  have hw_le : |w_op (t, r)| ≤
      epdConst lam * max (C₁ + Ci) (C₃ + C₄ + Ci) * M *
        (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · rw [hzero rfl]
      have hd0 : |deriv (fun y ↦ y * w_op (t, y)) 0| ≤
          epdConst lam * (C₃ + C₄ + Ci) * M * (weightA t 0)⁻¹ * weightB t 0 ^ (1 - κ) := by
        simpa using hderiv_div
      exact hd0.trans (by gcongr; exact le_max_right _ _)
    · have hb1 := hbd₁ H M hM hH_cont hH_van hH_bd t r ht hr0 hrt
      have hb2 := hbd_in (fun t s r q ↦ epdKernel lam t s (r - q) - epdKernel lam t s (r + q))
        H M hM hH_cont hH_van hH_bd t r r 0 ht hr0 hrt hr0 le_rfl
        (fun _ ↦ by
          obtain ⟨hm1, hm2⟩ := inner_mapsTo_triple ht hr0 hrt
          exact (hK_c.1.comp (by fun_prop : Continuous fun q : ℝ × ℝ ↦ (t, (q.2, r - q.1))
            ).continuousOn hm1).sub (hK_c.1.comp
              (by fun_prop : Continuous fun q : ℝ × ℝ ↦ (t, (q.2, r + q.1))).continuousOn hm2))
        fun s q hs1 hsr hq0 hqm ↦ by
          rw [add_zero]; exact (hK_in t r s q hr0 hs1 hsr hq0 hqm).1
      rw [add_zero] at hb2
      have hmul_eq : r * w_op (t, r) = epdConst lam * ((epdConst lam)⁻¹ * (r * w_op (t, r))) := by
        field_simp [hc_pos.ne']
      have hrw_le : r * |w_op (t, r)| ≤
          epdConst lam * (C₁ + Ci) * M * r * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
        calc r * |w_op (t, r)| = |r * w_op (t, r)| := by rw [abs_mul, abs_of_pos hr_pos]
          _ = epdConst lam * |(epdConst lam)⁻¹ * (r * w_op (t, r))| := by
              conv_lhs => rw [hmul_eq]
              rw [abs_mul, abs_of_pos hc_pos]
          _ ≤ epdConst lam * (C₁ * M * r * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) +
                Ci * M * r * (weightA t r)⁻¹ * weightB t r ^ (1 - κ)) := by
              rw [hrep]
              exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hb1 hb2))
                hc_pos.le
          _ = epdConst lam * (C₁ + Ci) * M * r * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by ring
      have hw_div : |w_op (t, r)| ≤
          epdConst lam * (C₁ + Ci) * M * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
        calc |w_op (t, r)| = (r * |w_op (t, r)|) / r := by field_simp [hr_pos.ne']
          _ ≤ (epdConst lam * (C₁ + Ci) * M * r * (weightA t r)⁻¹ * weightB t r ^ (1 - κ)) / r :=
              div_le_div_of_nonneg_right hrw_le hr_pos.le
          _ = epdConst lam * (C₁ + Ci) * M * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
              field_simp [hr_pos.ne']
      exact hw_div.trans (by gcongr; exact le_max_left _ _)
  have hderiv_le2 : (1 + r)⁻¹ * |deriv (fun y ↦ y * w_op (t, y)) r| ≤
      epdConst lam * max (C₁ + Ci) (C₃ + C₄ + Ci) * M * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) :=
    hderiv_div.trans (by gcongr; exact le_max_right _ _)
  linarith

/-- Pointwise weighted nonlinear estimate `\eqref{qq:47}` for `T w` on `1 ≤ t`, `0 ≤ r ≤ t`. -/
theorem nonlinOp_weighted_pointwise_bound {μ p κ : ℝ}
    (hμ_lo : 14 / 5 ≤ μ) (hμ_hi : μ < 3) (hp_lo : 5 / 3 < p) (hp_hi : p ≤ 1 + 2 / μ)
    (hκ : IsAdmissibleKappa μ p κ) :
    ∃ C > 0, ∀ (w : WeightedRadialSpace κ) (t r : ℝ), 1 ≤ t → 0 ≤ r → r ≤ t →
      |nonlinOp μ p w t r| +
        (1 + r)⁻¹ * |deriv (fun y ↦ y * nonlinOp μ p w t y) r| ≤
          C * ‖w‖ ^ p * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
  obtain ⟨C, hC, hest⟩ := inhom_weighted_estimate hμ_lo hμ_hi hp_lo hp_hi hκ
  have hp0 : 0 ≤ p := by linarith
  have hp_pos : 0 < p := by linarith
  refine ⟨C, hC, fun w t r ht hr0 hrt ↦ ?_⟩
  refine hest (fun q ↦ nonlinOp μ p w q.1 q.2) (nonlinearSource μ p w) (‖w‖ ^ p)
    (Real.rpow_nonneg w.norm_nonneg p) (nonlinearSource_continuousOn μ hp0 w)
    (nonlinearSource_neg μ p w) (fun s ρ hs hρ ↦ nonlinearSource_eq_zero_of_cone μ hp_pos w hs hρ)
    (fun s q hs hq0 hqs ↦ ?_) t r ht hr0 hrt
    (nonlinear_representation_formula μ hp0 w ht hr0 hrt)
    (nonlinear_deriv_representation_formula μ hp0 w ht hr0 hrt)
    (fun _ ↦ by rw [nonlinOp_def, deriv_mul_nonlinOp]; simp only [ite_true])
  have hA : 0 < weightA s q := weightA_pos hs hq0
  have hB : 0 < weightB s q := weightB_pos hqs
  have hs0 : 0 < s := by linarith
  have hw := Real.rpow_le_rpow (abs_nonneg _) (w.abs_apply_le_norm hs hq0 hqs) hp0
  change |w (s, q)| ^ p ≤ (‖w‖ * (weightA s q)⁻¹ * weightB s q ^ (1 - κ)) ^ p at hw
  rw [Real.mul_rpow (mul_nonneg w.norm_nonneg (inv_nonneg.mpr hA.le)) (by positivity),
    Real.mul_rpow w.norm_nonneg (inv_nonneg.mpr hA.le), Real.inv_rpow hA.le, ← Real.rpow_neg hA.le,
    ← Real.rpow_mul hB.le, show (1 - κ) * p = -p * (κ - 1) by ring] at hw
  rw [nonlinearSource_def, abs_mul, abs_mul, abs_of_nonneg hq0,
    abs_of_nonneg (Real.rpow_nonneg hs0.le _), abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  calc q * s ^ (-nonlinearBeta μ p) * |w (s, q)| ^ p
      ≤ q * s ^ (-nonlinearBeta μ p) *
          (‖w‖ ^ p * weightA s q ^ (-p) * weightB s q ^ (-p * (κ - 1))) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
    _ = ‖w‖ ^ p * q * s ^ (-nonlinearBeta μ p) * weightA s q ^ (-p) *
          weightB s q ^ (-p * (κ - 1)) := by ring

/-- Pointwise weighted difference estimate for `T w - T v` on `1 ≤ t`, `0 ≤ r ≤ t`. -/
theorem nonlinOp_sub_weighted_pointwise_bound {μ p κ : ℝ}
    (hμ_lo : 14 / 5 ≤ μ) (hμ_hi : μ < 3) (hp_lo : 5 / 3 < p) (hp_hi : p ≤ 1 + 2 / μ)
    (hκ : IsAdmissibleKappa μ p κ) :
    ∃ C > 0, ∀ (w v : WeightedRadialSpace κ) (t r : ℝ), 1 ≤ t → 0 ≤ r → r ≤ t →
      |nonlinOp μ p w t r - nonlinOp μ p v t r| +
        (1 + r)⁻¹ * |deriv (fun y ↦ y * (nonlinOp μ p w t y - nonlinOp μ p v t y)) r| ≤
          C * (‖w‖ ^ (p - 1) + ‖v‖ ^ (p - 1)) * ‖w - v‖ *
            (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
  obtain ⟨C, hC, hest⟩ := inhom_weighted_estimate hμ_lo hμ_hi hp_lo hp_hi hκ
  have hp0 : 0 ≤ p := by linarith
  have hp_pos : 0 < p := by linarith
  have hp_gt1 : 1 < p := by linarith
  refine ⟨C * p, mul_pos hC hp_pos, fun w v t r ht hr0 hrt ↦ ?_⟩
  let M : ℝ := p * (‖w‖ ^ (p - 1) + ‖v‖ ^ (p - 1)) * ‖w - v‖
  have hM : 0 ≤ M := by
    have := w.norm_nonneg; have := v.norm_nonneg; have := (w - v).norm_nonneg; positivity
  have hH_cont : ContinuousOn
      (Function.uncurry fun s ρ ↦ nonlinearSource μ p w s ρ - nonlinearSource μ p v s ρ)
      (Ici (1 : ℝ) ×ˢ univ) :=
    ((nonlinearSource_continuousOn μ hp0 w).sub (nonlinearSource_continuousOn μ hp0 v)).congr
      fun _ _ ↦ rfl
  have hres := hest (fun q ↦ nonlinOp μ p w q.1 q.2 - nonlinOp μ p v q.1 q.2)
    (fun s ρ ↦ nonlinearSource μ p w s ρ - nonlinearSource μ p v s ρ) M hM hH_cont
    (fun s ρ ↦ by simp [nonlinearSource_neg]; ring)
    (fun s ρ hs hρ ↦ by simp [nonlinearSource_eq_zero_of_cone μ hp_pos _ hs hρ])
    (fun s q hs hq0 hqs ↦ ?_) t r ht hr0 hrt
    (nonlinear_sub_representation_formula μ hp0 w v ht hr0 hrt)
    (nonlinear_sub_deriv_representation_formula μ hp0 w v ht hr0 hrt)
    (fun _ ↦ by
      have hfun : (fun y ↦ y * (nonlinOp μ p w t y - nonlinOp μ p v t y)) =
          (fun y ↦ y * nonlinOp μ p w t y) - fun y ↦ y * nonlinOp μ p v t y :=
        funext fun y ↦ by simp [mul_sub]
      rw [hfun, deriv_sub (nonlinOp_differentiable_mul μ hp0 w ht 0)
        (nonlinOp_differentiable_mul μ hp0 v ht 0), deriv_mul_nonlinOp, deriv_mul_nonlinOp,
        nonlinOp_def, nonlinOp_def]
      simp only [ite_true])
  · exact hres.trans_eq (by dsimp [M]; ring)
  · have hA : 0 < weightA s q := weightA_pos hs hq0
    have hB : 0 < weightB s q := weightB_pos hqs
    have hs0 : 0 < s := by linarith
    have hlip := @Real.abs_abs_rpow_sub_abs_rpow_le p (w (s, q)) (v (s, q)) hp_gt1
    have hwv := (w - v).abs_apply_le_norm hs hq0 hqs
    rw [WeightedRadialSpace.sub_apply] at hwv
    change |w (s, q) - v (s, q)| ≤ ‖w - v‖ * (weightA s q)⁻¹ * weightB s q ^ (1 - κ) at hwv
    have hw_p := Real.rpow_le_rpow (abs_nonneg _) (w.abs_apply_le_norm hs hq0 hqs)
      (by linarith : 0 ≤ p - 1)
    have hv_p := Real.rpow_le_rpow (abs_nonneg _) (v.abs_apply_le_norm hs hq0 hqs)
      (by linarith : 0 ≤ p - 1)
    change |w (s, q)| ^ (p - 1) ≤ (‖w‖ * (weightA s q)⁻¹ * weightB s q ^ (1 - κ)) ^ (p - 1) at hw_p
    change |v (s, q)| ^ (p - 1) ≤ (‖v‖ * (weightA s q)⁻¹ * weightB s q ^ (1 - κ)) ^ (p - 1) at hv_p
    have hpow_fac : ∀ u : WeightedRadialSpace κ,
        (‖u‖ * (weightA s q)⁻¹ * weightB s q ^ (1 - κ)) ^ (p - 1) =
          ‖u‖ ^ (p - 1) * weightA s q ^ (-(p - 1)) * weightB s q ^ ((1 - κ) * (p - 1)) := fun u ↦ by
      rw [Real.mul_rpow (mul_nonneg u.norm_nonneg (inv_nonneg.mpr hA.le)) (by positivity),
        Real.mul_rpow u.norm_nonneg (inv_nonneg.mpr hA.le), Real.inv_rpow hA.le,
        ← Real.rpow_neg hA.le, ← Real.rpow_mul hB.le]
    rw [hpow_fac w] at hw_p; rw [hpow_fac v] at hv_p
    have hA_comb : (weightA s q)⁻¹ * weightA s q ^ (-(p - 1)) = weightA s q ^ (-p) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hA]; congr 1; ring
    have hB_comb : weightB s q ^ (1 - κ) * weightB s q ^ ((1 - κ) * (p - 1)) =
        weightB s q ^ (-p * (κ - 1)) := by
      rw [← Real.rpow_add hB]; congr 1; ring
    rw [nonlinearSource_def, nonlinearSource_def]
    simp only [abs_of_nonneg hq0]
    rw [show q * s ^ (-nonlinearBeta μ p) * |w (s, q)| ^ p -
          q * s ^ (-nonlinearBeta μ p) * |v (s, q)| ^ p =
        q * s ^ (-nonlinearBeta μ p) * (|w (s, q)| ^ p - |v (s, q)| ^ p) by ring,
      abs_mul, abs_of_nonneg (mul_nonneg hq0 (Real.rpow_nonneg hs0.le _))]
    calc q * s ^ (-nonlinearBeta μ p) * |(|w (s, q)| ^ p - |v (s, q)| ^ p)|
        ≤ q * s ^ (-nonlinearBeta μ p) *
            (p * |w (s, q) - v (s, q)| * (|w (s, q)| ^ (p - 1) + |v (s, q)| ^ (p - 1))) :=
          mul_le_mul_of_nonneg_left hlip (by positivity)
      _ ≤ q * s ^ (-nonlinearBeta μ p) *
            (p * (‖w - v‖ * (weightA s q)⁻¹ * weightB s q ^ (1 - κ)) *
              ((‖w‖ ^ (p - 1) + ‖v‖ ^ (p - 1)) *
                weightA s q ^ (-(p - 1)) * weightB s q ^ ((1 - κ) * (p - 1)))) := by
          gcongr; linarith
      _ = M * q * s ^ (-nonlinearBeta μ p) * weightA s q ^ (-p) *
            weightB s q ^ (-p * (κ - 1)) := by
          rw [← hA_comb, ← hB_comb]; dsimp [M]; ring

private lemma weightedVal_le_of_pointwise {κ B : ℝ} {f : ℝ × ℝ → ℝ} {t r : ℝ} (ht : 1 ≤ t)
    (hr0 : 0 ≤ r) (hrt : r ≤ t)
    (hf : |f (t, r)| + (1 + r)⁻¹ * |deriv (fun y ↦ y * f (t, y)) r| ≤
      B * (weightA t r)⁻¹ * weightB t r ^ (1 - κ)) :
    weightedVal κ f t r ≤ B := by
  have hA : 0 < weightA t r := weightA_pos ht hr0
  have hB : 0 < weightB t r := weightB_pos hrt
  have hB_inv : weightB t r ^ (κ - 1) * weightB t r ^ (1 - κ) = 1 := by
    rw [← Real.rpow_add hB, show (κ - 1) + (1 - κ) = 0 by ring, Real.rpow_zero]
  rw [weightedVal_def]
  calc weightA t r * weightB t r ^ (κ - 1) * |f (t, r)| +
        weightA t r * weightB t r ^ (κ - 1) / (1 + r) * |deriv (fun y ↦ y * f (t, y)) r|
      = (weightA t r * weightB t r ^ (κ - 1)) *
          (|f (t, r)| + (1 + r)⁻¹ * |deriv (fun y ↦ y * f (t, y)) r|) := by
        rw [div_eq_mul_inv]; ring
    _ ≤ (weightA t r * weightB t r ^ (κ - 1)) * (B * (weightA t r)⁻¹ * weightB t r ^ (1 - κ)) :=
        mul_le_mul_of_nonneg_left hf (by positivity)
    _ = B := by
        rw [show (weightA t r * weightB t r ^ (κ - 1)) *
            (B * (weightA t r)⁻¹ * weightB t r ^ (1 - κ)) =
          B * ((weightA t r * (weightA t r)⁻¹) * (weightB t r ^ (κ - 1) * weightB t r ^ (1 - κ)))
          by ring, mul_inv_cancel₀ hA.ne', hB_inv, mul_one, mul_one]

/-- Nonlinear operator `T : X_κ → X_κ`, truncated to `0` for `t < 1`. -/
def nonlinOpSpace (μ p κ : ℝ) (hμ_lo : 14 / 5 ≤ μ) (hμ_hi : μ < 3)
    (hp_lo : 5 / 3 < p) (hp_hi : p ≤ 1 + 2 / μ) (hκ : IsAdmissibleKappa μ p κ)
    (w : WeightedRadialSpace κ) : WeightedRadialSpace κ :=
  let f : ℝ × ℝ → ℝ := fun q ↦ if 1 ≤ q.1 then nonlinOp μ p w q.1 q.2 else 0
  let C : ℝ := Classical.choose (nonlinOp_weighted_pointwise_bound hμ_lo hμ_hi hp_lo hp_hi hκ)
  have hC := Classical.choose_spec (nonlinOp_weighted_pointwise_bound hμ_lo hμ_hi hp_lo hp_hi hκ)
  have hp0 : 0 ≤ p := by linarith
  have hp_pos : 0 < p := by linarith
  WeightedRadialSpace.mkOfBounds f
    (fun {t r} ht ↦ by dsimp only [f]; simp [not_le.mpr ht])
    ((nonlinOp_continuousOn μ hp0 w).congr fun q hq ↦ by dsimp only [f]; simp [Set.mem_Ici.mp hq.1])
    (fun {t} ht r ↦ by dsimp only [f]; simp [ht, nonlinOp_even])
    (fun {t} ht ↦ by
      rw [show (fun r ↦ r * f (t, r)) = fun r ↦ r * nonlinOp μ p w t r from
        funext fun r ↦ by dsimp only [f]; simp [ht]]
      exact nonlinOp_differentiable_mul μ hp0 w ht)
    ((nonlinOp_continuousOn_deriv_mul μ hp0 w).congr fun q hq ↦ by
      have heq : (fun y ↦ y * f (q.1, y)) = fun y ↦ y * nonlinOp μ p w q.1 y :=
        funext fun y ↦ by dsimp only [f]; simp [Set.mem_Ici.mp hq.1]
      dsimp only; rw [heq])
    (fun {t r} ht hr ↦ by dsimp only [f]; simp [ht, nonlinOp_eq_zero_of_cone μ hp_pos w ht hr])
    (C * ‖w‖ ^ p)
    (fun {t r} ht hr0 hrt ↦ by
      refine weightedVal_le_of_pointwise ht hr0 hrt ?_
      rw [show f (t, r) = nonlinOp μ p w t r by dsimp only [f]; simp [ht],
        show (fun y ↦ y * f (t, y)) = fun y ↦ y * nonlinOp μ p w t y from
          funext fun y ↦ by dsimp only [f]; simp [ht]]
      exact hC.2 w t r ht hr0 hrt)

/-- Pointwise evaluation formula for `nonlinOpSpace`. -/
@[simp]
theorem nonlinOpSpace_apply (μ p κ : ℝ) (hμ_lo : 14 / 5 ≤ μ) (hμ_hi : μ < 3)
    (hp_lo : 5 / 3 < p) (hp_hi : p ≤ 1 + 2 / μ) (hκ : IsAdmissibleKappa μ p κ)
    (w : WeightedRadialSpace κ) (t r : ℝ) :
    nonlinOpSpace μ p κ hμ_lo hμ_hi hp_lo hp_hi hκ w (t, r) =
      if 1 ≤ t then nonlinOp μ p w t r else 0 := by rfl

/-- **Proposition `prop:nonlinear` (`\eqref{qq:47}`, `\eqref{qq:48}`, `\eqref{qq:49}`)**:
for `14 / 5 ≤ μ < 3`, `5 / 3 < p ≤ 1 + 2 / μ`, and admissible `κ` satisfying
`\eqref{eq:kappa-range}`, the nonlinear operator `T` maps `X_κ` into `X_κ` and satisfies the
pointwise estimate `\eqref{qq:47}`, the norm bound `\eqref{qq:48}`, and the local Lipschitz bound
`\eqref{qq:49}`. -/
theorem nonlinear_weighted_estimates {μ p κ : ℝ}
    (hμ_lo : 14 / 5 ≤ μ) (hμ_hi : μ < 3) (hp_lo : 5 / 3 < p) (hp_hi : p ≤ 1 + 2 / μ)
    (hκ : IsAdmissibleKappa μ p κ) :
    ∃ C > 0,
      (∀ (w : WeightedRadialSpace κ) (t r : ℝ), 1 ≤ t → 0 ≤ r → r ≤ t →
        |nonlinOp μ p w t r| +
          (1 + r)⁻¹ * |deriv (fun y ↦ y * nonlinOp μ p w t y) r| ≤
            C * ‖w‖ ^ p * (weightA t r)⁻¹ * weightB t r ^ (1 - κ)) ∧
      (∀ w : WeightedRadialSpace κ,
        ‖nonlinOpSpace μ p κ hμ_lo hμ_hi hp_lo hp_hi hκ w‖ ≤ C * ‖w‖ ^ p) ∧
      (∀ w v : WeightedRadialSpace κ,
        ‖nonlinOpSpace μ p κ hμ_lo hμ_hi hp_lo hp_hi hκ w -
          nonlinOpSpace μ p κ hμ_lo hμ_hi hp_lo hp_hi hκ v‖ ≤
          C * (‖w‖ ^ (p - 1) + ‖v‖ ^ (p - 1)) * ‖w - v‖) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := nonlinOp_weighted_pointwise_bound hμ_lo hμ_hi hp_lo hp_hi hκ
  obtain ⟨C₂, hC₂, hbd₂⟩ := nonlinOp_sub_weighted_pointwise_bound hμ_lo hμ_hi hp_lo hp_hi hκ
  let C : ℝ := max C₁ C₂
  have h1 : ∀ (w : WeightedRadialSpace κ) (t r : ℝ), 1 ≤ t → 0 ≤ r → r ≤ t →
      |nonlinOp μ p w t r| + (1 + r)⁻¹ * |deriv (fun y ↦ y * nonlinOp μ p w t y) r| ≤
        C * ‖w‖ ^ p * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := fun w t r ht hr0 hrt ↦ by
    have hA_nn : 0 ≤ (weightA t r)⁻¹ := inv_nonneg.mpr (weightA_pos ht hr0).le
    have hB_nn : 0 ≤ weightB t r ^ (1 - κ) := Real.rpow_nonneg (weightB_pos hrt).le _
    have hw_nn : 0 ≤ ‖w‖ ^ p := Real.rpow_nonneg w.norm_nonneg p
    exact (hbd₁ w t r ht hr0 hrt).trans (by gcongr; exact le_max_left _ _)
  refine ⟨C, lt_max_of_lt_left hC₁, h1, fun w ↦
    WeightedRadialSpace.norm_le_of_forall_weightedVal_le _ fun t r ht hr0 hrt ↦
      weightedVal_le_of_pointwise ht hr0 hrt ?_, fun w v ↦
    WeightedRadialSpace.norm_le_of_forall_weightedVal_le _ fun t r ht hr0 hrt ↦
      weightedVal_le_of_pointwise ht hr0 hrt ?_⟩
  · rw [show nonlinOpSpace μ p κ hμ_lo hμ_hi hp_lo hp_hi hκ w (t, r) = nonlinOp μ p w t r by
        simp [ht],
      show deriv (fun y ↦ y * nonlinOpSpace μ p κ hμ_lo hμ_hi hp_lo hp_hi hκ w (t, y)) r =
        deriv (fun y ↦ y * nonlinOp μ p w t y) r by congr 1; ext y; simp [ht]]
    exact h1 w t r ht hr0 hrt
  · rw [show (nonlinOpSpace μ p κ hμ_lo hμ_hi hp_lo hp_hi hκ w -
        nonlinOpSpace μ p κ hμ_lo hμ_hi hp_lo hp_hi hκ v) (t, r) =
        nonlinOp μ p w t r - nonlinOp μ p v t r by simp [WeightedRadialSpace.sub_apply, ht],
      show deriv (fun y ↦ y * (nonlinOpSpace μ p κ hμ_lo hμ_hi hp_lo hp_hi hκ w -
        nonlinOpSpace μ p κ hμ_lo hμ_hi hp_lo hp_hi hκ v) (t, y)) r =
        deriv (fun y ↦ y * (nonlinOp μ p w t y - nonlinOp μ p v t y)) r by
        congr 1; ext y; simp [WeightedRadialSpace.sub_apply, ht]]
    have hA_nn : 0 ≤ (weightA t r)⁻¹ := inv_nonneg.mpr (weightA_pos ht hr0).le
    have hB_nn : 0 ≤ weightB t r ^ (1 - κ) := Real.rpow_nonneg (weightB_pos hrt).le _
    have hwv_nn : 0 ≤ (‖w‖ ^ (p - 1) + ‖v‖ ^ (p - 1)) * ‖w - v‖ :=
      mul_nonneg (add_nonneg (Real.rpow_nonneg w.norm_nonneg _)
        (Real.rpow_nonneg v.norm_nonneg _)) (w - v).norm_nonneg
    exact (hbd₂ w v t r ht hr0 hrt).trans (by
      rw [mul_assoc C₂, mul_assoc C₂, mul_assoc C₂, mul_assoc C, mul_assoc C, mul_assoc C]
      exact mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (by positivity))

end MainResults

end Papers.arxiv_2608_29258

end
