module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Burcu Gürbüz, Aytül Gökçe, Joseph Páez Chávez, Thomas Götz, "Modeling and analysis of a novel
   two-strain dengue epidemics model considering secondary infections with increased mortality",
   arXiv:2601.07403, https://arxiv.org/abs/2601.07403. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.ControlBarrier
public import Papers.arxiv_2601_07403.DFECompartmentDecay

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Nonlinear Local Asymptotic Stability of the DFE for $\mathcal{R}_0 < 1$
(`arXiv:2601.07403`, Section 3.2)

This module proves the full nonlinear local asymptotic stability part of the Section 3.2 Theorem
(`twostrainbg.tex`, lines 546–552): whenever `p.R0 < 1`, the disease-free equilibrium `p.dfe` of
the 14-compartment dengue host–vector ODE `vectorField p` is locally asymptotically stable on the
admissible state space, expressed both directly for differentiable trajectories and via the
canonical `ODE.IsAsympStableOn (vectorField p) admissibleSet p.dfe` predicate from
`PaperLib.Analysis.ODE.ControlBarrier`.

## Main declarations

- `Papers.arxiv_2601_07403.dfe_locally_asymptotically_stable_of_R0_lt_one`: explicit Lyapunov
  stability and local attractivity of `p.dfe` for differentiable admissible trajectories when
  `p.R0 < 1`.
- `Papers.arxiv_2601_07403.isAsympStableOn_dfe_of_R0_lt_one`: canonical
  `ODE.IsAsympStableOn (vectorField p) admissibleSet p.dfe` formulation when `p.R0 < 1`.

## Source correspondence

Corresponds to the $\mathcal{R}_0 < 1$ half of the Theorem in
`twostrainbg.tex` (`\label{Subsec:R0}`, lines 546–552).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_07403

open Filter Set Topology

private lemma zero_coord_decay {p : ModelParams} {γ : ℝ → DengueState} {t B ηAll : ℝ}
    (ht : 0 ≤ t) (hB : 0 ≤ B) {i : Fin 14} (M ηr : ℝ)
    (hdfe : p.dfe i = 0) (hu : 0 ≤ γ t i) (hle : γ t i ≤ M * Real.exp (-ηr * t))
    (hM : M ≤ B / 2) (hη : ηAll ≤ ηr) :
    |γ t i - p.dfe i| ≤ (B / 2) * Real.exp (-ηAll * t) := by
  rw [hdfe, sub_zero, abs_of_nonneg hu]
  have hexp : Real.exp (-ηr * t) ≤ Real.exp (-ηAll * t) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hη) ht)
  exact hle.trans ((mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_left hexp (by linarith only [hB])))

private lemma continuousOn_infectionLyapunov {c : ℝ} {γ : ℝ → DengueState} {s : ℝ}
    (hcont : ContinuousOn γ (Ici 0)) :
    ContinuousOn (fun r ↦ infectionLyapunov c (γ r)) (Icc 0 s) := by
  have hc : ∀ j : Fin 14, ContinuousOn (fun r ↦ γ r j) (Icc 0 s) := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn (hcont.mono Icc_subset_Ici_self)
  have hsum : ContinuousOn
      (fun r ↦ (γ r 1 + γ r 2 + γ r 7 + γ r 8) + c * (γ r 11 + γ r 12 + 2 * γ r 13))
      (Icc 0 s) :=
    ((((hc 1).add (hc 2)).add (hc 7)).add (hc 8)).add
      (continuousOn_const.mul (((hc 11).add (hc 12)).add (continuousOn_const.mul (hc 13))))
  simpa only [infectionLyapunov_def] using hsum

private lemma box_exp_decay_coords {p : ModelParams} {γ : ℝ → DengueState}
    {c gapI gapV rI rV B ηW δ W₀ Mbig K_W η₁ mR12 mS12 mR9 mS0 mU10 ηAll T t : ℝ}
    (hc_pos : 0 < c) (hgapI : gapI = p.γbar - c * p.β * p.dfeU / p.dfeS)
    (hgapV : gapV = c * p.κ - p.α * p.dfeS / p.dfeU)
    (hrI : rI = gapI * p.dfeS ^ 2 / (4 * c * p.β * (2 * p.dfeS + p.dfeU)))
    (hrV : rV = gapV * p.dfeU ^ 2 / (4 * (p.α * (p.dfeS + p.dfeU) + 2 * p.σ * p.dfeU)))
    (hgapI_pos : 0 < gapI) (hgapV_pos : 0 < gapV)
    (hB : 0 < B) (hB_le_S2 : B ≤ p.dfeS / 2) (hB_le_U2 : B ≤ p.dfeU / 2)
    (hB_le_rI : B ≤ rI) (hB_le_rV : B ≤ rV) (hηW_def : ηW = min (gapI / 2) (gapV / (2 * c)))
    (hηW_pos : 0 < ηW) (hδ_pos : 0 < δ) (hKW_ge1 : 1 ≤ K_W)
    (hMbig_gt : 1 < Mbig) (hW₀ : W₀ = B / (4 * Mbig))
    (hW0_le : infectionLyapunov c (γ 0) ≤ W₀) (hδ_le2 : δ ≤ B / (4 * K_W * Mbig))
    (hη₁_def : η₁ = min p.νbar ηW / 2) (hmR12_def : mR12 = 2 * p.γ / min p.νbar ηW)
    (hmS12_def : mS12 = 2 * (p.ν * (1 + mR12)) / min p.μ η₁)
    (hmR9_def : mR9 = 2 * p.γ / min p.μ ηW)
    (hmS0_def : mS0 = 2 * (p.α * (p.dfeS + B) / ((p.dfeU - B) * c)) / min p.μ ηW)
    (hmU10_def : mU10 = 2 * (p.β * (p.dfeU + B) / (p.dfeS - B)) / min p.κ ηW)
    (hηAll_def : ηAll = min (min ηW η₁)
      (min (min p.μ η₁ / 2) (min (min p.μ ηW / 2) (min p.κ ηW / 2))))
    (hM_eq : Mbig = 1 + 1 / c + mR12 + mS12 + mR9 + mS0 + mU10)
    (hcoord0 : ∀ i : Fin 14, |γ 0 i - p.dfe i| < δ)
    (hcont : ContinuousOn γ (Ici 0))
    (hγ : ∀ s > 0, HasDerivAt γ (vectorField p (γ s)) s)
    (hAdm : ∀ s ≥ 0, IsAdmissibleState (γ s))
    (hbox : ∀ s ∈ Icc 0 T, ∀ i : Fin 14, |γ s i - p.dfe i| ≤ B)
    (ht : t ∈ Icc 0 T) :
    ∀ i : Fin 14, |γ t i - p.dfe i| ≤ (B / 2) * Real.exp (-ηAll * t) := by
  intro i
  have hB_lt_S : B < p.dfeS := by linarith only [p.dfeS_pos, hB_le_S2]
  have hB_lt_U : B < p.dfeU := by linarith only [p.dfeU_pos, hB_le_U2]
  have ht0 : 0 ≤ t := ht.1
  have hW₀_pos : 0 < W₀ := by rw [hW₀]; positivity
  have hmR12_pos : 0 < mR12 := by
    rw [hmR12_def]; exact div_pos (by positivity [p.γ_pos]) (lt_min p.νbar_pos hηW_pos)
  have hmS12_pos : 0 < mS12 := by
    rw [hmS12_def, hη₁_def]
    exact div_pos (by positivity [p.ν_pos]) (lt_min p.μ_pos (half_pos (lt_min p.νbar_pos hηW_pos)))
  have hmR9_pos : 0 < mR9 := by
    rw [hmR9_def]; exact div_pos (by positivity [p.γ_pos]) (lt_min p.μ_pos hηW_pos)
  have hmS0_pos : 0 < mS0 := by
    rw [hmS0_def]
    have h1 : 0 < p.dfeU - B := sub_pos.2 hB_lt_U
    have h2 : 0 < p.α := p.α_pos; have h3 : 0 < p.dfeS := p.dfeS_pos
    exact div_pos (by positivity) (lt_min p.μ_pos hηW_pos)
  have hmU10_pos : 0 < mU10 := by
    rw [hmU10_def]
    have h1 : 0 < p.dfeS - B := sub_pos.2 hB_lt_S
    have h2 : 0 < p.β := p.β_pos; have h3 : 0 < p.dfeU := p.dfeU_pos
    exact div_pos (by positivity) (lt_min p.κ_pos hηW_pos)
  have hbox_sub : ∀ s ∈ Icc 0 t, ∀ j : Fin 14, |γ s j - p.dfe j| ≤ B := fun s hs ↦
    hbox s ⟨hs.1, hs.2.trans ht.2⟩
  have hW_decay : ∀ s ∈ Icc 0 t, infectionLyapunov c (γ s) ≤ W₀ * Real.exp (-ηW * s) :=
    fun s hs ↦ by
    have hW_cont : ContinuousOn (fun r ↦ infectionLyapunov c (γ r)) (Icc 0 s) :=
      continuousOn_infectionLyapunov hcont
    have hgron := TauCeti.le_mul_exp_integral_of_deriv_le_mul (q := fun _ ↦ -ηW) hs.1 hW_cont
      continuousOn_const intervalIntegrable_const
      (fun r hr ↦ hasDerivAt_infectionLyapunov c (hγ r hr.1))
      (fun r hr ↦ lyapunov_ineq_at_box hc_pos hgapI hgapV hrI hrV hgapI_pos hgapV_pos hB
        hB_le_S2 hB_le_U2 hB_le_rI hB_le_rV hηW_def (hAdm r hr.1.le)
        (hbox_sub r ⟨hr.1.le, hr.2.le.trans hs.2⟩))
    have hint : ∫ _ in (0 : ℝ)..s, (-ηW) = -ηW * s := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    rw [hint] at hgron
    exact hgron.trans (mul_le_mul_of_nonneg_right hW0_le (Real.exp_pos _).le)
  have hIH_le : ∀ s ∈ Icc 0 t, γ s 1 + γ s 2 + γ s 7 + γ s 8 ≤ W₀ * Real.exp (-ηW * s) :=
    fun s hs ↦ by
      have hnn := (hAdm s hs.1).1
      have hW := hW_decay s hs
      rw [infectionLyapunov_def] at hW
      have hv : 0 ≤ c * (γ s 11 + γ s 12 + 2 * γ s 13) :=
        mul_nonneg hc_pos.le (by linarith only [hnn 11, hnn 12, hnn 13])
      linarith only [hW, hv]
  have hVH_le : ∀ s ∈ Icc 0 t, γ s 11 + γ s 12 + 2 * γ s 13 ≤ (W₀ / c) * Real.exp (-ηW * s) :=
    fun s hs ↦ by
      have hnn := (hAdm s hs.1).1
      have hW := hW_decay s hs
      rw [infectionLyapunov_def] at hW
      have hi : 0 ≤ γ s 1 + γ s 2 + γ s 7 + γ s 8 :=
        by linarith only [hnn 1, hnn 2, hnn 7, hnn 8]
      have hcW : c * (γ s 11 + γ s 12 + 2 * γ s 13) ≤ W₀ * Real.exp (-ηW * s) :=
        by linarith only [hW, hi]
      rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]
      linarith only [hcW]
  have hδ_le_W0 : δ ≤ W₀ := by
    calc δ ≤ B / (4 * K_W * Mbig) := hδ_le2
      _ ≤ B / (4 * 1 * Mbig) :=
          div_le_div_of_nonneg_left hB.le (by positivity)
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hKW_ge1 (by norm_num)) (by linarith only [hMbig_gt]))
      _ = W₀ := by rw [hW₀]; ring
  have hS0_abs := dfeS_abs_decay_box hc_pos hηW_pos hB hB_lt_U hW₀_pos.le hδ_pos ht0 hcont hγ hAdm
    (by simpa only [ModelParams.dfe_0] using hcoord0 0) hbox_sub hVH_le
  have hU10_abs := dfeU_abs_decay_box hηW_pos hB hB_lt_S hW₀_pos.le hδ_pos ht0 hcont hγ hAdm
    (by simpa only [ModelParams.dfe_10] using hcoord0 10) hbox_sub hIH_le
  rcases secondary_human_decay_box hηW_pos hW₀_pos.le hδ_pos ht0 hmR12_def hη₁_def hmS12_def
    hmR9_def hcont hγ hAdm hcoord0 hIH_le hδ_le_W0 with ⟨hR3_le, hR4_le, hS5_le, hS6_le, hR9_le⟩
  have hexp_le : ∀ r : ℝ, ηAll ≤ r → Real.exp (-r * t) ≤ Real.exp (-ηAll * t) := fun r hr ↦
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hr) ht0)
  have hηAll_W : ηAll ≤ ηW := by rw [hηAll_def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hηAll_1 : ηAll ≤ η₁ := by rw [hηAll_def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hηAll_S : ηAll ≤ min p.μ η₁ / 2 := by
    rw [hηAll_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hηAll_μ : ηAll ≤ min p.μ ηW / 2 := by
    rw [hηAll_def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηAll_κ : ηAll ≤ min p.κ ηW / 2 := by
    rw [hηAll_def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hW0_Mbig : Mbig * W₀ = B / 4 := by
    rw [hW₀]; field_simp [(by linarith : Mbig ≠ 0)]
  have hnn_t := (hAdm t ht0).1
  have hIH_t := hIH_le t ⟨ht0, le_rfl⟩
  have hVH_t := hVH_le t ⟨ht0, le_rfl⟩
  have hW0_le_B2 : W₀ ≤ B / 2 := by
    have h1 : 1 * W₀ ≤ Mbig * W₀ := mul_le_mul_of_nonneg_right hMbig_gt.le hW₀_pos.le
    linarith
  have hc_inv_pos : 0 < 1 / c := by positivity
  have hW0c_le_B2 : W₀ / c ≤ B / 2 := by
    have h1 : 1 / c ≤ Mbig := by rw [hM_eq]; linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hW₀_pos.le
    have h3 : (1 / c) * W₀ = W₀ / c := by ring
    linarith
  have hδ_B4 : δ ≤ B / 4 := by
    calc δ ≤ W₀ := hδ_le_W0
      _ = (1 * W₀) := (one_mul _).symm
      _ ≤ Mbig * W₀ := mul_le_mul_of_nonneg_right hMbig_gt.le hW₀_pos.le
      _ = B / 4 := hW0_Mbig
  have hbound : ∀ m : ℝ, m ≤ Mbig → δ + m * W₀ ≤ B / 2 := fun m hm ↦ by
    have h2 := mul_le_mul_of_nonneg_right hm hW₀_pos.le
    linarith
  have h1_le : γ t 1 ≤ W₀ * Real.exp (-ηW * t) := by
    have h1 := hnn_t 2; have h2 := hnn_t 7; have h3 := hnn_t 8; linarith
  have h2_le : γ t 2 ≤ W₀ * Real.exp (-ηW * t) := by
    have h1 := hnn_t 1; have h2 := hnn_t 7; have h3 := hnn_t 8; linarith
  have h7_le : γ t 7 ≤ W₀ * Real.exp (-ηW * t) := by
    have h1 := hnn_t 1; have h2 := hnn_t 2; have h3 := hnn_t 8; linarith
  have h8_le : γ t 8 ≤ W₀ * Real.exp (-ηW * t) := by
    have h1 := hnn_t 1; have h2 := hnn_t 2; have h3 := hnn_t 7; linarith
  have h11_le : γ t 11 ≤ (W₀ / c) * Real.exp (-ηW * t) := by
    have h1 := hnn_t 12; have h2 := hnn_t 13; linarith
  have h12_le : γ t 12 ≤ (W₀ / c) * Real.exp (-ηW * t) := by
    have h1 := hnn_t 11; have h2 := hnn_t 13; linarith
  have h13_le : γ t 13 ≤ (W₀ / c) * Real.exp (-ηW * t) := by
    have h1 := hnn_t 11; have h2 := hnn_t 12; have h3 := hnn_t 13; linarith
  have hmS0_le : mS0 ≤ Mbig := by rw [hM_eq]; linarith [hc_inv_pos]
  have hmU10_le : mU10 ≤ Mbig := by rw [hM_eq]; linarith [hc_inv_pos]
  have hmR12_le : mR12 ≤ Mbig := by rw [hM_eq]; linarith [hc_inv_pos]
  have hmS12_le : mS12 ≤ Mbig := by rw [hM_eq]; linarith [hc_inv_pos]
  have hmR9_le : mR9 ≤ Mbig := by rw [hM_eq]; linarith [hc_inv_pos]
  fin_cases i
  · change |γ t 0 - p.dfe 0| ≤ (B / 2) * Real.exp (-ηAll * t); rw [ModelParams.dfe_0]
    exact hS0_abs.trans ((mul_le_mul_of_nonneg_right (by rw [← hmS0_def]; exact hbound mS0 hmS0_le)
      (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left (hexp_le _ hηAll_μ) (by linarith)))
  · exact zero_coord_decay ht0 hB.le W₀ ηW (ModelParams.dfe_1 p) (hnn_t 1) h1_le hW0_le_B2 hηAll_W
  · exact zero_coord_decay ht0 hB.le W₀ ηW (ModelParams.dfe_2 p) (hnn_t 2) h2_le hW0_le_B2 hηAll_W
  · exact zero_coord_decay ht0 hB.le (δ + mR12 * W₀) η₁
      (ModelParams.dfe_3 p) (hnn_t 3) hR3_le (hbound mR12 hmR12_le) hηAll_1
  · exact zero_coord_decay ht0 hB.le (δ + mR12 * W₀) η₁
      (ModelParams.dfe_4 p) (hnn_t 4) hR4_le (hbound mR12 hmR12_le) hηAll_1
  · exact zero_coord_decay ht0 hB.le (δ + mS12 * W₀) (min p.μ η₁ / 2)
      (ModelParams.dfe_5 p) (hnn_t 5) hS5_le (hbound mS12 hmS12_le) hηAll_S
  · exact zero_coord_decay ht0 hB.le (δ + mS12 * W₀) (min p.μ η₁ / 2)
      (ModelParams.dfe_6 p) (hnn_t 6) hS6_le (hbound mS12 hmS12_le) hηAll_S
  · exact zero_coord_decay ht0 hB.le W₀ ηW (ModelParams.dfe_7 p) (hnn_t 7) h7_le hW0_le_B2 hηAll_W
  · exact zero_coord_decay ht0 hB.le W₀ ηW (ModelParams.dfe_8 p) (hnn_t 8) h8_le hW0_le_B2 hηAll_W
  · exact zero_coord_decay ht0 hB.le (δ + mR9 * W₀) (min p.μ ηW / 2)
      (ModelParams.dfe_9 p) (hnn_t 9) hR9_le (hbound mR9 hmR9_le) hηAll_μ
  · change |γ t 10 - p.dfe 10| ≤ (B / 2) * Real.exp (-ηAll * t); rw [ModelParams.dfe_10]
    exact hU10_abs.trans ((mul_le_mul_of_nonneg_right
      (by rw [← hmU10_def]; exact hbound mU10 hmU10_le)
      (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left (hexp_le _ hηAll_κ) (by linarith)))
  · exact zero_coord_decay ht0 hB.le (W₀ / c) ηW
      (ModelParams.dfe_11 p) (hnn_t 11) h11_le hW0c_le_B2 hηAll_W
  · exact zero_coord_decay ht0 hB.le (W₀ / c) ηW
      (ModelParams.dfe_12 p) (hnn_t 12) h12_le hW0c_le_B2 hηAll_W
  · exact zero_coord_decay ht0 hB.le (W₀ / c) ηW
      (ModelParams.dfe_13 p) (hnn_t 13) h13_le hW0c_le_B2 hηAll_W

private lemma las_box_core {p : ModelParams} {c gapI gapV rI rV rPop ηW B : ℝ}
    (hc_pos : 0 < c) (hgapI : gapI = p.γbar - c * p.β * p.dfeU / p.dfeS)
    (hgapV : gapV = c * p.κ - p.α * p.dfeS / p.dfeU)
    (hrI : rI = gapI * p.dfeS ^ 2 / (4 * c * p.β * (2 * p.dfeS + p.dfeU)))
    (hrV : rV = gapV * p.dfeU ^ 2 / (4 * (p.α * (p.dfeS + p.dfeU) + 2 * p.σ * p.dfeU)))
    (hrPop : rPop = min (min (p.dfeS / 2) (p.dfeU / 2)) (min rI rV))
    (hηW_def : ηW = min (gapI / 2) (gapV / (2 * c)))
    (hgapI_pos : 0 < gapI) (hgapV_pos : 0 < gapV) (hηW_pos : 0 < ηW)
    (hB : 0 < B) (hB_le : B ≤ rPop) :
    ∃ δ > 0, ∀ γ : ℝ → DengueState,
      ContinuousOn γ (Ici 0) →
      (∀ t > 0, HasDerivAt γ (vectorField p (γ t)) t) →
      (∀ t ≥ 0, IsAdmissibleState (γ t)) →
      ‖γ 0 - p.dfe‖ < δ →
      (∀ t ≥ 0, ‖γ t - p.dfe‖ ≤ 4 * B) ∧ Tendsto γ atTop (𝓝 p.dfe) := by
  have hB_le_min : B ≤ min (min (p.dfeS / 2) (p.dfeU / 2)) (min rI rV) := hrPop ▸ hB_le
  have hB_le_S2 : B ≤ p.dfeS / 2 := hB_le_min.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hB_le_U2 : B ≤ p.dfeU / 2 := hB_le_min.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hB_le_rI : B ≤ rI := hB_le_min.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hB_le_rV : B ≤ rV := hB_le_min.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hB_lt_S : B < p.dfeS := by linarith [p.dfeS_pos]
  have hB_lt_U : B < p.dfeU := by linarith [p.dfeU_pos]
  let K_W : ℝ := 4 + 4 * c
  have hKW_pos : 0 < K_W := by dsimp only [K_W]; positivity
  have hKW_ge1 : 1 ≤ K_W := by dsimp only [K_W]; linarith
  let η₁ : ℝ := min p.νbar ηW / 2
  let mR12 : ℝ := 2 * p.γ / min p.νbar ηW
  let mS12 : ℝ := 2 * (p.ν * (1 + mR12)) / min p.μ η₁
  let mR9 : ℝ := 2 * p.γ / min p.μ ηW
  let mS0 : ℝ := 2 * (p.α * (p.dfeS + B) / ((p.dfeU - B) * c)) / min p.μ ηW
  let mU10 : ℝ := 2 * (p.β * (p.dfeU + B) / (p.dfeS - B)) / min p.κ ηW
  have hS0_sub : 0 < p.dfeU - B := sub_pos.2 hB_lt_U
  have hU10_sub : 0 < p.dfeS - B := sub_pos.2 hB_lt_S
  have hmR12_pos : 0 < mR12 := div_pos (by positivity [p.γ_pos]) (lt_min p.νbar_pos hηW_pos)
  have hmS12_pos : 0 < mS12 :=
    div_pos (by positivity [p.ν_pos]) (lt_min p.μ_pos (half_pos (lt_min p.νbar_pos hηW_pos)))
  have hmR9_pos : 0 < mR9 := div_pos (by positivity [p.γ_pos]) (lt_min p.μ_pos hηW_pos)
  have hmS0_pos : 0 < mS0 := by
    have := p.α_pos; have := p.dfeS_pos; exact div_pos (by positivity) (lt_min p.μ_pos hηW_pos)
  have hmU10_pos : 0 < mU10 := by
    have := p.β_pos; have := p.dfeU_pos; exact div_pos (by positivity) (lt_min p.κ_pos hηW_pos)
  let Mbig : ℝ := 1 + 1 / c + mR12 + mS12 + mR9 + mS0 + mU10
  have hMbig_gt : 1 < Mbig := by
    dsimp only [Mbig]; have hc_inv : 0 < 1 / c := by positivity
    linarith
  let δ : ℝ := min (B / 8) (B / (4 * K_W * Mbig))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ_pos, fun γ hcont hγ hAdm h0 ↦ ?_⟩
  have hcoord0 : ∀ i : Fin 14, |γ 0 i - p.dfe i| < δ := fun i ↦
    (dist_dfe_ge_coord p (γ 0) i).trans_lt h0
  have hδ_le1 : δ ≤ B / 8 := min_le_left _ _
  have hδ_le2 : δ ≤ B / (4 * K_W * Mbig) := min_le_right _ _
  let W₀ : ℝ := B / (4 * Mbig)
  have hW0_le : infectionLyapunov c (γ 0) ≤ W₀ := by
    rw [infectionLyapunov_def]
    have h1 := (abs_lt.1 (by simpa using hcoord0 1)).2
    have h2 := (abs_lt.1 (by simpa using hcoord0 2)).2
    have h7 := (abs_lt.1 (by simpa using hcoord0 7)).2
    have h8 := (abs_lt.1 (by simpa using hcoord0 8)).2
    have h11 := (abs_lt.1 (by simpa using hcoord0 11)).2
    have h12 := (abs_lt.1 (by simpa using hcoord0 12)).2
    have h13 := (abs_lt.1 (by simpa using hcoord0 13)).2
    have hv : γ 0 11 + γ 0 12 + 2 * γ 0 13 ≤ 4 * δ := by linarith
    have hvc : c * (γ 0 11 + γ 0 12 + 2 * γ 0 13) ≤ c * (4 * δ) :=
      mul_le_mul_of_nonneg_left hv hc_pos.le
    have hsum : (γ 0 1 + γ 0 2 + γ 0 7 + γ 0 8) + c * (γ 0 11 + γ 0 12 + 2 * γ 0 13) ≤
        K_W * δ := by dsimp only [K_W]; linarith
    have hmul : K_W * δ ≤ W₀ := by
      calc K_W * δ ≤ K_W * (B / (4 * K_W * Mbig)) := mul_le_mul_of_nonneg_left hδ_le2 hKW_pos.le
        _ = W₀ := by dsimp only [W₀]; field_simp [hKW_pos.ne']
    exact hsum.trans hmul
  let ηAll : ℝ := min (min ηW η₁)
    (min (min p.μ η₁ / 2) (min (min p.μ ηW / 2) (min p.κ ηW / 2)))
  have hηAll_pos : 0 < ηAll := by
    have hη₁_pos : 0 < η₁ := half_pos (lt_min p.νbar_pos hηW_pos)
    exact lt_min (lt_min hηW_pos hη₁_pos)
      (lt_min (half_pos (lt_min p.μ_pos hη₁_pos))
        (lt_min (half_pos (lt_min p.μ_pos hηW_pos)) (half_pos (lt_min p.κ_pos hηW_pos))))
  have hprop : ∀ {T : ℝ}, 0 ≤ T →
      (∀ s ∈ Icc 0 T, ∀ i : Fin 14, |γ s i - p.dfe i| ≤ B) →
      ∀ t ∈ Icc 0 T, ∀ i : Fin 14, |γ t i - p.dfe i| ≤ (B / 2) * Real.exp (-ηAll * t) :=
    fun {T} _ hbox t ht ↦ box_exp_decay_coords hc_pos hgapI hgapV hrI hrV hgapI_pos hgapV_pos
      hB hB_le_S2 hB_le_U2 hB_le_rI hB_le_rV hηW_def hηW_pos hδ_pos hKW_ge1 hMbig_gt rfl hW0_le
      hδ_le2 rfl rfl rfl rfl rfl rfl rfl rfl hcoord0 hcont hγ hAdm hbox ht
  have hbox_all := first_exit_time_contradiction hB hηAll_pos
    (fun i ↦ (hcoord0 i).trans_le hδ_le1) hcont hprop
  have hexp_all : ∀ t ≥ 0, ‖γ t - p.dfe‖ ≤ 2 * B * Real.exp (-ηAll * t) := fun t ht ↦ by
    have hnorm := norm_sub_dfe_le_four_mul (by positivity : 0 ≤ (B / 2) * Real.exp (-ηAll * t))
      (hprop ht (fun s hs ↦ hbox_all s hs.1) t (right_mem_Icc.2 ht))
    linarith
  refine ⟨fun t ht ↦ (hexp_all t ht).trans ?_, ?_⟩
  · have hexp1 : Real.exp (-ηAll * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [hηAll_pos]
    nlinarith [Real.exp_pos (-ηAll * t)]
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hexp0 : Tendsto (fun t : ℝ ↦ 2 * B * Real.exp (-ηAll * t)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 2 * B)).mul
        (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hηAll_pos)))
    filter_upwards [eventually_ge_atTop (0 : ℝ), hexp0.eventually (gt_mem_nhds hε)] with t ht hlt
    rw [dist_eq_norm]
    exact (hexp_all t ht).trans_lt hlt

private lemma dfe_las_on_continuous_solutions (p : ModelParams) (hR0 : p.R0 < 1) :
    (∀ ε > 0, ∃ δ > 0, ∀ γ : ℝ → DengueState,
      ContinuousOn γ (Ici 0) →
      (∀ t > 0, HasDerivAt γ (vectorField p (γ t)) t) →
      (∀ t ≥ 0, IsAdmissibleState (γ t)) →
      ‖γ 0 - p.dfe‖ < δ → ∀ t ≥ 0, ‖γ t - p.dfe‖ < ε) ∧
    (∃ δ₀ > 0, ∀ γ : ℝ → DengueState,
      ContinuousOn γ (Ici 0) →
      (∀ t > 0, HasDerivAt γ (vectorField p (γ t)) t) →
      (∀ t ≥ 0, IsAdmissibleState (γ t)) →
      ‖γ 0 - p.dfe‖ < δ₀ → Tendsto γ atTop (𝓝 p.dfe)) := by
  have hab : p.α * p.β < p.κ * p.γbar := p.R0_lt_one_iff.1 hR0
  have hS_pos := p.dfeS_pos; have hU_pos := p.dfeU_pos
  have hα_pos := p.α_pos; have hβ_pos := p.β_pos; have hκ_pos := p.κ_pos
  have hσ_pos := p.σ_pos; have hγb_pos := p.γbar_pos
  let c : ℝ := (p.dfeS / (2 * p.dfeU)) * (p.α / p.κ + p.γbar / p.β)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hc_gt : p.α * p.dfeS / (p.κ * p.dfeU) < c := by
    dsimp only [c]; rw [div_lt_iff₀ (mul_pos hκ_pos hU_pos)]
    have h1 : p.dfeS / (2 * p.dfeU) * (p.α / p.κ + p.γbar / p.β) * (p.κ * p.dfeU) =
        p.dfeS * (p.α * p.β + p.κ * p.γbar) / (2 * p.β) := by
      field_simp [hU_pos.ne', hκ_pos.ne', hβ_pos.ne']
    rw [h1, lt_div_iff₀ (by positivity)]; nlinarith
  have hc_lt : c < p.γbar * p.dfeS / (p.β * p.dfeU) := by
    dsimp only [c]; rw [lt_div_iff₀ (mul_pos hβ_pos hU_pos)]
    have h1 : p.dfeS / (2 * p.dfeU) * (p.α / p.κ + p.γbar / p.β) * (p.β * p.dfeU) =
        p.dfeS * (p.α * p.β + p.κ * p.γbar) / (2 * p.κ) := by
      field_simp [hU_pos.ne', hκ_pos.ne', hβ_pos.ne']
    rw [h1, div_lt_iff₀ (by positivity)]; nlinarith
  let gapI : ℝ := p.γbar - c * p.β * p.dfeU / p.dfeS
  let gapV : ℝ := c * p.κ - p.α * p.dfeS / p.dfeU
  have hgapI : 0 < gapI := by
    have h1 := (lt_div_iff₀ (mul_pos hβ_pos hU_pos)).1 hc_lt
    dsimp only [gapI]; rw [sub_pos, div_lt_iff₀ hS_pos]; linarith
  have hgapV : 0 < gapV := by
    have h1 := (div_lt_iff₀ (mul_pos hκ_pos hU_pos)).1 hc_gt
    dsimp only [gapV]; rw [sub_pos, div_lt_iff₀ hU_pos]; linarith
  let rI : ℝ := gapI * p.dfeS ^ 2 / (4 * c * p.β * (2 * p.dfeS + p.dfeU))
  let rV : ℝ := gapV * p.dfeU ^ 2 / (4 * (p.α * (p.dfeS + p.dfeU) + 2 * p.σ * p.dfeU))
  let rPop : ℝ := min (min (p.dfeS / 2) (p.dfeU / 2)) (min rI rV)
  have hrI_pos : 0 < rI := by dsimp only [rI]; positivity
  have hrV_pos : 0 < rV := by dsimp only [rV]; positivity
  have hrPop_pos : 0 < rPop :=
    lt_min (lt_min (by positivity) (by positivity)) (lt_min hrI_pos hrV_pos)
  let ηW : ℝ := min (gapI / 2) (gapV / (2 * c))
  have hηW_pos : 0 < ηW := lt_min (by positivity) (by positivity)
  have hcore : ∀ B, 0 < B → B ≤ rPop →
      ∃ δ > 0, ∀ γ : ℝ → DengueState,
        ContinuousOn γ (Ici 0) →
        (∀ t > 0, HasDerivAt γ (vectorField p (γ t)) t) →
        (∀ t ≥ 0, IsAdmissibleState (γ t)) →
        ‖γ 0 - p.dfe‖ < δ →
        (∀ t ≥ 0, ‖γ t - p.dfe‖ ≤ 4 * B) ∧ Tendsto γ atTop (𝓝 p.dfe) := fun B hB hB_le ↦
    las_box_core hc_pos rfl rfl rfl rfl rfl rfl hgapI hgapV hηW_pos hB hB_le
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · let B := min rPop (ε / 8)
    obtain ⟨δ, hδ_pos, hδ⟩ := hcore B (lt_min hrPop_pos (by positivity)) (min_le_left _ _)
    refine ⟨δ, hδ_pos, fun γ hcont hγ hAdm h0 t ht ↦ ?_⟩
    have hle := (hδ γ hcont hγ hAdm h0).1 t ht
    have hB_eps : B ≤ ε / 8 := min_le_right _ _
    linarith
  · obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hcore rPop hrPop_pos le_rfl
    exact ⟨δ₀, hδ₀_pos, fun γ hcont hγ hAdm h0 ↦ (hδ₀ γ hcont hγ hAdm h0).2⟩

/-- **Local asymptotic stability of `p.dfe` for $\mathcal{R}_0 < 1$ (`Subsec:R0` Theorem)**:
When `p.R0 < 1`, the disease-free equilibrium `p.dfe` of the full 14-compartment nonlinear ODE
`vectorField p` is locally asymptotically stable on `IsAdmissibleState`:
1. (**Lyapunov stability**) For every $\varepsilon > 0$ there exists $\delta > 0$ such that every
   admissible trajectory `γ` on `[0, ∞)` with `‖γ 0 - p.dfe‖ < δ` satisfies `‖γ t - p.dfe‖ < ε`
   for all `t ≥ 0`.
2. (**Local attractivity**) There exists $\delta_0 > 0$ such that every admissible trajectory `γ`
   on `[0, ∞)` with `‖γ 0 - p.dfe‖ < δ₀` converges to `p.dfe` (`Tendsto γ atTop (𝓝 p.dfe)`). -/
theorem dfe_locally_asymptotically_stable_of_R0_lt_one (p : ModelParams) (hR0 : p.R0 < 1) :
    (∀ ε > 0, ∃ δ > 0, ∀ γ : ℝ → DengueState,
      (∀ t ≥ 0, HasDerivAt γ (vectorField p (γ t)) t) →
      (∀ t ≥ 0, IsAdmissibleState (γ t)) →
      ‖γ 0 - p.dfe‖ < δ → ∀ t ≥ 0, ‖γ t - p.dfe‖ < ε) ∧
    (∃ δ₀ > 0, ∀ γ : ℝ → DengueState,
      (∀ t ≥ 0, HasDerivAt γ (vectorField p (γ t)) t) →
      (∀ t ≥ 0, IsAdmissibleState (γ t)) →
      ‖γ 0 - p.dfe‖ < δ₀ → Tendsto γ atTop (𝓝 p.dfe)) := by
  obtain ⟨hstab, hattr⟩ := dfe_las_on_continuous_solutions p hR0
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨δ, hδ_pos, hδ⟩ := hstab ε hε
    exact ⟨δ, hδ_pos, fun γ hγ hAdm h0 ↦ hδ γ
      (fun s hs ↦ (hγ s hs).continuousAt.continuousWithinAt)
      (fun t ht ↦ hγ t ht.le) hAdm h0⟩
  · obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hattr
    exact ⟨δ₀, hδ₀_pos, fun γ hγ hAdm h0 ↦ hδ₀ γ
      (fun s hs ↦ (hγ s hs).continuousAt.continuousWithinAt)
      (fun t ht ↦ hγ t ht.le) hAdm h0⟩

/-- **Canonical `ODE.IsAsympStableOn` local asymptotic stability of `p.dfe` (`Subsec:R0`
Theorem)**: when `p.R0 < 1`, `p.dfe` is locally asymptotically stable on `admissibleSet` in the
canonical `PaperLib` sense `ODE.IsAsympStableOn (vectorField p) admissibleSet p.dfe`. -/
theorem isAsympStableOn_dfe_of_R0_lt_one (p : ModelParams) (hR0 : p.R0 < 1) :
    ODE.IsAsympStableOn (vectorField p) admissibleSet p.dfe := by
  obtain ⟨hstab, hattr⟩ := dfe_las_on_continuous_solutions p hR0
  rw [ODE.isAsympStableOn_iff, ODE.isLyapunovStableOn_iff]
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨δ, hδ_pos, hδ⟩ := hstab ε hε
    refine ⟨δ, hδ_pos, fun x₀ _ hx₀ γ hsol t ht ↦ ?_⟩
    rw [dist_eq_norm] at hx₀ ⊢
    exact hδ γ hsol.continuousOn (fun s hs ↦ hsol.hasDerivAt hs)
      (fun s hs ↦ hsol.mem_domain hs) (by rwa [hsol.apply_zero]) t ht
  · obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hattr
    refine ⟨δ₀, hδ₀_pos, fun x₀ _ hx₀ γ hsol ↦ ?_⟩
    rw [dist_eq_norm] at hx₀
    exact hδ₀ γ hsol.continuousOn (fun s hs ↦ hsol.hasDerivAt hs)
      (fun s hs ↦ hsol.mem_domain hs) (by rwa [hsol.apply_zero])

end Papers.arxiv_2601_07403
