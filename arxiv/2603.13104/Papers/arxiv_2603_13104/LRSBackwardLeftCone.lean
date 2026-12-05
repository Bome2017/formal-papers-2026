module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ester Beatriz, Everaldo M. Bonotto,
   Phillipo Lappicy, "The Bianchi IX attractor in modified gravity", arXiv:2603.13104,
   https://arxiv.org/abs/2603.13104, DOI: https://doi.org/10.1063/5.0333743. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_13104/README.md.
-/

public import Papers.arxiv_2603_13104.LRSBackwardFlow

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Left-Cone Backward Dichotomy and Invariant Blowup Subcone on `LRS1Set5`

Sharp backward-time dichotomy in the left cone `Σ₊ < -1` (`lrs1Set5_backward_leftCone_dichotomy`)
and the positively/negatively invariant finite-time backward blowup subcone
`lrs1Set5_backward_leftInvariantCone_blowup` under standard Lean axioms.

## Main declarations

* `lrs1Set5_backward_leftCone_dichotomy`
* `lrs1Set5_backward_leftInvariantCone_blowup`

## Source correspondence

* `main.tex`: `\label{LRS1IXdef}`,
  `\label{lem:LRS3d}` (correction of backward left-cone dynamics).
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2603_13104

section LeftConeBlowup

private lemma r_ratio_hasDerivAt {v : ℝ} {x w x' w' : ℝ → ℝ} {s : ℝ}
    (hx : HasDerivAt x (x' s) s) (hw : HasDerivAt w (w' s) s) (hx0 : x s ≠ 0)
    (hx'_eq : x' s = 4 * v * x s ^ 3 + x s ^ 2 - 4 * v * x s - 1 - 3 * w s ^ 2)
    (hw'_eq : w' s = 4 * (v * x s + 1) * x s * w s) :
    let r : ℝ → ℝ := fun τ ↦ w τ ^ 2 / x τ ^ 3
    HasDerivAt r (r s * ((9 * r s - 4 * v) * x s ^ 2 + 5 * x s + 12 * v + 3 / x s)) s := by
  refine ((hw.pow 2).div (hx.pow 3) (pow_ne_zero 3 hx0)).congr_deriv ?_
  rw [hx'_eq, hw'_eq]; norm_num; field_simp [hx0]; ring

private lemma wx_ratio_hasDerivAt {v : ℝ} {x w x' w' : ℝ → ℝ} {s : ℝ}
    (hx : HasDerivAt x (x' s) s) (hw : HasDerivAt w (w' s) s) (hx0 : x s ≠ 0)
    (hx'_eq : x' s = (x s ^ 2 - 1) * (4 * v * x s + 1) - 3 * w s ^ 2)
    (hw'_eq : w' s = 4 * (v * x s + 1) * x s * w s) :
    HasDerivAt (fun τ ↦ w τ / x τ)
      (w s / x s ^ 2 * (3 * x s ^ 2 + 4 * v * x s + 1 + 3 * w s ^ 2)) s := by
  refine (hw.div hx hx0).congr_deriv ?_
  rw [hx'_eq, hw'_eq]; ring

private lemma left_cone_r_lt_two {v : ℝ} (hv : v ∈ Ioo 0 1) {t₀ : ℝ}
    {I I_s : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hI_s_ord : I_s.OrdConnected)
    (hI_s_eq : I_s = {s : ℝ | 0 ≤ s ∧ t₀ - s ∈ I})
    (hI_form : I = univ ∨ ∃ T_min < t₀, I = Ioi T_min)
    (hγ_prop : ∀ t ∈ I, γ t ∈ LRS1Set5 ∧ HasDerivAt γ (bianchi5VF v (γ t)) t)
    (hescape : I ≠ univ → ∀ T_min < t₀, I = Ioi T_min →
      ∀ K : Set (EuclideanSpace ℝ (Fin 5)), IsCompact K → ∀ᶠ t in 𝓝[>] T_min, γ t ∉ K)
    (hx_gt1 : ∀ s ∈ I_s, 1 < -(γ (t₀ - s) 0)) :
    ∀ s ∈ I_s, γ (t₀ - s) 2 ^ 2 / (-(γ (t₀ - s) 0)) ^ 3 < 2 := by
  let x : ℝ → ℝ := fun s ↦ -(γ (t₀ - s) 0)
  let w : ℝ → ℝ := fun s ↦ γ (t₀ - s) 2
  let z : ℝ → ℝ := fun s ↦ γ (t₀ - s) 3
  let x' : ℝ → ℝ := fun s ↦ 4 * v * x s ^ 3 + x s ^ 2 - 4 * v * x s - 1 - 3 * w s ^ 2
  let w' : ℝ → ℝ := fun s ↦ 4 * (v * x s + 1) * x s * w s
  let z' : ℝ → ℝ := fun s ↦ 2 * (2 * v * x s - 1) * x s * z s
  let r : ℝ → ℝ := fun s ↦ w s ^ 2 / x s ^ 3
  have hd_s : ∀ s ∈ I_s, HasDerivAt x (x' s) s ∧ HasDerivAt w (w' s) s ∧
      HasDerivAt z (z' s) s := fun s hs ↦ by
    have hsI : t₀ - s ∈ I := (hI_s_eq ▸ hs).2
    obtain ⟨hmem, hd⟩ := hγ_prop (t₀ - s) hsI
    obtain ⟨hd0, hd2, hd3, -⟩ := rev_coords_hasDerivAt hmem hd
    refine ⟨hd0.neg.congr_deriv (by dsimp [x, x']; ring),
      hd2.congr_deriv (by dsimp [x, w, w']; ring),
      hd3.congr_deriv (by dsimp [x, z, z']; ring)⟩
  intro s hs
  by_contra hnot
  push Not at hnot
  have hr_ge : ∀ τ ∈ I_s, s ≤ τ → 2 ≤ r τ := by
    refine barrier_ge_of_hasDerivAt_pos_at_eq hs hI_s_ord (fun τ hτ ↦
      r_ratio_hasDerivAt (hd_s τ hτ).1 (hd_s τ hτ).2.1 (by linarith [hx_gt1 τ hτ]) rfl rfl)
      hnot fun τ hτ _ hr2 ↦ ?_
    have hx1 : 1 < x τ := hx_gt1 τ hτ
    have hx2 : 0 < x τ ^ 2 := by nlinarith
    have hterm : 0 < (9 * r τ - 4 * v) * x τ ^ 2 + 5 * x τ + 12 * v + 3 / x τ := by
      rw [hr2]
      have hdiv : 0 < 3 / x τ := div_pos (by norm_num) (by linarith)
      nlinarith [hv.1, hv.2]
    have hr_pos : 0 < r τ := by rw [hr2]; norm_num
    exact mul_pos hr_pos hterm
  have hx_deriv_le : ∀ τ ∈ I_s, s ≤ τ → x' τ ≤ -2 := fun τ hτ hστ ↦ by
    have hr2 := hr_ge τ hτ hστ
    have hx1 := hx_gt1 τ hτ
    have hx3_pos : 0 < x τ ^ 3 := pow_pos (by linarith) 3
    have hw_sq : 2 * x τ ^ 3 ≤ w τ ^ 2 := by
      dsimp [r] at hr2; rwa [le_div_iff₀ hx3_pos] at hr2
    dsimp [x']; nlinarith [hv.1, hv.2, sq_pos_of_pos (by linarith : 0 < x τ)]
  have hx_anti : ∀ τ ∈ I_s, s ≤ τ → x τ ≤ x s - 2 * (τ - s) := fun τ hτ hστ ↦ by
    have hsub : Icc s τ ⊆ I_s := hI_s_ord.out hs hτ
    have hmono : AntitoneOn (fun ρ ↦ x ρ + 2 * ρ) (Icc s τ) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s τ)
        (fun ρ hρ ↦ ((hd_s ρ (hsub hρ)).1.add
          ((hasDerivAt_id' ρ).const_mul 2)).continuousAt.continuousWithinAt)
        (f' := fun ρ ↦ x' ρ + 2)
        (fun ρ hρ ↦ ((hd_s ρ (hsub (interior_subset hρ))).1.add
          ((hasDerivAt_id' ρ).const_mul 2)).hasDerivWithinAt.congr_deriv (by ring))
        fun ρ hρ ↦ by linarith [hx_deriv_le ρ (hsub (interior_subset hρ)) (interior_subset hρ).1]
    have hle := hmono ⟨le_rfl, hστ⟩ ⟨hστ, le_rfl⟩ hστ
    linarith
  rcases hI_form with hU | ⟨T_min, hT_lt, hI_eq⟩
  · let s_bad : ℝ := s + x s / 2 + 1
    have hsb_mem : s_bad ∈ I_s := by
      have hs0 : 0 ≤ s := (hI_s_eq ▸ hs).1
      have hxs : 1 < x s := hx_gt1 s hs
      rw [hI_s_eq]; exact ⟨by dsimp [s_bad]; linarith, by simp [hU]⟩
    have hsb_ge : s ≤ s_bad := by dsimp [s_bad]; linarith [hx_gt1 s hs]
    have hle := hx_anti s_bad hsb_mem hsb_ge
    have hgt1 := hx_gt1 s_bad hsb_mem
    dsimp [s_bad] at hle; linarith
  · let S_max : ℝ := t₀ - T_min
    have hI_s_eq' : I_s = Ico 0 S_max := by
      ext τ; rw [hI_s_eq, hI_eq]; simp only [mem_Ioi, mem_Ico, S_max]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
    have hs_Ico : s ∈ Ico 0 S_max := hI_s_eq' ▸ hs
    let M : ℝ := x s
    have hM1 : 1 < M := hx_gt1 s hs
    let cw : ℝ := 4 * (M + 1) * M
    let cz : ℝ := 4 * M ^ 2
    have hw_bdd : ∀ τ ∈ I_s, s ≤ τ → w τ ≤ w s * Real.exp (cw * S_max) := fun τ hτ hστ ↦ by
      have hle := exp_le_of_hasDerivAt_le_mul_Ico (c := cw) hs hI_s_ord
        (fun ρ hρ ↦ (hd_s ρ hρ).2.1) (fun ρ hρ hρs ↦ ?_) τ hτ hστ
      · have hS : τ - s ≤ S_max := by
          have hτ_lt : τ < S_max := (hI_s_eq' ▸ hτ).2
          linarith [hs_Ico.1]
        have hexp : Real.exp (cw * (τ - s)) ≤ Real.exp (cw * S_max) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hS (by dsimp [cw]; nlinarith))
        exact hle.trans (mul_le_mul_of_nonneg_left hexp
          (hγ_prop (t₀ - s) (hI_s_eq ▸ hs).2).1.2.2.1.le)
      · have hx_le : x ρ ≤ M := (hx_anti ρ hρ hρs).trans (by dsimp [M]; linarith)
        have hx1 : 1 < x ρ := hx_gt1 ρ hρ
        have hw_pos := (hγ_prop (t₀ - ρ) (hI_s_eq ▸ hρ).2).1.2.2.1
        have hrate : 4 * (v * x ρ + 1) * x ρ ≤ cw := by
          have hvx : v * x ρ ≤ M := by nlinarith [hv.1, hv.2]
          dsimp [cw]
          calc 4 * (v * x ρ + 1) * x ρ
              ≤ 4 * (M + 1) * x ρ := by gcongr
            _ ≤ 4 * (M + 1) * M := by gcongr
        exact (mul_le_mul_of_nonneg_right hrate hw_pos.le).trans_eq (by ring)
    have hz_bdd : ∀ τ ∈ I_s, s ≤ τ → z τ ≤ z s * Real.exp (cz * S_max) := fun τ hτ hστ ↦ by
      have hle := exp_le_of_hasDerivAt_le_mul_Ico (c := cz) hs hI_s_ord
        (fun ρ hρ ↦ (hd_s ρ hρ).2.2) (fun ρ hρ hρs ↦ ?_) τ hτ hστ
      · have hS : τ - s ≤ S_max := by
          have hτ_lt : τ < S_max := (hI_s_eq' ▸ hτ).2
          linarith [hs_Ico.1]
        have hexp : Real.exp (cz * (τ - s)) ≤ Real.exp (cz * S_max) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hS (by dsimp [cz]; positivity))
        exact hle.trans (mul_le_mul_of_nonneg_left hexp
          (hγ_prop (t₀ - s) (hI_s_eq ▸ hs).2).1.2.2.2.2.le)
      · have hx_le : x ρ ≤ M := (hx_anti ρ hρ hρs).trans (by dsimp [M]; linarith)
        have hx1 : 1 < x ρ := hx_gt1 ρ hρ
        have hz_pos := (hγ_prop (t₀ - ρ) (hI_s_eq ▸ hρ).2).1.2.2.2.2
        have hrate : 2 * (2 * v * x ρ - 1) * x ρ ≤ cz := by
          have h1 : 2 * v * x ρ - 1 ≤ 2 * M := by nlinarith [hv.1, hv.2]
          dsimp [cz]
          calc 2 * (2 * v * x ρ - 1) * x ρ
              ≤ 2 * (2 * M) * x ρ := by gcongr
            _ ≤ 2 * (2 * M) * M := by gcongr
            _ = 4 * M ^ 2 := by ring
        exact (mul_le_mul_of_nonneg_right hrate hz_pos.le).trans_eq (by ring)
    refine false_of_bdd_coords_on_finite_backward (M₀ := M)
      (M₂ := w s * Real.exp (cw * S_max)) (M₃ := z s * Real.exp (cz * S_max)) hs_Ico
      (hescape ?_ T_min hT_lt hI_eq)
      (fun τ hτ ↦ (hγ_prop (t₀ - τ) (by rw [hI_eq, mem_Ioi]; linarith [hτ.2])).1)
      (fun τ hτ ↦ ?_)
    · intro hU; rw [hI_eq] at hU; exact absurd (hU ▸ mem_univ T_min) (by simp)
    · have hτI : τ ∈ I_s := hI_s_eq' ▸ ⟨hs_Ico.1.trans hτ.1, hτ.2⟩
      have hx1 : 1 < x τ := hx_gt1 τ hτI
      have hxM : x τ ≤ M := (hx_anti τ hτI hτ.1).trans (by dsimp [M]; linarith [hτ.1])
      have hw_pos := (hγ_prop (t₀ - τ) (hI_s_eq ▸ hτI).2).1.2.2.1
      have hz_pos := (hγ_prop (t₀ - τ) (hI_s_eq ▸ hτI).2).1.2.2.2.2
      exact ⟨abs_le.mpr ⟨by dsimp [x] at hxM; linarith, by dsimp [x] at hx1; linarith⟩,
        (abs_of_pos hw_pos).trans_le (hw_bdd τ hτI hτ.1),
        (abs_of_pos hz_pos).trans_le (hz_bdd τ hτI hτ.1)⟩

private lemma left_cone_r_lt_two_thirds_v {v : ℝ} (hv : v ∈ Ioo 0 1) {t₀ : ℝ}
    {I I_s : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hI_s_ord : I_s.OrdConnected) (hI_s_eq : I_s = {s : ℝ | 0 ≤ s ∧ t₀ - s ∈ I})
    (hI_form : I = univ ∨ ∃ T_min < t₀, I = Ioi T_min)
    (hγ_prop : ∀ t ∈ I, γ t ∈ LRS1Set5 ∧ HasDerivAt γ (bianchi5VF v (γ t)) t)
    (hescape : I ≠ univ → ∀ T_min < t₀, I = Ioi T_min →
      ∀ K : Set (EuclideanSpace ℝ (Fin 5)), IsCompact K → ∀ᶠ t in 𝓝[>] T_min, γ t ∉ K)
    (hx_gt1 : ∀ s ∈ I_s, 1 < -(γ (t₀ - s) 0))
    (hr_lt2 : ∀ s ∈ I_s, γ (t₀ - s) 2 ^ 2 / (-(γ (t₀ - s) 0)) ^ 3 < 2) :
    ∀ s ∈ I_s, γ (t₀ - s) 2 ^ 2 / (-(γ (t₀ - s) 0)) ^ 3 < 2 / 3 * v := by
  let x : ℝ → ℝ := fun s ↦ -(γ (t₀ - s) 0)
  let w : ℝ → ℝ := fun s ↦ γ (t₀ - s) 2
  let z : ℝ → ℝ := fun s ↦ γ (t₀ - s) 3
  let x' : ℝ → ℝ := fun s ↦ 4 * v * x s ^ 3 + x s ^ 2 - 4 * v * x s - 1 - 3 * w s ^ 2
  let w' : ℝ → ℝ := fun s ↦ 4 * (v * x s + 1) * x s * w s
  let z' : ℝ → ℝ := fun s ↦ 2 * (2 * v * x s - 1) * x s * z s
  let r : ℝ → ℝ := fun s ↦ w s ^ 2 / x s ^ 3
  have hd_s : ∀ s ∈ I_s, HasDerivAt x (x' s) s ∧ HasDerivAt w (w' s) s ∧
      HasDerivAt z (z' s) s := fun s hs ↦ by
    have hsI : t₀ - s ∈ I := (hI_s_eq ▸ hs).2
    obtain ⟨hmem, hd⟩ := hγ_prop (t₀ - s) hsI
    obtain ⟨hd0, hd2, hd3, -⟩ := rev_coords_hasDerivAt hmem hd
    refine ⟨hd0.neg.congr_deriv (by dsimp [x, x']; ring),
      hd2.congr_deriv (by dsimp [x, w, w']; ring),
      hd3.congr_deriv (by dsimp [x, z, z']; ring)⟩
  intro s hs
  by_contra hnot
  push Not at hnot
  have hr_ge : ∀ τ ∈ I_s, s ≤ τ → 2 / 3 * v ≤ r τ := by
    refine barrier_ge_of_hasDerivAt_pos_at_eq hs hI_s_ord (fun τ hτ ↦
      r_ratio_hasDerivAt (hd_s τ hτ).1 (hd_s τ hτ).2.1 (by linarith [hx_gt1 τ hτ]) rfl rfl)
      hnot fun τ hτ _ hreq ↦ ?_
    have hx1 := hx_gt1 τ hτ
    have hterm : 0 < (9 * r τ - 4 * v) * x τ ^ 2 + 5 * x τ + 12 * v + 3 / x τ := by
      rw [hreq]; nlinarith [hv.1, div_pos (by norm_num : (0 : ℝ) < 3) (by linarith : 0 < x τ)]
    have hr_pos : 0 < r τ := by rw [hreq]; linarith [hv.1]
    exact mul_pos hr_pos hterm
  have hr_pos : ∀ τ ∈ I_s, 0 < r τ := fun τ hτ ↦
    div_pos (sq_pos_of_pos (hγ_prop (t₀ - τ) (hI_s_eq ▸ hτ).2).1.2.2.1)
      (pow_pos (by linarith [hx_gt1 τ hτ]) 3)
  rcases hI_form with hU | ⟨T_min, hT_lt, hI_eq⟩
  · have hlog_mono : MonotoneOn (fun τ ↦ Real.log (r τ) - 5 * τ) (Ici s) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici s)
        (fun τ hτ ↦ ?_) (f' := fun τ ↦
          ((9 * r τ - 4 * v) * x τ ^ 2 + 5 * x τ + 12 * v + 3 / x τ) - 5)
        (fun τ hτ ↦ ?_) fun τ hτ ↦ ?_
      · have hτI : τ ∈ I_s := by rw [hI_s_eq]; exact ⟨(hI_s_eq ▸ hs).1.trans hτ, by simp [hU]⟩
        have hr_d := r_ratio_hasDerivAt (hd_s τ hτI).1 (hd_s τ hτI).2.1
          (by linarith [hx_gt1 τ hτI]) rfl rfl
        exact ((hr_d.log (hr_pos τ hτI).ne').sub
          ((hasDerivAt_id' τ).const_mul 5)).continuousAt.continuousWithinAt
      · have hτI : τ ∈ I_s := by
          rw [hI_s_eq]; exact ⟨(hI_s_eq ▸ hs).1.trans (interior_subset hτ), by simp [hU]⟩
        have hr_d := r_ratio_hasDerivAt (hd_s τ hτI).1 (hd_s τ hτI).2.1
          (by linarith [hx_gt1 τ hτI]) rfl rfl
        have hw_ne : w τ ≠ 0 := (hγ_prop (t₀ - τ) (hI_s_eq ▸ hτI).2).1.2.2.1.ne'
        have hx_ne : x τ ≠ 0 := by linarith [hx_gt1 τ hτI]
        refine ((hr_d.log (hr_pos τ hτI).ne').sub
          ((hasDerivAt_id' τ).const_mul 5)).hasDerivWithinAt.congr_deriv ?_
        dsimp only [r]; field_simp [(hr_pos τ hτI).ne', hw_ne, hx_ne]
      · have hτ_ge : s ≤ τ := interior_subset hτ
        have hτI : τ ∈ I_s := by rw [hI_s_eq]; exact ⟨(hI_s_eq ▸ hs).1.trans hτ_ge, by simp [hU]⟩
        have hrg := hr_ge τ hτI hτ_ge
        have hx1 := hx_gt1 τ hτI
        nlinarith [hv.1, div_pos (by norm_num : (0 : ℝ) < 3) (by linarith : 0 < x τ)]
    let s_bad : ℝ := s + (Real.log 2 - Real.log (r s) + 1) / 5
    have hsb_ge : s ≤ s_bad := by
      have hr2s := hr_lt2 s hs
      have hlog : Real.log (r s) < Real.log 2 := Real.log_lt_log (hr_pos s hs) hr2s
      dsimp [s_bad]; linarith
    have hsbI : s_bad ∈ I_s := by rw [hI_s_eq]; exact ⟨(hI_s_eq ▸ hs).1.trans hsb_ge, by simp [hU]⟩
    have hle := hlog_mono (le_rfl : s ∈ Ici s) hsb_ge hsb_ge
    have hlog_sb : Real.log (r s_bad) < Real.log 2 :=
      Real.log_lt_log (hr_pos s_bad hsbI) (hr_lt2 s_bad hsbI)
    dsimp [s_bad] at hle; linarith
  · let S_max : ℝ := t₀ - T_min
    have hI_s_eq' : I_s = Ico 0 S_max := by
      ext τ; rw [hI_s_eq, hI_eq]; simp only [mem_Ioi, mem_Ico, S_max]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
    have hs_Ico : s ∈ Ico 0 S_max := hI_s_eq' ▸ hs
    let α : ℝ := 2 * v / 5
    have hα_pos : 0 < α := by dsimp [α]; linarith [hv.1]
    let φ : ℝ → ℝ := fun τ ↦ Real.log (r τ) - α * Real.log (x τ)
    have hφ_mono : MonotoneOn φ (Ico s S_max) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico s S_max)
        (fun τ hτ ↦ ?_)
        (f' := fun τ ↦ ((9 * r τ - 4 * v) * x τ ^ 2 + 5 * x τ + 12 * v + 3 / x τ) -
          α * (x' τ / x τ))
        (fun τ hτ ↦ ?_) fun τ hτ ↦ ?_
      · have hτI : τ ∈ I_s := hI_s_eq' ▸ ⟨hs_Ico.1.trans hτ.1, hτ.2⟩
        have hr_d := r_ratio_hasDerivAt (hd_s τ hτI).1 (hd_s τ hτI).2.1
          (by linarith [hx_gt1 τ hτI]) rfl rfl
        have hx_ne : x τ ≠ 0 := by linarith [hx_gt1 τ hτI]
        exact ((hr_d.log (hr_pos τ hτI).ne').sub
          (((hd_s τ hτI).1.log hx_ne).const_mul α)).continuousAt.continuousWithinAt
      · have hτ_mem := interior_subset hτ
        have hτI : τ ∈ I_s := hI_s_eq' ▸ ⟨hs_Ico.1.trans hτ_mem.1, hτ_mem.2⟩
        have hr_d := r_ratio_hasDerivAt (hd_s τ hτI).1 (hd_s τ hτI).2.1
          (by linarith [hx_gt1 τ hτI]) rfl rfl
        have hx_ne : x τ ≠ 0 := by linarith [hx_gt1 τ hτI]
        have hw_ne : w τ ≠ 0 := (hγ_prop (t₀ - τ) (hI_s_eq ▸ hτI).2).1.2.2.1.ne'
        refine ((hr_d.log (hr_pos τ hτI).ne').sub
          (((hd_s τ hτI).1.log hx_ne).const_mul α)).hasDerivWithinAt.congr_deriv ?_
        dsimp only [r]; field_simp [(hr_pos τ hτI).ne', hw_ne, hx_ne]
      · have hτ_mem := interior_subset hτ
        have hτI : τ ∈ I_s := hI_s_eq' ▸ ⟨hs_Ico.1.trans hτ_mem.1, hτ_mem.2⟩
        have hrg := hr_ge τ hτI hτ_mem.1
        have hx1 : 1 < x τ := hx_gt1 τ hτI
        have hx_pos : 0 < x τ := by linarith
        have h1 : 2 * v * x τ ^ 2 ≤
            (9 * r τ - 4 * v) * x τ ^ 2 + 5 * x τ + 12 * v + 3 / x τ := by
          nlinarith [hv.1, div_pos (by norm_num : (0 : ℝ) < 3) hx_pos]
        have h2 : x' τ / x τ ≤ 5 * x τ ^ 2 := by
          rw [div_le_iff₀ hx_pos]
          have hsq : 1 < x τ ^ 2 := by nlinarith
          have hpow : x τ ^ 2 < x τ ^ 3 := by nlinarith
          have hvx : 4 * v * x τ ^ 3 < 4 * x τ ^ 3 := by nlinarith [hv.2]
          dsimp [x']; nlinarith [hv.1, hv.2, sq_nonneg (w τ)]
        have h3 : α * (x' τ / x τ) ≤ 2 * v * x τ ^ 2 := by
          have := mul_le_mul_of_nonneg_left h2 hα_pos.le
          dsimp [α] at this ⊢; linarith
        linarith
    let M_x : ℝ := Real.exp ((Real.log 2 - φ s) / α)
    have hMx_pos : 0 < M_x := Real.exp_pos _
    have hx_bdd : ∀ τ ∈ Ico s S_max, x τ ≤ M_x := fun τ hτ ↦ by
      have hτI : τ ∈ I_s := hI_s_eq' ▸ ⟨hs_Ico.1.trans hτ.1, hτ.2⟩
      have hφ_le : φ s ≤ φ τ := hφ_mono ⟨le_rfl, hs_Ico.2⟩ hτ hτ.1
      have hlog_r : Real.log (r τ) < Real.log 2 := Real.log_lt_log (hr_pos τ hτI) (hr_lt2 τ hτI)
      have hα_log : α * Real.log (x τ) ≤ Real.log 2 - φ s := by
        dsimp [φ] at hφ_le; linarith
      have hlog_x : Real.log (x τ) ≤ (Real.log 2 - φ s) / α :=
        (le_div_iff₀ hα_pos).mpr (by linarith)
      have hexp := Real.exp_le_exp.mpr hlog_x
      rwa [Real.exp_log (by linarith [hx_gt1 τ hτI])] at hexp
    let M_w : ℝ := Real.sqrt (2 * M_x ^ 3)
    have hw_bdd : ∀ τ ∈ Ico s S_max, w τ ≤ M_w := fun τ hτ ↦ by
      have hτI : τ ∈ I_s := hI_s_eq' ▸ ⟨hs_Ico.1.trans hτ.1, hτ.2⟩
      have hx_le : x τ ≤ M_x := hx_bdd τ hτ
      have hx_pos : 0 < x τ := by linarith [hx_gt1 τ hτI]
      have hw_sq : w τ ^ 2 ≤ 2 * M_x ^ 3 := by
        have hr2 := (div_lt_iff₀ (pow_pos hx_pos 3)).mp (hr_lt2 τ hτI)
        have hpow : x τ ^ 3 ≤ M_x ^ 3 := pow_le_pow_left₀ hx_pos.le hx_le 3
        linarith
      dsimp [w]
      rw [← Real.sqrt_sq (hγ_prop (t₀ - τ) (hI_s_eq ▸ hτI).2).1.2.2.1.le]
      exact Real.sqrt_le_sqrt (by dsimp [w] at hw_sq; linarith)
    let cz : ℝ := 4 * M_x ^ 2
    have hz_bdd : ∀ τ ∈ Ico s S_max, z τ ≤ z s * Real.exp (cz * S_max) := fun τ hτ ↦ by
      have hτI : τ ∈ I_s := hI_s_eq' ▸ ⟨hs_Ico.1.trans hτ.1, hτ.2⟩
      have hle := exp_le_of_hasDerivAt_le_mul_Ico (c := cz) hs hI_s_ord
        (fun ρ hρ ↦ (hd_s ρ hρ).2.2) (fun ρ hρ hρs ↦ ?_) τ hτI hτ.1
      · have hS : τ - s ≤ S_max := by linarith [hτ.2, hs_Ico.1]
        have hexp : Real.exp (cz * (τ - s)) ≤ Real.exp (cz * S_max) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hS (by dsimp [cz]; positivity))
        exact hle.trans (mul_le_mul_of_nonneg_left hexp
          (hγ_prop (t₀ - s) (hI_s_eq ▸ hs).2).1.2.2.2.2.le)
      · have hρ_Ico : ρ ∈ Ico s S_max := ⟨hρs, (hI_s_eq' ▸ hρ).2⟩
        have hx_le := hx_bdd ρ hρ_Ico
        have hx1 : 1 < x ρ := hx_gt1 ρ hρ
        have hz_pos := (hγ_prop (t₀ - ρ) (hI_s_eq ▸ hρ).2).1.2.2.2.2
        have h1 : 2 * v * x ρ - 1 ≤ 2 * M_x := by nlinarith [hv.1, hv.2]
        have hrate : 2 * (2 * v * x ρ - 1) * x ρ ≤ cz := by
          dsimp [cz]
          calc 2 * (2 * v * x ρ - 1) * x ρ
              ≤ 2 * (2 * M_x) * x ρ := by gcongr
            _ ≤ 2 * (2 * M_x) * M_x := by gcongr
            _ = 4 * M_x ^ 2 := by ring
        exact (mul_le_mul_of_nonneg_right hrate hz_pos.le).trans_eq (by ring)
    refine false_of_bdd_coords_on_finite_backward (M₀ := M_x) (M₂ := M_w)
      (M₃ := z s * Real.exp (cz * S_max)) hs_Ico (hescape ?_ T_min hT_lt hI_eq)
      (fun τ hτ ↦ (hγ_prop (t₀ - τ) (by rw [hI_eq, mem_Ioi]; linarith [hτ.2])).1)
      (fun τ hτ ↦ ?_)
    · intro hU; rw [hI_eq] at hU; exact absurd (hU ▸ mem_univ T_min) (by simp)
    · have hτI : τ ∈ I_s := hI_s_eq' ▸ ⟨hs_Ico.1.trans hτ.1, hτ.2⟩
      have hx1 := hx_gt1 τ hτI
      have hw_pos := (hγ_prop (t₀ - τ) (hI_s_eq ▸ hτI).2).1.2.2.1
      have hz_pos := (hγ_prop (t₀ - τ) (hI_s_eq ▸ hτI).2).1.2.2.2.2
      exact ⟨abs_le.mpr ⟨by dsimp [x] at *; linarith [hx_bdd τ hτ], by dsimp [x] at hx1; linarith⟩,
        (abs_of_pos hw_pos).trans_le (hw_bdd τ hτ),
        (abs_of_pos hz_pos).trans_le (hz_bdd τ hτ)⟩

/-- **Branch 2 (Left-cone dichotomy)**: if `v ∈ (0, 1)` and a maximal `LRS1Set5` solution `γ`
on `I` starts at `t₀` with `γ t₀ 0 < -1`, then either `γ` enters `{y | -1 ≤ y 0}` at some
earlier time `t₁ ∈ I ∩ Iic t₀`, OR `γ t 0 < -1` for all `t ∈ I ∩ Iic t₀`, in which case
`I = Ioi T_min` with `T_min < t₀` and `(Σ₊, N₁, N₂, N₃) → (-∞, +∞, +∞, +∞)` as `t → T_min⁺`. -/
theorem lrs1Set5_backward_leftCone_dichotomy {v : ℝ} (hv : v ∈ Ioo 0 1) {t₀ : ℝ}
    {I : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hI_ord : I.OrdConnected) (ht₀I : t₀ ∈ I)
    (hI_form : I = univ ∨ ∃ T_min < t₀, I = Ioi T_min)
    (hγ_prop : ∀ t ∈ I, γ t ∈ LRS1Set5 ∧ HasDerivAt γ (bianchi5VF v (γ t)) t)
    (hescape : I ≠ univ → ∀ T_min < t₀, I = Ioi T_min →
      ∀ K : Set (EuclideanSpace ℝ (Fin 5)), IsCompact K → ∀ᶠ t in 𝓝[>] T_min, γ t ∉ K) :
    (∃ t₁ ∈ I, t₁ ≤ t₀ ∧ -1 ≤ γ t₁ 0) ∨
    (∃ T_min < t₀, I = Ioi T_min ∧
      (∀ t ∈ I ∩ Iic t₀, γ t 0 < -1) ∧
      Tendsto (fun t ↦ γ t 0) (𝓝[>] T_min) atBot ∧
      Tendsto (fun t ↦ γ t 2) (𝓝[>] T_min) atTop ∧
      Tendsto (fun t ↦ γ t 3) (𝓝[>] T_min) atTop ∧
      Tendsto (fun t ↦ γ t 4) (𝓝[>] T_min) atTop) := by
  by_cases hreach : ∃ t₁ ∈ I, t₁ ≤ t₀ ∧ -1 ≤ γ t₁ 0
  · exact Or.inl hreach
  · push Not at hreach
    right
    have hv_pos : 0 < v := hv.1
    let I_s : Set ℝ := {s : ℝ | 0 ≤ s ∧ t₀ - s ∈ I}
    have hI_s_ord : I_s.OrdConnected := ⟨fun a ha b hb _ hc ↦
      ⟨ha.1.trans hc.1, hI_ord.out hb.2 ha.2 ⟨by linarith [hc.2], by linarith [hc.1]⟩⟩⟩
    have hI_s_conv : Convex ℝ I_s := hI_s_ord.convex
    have h0_mem : (0 : ℝ) ∈ I_s := ⟨le_rfl, by simpa using ht₀I⟩
    let x : ℝ → ℝ := fun s ↦ -(γ (t₀ - s) 0)
    let w : ℝ → ℝ := fun s ↦ γ (t₀ - s) 2
    let z : ℝ → ℝ := fun s ↦ γ (t₀ - s) 3
    let x' : ℝ → ℝ := fun s ↦ (x s ^ 2 - 1) * (4 * v * x s + 1) - 3 * w s ^ 2
    let w' : ℝ → ℝ := fun s ↦ 4 * (v * x s + 1) * x s * w s
    let z' : ℝ → ℝ := fun s ↦ 2 * (2 * v * x s - 1) * x s * z s
    have hd_s : ∀ s ∈ I_s, HasDerivAt x (x' s) s ∧ HasDerivAt w (w' s) s ∧
        HasDerivAt z (z' s) s := fun s hs ↦ by
      obtain ⟨hmem, hd⟩ := hγ_prop (t₀ - s) hs.2
      obtain ⟨hd0, hd2, hd3, -⟩ := rev_coords_hasDerivAt hmem hd
      refine ⟨hd0.neg.congr_deriv (by dsimp [x, x']; ring),
        hd2.congr_deriv (by dsimp [x, w, w']; ring),
        hd3.congr_deriv (by dsimp [x, z, z']; ring)⟩
    have hx_gt1 : ∀ s ∈ I_s, 1 < x s := fun s hs ↦ by
      have hlt := hreach (t₀ - s) hs.2 (by linarith [hs.1])
      dsimp [x]; linarith
    have hr_lt2 : ∀ s ∈ I_s, w s ^ 2 / x s ^ 3 < 2 :=
      left_cone_r_lt_two hv hI_s_ord rfl hI_form hγ_prop hescape hx_gt1
    have hr_lt_v : ∀ s ∈ I_s, w s ^ 2 / x s ^ 3 < 2 / 3 * v :=
      left_cone_r_lt_two_thirds_v hv hI_s_ord rfl hI_form hγ_prop hescape hx_gt1 hr_lt2
    have hex_ge5 : ∃ s₁ ∈ I_s, 5 ≤ x s₁ := by
      by_contra hlt5
      push Not at hlt5
      rcases hI_form with hU | ⟨T_min, hT_lt, hI_eq⟩
      · have hw_ge : ∀ s ∈ I_s, w 0 * Real.exp (4 * s) ≤ w s := fun s hs ↦ by
          have hsub : Icc 0 s ⊆ I_s := hI_s_ord.out h0_mem hs
          have hmono : MonotoneOn (fun τ ↦ w τ * Real.exp (-4 * τ)) (Icc 0 s) := by
            refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s)
              (fun τ hτ ↦ ((hd_s τ (hsub hτ)).2.1.continuousAt.mul
                (Real.continuous_exp.continuousAt.comp
                  (continuousAt_const.mul continuousAt_id))).continuousWithinAt)
              (f' := fun τ ↦ (w' τ - 4 * w τ) * Real.exp (-4 * τ))
              (fun τ hτ ↦ ?_) fun τ hτ ↦ ?_
            · have he : HasDerivAt (fun ρ ↦ Real.exp (-4 * ρ)) (Real.exp (-4 * τ) * (-4)) τ :=
                ((hasDerivAt_id' τ).const_mul (-4)).exp.congr_deriv (by ring)
              have hd_w := (hd_s τ (hsub (interior_subset hτ))).2.1.mul he
              exact (hd_w.congr_deriv (by ring)).hasDerivWithinAt
            · have hτI := hsub (interior_subset hτ)
              have hx1 : 1 < x τ := hx_gt1 τ hτI
              have hw_pos := (hγ_prop (t₀ - τ) hτI.2).1.2.2.1
              have hvx : 0 ≤ v * x τ := mul_nonneg hv.1.le (by linarith)
              have h4 : 4 * (v * x τ + 1) * x τ ≥ 4 := by nlinarith
              exact mul_nonneg (by dsimp [w']; nlinarith) (Real.exp_pos _).le
          have hle := hmono ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
          dsimp at hle; rw [mul_zero, Real.exp_zero, mul_one] at hle
          have hexp : Real.exp (-4 * s) * Real.exp (4 * s) = 1 := by
            rw [← Real.exp_add]; simp
          calc w 0 * Real.exp (4 * s) ≤ w s * Real.exp (-4 * s) * Real.exp (4 * s) :=
                mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
            _ = w s := by rw [mul_assoc, hexp, mul_one]
        have hw0_pos : 0 < w 0 := (hγ_prop (t₀ - 0) h0_mem.2).1.2.2.1
        let S₀ : ℝ := max 0 ((Real.log (20 / w 0)) / 4 + 1)
        have hlin : AntitoneOn (fun τ ↦ x τ + τ) (Ici S₀) := by
          refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici S₀)
            (fun τ hτ ↦ ((hd_s τ ⟨(le_max_left _ _).trans hτ,
              by simp [hU]⟩).1.add (hasDerivAt_id τ)).continuousAt.continuousWithinAt)
            (f' := fun τ ↦ x' τ + 1) (fun τ hτ ↦ ((hd_s τ ⟨(le_max_left _ _).trans
              (interior_subset hτ), by simp [hU]⟩).1.add (hasDerivAt_id τ)).hasDerivWithinAt)
            fun τ hτ ↦ ?_
          have hτ_ge : S₀ ≤ τ := interior_subset hτ
          have hτI : τ ∈ I_s := ⟨(le_max_left _ _).trans hτ_ge, by simp [hU]⟩
          have hx1 : 1 < x τ := hx_gt1 τ hτI
          have hx5 : x τ < 5 := hlt5 τ hτI
          have hlog : Real.log (20 / w 0) ≤ 4 * τ := by
            have : (Real.log (20 / w 0)) / 4 ≤ τ :=
              (le_max_right _ _).trans hτ_ge |>.trans' (by linarith)
            linarith
          have hw20 : 20 ≤ w τ := by
            have := Real.exp_le_exp.mpr hlog
            rw [Real.exp_log (div_pos (by norm_num) hw0_pos)] at this
            have hmul := mul_le_mul_of_nonneg_left this hw0_pos.le
            rw [mul_div_cancel₀ _ hw0_pos.ne'] at hmul
            exact hmul.trans (hw_ge τ hτI)
          have hsq : x τ ^ 2 - 1 < 24 := by nlinarith
          have h4vx : 4 * v * x τ + 1 < 21 := by nlinarith [hv.1, hv.2]
          have hprod : (x τ ^ 2 - 1) * (4 * v * x τ + 1) < 24 * 21 :=
            mul_lt_mul hsq h4vx.le (by nlinarith [hv.1]) (by norm_num)
          have hw_sq : 400 ≤ w τ ^ 2 := by nlinarith
          dsimp [x']; linarith
        let S_bad : ℝ := S₀ + 10
        have hSbI : S_bad ∈ I_s :=
          ⟨by linarith [le_max_left (0 : ℝ) ((Real.log (20 / w 0)) / 4 + 1)], by simp [hU]⟩
        have hle := hlin (b := S_bad) (le_rfl : S₀ ∈ Ici S₀)
          (by change S₀ ≤ S₀ + 10; linarith) (by change S₀ ≤ S₀ + 10; linarith)
        have hS0I : S₀ ∈ I_s := ⟨le_max_left _ _, by simp [hU]⟩
        have hgt : 1 < x S_bad := hx_gt1 S_bad hSbI
        have h5 : x S₀ < 5 := hlt5 S₀ hS0I
        dsimp [S_bad] at hle; linarith
      · let S_max : ℝ := t₀ - T_min
        have hI_s_eq : I_s = Ico 0 S_max := by
          ext τ; simp only [I_s, hI_eq, mem_Ioi, mem_Ico, S_max]
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
        have hS_pos : 0 < S_max := sub_pos.mpr hT_lt
        have hw_bdd : ∀ s ∈ I_s, w s ≤ w 0 * Real.exp (120 * S_max) := fun s hs ↦ by
          have hle := exp_le_of_hasDerivAt_le_mul_Ico (c := 120) h0_mem hI_s_ord
            (fun τ hτ ↦ (hd_s τ hτ).2.1) (fun τ hτ _ ↦ ?_) s hs hs.1
          · have hS : s - 0 ≤ S_max := by linarith [(hI_s_eq ▸ hs).2]
            have hexp : Real.exp (120 * (s - 0)) ≤ Real.exp (120 * S_max) :=
              Real.exp_le_exp.mpr (by linarith)
            exact hle.trans (mul_le_mul_of_nonneg_left hexp (hγ_prop _ h0_mem.2).1.2.2.1.le)
          · have hx1 : 1 < x τ := hx_gt1 τ hτ
            have hx5 : x τ < 5 := hlt5 τ hτ
            have hw_pos := (hγ_prop _ hτ.2).1.2.2.1
            have h1 : v * x τ + 1 ≤ 6 := by nlinarith [hv.1, hv.2]
            have hrate : 4 * (v * x τ + 1) * x τ ≤ 120 := by
              calc 4 * (v * x τ + 1) * x τ ≤ 4 * 6 * 5 := by gcongr
                _ = 120 := by norm_num
            exact (mul_le_mul_of_nonneg_right hrate hw_pos.le).trans_eq (by ring)
        have hz_bdd : ∀ s ∈ I_s, z s ≤ z 0 * Real.exp (100 * S_max) := fun s hs ↦ by
          have hle := exp_le_of_hasDerivAt_le_mul_Ico (c := 100) h0_mem hI_s_ord
            (fun τ hτ ↦ (hd_s τ hτ).2.2) (fun τ hτ _ ↦ ?_) s hs hs.1
          · have hS : s - 0 ≤ S_max := by linarith [(hI_s_eq ▸ hs).2]
            have hexp : Real.exp (100 * (s - 0)) ≤ Real.exp (100 * S_max) :=
              Real.exp_le_exp.mpr (by linarith)
            exact hle.trans (mul_le_mul_of_nonneg_left hexp (hγ_prop _ h0_mem.2).1.2.2.2.2.le)
          · have hx1 : 1 < x τ := hx_gt1 τ hτ
            have hx5 : x τ < 5 := hlt5 τ hτ
            have hz_pos := (hγ_prop _ hτ.2).1.2.2.2.2
            have h1 : 2 * v * x τ - 1 ≤ 10 := by nlinarith [hv.1, hv.2]
            have hrate : 2 * (2 * v * x τ - 1) * x τ ≤ 100 := by
              calc 2 * (2 * v * x τ - 1) * x τ ≤ 2 * 10 * 5 := by gcongr
                _ = 100 := by norm_num
            exact (mul_le_mul_of_nonneg_right hrate hz_pos.le).trans_eq (by ring)
        refine false_of_bdd_coords_on_finite_backward (M₀ := 5)
          (M₂ := w 0 * Real.exp (120 * S_max)) (M₃ := z 0 * Real.exp (100 * S_max))
          ⟨le_rfl, hS_pos⟩ (hescape ?_ T_min hT_lt hI_eq)
          (fun s hs ↦ (hγ_prop (t₀ - s) (by rw [hI_eq, mem_Ioi]; linarith [hs.2])).1)
          (fun s hs ↦ ?_)
        · intro hU; rw [hI_eq] at hU; exact absurd (hU ▸ mem_univ T_min) (by simp)
        · have hs' : s ∈ I_s := hI_s_eq ▸ hs
          have hx1 := hx_gt1 s hs'
          have hx5 := hlt5 s hs'
          have hw_pos := (hγ_prop _ hs'.2).1.2.2.1
          have hz_pos := (hγ_prop _ hs'.2).1.2.2.2.2
          exact ⟨abs_le.mpr ⟨by dsimp [x] at hx5; linarith, by dsimp [x] at hx1; linarith⟩,
            (abs_of_pos hw_pos).trans_le (hw_bdd s hs'),
            (abs_of_pos hz_pos).trans_le (hz_bdd s hs')⟩
    obtain ⟨s₁, hs₁_mem, hx₅⟩ := hex_ge5
    have hx_ge5 : ∀ s ∈ I_s, s₁ ≤ s → 5 ≤ x s := by
      refine barrier_ge_of_hasDerivAt_pos_at_eq hs₁_mem hI_s_ord (fun s hs ↦ (hd_s s hs).1)
        hx₅ fun s hs _ hseq ↦ ?_
      have hx3_pos : 0 < x s ^ 3 := pow_pos (by linarith) 3
      have hw_sq : 3 * w s ^ 2 < 2 * v * x s ^ 3 := by
        have hlt := (div_lt_iff₀ hx3_pos).mp (hr_lt_v s hs)
        linarith
      dsimp [x']; rw [hseq] at hw_sq ⊢; nlinarith [hv.1]
    have hx_deriv_ge : ∀ s ∈ I_s, s₁ ≤ s → 2 * v * x s ^ 3 ≤ x' s := fun s hs hss ↦ by
      have hx5 : 5 ≤ x s := hx_ge5 s hs hss
      have hx3_pos : 0 < x s ^ 3 := pow_pos (by linarith) 3
      have hw_sq : 3 * w s ^ 2 ≤ 2 * v * x s ^ 3 := by
        have hlt := (div_lt_iff₀ hx3_pos).mp (hr_lt_v s hs)
        linarith
      have h4vx : v * x s ≤ x s := mul_le_of_le_one_left (by linarith) hv.2.le
      have h5m : 0 ≤ x s * (x s - 5) := mul_nonneg (by linarith) (by linarith)
      have hquad : 0 ≤ x s ^ 2 - 4 * v * x s - 1 := by linarith
      have hid : (x s ^ 2 - 1) * (4 * v * x s + 1) =
          4 * v * x s ^ 3 + (x s ^ 2 - 4 * v * x s - 1) := by ring
      dsimp [x']; linarith
    have hx_pos_d : ∀ s ∈ I_s, s₁ ≤ s → 0 < x' s := fun s hs hss ↦ by
      have hx5 := hx_ge5 s hs hss
      exact lt_of_lt_of_le (mul_pos (mul_pos zero_lt_two hv_pos) (pow_pos (by linarith) 3))
        (hx_deriv_ge s hs hss)
    let J_s : Set ℝ := I_s ∩ Ici s₁
    have hJ_s_conv : Convex ℝ J_s := hI_s_conv.inter (convex_Ici s₁)
    have hx_strict : StrictMonoOn x J_s := by
      refine strictMonoOn_of_deriv_pos hJ_s_conv
        (fun s hs ↦ (hd_s s hs.1).1.continuousAt.continuousWithinAt) fun s hs ↦ ?_
      have hsJ : s ∈ J_s := interior_subset hs
      rw [(hd_s s hsJ.1).1.deriv]
      exact hx_pos_d s hsJ.1 hsJ.2
    let c₀ : ℝ := 10 * v
    have hc₀_pos : 0 < c₀ := by dsimp [c₀]; linarith
    have hinv_mono : ∀ s ∈ I_s, s₁ ≤ s → 1 / x s₁ - 1 / x s ≥ c₀ * (s - s₁) := fun s hs hss ↦ by
      have hsub : Icc s₁ s ⊆ I_s := hI_s_ord.out hs₁_mem hs
      have hlin : MonotoneOn (fun τ ↦ -(x τ)⁻¹ - c₀ * τ) (Icc s₁ s) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s₁ s)
          (fun τ hτ ↦ ?_) (f' := fun τ ↦ x' τ / x τ ^ 2 - c₀) (fun τ hτ ↦ ?_) fun τ hτ ↦ ?_
        · have hτI := hsub hτ
          have hx0 : x τ ≠ 0 := by linarith [hx_gt1 τ hτI]
          exact ((hd_s τ hτI).1.inv hx0 |>.neg.sub
            ((hasDerivAt_id' τ).const_mul c₀)).continuousAt.continuousWithinAt
        · have hτI := hsub (interior_subset hτ)
          have hx0 : x τ ≠ 0 := by linarith [hx_gt1 τ hτI]
          exact (((hasDerivAt_neg_inv (hd_s τ hτI).1 hx0).sub
            ((hasDerivAt_id' τ).const_mul c₀)).congr_deriv (by ring)).hasDerivWithinAt
        · have hτcc := interior_subset hτ
          have hτI := hsub hτcc
          have hx5 : 5 ≤ x τ := hx_ge5 τ hτI hτcc.1
          have hge := hx_deriv_ge τ hτI hτcc.1
          rw [sub_nonneg, le_div_iff₀ (sq_pos_of_pos (by linarith))]
          calc c₀ * x τ ^ 2
              = 2 * v * (5 * x τ ^ 2) := by dsimp [c₀]; ring
            _ ≤ 2 * v * (x τ * x τ ^ 2) := by gcongr
            _ = 2 * v * x τ ^ 3 := by ring
            _ ≤ x' τ := hge
      have hle := hlin ⟨le_rfl, hss⟩ ⟨hss, le_rfl⟩ hss
      rw [one_div, one_div]; linarith
    have hI_ne_univ : I ≠ univ := by
      intro hU
      let s_big : ℝ := s₁ + 1 / (c₀ * x s₁) + 1
      have hsb_ge : s₁ ≤ s_big := by
        have hx1_pos : 0 < x s₁ := by linarith
        have hpos : 0 < 1 / (c₀ * x s₁) + 1 :=
          add_pos (one_div_pos.mpr (mul_pos hc₀_pos hx1_pos)) zero_lt_one
        dsimp [s_big]; linarith
      have hsb_mem : s_big ∈ I_s := ⟨hs₁_mem.1.trans hsb_ge, by simp [hU]⟩
      have hbound := hinv_mono s_big hsb_mem hsb_ge
      have hx_big_pos : 0 < x s_big := by linarith [hx_gt1 s_big hsb_mem]
      have hx1_pos : 0 < x s₁ := by linarith
      have hcalc : c₀ * (s_big - s₁) = 1 / x s₁ + c₀ := by
        dsimp [s_big]
        have : c₀ * (1 / (c₀ * x s₁) + 1) = c₀ / (c₀ * x s₁) + c₀ := by ring
        rw [show s₁ + 1 / (c₀ * x s₁) + 1 - s₁ = 1 / (c₀ * x s₁) + 1 by ring, this]
        congr 1; field_simp [hc₀_pos.ne', hx1_pos.ne']
      have hpos_inv : 0 < 1 / x s_big := one_div_pos.mpr hx_big_pos
      linarith
    rcases hI_form with hU | ⟨T_min, hT_lt, hI_eq⟩
    · exact absurd hU hI_ne_univ
    · let S_max : ℝ := t₀ - T_min
      have hS_pos : 0 < S_max := sub_pos.mpr hT_lt
      have hI_s_eq : I_s = Ico 0 S_max := by
        ext s; simp only [I_s, hI_eq, mem_Ioi, mem_Ico, S_max]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
      have hs₁_lt : s₁ < S_max := (hI_s_eq ▸ hs₁_mem).2
      have hx_unb : ∀ M : ℝ, ∃ s ∈ Ico s₁ S_max, M < x s := by
        intro M
        by_contra hnot
        push Not at hnot
        let M_x : ℝ := max M 5
        let M_w : ℝ := Real.sqrt (2 * M_x ^ 3)
        let cz : ℝ := 4 * M_x ^ 2
        have hz_bdd : ∀ s ∈ Ico s₁ S_max, z s ≤ z s₁ * Real.exp (cz * S_max) := fun s hs ↦ by
          have hsI : s ∈ I_s := hI_s_eq ▸ ⟨hs₁_mem.1.trans hs.1, hs.2⟩
          have hle := exp_le_of_hasDerivAt_le_mul_Ico (c := cz) hs₁_mem hI_s_ord
            (fun τ hτ ↦ (hd_s τ hτ).2.2) (fun τ hτ hτs ↦ ?_) s hsI hs.1
          · have hS : s - s₁ ≤ S_max := by linarith [hs.2, hs₁_mem.1]
            have hexp : Real.exp (cz * (s - s₁)) ≤ Real.exp (cz * S_max) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hS (by dsimp [cz]; positivity))
            exact hle.trans (mul_le_mul_of_nonneg_left hexp
              (hγ_prop _ hs₁_mem.2).1.2.2.2.2.le)
          · have hτ_Ico : τ ∈ Ico s₁ S_max := ⟨hτs, (hI_s_eq ▸ hτ).2⟩
            have hx_le : x τ ≤ M_x := (hnot τ hτ_Ico).trans (le_max_left _ _)
            have hx1 : 1 < x τ := hx_gt1 τ hτ
            have hz_pos := (hγ_prop _ hτ.2).1.2.2.2.2
            have h1 : 2 * v * x τ - 1 ≤ 2 * M_x := by nlinarith [hv.1, hv.2]
            have hrate : 2 * (2 * v * x τ - 1) * x τ ≤ cz := by
              dsimp [cz]
              calc 2 * (2 * v * x τ - 1) * x τ
                  ≤ 2 * (2 * M_x) * x τ := by gcongr
                _ ≤ 2 * (2 * M_x) * M_x := by gcongr
                _ = 4 * M_x ^ 2 := by ring
            exact (mul_le_mul_of_nonneg_right hrate hz_pos.le).trans_eq (by ring)
        refine false_of_bdd_coords_on_finite_backward (M₀ := M_x) (M₂ := M_w)
          (M₃ := z s₁ * Real.exp (cz * S_max)) (hI_s_eq ▸ hs₁_mem)
          (hescape ?_ T_min hT_lt hI_eq)
          (fun s hs ↦ (hγ_prop (t₀ - s) (by rw [hI_eq, mem_Ioi]; linarith [hs.2])).1)
          (fun s hs ↦ ?_)
        · intro hU; rw [hI_eq] at hU; exact absurd (hU ▸ mem_univ T_min) (by simp)
        · have hsI : s ∈ I_s := hI_s_eq ▸ ⟨hs₁_mem.1.trans hs.1, hs.2⟩
          have hx_le : x s ≤ M_x := (hnot s hs).trans (le_max_left _ _)
          have hx1 := hx_gt1 s hsI
          have hw_pos := (hγ_prop _ hsI.2).1.2.2.1
          have hz_pos := (hγ_prop _ hsI.2).1.2.2.2.2
          have hw_le : w s ≤ M_w := by
            have hr2 := (div_lt_iff₀ (pow_pos (by linarith : 0 < x s) 3)).mp (hr_lt2 s hsI)
            have hpow : x s ^ 3 ≤ M_x ^ 3 := pow_le_pow_left₀ (by linarith) hx_le 3
            dsimp [w]; rw [← Real.sqrt_sq hw_pos.le]
            exact Real.sqrt_le_sqrt (by dsimp [w] at hr2; linarith)
          exact ⟨abs_le.mpr ⟨by dsimp [x] at hx_le; linarith, by dsimp [x] at hx1; linarith⟩,
            (abs_of_pos hw_pos).trans_le hw_le,
            (abs_of_pos hz_pos).trans_le (hz_bdd s hs)⟩
      have hx_lim : Tendsto x (𝓝[<] S_max) atTop :=
        tendsto_atTop_nhdsLT_of_monotone_unbounded
          (hx_strict.monotoneOn.mono fun s hs ↦ ⟨hI_s_eq ▸ ⟨hs₁_mem.1.trans hs.1, hs.2⟩, hs.1⟩)
          hx_unb
      have hwx_mono : MonotoneOn (fun s ↦ w s / x s) I_s := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg hI_s_conv
          (fun s hs ↦ ((hd_s s hs).2.1.div (hd_s s hs).1
            (by linarith [hx_gt1 s hs])).continuousAt.continuousWithinAt)
          (f' := fun s ↦ w s / x s ^ 2 * (3 * x s ^ 2 + 4 * v * x s + 1 + 3 * w s ^ 2))
          (fun s hs ↦ ?_) fun s hs ↦ ?_
        · have hsI := interior_subset hs
          exact (wx_ratio_hasDerivAt (hd_s s hsI).1 (hd_s s hsI).2.1
            (by linarith [hx_gt1 s hsI]) rfl rfl).hasDerivWithinAt
        · have hsI := interior_subset hs
          have hx1 := hx_gt1 s hsI
          have hw_pos := (hγ_prop (t₀ - s) hsI.2).1.2.2.1
          exact mul_nonneg (div_nonneg hw_pos.le (sq_nonneg _))
            (by nlinarith [hv.1, sq_nonneg (w s)])
      let cw : ℝ := w 0 / x 0
      have hcw_pos : 0 < cw := div_pos (hγ_prop _ h0_mem.2).1.2.2.1 (by linarith [hx_gt1 0 h0_mem])
      have hw_lim : Tendsto w (𝓝[<] S_max) atTop := by
        refine tendsto_atTop_mono' _ ?_ (hx_lim.const_mul_atTop hcw_pos)
        filter_upwards [Ioo_mem_nhdsLT hS_pos] with s hs
        have hsI : s ∈ I_s := hI_s_eq ▸ ⟨hs.1.le, hs.2⟩
        have hx_pos : 0 < x s := by linarith [hx_gt1 s hsI]
        exact (le_div_iff₀ hx_pos).mp (hwx_mono h0_mem hsI hs.1.le)
      let cz_lb : ℝ := (24 / 25 : ℝ) ^ 2 / 32
      have hcz_pos : 0 < cz_lb := by dsimp [cz_lb]; norm_num
      have hz_lim : Tendsto z (𝓝[<] S_max) atTop := by
        rw [tendsto_atTop]
        intro M
        let M₁ : ℝ := max M 0
        have hev_x := (hx_lim.eventually (eventually_ge_atTop (max 5 (M₁ ^ 2 / cz_lb)))).and
          (Ioo_mem_nhdsLT hs₁_lt)
        obtain ⟨s, hxs, hs⟩ := hev_x.exists
        filter_upwards [Ioo_mem_nhdsLT hs.2, Ioo_mem_nhdsLT hs₁_lt] with τ hτ hτ₁
        have hτI : τ ∈ I_s := hI_s_eq ▸ ⟨hs₁_mem.1.trans hτ₁.1.le, hτ.2⟩
        have hmem := (hγ_prop (t₀ - τ) hτI.2).1
        have hinv := lrsInvariant_eq_of_mem_lrs1Set5 hmem
        rw [lrsInvariant_apply] at hinv
        have hx5 : 5 ≤ x τ := hx_ge5 τ hτI hτ₁.1.le
        have hM_le : M₁ ^ 2 / cz_lb ≤ x τ := by
          have hle_x : x s ≤ x τ := hx_strict.monotoneOn ⟨hI_s_eq ▸ ⟨hs₁_mem.1.trans hs.1.le, hs.2⟩,
            hs.1.le⟩ ⟨hτI, hτ₁.1.le⟩ hτ.1.le
          exact (le_max_right _ _).trans (hxs.trans hle_x)
        have h4wz : 24 / 25 * x τ ^ 2 ≤ 4 * w τ * z τ := by
          have h1 : 24 / 25 * x τ ^ 2 ≤ x τ ^ 2 - 1 := by nlinarith
          dsimp [x, w, z] at hinv ⊢; linarith [sq_nonneg (w τ)]
        have hw2 : w τ ^ 2 < 2 * x τ ^ 3 :=
          (div_lt_iff₀ (pow_pos (by linarith) 3)).mp (hr_lt2 τ hτI)
        have hz_pos := hmem.2.2.2.2
        have hw_pos := hmem.2.2.1
        have hsq1 : (24 / 25 * x τ ^ 2) ^ 2 ≤ (4 * w τ * z τ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h4wz 2
        have hsq2 : 16 * w τ ^ 2 * z τ ^ 2 ≤ 32 * x τ ^ 3 * z τ ^ 2 := by
          nlinarith [sq_nonneg (z τ)]
        have hsq3 : (24 / 25) ^ 2 * x τ ^ 4 ≤ 32 * x τ ^ 3 * z τ ^ 2 := by nlinarith
        have hcz_x : cz_lb * x τ ≤ z τ ^ 2 := by
          have hx3_pos : 0 < x τ ^ 3 := pow_pos (by linarith) 3
          have h1 : (24 / 25 : ℝ) ^ 2 * x τ ≤ 32 * z τ ^ 2 := by
            have hmul : ((24 / 25 : ℝ) ^ 2 * x τ) * x τ ^ 3 ≤ (32 * z τ ^ 2) * x τ ^ 3 := by
              linarith
            exact le_of_mul_le_mul_right hmul hx3_pos
          dsimp [cz_lb]; rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]; linarith
        have hz_sq : M₁ ^ 2 ≤ z τ ^ 2 := by
          calc M₁ ^ 2 = cz_lb * (M₁ ^ 2 / cz_lb) := by field_simp [hcz_pos.ne']
            _ ≤ cz_lb * x τ := mul_le_mul_of_nonneg_left hM_le hcz_pos.le
            _ ≤ z τ ^ 2 := hcz_x
        have hle_M₁ : M₁ ≤ z τ := by nlinarith [hz_pos, le_max_right M 0]
        exact (le_max_left M 0).trans hle_M₁
      have hmap := tendsto_sub_nhdsGT_nhdsLT t₀ T_min
      have hu_lim_gt : Tendsto (fun t ↦ γ t 0) (𝓝[>] T_min) atBot := by
        have hux : Tendsto (fun s ↦ -(x s)) (𝓝[<] S_max) atBot :=
          tendsto_neg_atTop_atBot.comp hx_lim
        exact (hux.comp hmap).congr fun t ↦ by simp [x]
      have hw_lim_gt : Tendsto (fun t ↦ γ t 2) (𝓝[>] T_min) atTop :=
        (hw_lim.comp hmap).congr fun t ↦ by simp [w]
      have hz_lim_gt : Tendsto (fun t ↦ γ t 3) (𝓝[>] T_min) atTop :=
        (hz_lim.comp hmap).congr fun t ↦ by simp [z]
      have hw4_lim_gt : Tendsto (fun t ↦ γ t 4) (𝓝[>] T_min) atTop := by
        refine hz_lim_gt.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hT_lt] with t ht
        exact (hγ_prop t (by rw [hI_eq]; exact ht.1)).1.2.2.2.1
      refine ⟨T_min, hT_lt, hI_eq, fun t ht ↦ ?_, hu_lim_gt, hw_lim_gt, hz_lim_gt, hw4_lim_gt⟩
      exact hreach t ht.1 ht.2

/-- **Invariant left-cone finite-time backward blowup**: if `v ∈ (0, 1)`, `y₀ ∈ LRS1Set5` satisfies
`max 10 (10 / v) ≤ -y₀ 0` and `y₀ 2 ^ 2 / (-y₀ 0) ^ 3 ≤ v / 3`, then the maximal solution `γ`
starting at `(t₀, y₀)` has `γ t 0 ≤ y₀ 0 < -1` for all `t ∈ Ioc T_min t₀`, blows up at a finite
backward time `T_min < t₀`, and satisfies `(Σ₊, N₁, N₂, N₃) → (-∞, +∞, +∞, +∞)` as `t → T_min⁺`.
-/
theorem lrs1Set5_backward_leftInvariantCone_blowup {v : ℝ} (hv : v ∈ Ioo 0 1) {t₀ : ℝ}
    {y₀ : EuclideanSpace ℝ (Fin 5)} (hy₀ : y₀ ∈ LRS1Set5)
    (hx₀ : max 10 (10 / v) ≤ -y₀ 0) (hr₀ : y₀ 2 ^ 2 / (-y₀ 0) ^ 3 ≤ v / 3) :
    ∃ (T_min : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 5)),
      T_min < t₀ ∧ γ t₀ = y₀ ∧ IsSolution5On v γ (Ioi T_min) ∧
      (∀ t ∈ Ioi T_min, γ t ∈ LRS1Set5 ∧ HasDerivAt γ (bianchi5VF v (γ t)) t) ∧
      (∀ t ∈ Ioc T_min t₀, γ t 0 ≤ y₀ 0 ∧ γ t 0 < -1) ∧
      Tendsto (fun t ↦ γ t 0) (𝓝[>] T_min) atBot ∧
      Tendsto (fun t ↦ γ t 2) (𝓝[>] T_min) atTop ∧
      Tendsto (fun t ↦ γ t 3) (𝓝[>] T_min) atTop ∧
      Tendsto (fun t ↦ γ t 4) (𝓝[>] T_min) atTop ∧
      (∀ (I' : Set ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin 5)), Convex ℝ I' → t₀ ∈ I' →
        δ t₀ = y₀ → IsODE5On v δ I' → I' ⊆ Ioi T_min ∧ EqOn δ γ I') := by
  obtain ⟨I, γ, _, hI_ord, hIci_sub, hγt₀, hγ_sol, hγ_prop, hI_form, hescape, huniq⟩ :=
    existsUnique_maximal_lrs1Set5 hv t₀ hy₀
  have hv_pos : 0 < v := hv.1
  let x₀ : ℝ := -y₀ 0
  have hx₀_10 : 10 ≤ x₀ := (le_max_left _ _).trans hx₀
  have hx₀_10v : 10 / v ≤ x₀ := (le_max_right _ _).trans hx₀
  have hx₀_lt : y₀ 0 < -1 := by dsimp [x₀] at hx₀_10; linarith
  have hstay : ∀ t ∈ I ∩ Iic t₀, γ t 0 ≤ y₀ 0 := by
    let I_s : Set ℝ := {s : ℝ | 0 ≤ s ∧ t₀ - s ∈ I}
    let x : ℝ → ℝ := fun s ↦ -(γ (t₀ - s) 0)
    let w : ℝ → ℝ := fun s ↦ γ (t₀ - s) 2
    let x' : ℝ → ℝ := fun s ↦ (x s ^ 2 - 1) * (4 * v * x s + 1) - 3 * w s ^ 2
    let w' : ℝ → ℝ := fun s ↦ 4 * (v * x s + 1) * x s * w s
    let q : ℝ → ℝ := fun s ↦ w s ^ 2 - v / 3 * x s ^ 3
    let qd : ℝ → ℝ := fun s ↦ 2 * w s * w' s - v * x s ^ 2 * x' s
    have hI_s_ord : I_s.OrdConnected := ⟨fun a ha b hb _ hc ↦
      ⟨ha.1.trans hc.1, hI_ord.out hb.2 ha.2 ⟨by linarith [hc.2], by linarith [hc.1]⟩⟩⟩
    have hd_s : ∀ s ∈ I_s, HasDerivAt x (x' s) s ∧ HasDerivAt w (w' s) s ∧
        HasDerivAt q (qd s) s := fun s hs ↦ by
      obtain ⟨hmem, hd⟩ := hγ_prop (t₀ - s) hs.2
      obtain ⟨hd0, hd2, -, -⟩ := rev_coords_hasDerivAt hmem hd
      have hxd : HasDerivAt x (x' s) s := hd0.neg.congr_deriv (by dsimp [x, x']; ring)
      have hwd : HasDerivAt w (w' s) s := hd2.congr_deriv (by dsimp [x, w, w']; ring)
      have hqd : HasDerivAt q (qd s) s := by
        have hp := (hwd.pow 2).sub ((hxd.pow 3).const_mul (v / 3))
        refine hp.congr_deriv ?_; dsimp [qd]; ring
      exact ⟨hxd, hwd, hqd⟩
    have h0_mem : (0 : ℝ) ∈ I_s := ⟨le_rfl, by simpa using hIci_sub le_rfl⟩
    have hx_0 : x₀ ≤ x 0 := by dsimp [x, x₀]; rw [sub_zero, hγt₀]
    have hq_0 : q 0 ≤ 0 := by
      dsimp [q, w, x]
      rw [sub_zero, hγt₀]
      have hx3_pos : 0 < (-y₀ 0) ^ 3 := pow_pos (by linarith) 3
      have hle := (div_le_iff₀ hx3_pos).mp hr₀
      linarith
    have hjoint : ∀ t_s ∈ I_s, x₀ ≤ x t_s ∧ q t_s ≤ 0 := by
      intro t_s ht_s
      by_contra hbad
      have hsub : Icc 0 t_s ⊆ I_s := hI_s_ord.out h0_mem ht_s
      have hx_cont : ContinuousOn x (Icc 0 t_s) := fun s hs ↦
        (hd_s s (hsub hs)).1.continuousAt.continuousWithinAt
      have hq_cont : ContinuousOn q (Icc 0 t_s) := fun s hs ↦
        (hd_s s (hsub hs)).2.2.continuousAt.continuousWithinAt
      let K₁ : Set ℝ := {s ∈ Icc 0 t_s | x₀ ≤ x s}
      let K₂ : Set ℝ := {s ∈ Icc 0 t_s | q s ≤ 0}
      let K : Set ℝ := K₁ ∩ K₂
      have hK₁ : IsClosed K₁ := hx_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hK₂ : IsClosed K₂ := hq_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hK_closed : IsClosed K := hK₁.inter hK₂
      have hK_bdd : BddAbove K := ⟨t_s, fun _ h ↦ h.1.1.2⟩
      have h0K : (0 : ℝ) ∈ K := ⟨⟨⟨le_rfl, ht_s.1⟩, hx_0⟩, ⟨⟨le_rfl, ht_s.1⟩, hq_0⟩⟩
      let sstar : ℝ := sSup K
      have hs_mem : sstar ∈ K := hK_closed.csSup_mem ⟨0, h0K⟩ hK_bdd
      have hs_Icc : sstar ∈ Icc 0 t_s := hs_mem.1.1
      have hs_I : sstar ∈ I_s := hsub hs_Icc
      have hx_s : x₀ ≤ x sstar := hs_mem.1.2
      have hq_s : q sstar ≤ 0 := hs_mem.2.2
      have hs_lt : sstar < t_s := lt_of_le_of_ne hs_Icc.2 fun h ↦ hbad (h ▸ ⟨hx_s, hq_s⟩)
      have hx_ev : ∀ᶠ s in 𝓝[>] sstar, x₀ ≤ x s := by
        rcases hx_s.lt_or_eq with hlt | heq
        · exact ((hd_s sstar hs_I).1.continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hlt) |>.mono fun _ h ↦ h.le
        · have hx_ge10 : 10 ≤ x sstar := heq ▸ hx₀_10
          have hvx_ge10 : 10 ≤ v * x sstar := by
            have := mul_le_mul_of_nonneg_left (heq ▸ hx₀_10v) hv_pos.le
            rwa [mul_div_cancel₀ _ hv_pos.ne'] at this
          have hw_le : 3 * w sstar ^ 2 ≤ v * x sstar ^ 3 := by dsimp [q] at hq_s; linarith
          have hxd_pos : 0 < x' sstar := by
            dsimp [x']
            have h1 : 3 * v * x sstar ^ 3 + x sstar ^ 2 - 4 * v * x sstar - 1 ≤
                (x sstar ^ 2 - 1) * (4 * v * x sstar + 1) - 3 * w sstar ^ 2 := by
              nlinarith
            have h2 : 0 < 3 * v * x sstar ^ 3 - 4 * v * x sstar := by
              have hid : 3 * v * x sstar ^ 3 - 4 * v * x sstar =
                  v * x sstar * (3 * x sstar ^ 2 - 4) := by ring
              have hvx_pos : 0 < v * x sstar := by linarith
              have h3x : 0 < 3 * x sstar ^ 2 - 4 := by nlinarith
              exact hid ▸ mul_pos hvx_pos h3x
            nlinarith
          have hslope : Tendsto (slope x sstar) (𝓝[>] sstar) (𝓝 (x' sstar)) :=
            (hasDerivAt_iff_tendsto_slope.mp (hd_s sstar hs_I).1).mono_left
              (nhdsWithin_mono sstar fun _ (hr : sstar < _) ↦ ne_of_gt hr)
          filter_upwards [hslope.eventually (Ioi_mem_nhds hxd_pos), self_mem_nhdsWithin] with
            s hs_p hs_gt
          rw [slope_def_field] at hs_p
          have := mul_pos hs_p (sub_pos.mpr hs_gt)
          rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hs_gt))] at this
          linarith
      have hq_ev : ∀ᶠ s in 𝓝[>] sstar, q s ≤ 0 := by
        rcases hq_s.lt_or_eq with hlt | heq
        · exact ((hd_s sstar hs_I).2.2.continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds).eventually (Iio_mem_nhds hlt) |>.mono fun _ h ↦ h.le
        · have hx_ge10 : 10 ≤ x sstar := hx₀_10.trans hx_s
          have hvx_ge10 : 10 ≤ v * x sstar := by
            have := mul_le_mul_of_nonneg_left (hx₀_10v.trans hx_s) hv_pos.le
            rwa [mul_div_cancel₀ _ hv_pos.ne'] at this
          have hw_eq : w sstar ^ 2 = v / 3 * x sstar ^ 3 := by dsimp [q] at heq; linarith
          have hqd_neg : qd sstar < 0 := by
            have hid : qd sstar = v / 3 * x sstar ^ 2 *
                ((5 - v * x sstar) * x sstar ^ 2 + 12 * v * x sstar + 3) := by
              dsimp [qd, w', x']
              calc 2 * w sstar * (4 * (v * x sstar + 1) * x sstar * w sstar) -
                    v * x sstar ^ 2 *
                      ((x sstar ^ 2 - 1) * (4 * v * x sstar + 1) - 3 * w sstar ^ 2)
                  = w sstar ^ 2 * (11 * v * x sstar ^ 2 + 8 * x sstar) -
                      v * x sstar ^ 2 *
                        (4 * v * x sstar ^ 3 + x sstar ^ 2 - 4 * v * x sstar - 1) := by ring
                _ = (v / 3 * x sstar ^ 3) * (11 * v * x sstar ^ 2 + 8 * x sstar) -
                      v * x sstar ^ 2 *
                        (4 * v * x sstar ^ 3 + x sstar ^ 2 - 4 * v * x sstar - 1) := by
                    rw [hw_eq]
                _ = v / 3 * x sstar ^ 2 *
                      ((5 - v * x sstar) * x sstar ^ 2 + 12 * v * x sstar + 3) := by ring
            have hfac_pos : 0 < v / 3 * x sstar ^ 2 := by positivity
            have hbr_neg : (5 - v * x sstar) * x sstar ^ 2 + 12 * v * x sstar + 3 < 0 := by
              have h1 : (5 - v * x sstar) * x sstar ^ 2 ≤ -5 * x sstar ^ 2 := by nlinarith
              have h2 : 12 * v * x sstar ≤ 12 * x sstar := by nlinarith [hv.2]
              nlinarith
            rw [hid]
            exact mul_neg_of_pos_of_neg hfac_pos hbr_neg
          have hslope : Tendsto (slope q sstar) (𝓝[>] sstar) (𝓝 (qd sstar)) :=
            (hasDerivAt_iff_tendsto_slope.mp (hd_s sstar hs_I).2.2).mono_left
              (nhdsWithin_mono sstar fun _ (hr : sstar < _) ↦ ne_of_gt hr)
          filter_upwards [hslope.eventually (Iio_mem_nhds hqd_neg), self_mem_nhdsWithin] with
            s hs_n hs_gt
          rw [slope_def_field] at hs_n
          have := mul_neg_of_neg_of_pos hs_n (sub_pos.mpr hs_gt)
          rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hs_gt))] at this
          linarith
      obtain ⟨s, hxs, hqs, hs_Ioo⟩ := (hx_ev.and (hq_ev.and (Ioo_mem_nhdsGT hs_lt))).exists
      have hs_mem' : s ∈ K :=
        ⟨⟨⟨hs_Icc.1.trans hs_Ioo.1.le, hs_Ioo.2.le⟩, hxs⟩,
         ⟨⟨hs_Icc.1.trans hs_Ioo.1.le, hs_Ioo.2.le⟩, hqs⟩⟩
      linarith [le_csSup hK_bdd hs_mem', hs_Ioo.1]
    intro t ht
    have hs_mem : t₀ - t ∈ I_s := ⟨sub_nonneg.mpr ht.2, by simpa using ht.1⟩
    have := (hjoint (t₀ - t) hs_mem).1
    dsimp [x, x₀] at this; rw [sub_sub_cancel] at this; linarith
  rcases lrs1Set5_backward_leftCone_dichotomy hv hI_ord (hIci_sub le_rfl) hI_form hγ_prop hescape
      with ⟨t₁, ht₁I, ht₁_le, hge1⟩ |
      ⟨T_min, hT_lt, hI_eq, hlt_m1, hu_bot, hw_top, hz_top, hw4_top⟩
  · exfalso
    have := hstay t₁ ⟨ht₁I, ht₁_le⟩
    linarith
  · refine ⟨T_min, γ, hT_lt, hγt₀, hI_eq ▸ hγ_sol, hI_eq ▸ hγ_prop, fun t ht ↦ ?_,
      hu_bot, hw_top, hz_top, hw4_top, fun I' δ hI'_conv ht₀I' hδ0 hδ ↦ ?_⟩
    · have htI : t ∈ I := hI_eq ▸ ht.1
      exact ⟨hstay t ⟨htI, ht.2⟩, hlt_m1 t ⟨htI, ht.2⟩⟩
    · simpa [hI_eq] using huniq I' δ hI'_conv ht₀I' hδ0 hδ

end LeftConeBlowup

end Papers.arxiv_2603_13104
