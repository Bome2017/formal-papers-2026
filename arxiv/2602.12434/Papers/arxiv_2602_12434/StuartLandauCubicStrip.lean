module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdullah Ahmed, Maria Cameron, Antonio
   Palacios, Hengyuan Qi, Samir Sahoo, "Effects of Heterogeneity in Two-Cell Feedforward
   Networks", arXiv:2602.12434 (v1), https://arxiv.org/abs/2602.12434. Original paper copyright
   (c) 2026 Abdullah Ahmed, Maria Cameron, Antonio Palacios, Hengyuan Qi, Samir Sahoo, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12434.StuartLandauCubic

/-!
# Phase-Locked Strip Analysis for Cubic Stuart-Landau Networks

Continuation of `Papers.arxiv_2602_12434.StuartLandauCubic` formalizing Section 4.5 Item 2
(`\eqref{eq:strip_phase_lock}`) of Abdullah Ahmed, Maria Cameron, Antonio Palacios, Hengyuan Qi,
and Samir Sahoo, *Effects of Heterogeneity in Two-Cell Feedforward Networks* (`arXiv:2602.12434v1`,
2026-02-12) under standard Lean axioms.

## Main declarations

* `stuartLandauCubic_closedStrip_counterexample`: closed-strip boundary counterexample at
  `(μ̃, σ̃, γ) = (2, 3/2, 1/4)` / `(λ, μ, ε, γ, σ) = (1/2, 1, 0, 1/4, 3/4)`.
* `stuartLandauCubic_strip_redef_iff`: equivalence between original and reduced strip
  conditions.
* `stuartLandauCubic_openStrip_eq_and_tripleRoot`: sharp open-strip `det J ≥ 0` and
  `det J > 0` dichotomy (modulo a triple root `x_c > 1` with `1 / √3 < |γ| < √3`).
* `stuartLandauCubic_openStrip_las_of_gamma`,
  `stuartLandauCubicCoRot_openStrip_las_of_gamma`: asymptotic stability on the open strip when
  `|γ| ≤ 1 / √3` or `√3 ≤ |γ|`.
* `stuartLandauCubic_openStrip_cusp_witness`: explicit open-strip cusp witness at `γ = 1`.

## Source correspondence & errata

- `main.tex`: Section 4.5 Item 2 (`\eqref{eq:strip_phase_lock}`,
  lines 1150--1153).
- Source erratum verified with compiling counterexample (`arXiv:2602.12434v1`):
  Line 1152 (`\eqref{eq:strip_phase_lock}`): the closed strip
  `|σ - γ (μ + ε)| ≤ λ √(μ / (μ + ε))` fails on its boundary at
  `(μ̃, σ̃, γ) = (2, 3/2, 1/4)` / `(λ, μ, ε, γ, σ) = (1/2, 1, 0, 1/4, 3/4)` where every equilibrium
  fails Lyapunov stability (`stuartLandauCubic_closedStrip_counterexample`); in the open strip
  `<`, hyperbolicity (`det J > 0`) holds except possibly at a triple root `x_c > 1` when
  `1 / √3 < |γ| < √3`, witnessed explicitly at `γ = 1`
  (`stuartLandauCubic_openStrip_eq_and_tripleRoot`,
  `stuartLandauCubic_openStrip_cusp_witness`).
-/

@[expose] public section

open Filter Matrix Metric Real Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2602_12434

open ODE

/-! ### Section 4.5 Item 2 — Phase-Locked Strip Counterexample and Sharp Open-Strip Theorem -/

section StuartLandauCubicPhaseLockedStrip

private lemma monotoneOn_Icc_of_hasDerivWithinAt_nonneg {f f' : ℝ → ℝ} {b : ℝ}
    (hf : ContinuousOn f (Ici 0)) (hfd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt f (f' s) (Ici 0) s)
    (hnn : ∀ s ∈ Ioo 0 b, 0 ≤ f' s) : MonotoneOn f (Icc 0 b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 b) (hf.mono Icc_subset_Ici_self)
    (fun s hs ↦ by
      have hs' : s ∈ Ioo 0 b := by simpa only [interior_Icc] using hs
      exact ((hfd s hs'.1.le).mono Icc_subset_Ici_self).mono_of_mem_nhdsWithin
        (nhdsWithin_le_nhds (Icc_mem_nhds hs'.1 hs'.2)))
    (fun s hs ↦ hnn s (by simpa only [interior_Icc] using hs))

private lemma closedStrip_wedge_bounds (u w : ℝ) :
    let f := stuartLandauCubicPlanarField 2 (3 / 2) (1 / 4)
    (f (u, -1 + w)).1 = -(1 / 2) * u ^ 2 + 4 * u * w - (3 / 2) * w ^ 2 -
      2 * u * (u ^ 2 + w ^ 2) + (1 / 2) * w * (u ^ 2 + w ^ 2) ∧
    (f (u, -1 + w)).2 = u - 4 * w + 2 * u ^ 2 + u * w + 6 * w ^ 2 -
      ((1 / 2) * u + 2 * w) * (u ^ 2 + w ^ 2) := by
  intro f
  rw [show f (u, -1 + w) = stuartLandauCubicPlanarField 2 (3 / 2) (1 / 4) (u, -1 + w) from rfl,
    stuartLandauCubicPlanarField_apply]
  constructor <;> ring

private lemma closedStrip_u_deriv {x : ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ}
    (hx_sol : IsGlobalForwardODESol (stuartLandauCubicPlanarField 2 (3 / 2) (1 / 4)) univ p₀ x)
    {t : ℝ} (ht : t ≥ 0) :
    HasDerivWithinAt (fun s ↦ (x s).1)
      (stuartLandauCubicPlanarField 2 (3 / 2) (1 / 4) ((x t).1, -1 + ((x t).2 + 1))).1
      (Ici 0) t := by
  have hpt : ((x t).1, -1 + ((x t).2 + 1)) = x t := Prod.ext rfl (by ring)
  rw [hpt]
  exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
    (hx_sol.hasDerivWithinAt ht)

private lemma closedStrip_edge_and_drift :
    let f := stuartLandauCubicPlanarField 2 (3 / 2) (1 / 4)
    (∀ u : ℝ, 0 < u → u ≤ 1 / 100 →
      0 < (f (u, -1 + (3 / 16) * u)).2 - (3 / 16) * (f (u, -1 + (3 / 16) * u)).1) ∧
    (∀ u : ℝ, 0 < u → u ≤ 1 / 100 →
      0 < (5 / 16) * (f (u, -1 + (5 / 16) * u)).1 - (f (u, -1 + (5 / 16) * u)).2) ∧
    (∀ u w : ℝ, 0 < u → u ≤ 1 / 100 → (3 / 16) * u ≤ w → w ≤ (5 / 16) * u →
      (1 / 20) * u ^ 2 ≤ (f (u, -1 + w)).1) := by
  refine ⟨fun u hu0 hu1 ↦ ?_, fun u hu0 hu1 ↦ ?_, fun u w hu0 hu1 hlo hhi ↦ ?_⟩
  · rw [(closedStrip_wedge_bounds u ((3 / 16) * u)).2, (closedStrip_wedge_bounds u _).1]
    have hid : u - 4 * ((3 / 16) * u) + 2 * u ^ 2 + u * ((3 / 16) * u) +
        6 * ((3 / 16) * u) ^ 2 - ((1 / 2) * u + 2 * ((3 / 16) * u)) *
          (u ^ 2 + ((3 / 16) * u) ^ 2) - (3 / 16) * (-(1 / 2) * u ^ 2 + 4 * u * ((3 / 16) * u) -
          (3 / 2) * ((3 / 16) * u) ^ 2 - 2 * u * (u ^ 2 + ((3 / 16) * u) ^ 2) +
          (1 / 2) * ((3 / 16) * u) * (u ^ 2 + ((3 / 16) * u) ^ 2)) =
        (1 / 4) * u + (19345 / 8192) * u ^ 2 - (70225 / 131072) * u ^ 3 := by ring
    rw [hid]; nlinarith [sq_nonneg u, mul_le_mul_of_nonneg_left hu1 hu0.le]
  · rw [(closedStrip_wedge_bounds u ((5 / 16) * u)).2, (closedStrip_wedge_bounds u _).1]
    have hid : (5 / 16) * (-(1 / 2) * u ^ 2 + 4 * u * ((5 / 16) * u) -
          (3 / 2) * ((5 / 16) * u) ^ 2 - 2 * u * (u ^ 2 + ((5 / 16) * u) ^ 2) +
          (1 / 2) * ((5 / 16) * u) * (u ^ 2 + ((5 / 16) * u) ^ 2)) -
        (u - 4 * ((5 / 16) * u) + 2 * u ^ 2 + u * ((5 / 16) * u) + 6 * ((5 / 16) * u) ^ 2 -
          ((1 / 2) * u + 2 * ((5 / 16) * u)) * (u ^ 2 + ((5 / 16) * u) ^ 2)) =
        (1 / 4) * u - (22199 / 8192) * u ^ 2 + (78961 / 131072) * u ^ 3 := by ring
    rw [hid]; nlinarith [sq_nonneg u, mul_le_mul_of_nonneg_left hu1 hu0.le]
  · rw [(closedStrip_wedge_bounds u w).1]
    have h4uw : (3 / 4) * u ^ 2 ≤ 4 * u * w := by nlinarith
    have hw2 : w ^ 2 ≤ (25 / 256) * u ^ 2 := by nlinarith
    have hc1 : 2 * u * (u ^ 2 + w ^ 2) ≤ 4 * u ^ 3 := by nlinarith
    have hc2 : 0 ≤ (1 / 2) * w * (u ^ 2 + w ^ 2) := by nlinarith
    have hc3 : 4 * u ^ 3 ≤ (4 / 100) * u ^ 2 := by nlinarith [sq_nonneg u]
    linarith [sq_nonneg u]

private lemma closedStrip_wedge_invariant {u₀ : ℝ} (hu₀_pos : 0 < u₀) {x : ℝ → ℝ × ℝ}
    (hx_sol : IsGlobalForwardODESol (stuartLandauCubicPlanarField 2 (3 / 2) (1 / 4)) univ
      (u₀, -1 + u₀ / 4) x)
    (hx_bound : ∀ t ≥ (0 : ℝ), |((x t).1)| < 1 / 100 ∧ |((x t).2 + 1)| < 1 / 100) :
    ∀ t ≥ (0 : ℝ), 0 < (x t).1 ∧ (3 / 16) * (x t).1 < (x t).2 + 1 ∧
      (x t).2 + 1 < (5 / 16) * (x t).1 := by
  let f := stuartLandauCubicPlanarField 2 (3 / 2) (1 / 4)
  obtain ⟨hlow_edge, hup_edge, hu_drift⟩ := closedStrip_edge_and_drift
  let u : ℝ → ℝ := fun t ↦ (x t).1; let w : ℝ → ℝ := fun t ↦ (x t).2 + 1
  let g₁ : ℝ → ℝ := fun t ↦ w t - (3 / 16) * u t; let g₂ : ℝ → ℝ := fun t ↦ (5 / 16) * u t - w t
  have hu_cont : ContinuousOn u (Ici 0) := continuous_fst.comp_continuousOn hx_sol.continuousOn
  have hw_cont : ContinuousOn w (Ici 0) :=
    (continuous_snd.comp_continuousOn hx_sol.continuousOn).add continuousOn_const
  have hg₁_cont : ContinuousOn g₁ (Ici 0) := hw_cont.sub (continuousOn_const.mul hu_cont)
  have hg₂_cont : ContinuousOn g₂ (Ici 0) := (continuousOn_const.mul hu_cont).sub hw_cont
  have hu_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt u (f (u t, -1 + w t)).1 (Ici 0) t :=
    fun _ ht ↦ closedStrip_u_deriv hx_sol ht
  intro T hT
  by_cases hbad : ∃ t ∈ Icc 0 T, min (g₁ t) (g₂ t) ≤ 0
  · let S : Set ℝ := {t ∈ Icc 0 T | min (g₁ t) (g₂ t) ≤ 0}
    have hS_closed : IsClosed S :=
      ((continuous_fst.min continuous_snd).comp_continuousOn
        ((hg₁_cont.mono Icc_subset_Ici_self).prodMk
          (hg₂_cont.mono Icc_subset_Ici_self))).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    let tstar : ℝ := sInf S
    have hmem : tstar ∈ S := hS_closed.csInf_mem hbad ⟨0, fun _ hs ↦ hs.1.1⟩
    have hg0_1 : g₁ 0 = (1 / 16) * u₀ := by dsimp [g₁, u, w]; rw [hx_sol.apply_zero]; ring
    have hg0_2 : g₂ 0 = (1 / 16) * u₀ := by dsimp [g₂, u, w]; rw [hx_sol.apply_zero]; ring
    have htstar_pos : 0 < tstar := lt_of_le_of_ne hmem.1.1 fun h0 ↦ by
      have hle := hmem.2; rw [← h0, hg0_1, hg0_2, min_self] at hle; linarith
    have hpos_on : ∀ s ∈ Ico 0 tstar, 0 < g₁ s ∧ 0 < g₂ s := fun s hs ↦ by
      by_contra hnot
      have hmin : min (g₁ s) (g₂ s) ≤ 0 := by
        rcases not_and_or.mp hnot with h1 | h2
        · exact (min_le_left _ _).trans (not_lt.mp h1)
        · exact (min_le_right _ _).trans (not_lt.mp h2)
      exact not_le_of_gt hs.2 (csInf_le ⟨0, fun _ hr ↦ hr.1.1⟩
        ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hmin⟩)
    have hu_mono : MonotoneOn u (Icc 0 tstar) :=
      monotoneOn_Icc_of_hasDerivWithinAt_nonneg hu_cont hu_deriv fun s hs ↦ by
        obtain ⟨h1, h2⟩ := hpos_on s ⟨hs.1.le, hs.2⟩
        have hlo : (3 / 16) * u s < w s := by dsimp [g₁] at h1; linarith
        have hhi : w s < (5 / 16) * u s := by dsimp [g₂] at h2; linarith
        exact (by positivity : (0 : ℝ) ≤ (1 / 20) * u s ^ 2).trans
          (hu_drift (u s) (w s) (by linarith) (abs_lt.mp (hx_bound s hs.1.le).1).2.le
            hlo.le hhi.le)
    have hut_pos : 0 < u tstar := by
      have hu0_eq : u 0 = u₀ := by dsimp [u]; rw [hx_sol.apply_zero]
      linarith [hu_mono ⟨le_rfl, htstar_pos.le⟩ ⟨htstar_pos.le, le_rfl⟩ htstar_pos.le]
    have hut_bd : u tstar ≤ 1 / 100 := (abs_lt.mp (hx_bound tstar hmem.1.1).1).2.le
    have hx_at : HasDerivAt x (f (u tstar, -1 + w tstar)) tstar := by
      have hpt : (u tstar, -1 + w tstar) = x tstar := by ext <;> simp [u, w]
      rw [hpt]; exact hx_sol.hasDerivAt htstar_pos
    have hu_at : HasDerivAt u (f (u tstar, -1 + w tstar)).1 tstar :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt tstar hx_at
    have hw_at : HasDerivAt w (f (u tstar, -1 + w tstar)).2 tstar :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt tstar hx_at).add_const 1
    have hge_of : ∀ g : ℝ → ℝ, ContinuousOn g (Ici 0) → (∀ s ∈ Ico 0 tstar, 0 < g s) →
        0 ≤ g tstar := fun g hg hpos ↦ by
      have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT htstar_pos]; infer_instance
      exact ge_of_tendsto ((hg tstar hmem.1.1).mono fun s (hs : s ∈ Ico 0 tstar) ↦ hs.1)
        (eventually_nhdsWithin_of_forall fun s hs ↦ (hpos s hs).le)
    have hge1 := hge_of g₁ hg₁_cont fun s hs ↦ (hpos_on s hs).1
    have hge2 := hge_of g₂ hg₂_cont fun s hs ↦ (hpos_on s hs).2
    have hzero : g₁ tstar = 0 ∨ g₂ tstar = 0 := by
      rcases min_cases (g₁ tstar) (g₂ tstar) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> [left; right] <;>
        linarith [hmem.2]
    have hleft_contr : ∀ {g : ℝ → ℝ} {d : ℝ}, g tstar = 0 → HasDerivAt g d tstar → 0 < d →
        (∀ s ∈ Ico 0 tstar, 0 < g s) → False := fun {g d} hg0 hgd hd hpos_g ↦ by
      have hslope := (hasDerivAt_iff_tendsto_slope.mp hgd).mono_left
        (nhdsWithin_mono tstar (fun s (hs : s ∈ Ico 0 tstar) ↦ hs.2.ne))
      have hnear : ∀ᶠ s in 𝓝[Ico 0 tstar] tstar, s ∈ Ico 0 tstar ∧ 0 < slope g tstar s :=
        inter_mem self_mem_nhdsWithin (hslope.eventually (Ioi_mem_nhds hd))
      have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT htstar_pos]; infer_instance
      obtain ⟨s, hs, hsl⟩ := hnear.exists
      rw [slope_def_field, hg0, sub_zero] at hsl
      have hneg : g s / (s - tstar) < 0 := div_neg_of_pos_of_neg (hpos_g s hs) (sub_neg.mpr hs.2)
      linarith
    rcases hzero with h1z | h2z
    · have hw_eq : w tstar = (3 / 16) * u tstar := by dsimp [g₁] at h1z; linarith
      have hd_pos := hlow_edge (u tstar) hut_pos hut_bd; rw [← hw_eq] at hd_pos
      exact False.elim (hleft_contr h1z (hw_at.sub (hu_at.const_mul _)) hd_pos
        fun s hs ↦ (hpos_on s hs).1)
    · have hw_eq : w tstar = (5 / 16) * u tstar := by dsimp [g₂] at h2z; linarith
      have hd_pos := hup_edge (u tstar) hut_pos hut_bd; rw [← hw_eq] at hd_pos
      exact False.elim (hleft_contr h2z ((hu_at.const_mul _).sub hw_at) hd_pos
        fun s hs ↦ (hpos_on s hs).2)
  · push Not at hbad; obtain ⟨h1, h2⟩ := lt_min_iff.mp (hbad T ⟨hT, le_rfl⟩)
    have huT : 0 < u T := by dsimp [g₁, g₂] at h1 h2; linarith
    exact ⟨huT, by dsimp [g₁] at h1; linarith, by dsimp [g₂] at h2; linarith⟩

private lemma closedStrip_boundary_p0_not_lyapunovStable :
    ¬ IsLyapunovStable (stuartLandauCubicPlanarField 2 (3 / 2) (1 / 4)) (0, -1) := by
  intro hstab; let f := stuartLandauCubicPlanarField 2 (3 / 2) (1 / 4); let p₀ : ℝ × ℝ := (0, -1)
  obtain ⟨_, _, hu_drift⟩ := closedStrip_edge_and_drift
  obtain ⟨ρ, hρ, hρ_stab⟩ := hstab.2 (1 / 100) (by norm_num)
  let u₀ : ℝ := min (ρ / 2) (1 / 200)
  have hu₀_pos : 0 < u₀ := lt_min (half_pos hρ) (by norm_num)
  have hu₀_norm : ‖((u₀, -1 + u₀ / 4) : ℝ × ℝ) - p₀‖ < ρ := by
    rw [show ((u₀, -1 + u₀ / 4) : ℝ × ℝ) - p₀ = (u₀, u₀ / 4) from
      Prod.ext (by simp [p₀]) (by dsimp [p₀]; simp)]
    change max |u₀| |u₀ / 4| < ρ
    rw [abs_of_pos hu₀_pos, abs_of_pos (by positivity : 0 < u₀ / 4), max_eq_left (by linarith)]
    exact (min_le_left _ _).trans_lt (half_lt_self hρ)
  obtain ⟨x, hx_sol, _, _⟩ := existsUnique_globalForwardODESol_stuartLandauCubicPlanarField
    (by norm_num : (0 : ℝ) < 2) (3 / 2) (1 / 4) (u₀, -1 + u₀ / 4)
  have hx_bound : ∀ t ≥ (0 : ℝ), |((x t).1)| < 1 / 100 ∧ |((x t).2 + 1)| < 1 / 100 := by
    intro t ht
    have hlt := hρ_stab t ht x (hx_sol.apply_zero ▸ hx_sol.restrict_Icc ht)
      (by rwa [hx_sol.apply_zero]) t ⟨ht, le_rfl⟩
    change max |(x t).1 - 0| |(x t).2 - (-1)| < 1 / 100 at hlt
    rw [sub_zero, show (x t).2 - (-1) = (x t).2 + 1 by ring] at hlt
    exact ⟨(le_max_left _ _).trans_lt hlt, (le_max_right _ _).trans_lt hlt⟩
  have hwedge := closedStrip_wedge_invariant hu₀_pos hx_sol hx_bound
  let u : ℝ → ℝ := fun t ↦ (x t).1; let w : ℝ → ℝ := fun t ↦ (x t).2 + 1
  have hu_cont : ContinuousOn u (Ici 0) := continuous_fst.comp_continuousOn hx_sol.continuousOn
  have hu_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt u (f (u t, -1 + w t)).1 (Ici 0) t :=
    fun _ ht ↦ closedStrip_u_deriv hx_sol ht
  have hu_ge_u0 : ∀ t ≥ (0 : ℝ), u₀ ≤ u t := fun t ht ↦ by
    have hu_mono : MonotoneOn u (Icc 0 t) :=
      monotoneOn_Icc_of_hasDerivWithinAt_nonneg hu_cont hu_deriv fun s hs ↦ by
        obtain ⟨hus, hlo, hhi⟩ := hwedge s hs.1.le
        exact (by positivity : (0 : ℝ) ≤ (1 / 20) * u s ^ 2).trans
          (hu_drift (u s) (w s) hus (abs_lt.mp (hx_bound s hs.1.le).1).2.le hlo.le hhi.le)
    have hle := hu_mono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht; dsimp [u] at hle
    rwa [hx_sol.apply_zero] at hle
  let T_esc : ℝ := 1 / (5 * u₀ ^ 2); have hT_esc : 0 ≤ T_esc := by positivity
  have hlin_mono : MonotoneOn (fun t ↦ u t - (1 / 20) * u₀ ^ 2 * t) (Icc 0 T_esc) :=
    monotoneOn_Icc_of_hasDerivWithinAt_nonneg
      (hu_cont.sub (continuousOn_const.mul continuousOn_id))
      (fun s hs ↦ (hu_deriv s hs).sub
        (((hasDerivAt_id s).const_mul ((1 / 20) * u₀ ^ 2)).hasDerivWithinAt))
      (fun s hs ↦ by
        obtain ⟨hus, hlo, hhi⟩ := hwedge s hs.1.le
        have hu_ge := hu_ge_u0 s hs.1.le; have hsq : u₀ ^ 2 ≤ u s ^ 2 := by nlinarith
        have hge := hu_drift (u s) (w s) hus (abs_lt.mp (hx_bound s hs.1.le).1).2.le hlo.le hhi.le
        nlinarith)
  have hesc := hlin_mono ⟨le_rfl, hT_esc⟩ ⟨hT_esc, le_rfl⟩ hT_esc
  have h0 : u 0 - (1 / 20) * u₀ ^ 2 * 0 = u₀ := by dsimp [u]; rw [hx_sol.apply_zero]; ring
  have hmul : (1 / 20) * u₀ ^ 2 * T_esc = 1 / 100 := by
    dsimp [T_esc]; field_simp [hu₀_pos.ne']; ring
  linarith [hesc, h0, hmul, (abs_lt.mp (hx_bound T_esc hT_esc).1).2]

/-- Boundary saddle-node counterexample on the closed strip `|σ - γ (μ + ε)| ≤ λ √(μ / (μ + ε))`:
at `(μ, σ, ε, lam, γ) = (1, 3 / 4, 0, 1 / 2, 1 / 4)` and reduced `(μ̃, σ̃, γ) = (2, 3 / 2, 1 /
4)`, the boundary equality `|σ - γ (μ + ε)| = λ √(μ / (μ + ε))` and `|σ̃ - μ̃ γ| = 1` holds,
yet every equilibrium of `stuartLandauCubicPlanarField 2 (3/2) (1/4)` and
`stuartLandauCubicCoRotField 1 (3/4) 0 (1/2) (1/4)` fails Lyapunov stability. -/
theorem stuartLandauCubic_closedStrip_counterexample :
    |(3 / 4 : ℝ) - (1 / 4) * (1 + 0)| = (1 / 2) * Real.sqrt (1 / (1 + 0)) ∧
      |(3 / 2 : ℝ) - 2 * (1 / 4)| = 1 ∧
      (∀ p : ℝ × ℝ, stuartLandauCubicPlanarField 2 (3 / 2) (1 / 4) p = 0 →
        ¬ IsLyapunovStable (stuartLandauCubicPlanarField 2 (3 / 2) (1 / 4)) p) ∧
      (∀ u : ℂ, stuartLandauCubicCoRotField 1 (3 / 4) 0 (1 / 2) (1 / 4) u = 0 →
        ¬ IsLyapunovStable (stuartLandauCubicCoRotField 1 (3 / 4) 0 (1 / 2) (1 / 4)) u) := by
  have hred : ∀ p : ℝ × ℝ, stuartLandauCubicPlanarField 2 (3 / 2) (1 / 4) p = 0 →
      ¬ IsLyapunovStable (stuartLandauCubicPlanarField 2 (3 / 2) (1 / 4)) p := by
    intro p heq
    obtain ⟨hF, hp⟩ := (stuartLandauCubicPlanarField_eq_zero_iff 2 (3 / 2) (1 / 4) p).mp heq
    set x : ℝ := p.1 ^ 2 + p.2 ^ 2
    rcases mul_eq_zero.mp (by linear_combination 4 * hF : (x - 1) ^ 2 * (17 * x - 4) = 0) with
      hx1 | hx4
    · have hx : x = 1 := by linarith [eq_zero_of_pow_eq_zero hx1]
      rw [hx] at hp
      have hp0 : p = (0, -1) := by
        rw [hp]; ext <;>
          [simp [stuartLandauCubicEqParam_def]; (simp [stuartLandauCubicEqParam_def]; norm_num)]
      rw [hp0]; exact closedStrip_boundary_p0_not_lyapunovStable
    · have hx : x = 4 / 17 := by linarith
      refine not_isLyapunovStable_stuartLandauCubic_of_source heq ?_ ?_
      · rw [stuartLandauCubicJacobian_trace]; change 2 * 2 * (1 - 2 * x) > 0; rw [hx]; norm_num
      · rw [stuartLandauCubicJacobian_det]; change 2 ^ 2 * (1 - x) * (1 - 3 * x) +
          (3 / 2 - 2 * (1 / 4) * x) * (3 / 2 - 3 * 2 * (1 / 4) * x) > 0; rw [hx]; norm_num
  refine ⟨by norm_num, by norm_num, hred, fun u _ hstab ↦ ?_⟩
  have hequiv := isLyapunovStable_stuartLandauCubicCoRot_iff (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 + 0) (by norm_num : (0 : ℝ) < 1 / 2) (3 / 4) (1 / 4) u
  have hnorm : ((1 + 0 : ℝ) / (1 / 2)) * Real.sqrt ((1 + 0 : ℝ) / 1) = 2 := by norm_num
  have hsig : ((3 / 4 : ℝ) / (1 / 2)) * Real.sqrt ((1 + 0 : ℝ) / 1) = 3 / 2 := by norm_num
  have hroot : (Real.sqrt (1 + 0 : ℝ) : ℂ) * u = u := by norm_num
  rw [hnorm, hsig, hroot] at hequiv
  exact hred (u.re, u.im) (hequiv.mp hstab).apply_eq_zero (hequiv.mp hstab)

/-- Exact equivalence between the strip conditions in original parameters and reduced parameters
(`μ > 0`, `μ + ε > 0`, `lam > 0`). -/
theorem stuartLandauCubic_strip_redef_iff {μ ε lam : ℝ} (hμ : 0 < μ) (hsum : 0 < μ + ε)
    (hlam : 0 < lam) (σ γ : ℝ) :
    let muTilde : ℝ := ((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ)
    let sigmaTilde : ℝ := (σ / lam) * Real.sqrt ((μ + ε) / μ)
    (|σ - γ * (μ + ε)| < lam * Real.sqrt (μ / (μ + ε)) ↔ |sigmaTilde - muTilde * γ| < 1) ∧
    (|σ - γ * (μ + ε)| ≤ lam * Real.sqrt (μ / (μ + ε)) ↔ |sigmaTilde - muTilde * γ| ≤ 1) := by
  intro muTilde sigmaTilde
  let k : ℝ := lam * Real.sqrt (μ / (μ + ε))
  have hk : 0 < k := mul_pos hlam (Real.sqrt_pos.mpr (div_pos hμ hsum))
  have hid : sigmaTilde - muTilde * γ = (σ - γ * (μ + ε)) / k := by
    have hs1 : Real.sqrt (μ / (μ + ε)) = Real.sqrt μ / Real.sqrt (μ + ε) := Real.sqrt_div hμ.le _
    have hs2 : Real.sqrt ((μ + ε) / μ) = Real.sqrt (μ + ε) / Real.sqrt μ := Real.sqrt_div hsum.le _
    have hs_sum : Real.sqrt (μ + ε) ≠ 0 := (Real.sqrt_pos.mpr hsum).ne'
    have hs_mu : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
    dsimp [k, sigmaTilde, muTilde]; rw [hs1, hs2]; field_simp [hlam.ne', hs_sum, hs_mu]
  rw [hid, abs_div, abs_of_pos hk, div_lt_one hk, div_le_one hk]; exact ⟨Iff.rfl, Iff.rfl⟩

private lemma tripleRoot_forces_gamma_range {muTilde sigmaTilde γ xc : ℝ} (hmu : 0 < muTilde)
    (hxc : 1 < xc)
    (htrip : ∀ x : ℝ, x * (muTilde ^ 2 * (1 - x) ^ 2 + (sigmaTilde - muTilde * γ * x) ^ 2) - 1 =
      muTilde ^ 2 * (1 + γ ^ 2) * (x - xc) ^ 3) :
    1 / Real.sqrt 3 < |γ| ∧ |γ| < Real.sqrt 3 := by
  let a3 : ℝ := muTilde ^ 2 * (1 + γ ^ 2)
  have h0 := htrip 0; have h1 := htrip 1; have hm1 := htrip (-1)
  have ha2 : -2 * muTilde * (muTilde + γ * sigmaTilde) = -3 * a3 * xc := by
    dsimp [a3] at *; linear_combination (1 / 2 : ℝ) * (h1 + hm1 - 2 * h0)
  have ha1 : muTilde ^ 2 + sigmaTilde ^ 2 = 3 * a3 * xc ^ 2 := by
    dsimp [a3] at *; linear_combination (1 / 2 : ℝ) * (h1 - hm1)
  have hgs : γ * sigmaTilde = muTilde * ((3 / 2) * (1 + γ ^ 2) * xc - 1) :=
    mul_left_cancel₀ hmu.ne' (by dsimp [a3] at ha2; linear_combination -(1 / 2 : ℝ) * ha2)
  have hrel : muTilde ^ 2 * (1 + γ ^ 2) * ((3 * xc - 2) ^ 2 - 3 * γ ^ 2 * xc ^ 2) = 0 := by
    have hmul_g := congrArg (γ ^ 2 * ·) ha1; dsimp [a3] at hmul_g
    linear_combination 4 * hmul_g - 4 * congrArg (· ^ 2) hgs
  have hsq_eq : (3 * xc - 2) ^ 2 = 3 * γ ^ 2 * xc ^ 2 := by
    have h0' := (mul_eq_zero.mp hrel).resolve_left (by positivity); linarith
  have hlo : xc < 3 * xc - 2 := by linarith
  have hhi : 3 * xc - 2 < 3 * xc := by linarith
  have hlo_sq : xc ^ 2 < 3 * γ ^ 2 * xc ^ 2 := by rw [← hsq_eq]; nlinarith
  have hhi_sq : 3 * γ ^ 2 * xc ^ 2 < 9 * xc ^ 2 := by rw [← hsq_eq]; nlinarith
  have hxc_sq : 0 < xc ^ 2 := sq_pos_of_pos (by linarith)
  have hg1 : 1 < 3 * γ ^ 2 := by nlinarith
  have hg2 : 3 * γ ^ 2 < 9 := by nlinarith
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨lt_of_pow_lt_pow_left₀ 2 (abs_nonneg γ) ?_,
    lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_pos.mpr (by norm_num)).le ?_⟩
  · rw [div_pow, one_pow, hs3, sq_abs]; linarith
  · rw [hs3, sq_abs]; linarith

/-- Sharp open-strip theorem: for `0 < μ̃` and `|σ̃ - μ̃ γ| < 1`, there exists an equilibrium `p`
with `1 < p.1 ^ 2 + p.2 ^ 2` (`tr J < 0`) and `0 ≤ det J`; moreover, `0 < det J` (giving an
`IsLocallyAsymptoticallyStable` equilibrium with `1 < |v|^2`) holds unless the cubic `x *
(μ̃^2 (1 - x)^2 + (σ̃ - μ̃ γ x)^2) - 1` has a triple root `x_c > 1`, in which case `1 / √3 <
|γ| < √3`. -/
theorem stuartLandauCubic_openStrip_eq_and_tripleRoot {muTilde : ℝ} (hmu : 0 < muTilde)
    {sigmaTilde γ : ℝ} (hstrip : |sigmaTilde - muTilde * γ| < 1) :
    (∃ p : ℝ × ℝ, stuartLandauCubicPlanarField muTilde sigmaTilde γ p = 0 ∧
      1 < p.1 ^ 2 + p.2 ^ 2 ∧
      (stuartLandauCubicJacobian muTilde sigmaTilde γ p.1 p.2).trace < 0 ∧
      0 ≤ (stuartLandauCubicJacobian muTilde sigmaTilde γ p.1 p.2).det) ∧
    ((∃ p : ℝ × ℝ, stuartLandauCubicPlanarField muTilde sigmaTilde γ p = 0 ∧
        1 < p.1 ^ 2 + p.2 ^ 2 ∧
        (stuartLandauCubicJacobian muTilde sigmaTilde γ p.1 p.2).trace < 0 ∧
        0 < (stuartLandauCubicJacobian muTilde sigmaTilde γ p.1 p.2).det ∧
        IsLocallyAsymptoticallyStable (stuartLandauCubicPlanarField muTilde sigmaTilde γ) p) ∨
      (∃ xc : ℝ, 1 < xc ∧
        (∀ x : ℝ, x * (muTilde ^ 2 * (1 - x) ^ 2 + (sigmaTilde - muTilde * γ * x) ^ 2) - 1 =
          muTilde ^ 2 * (1 + γ ^ 2) * (x - xc) ^ 3) ∧
        1 / Real.sqrt 3 < |γ| ∧ |γ| < Real.sqrt 3)) := by
  let P : ℝ → ℝ := fun x ↦
    x * (muTilde ^ 2 * (1 - x) ^ 2 + (sigmaTilde - muTilde * γ * x) ^ 2) - 1
  let D : ℝ → ℝ := fun x ↦
    muTilde ^ 2 * (1 - x) * (1 - 3 * x) +
      (sigmaTilde - muTilde * γ * x) * (sigmaTilde - 3 * muTilde * γ * x)
  have hP1 : P 1 < 0 := by
    have := sq_lt_sq' (by linarith [(abs_lt.mp hstrip).1]) (abs_lt.mp hstrip).2
    dsimp [P]; linarith [show (sigmaTilde - muTilde * γ) ^ 2 < 1 by simpa using this]
  let X : ℝ := 2 + 1 / muTilde
  have hX_gt1 : 1 ≤ X := by dsimp [X]; linarith [div_pos one_pos hmu]
  have hPX : 0 < P X := by
    have hsq : 1 ≤ muTilde ^ 2 * (1 - X) ^ 2 := by
      have : muTilde ^ 2 * (1 - X) ^ 2 = (muTilde + 1) ^ 2 := by
        dsimp [X]; field_simp [hmu.ne']; ring
      nlinarith
    have hX2 : 2 ≤ X := by dsimp [X]; linarith [div_pos one_pos hmu]
    dsimp [P]; nlinarith [sq_nonneg (sigmaTilde - muTilde * γ * X)]
  have hP_cont : ContinuousOn P (Icc 1 X) :=
    ((continuous_id.mul ((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).add
      ((continuous_const.sub (continuous_const.mul continuous_id)).pow 2))).sub
      continuous_const).continuousOn
  obtain ⟨x₁, hx₁_mem, hx₁_eq⟩ := intermediate_value_Icc hX_gt1 hP_cont ⟨hP1.le, hPX.le⟩
  have hx₁_gt1 : 1 < x₁ := lt_of_le_of_ne hx₁_mem.1 fun h1 ↦ by rw [← h1] at hx₁_eq; linarith
  let a3 : ℝ := muTilde ^ 2 * (1 + γ ^ 2)
  let a2 : ℝ := -2 * muTilde * (muTilde + γ * sigmaTilde)
  let a1 : ℝ := muTilde ^ 2 + sigmaTilde ^ 2
  have ha3 : 0 < a3 := by positivity
  have hP_poly : ∀ x : ℝ, P x = a3 * x ^ 3 + a2 * x ^ 2 + a1 * x - 1 := fun x ↦ by
    dsimp [P, a3, a2, a1]; ring
  let b : ℝ := a2 + a3 * x₁; let c : ℝ := a1 + b * x₁
  have hfac : ∀ x : ℝ, P x = (x - x₁) * (a3 * x ^ 2 + b * x + c) := fun x ↦ by
    have hx₁_poly : a3 * x₁ ^ 3 + a2 * x₁ ^ 2 + a1 * x₁ = 1 := by linarith [hP_poly x₁, hx₁_eq]
    rw [hP_poly]; dsimp [b, c]; linear_combination hx₁_poly
  have hD_fac : ∀ x : ℝ, D x = (a3 * x ^ 2 + b * x + c) + (x - x₁) * (2 * a3 * x + b) := fun x ↦ by
    have hid1 : D x = 3 * a3 * x ^ 2 + 2 * a2 * x + a1 := by dsimp [D, a3, a2, a1]; ring
    rw [hid1]; dsimp [b, c]; ring
  have hmk_eq : ∀ x : ℝ, 1 < x → P x = 0 →
      (let p := stuartLandauCubicEqParam muTilde sigmaTilde γ x
       stuartLandauCubicPlanarField muTilde sigmaTilde γ p = 0 ∧ 1 < p.1 ^ 2 + p.2 ^ 2 ∧
         (stuartLandauCubicJacobian muTilde sigmaTilde γ p.1 p.2).trace < 0 ∧
         (stuartLandauCubicJacobian muTilde sigmaTilde γ p.1 p.2).det = D x) := by
    intro x hx hPx
    have hx_eq : x * (muTilde ^ 2 * (1 - x) ^ 2 + (sigmaTilde - muTilde * γ * x) ^ 2) = 1 := by
      dsimp [P] at hPx; linarith
    obtain ⟨hp, hnorm⟩ := stuartLandauCubicEqParam_is_eq_of_ellipse hx_eq
    refine ⟨hp, by rwa [hnorm], ?_, ?_⟩
    · rw [stuartLandauCubicJacobian_trace, hnorm]; nlinarith
    · rw [stuartLandauCubicJacobian_det, hnorm]
  have hbranch : (∃ x : ℝ, 1 < x ∧ P x = 0 ∧ 0 < D x) ∨
      ((∀ x : ℝ, P x = a3 * (x - x₁) ^ 3) ∧ D x₁ = 0) := by
    set R₁ := a3 * x₁ ^ 2 + b * x₁ + c
    rcases lt_trichotomy R₁ 0 with hneg | hzero | hpos
    · left
      have hdisc : 0 < b ^ 2 - 4 * a3 * c := by
        have hcomp : b ^ 2 - 4 * a3 * c = (2 * a3 * x₁ + b) ^ 2 - 4 * a3 * R₁ := by
          dsimp [R₁]; ring
        rw [hcomp]; nlinarith [sq_nonneg (2 * a3 * x₁ + b)]
      let s : ℝ := Real.sqrt (b ^ 2 - 4 * a3 * c); have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
      have hs_sq : s ^ 2 = b ^ 2 - 4 * a3 * c := Real.sq_sqrt hdisc.le
      let x₂ : ℝ := (-b + s) / (2 * a3)
      have hlin_lt : 2 * a3 * x₁ + b < s := by
        have hR₁_neg : a3 * x₁ ^ 2 + b * x₁ + c < 0 := hneg
        exact lt_of_abs_lt ((sq_lt_sq.mp (by rw [hs_sq]; nlinarith)).trans_eq (abs_of_pos hs_pos))
      have hx₁_lt_x₂ : x₁ < x₂ := by
        dsimp [x₂]; rw [lt_div_iff₀ (by positivity : 0 < 2 * a3)]; linarith
      have hRx₂ : a3 * x₂ ^ 2 + b * x₂ + c = 0 := by
        dsimp [x₂]; field_simp [ha3.ne']; linear_combination hs_sq
      refine ⟨x₂, hx₁_gt1.trans hx₁_lt_x₂, by rw [hfac, hRx₂, mul_zero], ?_⟩
      rw [hD_fac, hRx₂, zero_add,
        show 2 * a3 * x₂ + b = s by dsimp [x₂]; field_simp [ha3.ne']; ring]
      exact mul_pos (sub_pos.mpr hx₁_lt_x₂) hs_pos
    · let r : ℝ := -b / a3 - x₁
      have hR_fac : ∀ x : ℝ, a3 * x ^ 2 + b * x + c = a3 * (x - x₁) * (x - r) := fun x ↦ by
        have hc_eq : c = -(a3 * x₁ ^ 2 + b * x₁) := by dsimp [R₁] at hzero; linarith
        rw [hc_eq]; dsimp [r]; field_simp [ha3.ne']; ring
      by_cases hrx : r = x₁
      · right; refine ⟨fun x ↦ by rw [hfac, hR_fac, hrx]; ring, ?_⟩
        rw [hD_fac x₁, sub_self, zero_mul, add_zero]; exact hzero
      · left
        have hPr : P r = 0 := by rw [hfac, hR_fac]; ring
        have hP1_fac : P 1 = a3 * (1 - x₁) ^ 2 * (1 - r) := by rw [hfac, hR_fac]; ring
        have hr_gt1 : 1 < r := by
          have h1x_pos : 0 < (1 - x₁) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx₁_gt1.ne)
          nlinarith [mul_pos ha3 h1x_pos]
        refine ⟨r, hr_gt1, hPr, ?_⟩
        have hder : D r = a3 * (r - x₁) ^ 2 := by
          have hD_pol : D r = a3 * (r - x₁) * (r - r) + (r - x₁) * (2 * a3 * r + b) := by
            simpa [hR_fac r] using hD_fac r
          have hb_eq : b = -a3 * (r + x₁) := by dsimp [r]; field_simp [ha3.ne']; ring
          rw [hD_pol, hb_eq]; ring
        rw [hder]; exact mul_pos ha3 (sq_pos_of_ne_zero (sub_ne_zero.mpr hrx))
    · left; refine ⟨x₁, hx₁_gt1, hx₁_eq, ?_⟩
      rw [hD_fac, sub_self, zero_mul, add_zero]; exact hpos
  rcases hbranch with ⟨x, hx1, hPx, hDx⟩ | ⟨htrip, hDx1⟩
  · obtain ⟨hp, hnorm, htr, hdet⟩ := hmk_eq x hx1 hPx
    have hdet_pos : 0 < (stuartLandauCubicJacobian muTilde sigmaTilde γ
        (stuartLandauCubicEqParam muTilde sigmaTilde γ x).1
        (stuartLandauCubicEqParam muTilde sigmaTilde γ x).2).det := by rwa [hdet]
    exact ⟨⟨_, hp, hnorm, htr, hdet_pos.le⟩, Or.inl ⟨_, hp, hnorm, htr, hdet_pos,
      isLocallyAsymptoticallyStable_stuartLandauCubic_of_det_pos_trace_neg hp hdet_pos htr⟩⟩
  · obtain ⟨hp, hnorm, htr, hdet⟩ := hmk_eq x₁ hx₁_gt1 hx₁_eq
    have hdet0 : 0 ≤ (stuartLandauCubicJacobian muTilde sigmaTilde γ
        (stuartLandauCubicEqParam muTilde sigmaTilde γ x₁).1
        (stuartLandauCubicEqParam muTilde sigmaTilde γ x₁).2).det := by rw [hdet, hDx1]
    obtain ⟨hg_lo, hg_hi⟩ := tripleRoot_forces_gamma_range hmu hx₁_gt1 htrip
    exact ⟨⟨_, hp, hnorm, htr, hdet0⟩, Or.inr ⟨x₁, hx₁_gt1, htrip, hg_lo, hg_hi⟩⟩

/-- Whenever `|γ| ≤ 1 / √3` or `√3 ≤ |γ|`, every point in the open strip `0 < μ̃`, `|σ̃ - μ̃ γ| <
1` admits an `IsLocallyAsymptoticallyStable` equilibrium with `1 < |v|^2`. -/
theorem stuartLandauCubic_openStrip_las_of_gamma {muTilde : ℝ} (hmu : 0 < muTilde)
    {sigmaTilde γ : ℝ} (hstrip : |sigmaTilde - muTilde * γ| < 1)
    (hγ : |γ| ≤ 1 / Real.sqrt 3 ∨ Real.sqrt 3 ≤ |γ|) :
    ∃ p : ℝ × ℝ, stuartLandauCubicPlanarField muTilde sigmaTilde γ p = 0 ∧
      1 < p.1 ^ 2 + p.2 ^ 2 ∧
      IsLocallyAsymptoticallyStable (stuartLandauCubicPlanarField muTilde sigmaTilde γ) p := by
  rcases (stuartLandauCubic_openStrip_eq_and_tripleRoot hmu hstrip).2 with
    ⟨p, hp, hnorm, _, _, hlas⟩ | ⟨_, _, _, hg_lo, hg_hi⟩
  · exact ⟨p, hp, hnorm, hlas⟩
  · rcases hγ with hle | hge <;> linarith

/-- Original-parameter version of `stuartLandauCubic_openStrip_las_of_gamma`: for `0 < μ`, `0 < μ
+ ε`, `0 < lam`, `|σ - γ (μ + ε)| < lam √(μ / (μ + ε))`, and `|γ| ≤ 1 / √3 ∨ √3 ≤ |γ|`, there
exists an `IsLocallyAsymptoticallyStable` equilibrium `u : ℂ` of `stuartLandauCubicCoRotField
μ σ ε lam γ` with `μ + ε < ‖u‖ ^ 2`. -/
theorem stuartLandauCubicCoRot_openStrip_las_of_gamma {μ ε lam : ℝ} (hμ : 0 < μ)
    (hsum : 0 < μ + ε) (hlam : 0 < lam) {σ γ : ℝ}
    (hstrip : |σ - γ * (μ + ε)| < lam * Real.sqrt (μ / (μ + ε)))
    (hγ : |γ| ≤ 1 / Real.sqrt 3 ∨ Real.sqrt 3 ≤ |γ|) :
    ∃ u : ℂ, stuartLandauCubicCoRotField μ σ ε lam γ u = 0 ∧
      μ + ε < ‖u‖ ^ 2 ∧
      IsLocallyAsymptoticallyStable (stuartLandauCubicCoRotField μ σ ε lam γ) u := by
  let muTilde : ℝ := ((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ)
  let sigmaTilde : ℝ := (σ / lam) * Real.sqrt ((μ + ε) / μ)
  have hmuTilde : 0 < muTilde := mul_pos (div_pos hsum hlam) (Real.sqrt_pos.mpr (div_pos hsum hμ))
  obtain ⟨p, _, hnorm, hlas⟩ := stuartLandauCubic_openStrip_las_of_gamma hmuTilde
    ((stuartLandauCubic_strip_redef_iff hμ hsum hlam σ γ).1.mp hstrip) hγ
  let v : ℂ := ⟨p.1, p.2⟩; let u : ℂ := (Real.sqrt (μ + ε) : ℂ) * v
  have hlas_u := (isLocallyAsymptoticallyStable_stuartLandauCubicCoRot_iff hμ hsum hlam σ γ v).mpr
    hlas
  have hu_norm : μ + ε < ‖u‖ ^ 2 := by
    have hv_norm : ‖v‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [v]; ring
    rw [show u = (Real.sqrt (μ + ε) : ℂ) * v from rfl, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hsum.le, hv_norm]
    nlinarith
  exact ⟨u, hlas_u.apply_eq_zero, hu_norm, hlas_u⟩

/-- Explicit open-strip cusp point witness at `γ = 1`: with `x_c = 1 + 1 / √3`, `μ̃ = √(3 √3 / (2
(1 + √3)^3))`, and `σ̃ = (2 + √3) μ̃`, we have `0 < μ̃` and `|σ̃ - μ̃| < 1` inside the open
strip, `1 < x_c`, and a unique equilibrium `p` satisfying `p.1 ^ 2 + p.2 ^ 2 = x_c`, `tr J(p)
< 0`, and `det J(p) = 0`. -/
theorem stuartLandauCubic_openStrip_cusp_witness :
    let xc : ℝ := 1 + 1 / Real.sqrt 3
    let muTilde : ℝ := Real.sqrt (3 * Real.sqrt 3 / (2 * (1 + Real.sqrt 3) ^ 3))
    let sigmaTilde : ℝ := (2 + Real.sqrt 3) * muTilde
    0 < muTilde ∧ |sigmaTilde - muTilde * 1| < 1 ∧ 1 < xc ∧
      ∃! p : ℝ × ℝ, stuartLandauCubicPlanarField muTilde sigmaTilde 1 p = 0 ∧
        p.1 ^ 2 + p.2 ^ 2 = xc ∧
        (stuartLandauCubicJacobian muTilde sigmaTilde 1 p.1 p.2).trace < 0 ∧
        (stuartLandauCubicJacobian muTilde sigmaTilde 1 p.1 p.2).det = 0 := by
  intro xc muTilde sigmaTilde
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1s_pos : 0 < 1 + Real.sqrt 3 := by positivity
  have hmu_sq : muTilde ^ 2 = 3 * Real.sqrt 3 / (2 * (1 + Real.sqrt 3) ^ 3) :=
    Real.sq_sqrt (by positivity)
  have hmu_pos : 0 < muTilde := Real.sqrt_pos.mpr (by positivity)
  have hxc_gt1 : 1 < xc := by dsimp [xc]; linarith [div_pos one_pos hs3_pos]
  have hstrip : |sigmaTilde - muTilde * 1| < 1 := by
    have hdiff : sigmaTilde - muTilde * 1 = (1 + Real.sqrt 3) * muTilde := by
      dsimp [sigmaTilde]; ring
    have hsq_lt : (sigmaTilde - muTilde * 1) ^ 2 < 1 := by
      rw [hdiff, mul_pow, hmu_sq]
      have hs3_lt2 : Real.sqrt 3 < 2 := by nlinarith [hs3_sq, hs3_pos]
      have heq : (1 + Real.sqrt 3) ^ 2 * (3 * Real.sqrt 3 / (2 * (1 + Real.sqrt 3) ^ 3)) =
          (3 * Real.sqrt 3) / (2 * (1 + Real.sqrt 3)) := by field_simp [h1s_pos.ne']
      rw [heq, div_lt_one (by positivity)]; linarith
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have hxc_eq : xc = (1 + Real.sqrt 3) / Real.sqrt 3 := by
    dsimp [xc]; field_simp [hs3_pos.ne']; ring
  have hpoly : ∀ x : ℝ,
      x * (muTilde ^ 2 * (1 - x) ^ 2 + (sigmaTilde - muTilde * 1 * x) ^ 2) - 1 =
        2 * muTilde ^ 2 * (x - xc) ^ 3 := fun x ↦ by
    have hmu_den : 2 * muTilde ^ 2 * (1 + Real.sqrt 3) ^ 3 = 3 * Real.sqrt 3 := by
      rw [hmu_sq]; field_simp [h1s_pos.ne']
    have hs3_3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hs3_sq]
    rw [show sigmaTilde = (2 + Real.sqrt 3) * muTilde from rfl, hxc_eq]; field_simp [hs3_pos.ne']
    have hS : (1 - x) ^ 2 + (2 + Real.sqrt 3 - x) ^ 2 =
        2 * x ^ 2 - 2 * (3 + Real.sqrt 3) * x + (8 + 4 * Real.sqrt 3) := by
      linear_combination hs3_sq
    have hpow3 : (x * Real.sqrt 3 - (1 + Real.sqrt 3)) ^ 3 = (3 * Real.sqrt 3) * x ^ 3 -
        9 * (1 + Real.sqrt 3) * x ^ 2 + 3 * Real.sqrt 3 * (4 + 2 * Real.sqrt 3) * x -
        (1 + Real.sqrt 3) ^ 3 := by
      linear_combination x ^ 3 * hs3_3 - 3 * x ^ 2 * (1 + Real.sqrt 3) * hs3_sq +
        3 * x * Real.sqrt 3 * hs3_sq
    have hquad : 2 * ((3 * Real.sqrt 3) * x ^ 3 - 9 * (1 + Real.sqrt 3) * x ^ 2 +
          3 * Real.sqrt 3 * (4 + 2 * Real.sqrt 3) * x) = (3 * Real.sqrt 3) * (x *
        (2 * x ^ 2 - 2 * (3 + Real.sqrt 3) * x + (8 + 4 * Real.sqrt 3))) := by
      linear_combination 6 * x ^ 2 * hs3_sq
    calc Real.sqrt 3 ^ 3 * (x * muTilde ^ 2 * ((1 - x) ^ 2 + (2 + Real.sqrt 3 - x) ^ 2) - 1)
        = (3 * Real.sqrt 3) * (x * muTilde ^ 2 *
            (2 * x ^ 2 - 2 * (3 + Real.sqrt 3) * x + (8 + 4 * Real.sqrt 3))) -
            (3 * Real.sqrt 3) := by rw [hs3_3, hS]; ring
      _ = 2 * muTilde ^ 2 * ((3 * Real.sqrt 3) * x ^ 3 - 9 * (1 + Real.sqrt 3) * x ^ 2 +
            3 * Real.sqrt 3 * (4 + 2 * Real.sqrt 3) * x - (1 + Real.sqrt 3) ^ 3) := by
          linear_combination -muTilde ^ 2 * hquad + hmu_den
      _ = muTilde ^ 2 * 2 * (x * Real.sqrt 3 - (1 + Real.sqrt 3)) ^ 3 := by rw [← hpow3]; ring
  let p₀ := stuartLandauCubicEqParam muTilde sigmaTilde 1 xc
  have hp₀_eq := stuartLandauCubicEqParam_is_eq_of_ellipse (by
    linarith [hpoly xc, show (xc - xc) ^ 3 = 0 by ring] :
    xc * (muTilde ^ 2 * (1 - xc) ^ 2 + (sigmaTilde - muTilde * 1 * xc) ^ 2) = 1)
  have htr₀ : (stuartLandauCubicJacobian muTilde sigmaTilde 1 p₀.1 p₀.2).trace < 0 := by
    rw [stuartLandauCubicJacobian_trace, hp₀_eq.2]; nlinarith
  have hdet₀ : (stuartLandauCubicJacobian muTilde sigmaTilde 1 p₀.1 p₀.2).det = 0 := by
    rw [stuartLandauCubicJacobian_det, hp₀_eq.2]
    have hderiv_poly := hasDerivAt_stuartLandauCubic_radialPoly muTilde sigmaTilde 1 xc
    have hderiv_cub : HasDerivAt (fun x : ℝ ↦ 2 * muTilde ^ 2 * (x - xc) ^ 3 + 1) 0 xc := by
      have hd := ((((hasDerivAt_id xc).sub_const xc).pow 3).const_mul (2 * muTilde ^ 2)).add_const 1
      refine hd.congr_deriv ?_; simp
    rw [show (fun x ↦ x * (muTilde ^ 2 * (1 - x) ^ 2 + (sigmaTilde - muTilde * 1 * x) ^ 2)) =
        fun x ↦ 2 * muTilde ^ 2 * (x - xc) ^ 3 + 1 from funext fun x ↦ by
        linarith [hpoly x]] at hderiv_poly
    exact hderiv_poly.unique hderiv_cub
  refine ⟨hmu_pos, hstrip, hxc_gt1, p₀, ⟨hp₀_eq.1, hp₀_eq.2, htr₀, hdet₀⟩, ?_⟩
  rintro p ⟨hp_eq, _, _, _⟩
  obtain ⟨hF, hp_param⟩ :=
    (stuartLandauCubicPlanarField_eq_zero_iff muTilde sigmaTilde 1 p).mp hp_eq
  have hcub : 2 * muTilde ^ 2 * (p.1 ^ 2 + p.2 ^ 2 - xc) ^ 3 = 0 := by
    linarith [hpoly (p.1 ^ 2 + p.2 ^ 2), hF]
  have hx_eq : p.1 ^ 2 + p.2 ^ 2 = xc := by
    linarith [eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hcub).resolve_left (by positivity))]
  rwa [hx_eq] at hp_param

end StuartLandauCubicPhaseLockedStrip

end Papers.arxiv_2602_12434

end
