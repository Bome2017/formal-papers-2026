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

public import Papers.arxiv_2603_13104.LRSBackwardMiddle

import PaperLib.Analysis.ODE.TwoSidedLimit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Sub-Quarter (`v ∈ (0, 1 / 4)`) `Q₁`-Basin Entry on `LRS1Set5`

Backward-time convergence to `Q₁ = (1, 0, 0)` (with `N₂, N₃ → +∞` and `α(γ) = ∅`) inside the
sub-quarter invariant basin `0 < Σ₊ < 1 / (4 v)` with `U < (1 / (4 v))² - 1`, and open-basin
neighborhood entry for every `Σ₊₀ ∈ [-1, 1 / (4 v))` and `N₁₀` sufficiently close to
`lrs1MinN1 Σ₊₀`, under standard Lean axioms (`main.tex`).

## Main declarations

* `lrs1Set5_backward_subQuarter_Q1_of_U_lt`
* `lrs1Set5_backward_subQuarter_Q1_of_small_w`

## Source correspondence

* `main.tex`: `\label{LRS1IXdef}`,
  `\label{lem:LRS3d}` (repaired sub-quarter `Q₁`-basin).
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2603_13104

section SubQuarterQ1Basin

private lemma exp_ge_of_hasDerivAt_ge_mul_Ico {u u' : ℝ → ℝ} {I : Set ℝ} {a c : ℝ}
    (ha : a ∈ I) (hI_ord : I.OrdConnected) (hd : ∀ s ∈ I, HasDerivAt u (u' s) s)
    (hge : ∀ s ∈ I, a ≤ s → c * u s ≤ u' s) :
    ∀ s ∈ I, a ≤ s → u a * Real.exp (c * (s - a)) ≤ u s := by
  have h := exp_le_of_hasDerivAt_le_mul_Ico (u := fun s ↦ -u s) (u' := fun s ↦ -u' s) (c := c)
    ha hI_ord (fun s hs ↦ (hd s hs).neg) (fun s hs has ↦ by linarith [hge s hs has])
  exact fun s hs has ↦ by linarith [h s hs has]

/-- **Sub-quarter `Q₁`-basin trapping theorem**: for `v ∈ (0, 1 / 4)`, if a maximal `LRS1Set5`
solution `γ` enters `{0 < Σ₊ < 1 / (4 v) ∧ U < (1 / (4 v))² - 1}` at `t₁ ≤ t₀`, then `γ` exists
for all backward time (`I = univ`), converges to `(Σ₊, N₁) → (1, 0)` while `N₂, N₃ → +∞`, and
has `α(γ) = ∅`. -/
theorem lrs1Set5_backward_subQuarter_Q1_of_U_lt {v : ℝ} (hv : v ∈ Ioo 0 (1 / 4))
    {t₀ t₁ : ℝ} {I : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hI_ord : I.OrdConnected) (ht₁_le : t₁ ≤ t₀) (ht₁I : t₁ ∈ I)
    (hI_form : I = univ ∨ ∃ T_min < t₀, I = Ioi T_min)
    (hγ_prop : ∀ t ∈ I, γ t ∈ LRS1Set5 ∧ HasDerivAt γ (bianchi5VF v (γ t)) t)
    (hescape : I ≠ univ → ∀ T_min < t₀, I = Ioi T_min →
      ∀ K : Set (EuclideanSpace ℝ (Fin 5)), IsCompact K → ∀ᶠ t in 𝓝[>] T_min, γ t ∉ K)
    (h0_lt : 0 < γ t₁ 0) (hlt_M : γ t₁ 0 < 1 / (4 * v))
    (hU_lt : lrsInvariant (γ t₁) < (1 / (4 * v)) ^ 2 - 1) :
    I = univ ∧
      Tendsto (fun t ↦ γ t 0) atBot (𝓝 1) ∧
      Tendsto (fun t ↦ γ t 2) atBot (𝓝 0) ∧
      Tendsto (fun t ↦ γ t 3) atBot atTop ∧
      Tendsto (fun t ↦ γ t 4) atBot atTop ∧
      ODE.alphaLimitSet γ = ∅ := by
  have hv01 : v ∈ Ioo 0 1 := ⟨hv.1, by linarith [hv.2]⟩
  let M : ℝ := 1 / (4 * v)
  have h4vM : 4 * v * M = 1 := mul_one_div_cancel (by linarith [hv.1])
  have h1_lt_M : 1 < M := one_lt_one_div (by linarith [hv.1]) (by linarith [hv.2])
  let Ustar : ℝ := M ^ 2 - 1
  have hUstar_pos : 0 < Ustar := by dsimp [Ustar]; nlinarith
  let I_s : Set ℝ := {s : ℝ | 0 ≤ s ∧ t₀ - s ∈ I}
  have hI_s_ord : I_s.OrdConnected := ⟨fun a ha b hb _ hc ↦
    ⟨ha.1.trans hc.1, hI_ord.out hb.2 ha.2 ⟨by linarith [hc.2], by linarith [hc.1]⟩⟩⟩
  have hI_s_conv : Convex ℝ I_s := hI_s_ord.convex
  let s₁ : ℝ := t₀ - t₁
  have hs₁_mem : s₁ ∈ I_s := ⟨sub_nonneg.mpr ht₁_le, by simpa [s₁] using ht₁I⟩
  let u : ℝ → ℝ := fun s ↦ γ (t₀ - s) 0
  let w : ℝ → ℝ := fun s ↦ γ (t₀ - s) 2
  let z : ℝ → ℝ := fun s ↦ γ (t₀ - s) 3
  let U : ℝ → ℝ := fun s ↦ lrsInvariant (γ (t₀ - s))
  let u' : ℝ → ℝ := fun s ↦ (u s ^ 2 - 1) * (4 * v * u s - 1) + 3 * w s ^ 2
  let w' : ℝ → ℝ := fun s ↦ 4 * (v * u s - 1) * u s * w s
  let z' : ℝ → ℝ := fun s ↦ 2 * (2 * v * u s + 1) * u s * z s
  let U' : ℝ → ℝ := fun s ↦ 2 * u s * (4 * v * u s - 1) * U s
  have hd_s : ∀ s ∈ I_s, HasDerivAt u (u' s) s ∧ HasDerivAt w (w' s) s ∧
      HasDerivAt z (z' s) s ∧ HasDerivAt U (U' s) s := fun s hs ↦ by
    obtain ⟨hmem, hd⟩ := hγ_prop (t₀ - s) hs.2
    exact rev_coords_hasDerivAt hmem hd
  have hu₁_pos : 0 < u s₁ := by simpa [u, s₁] using h0_lt
  have hu₁_lt : u s₁ < M := by simpa [u, s₁, M] using hlt_M
  have hU₁_lt : U s₁ < Ustar := by simpa [U, s₁, Ustar, M] using hU_lt
  have h_u_stay : ∀ s ∈ I_s, s₁ ≤ s → 0 < u s ∧ u s < M := by
    intro sbad hsbad hle_bad
    by_contra hnot
    have hnot' : u sbad ≤ 0 ∨ M ≤ u sbad := Or.imp not_lt.mp not_lt.mp (not_and_or.mp hnot)
    have hsub : Icc s₁ sbad ⊆ I_s := hI_s_ord.out hs₁_mem hsbad
    have hu_cont : ContinuousOn u (Icc s₁ sbad) := fun τ hτ ↦
      (hd_s τ (hsub hτ)).1.continuousAt.continuousWithinAt
    let K : Set ℝ := {τ ∈ Icc s₁ sbad | u τ ≤ 0 ∨ M ≤ u τ}
    have hK_closed : IsClosed K :=
      hu_cont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic.union isClosed_Ici)
    have hK_bdd : BddBelow K := ⟨s₁, fun _ h ↦ h.1.1⟩
    let sstar : ℝ := sInf K
    have hs_mem : sstar ∈ K := hK_closed.csInf_mem ⟨sbad, ⟨hle_bad, le_rfl⟩, hnot'⟩ hK_bdd
    have hs_pos : s₁ < sstar := lt_of_le_of_ne hs_mem.1.1 fun h ↦ by
      rcases hs_mem.2 with h1 | h1 <;> linarith [h ▸ h1]
    have h_band : ∀ τ ∈ Ico s₁ sstar, 0 < u τ ∧ u τ < M := fun τ hτ ↦ by
      by_contra hbad
      have hbad' : u τ ≤ 0 ∨ M ≤ u τ := Or.imp not_lt.mp not_lt.mp (not_and_or.mp hbad)
      have hτK : τ ∈ K := ⟨⟨hτ.1, hτ.2.le.trans hs_mem.1.2⟩, hbad'⟩
      linarith [csInf_le hK_bdd hτK, hτ.2]
    have h_band_cc : ∀ τ ∈ Icc s₁ sstar, 0 ≤ u τ ∧ u τ ≤ M := fun τ hτ ↦ by
      rcases hτ.2.lt_or_eq with hlt | rfl
      · have hb := h_band τ ⟨hτ.1, hlt⟩
        exact ⟨hb.1.le, hb.2.le⟩
      · have hlim : Tendsto u (𝓝[<] sstar) (𝓝 (u sstar)) :=
          (hd_s sstar (hsub hs_mem.1)).1.continuousAt.continuousWithinAt
        have h0_le : 0 ≤ u sstar := ge_of_tendsto hlim
          (mem_of_superset (Ioo_mem_nhdsLT hs_pos) fun τ hτ ↦ (h_band τ ⟨hτ.1.le, hτ.2⟩).1.le)
        have hM_ge : u sstar ≤ M := le_of_tendsto hlim
          (mem_of_superset (Ioo_mem_nhdsLT hs_pos) fun τ hτ ↦ (h_band τ ⟨hτ.1.le, hτ.2⟩).2.le)
        exact ⟨h0_le, hM_ge⟩
    have hU_anti : AntitoneOn U (Icc s₁ sstar) := by
      have hsub_star : Icc s₁ sstar ⊆ I_s := fun τ hτ ↦ hsub ⟨hτ.1, hτ.2.trans hs_mem.1.2⟩
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s₁ sstar)
        (fun τ hτ ↦ (hd_s τ (hsub_star hτ)).2.2.2.continuousAt.continuousWithinAt)
        (f' := U') (fun τ hτ ↦ (hd_s τ (hsub_star (interior_subset hτ))).2.2.2.hasDerivWithinAt)
        fun τ hτ ↦ ?_
      have hτ_cc := interior_subset hτ
      have hτI := hsub_star hτ_cc
      have hbd := h_band_cc τ hτ_cc
      have h4v : 4 * v * u τ - 1 ≤ 0 := by nlinarith [hv.1, h4vM]
      have hU_pos := lrsInvariant_pos_of_mem_lrs1Set5 (hγ_prop (t₀ - τ) hτI.2).1
      dsimp [U']
      exact (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) h4v) hU_pos.le).trans_eq (by ring)
    have hU_star_le : U sstar ≤ U s₁ := hU_anti ⟨le_rfl, hs_pos.le⟩ ⟨hs_pos.le, le_rfl⟩ hs_pos.le
    rcases hs_mem.2 with hle0 | hgeM
    · have hu_eq0 : u sstar = 0 := le_antisymm hle0 (h_band_cc sstar ⟨hs_pos.le, le_rfl⟩).1
      have hw_pos := (hγ_prop (t₀ - sstar) (hsub hs_mem.1).2).1.2.2.1
      have hdn : 0 < u' sstar := by
        dsimp [u']; rw [hu_eq0]; nlinarith [sq_pos_of_pos hw_pos]
      have hslope : Tendsto (slope u sstar) (𝓝[<] sstar) (𝓝 (u' sstar)) :=
        (hasDerivAt_iff_tendsto_slope.mp (hd_s sstar (hsub hs_mem.1)).1).mono_left
          (nhdsWithin_mono sstar fun _ (hr : _ < sstar) ↦ ne_of_lt hr)
      obtain ⟨τ, hτ_pos, hτ_Ioo⟩ :=
        ((hslope.eventually (Ioi_mem_nhds hdn)).and (Ioo_mem_nhdsLT hs_pos)).exists
      have huτ_lt0 : u τ < 0 := by
        rw [slope_def_field] at hτ_pos
        have := mul_neg_of_pos_of_neg hτ_pos (sub_neg.mpr hτ_Ioo.2)
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_lt hτ_Ioo.2))] at this
        linarith
      linarith [(h_band τ ⟨hτ_Ioo.1.le, hτ_Ioo.2⟩).1]
    · have hu_eqM : u sstar = M := le_antisymm (h_band_cc sstar ⟨hs_pos.le, le_rfl⟩).2 hgeM
      have hw_pos := (hγ_prop (t₀ - sstar) (hsub hs_mem.1).2).1.2.2.1
      have hU_eq : U sstar = M ^ 2 + w sstar ^ 2 - 1 := by
        dsimp [U, w]; rw [lrsInvariant_apply, show γ (t₀ - sstar) 0 = M from hu_eqM]
      nlinarith [sq_pos_of_pos hw_pos]
  have hU_anti_all : AntitoneOn U (I_s ∩ Ici s₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (hI_s_conv.inter (convex_Ici s₁))
      (fun τ hτ ↦ (hd_s τ hτ.1).2.2.2.continuousAt.continuousWithinAt)
      (f' := U') (fun τ hτ ↦ (hd_s τ (interior_subset hτ).1).2.2.2.hasDerivWithinAt)
      fun τ hτ ↦ ?_
    have hτJ := interior_subset hτ
    have hbd := h_u_stay τ hτJ.1 hτJ.2
    have h4v : 4 * v * u τ - 1 ≤ 0 := by nlinarith [hv.1, h4vM]
    have hU_pos := lrsInvariant_pos_of_mem_lrs1Set5 (hγ_prop (t₀ - τ) hτJ.1.2).1
    dsimp [U']
    exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) h4v) hU_pos.le).trans_eq (by ring)
  have hU_le_s1 : ∀ s ∈ I_s, s₁ ≤ s → U s ≤ U s₁ := fun s hs hss ↦
    hU_anti_all ⟨hs₁_mem, le_rfl⟩ ⟨hs, hss⟩ hss
  by_cases hreach1 : ∃ s₂ ∈ I_s, s₁ ≤ s₂ ∧ 1 ≤ u s₂
  · obtain ⟨s₂, hs₂_mem, hs₁₂, hu₂_ge1⟩ := hreach1
    have hu_ge1 : ∀ s ∈ I_s, s₂ ≤ s → 1 ≤ u s := by
      refine barrier_ge_of_hasDerivAt_pos_at_eq hs₂_mem hI_s_ord (fun s hs ↦ (hd_s s hs).1)
        hu₂_ge1 fun s hs _ hseq ↦ ?_
      have hw_pos := (hγ_prop (t₀ - s) hs.2).1.2.2.1
      dsimp [u']; rw [hseq]; nlinarith [sq_pos_of_pos hw_pos]
    have hI_eq_univ : I = univ := by
      by_contra hneU
      rcases hI_form with hU | ⟨T_min, hT_lt, hI_eq⟩
      · exact hneU hU
      · let S_max : ℝ := t₀ - T_min
        have hI_s_eq : I_s = Ico 0 S_max := by
          ext s; simp only [I_s, hI_eq, mem_Ioi, mem_Ico, S_max]
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
        let cz : ℝ := 2 * (2 * v * M + 1) * M
        have hcz_nn : 0 ≤ cz := by dsimp [cz]; nlinarith [hv.1, h1_lt_M]
        have hz_bdd : ∀ s ∈ I_s, s₂ ≤ s → z s ≤ z s₂ * Real.exp (cz * S_max) := fun s hs hss ↦ by
          have hle := exp_le_of_hasDerivAt_le_mul_Ico (c := cz) hs₂_mem hI_s_ord
            (fun τ hτ ↦ (hd_s τ hτ).2.2.1) (fun τ hτ hτs ↦ ?_) s hs hss
          · have hS : s - s₂ ≤ S_max := by linarith [(hI_s_eq ▸ hs).2, hs₂_mem.1]
            have hexp : Real.exp (cz * (s - s₂)) ≤ Real.exp (cz * S_max) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hS hcz_nn)
            exact hle.trans (mul_le_mul_of_nonneg_left hexp (hγ_prop _ hs₂_mem.2).1.2.2.2.2.le)
          · have hu_bd := h_u_stay τ hτ (hs₁₂.trans hτs)
            have hz_pos := (hγ_prop _ hτ.2).1.2.2.2.2
            have hrate : 2 * (2 * v * u τ + 1) * u τ ≤ cz := by
              dsimp [cz]
              have hvu : v * u τ ≤ v * M := mul_le_mul_of_nonneg_left hu_bd.2.le hv.1.le
              exact mul_le_mul (by linarith) hu_bd.2.le hu_bd.1.le
                (by linarith [mul_nonneg hv.1.le (zero_le_one.trans h1_lt_M.le)])
            exact (mul_le_mul_of_nonneg_right hrate hz_pos.le).trans_eq (by ring)
        refine false_of_bdd_coords_on_finite_backward (M₀ := M) (M₂ := M)
          (M₃ := z s₂ * Real.exp (cz * S_max)) (hI_s_eq ▸ hs₂_mem) (hescape hneU T_min hT_lt hI_eq)
          (fun s hs ↦ (hγ_prop (t₀ - s) (by rw [hI_eq, mem_Ioi]; linarith [hs.2])).1)
          fun s hs ↦ ?_
        have hs' : s ∈ I_s := hI_s_eq ▸ ⟨hs₂_mem.1.trans hs.1, hs.2⟩
        have hbd := h_u_stay s hs' (hs₁₂.trans hs.1)
        have hw_pos : 0 < w s := (hγ_prop _ hs'.2).1.2.2.1
        have hz_pos := (hγ_prop _ hs'.2).1.2.2.2.2
        have hw_sq : w s ^ 2 ≤ M ^ 2 := by
          have hU_le := hU_le_s1 s hs' (hs₁₂.trans hs.1)
          have h1u : 1 ≤ u s := hu_ge1 s hs' hs.1
          have hU_eq : U s = u s ^ 2 + w s ^ 2 - 1 := lrsInvariant_apply _
          nlinarith
        have hw_leM : w s ≤ M := by
          rw [← Real.sqrt_sq hw_pos.le, ← Real.sqrt_sq (zero_le_one.trans h1_lt_M.le)]
          exact Real.sqrt_le_sqrt hw_sq
        exact ⟨abs_le.mpr ⟨by linarith, hbd.2.le⟩, (abs_of_pos hw_pos).trans_le hw_leM,
          (abs_of_pos hz_pos).trans_le (hz_bdd s hs' hs.1)⟩
    have hI_s_eq : I_s = Ici 0 := by ext s; simp [I_s, hI_eq_univ]
    have hs_mem_I_s : ∀ s ≥ 0, s ∈ I_s := fun s hs ↦ hI_s_eq ▸ hs
    have hw_le : ∀ s ≥ s₂, w s ≤ w s₂ * Real.exp (-3 * (s - s₂)) := fun s hs ↦
      exp_le_of_hasDerivAt_le_mul_Ico (a := s₂) (c := -3) hs₂_mem hI_s_ord
        (fun τ hτ ↦ (hd_s τ hτ).2.1)
        (fun τ hτ hτs ↦ by
          have hu_bd := h_u_stay τ hτ (hs₁₂.trans hτs)
          have hu1 : 1 ≤ u τ := hu_ge1 τ hτ hτs
          have hw_pos := (hγ_prop _ hτ.2).1.2.2.1
          have hvx : v * u τ ≤ 1 / 4 := by nlinarith [hv.1, h4vM]
          have hrate : 4 * (v * u τ - 1) * u τ ≤ -3 := by nlinarith
          exact (mul_le_mul_of_nonneg_right hrate hw_pos.le).trans_eq (by ring))
        s (hs_mem_I_s s (hs₂_mem.1.trans hs)) hs
    have hw_lim_s : Tendsto w atTop (𝓝 0) := by
      have hexp_lim : Tendsto (fun s ↦ w s₂ * Real.exp (-3 * (s - s₂))) atTop (𝓝 0) := by
        have harg : Tendsto (fun s ↦ -3 * (s - s₂)) atTop atBot := by
          rw [show (fun s : ℝ ↦ -3 * (s - s₂)) = fun s ↦ -(3 * s) + 3 * s₂ by ext s; ring]
          exact (tendsto_neg_atTop_atBot.comp
            (tendsto_id.const_mul_atTop (by norm_num))).atBot_add tendsto_const_nhds
        simpa using (Real.tendsto_exp_atBot.comp harg).const_mul (w s₂)
      exact squeeze_zero' (eventually_atTop.mpr ⟨0, fun s hs ↦
        (hγ_prop _ (hs_mem_I_s s hs).2).1.2.2.1.le⟩) (eventually_atTop.mpr ⟨s₂, hw_le⟩) hexp_lim
    let U_ext : ℝ → ℝ := fun s ↦ U (max s₂ s)
    have hU_ext_anti : Antitone U_ext := fun a b hab ↦
      hU_anti_all ⟨hs_mem_I_s _ (hs₂_mem.1.trans (le_max_left s₂ a)), hs₁₂.trans (le_max_left s₂ a)⟩
        ⟨hs_mem_I_s _ (hs₂_mem.1.trans (le_max_left s₂ b)), hs₁₂.trans (le_max_left s₂ b)⟩
        (max_le_max_left s₂ hab)
    have hU_ext_bdd : BddBelow (range U_ext) := ⟨0, by
      rintro _ ⟨s, rfl⟩
      exact (lrsInvariant_pos_of_mem_lrs1Set5
        (hγ_prop _ (hs_mem_I_s _ (hs₂_mem.1.trans (le_max_left s₂ s))).2).1).le⟩
    let U_inf : ℝ := ⨅ s : ℝ, U_ext s
    have hU_inf_nn : 0 ≤ U_inf := le_ciInf fun s ↦
      (lrsInvariant_pos_of_mem_lrs1Set5
        (hγ_prop _ (hs_mem_I_s _ (hs₂_mem.1.trans (le_max_left s₂ s))).2).1).le
    have hU_inf_lt : U_inf < Ustar := by
      have hle : U_inf ≤ U s₂ := by simpa [U_ext] using ciInf_le hU_ext_bdd s₂
      exact hle.trans_lt ((hU_le_s1 s₂ hs₂_mem hs₁₂).trans_lt hU₁_lt)
    have hU_lim_s : Tendsto U atTop (𝓝 U_inf) :=
      (tendsto_atTop_ciInf hU_ext_anti hU_ext_bdd).congr'
        (eventually_atTop.mpr ⟨s₂, fun s hs ↦ by simp [U_ext, max_eq_right hs]⟩)
    let L : ℝ := Real.sqrt (1 + U_inf)
    have hL_ge1 : 1 ≤ L := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hL_ltM : L < M := by
      rw [← Real.sqrt_sq (zero_le_one.trans h1_lt_M.le)]
      exact Real.sqrt_lt_sqrt (by linarith) (by dsimp [Ustar] at hU_inf_lt; linarith)
    have hu_lim_s : Tendsto u atTop (𝓝 L) := by
      have husq_lim : Tendsto (fun s ↦ u s ^ 2) atTop (𝓝 (1 + U_inf)) := by
        have hsub : Tendsto (fun s ↦ 1 + U s - w s ^ 2) atTop (𝓝 (1 + U_inf - 0 ^ 2)) :=
          ((tendsto_const_nhds.add hU_lim_s).sub (hw_lim_s.pow 2))
        rw [show (1 + U_inf - 0 ^ 2 : ℝ) = 1 + U_inf by ring] at hsub
        exact hsub.congr' (Eventually.of_forall fun s ↦ by
          dsimp [U, u, w]; rw [lrsInvariant_apply]; ring)
      have hsqrt := (Real.continuous_sqrt.tendsto (1 + U_inf)).comp husq_lim
      refine hsqrt.congr' (eventually_atTop.mpr ⟨s₂, fun s hs ↦ ?_⟩)
      have hu1 := hu_ge1 s (hs_mem_I_s s (hs₂_mem.1.trans hs)) hs
      exact Real.sqrt_sq (by linarith)
    have hL_eq : L = 1 := by
      refine le_antisymm (not_lt.mp fun hgt1 ↦ ?_) hL_ge1
      have h4vL : 4 * v * L - 1 < 0 := by nlinarith [hv.1, h4vM]
      let κ : ℝ := -((L ^ 2 - 1) * (4 * v * L - 1)) / 2
      have hκ_pos : 0 < κ := by
        dsimp [κ]
        have : (L ^ 2 - 1) * (4 * v * L - 1) < 0 := mul_neg_of_pos_of_neg (by nlinarith) h4vL
        linarith
      have hu'_lim : Tendsto u' atTop (𝓝 (-2 * κ)) := by
        have h1 : Tendsto (fun s ↦ (u s ^ 2 - 1) * (4 * v * u s - 1) + 3 * w s ^ 2) atTop
            (𝓝 ((L ^ 2 - 1) * (4 * v * L - 1) + 3 * 0 ^ 2)) :=
          (((hu_lim_s.pow 2).sub_const 1).mul (((hu_lim_s.const_mul (4 * v)).sub_const 1))).add
            ((hw_lim_s.pow 2).const_mul 3)
        rw [show (L ^ 2 - 1) * (4 * v * L - 1) + 3 * 0 ^ 2 = -2 * κ by dsimp [κ]; ring] at h1
        exact h1
      obtain ⟨S₃, hS₃⟩ := eventually_atTop.mp
        (hu'_lim.eventually (Iio_mem_nhds (show -2 * κ < -κ by linarith)))
      let A₃ : ℝ := max s₂ S₃
      have hlin_anti : AntitoneOn (fun s ↦ u s + κ * s) (Ici A₃) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici A₃)
          (fun s hs ↦ ((hd_s s (hs_mem_I_s s (hs₂_mem.1.trans
            ((le_max_left s₂ S₃).trans hs)))).1.add
            ((hasDerivAt_id' s).const_mul κ)).continuousAt.continuousWithinAt)
          (f' := fun s ↦ u' s + κ)
          (fun s hs ↦ ((hd_s s (hs_mem_I_s s (hs₂_mem.1.trans
            ((le_max_left s₂ S₃).trans (interior_subset hs))))).1.add
            ((hasDerivAt_id' s).const_mul κ)).hasDerivWithinAt.congr_deriv (by ring))
          fun s hs ↦ ?_
        have hlt := mem_Iio.mp (hS₃ s ((le_max_right s₂ S₃).trans (interior_subset hs)))
        linarith
      let s_bad : ℝ := A₃ + max 0 ((u A₃ - 1 + 1) / κ)
      have hle := hlin_anti (b := s_bad) (mem_Ici.mpr le_rfl)
        (mem_Ici.mpr (le_add_of_nonneg_right (le_max_left _ _)))
        (le_add_of_nonneg_right (le_max_left _ _))
      have hκ_ge : u A₃ - 1 + 1 ≤ κ * (s_bad - A₃) := by
        rw [mul_comm κ, ← div_le_iff₀ hκ_pos]
        simp only [s_bad, add_sub_cancel_left, le_max_right]
      have hu_ge := hu_ge1 s_bad (hs_mem_I_s s_bad
        (hs₂_mem.1.trans ((le_max_left s₂ S₃).trans (le_add_of_nonneg_right (le_max_left _ _)))))
        ((le_max_left s₂ S₃).trans (le_add_of_nonneg_right (le_max_left _ _)))
      linarith
    have hu_bot : Tendsto (fun t ↦ γ t 0) atBot (𝓝 1) := by
      have hshift : Tendsto (fun t : ℝ ↦ t₀ - t) atBot atTop :=
        (tendsto_neg_atBot_atTop.atTop_add tendsto_const_nhds).congr fun t ↦ by ring
      exact ((hL_eq ▸ hu_lim_s).comp hshift).congr fun t ↦ by simp [u]
    obtain ⟨hw_bot, hz_bot, hw4_bot, hα_empty⟩ :=
      lrs1Set5_backward_w_z_of_tendsto (t₀ := t₀) hv01 ⟨le_rfl, one_lt_one_div hv01.1 hv01.2⟩
        (fun t _ ↦ hγ_prop t (by simp [hI_eq_univ])) hu_bot
    exact ⟨hI_eq_univ, hu_bot, hw_bot, hz_bot, hw4_bot, hα_empty⟩
  · push Not at hreach1
    have hlt_one : ∀ t ∈ I, t ≤ t₁ → γ t 0 < 1 := fun t ht hle ↦ by
      have hts : t₀ - t ∈ I_s := ⟨by linarith, by simpa using ht⟩
      simpa [u] using hreach1 (t₀ - t) hts (by dsimp [s₁]; linarith)
    obtain ⟨-, hU, hu_bot, hw_bot, hz_bot, hw4_bot, hα_empty⟩ := lrs1Set5_backward_mid_strip hv01
      hI_ord ht₁_le ht₁I hI_form hγ_prop hescape (by linarith) hlt_one
    exact ⟨hU, hu_bot, hw_bot, hz_bot, hw4_bot, hα_empty⟩

private lemma neg_u_U_rate_le {v u : ℝ} (hv : 0 < v) (h1 : -1 ≤ u) (h0 : u ≤ 0) :
    2 * u * (4 * v * u - 1) ≤ 2 + 8 * v := by
  have husq : u ^ 2 ≤ 1 := by nlinarith
  have hvu2 : 8 * v * u ^ 2 ≤ 8 * v := by nlinarith
  nlinarith

private lemma subQuarter_finish_from_zero {v : ℝ} (hv : v ∈ Ioo 0 (1 / 4))
    {t₀ s₀ s_end : ℝ} {I : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hI_ord : I.OrdConnected) (hs₀_nn : 0 ≤ s₀) (hs₀_lt : s₀ < s_end) (hs_end_I : t₀ - s_end ∈ I)
    (hI_form : I = univ ∨ ∃ T_min < t₀, I = Ioi T_min)
    (hγ_prop : ∀ t ∈ I, γ t ∈ LRS1Set5 ∧ HasDerivAt γ (bianchi5VF v (γ t)) t)
    (hescape : I ≠ univ → ∀ T_min < t₀, I = Ioi T_min →
      ∀ K : Set (EuclideanSpace ℝ (Fin 5)), IsCompact K → ∀ᶠ t in 𝓝[>] T_min, γ t ∉ K)
    (hu_eq0 : γ (t₀ - s₀) 0 = 0)
    (hU_lt : lrsInvariant (γ (t₀ - s₀)) < (1 / (4 * v)) ^ 2 - 1) :
    I = univ ∧
      Tendsto (fun t ↦ γ t 0) atBot (𝓝 1) ∧
      Tendsto (fun t ↦ γ t 2) atBot (𝓝 0) ∧
      Tendsto (fun t ↦ γ t 3) atBot atTop ∧
      Tendsto (fun t ↦ γ t 4) atBot atTop ∧
      ODE.alphaLimitSet γ = ∅ := by
  let M : ℝ := 1 / (4 * v)
  have h1_lt_M : 1 < M := one_lt_one_div (by linarith [hv.1]) (by linarith [hv.2])
  have hs₀_I : t₀ - s₀ ∈ I := by
    have h0_I : t₀ ∈ I := by
      rcases hI_form with hU | ⟨T_min, hT_lt, hI_eq⟩
      · simp [hU]
      · rw [hI_eq, mem_Ioi]; exact hT_lt
    exact hI_ord.out hs_end_I h0_I ⟨by linarith, by linarith⟩
  obtain ⟨hmem₀, hd₀⟩ := hγ_prop (t₀ - s₀) hs₀_I
  obtain ⟨hd_u, -, -, hd_U⟩ := rev_coords_hasDerivAt hmem₀ hd₀
  have hu'_s0 : 0 < (γ (t₀ - s₀) 0 ^ 2 - 1) * (4 * v * γ (t₀ - s₀) 0 - 1) +
      3 * γ (t₀ - s₀) 2 ^ 2 := by
    rw [hu_eq0]; nlinarith [sq_pos_of_pos hmem₀.2.2.1]
  have hslope : Tendsto (slope (fun τ ↦ γ (t₀ - τ) 0) s₀) (𝓝[>] s₀)
      (𝓝 ((γ (t₀ - s₀) 0 ^ 2 - 1) * (4 * v * γ (t₀ - s₀) 0 - 1) +
        3 * γ (t₀ - s₀) 2 ^ 2)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd_u).mono_left
      (nhdsWithin_mono s₀ fun _ (hr : s₀ < _) ↦ ne_of_gt hr)
  have hU_ev :=
    (hd_U.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi s₀))).eventually
      (Iio_mem_nhds hU_lt)
  have hu_ev :=
    (hd_u.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi s₀))).eventually
      (Iio_mem_nhds (show γ (t₀ - s₀) 0 < M by rw [hu_eq0]; linarith))
  have hsl_ev := hslope.eventually (Ioi_mem_nhds hu'_s0)
  obtain ⟨s₁, hs₁_Ioo, hs₁_U, hs₁_u, hs₁_sl⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hs₀_lt)).and
      (hU_ev.and (hu_ev.and hsl_ev))).exists
  have hs₁_I : t₀ - s₁ ∈ I :=
    hI_ord.out hs_end_I hs₀_I ⟨by linarith [hs₁_Ioo.2], by linarith [hs₁_Ioo.1]⟩
  have hu₁_pos : 0 < γ (t₀ - s₁) 0 := by
    rw [slope_def_field] at hs₁_sl
    have := mul_pos hs₁_sl (sub_pos.mpr hs₁_Ioo.1)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hs₁_Ioo.1))] at this
    linarith
  exact lrs1Set5_backward_subQuarter_Q1_of_U_lt hv hI_ord
    (by linarith [hs₀_nn, hs₁_Ioo.1]) hs₁_I hI_form hγ_prop hescape hu₁_pos hs₁_u hs₁_U

private lemma subQuarter_small_w_neg {v : ℝ} (hv : v ∈ Ioo 0 (1 / 4))
    {u₀ : ℝ} (hu₀ : u₀ ∈ Ico (-1) (1 / (4 * v))) (hu₀_neg : u₀ < 0) :
    ∃ δ > lrs1MinN1 u₀, ∀ w₀ ∈ Ioo (lrs1MinN1 u₀) δ, ∀ t₀ : ℝ,
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin 5),
        γ t₀ = lrs1Point u₀ w₀ ∧ IsSolution5On v γ univ ∧
        (∀ t : ℝ, γ t ∈ LRS1Set5 ∧ HasDerivAt γ (bianchi5VF v (γ t)) t) ∧
        Tendsto (fun t ↦ γ t 0) atBot (𝓝 1) ∧
        Tendsto (fun t ↦ γ t 2) atBot (𝓝 0) ∧
        Tendsto (fun t ↦ γ t 3) atBot atTop ∧
        Tendsto (fun t ↦ γ t 4) atBot atTop ∧
        ODE.alphaLimitSet γ = ∅ ∧
        (∀ (I' : Set ℝ) (δ' : ℝ → EuclideanSpace ℝ (Fin 5)), Convex ℝ I' → t₀ ∈ I' →
          δ' t₀ = lrs1Point u₀ w₀ → IsODE5On v δ' I' → EqOn δ' γ I') := by
  have hv01 : v ∈ Ioo 0 1 := ⟨hv.1, by linarith [hv.2]⟩
  let M : ℝ := 1 / (4 * v)
  have h1_lt_M : 1 < M := one_lt_one_div (by linarith [hv.1]) (by linarith [hv.2])
  let Ustar : ℝ := M ^ 2 - 1
  have hUstar_pos : 0 < Ustar := by dsimp [Ustar]; nlinarith
  let α : ℝ := 2 + 8 * v
  have hα_pos : 0 < α := by dsimp [α]; linarith [hv.1]
  have h1_sub : 0 < 1 - α / 4 := by dsimp [α]; linarith [hv.2]
  let δ_target : ℝ := min (Ustar / 2) (1 / 3)
  have hδ_target_pos : 0 < δ_target := lt_min (half_pos hUstar_pos) (by norm_num)
  have hlog_lim : Tendsto (fun x : ℝ ↦ (1 - α / 4) * Real.log x + (α / 4) * Real.log 2)
      (𝓝[>] 0) atBot :=
    ((Real.tendsto_log_nhdsGT_zero.const_mul_atBot h1_sub).congr (fun _ ↦ rfl)).atBot_add
      tendsto_const_nhds
  obtain ⟨δ_U, hδ_U_pos, hδ_U_prop⟩ := Metric.mem_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hlog_lim (Iio_mem_atBot (Real.log δ_target))))
  let δ₁ : ℝ := min (min δ_U 1) (Ustar / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (lt_min hδ_U_pos zero_lt_one) (half_pos hUstar_pos)
  let δ : ℝ := Real.sqrt (1 - u₀ ^ 2 + δ₁)
  have h1u : 0 ≤ 1 - u₀ ^ 2 := by have := hu₀.1; nlinarith
  have hmin_eq : lrs1MinN1 u₀ = Real.sqrt (1 - u₀ ^ 2) := by
    rw [lrs1MinN1_def]; dsimp only
    split_ifs with h
    · rfl
    · exact absurd (abs_le.mpr ⟨hu₀.1, by linarith⟩) h
  have hδ_gt : lrs1MinN1 u₀ < δ := by
    rw [hmin_eq]; exact Real.sqrt_lt_sqrt h1u (by linarith)
  refine ⟨δ, hδ_gt, fun w₀ hw₀ t₀ ↦ ?_⟩
  have hy₀ : lrs1Point u₀ w₀ ∈ LRS1Set5 := lrs1Point_mem hw₀.1
  obtain ⟨I, γ, _, hI_ord, hIci, hγ0, hγ_sol, hγ_prop, hI_form, hescape, huniq⟩ :=
    existsUnique_maximal_lrs1Set5 hv01 t₀ hy₀
  let I_s : Set ℝ := {s : ℝ | 0 ≤ s ∧ t₀ - s ∈ I}
  have hI_s_ord : I_s.OrdConnected := ⟨fun a ha b hb _ hc ↦
    ⟨ha.1.trans hc.1, hI_ord.out hb.2 ha.2 ⟨by linarith [hc.2], by linarith [hc.1]⟩⟩⟩
  have h0_mem : (0 : ℝ) ∈ I_s := ⟨le_rfl, by simpa using hIci le_rfl⟩
  let u : ℝ → ℝ := fun s ↦ γ (t₀ - s) 0
  let w : ℝ → ℝ := fun s ↦ γ (t₀ - s) 2
  let z : ℝ → ℝ := fun s ↦ γ (t₀ - s) 3
  let U : ℝ → ℝ := fun s ↦ lrsInvariant (γ (t₀ - s))
  let u' : ℝ → ℝ := fun s ↦ (u s ^ 2 - 1) * (4 * v * u s - 1) + 3 * w s ^ 2
  let w' : ℝ → ℝ := fun s ↦ 4 * (v * u s - 1) * u s * w s
  let z' : ℝ → ℝ := fun s ↦ 2 * (2 * v * u s + 1) * u s * z s
  let U' : ℝ → ℝ := fun s ↦ 2 * u s * (4 * v * u s - 1) * U s
  have hd_s : ∀ s ∈ I_s, HasDerivAt u (u' s) s ∧ HasDerivAt w (w' s) s ∧
      HasDerivAt z (z' s) s ∧ HasDerivAt U (U' s) s := fun s hs ↦ by
    obtain ⟨hmem, hd⟩ := hγ_prop (t₀ - s) hs.2
    exact rev_coords_hasDerivAt hmem hd
  have hU0_pos : 0 < U 0 := lrsInvariant_pos_of_mem_lrs1Set5 (hγ_prop (t₀ - 0) h0_mem.2).1
  have hU0_lt_δ₁ : U 0 < δ₁ := by
    have hw₀_nn : 0 ≤ w₀ := (lrs1MinN1_nonneg u₀).trans hw₀.1.le
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by linarith)
    have hw_sq : w₀ ^ 2 < 1 - u₀ ^ 2 + δ₁ := by
      calc w₀ ^ 2 < δ ^ 2 := sq_lt_sq' (by linarith) hw₀.2
        _ = 1 - u₀ ^ 2 + δ₁ := Real.sq_sqrt (by linarith)
    have hU0_eq : U 0 = u₀ ^ 2 + w₀ ^ 2 - 1 := by
      dsimp [U]; rw [sub_zero, hγ0, lrsInvariant_apply]
      simp only [lrs1Point_zero, lrs1Point_two]
    linarith
  let T : ℝ := (1 / 4) * Real.log (2 / U 0)
  have hT_pos : 0 < T := by
    have hU0_lt1 : U 0 < 1 := hU0_lt_δ₁.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    exact mul_pos (by norm_num) (Real.log_pos ((one_lt_div hU0_pos).mpr (by linarith)))
  have hU0_lt_target : U 0 * Real.exp (α * T) < δ_target := by
    have hU0_mem : U 0 ∈ Ioo 0 δ_U := ⟨hU0_pos, hU0_lt_δ₁.trans_le
      ((min_le_left _ _).trans (min_le_left _ _))⟩
    have hlog_lt : Real.log (U 0 * Real.exp (α * T)) < Real.log δ_target := by
      rw [Real.log_mul hU0_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      dsimp [T]; rw [Real.log_div (by norm_num) hU0_pos.ne']
      have hball : U 0 ∈ Metric.ball 0 δ_U := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hU0_pos]; exact hU0_mem.2
      have := mem_Iio.mp (hδ_U_prop hball hU0_mem.1)
      linarith
    exact (Real.log_lt_log_iff (mul_pos hU0_pos (Real.exp_pos _)) hδ_target_pos).mp hlog_lt
  have hu_ge_m1 : ∀ s ∈ I_s, -1 ≤ u s := fun s hs ↦
    barrier_ge_of_hasDerivAt_pos_at_eq h0_mem hI_s_ord (fun τ hτ ↦ (hd_s τ hτ).1)
      (by rw [show u 0 = u₀ by dsimp [u]; rw [sub_zero, hγ0, lrs1Point_zero]]; exact hu₀.1)
      (fun τ hτ _ hseq ↦ by
        have hw_pos := (hγ_prop (t₀ - τ) hτ.2).1.2.2.1
        dsimp [u']; rw [hseq]; nlinarith [sq_pos_of_pos hw_pos])
      s hs hs.1
  have hex_pos : ∃ s_pos ∈ I_s, 0 < s_pos ∧ s_pos ≤ T ∧ 0 < u s_pos := by
    by_contra hnot
    push Not at hnot
    have hu_le0 : ∀ s ∈ I_s, s ≤ T → u s ≤ 0 := fun s hs hleT ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hpos
      · rw [show u 0 = u₀ by dsimp [u]; rw [sub_zero, hγ0, lrs1Point_zero]]; exact hu₀_neg.le
      · exact hnot s hs hpos hleT
    have hT_mem : T ∈ I_s := by
      rcases hI_form with hU | ⟨T_min, hT_lt, hI_eq⟩
      · exact ⟨hT_pos.le, by simp [hU]⟩
      · let S_max : ℝ := t₀ - T_min
        have hI_s_eq : I_s = Ico 0 S_max := by
          ext s; simp only [I_s, hI_eq, mem_Ioi, mem_Ico, S_max]
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
        by_contra hT_not
        have hS_le : S_max ≤ T := by
          by_contra hgt
          push Not at hgt
          exact hT_not (hI_s_eq ▸ ⟨hT_pos.le, hgt⟩)
        have hU_bdd : ∀ s ∈ I_s, U s ≤ U 0 * Real.exp (α * S_max) := fun s hs ↦ by
          have hle := exp_le_of_hasDerivAt_le_mul_Ico (c := α) h0_mem hI_s_ord
            (fun τ hτ ↦ (hd_s τ hτ).2.2.2) (fun τ hτ _ ↦ by
              have hU_pos := lrsInvariant_pos_of_mem_lrs1Set5 (hγ_prop _ hτ.2).1
              have hrate := neg_u_U_rate_le hv.1 (hu_ge_m1 τ hτ)
                (hu_le0 τ hτ ((hI_s_eq ▸ hτ).2.le.trans hS_le))
              exact (mul_le_mul_of_nonneg_right hrate hU_pos.le).trans_eq (by ring)) s hs hs.1
          have hS : s - 0 ≤ S_max := by linarith [(hI_s_eq ▸ hs).2]
          have hexp : Real.exp (α * (s - 0)) ≤ Real.exp (α * S_max) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hS hα_pos.le)
          exact hle.trans (mul_le_mul_of_nonneg_left hexp hU0_pos.le)
        have hz_anti : AntitoneOn z I_s := by
          refine antitoneOn_of_hasDerivWithinAt_nonpos hI_s_ord.convex
            (fun s hs ↦ (hd_s s hs).2.2.1.continuousAt.continuousWithinAt)
            (f' := z') (fun s hs ↦ (hd_s s (interior_subset hs)).2.2.1.hasDerivWithinAt)
            fun s hs ↦ ?_
          have hsI := interior_subset hs
          have hu1 := hu_ge_m1 s hsI
          have hu0' := hu_le0 s hsI ((hI_s_eq ▸ hsI).2.le.trans hS_le)
          have hz_pos := (hγ_prop _ hsI.2).1.2.2.2.2
          have h2v : 0 ≤ 2 * v * u s + 1 := by nlinarith [hv.1, hv.2]
          dsimp [z']
          exact mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by linarith) hu0') hz_pos.le
        let M₂ : ℝ := Real.sqrt (1 + U 0 * Real.exp (α * S_max))
        have hneU : I ≠ univ := fun hU ↦ absurd (hU ▸ mem_univ T_min) (by rw [hI_eq]; simp)
        refine false_of_bdd_coords_on_finite_backward (M₀ := 1) (M₂ := M₂) (M₃ := z 0)
          (hI_s_eq ▸ h0_mem) (hescape hneU T_min hT_lt hI_eq)
          (fun s hs ↦ (hγ_prop (t₀ - s) (by rw [hI_eq, mem_Ioi]; linarith [hs.2])).1)
          fun s hs ↦ ?_
        have hs' : s ∈ I_s := hI_s_eq ▸ hs
        have hu1 := hu_ge_m1 s hs'
        have hu0' := hu_le0 s hs' (hs.2.le.trans hS_le)
        have hw_pos : 0 < w s := (hγ_prop _ hs'.2).1.2.2.1
        have hz_pos := (hγ_prop _ hs'.2).1.2.2.2.2
        have hw_le : w s ≤ M₂ := by
          have hU_eq : U s = u s ^ 2 + w s ^ 2 - 1 := lrsInvariant_apply _
          have hw_sq : w s ^ 2 ≤ 1 + U 0 * Real.exp (α * S_max) := by
            nlinarith [hU_bdd s hs', sq_nonneg (u s)]
          rw [← Real.sqrt_sq hw_pos.le]
          exact Real.sqrt_le_sqrt hw_sq
        have hz_le : z s ≤ z 0 := hz_anti h0_mem hs' hs.1
        exact ⟨abs_le.mpr ⟨hu1, by linarith⟩, (abs_of_pos hw_pos).trans_le hw_le,
          (abs_of_pos hz_pos).trans_le hz_le⟩
    have hsub_T : Icc 0 T ⊆ I_s := hI_s_ord.out h0_mem hT_mem
    have hU_T : U T ≤ U 0 * Real.exp (α * T) := by
      have hle := exp_le_of_hasDerivAt_le_mul_Ico (I := Icc 0 T) (a := 0) (c := α)
        ⟨le_rfl, hT_pos.le⟩ ordConnected_Icc (fun τ hτ ↦ (hd_s τ (hsub_T hτ)).2.2.2)
        (fun τ hτ _ ↦ by
          have hτI := hsub_T hτ
          have hU_pos := lrsInvariant_pos_of_mem_lrs1Set5 (hγ_prop _ hτI.2).1
          have hrate := neg_u_U_rate_le hv.1 (hu_ge_m1 τ hτI) (hu_le0 τ hτI hτ.2)
          exact (mul_le_mul_of_nonneg_right hrate hU_pos.le).trans_eq (by ring))
        T ⟨hT_pos.le, le_rfl⟩ hT_pos.le
      simpa using hle
    let R : ℝ → ℝ := fun s ↦ u s + 1 + (3 / 4) * U s
    let R' : ℝ → ℝ := fun s ↦ u' s + (3 / 4) * U' s
    have hR_ge : R 0 * Real.exp (4 * T) ≤ R T := by
      have hle := exp_ge_of_hasDerivAt_ge_mul_Ico (u := R) (u' := R') (I := Icc 0 T) (a := 0)
        (c := 4) ⟨le_rfl, hT_pos.le⟩ ordConnected_Icc
        (fun τ hτ ↦ ((hd_s τ (hsub_T hτ)).1.add_const 1).add
          (((hd_s τ (hsub_T hτ)).2.2.2).const_mul (3 / 4)))
        (fun τ hτ _ ↦ by
          have hτI := hsub_T hτ
          have hu1 := hu_ge_m1 τ hτI
          have hu0' := hu_le0 τ hτI hτ.2
          have hU_pos := lrsInvariant_pos_of_mem_lrs1Set5 (hγ_prop _ hτI.2).1
          have hid : u' τ = 4 * (1 - u τ ^ 2) * (1 - v * u τ) + 3 * U τ := by
            dsimp [u', U]; rw [lrsInvariant_apply]; ring
          have h1u : 0 ≤ 1 + u τ := by linarith
          have hdiff1 : 0 ≤ (1 - u τ) * (1 - v * u τ) - 1 := by
            have : (1 - u τ) * (1 - v * u τ) - 1 = (-u τ) * (1 + v * (1 - u τ)) := by ring
            rw [this]; exact mul_nonneg (by linarith) (by nlinarith [hv.1])
          have hterm1 : 0 ≤ 4 * (1 + u τ) * ((1 - u τ) * (1 - v * u τ) - 1) :=
            mul_nonneg (by linarith) hdiff1
          have hterm2 : 0 ≤ 3 / 2 * u τ * (4 * v * u τ - 1) * U τ :=
            mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by nlinarith [hv.1]))
              hU_pos.le
          dsimp [R, R', U']; linarith)
        T ⟨hT_pos.le, le_rfl⟩ hT_pos.le
      simpa using hle
    have hR0 : (3 / 4) * U 0 ≤ R 0 := by dsimp [R]; linarith [hu_ge_m1 0 h0_mem]
    have hRT : R T ≤ 1 + (3 / 4) * U T := by dsimp [R]; linarith [hu_le0 T hT_mem le_rfl]
    have hexp4T : Real.exp (4 * T) = 2 / U 0 := by
      rw [show 4 * T = Real.log (2 / U 0) by dsimp [T]; ring]
      exact Real.exp_log (div_pos (by norm_num) hU0_pos)
    have h32 : 3 / 2 ≤ R 0 * Real.exp (4 * T) := by
      calc (3 / 2 : ℝ) = (3 / 4) * U 0 * (2 / U 0) := by field_simp [hU0_pos.ne']; norm_num
        _ = (3 / 4) * U 0 * Real.exp (4 * T) := by rw [hexp4T]
        _ ≤ R 0 * Real.exp (4 * T) := mul_le_mul_of_nonneg_right hR0 (Real.exp_pos _).le
    have hUT_lt : U T < 1 / 3 := hU_T.trans_lt (hU0_lt_target.trans_le (min_le_right _ _))
    linarith
  obtain ⟨s_pos, hs_pos_mem, hs_pos_gt0, hs_pos_leT, hu_pos⟩ := hex_pos
  have hsub_pos : Icc 0 s_pos ⊆ I_s := hI_s_ord.out h0_mem hs_pos_mem
  have hu_cont : ContinuousOn u (Icc 0 s_pos) := fun τ hτ ↦
    (hd_s τ (hsub_pos hτ)).1.continuousAt.continuousWithinAt
  let K_zero : Set ℝ := {s ∈ Icc 0 s_pos | 0 ≤ u s}
  have hKz_closed : IsClosed K_zero :=
    hu_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hKz_bdd : BddBelow K_zero := ⟨0, fun _ h ↦ h.1.1⟩
  let s0 : ℝ := sInf K_zero
  have hs0_mem : s0 ∈ K_zero := hKz_closed.csInf_mem ⟨s_pos, ⟨hs_pos_gt0.le, le_rfl⟩, hu_pos.le⟩
    hKz_bdd
  have hs0_pos : 0 < s0 := lt_of_le_of_ne hs0_mem.1.1 fun h ↦ by
    have hu0' : u 0 < 0 := by
      rw [show u 0 = u₀ by dsimp [u]; rw [sub_zero, hγ0, lrs1Point_zero]]; exact hu₀_neg
    linarith [h.symm ▸ hs0_mem.2]
  have hu_lt0_pre : ∀ s ∈ Ico 0 s0, u s < 0 := fun s hs ↦ by
    by_contra hge
    push Not at hge
    have hsK : s ∈ K_zero := ⟨⟨hs.1, hs.2.le.trans hs0_mem.1.2⟩, hge⟩
    linarith [csInf_le hKz_bdd hsK, hs.2]
  have hu_le0_pre : ∀ s ∈ Icc 0 s0, u s ≤ 0 := fun s hs ↦ by
    rcases hs.2.lt_or_eq with hlt | rfl
    · exact (hu_lt0_pre s ⟨hs.1, hlt⟩).le
    · have hlim : Tendsto u (𝓝[<] s0) (𝓝 (u s0)) :=
        (hd_s s0 (hsub_pos hs0_mem.1)).1.continuousAt.continuousWithinAt
      exact le_of_tendsto hlim
        (mem_of_superset (Ioo_mem_nhdsLT hs0_pos) fun τ hτ ↦ (hu_lt0_pre τ ⟨hτ.1.le, hτ.2⟩).le)
  have hu_s0_eq : u s0 = 0 := le_antisymm (hu_le0_pre s0 ⟨hs0_pos.le, le_rfl⟩) hs0_mem.2
  have hs0_lt_spos : s0 < s_pos := lt_of_le_of_ne hs0_mem.1.2 fun h ↦ by
    linarith [h ▸ hu_s0_eq, hu_pos]
  have hU_s0 : U s0 ≤ U 0 * Real.exp (α * s0) := by
    have hsub0 : Icc 0 s0 ⊆ I_s := fun τ hτ ↦ hsub_pos ⟨hτ.1, hτ.2.trans hs0_mem.1.2⟩
    have hle := exp_le_of_hasDerivAt_le_mul_Ico (I := Icc 0 s0) (a := 0) (c := α)
      ⟨le_rfl, hs0_pos.le⟩ ordConnected_Icc (fun τ hτ ↦ (hd_s τ (hsub0 hτ)).2.2.2)
      (fun τ hτ _ ↦ by
        have hτI := hsub0 hτ
        have hU_pos := lrsInvariant_pos_of_mem_lrs1Set5 (hγ_prop _ hτI.2).1
        have hrate := neg_u_U_rate_le hv.1 (hu_ge_m1 τ hτI) (hu_le0_pre τ hτ)
        exact (mul_le_mul_of_nonneg_right hrate hU_pos.le).trans_eq (by ring))
      s0 ⟨hs0_pos.le, le_rfl⟩ hs0_pos.le
    simpa using hle
  have hU_s0_lt : U s0 < Ustar := by
    have hexp_le : Real.exp (α * s0) ≤ Real.exp (α * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs0_mem.1.2.trans hs_pos_leT) hα_pos.le)
    calc U s0 ≤ U 0 * Real.exp (α * s0) := hU_s0
      _ ≤ U 0 * Real.exp (α * T) := mul_le_mul_of_nonneg_left hexp_le hU0_pos.le
      _ < δ_target := hU0_lt_target
      _ ≤ Ustar / 2 := min_le_left _ _
      _ < Ustar := half_lt_self hUstar_pos
  obtain ⟨hU, hu_bot, hw_bot, hz_bot, hw4_bot, hα_empty⟩ :=
    subQuarter_finish_from_zero hv hI_ord hs0_pos.le hs0_lt_spos hs_pos_mem.2 hI_form hγ_prop
      hescape hu_s0_eq hU_s0_lt
  exact ⟨γ, hγ0, hU ▸ hγ_sol, fun t ↦ hγ_prop t (by simp [hU]), hu_bot, hw_bot, hz_bot,
    hw4_bot, hα_empty, fun I' δ' hI' ht₀ hδ0 hδ ↦ (huniq I' δ' hI' ht₀ hδ0 hδ).2⟩

private lemma subQuarter_small_w_nonneg {v : ℝ} (hv : v ∈ Ioo 0 (1 / 4))
    {u₀ : ℝ} (hu₀ : u₀ ∈ Ico (-1) (1 / (4 * v))) (hu₀_nn : 0 ≤ u₀) :
    ∃ δ > lrs1MinN1 u₀, ∀ w₀ ∈ Ioo (lrs1MinN1 u₀) δ, ∀ t₀ : ℝ,
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin 5),
        γ t₀ = lrs1Point u₀ w₀ ∧ IsSolution5On v γ univ ∧
        (∀ t : ℝ, γ t ∈ LRS1Set5 ∧ HasDerivAt γ (bianchi5VF v (γ t)) t) ∧
        Tendsto (fun t ↦ γ t 0) atBot (𝓝 1) ∧
        Tendsto (fun t ↦ γ t 2) atBot (𝓝 0) ∧
        Tendsto (fun t ↦ γ t 3) atBot atTop ∧
        Tendsto (fun t ↦ γ t 4) atBot atTop ∧
        ODE.alphaLimitSet γ = ∅ ∧
        (∀ (I' : Set ℝ) (δ' : ℝ → EuclideanSpace ℝ (Fin 5)), Convex ℝ I' → t₀ ∈ I' →
          δ' t₀ = lrs1Point u₀ w₀ → IsODE5On v δ' I' → EqOn δ' γ I') := by
  have hv01 : v ∈ Ioo 0 1 := ⟨hv.1, by linarith [hv.2]⟩
  let M : ℝ := 1 / (4 * v)
  have h1_lt_M : 1 < M := one_lt_one_div (by linarith [hv.1]) (by linarith [hv.2])
  let δ : ℝ := Real.sqrt (M ^ 2 - u₀ ^ 2)
  have hM2_pos : 0 < M ^ 2 - u₀ ^ 2 := by
    have := sq_lt_sq' (by linarith [hu₀.2]) hu₀.2
    linarith
  have hδ_gt : lrs1MinN1 u₀ < δ := by
    rw [lrs1MinN1_def]
    dsimp only [δ]
    split_ifs with hu1
    · have h1u : 0 ≤ 1 - u₀ ^ 2 := by obtain ⟨h1, h2⟩ := abs_le.mp hu1; nlinarith
      exact Real.sqrt_lt_sqrt h1u (by nlinarith)
    · exact Real.sqrt_pos.mpr hM2_pos
  refine ⟨δ, hδ_gt, fun w₀ hw₀ t₀ ↦ ?_⟩
  have hy₀ : lrs1Point u₀ w₀ ∈ LRS1Set5 := lrs1Point_mem hw₀.1
  obtain ⟨I, γ, _, hI_ord, hIci, hγ0, hγ_sol, hγ_prop, hI_form, hescape, huniq⟩ :=
    existsUnique_maximal_lrs1Set5 hv01 t₀ hy₀
  have hw₀_nn : 0 ≤ w₀ := (lrs1MinN1_nonneg u₀).trans hw₀.1.le
  have hw_sq : w₀ ^ 2 < M ^ 2 - u₀ ^ 2 := by
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hM2_pos
    calc w₀ ^ 2 < δ ^ 2 := sq_lt_sq' (by linarith) hw₀.2
      _ = M ^ 2 - u₀ ^ 2 := Real.sq_sqrt hM2_pos.le
  have hU0_lt : lrsInvariant (γ t₀) < M ^ 2 - 1 := by
    rw [hγ0, lrsInvariant_apply]
    simp only [lrs1Point_zero, lrs1Point_two]
    linarith
  rcases hu₀_nn.lt_or_eq with hu₀_pos | hu₀_eq0
  · obtain ⟨hU, hu_bot, hw_bot, hz_bot, hw4_bot, hα_empty⟩ :=
      lrs1Set5_backward_subQuarter_Q1_of_U_lt hv hI_ord le_rfl (hIci le_rfl) hI_form hγ_prop
        hescape (by rw [hγ0, lrs1Point_zero]; exact hu₀_pos)
        (by rw [hγ0, lrs1Point_zero]; exact hu₀.2) hU0_lt
    exact ⟨γ, hγ0, hU ▸ hγ_sol, fun t ↦ hγ_prop t (by simp [hU]), hu_bot, hw_bot, hz_bot,
      hw4_bot, hα_empty, fun I' δ' hI' ht₀ hδ0 hδ ↦ (huniq I' δ' hI' ht₀ hδ0 hδ).2⟩
  · obtain ⟨s_end, hs_end_pos, hs_end_I⟩ : ∃ s_end > (0 : ℝ), t₀ - s_end ∈ I := by
      rcases hI_form with hU | ⟨T_min, hT_lt, hI_eq⟩
      · exact ⟨1, zero_lt_one, by simp [hU]⟩
      · exact ⟨(t₀ - T_min) / 2, by linarith, by rw [hI_eq, mem_Ioi]; linarith⟩
    have hu_0_eq : γ (t₀ - 0) 0 = 0 := by
      rw [sub_zero, hγ0, lrs1Point_zero]; exact hu₀_eq0.symm
    obtain ⟨hU, hu_bot, hw_bot, hz_bot, hw4_bot, hα_empty⟩ :=
      subQuarter_finish_from_zero hv hI_ord le_rfl hs_end_pos hs_end_I hI_form hγ_prop hescape
        hu_0_eq (by rw [sub_zero]; exact hU0_lt)
    exact ⟨γ, hγ0, hU ▸ hγ_sol, fun t ↦ hγ_prop t (by simp [hU]), hu_bot, hw_bot, hz_bot,
      hw4_bot, hα_empty, fun I' δ' hI' ht₀ hδ0 hδ ↦ (huniq I' δ' hI' ht₀ hδ0 hδ).2⟩

/-- **Sub-quarter open `Q₁`-basin near the fiber floor**: for every `v ∈ (0, 1 / 4)` and
`u₀ ∈ [-1, 1 / (4 v))`, every `LRS1Set5` solution starting at `lrs1Point u₀ w₀` with `w₀`
sufficiently close to `lrs1MinN1 u₀` exists for all backward time (`I = univ`), converges to
`(Σ₊, N₁) → (1, 0)` as `t → -∞` with `N₂, N₃ → +∞`, and has `α(γ) = ∅`. -/
theorem lrs1Set5_backward_subQuarter_Q1_of_small_w {v : ℝ} (hv : v ∈ Ioo 0 (1 / 4))
    {u₀ : ℝ} (hu₀ : u₀ ∈ Ico (-1) (1 / (4 * v))) :
    ∃ δ > lrs1MinN1 u₀, ∀ w₀ ∈ Ioo (lrs1MinN1 u₀) δ, ∀ t₀ : ℝ,
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin 5),
        γ t₀ = lrs1Point u₀ w₀ ∧ IsSolution5On v γ univ ∧
        (∀ t : ℝ, γ t ∈ LRS1Set5 ∧ HasDerivAt γ (bianchi5VF v (γ t)) t) ∧
        Tendsto (fun t ↦ γ t 0) atBot (𝓝 1) ∧
        Tendsto (fun t ↦ γ t 2) atBot (𝓝 0) ∧
        Tendsto (fun t ↦ γ t 3) atBot atTop ∧
        Tendsto (fun t ↦ γ t 4) atBot atTop ∧
        ODE.alphaLimitSet γ = ∅ ∧
        (∀ (I' : Set ℝ) (δ' : ℝ → EuclideanSpace ℝ (Fin 5)), Convex ℝ I' → t₀ ∈ I' →
          δ' t₀ = lrs1Point u₀ w₀ → IsODE5On v δ' I' → EqOn δ' γ I') := by
  rcases lt_or_ge u₀ 0 with hu₀_neg | hu₀_nn
  · exact subQuarter_small_w_neg hv hu₀ hu₀_neg
  · exact subQuarter_small_w_nonneg hv hu₀ hu₀_nn

end SubQuarterQ1Basin

end Papers.arxiv_2603_13104
