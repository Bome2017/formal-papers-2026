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

public import Papers.arxiv_2603_13104.LRSBackwardSeparatrix

import PaperLib.Analysis.ODE.TwoSidedLimit
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.Real

/-!
# Sharp Backward Classification on `LRS1Set5` in Hořava Gravity

Complete backward-time classification of constrained `LRS1Set5` trajectories for `v ∈ (0, 1)`:

* **Fiber trichotomy (`v ∈ (0, 1 / 4)`)**: for each `u₀ ∈ [-1, 1 / (4 v))`, topological
  connectedness (`isPreconnected_Ioi`, `isPreconnected_Ioo`) and separatrix uniqueness yield a
  unique critical threshold `w_* > lrs1MinN1 u₀` separating backward `Q₁`-convergence
  (`(Σ₊, N₁) → (1, 0)`, `N₂, N₃ → +∞`, `α(γ) = ∅` for `w₀ < w_*`), the backward separatrix
  (`(Σ₊, N₁) → (1 / (4 v), 0)`, `N₂, N₃ → +∞`, `α(γ) = ∅` at `w₀ = w_*`), and finite-time
  backward right-cone blowup (`(Σ₊, N₁, N₂, N₃) → (+∞, +∞, +∞, +∞)` at `T_min⁺` for `w₀ > w_*`).
* **Global backward trichotomy (`v ∈ (0, 1)`)**: every maximal `LRS1Set5` solution undergoes one of
  those three sub-quarter behaviors or finite-time backward left-cone blowup (`Σ₊ → -∞`,
  `N₁, N₂, N₃ → +∞` at `T_min⁺`, universal for `v ∈ [1 / 4, 1)` together with right-cone blowup).

## Main declarations

* `lrs1Set5_backward_fiber_trichotomy`
* `lrs1Set5_exists_subQuarter_separatrix`
* `lrs1Set5_backward_trichotomy`

## Source correspondence

* `main.tex`: `\label{LRS1IXdef}`,
  `\label{lem:LRS3d}` (sharp corrected backward classification).
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2603_13104

section BackwardClassification

private def subQuarterQ1Basin (v u₀ : ℝ) : Set ℝ :=
  {w ∈ Ioi (lrs1MinN1 u₀) |
    ∃ (I : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 5)),
      I.OrdConnected ∧ (0 : ℝ) ∈ I ∧ γ 0 = lrs1Point u₀ w ∧
      (∀ t ∈ I, γ t ∈ LRS1Set5 ∧ HasDerivAt γ (bianchi5VF v (γ t)) t) ∧
      ∃ t ∈ I, t ≤ 0 ∧
        0 < γ t 0 ∧ γ t 0 < 1 / (4 * v) ∧ lrsInvariant (γ t) < (1 / (4 * v)) ^ 2 - 1}

private def subQuarterBlowupBasin (v u₀ : ℝ) : Set ℝ :=
  {w ∈ Ioi (lrs1MinN1 u₀) |
    ∃ (I : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 5)),
      I.OrdConnected ∧ (0 : ℝ) ∈ I ∧ γ 0 = lrs1Point u₀ w ∧
      (∀ t ∈ I, γ t ∈ LRS1Set5 ∧ HasDerivAt γ (bianchi5VF v (γ t)) t) ∧
      ∃ t ∈ I, t ≤ 0 ∧ 1 / (4 * v) < γ t 0}

private lemma mem_subQuarterQ1Basin_of_maximal {v u₀ w : ℝ}
    (hw : lrs1MinN1 u₀ < w) {I : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hI_ord : I.OrdConnected) (ht₀I : (0 : ℝ) ∈ I) (hγ0 : γ 0 = lrs1Point u₀ w)
    (hγ_prop : ∀ t ∈ I, γ t ∈ LRS1Set5 ∧ HasDerivAt γ (bianchi5VF v (γ t)) t)
    (huniq : ∀ (I' : Set ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin 5)), Convex ℝ I' → (0 : ℝ) ∈ I' →
      δ 0 = lrs1Point u₀ w → IsODE5On v δ I' → I' ⊆ I ∧ EqOn δ γ I') :
    w ∈ subQuarterQ1Basin v u₀ ↔
      ∃ t ∈ I, t ≤ 0 ∧
        0 < γ t 0 ∧ γ t 0 < 1 / (4 * v) ∧ lrsInvariant (γ t) < (1 / (4 * v)) ^ 2 - 1 := by
  constructor
  · rintro ⟨_, I', γ', hI'_ord, ht₀I', hγ'0, hγ'_prop, t, htI', ht_le, hO⟩
    let J : Set ℝ := Icc t 0
    have hJ_sub : J ⊆ I' := hI'_ord.out htI' ht₀I'
    have hJ_ode : IsODE5On v γ' J := fun τ hτ ↦ (hγ'_prop τ (hJ_sub hτ)).2.hasDerivWithinAt
    obtain ⟨hJI, hEq⟩ := huniq J γ' (convex_Icc t 0) ⟨ht_le, le_rfl⟩ hγ'0 hJ_ode
    have htJ : t ∈ J := ⟨le_rfl, ht_le⟩
    rw [hEq htJ] at hO
    exact ⟨t, hJI htJ, ht_le, hO⟩
  · exact fun h ↦ ⟨hw, I, γ, hI_ord, ht₀I, hγ0, hγ_prop, h⟩

private lemma mem_subQuarterBlowupBasin_of_maximal {v u₀ w : ℝ}
    (hw : lrs1MinN1 u₀ < w) {I : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hI_ord : I.OrdConnected) (ht₀I : (0 : ℝ) ∈ I) (hγ0 : γ 0 = lrs1Point u₀ w)
    (hγ_prop : ∀ t ∈ I, γ t ∈ LRS1Set5 ∧ HasDerivAt γ (bianchi5VF v (γ t)) t)
    (huniq : ∀ (I' : Set ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin 5)), Convex ℝ I' → (0 : ℝ) ∈ I' →
      δ 0 = lrs1Point u₀ w → IsODE5On v δ I' → I' ⊆ I ∧ EqOn δ γ I') :
    w ∈ subQuarterBlowupBasin v u₀ ↔ ∃ t ∈ I, t ≤ 0 ∧ 1 / (4 * v) < γ t 0 := by
  constructor
  · rintro ⟨_, I', γ', hI'_ord, ht₀I', hγ'0, hγ'_prop, t, htI', ht_le, hO⟩
    let J : Set ℝ := Icc t 0
    have hJ_sub : J ⊆ I' := hI'_ord.out htI' ht₀I'
    have hJ_ode : IsODE5On v γ' J := fun τ hτ ↦ (hγ'_prop τ (hJ_sub hτ)).2.hasDerivWithinAt
    obtain ⟨hJI, hEq⟩ := huniq J γ' (convex_Icc t 0) ⟨ht_le, le_rfl⟩ hγ'0 hJ_ode
    have htJ : t ∈ J := ⟨le_rfl, ht_le⟩
    rw [hEq htJ] at hO
    exact ⟨t, hJI htJ, ht_le, hO⟩
  · exact fun h ↦ ⟨hw, I, γ, hI_ord, ht₀I, hγ0, hγ_prop, h⟩

private lemma isOpen_subQuarter_hit (v u₀ : ℝ) (hv : v ∈ Ioo 0 1)
    {O : Set (EuclideanSpace ℝ (Fin 5))} (hO : IsOpen O) :
    IsOpen {w ∈ Ioi (lrs1MinN1 u₀) |
      ∃ (I : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 5)),
        I.OrdConnected ∧ (0 : ℝ) ∈ I ∧ γ 0 = lrs1Point u₀ w ∧
        (∀ t ∈ I, γ t ∈ LRS1Set5 ∧ HasDerivAt γ (bianchi5VF v (γ t)) t) ∧
        ∃ t ∈ I, t ≤ 0 ∧ γ t ∈ O} := by
  rw [Metric.isOpen_iff]
  rintro w ⟨hw, I', γ', hI'_ord, h0I', hγ'0, hγ'_prop, t, htI', ht_le, htO⟩
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp isOpen_Ioi w hw
  let S : ℝ := -t
  have hS : 0 ≤ S := by dsimp [S]; linarith
  have h0S_eq : (0 : ℝ) - S = t := by dsimp [S]; ring
  obtain ⟨ε, hε, hballO⟩ := Metric.isOpen_iff.mp hO (γ' (0 - S)) (h0S_eq.symm ▸ htO)
  obtain ⟨δy, hδy, hcd⟩ := lrs1Set5_backward_continuous_dependence hv hS hI'_ord h0I'
    (h0S_eq.symm ▸ htI') hγ'0 hγ'_prop hε
  have hcont_w : ContinuousAt (lrs1Point u₀) w :=
    (continuousOn_lrs1Point u₀).continuousAt (IsOpen.mem_nhds isOpen_Ioi hw)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp hcont_w δy hδy
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {w'} hw' ↦ ?_⟩
  rw [Metric.mem_ball] at hw'
  have hw'_J : w' ∈ Ioi (lrs1MinN1 u₀) := hball₁ (hw'.trans_le (min_le_left _ _))
  have hdist_y : ‖lrs1Point u₀ w' - lrs1Point u₀ w‖ < δy := by
    rw [← dist_eq_norm]
    exact hball₂ (hw'.trans_le (min_le_right _ _))
  obtain ⟨I₂, γ₂, _, hI₂_ord, hIci₂, hγ₂0, _, hγ₂_prop, _, _, _, hIcc₂, hdist_S⟩ :=
    hcd (lrs1Point u₀ w') (lrs1Point_mem hw'_J) hdist_y
  have hS_I₂ : (0 : ℝ) - S ∈ I₂ := hIcc₂ ⟨le_rfl, by linarith⟩
  have hγ₂_O : γ₂ (0 - S) ∈ O := hballO (by simpa [Metric.mem_ball, dist_eq_norm] using hdist_S)
  exact ⟨hw'_J, I₂, γ₂, hI₂_ord, hIci₂ le_rfl, hγ₂0, hγ₂_prop,
    0 - S, hS_I₂, by linarith, hγ₂_O⟩

private lemma isOpen_subQuarterQ1Basin {v : ℝ} (hv : v ∈ Ioo 0 1) (u₀ : ℝ) :
    IsOpen (subQuarterQ1Basin v u₀) := by
  let hc := PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ)
  have hinv_cont : Continuous lrsInvariant := by
    rw [lrsInvariant_def]
    exact (((hc 0).pow 2).add ((hc 2).pow 2)).sub continuous_const
  have hO₁ : IsOpen {y : EuclideanSpace ℝ (Fin 5) |
      0 < y 0 ∧ y 0 < 1 / (4 * v) ∧ lrsInvariant y < (1 / (4 * v)) ^ 2 - 1} :=
    (isOpen_lt continuous_const (hc 0)).inter
      ((isOpen_lt (hc 0) continuous_const).inter (isOpen_lt hinv_cont continuous_const))
  exact isOpen_subQuarter_hit v u₀ hv hO₁

private lemma isOpen_subQuarterBlowupBasin {v : ℝ} (hv : v ∈ Ioo 0 1) (u₀ : ℝ) :
    IsOpen (subQuarterBlowupBasin v u₀) := by
  let hc := PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ)
  exact isOpen_subQuarter_hit v u₀ hv (isOpen_lt continuous_const (hc 0))

private lemma disjoint_subQuarterBasins {v : ℝ} (hv : v ∈ Ioo 0 (1 / 4)) (u₀ : ℝ) :
    Disjoint (subQuarterQ1Basin v u₀) (subQuarterBlowupBasin v u₀) := by
  have hv01 : v ∈ Ioo 0 1 := ⟨hv.1, by linarith [hv.2]⟩
  rw [Set.disjoint_left]
  intro w hwA hwB
  obtain ⟨I, γ, _, hI_ord, hIci, hγ0, _, hγ_prop, hI_form, hescape, huniq⟩ :=
    existsUnique_maximal_lrs1Set5 hv01 0 (lrs1Point_mem hwA.1)
  obtain ⟨t₁, ht₁I, ht₁_le, h0_lt, hlt_M, hU_lt⟩ :=
    (mem_subQuarterQ1Basin_of_maximal hwA.1 hI_ord (hIci le_rfl) hγ0 hγ_prop huniq).mp hwA
  obtain ⟨t₂, ht₂I, ht₂_le, hgt_M⟩ :=
    (mem_subQuarterBlowupBasin_of_maximal hwA.1 hI_ord (hIci le_rfl) hγ0 hγ_prop huniq).mp
      hwB
  obtain ⟨hU, -⟩ := lrs1Set5_backward_subQuarter_Q1_of_U_lt hv hI_ord ht₁_le ht₁I hI_form
    hγ_prop hescape h0_lt hlt_M hU_lt
  have h1_lt_M : 1 < 1 / (4 * v) := one_lt_one_div (by linarith [hv.1]) (by linarith [hv.2])
  have hmaxM : max 1 (1 / (4 * v)) = 1 / (4 * v) := max_eq_right h1_lt_M.le
  obtain ⟨T_min, -, hI_eq, -⟩ := lrs1Set5_backward_rightCone_blowup hv01 hI_ord ht₂_le ht₂I
    hI_form hγ_prop hescape (hmaxM.symm ▸ hgt_M.le)
  exact absurd (hU ▸ mem_univ T_min) (by rw [hI_eq]; simp)

private lemma subQuarterQ1Basin_small_w {v : ℝ} (hv : v ∈ Ioo 0 (1 / 4))
    {u₀ : ℝ} (hu₀ : u₀ ∈ Ico (-1) (1 / (4 * v))) :
    ∃ δ > lrs1MinN1 u₀, Ioo (lrs1MinN1 u₀) δ ⊆ subQuarterQ1Basin v u₀ := by
  obtain ⟨δ, hδ_gt, hsmall⟩ := lrs1Set5_backward_subQuarter_Q1_of_small_w hv hu₀
  refine ⟨δ, hδ_gt, fun w hw ↦ ?_⟩
  obtain ⟨γ, hγ0, -, hγ_prop, hu_bot, hw_bot, -⟩ := hsmall w hw 0
  have h1_lt_M : 1 < 1 / (4 * v) := one_lt_one_div (by linarith [hv.1]) (by linarith [hv.2])
  have hM2_pos : 0 < (1 / (4 * v)) ^ 2 - 1 := by nlinarith
  have hU_bot : Tendsto (fun t ↦ lrsInvariant (γ t)) atBot (𝓝 0) := by
    have h1 := ((hu_bot.pow 2).add (hw_bot.pow 2)).sub_const 1
    rw [show (1 : ℝ) ^ 2 + 0 ^ 2 - 1 = 0 by ring] at h1
    exact h1.congr' (Eventually.of_forall fun _ ↦ (lrsInvariant_apply _).symm)
  obtain ⟨t, ht_Ioo, ht_U, ht_le⟩ :=
    ((hu_bot.eventually (Ioo_mem_nhds zero_lt_one h1_lt_M)).and
      ((hU_bot.eventually (Iio_mem_nhds hM2_pos)).and (eventually_le_atBot 0))).exists
  exact ⟨hw.1, univ, γ, ordConnected_univ, mem_univ _, hγ0, fun s _ ↦ hγ_prop s,
    t, mem_univ _, ht_le, ht_Ioo.1, ht_Ioo.2, ht_U⟩

private lemma subQuarterBlowupBasin_large_w {v : ℝ} (hv : v ∈ Ioo 0 (1 / 4))
    {u₀ : ℝ} (hu₀ : u₀ ∈ Ico (-1) (1 / (4 * v))) :
    ∃ W > lrs1MinN1 u₀, Ici W ⊆ subQuarterBlowupBasin v u₀ := by
  obtain ⟨W, hW_gt, hbig⟩ := lrs1Set5_backward_subQuarter_blowup_of_large_w hv hu₀
  refine ⟨W, hW_gt, fun w hw ↦ ?_⟩
  obtain ⟨T_min, γ, hT_lt, hγ0, -, hγ_prop, hu_top, -⟩ := hbig w hw 0
  obtain ⟨t, ht_gt, ht_Ioo⟩ :=
    ((hu_top.eventually (eventually_gt_atTop (1 / (4 * v)))).and (Ioo_mem_nhdsGT hT_lt)).exists
  exact ⟨lt_of_lt_of_le hW_gt hw, Ioi T_min, γ, ordConnected_Ioi, mem_Ioi.mpr hT_lt,
    hγ0, hγ_prop, t, ht_Ioo.1, ht_Ioo.2.le, ht_gt⟩

private lemma shift_maximal_solution {v t₀ : ℝ} {y₀ : EuclideanSpace ℝ (Fin 5)}
    {I₀ : Set ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hI₀_open : IsOpen I₀) (hI₀_ord : I₀.OrdConnected) (hIci₀ : Ici (0 : ℝ) ⊆ I₀)
    (hγ₀0 : γ₀ 0 = y₀)
    (hγ₀_prop : ∀ s ∈ I₀, γ₀ s ∈ LRS1Set5 ∧ HasDerivAt γ₀ (bianchi5VF v (γ₀ s)) s)
    (huniq₀ : ∀ (I' : Set ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin 5)), Convex ℝ I' → (0 : ℝ) ∈ I' →
      δ 0 = y₀ → IsODE5On v δ I' → I' ⊆ I₀ ∧ EqOn δ γ₀ I') :
    let I : Set ℝ := {t : ℝ | t - t₀ ∈ I₀}
    let γ : ℝ → EuclideanSpace ℝ (Fin 5) := fun t ↦ γ₀ (t - t₀)
    IsOpen I ∧ I.OrdConnected ∧ Ici t₀ ⊆ I ∧ γ t₀ = y₀ ∧ IsSolution5On v γ I ∧
      (∀ t ∈ I, γ t ∈ LRS1Set5 ∧ HasDerivAt γ (bianchi5VF v (γ t)) t) ∧
      (∀ (I' : Set ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin 5)), Convex ℝ I' → t₀ ∈ I' →
        δ t₀ = y₀ → IsODE5On v δ I' → I' ⊆ I ∧ EqOn δ γ I') := by
  intro I γ
  have hI_open : IsOpen I := hI₀_open.preimage (continuous_id.sub continuous_const)
  have hI_ord : I.OrdConnected := ⟨fun a ha b hb _ hc ↦
    hI₀_ord.out ha hb ⟨by linarith [hc.1], by linarith [hc.2]⟩⟩
  have hIci : Ici t₀ ⊆ I := fun t ht ↦ hIci₀ (sub_nonneg.mpr ht)
  have hγt₀ : γ t₀ = y₀ := by dsimp [γ]; rw [sub_self, hγ₀0]
  have hγ_prop : ∀ t ∈ I, γ t ∈ LRS1Set5 ∧ HasDerivAt γ (bianchi5VF v (γ t)) t := fun t ht ↦ by
    obtain ⟨hmem, hd⟩ := hγ₀_prop (t - t₀) ht
    have hsub : HasDerivAt (fun τ : ℝ ↦ τ - t₀) 1 t := (hasDerivAt_id' t).sub_const t₀
    exact ⟨hmem, (hd.scomp t hsub).congr_deriv (by rw [one_smul])⟩
  have hγ_sol : IsSolution5On v γ I := fun t ht ↦
    ⟨(hγ_prop t ht).2.hasDerivWithinAt, (hγ_prop t ht).1.1⟩
  have huniq : ∀ (I' : Set ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin 5)), Convex ℝ I' → t₀ ∈ I' →
      δ t₀ = y₀ → IsODE5On v δ I' → I' ⊆ I ∧ EqOn δ γ I' := by
    intro I' δ hI'_conv ht₀I' hδ0 hδ_ode
    let J' : Set ℝ := {s : ℝ | t₀ + s ∈ I'}
    let η : ℝ → EuclideanSpace ℝ (Fin 5) := fun s ↦ δ (t₀ + s)
    have hJ'_conv : Convex ℝ J' := by
      refine convex_iff_ordConnected.mpr ⟨fun a ha b hb _ hc ↦ ?_⟩
      exact hI'_conv.ordConnected.out ha hb ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have h0J' : (0 : ℝ) ∈ J' := by simpa [J'] using ht₀I'
    have hη0 : η 0 = y₀ := by simpa [η] using hδ0
    have hη_ode : IsODE5On v η J' := fun s hs ↦ by
      have hmaps : MapsTo (fun τ : ℝ ↦ t₀ + τ) J' I' := fun _ h ↦ h
      have hadd : HasDerivWithinAt (fun τ : ℝ ↦ t₀ + τ) 1 J' s :=
        ((hasDerivAt_id' s).const_add t₀).hasDerivWithinAt
      exact ((hδ_ode (t₀ + s) hs).scomp s hadd hmaps).congr_deriv (one_smul _ _)
    obtain ⟨hJI₀, hη_eq⟩ := huniq₀ J' η hJ'_conv h0J' hη0 hη_ode
    refine ⟨fun t ht ↦ hJI₀ (show t - t₀ ∈ J' by change t₀ + (t - t₀) ∈ I'; simpa using ht),
      fun t ht ↦ ?_⟩
    have hts : t - t₀ ∈ J' := by change t₀ + (t - t₀) ∈ I'; simpa using ht
    have he := hη_eq hts
    dsimp [η, γ] at he ⊢
    simpa using he
  exact ⟨hI_open, hI_ord, hIci, hγt₀, hγ_sol, hγ_prop, huniq⟩

/-- **Sharp sub-quarter fiber trichotomy**: for every `v ∈ (0, 1 / 4)` and
`u₀ ∈ [-1, 1 / (4 v))`, there is a unique separatrix height `w_* > lrs1MinN1 u₀` on the
`LRS1Set5` fiber over `Σ₊ = u₀`:
* `w₀ ∈ (lrs1MinN1 u₀, w_*)`: global backward `LRS1Set5` solution converging to
  `(Σ₊, N₁) → (1, 0)` with `N₂, N₃ → +∞` and `α(γ) = ∅`;
* `w₀ = w_*`: global backward `LRS1Set5` separatrix with strictly decreasing `Σ₊` on `(-∞, t₀]`,
  converging to `(Σ₊, N₁) → (1 / (4 v), 0)` with `N₂, N₃ → +∞` and `α(γ) = ∅`;
* `w_* < w₀`: finite-time backward blowup `I = (T_min, ∞)` (`T_min < t₀`) with
  `(Σ₊, N₁, N₂, N₃) → (+∞, +∞, +∞, +∞)` as `t → T_min⁺`. -/
theorem lrs1Set5_backward_fiber_trichotomy {v : ℝ} (hv : v ∈ Ioo 0 (1 / 4))
    {u₀ : ℝ} (hu₀ : u₀ ∈ Ico (-1) (1 / (4 * v))) :
    ∃ wstar > lrs1MinN1 u₀, ∀ w₀ > lrs1MinN1 u₀, ∀ t₀ : ℝ,
      ∃ (I : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 5)),
        IsOpen I ∧ I.OrdConnected ∧ Ici t₀ ⊆ I ∧ γ t₀ = lrs1Point u₀ w₀ ∧
        IsSolution5On v γ I ∧
        (∀ t ∈ I, γ t ∈ LRS1Set5 ∧ HasDerivAt γ (bianchi5VF v (γ t)) t) ∧
        (∀ (I' : Set ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin 5)), Convex ℝ I' → t₀ ∈ I' →
          δ t₀ = lrs1Point u₀ w₀ → IsODE5On v δ I' → I' ⊆ I ∧ EqOn δ γ I') ∧
        (w₀ < wstar → I = univ ∧
          Tendsto (fun t ↦ γ t 0) atBot (𝓝 1) ∧
          Tendsto (fun t ↦ γ t 2) atBot (𝓝 0) ∧
          Tendsto (fun t ↦ γ t 3) atBot atTop ∧
          Tendsto (fun t ↦ γ t 4) atBot atTop ∧
          ODE.alphaLimitSet γ = ∅) ∧
        (w₀ = wstar → I = univ ∧
          StrictAntiOn (fun t ↦ γ t 0) (Iic t₀) ∧
          Tendsto (fun t ↦ γ t 0) atBot (𝓝 (1 / (4 * v))) ∧
          Tendsto (fun t ↦ γ t 2) atBot (𝓝 0) ∧
          Tendsto (fun t ↦ γ t 3) atBot atTop ∧
          Tendsto (fun t ↦ γ t 4) atBot atTop ∧
          ODE.alphaLimitSet γ = ∅) ∧
        (wstar < w₀ → ∃ T_min < t₀, I = Ioi T_min ∧
          Tendsto (fun t ↦ γ t 0) (𝓝[>] T_min) atTop ∧
          Tendsto (fun t ↦ γ t 2) (𝓝[>] T_min) atTop ∧
          Tendsto (fun t ↦ γ t 3) (𝓝[>] T_min) atTop ∧
          Tendsto (fun t ↦ γ t 4) (𝓝[>] T_min) atTop) := by
  have hv01 : v ∈ Ioo 0 1 := ⟨hv.1, by linarith [hv.2]⟩
  let J : Set ℝ := Ioi (lrs1MinN1 u₀)
  let A : Set ℝ := subQuarterQ1Basin v u₀
  let B : Set ℝ := subQuarterBlowupBasin v u₀
  have hA_open : IsOpen A := isOpen_subQuarterQ1Basin hv01 u₀
  have hB_open : IsOpen B := isOpen_subQuarterBlowupBasin hv01 u₀
  have hAB_disj : Disjoint A B := disjoint_subQuarterBasins hv u₀
  obtain ⟨δ_small, hδ_gt, hδ_sub⟩ := subQuarterQ1Basin_small_w hv hu₀
  obtain ⟨W_big, hW_gt, hW_sub⟩ := subQuarterBlowupBasin_large_w hv hu₀
  have hJA : (J ∩ A).Nonempty := by
    let w₁ : ℝ := (lrs1MinN1 u₀ + δ_small) / 2
    have hw₁_Ioo : w₁ ∈ Ioo (lrs1MinN1 u₀) δ_small := by dsimp [w₁]; constructor <;> linarith
    exact ⟨w₁, hw₁_Ioo.1, hδ_sub hw₁_Ioo⟩
  have hJB : (J ∩ B).Nonempty := ⟨W_big, hW_gt, hW_sub le_rfl⟩
  have hnot_cov : ¬ J ⊆ A ∪ B := by
    intro hsub
    rcases isPreconnected_Ioi.subset_or_subset hA_open hB_open hAB_disj hsub with hJA' | hJB'
    · obtain ⟨w, hwJ, hwB⟩ := hJB
      exact Set.disjoint_left.mp hAB_disj (hJA' hwJ) hwB
    · obtain ⟨w, hwJ, hwA⟩ := hJA
      exact Set.disjoint_left.mp hAB_disj hwA (hJB' hwJ)
  obtain ⟨wstar, hwstar_J, hwstar_not⟩ := not_subset.mp hnot_cov
  rw [mem_union, not_or] at hwstar_not
  have sep_of_not_mem : ∀ w ∈ J, w ∉ A → w ∉ B →
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin 5),
        γ 0 = lrs1Point u₀ w ∧
        (∀ t : ℝ, γ t ∈ LRS1Set5 ∧ HasDerivAt γ (bianchi5VF v (γ t)) t) ∧
        StrictAntiOn (fun t ↦ γ t 0) (Iic 0) ∧
        Tendsto (fun t ↦ γ t 0) atBot (𝓝 (1 / (4 * v))) := by
    intro w hwJ hwA hwB
    obtain ⟨I₀, γ₀, _, hI₀_ord, hIci₀, hγ₀0, _, hγ₀_prop, hI₀_form, hescape₀, huniq₀⟩ :=
      existsUnique_maximal_lrs1Set5 hv01 0 (lrs1Point_mem hwJ)
    have hnot_A' : ∀ t ∈ I₀, t ≤ 0 →
        ¬ (0 < γ₀ t 0 ∧ γ₀ t 0 < 1 / (4 * v) ∧ lrsInvariant (γ₀ t) < (1 / (4 * v)) ^ 2 - 1) :=
      fun t htI ht_le hO ↦
        hwA ((mem_subQuarterQ1Basin_of_maximal hwJ hI₀_ord (hIci₀ le_rfl) hγ₀0
          hγ₀_prop huniq₀).mpr ⟨t, htI, ht_le, hO⟩)
    have hnot_B' : ∀ t ∈ I₀, t ≤ 0 → ¬ (1 / (4 * v) < γ₀ t 0) := fun t htI ht_le hgt ↦
      hwB ((mem_subQuarterBlowupBasin_of_maximal hwJ hI₀_ord (hIci₀ le_rfl) hγ₀0
        hγ₀_prop huniq₀).mpr ⟨t, htI, ht_le, hgt⟩)
    obtain ⟨hU, hanti, hu_bot, -⟩ :=
      lrs1Set5_backward_subQuarter_separatrix_of_not_mem hv hI₀_ord (hIci₀ le_rfl) hI₀_form
        hγ₀_prop hescape₀ (by rw [hγ₀0, lrs1Point_zero]; exact hu₀.1)
        (by rw [hγ₀0, lrs1Point_zero]; exact hu₀.2) hnot_A' hnot_B'
    exact ⟨γ₀, hγ₀0, fun t ↦ hγ₀_prop t (by simp [hU]), hanti, hu_bot⟩
  have hwstar_uniq : ∀ w ∈ J, w ∉ A → w ∉ B → w = wstar := by
    intro w hwJ hwA hwB
    obtain ⟨γ₁, hγ₁0, hγ₁_prop, hanti₁, hlim₁⟩ := sep_of_not_mem w hwJ hwA hwB
    obtain ⟨γ₂, hγ₂0, hγ₂_prop, hanti₂, hlim₂⟩ :=
      sep_of_not_mem wstar hwstar_J hwstar_not.1 hwstar_not.2
    obtain ⟨c, hc⟩ := separatrix_orbit_unique_of_tendsto hv hγ₁_prop hγ₂_prop hlim₁ hlim₂
    have hc0 : c = 0 := by
      rcases lt_trichotomy c 0 with hlt | rfl | hgt
      · have h0 : γ₁ c 0 = γ₁ 0 0 := by
          rw [← zero_add c, ← hc 0, hγ₂0, hγ₁0, lrs1Point_zero, lrs1Point_zero]
        exact absurd h0 (hanti₁ (mem_Iic.mpr hlt.le) (mem_Iic.mpr le_rfl) hlt).ne'
      · rfl
      · have h0 : γ₂ (-c) 0 = γ₂ 0 0 := by
          rw [hc (-c), neg_add_cancel, hγ₁0, hγ₂0, lrs1Point_zero, lrs1Point_zero]
        have hnc : -c < 0 := by linarith
        exact absurd h0 (hanti₂ (mem_Iic.mpr hnc.le) (mem_Iic.mpr le_rfl) hnc).ne'
    have hpt : lrs1Point u₀ w = lrs1Point u₀ wstar := by
      rw [← hγ₁0, ← hγ₂0, hc 0, zero_add, hc0]
    have hw_eq := congrArg (fun y : EuclideanSpace ℝ (Fin 5) ↦ y 2) hpt
    simpa only [lrs1Point_two] using hw_eq
  have hleft_A : Ioo (lrs1MinN1 u₀) wstar ⊆ A := by
    have hcov : Ioo (lrs1MinN1 u₀) wstar ⊆ A ∪ B := fun w hw ↦ by
      by_contra hnot
      rw [mem_union, not_or] at hnot
      exact hw.2.ne (hwstar_uniq w hw.1 hnot.1 hnot.2)
    have hmeet : (Ioo (lrs1MinN1 u₀) wstar ∩ A).Nonempty := by
      let m : ℝ := (lrs1MinN1 u₀ + min wstar δ_small) / 2
      have hm_lt : lrs1MinN1 u₀ < min wstar δ_small := lt_min hwstar_J hδ_gt
      exact ⟨m, ⟨by dsimp [m]; linarith, by dsimp [m]; linarith [min_le_left wstar δ_small]⟩,
        hδ_sub ⟨by dsimp [m]; linarith, by dsimp [m]; linarith [min_le_right wstar δ_small]⟩⟩
    exact isPreconnected_Ioo.subset_left_of_subset_union hA_open hB_open hAB_disj hcov hmeet
  have hright_B : Ioi wstar ⊆ B := by
    have hcov : Ioi wstar ⊆ A ∪ B := fun w hw ↦ by
      by_contra hnot
      rw [mem_union, not_or] at hnot
      exact hw.ne' (hwstar_uniq w (lt_trans hwstar_J hw) hnot.1 hnot.2)
    have hmeet : (Ioi wstar ∩ B).Nonempty := by
      let m : ℝ := max (wstar + 1) W_big
      exact ⟨m, lt_of_lt_of_le (by linarith) (le_max_left (wstar + 1) W_big),
        hW_sub (le_max_right _ _)⟩
    exact isPreconnected_Ioi.subset_right_of_subset_union hA_open hB_open hAB_disj hcov hmeet
  refine ⟨wstar, hwstar_J, fun w₀ hw₀ t₀ ↦ ?_⟩
  obtain ⟨I₀, γ₀, hI₀_open, hI₀_ord, hIci₀, hγ₀0, hγ₀_sol, hγ₀_prop, hI₀_form, hescape₀, huniq₀⟩ :=
    existsUnique_maximal_lrs1Set5 hv01 0 (lrs1Point_mem hw₀)
  obtain ⟨hI_open, hI_ord, hIci, hγt₀, hγ_sol, hγ_prop, huniq⟩ :=
    shift_maximal_solution (t₀ := t₀) hI₀_open hI₀_ord hIci₀ hγ₀0 hγ₀_prop huniq₀
  let I : Set ℝ := {t : ℝ | t - t₀ ∈ I₀}
  let γ : ℝ → EuclideanSpace ℝ (Fin 5) := fun t ↦ γ₀ (t - t₀)
  have hshift_bot : Tendsto (fun t : ℝ ↦ t - t₀) atBot atBot :=
    tendsto_atBot.mpr fun b ↦ eventually_atBot.mpr ⟨b + t₀, fun t ht ↦ by linarith⟩
  have hα_shift : ODE.alphaLimitSet γ = ODE.alphaLimitSet γ₀ := by
    have heq : γ = fun t ↦ γ₀ (-t₀ + t) := by ext t; dsimp [γ]; rw [sub_eq_neg_add]
    rw [heq]
    exact ODE.alphaLimitSet_shift γ₀ (-t₀)
  refine ⟨I, γ, hI_open, hI_ord, hIci, hγt₀, hγ_sol, hγ_prop, huniq, ?_, ?_, ?_⟩
  · intro hlt
    have hwA : w₀ ∈ A := hleft_A ⟨hw₀, hlt⟩
    obtain ⟨t₁, ht₁I, ht₁_le, h0_lt, hlt_M, hU_lt⟩ :=
      (mem_subQuarterQ1Basin_of_maximal hw₀ hI₀_ord (hIci₀ le_rfl) hγ₀0 hγ₀_prop
        huniq₀).mp hwA
    obtain ⟨hU, hu_bot, hw_bot, hz_bot, hw4_bot, hα_empty⟩ :=
      lrs1Set5_backward_subQuarter_Q1_of_U_lt hv hI₀_ord ht₁_le ht₁I hI₀_form hγ₀_prop hescape₀
        h0_lt hlt_M hU_lt
    have hI_eq : I = univ := by ext t; simp [I, hU]
    exact ⟨hI_eq, hu_bot.comp hshift_bot, hw_bot.comp hshift_bot, hz_bot.comp hshift_bot,
      hw4_bot.comp hshift_bot, hα_shift.trans hα_empty⟩
  · intro heq
    have hnotA : w₀ ∉ A := heq ▸ hwstar_not.1
    have hnotB : w₀ ∉ B := heq ▸ hwstar_not.2
    have hnot_A' : ∀ t ∈ I₀, t ≤ 0 →
        ¬ (0 < γ₀ t 0 ∧ γ₀ t 0 < 1 / (4 * v) ∧ lrsInvariant (γ₀ t) < (1 / (4 * v)) ^ 2 - 1) :=
      fun t htI ht_le hO ↦ hnotA ((mem_subQuarterQ1Basin_of_maximal hw₀ hI₀_ord
        (hIci₀ le_rfl) hγ₀0 hγ₀_prop huniq₀).mpr ⟨t, htI, ht_le, hO⟩)
    have hnot_B' : ∀ t ∈ I₀, t ≤ 0 → ¬ (1 / (4 * v) < γ₀ t 0) := fun t htI ht_le hgt ↦
      hnotB ((mem_subQuarterBlowupBasin_of_maximal hw₀ hI₀_ord (hIci₀ le_rfl) hγ₀0
        hγ₀_prop huniq₀).mpr ⟨t, htI, ht_le, hgt⟩)
    obtain ⟨hU, hanti, hu_bot, hw_bot, hz_bot, hw4_bot, hα_empty⟩ :=
      lrs1Set5_backward_subQuarter_separatrix_of_not_mem hv hI₀_ord (hIci₀ le_rfl) hI₀_form
        hγ₀_prop hescape₀ (by rw [hγ₀0, lrs1Point_zero]; exact hu₀.1)
        (by rw [hγ₀0, lrs1Point_zero]; exact hu₀.2) hnot_A' hnot_B'
    have hI_eq : I = univ := by ext t; simp [I, hU]
    have hanti_t : StrictAntiOn (fun t ↦ γ t 0) (Iic t₀) := fun a ha b hb hab ↦
      hanti (sub_nonpos.mpr ha) (sub_nonpos.mpr hb) (by linarith)
    exact ⟨hI_eq, hanti_t, hu_bot.comp hshift_bot, hw_bot.comp hshift_bot,
      hz_bot.comp hshift_bot, hw4_bot.comp hshift_bot, hα_shift.trans hα_empty⟩
  · intro hgt
    have hwB : w₀ ∈ B := hright_B hgt
    obtain ⟨t₂, ht₂I, ht₂_le, hgt_M⟩ :=
      (mem_subQuarterBlowupBasin_of_maximal hw₀ hI₀_ord (hIci₀ le_rfl) hγ₀0 hγ₀_prop
        huniq₀).mp hwB
    have h1_lt_M : 1 < 1 / (4 * v) := one_lt_one_div (by linarith [hv.1]) (by linarith [hv.2])
    have hmaxM : max 1 (1 / (4 * v)) = 1 / (4 * v) := max_eq_right h1_lt_M.le
    obtain ⟨T_min₀, hT₀_lt, hI₀_eq, -, -, hu_top, hw_top, hz_top, hw4_top⟩ :=
      lrs1Set5_backward_rightCone_blowup hv01 hI₀_ord ht₂_le ht₂I hI₀_form hγ₀_prop hescape₀
        (hmaxM.symm ▸ hgt_M.le)
    let T_min : ℝ := T_min₀ + t₀
    have hT_lt : T_min < t₀ := by dsimp [T_min]; linarith
    have hI_eq : I = Ioi T_min := by
      ext t; simp only [I, hI₀_eq, mem_ofPred_eq, mem_Ioi, T_min]
      constructor <;> intro h <;> linarith
    have hmap : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝[>] T_min) (𝓝[>] T_min₀) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝 T_min) (𝓝 T_min₀) := by
          rw [← show T_min - t₀ = T_min₀ by dsimp [T_min]; ring]
          exact (continuousAt_id.sub continuousAt_const).tendsto
        exact hcont.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        dsimp [T_min] at ht
        exact mem_Ioi.mpr (by linarith [mem_Ioi.mp ht])
    exact ⟨T_min, hT_lt, hI_eq, hu_top.comp hmap, hw_top.comp hmap, hz_top.comp hmap,
      hw4_top.comp hmap⟩

/-- Existence of the sub-quarter backward separatrix on `LRS1Set5` for every `v ∈ (0, 1 / 4)` and
`u₀ ∈ [-1, 1 / (4 v))`. -/
theorem lrs1Set5_exists_subQuarter_separatrix {v : ℝ} (hv : v ∈ Ioo 0 (1 / 4))
    {u₀ : ℝ} (hu₀ : u₀ ∈ Ico (-1) (1 / (4 * v))) :
    ∃ wstar > lrs1MinN1 u₀, ∀ t₀ : ℝ,
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin 5),
        γ t₀ = lrs1Point u₀ wstar ∧ IsSolution5On v γ univ ∧
        (∀ t : ℝ, γ t ∈ LRS1Set5 ∧ HasDerivAt γ (bianchi5VF v (γ t)) t) ∧
        StrictAntiOn (fun t ↦ γ t 0) (Iic t₀) ∧
        Tendsto (fun t ↦ γ t 0) atBot (𝓝 (1 / (4 * v))) ∧
        Tendsto (fun t ↦ γ t 2) atBot (𝓝 0) ∧
        Tendsto (fun t ↦ γ t 3) atBot atTop ∧
        Tendsto (fun t ↦ γ t 4) atBot atTop ∧
        ODE.alphaLimitSet γ = ∅ := by
  obtain ⟨wstar, hwstar_gt, hfib⟩ := lrs1Set5_backward_fiber_trichotomy hv hu₀
  refine ⟨wstar, hwstar_gt, fun t₀ ↦ ?_⟩
  obtain ⟨I, γ, _, _, _, hγt₀, hγ_sol, hγ_prop, -, -, hsep, -⟩ := hfib wstar hwstar_gt t₀
  obtain ⟨hU, hanti, hu_bot, hw_bot, hz_bot, hw4_bot, hα⟩ := hsep rfl
  exact ⟨γ, hγt₀, hU ▸ hγ_sol, fun t ↦ hγ_prop t (by simp [hU]), hanti, hu_bot, hw_bot, hz_bot,
    hw4_bot, hα⟩

/-- **Global backward classification on `LRS1Set5` (`v ∈ (0, 1)`)**: every maximal `LRS1Set5`
solution `(I, γ)` starting at `(t₀, y₀)` satisfies one of four regimes:
1. sub-quarter (`v < 1 / 4`) global `Q₁`-convergence `(Σ₊, N₁) → (1, 0)` with `N₂, N₃ → +∞`,
   `α(γ) = ∅`;
2. sub-quarter (`v < 1 / 4`) global separatrix `(Σ₊, N₁) → (1 / (4 v), 0)` with `N₂, N₃ → +∞`,
   `α(γ) = ∅`;
3. finite-time backward right-cone blowup `I = (T_min, ∞)` (`T_min < t₀`) with
   `(Σ₊, N₁, N₂, N₃) → (+∞, +∞, +∞, +∞)` as `t → T_min⁺`; or
4. finite-time backward left-cone blowup `I = (T_min, ∞)` (`T_min < t₀`) with
   `Σ₊ → -∞` and `N₁, N₂, N₃ → +∞` as `t → T_min⁺`. -/
theorem lrs1Set5_backward_trichotomy {v : ℝ} (hv : v ∈ Ioo 0 1) (t₀ : ℝ)
    {y₀ : EuclideanSpace ℝ (Fin 5)} (hy₀ : y₀ ∈ LRS1Set5) :
    ∃ (I : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 5)),
      IsOpen I ∧ I.OrdConnected ∧ Ici t₀ ⊆ I ∧ γ t₀ = y₀ ∧
      IsSolution5On v γ I ∧
      (∀ t ∈ I, γ t ∈ LRS1Set5 ∧ HasDerivAt γ (bianchi5VF v (γ t)) t) ∧
      (∀ (I' : Set ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin 5)), Convex ℝ I' → t₀ ∈ I' →
        δ t₀ = y₀ → IsODE5On v δ I' → I' ⊆ I ∧ EqOn δ γ I') ∧
      ((v < 1 / 4 ∧ I = univ ∧
          Tendsto (fun t ↦ γ t 0) atBot (𝓝 1) ∧
          Tendsto (fun t ↦ γ t 2) atBot (𝓝 0) ∧
          Tendsto (fun t ↦ γ t 3) atBot atTop ∧
          Tendsto (fun t ↦ γ t 4) atBot atTop ∧
          ODE.alphaLimitSet γ = ∅) ∨
        (v < 1 / 4 ∧ I = univ ∧
          Tendsto (fun t ↦ γ t 0) atBot (𝓝 (1 / (4 * v))) ∧
          Tendsto (fun t ↦ γ t 2) atBot (𝓝 0) ∧
          Tendsto (fun t ↦ γ t 3) atBot atTop ∧
          Tendsto (fun t ↦ γ t 4) atBot atTop ∧
          ODE.alphaLimitSet γ = ∅) ∨
        (∃ T_min < t₀, I = Ioi T_min ∧
          Tendsto (fun t ↦ γ t 0) (𝓝[>] T_min) atTop ∧
          Tendsto (fun t ↦ γ t 2) (𝓝[>] T_min) atTop ∧
          Tendsto (fun t ↦ γ t 3) (𝓝[>] T_min) atTop ∧
          Tendsto (fun t ↦ γ t 4) (𝓝[>] T_min) atTop) ∨
        (∃ T_min < t₀, I = Ioi T_min ∧
          Tendsto (fun t ↦ γ t 0) (𝓝[>] T_min) atBot ∧
          Tendsto (fun t ↦ γ t 2) (𝓝[>] T_min) atTop ∧
          Tendsto (fun t ↦ γ t 3) (𝓝[>] T_min) atTop ∧
          Tendsto (fun t ↦ γ t 4) (𝓝[>] T_min) atTop)) := by
  by_cases hv_ge : 1 / 4 ≤ v
  · obtain ⟨T_min, γ, hT_lt, hγ0, hγ_sol, hγ_prop, h0_lim, hw_top, hz_top, hw4_top, huniq⟩ :=
      lrs1Set5_backward_critical_supercritical ⟨hv_ge, hv.2⟩ t₀ hy₀
    refine ⟨Ioi T_min, γ, isOpen_Ioi, ordConnected_Ioi,
      fun _ ht ↦ mem_Ioi.mpr (lt_of_lt_of_le hT_lt ht), hγ0, hγ_sol, hγ_prop, huniq, ?_⟩
    rcases h0_lim with hu_top | hu_bot
    · exact Or.inr (Or.inr (Or.inl ⟨T_min, hT_lt, rfl, hu_top, hw_top, hz_top, hw4_top⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨T_min, hT_lt, rfl, hu_bot, hw_top, hz_top, hw4_top⟩))
  · push Not at hv_ge
    have hv_sub : v ∈ Ioo 0 (1 / 4) := ⟨hv.1, hv_ge⟩
    have h1_lt_M : 1 < 1 / (4 * v) := one_lt_one_div (by linarith [hv.1]) (by linarith [hv_ge])
    have hmaxM : max 1 (1 / (4 * v)) = 1 / (4 * v) := max_eq_right h1_lt_M.le
    obtain ⟨I, γ, hI_open, hI_ord, hIci, hγt₀, hγ_sol, hγ_prop, hI_form, hescape, huniq⟩ :=
      existsUnique_maximal_lrs1Set5 hv t₀ hy₀
    have finish_mid : ∀ t₁ ∈ I, t₁ ≤ t₀ → -1 ≤ γ t₁ 0 → γ t₁ 0 < 1 / (4 * v) →
        (v < 1 / 4 ∧ I = univ ∧ Tendsto (fun t ↦ γ t 0) atBot (𝓝 1) ∧
          Tendsto (fun t ↦ γ t 2) atBot (𝓝 0) ∧ Tendsto (fun t ↦ γ t 3) atBot atTop ∧
          Tendsto (fun t ↦ γ t 4) atBot atTop ∧ ODE.alphaLimitSet γ = ∅) ∨
        (v < 1 / 4 ∧ I = univ ∧ Tendsto (fun t ↦ γ t 0) atBot (𝓝 (1 / (4 * v))) ∧
          Tendsto (fun t ↦ γ t 2) atBot (𝓝 0) ∧ Tendsto (fun t ↦ γ t 3) atBot atTop ∧
          Tendsto (fun t ↦ γ t 4) atBot atTop ∧ ODE.alphaLimitSet γ = ∅) ∨
        (∃ T_min < t₀, I = Ioi T_min ∧ Tendsto (fun t ↦ γ t 0) (𝓝[>] T_min) atTop ∧
          Tendsto (fun t ↦ γ t 2) (𝓝[>] T_min) atTop ∧
          Tendsto (fun t ↦ γ t 3) (𝓝[>] T_min) atTop ∧
          Tendsto (fun t ↦ γ t 4) (𝓝[>] T_min) atTop) := by
      intro t₁ ht₁I ht₁_le hge_m1 hlt_M
      obtain ⟨hw₁, hy₁_eq⟩ := lrs1Point_eq_of_mem_lrs1Set5 (hγ_prop t₁ ht₁I).1
      obtain ⟨wstar, -, hfib⟩ := lrs1Set5_backward_fiber_trichotomy hv_sub ⟨hge_m1, hlt_M⟩
      obtain ⟨I₁, γ₁, _, hI₁_ord, hIci₁, hγ₁0, _, hγ₁_prop, huniq₁, hQ1, hsep, hblow⟩ :=
        hfib (γ t₁ 2) hw₁ t₁
      have hcc_sub : Icc t₁ t₀ ⊆ I := hI_ord.out ht₁I (hIci le_rfl)
      have hcc_eq : EqOn γ γ₁ (Icc t₁ t₀) :=
        (huniq₁ (Icc t₁ t₀) γ (convex_Icc t₁ t₀) (left_mem_Icc.mpr ht₁_le) hy₁_eq
          fun t ht ↦ (hγ_prop t (hcc_sub ht)).2.hasDerivWithinAt).2
      have hγ₁t₀ : γ₁ t₀ = y₀ := by
        rw [← hcc_eq ⟨ht₁_le, le_rfl⟩, hγt₀]
      obtain ⟨hI₁I, hγ₁_eq⟩ := huniq I₁ γ₁ hI₁_ord.convex (hIci₁ ht₁_le) hγ₁t₀
        fun t ht ↦ (hγ₁_prop t ht).2.hasDerivWithinAt
      obtain ⟨hII₁, hγ_eq₁⟩ := huniq₁ I γ hI_ord.convex ht₁I hy₁_eq
        fun t ht ↦ (hγ_prop t ht).2.hasDerivWithinAt
      have hI_eq : I = I₁ := subset_antisymm hII₁ hI₁I
      have hγ_eq : ∀ t ∈ I, γ t = γ₁ t := fun t ht ↦ hγ_eq₁ ht
      rcases lt_trichotomy (γ t₁ 2) wstar with hlt | heq | hgt
      · obtain ⟨hU, hu_bot, hw_bot, hz_bot, hw4_bot, hα⟩ := hQ1 hlt
        have hI_univ : I = univ := hI_eq.trans hU
        have hfun : γ = γ₁ := funext fun t ↦ hγ_eq t (by simp [hI_univ])
        exact Or.inl ⟨hv_ge, hI_univ, hfun ▸ hu_bot, hfun ▸ hw_bot, hfun ▸ hz_bot,
          hfun ▸ hw4_bot, hfun ▸ hα⟩
      · obtain ⟨hU, -, hu_bot, hw_bot, hz_bot, hw4_bot, hα⟩ := hsep heq
        have hI_univ : I = univ := hI_eq.trans hU
        have hfun : γ = γ₁ := funext fun t ↦ hγ_eq t (by simp [hI_univ])
        exact Or.inr (Or.inl ⟨hv_ge, hI_univ, hfun ▸ hu_bot, hfun ▸ hw_bot, hfun ▸ hz_bot,
          hfun ▸ hw4_bot, hfun ▸ hα⟩)
      · obtain ⟨T_min, hT_lt₁, hI₁_eq, hu_top, hw_top, hz_top, hw4_top⟩ := hblow hgt
        have hT_lt : T_min < t₀ := lt_of_lt_of_le hT_lt₁ ht₁_le
        have hI_oi : I = Ioi T_min := hI_eq.trans hI₁_eq
        have hev : ∀ᶠ t in 𝓝[>] T_min, γ t = γ₁ t := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact hγ_eq t (hI_oi ▸ ht)
        exact Or.inr (Or.inr ⟨T_min, hT_lt, hI_oi,
          hu_top.congr' (hev.mono fun _ h ↦ by dsimp; rw [h]),
          hw_top.congr' (hev.mono fun _ h ↦ by dsimp; rw [h]),
          hz_top.congr' (hev.mono fun _ h ↦ by dsimp; rw [h]),
          hw4_top.congr' (hev.mono fun _ h ↦ by dsimp; rw [h])⟩)
    refine ⟨I, γ, hI_open, hI_ord, hIci, hγt₀, hγ_sol, hγ_prop, huniq, ?_⟩
    rcases lt_or_ge (γ t₀ 0) (-1) with _ | hge_m1
    · rcases lrs1Set5_backward_leftCone_dichotomy hv hI_ord (hIci le_rfl) hI_form hγ_prop
          hescape with ⟨t₁, ht₁I, ht₁_le, hge_m1⟩ |
          ⟨T_min, hT_lt, hI_eq, -, hu_bot, hw_top, hz_top, hw4_top⟩
      · rcases lt_or_ge (γ t₁ 0) (1 / (4 * v)) with hlt_M | hge_M
        · rcases finish_mid t₁ ht₁I ht₁_le hge_m1 hlt_M with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
        · obtain ⟨T_min, hT_lt₁, hI_eq, -, -, hu_top, hw_top, hz_top, hw4_top⟩ :=
            lrs1Set5_backward_rightCone_blowup hv hI_ord ht₁_le ht₁I hI_form hγ_prop hescape
              (hmaxM.symm ▸ hge_M)
          exact Or.inr (Or.inr (Or.inl ⟨T_min, hT_lt₁, hI_eq,
            hu_top, hw_top, hz_top, hw4_top⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨T_min, hT_lt, hI_eq, hu_bot, hw_top, hz_top, hw4_top⟩))
    · rcases lt_or_ge (γ t₀ 0) (1 / (4 * v)) with hlt_M | hge_M
      · rcases finish_mid t₀ (hIci le_rfl) le_rfl hge_m1 hlt_M with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
      · obtain ⟨T_min, hT_lt, hI_eq, -, -, hu_top, hw_top, hz_top, hw4_top⟩ :=
          lrs1Set5_backward_rightCone_blowup hv hI_ord le_rfl (hIci le_rfl) hI_form hγ_prop
            hescape (hmaxM.symm ▸ hge_M)
        exact Or.inr (Or.inr (Or.inl ⟨T_min, hT_lt, hI_eq, hu_top, hw_top, hz_top, hw4_top⟩))

end BackwardClassification

end Papers.arxiv_2603_13104
