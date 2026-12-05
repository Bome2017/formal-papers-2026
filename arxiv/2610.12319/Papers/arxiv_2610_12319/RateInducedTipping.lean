module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hennessy, Nikola Popović, Zak
   Sattar, "A minimal model for rate-induced tipping to extinction", arXiv:2610.12319 (v1),
   https://arxiv.org/abs/2610.12319. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.ODE.Basic
public import Papers.arxiv_2610_12319.CanardCrossing
public import Papers.arxiv_2610_12319.TippingThresholds

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.CompactExit
import PaperLib.Analysis.ODE.PlanarEquilibrium
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Rate-Induced Tipping, Critical Threshold Dichotomy, and Extinction

Formalizes Proposition 5 (`\label{prop:critical rate}`, `main.tex:348-360, 381, 543-559`) of
`main.tex`: tracking (`prop5_tracking`, `r < rCrit`), singular
canard crossing (`prop5_canard`, `r = rCrit`), finite-time tipping (`prop5_tipping`,
`r > rCrit`), fast-fiber heteroclinic jump onto `S_{0,\phi}^0`
(`prop5_fast_fiber_to_critManifold0`), extinction (`prop5_extinction_on_critManifold0`), and the
combined Proposition 5 (`prop5_critical_rate`). Verified under standard Lean axioms.
-/

public section

open Filter Metric Set Topology
open scoped Asymptotics

namespace Papers.arxiv_2610_12319

/-! ### 1. Open Ramped Reduced Domain and Barrier Helpers -/

/-- Open domain in the `(u, \phi)` plane on which `\eqref{eq-9}` is `C^1` and forward-confined
within `S_{0,\phi}^{1,a}` (`0 < \phi < 1`, `u_F(\phi) < u`, and `\phi u < 1`). -/
def tippingDomain (a : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 < z.2 ∧ z.2 < 1 ∧ foldU a z.2 < z.1 ∧ z.2 * z.1 < 1}

theorem tippingDomain_def (a : ℝ) :
    tippingDomain a = {z | 0 < z.2 ∧ z.2 < 1 ∧ foldU a z.2 < z.1 ∧ z.2 * z.1 < 1} := (rfl)

@[simp, grind =]
theorem mem_tippingDomain_iff {a : ℝ} {z : ℝ × ℝ} :
    z ∈ tippingDomain a ↔ 0 < z.2 ∧ z.2 < 1 ∧ foldU a z.2 < z.1 ∧ z.2 * z.1 < 1 := Iff.rfl

theorem isOpen_tippingDomain (a : ℝ) : IsOpen (tippingDomain a) :=
  (show tippingDomain a = ({z : ℝ × ℝ | 0 < z.2} ∩ {z | z.2 < 1}) ∩
      ({z | 1 + a * z.2 < z.1 * (2 * z.2)} ∩ {z | z.2 * z.1 < 1}) from Set.ext fun z ↦ by
    simp only [mem_tippingDomain_iff, mem_inter_iff, Set.mem_ofPred_eq, and_assoc, foldU_def]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
      div_lt_iff₀ (by positivity)) ▸ ((isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd continuous_const)).inter ((isOpen_lt (by fun_prop)
    (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const))

theorem rampedReducedFlow_contDiffOn_tippingDomain (a r : ℝ) :
    ContDiffOn ℝ 1 (rampedReducedFlow a r) (tippingDomain a) :=
  (funext fun z : ℝ × ℝ ↦ by simp [rampedReducedFlow_def, rampedReducedPreyFlow_def] :
    rampedReducedFlow a r = fun z ↦ ((z.1 - a) * ((1 - z.2 * z.1) * (z.1 - 1) + r * z.1) /
      (1 + a * z.2 - 2 * z.2 * z.1), r)) ▸ (ContDiffOn.div (by fun_prop) (by fun_prop) fun z hz ↦
    by obtain ⟨hφ, -, hf, -⟩ := mem_tippingDomain_iff.mp hz
       rw [foldU_def, div_lt_iff₀ (by positivity)] at hf; linarith).prodMk contDiffOn_const

theorem rampedReducedFlow_locallyLipschitzOn_tippingDomain (a r : ℝ) :
    LocallyLipschitzOn (tippingDomain a) (rampedReducedFlow a r) := fun z hz ↦ by
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp (isOpen_tippingDomain a) z hz
  obtain ⟨K, t, ht, hlip⟩ := ((rampedReducedFlow_contDiffOn_tippingDomain a r).mono
    hsub).locallyLipschitzOn (convex_ball z ρ) (Metric.mem_ball_self hρ)
  rw [Metric.isOpen_ball.nhdsWithin_eq (Metric.mem_ball_self hρ)] at ht
  exact ⟨K, t, nhdsWithin_le_nhds ht, hlip⟩

private lemma nhdsLT_le_Icc {a b : ℝ} (hab : a < b) : 𝓝[<] b ≤ 𝓝[Icc a b] b :=
  nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hab) fun _ h ↦ ⟨h.1.le, h.2.le⟩)

private lemma lt_of_hasDerivWithinAt_neg_on_zero {y : ℝ → ℝ} {a b : ℝ}
    (hyc : ContinuousOn y (Icc a b)) (hya : y a < 0)
    (hneg : ∀ t ∈ Ioc a b, y t = 0 → ∃ d, HasDerivWithinAt y d (Icc a t) t ∧ d < 0) :
    ∀ t ∈ Icc a b, y t < 0 := by
  by_contra! ⟨t₁, ht₁, hyt₁⟩; let t₀ := sInf (Icc a b ∩ y ⁻¹' Ici 0)
  have hbd : BddBelow (Icc a b ∩ y ⁻¹' Ici 0) := ⟨a, fun _ h ↦ h.1.1⟩
  have ht₀ := (hyc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
    ⟨t₁, ht₁, hyt₁⟩ hbd
  have hlt : ∀ s ∈ Ico a t₀, y s < 0 := fun s hs ↦ not_le.mp fun hle ↦
    hs.2.not_ge (csInf_le hbd ⟨⟨hs.1, hs.2.le.trans ht₀.1.2⟩, hle⟩)
  have hgt : a < t₀ := lt_of_le_of_ne ht₀.1.1 fun h ↦ absurd (h ▸ ht₀.2 : 0 ≤ y a) hya.not_ge
  have heq : y t₀ = 0 := le_antisymm (le_of_tendsto ((hyc.mono (Icc_subset_Icc_right ht₀.1.2) t₀
    ⟨hgt.le, le_rfl⟩).mono_left (nhdsLT_le_Icc hgt)) (mem_of_superset (Ioo_mem_nhdsLT hgt)
      fun s hs ↦ (hlt s ⟨hs.1.le, hs.2⟩).le)) ht₀.2
  obtain ⟨d, hd, hdn⟩ := hneg t₀ ⟨hgt, ht₀.1.2⟩ heq
  exact hdn.not_ge (ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hgt) fun _ h ↦
      ⟨⟨h.1.le, h.2.le⟩, h.2.ne⟩))) (mem_of_superset (Ioo_mem_nhdsLT hgt) fun s hs ↦ by
    rw [Set.mem_ofPred_eq, slope_def_field, heq, sub_zero]
    exact div_nonneg_of_nonpos (hlt s ⟨hs.1.le, hs.2⟩).le (sub_nonpos.mpr hs.2.le)))

private lemma isIntegralCurveOn_fst {a r : ℝ} {γ : ℝ → ℝ × ℝ} {s : Set ℝ}
    (hode : IsIntegralCurveOn γ (fun _ ↦ rampedReducedFlow a r) s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun τ ↦ (γ τ).1) (rampedReducedPreyFlow a r (γ t)) s t :=
  ((hasFDerivAt_fst (p := γ t)).comp_hasDerivWithinAt t (hasDerivWithinAt_iff_hasFDerivWithinAt
    |>.mpr (hode t ht))).congr_deriv (by simp [rampedReducedFlow_def])

private lemma isIntegralCurveOn_snd {a r : ℝ} {γ : ℝ → ℝ × ℝ} {s : Set ℝ}
    (hode : IsIntegralCurveOn γ (fun _ ↦ rampedReducedFlow a r) s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun τ ↦ (γ τ).2) r s t :=
  ((hasFDerivAt_snd (p := γ t)).comp_hasDerivWithinAt t (hasDerivWithinAt_iff_hasFDerivWithinAt
    |>.mpr (hode t ht))).congr_deriv (by simp [rampedReducedFlow_def])

private lemma rampedReducedPreyFlow_neg_of_ge_one {a r u φ : ℝ} (ha1 : a < 1) (hr0 : 0 < r)
    (hmem : (u, φ) ∈ tippingDomain a) (hu1 : 1 ≤ u) : rampedReducedPreyFlow a r (u, φ) < 0 := by
  obtain ⟨hφ, -, hfold, hφu⟩ := mem_tippingDomain_iff.mp hmem
  rw [foldU_def, div_lt_iff₀ (by positivity)] at hfold; rw [rampedReducedPreyFlow_apply]
  exact div_neg_of_pos_of_neg (mul_pos (by linarith) (by
    nlinarith [mul_nonneg (sub_nonneg.mpr hφu.le) (sub_nonneg.mpr hu1), hr0])) (by linarith)

private lemma sol_Ico_setup {a r φ₀ T : ℝ} {γ : ℝ → ℝ × ℝ} (ha1 : a < 1) (hr0 : 0 < r)
    (hx : ODE.IsForwardODESolIco (rampedReducedFlow a r) (tippingDomain a) (1, φ₀) T γ) :
    IsIntegralCurveOn γ (fun _ ↦ rampedReducedFlow a r) (Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, (γ t).2 = φ₀ + r * t) ∧
      (∀ t ∈ Ico 0 T, (γ t).1 ≤ 1) ∧ (∀ t ∈ Ioo 0 T, (γ t).1 < 1) := by
  have hode : IsIntegralCurveOn γ (fun _ ↦ rampedReducedFlow a r) (Ico 0 T) :=
    fun t ht ↦ (hx.hasDerivWithinAt ht).hasFDerivWithinAt
  have hle1 : ∀ t ∈ Ico 0 T, (γ t).1 ≤ 1 := ODE.le_of_hasDerivWithinAt_nonpos_of_gt
    (continuous_fst.comp_continuousOn hx.continuousOn) (fun s hs ↦ ((hasFDerivAt_fst (p := γ s)
      ).comp_hasDerivWithinAt s (hx.hasDerivWithinAt_Ici hs)).congr_deriv
      (by simp [rampedReducedFlow_def])) (by simp [hx.apply_zero])
    (fun s hs hgt ↦ (rampedReducedPreyFlow_neg_of_ge_one ha1 hr0 (hx.mem_domain hs) hgt.le).le)
  have hc : ContinuousOn (fun τ ↦ (γ τ).2 - r * τ) (Ico 0 T) :=
    (continuous_snd.comp_continuousOn hx.continuousOn).sub (by fun_prop)
  have hd : ∀ s ∈ interior (Ico 0 T), HasDerivWithinAt (fun τ ↦ (γ τ).2 - r * τ) 0
      (interior (Ico 0 T)) s := fun s hs ↦ (((isIntegralCurveOn_snd hode (interior_subset hs)
    ).sub ((hasDerivAt_id' s).const_mul r).hasDerivWithinAt).congr_deriv (by ring)).mono
    interior_subset
  refine ⟨hode, fun t ht ↦ eq_add_of_sub_eq <| by
    linarith [antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T) hc hd (fun _ _ ↦ le_rfl)
      ⟨le_rfl, hx.pos⟩ ht ht.1, monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 T) hc hd
      (fun _ _ ↦ le_rfl) ⟨le_rfl, hx.pos⟩ ht ht.1, (by simp [hx.apply_zero] : (γ 0).2 = φ₀)],
    hle1, fun t ht ↦ lt_of_le_of_ne (hle1 t ⟨ht.1.le, ht.2⟩) fun h1 ↦
    (rampedReducedPreyFlow_neg_of_ge_one ha1 hr0 (hx.mem_domain ⟨ht.1.le, ht.2⟩) h1.ge).ne
      (IsLocalMax.hasDerivAt_eq_zero (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
        (hle1 s (Ioo_subset_Ico_self hs)).trans_eq h1.symm) ((isIntegralCurveOn_fst hode
        ⟨ht.1.le, ht.2⟩).hasDerivAt (Ico_mem_nhds ht.1 ht.2)))⟩

private lemma foldU_sub_eq {a φ₁ φ₂ : ℝ} (h1 : φ₁ ≠ 0) (h2 : φ₂ ≠ 0) :
    foldU a φ₁ - foldU a φ₂ = (φ₂ - φ₁) / (2 * φ₁ * φ₂) := by
  rw [foldU_def, foldU_def]; field_simp [h1, h2]; ring

private lemma foldU_strictAntiOn (a : ℝ) : StrictAntiOn (foldU a) (Ioi 0) := fun _ h1 _ h2 hlt ↦ by
  linarith [foldU_sub_eq (a := a) (mem_Ioi.mp h1).ne' (mem_Ioi.mp h2).ne',
    div_pos (sub_pos.mpr hlt) (mul_pos (mul_pos zero_lt_two h1) h2)]

private lemma foldU_hasDerivAt (a : ℝ) {φ : ℝ} (hφ : φ ≠ 0) :
    HasDerivAt (foldU a) (-(1 : ℝ) / (2 * φ ^ 2)) φ :=
  (show foldU a = fun t : ℝ ↦ (1 + a * t) / (2 * t) from funext (foldU_def a)) ▸
    ((((hasDerivAt_id' φ).const_mul a).const_add 1).div ((hasDerivAt_id' φ).const_mul 2)
      (mul_ne_zero two_ne_zero hφ)).congr_deriv (by field_simp [hφ]; ring)

private lemma fsUPlus_lt_of_foldU {a r u φ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r)
    (hr : r ≤ sepRateBound a) (hφ0 : 0 < φ) (hφ : φ ≤ fsPhiPlus a r) (hfold : foldU a φ < u) :
    fsUPlus a r < u := by
  rw [fsUPlus_eq_foldU (by linarith [(fsUPlus_bounds ha0 ha1 hr0
    (hr.trans sepRateBound_le_fsRateBound)).1])]
  exact ((foldU_strictAntiOn a).antitoneOn hφ0 (hφ0.trans_le hφ) hφ).trans_lt hfold

private lemma sepDiff_barrier_signed {a r c σ τ₀ τ₁ : ℝ} {γ : ℝ → ℝ × ℝ} {s : Set ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r) (hr : r ≤ sepRateBound a) (hc0 : 0 < c)
    (hσ : σ = 1 ∨ σ = -1) (hsub : Icc τ₀ τ₁ ⊆ s)
    (hode : IsIntegralCurveOn γ (fun _ ↦ rampedReducedFlow a r) s)
    (hmem : ∀ t ∈ Icc τ₀ τ₁, fsUPlus a r < (γ t).1 ∧ (γ t).1 ≤ 1 ∧ 0 < (γ t).2 ∧
      (γ t).2 < 1 ∧ foldU a (γ t).2 < (γ t).1)
    (h0 : c < σ * ((γ τ₀).2 - sepPhi a r (γ τ₀).1)) :
    ∀ t ∈ Icc τ₀ τ₁, c < σ * ((γ t).2 - sepPhi a r (γ t).1) := fun t ht ↦ by
  have hsep := (isSeparatrixGraph_iff.mp (sepPhi_spec ha0 ha1 hr0 hr)).2
  have hγc := ContinuousOn.mono (fun u hu ↦ (hode u hu).continuousWithinAt) hsub
  linarith [lt_of_hasDerivWithinAt_neg_on_zero (y := fun u ↦ c - σ * ((γ u).2 - sepPhi a r (γ u).1))
    (continuousOn_const.sub (continuousOn_const.mul ((continuous_snd.comp_continuousOn hγc).sub
      (hsep.1.comp (continuous_fst.comp_continuousOn hγc) fun u hu ↦
        ⟨(hmem u hu).1.le, (hmem u hu).2.1.trans (by linarith)⟩)))) (by linarith)
    (fun u hu _ ↦ by
      obtain ⟨hu_lo, hu1, hφ0, hφ1, hfold⟩ := hmem u ⟨hu.1.le, hu.2⟩
      have hsu := hsub ⟨hu.1.le, hu.2⟩; rw [foldU_def, div_lt_iff₀ (by positivity)] at hfold
      obtain ⟨hz_s, hs_d⟩ := hsep.2 (γ u).1 ⟨hu_lo, hu1.trans (by linarith)⟩
      have hz := mem_sepDomain_iff.mpr ⟨hu_lo, by linarith, by linarith, hφ1⟩
      have hsp := (sepDomain_mem_properties ha0 ha1 hr0 hr hz).2.2.2.2.2
      refine ⟨_, ((((isIntegralCurveOn_snd hode hsu).sub (hs_d.comp_hasDerivWithinAt u
        (isIntegralCurveOn_fst hode hsu))).const_mul σ).const_sub c).mono
        ((Icc_subset_Icc_right hu.2).trans hsub), ?_⟩
      rw [show rampedReducedPreyFlow a r (γ u) = r / sepRHS a r (γ u).1 (γ u).2 by
        rw [← Prod.mk.eta (p := γ u), rampedReducedPreyFlow_apply, sepRHS_def, sepDen_def,
          div_div_eq_mul_div, mul_div_mul_left _ _ hr0.ne'],
        show r - sepRHS a r (γ u).1 (sepPhi a r (γ u).1) * (r / sepRHS a r (γ u).1 (γ u).2) =
          r * (sepRHS a r (γ u).1 (γ u).2 - sepRHS a r (γ u).1 (sepPhi a r (γ u).1)) /
            sepRHS a r (γ u).1 (γ u).2 by field_simp [hsp.2.ne]]
      rcases hσ with rfl | rfl <;> [linarith [div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hr0
        (sub_neg.mpr (sepRHS_strictAnti_phi ha0 ha1 hr0 hr hz_s hz (by linarith)))) hsp.2];
        linarith [div_neg_of_pos_of_neg (mul_pos hr0 (sub_pos.mpr
          (sepRHS_strictAnti_phi ha0 ha1 hr0 hr hz hz_s (by linarith)))) hsp.2]]) t ht]

private lemma sepDiff_barrier_of_tipping {a r φ₀ c σ T T_join : ℝ} {x : ℝ → ℝ × ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r) (hr : r ≤ sepRateBound a) (hc0 : 0 < c)
    (hσ : σ = 1 ∨ σ = -1) (hx0 : x 0 = (1, φ₀)) (hdom : ∀ s ∈ Ico 0 T, x s ∈ tippingDomain a)
    (hode : IsIntegralCurveOn x (fun _ ↦ rampedReducedFlow a r) (Ico 0 T))
    (hle1 : ∀ s ∈ Ico 0 T, (x s).1 ≤ 1) (hsnd : ∀ s ∈ Ico 0 T, (x s).2 = φ₀ + r * s)
    (hjoin : φ₀ + r * T_join ≤ fsPhiPlus a r) (h0 : c < σ * (φ₀ - phiCross a r)) :
    (∀ s ∈ Ico 0 T, s ≤ T_join → fsUPlus a r < (x s).1) ∧
      ∀ t ∈ Ico 0 T, t ≤ T_join → c < σ * ((x t).2 - sepPhi a r (x t).1) :=
  have hu : ∀ s ∈ Ico 0 T, s ≤ T_join → fsUPlus a r < (x s).1 := fun s hs hsl ↦
    have hp := mem_tippingDomain_iff.mp (hdom s hs)
    fsUPlus_lt_of_foldU ha0 ha1 hr0 hr hp.1
      (hsnd s hs ▸ by linarith [hjoin, mul_le_mul_of_nonneg_left hsl hr0.le]) hp.2.2.1
  ⟨hu, fun t ht htl ↦ let hsub : Icc 0 t ⊆ Ico 0 T := fun _ h ↦ ⟨h.1, h.2.trans_lt ht.2⟩
    sepDiff_barrier_signed (s := Ico 0 T) ha0 ha1 hr0 hr hc0 hσ hsub hode (fun s hs ↦
      have hp := mem_tippingDomain_iff.mp (hdom s (hsub hs))
      ⟨hu s (hsub hs) (hs.2.trans htl), hle1 s (hsub hs), hp.1, hp.2.1, hp.2.2.1⟩)
    (by rw [hx0, ← phiCross_eq_sepPhi hr0.ne']; exact h0) t ⟨ht.1, le_rfl⟩⟩

private lemma lift_critManifold1_attr {a δ r T : ℝ} {γ : ℝ → ℝ × ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hr0 : 0 < r) (hγ0 : γ 0 = (1, phiMinDelta a δ))
    (hdom : ∀ τ ∈ Ico 0 T, γ τ ∈ tippingDomain a)
    (hode : IsIntegralCurveOn γ (fun _ ↦ rampedReducedFlow a r) (Ico 0 T))
    (hsnd : ∀ τ ∈ Ico 0 T, (γ τ).2 = phiMinDelta a δ + r * τ)
    (hT_hi : phiMinDelta a δ + r * T ≤ phiMaxDelta δ) :
    let Γ : ℝ → ℝ × ℝ × ℝ := fun τ ↦ ((γ τ).1, critGraph a (γ τ).2 (γ τ).1, (γ τ).2)
    Γ 0 = extEqS a (phiMinDelta a δ) ∧ ∀ τ ∈ Ico 0 T, Γ τ ∈ extCritManifold1Attr a ∧
      (Γ τ).2.2 ∈ Ico (phiMinDelta a δ) (phiMaxDelta δ) ∧
      (0 : ℝ) = (Γ τ).1 * (1 - (Γ τ).2.2 * (Γ τ).1) * ((Γ τ).1 - a) - (Γ τ).1 * (Γ τ).2.1 ∧
      HasDerivWithinAt (fun t ↦ (Γ t).2.1) ((Γ τ).2.1 * ((Γ τ).1 - 1)) (Ico 0 T) τ ∧
      HasDerivWithinAt (fun t ↦ (Γ t).2.2) (rampedRate a δ r (Γ τ).2.2) (Ico 0 T) τ := by
  have hstrip : ∀ τ ∈ Ico 0 T, (γ τ).2 ∈ Ico (phiMinDelta a δ) (phiMaxDelta δ) := fun τ hτ ↦
    hsnd τ hτ ▸ ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  have h3 := prop3_lift_critManifold1 hode (fun τ hτ ↦ by
    obtain ⟨hφ, -, hf, -⟩ := mem_tippingDomain_iff.mp (hdom τ hτ)
    rw [foldU_def, div_lt_iff₀ (by positivity)] at hf; linarith) hstrip
  refine ⟨by dsimp only; rw [hγ0, critGraph_def, extEqS_apply]; simp, fun τ hτ ↦ ?_⟩
  obtain ⟨hφ0, hφ1, hf, hφu⟩ := mem_tippingDomain_iff.mp (hdom τ hτ)
  have hfa := (foldU_bounds_of_unit ha0 ha1 hφ0 hφ1).1
  have hv : 0 ≤ critGraph a (γ τ).2 (γ τ).1 := (critGraph_def a _ _).symm ▸
    mul_nonneg (sub_nonneg.mpr hφu.le) (sub_nonneg.mpr (hfa.le.trans hf.le))
  exact ⟨mem_extCritManifold1Attr_iff.mpr ⟨mem_extCritManifold1_iff.mpr
    ⟨(ha0.trans hfa |>.trans hf).le, hv, critGraph_def _ _ _⟩, hf⟩, hstrip τ hτ, h3 τ hτ⟩

private lemma fsPhiPlus_lt_phiMaxDelta {a δ r : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hδ : δ < tippingDeltaBound a) (hr0 : 0 < r) (hr : r ≤ sepRateBound a) :
    fsPhiPlus a r < phiMaxDelta δ := by
  have hδ_fs := hδ.trans_le (tippingDeltaBound_def a ▸ (min_le_right _ _).trans (min_le_right _ _))
  have hm := (fsPhiPlus_strictMono ha0 ha1).monotoneOn ⟨hr0.le, hr.trans
    sepRateBound_le_fsRateBound⟩ ⟨(sepRateBound_pos ha1).le, sepRateBound_le_fsRateBound⟩ hr
  rw [phiMaxDelta_def, phiMax_def]; linarith

private lemma phiMinDelta_bounds {a δ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hδ0 : 0 < δ)
    (hδ : δ < tippingDeltaBound a) : 0 < phiMinDelta a δ ∧ phiMin a < phiMinDelta a δ ∧
      phiMinDelta a δ < phiMaxDelta δ ∧ phiMaxDelta δ < 1 ∧
      (1, phiMinDelta a δ) ∈ tippingDomain a := by
  have hδ_h := hδ.trans_le (tippingDeltaBound_def a ▸ (min_le_right _ _).trans (min_le_left _ _))
  have hgt : phiMin a < phiMinDelta a δ := by rw [phiMinDelta_def]; linarith
  have hpos : 0 < phiMinDelta a δ := by linarith [(phiMin_mem_Ioo ha0 ha1).1]
  have ⟨hlt, hmax1⟩ : phiMinDelta a δ < phiMaxDelta δ ∧ phiMaxDelta δ < 1 := by
    rw [phiMinDelta_def, phiMaxDelta_def, phiMax_def]; exact ⟨by linarith, by linarith⟩
  exact ⟨hpos, hgt, hlt, hmax1, mem_tippingDomain_iff.mpr
    ⟨hpos, hlt.trans hmax1, (foldU_vs_one ha1 hpos).2.1.mp hgt, by linarith⟩⟩

/-! ### 2. Regime 1: Tracking (`prop5_tracking`) -/

private lemma tracking_fold_gap {a δ r T_max : ℝ} {x : ℝ → ℝ × ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hδ0 : 0 < δ) (hδ : δ < tippingDeltaBound a) (hr0 : 0 < r) (hr : r < rCrit a δ)
    (hmin_pos : 0 < phiMinDelta a δ) (hmin_gt : phiMin a < phiMinDelta a δ)
    (hmin_lt_max : phiMinDelta a δ < phiMaxDelta δ) (hmax_lt1 : phiMaxDelta δ < 1)
    (hx_sol : ODE.IsForwardODESolIco (rampedReducedFlow a r) (tippingDomain a)
      (1, phiMinDelta a δ) T_max x) (hle1 : ∀ t ∈ Ico 0 T_max, (x t).1 ≤ 1)
    (hsnd : ∀ t ∈ Ico 0 T_max, (x t).2 = phiMinDelta a δ + r * t)
    (hφ_strip : ∀ t ∈ Ico 0 T_max, (x t).2 ∈ Ico (phiMinDelta a δ) (phiMaxDelta δ)) :
    ∃ ρ_trap > 0, ∀ t ∈ Ico 0 T_max, foldU a (x t).2 + ρ_trap ≤ (x t).1 := by
  have hδ_crit := hδ.trans_le (tippingDeltaBound_le_deltaCritBound a)
  have hr_sep := (hr.trans (rCrit_lt_sepRateBound ha0 ha1 hδ0 hδ_crit)).le
  set φj : ℝ := max (phiMinDelta a δ) (fsPhiPlus a r); let tj := (φj - phiMinDelta a δ) / r
  have hst1 : ∃ ρ₁ > 0, ∀ t ∈ Ico 0 T_max, t ≤ tj → foldU a (x t).2 + ρ₁ ≤ (x t).1 := by
    rcases le_or_gt (fsPhiPlus a r) (phiMinDelta a δ) with hle_m | hlt_m
    · have hlt1 := (foldU_vs_one ha1 hmin_pos).2.1.mp hmin_gt
      refine ⟨(1 - foldU a (phiMinDelta a δ)) / 2, half_pos (sub_pos.mpr hlt1), fun t ht htl ↦ ?_⟩
      rw [le_antisymm (htl.trans_eq (by dsimp [tj, φj]; rw [max_eq_left hle_m]; simp)) ht.1,
        hx_sol.apply_zero]; linarith only [hlt1]
    · have hΔ₀ := sub_pos.mpr
        ((phiCross_lt_phiMinDelta_iff ha0 ha1 hδ0.le hδ_crit.le hr0.le hr_sep).mpr hr)
      obtain ⟨hu_gt, hbar⟩ := sepDiff_barrier_of_tipping (T_join := tj) ha0 ha1 hr0 hr_sep
        (half_pos hΔ₀) (Or.inl rfl) hx_sol.apply_zero (fun _ ↦ hx_sol.mem_domain)
        (fun _ hs ↦ (hx_sol.hasDerivWithinAt hs).hasFDerivWithinAt) hle1 hsnd
        (by dsimp [tj, φj]; rw [max_eq_right hlt_m.le]; field_simp [hr0.ne']; linarith)
        (by linarith only [hΔ₀])
      refine ⟨(phiMinDelta a δ - phiCross a r) / 4, by positivity, fun t ht htl ↦ ?_⟩
      have hm := ((isSeparatrixGraph_iff.mp (sepPhi_spec ha0 ha1 hr0 hr_sep)).2.2 (x t).1
        ⟨hu_gt t ht htl, (hle1 t ht).trans (by linarith [hr0])⟩).1
      have hsp := sepDomain_mem_properties ha0 ha1 hr0 hr_sep hm
      have hp := mem_tippingDomain_iff.mp (hx_sol.mem_domain ht)
      have hgap : (phiMinDelta a δ - phiCross a r) / 4 * (2 * sepPhi a r (x t).1 * (x t).2) <
          (x t).2 - sepPhi a r (x t).1 := by
        nlinarith [hbar t ht htl, hΔ₀, show 2 * sepPhi a r (x t).1 * (x t).2 < 2 by
          nlinarith [hsp.2.2.1, (mem_sepDomain_iff.mp hm).2.2.2, hp.2.1, hp.1]]
      rw [← lt_div_iff₀ (mul_pos (mul_pos zero_lt_two hsp.2.2.1) hp.1),
        ← foldU_sub_eq (a := a) hsp.2.2.1.ne' hp.1.ne'] at hgap; linarith only [hgap, hsp.2.2.2.2.1]
  obtain ⟨ρ₁, hρ₁, hst1⟩ := hst1
  rcases le_or_gt T_max tj with hle_j | hlt_j
  · exact ⟨ρ₁, hρ₁, fun t ht ↦ hst1 t ht (ht.2.le.trans hle_j)⟩
  have htj : 0 ≤ tj := div_nonneg (sub_nonneg.mpr (le_max_left _ _)) hr0.le
  have hφj_lt := max_lt hmin_lt_max (fsPhiPlus_lt_phiMaxDelta ha0 ha1 hδ hr0 hr_sep)
  have hφj_p : 0 < φj := hmin_pos.trans_le (le_max_left _ _)
  have hφ_eq : phiMinDelta a δ + r * tj = φj := by dsimp [tj]; field_simp [hr0.ne']; ring
  set mg := (x tj).1 - foldU a φj with hmg_def
  have hmg : 0 < mg := sub_pos.mpr <| ((hsnd tj ⟨htj, hlt_j⟩).trans hφ_eq) ▸
    (mem_tippingDomain_iff.mp (hx_sol.mem_domain ⟨htj, hlt_j⟩)).2.2.1
  set Mu := (r + 1) / (φj * mg) with hMu_def; have hMu : 0 < Mu := by positivity
  have hx_ode : IsIntegralCurveOn x (fun _ ↦ rampedReducedFlow a r) (Ico 0 T_max) :=
    fun t ht ↦ (hx_sol.hasDerivWithinAt ht).hasFDerivWithinAt
  set η := min ((phiMaxDelta δ - φj) / 2) (r * mg / (4 * Mu))
  have hη : 0 < η := lt_min (half_pos (sub_pos.mpr hφj_lt)) (by positivity)
  set tη := tj + η / r with htη_def
  have hMl : ∀ s ≤ tη, Mu * (s - tj) ≤ mg / 4 := fun s hs ↦
    (mul_le_mul_of_nonneg_left (by rw [htη_def] at hs; linarith) hMu.le).trans
      ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (min_le_right _ _) hr0.le)
        hMu.le).trans_eq (by rw [hMu_def]; field_simp [hφj_p.ne', hmg.ne', hr0.ne']))
  have hfold_le : ∀ t ∈ Ico tj T_max, foldU a (x t).2 ≤ foldU a φj := fun t ht ↦
    have ht0 : t ∈ Ico 0 T_max := ⟨htj.trans ht.1, ht.2⟩
    (foldU_strictAntiOn a).antitoneOn hφj_p (hmin_pos.trans_le (hφ_strip t ht0).1)
      (hsnd t ht0 ▸ hφ_eq ▸ by nlinarith [ht.1, hr0])
  have h2a : ∀ t ∈ Ico tj T_max, t ≤ tη → foldU a φj + mg / 2 < (x t).1 := fun t ht htle ↦ by
    have hsub : Icc tj t ⊆ Ico 0 T_max := fun s hs ↦ ⟨htj.trans hs.1, hs.2.trans_lt ht.2⟩
    linarith [lt_of_hasDerivWithinAt_neg_on_zero
      (y := fun s ↦ (x tj).1 - mg / 4 - Mu * (s - tj) - (x s).1)
      (ContinuousOn.sub (by fun_prop) (continuous_fst.comp_continuousOn
        (hx_sol.continuousOn.mono hsub))) (by rw [hmg_def]; linarith) (fun s hs hys ↦ by
        have hs_ico := hsub ⟨hs.1.le, hs.2⟩; have hms := hMl s (hs.2.trans htle)
        have hp := mem_tippingDomain_iff.mp (hx_sol.mem_domain hs_ico)
        have hφ_lo : φj ≤ (x s).2 := hsnd s hs_ico ▸ hφ_eq ▸ by nlinarith [hs.1, hr0]
        have hφs := hφj_p.trans_le hφ_lo
        have hmul : 1 + a * (x s).2 - 2 * (x s).2 * (x s).1 ≤ -(φj * mg) := by
          have h1 := (foldU_strictAntiOn a).antitoneOn hφj_p hφs hφ_lo
          rw [foldU_def, div_le_iff₀ (mul_pos zero_lt_two hφs)] at h1
          rw [hmg_def] at hys; nlinarith [hφ_lo, hmg]
        refine ⟨_, (((((hasDerivAt_id' s).sub_const tj).const_mul Mu).const_sub
          ((x tj).1 - mg / 4)).hasDerivWithinAt.sub ((isIntegralCurveOn_fst hx_ode
          hs_ico).mono ((Icc_subset_Icc_right hs.2).trans hsub))), ?_⟩
        rw [← Prod.mk.eta (p := x s), rampedReducedPreyFlow_apply, sub_neg, mul_one,
          lt_div_iff_of_neg (by linarith [mul_pos hφj_p hmg])]
        have hQ : (1 - (x s).2 * (x s).1) * ((x s).1 - 1) + r * (x s).1 ≤ r := by
          nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hp.2.2.2).le
            (sub_nonpos.mpr (hle1 s hs_ico)), hr0, hle1 s hs_ico]
        nlinarith [mul_le_mul_of_nonneg_left hQ (sub_pos.mpr ((foldU_bounds_of_unit ha0 ha1
          hφs hp.2.1).1.trans hp.2.2.1)).le, ha0, hle1 s hs_ico, hr0,
          mul_le_mul_of_nonneg_left hmul hMu.le,
          show Mu * (φj * mg) = r + 1 from by rw [hMu_def]; field_simp [hφj_p.ne', hmg.ne']])
      t ⟨ht.1, le_rfl⟩, hMl t htle, hmg_def]
  have hpost : ∃ ρ₂ > 0, ∀ t ∈ Ico tη T_max, foldU a (x t).2 + ρ₂ ≤ (x t).1 := by
    by_cases htη : tη < T_max
    · have hφ_η : phiMinDelta a δ + r * tη = φj + η := by
        rw [htη_def, mul_add, ← add_assoc, hφ_eq, mul_div_cancel₀ _ hr0.ne']
      obtain ⟨ρ₀, hρ₀, hnear⟩ := rampedReducedPreyFlow_pos_near_fold (φ := φj + η) ha0 ha1 hr0
        hr_sep ((le_max_right _ _).trans_lt (by linarith [hη]))
        (by linarith [(min_le_left _ _ : η ≤ _), hφj_lt]) hmax_lt1
      let ρ₂ := min (ρ₀ / 2) (mg / 4)
      have htj_η : tj < tη := htη_def ▸ lt_add_of_pos_right _ (div_pos hη hr0)
      refine ⟨ρ₂, by positivity, fun t ht ↦ ?_⟩
      have hsub : Icc tη t ⊆ Ico 0 T_max :=
        fun s hs ↦ ⟨htj.trans (htj_η.le.trans hs.1), hs.2.trans_lt ht.2⟩
      have hfd := fun s (hs : s ∈ Icc tη t) ↦ (foldU_hasDerivAt a
        (hmin_pos.trans_le (hφ_strip s (hsub hs)).1).ne').comp_hasDerivWithinAt s
        ((isIntegralCurveOn_snd hx_ode (hsub hs)).mono hsub)
      linarith only [lt_of_hasDerivWithinAt_neg_on_zero
        (y := fun s ↦ foldU a (x s).2 + ρ₂ - (x s).1)
        ((ContinuousOn.add (fun s hs ↦ (hfd s hs).continuousWithinAt) continuousOn_const).sub
          (continuous_fst.comp_continuousOn (hx_sol.continuousOn.mono hsub)))
        (by linarith only [h2a tη ⟨htj_η.le, htη⟩ le_rfl, hfold_le tη ⟨htj_η.le, htη⟩,
          (min_le_right _ _ : ρ₂ ≤ _), hmg])
        (fun s hs hys ↦ by
          have hs_ico := hsub ⟨hs.1.le, hs.2⟩
          have hφ_ge : φj + η ≤ (x s).2 := by
            linarith only [hsnd s hs_ico, hφ_η, mul_le_mul_of_nonneg_left hs.1.le hr0.le]
          have hdu : 0 < rampedReducedPreyFlow a r (x s) := Prod.mk.eta (p := x s) ▸
            hnear (x s).2 ⟨hφ_ge, (hφ_strip s hs_ico).2.le⟩ (x s).1
              ⟨by linarith only [hys, lt_min (half_pos hρ₀) (by positivity : 0 < mg / 4)],
                by linarith only [hys, (min_le_left _ _ : ρ₂ ≤ _), hρ₀]⟩
          have hneg := mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_lt_zero.mpr one_pos)
            (mul_pos zero_lt_two (sq_pos_of_pos (hmin_pos.trans_le (hφ_strip s hs_ico).1)))) hr0
          exact ⟨_, (((hfd s ⟨hs.1.le, hs.2⟩).add_const ρ₂).sub ((isIntegralCurveOn_fst hx_ode
            hs_ico).mono hsub)).mono (Icc_subset_Icc_right hs.2), by linarith only [hdu, hneg]⟩)
        t ⟨ht.1, le_rfl⟩]
    · exact ⟨1, one_pos, fun t ht ↦ absurd (ht.1.trans_lt ht.2) htη⟩
  obtain ⟨ρ₂, hρ₂, h2b⟩ := hpost
  refine ⟨min ρ₁ (min (mg / 2) ρ₂), lt_min hρ₁ (lt_min (by positivity) hρ₂), fun t ht ↦ ?_⟩
  have hmr := min_le_right ρ₁ (min (mg / 2) ρ₂)
  rcases le_or_gt t tj with h1 | h1 <;> [linarith [hst1 t ht h1, min_le_left ρ₁ (min (mg/2) ρ₂)];
    rcases le_or_gt t tη with h2 | h2 <;> [linarith [hfold_le t ⟨h1.le, ht.2⟩,
      h2a t ⟨h1.le, ht.2⟩ h2, hmr, min_le_left (mg / 2) ρ₂];
      linarith [h2b t ⟨h2.le, ht.2⟩, hmr, min_le_right (mg / 2) ρ₂]]]

/-- **Proposition 5, item 1 (Tracking)**: for `0 < a < 1`, `0 < \delta < \delta_{\mathrm{tip}}(a)`,
and `0 < r < r_{\mathrm{crit}}(a, \delta)`, the trajectory `\gamma_I` of `\eqref{eq-9}` starting at
`(1, \phi_{\min,\delta})` remains strictly inside `S_{0,\phi}^{1,a}` (`u_F(\phi) < u \le 1`) for
all `\tau \in [0, (\phi_{\max,\delta} - \phi_{\min,\delta}) / r]`, covering the entire ramp
`\phi \in (\phi_{\min,\delta}, \phi_{\max,\delta})` on `S_{0,\phi}^{1,a}`. -/
theorem prop5_tracking {a δ r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hδ0 : 0 < δ)
    (hδ : δ < tippingDeltaBound a) (hr0 : 0 < r) (hr : r < rCrit a δ) :
    let T_end := (phiMaxDelta δ - phiMinDelta a δ) / r;
    0 < T_end ∧ ∃ γ : ℝ → ℝ × ℝ,
      γ 0 = (1, phiMinDelta a δ) ∧
      (∀ τ ∈ Icc 0 T_end, (γ τ).2 = phiMinDelta a δ + r * τ) ∧
      IsIntegralCurveOn γ (fun _ ↦ rampedReducedFlow a r) (Icc 0 T_end) ∧
      (∀ τ ∈ Icc 0 T_end, foldU a (γ τ).2 < (γ τ).1 ∧ (γ τ).1 ≤ 1 ∧
        (0 < τ → (γ τ).1 < 1) ∧ 0 < critGraph a (γ τ).2 (γ τ).1) ∧
      (let Γ : ℝ → ℝ × ℝ × ℝ := fun τ ↦ ((γ τ).1, critGraph a (γ τ).2 (γ τ).1, (γ τ).2);
        Γ 0 = extEqS a (phiMinDelta a δ) ∧
        (∀ τ ∈ Ico 0 T_end, Γ τ ∈ extCritManifold1Attr a ∧
          (Γ τ).2.2 ∈ Ico (phiMinDelta a δ) (phiMaxDelta δ) ∧
          (0 : ℝ) = (Γ τ).1 * (1 - (Γ τ).2.2 * (Γ τ).1) * ((Γ τ).1 - a) -
            (Γ τ).1 * (Γ τ).2.1 ∧
          HasDerivWithinAt (fun t ↦ (Γ t).2.1) ((Γ τ).2.1 * ((Γ τ).1 - 1)) (Ico 0 T_end) τ ∧
          HasDerivWithinAt (fun t ↦ (Γ t).2.2) (rampedRate a δ r (Γ τ).2.2) (Ico 0 T_end) τ) ∧
        (fun τ ↦ (γ τ).2) '' Ioo 0 T_end = Ioo (phiMinDelta a δ) (phiMaxDelta δ)) := by
  obtain ⟨hmin_pos, hmin_gt, hmin_lt_max, hmax_lt1, hx₀_dom⟩ := phiMinDelta_bounds ha0 ha1 hδ0 hδ
  let T_end := (phiMaxDelta δ - phiMinDelta a δ) / r
  have hT_end_pos : 0 < T_end := div_pos (sub_pos.mpr hmin_lt_max) hr0
  have hT_end_mul : phiMinDelta a δ + r * T_end = phiMaxDelta δ := by
    rw [mul_div_cancel₀ _ hr0.ne', add_sub_cancel]
  have hsol_end : ∃ T' > T_end, ∃ γ : ℝ → ℝ × ℝ, ODE.IsForwardODESolIco (rampedReducedFlow a r)
      (tippingDomain a) (1, phiMinDelta a δ) T' γ := by
    rcases ODE.exists_globalForwardODESol_or_compact_exit (isOpen_tippingDomain a)
        (rampedReducedFlow_locallyLipschitzOn_tippingDomain a r) hx₀_dom with
      ⟨x, hx, -⟩ | ⟨T_max, -, x, -, hx_sol, -, hexit⟩
    · exact ⟨T_end + 1, lt_add_one _, x, hx.restrict_Ico (by linarith [hT_end_pos])⟩
    · refine (lt_or_ge T_end T_max).elim (fun hT ↦ ⟨T_max, hT, x, hx_sol⟩) fun hT ↦ False.elim ?_
      obtain ⟨-, hsnd, hle1, -⟩ := sol_Ico_setup ha1 hr0 hx_sol
      have hφ_strip : ∀ t ∈ Ico 0 T_max, (x t).2 ∈ Ico (phiMinDelta a δ) (phiMaxDelta δ) :=
        fun t ht ↦ hsnd t ht ▸ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      obtain ⟨ρ_trap, hρ_t, htr⟩ := tracking_fold_gap ha0 ha1 hδ0 hδ hr0 hr hmin_pos hmin_gt
        hmin_lt_max hmax_lt1 hx_sol hle1 hsnd hφ_strip
      obtain ⟨t₀, ht₀, hout⟩ := hexit ((Icc 0 1 ×ˢ Icc (phiMinDelta a δ) (phiMaxDelta δ)) ∩
        {z : ℝ × ℝ | 1 + a * z.2 + 2 * z.2 * ρ_trap ≤ 2 * z.2 * z.1})
        ((isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le (by fun_prop) (by fun_prop)))
        fun ⟨u, φ⟩ ⟨⟨⟨_, hu1⟩, ⟨hφ_lo, hφ_hi⟩⟩, hfold⟩ ↦ by
          have hφ_p := hmin_pos.trans_le hφ_lo; rw [Set.mem_ofPred_eq] at hfold
          exact mem_tippingDomain_iff.mpr ⟨hφ_p, hφ_hi.trans_lt hmax_lt1, foldU_def a φ ▸
            (div_lt_iff₀ (by positivity)).mpr (by nlinarith [hρ_t, hφ_p, hfold]), by nlinarith⟩
      have hφ_s := hφ_strip t₀ ht₀; have hφ_p := hmin_pos.trans_le hφ_s.1
      exact hout t₀ ⟨le_rfl, ht₀.2⟩ ⟨⟨⟨by
        linarith [htr t₀ ht₀, hρ_t, ha0.trans (foldU_bounds_of_unit ha0 ha1 hφ_p
          (hφ_s.2.trans hmax_lt1)).1], hle1 t₀ ht₀⟩, ⟨hφ_s.1, hφ_s.2.le⟩⟩, by
        have := htr t₀ ht₀
        rw [foldU_def, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)] at this
        change 1 + a * _ + _ ≤ _; linarith⟩
  obtain ⟨T', hT_lt, γ, hγ⟩ := hsol_end; have hγ0 := hγ.apply_zero
  obtain ⟨hγ_ode, hγ_snd, hle1, hlt1⟩ := sol_Ico_setup ha1 hr0 hγ
  have hsub_icc : Icc 0 T_end ⊆ Ico 0 T' := fun _ h ↦ ⟨h.1, h.2.trans_lt hT_lt⟩
  have h3 := lift_critManifold1_attr ha0 ha1 hr0 hγ0
    (fun _ h ↦ hγ.mem_domain (hsub_icc ⟨h.1, h.2.le⟩))
    (fun τ hτ ↦ (hγ_ode τ (hsub_icc ⟨hτ.1, hτ.2.le⟩)).mono fun _ h ↦ hsub_icc ⟨h.1, h.2.le⟩)
    (fun τ hτ ↦ hγ_snd τ (hsub_icc ⟨hτ.1, hτ.2.le⟩)) hT_end_mul.le
  refine ⟨hT_end_pos, γ, hγ0, fun τ hτ ↦ hγ_snd τ (hsub_icc hτ),
    fun τ hτ ↦ (hγ_ode τ (hsub_icc hτ)).mono hsub_icc, fun τ hτ ↦ ?_, h3.1, h3.2, ?_⟩
  · obtain ⟨hφ_p, hφ_1, hfold, hφu⟩ := mem_tippingDomain_iff.mp (hγ.mem_domain (hsub_icc hτ))
    exact ⟨hfold, hle1 τ (hsub_icc hτ), fun hτ0 ↦ hlt1 τ ⟨hτ0, hτ.2.trans_lt hT_lt⟩,
      critGraph_def _ _ _ ▸ mul_pos (sub_pos.mpr hφu)
        (sub_pos.mpr ((foldU_bounds_of_unit ha0 ha1 hφ_p hφ_1).1.trans hfold))⟩
  · refine (Set.image_congr fun τ hτ ↦ hγ_snd τ (hsub_icc (Ioo_subset_Icc_self hτ))).trans ?_
    ext φ; exact ⟨fun ⟨τ, hτ, hφ⟩ ↦ ⟨by nlinarith [hτ.1], by nlinarith [hτ.2, hT_end_mul]⟩,
      fun hφ ↦ ⟨(φ - phiMinDelta a δ) / r, ⟨div_pos (sub_pos.mpr hφ.1) hr0,
        div_lt_div_of_pos_right (sub_lt_sub_right hφ.2 _) hr0⟩,
        by dsimp; rw [mul_div_cancel₀ _ hr0.ne', add_sub_cancel]⟩⟩

/-! ### 3. Regime 2: Singular Canard Crossing at `r = rCrit` (`prop5_canard`) -/

/-- Any `HasCanardCrossing` trajectory coincides identically with the singular canard graph
`\phi = \mathrm{sepPhi}(a, r, u)` on `[0, \tau_{\mathrm{cross}})`. -/
theorem hasCanardCrossing_on_sepPhi {a r : ℝ} {γ : ℝ → ℝ × ℝ} {τ_cross τ_end : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r) (hr : r ≤ sepRateBound a)
    (hcan : HasCanardCrossing a r γ τ_cross τ_end) :
    ∀ τ ∈ Ico 0 τ_cross, (γ τ).2 = sepPhi a r (γ τ).1 := by
  obtain ⟨-, hcp, hclt, hcont, hl, hode, hfs, -⟩ := hasCanardCrossing_iff.mp hcan
  have hfs_eq : phiCross a r + r * τ_cross = fsPhiPlus a r :=
    (hcan.snd_eq ⟨hcp.le, hclt.le⟩).symm.trans (by rw [hfs, fsPoint_snd])
  have hbd := fsUPlus_bounds ha0 ha1 hr0 (hr.trans sepRateBound_le_fsRateBound)
  have hφ_pos : ∀ τ ∈ Ico 0 τ_cross, 0 < (γ τ).2 := fun τ hτ ↦ (hcan.snd_eq
    ⟨hτ.1, hτ.2.le.trans hclt.le⟩).symm ▸ by nlinarith [(phiCross_bounds ha0 ha1 hr0 hr).1,
      (phiMin_mem_Ioo ha0 ha1).1, hr0, hτ.1]
  have hu_gt : ∀ τ ∈ Ico 0 τ_cross, fsUPlus a r < (γ τ).1 := fun τ hτ ↦
    fsUPlus_lt_of_foldU ha0 ha1 hr0 hr (hφ_pos τ hτ)
      (hcan.snd_eq ⟨hτ.1, hτ.2.le.trans hclt.le⟩ ▸ hfs_eq ▸ by nlinarith [hr0, hτ.2]) (hl τ hτ).1
  have hγc : ContinuousOn γ (Icc 0 τ_cross) := hcont.mono (Icc_subset_Icc le_rfl hclt.le)
  have hg_tend : Tendsto (fun τ ↦ (γ τ).2 - sepPhi a r (γ τ).1) (𝓝[<] τ_cross) (𝓝 0) :=
    (show (γ τ_cross).2 - sepPhi a r (γ τ_cross).1 = 0 by rw [hfs, fsPoint_fst, fsPoint_snd,
      sepPhi_at_fsUPlus ha0 ha1 hr0 hr, sub_self]) ▸ (((continuous_snd.comp_continuousOn
      hγc).sub ((isSeparatrixGraph_iff.mp (sepPhi_spec ha0 ha1 hr0 hr)).2.1.comp
      (continuous_fst.comp_continuousOn hγc) fun τ hτ ↦ (eq_or_lt_of_le hτ.2).elim
      (fun h ↦ by dsimp; rw [h, hfs, fsPoint_fst]; exact ⟨le_rfl, by linarith [hbd.2.1]⟩)
      fun h ↦ ⟨(hu_gt τ ⟨hτ.1, h⟩).le, ((hl τ ⟨hτ.1, h⟩).2.1).trans (by linarith [hr0])⟩))
      τ_cross ⟨hcp.le, le_rfl⟩).mono_left (nhdsLT_le_Icc hcp)
  intro τ₀ hτ₀; by_contra hne
  obtain ⟨σ, hσ, hσ0⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * ((γ τ₀).2 - sepPhi a r (γ τ₀).1) :=
    (lt_or_gt_of_ne hne).elim (fun h ↦ ⟨-1, Or.inr rfl, by linarith⟩) fun h ↦
      ⟨1, Or.inl rfl, by linarith⟩
  linarith [ge_of_tendsto (mul_zero σ ▸ hg_tend.const_mul σ) (mem_of_superset (Ioo_mem_nhdsLT hτ₀.2)
    fun τ hτ ↦ (sepDiff_barrier_signed (s := Ico 0 τ_cross) ha0 ha1 hr0 hr (half_pos hσ0) hσ
      (fun _ hs ↦ ⟨hτ₀.1.trans hs.1, hs.2.trans_lt hτ.2⟩) hode (fun s hs ↦
        have hs' : s ∈ Ico 0 τ_cross := ⟨hτ₀.1.trans hs.1, hs.2.trans_lt hτ.2⟩
        ⟨hu_gt s hs', (hl s hs').2.1, hφ_pos s hs', (hl s hs').2.2.2, (hl s hs').1⟩)
      (by linarith) τ ⟨hτ.1.le, le_rfl⟩).le)]

/-- **Proposition 5, item 2 (Canard Threshold)**: at `r = r_{\mathrm{crit}}(a, \delta)`, the
trajectory `\gamma_I` starting at `S_{\phi_{\min,\delta}}` lies on the singular canard
`\Gamma_0 = W^s(FS_{\phi,r})` across `[0, \tau_{\mathrm{cross}})`, hits `F_\phi` transversely
at `FS_{\phi,r}`, and crosses onto `S_{0,\phi}^{1,r}` on
`(\tau_{\mathrm{cross}}, \tau_{\mathrm{end}}]`. -/
theorem prop5_canard {a δ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hδ0 : 0 < δ)
    (hδ : δ < tippingDeltaBound a) : let r := rCrit a δ;
    ∃ (γ : ℝ → ℝ × ℝ) (τ_cross τ_end : ℝ), HasCanardCrossing a r γ τ_cross τ_end ∧
      γ 0 = (1, phiMinDelta a δ) ∧ (∀ τ ∈ Ico 0 τ_cross, (γ τ).2 = sepPhi a r (γ τ).1) ∧
      (γ τ_end).2 < phiMaxDelta δ ∧
      let Γ : ℝ → ℝ × ℝ × ℝ := fun τ ↦ ((γ τ).1, critGraph a (γ τ).2 (γ τ).1, (γ τ).2);
      ContinuousOn Γ (Icc 0 τ_end) ∧ Γ 0 = extEqS a (phiMinDelta a δ) ∧
      (∀ τ ∈ Ico 0 τ_cross, Γ τ ∈ extCritManifold1Attr a ∧
        (0 : ℝ) = (Γ τ).1 * (1 - (Γ τ).2.2 * (Γ τ).1) * ((Γ τ).1 - a) - (Γ τ).1 * (Γ τ).2.1 ∧
        HasDerivWithinAt (fun t ↦ (Γ t).2.1) ((Γ τ).2.1 * ((Γ τ).1 - 1)) (Ico 0 τ_cross) τ ∧
        HasDerivWithinAt (fun t ↦ (Γ t).2.2) (rampedRate a δ r (Γ τ).2.2)
          (Ico 0 τ_cross) τ) ∧ Γ τ_cross = extFoldPoint a (fsPhiPlus a r) ∧
      (∀ τ ∈ Ioc τ_cross τ_end, Γ τ ∈ extCritManifold1Rep a ∧
        (0 : ℝ) = (Γ τ).1 * (1 - (Γ τ).2.2 * (Γ τ).1) * ((Γ τ).1 - a) - (Γ τ).1 * (Γ τ).2.1 ∧
        HasDerivWithinAt (fun t ↦ (Γ t).2.1) ((Γ τ).2.1 * ((Γ τ).1 - 1)) (Ioc τ_cross τ_end) τ ∧
        HasDerivWithinAt (fun t ↦ (Γ t).2.2) (rampedRate a δ r (Γ τ).2.2)
          (Ioc τ_cross τ_end) τ) := by
  obtain ⟨hr0, hr_sep, hcross_eq⟩ := rCrit_spec ha0 ha1 hδ0
    (hδ.trans_le (tippingDeltaBound_le_deltaCritBound a)).le
  obtain ⟨γ, τ_cross, τ_end, hcan, hend_lt, hcont, h0_eq, h_attr, h_fold, h_rep⟩ :=
    exists_canardCrossing_extCritManifold1 ha0 ha1 hr0 hr_sep hcross_eq.ge
      (fsPhiPlus_lt_phiMaxDelta ha0 ha1 hδ hr0 hr_sep)
  exact ⟨γ, τ_cross, τ_end, hcan, hcross_eq ▸ (hasCanardCrossing_iff.mp hcan).1,
    hasCanardCrossing_on_sepPhi ha0 ha1 hr0 hr_sep hcan, hend_lt, hcont, hcross_eq ▸ h0_eq,
    h_attr, h_fold, h_rep⟩

/-! ### 4. Regime 3: Tipping and Extinction (`prop5_tipping`) -/

/-- **Fast-fiber heteroclinic jump (`\eqref{eq-ramped layer}`)**: at `\phi \in (0, 1)`, an
explicit strictly decreasing heteroclinic layer trajectory joins `F_\phi` (`t \to -\infty`) onto
`(0, v_F(\phi), \phi) \in S_{0,\phi}^0` (`t \to +\infty`). -/
theorem prop5_fast_fiber_to_critManifold0 {a φ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hφ0 : 0 < φ)
    (hφ1 : φ < 1) : ∃ Γ_fast : ℝ → ℝ × ℝ × ℝ,
      (∀ t : ℝ, HasDerivAt Γ_fast (rampedLayerVecField a (Γ_fast t)) t) ∧
      (∀ t : ℝ, (Γ_fast t).2 = (foldV a φ, φ)) ∧ (∀ t : ℝ, (Γ_fast t).1 ∈ Ioo 0 (foldU a φ)) ∧
      StrictAnti (fun t ↦ (Γ_fast t).1) ∧ Tendsto Γ_fast atBot (𝓝 (extFoldPoint a φ)) ∧
      Tendsto Γ_fast atTop (𝓝 (0, foldV a φ, φ)) ∧ ((0 : ℝ), foldV a φ, φ) ∈ extCritManifold0 := by
  let u_F := foldU a φ; have huF : 0 < u_F := ha0.trans (foldU_bounds_of_unit ha0 ha1 hφ0 hφ1).1
  let c := φ * u_F ^ 2; have hc : 0 < c := by positivity
  let F : ℝ → ℝ := fun u ↦ -(Real.log u - Real.log (u_F - u) + u_F / (u_F - u)) / c
  have hFd : ∀ u ∈ Ioo 0 u_F, HasDerivAt F (-(φ * u * (u_F - u) ^ 2)⁻¹) u := fun u hu ↦
    ((((Real.hasDerivAt_log hu.1.ne').sub ((Real.hasDerivAt_log (sub_pos.mpr hu.2).ne').comp u
      ((hasDerivAt_id' u).const_sub u_F))).add ((((hasDerivAt_id' u).const_sub u_F).inv
      (sub_pos.mpr hu.2).ne').const_mul u_F)).neg.div_const c).congr_deriv (by
        dsimp [c]; field_simp [hu.1.ne', (sub_pos.mpr hu.2).ne', hφ0.ne', huF.ne']; ring)
  have hFa : StrictAntiOn F (Ioo 0 u_F) := strictAntiOn_of_deriv_neg (convex_Ioo 0 u_F)
    (fun u hu ↦ (hFd u hu).continuousAt.continuousWithinAt) fun u hu ↦ by
      rw [interior_Ioo] at hu; rw [(hFd u hu).deriv, neg_lt_zero, inv_pos]
      exact mul_pos (mul_pos hφ0 hu.1) (sq_pos_of_pos (sub_pos.mpr hu.2))
  have hF_surj : ∀ t : ℝ, t ∈ F '' Ioo 0 u_F := fun t ↦ by
    let u₁ := min (u_F / 2) (Real.exp (Real.log (u_F / 2) - 2 - c * t))
    have hu₁_le : u₁ ≤ u_F / 2 := min_le_left _ _
    have hu₁ : u₁ ∈ Ioo 0 u_F := ⟨by positivity, hu₁_le.trans_lt (half_lt_self huF)⟩
    have hF₁ : t ≤ F u₁ := by
      dsimp [F]; rw [le_div_iff₀ hc, mul_comm t c]
      linarith [Real.log_le_log (half_pos huF) (by linarith : u_F / 2 ≤ u_F - u₁),
        (div_le_iff₀ (by linarith [hu₁.2])).mpr (by linarith : u_F ≤ 2 * (u_F - u₁)),
        (Real.log_le_log hu₁.1 (min_le_right _ _)).trans_eq (Real.log_exp _)]
    let K := max (Real.log u_F - Real.log (u_F / 2) - c * t) 0 + 2
    have hK2 : 2 ≤ K := le_add_of_nonneg_of_le (le_max_right _ _) le_rfl; let d := u_F / K
    have hd : 0 < d := div_pos huF (by linarith)
    have hd_le : d ≤ u_F / 2 := div_le_div_of_nonneg_left huF.le zero_lt_two hK2
    have hF₂ : F (u_F - d) ≤ t := by
      dsimp [F]; rw [div_le_iff₀ hc, mul_comm t c, sub_sub_cancel, div_div_cancel₀ huF.ne']
      linarith [Real.log_le_log (half_pos huF) (by linarith : u_F / 2 ≤ u_F - d),
        Real.log_le_log hd (by linarith : d ≤ u_F),
        le_max_left (Real.log u_F - Real.log (u_F / 2) - c * t) 0]
    obtain ⟨u, huI, hu_eq⟩ := intermediate_value_Icc' (show u₁ ≤ u_F - d by linarith)
      (fun u hu ↦ (hFd u ⟨hu₁.1.trans_le hu.1, hu.2.trans_lt (by linarith [hd])⟩).continuousAt
        |>.continuousWithinAt) ⟨hF₂, hF₁⟩
    exact ⟨u, ⟨hu₁.1.trans_le huI.1, huI.2.trans_lt (by linarith [hd])⟩, hu_eq⟩
  let u_f := Function.invFunOn F (Ioo 0 u_F)
  have hu_mem : ∀ t, u_f t ∈ Ioo 0 u_F := fun t ↦ Function.invFunOn_mem (hF_surj t)
  have hu_eq : ∀ t, F (u_f t) = t := fun t ↦ Function.invFunOn_eq (hF_surj t)
  have hu_inv : ∀ u ∈ Ioo 0 u_F, u_f (F u) = u := fun _ hu ↦ hFa.injOn.leftInvOn_invFunOn hu
  have hu_anti : StrictAnti u_f := fun t₁ t₂ hlt ↦ not_le.mp fun hle ↦ by
    have := hFa.antitoneOn (hu_mem t₁) (hu_mem t₂) hle; rw [hu_eq, hu_eq] at this; linarith
  let e : ℝᵒᵈ ≃o Ioo 0 u_F := ⟨⟨fun t ↦ ⟨u_f (OrderDual.ofDual t), hu_mem _⟩,
    fun u ↦ OrderDual.toDual (F u.1), fun t ↦ by simp [hu_eq],
    fun u ↦ Subtype.ext (hu_inv u.1 u.2)⟩, by simp [hu_anti.le_iff_ge]⟩
  have hu_cont := continuous_subtype_val.comp (e.continuous.comp continuous_toDual)
  have hu_deriv : ∀ t, HasDerivAt u_f (u_f t * (1 - φ * u_f t) * (u_f t - a) - u_f t * foldV a φ)
      t := fun t ↦ by
    have hm := hu_mem t
    have hpar : foldV a φ - (1 - φ * u_f t) * (u_f t - a) = φ * (u_f t - u_F) ^ 2 := by
      dsimp [u_F]; rw [foldV_def, foldU_def]; field_simp [hφ0.ne']; ring
    exact (HasDerivAt.of_local_left_inverse hu_cont.continuousAt (hFd (u_f t) hm) (neg_ne_zero.mpr
      (inv_ne_zero (mul_pos (mul_pos hφ0 hm.1) (sq_pos_of_pos (sub_pos.mpr hm.2))).ne'))
      (Eventually.of_forall hu_eq)).congr_deriv (by
        rw [inv_neg, inv_inv]; linear_combination u_f t * hpar)
  have hu_top : Tendsto u_f atTop (𝓝 0) := tendsto_order.2 ⟨fun _ hb ↦ Eventually.of_forall
    fun t ↦ hb.trans (hu_mem t).1, fun b hb ↦ let u₀ := min (b / 2) (u_F / 2)
    eventually_atTop.mpr ⟨F u₀ + 1, fun t ht ↦ lt_trans (lt_of_lt_of_eq (hu_anti (by linarith))
      (hu_inv u₀ ⟨by positivity, (min_le_right _ _).trans_lt (half_lt_self huF)⟩))
      ((min_le_left _ _).trans_lt (half_lt_self hb))⟩⟩
  have hu_bot : Tendsto u_f atBot (𝓝 u_F) := tendsto_order.2 ⟨fun b hb ↦
    let u₀ := max (u_F / 2) ((b + u_F) / 2); eventually_atBot.mpr ⟨F u₀ - 1, fun t ht ↦
      (lt_max_of_lt_right (by linarith)).trans ((hu_inv u₀ ⟨(half_pos huF).trans_le
        (le_max_left _ _), max_lt (half_lt_self huF) (by linarith)⟩).symm.trans_lt
          (hu_anti (by linarith)))⟩, fun _ hb ↦ Eventually.of_forall fun _ ↦ (hu_mem _).2.trans hb⟩
  refine ⟨fun t ↦ (u_f t, foldV a φ, φ), fun t ↦ show HasFDerivAtFilter _ _ _ from by
    convert (hu_deriv t).prodMk ((hasDerivAt_const t (foldV a φ)).prodMk (hasDerivAt_const t φ))
    ext <;> simp [rampedLayerVecField_apply], fun _ ↦ rfl, hu_mem, hu_anti,
    extFoldPoint_apply a φ ▸ hu_bot.prodMk_nhds tendsto_const_nhds,
    hu_top.prodMk_nhds tendsto_const_nhds,
    mem_extCritManifold0_iff.mpr ⟨by rw [foldV_def]; positivity, rfl⟩⟩

/-- **Extinction on `S_{0,\phi}^0` (`\eqref{eq-5a}`)**: from `(0, v_0, \phi) \in S_{0,\phi}^0`
with `v_0 \ge 0`, the reduced trajectory `\tau \mapsto (0, v_0 e^{-\tau}, \phi)` remains in
`S_{0,\phi}^0`, solves `\dot v = -v`, and converges to `O_\phi = (0, 0, \phi)`. -/
theorem prop5_extinction_on_critManifold0 (a φ v₀ : ℝ) (hv₀ : 0 ≤ v₀) :
    let Γ_ext : ℝ → ℝ × ℝ × ℝ := fun τ ↦ (0, v₀ * Real.exp (-τ), φ);
    Γ_ext 0 = (0, v₀, φ) ∧ (∀ τ : ℝ, Γ_ext τ ∈ extCritManifold0 ∧
      (0 : ℝ) = (Γ_ext τ).1 * (1 - φ * (Γ_ext τ).1) * ((Γ_ext τ).1 - a) -
        (Γ_ext τ).1 * (Γ_ext τ).2.1 ∧
      HasDerivAt (fun t ↦ (Γ_ext t).2.1) (reducedPredatorFlow (Γ_ext τ).2.1) τ) ∧
    Tendsto Γ_ext atTop (𝓝 (extEqO φ)) :=
  ⟨by simp, fun τ ↦ ⟨mem_extCritManifold0_iff.mpr ⟨mul_nonneg hv₀ (Real.exp_pos (-τ)).le, rfl⟩,
    by ring, ((hasDerivAt_neg τ).exp.const_mul v₀).congr_deriv
      (by rw [reducedPredatorFlow_def]; ring)⟩,
    extEqO_apply φ ▸ tendsto_const_nhds.prodMk_nhds ((mul_zero v₀ ▸ (Real.tendsto_exp_atBot.comp
      tendsto_neg_atTop_atBot).const_mul v₀).prodMk_nhds tendsto_const_nhds)⟩

private lemma rampedReducedPreyFlow_neg_below_fsPhiPlus {a r u φ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hr0 : 0 < r) (hr : r ≤ sepRateBound a) (hφ0 : 0 < φ) (hφ_s : φ < fsPhiPlus a r)
    (hfold : foldU a φ < u) (hu1 : u ≤ 1) : rampedReducedPreyFlow a r (u, φ) < 0 := by
  have hφ1 := hφ_s.trans (fsUPlus_bounds ha0 ha1 hr0 (hr.trans sepRateBound_le_fsRateBound)).2.2.2.2
  let u₀ := foldU a φ; let Q : ℝ → ℝ := fun x ↦ (1 - φ * x) * (x - 1) + r * x
  have hQu₀ : 0 < Q u₀ := (show Q u₀ = foldPerturbFactor a r φ / (4 * φ) by
    dsimp [Q, u₀]; rw [foldU_def, foldPerturbFactor_def]; field_simp [hφ0.ne']; ring) ▸
    div_pos ((foldPerturbFactor_sign ha0 ha1 hr0 hr φ hφ1.le).1 hφ_s) (by positivity)
  have h1u₀ : 0 < 1 - u₀ := sub_pos.mpr (hfold.trans_le hu1)
  have hpos : 0 < (1 - u₀) * Q u := by
    rw [show (1 - u₀) * Q u = (1 - u) * Q u₀ + (u - u₀) * Q 1 +
        φ * (1 - u₀) * (1 - u) * (u - u₀) by dsimp [Q]; ring]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu1) hQu₀.le, mul_pos (sub_pos.mpr hfold)
      (show 0 < Q 1 by dsimp [Q]; linarith), mul_nonneg (mul_nonneg (mul_nonneg hφ0.le h1u₀.le)
        (sub_nonneg.mpr hu1)) (sub_pos.mpr hfold).le]
  rw [rampedReducedPreyFlow_apply]
  exact div_neg_of_pos_of_neg (mul_pos (by linarith [(foldU_bounds_of_unit ha0 ha1 hφ0 hφ1).1])
    (pos_of_mul_pos_right hpos h1u₀.le))
    (by rw [foldU_def, div_lt_iff₀ (by positivity)] at hfold; linarith)

private lemma tipping_sep_gap {a δ r T : ℝ} {x : ℝ → ℝ × ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hr0 : 0 < r) (hr_sep : r ≤ sepRateBound a) (hlt_c : phiMinDelta a δ < phiCross a r)
    (hx_sol : ODE.IsForwardODESolIco (rampedReducedFlow a r) (tippingDomain a)
      (1, phiMinDelta a δ) T x) :
    let Δ₀ := phiCross a r - phiMinDelta a δ; let T_star := (fsPhiPlus a r - phiMinDelta a δ) / r
    (∀ t ∈ Ico 0 T, t ≤ T_star →
      Δ₀ / 2 < sepPhi a r (x t).1 - (x t).2 ∧ (x t).2 < fsPhiPlus a r - Δ₀ / 2) ∧ T < T_star := by
  intro Δ₀ T_star; have hbd := fsUPlus_bounds ha0 ha1 hr0 (hr_sep.trans sepRateBound_le_fsRateBound)
  obtain ⟨hx_ode, hsnd, hle1, -⟩ := sol_Ico_setup ha1 hr0 hx_sol
  obtain ⟨hu_gt, hbar⟩ := sepDiff_barrier_of_tipping (T_join := T_star) ha0 ha1 hr0 hr_sep
    (half_pos (sub_pos.mpr hlt_c)) (Or.inr rfl) hx_sol.apply_zero (fun _ ↦ hx_sol.mem_domain)
    hx_ode hle1 hsnd (by dsimp [T_star]; field_simp [hr0.ne']; linarith) (by linarith [hlt_c])
  have hgap : ∀ t ∈ Ico 0 T, t ≤ T_star →
      Δ₀ / 2 < sepPhi a r (x t).1 - (x t).2 ∧ (x t).2 < fsPhiPlus a r - Δ₀ / 2 := fun t ht htl ↦ by
    have hsep := (sepPhi_strictAntiOn ha0 ha1 hr0 hr_sep).antitoneOn ⟨le_rfl, by linarith [hbd.2.1]⟩
      ⟨(hu_gt t ht htl).le, (hle1 t ht).trans (by linarith [hr0])⟩ (hu_gt t ht htl).le
    rw [sepPhi_at_fsUPlus ha0 ha1 hr0 hr_sep] at hsep
    exact ⟨by linarith [hbar t ht htl], by linarith [hbar t ht htl]⟩
  refine ⟨hgap, by_contra fun hge ↦ ?_⟩; push Not at hge
  have hΔ₀ : 0 < Δ₀ := sub_pos.mpr hlt_c; let t₁ := T_star - Δ₀ / (4 * r)
  have ht₁ : t₁ ∈ Ico 0 T := ⟨by dsimp [t₁, T_star, Δ₀]; rw [sub_nonneg,
    div_le_div_iff₀ (by positivity) hr0]; nlinarith [(phiCross_bounds ha0 ha1 hr0 hr_sep).2.1],
    (sub_lt_self T_star (by positivity)).trans_le hge⟩
  linarith [(hgap t₁ ht₁ (sub_le_self _ (by positivity))).2, hsnd t₁ ht₁,
    (by dsimp [t₁, T_star]; field_simp; ring : phiMinDelta a δ + r * t₁ = fsPhiPlus a r - Δ₀ / 4)]

/-- **Proposition 5, item 3 (Tipping and Extinction)**: for `0 < a < 1`,
`0 < \delta < \delta_{\mathrm{tip}}(a)`, and
`r_{\mathrm{crit}}(a, \delta) < r \le r_{\mathrm{sep}}(a)`: `\gamma_I` reaches `F_\phi` in finite
time `T_{\mathrm{hit}} < (\phi^* - \phi_{\min,\delta}) / r`, jumps along a heteroclinic fast fiber
of `\eqref{eq-ramped layer}` onto `S_{0,\phi}^0`, and converges under `\dot v = -v` to
`O_{\phi_{\mathrm{hit}}}`. -/
theorem prop5_tipping {a δ r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hδ0 : 0 < δ)
    (hδ : δ < tippingDeltaBound a) (hr : rCrit a δ < r) (hr_sep : r ≤ sepRateBound a) :
    let T_star := (fsPhiPlus a r - phiMinDelta a δ) / r;
    ∃ (T_hit : ℝ) (γ : ℝ → ℝ × ℝ) (Γ_fast Γ_ext : ℝ → ℝ × ℝ × ℝ), T_hit ∈ Ioo 0 T_star ∧
      let φ_hit := phiMinDelta a δ + r * T_hit;
      let Γ : ℝ → ℝ × ℝ × ℝ := fun τ ↦ ((γ τ).1, critGraph a (γ τ).2 (γ τ).1, (γ τ).2);
      φ_hit ∈ Ioo (phiMinDelta a δ) (fsPhiPlus a r) ∧ fsPhiPlus a r < phiMaxDelta δ ∧
      γ 0 = (1, phiMinDelta a δ) ∧ (∀ τ ∈ Ico 0 T_hit, (γ τ).2 = phiMinDelta a δ + r * τ) ∧
      IsIntegralCurveOn γ (fun _ ↦ rampedReducedFlow a r) (Ico 0 T_hit) ∧
      (∀ τ ∈ Ico 0 T_hit, foldU a (γ τ).2 < (γ τ).1 ∧ (γ τ).1 ≤ 1 ∧
        (0 < τ → (γ τ).1 < 1) ∧ (γ τ).2 < sepPhi a r (γ τ).1) ∧
      (Γ 0 = extEqS a (phiMinDelta a δ) ∧ ∀ τ ∈ Ico 0 T_hit, Γ τ ∈ extCritManifold1Attr a ∧
        (0 : ℝ) = (Γ τ).1 * (1 - (Γ τ).2.2 * (Γ τ).1) * ((Γ τ).1 - a) - (Γ τ).1 * (Γ τ).2.1 ∧
        HasDerivWithinAt (fun t ↦ (Γ t).2.1) ((Γ τ).2.1 * ((Γ τ).1 - 1)) (Ico 0 T_hit) τ ∧
        HasDerivWithinAt (fun t ↦ (Γ t).2.2) (rampedRate a δ r (Γ τ).2.2) (Ico 0 T_hit) τ) ∧
      Tendsto γ (𝓝[<] T_hit) (𝓝 (foldU a φ_hit, φ_hit)) ∧
      Tendsto Γ (𝓝[<] T_hit) (𝓝 (extFoldPoint a φ_hit)) ∧
      (∀ t : ℝ, HasDerivAt Γ_fast (rampedLayerVecField a (Γ_fast t)) t) ∧
      (∀ t : ℝ, (Γ_fast t).2 = (foldV a φ_hit, φ_hit)) ∧
      (∀ t : ℝ, (Γ_fast t).1 ∈ Ioo 0 (foldU a φ_hit)) ∧ StrictAnti (fun t ↦ (Γ_fast t).1) ∧
      Tendsto Γ_fast atBot (𝓝 (extFoldPoint a φ_hit)) ∧
      Tendsto Γ_fast atTop (𝓝 (0, foldV a φ_hit, φ_hit)) ∧
      ((0 : ℝ), foldV a φ_hit, φ_hit) ∈ extCritManifold0 ∧ Γ_ext 0 = (0, foldV a φ_hit, φ_hit) ∧
      (∀ τ : ℝ, Γ_ext τ ∈ extCritManifold0 ∧
        HasDerivAt (fun t ↦ (Γ_ext t).2.1) (reducedPredatorFlow (Γ_ext τ).2.1) τ) ∧
      Tendsto Γ_ext atTop (𝓝 (extEqO φ_hit)) := by
  have hδc := hδ.trans_le (tippingDeltaBound_le_deltaCritBound a)
  have hr0 : 0 < r := (rCrit_spec ha0 ha1 hδ0 hδc.le).1.trans hr
  have hlt_c := (phiMinDelta_lt_phiCross_iff ha0 ha1 hδ0.le hδc.le hr0.le hr_sep).mpr hr
  obtain ⟨hmin_p, -, -, hmax_1, hx₀⟩ := phiMinDelta_bounds ha0 ha1 hδ0 hδ
  have hfs_m := fsPhiPlus_lt_phiMaxDelta ha0 ha1 hδ hr0 hr_sep
  let T_star := (fsPhiPlus a r - phiMinDelta a δ) / r
  rcases ODE.exists_globalForwardODESol_or_compact_exit (isOpen_tippingDomain a)
      (rampedReducedFlow_locallyLipschitzOn_tippingDomain a r) hx₀ with
    ⟨x, hx, -⟩ | ⟨T_hit, hTh_p, γ, -, hγ_sol, -, hexit⟩
  · exact False.elim <| (tipping_sep_gap ha0 ha1 hr0 hr_sep hlt_c (hx.restrict_Ico
      (by positivity : (0 : ℝ) < max T_star 0 + 1))).2.not_ge
      ((le_max_left _ _).trans (lt_add_one _).le)
  have hγ0 := hγ_sol.apply_zero; obtain ⟨hγ_ode, hγ_snd, hle1, hlt1⟩ := sol_Ico_setup ha1 hr0 hγ_sol
  obtain ⟨hsg, hTh_lt⟩ := tipping_sep_gap ha0 ha1 hr0 hr_sep hlt_c hγ_sol
  let φ_hit := phiMinDelta a δ + r * T_hit
  have hφ_t : Tendsto (fun t ↦ (γ t).2) (𝓝[<] T_hit) (𝓝 φ_hit) := (((continuous_const.add
    (continuous_const.mul continuous_id)).tendsto' T_hit _ rfl).mono_left nhdsWithin_le_nhds).congr'
    (mem_of_superset (Ioo_mem_nhdsLT hTh_p) fun t ht ↦ (hγ_snd t ⟨ht.1.le, ht.2⟩).symm)
  have hφ_Ioo : φ_hit ∈ Ioo (phiMinDelta a δ) (fsPhiPlus a r) :=
    ⟨by dsimp [φ_hit]; nlinarith, by linarith [(lt_div_iff₀' hr0).mp hTh_lt]⟩
  have hφ_p := hmin_p.trans hφ_Ioo.1; have hφ_1 := (hφ_Ioo.2.trans hfs_m).trans hmax_1
  have hu_anti : AntitoneOn (fun τ ↦ (γ τ).1) (Ico 0 T_hit) := antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Ico 0 T_hit) (continuous_fst.comp_continuousOn hγ_sol.continuousOn) (fun τ hτ ↦
      (isIntegralCurveOn_fst hγ_ode (interior_subset hτ)).mono interior_subset) fun τ hτ ↦ by
      rw [interior_Ico] at hτ; have hτi := Ioo_subset_Ico_self hτ
      have hm := mem_tippingDomain_iff.mp (hγ_sol.mem_domain hτi)
      exact (rampedReducedPreyFlow_neg_below_fsPhiPlus ha0 ha1 hr0 hr_sep hm.1 (hγ_snd τ hτi ▸
        by dsimp [φ_hit] at hφ_Ioo; nlinarith [hr0, hτ.2, hφ_Ioo.2]) hm.2.2.1 (hle1 τ hτi)).le
  have hu_tend : Tendsto (fun τ ↦ (γ τ).1) (𝓝[<] T_hit) (𝓝 (foldU a φ_hit)) :=
    tendsto_order.2 ⟨fun b hb ↦ mem_of_superset (Ioo_mem_nhdsLT hTh_p) fun τ hτ ↦
      have hm := mem_tippingDomain_iff.mp (hγ_sol.mem_domain ⟨hτ.1.le, hτ.2⟩)
      hb.trans ((foldU_strictAntiOn a hm.1 hφ_p (hγ_snd τ ⟨hτ.1.le, hτ.2⟩ ▸ by
        dsimp [φ_hit]; nlinarith [hr0, hτ.2])).trans hm.2.2.1), fun b hb ↦ by
      obtain ⟨t₁, ht₁_f, ht₁⟩ := (((foldU_hasDerivAt a hφ_p.ne').continuousAt.tendsto.comp
        hφ_t).eventually (Iio_mem_nhds hb) |>.and (Ioo_mem_nhdsLT hTh_p)).exists
      have hφ0 := (mem_tippingDomain_iff.mp (hγ_sol.mem_domain ⟨ht₁.1.le, ht₁.2⟩)).1
      obtain ⟨t₀, ht₀, hout⟩ := hexit (Icc b 1 ×ˢ Icc (γ t₁).2 φ_hit)
        (isCompact_Icc.prod isCompact_Icc) fun ⟨u, φ⟩ ⟨⟨hbu, hu1⟩, ⟨hφ1, hφ2⟩⟩ ↦
          mem_tippingDomain_iff.mpr ⟨hφ0.trans_le hφ1, hφ2.trans_lt hφ_1,
            ((foldU_strictAntiOn a).antitoneOn hφ0 (hφ0.trans_le hφ1) hφ1).trans_lt
              (ht₁_f.trans_le hbu), by nlinarith [hφ0.trans_le hφ1, hφ2, hφ_1, hu1]⟩
      have hτ₀ : max t₀ t₁ ∈ Ico 0 T_hit := ⟨le_max_of_le_left ht₀.1, max_lt ht₀.2 ht₁.2⟩
      exact mem_of_superset (Ioo_mem_nhdsLT hτ₀.2) fun τ hτ ↦ (hu_anti hτ₀ ⟨hτ₀.1.trans hτ.1.le,
        hτ.2⟩ hτ.1.le).trans_lt (not_le.mp fun hge ↦ hout _ ⟨le_max_left _ _, hτ₀.2⟩
        ⟨⟨hge, hle1 _ hτ₀⟩, hγ_snd t₁ ⟨ht₁.1.le, ht₁.2⟩ ▸ hγ_snd _ hτ₀ ▸
          ⟨by nlinarith [hr0, le_max_right t₀ t₁], by dsimp [φ_hit]; nlinarith [hr0, hτ₀.2]⟩⟩)⟩
  have hγ_t : Tendsto γ (𝓝[<] T_hit) (𝓝 (foldU a φ_hit, φ_hit)) := hu_tend.prodMk_nhds hφ_t
  have hΓ_t := extFoldPoint_apply a φ_hit ▸ critGraph_foldU hφ_p.ne' ▸
    ((show Continuous (fun z : ℝ × ℝ ↦ (z.1, critGraph a z.2 z.1, z.2)) by
      simp only [critGraph_def]; fun_prop).tendsto (foldU a φ_hit, φ_hit)).comp hγ_t
  have h3 := lift_critManifold1_attr ha0 ha1 hr0 hγ0 (fun _ ↦ hγ_sol.mem_domain) hγ_ode hγ_snd
    (by dsimp [φ_hit] at hφ_Ioo; linarith [hφ_Ioo.2, hfs_m])
  obtain ⟨Γ_fast, hΓf_o, hΓf_s, hΓf_i, hΓf_a, hΓf_b, hΓf_t, hΓf_m⟩ :=
    prop5_fast_fiber_to_critManifold0 ha0 ha1 hφ_p hφ_1
  obtain ⟨hΓe_0, hΓe_f, hΓe_t⟩ :=
    prop5_extinction_on_critManifold0 a φ_hit (foldV a φ_hit) (by rw [foldV_def]; positivity)
  exact ⟨T_hit, γ, Γ_fast, _, ⟨hTh_p, hTh_lt⟩, hφ_Ioo, hfs_m, hγ0, hγ_snd, hγ_ode, fun τ hτ ↦
      ⟨(mem_tippingDomain_iff.mp (hγ_sol.mem_domain hτ)).2.2.1, hle1 τ hτ, fun hτ0 ↦ hlt1 τ
        ⟨hτ0, hτ.2⟩, by linarith [(hsg τ hτ (hτ.2.le.trans hTh_lt.le)).1, sub_pos.mpr hlt_c]⟩,
    ⟨h3.1, fun τ hτ ↦ ⟨(h3.2 τ hτ).1, (h3.2 τ hτ).2.2⟩⟩, hγ_t, hΓ_t, hΓf_o, hΓf_s, hΓf_i, hΓf_a,
    hΓf_b, hΓf_t, hΓf_m, hΓe_0, fun τ ↦ ⟨(hΓe_f τ).1, (hΓe_f τ).2.2⟩, hΓe_t⟩

/-! ### 5. Combined Proposition 5 (`prop5_critical_rate`) -/

/-- **Proposition 5 (`\label{prop:critical rate}`, `main.tex:348-360`)**: for `0 < a < 1`,
`r_{\mathrm{crit}}(a, \delta) = \frac{(1 - a)(2 - a)}{2} \delta + O(\delta^2)` as `\delta \to 0^+`,
and for every `0 < \delta < \delta_{\mathrm{tip}}(a)` and `0 < r \le r_{\mathrm{sep}}(a)`, the
three-way tracking / canard-threshold / tipping-and-extinction dichotomy holds. -/
theorem prop5_critical_rate {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (fun δ ↦ rCrit a δ - (1 - a) * (2 - a) / 2 * δ) =O[𝓝[>] 0] (fun δ ↦ δ ^ 2) ∧
    ∀ δ ∈ Ioo 0 (tippingDeltaBound a), ∀ r ∈ Ioc 0 (sepRateBound a),
      (r < rCrit a δ → let T_end := (phiMaxDelta δ - phiMinDelta a δ) / r;
        0 < T_end ∧ ∃ γ : ℝ → ℝ × ℝ, γ 0 = (1, phiMinDelta a δ) ∧
          (∀ τ ∈ Icc 0 T_end, (γ τ).2 = phiMinDelta a δ + r * τ) ∧
          IsIntegralCurveOn γ (fun _ ↦ rampedReducedFlow a r) (Icc 0 T_end) ∧
          (∀ τ ∈ Icc 0 T_end, foldU a (γ τ).2 < (γ τ).1 ∧ (γ τ).1 ≤ 1 ∧
            (0 < τ → (γ τ).1 < 1) ∧ 0 < critGraph a (γ τ).2 (γ τ).1) ∧
          (let Γ : ℝ → ℝ × ℝ × ℝ := fun τ ↦ ((γ τ).1, critGraph a (γ τ).2 (γ τ).1, (γ τ).2);
            Γ 0 = extEqS a (phiMinDelta a δ) ∧ (∀ τ ∈ Ico 0 T_end, Γ τ ∈ extCritManifold1Attr a ∧
              (Γ τ).2.2 ∈ Ico (phiMinDelta a δ) (phiMaxDelta δ) ∧ (0 : ℝ) =
                (Γ τ).1 * (1 - (Γ τ).2.2 * (Γ τ).1) * ((Γ τ).1 - a) - (Γ τ).1 * (Γ τ).2.1 ∧
              HasDerivWithinAt (fun t ↦ (Γ t).2.1) ((Γ τ).2.1 * ((Γ τ).1 - 1)) (Ico 0 T_end) τ ∧
              HasDerivWithinAt (fun t ↦ (Γ t).2.2) (rampedRate a δ r (Γ τ).2.2)
                (Ico 0 T_end) τ) ∧
            (fun τ ↦ (γ τ).2) '' Ioo 0 T_end = Ioo (phiMinDelta a δ) (phiMaxDelta δ))) ∧
      (r = rCrit a δ → ∃ (γ : ℝ → ℝ × ℝ) (τ_cross τ_end : ℝ),
        HasCanardCrossing a r γ τ_cross τ_end ∧ γ 0 = (1, phiMinDelta a δ) ∧
        (∀ τ ∈ Ico 0 τ_cross, (γ τ).2 = sepPhi a r (γ τ).1) ∧ (γ τ_end).2 < phiMaxDelta δ ∧
        let Γ : ℝ → ℝ × ℝ × ℝ := fun τ ↦ ((γ τ).1, critGraph a (γ τ).2 (γ τ).1, (γ τ).2);
        ContinuousOn Γ (Icc 0 τ_end) ∧ Γ 0 = extEqS a (phiMinDelta a δ) ∧
        (∀ τ ∈ Ico 0 τ_cross, Γ τ ∈ extCritManifold1Attr a ∧ (0 : ℝ) =
            (Γ τ).1 * (1 - (Γ τ).2.2 * (Γ τ).1) * ((Γ τ).1 - a) - (Γ τ).1 * (Γ τ).2.1 ∧
          HasDerivWithinAt (fun t ↦ (Γ t).2.1) ((Γ τ).2.1 * ((Γ τ).1 - 1)) (Ico 0 τ_cross) τ ∧
          HasDerivWithinAt (fun t ↦ (Γ t).2.2) (rampedRate a δ r (Γ τ).2.2) (Ico 0 τ_cross) τ) ∧
        Γ τ_cross = extFoldPoint a (fsPhiPlus a r) ∧
        (∀ τ ∈ Ioc τ_cross τ_end, Γ τ ∈ extCritManifold1Rep a ∧ (0 : ℝ) =
            (Γ τ).1 * (1 - (Γ τ).2.2 * (Γ τ).1) * ((Γ τ).1 - a) - (Γ τ).1 * (Γ τ).2.1 ∧
          HasDerivWithinAt (fun t ↦ (Γ t).2.1) ((Γ τ).2.1 * ((Γ τ).1 - 1)) (Ioc τ_cross τ_end) τ ∧
          HasDerivWithinAt (fun t ↦ (Γ t).2.2) (rampedRate a δ r (Γ τ).2.2)
            (Ioc τ_cross τ_end) τ)) ∧
      (rCrit a δ < r → let T_star := (fsPhiPlus a r - phiMinDelta a δ) / r;
        ∃ (T_hit : ℝ) (γ : ℝ → ℝ × ℝ) (Γ_fast Γ_ext : ℝ → ℝ × ℝ × ℝ), T_hit ∈ Ioo 0 T_star ∧
          let φ_hit := phiMinDelta a δ + r * T_hit;
          let Γ : ℝ → ℝ × ℝ × ℝ := fun τ ↦ ((γ τ).1, critGraph a (γ τ).2 (γ τ).1, (γ τ).2);
          φ_hit ∈ Ioo (phiMinDelta a δ) (fsPhiPlus a r) ∧ fsPhiPlus a r < phiMaxDelta δ ∧
          γ 0 = (1, phiMinDelta a δ) ∧ (∀ τ ∈ Ico 0 T_hit, (γ τ).2 = phiMinDelta a δ + r * τ) ∧
          IsIntegralCurveOn γ (fun _ ↦ rampedReducedFlow a r) (Ico 0 T_hit) ∧
          (∀ τ ∈ Ico 0 T_hit, foldU a (γ τ).2 < (γ τ).1 ∧ (γ τ).1 ≤ 1 ∧
            (0 < τ → (γ τ).1 < 1) ∧ (γ τ).2 < sepPhi a r (γ τ).1) ∧
          (Γ 0 = extEqS a (phiMinDelta a δ) ∧ ∀ τ ∈ Ico 0 T_hit, Γ τ ∈ extCritManifold1Attr a ∧
            (0 : ℝ) = (Γ τ).1 * (1 - (Γ τ).2.2 * (Γ τ).1) * ((Γ τ).1 - a) - (Γ τ).1 * (Γ τ).2.1 ∧
            HasDerivWithinAt (fun t ↦ (Γ t).2.1) ((Γ τ).2.1 * ((Γ τ).1 - 1)) (Ico 0 T_hit) τ ∧
            HasDerivWithinAt (fun t ↦ (Γ t).2.2) (rampedRate a δ r (Γ τ).2.2) (Ico 0 T_hit) τ) ∧
          Tendsto γ (𝓝[<] T_hit) (𝓝 (foldU a φ_hit, φ_hit)) ∧
          Tendsto Γ (𝓝[<] T_hit) (𝓝 (extFoldPoint a φ_hit)) ∧
          (∀ t : ℝ, HasDerivAt Γ_fast (rampedLayerVecField a (Γ_fast t)) t) ∧
          (∀ t : ℝ, (Γ_fast t).2 = (foldV a φ_hit, φ_hit)) ∧
          (∀ t : ℝ, (Γ_fast t).1 ∈ Ioo 0 (foldU a φ_hit)) ∧ StrictAnti (fun t ↦ (Γ_fast t).1) ∧
          Tendsto Γ_fast atBot (𝓝 (extFoldPoint a φ_hit)) ∧
          Tendsto Γ_fast atTop (𝓝 (0, foldV a φ_hit, φ_hit)) ∧
          ((0 : ℝ), foldV a φ_hit, φ_hit) ∈ extCritManifold0 ∧
          Γ_ext 0 = (0, foldV a φ_hit, φ_hit) ∧ (∀ τ : ℝ, Γ_ext τ ∈ extCritManifold0 ∧
            HasDerivAt (fun t ↦ (Γ_ext t).2.1) (reducedPredatorFlow (Γ_ext τ).2.1) τ) ∧
          Tendsto Γ_ext atTop (𝓝 (extEqO φ_hit))) :=
  ⟨rCrit_asymptotic ha0 ha1, fun _ hδ _ hr ↦ ⟨fun hlt ↦ prop5_tracking ha0 ha1 hδ.1 hδ.2 hr.1 hlt,
    fun heq ↦ heq ▸ prop5_canard ha0 ha1 hδ.1 hδ.2,
    fun hgt ↦ prop5_tipping ha0 ha1 hδ.1 hδ.2 hgt hr.2⟩⟩

end Papers.arxiv_2610_12319
