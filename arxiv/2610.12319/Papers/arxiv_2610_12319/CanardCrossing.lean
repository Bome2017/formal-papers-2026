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
public import Papers.arxiv_2610_12319.FoldedSaddleSeparatrix

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
import TauCeti.Topology.Separation.InvFunOn

/-!
# Finite-Time Crossing of the Singular Canard Across the Fold Curve

Proves finite-time crossing of `\Gamma_0 = W^s(FS_{\phi,r})` across `F_\phi` under the 2D
ramped reduced flow `\eqref{eq-9}` from `(1, \phi_{\mathrm{cross}}(a, r))` on `S_{0,\phi}^{1,a}`
onto `S_{0,\phi}^{1,r}`, and lifts the crossing to the 3D extended critical manifold `\eqref{eq-8}`.

## Main declarations

- `HasCanardCrossing`, `HasCanardCrossing.snd_eq`, `.mono_end`, `exists_hasCanardCrossing`,
  `canardCrossing_reducedFlow`, `canardCrossing_extCritManifold1`,
  `exists_canardCrossing_extCritManifold1`.
- Source & errata: `main.tex` (`arXiv:2610.12319v1`) Prop. 5 item 2 (lines 356, 553–554). None.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2610_12319

/-! ### 1. Left-Neighborhood Analysis and Separatrix Slope Relation -/

private lemma sepRHS_inv_eq_rampedReducedPreyFlow (a r u φ : ℝ) :
    (sepRHS a r u φ)⁻¹ = rampedReducedPreyFlow a r (u, φ) / r := by
  rw [sepRHS_def, rampedReducedPreyFlow_apply, sepDen_def, inv_div, div_div, mul_comm _ r]

private lemma sepPhi_left_repelling {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r)
    (hr : r ≤ sepRateBound a) :
    ∃ u_raw < fsUPlus a r, ∀ u ∈ Ioo u_raw (fsUPlus a r),
      a < u ∧ sepPhi a r u < 1 ∧ u < foldU a (sepPhi a r u) ∧
      0 < critGraph a (sepPhi a r u) u ∧ sepRHS a r u (sepPhi a r u) < 0 ∧
      HasDerivAt (sepPhi a r) (sepRHS a r u (sepPhi a r u)) u := by
  let φ := sepPhi a r; let ustar := fsUPlus a r; let phistar := fsPhiPlus a r
  obtain ⟨hs_sing, -, -⟩ := isSeparatrixGraph_iff.mp (sepPhi_spec ha0 ha1 hr0 hr)
  have heval : φ ustar = phistar := hs_sing.eval
  have hphi_hd : HasDerivAt φ (fsVecMinusSnd a r) ustar :=
    (hs_sing.contDiffAt.differentiableAt one_ne_zero).hasDerivAt.congr_deriv hs_sing.deriv
  have hca : ContinuousAt φ ustar := hs_sing.contDiffAt.continuousAt
  have hbd := fsUPlus_bounds ha0 ha1 hr0 (hr.trans sepRateBound_le_fsRateBound)
  have h2u_pos : 0 < 2 * ustar - a := by linarith only [hbd.1]
  have hphi_pos : 0 < phistar := by linarith only [(phiMin_mem_Ioo ha0 ha1).1, hbd.2.2.2.1]
  have hderiv_cont : ContinuousAt (deriv φ) ustar :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt.comp
      (hs_sing.contDiffAt.continuousAt_fderiv one_ne_zero)).congr (Eventually.of_forall fun _ ↦ rfl)
  have hderiv_neg_ev : ∀ᶠ u in 𝓝 ustar, deriv φ u < 0 := hderiv_cont.tendsto.eventually
    (Iio_mem_nhds (by rw [hs_sing.deriv]; exact (fsVecMinusSnd_gt_neg_half ha0 ha1 hr0 hr).2.2))
  have hmul_inv : phistar * (2 * ustar - a) = 1 := by
    rw [show phistar = (2 * ustar - a)⁻¹ from fsPhiPlus_def a r, inv_mul_cancel₀ h2u_pos.ne']
  let g : ℝ → ℝ := fun u ↦ φ u * (2 * u - a) - 1
  have hg_hd : HasDerivAt g (fsVecMinusSnd a r * (2 * ustar - a) + phistar * 2) ustar :=
    heval ▸ (hphi_hd.mul
      ((((hasDerivAt_id' ustar).const_mul 2).sub_const a).congr_deriv (mul_one 2))).sub_const 1
  have hg'_pos : 0 < fsVecMinusSnd a r * (2 * ustar - a) + phistar * 2 := by
    have hid : fsVecMinusSnd a r * (2 * ustar - a) + phistar * 2 = (2 * ustar - a) *
        (fsVecMinusSnd a r + 2 * phistar ^ 2) := by linear_combination -2 * phistar * hmul_inv
    have hslope := fsVecMinusSnd_gt_neg_half ha0 ha1 hr0 hr
    exact hid ▸ mul_pos h2u_pos (by linarith only [hslope.1, hslope.2.1])
  have hg_neg_ev : ∀ᶠ u in 𝓝[<] ustar, g u < 0 := by
    have htend : Tendsto (slope g ustar) (𝓝[<] ustar)
        (𝓝 (fsVecMinusSnd a r * (2 * ustar - a) + phistar * 2)) :=
      (hasDerivAt_iff_tendsto_slope.mp hg_hd).mono_left
        (nhdsWithin_mono _ fun _ (h : _ < ustar) ↦ ne_of_lt h)
    filter_upwards [htend.eventually (Ioi_mem_nhds hg'_pos), self_mem_nhdsWithin] with u hsl hu
    have hneg : u - ustar < 0 := sub_neg.mpr hu
    rw [slope_def_field, show g ustar = 0 by simp [g, heval, hmul_inv], sub_zero] at hsl
    simpa [div_mul_cancel₀ _ hneg.ne] using mul_neg_of_pos_of_neg hsl hneg
  have hφ_star : 0 < φ ustar ∧ φ ustar < 1 := by rw [heval]; exact ⟨hphi_pos, hbd.2.2.2.2⟩
  have hev_rep : ∀ᶠ u in 𝓝[<] ustar, a < u ∧ φ u < 1 ∧ u < foldU a (φ u) ∧
      0 < critGraph a (φ u) u ∧ sepRHS a r u (φ u) < 0 ∧
      HasDerivAt φ (sepRHS a r u (φ u)) u := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hbd.2.2.1),
      nhdsWithin_le_nhds (Iio_mem_nhds hbd.2.1),
      nhdsWithin_le_nhds (hca.tendsto.eventually (Ioi_mem_nhds hφ_star.1)),
      nhdsWithin_le_nhds (hca.tendsto.eventually (Iio_mem_nhds hφ_star.2)),
      nhdsWithin_le_nhds ((hs_sing.contDiffAt.eventually (by norm_num)).mono
        fun _ h ↦ h.differentiableAt one_ne_zero),
      nhdsWithin_le_nhds hderiv_neg_ev, nhdsWithin_le_nhds hs_sing.eventually_eq, hg_neg_ev]
      with u hua hu1 hφ0 hφ1 hdiff hdn hsol hgneg
    have hfold_gap : 0 < 1 + a * φ u - 2 * φ u * u := by
      dsimp [g] at hgneg; nlinarith only [hgneg]
    have hfold_lt : u < foldU a (φ u) := by
      rw [foldU_def, lt_div_iff₀ (mul_pos zero_lt_two hφ0)]; linarith only [hfold_gap]
    have hcrit_pos : 0 < critGraph a (φ u) u := by
      rw [critGraph_def]
      refine mul_pos ?_ (by linarith only [mem_Ioi.mp hua])
      nlinarith only [mem_Ioi.mp hua, mem_Iio.mp hu1, mem_Ioi.mp hφ0, mem_Iio.mp hφ1, ha0]
    have hsol' : -sepDen a r u (φ u) * deriv φ u = -r * (1 + a * φ u - 2 * φ u * u) := by
      simp only [desingVecField_apply, sepDen_def] at hsol ⊢; linear_combination hsol
    have hden_neg : sepDen a r u (φ u) < 0 := by
      by_contra hge; push Not at hge
      linarith only [hsol', mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hge) hdn.le,
        mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr0) hfold_gap]
    have hderiv_eq : deriv φ u = sepRHS a r u (φ u) := by
      rw [sepRHS_def, eq_div_iff hden_neg.ne]; linarith only [hsol']
    exact ⟨hua, hφ1, hfold_lt, hcrit_pos, hderiv_eq ▸ hdn, hderiv_eq ▸ hdiff.hasDerivAt⟩
  obtain ⟨u_raw, hu_raw, hIoo⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev_rep
  exact ⟨u_raw, mem_Iio.mp hu_raw, fun u hu ↦ hIoo hu⟩

/-! ### 2. Reduced-Flow Finite-Time Crossing (`HasCanardCrossing`) -/

/-- `HasCanardCrossing a r γ τ_cross τ_end` asserts that `γ` is a continuous curve of the
ramped reduced flow `\eqref{eq-9}` starting at `(1, \phi_{\mathrm{cross}}(a, r))`, remaining on
`S_{0,\phi}^{1,a}` for `\tau \in [0, \tau_{\mathrm{cross}})`, crossing `F_\phi` transversely at
`FS_{\phi,r}` at `\tau = \tau_{\mathrm{cross}}`, and continuing onto `S_{0,\phi}^{1,r}` for
`\tau \in (\tau_{\mathrm{cross}}, \tau_{\mathrm{end}}]`. -/
def HasCanardCrossing (a r : ℝ) (γ : ℝ → ℝ × ℝ) (τ_cross τ_end : ℝ) : Prop :=
  γ 0 = (1, phiCross a r) ∧ 0 < τ_cross ∧ τ_cross < τ_end ∧ ContinuousOn γ (Icc 0 τ_end) ∧
  (∀ τ ∈ Ico 0 τ_cross, foldU a (γ τ).2 < (γ τ).1 ∧ (γ τ).1 ≤ 1 ∧
    0 < critGraph a (γ τ).2 (γ τ).1 ∧ (γ τ).2 < 1) ∧
  IsIntegralCurveOn γ (fun _ ↦ rampedReducedFlow a r) (Ico 0 τ_cross) ∧
  γ τ_cross = fsPoint a r ∧ (fsPoint a r).1 = foldU a (fsPoint a r).2 ∧
  HasDerivAt γ (r / fsVecMinusSnd a r, r) τ_cross ∧ r / fsVecMinusSnd a r < 0 ∧
  (∀ τ ∈ Ioc τ_cross τ_end, (γ τ).1 < foldU a (γ τ).2 ∧ a < (γ τ).1 ∧
    0 < critGraph a (γ τ).2 (γ τ).1 ∧ (γ τ).2 < 1) ∧
  IsIntegralCurveOn γ (fun _ ↦ rampedReducedFlow a r) (Ioc τ_cross τ_end)

theorem HasCanardCrossing_def (a r : ℝ) (γ : ℝ → ℝ × ℝ) (τ_cross τ_end : ℝ) :
    HasCanardCrossing a r γ τ_cross τ_end =
      (γ 0 = (1, phiCross a r) ∧ 0 < τ_cross ∧ τ_cross < τ_end ∧ ContinuousOn γ (Icc 0 τ_end) ∧
      (∀ τ ∈ Ico 0 τ_cross, foldU a (γ τ).2 < (γ τ).1 ∧ (γ τ).1 ≤ 1 ∧
        0 < critGraph a (γ τ).2 (γ τ).1 ∧ (γ τ).2 < 1) ∧
      IsIntegralCurveOn γ (fun _ ↦ rampedReducedFlow a r) (Ico 0 τ_cross) ∧
      γ τ_cross = fsPoint a r ∧ (fsPoint a r).1 = foldU a (fsPoint a r).2 ∧
      HasDerivAt γ (r / fsVecMinusSnd a r, r) τ_cross ∧ r / fsVecMinusSnd a r < 0 ∧
      (∀ τ ∈ Ioc τ_cross τ_end, (γ τ).1 < foldU a (γ τ).2 ∧ a < (γ τ).1 ∧
        0 < critGraph a (γ τ).2 (γ τ).1 ∧ (γ τ).2 < 1) ∧
      IsIntegralCurveOn γ (fun _ ↦ rampedReducedFlow a r) (Ioc τ_cross τ_end)) := (rfl)

@[simp, grind =]
theorem hasCanardCrossing_iff {a r : ℝ} {γ : ℝ → ℝ × ℝ} {τ_cross τ_end : ℝ} :
    HasCanardCrossing a r γ τ_cross τ_end ↔
      γ 0 = (1, phiCross a r) ∧ 0 < τ_cross ∧ τ_cross < τ_end ∧ ContinuousOn γ (Icc 0 τ_end) ∧
      (∀ τ ∈ Ico 0 τ_cross, foldU a (γ τ).2 < (γ τ).1 ∧ (γ τ).1 ≤ 1 ∧
        0 < critGraph a (γ τ).2 (γ τ).1 ∧ (γ τ).2 < 1) ∧
      IsIntegralCurveOn γ (fun _ ↦ rampedReducedFlow a r) (Ico 0 τ_cross) ∧
      γ τ_cross = fsPoint a r ∧ (fsPoint a r).1 = foldU a (fsPoint a r).2 ∧
      HasDerivAt γ (r / fsVecMinusSnd a r, r) τ_cross ∧ r / fsVecMinusSnd a r < 0 ∧
      (∀ τ ∈ Ioc τ_cross τ_end, (γ τ).1 < foldU a (γ τ).2 ∧ a < (γ τ).1 ∧
        0 < critGraph a (γ τ).2 (γ τ).1 ∧ (γ τ).2 < 1) ∧
      IsIntegralCurveOn γ (fun _ ↦ rampedReducedFlow a r) (Ioc τ_cross τ_end) := Iff.rfl

/-- Any reduced-flow canard crossing satisfies `\phi(\tau) = \phi_{\mathrm{cross}}(a, r) + r \tau`
on `[0, \tau_{\mathrm{end}}]`. -/
theorem HasCanardCrossing.snd_eq {a r : ℝ} {γ : ℝ → ℝ × ℝ} {τ_cross τ_end : ℝ}
    (h : HasCanardCrossing a r γ τ_cross τ_end) {τ : ℝ} (hτ : τ ∈ Icc 0 τ_end) :
    (γ τ).2 = phiCross a r + r * τ := by
  obtain ⟨h0, hcp, hclt, hcont, -, hode_l, -, -, -, -, -, hode_r⟩ := hasCanardCrossing_iff.mp h
  let ψ : ℝ → ℝ := fun t ↦ (γ t).2 - (phiCross a r + r * t)
  have hψ_cont : ContinuousOn ψ (Icc 0 τ_end) :=
    (continuous_snd.comp_continuousOn hcont).sub (by fun_prop)
  have hconst (a' b' : ℝ) (s : Set ℝ) (hab : a' < b') (ha' : ψ a' = 0)
      (hc : ContinuousOn ψ (Icc a' b')) (hsub : Ioo a' b' ⊆ s)
      (hode : IsIntegralCurveOn γ (fun _ ↦ rampedReducedFlow a r) s) :
      ∀ t ∈ Icc a' b', ψ t = 0 := fun t ht ↦ by
    have hderiv : ∀ x ∈ interior (Icc a' b'), HasDerivWithinAt ψ 0 (interior (Icc a' b')) x := by
      intro x hx; rw [interior_Icc] at hx
      have hd2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ x)).comp_hasDerivAt x
        ((hasDerivWithinAt_iff_hasFDerivWithinAt.mpr (hode x (hsub hx))).hasDerivAt
          (mem_of_superset (Ioo_mem_nhds hx.1 hx.2) hsub))
      have hlin := (hasDerivAt_const x (phiCross a r)).fun_add ((hasDerivAt_id' x).const_mul r)
      exact ((hd2.fun_sub hlin).congr_deriv (by simp [rampedReducedFlow_def])).hasDerivWithinAt
    linarith only [antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a' b') hc hderiv
      (fun _ _ ↦ le_rfl) ⟨le_rfl, hab.le⟩ ht ht.1, monotoneOn_of_hasDerivWithinAt_nonneg
      (convex_Icc a' b') hc hderiv (fun _ _ ↦ le_rfl) ⟨le_rfl, hab.le⟩ ht ht.1, ha']
  have hψ_l := hconst 0 τ_cross (Ico 0 τ_cross) hcp (by simp [ψ, h0])
    (hψ_cont.mono (Icc_subset_Icc le_rfl hclt.le)) Ioo_subset_Ico_self hode_l
  have hψ_r := hconst τ_cross τ_end (Ioc τ_cross τ_end) hclt (hψ_l τ_cross ⟨hcp.le, le_rfl⟩)
    (hψ_cont.mono (Icc_subset_Icc hcp.le le_rfl)) Ioo_subset_Ioc_self hode_r
  exact sub_eq_zero.mp ((le_total τ τ_cross).elim
    (fun hle ↦ hψ_l τ ⟨hτ.1, hle⟩) (fun hge ↦ hψ_r τ ⟨hge, hτ.2⟩))

/-- A reduced-flow canard crossing restricts to any shorter post-crossing horizon
`\tau_{\mathrm{end}}' \in (\tau_{\mathrm{cross}}, \tau_{\mathrm{end}}]`. -/
theorem HasCanardCrossing.mono_end {a r : ℝ} {γ : ℝ → ℝ × ℝ} {τ_cross τ_end τ_end' : ℝ}
    (h : HasCanardCrossing a r γ τ_cross τ_end) (hlo : τ_cross < τ_end')
    (hhi : τ_end' ≤ τ_end) :
    HasCanardCrossing a r γ τ_cross τ_end' := by
  rw [hasCanardCrossing_iff] at h ⊢
  obtain ⟨h0, hcp, -, hc, hl, hol, hfs, hfu, hdc, hdc_neg, hr_bd, hor⟩ := h
  refine ⟨h0, hcp, hlo, hc.mono (Icc_subset_Icc le_rfl hhi), hl, hol, hfs, hfu, hdc, hdc_neg,
    fun τ hτ ↦ hr_bd τ ⟨hτ.1, hτ.2.trans hhi⟩,
    fun τ hτ ↦ (hor τ ⟨hτ.1, hτ.2.trans hhi⟩).mono (Ioc_subset_Ioc le_rfl hhi)⟩

/-- Existence of a finite-time reduced-flow canard crossing across `FS_{\phi,r}` from
`S_{0,\phi}^{1,a}` onto `S_{0,\phi}^{1,r}`. -/
theorem exists_hasCanardCrossing {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r)
    (hr : r ≤ sepRateBound a) :
    ∃ (γ : ℝ → ℝ × ℝ) (τ_cross τ_end : ℝ), HasCanardCrossing a r γ τ_cross τ_end := by
  let φ := sepPhi a r; let ustar := fsUPlus a r
  let phistar := fsPhiPlus a r; let phicross := phiCross a r
  obtain ⟨hs_sing, -, hs_Ioc⟩ := isSeparatrixGraph_iff.mp (sepPhi_spec ha0 ha1 hr0 hr)
  have hderiv0 : deriv φ ustar = fsVecMinusSnd a r := hs_sing.deriv
  have hbd := fsUPlus_bounds ha0 ha1 hr0 (hr.trans sepRateBound_le_fsRateBound)
  obtain ⟨u_raw, hu_raw, hIoo⟩ := sepPhi_left_repelling ha0 ha1 hr0 hr
  let u₀ := (max u_raw a + ustar) / 2; let u_rep := (u₀ + ustar) / 2
  have hu_raw_lt_u₀ : u_raw < u₀ := by
    dsimp [u₀]; linarith only [max_lt hu_raw hbd.2.2.1, le_max_left u_raw a]
  have hu₀_lt : u₀ < ustar := by dsimp [u₀]; linarith only [max_lt hu_raw hbd.2.2.1]
  have hrep_bd : u₀ < u_rep ∧ u_rep < ustar := by dsimp [u_rep]; constructor <;> linarith
  let K := Icc u₀ (1 + r / 4)
  have hK_deriv : ∀ u ∈ K, HasDerivAt φ (deriv φ u) u ∧ deriv φ u < 0 := fun u hu ↦ by
    rcases lt_trichotomy u ustar with hlt | rfl | hgt
    · obtain ⟨_, _, _, _, hrhs_neg, hhd⟩ := hIoo u ⟨hu_raw_lt_u₀.trans_le hu.1, hlt⟩
      exact ⟨hhd.deriv ▸ hhd, hhd.deriv ▸ hrhs_neg⟩
    · exact ⟨(hs_sing.contDiffAt.differentiableAt one_ne_zero).hasDerivAt,
        hderiv0.symm ▸ (fsVecMinusSnd_gt_neg_half ha0 ha1 hr0 hr).2.2⟩
    · obtain ⟨hmem, hhd⟩ := hs_Ioc u ⟨hgt, hu.2⟩
      exact ⟨hhd.deriv ▸ hhd,
        hhd.deriv ▸ (sepDomain_mem_properties ha0 ha1 hr0 hr hmem).2.2.2.2.2.2⟩
  have hK_cont : ContinuousOn φ K := fun u hu ↦ (hK_deriv u hu).1.continuousAt.continuousWithinAt
  have hK_anti : StrictAntiOn φ K := strictAntiOn_of_deriv_neg (convex_Icc _ _) hK_cont
    fun u hu ↦ by rw [interior_Icc] at hu; exact (hK_deriv u ⟨hu.1.le, hu.2.le⟩).2
  have hle_end : u₀ ≤ 1 + r / 4 := by linarith only [hu₀_lt, hbd.2.1, hr0]
  have hK_im : φ '' K = Icc (φ (1 + r / 4)) (φ u₀) := by
    ext p; refine ⟨?_, fun hp ↦ intermediate_value_Icc' hle_end hK_cont hp⟩
    rintro ⟨u, hu, rfl⟩
    exact ⟨hK_anti.antitoneOn hu ⟨hle_end, le_rfl⟩ hu.2,
      hK_anti.antitoneOn ⟨le_rfl, hle_end⟩ hu hu.1⟩
  let uOfPhi := Function.invFunOn φ K
  have hinv_cont : ContinuousOn uOfPhi (Icc (φ (1 + r / 4)) (φ u₀)) := by
    rw [← hK_im]
    simpa [uOfPhi] using ContinuousOn.continuousOn_invFunOn_image_of_isCompact
      hK_cont isCompact_Icc Subset.rfl hK_anti.injOn (by simp)
  have hinv_deriv : ∀ p ∈ Ioo (φ (1 + r / 4)) (φ u₀),
      HasDerivAt uOfPhi (deriv φ (uOfPhi p))⁻¹ p := fun p hp ↦ by
    have hp_im : p ∈ φ '' K := by rw [hK_im]; exact Ioo_subset_Icc_self hp
    obtain ⟨hφ_hd, hφ_neg⟩ := hK_deriv (uOfPhi p) (Function.invFunOn_mem hp_im)
    exact HasDerivAt.of_local_left_inverse
      (hinv_cont.continuousAt (mem_of_superset (Ioo_mem_nhds hp.1 hp.2) Ioo_subset_Icc_self))
      hφ_hd hφ_neg.ne (eventually_of_mem (Ioo_mem_nhds hp.1 hp.2) fun y hy ↦
        Function.invFunOn_eq (show y ∈ φ '' K from by rw [hK_im]; exact Ioo_subset_Icc_self hy))
  have hcross_eq : phicross = φ 1 := phiCross_eq_sepPhi hr0.ne'
  have hstar_eq : phistar = φ ustar := (sepPhi_at_fsUPlus ha0 ha1 hr0 hr).symm
  have hrep_mem : u_rep ∈ K := ⟨hrep_bd.1.le, by linarith only [hrep_bd.2, hbd.2.1, hr0]⟩
  have hustar_mem : ustar ∈ K := ⟨hu₀_lt.le, by linarith only [hbd.2.1, hr0]⟩
  have h1_mem : (1 : ℝ) ∈ K := ⟨hu₀_lt.le.trans hbd.2.1.le, by linarith only [hr0]⟩
  have hφ_end_lt_cross : φ (1 + r / 4) < phicross :=
    hcross_eq ▸ hK_anti h1_mem ⟨hle_end, le_rfl⟩ (by linarith only [hr0])
  have hφ_cross_lt_star : phicross < phistar := (phiCross_bounds ha0 ha1 hr0 hr).2.1
  have hφ_star_lt_rep : phistar < φ u_rep := hstar_eq ▸ hK_anti hrep_mem hustar_mem hrep_bd.2
  have hφ_rep_lt_u₀ : φ u_rep < φ u₀ := hK_anti ⟨le_rfl, hle_end⟩ hrep_mem hrep_bd.1
  let γ : ℝ → ℝ × ℝ := fun τ ↦ (uOfPhi (phicross + r * τ), phicross + r * τ)
  let τ_cross : ℝ := (phistar - phicross) / r; let τ_end : ℝ := (φ u_rep - phicross) / r
  have hτ_cross_pos : 0 < τ_cross := div_pos (sub_pos.mpr hφ_cross_lt_star) hr0
  have hτ_cross_lt : τ_cross < τ_end :=
    div_lt_div_of_pos_right (by linarith only [hφ_star_lt_rep]) hr0
  have hr_end : r * τ_end = φ u_rep - phicross := by dsimp [τ_end]; field_simp [hr0.ne']
  have hustar_inv : uOfPhi (φ ustar) = ustar := hK_anti.injOn.leftInvOn_invFunOn hustar_mem
  have hγ_0 : γ 0 = (1, phicross) := by
    dsimp [γ, uOfPhi]; rw [mul_zero, add_zero, hcross_eq, hK_anti.injOn.leftInvOn_invFunOn h1_mem]
  have hp_mem_Ioo : ∀ τ ∈ Icc 0 τ_end, phicross + r * τ ∈ Ioo (φ (1 + r / 4)) (φ u₀) :=
    fun τ hτ ↦ ⟨hφ_end_lt_cross.trans_le (le_add_of_nonneg_right (mul_nonneg hr0.le hτ.1)),
      by linarith only [hr_end ▸ mul_le_mul_of_nonneg_left hτ.2 hr0.le, hφ_rep_lt_u₀]⟩
  have hlin (t : ℝ) : HasDerivAt (fun s : ℝ ↦ phicross + r * s) r t := by
    simpa using (hasDerivAt_const t phicross).fun_add ((hasDerivAt_id' t).const_mul r)
  have hγ_cross_pt : phicross + r * τ_cross = phistar := by dsimp [τ_cross]; field_simp; ring
  have hγ_cross : γ τ_cross = fsPoint a r := by
    dsimp [γ]; rw [hγ_cross_pt, hstar_eq, hustar_inv, ← hstar_eq, fsPoint_def]
  have hγ_cross_deriv : HasDerivAt γ (r / fsVecMinusSnd a r, r) τ_cross := by
    have hinv_c := hinv_deriv phistar
      ⟨hφ_end_lt_cross.trans hφ_cross_lt_star, hφ_star_lt_rep.trans hφ_rep_lt_u₀⟩
    rw [hstar_eq, hustar_inv, hderiv0, ← hstar_eq, ← hγ_cross_pt] at hinv_c
    exact ((hinv_c.comp τ_cross (hlin τ_cross)).congr_deriv
      (inv_mul_eq_div _ _)).prodMk (hlin τ_cross)
  have hγ_K : ∀ τ ∈ Icc 0 τ_end, (γ τ).1 ∈ K ∧ φ (γ τ).1 = (γ τ).2 := fun τ hτ ↦ by
    have hp_im : (γ τ).2 ∈ φ '' K := by rw [hK_im]; exact Ioo_subset_Icc_self (hp_mem_Ioo τ hτ)
    exact ⟨Function.invFunOn_mem hp_im, Function.invFunOn_eq hp_im⟩
  have h_ode_of_ne : ∀ τ ∈ Icc 0 τ_end, phicross + r * τ ≠ phistar →
      HasDerivAt γ (rampedReducedFlow a r (γ τ)) τ := fun τ hτ hp_ne ↦ by
    obtain ⟨hu_mem, hφu⟩ := hγ_K τ hτ
    set p := phicross + r * τ; set u := uOfPhi p
    have huK : u ∈ K := hu_mem; have hφu' : φ u = p := hφu
    have hderiv_eq : deriv φ u = sepRHS a r u p := by
      rw [← hφu']
      rcases lt_or_gt_of_ne (show u ≠ ustar from fun h ↦ hp_ne (by rw [← hφu', h, ← hstar_eq]))
          with hlt | hgt
      · exact (hIoo u ⟨hu_raw_lt_u₀.trans_le huK.1, hlt⟩).2.2.2.2.2.deriv
      · exact (hs_Ioc u ⟨hgt, huK.2⟩).2.deriv
    refine (((hinv_deriv p (hp_mem_Ioo τ hτ)).comp τ (hlin τ)).congr_deriv ?_).prodMk (hlin τ)
    change (deriv φ u)⁻¹ * r = rampedReducedPreyFlow a r (u, p)
    rw [hderiv_eq, sepRHS_inv_eq_rampedReducedPreyFlow, div_mul_cancel₀ _ hr0.ne']
  refine ⟨γ, τ_cross, τ_end, hγ_0, hτ_cross_pos, hτ_cross_lt, (hinv_cont.comp (by fun_prop)
      fun τ hτ ↦ Ioo_subset_Icc_self (hp_mem_Ioo τ hτ)).prodMk (by fun_prop), ?_, ?_, hγ_cross,
    by rw [fsPoint_fst, fsPoint_snd]; exact fsUPlus_eq_foldU (by linarith only [hbd.1]),
    hγ_cross_deriv, div_neg_of_pos_of_neg hr0 (fsVecMinusSnd_gt_neg_half ha0 ha1 hr0 hr).2.2,
    ?_, ?_⟩
  · intro τ hτ; obtain ⟨hu_mem, hφu⟩ := hγ_K τ ⟨hτ.1, hτ.2.le.trans hτ_cross_lt.le⟩
    have hp_lt : φ (γ τ).1 < φ ustar := by
      rw [hφu, ← hstar_eq]; dsimp [γ]; linarith only [mul_lt_mul_of_pos_left hτ.2 hr0, hγ_cross_pt]
    have hu_gt : ustar < (γ τ).1 :=
      lt_of_not_ge fun hle ↦ not_le_of_gt hp_lt (hK_anti.antitoneOn hu_mem hustar_mem hle)
    have hu_le1 : (γ τ).1 ≤ 1 := le_of_not_gt fun hgt ↦ not_le_of_gt (hK_anti h1_mem hu_mem hgt)
      (hφu.symm ▸ hcross_eq ▸ le_add_of_nonneg_right (mul_nonneg hr0.le hτ.1))
    have hmem : ((γ τ).1, (γ τ).2) ∈ sepDomain a r :=
      (show sepPhi a r (γ τ).1 = (γ τ).2 from hφu) ▸ (hs_Ioc (γ τ).1 ⟨hu_gt, hu_mem.2⟩).1
    have hprop := sepDomain_mem_properties ha0 ha1 hr0 hr hmem
    have hcrit : 0 < critGraph a (γ τ).2 (γ τ).1 := by
      rw [critGraph_def]; exact mul_pos (by nlinarith only [hprop.2.2.1, hu_le1,
        (mem_sepDomain_iff.mp hmem).2.2.2, ha0, hbd.2.2.1, hu_gt])
        (by linarith only [hbd.2.2.1, hu_gt])
    exact ⟨hprop.2.2.2.2.1, hu_le1, hcrit, (mem_sepDomain_iff.mp hmem).2.2.2⟩
  · exact fun τ hτ ↦ (h_ode_of_ne τ ⟨hτ.1, hτ.2.le.trans hτ_cross_lt.le⟩
      (by linarith only [mul_lt_mul_of_pos_left hτ.2 hr0, hγ_cross_pt])).hasDerivWithinAt
      |>.hasFDerivAtFilter
  · intro τ hτ; obtain ⟨hu_mem, hφu⟩ := hγ_K τ ⟨hτ_cross_pos.le.trans hτ.1.le, hτ.2⟩
    have hp_gt : φ ustar < φ (γ τ).1 := by
      rw [hφu, ← hstar_eq]; dsimp [γ]; linarith only [mul_lt_mul_of_pos_left hτ.1 hr0, hγ_cross_pt]
    have hu_lt : (γ τ).1 < ustar :=
      lt_of_not_ge fun hge ↦ not_le_of_gt hp_gt (hK_anti.antitoneOn hustar_mem hu_mem hge)
    obtain ⟨hua, hφ1, hfold, hcrit, _, _⟩ := hIoo (γ τ).1 ⟨hu_raw_lt_u₀.trans_le hu_mem.1, hu_lt⟩
    have hφu' : sepPhi a r (γ τ).1 = (γ τ).2 := hφu
    rw [hφu'] at hfold hcrit hφ1; exact ⟨hfold, hua, hcrit, hφ1⟩
  · exact fun τ hτ ↦ (h_ode_of_ne τ ⟨hτ_cross_pos.le.trans hτ.1.le, hτ.2⟩
      (by linarith only [mul_lt_mul_of_pos_left hτ.1 hr0, hγ_cross_pt])).hasDerivWithinAt
      |>.hasFDerivAtFilter

/-- Headline finite-time crossing theorem along `\Gamma_0 = W^s(FS_{\phi,r})` under the
2D ramped reduced flow `\eqref{eq-9}`. -/
theorem canardCrossing_reducedFlow {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r)
    (hr : r ≤ sepRateBound a) :
    ∃ (γ : ℝ → ℝ × ℝ) (τ_cross τ_end : ℝ),
      γ 0 = (1, phiCross a r) ∧ 0 < τ_cross ∧ τ_cross < τ_end ∧
      ContinuousOn γ (Icc 0 τ_end) ∧
      (∀ τ ∈ Ico 0 τ_cross, foldU a (γ τ).2 < (γ τ).1 ∧ (γ τ).1 ≤ 1 ∧
        0 < critGraph a (γ τ).2 (γ τ).1 ∧ (γ τ).2 < 1) ∧
      IsIntegralCurveOn γ (fun _ ↦ rampedReducedFlow a r) (Ico 0 τ_cross) ∧
      γ τ_cross = fsPoint a r ∧ (fsPoint a r).1 = foldU a (fsPoint a r).2 ∧
      HasDerivAt γ (r / fsVecMinusSnd a r, r) τ_cross ∧ r / fsVecMinusSnd a r < 0 ∧
      (∀ τ ∈ Ioc τ_cross τ_end, (γ τ).1 < foldU a (γ τ).2 ∧ a < (γ τ).1 ∧
        0 < critGraph a (γ τ).2 (γ τ).1 ∧ (γ τ).2 < 1) ∧
      IsIntegralCurveOn γ (fun _ ↦ rampedReducedFlow a r) (Ioc τ_cross τ_end) := by
  obtain ⟨γ, τ_cross, τ_end, h⟩ := exists_hasCanardCrossing ha0 ha1 hr0 hr
  exact ⟨γ, τ_cross, τ_end, hasCanardCrossing_iff.mp h⟩

/-! ### 3. Lifted 3D Crossing on the Extended Critical Manifold `S_{0,\phi}^1` -/

/-- Lifted 3D corollary of `HasCanardCrossing`: `\Gamma(\tau) = (u(\tau), v(\tau), \phi(\tau))`
with `v = (1 - \phi u)(u - a)` lies on `extCritManifold1Attr a` (`S_{0,\phi}^{1,a}`) and
solves `\eqref{eq-8}` on `[0, \tau_{\mathrm{cross}})`, crosses `F_\phi` at
`extFoldPoint a (fsPhiPlus a r)`, and solves `\eqref{eq-8}` on `extCritManifold1Rep a`
(`S_{0,\phi}^{1,r}`) for `\tau \in (\tau_{\mathrm{cross}}, \tau_{\mathrm{end}}]`. -/
theorem canardCrossing_extCritManifold1 {a δ r : ℝ} {γ : ℝ → ℝ × ℝ} {τ_cross τ_end : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r) (hr : r ≤ sepRateBound a)
    (hcan : HasCanardCrossing a r γ τ_cross τ_end)
    (hlo : phiMinDelta a δ ≤ phiCross a r) (hhi : (γ τ_end).2 < phiMaxDelta δ) :
    let Γ : ℝ → ℝ × ℝ × ℝ := fun τ ↦ ((γ τ).1, critGraph a (γ τ).2 (γ τ).1, (γ τ).2)
    ContinuousOn Γ (Icc 0 τ_end) ∧ Γ 0 = extEqS a (phiCross a r) ∧
    (∀ τ ∈ Ico 0 τ_cross, Γ τ ∈ extCritManifold1Attr a ∧
      (0 : ℝ) = (Γ τ).1 * (1 - (Γ τ).2.2 * (Γ τ).1) * ((Γ τ).1 - a) - (Γ τ).1 * (Γ τ).2.1 ∧
      HasDerivWithinAt (fun t ↦ (Γ t).2.1) ((Γ τ).2.1 * ((Γ τ).1 - 1)) (Ico 0 τ_cross) τ ∧
      HasDerivWithinAt (fun t ↦ (Γ t).2.2) (rampedRate a δ r (Γ τ).2.2) (Ico 0 τ_cross) τ) ∧
    Γ τ_cross = extFoldPoint a (fsPhiPlus a r) ∧
    (∀ τ ∈ Ioc τ_cross τ_end, Γ τ ∈ extCritManifold1Rep a ∧
      (0 : ℝ) = (Γ τ).1 * (1 - (Γ τ).2.2 * (Γ τ).1) * ((Γ τ).1 - a) - (Γ τ).1 * (Γ τ).2.1 ∧
      HasDerivWithinAt (fun t ↦ (Γ t).2.1) ((Γ τ).2.1 * ((Γ τ).1 - 1)) (Ioc τ_cross τ_end) τ ∧
      HasDerivWithinAt (fun t ↦ (Γ t).2.2) (rampedRate a δ r (Γ τ).2.2)
        (Ioc τ_cross τ_end) τ) := by
  obtain ⟨h0, hcp, hclt, hcont, h_attr, hode_attr, hfs, -, -, -, h_rep, hode_rep⟩ :=
    hasCanardCrossing_iff.mp hcan
  have hstrip : ∀ τ ∈ Icc 0 τ_end, (γ τ).2 ∈ Ico (phiMinDelta a δ) (phiMaxDelta δ) := fun τ hτ ↦ by
    rw [hcan.snd_eq hτ]; rw [hcan.snd_eq ⟨hcp.le.trans hclt.le, le_rfl⟩] at hhi
    exact ⟨by nlinarith only [hlo, hr0, hτ.1], by nlinarith only [hr0, hτ.2, hhi]⟩
  have hφ_pos : ∀ τ ∈ Icc 0 τ_end, 0 < (γ τ).2 := fun τ hτ ↦ by
    rw [hcan.snd_eq hτ]; nlinarith only [(phiCross_bounds ha0 ha1 hr0 hr).1,
      (by norm_num : (0 : ℝ) < 1 / 2).trans (phiMin_mem_Ioo ha0 ha1).1, hr0, hτ.1]
  have h3_attr := prop3_lift_critManifold1 hode_attr (fun τ hτ ↦ by
    linarith only [((desing_rescaling_relation a r (γ τ).1 (γ τ).2).2.1
      (hφ_pos τ ⟨hτ.1, hτ.2.le.trans hclt.le⟩)).mpr (h_attr τ hτ).1])
    (fun τ hτ ↦ hstrip τ ⟨hτ.1, hτ.2.le.trans hclt.le⟩)
  have h3_rep := prop3_lift_critManifold1 hode_rep (fun τ hτ ↦ by
    linarith only [((desing_rescaling_relation a r (γ τ).1 (γ τ).2).2.2
      (hφ_pos τ ⟨hcp.le.trans hτ.1.le, hτ.2⟩)).mpr (h_rep τ hτ).1])
    (fun τ hτ ↦ hstrip τ ⟨hcp.le.trans hτ.1.le, hτ.2⟩)
  have hΓ_cont : ContinuousOn (fun τ ↦ ((γ τ).1, critGraph a (γ τ).2 (γ τ).1, (γ τ).2))
      (Icc 0 τ_end) := by simp only [critGraph_def]; fun_prop
  have hΓ_fold : ((γ τ_cross).1, critGraph a (γ τ_cross).2 (γ τ_cross).1, (γ τ_cross).2) =
      extFoldPoint a (fsPhiPlus a r) := by
    have h2u : 2 * fsUPlus a r - a ≠ 0 := by
      linarith only [(fsUPlus_bounds ha0 ha1 hr0 (hr.trans sepRateBound_le_fsRateBound)).1]
    rw [hfs, fsPoint_fst, fsPoint_snd, extFoldPoint_apply, fsUPlus_eq_foldU h2u,
      critGraph_foldU (by rw [fsPhiPlus_def]; exact inv_ne_zero h2u)]
  refine ⟨hΓ_cont, by dsimp only; rw [h0, critGraph_def, extEqS_apply]; simp, fun τ hτ ↦ ?_,
    hΓ_fold, fun τ hτ ↦ ?_⟩
  · obtain ⟨hfold, _, hcrit, _⟩ := h_attr τ hτ; obtain ⟨h0eq, hdv, hdφ⟩ := h3_attr τ hτ
    have hfold_pos : 0 < foldU a (γ τ).2 := by
      rw [foldU_def]; have := hφ_pos τ ⟨hτ.1, hτ.2.le.trans hclt.le⟩; positivity
    exact ⟨mem_extCritManifold1Attr_iff.mpr ⟨mem_extCritManifold1_iff.mpr
      ⟨(hfold_pos.trans hfold).le, hcrit.le, critGraph_def _ _ _⟩, hfold⟩, h0eq, hdv, hdφ⟩
  · obtain ⟨hfold, hua, hcrit, _⟩ := h_rep τ hτ; obtain ⟨h0eq, hdv, hdφ⟩ := h3_rep τ hτ
    exact ⟨mem_extCritManifold1Rep_iff.mpr ⟨mem_extCritManifold1_iff.mpr
      ⟨(ha0.trans hua).le, hcrit.le, critGraph_def _ _ _⟩, hfold⟩, h0eq, hdv, hdφ⟩

/-- Existence of a lifted 3D canard crossing for any `\delta` satisfying
`\phi_{\min,\delta} \le \phi_{\mathrm{cross}}(a, r)` and `\phi^*(a, r) < \phi_{\max,\delta}`. -/
theorem exists_canardCrossing_extCritManifold1 {a δ r : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hr0 : 0 < r) (hr : r ≤ sepRateBound a)
    (hlo : phiMinDelta a δ ≤ phiCross a r) (hhi : fsPhiPlus a r < phiMaxDelta δ) :
    ∃ (γ : ℝ → ℝ × ℝ) (τ_cross τ_end : ℝ),
      HasCanardCrossing a r γ τ_cross τ_end ∧ (γ τ_end).2 < phiMaxDelta δ ∧
      let Γ : ℝ → ℝ × ℝ × ℝ := fun τ ↦ ((γ τ).1, critGraph a (γ τ).2 (γ τ).1, (γ τ).2)
      ContinuousOn Γ (Icc 0 τ_end) ∧ Γ 0 = extEqS a (phiCross a r) ∧
      (∀ τ ∈ Ico 0 τ_cross, Γ τ ∈ extCritManifold1Attr a ∧
        (0 : ℝ) = (Γ τ).1 * (1 - (Γ τ).2.2 * (Γ τ).1) * ((Γ τ).1 - a) - (Γ τ).1 * (Γ τ).2.1 ∧
        HasDerivWithinAt (fun t ↦ (Γ t).2.1) ((Γ τ).2.1 * ((Γ τ).1 - 1)) (Ico 0 τ_cross) τ ∧
        HasDerivWithinAt (fun t ↦ (Γ t).2.2) (rampedRate a δ r (Γ τ).2.2) (Ico 0 τ_cross) τ) ∧
      Γ τ_cross = extFoldPoint a (fsPhiPlus a r) ∧
      (∀ τ ∈ Ioc τ_cross τ_end, Γ τ ∈ extCritManifold1Rep a ∧
        (0 : ℝ) = (Γ τ).1 * (1 - (Γ τ).2.2 * (Γ τ).1) * ((Γ τ).1 - a) - (Γ τ).1 * (Γ τ).2.1 ∧
        HasDerivWithinAt (fun t ↦ (Γ t).2.1) ((Γ τ).2.1 * ((Γ τ).1 - 1)) (Ioc τ_cross τ_end) τ ∧
        HasDerivWithinAt (fun t ↦ (Γ t).2.2) (rampedRate a δ r (Γ τ).2.2)
          (Ioc τ_cross τ_end) τ) := by
  obtain ⟨γ, τ_cross, τ_end₀, hcan₀⟩ := exists_hasCanardCrossing ha0 ha1 hr0 hr
  obtain ⟨-, hcp₀, hclt₀, -, -, -, hfs₀, -⟩ := hasCanardCrossing_iff.mp hcan₀
  let τ_end := min τ_end₀ (τ_cross + (phiMaxDelta δ - fsPhiPlus a r) / (2 * r))
  have hτ_lo : τ_cross < τ_end :=
    lt_min hclt₀ (by linarith only [div_pos (sub_pos.mpr hhi) (mul_pos zero_lt_two hr0)])
  have hcan := hcan₀.mono_end hτ_lo (min_le_left _ _)
  have hcross_val : phiCross a r + r * τ_cross = fsPhiPlus a r := by
    rw [← hcan₀.snd_eq ⟨hcp₀.le, hclt₀.le⟩, hfs₀, fsPoint_snd]
  have hend_lt : (γ τ_end).2 < phiMaxDelta δ := by
    rw [hcan.snd_eq ⟨hcp₀.le.trans hτ_lo.le, le_rfl⟩]
    have hmul : r * τ_end ≤ r * τ_cross + (phiMaxDelta δ - fsPhiPlus a r) / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hr0.le).trans_eq (by field_simp [hr0.ne'])
    linarith only [hcross_val, hmul, hhi]
  exact ⟨γ, τ_cross, τ_end, hcan, hend_lt,
    canardCrossing_extCritManifold1 ha0 ha1 hr0 hr hcan hlo hend_lt⟩

end Papers.arxiv_2610_12319
