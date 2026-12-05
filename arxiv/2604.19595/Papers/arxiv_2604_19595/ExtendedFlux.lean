module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Berti, Andrea Corli, Luisa Malaguti,
   "Shock wavefronts for parabolic equations with sign-changing diffusivity", arXiv:2604.19595,
   https://arxiv.org/abs/2604.19595. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2604_19595.SemiWavefronts

/-!
# Continuous Extension of the Reduced Flux Profile

This module formalizes in Lean with standard axioms the continuous extension
`extendedFluxProfile` of the reduced flux profile $z(\mu)$ on $\varphi(I)$, vanishing at
critical/constant points ($0, \alpha, \gamma, \beta, 1$), asymptotic vanishing of
$(P \circ \varphi)'$ at $\pm\infty$, and reflection symmetry.

## Main declarations

- `extendedFluxProfile`, `IsRegularTravelingWave.extendedFluxProfile_comp_eq_deriv_potential`,
  `IsRegularTravelingWave.continuousOn_extendedFluxProfile_image`,
  `IsRegularTravelingWave.extendedFluxProfile_reflect`.
- `IsRegularTravelingWave.extendedFluxProfile_alpha_eq_zero`,
  `IsRegularTravelingWave.extendedFluxProfile_beta_eq_zero`,
  `IsRegularTravelingWave.extendedFluxProfile_zero_eq_zero_of_mem`,
  `IsRegularTravelingWave.extendedFluxProfile_one_eq_zero_of_mem`,
  `IsRegularTravelingWave.extendedFluxProfile_eq_zero_of_const_interval`.

## Source correspondence

- Continuous extension on image, reflection, and vanishing (`\label{l:extended}` preludes):
  `extendedFluxProfile`, `IsRegularTravelingWave.continuousOn_extendedFluxProfile_image`.

## Formalization Notes

None in the statements and proofs formalized in this module.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Interval Pointwise Topology

namespace Papers.arxiv_2604_19595

noncomputable section

/-! ### 2. Continuous Extension of the Reduced Flux and Boundary Values -/

/-- Extended flux function on $\overline{\varphi(I)}$ defined via a continuous primitive of
$-c\,\varphi'(\xi) - g(\varphi(\xi))$ along the profile, matching `(P ∘ φ)'(ξ)` everywhere in
`regLocus P I φ` and extending continuously to `closure (φ '' I)`. -/
noncomputable def extendedFluxProfile (P g : ℝ → ℝ) (I : Set ℝ) (c : ℝ) (φ : ℝ → ℝ)
    (μ : ℝ) : ℝ := by
  classical
  exact if h : ContDiffOn ℝ 2 P (Icc 0 1) ∧ ContinuousOn g (Icc 0 1) ∧
      IsRegularTravelingWave P g I c φ then
    let H : ℝ → ℝ := (h.2.2.1.exists_continuousOn_flux_add_convection h.1 h.2.1).choose
    if _ : μ ∈ φ '' I then
      H (Function.invFunOn φ I μ) - c * μ
    else limUnder (𝓝[φ '' I] μ) (fun ν ↦ H (Function.invFunOn φ I ν) - c * ν)
  else 0

theorem extendedFluxProfile_def (P g : ℝ → ℝ) (I : Set ℝ) (c : ℝ) (φ : ℝ → ℝ) :
    extendedFluxProfile P g I c φ = fun μ ↦ by
      classical
      exact if h : ContDiffOn ℝ 2 P (Icc 0 1) ∧ ContinuousOn g (Icc 0 1) ∧
          IsRegularTravelingWave P g I c φ then
        let H : ℝ → ℝ := (h.2.2.1.exists_continuousOn_flux_add_convection h.1 h.2.1).choose
        if _ : μ ∈ φ '' I then
          H (Function.invFunOn φ I μ) - c * μ
        else limUnder (𝓝[φ '' I] μ) (fun ν ↦ H (Function.invFunOn φ I ν) - c * ν)
      else 0 := by rfl

section ExtendedFlux

variable {P g : ℝ → ℝ} {α γ β : ℝ} {I : Set ℝ} {c : ℝ} {φ : ℝ → ℝ}

private lemma continuousOn_extendedFlux_helper
    (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hreg : IsRegularTravelingWave P g I c φ) (H : ℝ → ℝ)
    (hH_cont : ContinuousOn H I)
    (hH_deriv : ∀ ξ ∈ contLocus I φ, HasDerivAt H (-g (φ ξ)) ξ)
    (hH_eq : EqOn H (fun ξ ↦ deriv (P ∘ φ) ξ + c * φ ξ) (contLocus I φ))
    (hmono : MonotoneOn φ I ∨ AntitoneOn φ I) :
    (∀ ξ₁ ∈ I, ∀ ξ₂ ∈ I, φ ξ₁ = φ ξ₂ → H ξ₁ = H ξ₂) ∧
    (∀ ξ ∈ I, HasDerivAt (P ∘ φ) (H ξ - c * φ ξ) ξ) ∧
    EqOn (fun ξ ↦ H ξ - c * φ ξ) (deriv (P ∘ φ)) I := by
  have hcont_Pφ : ContDiffOn ℝ 1 (P ∘ φ) I := by
    have heq : contLocus I φ = I := contLocus_eq_of_isRegularTravelingWave hreg
    rw [← heq]
    exact hreg.1.contDiffOn_potential_comp_contLocus hP hg
  have hhd_Pφ : ∀ ξ ∈ I, HasDerivAt (P ∘ φ) (H ξ - c * φ ξ) ξ := by
    intro ξ hξ
    have hξc := mem_contLocus_of_isRegularTravelingWave hreg hξ
    have hopen := hreg.1.1.isOpen
    have hda := ((hcont_Pφ.differentiableOn one_ne_zero ξ hξ).differentiableAt
      (hopen.mem_nhds hξ)).hasDerivAt
    have hder : deriv (P ∘ φ) ξ = H ξ - c * φ ξ := by
      have heq := hH_eq hξc
      dsimp only at heq
      linarith
    rwa [hder] at hda
  have heq_deriv : EqOn (fun ξ ↦ H ξ - c * φ ξ) (deriv (P ∘ φ)) I := fun ξ hξ ↦
    (hhd_Pφ ξ hξ).deriv.symm
  have hconst : ∀ ξ₁ ∈ I, ∀ ξ₂ ∈ I, φ ξ₁ = φ ξ₂ → H ξ₁ = H ξ₂ := by
    intro ξ₁ hξ₁ ξ₂ hξ₂ heq
    wlog hle : ξ₁ ≤ ξ₂ generalizing ξ₁ ξ₂
    · exact (this ξ₂ hξ₂ ξ₁ hξ₁ heq.symm (le_of_not_ge hle)).symm
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    have hflat : ∀ x ∈ Icc ξ₁ ξ₂, φ x = φ ξ₁ := fun x hx ↦ by
      have hxI : x ∈ I := hreg.1.1.ordConnected.out hξ₁ hξ₂ hx
      rcases hmono with hm | ha
      · exact le_antisymm (heq ▸ hm hxI hξ₂ hx.2) (hm hξ₁ hxI hx.1)
      · exact le_antisymm (ha hξ₁ hxI hx.1) (heq ▸ ha hxI hξ₂ hx.2)
    have hsubI : Icc ξ₁ ξ₂ ⊆ I := hreg.1.1.ordConnected.out hξ₁ hξ₂
    have hPφ_const : ∀ x ∈ Icc ξ₁ ξ₂, (P ∘ φ) x = (P ∘ φ) ξ₁ := fun x hx ↦ by
      change P (φ x) = P (φ ξ₁); rw [hflat x hx]
    have hd_Pφ_zero : ∀ x ∈ Ioo ξ₁ ξ₂, deriv (P ∘ φ) x = 0 := fun x hx ↦ by
      have hxIcc : x ∈ Icc ξ₁ ξ₂ := Ioo_subset_Icc_self hx
      have hev : P ∘ φ =ᶠ[𝓝 x] fun _ ↦ P (φ ξ₁) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using hPφ_const y (Ioo_subset_Icc_self hy)
      exact (hasDerivAt_const x (P (φ ξ₁)) |>.congr_of_eventuallyEq hev).deriv
    have hH_const : H ξ₂ = H ξ₁ := by
      have hderiv_zero : ∀ x ∈ Ioo ξ₁ ξ₂, HasDerivAt H 0 x := fun x hx ↦ by
        have hxI : x ∈ I := hsubI (Ioo_subset_Icc_self hx)
        have hhd := hH_deriv x (mem_contLocus_of_isRegularTravelingWave hreg hxI)
        have hd_zero_H : -g (φ x) = 0 := by
          have heq_x := heq_deriv hxI
          have hd_x := hd_Pφ_zero x hx
          have hx_c := mem_contLocus_of_isRegularTravelingWave hreg hxI
          have hev_H : (fun y ↦ H y - c * φ y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
            filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
            have hyI := hsubI (Ioo_subset_Icc_self hy)
            have hd0 := hd_Pφ_zero y hy
            have heq_y : H y - c * φ y = deriv (P ∘ φ) y := heq_deriv hyI
            linarith
          have hsub_hd : HasDerivAt (fun y ↦ H y - c * φ y) (-g (φ x)) x := by
            have hφ_ev : φ =ᶠ[𝓝 x] fun _ ↦ φ ξ₁ := by
              filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using
                hflat y (Ioo_subset_Icc_self hy)
            have hcφ_hd : HasDerivAt (fun y ↦ c * φ y) 0 x :=
              (hasDerivAt_const x (c * φ ξ₁)).congr_of_eventuallyEq
                (hφ_ev.mono fun y hy ↦ by dsimp only; rw [hy])
            simpa using hhd.fun_sub hcφ_hd
          have h0_hd : HasDerivAt (fun y ↦ H y - c * φ y) 0 x :=
            (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev_H
          exact hsub_hd.unique h0_hd
        rwa [hd_zero_H] at hhd
      have hH_const' : H ξ₂ = H ξ₁ := by
        by_contra! hne
        have hcont : ContinuousOn H (Icc ξ₁ ξ₂) := hH_cont.mono hsubI
        obtain ⟨c₀, hc₀, hslope⟩ := exists_hasDerivAt_eq_slope H (fun _ ↦ 0) hlt hcont
          fun x hx ↦ hderiv_zero x hx
        have : (H ξ₂ - H ξ₁) / (ξ₂ - ξ₁) = 0 := hslope.symm
        rw [div_eq_zero_iff] at this
        rcases this with hsub | hden
        · exact hne (sub_eq_zero.mp hsub)
        · linarith
      exact hH_const'
    exact hH_const.symm
  exact ⟨hconst, hhd_Pφ, heq_deriv⟩

theorem IsRegularTravelingWave.extendedFluxProfile_comp_eq_deriv_potential
    (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hreg : IsRegularTravelingWave P g I c φ)
    (hmono : MonotoneOn φ I ∨ AntitoneOn φ I)
    {ξ : ℝ} (hξ : ξ ∈ I) :
    extendedFluxProfile P g I c φ (φ ξ) = deriv (P ∘ φ) ξ := by
  classical
  have hcond : ContDiffOn ℝ 2 P (Icc 0 1) ∧ ContinuousOn g (Icc 0 1) ∧
      IsRegularTravelingWave P g I c φ := ⟨hP, hg, hreg⟩
  let H := (hreg.1.exists_continuousOn_flux_add_convection hP hg).choose
  have hspec := (hreg.1.exists_continuousOn_flux_add_convection hP hg).choose_spec
  obtain ⟨hconst, _, heq_deriv⟩ := continuousOn_extendedFlux_helper hP hg hreg H
    hspec.1 hspec.2.2.2 hspec.2.2.1 hmono
  have hmem : φ ξ ∈ φ '' I := ⟨ξ, hξ, rfl⟩
  rw [extendedFluxProfile_def]
  dsimp only
  rw [dite_eq_left hcond, dite_eq_left hmem]
  have hinv_mem : Function.invFunOn φ I (φ ξ) ∈ I :=
    (surjOn_image φ I).mapsTo_invFunOn hmem
  have hinv_eq : φ (Function.invFunOn φ I (φ ξ)) = φ ξ :=
    (surjOn_image φ I).rightInvOn_invFunOn hmem
  have hH_eq : H (Function.invFunOn φ I (φ ξ)) = H ξ :=
    hconst (Function.invFunOn φ I (φ ξ)) hinv_mem ξ hξ hinv_eq
  exact (congrArg (· - c * φ ξ) hH_eq).trans (heq_deriv hξ)

theorem IsRegularTravelingWave.extendedFluxProfile_eq_rawFluxProfile
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hcondG : IsConditionG g γ) (hreg : IsRegularTravelingWave P g I c φ)
    (hmono : MonotoneOn φ I ∨ AntitoneOn φ I)
    {μ : ℝ} (hμ : μ ∈ φ '' activeWaveLocus P γ I φ) :
    extendedFluxProfile P g I c φ μ = rawFluxProfile P γ I φ μ := by
  obtain ⟨ξ, hξ, rfl⟩ := hμ
  rw [hreg.extendedFluxProfile_comp_eq_deriv_potential hR.1 hR.2.1 hmono
    (activeWaveLocus_subset_domain hξ)]
  exact (hreg.rawFluxProfile_eq_deriv_potential hR hord hcondG hmono hξ).1.symm

theorem IsRegularTravelingWave.continuousOn_extendedFluxProfile_image
    (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hreg : IsRegularTravelingWave P g I c φ)
    (hmono : MonotoneOn φ I ∨ AntitoneOn φ I) :
    ContinuousOn (extendedFluxProfile P g I c φ) (φ '' I) := by
  classical
  let H := (hreg.1.exists_continuousOn_flux_add_convection hP hg).choose
  have hspec := (hreg.1.exists_continuousOn_flux_add_convection hP hg).choose_spec
  obtain ⟨hconst, _, heq_deriv⟩ := continuousOn_extendedFlux_helper hP hg hreg H
    hspec.1 hspec.2.2.2 hspec.2.2.1 hmono
  have hcomp_eq : ∀ ξ ∈ I, extendedFluxProfile P g I c φ (φ ξ) = H ξ - c * φ ξ := fun ξ hξ ↦ by
    rw [hreg.extendedFluxProfile_comp_eq_deriv_potential hP hg hmono hξ]
    exact (heq_deriv hξ).symm
  have hF_cont : ContinuousOn (fun ξ ↦ H ξ - c * φ ξ) I :=
    hspec.1.sub (continuousOn_const.mul hreg.2)
  intro μ₀ hμ₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨ξ₀, hξ₀, rfl⟩ := hμ₀
  let L₀ : Set ℝ := {ξ ∈ I | φ ξ = φ ξ₀}
  have hL₀_ne : L₀.Nonempty := ⟨ξ₀, hξ₀, rfl⟩
  have hL₀_ord : L₀.OrdConnected := ⟨fun x hx y hy z hz ↦ by
    refine ⟨hreg.1.1.ordConnected.out hx.1 hy.1 hz, ?_⟩
    rcases hmono with hm | ha
    · exact le_antisymm (hy.2 ▸ hm (hreg.1.1.ordConnected.out hx.1 hy.1 hz) hy.1 hz.2)
        (hx.2 ▸ hm hx.1 (hreg.1.1.ordConnected.out hx.1 hy.1 hz) hz.1)
    · exact le_antisymm (hx.2 ▸ ha hx.1 (hreg.1.1.ordConnected.out hx.1 hy.1 hz) hz.1)
        (hy.2 ▸ ha (hreg.1.1.ordConnected.out hx.1 hy.1 hz) hy.1 hz.2)⟩
  have hL₀_closed_in_I : ∀ x ∈ I, x ∈ closure L₀ → x ∈ L₀ := fun x hxI hxcl ↦ by
    refine ⟨hxI, ?_⟩
    rw [mem_closure_iff_seq_limit] at hxcl
    obtain ⟨s, hs_mem, hs_lim⟩ := hxcl
    have htend : Tendsto (fun n ↦ φ (s n)) atTop (𝓝 (φ x)) :=
      (hreg.2.continuousAt (hreg.1.1.isOpen.mem_nhds hxI)).tendsto.comp hs_lim
    have hconst_s : (fun n ↦ φ (s n)) = fun _ ↦ φ ξ₀ := funext fun n ↦ (hs_mem n).2
    rw [hconst_s] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  have hleft : ∃ δ₁ > 0, ∀ ξ ∈ I, ξ ≤ ξ₀ → dist (φ ξ) (φ ξ₀) < δ₁ →
      dist (H ξ - c * φ ξ) (H ξ₀ - c * φ ξ₀) < ε := by
    by_cases hex_l : ∃ a ∈ I, a < ξ₀ ∧ φ a ≠ φ ξ₀
    · obtain ⟨a, haI, ha_lt, ha_ne⟩ := hex_l
      have hL₀_bdd : BddBelow L₀ := ⟨a, fun x hx ↦ by
        by_contra! hx_lt
        exact ha_ne (hL₀_ord.out hx ⟨hξ₀, rfl⟩ ⟨hx_lt.le, ha_lt.le⟩).2⟩
      set ξ_L := sInf L₀
      have hξL_ge : a ≤ ξ_L := le_csInf hL₀_ne hL₀_bdd.some_mem |> fun _ ↦
        le_csInf hL₀_ne (fun x hx ↦ by
          by_contra! hx_lt
          exact ha_ne (hL₀_ord.out hx ⟨hξ₀, rfl⟩ ⟨hx_lt.le, ha_lt.le⟩).2)
      have hξL_le : ξ_L ≤ ξ₀ := csInf_le hL₀_bdd ⟨hξ₀, rfl⟩
      have hξL_I : ξ_L ∈ I := hreg.1.1.ordConnected.out haI hξ₀ ⟨hξL_ge, hξL_le⟩
      have hξL_mem : ξ_L ∈ L₀ := hL₀_closed_in_I ξ_L hξL_I (csInf_mem_closure hL₀_ne hL₀_bdd)
      have hH_L : H ξ_L = H ξ₀ := hconst ξ_L hξL_I ξ₀ hξ₀ hξL_mem.2
      have hφ_L : φ ξ_L = φ ξ₀ := hξL_mem.2
      obtain ⟨η, hη, hη_ball⟩ := Metric.continuousWithinAt_iff.mp
        (hF_cont.continuousAt (hreg.1.1.isOpen.mem_nhds hξL_I)).continuousWithinAt ε hε
      obtain ⟨r, hr_pos, hr_sub⟩ := exists_Icc_subset_of_isOpen hreg.1.1.isOpen hξL_I
      let ρ := min (r / 2) (η / 2)
      have hρ_pos : 0 < ρ := lt_min (half_pos hr_pos) (half_pos hη)
      have hρ_lt_η : ρ < η := (min_le_right _ _).trans_lt (half_lt_self hη)
      have hρ_le_r : ρ ≤ r := (min_le_left _ _).trans (half_le_self hr_pos.le)
      have hu_I : ξ_L - ρ ∈ I := hr_sub ⟨by linarith, by linarith⟩
      have hu_lt : ξ_L - ρ < ξ_L := by linarith
      have hu_ne : φ (ξ_L - ρ) ≠ φ ξ_L := fun heq ↦
        (csInf_le hL₀_bdd ⟨hu_I, heq.trans hφ_L⟩).not_gt hu_lt
      refine ⟨dist (φ (ξ_L - ρ)) (φ ξ_L), dist_pos.mpr hu_ne, fun ξ hξI hle hdist ↦ ?_⟩
      by_cases hξ_mem : ξ ∈ L₀
      · have hH_ξ := hconst ξ hξI ξ₀ hξ₀ hξ_mem.2
        rw [hξ_mem.2, hH_ξ, dist_self]
        exact hε
      · have hξ_lt_L : ξ < ξ_L := by
          by_contra! hge
          exact hξ_mem (hL₀_ord.out hξL_mem ⟨hξ₀, rfl⟩ ⟨hge, hle⟩)
        have hξ_gt_u : ξ_L - ρ < ξ := by
          by_contra! hle_u
          have hbetween : dist (φ (ξ_L - ρ)) (φ ξ_L) ≤ dist (φ ξ) (φ ξ_L) := by
            rw [Real.dist_eq, Real.dist_eq]
            rcases hmono with hm | ha
            · have h1 := hm hξI hu_I hle_u
              have h2 := hm hu_I hξL_I hu_lt.le
              rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
              linarith
            · have h1 := ha hξI hu_I hle_u
              have h2 := ha hu_I hξL_I hu_lt.le
              rw [abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonneg (sub_nonneg.mpr (h2.trans h1))]
              linarith
          rw [← hφ_L] at hdist
          linarith
        have hξ_dist : dist ξ ξ_L < η := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith, by linarith⟩
        have hres := hη_ball hξI hξ_dist
        rwa [hφ_L, hH_L] at hres
    · refine ⟨1, zero_lt_one, fun ξ hξI hle _ ↦ ?_⟩
      push Not at hex_l
      have hφ_eq : φ ξ = φ ξ₀ := by
        rcases eq_or_lt_of_le hle with rfl | hlt
        · rfl
        · exact hex_l ξ hξI hlt
      have hH_eq := hconst ξ hξI ξ₀ hξ₀ hφ_eq
      rw [hφ_eq, hH_eq, dist_self]
      exact hε
  have hright : ∃ δ₂ > 0, ∀ ξ ∈ I, ξ₀ ≤ ξ → dist (φ ξ) (φ ξ₀) < δ₂ →
      dist (H ξ - c * φ ξ) (H ξ₀ - c * φ ξ₀) < ε := by
    by_cases hex_r : ∃ b ∈ I, ξ₀ < b ∧ φ b ≠ φ ξ₀
    · obtain ⟨b, hbI, hb_gt, hb_ne⟩ := hex_r
      have hL₀_bdd : BddAbove L₀ := ⟨b, fun x hx ↦ by
        by_contra! hx_gt
        exact hb_ne (hL₀_ord.out ⟨hξ₀, rfl⟩ hx ⟨hb_gt.le, hx_gt.le⟩).2⟩
      set ξ_R := sSup L₀
      have hξR_le : ξ_R ≤ b := csSup_le hL₀_ne fun x hx ↦ by
        by_contra! hx_gt
        exact hb_ne (hL₀_ord.out ⟨hξ₀, rfl⟩ hx ⟨hb_gt.le, hx_gt.le⟩).2
      have hξR_ge : ξ₀ ≤ ξ_R := le_csSup hL₀_bdd ⟨hξ₀, rfl⟩
      have hξR_I : ξ_R ∈ I := hreg.1.1.ordConnected.out hξ₀ hbI ⟨hξR_ge, hξR_le⟩
      have hξR_mem : ξ_R ∈ L₀ := hL₀_closed_in_I ξ_R hξR_I (csSup_mem_closure hL₀_ne hL₀_bdd)
      have hH_R : H ξ_R = H ξ₀ := hconst ξ_R hξR_I ξ₀ hξ₀ hξR_mem.2
      have hφ_R : φ ξ_R = φ ξ₀ := hξR_mem.2
      obtain ⟨η, hη, hη_ball⟩ := Metric.continuousWithinAt_iff.mp
        (hF_cont.continuousAt (hreg.1.1.isOpen.mem_nhds hξR_I)).continuousWithinAt ε hε
      obtain ⟨r, hr_pos, hr_sub⟩ := exists_Icc_subset_of_isOpen hreg.1.1.isOpen hξR_I
      let ρ := min (r / 2) (η / 2)
      have hρ_pos : 0 < ρ := lt_min (half_pos hr_pos) (half_pos hη)
      have hρ_lt_η : ρ < η := (min_le_right _ _).trans_lt (half_lt_self hη)
      have hρ_le_r : ρ ≤ r := (min_le_left _ _).trans (half_le_self hr_pos.le)
      have hv_I : ξ_R + ρ ∈ I := hr_sub ⟨by linarith, by linarith⟩
      have hv_gt : ξ_R < ξ_R + ρ := by linarith
      have hv_ne : φ (ξ_R + ρ) ≠ φ ξ_R := fun heq ↦
        (le_csSup hL₀_bdd ⟨hv_I, heq.trans hφ_R⟩).not_gt hv_gt
      refine ⟨dist (φ (ξ_R + ρ)) (φ ξ_R), dist_pos.mpr hv_ne, fun ξ hξI hge hdist ↦ ?_⟩
      by_cases hξ_mem : ξ ∈ L₀
      · have hH_ξ := hconst ξ hξI ξ₀ hξ₀ hξ_mem.2
        rw [hξ_mem.2, hH_ξ, dist_self]
        exact hε
      · have hξ_gt_R : ξ_R < ξ := by
          by_contra! hle
          exact hξ_mem (hL₀_ord.out ⟨hξ₀, rfl⟩ hξR_mem ⟨hge, hle⟩)
        have hξ_lt_v : ξ < ξ_R + ρ := by
          by_contra! hge_v
          have hbetween : dist (φ (ξ_R + ρ)) (φ ξ_R) ≤ dist (φ ξ) (φ ξ_R) := by
            rw [Real.dist_eq, Real.dist_eq]
            rcases hmono with hm | ha
            · have h1 := hm hξR_I hv_I hv_gt.le
              have h2 := hm hv_I hξI hge_v
              rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
              linarith
            · have h1 := ha hξR_I hv_I hv_gt.le
              have h2 := ha hv_I hξI hge_v
              rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (sub_nonpos.mpr (h2.trans h1))]
              linarith
          rw [← hφ_R] at hdist
          linarith
        have hξ_dist : dist ξ ξ_R < η := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith, by linarith⟩
        have hres := hη_ball hξI hξ_dist
        rwa [hφ_R, hH_R] at hres
    · refine ⟨1, zero_lt_one, fun ξ hξI hge _ ↦ ?_⟩
      push Not at hex_r
      have hφ_eq : φ ξ = φ ξ₀ := by
        rcases eq_or_lt_of_le hge with rfl | hgt
        · rfl
        · exact hex_r ξ hξI hgt
      have hH_eq := hconst ξ hξI ξ₀ hξ₀ hφ_eq
      rw [hφ_eq, hH_eq, dist_self]
      exact hε
  obtain ⟨δ₁, hδ₁, hl⟩ := hleft
  obtain ⟨δ₂, hδ₂, hr⟩ := hright
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  rintro μ ⟨ξ, hξI, rfl⟩ hdist
  rw [hcomp_eq ξ hξI, hcomp_eq ξ₀ hξ₀]
  rcases le_total ξ ξ₀ with hle | hge
  · exact hl ξ hξI hle (hdist.trans_le (min_le_left _ _))
  · exact hr ξ hξI hge (hdist.trans_le (min_le_right _ _))

private lemma deriv_potential_comp_eq_zero_of_isConstantOn
    {a b : ℝ} (hconst : ∀ ξ ∈ Icc a b, φ ξ = φ a) {ξ : ℝ} (hξ : ξ ∈ Ioo a b) :
    deriv (P ∘ φ) ξ = 0 := by
  have hev : P ∘ φ =ᶠ[𝓝 ξ] fun _ ↦ P (φ a) := by
    filter_upwards [Ioo_mem_nhds hξ.1 hξ.2] with x hx
    change P (φ x) = P (φ a)
    rw [hconst x (Ioo_subset_Icc_self hx)]
  exact (hasDerivAt_const ξ (P (φ a)) |>.congr_of_eventuallyEq hev).deriv

theorem IsRegularTravelingWave.extendedFluxProfile_eq_zero_of_const_interval
    (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hreg : IsRegularTravelingWave P g I c φ)
    (hmono : MonotoneOn φ I ∨ AntitoneOn φ I)
    {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ I)
    (hconst : ∀ ξ ∈ Icc a b, φ ξ = φ a) :
    extendedFluxProfile P g I c φ (φ a) = 0 := by
  let ξ := (a + b) / 2
  have hξ_Ioo : ξ ∈ Ioo a b := ⟨by dsimp [ξ]; linarith, by dsimp [ξ]; linarith⟩
  have hξ_I : ξ ∈ I := hsub (Ioo_subset_Icc_self hξ_Ioo)
  have hφ_eq : φ ξ = φ a := hconst ξ (Ioo_subset_Icc_self hξ_Ioo)
  rw [← hφ_eq, hreg.extendedFluxProfile_comp_eq_deriv_potential hP hg hmono hξ_I]
  exact deriv_potential_comp_eq_zero_of_isConstantOn hconst hξ_Ioo

theorem IsRegularTravelingWave.extendedFluxProfile_alpha_eq_zero
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hcondP : IsConditionP P α β) (hreg : IsRegularTravelingWave P g I c φ)
    (hmono : MonotoneOn φ I ∨ AntitoneOn φ I)
    {ξ : ℝ} (hξ : ξ ∈ I) (hφα : φ ξ = α) :
    extendedFluxProfile P g I c φ α = 0 := by
  rw [← hφα, hreg.extendedFluxProfile_comp_eq_deriv_potential hR.1 hR.2.1 hmono hξ]
  have hlt_β : φ ξ < β := hφα.symm ▸ (hord.2.1.trans hord.2.2.1)
  have hev_lt : ∀ᶠ x in 𝓝 ξ, φ x < β ∧ x ∈ I :=
    ((hreg.2.continuousAt (hreg.1.1.isOpen.mem_nhds hξ)).tendsto.eventually
      (Iio_mem_nhds hlt_β)).and (hreg.1.1.isOpen.mem_nhds hξ)
  have hloc_max : IsLocalMax (P ∘ φ) ξ := by
    refine hev_lt.mono fun x ⟨hxβ, hxI⟩ ↦ ?_
    change P (φ x) ≤ P (φ ξ)
    rw [hφα]
    have hx_mem := hreg.1.2.1.1 x hxI
    rcases le_or_gt (φ x) α with hle | hgt
    · exact (strictMonoOn_potential_Icc_zero_alpha hR.1 (hord.2.1.trans hord.2.2.1)
        hord.2.2.2 hcondP).monotoneOn ⟨hx_mem.1, hle⟩
        ⟨hord.1.le, le_rfl⟩ hle
    · exact (strictAntiOn_potential_Icc_alpha_beta hR.1 hord.1 hord.2.2.2 hcondP).antitoneOn
        ⟨le_rfl, (hord.2.1.trans hord.2.2.1).le⟩ ⟨hgt.le, hxβ.le⟩ hgt.le
  exact hloc_max.deriv_eq_zero

theorem IsRegularTravelingWave.extendedFluxProfile_beta_eq_zero
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hcondP : IsConditionP P α β) (hreg : IsRegularTravelingWave P g I c φ)
    (hmono : MonotoneOn φ I ∨ AntitoneOn φ I)
    {ξ : ℝ} (hξ : ξ ∈ I) (hφβ : φ ξ = β) :
    extendedFluxProfile P g I c φ β = 0 := by
  rw [← hφβ, hreg.extendedFluxProfile_comp_eq_deriv_potential hR.1 hR.2.1 hmono hξ]
  have hgt_α : α < φ ξ := hφβ.symm ▸ (hord.2.1.trans hord.2.2.1)
  have hev_gt : ∀ᶠ x in 𝓝 ξ, α < φ x ∧ x ∈ I :=
    ((hreg.2.continuousAt (hreg.1.1.isOpen.mem_nhds hξ)).tendsto.eventually
      (Ioi_mem_nhds hgt_α)).and (hreg.1.1.isOpen.mem_nhds hξ)
  have hloc_min : IsLocalMin (P ∘ φ) ξ := by
    refine hev_gt.mono fun x ⟨hxα, hxI⟩ ↦ ?_
    change P (φ ξ) ≤ P (φ x)
    rw [hφβ]
    have hx_mem := hreg.1.2.1.1 x hxI
    rcases le_or_gt (φ x) β with hle | hgt
    · exact (strictAntiOn_potential_Icc_alpha_beta hR.1 hord.1 hord.2.2.2 hcondP).antitoneOn
        ⟨hxα.le, hle⟩ ⟨(hord.2.1.trans hord.2.2.1).le, le_rfl⟩ hle
    · exact (strictMonoOn_potential_Icc_beta_one hR.1 hord.1 (hord.2.1.trans hord.2.2.1)
        hcondP).monotoneOn ⟨le_rfl, hord.2.2.2.le⟩ ⟨hgt.le, hx_mem.2⟩ hgt.le
  exact hloc_min.deriv_eq_zero

theorem IsRegularTravelingWave.extendedFluxProfile_zero_eq_zero_of_mem
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hcondP : IsConditionP P α β) (hreg : IsRegularTravelingWave P g I c φ)
    (hmono : MonotoneOn φ I ∨ AntitoneOn φ I)
    {ξ : ℝ} (hξ : ξ ∈ I) (hφ0 : φ ξ = 0) :
    extendedFluxProfile P g I c φ 0 = 0 := by
  conv_lhs => rw [← hφ0, hreg.extendedFluxProfile_comp_eq_deriv_potential hR.1 hR.2.1 hmono hξ]
  have hlt_α : φ ξ < α := hφ0.symm ▸ hord.1
  have hev_lt : ∀ᶠ x in 𝓝 ξ, φ x < α ∧ x ∈ I :=
    ((hreg.2.continuousAt (hreg.1.1.isOpen.mem_nhds hξ)).tendsto.eventually
      (Iio_mem_nhds hlt_α)).and (hreg.1.1.isOpen.mem_nhds hξ)
  have hloc_min : IsLocalMin (P ∘ φ) ξ := by
    refine hev_lt.mono fun x ⟨hxα, hxI⟩ ↦ ?_
    change P (φ ξ) ≤ P (φ x)
    rw [hφ0]
    have hx_mem := hreg.1.2.1.1 x hxI
    exact (strictMonoOn_potential_Icc_zero_alpha hR.1 (hord.2.1.trans hord.2.2.1)
      hord.2.2.2 hcondP).monotoneOn ⟨le_rfl, hord.1.le⟩ ⟨hx_mem.1, hxα.le⟩ hx_mem.1
  exact hloc_min.deriv_eq_zero

theorem IsRegularTravelingWave.extendedFluxProfile_one_eq_zero_of_mem
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hcondP : IsConditionP P α β) (hreg : IsRegularTravelingWave P g I c φ)
    (hmono : MonotoneOn φ I ∨ AntitoneOn φ I)
    {ξ : ℝ} (hξ : ξ ∈ I) (hφ1 : φ ξ = 1) :
    extendedFluxProfile P g I c φ 1 = 0 := by
  rw [← hφ1, hreg.extendedFluxProfile_comp_eq_deriv_potential hR.1 hR.2.1 hmono hξ]
  have hgt_β : β < φ ξ := hφ1.symm ▸ hord.2.2.2
  have hev_gt : ∀ᶠ x in 𝓝 ξ, β < φ x ∧ x ∈ I :=
    ((hreg.2.continuousAt (hreg.1.1.isOpen.mem_nhds hξ)).tendsto.eventually
      (Ioi_mem_nhds hgt_β)).and (hreg.1.1.isOpen.mem_nhds hξ)
  have hloc_max : IsLocalMax (P ∘ φ) ξ := by
    refine hev_gt.mono fun x ⟨hxβ, hxI⟩ ↦ ?_
    change P (φ x) ≤ P (φ ξ)
    rw [hφ1]
    have hx_mem := hreg.1.2.1.1 x hxI
    exact (strictMonoOn_potential_Icc_beta_one hR.1 hord.1 (hord.2.1.trans hord.2.2.1)
      hcondP).monotoneOn ⟨hxβ.le, hx_mem.2⟩ ⟨hord.2.2.2.le, le_rfl⟩ hx_mem.2
  exact hloc_max.deriv_eq_zero

lemma tendsto_deriv_potential_comp_zero_of_tendsto_atBot
    (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    {a : ℝ} (hreg : IsRegularTravelingWave P g (Iio a) c φ)
    {u₀ : ℝ} (hu₀ : u₀ ∈ Icc 0 1) (htend : Tendsto φ atBot (𝓝 u₀)) :
    Tendsto (deriv (P ∘ φ)) atBot (𝓝 0) := by
  have hPφ_c1 : ContDiffOn ℝ 1 (P ∘ φ) (Iio a) := by
    have heq : contLocus (Iio a) φ = Iio a := contLocus_eq_of_isRegularTravelingWave hreg
    rw [← heq]
    exact hreg.1.contDiffOn_potential_comp_contLocus hP hg
  have hspec := (hreg.1.exists_continuousOn_flux_add_convection hP hg).choose_spec
  let H₁ := (hreg.1.exists_continuousOn_flux_add_convection hP hg).choose
  have hH₁_deriv : ∀ ξ < a, HasDerivAt H₁ (-g (φ ξ)) ξ := fun ξ hξ ↦
    hspec.2.2.2 ξ (mem_contLocus_of_isRegularTravelingWave hreg hξ)
  have hPφ_tend : Tendsto (P ∘ φ) atBot (𝓝 (P u₀)) := by
    refine (hP.continuousOn u₀ hu₀).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨htend, ?_⟩)
    filter_upwards [eventually_lt_atBot a] with ξ hξ using hreg.1.2.1.1 ξ hξ
  have hPφ_diff_zero : Tendsto (fun ξ ↦ P (φ (ξ + 1)) - P (φ ξ)) atBot (𝓝 0) := by
    have hadd : Tendsto (fun ξ : ℝ ↦ ξ + 1) atBot atBot := by
      rw [tendsto_atBot_atBot]
      intro b; refine ⟨b - 1, fun x hx ↦ by linarith⟩
    have h1 : Tendsto (fun ξ ↦ P (φ (ξ + 1))) atBot (𝓝 (P u₀)) := hPφ_tend.comp hadd
    simpa [sub_self] using h1.sub hPφ_tend
  have hθ : ∀ ξ < a - 1, ∃ θ ∈ Ioo ξ (ξ + 1), deriv (P ∘ φ) θ = P (φ (ξ + 1)) - P (φ ξ) := by
    intro ξ hξ
    have hsub : Icc ξ (ξ + 1) ⊆ Iio a := fun x hx ↦ hx.2.trans_lt (by linarith)
    have hcont : ContinuousOn (P ∘ φ) (Icc ξ (ξ + 1)) :=
      (hPφ_c1.continuousOn).mono hsub
    obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope (P ∘ φ) (deriv (P ∘ φ))
      (by linarith : ξ < ξ + 1) hcont fun x hx ↦
        ((hPφ_c1.differentiableOn one_ne_zero x (hsub (Ioo_subset_Icc_self hx))).differentiableAt
          (isOpen_Iio.mem_nhds (hsub (Ioo_subset_Icc_self hx)))).hasDerivAt
    refine ⟨θ, hθ, ?_⟩
    rw [hslope]
    change (P (φ (ξ + 1)) - P (φ ξ)) / (ξ + 1 - ξ) = P (φ (ξ + 1)) - P (φ ξ)
    have hden : ξ + 1 - ξ = 1 := by ring
    rw [hden, div_one]
  have hg_tend : Tendsto (fun ξ ↦ g (φ ξ)) atBot (𝓝 (g u₀)) := by
    refine (hg u₀ hu₀).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨htend, ?_⟩)
    filter_upwards [eventually_lt_atBot a] with ξ hξ using hreg.1.2.1.1 ξ hξ
  have hg_zero : g u₀ = 0 := by
    by_contra! hne
    have hpos : 0 < |g u₀| := abs_pos.mpr hne
    have h_ev1 : ∃ B₁ : ℝ, ∀ ξ ≤ B₁, |g (φ ξ) - g u₀| < |g u₀| / 2 := by
      simpa [Real.dist_eq, eventually_atBot] using
        hg_tend.eventually (Metric.ball_mem_nhds (g u₀) (half_pos hpos))
    have h_ev2 : ∃ B₂ : ℝ, ∀ ξ ≤ B₂, |P (φ (ξ + 1)) - P (φ ξ)| < |g u₀| / 8 := by
      simpa [Real.dist_eq, eventually_atBot] using
        hPφ_diff_zero.eventually (Metric.ball_mem_nhds 0 (div_pos hpos (by norm_num)))
    have h_ev3 : ∃ B₃ : ℝ, ∀ ξ ≤ B₃, |φ ξ - u₀| < |g u₀| / (16 * (|c| + 1)) := by
      simpa [Real.dist_eq, eventually_atBot] using
        htend.eventually (Metric.ball_mem_nhds u₀
          (div_pos hpos (mul_pos (by norm_num) (by positivity))))
    obtain ⟨B₁, hB₁⟩ := h_ev1
    obtain ⟨B₂, hB₂⟩ := h_ev2
    obtain ⟨B₃, hB₃⟩ := h_ev3
    let ξ := min (min B₁ B₂) (min B₃ a) - 4
    have hξB₁ : ξ + 3 ≤ B₁ := by
      have h1 := min_le_left B₁ B₂
      have h2 := min_le_left (min B₁ B₂) (min B₃ a)
      dsimp [ξ]; linarith
    have hξB₂ : ξ + 2 ≤ B₂ := by
      have h1 := min_le_right B₁ B₂
      have h2 := min_le_left (min B₁ B₂) (min B₃ a)
      dsimp [ξ]; linarith
    have hξB₃ : ξ + 3 ≤ B₃ := by
      have h1 := min_le_left B₃ a
      have h2 := min_le_right (min B₁ B₂) (min B₃ a)
      dsimp [ξ]; linarith
    have hξa : ξ + 4 ≤ a := by
      have h1 := min_le_right B₃ a
      have h2 := min_le_right (min B₁ B₂) (min B₃ a)
      dsimp [ξ]; linarith
    obtain ⟨θ₁, hθ₁, hslope₁⟩ := hθ ξ (by linarith)
    obtain ⟨θ₂, hθ₂, hslope₂⟩ := hθ (ξ + 2) (by linarith)
    have hθ₁_gt : ξ < θ₁ := hθ₁.1
    have hθ₁_lt : θ₁ < ξ + 1 := hθ₁.2
    have hθ₂_gt : ξ + 2 < θ₂ := hθ₂.1
    have hθ₂_lt : θ₂ < ξ + 3 := by linarith [show θ₂ < ξ + 2 + 1 from hθ₂.2]
    have hθ_lt : θ₁ < θ₂ := by linarith
    have hθ_ge1 : 1 ≤ θ₂ - θ₁ := by linarith
    have hsub_a : Icc θ₁ θ₂ ⊆ Iio a := fun x hx ↦ hx.2.trans_lt (by linarith)
    have hH₁_cont_on : ContinuousOn H₁ (Icc θ₁ θ₂) := hspec.1.mono hsub_a
    obtain ⟨η, hη, hη_slope⟩ := exists_hasDerivAt_eq_slope H₁ (fun x ↦ -g (φ x)) hθ_lt
      hH₁_cont_on fun x hx ↦ hH₁_deriv x (hsub_a (Ioo_subset_Icc_self hx))
    have heq1 : H₁ θ₁ = deriv (P ∘ φ) θ₁ + c * φ θ₁ := by
      have h_eq := hspec.2.2.1
        (mem_contLocus_of_isRegularTravelingWave hreg (ξ := θ₁) (show θ₁ < a by linarith))
      dsimp only at h_eq; exact h_eq
    have heq2 : H₁ θ₂ = deriv (P ∘ φ) θ₂ + c * φ θ₂ := by
      have h_eq := hspec.2.2.1
        (mem_contLocus_of_isRegularTravelingWave hreg (ξ := θ₂) (show θ₂ < a by linarith))
      dsimp only at h_eq; exact h_eq
    have hdiff_d1 : |deriv (P ∘ φ) θ₁| < |g u₀| / 8 := by
      rw [hslope₁]; exact hB₂ ξ (by linarith)
    have hdiff_d2 : |deriv (P ∘ φ) θ₂| < |g u₀| / 8 := by
      rw [hslope₂]; exact hB₂ (ξ + 2) (by linarith)
    have hdist_φ1 : |φ θ₁ - u₀| < |g u₀| / (16 * (|c| + 1)) := hB₃ θ₁ (by linarith)
    have hdist_φ2 : |φ θ₂ - u₀| < |g u₀| / (16 * (|c| + 1)) := hB₃ θ₂ (by linarith)
    have hc_diff : |c * (φ θ₂ - φ θ₁)| ≤ |c| * (|φ θ₂ - u₀| + |φ θ₁ - u₀|) := by
      rw [abs_mul]
      gcongr
      calc |φ θ₂ - φ θ₁| = |(φ θ₂ - u₀) - (φ θ₁ - u₀)| := by ring_nf
        _ ≤ |φ θ₂ - u₀| + |φ θ₁ - u₀| := abs_sub _ _
    have hc_bound : |c * (φ θ₂ - φ θ₁)| < |g u₀| / 8 := by
      have hsum : |φ θ₂ - u₀| + |φ θ₁ - u₀| < 2 * (|g u₀| / (16 * (|c| + 1))) := by linarith
      calc |c * (φ θ₂ - φ θ₁)| ≤ |c| * (|φ θ₂ - u₀| + |φ θ₁ - u₀|) := hc_diff
        _ ≤ |c| * (2 * (|g u₀| / (16 * (|c| + 1)))) := by gcongr
        _ < (|c| + 1) * (2 * (|g u₀| / (16 * (|c| + 1)))) := by
          have hpos2 : 0 < 2 * (|g u₀| / (16 * (|c| + 1))) := by positivity
          exact mul_lt_mul_of_pos_right (lt_add_one |c|) hpos2
        _ = |g u₀| / 8 := by field_simp; ring
    have hH_diff_bound : |H₁ θ₂ - H₁ θ₁| < 3 * |g u₀| / 8 := by
      have hrew : H₁ θ₂ - H₁ θ₁ = deriv (P ∘ φ) θ₂ - deriv (P ∘ φ) θ₁ + c * (φ θ₂ - φ θ₁) := by
        rw [heq1, heq2]; ring
      rw [hrew]
      calc |deriv (P ∘ φ) θ₂ - deriv (P ∘ φ) θ₁ + c * (φ θ₂ - φ θ₁)|
          ≤ |deriv (P ∘ φ) θ₂ - deriv (P ∘ φ) θ₁| + |c * (φ θ₂ - φ θ₁)| := abs_add_le _ _
        _ ≤ |deriv (P ∘ φ) θ₂| + |deriv (P ∘ φ) θ₁| + |c * (φ θ₂ - φ θ₁)| := by
          gcongr; exact abs_sub _ _
        _ < |g u₀| / 8 + |g u₀| / 8 + |g u₀| / 8 := by linarith
        _ = 3 * |g u₀| / 8 := by ring
    have hη_lt : η < θ₂ := hη.2
    have hgη_bound : |g u₀| / 2 < |g (φ η)| := by
      have h1 := hB₁ η (by linarith)
      have h2 : |g u₀| - |g (φ η)| ≤ |g (φ η) - g u₀| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
      linarith
    have hslope_bound : |g (φ η)| ≤ |H₁ θ₂ - H₁ θ₁| := by
      have hmul : (H₁ θ₂ - H₁ θ₁) = -g (φ η) * (θ₂ - θ₁) :=
        ((eq_div_iff (sub_pos.mpr hθ_lt).ne').mp hη_slope).symm
      have habs : |g (φ η)| * (θ₂ - θ₁) = |H₁ θ₂ - H₁ θ₁| := by
        calc |g (φ η)| * (θ₂ - θ₁) = |-g (φ η)| * |θ₂ - θ₁| := by
              rw [abs_neg, abs_of_pos (sub_pos.mpr hθ_lt)]
          _ = |-g (φ η) * (θ₂ - θ₁)| := (abs_mul _ _).symm
          _ = |H₁ θ₂ - H₁ θ₁| := by rw [← hmul]
      nlinarith [abs_nonneg (g (φ η))]
    linarith
  have hg_tend_zero : Tendsto (fun ξ ↦ g (φ ξ)) atBot (𝓝 0) := hg_zero ▸ hg_tend
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h_ev1 : ∃ B₁ : ℝ, ∀ ξ ≤ B₁, |g (φ ξ)| < ε / 4 := by
    simpa [Real.dist_eq, eventually_atBot] using
      hg_tend_zero.eventually (Metric.ball_mem_nhds 0 (by linarith))
  have h_ev2 : ∃ B₂ : ℝ, ∀ ξ ≤ B₂, |P (φ (ξ + 1)) - P (φ ξ)| < ε / 4 := by
    simpa [Real.dist_eq, eventually_atBot] using
      hPφ_diff_zero.eventually (Metric.ball_mem_nhds 0 (by linarith))
  have h_ev3 : ∃ B₃ : ℝ, ∀ ξ ≤ B₃, |φ ξ - u₀| < ε / (4 * (|c| + 1)) := by
    simpa [Real.dist_eq, eventually_atBot] using
      htend.eventually (Metric.ball_mem_nhds u₀
        (div_pos hε (mul_pos (by norm_num) (by positivity))))
  obtain ⟨B₁, hB₁⟩ := h_ev1
  obtain ⟨B₂, hB₂⟩ := h_ev2
  obtain ⟨B₃, hB₃⟩ := h_ev3
  rw [eventually_atBot]
  refine ⟨min (min (B₁ - 1) B₂) (min (B₃ - 1) (a - 2)), fun ξ hξ ↦ ?_⟩
  have hξB₁ : ξ + 1 ≤ B₁ := by linarith [hξ.trans ((min_le_left _ _).trans (min_le_left _ _))]
  have hξB₂ : ξ ≤ B₂ := hξ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hξB₃ : ξ + 1 ≤ B₃ := by linarith [hξ.trans ((min_le_right _ _).trans (min_le_left _ _))]
  have hξa : ξ ≤ a - 2 := hξ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨θ, hθ_Ioo, hslope⟩ := hθ ξ (by linarith)
  have hθ_gt : ξ < θ := hθ_Ioo.1
  have hθ_lt : θ < ξ + 1 := hθ_Ioo.2
  have heq_ξ : H₁ ξ = deriv (P ∘ φ) ξ + c * φ ξ :=
    hspec.2.2.1 (mem_contLocus_of_isRegularTravelingWave hreg (ξ := ξ) (show ξ < a by linarith))
  have heq_θ : H₁ θ = deriv (P ∘ φ) θ + c * φ θ :=
    hspec.2.2.1 (mem_contLocus_of_isRegularTravelingWave hreg (ξ := θ) (show θ < a by linarith))
  have hsub_a : Icc ξ θ ⊆ Iio a := fun x hx ↦ hx.2.trans_lt (by linarith)
  obtain ⟨η, hη, hη_slope⟩ := exists_hasDerivAt_eq_slope H₁ (fun x ↦ -g (φ x)) hθ_gt
    (hspec.1.mono hsub_a) fun x hx ↦ hH₁_deriv x (hsub_a (Ioo_subset_Icc_self hx))
  have hη_lt : η < θ := hη.2
  have hH_diff : H₁ θ - H₁ ξ = -g (φ η) * (θ - ξ) :=
    ((eq_div_iff (sub_pos.mpr hθ_gt).ne').mp hη_slope).symm
  have hH_abs : |H₁ θ - H₁ ξ| < ε / 4 := by
    have h1 : |g (φ η)| < ε / 4 := hB₁ η (by linarith)
    have h2 : |θ - ξ| ≤ 1 := by rw [abs_of_pos (sub_pos.mpr hθ_gt)]; linarith
    rw [hH_diff, abs_mul, abs_neg]
    calc |g (φ η)| * |θ - ξ| ≤ |g (φ η)| * 1 := by gcongr
      _ = |g (φ η)| := mul_one _
      _ < ε / 4 := h1
  have hdθ_abs : |deriv (P ∘ φ) θ| < ε / 4 := by
    rw [hslope]; exact hB₂ ξ hξB₂
  have hc_abs : |c * (φ θ - φ ξ)| < ε / 2 := by
    have h1 : |φ θ - u₀| < ε / (4 * (|c| + 1)) := hB₃ θ (by linarith)
    have h2 : |φ ξ - u₀| < ε / (4 * (|c| + 1)) := hB₃ ξ (by linarith)
    have hdiff : |φ θ - φ ξ| ≤ |φ θ - u₀| + |φ ξ - u₀| := by
      calc |φ θ - φ ξ| = |(φ θ - u₀) - (φ ξ - u₀)| := by ring_nf
        _ ≤ |φ θ - u₀| + |φ ξ - u₀| := abs_sub _ _
    rw [abs_mul]
    calc |c| * |φ θ - φ ξ| ≤ |c| * (|φ θ - u₀| + |φ ξ - u₀|) := by gcongr
      _ ≤ |c| * (2 * (ε / (4 * (|c| + 1)))) := by gcongr; linarith
      _ < (|c| + 1) * (2 * (ε / (4 * (|c| + 1)))) :=
        mul_lt_mul_of_pos_right (lt_add_one |c|) (by positivity)
      _ = ε / 2 := by field_simp; ring
  have hrew : deriv (P ∘ φ) ξ = deriv (P ∘ φ) θ - (H₁ θ - H₁ ξ) + c * (φ θ - φ ξ) := by
    rw [heq_ξ, heq_θ]; ring
  rw [Real.dist_eq, sub_zero, hrew]
  calc |deriv (P ∘ φ) θ - (H₁ θ - H₁ ξ) + c * (φ θ - φ ξ)|
      ≤ |deriv (P ∘ φ) θ - (H₁ θ - H₁ ξ)| + |c * (φ θ - φ ξ)| := abs_add_le _ _
    _ ≤ |deriv (P ∘ φ) θ| + |H₁ θ - H₁ ξ| + |c * (φ θ - φ ξ)| := by gcongr; exact abs_sub _ _
    _ < ε / 4 + ε / 4 + ε / 2 := by linarith
    _ = ε := by ring

lemma tendsto_deriv_potential_comp_zero_of_tendsto_atTop
    (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    {a : ℝ} (hreg : IsRegularTravelingWave P g (Ioi a) c φ)
    {u₀ : ℝ} (hu₀ : u₀ ∈ Icc 0 1) (htend : Tendsto φ atTop (𝓝 u₀)) :
    Tendsto (deriv (P ∘ φ)) atTop (𝓝 0) := by
  have hreg_ref := hreg.reflect
  rw [Set.neg_Ioi] at hreg_ref
  have htend_ref : Tendsto (reflectProfile φ) atBot (𝓝 (1 - u₀)) := by
    have h1 : Tendsto (fun x ↦ 1 - φ (-x)) atBot (𝓝 (1 - u₀)) := by
      simpa using tendsto_const_nhds.sub (htend.comp tendsto_neg_atBot_atTop)
    exact h1
  have hu₀_ref : 1 - u₀ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu₀.2, sub_le_self 1 hu₀.1⟩
  have hbot := tendsto_deriv_potential_comp_zero_of_tendsto_atBot
    (contDiffOn_tildeFun hP) (continuousOn_tildeFun hg) hreg_ref hu₀_ref htend_ref
  have heq : (fun ξ ↦ deriv (P ∘ φ) ξ) =ᶠ[atTop]
      fun ξ ↦ deriv (tildeFun P ∘ reflectProfile φ) (-ξ) := by
    filter_upwards [eventually_gt_atTop a] with ξ hξ
    have hcomp : (tildeFun P ∘ reflectProfile φ) =
        fun x ↦ -(P ∘ φ) (-x) := by
      ext x
      simp only [Function.comp_apply, tildeFun_apply, reflectProfile_apply]
      rw [show 1 - (1 - φ (-x)) = φ (-x) by ring]
    rw [hcomp]
    have hPφ_c1 : ContDiffOn ℝ 1 (P ∘ φ) (Ioi a) := by
      have heq : contLocus (Ioi a) φ = Ioi a := contLocus_eq_of_isRegularTravelingWave hreg
      rw [← heq]
      exact hreg.1.contDiffOn_potential_comp_contLocus hP hg
    have hda : HasDerivAt (P ∘ φ) (deriv (P ∘ φ) ξ) (-(-ξ)) := by
      rw [neg_neg]
      exact ((hPφ_c1.differentiableOn one_ne_zero ξ hξ).differentiableAt
        (isOpen_Ioi.mem_nhds hξ)).hasDerivAt
    have hda_neg : HasDerivAt (fun x ↦ -(P ∘ φ) (-x)) (deriv (P ∘ φ) ξ) (-ξ) := by
      have hd1 : HasDerivAt (fun x ↦ (P ∘ φ) (-x)) (deriv (P ∘ φ) ξ * (-1)) (-ξ) :=
        hda.comp (-ξ) (hasDerivAt_neg (-ξ))
      simpa using hd1.fun_neg
    exact hda_neg.deriv.symm
  simpa using (hbot.comp tendsto_neg_atTop_atBot).congr' heq.symm

lemma extendedFluxProfile_eq_limUnder_of_notMem
    (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hreg : IsRegularTravelingWave P g I c φ)
    (hmono : MonotoneOn φ I ∨ AntitoneOn φ I)
    {μ : ℝ} (hμ : μ ∉ φ '' I) :
    extendedFluxProfile P g I c φ μ =
      limUnder (𝓝[φ '' I] μ) (extendedFluxProfile P g I c φ) := by
  classical
  have hcond : ContDiffOn ℝ 2 P (Icc 0 1) ∧ ContinuousOn g (Icc 0 1) ∧
      IsRegularTravelingWave P g I c φ := ⟨hP, hg, hreg⟩
  let H := (hreg.1.exists_continuousOn_flux_add_convection hP hg).choose
  have hspec := (hreg.1.exists_continuousOn_flux_add_convection hP hg).choose_spec
  obtain ⟨hconst, _, heq_deriv⟩ := continuousOn_extendedFlux_helper hP hg hreg H
    hspec.1 hspec.2.2.2 hspec.2.2.1 hmono
  have hlhs : extendedFluxProfile P g I c φ μ =
      limUnder (𝓝[φ '' I] μ) (fun ν ↦ H (Function.invFunOn φ I ν) - c * ν) := by
    rw [extendedFluxProfile_def]
    dsimp only
    rw [dite_eq_left hcond, dite_eq_right hμ]
  have hmap : Filter.map (fun ν ↦ H (Function.invFunOn φ I ν) - c * ν) (𝓝[φ '' I] μ) =
      Filter.map (extendedFluxProfile P g I c φ) (𝓝[φ '' I] μ) := by
    refine Filter.map_congr ?_
    filter_upwards [self_mem_nhdsWithin] with ν hν
    obtain ⟨ξ, hξ, rfl⟩ := hν
    rw [hreg.extendedFluxProfile_comp_eq_deriv_potential hP hg hmono hξ]
    have hinv_mem : Function.invFunOn φ I (φ ξ) ∈ I :=
      (surjOn_image φ I).mapsTo_invFunOn ⟨ξ, hξ, rfl⟩
    have hinv_eq : φ (Function.invFunOn φ I (φ ξ)) = φ ξ :=
      (surjOn_image φ I).rightInvOn_invFunOn ⟨ξ, hξ, rfl⟩
    rw [hconst _ hinv_mem ξ hξ hinv_eq]
    exact heq_deriv hξ
  rw [hlhs, limUnder, hmap]; rfl

lemma image_reflectProfile_neg_eq (I : Set ℝ) (φ : ℝ → ℝ) :
    reflectProfile φ '' (-I) = (fun u : ℝ ↦ 1 - u) '' (φ '' I) := by
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨ξ, hξ, rfl⟩
    exact ⟨φ (-ξ), ⟨-ξ, hξ, rfl⟩, rfl⟩
  · rintro ⟨u, ⟨ξ, hξ, rfl⟩, rfl⟩
    exact ⟨-ξ, by simpa using hξ, by simp [reflectProfile_apply]⟩

lemma mono_or_anti_reflectProfile {I : Set ℝ} {φ : ℝ → ℝ}
    (hmono : MonotoneOn φ I ∨ AntitoneOn φ I) :
    MonotoneOn (reflectProfile φ) (-I) ∨ AntitoneOn (reflectProfile φ) (-I) := by
  rcases hmono with hm | ha
  · refine Or.inl fun x hx y hy hxy ↦ ?_
    simp only [reflectProfile_apply]
    exact sub_le_sub_left (hm hy hx (neg_le_neg hxy)) 1
  · refine Or.inr fun x hx y hy hxy ↦ ?_
    simp only [reflectProfile_apply]
    exact sub_le_sub_left (ha hy hx (neg_le_neg hxy)) 1

/-- Reflection symmetry of `extendedFluxProfile`:
`extendedFluxProfile (tildeFun P) (tildeFun g) (-I) (-c) (reflectProfile φ) (1 - μ) =
extendedFluxProfile P g I c φ μ`. -/
theorem IsRegularTravelingWave.extendedFluxProfile_reflect
    (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hreg : IsRegularTravelingWave P g I c φ)
    (hmono : MonotoneOn φ I ∨ AntitoneOn φ I) (μ : ℝ) :
    extendedFluxProfile (tildeFun P) (tildeFun g) (-I) (-c) (reflectProfile φ) (1 - μ) =
      extendedFluxProfile P g I c φ μ := by
  have hP' := contDiffOn_tildeFun hP
  have hg' := continuousOn_tildeFun hg
  have hreg' := hreg.reflect
  have hmono' := mono_or_anti_reflectProfile hmono
  have him_iff : ∀ u : ℝ, u ∈ φ '' I ↔ 1 - u ∈ reflectProfile φ '' (-I) := fun u ↦ by
    rw [image_reflectProfile_neg_eq]
    refine ⟨fun hu ↦ ⟨u, hu, rfl⟩, ?_⟩
    rintro ⟨v, hv, heq⟩
    rwa [show u = v by linarith]
  have hon_image : ∀ ν ∈ φ '' I,
      extendedFluxProfile (tildeFun P) (tildeFun g) (-I) (-c) (reflectProfile φ) (1 - ν) =
        extendedFluxProfile P g I c φ ν := by
    rintro _ ⟨ξ, hξ, rfl⟩
    have hmξ : -ξ ∈ -I := by simpa using hξ
    have hval : 1 - φ ξ = reflectProfile φ (-ξ) := by simp [reflectProfile_apply]
    rw [hval, hreg'.extendedFluxProfile_comp_eq_deriv_potential hP' hg' hmono' hmξ,
      hreg.extendedFluxProfile_comp_eq_deriv_potential hP hg hmono hξ]
    have hPφ_c1 : ContDiffOn ℝ 1 (P ∘ φ) I := by
      have heq : contLocus I φ = I := contLocus_eq_of_isRegularTravelingWave hreg
      rw [← heq]
      exact hreg.1.contDiffOn_potential_comp_contLocus hP hg
    have hda : HasDerivAt (P ∘ φ) (deriv (P ∘ φ) ξ) (-(-ξ)) := by
      rw [neg_neg]
      exact ((hPφ_c1.differentiableOn one_ne_zero ξ hξ).differentiableAt
        (hreg.1.1.isOpen.mem_nhds hξ)).hasDerivAt
    have hda_neg : HasDerivAt (fun x ↦ -(P ∘ φ) (-x)) (deriv (P ∘ φ) ξ) (-ξ) := by
      have hd1 : HasDerivAt (fun x ↦ (P ∘ φ) (-x)) (deriv (P ∘ φ) ξ * (-1)) (-ξ) :=
        hda.comp (-ξ) (hasDerivAt_neg (-ξ))
      simpa using hd1.fun_neg
    have hcomp : (tildeFun P ∘ reflectProfile φ) = fun x ↦ -(P ∘ φ) (-x) := by
      ext x
      simp only [Function.comp_apply, tildeFun_apply, reflectProfile_apply]
      rw [show 1 - (1 - φ (-x)) = φ (-x) by ring]
    rw [hcomp, hda_neg.deriv]
  by_cases hμ : μ ∈ φ '' I
  · exact hon_image μ hμ
  · have hμ' : 1 - μ ∉ reflectProfile φ '' (-I) := fun h ↦ hμ ((him_iff μ).mpr h)
    rw [extendedFluxProfile_eq_limUnder_of_notMem hP' hg' hreg' hmono' hμ',
      extendedFluxProfile_eq_limUnder_of_notMem hP hg hreg hmono hμ]
    let e := Homeomorph.subLeft (1 : ℝ)
    have him_e : reflectProfile φ '' (-I) = e '' (φ '' I) := by
      rw [image_reflectProfile_neg_eq]; rfl
    have hmap_nhds : 𝓝[reflectProfile φ '' (-I)] (1 - μ) =
        Filter.map (fun ν : ℝ ↦ 1 - ν) (𝓝[φ '' I] μ) := by
      rw [him_e]
      exact (e.isEmbedding.map_nhdsWithin_eq (φ '' I) μ).symm
    rw [limUnder, limUnder, hmap_nhds, Filter.map_map]
    congr 1
    refine Filter.map_congr ?_
    filter_upwards [self_mem_nhdsWithin] with ν hν
    exact hon_image ν hν


end ExtendedFlux

end

end Papers.arxiv_2604_19595
