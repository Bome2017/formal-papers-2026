module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qianqian Li, Qiao Xin, Huicheng Yin, "Global small data radial symmetric solutions of 3D semilinear
Euler-Poisson-Darboux equations", arXiv:2608.29258, https://arxiv.org/abs/2608.29258v1. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2608_29258.Defs
public import Papers.arxiv_2608_29258.LiouvilleKernel

import PaperLib.Analysis.Calculus.PlanarPartial
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Converse Liouville Equivalence and Global `C¹` Regularity (`arXiv:2608.29258`, §2.1)

Formalizes the converse direction of Section 2.1 reconstructing classical radial 3D solutions
`u(t, x) = t^(-μ/2) w(t, ‖x‖)` of `\eqref{qq:1}` from 1D solutions `w` of `\eqref{eq:w-equation}`
and `ψ` of `\eqref{eq:psi-equation}`, together with global `C¹` regularity of `liouvillePsi μ u`
across `r = 0` on `[1, ∞) × ℝ` for arbitrary `IsEPDSol`.

## Main declarations

* `isLiouvilleWSol_of_isLiouvillePsiSol`: recovers `IsLiouvilleWSol` from `IsLiouvillePsiSol`.
* `isEPDSol_of_isLiouvilleWSol`: reconstructs `IsEPDSol` from `IsLiouvilleWSol`.
* `isEPDSol_of_isLiouvillePsiSol`: combines both converse steps directly from `IsLiouvillePsiSol`.
* `hasDerivAt_liouvillePsi_snd_zero`, `deriv_liouvillePsi_snd_zero`,
  `derivWithin_liouvillePsi_fst_zero`: boundary partial derivatives of `liouvillePsi μ u`
  at `r = 0`.
* `liouvillePsi_contDiffOn_one_of_isEPDSol`: global `C¹` regularity of `liouvillePsi μ u` on
  `[1, ∞) × ℝ` across `r = 0` for any `IsEPDSol` with `p > 1`, `u₀ ∈ C¹(ℝ³)`, `u₁ ∈ C(ℝ³)`.

## Source correspondence

* `Li-XinQ-Yin_F2_.tex`:
  - Section 2.1 (`\label{liou}`, `\eqref{eq:w-equation}`, `\eqref{eq:psi}`,
    `\eqref{eq:psi-equation}`, `\eqref{eq:Gw}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2608_29258

/-! ### 1. Converse Liouville Equivalence (`IsLiouvillePsiSol` → `IsLiouvilleWSol` → `IsEPDSol`) -/

section ConverseLiouville

private lemma single_zero_eq_smul_e0_inv (r : ℝ) :
    EuclideanSpace.single 0 r =
      r • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) := by
  ext i; simp [PiLp.smul_apply, PiLp.single_apply]

private lemma derivWithin_rpow_mul_Ici_inv (α : ℝ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici (1 : ℝ))) {t : ℝ} (ht : 1 ≤ t) :
    derivWithin (fun s ↦ s ^ α * f s) (Set.Ici 1) t =
        α * t ^ (α - 1) * f t + t ^ α * derivWithin f (Set.Ici 1) t ∧
      derivWithin (fun s ↦ derivWithin (fun τ ↦ τ ^ α * f τ) (Set.Ici 1) s) (Set.Ici 1) t =
        t ^ α * (derivWithin (fun s ↦ derivWithin f (Set.Ici 1) s) (Set.Ici 1) t +
          2 * α / t * derivWithin f (Set.Ici 1) t +
          α * (α - 1) / t ^ 2 * f t) := by
  have hud := uniqueDiffOn_Ici (1 : ℝ)
  have hdf : ∀ s ∈ Set.Ici (1 : ℝ),
      HasDerivWithinAt f (derivWithin f (Set.Ici 1) s) (Set.Ici 1) s :=
    fun s hs ↦ (hf.differentiableOn (by norm_num) s hs).hasDerivWithinAt
  have hdf1_cd : ContDiffOn ℝ 1 (fun s ↦ derivWithin f (Set.Ici 1) s) (Set.Ici 1) :=
    hf.derivWithin hud (m := 1) (by norm_num)
  have h1_eq : ∀ s ∈ Set.Ici (1 : ℝ),
      derivWithin (fun τ ↦ τ ^ α * f τ) (Set.Ici 1) s =
        α * s ^ (α - 1) * f s + s ^ α * derivWithin f (Set.Ici 1) s := fun s hs ↦ by
    have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
    have hp : HasDerivWithinAt (fun τ : ℝ ↦ τ ^ α) (α * s ^ (α - 1)) (Set.Ici 1) s := by
      simpa [one_mul, mul_comm] using
        ((hasDerivAt_id' s).rpow_const (Or.inl hs0.ne')).hasDerivWithinAt
    exact (hp.mul (hdf s hs)).derivWithin (hud s hs)
  refine ⟨h1_eq t ht, ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have hp1 : HasDerivWithinAt (fun s : ℝ ↦ α * s ^ (α - 1))
      (α * (α - 1) * t ^ (α - 2)) (Set.Ici 1) t :=
    ((((hasDerivAt_id' t).rpow_const (Or.inl ht0.ne') (p := α - 1)).const_mul α).congr_deriv
      (by rw [show α - 1 - 1 = α - 2 by ring]; ring)).hasDerivWithinAt
  have hp0 : HasDerivWithinAt (fun s : ℝ ↦ s ^ α) (α * t ^ (α - 1)) (Set.Ici 1) t := by
    simpa [one_mul, mul_comm] using
      ((hasDerivAt_id' t).rpow_const (Or.inl ht0.ne')).hasDerivWithinAt
  have hdf2 : HasDerivWithinAt (fun s ↦ derivWithin f (Set.Ici 1) s)
      (derivWithin (fun s ↦ derivWithin f (Set.Ici 1) s) (Set.Ici 1) t) (Set.Ici 1) t :=
    (hdf1_cd.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hd2 := ((hp1.mul (hdf t ht)).add (hp0.mul hdf2)).congr h1_eq (h1_eq t ht)
  rw [hd2.derivWithin (hud t ht)]
  have hr1 : t ^ (α - 1) = t ^ α * t⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add ht0, Real.rpow_neg_one]
  have hr2 : t ^ (α - 2) = t ^ α * (t ^ 2)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add ht0, Real.rpow_neg ht0.le, Real.rpow_two]
  rw [hr1, hr2]; field_simp [ht0.ne']; ring

private lemma deriv_two_mul_id_inv {g : ℝ → ℝ} {r : ℝ} (hg : ContDiffAt ℝ 2 g r) :
    deriv (deriv (fun y ↦ y * g y)) r = 2 * deriv g r + r * deriv (deriv g) r := by
  obtain ⟨U, hU_mem, hU_cd⟩ := hg.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨V, hV_sub, hV_open, hrV⟩ := _root_.mem_nhds_iff.mp hU_mem
  have hVg : ContDiffOn ℝ 2 g V := hU_cd.mono hV_sub
  have hd1_ev : deriv (fun y ↦ y * g y) =ᶠ[𝓝 r] fun y ↦ g y + y * deriv g y := by
    filter_upwards [hV_open.mem_nhds hrV] with y hy
    have hdy := ((hVg.differentiableOn (by norm_num) y hy).differentiableAt
      (hV_open.mem_nhds hy)).hasDerivAt
    exact (((hasDerivAt_id' y).fun_mul hdy).congr_deriv (by ring)).deriv
  have hg1_cd : ContDiffOn ℝ 1 (deriv g) V := hVg.deriv_of_isOpen hV_open (m := 1) (by norm_num)
  have hdg := ((hVg.differentiableOn (by norm_num) r hrV).differentiableAt
    (hV_open.mem_nhds hrV)).hasDerivAt
  have hdg1 := ((hg1_cd.differentiableOn one_ne_zero r hrV).differentiableAt
    (hV_open.mem_nhds hrV)).hasDerivAt
  rw [hd1_ev.deriv_eq, (hdg.fun_add ((hasDerivAt_id' r).fun_mul hdg1)).deriv]; ring

/-- Recovers the rescaled radial formulation `IsLiouvilleWSol` from the 1D wave formulation
`IsLiouvillePsiSol` together with global continuity, evenness, and the origin velocity
condition for `w`. -/
theorem isLiouvilleWSol_of_isLiouvillePsiSol
    {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ} {μ p ε : ℝ} {w ψ : ℝ × ℝ → ℝ}
    (hu₀ : Continuous u₀)
    (hw_cont : ContinuousOn w (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hw_even : ∀ t r : ℝ, 1 ≤ t → w (t, -r) = w (t, r))
    (hw0_ic1 : derivWithin (fun s ↦ w (s, 0)) (Set.Ici 1) 1 =
      ε * (radialSlice u₁ 0 + liouvilleA μ * radialSlice u₀ 0))
    (hψ : IsLiouvillePsiSol u₀ u₁ μ p ε w ψ) :
    IsLiouvilleWSol u₀ u₁ μ p ε w := by
  obtain ⟨_, hψ_cd, hψ_eq, _, hψ_pde, hψ_ic0, hψ_ic1⟩ :=
    (isLiouvillePsiSol_def u₀ u₁ μ p ε w ψ).mp hψ
  have hw_cd : ContDiffOn ℝ 2 w (Set.Ici (1 : ℝ) ×ˢ ({(0 : ℝ)}ᶜ)) := by
    refine (hψ_cd.div contDiffOn_snd fun q hq ↦ hq.2).congr fun q hq ↦ ?_
    dsimp only [Pi.div_apply]
    rw [hψ_eq q.1 q.2 hq.1, mul_div_cancel_left₀ _ hq.2]
  have hw_pde : ∀ t r : ℝ, 1 ≤ t → 0 < r →
      derivWithin (fun s ↦ derivWithin (fun τ ↦ w (τ, r)) (Set.Ici 1) s) (Set.Ici 1) t -
        deriv (deriv (fun y ↦ w (t, y))) r -
        2 / r * deriv (fun y ↦ w (t, y)) r -
        liouvilleLambda μ * (liouvilleLambda μ + 1) / t ^ 2 * w (t, r) =
        t ^ (-nonlinearBeta μ p) * |w (t, r)| ^ p := fun t r ht hr ↦ by
    have hud := uniqueDiffOn_Ici (1 : ℝ)
    have hw_s_cd : ContDiffOn ℝ 2 (fun τ ↦ w (τ, r)) (Set.Ici 1) :=
      hw_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun s hs ↦ ⟨hs, hr.ne'⟩
    have hdt1 : ∀ s ∈ Set.Ici (1 : ℝ),
        derivWithin (fun τ ↦ ψ (τ, r)) (Set.Ici 1) s =
          r * derivWithin (fun τ ↦ w (τ, r)) (Set.Ici 1) s := fun s hs ↦ by
      have hd := (hw_s_cd.differentiableOn (by norm_num) s hs).hasDerivWithinAt.const_mul r
      exact (hd.congr (fun τ hτ ↦ hψ_eq τ r hτ) (hψ_eq s r hs)).derivWithin (hud s hs)
    have hw_s_d1 := hw_s_cd.derivWithin hud (m := 1) (by norm_num)
    have hdt2 : derivWithin
        (fun s ↦ derivWithin (fun τ ↦ ψ (τ, r)) (Set.Ici 1) s) (Set.Ici 1) t =
        r * derivWithin
          (fun s ↦ derivWithin (fun τ ↦ w (τ, r)) (Set.Ici 1) s) (Set.Ici 1) t :=
      (((hw_s_d1.differentiableOn one_ne_zero t ht).hasDerivWithinAt.const_mul r).congr
        hdt1 (hdt1 t ht)).derivWithin (hud t ht)
    have hw_r_at : ContDiffAt ℝ 2 (fun y ↦ w (t, y)) r :=
      (hw_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (s := ({(0 : ℝ)}ᶜ)) fun y hy ↦ ⟨ht, hy⟩).contDiffAt
        (isOpen_compl_singleton.mem_nhds hr.ne')
    have hdr2 : deriv (deriv (fun y ↦ ψ (t, y))) r =
        2 * deriv (fun y ↦ w (t, y)) r + r * deriv (deriv (fun y ↦ w (t, y))) r := by
      have hf : (fun y ↦ ψ (t, y)) = fun y ↦ y * w (t, y) := funext fun y ↦ hψ_eq t y ht
      rw [hf, deriv_two_mul_id_inv hw_r_at]
    have hpde := hψ_pde t r ht hr.ne'
    rw [hdt2, hdr2, hψ_eq t r ht, nonlinearSource_def, abs_of_pos hr] at hpde
    have h2r : r * (2 / r * deriv (fun y ↦ w (t, y)) r) = 2 * deriv (fun y ↦ w (t, y)) r := by
      field_simp [hr.ne']
    exact mul_left_cancel₀ hr.ne' (by linear_combination hpde - h2r)
  have hw_ic0_ne : ∀ r : ℝ, r ≠ 0 → w (1, r) = ε * radialSlice u₀ r := fun r hr ↦ by
    have h1 := hψ_ic0 r
    rw [hψ_eq 1 r le_rfl, psiZero_def] at h1
    exact mul_left_cancel₀ hr (by linear_combination h1)
  have hw_ic0 : ∀ r : ℝ, w (1, r) = ε * radialSlice u₀ r := fun r ↦ by
    by_cases hr : r = 0
    · subst hr
      have hlim1 : Tendsto (fun y ↦ w (1, y)) (𝓝[Set.Ioi 0] 0) (𝓝 (w (1, 0))) := by
        have hten : Tendsto (fun y : ℝ ↦ ((1 : ℝ), y)) (𝓝[Set.Ioi (0 : ℝ)] 0)
            (𝓝[Set.Ici (1 : ℝ) ×ˢ Set.univ] (1, 0)) := by
          rw [tendsto_nhdsWithin_iff]
          exact ⟨(continuous_const.prodMk continuous_id).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds, Filter.Eventually.of_forall fun _ ↦ ⟨le_rfl, trivial⟩⟩
        exact (hw_cont (1, 0) ⟨le_rfl, trivial⟩).tendsto.comp hten
      have hlim2 : Tendsto (fun y ↦ ε * radialSlice u₀ y) (𝓝[Set.Ioi 0] 0)
          (𝓝 (ε * radialSlice u₀ 0)) := by
        have hrad_cont : Continuous (radialSlice u₀) := by
          have heq : radialSlice u₀ = fun y ↦ u₀ (y • EuclideanSpace.single 0 (1 : ℝ)) :=
            funext fun y ↦ by rw [radialSlice_def, single_zero_eq_smul_e0_inv]
          rw [heq]; exact hu₀.comp (continuous_id.smul continuous_const)
        exact (continuous_const.mul hrad_cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : (fun y ↦ w (1, y)) =ᶠ[𝓝[Set.Ioi 0] 0] fun y ↦ ε * radialSlice u₀ y := by
        filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
        exact hw_ic0_ne y hy.ne'
      have : (𝓝[Set.Ioi (0 : ℝ)] 0).NeBot := nhdsGT_neBot 0
      exact tendsto_nhds_unique_of_eventuallyEq hlim1 hlim2 hev
    · exact hw_ic0_ne r hr
  have hw_ic1 : ∀ r : ℝ, derivWithin (fun s ↦ w (s, r)) (Set.Ici 1) 1 =
      ε * (radialSlice u₁ r + liouvilleA μ * radialSlice u₀ r) := fun r ↦ by
    by_cases hr : r = 0
    · simpa [hr] using hw0_ic1
    · have hud := uniqueDiffOn_Ici (1 : ℝ)
      have hw_s_cd : ContDiffOn ℝ 2 (fun s ↦ w (s, r)) (Set.Ici 1) :=
        hw_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun s hs ↦ ⟨hs, hr⟩
      have hd := (hw_s_cd.differentiableOn (by norm_num) 1 le_rfl).hasDerivWithinAt.const_mul r
      have h1 := (hd.congr (fun s hs ↦ hψ_eq s r hs) (hψ_eq 1 r le_rfl)).derivWithin (hud 1 le_rfl)
      rw [hψ_ic1 r, psiOne_def] at h1
      exact mul_left_cancel₀ hr (by linear_combination -h1)
  exact (isLiouvilleWSol_def u₀ u₁ μ p ε w).mpr
    ⟨hw_cont, hw_cd, hw_even, hw_pde, hw_ic0, hw_ic1⟩

/-- Reconstructs a classical radial 3D solution `IsEPDSol` from `IsLiouvilleWSol` together with
time differentiability of `w(·, 0)` at `t = 1` within `[1, ∞)`. -/
theorem isEPDSol_of_isLiouvilleWSol
    {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ} {μ p ε : ℝ} {w : ℝ × ℝ → ℝ}
    (hu₀r : Function.IsRadial u₀) (hu₁r : Function.IsRadial u₁)
    (hw : IsLiouvilleWSol u₀ u₁ μ p ε w)
    (hw0_diff : DifferentiableWithinAt ℝ (fun s ↦ w (s, 0)) (Set.Ici 1) 1) :
    IsEPDSol u₀ u₁ μ p ε (fun q ↦ q.1 ^ (-μ / 2) * w (q.1, ‖q.2‖)) := by
  obtain ⟨hw_cont, hw_cd, _, hw_pde, hw_ic0, hw_ic1⟩ :=
    (isLiouvilleWSol_def u₀ u₁ μ p ε w).mp hw
  let u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ := fun q ↦ q.1 ^ (-μ / 2) * w (q.1, ‖q.2‖)
  have hu_cont : ContinuousOn u (Set.Ici (1 : ℝ) ×ˢ Set.univ) :=
    (continuousOn_fst.rpow_const fun q hq ↦ Or.inl (by linarith [Set.mem_Ici.mp hq.1])).mul
      (hw_cont.comp (continuous_fst.prodMk (continuous_norm.comp continuous_snd)).continuousOn
        fun q hq ↦ ⟨hq.1, trivial⟩)
  have hu_cd : ContDiffOn ℝ 2 u (Set.Ici (1 : ℝ) ×ˢ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ)) := by
    have hnorm_cd : ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖) ({(0 : _)}ᶜ) :=
      fun x hx ↦ (contDiffAt_norm ℝ hx).contDiffWithinAt
    have hmap_cd : ContDiffOn ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ (q.1, ‖q.2‖))
        (Set.Ici (1 : ℝ) ×ˢ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ)) :=
      contDiffOn_fst.prodMk (hnorm_cd.comp contDiffOn_snd fun _ hq ↦ hq.2)
    refine (contDiffOn_fst.rpow_const_of_ne
      fun q hq ↦ by linarith [Set.mem_Ici.mp hq.1]).mul ?_
    exact hw_cd.comp hmap_cd fun q hq ↦ ⟨hq.1, norm_ne_zero_iff.mpr hq.2⟩
  have hu_rad : IsRadialSpacetime u := (isRadialSpacetime_iff u).mpr fun t x y hxy ↦ by
    dsimp only [u]; rw [hxy]
  have hu_pde : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)), 1 ≤ t → x ≠ 0 →
      derivWithin (fun s ↦ derivWithin (fun τ ↦ u (τ, x)) (Set.Ici 1) s) (Set.Ici 1) t -
        Δ (fun y ↦ u (t, y)) x +
        (μ / t) * derivWithin (fun s ↦ u (s, x)) (Set.Ici 1) t = |u (t, x)| ^ p :=
    fun t x ht hx ↦ by
      have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
      let r := ‖x‖
      have hr : 0 < r := norm_pos_iff.mpr hx
      let F : ℝ → ℝ := fun y ↦ t ^ (-μ / 2) * w (t, y)
      have hw_r_cd : ContDiffOn ℝ 2 (fun y ↦ w (t, y)) ({(0 : ℝ)}ᶜ) :=
        hw_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y hy ↦ ⟨ht, hy⟩
      have hF_at : ContDiffAt ℝ 2 F ‖x‖ :=
        (contDiffOn_const.mul hw_r_cd).contDiffAt (isOpen_compl_singleton.mem_nhds hr.ne')
      have hlap := hF_at.laplacian_comp_norm hx
      have hlap_eq : (fun y : EuclideanSpace ℝ (Fin 3) ↦ F ‖y‖) = fun y ↦ u (t, y) := rfl
      rw [hlap_eq, finrank_euclideanSpace_fin] at hlap
      have hdr1 : deriv F r = t ^ (-μ / 2) * deriv (fun y ↦ w (t, y)) r := by
        have hw_at := hw_r_cd.contDiffAt (isOpen_compl_singleton.mem_nhds hr.ne')
        exact ((hw_at.differentiableAt (by norm_num)).hasDerivAt.const_mul _).deriv
      have hdr2 : deriv (deriv F) r = t ^ (-μ / 2) * deriv (deriv (fun y ↦ w (t, y))) r := by
        have hev : deriv F =ᶠ[𝓝 r] fun y ↦ t ^ (-μ / 2) * deriv (fun z ↦ w (t, z)) y := by
          filter_upwards [isOpen_compl_singleton.mem_nhds hr.ne'] with y hy
          have hdy := ((hw_r_cd.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).differentiableAt
            (by norm_num)).hasDerivAt
          exact (hdy.const_mul _).deriv
        have hd1 := ((hw_r_cd.deriv_of_isOpen isOpen_compl_singleton (m := 1)
          (by norm_num)).differentiableOn one_ne_zero r hr.ne').differentiableAt
          (isOpen_compl_singleton.mem_nhds hr.ne')
        rw [hev.deriv_eq, (hd1.hasDerivAt.const_mul _).deriv]
      have hw_s_cd : ContDiffOn ℝ 2 (fun s ↦ w (s, r)) (Set.Ici 1) :=
        hw_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun s hs ↦ ⟨hs, hr.ne'⟩
      obtain ⟨hdt1, hdt2⟩ := derivWithin_rpow_mul_Ici_inv (-μ / 2) hw_s_cd ht
      have hpde_w := hw_pde t r ht hr
      have hpow_eq : |u (t, x)| ^ p =
          t ^ (-μ / 2) * (t ^ (-nonlinearBeta μ p) * |w (t, r)| ^ p) := by
        dsimp only [u, r]
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 (-μ / 2)),
          Real.mul_rpow (Real.rpow_pos_of_pos ht0 _).le (abs_nonneg _),
          ← Real.rpow_mul ht0.le, ← mul_assoc, ← Real.rpow_add ht0, nonlinearBeta_def]
        congr 2; ring
      have hfun_u : (fun τ ↦ u (τ, x)) = fun τ ↦ τ ^ (-μ / 2) * w (τ, r) := rfl
      rw [hfun_u, hdt2, hdt1, hlap, hdr1, hdr2, hpow_eq]
      rw [liouvilleLambda_def] at hpde_w
      have hr1 : t ^ (-μ / 2 - 1) = t ^ (-μ / 2) * t⁻¹ := by
        rw [sub_eq_add_neg, Real.rpow_add ht0, Real.rpow_neg_one]
      rw [hr1]
      linear_combination t ^ (-μ / 2) * hpde_w
  have hu_ic0 : ∀ x : EuclideanSpace ℝ (Fin 3), u (1, x) = ε * u₀ x := fun x ↦ by
    dsimp only [u]
    rw [Real.one_rpow, one_mul, hw_ic0 ‖x‖, radialSlice_norm_of_isRadial hu₀r x]
  have hu_ic1 : ∀ x : EuclideanSpace ℝ (Fin 3),
      derivWithin (fun s ↦ u (s, x)) (Set.Ici 1) 1 = ε * u₁ x := fun x ↦ by
    let r := ‖x‖
    have hw_diff_r : DifferentiableWithinAt ℝ (fun s ↦ w (s, r)) (Set.Ici 1) 1 := by
      by_cases hr : r = 0
      · simpa [hr] using hw0_diff
      · exact (hw_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn
          fun s hs ↦ ⟨hs, hr⟩).differentiableOn (by norm_num) 1 le_rfl
    have hpow_hd : HasDerivWithinAt (fun s : ℝ ↦ s ^ (-μ / 2)) (-μ / 2) (Set.Ici 1) 1 := by
      simpa using ((hasDerivAt_id' (1 : ℝ)).rpow_const (Or.inl one_ne_zero)
        (p := -μ / 2)).hasDerivWithinAt
    have hprod := (hpow_hd.mul hw_diff_r.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Ici 1 1 le_rfl)
    change derivWithin (fun s ↦ s ^ (-μ / 2) * w (s, r)) (Set.Ici 1) 1 = _ at hprod
    have hfun_u : (fun s ↦ u (s, x)) = fun s ↦ s ^ (-μ / 2) * w (s, r) := rfl
    rw [hfun_u, hprod, Real.one_rpow, one_mul, hw_ic0 r, hw_ic1 r, liouvilleA_def,
      radialSlice_norm_of_isRadial hu₀r x, radialSlice_norm_of_isRadial hu₁r x]
    ring
  exact (isEPDSol_def u₀ u₁ μ p ε u).mpr
    ⟨hu_cont, hu_cd, hu_rad, hu_pde, hu_ic0, hu_ic1⟩

/-- Direct converse reconstruction of `IsEPDSol` from `IsLiouvillePsiSol`. -/
theorem isEPDSol_of_isLiouvillePsiSol
    {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ} {μ p ε : ℝ} {w ψ : ℝ × ℝ → ℝ}
    (hu₀ : Continuous u₀) (hu₀r : Function.IsRadial u₀) (hu₁r : Function.IsRadial u₁)
    (hw_cont : ContinuousOn w (Set.Ici (1 : ℝ) ×ˢ Set.univ))
    (hw_even : ∀ t r : ℝ, 1 ≤ t → w (t, -r) = w (t, r))
    (hw0_ic1 : derivWithin (fun s ↦ w (s, 0)) (Set.Ici 1) 1 =
      ε * (radialSlice u₁ 0 + liouvilleA μ * radialSlice u₀ 0))
    (hw0_diff : DifferentiableWithinAt ℝ (fun s ↦ w (s, 0)) (Set.Ici 1) 1)
    (hψ : IsLiouvillePsiSol u₀ u₁ μ p ε w ψ) :
    IsEPDSol u₀ u₁ μ p ε (fun q ↦ q.1 ^ (-μ / 2) * w (q.1, ‖q.2‖)) :=
  isEPDSol_of_isLiouvilleWSol hu₀r hu₁r
    (isLiouvilleWSol_of_isLiouvillePsiSol hu₀ hw_cont hw_even hw0_ic1 hψ) hw0_diff

end ConverseLiouville

/-! ### 2. Global `C¹` Regularity of `liouvillePsi` Across `r = 0` -/

section GlobalC1Regularity

/-- For any `IsEPDSol`, the vertical slice `y ↦ liouvillePsi μ u (t, y)` at `r = 0` (`1 ≤ t`) is
differentiable with derivative `liouvilleW μ u (t, 0)`. -/
theorem hasDerivAt_liouvillePsi_snd_zero
    {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ} {μ p ε : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : IsEPDSol u₀ u₁ μ p ε u) {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt (fun y ↦ liouvillePsi μ u (t, y)) (liouvilleW μ u (t, 0)) 0 := by
  obtain ⟨hw_cont, _, _, _, _, _, _⟩ := liouville_forward_core hu
  rw [hasDerivAt_iff_tendsto_slope]
  have hsl : (slope (fun y ↦ liouvillePsi μ u (t, y)) 0) =ᶠ[𝓝[({(0 : ℝ)}ᶜ)] 0]
      fun y ↦ liouvilleW μ u (t, y) := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
    rw [slope_def_field, liouvillePsi_def, liouvillePsi_def, zero_mul, sub_zero, sub_zero,
      mul_div_cancel_left₀ _ hy]
  have hlim : Tendsto (fun y ↦ liouvilleW μ u (t, y)) (𝓝[({(0 : ℝ)}ᶜ)] 0)
      (𝓝 (liouvilleW μ u (t, 0))) := by
    have hten : Tendsto (fun y : ℝ ↦ (t, y)) (𝓝[({(0 : ℝ)}ᶜ)] 0)
        (𝓝[Set.Ici (1 : ℝ) ×ˢ Set.univ] (t, 0)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨(continuous_const.prodMk continuous_id).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds, Filter.Eventually.of_forall fun _ ↦ ⟨ht, trivial⟩⟩
    exact (hw_cont (t, 0) ⟨ht, trivial⟩).tendsto.comp hten
  exact hlim.congr' hsl.symm

/-- Vertical partial derivative of `liouvillePsi μ u` at `r = 0` equals `liouvilleW μ u (t, 0)`. -/
theorem deriv_liouvillePsi_snd_zero
    {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ} {μ p ε : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : IsEPDSol u₀ u₁ μ p ε u) {t : ℝ} (ht : 1 ≤ t) :
    deriv (fun y ↦ liouvillePsi μ u (t, y)) 0 = liouvilleW μ u (t, 0) :=
  (hasDerivAt_liouvillePsi_snd_zero hu ht).deriv

/-- Along `r = 0`, `liouvillePsi μ u (s, 0)` vanishes identically so its time derivative is `0`. -/
@[simp]
theorem derivWithin_liouvillePsi_fst_zero (μ : ℝ) (u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) :
    derivWithin (fun s ↦ liouvillePsi μ u (s, 0)) (Set.Ici 1) t = 0 := by
  have hfun : (fun s ↦ liouvillePsi μ u (s, 0)) = Function.const ℝ (0 : ℝ) :=
    funext fun s ↦ by rw [liouvillePsi_def, zero_mul]; rfl
  rw [hfun]
  exact congr_fun (derivWithin_const (Set.Ici 1) (0 : ℝ)) t

private lemma continuousOn_unitIntegral {X : Type*} [MetricSpace X] [ProperSpace X]
    {S : Set X} (hS : IsClosed S) {H : X × ℝ → ℝ}
    (hH : ContinuousOn H (S ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun q : X ↦ ∫ θ in (0 : ℝ)..1, H (q, θ)) S := by
  intro q₀ hq₀
  let K : Set X := Metric.closedBall q₀ 1 ∩ S
  have hHK : ContinuousOn H (K ×ˢ Set.Icc (0 : ℝ) 1) :=
    hH.mono (Set.prod_mono inter_subset_right Subset.rfl)
  have hunif := Metric.uniformContinuousOn_iff.mp
    ((((isCompact_closedBall q₀ 1).inter_right hS).prod
      isCompact_Icc).uniformContinuousOn_of_continuous hHK)
  rw [Metric.continuousWithinAt_iff]; intro η hη
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (η / 2) (half_pos hη)
  refine ⟨min 1 δ, lt_min one_pos hδ_pos, fun q hq hdist ↦ ?_⟩
  have hqK : q ∈ K := ⟨mem_closedBall.mpr (lt_of_lt_of_le hdist (min_le_left _ _)).le, hq⟩
  have hq₀K : q₀ ∈ K := ⟨mem_closedBall_self zero_le_one, hq₀⟩
  have hint : ∀ z ∈ K, IntervalIntegrable (fun θ ↦ H (z, θ)) volume 0 1 := fun z hz ↦
    (hHK.comp (s := Set.uIcc (0 : ℝ) 1)
      ((continuous_const (y := z)).prodMk continuous_id).continuousOn
      fun _ hθ ↦ ⟨hz, Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hθ⟩).intervalIntegrable
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hint q hqK) (hint q₀ hq₀K)]
  have hpt : ∀ θ ∈ Set.uIoc (0 : ℝ) 1, ‖H (q, θ) - H (q₀, θ)‖ ≤ η / 2 := fun θ hθ ↦ by
    rw [Set.uIoc_of_le zero_le_one] at hθ; rw [Real.norm_eq_abs, ← Real.dist_eq]
    refine (hδ (q, θ) ⟨hqK, hθ.1.le, hθ.2⟩ (q₀, θ) ⟨hq₀K, hθ.1.le, hθ.2⟩ ?_).le
    rw [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg (x := q) (y := q₀))]
    exact lt_of_lt_of_le hdist (min_le_right _ _)
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs] at hle; linarith [show |1 - (0 : ℝ)| = 1 by norm_num]

private lemma psiZero_contDiff_one_inv {u₀ : EuclideanSpace ℝ (Fin 3) → ℝ} (hu₀ : ContDiff ℝ 1 u₀) :
    ContDiff ℝ 1 (psiZero u₀) := by
  have hrad : ContDiff ℝ 1 (radialSlice u₀) := by
    have heq : radialSlice u₀ = fun r ↦ u₀ (r • EuclideanSpace.single 0 (1 : ℝ)) :=
      funext fun r ↦ by rw [radialSlice_def, single_zero_eq_smul_e0_inv]
    rw [heq]; exact hu₀.comp (contDiff_id.smul contDiff_const)
  have heq : psiZero u₀ = fun r ↦ r * radialSlice u₀ r := funext fun r ↦ psiZero_def u₀ r
  rw [heq]; exact contDiff_id.mul hrad

private lemma psiOne_continuous_inv {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀ : ContDiff ℝ 1 u₀) (hu₁ : Continuous u₁) (μ : ℝ) :
    Continuous (psiOne u₀ u₁ μ) := by
  have hc0 : Continuous (radialSlice u₀) := by
    have heq : radialSlice u₀ = fun r ↦ u₀ (r • EuclideanSpace.single 0 (1 : ℝ)) :=
      funext fun r ↦ by rw [radialSlice_def, single_zero_eq_smul_e0_inv]
    rw [heq]; exact hu₀.continuous.comp (continuous_id.smul continuous_const)
  have hc1 : Continuous (radialSlice u₁) := by
    have heq : radialSlice u₁ = fun r ↦ u₁ (r • EuclideanSpace.single 0 (1 : ℝ)) :=
      funext fun r ↦ by rw [radialSlice_def, single_zero_eq_smul_e0_inv]
    rw [heq]; exact hu₁.comp (continuous_id.smul continuous_const)
  have heq : psiOne u₀ u₁ μ = fun r ↦ r * (radialSlice u₁ r + liouvilleA μ * radialSlice u₀ r) :=
    funext fun r ↦ psiOne_def u₀ u₁ μ r
  rw [heq]; exact continuous_id.mul (hc1.add (continuous_const.mul hc0))

private def invS (μ p : ℝ) (u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) (q : ℝ × ℝ) : ℝ :=
  let lam := liouvilleLambda μ
  (lam * (lam + 1)) / q.1 ^ 2 * liouvillePsi μ u q +
    nonlinearSource μ p (liouvilleW μ u) q.1 q.2

private def invPsiT (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ ψ (Set.Ici (1 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) q (1, 0)

private def invPsiR (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ ψ (Set.Ici (1 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) q (0, 1)

private def invDp (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  invPsiT ψ q + invPsiR ψ q

private def invDm (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  invPsiT ψ q - invPsiR ψ q

private def invH (μ p : ℝ) (u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) (T₀ : ℝ) (q : ℝ × ℝ) : ℝ :=
  let T : ℝ := T₀ + 1
  invDm (liouvillePsi μ u) (T, q.2 + T - q.1) -
    ∫ σ in (0 : ℝ)..(T - q.1), invS μ p u (q.1 + σ, q.2 + σ)

private def invKdp (u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (μ p ε : ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) (q : ℝ × ℝ) : ℝ :=
  ε * (deriv (psiZero u₀) (q.1 + q.2 - 1) + psiOne u₀ u₁ μ (q.1 + q.2 - 1)) +
    ∫ σ in (0 : ℝ)..(q.1 - 1), invS μ p u (1 + σ, q.1 + q.2 - 1 - σ)

private def invPr (u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (μ p ε : ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) (T₀ : ℝ) (q : ℝ × ℝ) : ℝ :=
  (invKdp u₀ u₁ μ p ε u q - invH μ p u T₀ q) / 2

private def invPt (u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (μ p ε : ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) (T₀ : ℝ) (q : ℝ × ℝ) : ℝ :=
  (invKdp u₀ u₁ μ p ε u q + invH μ p u T₀ q) / 2

private lemma invS_continuousOn
    {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ} {μ p ε : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp : 1 < p) (hu : IsEPDSol u₀ u₁ μ p ε u) :
    ContinuousOn (invS μ p u) (Set.Ici (1 : ℝ) ×ˢ Set.univ) := by
  obtain ⟨hw_cont, _, _, _, _, _, hψ⟩ := liouville_forward_core hu
  obtain ⟨hψ_cont, _, _, _, _, _, _⟩ :=
    (isLiouvillePsiSol_def u₀ u₁ μ p ε (liouvilleW μ u) (liouvillePsi μ u)).mp hψ
  let S_dom : Set (ℝ × ℝ) := Set.Ici (1 : ℝ) ×ˢ Set.univ
  have h1 : ContinuousOn
      (fun q : ℝ × ℝ ↦ (liouvilleLambda μ * (liouvilleLambda μ + 1)) / q.1 ^ 2 *
        liouvillePsi μ u q) S_dom :=
    (continuousOn_const.div (continuousOn_fst.pow 2) fun q hq ↦
      pow_ne_zero 2 (by linarith [Set.mem_Ici.mp hq.1])).mul hψ_cont
  have h2 : ContinuousOn (fun q : ℝ × ℝ ↦ nonlinearSource μ p (liouvilleW μ u) q.1 q.2) S_dom := by
    have hw_abs : ContinuousOn (fun q : ℝ × ℝ ↦ liouvilleW μ u (q.1, |q.2|)) S_dom :=
      hw_cont.comp (continuousOn_fst.prodMk (continuous_abs.comp_continuousOn continuousOn_snd))
        fun q hq ↦ ⟨hq.1, trivial⟩
    have hpow_ne : ContinuousOn (fun q : ℝ × ℝ ↦ (q.1 ^ (-nonlinearBeta μ p) : ℝ)) S_dom :=
      continuousOn_fst.rpow_const fun q hq ↦ Or.inl (by linarith [Set.mem_Ici.mp hq.1])
    have hpow_w : ContinuousOn (fun q : ℝ × ℝ ↦ |liouvilleW μ u (q.1, |q.2|)| ^ p) S_dom :=
      (continuous_abs.comp_continuousOn hw_abs).rpow_const (p := p) fun _ _ ↦
        Or.inr (by linarith : 0 ≤ p)
    refine ((continuousOn_snd.mul hpow_ne).mul hpow_w).congr fun q _ ↦
      nonlinearSource_def μ p (liouvilleW μ u) q.1 q.2
  exact (h1.add h2).congr fun q _ ↦ rfl

private lemma invDm_Dp_properties
    {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ} {μ p ε : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀ : ContDiff ℝ 1 u₀) (hu : IsEPDSol u₀ u₁ μ p ε u) :
    let B : Set (ℝ × ℝ) := Set.Ici (1 : ℝ) ×ˢ Set.Ioi (0 : ℝ)
    let ψ := liouvillePsi μ u
    ContinuousOn (invDp ψ) B ∧
      ContinuousOn (invDm ψ) B ∧
      ContinuousOn (invPsiT ψ) B ∧
      ContinuousOn (invPsiR ψ) B ∧
      (∀ q ∈ B, invPsiT ψ q = derivWithin (fun τ ↦ ψ (τ, q.2)) (Set.Ici 1) q.1) ∧
      (∀ q ∈ B, invPsiR ψ q = deriv (fun y ↦ ψ (q.1, y)) q.2) ∧
      (∀ ρ : ℝ, 0 < ρ →
        invDp ψ (1, ρ) = ε * (deriv (psiZero u₀) ρ + psiOne u₀ u₁ μ ρ)) ∧
      (∀ s ρ : ℝ, 1 < s → 0 < ρ →
        HasDerivAt (fun τ ↦ invDm ψ (s + τ, ρ + τ)) (invS μ p u (s, ρ)) 0) ∧
      (∀ s ρ : ℝ, 1 < s → 0 < ρ →
        HasDerivAt (fun τ ↦ invDp ψ (s + τ, ρ - τ)) (invS μ p u (s, ρ)) 0) := by
  obtain ⟨_, _, _, _, _, _, hψ⟩ := liouville_forward_core hu
  obtain ⟨_, hψ_cd, _, _, hψ_pde, hψ_ic0, hψ_ic1⟩ :=
    (isLiouvillePsiSol_def u₀ u₁ μ p ε (liouvilleW μ u) (liouvillePsi μ u)).mp hψ
  let ψ := liouvillePsi μ u
  let U : Set (ℝ × ℝ) := Set.Ioi (1 : ℝ) ×ˢ Set.Ioi (0 : ℝ)
  let B : Set (ℝ × ℝ) := Set.Ici (1 : ℝ) ×ˢ Set.Ioi (0 : ℝ)
  have hU_open : IsOpen U := isOpen_Ioi.prod isOpen_Ioi
  have hB_ud : UniqueDiffOn ℝ B := (uniqueDiffOn_Ici 1).prod (uniqueDiffOn_Ioi 0)
  have hψ_U : ContDiffOn ℝ 2 ψ U := hψ_cd.mono fun ⟨_, _⟩ ⟨hs, hρ⟩ ↦ ⟨hs.le, ne_of_gt hρ⟩
  have hψ_B : ContDiffOn ℝ 2 ψ B := hψ_cd.mono fun ⟨_, _⟩ ⟨hs, hρ⟩ ↦ ⟨hs, ne_of_gt hρ⟩
  have hψt_cont : ContinuousOn (invPsiT ψ) B :=
    (hψ_B.fderivWithin hB_ud (m := 1) (by norm_num)).continuousOn.clm_apply continuousOn_const
  have hψr_cont : ContinuousOn (invPsiR ψ) B :=
    (hψ_B.fderivWithin hB_ud (m := 1) (by norm_num)).continuousOn.clm_apply continuousOn_const
  have hDp_cont : ContinuousOn (invDp ψ) B := hψt_cont.add hψr_cont
  have hDm_cont : ContinuousOn (invDm ψ) B := hψt_cont.sub hψr_cont
  have hψt_eq_U : ∀ q ∈ U, invPsiT ψ q = partialFst ψ q := fun q hq ↦ by
    have hf := ((hψ_U.contDiffAt (hU_open.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt
    have hfw := hf.hasFDerivWithinAt.fderivWithin (hB_ud.uniqueDiffWithinAt ⟨hq.1.le, hq.2⟩)
    dsimp only [invPsiT]; rw [hfw, partialFst_def, hf.hasDerivAt_fst.deriv]
  have hψr_eq_U : ∀ q ∈ U, invPsiR ψ q = partialSnd ψ q := fun q hq ↦ by
    have hf := ((hψ_U.contDiffAt (hU_open.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt
    have hfw := hf.hasFDerivWithinAt.fderivWithin (hB_ud.uniqueDiffWithinAt ⟨hq.1.le, hq.2⟩)
    dsimp only [invPsiR]; rw [hfw, partialSnd_def, hf.hasDerivAt_snd.deriv]
  have hψt_eq_B : ∀ q ∈ B, invPsiT ψ q = derivWithin (fun τ ↦ ψ (τ, q.2)) (Set.Ici 1) q.1 :=
    fun q hq ↦ by
      have hdf := (hψ_B.differentiableOn (by norm_num) q hq).hasFDerivWithinAt
      have hmap : HasDerivWithinAt (fun τ : ℝ ↦ (τ, q.2)) ((1 : ℝ), (0 : ℝ)) (Set.Ici 1) q.1 :=
        (hasDerivWithinAt_id q.1 (Set.Ici 1)).hasFDerivWithinAt.prodMk
          (hasDerivWithinAt_const q.1 (Set.Ici 1) q.2).hasFDerivWithinAt
      exact ((hdf.comp_hasDerivWithinAt q.1 hmap
        (fun τ (hτ : 1 ≤ τ) ↦ (⟨hτ, hq.2⟩ : (τ, q.2) ∈ B))).derivWithin
        (uniqueDiffOn_Ici 1 q.1 hq.1)).symm
  have hψr_eq_B : ∀ q ∈ B, invPsiR ψ q = deriv (fun y ↦ ψ (q.1, y)) q.2 := fun q hq ↦ by
    have hdf := (hψ_B.differentiableOn (by norm_num) q hq).hasFDerivWithinAt
    have hmap : HasDerivWithinAt (fun y : ℝ ↦ (q.1, y)) ((0 : ℝ), (1 : ℝ)) (Set.Ioi 0) q.2 :=
      (hasDerivWithinAt_const q.2 (Set.Ioi 0) q.1).hasFDerivWithinAt.prodMk
        (hasDerivWithinAt_id q.2 (Set.Ioi 0)).hasFDerivWithinAt
    exact ((hdf.comp_hasDerivWithinAt q.2 hmap
      (fun y (hy : 0 < y) ↦ (⟨hq.1, hy⟩ : (q.1, y) ∈ B))).hasDerivAt
      (isOpen_Ioi.mem_nhds hq.2)).deriv.symm
  have hψ_U_fst : ContDiffOn ℝ 1 (partialFst ψ) U := hψ_U.partialFst hU_open
  have hψ_U_snd : ContDiffOn ℝ 1 (partialSnd ψ) U := hψ_U.partialSnd hU_open
  have hDp_U : ContDiffOn ℝ 1 (invDp ψ) U :=
    (hψ_U_fst.add hψ_U_snd).congr fun q hq ↦ by
      dsimp only [invDp]; rw [hψt_eq_U q hq, hψr_eq_U q hq]
  have hDm_U : ContDiffOn ℝ 1 (invDm ψ) U :=
    (hψ_U_fst.sub hψ_U_snd).congr fun q hq ↦ by
      dsimp only [invDm]; rw [hψt_eq_U q hq, hψr_eq_U q hq]
  have hDp_ic : ∀ ρ : ℝ, 0 < ρ →
      invDp ψ (1, ρ) = ε * (deriv (psiZero u₀) ρ + psiOne u₀ u₁ μ ρ) := fun ρ hρ ↦ by
    have h1ρ : (1, ρ) ∈ B := ⟨le_rfl, hρ⟩
    have hψt1 : invPsiT ψ (1, ρ) = ε * psiOne u₀ u₁ μ ρ := by
      rw [hψt_eq_B (1, ρ) h1ρ, hψ_ic1 ρ]
    have hψr1 : invPsiR ψ (1, ρ) = ε * deriv (psiZero u₀) ρ := by
      have hψ0_d : HasDerivAt (fun y ↦ ε * psiZero u₀ y) (ε * deriv (psiZero u₀) ρ) ρ :=
        (((psiZero_contDiff_one_inv hu₀).differentiable one_ne_zero ρ).hasDerivAt).const_mul ε
      rw [hψr_eq_B (1, ρ) h1ρ]
      exact (hψ0_d.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ hψ_ic0 y)).deriv
    dsimp only [invDp]; rw [hψt1, hψr1]; ring
  have hdt2_lemma : ∀ s ρ : ℝ, 1 < s → 0 < ρ →
      partialFst (partialFst ψ) (s, ρ) =
        derivWithin (fun ξ ↦ derivWithin (fun τ ↦ ψ (τ, ρ)) (Set.Ici 1) ξ) (Set.Ici 1) s :=
    fun s ρ hs hρ ↦ by
      have hmem : (s, ρ) ∈ U := ⟨hs, hρ⟩
      have hev1 : (fun ξ ↦ derivWithin (fun τ ↦ ψ (τ, ρ)) (Set.Ici 1) ξ) =ᶠ[𝓝 s]
          fun ξ ↦ partialFst ψ (ξ, ρ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hs] with ξ hξ
        have hf : HasDerivAt (fun τ ↦ ψ (τ, ρ)) (partialFst ψ (ξ, ρ)) ξ := by
          rw [partialFst_def]
          exact (hψ_U.differentiableAt_fst hU_open (by norm_num) (⟨hξ, hρ⟩ : (ξ, ρ) ∈ U)).hasDerivAt
        exact hf.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 1 ξ hξ.le)
      have hd_within : HasDerivAt (fun x ↦ partialFst ψ (x, ρ))
          (deriv (fun x ↦ partialFst ψ (x, ρ)) s) s :=
        (hψ_U_fst.differentiableAt_fst hU_open le_rfl hmem).hasDerivAt
      rw [partialFst_def]
      have hev1' : (fun ξ ↦ derivWithin (fun τ ↦ ψ (τ, ρ)) (Set.Ici 1) ξ) =ᶠ[𝓝[Set.Ici 1] s]
          fun ξ ↦ partialFst ψ (ξ, ρ) := hev1.filter_mono nhdsWithin_le_nhds
      exact ((hd_within.hasDerivWithinAt.congr_of_eventuallyEq hev1'
        (hev1'.self_of_nhdsWithin hs.le)).derivWithin (uniqueDiffOn_Ici 1 s hs.le)).symm
  have hdr2_lemma : ∀ s ρ : ℝ,
      partialSnd (partialSnd ψ) (s, ρ) = deriv (deriv (fun y ↦ ψ (s, y))) ρ := fun s ρ ↦ by
    rw [partialSnd_def]
    exact congrArg (fun f ↦ deriv f ρ) (funext fun y ↦ partialSnd_def ψ (s, y))
  have hDm_char : ∀ s ρ : ℝ, 1 < s → 0 < ρ →
      HasDerivAt (fun τ ↦ invDm ψ (s + τ, ρ + τ)) (invS μ p u (s, ρ)) 0 :=
    fun s ρ hs hρ ↦ by
      have hmem : (s, ρ) ∈ U := ⟨hs, hρ⟩
      have hd := hasDerivAt_comp_curve hU_open hDm_U (by simpa only [add_zero] using hmem)
        ((hasDerivAt_id' 0).const_add s) ((hasDerivAt_id' 0).const_add ρ)
      have heq : EqOn (invDm ψ) (fun q ↦ partialFst ψ q - partialSnd ψ q) U := fun q hq ↦ by
        dsimp only [invDm]; rw [hψt_eq_U q hq, hψr_eq_U q hq]
      have hfst : partialFst (invDm ψ) (s, ρ) =
          partialFst (partialFst ψ) (s, ρ) - partialFst (partialSnd ψ) (s, ρ) := by
        rw [partialFst_congrOn hU_open hmem heq]
        exact partialFst_sub (hψ_U_fst.differentiableAt_fst hU_open le_rfl hmem)
          (hψ_U_snd.differentiableAt_fst hU_open le_rfl hmem)
      have hsnd : partialSnd (invDm ψ) (s, ρ) =
          partialSnd (partialFst ψ) (s, ρ) - partialSnd (partialSnd ψ) (s, ρ) := by
        rw [partialSnd_congrOn hU_open hmem heq]
        exact partialSnd_sub (hψ_U_fst.differentiableAt_snd hU_open le_rfl hmem)
          (hψ_U_snd.differentiableAt_snd hU_open le_rfl hmem)
      have hschwarz := partialFst_partialSnd_eq_partialSnd_partialFst hU_open hψ_U hmem
      have hpde := hψ_pde s ρ hs.le hρ.ne'
      refine hd.congr_deriv ?_
      rw [one_smul, one_smul, add_zero, add_zero, hfst, hsnd, hschwarz,
        hdt2_lemma s ρ hs hρ, hdr2_lemma s ρ]
      dsimp only [invS]; linarith [hpde]
  have hDp_char : ∀ s ρ : ℝ, 1 < s → 0 < ρ →
      HasDerivAt (fun τ ↦ invDp ψ (s + τ, ρ - τ)) (invS μ p u (s, ρ)) 0 :=
    fun s ρ hs hρ ↦ by
      have hmem : (s, ρ) ∈ U := ⟨hs, hρ⟩
      have hd := hasDerivAt_comp_curve hU_open hDp_U
        (by simpa only [add_zero, sub_zero] using hmem)
        ((hasDerivAt_id' 0).const_add s) ((hasDerivAt_id' 0).const_sub ρ)
      have heq : EqOn (invDp ψ) (fun q ↦ partialFst ψ q + partialSnd ψ q) U := fun q hq ↦ by
        dsimp only [invDp]; rw [hψt_eq_U q hq, hψr_eq_U q hq]
      have hfst : partialFst (invDp ψ) (s, ρ) =
          partialFst (partialFst ψ) (s, ρ) + partialFst (partialSnd ψ) (s, ρ) := by
        rw [partialFst_congrOn hU_open hmem heq]
        exact partialFst_add (hψ_U_fst.differentiableAt_fst hU_open le_rfl hmem)
          (hψ_U_snd.differentiableAt_fst hU_open le_rfl hmem)
      have hsnd : partialSnd (invDp ψ) (s, ρ) =
          partialSnd (partialFst ψ) (s, ρ) + partialSnd (partialSnd ψ) (s, ρ) := by
        rw [partialSnd_congrOn hU_open hmem heq]
        exact partialSnd_add (hψ_U_fst.differentiableAt_snd hU_open le_rfl hmem)
          (hψ_U_snd.differentiableAt_snd hU_open le_rfl hmem)
      have hschwarz := partialFst_partialSnd_eq_partialSnd_partialFst hU_open hψ_U hmem
      have hpde := hψ_pde s ρ hs.le hρ.ne'
      refine hd.congr_deriv ?_
      rw [one_smul, smul_eq_mul, add_zero, sub_zero, hfst, hsnd, hschwarz,
        hdt2_lemma s ρ hs hρ, hdr2_lemma s ρ]
      dsimp only [invS]; linarith [hpde]
  exact ⟨hDp_cont, hDm_cont, hψt_cont, hψr_cont, hψt_eq_B, hψr_eq_B, hDp_ic, hDm_char, hDp_char⟩

private lemma invH_properties
    {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ} {μ p ε T₀ : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp : 1 < p) (hu₀ : ContDiff ℝ 1 u₀) (hu : IsEPDSol u₀ u₁ μ p ε u) (hT₀ : 1 < T₀) :
    let Kbox : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) T₀ ×ˢ Set.Icc (0 : ℝ) (1 / 2)
    ContinuousOn (invH μ p u T₀) Kbox ∧
      (∀ q : ℝ × ℝ, 1 < q.1 → q.1 ≤ T₀ → 0 < q.2 →
        invDm (liouvillePsi μ u) q = invH μ p u T₀ q) := by
  obtain ⟨_, hDm_cont, _, _, _, _, _, hDm_char, _⟩ := invDm_Dp_properties hu₀ hu
  have hS_cont := invS_continuousOn hp hu
  let Kbox : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) T₀ ×ˢ Set.Icc (0 : ℝ) (1 / 2)
  have hH_cont : ContinuousOn (invH μ p u T₀) Kbox := by
    have h1 : ContinuousOn
        (fun q : ℝ × ℝ ↦ invDm (liouvillePsi μ u) (T₀ + 1, q.2 + (T₀ + 1) - q.1)) Kbox := by
      refine hDm_cont.comp (continuous_const.prodMk
        ((continuous_snd.add continuous_const).sub continuous_fst)).continuousOn fun q hq ↦ ?_
      change 1 ≤ T₀ + 1 ∧ 0 < q.2 + (T₀ + 1) - q.1
      exact ⟨by linarith, by linarith [hq.1.2, hq.2.1]⟩
    have h2 : ContinuousOn
        (fun q : ℝ × ℝ ↦ ∫ σ in (0 : ℝ)..(T₀ + 1 - q.1), invS μ p u (q.1 + σ, q.2 + σ)) Kbox := by
      have hF : ContinuousOn (fun z : (ℝ × ℝ) × ℝ ↦
          (T₀ + 1 - z.1.1) *
            invS μ p u (z.1.1 + (T₀ + 1 - z.1.1) * z.2, z.1.2 + (T₀ + 1 - z.1.1) * z.2))
          (Kbox ×ˢ Set.Icc (0 : ℝ) 1) := by
        refine (continuous_const.sub (continuous_fst.comp continuous_fst)).continuousOn.mul ?_
        refine hS_cont.comp
          (((continuous_fst.comp continuous_fst).add
              ((continuous_const.sub (continuous_fst.comp continuous_fst)).mul
                continuous_snd)).prodMk
            ((continuous_snd.comp continuous_fst).add
              ((continuous_const.sub (continuous_fst.comp continuous_fst)).mul
                continuous_snd))).continuousOn ?_
        rintro ⟨⟨s, ρ⟩, θ⟩ ⟨⟨hs, _⟩, hθ⟩
        change 1 ≤ s + (T₀ + 1 - s) * θ ∧ True
        have hprod : 0 ≤ (T₀ + 1 - s) * θ := mul_nonneg (by linarith [hs.2]) hθ.1
        exact ⟨by linarith [hs.1], trivial⟩
      refine (continuousOn_unitIntegral (isClosed_Icc.prod isClosed_Icc) hF).congr
        fun ⟨s, ρ⟩ _ ↦ ?_
      have hsub := intervalIntegral.smul_integral_comp_mul_add
        (f := fun σ ↦ invS μ p u (s + σ, ρ + σ)) (a := (0 : ℝ)) (b := 1) (T₀ + 1 - s) 0
      simp only [smul_eq_mul, mul_zero, add_zero, mul_one] at hsub
      rw [← hsub, ← intervalIntegral.integral_const_mul]
    exact (h1.sub h2).congr fun q _ ↦ rfl
  have hDm_eq_H : ∀ q : ℝ × ℝ, 1 < q.1 → q.1 ≤ T₀ → 0 < q.2 →
      invDm (liouvillePsi μ u) q = invH μ p u T₀ q := fun ⟨s, ρ⟩ hs1 hsT hρ0 ↦ by
    dsimp only at hs1 hsT hρ0
    let g : ℝ → ℝ := fun σ ↦ invDm (liouvillePsi μ u) (s + σ, ρ + σ)
    have hderiv : ∀ σ ∈ Set.Ioo (0 : ℝ) (T₀ + 1 - s),
        HasDerivWithinAt g (invS μ p u (s + σ, ρ + σ)) (Set.Ioi σ) σ := fun σ hσ ↦ by
      have hd0 := hDm_char (s + σ) (ρ + σ) (by linarith [hσ.1]) (by linarith [hσ.1])
      have hd_x := hd0.comp_of_eq σ ((hasDerivAt_id' σ).sub_const σ) (by simp)
      have hcomp :
          (fun x ↦ invDm (liouvillePsi μ u) (s + σ + (x - σ), ρ + σ + (x - σ))) = g := by
        ext x; dsimp only [g]; ring_nf
      rw [mul_one] at hd_x
      change HasDerivAt
        (fun x ↦ invDm (liouvillePsi μ u) (s + σ + (x - σ), ρ + σ + (x - σ)))
        (invS μ p u (s + σ, ρ + σ)) σ at hd_x
      rw [hcomp] at hd_x
      exact hd_x.hasDerivWithinAt
    have hcont_g : ContinuousOn g (Set.uIcc 0 (T₀ + 1 - s)) := by
      rw [Set.uIcc_of_le (by linarith)]
      refine hDm_cont.comp ((continuous_const.add continuous_id).prodMk
        (continuous_const.add continuous_id)).continuousOn fun σ hσ ↦ ?_
      change 1 ≤ s + σ ∧ 0 < ρ + σ; exact ⟨by linarith [hσ.1], by linarith [hσ.1]⟩
    have hint_S :
        IntervalIntegrable (fun σ ↦ invS μ p u (s + σ, ρ + σ)) volume 0 (T₀ + 1 - s) := by
      have hc : ContinuousOn (fun σ ↦ invS μ p u (s + σ, ρ + σ)) (Set.Icc 0 (T₀ + 1 - s)) := by
        refine hS_cont.comp ((continuous_const.add continuous_id).prodMk
          (continuous_const.add continuous_id)).continuousOn fun σ hσ ↦ ?_
        change 1 ≤ s + σ ∧ True; exact ⟨by linarith [hσ.1], trivial⟩
      rw [← Set.uIcc_of_le (by linarith : 0 ≤ T₀ + 1 - s)] at hc
      exact hc.intervalIntegrable
    have hmin : min (0 : ℝ) (T₀ + 1 - s) = 0 := min_eq_left (by linarith)
    have hmax : max (0 : ℝ) (T₀ + 1 - s) = T₀ + 1 - s := max_eq_right (by linarith)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont_g
      (by rwa [hmin, hmax]) hint_S
    dsimp only [invH, g] at hftc ⊢
    rw [add_zero, add_zero, show s + (T₀ + 1 - s) = T₀ + 1 by ring,
      show ρ + (T₀ + 1 - s) = ρ + (T₀ + 1) - s by ring] at hftc
    linarith
  exact ⟨hH_cont, hDm_eq_H⟩

private lemma invKdp_properties
    {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ} {μ p ε T₀ : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp : 1 < p) (hu₀ : ContDiff ℝ 1 u₀) (hu₁ : Continuous u₁)
    (hu : IsEPDSol u₀ u₁ μ p ε u) :
    let Kbox : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) T₀ ×ˢ Set.Icc (0 : ℝ) (1 / 2)
    ContinuousOn (invKdp u₀ u₁ μ p ε u) Kbox ∧
      (∀ q : ℝ × ℝ, 1 < q.1 → q.1 ≤ T₀ → 0 < q.2 →
        invDp (liouvillePsi μ u) q = invKdp u₀ u₁ μ p ε u q) := by
  obtain ⟨hDp_cont, _, _, _, _, _, hDp_ic, _, hDp_char⟩ := invDm_Dp_properties hu₀ hu
  have hS_cont := invS_continuousOn hp hu
  let Kbox : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) T₀ ×ˢ Set.Icc (0 : ℝ) (1 / 2)
  have hKdp_cont : ContinuousOn (invKdp u₀ u₁ μ p ε u) Kbox := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ ↦
        ε * (deriv (psiZero u₀) (q.1 + q.2 - 1) + psiOne u₀ u₁ μ (q.1 + q.2 - 1))) Kbox :=
      (continuous_const.mul ((((psiZero_contDiff_one_inv hu₀).continuous_deriv le_rfl).add
        (psiOne_continuous_inv hu₀ hu₁ μ)).comp
        ((continuous_fst.add continuous_snd).sub continuous_const))).continuousOn
    have h2 : ContinuousOn (fun q : ℝ × ℝ ↦
        ∫ σ in (0 : ℝ)..(q.1 - 1), invS μ p u (1 + σ, q.1 + q.2 - 1 - σ)) Kbox := by
      have hF : ContinuousOn (fun z : (ℝ × ℝ) × ℝ ↦
          (z.1.1 - 1) *
            invS μ p u (1 + (z.1.1 - 1) * z.2, z.1.1 + z.1.2 - 1 - (z.1.1 - 1) * z.2))
          (Kbox ×ˢ Set.Icc (0 : ℝ) 1) := by
        refine ((continuous_fst.comp continuous_fst).sub continuous_const).continuousOn.mul ?_
        refine hS_cont.comp
          ((continuous_const.add
              (((continuous_fst.comp continuous_fst).sub continuous_const).mul
                continuous_snd)).prodMk
            ((((continuous_fst.comp continuous_fst).add
                (continuous_snd.comp continuous_fst)).sub continuous_const).sub
              (((continuous_fst.comp continuous_fst).sub continuous_const).mul
                continuous_snd))).continuousOn ?_
        rintro ⟨⟨s, ρ⟩, θ⟩ ⟨⟨hs, _⟩, hθ⟩
        change 1 ≤ 1 + (s - 1) * θ ∧ True
        have hprod : 0 ≤ (s - 1) * θ := mul_nonneg (sub_nonneg.mpr hs.1) hθ.1
        exact ⟨by linarith, trivial⟩
      refine (continuousOn_unitIntegral (isClosed_Icc.prod isClosed_Icc) hF).congr
        fun ⟨s, ρ⟩ _ ↦ ?_
      have hsub := intervalIntegral.smul_integral_comp_mul_add
        (f := fun σ ↦ invS μ p u (1 + σ, s + ρ - 1 - σ)) (a := (0 : ℝ)) (b := 1) (s - 1) 0
      simp only [smul_eq_mul, mul_zero, add_zero, mul_one] at hsub
      rw [← hsub, ← intervalIntegral.integral_const_mul]
    exact (h1.add h2).congr fun q _ ↦ rfl
  have hDp_eq_Kdp : ∀ q : ℝ × ℝ, 1 < q.1 → q.1 ≤ T₀ → 0 < q.2 →
      invDp (liouvillePsi μ u) q = invKdp u₀ u₁ μ p ε u q := fun ⟨s, ρ⟩ hs1 _ hρ0 ↦ by
    dsimp only at hs1 hρ0
    let g : ℝ → ℝ := fun τ ↦ invDp (liouvillePsi μ u) (1 + τ, s + ρ - 1 - τ)
    have hderiv : ∀ τ ∈ Set.Ioo (0 : ℝ) (s - 1),
        HasDerivWithinAt g (invS μ p u (1 + τ, s + ρ - 1 - τ)) (Set.Ioi τ) τ := fun τ hτ ↦ by
      have hd0 := hDp_char (1 + τ) (s + ρ - 1 - τ) (by linarith [hτ.1]) (by linarith [hτ.2])
      have hd_x := hd0.comp_of_eq τ ((hasDerivAt_id' τ).sub_const τ) (by simp)
      have hcomp :
          (fun x ↦ invDp (liouvillePsi μ u) (1 + τ + (x - τ), s + ρ - 1 - τ - (x - τ))) = g := by
        ext x; dsimp only [g]; ring_nf
      rw [mul_one] at hd_x
      change HasDerivAt
        (fun x ↦ invDp (liouvillePsi μ u) (1 + τ + (x - τ), s + ρ - 1 - τ - (x - τ)))
        (invS μ p u (1 + τ, s + ρ - 1 - τ)) τ at hd_x
      rw [hcomp] at hd_x
      exact hd_x.hasDerivWithinAt
    have hcont_g : ContinuousOn g (Set.uIcc 0 (s - 1)) := by
      rw [Set.uIcc_of_le (by linarith)]
      refine hDp_cont.comp ((continuous_const.add continuous_id).prodMk
        (continuous_const.sub continuous_id)).continuousOn fun τ hτ ↦ ?_
      change 1 ≤ 1 + τ ∧ 0 < s + ρ - 1 - τ; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hint_S : IntervalIntegrable
        (fun τ ↦ invS μ p u (1 + τ, s + ρ - 1 - τ)) volume 0 (s - 1) := by
      have hc : ContinuousOn
          (fun τ ↦ invS μ p u (1 + τ, s + ρ - 1 - τ)) (Set.Icc 0 (s - 1)) := by
        refine hS_cont.comp ((continuous_const.add continuous_id).prodMk
          (continuous_const.sub continuous_id)).continuousOn fun τ hτ ↦ ?_
        change 1 ≤ 1 + τ ∧ True; exact ⟨by linarith [hτ.1], trivial⟩
      rw [← Set.uIcc_of_le (by linarith : 0 ≤ s - 1)] at hc
      exact hc.intervalIntegrable
    have hmin : min (0 : ℝ) (s - 1) = 0 := min_eq_left (by linarith)
    have hmax : max (0 : ℝ) (s - 1) = s - 1 := max_eq_right (by linarith)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont_g
      (by rwa [hmin, hmax]) hint_S
    have h0 : g 0 = ε * (deriv (psiZero u₀) (s + ρ - 1) + psiOne u₀ u₁ μ (s + ρ - 1)) := by
      dsimp only [g]; rw [add_zero, sub_zero]; exact hDp_ic (s + ρ - 1) (by linarith)
    have h1 : g (s - 1) = invDp (liouvillePsi μ u) (s, ρ) := by dsimp only [g]; ring_nf
    dsimp only [invKdp]; rw [h0, h1] at hftc; linarith
  exact ⟨hKdp_cont, hDp_eq_Kdp⟩

private lemma eq_at_one_of_continuousOn {f g : ℝ × ℝ → ℝ} {T₀ ρ : ℝ} (hT₀ : 1 < T₀)
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 1 / 2)
    (hf : ContinuousOn f (Set.Icc (1 : ℝ) T₀ ×ˢ Set.Icc (0 : ℝ) (1 / 2)))
    (hg : ContinuousOn g (Set.Ici (1 : ℝ) ×ˢ Set.Ioi (0 : ℝ)))
    (heq : ∀ ξ' : ℝ, 1 < ξ' → ξ' ≤ T₀ → f (ξ', ρ) = g (ξ', ρ)) :
    f (1, ρ) = g (1, ρ) := by
  let Kbox : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) T₀ ×ˢ Set.Icc (0 : ℝ) (1 / 2)
  let B : Set (ℝ × ℝ) := Set.Ici (1 : ℝ) ×ˢ Set.Ioi (0 : ℝ)
  have htenK : Tendsto (fun ξ' : ℝ ↦ (ξ', ρ)) (𝓝[Set.Ioi (1 : ℝ)] 1) (𝓝[Kbox] (1, ρ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioc_mem_nhdsGT hT₀] with x hx
    exact ⟨⟨hx.1.le, hx.2⟩, ⟨hρ0.le, hρ2⟩⟩
  have htenB : Tendsto (fun ξ' : ℝ ↦ (ξ', ρ)) (𝓝[Set.Ioi (1 : ℝ)] 1) (𝓝[B] (1, ρ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
    exact ⟨hx.le, hρ0⟩
  have hev : (fun ξ' ↦ f (ξ', ρ)) =ᶠ[𝓝[Set.Ioi 1] 1] fun ξ' ↦ g (ξ', ρ) := by
    filter_upwards [Ioc_mem_nhdsGT hT₀] with ξ' hξ' using heq ξ' hξ'.1 hξ'.2
  have : (𝓝[Set.Ioi (1 : ℝ)] 1).NeBot := nhdsGT_neBot 1
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hf (1, ρ) ⟨⟨le_rfl, hT₀.le⟩, ⟨hρ0.le, hρ2⟩⟩).tendsto.comp htenK)
    ((hg (1, ρ) ⟨le_rfl, hρ0⟩).tendsto.comp htenB) hev

private lemma invPr_zero_eq_aux
    {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ} {μ p ε T₀ : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} (Pr : ℝ × ℝ → ℝ)
    (hu : IsEPDSol u₀ u₁ μ p ε u)
    (hPr_cont : ContinuousOn Pr (Set.Icc (1 : ℝ) T₀ ×ˢ Set.Icc (0 : ℝ) (1 / 2)))
    (hPr_eq_deriv : ∀ ξ ρ : ℝ, 1 ≤ ξ → ξ ≤ T₀ → 0 < ρ → ρ ≤ 1 / 2 →
      Pr (ξ, ρ) = deriv (fun y ↦ liouvillePsi μ u (ξ, y)) ρ) :
    ∀ ξ : ℝ, 1 ≤ ξ → ξ ≤ T₀ → Pr (ξ, 0) = liouvilleW μ u (ξ, 0) := by
  obtain ⟨hw_cont, _, _, _, _, _, hψ⟩ := liouville_forward_core hu
  obtain ⟨hψ_cont, hψ_cd, hψ_eq, _, _, _, _⟩ :=
    (isLiouvillePsiSol_def u₀ u₁ μ p ε (liouvilleW μ u) (liouvillePsi μ u)).mp hψ
  intro ξ hξ1 hξT
  have hbound : ∀ η : ℝ, 0 < η → |Pr (ξ, 0) - liouvilleW μ u (ξ, 0)| ≤ 2 * η := by
    intro η hη
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousWithinAt_iff.mp
      (hPr_cont (ξ, 0) ⟨⟨hξ1, hξT⟩, ⟨le_rfl, by norm_num⟩⟩) η hη
    have hw_c : ContinuousWithinAt (fun r ↦ liouvilleW μ u (ξ, r)) (Set.Ici 0) 0 := by
      have hten : Tendsto (fun r : ℝ ↦ (ξ, r)) (𝓝[Set.Ici 0] 0)
          (𝓝[Set.Ici (1 : ℝ) ×ˢ Set.univ] (ξ, 0)) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨(continuous_const.prodMk continuous_id).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds, Filter.Eventually.of_forall fun _ ↦ ⟨hξ1, trivial⟩⟩
      exact (hw_cont (ξ, 0) ⟨hξ1, trivial⟩).tendsto.comp hten
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousWithinAt_iff.mp hw_c η hη
    let r := min (1 / 2 : ℝ) (min δ₁ δ₂ / 2)
    have hr0 : 0 < r := lt_min (by norm_num) (half_pos (lt_min hδ₁ hδ₂))
    have hr2 : r ≤ 1 / 2 := min_le_left _ _
    have hr_lt₁ : r < δ₁ := (min_le_right _ _).trans_lt (by linarith [min_le_left δ₁ δ₂])
    have hr_lt₂ : r < δ₂ := (min_le_right _ _).trans_lt (by linarith [min_le_right δ₁ δ₂])
    have hcont_y : ContinuousOn (fun y ↦ liouvillePsi μ u (ξ, y)) (Set.Icc 0 r) :=
      hψ_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ _ ↦ ⟨hξ1, trivial⟩
    have hder_y : ∀ y ∈ Set.Ioo (0 : ℝ) r,
        HasDerivAt (fun z ↦ liouvillePsi μ u (ξ, z)) (Pr (ξ, y)) y := fun y hy ↦ by
      have hcd_y : ContDiffOn ℝ 2 (fun z ↦ liouvillePsi μ u (ξ, z)) (Set.Ioi 0) :=
        hψ_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz ↦ ⟨hξ1, hz.ne'⟩
      have hd := ((hcd_y.contDiffAt (isOpen_Ioi.mem_nhds hy.1)).differentiableAt
        (by norm_num)).hasDerivAt
      rwa [hPr_eq_deriv ξ y hξ1 hξT hy.1 (hy.2.le.trans hr2)]
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun y ↦ liouvillePsi μ u (ξ, y))
      (fun y ↦ Pr (ξ, y)) hr0 hcont_y hder_y
    have hc_eq : Pr (ξ, c) = liouvilleW μ u (ξ, r) := by
      have hψ0 : liouvillePsi μ u (ξ, 0) = 0 := by have h := hψ_eq ξ 0 hξ1; rwa [zero_mul] at h
      rw [hslope, hψ_eq ξ r hξ1, hψ0, sub_zero, sub_zero, mul_div_cancel_left₀ _ hr0.ne']
    have hdist_c : dist (ξ, c) (ξ, 0) < δ₁ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos hc.1,
        max_eq_right hc.1.le]
      exact hc.2.trans hr_lt₁
    have h1 : |Pr (ξ, c) - Pr (ξ, 0)| < η :=
      Real.dist_eq _ _ ▸ hball₁ ⟨⟨hξ1, hξT⟩, ⟨hc.1.le, hc.2.le.trans hr2⟩⟩ hdist_c
    have h2 : |liouvilleW μ u (ξ, r) - liouvilleW μ u (ξ, 0)| < η :=
      Real.dist_eq _ _ ▸ hball₂ hr0.le (by simpa [Real.dist_eq, abs_of_pos hr0] using hr_lt₂)
    rw [hc_eq] at h1
    calc |Pr (ξ, 0) - liouvilleW μ u (ξ, 0)|
        = |(Pr (ξ, 0) - liouvilleW μ u (ξ, r)) +
            (liouvilleW μ u (ξ, r) - liouvilleW μ u (ξ, 0))| := by ring_nf
      _ ≤ |Pr (ξ, 0) - liouvilleW μ u (ξ, r)| +
            |liouvilleW μ u (ξ, r) - liouvilleW μ u (ξ, 0)| := abs_add_le _ _
      _ ≤ 2 * η := by rw [abs_sub_comm (Pr (ξ, 0))]; linarith
  by_contra hne
  have hpos : 0 < |Pr (ξ, 0) - liouvilleW μ u (ξ, 0)| := abs_pos.mpr (sub_ne_zero.mpr hne)
  linarith [hbound (|Pr (ξ, 0) - liouvilleW μ u (ξ, 0)| / 4) (by positivity)]

private lemma invPt_zero_eq_aux
    {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ} {μ p ε T₀ : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} (Pt : ℝ × ℝ → ℝ)
    (hu : IsEPDSol u₀ u₁ μ p ε u) (hT₀ : 1 < T₀)
    (hPt_cont : ContinuousOn Pt (Set.Icc (1 : ℝ) T₀ ×ˢ Set.Icc (0 : ℝ) (1 / 2)))
    (hPt_eq_deriv : ∀ ξ ρ : ℝ, 1 ≤ ξ → ξ ≤ T₀ → 0 < ρ → ρ ≤ 1 / 2 →
      Pt (ξ, ρ) = derivWithin (fun τ ↦ liouvillePsi μ u (τ, ρ)) (Set.Ici 1) ξ) :
    ∀ ξ : ℝ, 1 ≤ ξ → ξ ≤ T₀ → Pt (ξ, 0) = 0 := by
  obtain ⟨_, _, _, _, _, _, hψ⟩ := liouville_forward_core hu
  obtain ⟨hψ_cont, hψ_cd, hψ_eq, _, _, _, _⟩ :=
    (isLiouvillePsiSol_def u₀ u₁ μ p ε (liouvilleW μ u) (liouvillePsi μ u)).mp hψ
  intro ξ hξ1 hξT
  have hbound : ∀ η : ℝ, 0 < η → |Pt (ξ, 0)| ≤ 2 * η := by
    intro η hη
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
      (hPt_cont (ξ, 0) ⟨⟨hξ1, hξT⟩, ⟨le_rfl, by norm_num⟩⟩) η hη
    let a := max (1 : ℝ) (ξ - δ / 2)
    let b := min T₀ (ξ + δ / 2)
    have ha1 : 1 ≤ a := le_max_left _ _
    have haξ : a ≤ ξ := max_le hξ1 (by linarith)
    have hξb : ξ ≤ b := le_min hξT (by linarith)
    have hbT : b ≤ T₀ := min_le_left _ _
    have hab : a < b := by
      rcases eq_or_lt_of_le hξ1 with rfl | h1ξ
      · have : max (1 : ℝ) (1 - δ / 2) = 1 := max_eq_left (by linarith)
        dsimp only [a, b]
        rw [this]; exact lt_min hT₀ (by linarith)
      · exact lt_of_lt_of_le (max_lt h1ξ (by linarith)) hξb
    have hdiff_c : ContinuousWithinAt
        (fun r ↦ (liouvillePsi μ u (b, r) - liouvillePsi μ u (a, r)) / (b - a)) (Set.Ici 0) 0 := by
      have hten : ∀ s : ℝ, 1 ≤ s → Tendsto (fun r : ℝ ↦ (s, r)) (𝓝[Set.Ici 0] 0)
          (𝓝[Set.Ici (1 : ℝ) ×ˢ Set.univ] (s, 0)) := fun s hs ↦ by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨(continuous_const.prodMk continuous_id).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds, Filter.Eventually.of_forall fun _ ↦ ⟨hs, trivial⟩⟩
      exact (((hψ_cont (b, 0) ⟨ha1.trans hab.le, trivial⟩).tendsto.comp
        (hten b (ha1.trans hab.le))).sub
        ((hψ_cont (a, 0) ⟨ha1, trivial⟩).tendsto.comp (hten a ha1))).div_const (b - a)
    have hdiff0 : (liouvillePsi μ u (b, 0) - liouvillePsi μ u (a, 0)) / (b - a) = 0 := by
      have hb0 := hψ_eq b 0 (ha1.trans hab.le)
      have ha0 := hψ_eq a 0 ha1
      rw [zero_mul] at hb0 ha0; rw [hb0, ha0, sub_zero, zero_div]
    obtain ⟨δ', hδ', hball'⟩ := Metric.continuousWithinAt_iff.mp hdiff_c η hη
    let r := min (1 / 2 : ℝ) (min δ δ' / 2)
    have hr0 : 0 < r := lt_min (by norm_num) (half_pos (lt_min hδ hδ'))
    have hr2 : r ≤ 1 / 2 := min_le_left _ _
    have hr_lt : r < δ := (min_le_right _ _).trans_lt (by linarith [min_le_left δ δ'])
    have hr_lt' : r < δ' := (min_le_right _ _).trans_lt (by linarith [min_le_right δ δ'])
    have hcont_s : ContinuousOn (fun τ ↦ liouvillePsi μ u (τ, r)) (Set.Icc a b) :=
      hψ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun τ hτ ↦ ⟨ha1.trans hτ.1, trivial⟩
    have hder_s : ∀ τ ∈ Set.Ioo a b,
        HasDerivAt (fun x ↦ liouvillePsi μ u (x, r)) (Pt (τ, r)) τ := fun τ hτ ↦ by
      have hτ1 : 1 < τ := lt_of_le_of_lt ha1 hτ.1
      have hcd_τ : ContDiffOn ℝ 2 (fun x ↦ liouvillePsi μ u (x, r)) (Set.Ioi 1) :=
        hψ_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun x hx ↦ ⟨hx.le, hr0.ne'⟩
      have hd := ((hcd_τ.contDiffAt (isOpen_Ioi.mem_nhds hτ1)).differentiableAt
        (by norm_num)).hasDerivAt
      have hd_eq : Pt (τ, r) = deriv (fun x ↦ liouvillePsi μ u (x, r)) τ := by
        rw [hPt_eq_deriv τ r hτ1.le (hτ.2.le.trans hbT) hr0 hr2]
        exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 1 τ hτ1.le)
      exact hd_eq ▸ hd
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ liouvillePsi μ u (τ, r))
      (fun τ ↦ Pt (τ, r)) hab hcont_s hder_s
    have hdist_c : dist (c, r) (ξ, 0) < δ := by
      have hca : ξ - δ / 2 < c := lt_of_le_of_lt (le_max_right _ _) hc.1
      have hcb : c < ξ + δ / 2 := lt_of_lt_of_le hc.2 (min_le_right _ _)
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hr0]
      exact max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) hr_lt
    have h1 : |Pt (c, r) - Pt (ξ, 0)| < η :=
      Real.dist_eq _ _ ▸
        hball ⟨⟨ha1.trans hc.1.le, hc.2.le.trans hbT⟩, ⟨hr0.le, hr2⟩⟩ hdist_c
    have h2 : |(liouvillePsi μ u (b, r) - liouvillePsi μ u (a, r)) / (b - a)| < η := by
      have := hball' hr0.le (by simpa [Real.dist_eq, abs_of_pos hr0] using hr_lt')
      rwa [hdiff0, Real.dist_eq, sub_zero] at this
    rw [← hslope] at h2
    calc |Pt (ξ, 0)| = |(Pt (ξ, 0) - Pt (c, r)) + Pt (c, r)| := by ring_nf
      _ ≤ |Pt (ξ, 0) - Pt (c, r)| + |Pt (c, r)| := abs_add_le _ _
      _ ≤ 2 * η := by rw [abs_sub_comm (Pt (ξ, 0))]; linarith
  by_contra hne
  have hpos : 0 < |Pt (ξ, 0)| := abs_pos.mpr hne
  linarith [hbound (|Pt (ξ, 0)| / 4) (by positivity)]

private lemma invPr_Pt_properties
    {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ} {μ p ε T₀ : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp : 1 < p) (hu₀ : ContDiff ℝ 1 u₀) (hu₁ : Continuous u₁)
    (hu : IsEPDSol u₀ u₁ μ p ε u) (hT₀ : 1 < T₀) :
    let Kbox : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) T₀ ×ˢ Set.Icc (0 : ℝ) (1 / 2)
    ContinuousOn (invPr u₀ u₁ μ p ε u T₀) Kbox ∧
      ContinuousOn (invPt u₀ u₁ μ p ε u T₀) Kbox ∧
      (∀ ξ ρ : ℝ, 1 ≤ ξ → ξ ≤ T₀ → 0 < ρ → ρ ≤ 1 / 2 →
        invPr u₀ u₁ μ p ε u T₀ (ξ, ρ) = deriv (fun y ↦ liouvillePsi μ u (ξ, y)) ρ ∧
          invPt u₀ u₁ μ p ε u T₀ (ξ, ρ) =
            derivWithin (fun τ ↦ liouvillePsi μ u (τ, ρ)) (Set.Ici 1) ξ) ∧
      (∀ ξ : ℝ, 1 ≤ ξ → ξ ≤ T₀ →
        invPr u₀ u₁ μ p ε u T₀ (ξ, 0) = liouvilleW μ u (ξ, 0) ∧
          invPt u₀ u₁ μ p ε u T₀ (ξ, 0) = 0) := by
  obtain ⟨_, _, hψt_cont, hψr_cont, hψt_eq_B, hψr_eq_B, _, _, _⟩ :=
    invDm_Dp_properties hu₀ hu
  obtain ⟨hH_cont, hDm_eq_H⟩ := invH_properties hp hu₀ hu hT₀
  obtain ⟨hKdp_cont, hDp_eq_Kdp⟩ := invKdp_properties (T₀ := T₀) hp hu₀ hu₁ hu
  let Kbox : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) T₀ ×ˢ Set.Icc (0 : ℝ) (1 / 2)
  have hPr_cont : ContinuousOn (invPr u₀ u₁ μ p ε u T₀) Kbox :=
    ((hKdp_cont.sub hH_cont).div_const 2).congr fun _ _ ↦ rfl
  have hPt_cont : ContinuousOn (invPt u₀ u₁ μ p ε u T₀) Kbox :=
    ((hKdp_cont.add hH_cont).div_const 2).congr fun _ _ ↦ rfl
  have h_eq : ∀ ξ ρ : ℝ, 1 ≤ ξ → ξ ≤ T₀ → 0 < ρ → ρ ≤ 1 / 2 →
      invPr u₀ u₁ μ p ε u T₀ (ξ, ρ) = deriv (fun y ↦ liouvillePsi μ u (ξ, y)) ρ ∧
        invPt u₀ u₁ μ p ε u T₀ (ξ, ρ) =
          derivWithin (fun τ ↦ liouvillePsi μ u (τ, ρ)) (Set.Ici 1) ξ :=
    fun ξ ρ hξ1 hξT hρ0 hρ2 ↦ by
      have h_gt_r : ∀ ξ' : ℝ, 1 < ξ' → ξ' ≤ T₀ →
          invPr u₀ u₁ μ p ε u T₀ (ξ', ρ) = invPsiR (liouvillePsi μ u) (ξ', ρ) :=
        fun ξ' hξ1' hξT' ↦ by
          have hdp := hDp_eq_Kdp (ξ', ρ) hξ1' hξT' hρ0
          have hdm := hDm_eq_H (ξ', ρ) hξ1' hξT' hρ0
          dsimp only [invPr, invDp, invDm] at hdp hdm ⊢; linarith
      have h_gt_t : ∀ ξ' : ℝ, 1 < ξ' → ξ' ≤ T₀ →
          invPt u₀ u₁ μ p ε u T₀ (ξ', ρ) = invPsiT (liouvillePsi μ u) (ξ', ρ) :=
        fun ξ' hξ1' hξT' ↦ by
          have hdp := hDp_eq_Kdp (ξ', ρ) hξ1' hξT' hρ0
          have hdm := hDm_eq_H (ξ', ρ) hξ1' hξT' hρ0
          dsimp only [invPt, invDp, invDm] at hdp hdm ⊢; linarith
      have hPr_val : invPr u₀ u₁ μ p ε u T₀ (ξ, ρ) = invPsiR (liouvillePsi μ u) (ξ, ρ) := by
        rcases eq_or_lt_of_le hξ1 with rfl | hξ1_lt
        · exact eq_at_one_of_continuousOn hT₀ hρ0 hρ2 hPr_cont hψr_cont h_gt_r
        · exact h_gt_r ξ hξ1_lt hξT
      have hPt_val : invPt u₀ u₁ μ p ε u T₀ (ξ, ρ) = invPsiT (liouvillePsi μ u) (ξ, ρ) := by
        rcases eq_or_lt_of_le hξ1 with rfl | hξ1_lt
        · exact eq_at_one_of_continuousOn hT₀ hρ0 hρ2 hPt_cont hψt_cont h_gt_t
        · exact h_gt_t ξ hξ1_lt hξT
      exact ⟨hPr_val.trans (hψr_eq_B (ξ, ρ) ⟨hξ1, hρ0⟩),
        hPt_val.trans (hψt_eq_B (ξ, ρ) ⟨hξ1, hρ0⟩)⟩
  have hPr0 := invPr_zero_eq_aux (invPr u₀ u₁ μ p ε u T₀) hu hPr_cont
    (fun ξ ρ h1 h2 h3 h4 ↦ (h_eq ξ ρ h1 h2 h3 h4).1)
  have hPt0 := invPt_zero_eq_aux (invPt u₀ u₁ μ p ε u T₀) hu hT₀ hPt_cont
    (fun ξ ρ h1 h2 h3 h4 ↦ (h_eq ξ ρ h1 h2 h3 h4).2)
  exact ⟨hPr_cont, hPt_cont, h_eq, fun ξ h1 h2 ↦ ⟨hPr0 ξ h1 h2, hPt0 ξ h1 h2⟩⟩

private def invGlobalPt (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  if q.2 = 0 then 0 else derivWithin (fun τ ↦ ψ (τ, q.2)) (Set.Ici 1) q.1

private def invGlobalPr (w ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  if q.2 = 0 then w q else deriv (fun y ↦ ψ (q.1, y)) q.2

private def invDψ (w ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  invGlobalPt ψ q • ContinuousLinearMap.fst ℝ ℝ ℝ +
    invGlobalPr w ψ q • ContinuousLinearMap.snd ℝ ℝ ℝ

private lemma rbox_mem_nhdsWithin_Ici_univ {s₀ T₀ : ℝ} (hT : s₀ < T₀) :
    (Set.Icc (1 : ℝ) T₀ ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) ∈
      𝓝[Set.Ici (1 : ℝ) ×ˢ Set.univ] ((s₀, 0) : ℝ × ℝ) := by
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨Set.Iio T₀ ×ˢ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
    (isOpen_Iio.prod isOpen_Ioo).mem_nhds ⟨hT, by norm_num, by norm_num⟩,
    fun ⟨_, _⟩ ⟨⟨hs, hr⟩, hsΩ, _⟩ ↦ ⟨⟨hsΩ, hs.le⟩, ⟨hr.1.le, hr.2.le⟩⟩⟩

private lemma omega0_mem_nhdsWithin_Ici_univ {q : ℝ × ℝ} (hq : q.2 ≠ 0) :
    (Set.Ici (1 : ℝ) ×ˢ ({(0 : ℝ)}ᶜ)) ∈ 𝓝[Set.Ici (1 : ℝ) ×ˢ Set.univ] q := by
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨Set.univ ×ˢ ({(0 : ℝ)}ᶜ),
    (isOpen_univ.prod isOpen_compl_singleton).mem_nhds ⟨trivial, hq⟩,
    fun _ ⟨hz1, hz2⟩ ↦ ⟨hz2.1, hz1.2⟩⟩

private lemma invGlobal_continuousOn
    {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ} {μ p ε : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp : 1 < p) (hu₀ : ContDiff ℝ 1 u₀) (hu₁ : Continuous u₁)
    (hu : IsEPDSol u₀ u₁ μ p ε u) :
    let Ω : Set (ℝ × ℝ) := Set.Ici (1 : ℝ) ×ˢ Set.univ
    ContinuousOn (invGlobalPt (liouvillePsi μ u)) Ω ∧
      ContinuousOn (invGlobalPr (liouvilleW μ u) (liouvillePsi μ u)) Ω ∧
      ContinuousOn (invDψ (liouvilleW μ u) (liouvillePsi μ u)) Ω ∧
      (∀ q ∈ Set.Ici (1 : ℝ) ×ˢ ({(0 : ℝ)}ᶜ),
        fderivWithin ℝ (liouvillePsi μ u) (Set.Ici (1 : ℝ) ×ˢ ({(0 : ℝ)}ᶜ)) q =
          invDψ (liouvilleW μ u) (liouvillePsi μ u) q) := by
  obtain ⟨_, _, _, _, _, _, hψ⟩ := liouville_forward_core hu
  obtain ⟨_, hψ_cd, _, hψ_odd, _, _, _⟩ :=
    (isLiouvillePsiSol_def u₀ u₁ μ p ε (liouvilleW μ u) (liouvillePsi μ u)).mp hψ
  let Ω : Set (ℝ × ℝ) := Set.Ici (1 : ℝ) ×ˢ Set.univ
  let Ω₀ : Set (ℝ × ℝ) := Set.Ici (1 : ℝ) ×ˢ ({(0 : ℝ)}ᶜ)
  have hΩ₀_ud : UniqueDiffOn ℝ Ω₀ := (uniqueDiffOn_Ici 1).prod isOpen_compl_singleton.uniqueDiffOn
  have hfd_cont : ContinuousOn (fderivWithin ℝ (liouvillePsi μ u) Ω₀) Ω₀ :=
    (hψ_cd.fderivWithin hΩ₀_ud (m := 1) (by norm_num)).continuousOn
  have hfd_eq : ∀ q ∈ Ω₀,
      fderivWithin ℝ (liouvillePsi μ u) Ω₀ q =
        invDψ (liouvilleW μ u) (liouvillePsi μ u) q := fun q hq ↦ by
    have hdf := (hψ_cd.differentiableOn (by norm_num) q hq).hasFDerivWithinAt
    have hmap_t : HasDerivWithinAt (fun τ : ℝ ↦ (τ, q.2)) ((1 : ℝ), (0 : ℝ)) (Set.Ici 1) q.1 :=
      (hasDerivWithinAt_id q.1 (Set.Ici 1)).hasFDerivWithinAt.prodMk
        (hasDerivWithinAt_const q.1 (Set.Ici 1) q.2).hasFDerivWithinAt
    have hdt := hdf.comp_hasDerivWithinAt q.1 hmap_t
      (fun τ (hτ : 1 ≤ τ) ↦ (⟨hτ, hq.2⟩ : (τ, q.2) ∈ Ω₀))
    have hmap_r : HasDerivWithinAt (fun y : ℝ ↦ (q.1, y)) ((0 : ℝ), (1 : ℝ)) ({(0 : ℝ)}ᶜ) q.2 :=
      (hasDerivWithinAt_const q.2 ({(0 : ℝ)}ᶜ) q.1).hasFDerivWithinAt.prodMk
        (hasDerivWithinAt_id q.2 ({(0 : ℝ)}ᶜ)).hasFDerivWithinAt
    have hdr := (hdf.comp_hasDerivWithinAt q.2 hmap_r
      (fun y (hy : y ≠ 0) ↦ (⟨hq.1, hy⟩ : (q.1, y) ∈ Ω₀))).hasDerivAt
      (isOpen_compl_singleton.mem_nhds hq.2)
    have hq2 : q.2 ≠ 0 := hq.2
    have h1 : fderivWithin ℝ (liouvillePsi μ u) Ω₀ q (1, 0) =
        invGlobalPt (liouvillePsi μ u) q := by
      simp only [invGlobalPt, hq2, ↓reduceIte]
      exact (hdt.derivWithin (uniqueDiffOn_Ici 1 q.1 hq.1)).symm
    have h2 : fderivWithin ℝ (liouvillePsi μ u) Ω₀ q (0, 1) =
        invGlobalPr (liouvilleW μ u) (liouvillePsi μ u) q := by
      simp only [invGlobalPr, hq2, ↓reduceIte]
      exact hdr.deriv.symm
    apply ContinuousLinearMap.ext; intro v
    have hv : v = (v.1 • ((1 : ℝ), (0 : ℝ))) + (v.2 • ((0 : ℝ), (1 : ℝ))) := by
      ext <;> simp
    conv_lhs => rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h1, h2]
    dsimp only [invDψ]; simp [add_apply, smul_apply]; ring
  have hPt_off : ∀ q ∈ Ω₀, ContinuousWithinAt (invGlobalPt (liouvillePsi μ u)) Ω q := fun q hq ↦ by
    have hcont₀ : ContinuousWithinAt (invGlobalPt (liouvillePsi μ u)) Ω₀ q := by
      refine ((hfd_cont.clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).continuousWithinAt
        hq).congr (fun z hz ↦ ?_) ?_
      · rw [hfd_eq z hz]; dsimp only [invDψ]; simp
      · rw [hfd_eq q hq]; dsimp only [invDψ]; simp
    exact hcont₀.mono_of_mem_nhdsWithin (omega0_mem_nhdsWithin_Ici_univ hq.2)
  have hPr_off : ∀ q ∈ Ω₀,
      ContinuousWithinAt (invGlobalPr (liouvilleW μ u) (liouvillePsi μ u)) Ω q := fun q hq ↦ by
    have hcont₀ : ContinuousWithinAt (invGlobalPr (liouvilleW μ u) (liouvillePsi μ u)) Ω₀ q := by
      refine ((hfd_cont.clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).continuousWithinAt
        hq).congr (fun z hz ↦ ?_) ?_
      · rw [hfd_eq z hz]; dsimp only [invDψ]; simp
      · rw [hfd_eq q hq]; dsimp only [invDψ]; simp
    exact hcont₀.mono_of_mem_nhdsWithin (omega0_mem_nhdsWithin_Ici_univ hq.2)
  have hPt_zero : ∀ s₀ : ℝ, 1 ≤ s₀ →
      ContinuousWithinAt (invGlobalPt (liouvillePsi μ u)) Ω (s₀, 0) :=
    fun s₀ hs₀ ↦ by
      let T₀ := s₀ + 1
      obtain ⟨_, hPt_cont, h_eq, h_zero⟩ := invPr_Pt_properties hp hu₀ hu₁ hu (by linarith : 1 < T₀)
      let Rbox : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) T₀ ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)
      let Rneg : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) T₀ ×ˢ Set.Icc (-1 / 2 : ℝ) 0
      let Rpos : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) T₀ ×ˢ Set.Icc (0 : ℝ) (1 / 2)
      have hR_neg : ContinuousOn (invGlobalPt (liouvillePsi μ u)) Rneg := by
        have hbase : ContinuousOn (fun q : ℝ × ℝ ↦ -invPt u₀ u₁ μ p ε u T₀ (q.1, -q.2)) Rneg :=
          (hPt_cont.comp (continuous_fst.prodMk continuous_snd.neg).continuousOn (s := Rneg)
            fun q hq ↦ ⟨hq.1, ⟨by change 0 ≤ -q.2; linarith [hq.2.2],
              by change -q.2 ≤ 1 / 2; linarith [hq.2.1]⟩⟩).neg
        refine hbase.congr fun ⟨s, r⟩ ⟨hs, hr⟩ ↦ ?_
        rcases eq_or_lt_of_le hr.2 with rfl | hr_neg
        · simp only [invGlobalPt, ↓reduceIte, neg_zero, (h_zero s hs.1 hs.2).2]
        · have hr_ne : r ≠ 0 := hr_neg.ne
          have hpos_r : 0 < -r := neg_pos.mpr hr_neg
          have hderiv_odd : derivWithin (fun τ ↦ liouvillePsi μ u (τ, r)) (Set.Ici 1) s =
              -derivWithin (fun τ ↦ liouvillePsi μ u (τ, -r)) (Set.Ici 1) s := by
            have hud := uniqueDiffOn_Ici (1 : ℝ)
            have hcd : ContDiffOn ℝ 2 (fun τ ↦ liouvillePsi μ u (τ, -r)) (Set.Ici 1) :=
              hψ_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn
                fun τ hτ ↦ ⟨hτ, hpos_r.ne'⟩
            have hd := (hcd.differentiableOn (by norm_num) s hs.1).hasDerivWithinAt.neg
            exact (hd.congr
              (fun τ hτ ↦ by dsimp only [Pi.neg_apply]; rw [hψ_odd τ r hτ, neg_neg])
              (by dsimp only [Pi.neg_apply]; rw [hψ_odd s r hs.1, neg_neg])).derivWithin
              (hud s hs.1)
          simp only [invGlobalPt, hr_ne, ↓reduceIte]
          rw [hderiv_odd, (h_eq s (-r) hs.1 hs.2 hpos_r (by linarith [hr.1])).2]
      have hR_pos : ContinuousOn (invGlobalPt (liouvillePsi μ u)) Rpos := by
        refine hPt_cont.congr fun ⟨s, r⟩ ⟨hs, hr⟩ ↦ ?_
        rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
        · simp only [invGlobalPt, ↓reduceIte, (h_zero s hs.1 hs.2).2]
        · simp only [invGlobalPt, hr_pos.ne', ↓reduceIte,
            (h_eq s r hs.1 hs.2 hr_pos hr.2).2]
      have hR_union : Rneg ∪ Rpos = Rbox := by
        ext ⟨s, r⟩
        simp only [Rneg, Rpos, Rbox, Set.mem_union, Set.mem_prod, Set.mem_Icc]
        constructor
        · rintro (⟨hs, hr1, hr2⟩ | ⟨hs, hr1, hr2⟩) <;> exact ⟨hs, ⟨by linarith, by linarith⟩⟩
        · rintro ⟨hs, hr1, hr2⟩
          rcases le_total r 0 with hr | hr
          · exact Or.inl ⟨hs, hr1, hr⟩
          · exact Or.inr ⟨hs, hr, hr2⟩
      have hR_cont : ContinuousOn (invGlobalPt (liouvillePsi μ u)) Rbox := by
        rw [← hR_union]
        exact hR_neg.union_of_isClosed hR_pos (isClosed_Icc.prod isClosed_Icc)
          (isClosed_Icc.prod isClosed_Icc)
      exact (hR_cont.continuousWithinAt ⟨⟨hs₀, by dsimp only [T₀]; linarith⟩,
        ⟨by norm_num, by norm_num⟩⟩).mono_of_mem_nhdsWithin
        (rbox_mem_nhdsWithin_Ici_univ (by dsimp only [T₀]; linarith))
  have hPr_zero : ∀ s₀ : ℝ, 1 ≤ s₀ →
      ContinuousWithinAt (invGlobalPr (liouvilleW μ u) (liouvillePsi μ u)) Ω (s₀, 0) :=
    fun s₀ hs₀ ↦ by
      let T₀ := s₀ + 1
      obtain ⟨hPr_cont, _, h_eq, h_zero⟩ := invPr_Pt_properties hp hu₀ hu₁ hu (by linarith : 1 < T₀)
      let Rbox : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) T₀ ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)
      have hR_cont : ContinuousOn (invGlobalPr (liouvilleW μ u) (liouvillePsi μ u)) Rbox := by
        have hbase : ContinuousOn (fun q : ℝ × ℝ ↦ invPr u₀ u₁ μ p ε u T₀ (q.1, |q.2|)) Rbox :=
          hPr_cont.comp (continuous_fst.prodMk (continuous_abs.comp continuous_snd)).continuousOn
            fun q ⟨hs, hr1, hr2⟩ ↦ ⟨hs, ⟨abs_nonneg _, abs_le.mpr
              ⟨by change -1 / 2 ≤ q.2 at hr1; linarith,
                by change q.2 ≤ 1 / 2 at hr2; linarith⟩⟩⟩
        refine hbase.congr fun ⟨s, r⟩ ⟨hs, hr⟩ ↦ ?_
        rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
        · have hpos_r : 0 < -r := neg_pos.mpr hr_neg
          have hslice_cd : ContDiffOn ℝ 2 (fun z ↦ liouvillePsi μ u (s, z)) ({(0 : ℝ)}ᶜ) :=
            hψ_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz ↦ ⟨hs.1, hz⟩
          have hd_pos := ((hslice_cd.contDiffAt
            (isOpen_compl_singleton.mem_nhds hpos_r.ne')).differentiableAt
            (by norm_num)).hasDerivAt
          have hd_neg : HasDerivAt (fun z ↦ liouvillePsi μ u (s, z))
              (-(deriv (fun z ↦ liouvillePsi μ u (s, z)) (-r) * -1)) r :=
            ((hd_pos.comp r (hasDerivAt_neg r)).neg).congr_of_eventuallyEq
              (Eventually.of_forall fun z ↦ by
                simp only [Function.comp_apply, Pi.neg_apply, hψ_odd s z hs.1, neg_neg])
          have hderiv_even : deriv (fun z ↦ liouvillePsi μ u (s, z)) r =
              deriv (fun z ↦ liouvillePsi μ u (s, z)) (-r) := by
            simpa using hd_neg.deriv
          simp only [invGlobalPr, hr_neg.ne, ↓reduceIte]
          rw [hderiv_even, abs_of_neg hr_neg,
            (h_eq s (-r) hs.1 hs.2 hpos_r (by linarith [hr.1])).1]
        · simp only [invGlobalPr, ↓reduceIte, abs_zero, (h_zero s hs.1 hs.2).1]
        · simp only [invGlobalPr, hr_pos.ne', ↓reduceIte, abs_of_pos hr_pos,
            (h_eq s r hs.1 hs.2 hr_pos hr.2).1]
      exact (hR_cont.continuousWithinAt ⟨⟨hs₀, by dsimp only [T₀]; linarith⟩,
        ⟨by norm_num, by norm_num⟩⟩).mono_of_mem_nhdsWithin
        (rbox_mem_nhdsWithin_Ici_univ (by dsimp only [T₀]; linarith))
  have hPt_cont : ContinuousOn (invGlobalPt (liouvillePsi μ u)) Ω := fun ⟨s, r⟩ ⟨hs, _⟩ ↦ by
    by_cases hr : r = 0
    · subst hr; exact hPt_zero s hs
    · exact hPt_off (s, r) ⟨hs, hr⟩
  have hPr_cont : ContinuousOn (invGlobalPr (liouvilleW μ u) (liouvillePsi μ u)) Ω :=
    fun ⟨s, r⟩ ⟨hs, _⟩ ↦ by
      by_cases hr : r = 0
      · subst hr; exact hPr_zero s hs
      · exact hPr_off (s, r) ⟨hs, hr⟩
  have hDψ_cont : ContinuousOn (invDψ (liouvilleW μ u) (liouvillePsi μ u)) Ω :=
    (hPt_cont.smul continuousOn_const).add (hPr_cont.smul continuousOn_const)
  exact ⟨hPt_cont, hPr_cont, hDψ_cont, hfd_eq⟩

/-- Global `C¹` regularity of `liouvillePsi μ u` across `r = 0` on all of `[1, ∞) × ℝ` for any
classical solution `IsEPDSol` with `p > 1`, `u₀ ∈ C¹(ℝ³)`, and `u₁ ∈ C(ℝ³)`. -/
theorem liouvillePsi_contDiffOn_one_of_isEPDSol
    {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ} {μ p ε : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp : 1 < p) (hu₀ : ContDiff ℝ 1 u₀) (hu₁ : Continuous u₁)
    (hu : IsEPDSol u₀ u₁ μ p ε u) :
    ContDiffOn ℝ 1 (liouvillePsi μ u) (Set.Ici (1 : ℝ) ×ˢ Set.univ) := by
  obtain ⟨_, _, _, _, _, _, hψ⟩ := liouville_forward_core hu
  obtain ⟨hψ_cont, hψ_cd, hψ_eq, _, _, _, _⟩ :=
    (isLiouvillePsiSol_def u₀ u₁ μ p ε (liouvilleW μ u) (liouvillePsi μ u)).mp hψ
  obtain ⟨hPt_cont, _, hDψ_cont, hfd_eq⟩ := invGlobal_continuousOn hp hu₀ hu₁ hu
  let Ω : Set (ℝ × ℝ) := Set.Ici (1 : ℝ) ×ˢ Set.univ
  let Ω₀ : Set (ℝ × ℝ) := Set.Ici (1 : ℝ) ×ˢ ({(0 : ℝ)}ᶜ)
  have hΩ_ud : UniqueDiffOn ℝ Ω := (uniqueDiffOn_Ici 1).prod uniqueDiffOn_univ
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hΩ_ud]
  refine ⟨fun h ↦ by simp at h, invDψ (liouvilleW μ u) (liouvillePsi μ u),
    contDiffOn_zero.mpr hDψ_cont, fun ⟨s₀, r₀⟩ hq ↦ ?_⟩
  by_cases hr₀ : r₀ = 0
  · subst hr₀
    have hs₀ : 1 ≤ s₀ := hq.1
    have hvert_o := hasDerivAt_iff_isLittleO.mp (hasDerivAt_liouvillePsi_snd_zero hu hs₀)
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.mp
      ((Asymptotics.isLittleO_iff.mp hvert_o) (half_pos hc))
    have hPt0 : ContinuousWithinAt (invGlobalPt (liouvillePsi μ u)) Ω (s₀, 0) :=
      hPt_cont (s₀, 0) ⟨hs₀, trivial⟩
    have hPt_val0 : invGlobalPt (liouvillePsi μ u) (s₀, 0) = 0 := by simp [invGlobalPt]
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousWithinAt_iff.mp hPt0 (c / 2) (half_pos hc)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (s₀, 0) (lt_min hδ₁ hδ₂)),
      self_mem_nhdsWithin] with ⟨s, r⟩ hdist hmem
    have hs : 1 ≤ s := hmem.1
    have hnorm_lt : ‖(s, r) - (s₀, (0 : ℝ))‖ < min δ₁ δ₂ := by
      rw [← dist_eq_norm]; exact Metric.mem_ball.mp hdist
    have hr_lt₁ : |r| < δ₁ := by
      calc |r| ≤ ‖(s, r) - (s₀, (0 : ℝ))‖ := by simp
        _ < min δ₁ δ₂ := hnorm_lt
        _ ≤ δ₁ := min_le_left _ _
    have hterm2 : |liouvillePsi μ u (s₀, r) - liouvillePsi μ u (s₀, 0) -
        liouvilleW μ u (s₀, 0) * r| ≤ c / 2 * |r| := by
      have hb := hball₁ (Metric.mem_ball.mpr (by simpa [Real.dist_eq] using hr_lt₁))
      simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm] using hb
    have hterm1 : |liouvillePsi μ u (s, r) - liouvillePsi μ u (s₀, r)| ≤ c / 2 * |s - s₀| := by
      by_cases hr : r = 0
      · subst hr
        have hs0 : liouvillePsi μ u (s, 0) = 0 := by have h := hψ_eq s 0 hs; rwa [zero_mul] at h
        have hs₀0 : liouvillePsi μ u (s₀, 0) = 0 := by
          have h := hψ_eq s₀ 0 hs₀; rwa [zero_mul] at h
        rw [hs0, hs₀0, sub_self, abs_zero]
        positivity
      · by_cases hss₀ : s = s₀
        · subst hss₀; simp
        · let a := min s₀ s
          let b := max s₀ s
          have ha1 : 1 ≤ a := le_min hs₀ hs
          have hab : a < b := lt_of_le_of_ne min_le_max fun h ↦
            hss₀ (by linarith [min_le_left s₀ s, min_le_right s₀ s,
              le_max_left s₀ s, le_max_right s₀ s])
          have hcont_s : ContinuousOn (fun τ ↦ liouvillePsi μ u (τ, r)) (Set.Icc a b) :=
            hψ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
              fun τ hτ ↦ ⟨ha1.trans hτ.1, trivial⟩
          have hder_s : ∀ τ ∈ Set.Ioo a b,
              HasDerivAt (fun x ↦ liouvillePsi μ u (x, r))
                (invGlobalPt (liouvillePsi μ u) (τ, r)) τ := fun τ hτ ↦ by
            have hτ1 : 1 < τ := lt_of_le_of_lt ha1 hτ.1
            have hcd_τ : ContDiffOn ℝ 2 (fun x ↦ liouvillePsi μ u (x, r)) (Set.Ioi 1) :=
              hψ_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn
                fun x hx ↦ ⟨hx.le, hr⟩
            have hd := ((hcd_τ.contDiffAt (isOpen_Ioi.mem_nhds hτ1)).differentiableAt
              (by norm_num)).hasDerivAt
            have hd_eq : invGlobalPt (liouvillePsi μ u) (τ, r) =
                deriv (fun x ↦ liouvillePsi μ u (x, r)) τ := by
              simp only [invGlobalPt, hr, ↓reduceIte]
              exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 1 τ hτ1.le)
            exact hd_eq ▸ hd
          obtain ⟨τ, hτ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x ↦ liouvillePsi μ u (x, r))
            (fun x ↦ invGlobalPt (liouvillePsi μ u) (x, r)) hab hcont_s hder_s
          have hτ_dist : dist (τ, r) (s₀, 0) < δ₂ := by
            have hτ_abs : |τ - s₀| < |s - s₀| := by
              rcases le_total s₀ s with hle | hle
              · have ha' : a = s₀ := min_eq_left hle
                have hb' : b = s := max_eq_right hle
                rw [ha', hb'] at hτ
                rw [abs_of_pos (sub_pos.mpr hτ.1), abs_of_pos (sub_pos.mpr (hτ.1.trans hτ.2))]
                linarith [hτ.2]
              · have ha' : a = s := min_eq_right hle
                have hb' : b = s₀ := max_eq_left hle
                rw [ha', hb'] at hτ
                rw [abs_of_neg (sub_neg.mpr hτ.2), abs_of_neg (sub_neg.mpr (hτ.1.trans hτ.2))]
                linarith [hτ.1]
            have h1 : |τ - s₀| < δ₂ := hτ_abs.trans
              ((by simp : |s - s₀| ≤ ‖(s, r) - (s₀, (0 : ℝ))‖).trans_lt
                (hnorm_lt.trans_le (min_le_right _ _)))
            have h2 : |r| < δ₂ := (by simp : |r| ≤ ‖(s, r) - (s₀, (0 : ℝ))‖).trans_lt
              (hnorm_lt.trans_le (min_le_right _ _))
            rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
            exact max_lt h1 h2
          have hPt_le : |invGlobalPt (liouvillePsi μ u) (τ, r)| ≤ c / 2 := by
            have hmemτ : (τ, r) ∈ Ω := ⟨ha1.trans hτ.1.le, trivial⟩
            have hb := hball₂ hmemτ hτ_dist
            rw [hPt_val0, Real.dist_eq, sub_zero] at hb
            exact hb.le
          have hdiff_eq : |liouvillePsi μ u (s, r) - liouvillePsi μ u (s₀, r)| =
              |invGlobalPt (liouvillePsi μ u) (τ, r)| * |s - s₀| := by
            have hba : |liouvillePsi μ u (b, r) - liouvillePsi μ u (a, r)| =
                |invGlobalPt (liouvillePsi μ u) (τ, r)| * |b - a| := by
              rw [hslope, abs_div, div_mul_cancel₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr hab.ne'))]
            rcases le_total s₀ s with hle | hle
            · simpa [a, b, min_eq_left hle, max_eq_right hle] using hba
            · rw [abs_sub_comm (liouvillePsi μ u (s, r)), abs_sub_comm s s₀]
              simpa [a, b, min_eq_right hle, max_eq_left hle] using hba
          rw [hdiff_eq]
          exact mul_le_mul_of_nonneg_right hPt_le (abs_nonneg _)
    have hD_apply : invDψ (liouvilleW μ u) (liouvillePsi μ u) (s₀, 0) ((s, r) - (s₀, 0)) =
        liouvilleW μ u (s₀, 0) * r := by
      simp [invDψ, invGlobalPt, invGlobalPr]
    have hs_le : |s - s₀| ≤ ‖(s, r) - (s₀, (0 : ℝ))‖ := by simp
    have hr_le : |r| ≤ ‖(s, r) - (s₀, (0 : ℝ))‖ := by simp
    rw [Real.norm_eq_abs, hD_apply]
    calc |liouvillePsi μ u (s, r) - liouvillePsi μ u (s₀, 0) - liouvilleW μ u (s₀, 0) * r|
        = |(liouvillePsi μ u (s, r) - liouvillePsi μ u (s₀, r)) +
            (liouvillePsi μ u (s₀, r) - liouvillePsi μ u (s₀, 0) -
              liouvilleW μ u (s₀, 0) * r)| := by ring_nf
      _ ≤ |liouvillePsi μ u (s, r) - liouvillePsi μ u (s₀, r)| +
            |liouvillePsi μ u (s₀, r) - liouvillePsi μ u (s₀, 0) -
              liouvilleW μ u (s₀, 0) * r| := abs_add_le _ _
      _ ≤ c / 2 * |s - s₀| + c / 2 * |r| := add_le_add hterm1 hterm2
      _ ≤ c / 2 * ‖(s, r) - (s₀, (0 : ℝ))‖ + c / 2 * ‖(s, r) - (s₀, (0 : ℝ))‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hs_le (by positivity))
            (mul_le_mul_of_nonneg_left hr_le (by positivity))
      _ = c * ‖(s, r) - (s₀, (0 : ℝ))‖ := by ring
  · have hmem₀ : (s₀, r₀) ∈ Ω₀ := ⟨hq.1, hr₀⟩
    have hfd := (hψ_cd.differentiableOn (by norm_num) (s₀, r₀) hmem₀).hasFDerivWithinAt
    rw [hfd_eq (s₀, r₀) hmem₀] at hfd
    exact hfd.mono_of_mem_nhdsWithin (omega0_mem_nhdsWithin_Ici_univ hr₀)

end GlobalC1Regularity

end Papers.arxiv_2608_29258

end
