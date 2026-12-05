module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonah A. Reeger, Anders R. Johnson, Shelby
   W. Woodrum, "Adaptivity in Local Kernel Based Methods for Approximating Solutions to the
   Poisson Equation", arXiv:2607.14057, https://arxiv.org/abs/2607.14057v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14057.LocalInterp

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Global $C^{\rho - 1}$ Kernel and Cardinal Basis Regularity (`arXiv:2607.14057`, Sections 3–5)

This module proves global $C^{\rho - 1}$ regularity on $\mathbb{R}^d$ (including at node centers)
for odd-order polyharmonic kernels $\varphi(\|\cdot\|_2) = \|\cdot\|_2^\rho$ and their shifted
cardinal basis functions $\psi_{k,n,m,j}$, as well as $C^\infty$ regularity away from the stencil
nodes $\mathcal{N}_{k,n}$.

## Main declarations

* `Papers.arxiv_2607_14057.contDiff_polyharmonicKernel_pred`:
  global $C^{\rho - 1}$ regularity of `fun z ↦ RadialBasis.polyharmonicKernel ρ z y` when `Odd ρ`.
* `Papers.arxiv_2607_14057.contDiff_cardinalBasis_pred`:
  global $C^{\rho - 1}$ regularity of `cardinalBasis d ρ m xCenter xLoc j` when `Odd ρ`.
* `Papers.arxiv_2607_14057.contDiffAt_cardinalBasis`:
  off-node $C^\infty$ regularity of `cardinalBasis` at `z ∉ Set.range xLoc`.
* `Papers.arxiv_2607_14057.contDiffAt_cardinalBasis_of_lt_or_not_mem`:
  combined order-`k` `ContDiffAt` regularity whenever `k < ρ` (for odd `ρ`) or
  `z ∉ Set.range xLoc`.

## Source correspondence

* `main.tex` (Sections 3–5, L295–350): odd-order polyharmonic
  kernel regularity supporting $\mathcal{L}\psi_{k,n,m,j}(\mathbf{x}_k)$ and $C^{m+1}$
  differentiation under Condition 1 ($m \ge \rho / 2$) or when $\mathbf{x}_k \notin \mathcal{N}$.
-/

public section

namespace Papers.arxiv_2607_14057

open Set Function Filter Metric
open scoped Topology ContDiff

/-! ### Global $C^{\rho - 1}$ Regularity of Odd Polyharmonic Kernels -/

section KernelRegularity

private lemma contDiff_of_contDiffAt_compl_zero {E G : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] :
    ∀ (n : ℕ) (F : E → G), Continuous F → (∀ z : E, z ≠ 0 → ContDiffAt ℝ n F z) →
      (∀ j, 1 ≤ j → j ≤ n → Tendsto (iteratedFDeriv ℝ j F) (𝓝[≠] 0) (𝓝 0)) →
      ContDiff ℝ n F
  | 0, _, hcont, _, _ => contDiff_zero.mpr hcont
  | n + 1, F, hcont, hsmooth, hvan => by
    have hfderiv_zero : HasFDerivAt F (0 : E →L[ℝ] G) 0 := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
      have htend : Tendsto (fderiv ℝ F) (𝓝[≠] 0) (𝓝 0) := by
        have h1 := hvan 1 (le_refl 1) (Nat.le_add_left 1 n)
        have heq : fderiv ℝ F =
            ⇑(continuousMultilinearCurryFin1 ℝ E G) ∘ iteratedFDeriv ℝ 1 F := by
          ext z v; simp [iteratedFDeriv_one_apply]
        rw [heq]
        simpa using ((continuousMultilinearCurryFin1 ℝ E G).continuous.tendsto 0).comp h1
      rw [Metric.tendsto_nhdsWithin_nhds] at htend
      obtain ⟨δ, hδ, hbound⟩ := htend ε hε
      filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with z hz
      simp only [zero_apply, sub_zero, zero_add]
      by_cases hz0 : z = 0
      · subst hz0; simp
      · rw [Metric.mem_ball, dist_zero_right] at hz
        have hmvt : ∀ t₀ ∈ Set.Ioo (0 : ℝ) 1,
            ‖F (1 • z) - F (t₀ • z)‖ ≤ ε * ‖z‖ * (1 - t₀) := fun t₀ ht₀ ↦ by
          have hdiffOn : ∀ t ∈ Set.Icc t₀ 1,
              HasDerivAt (fun s : ℝ ↦ F (s • z)) (fderiv ℝ F (t • z) z) t := fun t ht ↦ by
            have htpos : 0 < t := lt_of_lt_of_le ht₀.1 ht.1
            have htne : t • z ≠ 0 := smul_ne_zero htpos.ne' hz0
            have hdf : DifferentiableAt ℝ F (t • z) :=
              (hsmooth (t • z) htne).differentiableAt (by simp)
            have hline : HasDerivAt (fun s : ℝ ↦ s • z) z t := by
              simpa using (hasDerivAt_id t).smul_const z
            exact hdf.hasFDerivAt.comp_hasDerivAt t hline
          have hle : ∀ t ∈ Set.Icc t₀ 1,
              ‖fderiv ℝ F (t • z) z‖ ≤ ε * ‖z‖ := fun t ht ↦ by
            have htpos : 0 < t := lt_of_lt_of_le ht₀.1 ht.1
            have htz : t • z ∈ ({(0 : E)}ᶜ : Set E) := smul_ne_zero htpos.ne' hz0
            have hdist : dist (t • z) 0 < δ := by
              rw [dist_zero_right, norm_smul, Real.norm_of_nonneg htpos.le]
              exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg z) ht.2) hz
            have hfn := (hbound htz hdist).le
            rw [dist_zero_right] at hfn
            exact (ContinuousLinearMap.le_opNorm _ z).trans
              (mul_le_mul_of_nonneg_right hfn (norm_nonneg z))
          have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun t ht ↦ (hdiffOn t ht).hasDerivWithinAt)
            hle (convex_Icc t₀ 1) (Set.left_mem_Icc.mpr ht₀.2.le)
            (Set.right_mem_Icc.mpr ht₀.2.le)
          have hnorm_sub : ‖(1 : ℝ) - t₀‖ = 1 - t₀ := by
            rw [Real.norm_of_nonneg (sub_nonneg.mpr ht₀.2.le)]
          simpa [hnorm_sub] using hmv
        have ht_z : Tendsto (fun t₀ : ℝ ↦ t₀ • z) (𝓝 (0 : ℝ)) (𝓝 (0 : E)) := by
          simpa [zero_smul] using ((continuous_id (X := ℝ)).tendsto (0 : ℝ)).smul_const z
        have htend0 : Tendsto (fun t₀ : ℝ ↦ ‖F z - F (t₀ • z)‖) (𝓝[>] 0) (𝓝 ‖F z - F 0‖) :=
          (((hcont.tendsto 0).comp (tendsto_nhdsWithin_of_tendsto_nhds ht_z)).const_sub
            (F z)).norm
        have htendR : Tendsto (fun t₀ : ℝ ↦ ε * ‖z‖ * (1 - t₀)) (𝓝[>] 0) (𝓝 (ε * ‖z‖)) := by
          have hcontR : Continuous (fun t₀ : ℝ ↦ ε * ‖z‖ * (1 - t₀)) :=
            continuous_const.mul (continuous_const.sub continuous_id)
          simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcontR.tendsto (0 : ℝ))
        have hle_ev : ∀ᶠ t₀ in 𝓝[>] (0 : ℝ), ‖F z - F (t₀ • z)‖ ≤ ε * ‖z‖ * (1 - t₀) := by
          filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1)] with t₀ ht₀
          simpa using hmvt t₀ ht₀
        exact le_of_tendsto_of_tendsto htend0 htendR hle_ev
    have hdiff : Differentiable ℝ F := fun z ↦ by
      by_cases hz : z = 0
      · subst hz; exact hfderiv_zero.differentiableAt
      · exact (hsmooth z hz).differentiableAt (by simp)
    have hderiv_eq_zero : fderiv ℝ F 0 = 0 := hfderiv_zero.fderiv
    have hF'_smooth : ∀ z : E, z ≠ 0 → ContDiffAt ℝ n (fderiv ℝ F) z := fun z hz ↦
      (hsmooth z hz).fderiv_right (by norm_cast : (n : WithTop ℕ∞) + 1 ≤ ↑(n + 1))
    have hF'_cont : Continuous (fderiv ℝ F) := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z = 0
      · subst hz
        rw [Metric.continuousAt_iff, hderiv_eq_zero]
        intro ε hε
        have htend : Tendsto (fderiv ℝ F) (𝓝[≠] 0) (𝓝 0) := by
          have h1 := hvan 1 (le_refl 1) (Nat.le_add_left 1 n)
          have heq : fderiv ℝ F =
              ⇑(continuousMultilinearCurryFin1 ℝ E G) ∘ iteratedFDeriv ℝ 1 F := by
            ext z v; simp [iteratedFDeriv_one_apply]
          rw [heq]
          simpa using ((continuousMultilinearCurryFin1 ℝ E G).continuous.tendsto 0).comp h1
        obtain ⟨δ, hδ, hbound⟩ := (Metric.tendsto_nhdsWithin_nhds.mp htend) ε hε
        refine ⟨δ, hδ, fun w hw ↦ ?_⟩
        by_cases hw0 : w = 0
        · subst hw0; simp [hderiv_eq_zero, hε]
        · exact hbound hw0 hw
      · exact (hF'_smooth z hz).continuousAt
    have hF'_van : ∀ j, 1 ≤ j → j ≤ n →
        Tendsto (iteratedFDeriv ℝ j (fderiv ℝ F)) (𝓝[≠] 0) (𝓝 0) := fun j hj1 hjn ↦ by
      have hle : j + 1 ≤ n + 1 := Nat.add_le_add_right hjn 1
      have hsucc := hvan (j + 1) (Nat.le_add_left 1 j) hle
      have hnorm : ∀ w : E, ‖iteratedFDeriv ℝ j (fderiv ℝ F) w‖ =
          ‖iteratedFDeriv ℝ (j + 1) F w‖ := fun w ↦ by
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]
      rw [tendsto_zero_iff_norm_tendsto_zero] at hsucc ⊢
      simpa [hnorm] using hsucc
    have hF'_cd : ContDiff ℝ n (fderiv ℝ F) :=
      contDiff_of_contDiffAt_compl_zero n (fderiv ℝ F) hF'_cont hF'_smooth hF'_van
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : ℕ) + 1 from rfl, contDiff_succ_iff_fderiv]
    exact ⟨hdiff, by simp, hF'_cd⟩

private lemma iteratedFDeriv_comp_const_smul_norm {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (j : ℕ) {f : E → G} {r : ℝ} (hr : r ≠ 0) {u : E}
    (hf : ContDiffOn ℝ j f ({(0 : E)}ᶜ : Set E)) (hu : u ∈ ({(0 : E)}ᶜ : Set E)) :
    iteratedFDeriv ℝ j (fun w ↦ f (r • w)) u =
      (iteratedFDeriv ℝ j f (r • u)).compContinuousLinearMap
        (fun _ ↦ r • ContinuousLinearMap.id ℝ E) := by
  let g : E →L[ℝ] E := r • ContinuousLinearMap.id ℝ E
  have hpre : (⇑g ⁻¹' ({(0 : E)}ᶜ : Set E)) = ({(0 : E)}ᶜ : Set E) := by
    ext w
    simp [g, hr]
  have hru : g u ∈ ({(0 : E)}ᶜ : Set E) := by simp [g, smul_ne_zero hr hu]
  have hcd_comp : ContDiffAt ℝ j (f ∘ g) u :=
    (hf.contDiffAt (isOpen_ne.mem_nhds hru)).comp u g.contDiff.contDiffAt
  have hwithin := g.iteratedFDerivWithin_comp_right hf isOpen_ne.uniqueDiffOn
    (by rw [hpre]; exact isOpen_ne.uniqueDiffOn) hru le_rfl
  rw [hpre] at hwithin
  have h1 : iteratedFDerivWithin ℝ j (f ∘ g) ({(0 : E)}ᶜ : Set E) u =
      iteratedFDeriv ℝ j (f ∘ g) u :=
    iteratedFDerivWithin_eq_iteratedFDeriv isOpen_ne.uniqueDiffOn hcd_comp hu
  have h2 : iteratedFDerivWithin ℝ j f ({(0 : E)}ᶜ : Set E) (g u) =
      iteratedFDeriv ℝ j f (g u) :=
    iteratedFDerivWithin_eq_iteratedFDeriv isOpen_ne.uniqueDiffOn
      (hf.contDiffAt (isOpen_ne.mem_nhds hru)) hru
  rw [h1, h2] at hwithin
  exact hwithin

private lemma tendsto_iteratedFDeriv_norm_rpow_zero {d : ℕ} {ρ j : ℕ} (_ : 1 ≤ j)
    (hj : j ≤ ρ - 1) :
    Tendsto (iteratedFDeriv ℝ j (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ ρ))
      (𝓝[≠] 0) (𝓝 0) := by
  by_cases hd : d = 0
  · subst hd
    have hempty : ({(0 : EuclideanSpace ℝ (Fin 0))}ᶜ : Set (EuclideanSpace ℝ (Fin 0))) = ∅ := by
      ext z; simp [Subsingleton.elim z 0]
    rw [show 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 0)) = ⊥ from by rw [hempty, nhdsWithin_empty]]
    exact tendsto_bot
  · have hpos : ∀ w : EuclideanSpace ℝ (Fin d), w ≠ 0 →
        ContDiffAt ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ ρ) w := fun w hw ↦
      (contDiffAt_id.norm ℝ hw).pow ρ
    have hcdOn : ContDiffOn ℝ j (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ ρ)
        ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := by
      intro z hz
      exact ((hpos z hz).of_le le_top).contDiffWithinAt
    have hcs : ContinuousOn
        (fun u : EuclideanSpace ℝ (Fin d) ↦
          ‖iteratedFDeriv ℝ j (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ ρ) u‖)
        (Metric.sphere 0 1) := fun u hu ↦ by
      have hu0 : u ≠ 0 := by intro h; simp [h] at hu
      exact ((hpos u hu0).continuousAt_iteratedFDeriv le_top).norm.continuousWithinAt
    obtain ⟨M, hM⟩ := ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).image_of_continuousOn
      hcs).bddAbove
    have hscale : ∀ z : EuclideanSpace ℝ (Fin d), z ≠ 0 →
        ‖iteratedFDeriv ℝ j (fun w ↦ ‖w‖ ^ ρ) z‖ ≤ M * ‖z‖ ^ (ρ - j) := fun z hz ↦ by
      let r : ℝ := ‖z‖
      have hr : 0 < r := norm_pos_iff.mpr hz
      let u : EuclideanSpace ℝ (Fin d) := r⁻¹ • z
      have hu0 : u ≠ 0 := smul_ne_zero (inv_ne_zero hr.ne') hz
      have hu_sph : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        simp [u, r, norm_smul, hr.ne']
      have hru : r • u = z := by simp [u, r, smul_smul, mul_inv_cancel₀ hr.ne']
      have heq_fn : (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖r • w‖ ^ ρ) =
          (fun w : EuclideanSpace ℝ (Fin d) ↦ r ^ ρ * ‖w‖ ^ ρ) := by
        ext w; rw [norm_smul, Real.norm_of_nonneg hr.le, mul_pow]
      have hid1 : iteratedFDeriv ℝ j (fun w ↦ ‖r • w‖ ^ ρ) u =
          (iteratedFDeriv ℝ j (fun w ↦ ‖w‖ ^ ρ) z).compContinuousLinearMap
            (fun _ ↦ r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) := by
        have h0 : iteratedFDeriv ℝ j (fun w ↦ ‖r • w‖ ^ ρ) u =
            (iteratedFDeriv ℝ j (fun w ↦ ‖w‖ ^ ρ) (r • u)).compContinuousLinearMap
              (fun _ ↦ r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) :=
          iteratedFDeriv_comp_const_smul_norm j hr.ne' hcdOn hu0
        rw [hru] at h0
        exact h0
      have hid2 : iteratedFDeriv ℝ j (fun w ↦ r ^ ρ * ‖w‖ ^ ρ) u =
          r ^ ρ • iteratedFDeriv ℝ j (fun w ↦ ‖w‖ ^ ρ) u := by
        simpa [smul_eq_mul] using
          iteratedFDeriv_const_smul_apply' (i := j) (a := r ^ ρ) ((hpos u hu0).of_le le_top)
      have hcomb : ∀ v : Fin j → EuclideanSpace ℝ (Fin d),
          r ^ j * iteratedFDeriv ℝ j (fun w ↦ ‖w‖ ^ ρ) z v =
            r ^ ρ * iteratedFDeriv ℝ j (fun w ↦ ‖w‖ ^ ρ) u v := fun v ↦ by
        have h1 := congrFun (congrArg DFunLike.coe hid1) v
        have h2 := congrFun (congrArg DFunLike.coe hid2) v
        rw [heq_fn] at h1
        rw [h1] at h2
        simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
          smul_apply, ContinuousLinearMap.id_apply,
          ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_fin,
          smul_eq_mul] at h2
        exact h2
      have hnorm_z : ‖iteratedFDeriv ℝ j (fun w ↦ ‖w‖ ^ ρ) z‖ ≤
          r ^ (ρ - j) * ‖iteratedFDeriv ℝ j (fun w ↦ ‖w‖ ^ ρ) u‖ := by
        refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
        have hcv := hcomb v
        have hrj : 0 < r ^ j := pow_pos hr j
        have hle_j : j ≤ ρ := by omega
        have hmul : r ^ ρ = r ^ j * r ^ (ρ - j) := by rw [← pow_add, Nat.add_sub_of_le hle_j]
        rw [hmul, mul_assoc] at hcv
        have hval : iteratedFDeriv ℝ j (fun w ↦ ‖w‖ ^ ρ) z v =
            r ^ (ρ - j) * iteratedFDeriv ℝ j (fun w ↦ ‖w‖ ^ ρ) u v :=
          mul_left_cancel₀ hrj.ne' hcv
        rw [hval, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr.le _)]
        calc
          r ^ (ρ - j) * |iteratedFDeriv ℝ j (fun w ↦ ‖w‖ ^ ρ) u v|
              ≤ r ^ (ρ - j) * (‖iteratedFDeriv ℝ j (fun w ↦ ‖w‖ ^ ρ) u‖ * ∏ i, ‖v i‖) := by
                gcongr
                exact ContinuousMultilinearMap.le_opNorm
                  (iteratedFDeriv ℝ j (fun w ↦ ‖w‖ ^ ρ) u) v
          _ = r ^ (ρ - j) * ‖iteratedFDeriv ℝ j (fun w ↦ ‖w‖ ^ ρ) u‖ * ∏ i, ‖v i‖ := by ring
      have hMu : ‖iteratedFDeriv ℝ j (fun w ↦ ‖w‖ ^ ρ) u‖ ≤ M := hM ⟨u, hu_sph, rfl⟩
      calc
        ‖iteratedFDeriv ℝ j (fun w ↦ ‖w‖ ^ ρ) z‖
            ≤ r ^ (ρ - j) * ‖iteratedFDeriv ℝ j (fun w ↦ ‖w‖ ^ ρ) u‖ := hnorm_z
        _ ≤ r ^ (ρ - j) * M := mul_le_mul_of_nonneg_left hMu (pow_nonneg hr.le _)
        _ = M * ‖z‖ ^ (ρ - j) := by rw [mul_comm]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow_ne : ρ - j ≠ 0 := by omega
    have htend_rhs : Tendsto (fun z : EuclideanSpace ℝ (Fin d) ↦ M * ‖z‖ ^ (ρ - j))
        (𝓝[≠] 0) (𝓝 0) := by
      have h0 : Tendsto (fun z : EuclideanSpace ℝ (Fin d) ↦ M * ‖z‖ ^ (ρ - j))
          (𝓝 (0 : EuclideanSpace ℝ (Fin d))) (𝓝 (0 : ℝ)) := by
        have hc : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦ M * ‖z‖ ^ (ρ - j) :=
          continuous_const.mul (continuous_norm.pow (ρ - j))
        simpa [zero_pow hpow_ne] using hc.tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs ?_ ?_
    · filter_upwards with z; exact norm_nonneg _
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact hscale z hz

/-- Global $C^{\rho - 1}$ regularity of the odd-order polyharmonic kernel
`fun z ↦ RadialBasis.polyharmonicKernel ρ z y` on $\mathbb{R}^d$, including at `z = y`. -/
theorem contDiff_polyharmonicKernel_pred {d ρ : ℕ} (hρ : Odd ρ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ((ρ - 1 : ℕ) : WithTop ℕ∞)
      (fun z : EuclideanSpace ℝ (Fin d) ↦ RadialBasis.polyharmonicKernel ρ z y) := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ RadialBasis.polyharmonicKernel ρ z y) =
      fun z ↦ ‖z - y‖ ^ ρ :=
    funext fun z ↦ by
      rw [RadialBasis.polyharmonicKernel_def, RadialBasis.polyharmonicProfile_of_odd hρ]
  rw [hfun]
  have hbase : ContDiff ℝ ((ρ - 1 : ℕ) : WithTop ℕ∞)
      (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ ρ) := by
    refine contDiff_of_contDiffAt_compl_zero (ρ - 1) _ (continuous_norm.pow ρ) ?_ ?_
    · intro z hz
      exact ((contDiffAt_id.norm ℝ hz).pow ρ).of_le le_top
    · intro j hj1 hjn
      exact tendsto_iteratedFDeriv_norm_rpow_zero hj1 hjn
  exact hbase.comp (contDiff_id.sub contDiff_const)

/-- Global $C^{\rho - 1}$ regularity of each odd-order shifted cardinal basis function
`cardinalBasis d ρ m xCenter xLoc j`. -/
theorem contDiff_cardinalBasis_pred {d ρ m n : ℕ} (hρ : Odd ρ)
    (xCenter : EuclideanSpace ℝ (Fin d)) (xLoc : Fin n → EuclideanSpace ℝ (Fin d))
    (j : Fin n) :
    ContDiff ℝ ((ρ - 1 : ℕ) : WithTop ℕ∞) (cardinalBasis d ρ m xCenter xLoc j) := by
  have hfun : cardinalBasis d ρ m xCenter xLoc j = fun z ↦
      ∑ i, RadialBasis.phsCardinalCoeffs d ρ m (fun a ↦ xLoc a - xCenter) j (Sum.inl i) *
        RadialBasis.polyharmonicKernel ρ z (xLoc i) +
      ∑ α, RadialBasis.phsCardinalCoeffs d ρ m (fun a ↦ xLoc a - xCenter) j (Sum.inr α) *
        RadialBasis.centeredMonomial d xCenter α.1 z := by
    ext z
    rw [cardinalBasis_def, RadialBasis.phsCardinalBasis_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [RadialBasis.polyharmonicKernel_def, sub_sub_sub_cancel_right]
  rw [hfun]
  refine (ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_polyharmonicKernel_pred hρ _)).add
    (ContDiff.sum fun α _ ↦ contDiff_const.mul ?_)
  exact (RadialBasis.contDiff_euclideanMonomial d α.1 _).comp (contDiff_id.sub contDiff_const)

/-- Off-node $C^\infty$ regularity of `cardinalBasis d ρ m xCenter xLoc j` at every point
`z ∉ Set.range xLoc`. -/
theorem contDiffAt_cardinalBasis {d ρ m n : ℕ} (ord : WithTop ℕ∞)
    (xCenter : EuclideanSpace ℝ (Fin d)) {xLoc : Fin n → EuclideanSpace ℝ (Fin d)}
    (j : Fin n) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∉ Set.range xLoc) :
    ContDiffAt ℝ ord (cardinalBasis d ρ m xCenter xLoc j) z := by
  have hz_sub : z - xCenter ∉ Set.range (fun i ↦ xLoc i - xCenter) := by
    rintro ⟨i, hi⟩
    exact hz ⟨i, sub_left_inj.mp hi⟩
  have hcd := RadialBasis.contDiffAt_phsCardinalBasis (d := d) (ℓ := ρ) (deg := m) ord j hz_sub
  rw [show cardinalBasis d ρ m xCenter xLoc j =
      fun w ↦ RadialBasis.phsCardinalBasis d ρ m (fun i ↦ xLoc i - xCenter) j (w - xCenter) from
    funext (cardinalBasis_def d ρ m xCenter xLoc j)]
  exact hcd.comp z (contDiffAt_id.sub contDiffAt_const)

/-- Smoothness of `cardinalBasis d ρ m xCenter xLoc j` at `z` of order `k` whenever `k < ρ` (for
odd `ρ`) or `z ∉ Set.range xLoc`. -/
theorem contDiffAt_cardinalBasis_of_lt_or_not_mem {d ρ m n : ℕ} (hρ : Odd ρ)
    (xCenter : EuclideanSpace ℝ (Fin d)) {xLoc : Fin n → EuclideanSpace ℝ (Fin d)}
    (j : Fin n) {z : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (hk : k < ρ ∨ z ∉ Set.range xLoc) :
    ContDiffAt ℝ k (cardinalBasis d ρ m xCenter xLoc j) z := by
  rcases hk with hlt | hnot
  · exact (contDiff_cardinalBasis_pred hρ xCenter xLoc j).contDiffAt.of_le
      (by exact_mod_cast Nat.le_sub_one_of_lt hlt)
  · exact contDiffAt_cardinalBasis (k : WithTop ℕ∞) xCenter j hnot

end KernelRegularity

end Papers.arxiv_2607_14057
