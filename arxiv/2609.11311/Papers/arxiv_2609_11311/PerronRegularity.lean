/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frida Fejne, "On an evolutionary equation
   involving the nonlocal infinity Laplacian", arXiv:2609.11311,
   https://arxiv.org/abs/2609.11311. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11311.PerronMethod

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Viscosity Supersolution and Subsolution Properties of Perron Envelopes

Formalization of Lemma 3.4 (`\label{lem:subissup}`) of Fejne (`arXiv:2609.11311`):
* `isViscositySupersol_lowerPerronSol`: under local continuous lower-class attainment along the
  reduced boundary $\partial_p \Omega$, the lower Perron envelope $\underline{H}_g$ is a
  viscosity supersolution of $\partial_t u - (\mathcal{L}_\infty)^\alpha u = 0$ in $\Omega$.
* `isViscositySubsol_upperPerronSol`: dually, under local continuous upper-class attainment along
  $\partial_p \Omega$, the upper Perron envelope $\overline{H}_g$ is a viscosity subsolution in
  $\Omega$.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped Pointwise

namespace Papers.arxiv_2609_11311

section PerronEnvelopeViscosity

variable {n : ℕ}

/-- Lemma 3.4 (`\label{lem:subissup}`, supersolution part): If $\underline{H}_g$ is continuous on
$\Omega \cup \partial_p \Omega$ and every point of the reduced boundary $\partial_p \Omega$ admits
lower-class attainment of $g$ continuous on $\Omega \cup \partial_p \Omega$, then
$\underline{H}_g$ is a viscosity supersolution of $\partial_t u - (\mathcal{L}_\infty)^\alpha u = 0$
in $\Omega$. -/
theorem isViscositySupersol_lowerPerronSol {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hne : Ω.Nonempty) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g L : ℝ}
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g)
    (hg_lim : Tendsto g (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 L))
    (hv_cont : ContinuousOn (lowerPerronSol α Ω g) (Ω ∪ reducedBoundary Ω))
    (hbdy_attain : ∀ ξ₀ ∈ reducedBoundary Ω, ∀ ε > 0,
      ∃ u ∈ perronLowerClass α Ω g,
        ContinuousOn u (Ω ∪ reducedBoundary Ω) ∧ g ξ₀ - ε < u ξ₀) :
    IsViscositySupersol α Ω 0 (lowerPerronSol α Ω g) := by
  classical
  rw [isViscositySupersol_def, neg_zero, isViscositySubsol_iff_strict hα0 hα1.le hopen hbdd 0 _]
  let v := lowerPerronSol α Ω g
  have hv_lsc : LowerSemicontinuousOn v Ω :=
    lowerSemicontinuousOn_lowerPerronSol_in hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim
  have hv_bnd : ∀ p ∈ parabolicDomain Ω, |v p| ≤ M_g :=
    fun p hp ↦ abs_lowerPerronSol_le hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hp
  refine ⟨?_, hasSubAlphaGrowth_of_bdd hα0 (fun x t ht ↦ by
      simp only [Pi.neg_apply, abs_neg]; exact hv_bnd (x, t) ⟨trivial, ht⟩),
    ?_⟩
  · intro p₀ hp₀ b hb
    have h1 := hv_lsc p₀ hp₀ (-b) (by dsimp [Pi.neg_apply] at hb; linarith)
    exact h1.mono fun p hp ↦ by dsimp [Pi.neg_apply]; linarith
  · intro x₀ t₀ hΩ N I hN hI hxI hsubΩ φ hφ heq hstrict hSN_φ
    by_contra! hnot
    let ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ -φ p
    have hψ_cd : ContDiffOn ℝ 1 ψ (N ×ˢ I) := ContDiffOn.neg hφ
    have hψ_eq : ψ (x₀, t₀) = v (x₀, t₀) := by
      dsimp [ψ]
      rw [heq]
      simp [v]
    have hψ_lt : ∀ p ∈ N ×ˢ I, p ≠ (x₀, t₀) → ψ p < v p := fun p hp hp0 ↦ by
      have h1 := hstrict p hp hp0
      dsimp [ψ, Pi.neg_apply] at h1 ⊢
      linarith
    have hderiv_ψ : deriv (fun t ↦ ψ (x₀, t)) t₀ = -deriv (fun t ↦ φ (x₀, t)) t₀ := by
      have hd : HasDerivAt (fun t ↦ φ (x₀, t)) (deriv (fun t ↦ φ (x₀, t)) t₀) t₀ :=
        (differentiableAt_snd_of_contDiffOn hI hφ hxI).hasDerivAt
      exact hd.neg.deriv
    have hpatch_neg : patchTestFun (-v) N I φ = -(patchTestFun v N I ψ) := by
      ext p
      simp [patchTestFun_def, ψ]
      split_ifs <;> simp
    have hlap_ψ : nonlocalInfLap α (patchTestFun v N I ψ) x₀ t₀ =
        -nonlocalInfLap α (patchTestFun (-v) N I φ) x₀ t₀ := by
      rw [hpatch_neg, nonlocalInfLap_neg, neg_neg]
    have hstrict_ineq :
        deriv (fun t ↦ ψ (x₀, t)) t₀ - nonlocalInfLap α (patchTestFun v N I ψ) x₀ t₀ < 0 := by
      linarith
    have ht₀_Ioo : t₀ ∈ Set.Ioo (timeInf Ω) (timeSup Ω) :=
      (subset_spatialProj_prod_Ioo hopen hbdd hΩ).2
    obtain ⟨r_nb, hr_nb, hcb_sub_NI⟩ := exists_closed_nbhdCyl_subset hN hI hxI
    let r₀ := min r_nb (min ((t₀ - timeInf Ω) / 2) ((timeSup Ω - t₀) / 2))
    have hr₀ : 0 < r₀ := lt_min hr_nb (lt_min (half_pos (sub_pos.2 ht₀_Ioo.1))
      (half_pos (sub_pos.2 ht₀_Ioo.2)))
    let R₀ := Metric.ball x₀ r₀
    let I₀ := Set.Ioo (t₀ - r₀) (t₀ + r₀)
    have hcb₀_sub_NI : closure (nbhdCyl x₀ t₀ r₀) ⊆ N ×ˢ I := by
      rw [closure_nbhdCyl_eq x₀ t₀ hr₀]
      exact (Set.prod_mono (Metric.closedBall_subset_closedBall (min_le_left _ _))
        (Set.Icc_subset_Icc (by linarith [min_le_left r_nb (min ((t₀ - timeInf Ω) / 2)
          ((timeSup Ω - t₀) / 2))]) (by linarith [min_le_left r_nb (min ((t₀ - timeInf Ω) / 2)
          ((timeSup Ω - t₀) / 2))]))).trans hcb_sub_NI
    have hR₀I₀_sub_NI : R₀ ×ˢ I₀ ⊆ N ×ˢ I := subset_closure.trans hcb₀_sub_NI
    have hR₀I₀_sub_Ω : R₀ ×ˢ I₀ ⊆ Ω := hR₀I₀_sub_NI.trans hsubΩ
    have hIcc₀_sub_Ioo : Set.Icc (t₀ - r₀) (t₀ + r₀) ⊆ Set.Ioo (timeInf Ω) (timeSup Ω) := by
      intro s hs
      have hr1 : r₀ ≤ (t₀ - timeInf Ω) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hr2 : r₀ ≤ (timeSup Ω - t₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith [hs.1, ht₀_Ioo.1], by linarith [hs.2, ht₀_Ioo.2]⟩
    have hbnd_v_R₀ := bdd_diffQuot_patchTestFun_any hα0 hα1.le
      (hasSubAlphaGrowth_of_bdd hα0 (fun x t ht ↦ hv_bnd (x, t) ⟨trivial, ht⟩))
      hr₀ (Set.Ioo_subset_Icc_self ht₀_Ioo) (hψ_cd.mono hcb₀_sub_NI)
    have hbnd_v_NI_below : BddBelow ((fun y ↦ (patchTestFun v N I ψ (y, t₀) -
        patchTestFun v N I ψ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) := by
      obtain ⟨Mb, hMb⟩ := hSN_φ
      refine ⟨-Mb, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have h1 := hMb ⟨y, hy, rfl⟩
      dsimp only at h1
      rw [hpatch_neg] at h1
      have h2 : ((-patchTestFun v N I ψ) (y, t₀) - (-patchTestFun v N I ψ) (x₀, t₀)) /
          ‖x₀ - y‖ ^ α = -((patchTestFun v N I ψ (y, t₀) -
          patchTestFun v N I ψ (x₀, t₀)) / ‖x₀ - y‖ ^ α) := by
        simp only [Pi.neg_apply]; ring
      linarith
    have hlap_mono_0 : nonlocalInfLap α (patchTestFun v N I ψ) x₀ t₀ ≤
        nonlocalInfLap α (patchTestFun v R₀ I₀ ψ) x₀ t₀ := by
      refine nonlocalInfLap_le_of_pointwise_le
        (by rw [patchTestFun_of_mem hxI, patchTestFun_of_mem (mem_nbhdCyl_self x₀ t₀ hr₀)])
        (fun y ↦ ?_) hbnd_v_NI_below hbnd_v_R₀.1
      by_cases hyR₀ : y ∈ R₀
      · have hy_R₀I₀ : (y, t₀) ∈ R₀ ×ˢ I₀ := ⟨hyR₀, (mem_nbhdCyl_self x₀ t₀ hr₀).2⟩
        rw [patchTestFun_of_mem (hR₀I₀_sub_NI hy_R₀I₀), patchTestFun_of_mem hy_R₀I₀]
      · rw [patchTestFun_of_notMem (fun h ↦ hyR₀ h.1)]
        by_cases hyN : y ∈ N
        · rw [patchTestFun_of_mem ⟨hyN, hxI.2⟩]
          by_cases hp0 : (y, t₀) = (x₀, t₀)
          · rw [hp0, hψ_eq]
          · exact (hψ_lt (y, t₀) ⟨hyN, hxI.2⟩ hp0).le
        · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1)]
    let η₀ := -(deriv (fun t ↦ ψ (x₀, t)) t₀ - nonlocalInfLap α (patchTestFun v R₀ I₀ ψ) x₀ t₀)
    have hη₀ : 0 < η₀ := by dsimp [η₀]; linarith
    let Bdy₀ : Set (EuclideanSpace ℝ (Fin n) × ℝ) := closure (R₀ ×ˢ I₀) \ (R₀ ×ˢ I₀)
    have hBdy₀_comp : IsCompact Bdy₀ :=
      (isCompact_closure_nbhdCyl x₀ t₀ hr₀).diff (Metric.isOpen_ball.prod isOpen_Ioo)
    have hBdy₀_ne : Bdy₀.Nonempty := by
      refine ⟨(x₀, t₀ + r₀), ?_, fun h ↦ lt_irrefl (t₀ + r₀) h.2.2⟩
      rw [show R₀ ×ˢ I₀ = nbhdCyl x₀ t₀ r₀ from rfl, closure_nbhdCyl_eq x₀ t₀ hr₀]
      exact ⟨Metric.mem_closedBall_self hr₀.le, ⟨by linarith, by linarith⟩⟩
    have hv_sub_ψ_cont : ContinuousOn (fun p ↦ v p - ψ p) Bdy₀ :=
      (hv_cont.mono (Set.sdiff_subset.trans
        ((hcb₀_sub_NI.trans hsubΩ).trans Set.subset_union_left))).sub
        (hψ_cd.mono (Set.sdiff_subset.trans hcb₀_sub_NI)).continuousOn
    obtain ⟨z_min, hz_min_mem, hz_min_le⟩ :=
      hBdy₀_comp.exists_isMinOn hBdy₀_ne hv_sub_ψ_cont
    let η₁ := v z_min - ψ z_min
    have hη₁ : 0 < η₁ := sub_pos.2 (hψ_lt z_min (hcb₀_sub_NI hz_min_mem.1)
      (fun hz0 ↦ hz_min_mem.2 (hz0 ▸ mem_nbhdCyl_self x₀ t₀ hr₀)))
    let ε := min 1 (min ((η₀ / 4) * r₀ ^ α) (η₁ / 2))
    have hε : 0 < ε := lt_min zero_lt_one
      (lt_min (mul_pos (by linarith) (Real.rpow_pos_of_pos hr₀ α)) (half_pos hη₁))
    let φEps : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
      fun p ↦ if p ∈ R₀ ×ˢ I₀ then max (ψ p) (v p - ε) else v p - ε
    have hφEps_cont : ContinuousOn φEps (Ω ∪ reducedBoundary Ω) := by
      intro p hp_un
      by_cases hp_in : p ∈ R₀ ×ˢ I₀
      · have hopen_RI : IsOpen (R₀ ×ˢ I₀) := Metric.isOpen_ball.prod isOpen_Ioo
        have hcont_at_ψ : ContinuousAt ψ p :=
          (ContDiffOn.continuousOn (hψ_cd.mono hR₀I₀_sub_NI)).continuousAt
            (hopen_RI.mem_nhds hp_in)
        have hcont_at_v : ContinuousAt v p :=
          (hv_cont.mono Set.subset_union_left).continuousAt (hopen.mem_nhds (hR₀I₀_sub_Ω hp_in))
        have hcont_at_max : ContinuousAt (fun q ↦ max (ψ q) (v q - ε)) p :=
          hcont_at_ψ.sup (hcont_at_v.sub continuousAt_const)
        have hev_eq : φEps =ᶠ[𝓝 p] fun q ↦ max (ψ q) (v q - ε) :=
          Filter.Eventually.mono (hopen_RI.mem_nhds hp_in) fun q hq ↦ by
            dsimp [φEps]; exact ite_eq_left hq
        exact (hcont_at_max.congr hev_eq.symm).continuousWithinAt
      · by_cases hp_cl0 : p ∈ closure (R₀ ×ˢ I₀)
        · have hp_Bdy₀ : p ∈ Bdy₀ := ⟨hp_cl0, hp_in⟩
          have hpΩ : p ∈ Ω := (hcb₀_sub_NI.trans hsubΩ) hp_cl0
          have hgap_p : ψ p < v p - ε := by
            have h1 : η₁ ≤ v p - ψ p := hz_min_le hp_Bdy₀
            have h2 : ε ≤ η₁ / 2 := (min_le_right _ _).trans (min_le_right _ _)
            linarith
          have hcont_at_ψ : ContinuousAt ψ p :=
            (ContDiffOn.continuousOn hψ_cd).continuousAt
              ((hN.prod hI).mem_nhds (hcb₀_sub_NI hp_cl0))
          have hcont_at_v : ContinuousAt v p :=
            (hv_cont.mono Set.subset_union_left).continuousAt (hopen.mem_nhds hpΩ)
          have hcont_at_sub : ContinuousAt (fun q ↦ v q - ε) p :=
            hcont_at_v.sub continuousAt_const
          have hev_lt : ∀ᶠ q in 𝓝 p, ψ q < v q - ε := by
            have hd := hcont_at_sub.sub hcont_at_ψ
            have h0 : 0 < (v p - ε) - ψ p := sub_pos.2 hgap_p
            exact (hd.eventually (Ioi_mem_nhds h0)).mono fun q hq ↦ sub_pos.1 hq
          have hev_eq : φEps =ᶠ[𝓝 p] fun q ↦ v q - ε :=
            hev_lt.mono fun q hq ↦ by
              dsimp [φEps]
              split_ifs
              · exact max_eq_right hq.le
              · rfl
          exact (hcont_at_sub.congr hev_eq.symm).continuousWithinAt
        · have hopen_ncl0 : IsOpen (closure (R₀ ×ˢ I₀))ᶜ := isClosed_closure.isOpen_compl
          have hcont_w : ContinuousWithinAt (fun q ↦ v q - ε) (Ω ∪ reducedBoundary Ω) p :=
            (hv_cont.sub continuousOn_const).continuousWithinAt hp_un
          have hev_eq : φEps =ᶠ[𝓝[Ω ∪ reducedBoundary Ω] p] fun q ↦ v q - ε :=
            nhdsWithin_le_nhds (Filter.Eventually.mono (hopen_ncl0.mem_nhds hp_cl0) fun q hq ↦ by
              dsimp [φEps]; exact ite_eq_right fun h ↦ False.elim (hq (subset_closure h)))
          exact hcont_w.congr_of_eventuallyEq hev_eq (by
            dsimp [φEps]; exact ite_eq_right fun h ↦ False.elim (hp_cl0 (subset_closure h)))
    have hφEps_lsc_Ω : LowerSemicontinuousOn φEps Ω :=
      (hφEps_cont.mono Set.subset_union_left).lowerSemicontinuousOn
    have hφEps_lsc_slab : LowerSemicontinuousOn φEps (Set.univ ×ˢ Set.Icc (t₀ - r₀) (t₀ + r₀)) := by
      intro p hp_slab a ha
      by_cases hpΩ : p ∈ Ω
      · have h1 := hφEps_lsc_Ω p hpΩ a ha
        rw [nhdsWithin_eq_nhds.2 (hopen.mem_nhds hpΩ)] at h1
        exact nhdsWithin_le_nhds h1
      · have hp_parab : p ∈ parabolicDomain Ω := ⟨trivial, Set.Ioo_subset_Icc_self
          (hIcc₀_sub_Ioo hp_slab.2)⟩
        have hp_notin_cl0 : p ∉ closure (R₀ ×ˢ I₀) :=
          fun hcl ↦ hpΩ ((hcb₀_sub_NI.trans hsubΩ) hcl)
        have hopen_ncl0 : IsOpen (closure (R₀ ×ˢ I₀))ᶜ := isClosed_closure.isOpen_compl
        have hφ_p : φEps p = g p - ε := by
          dsimp [φEps, v]
          rw [ite_eq_right (fun h ↦ False.elim (hp_notin_cl0 (subset_closure h))),
            lowerPerronSol_eq_on_compl hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim ⟨hp_parab, hpΩ⟩]
        rw [hφ_p] at ha
        by_cases hp_clΩ : p ∈ closure Ω
        · have hp_fr : p ∈ frontier Ω := ⟨hp_clΩ, by rwa [hopen.interior_eq]⟩
          have hp_red : p ∈ reducedBoundary Ω :=
            ⟨hp_fr, trivial, (hIcc₀_sub_Ioo hp_slab.2).1.le, (hIcc₀_sub_Ioo hp_slab.2).2⟩
          have hv_lim : Tendsto v (𝓝[Ω] p) (𝓝 (g p)) := by
            have h1 := hv_cont.continuousWithinAt (Or.inr hp_red)
            have h2 : Tendsto v (𝓝[Ω] p) (𝓝 (v p)) :=
              h1.mono_left (nhdsWithin_mono p Set.subset_union_left)
            dsimp [v] at h2
            rwa [lowerPerronSol_eq_on_compl hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim
              ⟨hp_parab, hpΩ⟩] at h2
          have hg_lim_compl : Tendsto g (𝓝[parabolicDomain Ω \ Ω] p) (𝓝 (g p)) :=
            hg_cont p ⟨hp_parab, hpΩ⟩
          have hev_Ω : ∀ᶠ q in 𝓝[Ω] p, a + ε < v q :=
            hv_lim.eventually (Ioi_mem_nhds (by linarith))
          have hev_compl : ∀ᶠ q in 𝓝[parabolicDomain Ω \ Ω] p, a + ε < g q :=
            hg_lim_compl.eventually (Ioi_mem_nhds (by linarith))
          rw [eventually_nhdsWithin_iff] at hev_Ω hev_compl ⊢
          refine Filter.Eventually.mono
            (Filter.inter_mem (hopen_ncl0.mem_nhds hp_notin_cl0)
              (Filter.inter_mem hev_Ω hev_compl))
            fun q ⟨hq_ncl0, hqΩ_lt, hqc_lt⟩ hq_slab ↦ ?_
          dsimp [φEps]
          rw [ite_eq_right (fun h ↦ False.elim (hq_ncl0 (subset_closure h)))]
          by_cases hqΩ : q ∈ Ω
          · linarith [hqΩ_lt hqΩ]
          · have hq_parab : q ∈ parabolicDomain Ω := ⟨trivial, Set.Ioo_subset_Icc_self
              (hIcc₀_sub_Ioo hq_slab.2)⟩
            dsimp [v]
            rw [lowerPerronSol_eq_on_compl hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim
              ⟨hq_parab, hqΩ⟩]
            linarith [hqc_lt ⟨hq_parab, hqΩ⟩]
        · have hopen_nclΩ : IsOpen (closure Ω)ᶜ := isClosed_closure.isOpen_compl
          have hg_lim_compl : Tendsto g (𝓝[parabolicDomain Ω \ Ω] p) (𝓝 (g p)) :=
            hg_cont p ⟨hp_parab, hpΩ⟩
          have hev_compl : ∀ᶠ q in 𝓝[parabolicDomain Ω \ Ω] p, a + ε < g q :=
            hg_lim_compl.eventually (Ioi_mem_nhds (by linarith))
          rw [eventually_nhdsWithin_iff] at hev_compl ⊢
          refine Filter.Eventually.mono
            (Filter.inter_mem
              (Filter.inter_mem (hopen_ncl0.mem_nhds hp_notin_cl0)
                (hopen_nclΩ.mem_nhds hp_clΩ)) hev_compl)
            fun q ⟨⟨hq_ncl0, hq_nclΩ⟩, hqc_lt⟩ hq_slab ↦ ?_
          have hqΩ : q ∉ Ω := fun h ↦ hq_nclΩ (subset_closure h)
          have hq_parab : q ∈ parabolicDomain Ω := ⟨trivial, Set.Ioo_subset_Icc_self
            (hIcc₀_sub_Ioo hq_slab.2)⟩
          dsimp [φEps, v]
          rw [ite_eq_right (fun h ↦ False.elim (hq_ncl0 (subset_closure h))),
            lowerPerronSol_eq_on_compl hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim
              ⟨hq_parab, hqΩ⟩]
          linarith [hqc_lt ⟨hq_parab, hqΩ⟩]
    obtain ⟨Mψ, hMψ⟩ := (isCompact_closure_nbhdCyl x₀ t₀ hr₀).exists_bound_of_continuousOn
      (hψ_cd.mono hcb₀_sub_NI).continuousOn
    let M_tot := max M_g Mψ + 1
    have hφEps_bnd : ∀ p ∈ Set.univ ×ˢ Set.Icc (t₀ - r₀) (t₀ + r₀), |φEps p| ≤ M_tot := by
      intro p hp
      have hp_parab : p ∈ parabolicDomain Ω := ⟨trivial, Set.Ioo_subset_Icc_self
        (hIcc₀_sub_Ioo hp.2)⟩
      have hv_bound : |v p - ε| ≤ M_tot := by
        have h1 : |v p - ε| ≤ |v p| + ε := by simpa [abs_of_pos hε] using abs_sub (v p) ε
        have h2 : ε ≤ 1 := min_le_left _ _
        have h3 := hv_bnd p hp_parab
        dsimp [M_tot]; linarith [le_max_left M_g Mψ]
      dsimp [φEps]
      split_ifs with hp_in
      · have h1 : |ψ p| ≤ M_tot := by
          have h2 : |ψ p| ≤ Mψ := by simpa [Real.norm_eq_abs] using hMψ p (subset_closure hp_in)
          dsimp [M_tot]; linarith [le_max_right M_g Mψ]
        exact abs_max_le_max_abs_abs.trans (max_le h1 hv_bound)
      · exact hv_bound
    have hφEps_gr : HasSubAlphaGrowth α (t₀ - r₀) (t₀ + r₀) φEps :=
      hasSubAlphaGrowth_of_bdd hα0 fun x t ht ↦ hφEps_bnd (x, t) ⟨trivial, ht⟩
    let φEps_out : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
      fun p ↦ if p ∈ R₀ ×ˢ I₀ then ψ p else v p - ε
    have hpatch_φEps_eq : patchTestFun φEps R₀ I₀ ψ = φEps_out := by
      ext p; rw [patchTestFun_def]; dsimp [φEps, φEps_out]; split_ifs <;> rfl
    have hbnd_φEps_0 := bdd_diffQuot_patchTestFun_any (x₀ := x₀) (t₀ := t₀) hα0 hα1.le
      hφEps_gr hr₀ ⟨by linarith, by linarith⟩ (hψ_cd.mono hcb₀_sub_NI)
    have hlap_v_le_φEps : nonlocalInfLap α (patchTestFun v R₀ I₀ ψ) x₀ t₀ ≤
        nonlocalInfLap α (patchTestFun φEps R₀ I₀ ψ) x₀ t₀ + 2 * (η₀ / 4) := by
      refine nonlocalInfLap_le_of_quot_add_le (by linarith) (fun y hy ↦ ?_)
        hbnd_v_R₀.2 hbnd_φEps_0.1
      have h0_v : patchTestFun v R₀ I₀ ψ (x₀, t₀) = ψ (x₀, t₀) :=
        patchTestFun_of_mem (mem_nbhdCyl_self x₀ t₀ hr₀)
      have h0_e : patchTestFun φEps R₀ I₀ ψ (x₀, t₀) = ψ (x₀, t₀) :=
        patchTestFun_of_mem (mem_nbhdCyl_self x₀ t₀ hr₀)
      by_cases hyR : y ∈ R₀
      · have hy_R₀I₀ : (y, t₀) ∈ R₀ ×ˢ I₀ := ⟨hyR, (mem_nbhdCyl_self x₀ t₀ hr₀).2⟩
        rw [patchTestFun_of_mem hy_R₀I₀, patchTestFun_of_mem hy_R₀I₀, h0_v, h0_e]
        linarith
      · have hyRI : (y, t₀) ∉ R₀ ×ˢ I₀ := fun h ↦ hyR h.1
        rw [patchTestFun_of_notMem hyRI, patchTestFun_of_notMem hyRI, h0_v, h0_e]
        dsimp [φEps]
        rw [ite_eq_right (fun h ↦ False.elim (hyRI h))]
        have hdist_ge : r₀ ≤ ‖x₀ - y‖ := by
          rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hyR; exact hyR
        have hrpow_ge : r₀ ^ α ≤ ‖x₀ - y‖ ^ α :=
          Real.rpow_le_rpow hr₀.le hdist_ge hα0.le
        have hε_le_η : ε ≤ (η₀ / 4) * r₀ ^ α := (min_le_right _ _).trans (min_le_left _ _)
        have hε_div : ε / ‖x₀ - y‖ ^ α ≤ η₀ / 4 :=
          (div_le_div_of_nonneg_left hε.le (Real.rpow_pos_of_pos hr₀ α) hrpow_ge).trans
            ((div_le_iff₀ (Real.rpow_pos_of_pos hr₀ α)).2 hε_le_η)
        have hsplit : (v (y, t₀) - ψ (x₀, t₀)) / ‖x₀ - y‖ ^ α =
            ((v (y, t₀) - ε) - ψ (x₀, t₀)) / ‖x₀ - y‖ ^ α + ε / ‖x₀ - y‖ ^ α := by ring
        linarith
    have hφEps_at_0 :
        deriv (fun t ↦ ψ (x₀, t)) t₀ - nonlocalInfLap α (patchTestFun φEps R₀ I₀ ψ) x₀ t₀ < 0 := by
      dsimp [η₀] at hlap_v_le_φEps
      linarith
    have hlsc_lap := lowerSemicontinuousOn_nonlocalInfLap_patchTestFun hα0 hα1.le hφEps_gr
      (hφEps_lsc_slab.mono (Set.prod_mono_right Set.Ioo_subset_Icc_self))
      Metric.isOpen_ball isOpen_Ioo (Set.prod_mono_left (Set.subset_univ _))
      ((isCompact_closure_nbhdCyl x₀ t₀ hr₀).isBounded.subset subset_closure)
      (hψ_cd.mono hcb₀_sub_NI)
    have husc_diff : UpperSemicontinuousOn
        (fun p ↦ deriv (fun t ↦ ψ (p.1, t)) p.2 -
          nonlocalInfLap α (patchTestFun φEps R₀ I₀ ψ) p.1 p.2) (R₀ ×ˢ I₀) := by
      intro p hp b hb
      have h1 := ((continuousOn_deriv_snd_of_contDiffOn Metric.isOpen_ball isOpen_Ioo
        (hψ_cd.mono hR₀I₀_sub_NI)).continuousAt
        ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds hp)).upperSemicontinuousAt
      have h2 := hlsc_lap p hp
      have hlt : deriv (fun t ↦ ψ (p.1, t)) p.2 -
          nonlocalInfLap α (patchTestFun φEps R₀ I₀ ψ) p.1 p.2 < b := hb
      set δ_usc := (b - (deriv (fun t ↦ ψ (p.1, t)) p.2 -
        nonlocalInfLap α (patchTestFun φEps R₀ I₀ ψ) p.1 p.2)) / 2
      have hδ_usc : 0 < δ_usc := half_pos (sub_pos.2 hlt)
      have hn1 := (h1 (deriv (fun t ↦ ψ (p.1, t)) p.2 + δ_usc)
        (by linarith)).filter_mono (nhdsWithin_le_nhds (s := R₀ ×ˢ I₀))
      have hn2 := h2 (nonlocalInfLap α (patchTestFun φEps R₀ I₀ ψ) p.1 p.2 - δ_usc)
        (by linarith)
      refine (hn1.and hn2).mono fun q ⟨hq1, hq2⟩ ↦ ?_
      dsimp [δ_usc] at hq1 hq2
      linarith
    have hnhds_neg := husc_diff (x₀, t₀) (mem_nbhdCyl_self x₀ t₀ hr₀) 0 hφEps_at_0
    rw [nhdsWithin_eq_nhds.2 ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds
      (mem_nbhdCyl_self x₀ t₀ hr₀))] at hnhds_neg
    obtain ⟨r₁, hr₁, hball_neg⟩ := Metric.eventually_nhds_iff.1 hnhds_neg
    let r := min (r₀ / 2) (r₁ / 2)
    have hr : 0 < r := lt_min (half_pos hr₀) (half_pos hr₁)
    let B_r := Metric.ball x₀ r ×ˢ Set.Ioo (t₀ - r) (t₀ + r)
    have hBr_open : IsOpen B_r := Metric.isOpen_ball.prod isOpen_Ioo
    have hcl_Br_sub_R₀I₀ : closure B_r ⊆ R₀ ×ˢ I₀ := by
      rw [closure_prod_eq]
      refine Set.prod_mono (Metric.closure_ball_subset_closedBall.trans
        (Metric.closedBall_subset_ball (by linarith [min_le_left (r₀ / 2) (r₁ / 2)]))) ?_
      intro s hs
      rw [closure_Ioo (by linarith)] at hs
      have hr_le : r ≤ r₀ / 2 := min_le_left _ _
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hBr_neg : ∀ p ∈ B_r,
        deriv (fun t ↦ ψ (p.1, t)) p.2 -
          nonlocalInfLap α (patchTestFun φEps R₀ I₀ ψ) p.1 p.2 < 0 := by
      intro p hp
      refine hball_neg ?_
      have hd1 : dist p.1 x₀ < r := hp.1
      have hd2 : dist p.2 t₀ < r := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
      have hr_le : r ≤ r₁ / 2 := min_le_right _ _
      exact lt_of_le_of_lt (max_le hd1.le hd2.le) (by linarith)
    let K : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
      (closure Ω ∩ (Set.univ ×ˢ Set.Icc (t₀ - r₀) (t₀ + r₀))) \ B_r
    have hK_comp : IsCompact K :=
      (hbdd.isCompact_closure.inter_right (isClosed_univ.prod isClosed_Icc)).diff hBr_open
    have hK_sub : K ⊆ Ω ∪ reducedBoundary Ω := by
      intro z hzK
      by_cases hzΩ : z ∈ Ω
      · exact Or.inl hzΩ
      · refine Or.inr ⟨⟨hzK.1.1, by rwa [hopen.interior_eq]⟩, trivial, ?_, ?_⟩
        · exact (hIcc₀_sub_Ioo hzK.1.2.2).1.le
        · exact (hIcc₀_sub_Ioo hzK.1.2.2).2
    have hcover : ∀ z ∈ K, ∃ U : Set (EuclideanSpace ℝ (Fin n) × ℝ),
        IsOpen U ∧ z ∈ U ∧ ∃ (f_z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (δ_z : ℝ),
          f_z ∈ perronLowerClassEq α Ω g ∧ 0 < δ_z ∧
          ∀ p ∈ U ∩ (Set.univ ×ˢ Set.Icc (t₀ - r₀) (t₀ + r₀)), φEps p + δ_z ≤ f_z p := by
      intro z hzK
      by_cases hzΩ : z ∈ Ω
      · have hz_parab : z ∈ parabolicDomain Ω := subset_parabolicDomain hopen hbdd hzΩ
        have hz_ne : z ≠ (x₀, t₀) := fun hz0 ↦ hzK.2 (hz0 ▸ mem_nbhdCyl_self x₀ t₀ hr)
        have hφ_lt_v : φEps z < v z := by
          dsimp [φEps]
          split_ifs with hz_in
          · exact max_lt (hψ_lt z (hR₀I₀_sub_NI hz_in) hz_ne) (sub_lt_self _ hε)
          · exact sub_lt_self _ hε
        have hlt : φEps z < sSup ((fun u ↦ u z) '' perronLowerClassEq α Ω g) := by
          have h1 := hφ_lt_v
          dsimp [v] at h1
          rw [lowerPerronSol_eq_sSup_eq hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hz_parab]
            at h1
          exact h1
        have hbase := (bdyModifyLower_mem_perronLowerClassEq hα0 hα1 hopen hbdd hg_bdd
          (const_neg_mem_perronLowerClass hα0 hopen hbdd hg_bdd)).1
        have hne_eq : ((fun u ↦ u z) '' perronLowerClassEq α Ω g).Nonempty :=
          ⟨bdyModifyLower Ω (fun _ ↦ -M_g) g z, _, hbase, rfl⟩
        have hbdd_eq : BddAbove ((fun u ↦ u z) '' perronLowerClassEq α Ω g) :=
          ⟨M_g, fun _ ⟨u, hu, h_eq⟩ ↦ h_eq ▸ mem_perronLowerClass_le hα0 hα1 hne hopen hbdd
            hg_cont hg_bdd hg_lim (mem_perronLowerClassEq_iff.1 hu).1 hz_parab⟩
        obtain ⟨_, ⟨f_z, hf_z, rfl⟩, hfz_gt⟩ := (lt_csSup_iff hbdd_eq hne_eq).1 hlt
        obtain ⟨⟨Mfz, hMfz⟩, hsub_fz, hcont_fz, hbdy_fz, hcompl_fz⟩ :=
          mem_perronLowerClass_iff.1 (mem_perronLowerClassEq_iff.1 hf_z).1
        let δ_z := (f_z z - φEps z) / 2
        have hδ_z : 0 < δ_z := half_pos (sub_pos.2 hfz_gt)
        have hcont_φ_z : ContinuousAt φEps z :=
          (hφEps_cont.mono Set.subset_union_left).continuousAt (hopen.mem_nhds hzΩ)
        have h1 := hcont_φ_z.upperSemicontinuousAt (φEps z + δ_z / 2) (by linarith)
        have h2 := (hcont_fz.continuousAt (hopen.mem_nhds hzΩ)).lowerSemicontinuousAt
          (f_z z - δ_z / 2) (by linarith)
        obtain ⟨W, hW_sub, hW_open, hzW⟩ := _root_.eventually_nhds_iff.1 (Filter.inter_mem h1 h2)
        refine ⟨W, hW_open, hzW, f_z, δ_z, hf_z, hδ_z, fun p hp ↦ ?_⟩
        obtain ⟨hp_φ, hp_fz⟩ := hW_sub p hp.1
        dsimp [δ_z] at hp_φ hp_fz ⊢
        linarith
      · have hz_red : z ∈ reducedBoundary Ω := (hK_sub hzK).resolve_left hzΩ
        have hz_parab : z ∈ parabolicDomain Ω :=
          ⟨trivial, Set.Ioo_subset_Icc_self (hIcc₀_sub_Ioo hzK.1.2.2)⟩
        have hz_ncl0 : z ∉ closure (R₀ ×ˢ I₀) :=
          fun hcl ↦ hzΩ ((hcb₀_sub_NI.trans hsubΩ) hcl)
        have hφ_z : φEps z = g z - ε := by
          dsimp [φEps, v]
          rw [ite_eq_right (fun h ↦ False.elim (hz_ncl0 (subset_closure h))),
            lowerPerronSol_eq_on_compl hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim
              ⟨hz_parab, hzΩ⟩]
        obtain ⟨u_z, hu_z, hcont_uz_un, huz_gt⟩ := hbdy_attain z hz_red (ε / 2) (half_pos hε)
        let f_z := bdyModifyLower Ω u_z g
        have hf_z : f_z ∈ perronLowerClassEq α Ω g :=
          (bdyModifyLower_mem_perronLowerClassEq hα0 hα1 hopen hbdd hg_bdd hu_z).1
        let δ_z := min ((u_z z - (g z - ε)) / 2) (ε / 2)
        have hδ_z : 0 < δ_z := lt_min (half_pos (by linarith)) (half_pos hε)
        have h1 := (hφEps_cont.continuousWithinAt (Or.inr hz_red)).upperSemicontinuousWithinAt
          (φEps z + δ_z / 2)
          (by rw [hφ_z]; linarith [min_le_left ((u_z z - (g z - ε)) / 2) (ε / 2)])
        have h2 := (hcont_uz_un.continuousWithinAt (Or.inr hz_red)).lowerSemicontinuousWithinAt
          (u_z z - δ_z / 2)
          (by linarith [min_le_left ((u_z z - (g z - ε)) / 2) (ε / 2)])
        have h3 := (hg_cont.continuousWithinAt
          (frontier_subset_parabolicDomain_diff hopen hbdd hz_red.1)).lowerSemicontinuousWithinAt
          (g z - δ_z / 2) (by linarith [min_le_right ((u_z z - (g z - ε)) / 2) (ε / 2)])
        rw [eventually_nhdsWithin_iff] at h1 h2 h3
        have hopen_ncl0 : IsOpen (closure (R₀ ×ˢ I₀))ᶜ := isClosed_closure.isOpen_compl
        obtain ⟨W, hW_sub, hW_open, hzW⟩ := _root_.eventually_nhds_iff.1
          (Filter.inter_mem (hopen_ncl0.mem_nhds hz_ncl0)
            (Filter.inter_mem h1 (Filter.inter_mem h2 h3)))
        refine ⟨W, hW_open, hzW, f_z, δ_z, hf_z, hδ_z, fun p hp ↦ ?_⟩
        obtain ⟨hp_ncl0, hp_φ, hp_uz, hp_g⟩ := hW_sub p hp.1
        by_cases hpΩ : p ∈ Ω
        · have hp1 := hp_φ (Or.inl hpΩ)
          have hp2 := hp_uz (Or.inl hpΩ)
          dsimp only at hp1 hp2
          have hfz_ge : u_z p ≤ f_z p :=
            (bdyModifyLower_mem_perronLowerClassEq hα0 hα1 hopen hbdd hg_bdd hu_z).2
              p (subset_parabolicDomain hopen hbdd hpΩ)
          rw [hφ_z] at hp1
          dsimp [δ_z] at hp1 hp2 ⊢
          linarith [min_le_left ((u_z z - (g z - ε)) / 2) (ε / 2)]
        · have hp_parab : p ∈ parabolicDomain Ω :=
            ⟨trivial, Set.Ioo_subset_Icc_self (hIcc₀_sub_Ioo hp.2.2)⟩
          have hf_p : f_z p = g p := (mem_perronLowerClassEq_iff.1 hf_z).2 p ⟨hp_parab, hpΩ⟩
          have hφ_p : φEps p = g p - ε := by
            dsimp [φEps, v]
            rw [ite_eq_right (fun h ↦ False.elim (hp_ncl0 (subset_closure h))),
              lowerPerronSol_eq_on_compl hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim
                ⟨hp_parab, hpΩ⟩]
          have hδ_le_ε : δ_z ≤ ε / 2 := min_le_right _ _
          linarith
    let f_base := bdyModifyLower Ω (fun _ ↦ -M_g) g
    have hf_base : f_base ∈ perronLowerClassEq α Ω g :=
      (bdyModifyLower_mem_perronLowerClassEq hα0 hα1 hopen hbdd hg_bdd
        (const_neg_mem_perronLowerClass hα0 hopen hbdd hg_bdd)).1
    let U_tot : EuclideanSpace ℝ (Fin n) × ℝ → Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
      fun z ↦ if hz : z ∈ K then (hcover z hz).choose else ∅
    let f_tot : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
      fun z ↦ if hz : z ∈ K then (hcover z hz).choose_spec.2.2.choose else f_base
    let δ_tot : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
      fun z ↦ if hz : z ∈ K then (hcover z hz).choose_spec.2.2.choose_spec.choose else ε
    have hU_tot_open : ∀ z, IsOpen (U_tot z) := by
      intro z
      dsimp [U_tot]
      split_ifs with hz
      · exact (hcover z hz).choose_spec.1
      · exact isOpen_empty
    have hz_U_tot : ∀ z ∈ K, z ∈ U_tot z := by
      intro z hz
      dsimp [U_tot]
      rw [dite_eq_left hz]
      exact (hcover z hz).choose_spec.2.1
    have hf_tot_mem : ∀ z, f_tot z ∈ perronLowerClassEq α Ω g := by
      intro z
      dsimp [f_tot]
      split_ifs with hz
      · exact (hcover z hz).choose_spec.2.2.choose_spec.choose_spec.1
      · exact hf_base
    have hδ_tot_pos : ∀ z, 0 < δ_tot z := by
      intro z
      dsimp [δ_tot]
      split_ifs with hz
      · exact (hcover z hz).choose_spec.2.2.choose_spec.choose_spec.2.1
      · exact hε
    have hU_tot_le : ∀ z ∈ K, ∀ p ∈ U_tot z ∩ (Set.univ ×ˢ Set.Icc (t₀ - r₀) (t₀ + r₀)),
        φEps p + δ_tot z ≤ f_tot z p := by
      intro z hz p hp
      dsimp [U_tot, f_tot, δ_tot] at hp ⊢
      simp only [dite_eq_left hz] at hp ⊢
      exact (hcover z hz).choose_spec.2.2.choose_spec.choose_spec.2.2 p hp
    obtain ⟨s, hs_cov⟩ := hK_comp.elim_finite_subcover U_tot hU_tot_open
      (fun z hz ↦ Set.mem_iUnion.2 ⟨z, hz_U_tot z hz⟩)
    have hfold : ∃ (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (δ : ℝ),
        f ∈ perronLowerClassEq α Ω g ∧ 0 < δ ∧ δ ≤ ε ∧
        (∀ z ∈ s, ∀ p, f_tot z p ≤ f p) ∧ (∀ z ∈ s, δ ≤ δ_tot z) := by
      clear hs_cov
      induction s using Finset.induction_on with
      | empty =>
        exact ⟨f_base, ε, hf_base, hε, le_rfl,
          fun _ hz ↦ False.elim (Finset.notMem_empty _ hz),
          fun _ hz ↦ False.elim (Finset.notMem_empty _ hz)⟩
      | @insert a s' ha ih =>
        obtain ⟨f', δ', hf', hδ'0, hδ'ε, hle_f', hle_δ'⟩ := ih
        refine ⟨fun p ↦ max (f' p) (f_tot a p), min δ' (δ_tot a),
          perronLowerClassEq_sup hα0 hα1 hopen hbdd hf' (hf_tot_mem a),
          lt_min hδ'0 (hδ_tot_pos a), (min_le_left _ _).trans hδ'ε,
          fun z hz p ↦ ?_, fun z hz ↦ ?_⟩
        · rcases Finset.mem_insert.1 hz with rfl | hz'
          · exact le_max_right _ _
          · exact (hle_f' z hz' p).trans (le_max_left _ _)
        · rcases Finset.mem_insert.1 hz with rfl | hz'
          · exact min_le_right _ _
          · exact (min_le_left _ _).trans (hle_δ' z hz')
    obtain ⟨f, δ, hf, hδ0, hδε, hf_ge, hδ_le⟩ := hfold
    obtain ⟨⟨Mf, hMf⟩, hsub_f, hcont_f, hbdy_f, hcompl_f⟩ :=
      mem_perronLowerClass_iff.1 (mem_perronLowerClassEq_iff.1 hf).1
    have hgap_annulus : ∀ p ∈ (Set.univ ×ˢ Set.Icc (t₀ - r₀) (t₀ + r₀)) \ B_r,
        φEps p + δ ≤ f p := by
      rintro p ⟨hp_slab, hp_nBr⟩
      by_cases hp_clΩ : p ∈ closure Ω
      · have hpK : p ∈ K := ⟨⟨hp_clΩ, hp_slab⟩, hp_nBr⟩
        obtain ⟨z, hzs, hpUz⟩ := Set.mem_iUnion₂.1 (hs_cov hpK)
        have hzK : z ∈ K := by
          by_contra hz_nK
          dsimp [U_tot] at hpUz
          rw [dite_eq_right hz_nK] at hpUz
          exact hpUz
        have h1 := hU_tot_le z hzK p ⟨hpUz, hp_slab⟩
        have h2 := hf_ge z hzs p
        have h3 := hδ_le z hzs
        linarith
      · have hpΩ : p ∉ Ω := fun h ↦ hp_clΩ (subset_closure h)
        have hp_ncl0 : p ∉ closure (R₀ ×ˢ I₀) :=
          fun hcl ↦ hpΩ ((hcb₀_sub_NI.trans hsubΩ) hcl)
        have hp_parab : p ∈ parabolicDomain Ω :=
          ⟨trivial, Set.Ioo_subset_Icc_self (hIcc₀_sub_Ioo hp_slab.2)⟩
        have hf_p : f p = g p := (mem_perronLowerClassEq_iff.1 hf).2 p ⟨hp_parab, hpΩ⟩
        have hφ_p : φEps p = g p - ε := by
          dsimp [φEps, v]
          rw [ite_eq_right (fun h ↦ False.elim (hp_ncl0 (subset_closure h))),
            lowerPerronSol_eq_on_compl hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim
              ⟨hp_parab, hpΩ⟩]
        linarith [hδε]
    let w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
      fun p ↦ if p ∈ R₀ ×ˢ I₀ then max (f p) (ψ p + δ) else f p
    have hw_ge_f : ∀ p, f p ≤ w p := by
      intro p
      dsimp [w]
      split_ifs
      · exact le_max_left _ _
      · exact le_rfl
    have hw_eq_of_notMem_Br : ∀ p, p ∉ B_r → w p = f p := by
      intro p hp_nBr
      dsimp [w]
      split_ifs with hp_in
      · refine max_eq_left ?_
        have hgap := hgap_annulus p ⟨⟨trivial, Set.Ioo_subset_Icc_self hp_in.2⟩, hp_nBr⟩
        dsimp [φEps] at hgap
        rw [ite_eq_left hp_in] at hgap
        linarith [le_max_left (ψ p) (v p - ε)]
      · rfl
    have hw_cont : ContinuousOn w Ω := by
      have hopen1 : IsOpen (R₀ ×ˢ I₀) := Metric.isOpen_ball.prod isOpen_Ioo
      have hopen2 : IsOpen (Ω \ closure B_r) := hopen.sdiff isClosed_closure
      have hcov_Ω : Ω ⊆ (R₀ ×ˢ I₀) ∪ (Ω \ closure B_r) := by
        intro p hpΩ
        by_cases hp_cl : p ∈ closure B_r
        · exact Or.inl (hcl_Br_sub_R₀I₀ hp_cl)
        · exact Or.inr ⟨hpΩ, hp_cl⟩
      have hc1 : ContinuousOn w (R₀ ×ˢ I₀) :=
        ((hcont_f.mono hR₀I₀_sub_Ω).sup
          ((hψ_cd.mono hR₀I₀_sub_NI).continuousOn.add continuousOn_const)).congr
          fun p hp ↦ by dsimp [w]; exact ite_eq_left hp
      have hc2 : ContinuousOn w (Ω \ closure B_r) :=
        (hcont_f.mono Set.sdiff_subset).congr fun p hp ↦
          hw_eq_of_notMem_Br p (fun h ↦ hp.2 (subset_closure h))
      exact (hc1.union_of_isOpen hc2 hopen1 hopen2).mono hcov_Ω
    have hw_bnd_clean : ∀ p ∈ parabolicDomain Ω, |w p| ≤ max Mf (Mψ + 1) := by
      intro p hp
      dsimp [w]
      split_ifs with hp_in
      · have h1 : |f p| ≤ max Mf (Mψ + 1) := (hMf p hp).trans (le_max_left _ _)
        have h2 : |ψ p + δ| ≤ max Mf (Mψ + 1) := by
          have ha : |ψ p + δ| ≤ |ψ p| + |δ| := abs_add_le _ _
          have hb : |ψ p| ≤ Mψ := by simpa [Real.norm_eq_abs] using hMψ p (subset_closure hp_in)
          have hc : |δ| ≤ 1 := by rw [abs_of_pos hδ0]; exact hδε.trans (min_le_left _ _)
          linarith [le_max_right Mf (Mψ + 1)]
        exact abs_max_le_max_abs_abs.trans (max_le h1 h2)
      · exact (hMf p hp).trans (le_max_left _ _)
    have hw_sub : IsViscositySubsol α Ω 0 w := by
      refine ⟨hw_cont.upperSemicontinuousOn,
        hasSubAlphaGrowth_of_bdd hα0 (fun x t ht ↦ hw_bnd_clean (x, t) ⟨trivial, ht⟩), ?_⟩
      intro x₁ t₁ hΩ₁ N₁ I₁ hN₁ hI₁ hxI₁ hsubΩ₁ η hη heq_η hle_η hSN₁
      by_cases hcase : (x₁, t₁) ∉ B_r ∨ w (x₁, t₁) = f (x₁, t₁)
      · have hw_eq_f : w (x₁, t₁) = f (x₁, t₁) := by
          rcases hcase with hnot_Br | heq_f
          · exact hw_eq_of_notMem_Br (x₁, t₁) hnot_Br
          · exact heq_f
        have hSN_f : BddAbove ((fun y ↦ (patchTestFun f N₁ I₁ η (y, t₁) -
            patchTestFun f N₁ I₁ η (x₁, t₁)) / ‖x₁ - y‖ ^ α) '' {y | y ≠ x₁}) := by
          obtain ⟨Mb, hMb⟩ := hSN₁
          refine ⟨Mb, ?_⟩
          rintro _ ⟨y, hy, rfl⟩
          have h1 := hMb ⟨y, hy, rfl⟩
          dsimp only at h1
          rw [patchTestFun_of_mem hxI₁, heq_η, hw_eq_f] at h1 ⊢
          refine (div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) α)).trans h1
          by_cases hyN : y ∈ N₁
          · rw [patchTestFun_of_mem ⟨hyN, hxI₁.2⟩, patchTestFun_of_mem ⟨hyN, hxI₁.2⟩]
          · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1),
              patchTestFun_of_notMem (fun h ↦ hyN h.1)]
            exact sub_le_sub_right (hw_ge_f (y, t₁)) _
        have hsub := hsub_f.2.2 x₁ t₁ hΩ₁ N₁ I₁ hN₁ hI₁ hxI₁ hsubΩ₁ η hη
          (heq_η.trans hw_eq_f) (fun p hp ↦ (hw_ge_f p).trans (hle_η p hp)) hSN_f
        have hbnd_f := bdd_diffQuot_of_subsol_touch hα0 hα1 hopen hbdd hsub_f hΩ₁
          hN₁ hI₁ hxI₁ hsubΩ₁ hη (heq_η.trans hw_eq_f) (fun p hp ↦ (hw_ge_f p).trans (hle_η p hp))
        have hbnd_pt_f_below : BddBelow ((fun y ↦ (patchTestFun f N₁ I₁ η (y, t₁) -
            patchTestFun f N₁ I₁ η (x₁, t₁)) / ‖x₁ - y‖ ^ α) '' {y | y ≠ x₁}) := by
          obtain ⟨mb, hmb⟩ := hbnd_f.2
          refine ⟨mb, ?_⟩
          rintro _ ⟨y, hy, rfl⟩
          refine (hmb ⟨y, hy, rfl⟩).trans (div_le_div_of_nonneg_right ?_
            (Real.rpow_nonneg (norm_nonneg _) α))
          rw [patchTestFun_of_mem hxI₁, heq_η, hw_eq_f]
          by_cases hyN : y ∈ N₁
          · rw [patchTestFun_of_mem ⟨hyN, hxI₁.2⟩]
            exact sub_le_sub_right ((hw_ge_f (y, t₁)).trans (hle_η (y, t₁) ⟨hyN, hxI₁.2⟩)) _
          · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1)]
        have hlap_mono := nonlocalInfLap_le_of_pointwise_le
          (by rw [patchTestFun_of_mem hxI₁, patchTestFun_of_mem hxI₁]) (fun y ↦ ?_)
          hbnd_pt_f_below hSN₁
        · linarith
        · by_cases hyN : y ∈ N₁
          · rw [patchTestFun_of_mem ⟨hyN, hxI₁.2⟩, patchTestFun_of_mem ⟨hyN, hxI₁.2⟩]
          · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1),
              patchTestFun_of_notMem (fun h ↦ hyN h.1)]
            exact hw_ge_f (y, t₁)
      · push Not at hcase
        obtain ⟨hp₁_Br, hne_f⟩ := hcase
        have hp₁_R₀I₀ : (x₁, t₁) ∈ R₀ ×ˢ I₀ := hcl_Br_sub_R₀I₀ (subset_closure hp₁_Br)
        have hw_p₁ : w (x₁, t₁) = ψ (x₁, t₁) + δ := by
          dsimp [w] at hne_f ⊢
          rw [ite_eq_left hp₁_R₀I₀] at hne_f ⊢
          rcases max_cases (f (x₁, t₁)) (ψ (x₁, t₁) + δ) with ⟨hmax, _⟩ | ⟨hmax, _⟩
          · exact False.elim (hne_f hmax)
          · exact hmax
        obtain ⟨r₂, hr₂, hcb₂_sub⟩ := exists_closed_nbhdCyl_subset
          (hN₁.inter Metric.isOpen_ball) (hI₁.inter isOpen_Ioo)
          ⟨⟨hxI₁.1, hp₁_Br.1⟩, ⟨hxI₁.2, hp₁_Br.2⟩⟩
        let N₂ := Metric.ball x₁ r₂
        let I₂ := Set.Ioo (t₁ - r₂) (t₁ + r₂)
        have hcl₂_sub : closure (nbhdCyl x₁ t₁ r₂) ⊆
            (N₁ ∩ Metric.ball x₀ r) ×ˢ (I₁ ∩ Set.Ioo (t₀ - r) (t₀ + r)) := by
          rw [closure_nbhdCyl_eq x₁ t₁ hr₂]; exact hcb₂_sub
        have hN₂I₂_sub : N₂ ×ˢ I₂ ⊆ (N₁ ∩ Metric.ball x₀ r) ×ˢ (I₁ ∩ Set.Ioo (t₀ - r) (t₀ + r)) :=
          subset_closure.trans hcl₂_sub
        have hN₂I₂_sub_NI : N₂ ×ˢ I₂ ⊆ N₁ ×ˢ I₁ :=
          hN₂I₂_sub.trans (Set.prod_mono Set.inter_subset_left Set.inter_subset_left)
        have hN₂I₂_sub_Br : N₂ ×ˢ I₂ ⊆ B_r :=
          hN₂I₂_sub.trans (Set.prod_mono Set.inter_subset_right Set.inter_subset_right)
        have hw_ge_ψ : ∀ p ∈ R₀ ×ˢ I₀, ψ p + δ ≤ w p := by
          intro p hp
          dsimp [w]
          rw [ite_eq_left hp]
          exact le_max_right _ _
        have hmin_t : IsLocalMin (fun t ↦ η (x₁, t) - (ψ (x₁, t) + δ)) t₁ := by
          refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (mem_nbhdCyl_self x₁ t₁ hr₂).2)
            fun t ht ↦ ?_
          have hp_N₂I₂ : (x₁, t) ∈ N₂ ×ˢ I₂ := ⟨Metric.mem_ball_self hr₂, ht⟩
          have hp_R₀I₀ : (x₁, t) ∈ R₀ ×ˢ I₀ :=
            hcl_Br_sub_R₀I₀ (subset_closure (hN₂I₂_sub_Br hp_N₂I₂))
          have h1 := hle_η (x₁, t) (hN₂I₂_sub_NI hp_N₂I₂)
          have h2 := hw_ge_ψ (x₁, t) hp_R₀I₀
          have h0 : η (x₁, t₁) - (ψ (x₁, t₁) + δ) = 0 := by linarith [heq_η, hw_p₁]
          linarith
        have hderiv_eq : deriv (fun t ↦ η (x₁, t)) t₁ = deriv (fun t ↦ ψ (x₁, t)) t₁ := by
          have hd1 : DifferentiableAt ℝ (fun t ↦ η (x₁, t)) t₁ :=
            differentiableAt_snd_of_contDiffOn hI₁ hη hxI₁
          have hd_ψ : DifferentiableAt ℝ (fun t ↦ ψ (x₁, t)) t₁ :=
            differentiableAt_snd_of_contDiffOn hI hψ_cd (hR₀I₀_sub_NI hp₁_R₀I₀)
          have hd2 : DifferentiableAt ℝ (fun t ↦ ψ (x₁, t) + δ) t₁ := hd_ψ.add_const δ
          have h0 : deriv (fun t ↦ η (x₁, t) - (ψ (x₁, t) + δ)) t₁ = 0 :=
            IsLocalMin.deriv_eq_zero (f := fun t ↦ η (x₁, t) - (ψ (x₁, t) + δ)) hmin_t
          have hderiv_sub : deriv (fun t ↦ η (x₁, t) - (ψ (x₁, t) + δ)) t₁ =
              deriv (fun t ↦ η (x₁, t)) t₁ - deriv (fun t ↦ ψ (x₁, t) + δ) t₁ :=
            deriv_sub hd1 hd2
          have hderiv_ψ_δ : deriv (fun t ↦ ψ (x₁, t) + δ) t₁ = deriv (fun t ↦ ψ (x₁, t)) t₁ :=
            deriv_add_const δ
          linarith
        have hbnd_w_2 := bdd_diffQuot_patchTestFun_any hα0 hα1.le
          (hasSubAlphaGrowth_of_bdd hα0 (fun x t ht ↦ hw_bnd_clean (x, t) ⟨trivial, ht⟩))
          hr₂ (Set.Ioo_subset_Icc_self (subset_spatialProj_prod_Ioo hopen hbdd hΩ₁).2)
          (hη.mono (hcl₂_sub.trans (Set.prod_mono Set.inter_subset_left Set.inter_subset_left)))
        obtain ⟨r₁_loc, hr₁_loc, hcb₁_sub⟩ := exists_closed_nbhdCyl_subset
          Metric.isOpen_ball isOpen_Ioo hp₁_R₀I₀
        have hφEps_out_gr : HasSubAlphaGrowth α (t₀ - r₀) (t₀ + r₀) φEps_out := by
          refine hasSubAlphaGrowth_of_bdd (M := M_tot) hα0 fun x t ht ↦ ?_
          dsimp [φEps_out]
          split_ifs with hp_in
          · have h1 : ‖ψ (x, t)‖ ≤ Mψ := hMψ (x, t) (subset_closure hp_in)
            rw [Real.norm_eq_abs] at h1
            dsimp [M_tot]
            linarith [le_max_right M_g Mψ]
          · have h1 := hφEps_bnd (x, t) ⟨trivial, ht⟩
            dsimp [φEps] at h1
            rwa [ite_eq_right hp_in] at h1
        have hbnd_φEps_loc := bdd_diffQuot_patchTestFun_any (x₀ := x₁) (t₀ := t₁) hα0 hα1.le
          hφEps_out_gr hr₁_loc (Set.Ioo_subset_Icc_self hp₁_R₀I₀.2)
          (hψ_cd.mono (by
            rw [closure_nbhdCyl_eq x₁ t₁ hr₁_loc]
            exact hcb₁_sub.trans hR₀I₀_sub_NI))
        have hpatch_loc_eq :
            patchTestFun φEps_out (Metric.ball x₁ r₁_loc) (Set.Ioo (t₁ - r₁_loc) (t₁ + r₁_loc)) ψ =
              patchTestFun φEps R₀ I₀ ψ := by
          rw [hpatch_φEps_eq]
          ext p
          rw [patchTestFun_def]
          dsimp [φEps_out]
          split_ifs with hp_loc hp_R₀I₀
          · rfl
          · exfalso
            have hsub : Metric.ball x₁ r₁_loc ×ˢ Set.Ioo (t₁ - r₁_loc) (t₁ + r₁_loc) ⊆
                R₀ ×ˢ I₀ := by
              have h := subset_closure (s := nbhdCyl x₁ t₁ r₁_loc)
              rw [closure_nbhdCyl_eq x₁ t₁ hr₁_loc] at h
              exact h.trans hcb₁_sub
            exact hp_R₀I₀ (hsub hp_loc)
          · rfl
          · rfl
        have hbnd_φEps_1_below : BddBelow ((fun y ↦ (patchTestFun φEps R₀ I₀ ψ (y, t₁) -
            patchTestFun φEps R₀ I₀ ψ (x₁, t₁)) / ‖x₁ - y‖ ^ α) '' {y | y ≠ x₁}) := by
          rw [← hpatch_loc_eq]
          exact hbnd_φEps_loc.2
        have hlap_φ_le_w2 :
            nonlocalInfLap α (patchTestFun φEps R₀ I₀ ψ) x₁ t₁ ≤
              nonlocalInfLap α (patchTestFun w N₂ I₂ η) x₁ t₁ := by
          have h0_φ : patchTestFun φEps R₀ I₀ ψ (x₁, t₁) = ψ (x₁, t₁) :=
            patchTestFun_of_mem hp₁_R₀I₀
          have h0_w2 : patchTestFun w N₂ I₂ η (x₁, t₁) = ψ (x₁, t₁) + δ := by
            rw [patchTestFun_of_mem (mem_nbhdCyl_self x₁ t₁ hr₂), heq_η, hw_p₁]
          have h := nonlocalInfLap_le_of_quot_add_le (c := 0) le_rfl (fun y _ ↦ ?_)
            hbnd_φEps_1_below hbnd_w_2.1
          · linarith
          · have hleft : patchTestFun φEps R₀ I₀ ψ (y, t₁) + δ ≤ w (y, t₁) := by
              have hpt_le_φ : patchTestFun φEps R₀ I₀ ψ (y, t₁) ≤ φEps (y, t₁) := by
                rw [hpatch_φEps_eq]
                dsimp [φEps_out, φEps]
                split_ifs
                · exact le_max_left _ _
                · exact le_rfl
              by_cases hy_Br : (y, t₁) ∈ B_r
              · have hy_in : (y, t₁) ∈ R₀ ×ˢ I₀ := hcl_Br_sub_R₀I₀ (subset_closure hy_Br)
                rw [hpatch_φEps_eq]
                dsimp [φEps_out]
                rw [ite_eq_left hy_in]
                exact hw_ge_ψ (y, t₁) hy_in
              · rw [hw_eq_of_notMem_Br (y, t₁) hy_Br]
                have hy_slab : (y, t₁) ∈ Set.univ ×ˢ Set.Icc (t₀ - r₀) (t₀ + r₀) :=
                  ⟨trivial, Set.Ioo_subset_Icc_self hp₁_R₀I₀.2⟩
                linarith [hgap_annulus (y, t₁) ⟨hy_slab, hy_Br⟩]
            have hpt_le : patchTestFun φEps R₀ I₀ ψ (y, t₁) + δ ≤
                patchTestFun w N₂ I₂ η (y, t₁) := by
              by_cases hyN₂ : y ∈ N₂
              · have hy_N₂I₂ : (y, t₁) ∈ N₂ ×ˢ I₂ := ⟨hyN₂, (mem_nbhdCyl_self x₁ t₁ hr₂).2⟩
                rw [patchTestFun_of_mem hy_N₂I₂]
                exact hleft.trans (hle_η (y, t₁) (hN₂I₂_sub_NI hy_N₂I₂))
              · have hy_nN₂I₂ : (y, t₁) ∉ N₂ ×ˢ I₂ := fun h ↦ hyN₂ h.1
                rw [patchTestFun_of_notMem hy_nN₂I₂]
                exact hleft
            rw [h0_φ, h0_w2, add_zero]
            exact div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) α)
        have hlap_w2_le_w1' :
            nonlocalInfLap α (patchTestFun w N₂ I₂ η) x₁ t₁ ≤
              nonlocalInfLap α (patchTestFun w N₁ I₁ η) x₁ t₁ :=
          nonlocalInfLap_patchTestFun_mono_domain hN₂I₂_sub_NI
            (mem_nbhdCyl_self x₁ t₁ hr₂) hle_η hbnd_w_2.2 hSN₁
        have hp₁_ineq' :
            deriv (fun t ↦ ψ (x₁, t)) t₁ -
              nonlocalInfLap α (patchTestFun φEps R₀ I₀ ψ) x₁ t₁ < 0 :=
          hBr_neg (x₁, t₁) hp₁_Br
        calc deriv (fun t ↦ η (x₁, t)) t₁ - nonlocalInfLap α (patchTestFun w N₁ I₁ η) x₁ t₁
            = deriv (fun t ↦ ψ (x₁, t)) t₁ - nonlocalInfLap α (patchTestFun w N₁ I₁ η) x₁ t₁ := by
              rw [hderiv_eq]
          _ ≤ deriv (fun t ↦ ψ (x₁, t)) t₁ - nonlocalInfLap α (patchTestFun w N₂ I₂ η) x₁ t₁ := by
              linarith [hlap_w2_le_w1']
          _ ≤ deriv (fun t ↦ ψ (x₁, t)) t₁ -
              nonlocalInfLap α (patchTestFun φEps R₀ I₀ ψ) x₁ t₁ := by
              linarith [hlap_φ_le_w2]
          _ ≤ 0 := hp₁_ineq'.le
    have hw_mem : w ∈ perronLowerClass α Ω g := by
      refine mem_perronLowerClass_iff.2 ⟨⟨max Mf (Mψ + 1), hw_bnd_clean⟩, hw_sub, hw_cont,
        fun ξ₀ hξ₀ ↦ ?_, fun p hp ↦ ?_⟩
      · have hcompl := frontier_subset_parabolicDomain_diff hopen hbdd hξ₀
        have hev_eq : ∀ᶠ p in 𝓝[Ω] ξ₀, w p = f p := by
          have hξ₀_ncl : ξ₀ ∉ closure B_r := fun hcl ↦ hcompl.2
            (hR₀I₀_sub_Ω (hcl_Br_sub_R₀I₀ hcl))
          rw [eventually_nhdsWithin_iff]
          refine Filter.Eventually.mono (isClosed_closure.isOpen_compl.mem_nhds hξ₀_ncl)
            fun p hp_ncl _ ↦ ?_
          exact hw_eq_of_notMem_Br p (fun h ↦ hp_ncl (subset_closure h))
        rw [Filter.limsup_congr hev_eq]
        exact hbdy_f ξ₀ hξ₀
      · have hp_nBr : p ∉ B_r := fun h ↦ hp.2 (hR₀I₀_sub_Ω (hcl_Br_sub_R₀I₀ (subset_closure h)))
        rw [hw_eq_of_notMem_Br p hp_nBr]
        exact hcompl_f p hp
    have hw_le_v : w (x₀, t₀) ≤ v (x₀, t₀) := by
      dsimp [v]
      rw [lowerPerronSol_def, pointwiseSupFun_def]
      exact le_csSup ⟨M_g, (by
        rintro _ ⟨u, hu, rfl⟩
        exact mem_perronLowerClass_le hα0 hα1
          hne hopen hbdd hg_cont hg_bdd hg_lim hu (subset_parabolicDomain hopen hbdd hΩ))⟩
        ⟨w, hw_mem, rfl⟩
    have hw_gt_v : v (x₀, t₀) < w (x₀, t₀) := by
      have h0_R₀I₀ : (x₀, t₀) ∈ R₀ ×ˢ I₀ := mem_nbhdCyl_self x₀ t₀ hr₀
      dsimp [w]
      rw [ite_eq_left h0_R₀I₀]
      have h1 : ψ (x₀, t₀) + δ ≤ max (f (x₀, t₀)) (ψ (x₀, t₀) + δ) := le_max_right _ _
      linarith
    exact not_le.2 hw_gt_v hw_le_v

/-- Lemma 3.4 (`\label{lem:subissup}`, subsolution part): If $\overline{H}_g$ is continuous on
$\Omega \cup \partial_p \Omega$ and every point of the reduced boundary $\partial_p \Omega$ admits
upper-class attainment of $g$ continuous on $\Omega \cup \partial_p \Omega$, then
$\overline{H}_g$ is a viscosity subsolution of $\partial_t u - (\mathcal{L}_\infty)^\alpha u = 0$
in $\Omega$. -/
theorem isViscositySubsol_upperPerronSol {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hne : Ω.Nonempty) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M_g L : ℝ}
    (hg_cont : ContinuousOn g (parabolicDomain Ω \ Ω))
    (hg_bdd : ∀ p ∈ parabolicDomain Ω \ Ω, |g p| ≤ M_g)
    (hg_lim : Tendsto g (atSpatialInf (timeInf Ω) (timeSup Ω)) (𝓝 L))
    (hv_cont : ContinuousOn (upperPerronSol α Ω g) (Ω ∪ reducedBoundary Ω))
    (hbdy_attain : ∀ ξ₀ ∈ reducedBoundary Ω, ∀ ε > 0,
      ∃ v ∈ perronUpperClass α Ω g,
        ContinuousOn v (Ω ∪ reducedBoundary Ω) ∧ v ξ₀ < g ξ₀ + ε) :
    IsViscositySubsol α Ω 0 (upperPerronSol α Ω g) := by
  have hneg_g_bdd : ∀ q ∈ parabolicDomain Ω \ Ω, |(-g) q| ≤ M_g := fun q hq ↦ by
    simpa using hg_bdd q hq
  have hv_neg_cont : ContinuousOn (lowerPerronSol α Ω (-g)) (Ω ∪ reducedBoundary Ω) := by
    refine hv_cont.neg.congr fun p hp ↦ ?_
    have hp_parab : p ∈ parabolicDomain Ω := by
      rcases hp with hpΩ | hp_red
      · exact subset_parabolicDomain hopen hbdd hpΩ
      · exact (frontier_subset_parabolicDomain_diff hopen hbdd hp_red.1).1
    have h1 := neg_upperPerronSol_eq_lowerPerronSol_neg
      hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hp_parab
    simp only [Pi.neg_apply]
    linarith
  have hbdy_neg : ∀ ξ₀ ∈ reducedBoundary Ω, ∀ ε > 0,
      ∃ u ∈ perronLowerClass α Ω (-g),
        ContinuousOn u (Ω ∪ reducedBoundary Ω) ∧ (-g) ξ₀ - ε < u ξ₀ := by
    intro ξ₀ hξ₀ ε hε
    obtain ⟨v, hv, hcont_v_un, hv_lt⟩ := hbdy_attain ξ₀ hξ₀ ε hε
    obtain ⟨⟨Mv, hMv⟩, hsup_v, hcont_v, hbdy_v, hcompl_v⟩ := mem_perronUpperClass_iff.1 hv
    refine ⟨-v, ?_, hcont_v_un.neg, by simp only [Pi.neg_apply]; linarith⟩
    have hv_sub : IsViscositySubsol α Ω 0 (-v) := by
      rw [isViscositySupersol_def, neg_zero] at hsup_v
      exact hsup_v
    refine mem_perronLowerClass_iff.2
      ⟨⟨Mv, fun q hq ↦ by simpa using hMv q hq⟩, hv_sub,
      hcont_v.neg, fun ξ₁ hξ₁ ↦ ?_, fun q hq ↦ neg_le_neg (hcompl_v q hq)⟩
    · have hlim_v := hbdy_v ξ₁ hξ₁
      rw [Filter.limsup_eq]
      rw [Filter.liminf_eq] at hlim_v
      have h := Real.sInf_neg {a : ℝ | ∀ᶠ q in 𝓝[Ω] ξ₁, a ≤ v q}
      have heq_set : {a : ℝ | ∀ᶠ q in 𝓝[Ω] ξ₁, (-v) q ≤ a} =
          -{a : ℝ | ∀ᶠ q in 𝓝[Ω] ξ₁, a ≤ v q} := by
        ext a; simp only [Set.mem_ofPred_eq, Set.mem_neg, Pi.neg_apply, neg_le]
      rw [heq_set, h]
      exact neg_le_neg hlim_v
  have hsup_neg := isViscositySupersol_lowerPerronSol hα0 hα1 hne hopen hbdd
    hg_cont.neg hneg_g_bdd hg_lim.neg hv_neg_cont hbdy_neg
  rw [isViscositySupersol_def, neg_zero] at hsup_neg
  have heq_on_slab : ∀ p ∈ parabolicDomain Ω,
      upperPerronSol α Ω g p = (-lowerPerronSol α Ω (-g)) p := fun p hp ↦ by
    have h1 := neg_upperPerronSol_eq_lowerPerronSol_neg
      hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim hp
    simp only [Pi.neg_apply]
    linarith
  refine ⟨upperSemicontinuousOn_congr hsup_neg.1
      (fun p hp ↦ heq_on_slab p (subset_parabolicDomain hopen hbdd hp)),
    hasSubAlphaGrowth_of_bdd hα0 (fun x t ht ↦
      abs_upperPerronSol_le hα0 hα1 hne hopen hbdd hg_cont hg_bdd hg_lim
        (p := (x, t)) ⟨trivial, ht⟩),
    ?_⟩
  intro x₀ t₀ hΩ N I hN hI hxI hsubΩ φ hφ heq hle hSN
  have h0_eq : (-lowerPerronSol α Ω (-g)) (x₀, t₀) = upperPerronSol α Ω g (x₀, t₀) :=
    (heq_on_slab (x₀, t₀) (subset_parabolicDomain hopen hbdd hΩ)).symm
  have hle0 : ∀ p ∈ N ×ˢ I, (-lowerPerronSol α Ω (-g)) p ≤ φ p := fun p hp ↦ by
    rw [← heq_on_slab p (subset_parabolicDomain hopen hbdd (hsubΩ hp))]
    exact hle p hp
  have hSN0 : BddAbove ((fun y ↦ (patchTestFun (-lowerPerronSol α Ω (-g)) N I φ (y, t₀) -
      patchTestFun (-lowerPerronSol α Ω (-g)) N I φ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) := by
    obtain ⟨Mb, hMb⟩ := hSN
    refine ⟨Mb, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have h1 := hMb ⟨y, hy, rfl⟩
    dsimp only at h1 ⊢
    rw [patchTestFun_of_mem hxI, heq, ← h0_eq] at h1 ⊢
    have ht₀_slab := (subset_parabolicDomain hopen hbdd hΩ).2
    by_cases hyN : y ∈ N
    · rw [patchTestFun_of_mem ⟨hyN, hxI.2⟩] at h1
      rw [patchTestFun_of_mem ⟨hyN, hxI.2⟩]
      exact h1
    · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1),
        heq_on_slab (y, t₀) ⟨trivial, ht₀_slab⟩] at h1
      rw [patchTestFun_of_notMem (fun h ↦ hyN h.1)]
      exact h1
  have hsub0 := hsup_neg.2.2 x₀ t₀ hΩ N I hN hI hxI hsubΩ φ hφ (heq.trans h0_eq.symm) hle0 hSN0
  have hlap_eq : nonlocalInfLap α (patchTestFun (-lowerPerronSol α Ω (-g)) N I φ) x₀ t₀ =
      nonlocalInfLap α (patchTestFun (upperPerronSol α Ω g) N I φ) x₀ t₀ := by
    have ht₀_slab := (subset_parabolicDomain hopen hbdd hΩ).2
    have hpt_eq : ∀ y : EuclideanSpace ℝ (Fin n),
        patchTestFun (-lowerPerronSol α Ω (-g)) N I φ (y, t₀) =
          patchTestFun (upperPerronSol α Ω g) N I φ (y, t₀) := by
      intro y
      by_cases hyN : y ∈ N
      · rw [patchTestFun_of_mem ⟨hyN, hxI.2⟩, patchTestFun_of_mem ⟨hyN, hxI.2⟩]
      · rw [patchTestFun_of_notMem (fun h ↦ hyN h.1), patchTestFun_of_notMem (fun h ↦ hyN h.1)]
        exact (heq_on_slab (y, t₀) ⟨trivial, ht₀_slab⟩).symm
    rw [nonlocalInfLap_def, nonlocalInfLap_def, nonlocalInfLapPos_def, nonlocalInfLapPos_def,
      nonlocalInfLapNeg_def, nonlocalInfLapNeg_def]
    simp only [hpt_eq]
  linarith

end PerronEnvelopeViscosity

end Papers.arxiv_2609_11311
