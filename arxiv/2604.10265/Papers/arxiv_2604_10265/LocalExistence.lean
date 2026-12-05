module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rezounenko, "On the
   non-uniqueness of continuous solutions to differential equations with a discrete
   state-dependent delay", arXiv:2604.10265, https://arxiv.org/abs/2604.10265. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_10265.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Local Existence and Uniform Ball Confinement for State-Dependent Delay Equations

Formalization of the local existence and uniform a priori ball confinement results invoked in
Section 1 (lines 147–150) and Section 3 (Proof of Proposition 2, lines 809–812) of Rezounenko
(`arXiv:2604.10265`) for the autonomous state-dependent delay differential equation
$$\dot{x}(t) = F\bigl(x(t),\, x(t - g(x(t)))\bigr), \qquad x(\theta) = \varphi(\theta)
  \quad (\theta \in [-h, 0]).$$

## Main declarations

All declarations reside in `Papers.arxiv_2604_10265`:

* Uniform a priori ball confinement and Lipschitz regularity on a uniform horizon:
  * `exists_uniform_horizon_of_continuousOn`
* Local existence of continuous SDD solutions via Schauder's fixed-point theorem and Arzelà–Ascoli:
  * `exists_isSDDSolOn_local`
* Combined local existence and uniform ball confinement for all continuous solutions:
  * `exists_isSDDSolOn_and_ball_confinement`
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped BoundedContinuousFunction NNReal Topology

namespace Papers.arxiv_2604_10265

section UniformHorizon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- **Uniform a priori ball confinement (Section 3, lines 809–812)**: Given
$D \in \mathcal{N}(\varphi(0))$, $h \ge 0$, continuous initial data $\varphi \colon [-h, 0] \to D$,
continuous delay $g \colon D \to [0, h]$, and continuous $F \colon D \times D \to E$, there exist
uniform constants $\widetilde{\alpha} > 0$, $\widetilde{\beta} > 0$, and $M > 0$ such that
$\overline{B}(\varphi(0), \widetilde{\beta}) \subseteq D$, $\|F(u, v)\| \le M$ on $K \times K$ for
$K = \overline{B}(\varphi(0), \widetilde{\beta}) \cup \varphi([-h, 0])$, and **every** continuous
SDD solution $x$ on $[-h, T]$ ($T \ge 0$) satisfies $\|x(t) - \varphi(0)\| \le \widetilde{\beta}$
and $\|x(t_1) - x(t_2)\| \le M |t_1 - t_2|$ for all
$t, t_1, t_2 \in [0, \min(T, \widetilde{\alpha})]$. -/
theorem exists_uniform_horizon_of_continuousOn
    {D : Set E} {F : E → E → E} {g : E → ℝ} {h : ℝ} {φ : ℝ → E}
    (hh : 0 ≤ h) (hD : D ∈ 𝓝 (φ 0))
    (hφ_cont : ContinuousOn φ (Icc (-h) 0)) (hφ_maps : MapsTo φ (Icc (-h) 0) D)
    (hg_cont : ContinuousOn g D) (hg_maps : MapsTo g D (Icc 0 h))
    (hF_cont : ContinuousOn (Function.uncurry F) (D ×ˢ D)) :
    ∃ αTilde > 0, ∃ βTilde > 0, ∃ M > 0,
      closedBall (φ 0) βTilde ⊆ D ∧
      (∀ u ∈ closedBall (φ 0) βTilde ∪ φ '' Icc (-h) 0,
        ∀ v ∈ closedBall (φ 0) βTilde ∪ φ '' Icc (-h) 0,
        ‖F u v‖ ≤ M) ∧
      ∀ {T : ℝ} {x : ℝ → E}, 0 ≤ T → IsSDDSolOn D F g h φ T x →
        (∀ t ∈ Icc 0 (min T αTilde), x t ∈ closedBall (φ 0) βTilde) ∧
        (∀ t₁ ∈ Icc 0 (min T αTilde), ∀ t₂ ∈ Icc 0 (min T αTilde),
          ‖x t₁ - x t₂‖ ≤ M * |t₁ - t₂|) := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hD
  let K : Set E := closedBall (φ 0) r ∪ φ '' Icc (-h) 0
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (φ 0) r).union (isCompact_Icc.image_of_continuousOn hφ_cont)
  have hK_sub : K ⊆ D := union_subset hr_sub (image_subset_iff.mpr hφ_maps)
  have hKK_ne : (K ×ˢ K).Nonempty :=
    ⟨(φ 0, φ 0), Or.inl (mem_closedBall_self hr_pos.le), Or.inl (mem_closedBall_self hr_pos.le)⟩
  obtain ⟨p₀, _, hp₀_max⟩ := (hK_comp.prod hK_comp).exists_isMaxOn hKK_ne
    (hF_cont.norm.mono (prod_mono hK_sub hK_sub))
  let M : ℝ := max ‖Function.uncurry F p₀‖ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hF_bound : ∀ u ∈ K, ∀ v ∈ K, ‖F u v‖ ≤ M := by
    intro u hu v hv
    have h1 : ‖Function.uncurry F (u, v)‖ ≤ ‖Function.uncurry F p₀‖ := hp₀_max ⟨hu, hv⟩
    exact h1.trans (le_max_left _ _)
  let αTilde : ℝ := r / M
  have hα_pos : 0 < αTilde := div_pos hr_pos hM_pos
  refine ⟨αTilde, hα_pos, r, hr_pos, M, hM_pos, hr_sub, hF_bound, ?_⟩
  intro T x hT hx
  let T₁ : ℝ := min T αTilde
  have hT₁_nonneg : 0 ≤ T₁ := le_min hT hα_pos.le
  have hT₁_le_T : T₁ ≤ T := min_le_left T αTilde
  have hT₁_le_α : T₁ ≤ αTilde := min_le_right T αTilde
  have hx_cont : ContinuousOn x (Icc 0 T₁) :=
    hx.continuousOn.mono (Icc_subset_Icc (neg_nonpos.mpr hh) hT₁_le_T)
  have hball : ∀ t ∈ Icc 0 T₁, x t ∈ closedBall (φ 0) r := by
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := {t ∈ Icc 0 T₁ | r < ‖x t - φ 0‖}
    have hS_ne : S.Nonempty := by
      obtain ⟨t, ht, hdist⟩ := hnot
      rw [mem_closedBall, dist_eq_norm, not_le] at hdist
      exact ⟨t, ht, hdist⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
    let tstar : ℝ := sInf S
    have htstar_ge : 0 ≤ tstar := le_csInf hS_ne fun _ ht ↦ ht.1.1
    have htstar_le : tstar ≤ T₁ := by
      obtain ⟨t, ht⟩ := hS_ne
      exact (csInf_le hS_bdd ht).trans ht.1.2
    have hle_before : ∀ u ∈ Ico 0 tstar, ‖x u - φ 0‖ ≤ r := by
      intro u hu
      by_contra hgt
      push Not at hgt
      exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hu.1, hu.2.le.trans htstar_le⟩, hgt⟩) hu.2
    have hle_tstar : ‖x tstar - φ 0‖ ≤ r := by
      rcases eq_or_lt_of_le htstar_ge with h0 | hpos
      · rw [← h0, hx.apply_zero hh, sub_self, norm_zero]
        exact hr_pos.le
      · have hne : (𝓝[Ico 0 tstar] tstar).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp
            (by rw [closure_Ico hpos.ne]; exact ⟨hpos.le, le_rfl⟩)
        have hcwa : ContinuousWithinAt (fun u ↦ ‖x u - φ 0‖) (Ico 0 tstar) tstar :=
          ((hx_cont tstar ⟨htstar_ge, htstar_le⟩).sub continuousWithinAt_const).norm.mono
            (Ico_subset_Icc_self.trans (Icc_subset_Icc_right htstar_le))
        exact le_of_tendsto hcwa.tendsto
          (eventually_mem_nhdsWithin.mono fun u hu ↦ hle_before u hu)
    have hle_Icc : ∀ u ∈ Icc 0 tstar, ‖x u - φ 0‖ ≤ r := by
      intro u hu
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · exact hle_tstar
      · exact hle_before u ⟨hu.1, hlt⟩
    have hderiv_bound : ∀ u ∈ Ico 0 tstar, ‖F (x u) (x (sddDelayedArg g x u))‖ ≤ M := by
      intro u hu
      have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.le.trans (htstar_le.trans hT₁_le_T)⟩
      have hxu_K : x u ∈ K := Or.inl (by
        rw [mem_closedBall, dist_eq_norm]
        exact hle_Icc u ⟨hu.1, hu.2.le⟩)
      have hs_mem : sddDelayedArg g x u ∈ Icc (-h) T := hx.mapsTo_delayedArg huT
      have hgu_nonneg : 0 ≤ g (x u) :=
        (hg_maps (hx.mapsTo_domain ⟨(neg_nonpos.mpr hh).trans huT.1, huT.2⟩)).1
      have hs_le_u : sddDelayedArg g x u ≤ u := by
        simp only [sddDelayedArg_apply]
        linarith
      have hxs_K : x (sddDelayedArg g x u) ∈ K := by
        rcases le_or_gt (sddDelayedArg g x u) 0 with hs0 | hs0
        · rw [hx.eqOn_history ⟨hs_mem.1, hs0⟩]
          exact Or.inr ⟨sddDelayedArg g x u, ⟨hs_mem.1, hs0⟩, rfl⟩
        · exact Or.inl (by
            rw [mem_closedBall, dist_eq_norm]
            exact hle_Icc (sddDelayedArg g x u) ⟨hs0.le, hs_le_u.trans hu.2.le⟩)
      exact hF_bound (x u) hxu_K (x (sddDelayedArg g x u)) hxs_K
    have hmvt := norm_image_sub_le_of_norm_deriv_right_le_segment
      (hx_cont.mono (Icc_subset_Icc_right htstar_le))
      (fun u hu ↦ hx.hasDerivWithinAt_Ici u ⟨hu.1, hu.2.trans_le (htstar_le.trans hT₁_le_T)⟩)
      hderiv_bound tstar ⟨htstar_ge, le_rfl⟩
    rw [hx.apply_zero hh, sub_zero] at hmvt
    rcases eq_or_lt_of_le htstar_le with h_eq | htstar_lt
    · obtain ⟨t, ht, hdist⟩ := hnot
      rw [mem_closedBall, dist_eq_norm, not_le] at hdist
      exact not_lt_of_ge (hle_Icc t (h_eq ▸ ht)) hdist
    · have hMt_lt : M * tstar < r := by
        have h1 : tstar < r / M := htstar_lt.trans_le hT₁_le_α
        rwa [lt_div_iff₀' hM_pos] at h1
      have hcwa_r : ContinuousWithinAt (fun u ↦ ‖x u - φ 0‖) (Icc 0 T₁) tstar :=
        ((hx_cont tstar ⟨htstar_ge, htstar_lt.le⟩).sub continuousWithinAt_const).norm
      have hev : ∀ᶠ u in 𝓝[Icc 0 T₁] tstar, ‖x u - φ 0‖ < r :=
        hcwa_r.eventually (Iio_mem_nhds (hmvt.trans_lt hMt_lt))
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev
      let b : ℝ := min T₁ (tstar + δ / 2)
      have htstar_lt_b : tstar < b := lt_min htstar_lt (by linarith)
      have hb_le : ∀ u ∈ Icc 0 b, ‖x u - φ 0‖ ≤ r := by
        intro u hu
        rcases le_or_gt u tstar with hut | hut
        · exact hle_Icc u ⟨hu.1, hut⟩
        · have hu_ball : u ∈ ball tstar δ := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hut)]
            have hub : u ≤ tstar + δ / 2 := hu.2.trans (min_le_right _ _)
            linarith
          exact (hδ_sub ⟨hu_ball, ⟨hu.1, hu.2.trans (min_le_left _ _)⟩⟩).le
      have hb_le_sInf : b ≤ tstar := le_csInf hS_ne fun u hu ↦ by
        by_contra hlt_b
        push Not at hlt_b
        exact not_lt_of_ge (hb_le u ⟨hu.1.1, hlt_b.le⟩) hu.2
      linarith
  refine ⟨hball, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  have hderiv_all : ∀ u ∈ Icc 0 T₁, ‖F (x u) (x (sddDelayedArg g x u))‖ ≤ M := by
    intro u hu
    have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans hT₁_le_T⟩
    have hxu_K : x u ∈ K := Or.inl (hball u hu)
    have hs_mem : sddDelayedArg g x u ∈ Icc (-h) T := hx.mapsTo_delayedArg huT
    have hgu_nonneg : 0 ≤ g (x u) :=
      (hg_maps (hx.mapsTo_domain ⟨(neg_nonpos.mpr hh).trans huT.1, huT.2⟩)).1
    have hs_le_u : sddDelayedArg g x u ≤ u := by
      simp only [sddDelayedArg_apply]
      linarith
    have hxs_K : x (sddDelayedArg g x u) ∈ K := by
      rcases le_or_gt (sddDelayedArg g x u) 0 with hs0 | hs0
      · rw [hx.eqOn_history ⟨hs_mem.1, hs0⟩]
        exact Or.inr ⟨sddDelayedArg g x u, ⟨hs_mem.1, hs0⟩, rfl⟩
      · exact Or.inl (hball (sddDelayedArg g x u) ⟨hs0.le, hs_le_u.trans hu.2⟩)
    exact hF_bound (x u) hxu_K (x (sddDelayedArg g x u)) hxs_K
  have hlip : LipschitzOnWith (Real.toNNReal M) x (Icc 0 T₁) :=
    (convex_Icc 0 T₁).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun u hu ↦ (hx.hasDerivWithinAt_Icc hh hF_cont hg_cont u ⟨hu.1, hu.2.trans hT₁_le_T⟩).mono
        (Icc_subset_Icc_right hT₁_le_T))
      fun u hu ↦ NNReal.le_toNNReal_of_coe_le (hderiv_all u hu)
  have hdist := hlip.dist_le_mul t₁ ht₁ t₂ ht₂
  rwa [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal M hM_pos.le] at hdist

end UniformHorizon

section LocalExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [ProperSpace E]

private noncomputable def extendSDDTraj (φ : ℝ → E) {αTilde : ℝ} (hα : 0 < αTilde)
    (u : Icc (0 : ℝ) αTilde →ᵇ E) (t : ℝ) : E :=
  if t ≤ 0 then φ t else u (projIcc 0 αTilde hα.le t)

omit [NormedSpace ℝ E] [CompleteSpace E] [ProperSpace E] in
private lemma extendSDDTraj_of_nonpos (φ : ℝ → E) {αTilde : ℝ} (hα : 0 < αTilde)
    (u : Icc (0 : ℝ) αTilde →ᵇ E) {t : ℝ} (ht : t ≤ 0) :
    extendSDDTraj φ hα u t = φ t :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

omit [NormedSpace ℝ E] [CompleteSpace E] [ProperSpace E] in
private lemma extendSDDTraj_of_Icc (φ : ℝ → E) {αTilde : ℝ} (hα : 0 < αTilde)
    {u : Icc (0 : ℝ) αTilde →ᵇ E} (hu0 : u ⟨0, ⟨le_rfl, hα.le⟩⟩ = φ 0)
    {t : ℝ} (ht : t ∈ Icc 0 αTilde) :
    extendSDDTraj φ hα u t = u ⟨t, ht⟩ := by
  rcases eq_or_lt_of_le ht.1 with rfl | hpos
  · rw [extendSDDTraj_of_nonpos φ hα u le_rfl, hu0]
  · rw [extendSDDTraj, ite_eq_right_iff.mpr (fun h ↦ absurd hpos (not_lt.mpr h)),
      projIcc_of_mem hα.le ht]

omit [NormedSpace ℝ E] [CompleteSpace E] [ProperSpace E] in
private lemma continuousOn_extendSDDTraj {φ : ℝ → E} {h αTilde : ℝ} (hh : 0 ≤ h) (hα : 0 < αTilde)
    (hφ : ContinuousOn φ (Icc (-h) 0)) {u : Icc (0 : ℝ) αTilde →ᵇ E}
    (hu0 : u ⟨0, ⟨le_rfl, hα.le⟩⟩ = φ 0) :
    ContinuousOn (extendSDDTraj φ hα u) (Icc (-h) αTilde) := by
  have hunion : Icc (-h) αTilde = Icc (-h) 0 ∪ Icc 0 αTilde :=
    (Icc_union_Icc_eq_Icc (neg_nonpos.mpr hh) hα.le).symm
  rw [hunion]
  refine ContinuousOn.union_of_isClosed
    (hφ.congr fun t ht ↦ extendSDDTraj_of_nonpos φ hα u ht.2) ?_ isClosed_Icc isClosed_Icc
  have hc : ContinuousOn (fun t : ℝ ↦ u (projIcc 0 αTilde hα.le t)) (Icc 0 αTilde) :=
    (u.continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := αTilde))).continuousOn
  refine hc.congr fun t ht ↦ ?_
  rw [extendSDDTraj_of_Icc φ hα hu0 ht]
  dsimp only
  rw [projIcc_of_mem hα.le ht]

/-- **Local existence of continuous SDD solutions (Section 1, lines 147–150 & Section 3, lines
809–812)**: Given $D \in \mathcal{N}(\varphi(0))$, $h \ge 0$, continuous initial data
$\varphi \colon [-h, 0] \to D$, continuous delay $g \colon D \to [0, h]$, and continuous
$F \colon D \times D \to E$, there exists $\widetilde{\alpha} > 0$ and a continuous solution $x$
of the autonomous SDD Cauchy problem $\dot{x}(t) = F(x(t), x(t - g(x(t))))$ on
$[-h, \widetilde{\alpha}]$. -/
theorem exists_isSDDSolOn_local
    {D : Set E} {F : E → E → E} {g : E → ℝ} {h : ℝ} {φ : ℝ → E}
    (hh : 0 ≤ h) (hD : D ∈ 𝓝 (φ 0))
    (hφ_cont : ContinuousOn φ (Icc (-h) 0)) (hφ_maps : MapsTo φ (Icc (-h) 0) D)
    (hg_cont : ContinuousOn g D) (hg_maps : MapsTo g D (Icc 0 h))
    (hF_cont : ContinuousOn (Function.uncurry F) (D ×ˢ D)) :
    ∃ αTilde > 0, ∃ x : ℝ → E, IsSDDSolOn D F g h φ αTilde x := by
  obtain ⟨α₀, hα₀, βTilde, hβ, M, hM, hball_sub, hF_bound, _⟩ :=
    exists_uniform_horizon_of_continuousOn hh hD hφ_cont hφ_maps hg_cont hg_maps hF_cont
  let αTilde : ℝ := min α₀ (βTilde / M)
  have hα : 0 < αTilde := lt_min hα₀ (div_pos hβ hM)
  let I := Icc (0 : ℝ) αTilde
  let t₀ : I := ⟨0, ⟨le_rfl, hα.le⟩⟩
  let B : Set E := closedBall (φ 0) βTilde
  let K : Set E := B ∪ φ '' Icc (-h) 0
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (φ 0) βTilde).union (isCompact_Icc.image_of_continuousOn hφ_cont)
  have hK_sub : K ⊆ D := union_subset hball_sub (image_subset_iff.mpr hφ_maps)
  let A : Set (I →ᵇ E) := {u : I →ᵇ E |
    u t₀ = φ 0 ∧ (∀ t : I, u t ∈ B) ∧ ∀ t₁ t₂ : I, ‖u t₁ - u t₂‖ ≤ M * dist t₁ t₂}
  have hA_ne : A.Nonempty := by
    refine ⟨BoundedContinuousFunction.const I (φ 0), rfl,
      fun _ ↦ mem_closedBall_self hβ.le, fun t₁ t₂ ↦ ?_⟩
    simp only [BoundedContinuousFunction.const_apply, sub_self, norm_zero]
    exact mul_nonneg hM.le dist_nonneg
  have hA_closed : IsClosed A := by
    have heval : ∀ t : I, Continuous fun u : I →ᵇ E ↦ u t := fun t ↦
      (continuous_apply t).comp BoundedContinuousFunction.continuous_coe
    have h1 : IsClosed {u : I →ᵇ E | u t₀ = φ 0} := isClosed_eq (heval t₀) continuous_const
    have h2 : IsClosed {u : I →ᵇ E | ∀ t : I, u t ∈ B} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun t ↦ isClosed_closedBall.preimage (heval t)
    have h3 : IsClosed {u : I →ᵇ E | ∀ t₁ t₂ : I, ‖u t₁ - u t₂‖ ≤ M * dist t₁ t₂} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun t₁ ↦ isClosed_iInter fun t₂ ↦ isClosed_le ?_ continuous_const
      exact ((heval t₁).sub (heval t₂)).norm
    simpa only [A, Set.ofPred_and] using h1.inter (h2.inter h3)
  have hA_conv : Convex ℝ A := by
    intro u₁ hu₁ u₂ hu₂ a b ha hb hab
    refine ⟨?_, fun t ↦ ?_, fun t₁ t₂ ↦ ?_⟩
    · simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, hu₁.1, hu₂.1]
      rw [← add_smul, hab, one_smul]
    · exact convex_closedBall (φ 0) βTilde (hu₁.2.1 t) (hu₂.2.1 t) ha hb hab
    · simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply]
      calc
        ‖(a • u₁ t₁ + b • u₂ t₁) - (a • u₁ t₂ + b • u₂ t₂)‖
          = ‖a • (u₁ t₁ - u₁ t₂) + b • (u₂ t₁ - u₂ t₂)‖ := by
              congr 1; module
        _ ≤ ‖a • (u₁ t₁ - u₁ t₂)‖ + ‖b • (u₂ t₁ - u₂ t₂)‖ := norm_add_le _ _
        _ = a * ‖u₁ t₁ - u₁ t₂‖ + b * ‖u₂ t₁ - u₂ t₂‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * (M * dist t₁ t₂) + b * (M * dist t₁ t₂) :=
              add_le_add (mul_le_mul_of_nonneg_left (hu₁.2.2 t₁ t₂) ha)
                (mul_le_mul_of_nonneg_left (hu₂.2.2 t₁ t₂) hb)
        _ = (a + b) * (M * dist t₁ t₂) := by ring
        _ = M * dist t₁ t₂ := by rw [hab, one_mul]
  have hA_equi : Equicontinuous ((↑) : A → I → E) := by
    refine (Metric.uniformEquicontinuous_iff.mpr ?_).equicontinuous
    intro ε hε
    refine ⟨ε / M, div_pos hε hM, fun t₁ t₂ hdist u ↦ ?_⟩
    rw [dist_eq_norm]
    calc
      ‖(u : I →ᵇ E) t₁ - (u : I →ᵇ E) t₂‖ ≤ M * dist t₁ t₂ := u.2.2.2 t₁ t₂
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hdist hM
      _ = ε := mul_div_cancel₀ ε hM.ne'
  have hA_comp : IsCompact A :=
    BoundedContinuousFunction.arzela_ascoli₂ B (isCompact_closedBall (φ 0) βTilde) A hA_closed
      (fun u t hu ↦ hu.2.1 t) hA_equi
  have hK_unif : UniformContinuousOn (Function.uncurry F) (K ×ˢ K) :=
    (hK_comp.prod hK_comp).uniformContinuousOn_of_continuous
      (hF_cont.mono (prod_mono hK_sub hK_sub))
  have hg_unif : UniformContinuousOn g B :=
    (isCompact_closedBall (φ 0) βTilde).uniformContinuousOn_of_continuous
      (hg_cont.mono hball_sub)
  have hex_maps : ∀ {u : I →ᵇ E}, u ∈ A →
      MapsTo (extendSDDTraj φ hα u) (Icc (-h) αTilde) K := by
    intro u hu t ht
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [extendSDDTraj_of_nonpos φ hα u ht0]
      exact Or.inr ⟨t, ⟨ht.1, ht0⟩, rfl⟩
    · rw [extendSDDTraj_of_Icc φ hα hu.1 ⟨ht0.le, ht.2⟩]
      exact Or.inl (hu.2.1 ⟨t, ⟨ht0.le, ht.2⟩⟩)
  have hex_del : ∀ {u : I →ᵇ E}, u ∈ A →
      MapsTo (sddDelayedArg g (extendSDDTraj φ hα u)) I (Icc (-h) αTilde) := by
    intro u hu
    have hdom : MapsTo (extendSDDTraj φ hα u) I D :=
      (hex_maps hu).mono (Icc_subset_Icc_left (neg_nonpos.mpr hh)) hK_sub
    exact mapsTo_sddDelayedArg_Icc hdom hg_maps
  let rhsOf (u : I →ᵇ E) (τ : ℝ) : E :=
    F (extendSDDTraj φ hα u τ)
      (extendSDDTraj φ hα u (sddDelayedArg g (extendSDDTraj φ hα u) τ))
  have hrhs_cont : ∀ {u : I →ᵇ E}, u ∈ A → ContinuousOn (rhsOf u) I := by
    intro u hu
    have hex_c := continuousOn_extendSDDTraj hh hα hφ_cont hu.1
    have hex_c0 : ContinuousOn (extendSDDTraj φ hα u) I :=
      hex_c.mono (Icc_subset_Icc_left (neg_nonpos.mpr hh))
    have hdom0 : MapsTo (extendSDDTraj φ hα u) I D :=
      (hex_maps hu).mono (Icc_subset_Icc_left (neg_nonpos.mpr hh)) hK_sub
    have hs_c := continuousOn_sddDelayedArg hex_c0 hg_cont hdom0
    have hdel := hex_del hu
    have hxs_c := hex_c.comp hs_c hdel
    have hxs_d := (hex_maps hu).comp hdel |>.mono Subset.rfl hK_sub
    exact hF_cont.comp (hex_c0.prodMk hxs_c) (hdom0.prodMk hxs_d)
  have hrhs_bound : ∀ {u : I →ᵇ E}, u ∈ A → ∀ τ ∈ I, ‖rhsOf u τ‖ ≤ M := by
    intro u hu τ hτ
    have h1 := hex_maps hu ⟨(neg_nonpos.mpr hh).trans hτ.1, hτ.2⟩
    have h2 := hex_maps hu (hex_del hu hτ)
    exact hF_bound _ h1 _ h2
  have hop_lip : ∀ {u : I →ᵇ E}, u ∈ A → ∀ t₁ t₂ : I,
      ‖(φ 0 + ∫ τ in (0 : ℝ)..t₁.1, rhsOf u τ) - (φ 0 + ∫ τ in (0 : ℝ)..t₂.1, rhsOf u τ)‖ ≤
        M * dist t₁ t₂ := by
    intro u hu t₁ t₂
    have heq : (φ 0 + ∫ τ in (0 : ℝ)..t₁.1, rhsOf u τ) - (φ 0 + ∫ τ in (0 : ℝ)..t₂.1, rhsOf u τ) =
        ∫ τ in t₂.1..t₁.1, rhsOf u τ := by
      have hi1 : IntervalIntegrable (rhsOf u) volume 0 t₁.1 :=
        ((hrhs_cont hu).mono
          (by rw [uIcc_of_le t₁.2.1]; exact Icc_subset_Icc_right t₁.2.2)).intervalIntegrable
      have hi2 : IntervalIntegrable (rhsOf u) volume 0 t₂.1 :=
        ((hrhs_cont hu).mono
          (by rw [uIcc_of_le t₂.2.1]; exact Icc_subset_Icc_right t₂.2.2)).intervalIntegrable
      have hsym : -∫ τ in (0 : ℝ)..t₂.1, rhsOf u τ = ∫ τ in t₂.1..0, rhsOf u τ :=
        (intervalIntegral.integral_symm 0 t₂.1).symm
      rw [add_sub_add_left_eq_sub, sub_eq_add_neg, hsym, add_comm,
        intervalIntegral.integral_add_adjacent_intervals hi2.symm hi1]
    rw [heq]
    have hsub : uIoc t₂.1 t₁.1 ⊆ I := by
      rw [uIoc_eq_union]
      exact union_subset (Ioc_subset_Icc_self.trans (Icc_subset_Icc t₂.2.1 t₁.2.2))
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc t₁.2.1 t₂.2.2))
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (fun τ hτ ↦ hrhs_bound hu τ (hsub hτ))
    have hdist : dist t₁ t₂ = |t₁.1 - t₂.1| := Real.dist_eq t₁.1 t₂.1
    rw [hdist]
    exact hnorm
  classical
  let opFun (u : I →ᵇ E) (t : I) : E :=
    if hu : u ∈ A then φ 0 + ∫ τ in (0 : ℝ)..t.1, rhsOf u τ else φ 0
  have hop_cont_t : ∀ u : I →ᵇ E, Continuous (opFun u) := by
    intro u
    by_cases hu : u ∈ A
    · rw [Metric.continuous_iff]
      intro t₁ ε hε
      refine ⟨ε / M, div_pos hε hM, fun t₂ hdist ↦ ?_⟩
      simp only [opFun, dite_eq_left hu, dist_eq_norm]
      calc
        ‖(φ 0 + ∫ τ in (0 : ℝ)..t₂.1, rhsOf u τ) - (φ 0 + ∫ τ in (0 : ℝ)..t₁.1, rhsOf u τ)‖
          ≤ M * dist t₂ t₁ := hop_lip hu t₂ t₁
        _ < M * (ε / M) := mul_lt_mul_of_pos_left hdist hM
        _ = ε := mul_div_cancel₀ ε hM.ne'
    · have hconst : opFun u = fun _ ↦ φ 0 := funext fun _ ↦ dite_eq_right hu
      rw [hconst]
      exact continuous_const
  have hop_bdd : ∀ u : I →ᵇ E, ∃ C : ℝ, ∀ t₁ t₂ : I, dist (opFun u t₁) (opFun u t₂) ≤ C := by
    intro u
    by_cases hu : u ∈ A
    · refine ⟨M * αTilde, fun t₁ t₂ ↦ ?_⟩
      simp only [opFun, dite_eq_left hu, dist_eq_norm]
      have hdist : dist t₁ t₂ ≤ αTilde := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_le]
        exact ⟨by linarith [t₁.2.1, t₂.2.2], by linarith [t₁.2.2, t₂.2.1]⟩
      exact (hop_lip hu t₁ t₂).trans (mul_le_mul_of_nonneg_left hdist hM.le)
    · refine ⟨0, fun t₁ t₂ ↦ ?_⟩
      simp only [opFun, dite_eq_right hu, dist_self, le_rfl]
  let 𝒯 : (I →ᵇ E) → (I →ᵇ E) := fun u ↦ ⟨⟨opFun u, hop_cont_t u⟩, hop_bdd u⟩
  have h𝒯_apply : ∀ {u : I →ᵇ E}, u ∈ A → ∀ t : I,
      𝒯 u t = φ 0 + ∫ τ in (0 : ℝ)..t.1, rhsOf u τ := by
    intro u hu t
    change opFun u t = _
    simp only [opFun, dite_eq_left hu]
  have h𝒯_maps : MapsTo 𝒯 A A := by
    intro u hu
    refine ⟨?_, fun t ↦ ?_, fun t₁ t₂ ↦ ?_⟩
    · rw [h𝒯_apply hu t₀, intervalIntegral.integral_same, add_zero]
    · rw [h𝒯_apply hu t, mem_closedBall, dist_eq_norm]
      have h0 := hop_lip hu t t₀
      simp only [t₀, intervalIntegral.integral_same, add_zero, Subtype.dist_eq, Real.dist_eq,
        sub_zero, abs_of_nonneg t.2.1] at h0
      have hMα : M * αTilde ≤ βTilde := by
        calc
          M * αTilde ≤ M * (βTilde / M) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le
          _ = βTilde := mul_div_cancel₀ _ hM.ne'
      exact h0.trans ((mul_le_mul_of_nonneg_left t.2.2 hM.le).trans hMα)
    · rw [h𝒯_apply hu t₁, h𝒯_apply hu t₂]
      exact hop_lip hu t₁ t₂
  have h𝒯_cont : ContinuousOn 𝒯 A := by
    rw [Metric.continuousOn_iff]
    intro u₁ hu₁ ε hε
    let ε₁ : ℝ := ε / (2 * αTilde)
    have hε₁ : 0 < ε₁ := div_pos hε (mul_pos two_pos hα)
    obtain ⟨δ_F, hδ_F, hF_mod⟩ := Metric.uniformContinuousOn_iff.mp hK_unif ε₁ hε₁
    have hex_c1 : ContinuousOn (extendSDDTraj φ hα u₁) (Icc (-h) αTilde) :=
      continuousOn_extendSDDTraj hh hα hφ_cont hu₁.1
    have hex_unif1 : UniformContinuousOn (extendSDDTraj φ hα u₁) (Icc (-h) αTilde) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hex_c1
    obtain ⟨δ_ex, hδ_ex, hex_mod⟩ := Metric.uniformContinuousOn_iff.mp hex_unif1 (δ_F / 2)
      (half_pos hδ_F)
    obtain ⟨δ_g, hδ_g, hg_mod⟩ := Metric.uniformContinuousOn_iff.mp hg_unif δ_ex hδ_ex
    let δ : ℝ := min (min (δ_F / 2) δ_g) (δ_F / 2)
    have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hδ_F) hδ_g) (half_pos hδ_F)
    refine ⟨δ, hδ_pos, fun u₂ hu₂ hdist_u₂ ↦ ?_⟩
    have hdist_u : dist u₁ u₂ < δ := by rwa [dist_comm]
    rw [dist_comm]
    refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).mpr fun t ↦ ?_)
      (half_lt_self hε)
    rw [h𝒯_apply hu₁ t, h𝒯_apply hu₂ t, dist_eq_norm]
    have hdiff : (φ 0 + ∫ τ in (0 : ℝ)..t.1, rhsOf u₁ τ) -
        (φ 0 + ∫ τ in (0 : ℝ)..t.1, rhsOf u₂ τ) =
        ∫ τ in (0 : ℝ)..t.1, (rhsOf u₁ τ - rhsOf u₂ τ) := by
      have hi1 : IntervalIntegrable (rhsOf u₁) volume 0 t.1 :=
        ((hrhs_cont hu₁).mono
          (by rw [uIcc_of_le t.2.1]; exact Icc_subset_Icc_right t.2.2)).intervalIntegrable
      have hi2 : IntervalIntegrable (rhsOf u₂) volume 0 t.1 :=
        ((hrhs_cont hu₂).mono
          (by rw [uIcc_of_le t.2.1]; exact Icc_subset_Icc_right t.2.2)).intervalIntegrable
      rw [add_sub_add_left_eq_sub, intervalIntegral.integral_sub hi1 hi2]
    rw [hdiff]
    have hsub : uIoc (0 : ℝ) t.1 ⊆ I := by
      rw [uIoc_of_le t.2.1]
      exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right t.2.2)
    have hpt_bound : ∀ τ ∈ uIoc (0 : ℝ) t.1, ‖rhsOf u₁ τ - rhsOf u₂ τ‖ ≤ ε₁ := by
      intro τ hτ
      have hτI : τ ∈ I := hsub hτ
      have hτ_h : τ ∈ Icc (-h) αTilde := ⟨(neg_nonpos.mpr hh).trans hτI.1, hτI.2⟩
      have hex_diff : ∀ s ∈ Icc (-h) αTilde,
          dist (extendSDDTraj φ hα u₁ s) (extendSDDTraj φ hα u₂ s) ≤ dist u₁ u₂ := by
        intro s hs
        rcases le_or_gt s 0 with hs0 | hs0
        · rw [extendSDDTraj_of_nonpos φ hα u₁ hs0, extendSDDTraj_of_nonpos φ hα u₂ hs0, dist_self]
          exact dist_nonneg
        · rw [extendSDDTraj_of_Icc φ hα hu₁.1 ⟨hs0.le, hs.2⟩,
            extendSDDTraj_of_Icc φ hα hu₂.1 ⟨hs0.le, hs.2⟩]
          exact BoundedContinuousFunction.dist_coe_le_dist (⟨s, ⟨hs0.le, hs.2⟩⟩ : I)
      have hd1 : dist (extendSDDTraj φ hα u₁ τ) (extendSDDTraj φ hα u₂ τ) < δ_F :=
        lt_of_lt_of_le
          ((hex_diff τ hτ_h).trans_lt
            (hdist_u.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
          (half_le_self hδ_F.le)
      have hd_g : dist (extendSDDTraj φ hα u₁ τ) (extendSDDTraj φ hα u₂ τ) < δ_g :=
        (hex_diff τ hτ_h).trans_lt (hdist_u.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      have hs_dist : dist (sddDelayedArg g (extendSDDTraj φ hα u₁) τ)
          (sddDelayedArg g (extendSDDTraj φ hα u₂) τ) < δ_ex := by
        simp only [sddDelayedArg_apply, Real.dist_eq]
        have heq : τ - g (extendSDDTraj φ hα u₁ τ) - (τ - g (extendSDDTraj φ hα u₂ τ)) =
            -(g (extendSDDTraj φ hα u₁ τ) - g (extendSDDTraj φ hα u₂ τ)) := by ring
        rw [heq, abs_neg, ← Real.dist_eq]
        refine hg_mod (extendSDDTraj φ hα u₁ τ) ?_ (extendSDDTraj φ hα u₂ τ) ?_ hd_g
        · rw [extendSDDTraj_of_Icc φ hα hu₁.1 hτI]; exact hu₁.2.1 ⟨τ, hτI⟩
        · rw [extendSDDTraj_of_Icc φ hα hu₂.1 hτI]; exact hu₂.2.1 ⟨τ, hτI⟩
      have hs1_mem := hex_del hu₁ hτI
      have hs2_mem := hex_del hu₂ hτI
      have hd2_a : dist (extendSDDTraj φ hα u₁ (sddDelayedArg g (extendSDDTraj φ hα u₁) τ))
          (extendSDDTraj φ hα u₁ (sddDelayedArg g (extendSDDTraj φ hα u₂) τ)) < δ_F / 2 :=
        hex_mod _ hs1_mem _ hs2_mem hs_dist
      have hd2_b : dist (extendSDDTraj φ hα u₁ (sddDelayedArg g (extendSDDTraj φ hα u₂) τ))
          (extendSDDTraj φ hα u₂ (sddDelayedArg g (extendSDDTraj φ hα u₂) τ)) < δ_F / 2 :=
        (hex_diff _ hs2_mem).trans_lt (hdist_u.trans_le (min_le_right _ _))
      have hd2 : dist (extendSDDTraj φ hα u₁ (sddDelayedArg g (extendSDDTraj φ hα u₁) τ))
          (extendSDDTraj φ hα u₂ (sddDelayedArg g (extendSDDTraj φ hα u₂) τ)) < δ_F := by
        calc
          _ ≤ dist (extendSDDTraj φ hα u₁ (sddDelayedArg g (extendSDDTraj φ hα u₁) τ))
                (extendSDDTraj φ hα u₁ (sddDelayedArg g (extendSDDTraj φ hα u₂) τ)) +
              dist (extendSDDTraj φ hα u₁ (sddDelayedArg g (extendSDDTraj φ hα u₂) τ))
                (extendSDDTraj φ hα u₂ (sddDelayedArg g (extendSDDTraj φ hα u₂) τ)) :=
              dist_triangle _ _ _
          _ < δ_F / 2 + δ_F / 2 := add_lt_add hd2_a hd2_b
          _ = δ_F := add_halves δ_F
      have hp1 : (extendSDDTraj φ hα u₁ τ,
          extendSDDTraj φ hα u₁ (sddDelayedArg g (extendSDDTraj φ hα u₁) τ)) ∈ K ×ˢ K :=
        ⟨hex_maps hu₁ hτ_h, hex_maps hu₁ hs1_mem⟩
      have hp2 : (extendSDDTraj φ hα u₂ τ,
          extendSDDTraj φ hα u₂ (sddDelayedArg g (extendSDDTraj φ hα u₂) τ)) ∈ K ×ˢ K :=
        ⟨hex_maps hu₂ hτ_h, hex_maps hu₂ hs2_mem⟩
      have hp_dist : dist (extendSDDTraj φ hα u₁ τ,
            extendSDDTraj φ hα u₁ (sddDelayedArg g (extendSDDTraj φ hα u₁) τ))
          (extendSDDTraj φ hα u₂ τ,
            extendSDDTraj φ hα u₂ (sddDelayedArg g (extendSDDTraj φ hα u₂) τ)) < δ_F :=
        max_lt hd1 hd2
      rw [← dist_eq_norm]
      exact (hF_mod _ hp1 _ hp2 hp_dist).le
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt_bound
    rw [sub_zero, abs_of_nonneg t.2.1] at hint_le
    calc
      ‖∫ τ in (0 : ℝ)..t.1, (rhsOf u₁ τ - rhsOf u₂ τ)‖ ≤ ε₁ * t.1 := hint_le
      _ ≤ ε₁ * αTilde := mul_le_mul_of_nonneg_left t.2.2 hε₁.le
      _ = ε / 2 := by
          simp only [ε₁]
          field_simp [hα.ne']
  have hcomp_cl : IsCompact (closure (𝒯 '' A)) :=
    hA_comp.of_isClosed_subset isClosed_closure
      (closure_minimal (image_subset_iff.mpr h𝒯_maps) hA_closed)
  obtain ⟨u, huA, hfix⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
    hA_closed hA_conv hA_ne h𝒯_cont h𝒯_maps hcomp_cl
  let x : ℝ → E := extendSDDTraj φ hα u
  refine ⟨αTilde, hα, x, ?_⟩
  rw [isSDDSolOn_iff_integral hh hF_cont hg_cont]
  refine ⟨fun t ht ↦ extendSDDTraj_of_nonpos φ hα u ht.2,
    continuousOn_extendSDDTraj hh hα hφ_cont huA.1,
    (hex_maps huA).mono Subset.rfl hK_sub,
    hex_del huA,
    fun t ht ↦ ?_⟩
  have hxt : x t = (𝒯 u) ⟨t, ht⟩ := by
    rw [hfix]
    exact extendSDDTraj_of_Icc φ hα huA.1 ht
  rw [hxt]
  change opFun u ⟨t, ht⟩ = _
  simp only [opFun, dite_eq_left huA, rhsOf]
  rfl

/-- **Combined local existence and uniform ball confinement**: Under the hypotheses of
`exists_isSDDSolOn_local`, there exist $\widetilde{\alpha} > 0$, $\widetilde{\beta} > 0$, $M > 0$,
and at least one continuous SDD solution $x_0$ on $[-h, \widetilde{\alpha}]$, while **every**
continuous SDD solution $x$ on $[-h, T]$ ($T \ge 0$) remains inside
$\overline{B}(\varphi(0), \widetilde{\beta})$ and is $M$-Lipschitz on
$[0, \min(T, \widetilde{\alpha})]$. -/
theorem exists_isSDDSolOn_and_ball_confinement
    {D : Set E} {F : E → E → E} {g : E → ℝ} {h : ℝ} {φ : ℝ → E}
    (hh : 0 ≤ h) (hD : D ∈ 𝓝 (φ 0))
    (hφ_cont : ContinuousOn φ (Icc (-h) 0)) (hφ_maps : MapsTo φ (Icc (-h) 0) D)
    (hg_cont : ContinuousOn g D) (hg_maps : MapsTo g D (Icc 0 h))
    (hF_cont : ContinuousOn (Function.uncurry F) (D ×ˢ D)) :
    ∃ αTilde > 0, ∃ βTilde > 0, ∃ M > 0,
      closedBall (φ 0) βTilde ⊆ D ∧
      (∃ x₀ : ℝ → E, IsSDDSolOn D F g h φ αTilde x₀) ∧
      ∀ {T : ℝ} {x : ℝ → E}, 0 ≤ T → IsSDDSolOn D F g h φ T x →
        (∀ t ∈ Icc 0 (min T αTilde), x t ∈ closedBall (φ 0) βTilde) ∧
        (∀ t₁ ∈ Icc 0 (min T αTilde), ∀ t₂ ∈ Icc 0 (min T αTilde),
          ‖x t₁ - x t₂‖ ≤ M * |t₁ - t₂|) := by
  obtain ⟨α₁, hα₁, βTilde, hβ, M, hM, hball_sub, hF_bound, hconf⟩ :=
    exists_uniform_horizon_of_continuousOn hh hD hφ_cont hφ_maps hg_cont hg_maps hF_cont
  obtain ⟨α₂, hα₂, x₀, hx₀⟩ :=
    exists_isSDDSolOn_local hh hD hφ_cont hφ_maps hg_cont hg_maps hF_cont
  refine ⟨min α₁ α₂, lt_min hα₁ hα₂, βTilde, hβ, M, hM, hball_sub,
    ⟨x₀, hx₀.mono (min_le_right α₁ α₂) fun t ht ↦
      (hg_maps (hx₀.mapsTo_domain ⟨(neg_nonpos.mpr hh).trans ht.1,
        ht.2.trans (min_le_right α₁ α₂)⟩)).1⟩,
    fun {T x} hT hx ↦ ?_⟩
  have hsub : Icc 0 (min T (min α₁ α₂)) ⊆ Icc 0 (min T α₁) :=
    Icc_subset_Icc_right (min_le_min_left T (min_le_left α₁ α₂))
  exact ⟨fun t ht ↦ (hconf hT hx).1 t (hsub ht),
    fun t₁ ht₁ t₂ ht₂ ↦ (hconf hT hx).2 t₁ (hsub ht₁) t₂ (hsub ht₂)⟩

end LocalExistence

end Papers.arxiv_2604_10265
