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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Papers.arxiv_2604_10265.Defs
public import Papers.arxiv_2604_10265.LocalExistence
public import Papers.arxiv_2604_10265.MonotoneDelay

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Local Uniqueness for Strictly Monotone Delays and Winston's Ball Uniqueness

Formalization of Proposition 2 (Eq. (23)), Proposition 1 (Eq. (22), Winston 1974 Theorem 3.1),
Remark 8 (Eq. (24)), and the trajectory-confinement uniqueness principle (Section 4 Item 2(c)) of
Rezounenko (`arXiv:2604.10265v1`):

* `local_uniqueness_of_zero_delay_yellow`: when $g(\varphi(0)) = 0$ and
  $1 - \langle g'(\varphi(0)), F(\varphi(0), \varphi(0)) \rangle > 0$, $\dot{s}_+(t) > 0$ traps
  $s(t) \in [0, t]$ on a uniform positive horizon $[0, \widehat{\alpha}]$, yielding local
  uniqueness via Lipschitz contraction of the integral operator;
* `proposition2_local_uniqueness` (**Proposition 2**, Eq. (23), local form):
  combining `local_uniqueness_via_inverse_delay` and `local_uniqueness_of_zero_delay_yellow`,
  $\langle g'(\varphi(0)), F(\varphi(0), \varphi(-g(\varphi(0)))) \rangle \neq 1$ implies
  uniqueness on $[-h, \min(\widehat{\alpha}, T_1, T_2)]$ for some $\widehat{\alpha} > 0$;
* `uniqueness_of_delayedArg_in_ball` & `uniqueness_of_trajectories_in_ball`: global uniqueness on
  $[-h, \min(T_1, T_2)]$ whenever delayed values (or full trajectories) remain inside a region
  $U \subseteq D$ where $\langle g'(x), F(x, y) \rangle \neq 1$;
* `proposition1_winston_local_uniqueness` & `proposition1_winston_uniqueness` (**Proposition 1**,
  Eq. (22), Winston 1974 Theorem 3.1) and
  `remark17_extended_winston_local_uniqueness` & `remark17_extended_winston_uniqueness`
  (**Remark 8**, Eq. (24)).

## Main declarations

All declarations reside in `Papers.arxiv_2604_10265`:

* `local_uniqueness_of_zero_delay_yellow`
* `proposition2_local_uniqueness`
* `uniqueness_of_delayedArg_in_ball`, `uniqueness_of_trajectories_in_ball`
* `remark17_extended_winston_local_uniqueness`, `remark17_extended_winston_uniqueness`
* `proposition1_winston_local_uniqueness`, `proposition1_winston_uniqueness`

## Source correspondence

- Source preprint: `20260330_Rezounenko_SDD-nonuniq_5-preprint.tex`
  (`arXiv:2604.10265v1`).
- Section 3, Proposition 1 (Eq. (22), lines 751–771):
  `proposition1_winston_local_uniqueness`, `proposition1_winston_uniqueness`.
- Section 3, Proposition 2 (Eq. (23), lines 781–858):
  `local_uniqueness_of_zero_delay_yellow`, `proposition2_local_uniqueness`.
- Section 3, Remark 8 (Eq. (24), lines 796–803):
  `remark17_extended_winston_local_uniqueness`, `remark17_extended_winston_uniqueness`.
- Section 4, Item 2(c) (line 884): `uniqueness_of_delayedArg_in_ball`,
  `uniqueness_of_trajectories_in_ball`.
- For discussion of the local vs. global scope of Proposition 2, see
  `Papers.arxiv_2604_10265.MonotoneDelayCounterexample` and `README.md#formalization-notes`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped RealInnerProductSpace NNReal Topology

namespace Papers.arxiv_2604_10265

section ZeroDelayYellow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Local uniqueness in the zero-initial-delay yellow regime: when $g(\varphi(0)) = 0$ and
$1 - \langle g'(\varphi(0)), F(\varphi(0), \varphi(0)) \rangle > 0$, every SDD solution has
$\dot{s}_+(t) \ge \gamma > 0$ near $t = 0$, trapping $s(t) \in [0, t]$ so that $x(s(t))$ stays
in the Lipschitz solution regime $[0, t]$, yielding contraction of the integral operator on a
uniform positive horizon $[0, \widehat{\alpha}]$. -/
theorem local_uniqueness_of_zero_delay_yellow [ProperSpace E]
    {D : Set E} {F : E → E → E} {g : E → ℝ} {g' : E → E} {h : ℝ} {φ : ℝ → E}
    (hh : 0 ≤ h) (hD : IsOpen D)
    (hφ_cont : ContinuousOn φ (Icc (-h) 0)) (hφ_maps : MapsTo φ (Icc (-h) 0) D)
    (hg_maps : MapsTo g D (Icc 0 h))
    (hg_grad : ∀ z ∈ D, HasGradientAt g (g' z) z)
    (hg'_lip : LocallyLipschitzOn D g')
    (hF_lip : LocallyLipschitzOn (D ×ˢ D) (Function.uncurry F))
    (hg0_zero : g (φ 0) = 0)
    (hc0_pos : 0 < 1 - ⟪g' (φ 0), F (φ 0) (φ 0)⟫) :
    ∃ αHat > 0, ∀ {T₁ T₂ : ℝ} {x₁ x₂ : ℝ → E},
      0 ≤ T₁ → 0 ≤ T₂ →
      IsSDDSolOn D F g h φ T₁ x₁ → IsSDDSolOn D F g h φ T₂ x₂ →
      EqOn x₁ x₂ (Icc (-h) (min αHat (min T₁ T₂))) := by
  have hh0 : -h ≤ 0 := neg_nonpos.mpr hh
  have hφ0_D : φ 0 ∈ D := hφ_maps ⟨hh0, le_rfl⟩
  have hD_nhds : D ∈ 𝓝 (φ 0) := hD.mem_nhds hφ0_D
  have hg_cont : ContinuousOn g D := fun z hz ↦
    (hg_grad z hz).hasFDerivAt.continuousAt.continuousWithinAt
  have hF_cont : ContinuousOn (Function.uncurry F) (D ×ˢ D) := hF_lip.continuousOn
  have hg'_cont : ContinuousOn g' D := hg'_lip.continuousOn
  let c₀ : ℝ := 1 - ⟪g' (φ 0), F (φ 0) (φ 0)⟫
  let γ : ℝ := c₀ / 2
  have hγ_pos : 0 < γ := half_pos hc0_pos
  obtain ⟨αTilde, hαT_pos, βTilde, hβT_pos, MF, hMF_pos, hB_sub, _, h_ball_lip⟩ :=
    exists_uniform_horizon_of_continuousOn hh hD_nhds hφ_cont hφ_maps hg_cont hg_maps hF_cont
  let B : Set E := closedBall (φ 0) βTilde
  have hB_comp : IsCompact B := isCompact_closedBall (φ 0) βTilde
  have hφ0_B : φ 0 ∈ B := mem_closedBall_self hβT_pos.le
  obtain ⟨LF, hLF_lip⟩ := (hF_lip.mono (prod_mono hB_sub hB_sub)).exists_lipschitzOnWith_of_compact
    (hB_comp.prod hB_comp)
  obtain ⟨pg, _, hpg⟩ := hB_comp.exists_isMaxOn ⟨φ 0, hφ0_B⟩ (hg'_cont.norm.mono hB_sub)
  let Mg' : ℝ := max ‖g' pg‖ 1
  have hMg'_pos : 0 < Mg' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hg'_bound : ∀ z ∈ B, ‖g' z‖ ≤ Mg' := fun z hz ↦ le_trans (hpg hz) (le_max_left _ _)
  have hg_lip_B : LipschitzOnWith (Real.toNNReal Mg') g B :=
    (convex_closedBall (φ 0) βTilde).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun z hz ↦ (hg_grad z (hB_sub hz)).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz ↦ NNReal.le_toNNReal_of_coe_le (by
        rw [coe_nnNorm, LinearIsometryEquiv.norm_map]; exact hg'_bound z hz))
  have hΦ_cont : ContinuousOn (fun p : E × E ↦ 1 - ⟪g' p.1, F p.1 p.2⟫) (B ×ˢ B) := by
    have h1 : ContinuousOn (fun p : E × E ↦ g' p.1) (B ×ˢ B) :=
      (hg'_cont.mono hB_sub).comp continuousOn_fst (fun _ hp ↦ hp.1)
    have h2 : ContinuousOn (fun p : E × E ↦ F p.1 p.2) (B ×ˢ B) :=
      hF_cont.mono (prod_mono hB_sub hB_sub)
    exact continuousOn_const.sub (h1.inner h2)
  have hev : ∀ᶠ p in 𝓝[B ×ˢ B] (φ 0, φ 0), γ < 1 - ⟪g' p.1, F p.1 p.2⟫ :=
    (hΦ_cont (φ 0, φ 0) ⟨hφ0_B, hφ0_B⟩).eventually (Ioi_mem_nhds (by
      dsimp only [γ, c₀]; linarith [show 0 < c₀ from hc0_pos]))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let α₀ : ℝ := min αTilde (δ / (2 * MF))
  have hα₀_pos : 0 < α₀ := lt_min hαT_pos (by positivity)
  have hs_trap : ∀ {T : ℝ} {x : ℝ → E}, 0 ≤ T → IsSDDSolOn D F g h φ T x →
      ∀ t ∈ Icc 0 (min α₀ T), sddDelayedArg g x t ∈ Icc 0 t := by
    intro T x hT hx
    let bx : ℝ := min α₀ T
    have hbx_le_αT : bx ≤ αTilde := (min_le_left α₀ T).trans (min_le_left _ _)
    have hbx_le_T : bx ≤ T := min_le_right α₀ T
    obtain ⟨hball_all, hlip_all⟩ := h_ball_lip hT hx
    have hball_bx : ∀ t ∈ Icc 0 bx, x t ∈ B := fun t ht ↦
      hball_all t ⟨ht.1, le_min (ht.2.trans hbx_le_T) (ht.2.trans hbx_le_αT)⟩
    have hlip_bx : ∀ t ∈ Icc 0 bx, ‖x t - φ 0‖ ≤ MF * t := fun t ht ↦ by
      have h1 := hlip_all t ⟨ht.1, le_min (ht.2.trans hbx_le_T) (ht.2.trans hbx_le_αT)⟩
        0 ⟨le_rfl, le_min hT hαT_pos.le⟩
      rw [hx.apply_zero hh, sub_zero, abs_of_nonneg ht.1] at h1
      exact h1
    have hs_cont_bx : ContinuousOn (sddDelayedArg g x) (Icc 0 bx) :=
      continuousOn_sddDelayedArg (hx.continuousOn.mono (Icc_subset_Icc hh0 hbx_le_T)) hg_cont
        (hx.mapsTo_domain.mono (Icc_subset_Icc hh0 hbx_le_T) Subset.rfl)
    have hs0_eq : sddDelayedArg g x 0 = 0 := by
      rw [hx.delayedArg_zero hh, hg0_zero, neg_zero]
    have hs_nonneg : ∀ t ∈ Icc 0 bx, 0 ≤ sddDelayedArg g x t := by
      refine nonneg_of_deriv_right_pos_when_nonneg
        (Φ := fun t ↦ 1 - ⟪g' (x t), F (x t) (x (sddDelayedArg g x t))⟫)
        hs_cont_bx (by rw [hs0_eq]) hγ_pos fun t ht hsnn ↦ ?_
      have hst_le_t : sddDelayedArg g x t ≤ t := by
        have hg_nn : 0 ≤ g (x t) := (hg_maps (hB_sub (hball_bx t (Ico_subset_Icc_self ht)))).1
        simp only [sddDelayedArg_apply]; linarith
      have hst_bx : sddDelayedArg g x t ∈ Icc 0 bx := ⟨hsnn, hst_le_t.trans ht.2.le⟩
      have h1 : ‖x t - φ 0‖ < δ := by
        have ht_le : t ≤ δ / (2 * MF) :=
          ht.2.le.trans ((min_le_left α₀ T).trans (min_le_right _ _))
        calc
          ‖x t - φ 0‖ ≤ MF * t := hlip_bx t (Ico_subset_Icc_self ht)
          _ ≤ MF * (δ / (2 * MF)) := mul_le_mul_of_nonneg_left ht_le hMF_pos.le
          _ = δ / 2 := by field_simp [hMF_pos.ne']
          _ < δ := half_lt_self hδ_pos
      have h2 : ‖x (sddDelayedArg g x t) - φ 0‖ < δ := by
        have hs_le : sddDelayedArg g x t ≤ δ / (2 * MF) :=
          hst_bx.2.trans ((min_le_left α₀ T).trans (min_le_right _ _))
        calc
          ‖x (sddDelayedArg g x t) - φ 0‖ ≤ MF * sddDelayedArg g x t := hlip_bx _ hst_bx
          _ ≤ MF * (δ / (2 * MF)) := mul_le_mul_of_nonneg_left hs_le hMF_pos.le
          _ = δ / 2 := by field_simp [hMF_pos.ne']
          _ < δ := half_lt_self hδ_pos
      have hmem_ball : (x t, x (sddDelayedArg g x t)) ∈ ball (φ 0, φ 0) δ := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨by rwa [dist_eq_norm], by rwa [dist_eq_norm]⟩
      refine ⟨hx.hasDerivWithinAt_delayedArg_Ici hg_grad
        ⟨ht.1, ht.2.trans_le hbx_le_T⟩ hh, ?_⟩
      exact (hδ_sub ⟨hmem_ball, ⟨hball_bx t (Ico_subset_Icc_self ht), hball_bx _ hst_bx⟩⟩).le
    intro t ht
    refine ⟨hs_nonneg t ht, ?_⟩
    have hg_nn : 0 ≤ g (x t) := (hg_maps (hB_sub (hball_bx t ht))).1
    simp only [sddDelayedArg_apply]; linarith
  let Kgron : ℝ := max (LF * (1 + MF * Mg')) 1
  have hKgron_pos : 0 < Kgron := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let αHat : ℝ := min α₀ (1 / (2 * Kgron))
  have hαHat_pos : 0 < αHat := lt_min hα₀_pos (by positivity)
  refine ⟨αHat, hαHat_pos, fun {T₁ T₂ x₁ x₂} hT₁ hT₂ hx₁ hx₂ ↦ ?_⟩
  let b : ℝ := min αHat (min T₁ T₂)
  have hb_nonneg : 0 ≤ b := le_min hαHat_pos.le (le_min hT₁ hT₂)
  have hb_le_T₁ : b ≤ T₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hb_le_T₂ : b ≤ T₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hb_le_α₀ : b ≤ α₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hb_le_αT : b ≤ αTilde := hb_le_α₀.trans (min_le_left _ _)
  have hb_le_bx₁ : b ≤ min α₀ T₁ := le_min hb_le_α₀ hb_le_T₁
  have hb_le_bx₂ : b ≤ min α₀ T₂ := le_min hb_le_α₀ hb_le_T₂
  obtain ⟨hB₁_all, hlip₁_all⟩ := h_ball_lip hT₁ hx₁
  obtain ⟨hB₂_all, _⟩ := h_ball_lip hT₂ hx₂
  have hB₁ : ∀ t ∈ Icc 0 b, x₁ t ∈ B := fun t ht ↦
    hB₁_all t ⟨ht.1, le_min (ht.2.trans hb_le_T₁) (ht.2.trans hb_le_αT)⟩
  have hB₂ : ∀ t ∈ Icc 0 b, x₂ t ∈ B := fun t ht ↦
    hB₂_all t ⟨ht.1, le_min (ht.2.trans hb_le_T₂) (ht.2.trans hb_le_αT)⟩
  have hs₁_trap : ∀ t ∈ Icc 0 b, sddDelayedArg g x₁ t ∈ Icc 0 t := fun t ht ↦
    hs_trap hT₁ hx₁ t ⟨ht.1, ht.2.trans hb_le_bx₁⟩
  have hs₂_trap : ∀ t ∈ Icc 0 b, sddDelayedArg g x₂ t ∈ Icc 0 t := fun t ht ↦
    hs_trap hT₂ hx₂ t ⟨ht.1, ht.2.trans hb_le_bx₂⟩
  have hdiff_cont : ContinuousOn (fun t ↦ ‖x₁ t - x₂ t‖) (Icc 0 b) :=
    ((hx₁.continuousOn.mono (Icc_subset_Icc hh0 hb_le_T₁)).sub
      (hx₂.continuousOn.mono (Icc_subset_Icc hh0 hb_le_T₂))).norm
  let S_diff : Set ℝ := (fun t ↦ ‖x₁ t - x₂ t‖) '' Icc 0 b
  have hS_ne : S_diff.Nonempty := ⟨‖x₁ 0 - x₂ 0‖, 0, ⟨le_rfl, hb_nonneg⟩, rfl⟩
  have hS_bdd : BddAbove S_diff := (isCompact_Icc.image_of_continuousOn hdiff_cont).bddAbove
  let Msup : ℝ := sSup S_diff
  have hMsup_ge : ∀ t ∈ Icc 0 b, ‖x₁ t - x₂ t‖ ≤ Msup := fun t ht ↦
    le_csSup hS_bdd ⟨t, ht, rfl⟩
  have hMsup_nonneg : 0 ≤ Msup := le_trans (norm_nonneg _) (hMsup_ge 0 ⟨le_rfl, hb_nonneg⟩)
  have hMsup_half : Msup ≤ (1 / 2) * Msup := by
    refine csSup_le hS_ne ?_
    rintro _ ⟨t, ht, rfl⟩
    have hx₁_int := (isSDDSolOn_iff_integral hh hF_cont hg_cont).mp
      (hx₁.mono (ht.2.trans hb_le_T₁) fun τ hτ ↦
        (hg_maps (hx₁.mapsTo_domain ⟨hh0.trans hτ.1, hτ.2.trans (ht.2.trans hb_le_T₁)⟩)).1)
    have hx₂_int := (isSDDSolOn_iff_integral hh hF_cont hg_cont).mp
      (hx₂.mono (ht.2.trans hb_le_T₂) fun τ hτ ↦
        (hg_maps (hx₂.mapsTo_domain ⟨hh0.trans hτ.1, hτ.2.trans (ht.2.trans hb_le_T₂)⟩)).1)
    have hsub_eq : x₁ t - x₂ t = ∫ τ in (0 : ℝ)..t,
        (F (x₁ τ) (x₁ (sddDelayedArg g x₁ τ)) - F (x₂ τ) (x₂ (sddDelayedArg g x₂ τ))) := by
      have h1 := hx₁_int.2.2.2.2 t ⟨ht.1, le_rfl⟩
      have h2 := hx₂_int.2.2.2.2 t ⟨ht.1, le_rfl⟩
      rw [h1, h2, add_sub_add_left_eq_sub, intervalIntegral.integral_sub
        (((hx₁.continuousOn_rhs hh hF_cont hg_cont).mono
          (Icc_subset_Icc_right (ht.2.trans hb_le_T₁))).intervalIntegrable_of_Icc ht.1)
        (((hx₂.continuousOn_rhs hh hF_cont hg_cont).mono
          (Icc_subset_Icc_right (ht.2.trans hb_le_T₂))).intervalIntegrable_of_Icc ht.1)]
    dsimp only
    rw [hsub_eq]
    have hbound : ∀ τ ∈ uIoc 0 t,
        ‖F (x₁ τ) (x₁ (sddDelayedArg g x₁ τ)) - F (x₂ τ) (x₂ (sddDelayedArg g x₂ τ))‖ ≤
          Kgron * Msup := by
      intro τ hτ
      rw [uIoc_of_le ht.1] at hτ
      have hτ_b : τ ∈ Icc 0 b := ⟨hτ.1.le, hτ.2.trans ht.2⟩
      have hs₁_τ := hs₁_trap τ hτ_b
      have hs₂_τ := hs₂_trap τ hτ_b
      have hs₁_b : sddDelayedArg g x₁ τ ∈ Icc 0 b := ⟨hs₁_τ.1, hs₁_τ.2.trans hτ_b.2⟩
      have hs₂_b : sddDelayedArg g x₂ τ ∈ Icc 0 b := ⟨hs₂_τ.1, hs₂_τ.2.trans hτ_b.2⟩
      have hg_diff : |sddDelayedArg g x₁ τ - sddDelayedArg g x₂ τ| ≤ Mg' * Msup := by
        have heq : sddDelayedArg g x₁ τ - sddDelayedArg g x₂ τ = g (x₂ τ) - g (x₁ τ) := by
          simp only [sddDelayedArg_apply]; ring
        rw [heq]
        have hd := hg_lip_B.dist_le_mul (x₂ τ) (hB₂ τ hτ_b) (x₁ τ) (hB₁ τ hτ_b)
        rw [Real.dist_eq, dist_eq_norm, norm_sub_rev, Real.coe_toNNReal Mg' hMg'_pos.le] at hd
        exact hd.trans (mul_le_mul_of_nonneg_left (hMsup_ge τ hτ_b) hMg'_pos.le)
      have hx_del_diff : ‖x₁ (sddDelayedArg g x₁ τ) - x₂ (sddDelayedArg g x₂ τ)‖ ≤
          (1 + MF * Mg') * Msup := by
        have htri : ‖x₁ (sddDelayedArg g x₁ τ) - x₂ (sddDelayedArg g x₂ τ)‖ ≤
            ‖x₁ (sddDelayedArg g x₁ τ) - x₁ (sddDelayedArg g x₂ τ)‖ +
              ‖x₁ (sddDelayedArg g x₂ τ) - x₂ (sddDelayedArg g x₂ τ)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        have hlip1 := hlip₁_all (sddDelayedArg g x₁ τ)
          ⟨hs₁_b.1, le_min (hs₁_b.2.trans hb_le_T₁) (hs₁_b.2.trans hb_le_αT)⟩
          (sddDelayedArg g x₂ τ)
          ⟨hs₂_b.1, le_min (hs₂_b.2.trans hb_le_T₁) (hs₂_b.2.trans hb_le_αT)⟩
        calc
          ‖x₁ (sddDelayedArg g x₁ τ) - x₂ (sddDelayedArg g x₂ τ)‖
            ≤ ‖x₁ (sddDelayedArg g x₁ τ) - x₁ (sddDelayedArg g x₂ τ)‖ +
                ‖x₁ (sddDelayedArg g x₂ τ) - x₂ (sddDelayedArg g x₂ τ)‖ := htri
          _ ≤ MF * |sddDelayedArg g x₁ τ - sddDelayedArg g x₂ τ| + Msup :=
              add_le_add hlip1 (hMsup_ge _ hs₂_b)
          _ ≤ MF * (Mg' * Msup) + Msup :=
              add_le_add_left (mul_le_mul_of_nonneg_left hg_diff hMF_pos.le) _
          _ = (1 + MF * Mg') * Msup := by ring
      have hF_diff := hLF_lip.dist_le_mul
        (x₁ τ, x₁ (sddDelayedArg g x₁ τ)) ⟨hB₁ τ hτ_b, hB₁ _ hs₁_b⟩
        (x₂ τ, x₂ (sddDelayedArg g x₂ τ)) ⟨hB₂ τ hτ_b, hB₂ _ hs₂_b⟩
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm] at hF_diff
      have hmax_le : max ‖x₁ τ - x₂ τ‖ ‖x₁ (sddDelayedArg g x₁ τ) - x₂ (sddDelayedArg g x₂ τ)‖ ≤
          (1 + MF * Mg') * Msup :=
        max_le ((hMsup_ge τ hτ_b).trans (le_mul_of_one_le_left hMsup_nonneg
          (by linarith [mul_nonneg hMF_pos.le hMg'_pos.le]))) hx_del_diff
      calc
        ‖F (x₁ τ) (x₁ (sddDelayedArg g x₁ τ)) - F (x₂ τ) (x₂ (sddDelayedArg g x₂ τ))‖
          ≤ ↑LF * max ‖x₁ τ - x₂ τ‖ ‖x₁ (sddDelayedArg g x₁ τ) - x₂ (sddDelayedArg g x₂ τ)‖ :=
            hF_diff
        _ ≤ ↑LF * ((1 + MF * Mg') * Msup) :=
            mul_le_mul_of_nonneg_left hmax_le LF.coe_nonneg
        _ = (LF * (1 + MF * Mg')) * Msup := by ring
        _ ≤ Kgron * Msup := mul_le_mul_of_nonneg_right (le_max_left _ _) hMsup_nonneg
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [sub_zero, abs_of_nonneg ht.1] at hint_le
    have ht_le : t ≤ 1 / (2 * Kgron) :=
      ht.2.trans ((min_le_left _ _).trans (min_le_right _ _))
    calc
      ‖∫ τ in (0 : ℝ)..t,
          (F (x₁ τ) (x₁ (sddDelayedArg g x₁ τ)) - F (x₂ τ) (x₂ (sddDelayedArg g x₂ τ)))‖
        ≤ (Kgron * Msup) * t := hint_le
      _ ≤ (Kgron * Msup) * (1 / (2 * Kgron)) :=
          mul_le_mul_of_nonneg_left ht_le (mul_nonneg hKgron_pos.le hMsup_nonneg)
      _ = (1 / 2) * Msup := by field_simp [hKgron_pos.ne']
  have hMsup_zero : Msup = 0 := by linarith
  intro t ht
  change t ∈ Icc (-h) b at ht
  rcases le_total t 0 with ht0 | ht0
  · exact (hx₁.eqOn_history ⟨ht.1, ht0⟩).trans (hx₂.eqOn_history ⟨ht.1, ht0⟩).symm
  · have hnorm0 : ‖x₁ t - x₂ t‖ ≤ 0 := hMsup_zero ▸ hMsup_ge t ⟨ht0, ht.2⟩
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)

/-- **Proposition 2 (Eq. (23), local form)**: Suppose $F : D \times D \to E$ is
locally Lipschitz, $g : D \to [0, h]$ has locally Lipschitz gradient $g'$, and
$\langle g'(\varphi(0)), F(\varphi(0), \varphi(-g(\varphi(0)))) \rangle \neq 1$. Then there exists
$\widehat{\alpha} > 0$ such that any two continuous SDD solutions $x_1, x_2$ with initial function
$\varphi$ agree on $[-h, \min(\widehat{\alpha}, T_1, T_2)]$. -/
theorem proposition2_local_uniqueness [ProperSpace E]
    {D : Set E} {F : E → E → E} {g : E → ℝ} {g' : E → E} {h : ℝ} {φ : ℝ → E}
    (hh : 0 ≤ h) (hD : IsOpen D)
    (hφ_cont : ContinuousOn φ (Icc (-h) 0)) (hφ_maps : MapsTo φ (Icc (-h) 0) D)
    (hg_maps : MapsTo g D (Icc 0 h))
    (hg_grad : ∀ z ∈ D, HasGradientAt g (g' z) z)
    (hg'_lip : LocallyLipschitzOn D g')
    (hF_lip : LocallyLipschitzOn (D ×ˢ D) (Function.uncurry F))
    (hcond : ⟪g' (φ 0), F (φ 0) (φ (-g (φ 0)))⟫ ≠ 1) :
    ∃ αHat > 0, ∀ {T₁ T₂ : ℝ} {x₁ x₂ : ℝ → E},
      0 ≤ T₁ → 0 ≤ T₂ →
      IsSDDSolOn D F g h φ T₁ x₁ → IsSDDSolOn D F g h φ T₂ x₂ →
      EqOn x₁ x₂ (Icc (-h) (min αHat (min T₁ T₂))) := by
  have hh0 : -h ≤ 0 := neg_nonpos.mpr hh
  have hg0_mem : g (φ 0) ∈ Icc 0 h := hg_maps (hφ_maps ⟨hh0, le_rfl⟩)
  rcases eq_or_lt_of_le hg0_mem.1 with hg0_eq | hg0_pos
  · have hg0 : g (φ 0) = 0 := hg0_eq.symm
    have hne1 : ⟪g' (φ 0), F (φ 0) (φ 0)⟫ ≠ 1 := by
      simpa [hg0] using hcond
    rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
    · exact local_uniqueness_of_zero_delay_yellow hh hD hφ_cont hφ_maps hg_maps hg_grad
        hg'_lip hF_lip hg0 (sub_pos.mpr hlt1)
    · exact local_uniqueness_via_inverse_delay hh hD hφ_cont hφ_maps hg_maps hg_grad
        hg'_lip hF_lip hcond (Or.inr (by simp only [hg0, neg_zero]; linarith))
  · exact local_uniqueness_via_inverse_delay hh hD hφ_cont hφ_maps hg_maps hg_grad
      hg'_lip hF_lip hcond (Or.inl hg0_pos)

end ZeroDelayYellow

section BallAndWinstonUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Trajectory-confinement uniqueness** (Section 4 Item 2(c)): If $U \subseteq D$ is a set on
which $\langle g'(x), F(x, y) \rangle \neq 1$ for all $x \in D$ and $y \in U$, then any two SDD
solutions $x_1, x_2$ on $[-h, T_1]$ and $[-h, T_2]$ whose delayed states $x_i(t - g(x_i(t)))$
remain in $U$ coincide globally on $[-h, \min(T_1, T_2)]$. -/
theorem uniqueness_of_delayedArg_in_ball [ProperSpace E]
    {D U : Set E} {F : E → E → E} {g : E → ℝ} {g' : E → E} {h : ℝ} {φ : ℝ → E}
    (hh : 0 ≤ h) (hD : IsOpen D)
    (hg_maps : MapsTo g D (Icc 0 h))
    (hg_grad : ∀ z ∈ D, HasGradientAt g (g' z) z)
    (hg'_lip : LocallyLipschitzOn D g')
    (hF_lip : LocallyLipschitzOn (D ×ˢ D) (Function.uncurry F))
    (hU_cond : ∀ x ∈ D, ∀ y ∈ U, ⟪g' x, F x y⟫ ≠ 1)
    {T₁ T₂ : ℝ} {x₁ x₂ : ℝ → E} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hx₁ : IsSDDSolOn D F g h φ T₁ x₁) (hx₂ : IsSDDSolOn D F g h φ T₂ x₂)
    (hU₁ : ∀ t ∈ Icc 0 (min T₁ T₂), x₁ (sddDelayedArg g x₁ t) ∈ U) :
    EqOn x₁ x₂ (Icc (-h) (min T₁ T₂)) := by
  have hh0 : -h ≤ 0 := neg_nonpos.mpr hh
  let b : ℝ := min T₁ T₂
  have hb_nonneg : 0 ≤ b := le_min hT₁ hT₂
  have hb_le_T₁ : b ≤ T₁ := min_le_left _ _
  have hb_le_T₂ : b ≤ T₂ := min_le_right _ _
  let E_eq : Set ℝ := {τ ∈ Icc 0 b | EqOn x₁ x₂ (Icc 0 τ)}
  have hE_closed : IsClosed E_eq := by
    rw [isClosed_iff_clusterPt]
    intro τ hτ
    have hτ_cl : τ ∈ closure E_eq := mem_closure_iff_clusterPt.mpr hτ
    have hτ_icc : τ ∈ Icc 0 b :=
      (isClosed_Icc (a := (0 : ℝ)) (b := b)).closure_eq ▸
        closure_mono (fun (_ : ℝ) (hy : _ ∈ E_eq) ↦ hy.1) hτ_cl
    have hlt_agree : ∀ s ∈ Ico 0 τ, x₁ s = x₂ s := by
      intro s hs
      obtain ⟨y, hy_mem, hyE⟩ := mem_closure_iff_nhds.mp hτ_cl (Ioi s) (Ioi_mem_nhds hs.2)
      exact hyE.2 ⟨hs.1, le_of_lt hy_mem⟩
    refine ⟨hτ_icc, fun t ht ↦ ?_⟩
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · rcases eq_or_lt_of_le ht.1 with h0 | hpos
      · rw [← h0, hx₁.apply_zero hh, hx₂.apply_zero hh]
      · have hdiff_cont : ContinuousOn (fun s ↦ x₁ s - x₂ s) (Icc 0 t) :=
          (hx₁.continuousOn.mono (Icc_subset_Icc hh0 (ht.2.trans (hτ_icc.2.trans hb_le_T₁)))).sub
            (hx₂.continuousOn.mono (Icc_subset_Icc hh0 (ht.2.trans (hτ_icc.2.trans hb_le_T₂))))
        have hcl : t ∈ closure (Ico 0 t) := by
          rw [closure_Ico hpos.ne]; exact ⟨hpos.le, le_rfl⟩
        have hne_nhds : (𝓝[Ico 0 t] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
        have hcwa : ContinuousWithinAt (fun s ↦ x₁ s - x₂ s) (Ico 0 t) t :=
          (hdiff_cont t ⟨ht.1, le_rfl⟩).mono Ico_subset_Icc_self
        have heq0 : x₁ t - x₂ t = 0 :=
          tendsto_nhds_unique hcwa.tendsto (tendsto_const_nhds.congr'
            (eventually_mem_nhdsWithin.mono fun s hs ↦ (sub_eq_zero.mpr (hlt_agree s hs)).symm))
        exact sub_eq_zero.mp heq0
    · exact hlt_agree t ⟨ht.1, hlt⟩
  have hE_ne : E_eq.Nonempty := ⟨0, ⟨le_rfl, hb_nonneg⟩, fun t ht ↦ by
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    rw [ht0, hx₁.apply_zero hh, hx₂.apply_zero hh]⟩
  have hE_bdd : BddAbove E_eq := ⟨b, fun _ hτ ↦ hτ.1.2⟩
  let τstar : ℝ := sSup E_eq
  have hτstar_mem : τstar ∈ E_eq := hE_closed.csSup_mem hE_ne hE_bdd
  have hτstar_eq_b : τstar = b := by
    by_contra hne
    have hτstar_lt : τstar < b := lt_of_le_of_ne hτstar_mem.1.2 hne
    let ψ : ℝ → E := fun θ ↦ x₁ (τstar + θ)
    let y₁ : ℝ → E := fun t ↦ x₁ (τstar + t)
    let y₂ : ℝ → E := fun t ↦ x₂ (τstar + t)
    have hshift_mem₁ : ∀ t ∈ Icc (-h) (b - τstar), τstar + t ∈ Icc (-h) T₁ := fun t ht ↦
      ⟨by linarith [hτstar_mem.1.1, ht.1], by linarith [ht.2, hb_le_T₁]⟩
    have hshift_mem₂ : ∀ t ∈ Icc (-h) (b - τstar), τstar + t ∈ Icc (-h) T₂ := fun t ht ↦
      ⟨by linarith [hτstar_mem.1.1, ht.1], by linarith [ht.2, hb_le_T₂]⟩
    have hy_hist : EqOn y₁ y₂ (Icc (-h) 0) := fun θ hθ ↦ by
      rcases le_or_gt (τstar + θ) 0 with hle0 | hgt0
      · exact (hx₁.eqOn_history ⟨by linarith [hτstar_mem.1.1, hθ.1], hle0⟩).trans
          (hx₂.eqOn_history ⟨by linarith [hτstar_mem.1.1, hθ.1], hle0⟩).symm
      · exact hτstar_mem.2 ⟨hgt0.le, by linarith [hθ.2]⟩
    have hy₁_sol : IsSDDSolOn D F g h ψ (b - τstar) y₁ := by
      refine IsSDDSolOn.of_mapsTo_Icc hh hg_maps (fun _ _ ↦ rfl)
        (hx₁.continuousOn.comp (continuousOn_const.add continuousOn_id) hshift_mem₁)
        (fun t ht ↦ hx₁.mapsTo_domain (hshift_mem₁ t ht)) fun t ht ↦ ?_
      have hd := hx₁.hasDerivWithinAt_Ici (τstar + t)
        ⟨by linarith [hτstar_mem.1.1, ht.1], by linarith [ht.2, hb_le_T₁]⟩
      have hcomp := hd.scomp t
        ((hasDerivAt_id t).const_add τstar).hasDerivWithinAt
        (fun (u : ℝ) (hu : u ∈ Ici t) ↦ mem_Ici.mpr (by linarith [show t ≤ u from hu]))
      simpa only [Function.comp_def, one_smul, y₁, sddDelayedArg_apply, add_sub_assoc] using hcomp
    have hy₂_sol : IsSDDSolOn D F g h ψ (b - τstar) y₂ := by
      refine IsSDDSolOn.of_mapsTo_Icc hh hg_maps hy_hist.symm
        (hx₂.continuousOn.comp (continuousOn_const.add continuousOn_id) hshift_mem₂)
        (fun t ht ↦ hx₂.mapsTo_domain (hshift_mem₂ t ht)) fun t ht ↦ ?_
      have hd := hx₂.hasDerivWithinAt_Ici (τstar + t)
        ⟨by linarith [hτstar_mem.1.1, ht.1], by linarith [ht.2, hb_le_T₂]⟩
      have hcomp := hd.scomp t
        ((hasDerivAt_id t).const_add τstar).hasDerivWithinAt
        (fun (u : ℝ) (hu : u ∈ Ici t) ↦ mem_Ici.mpr (by linarith [show t ≤ u from hu]))
      simpa only [Function.comp_def, one_smul, y₂, sddDelayedArg_apply, add_sub_assoc] using hcomp
    have hψ_cont : ContinuousOn ψ (Icc (-h) 0) :=
      hx₁.continuousOn.comp (continuousOn_const.add continuousOn_id)
        (fun θ hθ ↦ hshift_mem₁ θ ⟨hθ.1, hθ.2.trans (sub_nonneg.mpr hτstar_lt.le)⟩)
    have hψ_maps : MapsTo ψ (Icc (-h) 0) D := fun θ hθ ↦
      hx₁.mapsTo_domain (hshift_mem₁ θ ⟨hθ.1, hθ.2.trans (sub_nonneg.mpr hτstar_lt.le)⟩)
    have hψ_at_g : ψ (-g (ψ 0)) = x₁ (sddDelayedArg g x₁ τstar) := by
      simp [ψ, sddDelayedArg_apply, sub_eq_add_neg]
    have hcond_ψ : ⟪g' (ψ 0), F (ψ 0) (ψ (-g (ψ 0)))⟫ ≠ 1 := by
      rw [hψ_at_g]
      exact hU_cond (ψ 0) (hψ_maps ⟨hh0, le_rfl⟩)
        (x₁ (sddDelayedArg g x₁ τstar)) (hU₁ τstar hτstar_mem.1)
    obtain ⟨αHat, hαHat_pos, hloc⟩ := proposition2_local_uniqueness hh hD hψ_cont hψ_maps
      hg_maps hg_grad hg'_lip hF_lip hcond_ψ
    let b' : ℝ := min αHat (b - τstar)
    have hb'_pos : 0 < b' := lt_min hαHat_pos (sub_pos.mpr hτstar_lt)
    have hτstar_add_mem : τstar + b' ∈ E_eq := by
      refine ⟨⟨by linarith [hτstar_mem.1.1], by linarith [min_le_right αHat (b - τstar)]⟩,
        fun t ht ↦ ?_⟩
      rcases le_or_gt t τstar with hle | hgt
      · exact hτstar_mem.2 ⟨ht.1, hle⟩
      · have hsub_mem : t - τstar ∈ Icc (-h) (min αHat (min (b - τstar) (b - τstar))) := by
          rw [min_self]
          exact ⟨hh0.trans (sub_nonneg.mpr hgt.le), by linarith [ht.2]⟩
        have h1 := hloc (sub_nonneg.mpr hτstar_lt.le) (sub_nonneg.mpr hτstar_lt.le)
          hy₁_sol hy₂_sol hsub_mem
        simpa [y₁, y₂, add_sub_cancel] using h1
    linarith [le_csSup hE_bdd hτstar_add_mem]
  intro t ht
  rcases le_total t 0 with ht0 | ht0
  · exact (hx₁.eqOn_history ⟨ht.1, ht0⟩).trans (hx₂.eqOn_history ⟨ht.1, ht0⟩).symm
  · have hmem : t ∈ Icc 0 τstar := by rw [hτstar_eq_b]; exact ⟨ht0, ht.2⟩
    exact hτstar_mem.2 hmem

/-- Corollary: if $U \subseteq D$ satisfies $\langle g'(x), F(x, y) \rangle \neq 1$ for all
$x \in D$ and $y \in U$, and $\varphi([-h, 0]) \subseteq U$ while $x_1([0, \min(T_1, T_2)])
\subseteq U$, then $x_1 = x_2$ on $[-h, \min(T_1, T_2)]$. -/
theorem uniqueness_of_trajectories_in_ball [ProperSpace E]
    {D U : Set E} {F : E → E → E} {g : E → ℝ} {g' : E → E} {h : ℝ} {φ : ℝ → E}
    (hh : 0 ≤ h) (hD : IsOpen D)
    (hφ_U : MapsTo φ (Icc (-h) 0) U)
    (hg_maps : MapsTo g D (Icc 0 h))
    (hg_grad : ∀ z ∈ D, HasGradientAt g (g' z) z)
    (hg'_lip : LocallyLipschitzOn D g')
    (hF_lip : LocallyLipschitzOn (D ×ˢ D) (Function.uncurry F))
    (hU_cond : ∀ x ∈ D, ∀ y ∈ U, ⟪g' x, F x y⟫ ≠ 1)
    {T₁ T₂ : ℝ} {x₁ x₂ : ℝ → E} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hx₁ : IsSDDSolOn D F g h φ T₁ x₁) (hx₂ : IsSDDSolOn D F g h φ T₂ x₂)
    (hx₁_U : MapsTo x₁ (Icc 0 (min T₁ T₂)) U) :
    EqOn x₁ x₂ (Icc (-h) (min T₁ T₂)) := by
  refine uniqueness_of_delayedArg_in_ball hh hD hg_maps hg_grad hg'_lip hF_lip
    hU_cond hT₁ hT₂ hx₁ hx₂ fun t ht ↦ ?_
  have hs_mem := hx₁.mapsTo_delayedArg ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  rcases le_or_gt (sddDelayedArg g x₁ t) 0 with hle0 | hgt0
  · rw [hx₁.eqOn_history ⟨hs_mem.1, hle0⟩]
    exact hφ_U ⟨hs_mem.1, hle0⟩
  · have hst_le_t : sddDelayedArg g x₁ t ≤ t := by
      have hg_nn : 0 ≤ g (x₁ t) :=
        (hg_maps (hx₁.mapsTo_domain ⟨(neg_nonpos.mpr hh).trans ht.1,
          ht.2.trans (min_le_left _ _)⟩)).1
      simp only [sddDelayedArg_apply]; linarith
    exact hx₁_U ⟨hgt0.le, hst_le_t.trans ht.2⟩

/-- **Remark 8 (Eq. (24), local form)**: If $\eta > 0$ satisfies
$\|y\| < \eta \implies \langle g'(x), F(x, y) \rangle \neq 1$ for all $x, y \in D$, and
$\|\varphi(\theta)\| < \eta$ for all $\theta \in [-h, 0]$, then local uniqueness holds on
$[-h, \min(\widehat{\alpha}, T_1, T_2)]$. -/
theorem remark17_extended_winston_local_uniqueness [ProperSpace E]
    {D : Set E} {F : E → E → E} {g : E → ℝ} {g' : E → E} {h η : ℝ} {φ : ℝ → E}
    (hh : 0 ≤ h) (hD : IsOpen D)
    (hφ_cont : ContinuousOn φ (Icc (-h) 0)) (hφ_maps : MapsTo φ (Icc (-h) 0) D)
    (hg_maps : MapsTo g D (Icc 0 h))
    (hg_grad : ∀ z ∈ D, HasGradientAt g (g' z) z)
    (hg'_lip : LocallyLipschitzOn D g')
    (hF_lip : LocallyLipschitzOn (D ×ˢ D) (Function.uncurry F))
    (hwinst_ext : ∀ x ∈ D, ∀ y ∈ D, ‖y‖ < η → ⟪g' x, F x y⟫ ≠ 1)
    (hφ_norm : ∀ θ ∈ Icc (-h) 0, ‖φ θ‖ < η) :
    ∃ αHat > 0, ∀ {T₁ T₂ : ℝ} {x₁ x₂ : ℝ → E},
      0 ≤ T₁ → 0 ≤ T₂ →
      IsSDDSolOn D F g h φ T₁ x₁ → IsSDDSolOn D F g h φ T₂ x₂ →
      EqOn x₁ x₂ (Icc (-h) (min αHat (min T₁ T₂))) := by
  have hh0 : -h ≤ 0 := neg_nonpos.mpr hh
  have hφ0_D : φ 0 ∈ D := hφ_maps ⟨hh0, le_rfl⟩
  have hg0_mem : g (φ 0) ∈ Icc 0 h := hg_maps hφ0_D
  have hs0_mem : -g (φ 0) ∈ Icc (-h) 0 := ⟨neg_le_neg hg0_mem.2, neg_nonpos.mpr hg0_mem.1⟩
  exact proposition2_local_uniqueness hh hD hφ_cont hφ_maps hg_maps hg_grad hg'_lip hF_lip
    (hwinst_ext (φ 0) hφ0_D (φ (-g (φ 0))) (hφ_maps hs0_mem) (hφ_norm _ hs0_mem))

/-- **Remark 8 (Eq. (24), global ball form)**: Under Eq. (24),
any two SDD solutions with $\|\varphi(\theta)\| < \eta$ on $[-h, 0]$ that remain in
$\{z \in D : \|z\| < \eta\}$ on $[0, \min(T_1, T_2)]$ coincide on $[-h, \min(T_1, T_2)]$. -/
theorem remark17_extended_winston_uniqueness [ProperSpace E]
    {D : Set E} {F : E → E → E} {g : E → ℝ} {g' : E → E} {h η : ℝ} {φ : ℝ → E}
    (hh : 0 ≤ h) (hD : IsOpen D)
    (hφ_maps : MapsTo φ (Icc (-h) 0) D)
    (hg_maps : MapsTo g D (Icc 0 h))
    (hg_grad : ∀ z ∈ D, HasGradientAt g (g' z) z)
    (hg'_lip : LocallyLipschitzOn D g')
    (hF_lip : LocallyLipschitzOn (D ×ˢ D) (Function.uncurry F))
    (hwinst_ext : ∀ x ∈ D, ∀ y ∈ D, ‖y‖ < η → ⟪g' x, F x y⟫ ≠ 1)
    (hφ_norm : ∀ θ ∈ Icc (-h) 0, ‖φ θ‖ < η)
    {T₁ T₂ : ℝ} {x₁ x₂ : ℝ → E} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hx₁ : IsSDDSolOn D F g h φ T₁ x₁) (hx₂ : IsSDDSolOn D F g h φ T₂ x₂)
    (hx₁_norm : ∀ t ∈ Icc 0 (min T₁ T₂), ‖x₁ t‖ < η) :
    EqOn x₁ x₂ (Icc (-h) (min T₁ T₂)) := by
  exact uniqueness_of_trajectories_in_ball (U := {y ∈ D | ‖y‖ < η}) hh hD
    (fun θ hθ ↦ ⟨hφ_maps hθ, hφ_norm θ hθ⟩) hg_maps hg_grad hg'_lip hF_lip
    (fun x hx y hy ↦ hwinst_ext x hx y hy.1 hy.2) hT₁ hT₂ hx₁ hx₂
    (fun t ht ↦ ⟨hx₁.mapsTo_domain ⟨(neg_nonpos.mpr hh).trans ht.1,
      ht.2.trans (min_le_left _ _)⟩, hx₁_norm t ht⟩)

/-- **Proposition 1 (Eq. (22), Winston 1974 Theorem 3.1, local form)**: If $\eta > 0$
satisfies $\|y\| < \eta \implies \langle g'(x), F(x, y) \rangle < 1$ for all $x, y \in D$, and
$\|\varphi(\theta)\| < \eta$ on $[-h, 0]$, then solutions with initial function $\varphi$ are
locally unique on $[-h, \min(\widehat{\alpha}, T_1, T_2)]$. -/
theorem proposition1_winston_local_uniqueness [ProperSpace E]
    {D : Set E} {F : E → E → E} {g : E → ℝ} {g' : E → E} {h η : ℝ} {φ : ℝ → E}
    (hh : 0 ≤ h) (hD : IsOpen D)
    (hφ_cont : ContinuousOn φ (Icc (-h) 0)) (hφ_maps : MapsTo φ (Icc (-h) 0) D)
    (hg_maps : MapsTo g D (Icc 0 h))
    (hg_grad : ∀ z ∈ D, HasGradientAt g (g' z) z)
    (hg'_lip : LocallyLipschitzOn D g')
    (hF_lip : LocallyLipschitzOn (D ×ˢ D) (Function.uncurry F))
    (hwinst : ∀ x ∈ D, ∀ y ∈ D, ‖y‖ < η → ⟪g' x, F x y⟫ < 1)
    (hφ_norm : ∀ θ ∈ Icc (-h) 0, ‖φ θ‖ < η) :
    ∃ αHat > 0, ∀ {T₁ T₂ : ℝ} {x₁ x₂ : ℝ → E},
      0 ≤ T₁ → 0 ≤ T₂ →
      IsSDDSolOn D F g h φ T₁ x₁ → IsSDDSolOn D F g h φ T₂ x₂ →
      EqOn x₁ x₂ (Icc (-h) (min αHat (min T₁ T₂))) :=
  remark17_extended_winston_local_uniqueness hh hD hφ_cont hφ_maps hg_maps hg_grad hg'_lip hF_lip
    (fun x hx y hy hlt ↦ ne_of_lt (hwinst x hx y hy hlt)) hφ_norm

/-- **Proposition 1 (Eq. (22), Winston 1974 Theorem 3.1, global ball form)**: Under Eq. (22),
any two SDD solutions with $\|\varphi(\theta)\| < \eta$ on $[-h, 0]$ that remain in
$\{z \in D : \|z\| < \eta\}$ on $[0, \min(T_1, T_2)]$ coincide on
$[-h, \min(T_1, T_2)]$. -/
theorem proposition1_winston_uniqueness [ProperSpace E]
    {D : Set E} {F : E → E → E} {g : E → ℝ} {g' : E → E} {h η : ℝ} {φ : ℝ → E}
    (hh : 0 ≤ h) (hD : IsOpen D)
    (hφ_maps : MapsTo φ (Icc (-h) 0) D)
    (hg_maps : MapsTo g D (Icc 0 h))
    (hg_grad : ∀ z ∈ D, HasGradientAt g (g' z) z)
    (hg'_lip : LocallyLipschitzOn D g')
    (hF_lip : LocallyLipschitzOn (D ×ˢ D) (Function.uncurry F))
    (hwinst : ∀ x ∈ D, ∀ y ∈ D, ‖y‖ < η → ⟪g' x, F x y⟫ < 1)
    (hφ_norm : ∀ θ ∈ Icc (-h) 0, ‖φ θ‖ < η)
    {T₁ T₂ : ℝ} {x₁ x₂ : ℝ → E} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hx₁ : IsSDDSolOn D F g h φ T₁ x₁) (hx₂ : IsSDDSolOn D F g h φ T₂ x₂)
    (hx₁_norm : ∀ t ∈ Icc 0 (min T₁ T₂), ‖x₁ t‖ < η) :
    EqOn x₁ x₂ (Icc (-h) (min T₁ T₂)) :=
  remark17_extended_winston_uniqueness hh hD hφ_maps hg_maps hg_grad hg'_lip hF_lip
    (fun x hx y hy hlt ↦ ne_of_lt (hwinst x hx y hy hlt)) hφ_norm hT₁ hT₂ hx₁ hx₂ hx₁_norm

end BallAndWinstonUniqueness

end Papers.arxiv_2604_10265
