module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umar Raza, Mohsan Raza, Rashid Ali,
   "Invariance of the Initial Coefficient Differences of Ma-Minda Convex Functions",
   arXiv:2606.13112, https://arxiv.org/abs/2606.13112. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13112.Defs
public import Papers.arxiv_2606_13112.Subordinators

import PaperLib.Analysis.UnivalentFunctions.Convexity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Geometric Admissibility of Classical Ma–Minda Subordinators

This module establishes full geometric Ma–Minda subordinator admissibility
(`Complex.IsMaMindaSubordinator`)—univalence on `Metric.ball (0 : ℂ) 1`, conjugate symmetry and
star-convexity of the image domain with respect to `Φ 0 = 1`, and normalized positive derivative at
`0`—along with normalized Carathéodory membership (`Complex.IsNormalizedCaratheodory`) where valid,
for the remaining five classical subordinating families studied in Raza–Raza–Ali (`maMindaPhiSine`,
`maMindaPhiLune`, `maMindaPhiRevLemniscate`, `maMindaPhiCardioid`, and `maMindaPhiBooth`), including
sharpness of the parameter bound `|α| ≤ 1` for the Booth lemniscate family.

## Main declarations

- Sine ($\Phi_{\sin}$): `Complex.injOn_maMindaPhiSine_ball`,
  `Complex.conj_mem_image_maMindaPhiSine`, `Complex.starConvex_image_maMindaPhiSine`,
  `Complex.isMaMindaSubordinator_maMindaPhiSine`, `Complex.isNormalizedCaratheodory_maMindaPhiSine`.
- Lune ($\Phi_l$): `Complex.injOn_maMindaPhiLune_ball`, `Complex.conj_mem_image_maMindaPhiLune`,
  `Complex.isNormalizedCaratheodory_maMindaPhiLune`, `Complex.starConvex_image_maMindaPhiLune`,
  `Complex.isMaMindaSubordinator_maMindaPhiLune`.
- Reverse lemniscate ($\Phi_{RL}$): `Complex.injOn_maMindaPhiRevLemniscate_ball`,
  `Complex.conj_mem_image_maMindaPhiRevLemniscate`,
  `Complex.starConvex_image_maMindaPhiRevLemniscate`,
  `Complex.isMaMindaSubordinator_maMindaPhiRevLemniscate`,
  `Complex.isNormalizedCaratheodory_maMindaPhiRevLemniscate`.
- Cardioid ($\Phi_C$): `Complex.injOn_maMindaPhiCardioid_ball`,
  `Complex.conj_mem_image_maMindaPhiCardioid`, `Complex.starConvex_image_maMindaPhiCardioid`,
  `Complex.isMaMindaSubordinator_maMindaPhiCardioid`.
- Booth lemniscate ($\Phi_{\mathcal{BS}}(\alpha)$): `Complex.injOn_maMindaPhiBooth_ball`,
  `Complex.injOn_maMindaPhiBooth_ball_iff`, `Complex.conj_mem_image_maMindaPhiBooth`,
  `Complex.starConvex_image_maMindaPhiBooth`, `Complex.isMaMindaSubordinator_maMindaPhiBooth`,
  `Complex.isMaMindaSubordinator_maMindaPhiBooth_iff`.

## Source correspondence

In `Convex.tex`:
- Example 2.5 (lines 868–891): `Complex.injOn_maMindaPhiSine_ball`,
  `Complex.conj_mem_image_maMindaPhiSine`, `Complex.starConvex_image_maMindaPhiSine`,
  `Complex.isMaMindaSubordinator_maMindaPhiSine`, `Complex.isNormalizedCaratheodory_maMindaPhiSine`,
  `Complex.injOn_maMindaPhiLune_ball`, `Complex.conj_mem_image_maMindaPhiLune`,
  `Complex.isNormalizedCaratheodory_maMindaPhiLune`, `Complex.starConvex_image_maMindaPhiLune`,
  `Complex.isMaMindaSubordinator_maMindaPhiLune`, `Complex.injOn_maMindaPhiRevLemniscate_ball`,
  `Complex.conj_mem_image_maMindaPhiRevLemniscate`,
  `Complex.starConvex_image_maMindaPhiRevLemniscate`,
  `Complex.isMaMindaSubordinator_maMindaPhiRevLemniscate`,
  `Complex.isNormalizedCaratheodory_maMindaPhiRevLemniscate`,
  `Complex.injOn_maMindaPhiCardioid_ball`, `Complex.conj_mem_image_maMindaPhiCardioid`,
  `Complex.starConvex_image_maMindaPhiCardioid`, `Complex.isMaMindaSubordinator_maMindaPhiCardioid`,
  `Complex.injOn_maMindaPhiBooth_ball`, `Complex.injOn_maMindaPhiBooth_ball_iff`,
  `Complex.conj_mem_image_maMindaPhiBooth`, `Complex.starConvex_image_maMindaPhiBooth`,
  `Complex.isMaMindaSubordinator_maMindaPhiBooth`,
  `Complex.isMaMindaSubordinator_maMindaPhiBooth_iff`.
- Example 2.7 (lines 898–909): `Complex.isMaMindaSubordinator_maMindaPhiLune`.

-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2606_13112

/-! ### 1. Alexander–Robertson analytic starlikeness criterion and shared helpers -/

section AnalyticStarlikeness

private lemma hasDerivAt_normSq_comp_real {u u' : ℝ → ℂ} {t : ℝ} (hu : HasDerivAt u (u' t) t) :
    HasDerivAt (fun s : ℝ ↦ normSq (u s)) (2 * (starRingEnd ℂ (u t) * u' t).re) t := by
  have hre := reCLM.hasFDerivAt.comp_hasDerivAt t hu
  have him := imCLM.hasFDerivAt.comp_hasDerivAt t hu
  refine (((hre.fun_mul hre).fun_add (him.fun_mul him)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [normSq_apply, reCLM_apply, imCLM_apply])).congr_deriv ?_
  simp only [Function.comp_apply, reCLM_apply, imCLM_apply, mul_re, conj_re, conj_im, neg_mul,
    sub_neg_eq_add]
  ring

private lemma normSq_invFunOn_mul_le_of_re_mul_deriv_div_pos {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hinj : InjOn g (ball 0 1)) (hg0 : g 0 = 0)
    (hstar : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → 0 < (z * deriv g z / g z).re) {w : ℂ}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * w ∈ g '' ball 0 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    normSq (Function.invFunOn g (ball 0 1) ((t : ℂ) * w)) ≤
      normSq (Function.invFunOn g (ball 0 1) w) := by
  by_cases hw0 : w = 0
  · simp [hw0]
  set invG : ℂ → ℂ := Function.invFunOn g (ball 0 1)
  set γ : ℝ → ℂ := fun s ↦ (s : ℂ) * w
  have hU := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hg hinj
  have hinvG : DifferentiableOn ℂ invG (g '' ball 0 1) :=
    DifferentiableOn.invFunOn hg isOpen_ball hinj
  set u : ℝ → ℂ := fun s ↦ invG (γ s)
  set u' : ℝ → ℂ := fun s ↦ w * deriv invG (γ s)
  set ψ : ℝ → ℝ := fun s ↦ normSq (u s)
  have hγ_d : ∀ s : ℝ, HasDerivAt γ w s := fun s ↦ by
    simpa [γ] using (hasDerivAt_id s).ofReal_comp.mul_const w
  have hu_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt u (u' s) s := fun s hs ↦ by
    have hmem : γ s ∈ g '' ball 0 1 := hseg s hs
    have h1 := (hinvG.differentiableAt (hU.mem_nhds hmem)).hasDerivAt.scomp s (hγ_d s)
    exact h1.congr_deriv (by simp [u', smul_eq_mul])
  have hψ_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (2 * (starRingEnd ℂ (u s) * u' s).re) s :=
    fun s hs ↦ hasDerivAt_normSq_comp_real (hu_d s hs)
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (fun s hs ↦ (hψ_d s hs).continuousAt.continuousWithinAt)
  refine (ht₀_max ht).trans ?_
  by_cases ht₀_0 : t₀ = 0
  · subst ht₀_0
    have hu0 : u 0 = 0 := by
      simpa [u, γ, invG, hg0] using hinj.leftInvOn_invFunOn (mem_ball_self one_pos)
    simp only [ψ, hu0, map_zero]; exact normSq_nonneg _
  by_cases ht₀_1 : t₀ = 1
  · subst ht₀_1; simp [ψ, u, γ]
  have ht₀_oo : t₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne ht₀_mem.1 (Ne.symm ht₀_0), lt_of_le_of_ne ht₀_mem.2 ht₀_1⟩
  by_cases huz : u t₀ = 0
  · simp only [ψ, huz, map_zero]; exact normSq_nonneg _
  have hψ'0 :=
    (ht₀_max.isLocalMax (Icc_mem_nhds ht₀_oo.1 ht₀_oo.2)).hasDerivAt_eq_zero (hψ_d t₀ ht₀_mem)
  set z : ℂ := u t₀
  have hgz : g z = γ t₀ := Function.invFunOn_eq (hseg t₀ ht₀_mem)
  have hzB : z ∈ ball (0 : ℂ) 1 := Function.invFunOn_mem (hseg t₀ ht₀_mem)
  have hdfz : deriv g z ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hg isOpen_ball hinj hzB
  have hd_inv : deriv invG (γ t₀) = (deriv g z)⁻¹ :=
    hgz ▸ (TauCeti.hasDerivAt_invFunOn hg isOpen_ball hinj hzB).deriv
  set Q : ℂ := z * deriv g z / g z
  have hQ_re : 0 < Q.re := hstar z hzB huz
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by simp [h0] at hQ_re
  have ht₀_c : (t₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht₀_oo.1.ne'
  have hgz_ne : g z ≠ 0 := by rw [hgz]; exact mul_ne_zero ht₀_c hw0
  have hprod : starRingEnd ℂ z * u' t₀ = ((normSq z / t₀ : ℝ) : ℂ) * Q⁻¹ := by
    have hcz : starRingEnd ℂ z * z = (normSq z : ℂ) := by rw [mul_comm, mul_conj]
    have hw_eq : w = g z / (t₀ : ℂ) := by rw [hgz, mul_div_cancel_left₀ _ ht₀_c]
    dsimp only [u', Q]; rw [hd_inv, hw_eq, ofReal_div]
    field_simp [ht₀_c, hdfz, hgz_ne, huz]; exact hcz
  have hre_pos : 0 < (starRingEnd ℂ z * u' t₀).re := by
    rw [hprod, re_ofReal_mul, inv_re]
    exact mul_pos (div_pos (normSq_pos.mpr huz) ht₀_oo.1) (div_pos hQ_re (normSq_pos.mpr hQ_ne))
  linarith

private lemma starConvex_image_ball_of_re_mul_deriv_div_sub_pos {Φ : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hinj : Set.InjOn Φ (Metric.ball 0 1))
    (hstar : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → 0 < (z * deriv Φ z / (Φ z - Φ 0)).re) :
    StarConvex ℝ (Φ 0) (Φ '' Metric.ball 0 1) := by
  let g : ℂ → ℂ := fun z ↦ Φ z - Φ 0
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) := hΦ.sub_const (Φ 0)
  have hg_inj : InjOn g (ball 0 1) := fun z₁ hz₁ z₂ hz₂ heq ↦ hinj hz₁ hz₂ (sub_left_inj.mp heq)
  have hg0 : g 0 = 0 := sub_self (Φ 0)
  have hg_star : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → 0 < (z * deriv g z / g z).re := fun z hz hz0 ↦ by
    dsimp only [g]; rw [deriv_sub_const]; exact hstar z hz hz0
  have hU := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hg_diff hg_inj
  rintro _ ⟨z₀, hz₀, rfl⟩ a b ha hb hab
  obtain rfl : a = 1 - b := by linarith
  set r : ℝ := ‖z₀‖
  have hr_lt : r < 1 := mem_ball_zero_iff.mp hz₀
  have hsmul : ∀ s : Icc (0 : ℝ) 1, (s : ℝ) • z₀ ∈ closedBall (0 : ℂ) r := fun s ↦ by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg s.2.1]
    exact mul_le_of_le_one_left (norm_nonneg z₀) s.2.2
  set Ψ : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℂ := fun p ↦ (p.2 : ℝ) • g ((p.1 : ℝ) • z₀)
  have hΨ_cont : Continuous Ψ :=
    (continuous_subtype_val.comp continuous_snd).smul
      ((hg_diff.continuousOn.comp_continuous (continuous_subtype_val.smul continuous_const)
        fun s ↦ closedBall_subset_ball hr_lt (hsmul s)).comp continuous_fst)
  set S : Set (Icc (0 : ℝ) 1) := {s | ∀ t : Icc (0 : ℝ) 1, Ψ (s, t) ∈ g '' ball 0 1}
  have h0_mem : (⟨0, left_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ S := fun t ↦
    (show Ψ (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) = g 0 by simp [Ψ, hg0]) ▸
      mem_image_of_mem g (mem_ball_self one_pos)
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun s hs ↦ by
    obtain ⟨V, W, hV_open, _, hsV, hW_univ, hVsub⟩ := generalized_tube_lemma isCompact_singleton
      isCompact_univ (hU.preimage hΨ_cont) (show {s} ×ˢ (univ : Set (Icc (0 : ℝ) 1)) ⊆
        Ψ ⁻¹' (g '' ball 0 1) by
          rintro ⟨s', t'⟩ ⟨hs', _⟩; simp only [mem_singleton_iff] at hs'; subst hs'; exact hs t')
    exact mem_of_superset (hV_open.mem_nhds (hsV rfl)) fun _ hs' t' ↦
      hVsub ⟨hs', hW_univ (mem_univ t')⟩
  have hS_closed : IsClosed S := isSeqClosed_iff_isClosed.mp fun seq s₀ hseq hlim t ↦ by
    set zn : ℕ → ℂ := fun n ↦ Function.invFunOn g (ball 0 1) (Ψ (seq n, t))
    have hzn_mem : ∀ n, zn n ∈ closedBall (0 : ℂ) r := fun n ↦ by
      have hseg_n : ∀ u ∈ Icc (0 : ℝ) 1, (u : ℂ) * g ((seq n : ℝ) • z₀) ∈ g '' ball 0 1 :=
        fun u hu ↦ by simpa [Ψ, Complex.real_smul] using hseq n ⟨u, hu⟩
      have hbound := normSq_invFunOn_mul_le_of_re_mul_deriv_div_pos hg_diff hg_inj hg0 hg_star
        hseg_n t.2
      rw [← Complex.real_smul,
        hg_inj.leftInvOn_invFunOn (closedBall_subset_ball hr_lt (hsmul (seq n)))] at hbound
      have hsq_r : normSq ((seq n : ℝ) • z₀) ≤ r ^ 2 := by
        rw [normSq_eq_norm_sq]
        nlinarith [mem_closedBall_zero_iff.mp (hsmul (seq n)), norm_nonneg ((seq n : ℝ) • z₀)]
      have hsq : ‖zn n‖ ^ 2 ≤ r ^ 2 := normSq_eq_norm_sq _ ▸ hbound.trans hsq_r
      rw [mem_closedBall_zero_iff]; nlinarith [norm_nonneg (zn n), norm_nonneg z₀]
    obtain ⟨zstar, hzstar_mem, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) r).tendsto_subseq hzn_mem
    have hzstar_B := closedBall_subset_ball hr_lt hzstar_mem
    have heq := tendsto_nhds_unique ((hΨ_cont.tendsto (s₀, t)).comp
        ((hlim.comp hφ_mono.tendsto_atTop).prodMk_nhds tendsto_const_nhds))
      ((((hg_diff.differentiableAt (isOpen_ball.mem_nhds hzstar_B)).continuousAt.tendsto).comp
        hφ_lim).congr fun k ↦ Function.invFunOn_eq (hseq (φ k) t))
    exact heq ▸ mem_image_of_mem g hzstar_B
  have hconn := Subtype.connectedSpace (isConnected_Icc (a := (0 : ℝ)) (b := 1) zero_le_one)
  have hS_univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, h0_mem⟩
  obtain ⟨z, hz, hgz⟩ :
      Ψ (⟨1, right_mem_Icc.mpr zero_le_one⟩, ⟨b, ⟨hb, by linarith⟩⟩) ∈ g '' ball 0 1 :=
    (hS_univ ▸ mem_univ _) _
  refine ⟨z, hz, ?_⟩
  simp only [Ψ, g, Complex.real_smul, ofReal_sub, ofReal_one, one_mul] at hgz ⊢
  linear_combination hgz

private lemma conj_mem_image_ball_of_map_conj {Φ : ℂ → ℂ}
    (hconj : ∀ z ∈ Metric.ball (0 : ℂ) 1, Φ (starRingEnd ℂ z) = starRingEnd ℂ (Φ z)) :
    ∀ w ∈ Φ '' Metric.ball 0 1, starRingEnd ℂ w ∈ Φ '' Metric.ball 0 1 := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨starRingEnd ℂ z, by rwa [mem_ball_zero_iff, Complex.norm_conj, ← mem_ball_zero_iff],
    hconj z hz⟩

private lemma sq_cpow_half_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    (w ^ ((1 / 2 : ℝ) : ℂ)) ^ 2 = w := by
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
  rw [Complex.cpow_def_of_ne_zero hw_ne, ← Complex.exp_nat_mul]
  have hexp : ((2 : ℕ) : ℂ) * (Complex.log w * ((1 / 2 : ℝ) : ℂ)) = Complex.log w := by
    push_cast; ring
  rw [hexp, Complex.exp_log hw_ne]

private lemma re_cpow_half_pos_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    0 < (w ^ ((1 / 2 : ℝ) : ℂ)).re := by
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
  obtain ⟨hlo, hhi⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))
  rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.exp_re]
  have him_eq : (Complex.log w * ((1 / 2 : ℝ) : ℂ)).im = w.arg / 2 := by
    rw [Complex.mul_im, Complex.log_im, ofReal_re, ofReal_im, mul_zero, zero_add]; ring
  have him_mem : (Complex.log w * ((1 / 2 : ℝ) : ℂ)).im ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [him_eq]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo him_mem)

private lemma one_add_re_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : 0 < (1 + z).re := by
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hre : -‖z‖ ≤ z.re := by linarith [neg_abs_le z.re, Complex.abs_re_le_norm z]
  simp only [add_re, one_re]; linarith

end AnalyticStarlikeness

/-! ### 2. Sine subordinator $\Phi_{\sin}(z) = 1 + \sin z$ -/

section Sine

private lemma sin_cos_re_im (z : ℂ) :
    (Complex.sin z).re = Real.sin z.re * Real.cosh z.im ∧
      (Complex.sin z).im = Real.cos z.re * Real.sinh z.im ∧
      (Complex.cos z).re = Real.cos z.re * Real.cosh z.im ∧
      (Complex.cos z).im = -(Real.sin z.re * Real.sinh z.im) := by
  rw [Complex.sin_eq z, Complex.cos_eq z]
  simp [← ofReal_sin, ← ofReal_cos, ← ofReal_sinh, ← ofReal_cosh]

private lemma deriv_maMindaPhiSine (z : ℂ) : deriv maMindaPhiSine z = Complex.cos z := by
  rw [maMindaPhiSine_def]; exact ((Complex.hasDerivAt_sin z).const_add 1).deriv

private lemma re_deriv_maMindaPhiSine_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (deriv maMindaPhiSine z).re := by
  rw [deriv_maMindaPhiSine, (sin_cos_re_im z).2.2.1]
  have hre : |z.re| < Real.pi / 2 := by
    linarith [Complex.abs_re_le_norm z, mem_ball_zero_iff.mp hz, Real.pi_gt_three]
  exact mul_pos (Real.cos_pos_of_mem_Ioo (abs_lt.mp hre)) (Real.cosh_pos z.im)

/-- `Complex.maMindaPhiSine` ($\Phi_{\sin}(z) = 1 + \sin z$) is univalent (injective) on
`Metric.ball (0 : ℂ) 1`. -/
theorem injOn_maMindaPhiSine_ball : Set.InjOn maMindaPhiSine (Metric.ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ heq
  by_contra hne
  have hpos := re_div_sub_pos_of_convex_of_deriv_re_pos (convex_ball (0 : ℂ) 1)
    (fun _ hw ↦ re_deriv_maMindaPhiSine_pos hw) hz₁ hz₂ hne
  rw [heq, sub_self, zero_div, zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- The image of `Metric.ball (0 : ℂ) 1` under `Complex.maMindaPhiSine` is symmetric with respect
to the real axis. -/
theorem conj_mem_image_maMindaPhiSine :
    ∀ w ∈ maMindaPhiSine '' Metric.ball 0 1,
      starRingEnd ℂ w ∈ maMindaPhiSine '' Metric.ball 0 1 :=
  conj_mem_image_ball_of_map_conj fun z _ ↦ by
    rw [maMindaPhiSine_apply, maMindaPhiSine_apply, Complex.sin_conj, map_add, map_one]

/-- The image of `Metric.ball (0 : ℂ) 1` under `Complex.maMindaPhiSine` is starlike with respect to
`1 = maMindaPhiSine 0`. -/
theorem starConvex_image_maMindaPhiSine :
    StarConvex ℝ (1 : ℂ) (maMindaPhiSine '' Metric.ball 0 1) := by
  rw [← maMindaPhiSine_zero]
  refine starConvex_image_ball_of_re_mul_deriv_div_sub_pos differentiableOn_maMindaPhiSine
    injOn_maMindaPhiSine_ball fun z hz hz0 ↦ ?_
  have hsin_ne : Complex.sin z ≠ 0 := fun h0 ↦ hz0 (injOn_maMindaPhiSine_ball hz
    (mem_ball_self one_pos) (by rw [maMindaPhiSine_apply, h0, add_zero, maMindaPhiSine_zero]))
  have hsub : maMindaPhiSine z - maMindaPhiSine 0 = Complex.sin z := by
    rw [maMindaPhiSine_apply, maMindaPhiSine_zero, add_sub_cancel_left]
  rw [deriv_maMindaPhiSine, hsub, div_eq_mul_inv]
  obtain ⟨hs_re, hs_im, hc_re, hc_im⟩ := sin_cos_re_im z
  have hre_id : (z * Complex.cos z * (Complex.sin z)⁻¹).re =
      (z.re * Real.sin z.re * Real.cos z.re + z.im * Real.sinh z.im * Real.cosh z.im) /
        normSq (Complex.sin z) := by
    have hc2 : Real.cosh z.im ^ 2 - Real.sinh z.im ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq z.im
    have hs2 : Real.sin z.re ^ 2 + Real.cos z.re ^ 2 = 1 := Real.sin_sq_add_cos_sq z.re
    rw [mul_assoc, Complex.mul_re, Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im,
      hc_re, hc_im, hs_re, hs_im]
    field_simp [(normSq_pos.mpr hsin_ne).ne']
    linear_combination z.re * Real.sin z.re * Real.cos z.re * hc2 +
      z.im * Real.sinh z.im * Real.cosh z.im * hs2
  rw [hre_id]
  refine div_pos ?_ (normSq_pos.mpr hsin_ne)
  have hx_lt : |z.re| < Real.pi / 2 := by
    linarith [Complex.abs_re_le_norm z, mem_ball_zero_iff.mp hz, Real.pi_gt_three]
  have hcos_pos : 0 < Real.cos z.re := Real.cos_pos_of_mem_Ioo (abs_lt.mp hx_lt)
  have hcosh_pos : 0 < Real.cosh z.im := Real.cosh_pos z.im
  have hx_abs : z.re * Real.sin z.re = |z.re| * Real.sin |z.re| := by
    rcases le_total 0 z.re with hx | hx <;> simp [abs_of_nonneg, abs_of_nonpos, hx]
  have hy_abs : z.im * Real.sinh z.im = |z.im| * Real.sinh |z.im| := by
    rcases le_total 0 z.im with hy | hy <;> simp [abs_of_nonneg, abs_of_nonpos, hy]
  rw [hx_abs, hy_abs]
  by_cases hx0 : z.re = 0
  · have hy_pos : 0 < |z.im| := abs_pos.mpr fun hy0 ↦ hz0 (Complex.ext hx0 hy0)
    have hsh_pos : 0 < Real.sinh |z.im| := Real.sinh_pos_iff.mpr hy_pos
    simp only [hx0, abs_zero, zero_mul, zero_add]
    positivity
  · have hx_pos : 0 < |z.re| := abs_pos.mpr hx0
    have hsin_pos : 0 < Real.sin |z.re| :=
      Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith [Real.pi_pos])
    have hy_nn : 0 ≤ |z.im| * Real.sinh |z.im| * Real.cosh z.im := by
      rcases (abs_nonneg z.im).eq_or_lt with hy0 | hy_pos
      · simp [← hy0]
      · have hsh_pos : 0 < Real.sinh |z.im| := Real.sinh_pos_iff.mpr hy_pos
        positivity
    have hx_strict : 0 < |z.re| * Real.sin |z.re| * Real.cos z.re := by positivity
    linarith

/-- `Complex.maMindaPhiSine` ($\Phi_{\sin}(z) = 1 + \sin z$) belongs to
`Complex.IsMaMindaSubordinator`. -/
theorem isMaMindaSubordinator_maMindaPhiSine : IsMaMindaSubordinator maMindaPhiSine :=
  isMaMindaSubordinator_iff.mpr
    ⟨differentiableOn_maMindaPhiSine, injOn_maMindaPhiSine_ball, conj_mem_image_maMindaPhiSine,
      starConvex_image_maMindaPhiSine, maMindaPhiSine_zero,
      by simp [deriv_maMindaPhiSine_zero], by simp [deriv_maMindaPhiSine_zero]⟩

private lemma one_sub_sq_mul_cosh_sq_le_one (y : ℝ) : (1 - y ^ 2) * Real.cosh y ^ 2 ≤ 1 := by
  suffices hnonneg : ∀ t : ℝ, 0 ≤ t → (1 - t ^ 2) * Real.cosh t ^ 2 ≤ 1 by
    have habs := hnonneg |y| (abs_nonneg y)
    rwa [sq_abs, Real.cosh_abs] at habs
  intro t ht
  let h : ℝ → ℝ := fun u ↦ u * Real.cosh u - (1 - u ^ 2) * Real.sinh u
  have hh_deriv : ∀ u : ℝ, HasDerivAt h (u ^ 2 * Real.cosh u + 3 * u * Real.sinh u) u := fun u ↦ by
    have h1 := (hasDerivAt_id' u).fun_mul (Real.hasDerivAt_cosh u)
    have h2 := ((hasDerivAt_pow 2 u).const_sub 1).fun_mul (Real.hasDerivAt_sinh u)
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hh_mono : MonotoneOn h (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ ↦ (hh_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hh_deriv u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    rw [interior_Ici, mem_Ioi] at hu
    rw [(hh_deriv u).deriv]
    have hsh : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
    have hch : 0 < Real.cosh u := Real.cosh_pos u
    positivity
  let g : ℝ → ℝ := fun u ↦ 1 - (1 - u ^ 2) * Real.cosh u ^ 2
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (2 * Real.cosh u * h u) u := fun u ↦ by
    have h1 := ((hasDerivAt_pow 2 u).const_sub 1).fun_mul
      ((Real.hasDerivAt_cosh u).fun_mul (Real.hasDerivAt_cosh u))
    exact ((hasDerivAt_const u (1 : ℝ)).fun_sub
      (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by ring))).congr_deriv
      (by dsimp only [h]; ring)
  have hg_mono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ ↦ (hg_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hg_deriv u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    rw [interior_Ici, mem_Ioi] at hu
    rw [(hg_deriv u).deriv]
    have hh_u : 0 ≤ h u := by simpa [h] using hh_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hu.le hu.le
    have hch : 0 < Real.cosh u := Real.cosh_pos u
    positivity
  have hg_t : 0 ≤ g t := by simpa [g] using hg_mono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  dsimp only [g] at hg_t; linarith

/-- `Complex.maMindaPhiSine` ($\Phi_{\sin}(z) = 1 + \sin z$) belongs to the normalized Carathéodory
class $\mathcal{P}$. -/
theorem isNormalizedCaratheodory_maMindaPhiSine : IsNormalizedCaratheodory maMindaPhiSine := by
  refine isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr
    ⟨differentiableOn_maMindaPhiSine, fun z hz ↦ ?_⟩, maMindaPhiSine_zero⟩
  rw [maMindaPhiSine_apply, add_re, one_re, (sin_cos_re_im z).1]
  have hns : z.re ^ 2 + z.im ^ 2 < 1 := by
    have h1 : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by rw [sq, sq, ← normSq_apply, normSq_eq_norm_sq]
    nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  have hsin_sq : Real.sin z.re ^ 2 ≤ z.re ^ 2 := by
    rw [← sq_abs (Real.sin z.re), ← sq_abs z.re]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  have hprod_sq : (Real.sin z.re * Real.cosh z.im) ^ 2 < 1 :=
    calc (Real.sin z.re * Real.cosh z.im) ^ 2
        = Real.sin z.re ^ 2 * Real.cosh z.im ^ 2 := mul_pow _ _ 2
      _ ≤ z.re ^ 2 * Real.cosh z.im ^ 2 := mul_le_mul_of_nonneg_right hsin_sq (sq_nonneg _)
      _ < (1 - z.im ^ 2) * Real.cosh z.im ^ 2 :=
          mul_lt_mul_of_pos_right (by linarith) (sq_pos_of_pos (Real.cosh_pos z.im))
      _ ≤ 1 := one_sub_sq_mul_cosh_sq_le_one z.im
  have habs : |Real.sin z.re * Real.cosh z.im| < 1 := by
    rw [← sq_abs] at hprod_sq
    nlinarith [abs_nonneg (Real.sin z.re * Real.cosh z.im)]
  linarith [(abs_lt.mp habs).1]

end Sine

/-! ### 3. Lune subordinator $\Phi_l(z) = z + \sqrt{1 + z^2}$ -/

section Lune

private lemma one_add_sq_re_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : 0 < (1 + z ^ 2).re :=
  one_add_re_pos (mem_ball_zero_iff.mpr
    (by rw [norm_pow]; nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]))

private lemma sq_maMindaPhiLune_sub {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (maMindaPhiLune z - z) ^ 2 = 1 + z ^ 2 := by
  rw [maMindaPhiLune_apply, add_sub_cancel_left]
  exact sq_cpow_half_of_re_pos (one_add_sq_re_pos hz)

private lemma mul_maMindaPhiLune_sub_two_mul {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    maMindaPhiLune z * (maMindaPhiLune z - 2 * z) = 1 := by
  linear_combination sq_maMindaPhiLune_sub hz

private lemma maMindaPhiLune_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    maMindaPhiLune z ≠ 0 := fun h0 ↦ by
  have hmul := mul_maMindaPhiLune_sub_two_mul hz
  rw [h0, zero_mul] at hmul; exact zero_ne_one hmul

private lemma maMindaPhiLune_sub_inv {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    maMindaPhiLune z - (maMindaPhiLune z)⁻¹ = 2 * z := by
  have hne := maMindaPhiLune_ne_zero hz
  refine mul_left_cancel₀ hne ?_
  rw [mul_sub, mul_inv_cancel₀ hne]; linear_combination mul_maMindaPhiLune_sub_two_mul hz

/-- `Complex.maMindaPhiLune` ($\Phi_l(z) = z + \sqrt{1 + z^2}$) is univalent (injective) on
`Metric.ball (0 : ℂ) 1`. -/
theorem injOn_maMindaPhiLune_ball : Set.InjOn maMindaPhiLune (Metric.ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ heq
  have h1 := maMindaPhiLune_sub_inv hz₁; rw [heq] at h1
  linear_combination (maMindaPhiLune_sub_inv hz₂ - h1) / 2

/-- The image of `Metric.ball (0 : ℂ) 1` under `Complex.maMindaPhiLune` is symmetric with respect
to the real axis. -/
theorem conj_mem_image_maMindaPhiLune :
    ∀ w ∈ maMindaPhiLune '' Metric.ball 0 1,
      starRingEnd ℂ w ∈ maMindaPhiLune '' Metric.ball 0 1 :=
  conj_mem_image_ball_of_map_conj fun z hz ↦ by
    have hre : 0 < (1 + z ^ 2).re := one_add_sq_re_pos hz
    have harg : (starRingEnd ℂ (1 + z ^ 2)).arg ≠ Real.pi := fun hpi ↦ by
      have hlt := (Complex.arg_eq_pi_iff.mp hpi).1
      rw [conj_re] at hlt
      linarith
    have hc := Complex.cpow_conj (starRingEnd ℂ (1 + z ^ 2)) ((1 / 2 : ℝ) : ℂ) harg
    simp only [conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply, map_add, map_one,
      map_pow] at hc
    rw [maMindaPhiLune_apply, maMindaPhiLune_apply, map_add, hc]

private lemma re_maMindaPhiLune_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (maMindaPhiLune z).re := by
  set w : ℂ := maMindaPhiLune z
  have hw_ne : w ≠ 0 := maMindaPhiLune_ne_zero hz
  have hadd : w + w⁻¹ = 2 * (1 + z ^ 2) ^ ((1 / 2 : ℝ) : ℂ) := by
    have hsub : w - w⁻¹ = 2 * z := maMindaPhiLune_sub_inv hz
    have hw_def : w = z + (1 + z ^ 2) ^ ((1 / 2 : ℝ) : ℂ) := maMindaPhiLune_apply z
    linear_combination 2 * hw_def - hsub
  have hs_re : 0 < ((1 + z ^ 2) ^ ((1 / 2 : ℝ) : ℂ)).re :=
    re_cpow_half_pos_of_re_pos (one_add_sq_re_pos hz)
  have hre := congrArg re hadd
  rw [add_re, inv_re] at hre
  have h2_re : (2 * (1 + z ^ 2) ^ ((1 / 2 : ℝ) : ℂ)).re =
      2 * ((1 + z ^ 2) ^ ((1 / 2 : ℝ) : ℂ)).re := by simp
  rw [h2_re] at hre
  have hns : 0 < normSq w := normSq_pos.mpr hw_ne
  have hfac : w.re * (1 + (normSq w)⁻¹) = 2 * ((1 + z ^ 2) ^ ((1 / 2 : ℝ) : ℂ)).re := by
    rw [← hre, div_eq_mul_inv]; ring
  have hpos_inv : 0 < 1 + (normSq w)⁻¹ := by positivity
  nlinarith

/-- `Complex.maMindaPhiLune` ($\Phi_l(z) = z + \sqrt{1 + z^2}$) belongs to the normalized
Carathéodory class $\mathcal{P}$. -/
theorem isNormalizedCaratheodory_maMindaPhiLune : IsNormalizedCaratheodory maMindaPhiLune :=
  isNormalizedCaratheodory_iff.mpr
    ⟨isCaratheodoryOnDisc_iff.mpr
      ⟨differentiableOn_maMindaPhiLune, fun _ hz ↦ (re_maMindaPhiLune_pos hz).le⟩,
      maMindaPhiLune_zero⟩

/-- The image of `Metric.ball (0 : ℂ) 1` under `Complex.maMindaPhiLune` is starlike with respect to
`1 = maMindaPhiLune 0`. -/
theorem starConvex_image_maMindaPhiLune :
    StarConvex ℝ (1 : ℂ) (maMindaPhiLune '' Metric.ball 0 1) := by
  rw [← maMindaPhiLune_zero]
  refine starConvex_image_ball_of_re_mul_deriv_div_sub_pos differentiableOn_maMindaPhiLune
    injOn_maMindaPhiLune_ball fun z hz hz0 ↦ ?_
  set w : ℂ := maMindaPhiLune z
  have hw_ne : w ≠ 0 := maMindaPhiLune_ne_zero hz
  have hw_rel : w * (w - 2 * z) = 1 := mul_maMindaPhiLune_sub_two_mul hz
  have hwz_ne : w - z ≠ 0 := fun h0 ↦ by
    have hsq := sq_maMindaPhiLune_sub hz
    rw [show maMindaPhiLune z = w from rfl, h0, zero_pow two_ne_zero] at hsq
    have hre := one_add_sq_re_pos hz
    rw [← hsq, zero_re] at hre
    exact lt_irrefl 0 hre
  have hd_rel : (w - z) * deriv maMindaPhiLune z = w := by
    have hev : (fun u ↦ maMindaPhiLune u * (maMindaPhiLune u - 2 * u)) =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun u hu ↦
        mul_maMindaPhiLune_sub_two_mul hu
    have hfd : HasDerivAt maMindaPhiLune (deriv maMindaPhiLune z) z :=
      (differentiableOn_maMindaPhiLune.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h2u : HasDerivAt (fun u : ℂ ↦ 2 * u) 2 z := by
      simpa using (hasDerivAt_id' z).const_mul (2 : ℂ)
    have hprod := hfd.fun_mul (hfd.fun_sub h2u)
    have hEq := hprod.deriv.symm.trans (hev.deriv_eq.trans (deriv_const z (1 : ℂ)))
    dsimp only [w] at *
    linear_combination hEq / 2
  have hw1_ne : w - 1 ≠ 0 := sub_ne_zero.mpr fun hw1 ↦
    hz0 (injOn_maMindaPhiLune_ball hz (mem_ball_self one_pos) (hw1.trans maMindaPhiLune_zero.symm))
  have hw2_eq : w ^ 2 + 1 = 2 * w * (w - z) := by linear_combination -hw_rel
  have hw2_ne : w ^ 2 + 1 ≠ 0 := by
    rw [hw2_eq]; exact mul_ne_zero (mul_ne_zero two_ne_zero hw_ne) hwz_ne
  have hquot : z * deriv maMindaPhiLune z / (w - maMindaPhiLune 0) =
      w * (w + 1) / (w ^ 2 + 1) := by
    rw [maMindaPhiLune_zero]
    field_simp [hw1_ne, hw2_ne]
    linear_combination 2 * z * w * hd_rel - (w + z * deriv maMindaPhiLune z) * hw_rel
  rw [hquot, div_eq_mul_inv]
  set u : ℝ := w.re
  set R : ℝ := normSq w
  have hu_pos : 0 < u := re_maMindaPhiLune_pos hz
  have hR_pos : 0 < R := normSq_pos.mpr hw_ne
  have hns_lt : (R - 1) ^ 2 < 4 * u ^ 2 := by
    have h2zw : w ^ 2 - 1 = 2 * z * w := by linear_combination hw_rel
    have hnorm_lt : ‖w ^ 2 - 1‖ < 2 * ‖w‖ := by
      rw [h2zw, norm_mul, norm_mul, Complex.norm_ofNat]
      nlinarith [mem_ball_zero_iff.mp hz, norm_pos_iff.mpr hw_ne]
    have hns_ineq : normSq (w ^ 2 - 1) < 4 * R := by
      dsimp only [R]; rw [normSq_eq_norm_sq, normSq_eq_norm_sq]
      nlinarith [norm_nonneg (w ^ 2 - 1)]
    have hexp : normSq (w ^ 2 - 1) - 4 * R = (R - 1) ^ 2 - 4 * u ^ 2 := by
      dsimp only [R, u]
      simp only [normSq_apply, sq, sub_re, one_re, mul_re, sub_im, one_im, mul_im]; ring
    linarith
  have h1R : 1 - R < 2 * u := by nlinarith
  have hre_id : (w * (w + 1) * (w ^ 2 + 1)⁻¹).re =
      (R ^ 2 - R + 2 * u ^ 2 + u * (R + 1)) / normSq (w ^ 2 + 1) := by
    dsimp only [R, u]; rw [Complex.mul_re, Complex.inv_re, Complex.inv_im]
    simp only [sq, mul_re, mul_im, add_re, add_im, one_re, one_im, normSq_apply]
    field_simp [(normSq_pos.mpr hw2_ne).ne']; ring
  rw [hre_id]
  refine div_pos ?_ (normSq_pos.mpr hw2_ne)
  rcases le_or_gt 1 R with hR | hR <;> nlinarith

/-- `Complex.maMindaPhiLune` ($\Phi_l(z) = z + \sqrt{1 + z^2}$) belongs to
`Complex.IsMaMindaSubordinator`. -/
theorem isMaMindaSubordinator_maMindaPhiLune : IsMaMindaSubordinator maMindaPhiLune :=
  isMaMindaSubordinator_iff.mpr
    ⟨differentiableOn_maMindaPhiLune, injOn_maMindaPhiLune_ball, conj_mem_image_maMindaPhiLune,
      starConvex_image_maMindaPhiLune, maMindaPhiLune_zero,
      by simp [deriv_maMindaPhiLune_zero], by simp [deriv_maMindaPhiLune_zero]⟩

end Lune

/-! ### 4. Reverse lemniscate subordinator $\Phi_{RL}(z)$ -/

section RevLemniscate

private noncomputable def revLemniscateA : ℝ := 2 * (Real.sqrt 2 - 1)

private noncomputable def revLemniscateMobius (z : ℂ) : ℂ :=
  -(z + (revLemniscateA : ℂ)) / (1 + (revLemniscateA : ℂ) * z)

private lemma revLemniscateParam_bounds :
    0 < Real.sqrt 2 - 1 ∧ 0 < revLemniscateA ∧ revLemniscateA < 1 ∧
      (Real.sqrt 2 - 1) ^ 2 = 1 - revLemniscateA := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  dsimp only [revLemniscateA]
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by linear_combination hsq⟩

private lemma revLemniscateMobius_den_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + (revLemniscateA : ℂ) * z ≠ 0 := by
  obtain ⟨_, ha0, ha1, _⟩ := revLemniscateParam_bounds
  have hlt : ‖(revLemniscateA : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le]
    nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  exact fun h0 ↦ by simpa [h0] using one_add_re_pos (mem_ball_zero_iff.mpr hlt)

private lemma revLemniscateMobius_mapsTo {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    revLemniscateMobius z ∈ Metric.ball (0 : ℂ) 1 := by
  obtain ⟨_, ha0, ha1, _⟩ := revLemniscateParam_bounds
  have hden : 1 + (revLemniscateA : ℂ) * z ≠ 0 := revLemniscateMobius_den_ne_zero hz
  rw [mem_ball_zero_iff, revLemniscateMobius, norm_div, norm_neg,
    div_lt_one (norm_pos_iff.mpr hden)]
  have hns_z : z.re ^ 2 + z.im ^ 2 < 1 := by
    have h1 : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by rw [sq, sq, ← normSq_apply, normSq_eq_norm_sq]
    nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  have hdiff : ‖1 + (revLemniscateA : ℂ) * z‖ ^ 2 - ‖z + (revLemniscateA : ℂ)‖ ^ 2 =
      (1 - revLemniscateA ^ 2) * (1 - (z.re ^ 2 + z.im ^ 2)) := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    simp only [normSq_apply, add_re, one_re, mul_re, ofReal_re, ofReal_im, add_im, one_im, mul_im]
    ring
  have hpos : 0 < ‖1 + (revLemniscateA : ℂ) * z‖ ^ 2 - ‖z + (revLemniscateA : ℂ)‖ ^ 2 :=
    hdiff ▸ mul_pos (by nlinarith) (by linarith)
  nlinarith [norm_nonneg (1 + (revLemniscateA : ℂ) * z), norm_nonneg (z + (revLemniscateA : ℂ))]

private lemma revLemniscateMobius_involutive {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    revLemniscateMobius (revLemniscateMobius z) = z := by
  have hd1 : 1 + (revLemniscateA : ℂ) * z ≠ 0 := revLemniscateMobius_den_ne_zero hz
  have hd2 : 1 + (revLemniscateA : ℂ) * revLemniscateMobius z ≠ 0 :=
    revLemniscateMobius_den_ne_zero (revLemniscateMobius_mapsTo hz)
  have hw : revLemniscateMobius z * (1 + (revLemniscateA : ℂ) * z) =
      -(z + (revLemniscateA : ℂ)) := div_mul_cancel₀ _ hd1
  rw [revLemniscateMobius, div_eq_iff hd2]; linear_combination -hw

private lemma maMindaPhiRevLemniscate_eq_sub_lemniscate {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    maMindaPhiRevLemniscate z =
      ((Real.sqrt 2 : ℝ) : ℂ) - maMindaPhiLemniscate (revLemniscateMobius z) := by
  obtain ⟨hc0, _, _, hcsq⟩ := revLemniscateParam_bounds
  set c : ℝ := Real.sqrt 2 - 1
  have hMz : revLemniscateMobius z ∈ Metric.ball (0 : ℂ) 1 := revLemniscateMobius_mapsTo hz
  have hden : 1 + (revLemniscateA : ℂ) * z ≠ 0 := revLemniscateMobius_den_ne_zero hz
  set q : ℂ := (1 - z) / (1 + (revLemniscateA : ℂ) * z)
  have h1M : 1 + revLemniscateMobius z = (c : ℂ) ^ 2 * q := by
    have hcsq_c : (c : ℂ) ^ 2 = 1 - (revLemniscateA : ℂ) := by exact_mod_cast hcsq
    refine mul_right_cancel₀ hden ?_
    rw [revLemniscateMobius, add_mul, one_mul, div_mul_cancel₀ _ hden, hcsq_c, mul_assoc,
      div_mul_cancel₀ _ hden]; ring
  have h1M_re : 0 < (1 + revLemniscateMobius z).re := one_add_re_pos hMz
  have hq_re : 0 < q.re := by
    have hre := h1M_re
    rw [h1M, show (c : ℂ) ^ 2 = ((c ^ 2 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul] at hre
    nlinarith [sq_pos_of_pos hc0]
  set u : ℂ := maMindaPhiLemniscate (revLemniscateMobius z)
  set v : ℂ := (c : ℂ) * q ^ ((1 / 2 : ℝ) : ℂ)
  have husq : u ^ 2 = 1 + revLemniscateMobius z := by
    dsimp only [u]; rw [maMindaPhiLemniscate_apply]; exact sq_cpow_half_of_re_pos h1M_re
  have hvsq : v ^ 2 = 1 + revLemniscateMobius z := by
    dsimp only [v]; rw [mul_pow, sq_cpow_half_of_re_pos hq_re, h1M]
  have hprod : (u - v) * (u + v) = 0 := by linear_combination husq - hvsq
  have hu_re : 0 < u.re := isNormalizedCaratheodory_maMindaPhiLemniscate.re_pos hMz
  have hv_re : 0 < v.re := by
    dsimp only [v]; rw [re_ofReal_mul]; exact mul_pos hc0 (re_cpow_half_pos_of_re_pos hq_re)
  have huv : u = v := (mul_eq_zero.mp hprod).elim sub_eq_zero.mp fun hadd ↦
    False.elim (by have hre := congrArg re hadd; rw [add_re, zero_re] at hre; linarith)
  rw [maMindaPhiRevLemniscate_apply]
  change ((Real.sqrt 2 : ℝ) : ℂ) - v = ((Real.sqrt 2 : ℝ) : ℂ) - u; rw [huv]

/-- `Complex.maMindaPhiRevLemniscate` is univalent (injective) on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_maMindaPhiRevLemniscate_ball :
    Set.InjOn maMindaPhiRevLemniscate (Metric.ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ heq
  rw [maMindaPhiRevLemniscate_eq_sub_lemniscate hz₁,
    maMindaPhiRevLemniscate_eq_sub_lemniscate hz₂, sub_right_inj] at heq
  have hM := injOn_maMindaPhiLemniscate_ball
    (revLemniscateMobius_mapsTo hz₁) (revLemniscateMobius_mapsTo hz₂) heq
  rw [← revLemniscateMobius_involutive hz₁, ← revLemniscateMobius_involutive hz₂, hM]

/-- The image of `Metric.ball (0 : ℂ) 1` under `Complex.maMindaPhiRevLemniscate` is symmetric with
respect to the real axis. -/
theorem conj_mem_image_maMindaPhiRevLemniscate :
    ∀ w ∈ maMindaPhiRevLemniscate '' Metric.ball 0 1,
      starRingEnd ℂ w ∈ maMindaPhiRevLemniscate '' Metric.ball 0 1 := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨ζ, hζ, hζ_eq⟩ := conj_mem_image_maMindaPhiLemniscate _
    ⟨revLemniscateMobius z, revLemniscateMobius_mapsTo hz, rfl⟩
  refine ⟨revLemniscateMobius ζ, revLemniscateMobius_mapsTo hζ, ?_⟩
  rw [maMindaPhiRevLemniscate_eq_sub_lemniscate (revLemniscateMobius_mapsTo hζ),
    revLemniscateMobius_involutive hζ, hζ_eq, maMindaPhiRevLemniscate_eq_sub_lemniscate hz,
    map_sub, conj_ofReal]

private lemma convex_image_maMindaPhiLemniscate :
    Convex ℝ (maMindaPhiLemniscate '' Metric.ball 0 1) := by
  refine convex_image_ball_of_re_one_add_mul_deriv_div_pos differentiableOn_maMindaPhiLemniscate
    injOn_maMindaPhiLemniscate_ball fun z hz ↦ ?_
  have h1z_re : 0 < (1 + z).re := one_add_re_pos hz
  have h1z_slit : 1 + z ∈ Complex.slitPlane := Or.inl h1z_re
  have h1z_ne : 1 + z ≠ 0 := Complex.slitPlane_ne_zero h1z_slit
  let c : ℂ := ((1 / 2 : ℝ) : ℂ)
  have hc_ne : c ≠ 0 := by norm_num [c]
  have hd1_ev : ∀ᶠ w in 𝓝 z,
      HasDerivAt maMindaPhiLemniscate (c * (1 + w) ^ (c - 1)) w := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    rw [maMindaPhiLemniscate_def]
    have h1 := ((hasDerivAt_id' w).const_add (1 : ℂ)).cpow_const (c := c)
      (Or.inl (one_add_re_pos hw))
    rwa [mul_one] at h1
  have hd1_z : deriv maMindaPhiLemniscate z = c * (1 + z) ^ (c - 1) := hd1_ev.self_of_nhds.deriv
  have hd2_z : deriv (deriv maMindaPhiLemniscate) z =
      c * ((c - 1) * (1 + z) ^ (c - 1 - 1)) := by
    have heq : deriv maMindaPhiLemniscate =ᶠ[𝓝 z] fun w ↦ c * (1 + w) ^ (c - 1) :=
      hd1_ev.mono fun _ hw ↦ hw.deriv
    have hstep : HasDerivAt (fun w ↦ c * (1 + w) ^ (c - 1))
        (c * ((c - 1) * (1 + z) ^ (c - 1 - 1) * 1)) z :=
      (((hasDerivAt_id' z).const_add 1).cpow_const h1z_slit).const_mul c
    rw [heq.deriv_eq, hstep.deriv, mul_one]
  have hcpow_sub : (1 + z) ^ (c - 1 - 1) = (1 + z) ^ (c - 1) * (1 + z)⁻¹ := by
    rw [sub_eq_add_neg (c - 1) 1, Complex.cpow_add _ _ h1z_ne, Complex.cpow_neg_one]
  have hcpow_ne : (1 + z) ^ (c - 1) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero h1z_ne]; exact Complex.exp_ne_zero _
  have hquot : 1 + z * deriv (deriv maMindaPhiLemniscate) z / deriv maMindaPhiLemniscate z =
      ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * (1 + z)⁻¹ := by
    rw [hd1_z, hd2_z, hcpow_sub]; dsimp only [c] at hc_ne ⊢
    field_simp [hc_ne, hcpow_ne, h1z_ne]; push_cast; ring
  rw [hquot, add_re, ofReal_re, re_ofReal_mul, inv_re]
  linarith [div_pos h1z_re (normSq_pos.mpr h1z_ne)]

/-- The image of `Metric.ball (0 : ℂ) 1` under `Complex.maMindaPhiRevLemniscate` is starlike with
respect to `1 = maMindaPhiRevLemniscate 0`. -/
theorem starConvex_image_maMindaPhiRevLemniscate :
    StarConvex ℝ (1 : ℂ) (maMindaPhiRevLemniscate '' Metric.ball 0 1) := by
  have hconv : Convex ℝ (maMindaPhiRevLemniscate '' Metric.ball 0 1) := by
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ a b ha hb hab
    rw [maMindaPhiRevLemniscate_eq_sub_lemniscate hz₁,
      maMindaPhiRevLemniscate_eq_sub_lemniscate hz₂]
    obtain ⟨ζ, hζ, hζ_eq⟩ := convex_image_maMindaPhiLemniscate
      ⟨revLemniscateMobius z₁, revLemniscateMobius_mapsTo hz₁, rfl⟩
      ⟨revLemniscateMobius z₂, revLemniscateMobius_mapsTo hz₂, rfl⟩ ha hb hab
    refine ⟨revLemniscateMobius ζ, revLemniscateMobius_mapsTo hζ, ?_⟩
    rw [maMindaPhiRevLemniscate_eq_sub_lemniscate (revLemniscateMobius_mapsTo hζ),
      revLemniscateMobius_involutive hζ, hζ_eq]
    simp only [Complex.real_smul]
    have hab_c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    linear_combination -((Real.sqrt 2 : ℝ) : ℂ) * hab_c
  exact hconv.starConvex ⟨0, mem_ball_self one_pos, maMindaPhiRevLemniscate_zero⟩

/-- `Complex.maMindaPhiRevLemniscate` belongs to `Complex.IsMaMindaSubordinator`. -/
theorem isMaMindaSubordinator_maMindaPhiRevLemniscate :
    IsMaMindaSubordinator maMindaPhiRevLemniscate :=
  isMaMindaSubordinator_iff.mpr
    ⟨differentiableOn_maMindaPhiRevLemniscate, injOn_maMindaPhiRevLemniscate_ball,
      conj_mem_image_maMindaPhiRevLemniscate, starConvex_image_maMindaPhiRevLemniscate,
      maMindaPhiRevLemniscate_zero, by simp [deriv_maMindaPhiRevLemniscate_zero],
      by simpa [deriv_maMindaPhiRevLemniscate_zero] using zero_lt_revLemniscateB1⟩

/-- `Complex.maMindaPhiRevLemniscate` belongs to the normalized Carathéodory class $\mathcal{P}$. -/
theorem isNormalizedCaratheodory_maMindaPhiRevLemniscate :
    IsNormalizedCaratheodory maMindaPhiRevLemniscate := by
  refine isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr
    ⟨differentiableOn_maMindaPhiRevLemniscate, fun z hz ↦ ?_⟩, maMindaPhiRevLemniscate_zero⟩
  rw [maMindaPhiRevLemniscate_eq_sub_lemniscate hz, sub_re, ofReal_re]
  set ζ : ℂ := revLemniscateMobius z
  have hζ : ζ ∈ Metric.ball (0 : ℂ) 1 := revLemniscateMobius_mapsTo hz
  have hsq : maMindaPhiLemniscate ζ ^ 2 = 1 + ζ := by
    rw [maMindaPhiLemniscate_apply]; exact sq_cpow_half_of_re_pos (one_add_re_pos hζ)
  have hnorm_sq : ‖maMindaPhiLemniscate ζ‖ ^ 2 < 2 := by
    rw [← norm_pow, hsq]
    linarith [norm_add_le (1 : ℂ) ζ, norm_one (α := ℂ), mem_ball_zero_iff.mp hζ]
  have hnorm_lt : ‖maMindaPhiLemniscate ζ‖ < Real.sqrt 2 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [norm_nonneg (maMindaPhiLemniscate ζ), Real.sqrt_nonneg 2]
  linarith [(le_abs_self _).trans (Complex.abs_re_le_norm (maMindaPhiLemniscate ζ))]

end RevLemniscate

/-! ### 5. Cardioid subordinator $\Phi_C(z) = 1 + \frac{4}{3} z + \frac{2}{3} z^2$ -/

section Cardioid

/-- `Complex.maMindaPhiCardioid` ($\Phi_C(z) = 1 + \frac{4}{3}z + \frac{2}{3}z^2$) is univalent
(injective) on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_maMindaPhiCardioid_ball : Set.InjOn maMindaPhiCardioid (Metric.ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ heq
  rw [maMindaPhiCardioid_apply, maMindaPhiCardioid_apply] at heq
  have hfac : (z₁ - z₂) * (z₁ + z₂ + 2) = 0 := by linear_combination (3 / 2 : ℂ) * heq
  have hsum_ne : z₁ + z₂ + 2 ≠ 0 := fun h0 ↦ by
    have hre := congrArg re h0; simp only [add_re, re_ofNat, zero_re] at hre
    linarith [one_add_re_pos hz₁, one_add_re_pos hz₂, add_re 1 z₁, add_re 1 z₂, one_re]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hsum_ne)

/-- The image of `Metric.ball (0 : ℂ) 1` under `Complex.maMindaPhiCardioid` is symmetric with
respect to the real axis. -/
theorem conj_mem_image_maMindaPhiCardioid :
    ∀ w ∈ maMindaPhiCardioid '' Metric.ball 0 1,
      starRingEnd ℂ w ∈ maMindaPhiCardioid '' Metric.ball 0 1 :=
  conj_mem_image_ball_of_map_conj fun z _ ↦ by simp [maMindaPhiCardioid_apply, map_ofNat]

/-- The image of `Metric.ball (0 : ℂ) 1` under `Complex.maMindaPhiCardioid` is starlike with
respect to `1 = maMindaPhiCardioid 0`. -/
theorem starConvex_image_maMindaPhiCardioid :
    StarConvex ℝ (1 : ℂ) (maMindaPhiCardioid '' Metric.ball 0 1) := by
  rw [← maMindaPhiCardioid_zero]
  refine starConvex_image_ball_of_re_mul_deriv_div_sub_pos differentiableOn_maMindaPhiCardioid
    injOn_maMindaPhiCardioid_ball fun z hz hz0 ↦ ?_
  have hd : deriv maMindaPhiCardioid z = (4 / 3 : ℂ) * (1 + z) := by
    rw [maMindaPhiCardioid_def]
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 + (4 / 3 : ℂ) * w) (4 / 3 : ℂ) z := by
      simpa using ((hasDerivAt_id' z).const_mul (4 / 3 : ℂ)).const_add 1
    have h2 : HasDerivAt (fun w : ℂ ↦ (2 / 3 : ℂ) * w ^ 2) ((4 / 3 : ℂ) * z) z :=
      ((hasDerivAt_pow 2 z).const_mul (2 / 3 : ℂ)).congr_deriv (by ring)
    rw [(h1.fun_add h2).deriv]; ring
  have hre_z : -1 < z.re := by
    linarith [neg_abs_le z.re, Complex.abs_re_le_norm z, mem_ball_zero_iff.mp hz]
  have hden_re : 0 < (1 + z / 2).re := by simp only [add_re, one_re, div_ofNat_re]; linarith
  have hden_ne : 1 + z / 2 ≠ 0 := fun h0 ↦ by simp [h0] at hden_re
  have hquot : z * deriv maMindaPhiCardioid z / (maMindaPhiCardioid z - maMindaPhiCardioid 0) =
      (1 + z) / (1 + z / 2) := by
    rw [hd, maMindaPhiCardioid_apply, maMindaPhiCardioid_zero]
    have hsub : 1 + (4 / 3 : ℂ) * z + (2 / 3 : ℂ) * z ^ 2 - 1 =
        (4 / 3 : ℂ) * z * (1 + z / 2) := by ring
    rw [hsub]; field_simp [hz0, hden_ne]
  rw [hquot, div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.inv_im]
  have hsplit : (1 + z).re * ((1 + z / 2).re / normSq (1 + z / 2)) -
      (1 + z).im * (-(1 + z / 2).im / normSq (1 + z / 2)) =
      ((1 + z.re) * (1 + z.re / 2) + z.im ^ 2 / 2) / normSq (1 + z / 2) := by
    simp only [add_re, one_re, div_ofNat_re, add_im, one_im, div_ofNat_im]; ring
  rw [hsplit]
  refine div_pos ?_ (normSq_pos.mpr hden_ne)
  nlinarith [sq_nonneg z.im]

/-- `Complex.maMindaPhiCardioid` ($\Phi_C(z) = 1 + \frac{4}{3}z + \frac{2}{3}z^2$) belongs to
`Complex.IsMaMindaSubordinator`. -/
theorem isMaMindaSubordinator_maMindaPhiCardioid : IsMaMindaSubordinator maMindaPhiCardioid :=
  isMaMindaSubordinator_iff.mpr
    ⟨differentiableOn_maMindaPhiCardioid, injOn_maMindaPhiCardioid_ball,
      conj_mem_image_maMindaPhiCardioid, starConvex_image_maMindaPhiCardioid,
      maMindaPhiCardioid_zero, by simp [deriv_maMindaPhiCardioid_zero],
      by norm_num [deriv_maMindaPhiCardioid_zero]⟩

end Cardioid

/-! ### 6. Booth lemniscate subordinator $\Phi_{\mathcal{BS}}(\alpha, z)$ -/

section Booth

private lemma norm_mul_sq_lt_one_of_abs_le_one {α : ℝ} (hα : |α| ≤ 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖(α : ℂ) * z ^ 2‖ < 1 := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z, abs_nonneg α]

private lemma one_sub_mul_sq_ne_zero {α : ℝ} (hα : |α| ≤ 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 - (α : ℂ) * z ^ 2 ≠ 0 :=
  (isUnit_one_sub_of_norm_lt_one (norm_mul_sq_lt_one_of_abs_le_one hα hz)).ne_zero

/-- For `|α| ≤ 1`, `Complex.maMindaPhiBooth α` ($\Phi_{\mathcal{BS}}(\alpha, z) =
1 + z / (1 - \alpha z^2)$) is univalent (injective) on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_maMindaPhiBooth_ball {α : ℝ} (hα : |α| ≤ 1) :
    Set.InjOn (maMindaPhiBooth α) (Metric.ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ heq
  rw [maMindaPhiBooth_apply, maMindaPhiBooth_apply, add_right_inj,
    div_eq_div_iff (one_sub_mul_sq_ne_zero hα hz₁) (one_sub_mul_sq_ne_zero hα hz₂)] at heq
  have hfac : (z₁ - z₂) * (1 + (α : ℂ) * z₁ * z₂) = 0 := by linear_combination heq
  have hprod_lt : ‖(α : ℂ) * z₁ * z₂‖ < 1 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h12 : ‖z₁‖ * ‖z₂‖ < 1 := by
      nlinarith [mem_ball_zero_iff.mp hz₁, mem_ball_zero_iff.mp hz₂, norm_nonneg z₁, norm_nonneg z₂]
    nlinarith [abs_nonneg α, mul_nonneg (norm_nonneg z₁) (norm_nonneg z₂)]
  have hsum_ne : 1 + (α : ℂ) * z₁ * z₂ ≠ 0 := fun h0 ↦ by
    have hn : ‖(α : ℂ) * z₁ * z₂‖ = 1 := by
      rw [show (α : ℂ) * z₁ * z₂ = -1 by linear_combination h0, norm_neg, norm_one]
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hsum_ne)

private lemma not_injOn_maMindaPhiBooth_ball_of_one_lt_abs {α : ℝ} (hα : 1 < |α|) :
    ¬ Set.InjOn (maMindaPhiBooth α) (Metric.ball 0 1) := fun hinj ↦ by
  set m : ℝ := |α| with hm_def
  have hm_pos : 0 < m := by linarith
  set r₁ : ℝ := (m + 1) / (2 * m)
  set r₂ : ℝ := 2 / (m + 1)
  have hr_ne : r₁ ≠ r₂ := fun heq ↦ by
    have hdiff : r₁ - r₂ = (m - 1) ^ 2 / (2 * m * (m + 1)) := by
      dsimp only [r₁, r₂]; field_simp [hm_pos.ne', (by linarith : m + 1 ≠ 0)]; ring
    linarith [hdiff ▸ div_pos (sq_pos_of_pos (by linarith : 0 < m - 1)) (by positivity)]
  have hprod : m * r₁ * r₂ = 1 := by
    dsimp only [r₁, r₂]; field_simp [hm_pos.ne', (by linarith : m + 1 ≠ 0)]
  obtain ⟨u, hu_norm, hu_sq⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ (α : ℂ) * u ^ 2 = -(m : ℂ) := by
    rcases le_or_gt 0 α with hα0 | hα0
    · exact ⟨Complex.I, Complex.norm_I,
        by rw [Complex.I_sq, mul_neg_one, hm_def, abs_of_nonneg hα0]⟩
    · exact ⟨1, norm_one, by rw [one_pow, mul_one, hm_def, abs_of_neg hα0, ofReal_neg, neg_neg]⟩
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
  have hmem : ∀ r : ℝ, 0 < r → r < 1 → (r : ℂ) * u ∈ Metric.ball (0 : ℂ) 1 := fun r hr0 hr1 ↦ by
    rw [mem_ball_zero_iff, norm_mul, hu_norm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr0.le]; exact hr1
  have hz₁ := hmem r₁ (div_pos (by linarith) (by linarith))
    ((div_lt_one (by linarith : 0 < 2 * m)).mpr (by linarith))
  have hz₂ := hmem r₂ (div_pos (by norm_num) (by linarith))
    ((div_lt_one (by linarith : 0 < m + 1)).mpr (by linarith))
  have hden : ∀ r : ℝ, 1 - (α : ℂ) * ((r : ℂ) * u) ^ 2 = ((1 + m * r ^ 2 : ℝ) : ℂ) := fun r ↦ by
    calc 1 - (α : ℂ) * ((r : ℂ) * u) ^ 2 = 1 - (r : ℂ) ^ 2 * ((α : ℂ) * u ^ 2) := by ring
      _ = ((1 + m * r ^ 2 : ℝ) : ℂ) := by rw [hu_sq]; push_cast; ring
  have hval_eq : r₁ / (1 + m * r₁ ^ 2) = r₂ / (1 + m * r₂ ^ 2) := by
    rw [div_eq_div_iff (by positivity : (1 + m * r₁ ^ 2) ≠ 0) (by positivity)]
    linear_combination -(r₁ - r₂) * hprod
  have hΦ_eq : maMindaPhiBooth α ((r₁ : ℂ) * u) = maMindaPhiBooth α ((r₂ : ℂ) * u) := by
    rw [maMindaPhiBooth_apply, maMindaPhiBooth_apply, hden r₁, hden r₂, mul_div_right_comm,
      mul_div_right_comm, ← ofReal_div, ← ofReal_div, hval_eq]
  exact hr_ne (ofReal_injective (mul_right_cancel₀ hu_ne (hinj hz₁ hz₂ hΦ_eq)))

/-- Sharpness characterization of univalence for `Complex.maMindaPhiBooth`:
`Set.InjOn (maMindaPhiBooth α) (Metric.ball 0 1)` holds if and only if `|α| ≤ 1`. -/
theorem injOn_maMindaPhiBooth_ball_iff (α : ℝ) :
    Set.InjOn (maMindaPhiBooth α) (Metric.ball 0 1) ↔ |α| ≤ 1 :=
  ⟨fun hinj ↦ le_of_not_gt fun hgt ↦ not_injOn_maMindaPhiBooth_ball_of_one_lt_abs hgt hinj,
    injOn_maMindaPhiBooth_ball⟩

/-- The image of `Metric.ball (0 : ℂ) 1` under `Complex.maMindaPhiBooth α` is symmetric with
respect to the real axis for every `α : ℝ`. -/
theorem conj_mem_image_maMindaPhiBooth (α : ℝ) :
    ∀ w ∈ maMindaPhiBooth α '' Metric.ball 0 1,
      starRingEnd ℂ w ∈ maMindaPhiBooth α '' Metric.ball 0 1 :=
  conj_mem_image_ball_of_map_conj fun z _ ↦ by simp [maMindaPhiBooth_apply]

/-- For `|α| ≤ 1`, the image of `Metric.ball (0 : ℂ) 1` under `Complex.maMindaPhiBooth α` is
starlike with respect to `1 = maMindaPhiBooth α 0`. -/
theorem starConvex_image_maMindaPhiBooth {α : ℝ} (hα : |α| ≤ 1) :
    StarConvex ℝ (1 : ℂ) (maMindaPhiBooth α '' Metric.ball 0 1) := by
  rw [← maMindaPhiBooth_zero α]
  refine starConvex_image_ball_of_re_mul_deriv_div_sub_pos (differentiableOn_maMindaPhiBooth hα)
    (injOn_maMindaPhiBooth_ball hα) fun z hz hz0 ↦ ?_
  have hden_ne : 1 - (α : ℂ) * z ^ 2 ≠ 0 := one_sub_mul_sq_ne_zero hα hz
  have hd : deriv (maMindaPhiBooth α) z =
      (1 + (α : ℂ) * z ^ 2) / (1 - (α : ℂ) * z ^ 2) ^ 2 := by
    rw [maMindaPhiBooth_def]
    have hsq : HasDerivAt (fun w : ℂ ↦ 1 - (α : ℂ) * w ^ 2) (-(2 * (α : ℂ) * z)) z :=
      (((hasDerivAt_pow 2 z).const_mul (α : ℂ)).const_sub 1).congr_deriv (by ring)
    have hq := ((hasDerivAt_id' z).fun_div hsq hden_ne).const_add 1
    rw [hq.deriv]; field_simp [hden_ne]; ring
  have hquot : z * deriv (maMindaPhiBooth α) z / (maMindaPhiBooth α z - maMindaPhiBooth α 0) =
      cayleyCaratheodoryKernel ((α : ℂ) * z ^ 2) := by
    rw [hd, maMindaPhiBooth_apply, maMindaPhiBooth_zero, add_sub_cancel_left,
      cayleyCaratheodoryKernel_apply]
    field_simp [hz0, hden_ne]
  rw [hquot]
  exact isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos
    (mem_ball_zero_iff.mpr (norm_mul_sq_lt_one_of_abs_le_one hα hz))

/-- For `|α| ≤ 1`, `Complex.maMindaPhiBooth α` ($\Phi_{\mathcal{BS}}(\alpha, z) =
1 + z / (1 - \alpha z^2)$) belongs to `Complex.IsMaMindaSubordinator`. -/
theorem isMaMindaSubordinator_maMindaPhiBooth {α : ℝ} (hα : |α| ≤ 1) :
    IsMaMindaSubordinator (maMindaPhiBooth α) :=
  isMaMindaSubordinator_iff.mpr
    ⟨differentiableOn_maMindaPhiBooth hα, injOn_maMindaPhiBooth_ball hα,
      conj_mem_image_maMindaPhiBooth α, starConvex_image_maMindaPhiBooth hα,
      maMindaPhiBooth_zero α, by simp [deriv_maMindaPhiBooth_zero],
      by simp [deriv_maMindaPhiBooth_zero]⟩

/-- Sharpness characterization of `Complex.IsMaMindaSubordinator` for the Booth lemniscate family:
`IsMaMindaSubordinator (maMindaPhiBooth α)` holds if and only if `|α| ≤ 1`. -/
theorem isMaMindaSubordinator_maMindaPhiBooth_iff (α : ℝ) :
    IsMaMindaSubordinator (maMindaPhiBooth α) ↔ |α| ≤ 1 :=
  ⟨fun hΦ ↦ (injOn_maMindaPhiBooth_ball_iff α).mp hΦ.injOn, isMaMindaSubordinator_maMindaPhiBooth⟩

end Booth

end Papers.arxiv_2606_13112
