/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Yu Ye, Xiao-Liu Wang, "Type-II
   Singularities of Immersed Locally Convex Curves Evolving under Generalized Anisotropic Gage
   Area-Preserving Flows with Slow Curvature Speeds", arXiv:2610.35064,
   https://arxiv.org/abs/2610.35064. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_35064.ProfileConvergence
public import Papers.arxiv_2610_35064.ProfileSchauder
public import Papers.arxiv_2610_35064.ParabolicBounds
public import Papers.arxiv_2610_35064.TypeII
public import PaperLib.Analysis.PDE.ParabolicStrongMax

import Papers.arxiv_2610_35064.ParabolicCalculus
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Blow-Up Profile Identification Helpers and Limit PDE Vanishing

Fixed-center parabolic `C^{2,1}` compactness, limit PDE derivation, and parabolic strong maximum
principle vanishing (`Section 4.5`, `\eqref{eq:smooth-positive}`–`\eqref{eq:w-equation}`) for
the generalized anisotropic Gage area-preserving flow `∂_t X = (κ_σ^α - λ(t)) N` (`0 < α ≤ 1`).
Profile identification (`rescaledLimit_eq_cos`), `Theorem 1.2`
(`AnisotropicGageFlow.blowup_profile`), and the translating limit curve `X_∞(ξ, τ)` live in
`Papers.«arxiv-2610.35064».TranslatorProfile`.

## Main declarations

* `Papers.«arxiv-2610.35064».HamiltonRescalingSeq.κσ_isMax`: `seq.θ_j j` maximizes
  `flow.κσ · (seq.t_j j)` on `ℝ`.
* `Papers.«arxiv-2610.35064».rescaledSpeed_at_thetaStar_tendsto`: uniform convergence of the
  fixed-center rescaled speed `v_j(θ_* + ξ, τ) → u_∞(ξ, τ)` on compact boxes.
* `Papers.«arxiv-2610.35064».rescaledLimit_deriv_time_eq_zero_and_ode_on_box`: on any box where
  `u_∞ ≥ c_min > 0`, `∂_τ u_∞ = 0` and `(u_∞)_{ξξ} + u_∞ = 0` (`\eqref{eq:limit-PDE}`–
  `\eqref{eq:w-equation}`).

## Source correspondence

* Source: `Type-II_Singularitiy_under_Anisotropic_Gage_flow.tex`
  (`arXiv:2610.35064`), Section 4.5 (`\eqref{eq:smooth-positive}`–`\eqref{eq:w-equation}`,
  lines 869–890).

-/

public section

noncomputable section

namespace Papers.arxiv_2610_35064

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ContDiff Interval NNReal Real

/-! ### 1. Calculus, Arzelà–Ascoli, and nonlocal smoothness helpers -/

private lemma deriv_comp_const_add {f : ℝ → ℝ} {a x : ℝ}
    (hf : DifferentiableAt ℝ f (a + x)) :
    deriv (fun y ↦ f (a + y)) x = deriv f (a + x) := by
  have hd : HasDerivAt (fun y : ℝ ↦ a + y) 1 x := by
    simpa using (hasDerivAt_id x).const_add a
  simpa [Function.comp_def, mul_one] using (hf.hasDerivAt.comp x hd).deriv

private lemma contDiffAt_two_of_hasDerivAt {f f' f'' : ℝ → ℝ} {x₀ : ℝ} {u : Set ℝ}
    (hu : u ∈ 𝓝 x₀) (hf : ∀ x ∈ u, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ u, HasDerivAt f' (f'' x) x) (hf'' : ContinuousOn f'' u) :
    ContDiffAt ℝ 2 f x₀ := by
  have hf''_cd0 : ContDiffAt ℝ ((0 : ℕ) : WithTop ℕ∞) f'' x₀ :=
    contDiffAt_zero.mpr ⟨u, hu, hf''⟩
  have hf'_cd1 : ContDiffAt ℝ ((1 : ℕ) : WithTop ℕ∞) f' x₀ := by
    rw [show ((1 : ℕ) : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
      contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun x ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (f'' x),
      ⟨u, hu, fun x hx ↦ hasDerivAt_iff_hasFDerivAt.mp (hf' x hx)⟩, ?_⟩
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).contDiff.contDiffAt.comp x₀
      hf''_cd0
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
    contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun x ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (f' x),
    ⟨u, hu, fun x hx ↦ hasDerivAt_iff_hasFDerivAt.mp (hf x hx)⟩, ?_⟩
  exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).contDiff.contDiffAt.comp x₀
    hf'_cd1

private lemma exists_tendstoUniformlyOn_subseq_box {c d δ R M : ℝ}
    (hc : c ≤ d) (hδ : δ ≤ R) (_hM : 0 ≤ M)
    {F : ℕ → ℝ × ℝ → ℝ}
    (hF_cont : ∀ j, ContinuousOn (F j) (Icc c d ×ˢ Icc δ R))
    (hF_bd : ∀ j, ∀ p ∈ Icc c d ×ˢ Icc δ R, |F j p| ≤ M)
    (hF_eq : ∀ ε > 0, ∃ η > 0, ∀ j, ∀ p ∈ Icc c d ×ˢ Icc δ R, ∀ q ∈ Icc c d ×ˢ Icc δ R,
      dist p q < η → |F j p - F j q| < ε) :
    ∃ (σ : ℕ → ℕ) (g : ℝ × ℝ → ℝ),
      StrictMono σ ∧ Continuous g ∧
        TendstoUniformlyOn (fun j ↦ F (σ j)) g atTop (Icc c d ×ˢ Icc δ R) := by
  let K : Set (ℝ × ℝ) := Icc c d ×ˢ Icc δ R
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let f : ℕ → (K →ᵇ ℝ) := fun j ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : K ↦ F j x.1, (hF_cont j).comp_continuous continuous_subtype_val fun x ↦ x.2⟩
  have h_in_s : ∀ g : K →ᵇ ℝ, ∀ x : K, g ∈ range f → g x ∈ Icc (-M) M := by
    rintro _ x ⟨j, rfl⟩
    exact abs_le.mp (hF_bd j x.1 x.2)
  have h_equi : Equicontinuous (fun g : range f ↦ (g.1 : K → ℝ)) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨η, hη_pos, hη⟩ := hF_eq ε hε
    refine ⟨η, hη_pos, fun y hy ⟨_, j, rfl⟩ ↦ ?_⟩
    rw [Real.dist_eq]
    exact hη j x.1 x.2 y.1 y.2 (by simpa [Subtype.dist_eq, dist_comm] using hy)
  have h_comp : IsCompact (closure (range f)) :=
    BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc (range f) h_in_s h_equi
  obtain ⟨g_inf, _, σ, hσ_mono, hσ_lim⟩ :=
    h_comp.tendsto_subseq (fun j ↦ subset_closure (mem_range_self j))
  let clamp : ℝ × ℝ → ℝ × ℝ := fun p ↦ (max c (min d p.1), max δ (min R p.2))
  have hclamp_cont : Continuous clamp :=
    (continuous_const.max (continuous_const.min continuous_fst)).prodMk
      (continuous_const.max (continuous_const.min continuous_snd))
  have hclamp_mem : ∀ p : ℝ × ℝ, clamp p ∈ K := fun p ↦
    ⟨⟨le_max_left _ _, max_le hc (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le hδ (min_le_left _ _)⟩⟩
  have hclamp_eq : ∀ p ∈ K, clamp p = p := fun p hp ↦ by
    ext <;> simp [clamp, min_eq_right hp.1.2, max_eq_right hp.1.1,
      min_eq_right hp.2.2, max_eq_right hp.2.1]
  let g : ℝ × ℝ → ℝ := fun p ↦ g_inf ⟨clamp p, hclamp_mem p⟩
  have hg_cont : Continuous g :=
    g_inf.continuous.comp (hclamp_cont.subtype_mk hclamp_mem)
  have h_unif : TendstoUniformlyOn (fun j ↦ F (σ j)) g atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hσ_lim ε hε
    refine eventually_atTop.mpr ⟨N, fun j hj p hp ↦ ?_⟩
    have hpt : g p = g_inf ⟨p, hp⟩ := by
      dsimp only [g]; congr 1; exact Subtype.ext (hclamp_eq p hp)
    rw [hpt]
    change dist (g_inf ⟨p, hp⟩) (f (σ j) ⟨p, hp⟩) < ε
    rw [dist_comm]
    exact lt_of_le_of_lt
      (BoundedContinuousFunction.dist_coe_le_dist (f := f (σ j)) (g := g_inf) ⟨p, hp⟩) (hN j hj)
  exact ⟨σ, g, hσ_mono, hg_cont, h_unif⟩

private lemma contDiffOn_lam_Ioo {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) :
    ContDiffOn ℝ ∞ flow.lam (Ioo 0 T) := by
  have hv_open : ContDiffOn ℝ ∞ (uncurry flow.v) (univ ×ˢ Ioo 0 T) :=
    flow.v_smooth.mono (prod_mono Subset.rfl Ioo_subset_Ico_self)
  have hvs : ContDiffOn ℝ ∞ (uncurry fun s θ ↦ flow.v θ s)
      (Ioo (0 : ℝ) T ×ˢ [[(0 : ℝ), period m]]) :=
    hv_open.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      fun p hp ↦ Set.mk_mem_prod (mem_univ p.2) hp.1
  have hφ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ a.φ p.2)
      (Ioo (0 : ℝ) T ×ˢ [[(0 : ℝ), period m]]) :=
    (a.φ_smooth.comp contDiff_snd).contDiffOn
  have hopen_swap : IsOpen ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) T) := isOpen_univ.prod isOpen_Ioo
  have hv_rpow : ∀ q : ℝ, ContDiffOn ℝ ∞ (uncurry fun s θ ↦ (flow.v θ s) ^ q)
      (Ioo (0 : ℝ) T ×ˢ [[(0 : ℝ), period m]]) := fun q p hp ↦ by
    have hpos : flow.v p.2 p.1 ≠ 0 := (flow.v_pos p.2 p.1 (Ioo_subset_Ico_self hp.1)).ne'
    have hv_at := hv_open.contDiffAt (hopen_swap.mem_nhds (Set.mk_mem_prod (mem_univ p.2) hp.1))
    have hswap : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ ↦ flow.v x.2 x.1) p :=
      hv_at.comp p (contDiffAt_snd.prodMk contDiffAt_fst)
    exact ((Real.contDiffAt_rpow_const_of_ne hpos).comp p hswap).contDiffWithinAt
  have hJ : ContDiffOn ℝ ∞ (fun s ↦ nonlocalNumerator m a α (fun θ ↦ flow.v θ s)) (Ioo 0 T) :=
    (hφ.mul (hv_rpow (1 - 1 / α))).parametric_intervalIntegral isOpen_Ioo
  have hL : ContDiffOn ℝ ∞ flow.L (Ioo 0 T) := by
    have hL_raw : ContDiffOn ℝ ∞
        (fun s ↦ ∫ θ in (0 : ℝ)..period m, a.φ θ * (flow.v θ s) ^ (-1 / α)) (Ioo 0 T) :=
      (hφ.mul (hv_rpow (-1 / α))).parametric_intervalIntegral isOpen_Ioo
    refine hL_raw.congr fun s hs ↦ ?_
    rw [flow.L_def, angleLength_def]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [neg_div, Real.rpow_neg (flow.v_pos θ s (Ioo_subset_Ico_self hs)).le, div_eq_mul_inv]
  exact hJ.div hL fun s hs ↦ (flow.L_pos (Ioo_subset_Ico_self hs)).ne'

private lemma contDiffOn_rescaledNonlocal {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow) (j : ℕ) :
    ContDiffOn ℝ ∞ (rescaledNonlocal flow seq j)
      (Ioo (-(seq.q_j j) ^ flow.p * seq.t_j j)
        ((seq.q_j j) ^ flow.p * (T - seq.t_j j))) := by
  have hmap : ContDiff ℝ ∞ (rescaledTime flow seq j) :=
    contDiff_const.add (contDiff_id.div_const _)
  have hcomp : ContDiffOn ℝ ∞ (fun τ ↦ flow.lam (rescaledTime flow seq j τ) / seq.q_j j)
      (Ioo (-(seq.q_j j) ^ flow.p * seq.t_j j)
        ((seq.q_j j) ^ flow.p * (T - seq.t_j j))) :=
    ((contDiffOn_lam_Ioo flow).comp hmap.contDiffOn fun τ hτ ↦
      (rescaledTime_mem_Ioo_T_iff flow seq j τ).mpr hτ).div_const (seq.q_j j)
  exact hcomp.congr fun τ _ ↦ rescaledNonlocal_def flow seq j τ

private lemma eventually_rescaledNonlocal_abs_le_one {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    (hl₀ : ∃ l₀ > 0, ∀ t ∈ Ico 0 T, l₀ ≤ flow.L t)
    {R : ℝ} (hR : 0 < R) :
    ∃ J : ℕ, ∀ j ≥ J, ∀ τ ∈ Icc (-R) R,
      |rescaledNonlocal flow seq j τ| ≤ 1 ∧ |deriv (rescaledNonlocal flow seq j) τ| ≤ 1 := by
  obtain ⟨J₀, hJ₀⟩ := eventually_rescaledTime_mem_Ioo flow seq hR
  obtain ⟨hlim, hlim'⟩ := rescaled_nonlocal_tendsto_zero flow seq hl₀ hR
  obtain ⟨J₁, hJ₁⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  obtain ⟨J₂, hJ₂⟩ := Metric.tendsto_atTop.mp hlim' 1 zero_lt_one
  refine ⟨max J₀ (max J₁ J₂), fun j hj τ hτ ↦ ?_⟩
  have hj₀ := le_of_max_le_left hj
  have hj₁ := le_of_max_le_left (le_of_max_le_right hj)
  have hj₂ := le_of_max_le_right (le_of_max_le_right hj)
  have hsub : Icc (-R) R ⊆ Ioo (-(seq.q_j j) ^ flow.p * seq.t_j j)
      ((seq.q_j j) ^ flow.p * (T - seq.t_j j)) := fun s hs ↦
    (rescaledTime_mem_Ioo_T_iff flow seq j s).mp
      ⟨(hJ₀ j hj₀ s hs).1, lt_trans (hJ₀ j hj₀ s hs).2 (seq.T_j_lt_T j)⟩
  have hcd := (contDiffOn_rescaledNonlocal flow seq j).mono hsub
  have hc1 : ContinuousOn (fun s ↦ |rescaledNonlocal flow seq j s|) (Icc (-R) R) :=
    hcd.continuousOn.abs
  have hc2 : ContinuousOn (fun s ↦ |deriv (rescaledNonlocal flow seq j) s|) (Icc (-R) R) := by
    have hclm : ContinuousOn (fun s ↦ fderivWithin ℝ (rescaledNonlocal flow seq j)
        (Ioo (-(seq.q_j j) ^ flow.p * seq.t_j j)
          ((seq.q_j j) ^ flow.p * (T - seq.t_j j))) s (1 : ℝ)) (Icc (-R) R) :=
      (((contDiffOn_rescaledNonlocal flow seq j).fderivWithin isOpen_Ioo.uniqueDiffOn
        (m := ∞) le_rfl).clm_apply contDiffOn_const).continuousOn.mono hsub
    refine (hclm.congr fun s hs ↦ ?_).abs
    rw [fderivWithin_of_isOpen isOpen_Ioo (hsub hs), fderiv_eq_smul_deriv, smul_eq_mul, one_mul]
  have hbdd1 : BddAbove ((fun s ↦ |rescaledNonlocal flow seq j s|) '' Icc (-R) R) :=
    (isCompact_Icc.image_of_continuousOn hc1).bddAbove
  have hbdd2 : BddAbove ((fun s ↦ |deriv (rescaledNonlocal flow seq j) s|) '' Icc (-R) R) :=
    (isCompact_Icc.image_of_continuousOn hc2).bddAbove
  have h1 := hJ₁ j hj₁
  have h2 := hJ₂ j hj₂
  rw [Real.dist_eq, sub_zero] at h1 h2
  exact ⟨(le_csSup hbdd1 ⟨τ, hτ, rfl⟩).trans (le_trans (le_abs_self _) h1.le),
    (le_csSup hbdd2 ⟨τ, hτ, rfl⟩).trans (le_trans (le_abs_self _) h2.le)⟩

private lemma phi_coeff_translate_bounds {m : ℕ} (a : Anisotropy m) (hm : 0 < m)
    {α : ℝ} (hα_pos : 0 < α) :
    ∃ a_min a_max M_a M_a2 : ℝ,
      0 < a_min ∧ a_min ≤ a_max ∧ 0 ≤ M_a ∧ 0 ≤ M_a2 ∧
      ∀ θ₀ r : ℝ,
        let b : ℝ → ℝ := fun s ↦ α / a.φ (θ₀ + s)
        ContDiff ℝ ∞ b ∧
        a_min ≤ b r ∧ b r ≤ a_max ∧ |deriv b r| ≤ M_a ∧ |deriv (deriv b) r| ≤ M_a2 := by
  obtain ⟨a_min, a_max, M_a, M_a2, ha_min, ha_le, hMa, hMa2, hbd⟩ :=
    local_phi_coeff_bounds a hm α hα_pos 0 0
  refine ⟨a_min, a_max, M_a, M_a2, ha_min, ha_le, hMa, hMa2, fun θ₀ r ↦ ?_⟩
  let b0 : ℝ → ℝ := fun s ↦ α / a.φ (0 + 0 + s)
  let b : ℝ → ℝ := fun s ↦ α / a.φ (θ₀ + s)
  have hb0_cd : ContDiff ℝ ∞ b0 :=
    contDiff_const.div (a.φ_smooth.comp (contDiff_const.add contDiff_id))
      fun s ↦ (a.φ_pos _).ne'
  have hb_cd : ContDiff ℝ ∞ b :=
    contDiff_const.div (a.φ_smooth.comp (contDiff_const.add contDiff_id))
      fun s ↦ (a.φ_pos _).ne'
  have hb_eq : ∀ s : ℝ, b s = b0 (θ₀ + s) := fun s ↦ by simp [b, b0]
  have hd1 : ∀ s : ℝ, deriv b s = deriv b0 (θ₀ + s) := fun s ↦ by
    have hfun : b = fun y ↦ b0 (θ₀ + y) := funext hb_eq
    rw [hfun]
    exact deriv_comp_const_add (hb0_cd.differentiable (by simp) _)
  have hd2 : deriv (deriv b) r = deriv (deriv b0) (θ₀ + r) := by
    have hfun : deriv b = fun y ↦ deriv b0 (θ₀ + y) := funext hd1
    rw [hfun]
    exact deriv_comp_const_add ((hb0_cd.iterate_deriv 1).differentiable (by simp) _)
  have hr := hbd (θ₀ + r)
  dsimp only at hr
  refine ⟨hb_cd, ?_, ?_, ?_, ?_⟩
  · simpa [b, hb_eq] using hr.1
  · simpa [b, hb_eq] using hr.2.1
  · rw [hd1 r]; exact hr.2.2.1
  · rw [hd2]; exact hr.2.2.2

/-! ### 2. Fixed-center rescaled speed, local `C^{2,1}` compactness, and limit PDE -/

/-- For each `j`, `seq.θ_j j` maximizes the anisotropic curvature `flow.κσ · (seq.t_j j)` on `ℝ`. -/
lemma HamiltonRescalingSeq.κσ_isMax {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    {flow : AnisotropicGageFlow m a α T} (seq : HamiltonRescalingSeq flow) (j : ℕ) :
    IsMaxOn (fun θ ↦ flow.κσ θ (seq.t_j j)) univ (seq.θ_j j) := by
  intro θ _
  have hmax := seq.H_max j θ (seq.t_j j) ⟨seq.t_nonneg j, (seq.t_lt_T_j j).le⟩
  rw [seq.H_def j] at hmax
  have hdt : 0 < seq.T_j j - seq.t_j j := sub_pos.mpr (seq.t_lt_T_j j)
  have hpow := (mul_le_mul_iff_right₀ hdt).mp hmax
  have ht_ico : seq.t_j j ∈ Ico 0 T :=
    ⟨seq.t_nonneg j, lt_trans (seq.t_lt_T_j j) (seq.T_j_lt_T j)⟩
  have hp_pos : 0 < flow.p := by linarith [flow.two_le_p]
  have hv_le : flow.v θ (seq.t_j j) ≤ flow.v (seq.θ_j j) (seq.t_j j) := by
    by_contra hgt; push Not at hgt
    exact not_lt_of_ge hpow
      (Real.rpow_lt_rpow (flow.v_pos (seq.θ_j j) (seq.t_j j) ht_ico).le hgt hp_pos)
  exact Real.rpow_le_rpow (flow.v_pos θ (seq.t_j j) ht_ico).le hv_le
    (one_div_pos.mpr flow.hα_pos).le

/-- Uniform convergence of the fixed-center rescaled speed `v_j(θ_* + ξ, τ) → u_∞(ξ, τ)` on `[-R, R]
× [-R, R]`. -/
lemma rescaledSpeed_at_thetaStar_tendsto {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    {φ : ℕ → ℕ} {θStar : ℝ} {uInf : ℝ → ℝ → ℝ}
    (hθ_lim : Tendsto (seq.θ_j ∘ φ) atTop (𝓝 θStar))
    (hu_cont : Continuous (uncurry uInf))
    (hu_unif : ∀ R > 0, TendstoUniformlyOn
      (fun j (p : ℝ × ℝ) ↦ shiftedRescaledSpeed flow seq (φ j) p.1 p.2)
      (uncurry uInf) atTop (Icc (-R) R ×ˢ Icc (-R) R))
    {R : ℝ} (hR : 0 < R) :
    TendstoUniformlyOn
      (fun j (p : ℝ × ℝ) ↦ rescaledSpeed flow seq (φ j) (θStar + p.1) p.2)
      (uncurry uInf) atTop (Icc (-R) R ×ˢ Icc (-R) R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hK : IsCompact (Icc (-(R + 1)) (R + 1) ×ˢ Icc (-(R + 1)) (R + 1)) :=
    isCompact_Icc.prod isCompact_Icc
  have huc : UniformContinuousOn (uncurry uInf)
      (Icc (-(R + 1)) (R + 1) ×ˢ Icc (-(R + 1)) (R + 1)) :=
    hK.uniformContinuousOn_of_continuous hu_cont.continuousOn
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  set δ : ℝ := min 1 δ₁
  have hδ_pos : 0 < δ := lt_min zero_lt_one hδ₁_pos
  obtain ⟨J₁, hJ₁⟩ := Metric.tendsto_atTop.mp hθ_lim δ hδ_pos
  obtain ⟨J₂, hJ₂⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp (hu_unif (R + 1) (by positivity)) (ε / 2) (half_pos hε))
  refine eventually_atTop.mpr ⟨max J₁ J₂, fun j hj p hp ↦ ?_⟩
  have hθ_dist : dist (seq.θ_j (φ j)) θStar < δ := hJ₁ j (le_of_max_le_left hj)
  rw [Real.dist_eq] at hθ_dist
  set ξ' : ℝ := p.1 + (θStar - seq.θ_j (φ j))
  have hξ'_mem : ξ' ∈ Icc (-(R + 1)) (R + 1) := by
    have h1 := abs_lt.mp (hθ_dist.trans_le (min_le_left 1 δ₁))
    exact ⟨by dsimp [ξ']; linarith [hp.1.1], by dsimp [ξ']; linarith [hp.1.2]⟩
  have hp_big : p ∈ Icc (-(R + 1)) (R + 1) ×ˢ Icc (-(R + 1)) (R + 1) :=
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hq_big : (ξ', p.2) ∈ Icc (-(R + 1)) (R + 1) ×ˢ Icc (-(R + 1)) (R + 1) :=
    ⟨hξ'_mem, hp_big.2⟩
  have hdist_pq : dist (ξ', p.2) p < δ₁ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
    have habs : |ξ' - p.1| < δ := by
      simpa [ξ', abs_sub_comm] using hθ_dist
    exact max_lt (habs.trans_le (min_le_right 1 δ₁)) hδ₁_pos
  have h1 := hδ₁ (ξ', p.2) hq_big p hp_big hdist_pq
  have h2 := hJ₂ j (le_of_max_le_right hj) (ξ', p.2) hq_big
  have hrew : rescaledSpeed flow seq (φ j) (θStar + p.1) p.2 =
      shiftedRescaledSpeed flow seq (φ j) ξ' p.2 := by
    rw [shiftedRescaledSpeed_def,
      show θStar + p.1 = seq.θ_j (φ j) + ξ' by dsimp only [ξ']; ring]
  rw [dist_comm] at h1
  rw [hrew]
  exact (dist_triangle (uncurry uInf p) (uncurry uInf (ξ', p.2)) _).trans_lt (by linarith)

private lemma deriv_uStar_eq {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    (θStar : ℝ) {j : ℕ} {ξ τ : ℝ} (ht : rescaledTime flow seq j τ ∈ Ioo 0 T) :
    deriv (fun s ↦ rescaledSpeed flow seq j (θStar + ξ) s) τ =
      (α / a.φ (θStar + ξ)) * (rescaledSpeed flow seq j (θStar + ξ) τ) ^ flow.p *
        (deriv (deriv (fun r ↦ rescaledSpeed flow seq j (θStar + r) τ)) ξ +
          rescaledSpeed flow seq j (θStar + ξ) τ - rescaledNonlocal flow seq j τ) := by
  have ht_ico : rescaledTime flow seq j τ ∈ Ico 0 T := Ioo_subset_Ico_self ht
  have hv_s : ContDiff ℝ ∞ (fun θ' ↦ rescaledSpeed flow seq j θ' τ) :=
    rescaledSpeed_slice_smooth flow seq ht_ico
  have hv1_s : ContDiff ℝ ∞ (deriv (fun θ' ↦ rescaledSpeed flow seq j θ' τ)) := by
    simpa using hv_s.iterate_deriv 1
  have hd1 : deriv (fun r ↦ rescaledSpeed flow seq j (θStar + r) τ) =
      fun r ↦ deriv (fun θ' ↦ rescaledSpeed flow seq j θ' τ) (θStar + r) := funext fun r ↦
    deriv_comp_const_add (hv_s.differentiable (by simp) _)
  have hd2 : deriv (deriv (fun r ↦ rescaledSpeed flow seq j (θStar + r) τ)) ξ =
      deriv (deriv (fun θ' ↦ rescaledSpeed flow seq j θ' τ)) (θStar + ξ) := by
    rw [hd1]
    exact deriv_comp_const_add (hv1_s.differentiable (by simp) _)
  rw [deriv_rescaledSpeed_eq flow seq ht, hd2]
  ring

private lemma uStar_smoothOn {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    (θStar : ℝ) (j : ℕ) :
    ContDiffOn ℝ ∞ (uncurry fun ξ τ ↦ rescaledSpeed flow seq j (θStar + ξ) τ)
      (univ ×ˢ Ioo (-(seq.q_j j) ^ flow.p * seq.t_j j)
        ((seq.q_j j) ^ flow.p * (T - seq.t_j j))) := by
  have hshift : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (θStar + p.1, p.2)) :=
    (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  exact (rescaledSpeed_smoothOn flow seq j).comp hshift.contDiffOn fun p hp ↦ ⟨mem_univ _, hp.2⟩

private lemma uStar_box_schauder_equicont {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    (hl₀ : ∃ l₀ > 0, ∀ t ∈ Ico 0 T, l₀ ≤ flow.L t)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    {θStar : ℝ} (hθ_lim : Tendsto (seq.θ_j ∘ φ) atTop (𝓝 θStar))
    {uInf : ℝ → ℝ → ℝ} (hu_cont : Continuous (uncurry uInf))
    (hu_unif : ∀ R > 0, TendstoUniformlyOn
      (fun j (p : ℝ × ℝ) ↦ shiftedRescaledSpeed flow seq (φ j) p.1 p.2)
      (uncurry uInf) atTop (Icc (-R) R ×ˢ Icc (-R) R))
    (hu_bounds : ∀ ξ τ : ℝ, 0 ≤ uInf ξ τ ∧ uInf ξ τ ≤ 1)
    {c d δ R r_in c_min : ℝ} (hc : c ≤ d) (hδ : δ < R) (hr_in : 0 < r_in)
    (hr_sq : (7 * r_in) ^ 2 ≤ min (δ / 2) (1 / 2))
    (hc_min_pos : 0 < c_min) (hc_min_le : c_min ≤ 1)
    (hu_lower : ∀ ξ ∈ Icc (c - 7 * r_in) (d + 7 * r_in),
      ∀ τ ∈ Icc (δ / 2) (R + 1), c_min ≤ uInf ξ τ) :
    let uStar : ℕ → ℝ → ℝ → ℝ := fun j ξ τ ↦ rescaledSpeed flow seq (φ j) (θStar + ξ) τ
    let U1 : ℕ → ℝ × ℝ → ℝ := fun j p ↦ deriv (fun z ↦ uStar j z p.2) p.1
    let U2 : ℕ → ℝ × ℝ → ℝ := fun j p ↦ deriv (deriv (fun z ↦ uStar j z p.2)) p.1
    let Ut : ℕ → ℝ × ℝ → ℝ := fun j p ↦ deriv (uStar j p.1) p.2
    let Utx : ℕ → ℝ × ℝ → ℝ := fun j p ↦ deriv (fun s ↦ deriv (fun z ↦ uStar j z s) p.1) p.2
    let Utxx : ℕ → ℝ × ℝ → ℝ := fun j p ↦
      deriv (fun s ↦ deriv (deriv (fun z ↦ uStar j z s)) p.1) p.2
    ∃ J₀ : ℕ, ∃ C_max : ℝ, 0 < C_max ∧
      (∀ j ≥ J₀, ∀ p ∈ Icc c d ×ˢ Icc δ R,
        c_min / 2 ≤ uStar j p.1 p.2 ∧ uStar j p.1 p.2 ≤ 2 ∧
        |U1 j p| ≤ C_max ∧ |U2 j p| ≤ C_max ∧ |Ut j p| ≤ C_max ∧
        |Utx j p| ≤ C_max ∧ |Utxx j p| ≤ C_max) ∧
      (∀ j ≥ J₀,
        ContinuousOn (U1 j) (Icc c d ×ˢ Icc δ R) ∧
        ContinuousOn (U2 j) (Icc c d ×ˢ Icc δ R) ∧
        ContinuousOn (Ut j) (Icc c d ×ˢ Icc δ R) ∧
        ContinuousOn (Utx j) (Icc c d ×ˢ Icc δ R) ∧
        ContinuousOn (Utxx j) (Icc c d ×ˢ Icc δ R)) ∧
      (∀ ε > 0, ∃ η > 0, ∀ j ≥ J₀, ∀ p ∈ Icc c d ×ˢ Icc δ R, ∀ q ∈ Icc c d ×ˢ Icc δ R,
        dist p q < η →
        |U1 j p - U1 j q| < ε ∧ |U2 j p - U2 j q| < ε ∧ |Ut j p - Ut j q| < ε ∧
        |Utx j p - Utx j q| < ε ∧ |Utxx j p - Utxx j q| < ε) := by
  intro uStar U1 U2 Ut Utx Utxx
  set c' : ℝ := c - 7 * r_in
  set d' : ℝ := d + 7 * r_in
  set δ' : ℝ := δ / 2
  set R' : ℝ := R + 1
  set R_big : ℝ := max (max |c'| |d'|) R' + 1
  have hδ_pos : 0 < δ := by
    have h7_pos : 0 < (7 * r_in) ^ 2 := by positivity
    linarith [hr_sq, min_le_left (δ / 2) (1 / 2)]
  have hRbig_pos : 0 < R_big := by positivity
  have hbox_sub : Icc c' d' ×ˢ Icc δ' R' ⊆ Icc (-R_big) R_big ×ˢ Icc (-R_big) R_big := by
    intro p hp
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · linarith [hp.1.1, neg_abs_le c', le_max_left |c'| |d'|,
        le_max_left (max |c'| |d'|) R']
    · linarith [hp.1.2, le_abs_self d', le_max_right |c'| |d'|,
        le_max_left (max |c'| |d'|) R']
    · have hδ' : 0 ≤ δ' := by positivity
      linarith [hp.2.1, le_max_right (max |c'| |d'|) R']
    · linarith [hp.2.2, le_max_right (max |c'| |d'|) R']
  obtain ⟨a_min, a_max, M_a, M_a2, ha_min, ha_le, hMa, hMa2, hb_all⟩ :=
    phi_coeff_translate_bounds a flow.hm flow.hα_pos
  obtain ⟨M_R, hMR_pos, J_grad, hJ_grad⟩ := rescaled_gradient_bound flow seq hRbig_pos
  obtain ⟨J_T, hJ_T⟩ := eventually_rescaledTime_mem_Ioo flow seq hRbig_pos
  obtain ⟨J_η, hJ_η⟩ := eventually_rescaledNonlocal_abs_le_one flow seq hl₀ hRbig_pos
  have huStar_unif := rescaledSpeed_at_thetaStar_tendsto flow seq hθ_lim hu_cont hu_unif hRbig_pos
  obtain ⟨J_u, hJ_u⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp huStar_unif (c_min / 2) (half_pos hc_min_pos))
  set J₀ : ℕ := max J_grad (max J_T (max J_η J_u))
  set c₀ : ℝ := c_min / 2
  have hc₀_pos : 0 < c₀ := half_pos hc_min_pos
  have hc₀_le : c₀ ≤ 2 := by dsimp [c₀]; linarith
  obtain ⟨M_t, hMt_nn, hbern⟩ := interior_time_deriv_bound
    (x₁ := -(7 * r_in)) (x₂ := 7 * r_in) (t₁ := -(7 * r_in) ^ 2) (t₂ := 0)
    (x₁' := -(6 * r_in)) (x₂' := 6 * r_in) (t₁' := -(6 * r_in) ^ 2)
    (by linarith) (by nlinarith [sq_pos_of_pos hr_in])
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by nlinarith, by nlinarith [sq_pos_of_pos hr_in]⟩
    flow.two_le_p hc₀_pos ha_min (by norm_num : (0 : ℝ) ≤ 2) hMR_pos.le
    ha_le hMa (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)
  have hj_props : ∀ j ≥ J₀,
      (∀ τ ∈ Icc (-R_big) R_big, rescaledTime flow seq (φ j) τ ∈ Ioo 0 T) ∧
      (∀ ξ ∈ Icc c' d', ∀ τ ∈ Icc δ' R',
        c₀ ≤ uStar j ξ τ ∧ uStar j ξ τ ≤ 2 ∧
        |U1 j (ξ, τ)| ≤ M_R ∧ |rescaledNonlocal flow seq (φ j) τ| ≤ 1 ∧
        |deriv (rescaledNonlocal flow seq (φ j)) τ| ≤ 1) := fun j hj ↦ by
    have hj_φ_grad : J_grad ≤ φ j :=
      le_trans (le_of_max_le_left hj) (hφ_mono.id_le j)
    have hj_φ_T : J_T ≤ φ j :=
      le_trans (le_of_max_le_left (le_of_max_le_right hj)) (hφ_mono.id_le j)
    have hj_φ_η : J_η ≤ φ j :=
      le_trans (le_of_max_le_left (le_of_max_le_right (le_of_max_le_right hj))) (hφ_mono.id_le j)
    have hj_u : J_u ≤ j := le_of_max_le_right (le_of_max_le_right (le_of_max_le_right hj))
    refine ⟨fun τ hτ ↦ ⟨(hJ_T (φ j) hj_φ_T τ hτ).1,
      lt_trans (hJ_T (φ j) hj_φ_T τ hτ).2 (seq.T_j_lt_T (φ j))⟩, fun ξ hξ τ hτ ↦ ?_⟩
    have hmem_big := hbox_sub (Set.mk_mem_prod hξ hτ)
    have hdist_u := hJ_u j hj_u (ξ, τ) hmem_big
    dsimp only [uncurry] at hdist_u
    rw [Real.dist_eq, abs_lt] at hdist_u
    have hu_lo := hu_lower ξ hξ τ hτ
    have hu_hi := (hu_bounds ξ τ).2
    have hτ_ioo := (hJ_T (φ j) hj_φ_T τ hmem_big.2)
    have hτ_ico : rescaledTime flow seq (φ j) τ ∈ Ico 0 T :=
      ⟨hτ_ioo.1.le, lt_trans hτ_ioo.2 (seq.T_j_lt_T (φ j))⟩
    have hU1_eq : U1 j (ξ, τ) =
        deriv (fun θ' ↦ rescaledSpeed flow seq (φ j) θ' τ) (θStar + ξ) :=
      deriv_comp_const_add ((rescaledSpeed_slice_smooth flow seq hτ_ico).differentiable
        (by simp) _)
    have hη_bd := hJ_η (φ j) hj_φ_η τ hmem_big.2
    have hc₀_eq : c₀ = c_min / 2 := rfl
    refine ⟨by dsimp only [uStar]; linarith only [hdist_u.2, hu_lo, hc₀_eq],
      by dsimp only [uStar]; linarith only [hdist_u.1, hu_hi, hc_min_le, hc₀_eq],
      ?_, hη_bd.1, hη_bd.2⟩
    rw [hU1_eq]
    exact (hJ_grad (φ j) hj_φ_grad (θStar + ξ) τ hmem_big.2).2
  have hu_cd_big : ∀ j ≥ J₀, ∀ ξ : ℝ, ∀ τ ∈ Icc δ' R',
      ContDiffAt ℝ ∞ (uncurry (uStar j)) (ξ, τ) := fun j hj ξ τ hτ ↦ by
    have hτ_big := (hbox_sub (Set.mk_mem_prod ⟨le_rfl, by dsimp [c', d']; linarith [hc]⟩ hτ)).2
    have hmem_T := (rescaledTime_mem_Ioo_T_iff flow seq (φ j) τ).mp ((hj_props j hj).1 τ hτ_big)
    exact (uStar_smoothOn flow seq θStar (φ j)).contDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ ξ, hmem_T⟩)
  have hη_cd_big : ∀ j ≥ J₀, ∀ τ ∈ Icc δ' R',
      ContDiffAt ℝ ∞ (rescaledNonlocal flow seq (φ j)) τ := fun j hj τ hτ ↦ by
    have hτ_big := (hbox_sub (Set.mk_mem_prod ⟨le_rfl, by dsimp [c', d']; linarith [hc]⟩ hτ)).2
    have hmem_T := (rescaledTime_mem_Ioo_T_iff flow seq (φ j) τ).mp ((hj_props j hj).1 τ hτ_big)
    exact (contDiffOn_rescaledNonlocal flow seq (φ j)).contDiffAt (isOpen_Ioo.mem_nhds hmem_T)
  have hcenter_sch : ∀ z₀ ∈ Icc c d ×ˢ Icc δ (R + 1 / 2),
      ∃ β C_B : ℝ, 0 < β ∧ β < 1 ∧ 0 < C_B ∧
        ∀ j ≥ J₀,
          let U : ℝ → ℝ → ℝ := fun y s ↦ uStar j (z₀.1 + y) (z₀.2 + s)
          TauCeti.PDE.HolderBoundOn β (TauCeti.PDE.parCyl (n := 1) r_in) C_B
            (fun x s ↦ deriv (fun z ↦ U z s) (x 0)) ∧
          TauCeti.PDE.HolderBoundOn β (TauCeti.PDE.parCyl (n := 1) r_in) C_B
            (fun x s ↦ deriv (deriv (fun z ↦ U z s)) (x 0)) ∧
          TauCeti.PDE.HolderBoundOn β (TauCeti.PDE.parCyl (n := 1) r_in) C_B
            (fun x s ↦ deriv (U (x 0)) s) ∧
          TauCeti.PDE.HolderBoundOn β (TauCeti.PDE.parCyl (n := 1) r_in) C_B
            (fun x s ↦ deriv (fun t ↦ deriv (fun z ↦ U z t) (x 0)) s) ∧
          TauCeti.PDE.HolderBoundOn β (TauCeti.PDE.parCyl (n := 1) r_in) C_B
            (fun x s ↦ deriv (fun t ↦ deriv (deriv (fun z ↦ U z t)) (x 0)) s) := by
    intro z₀ hz₀
    obtain ⟨hb_cd, hb_lo, hb_hi, hdb_bd, hddb_bd⟩ := hb_all (θStar + z₀.1) 0
    have hb_bd : ∀ r : ℝ, a_min ≤ α / a.φ (θStar + z₀.1 + r) ∧
        α / a.φ (θStar + z₀.1 + r) ≤ a_max ∧
        |deriv (fun s ↦ α / a.φ (θStar + z₀.1 + s)) r| ≤ M_a ∧
        |deriv (deriv (fun s ↦ α / a.φ (θStar + z₀.1 + s))) r| ≤ M_a2 := fun r ↦ by
      have hr := (hb_all (θStar + z₀.1) r).2
      exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2⟩
    obtain ⟨β, C_B, hβ0, hβ1, hCB_pos, hsch⟩ := schauder_bootstrap_1d
      hr_in flow.two_le_p hc₀_pos hc₀_le ha_min ha_le hMa hMa2 hMR_pos.le hMt_nn
      hb_cd hb_bd
    refine ⟨β, C_B, hβ0, hβ1, hCB_pos, fun j hj ↦ ?_⟩
    set U : ℝ → ℝ → ℝ := fun y s ↦ uStar j (z₀.1 + y) (z₀.2 + s)
    set b : ℝ → ℝ := fun y ↦ α / a.φ (θStar + z₀.1 + y)
    set η : ℝ → ℝ := fun s ↦ rescaledNonlocal flow seq (φ j) (z₀.2 + s)
    have hs_in_big : ∀ s ∈ Icc (-(7 * r_in) ^ 2) 0, z₀.2 + s ∈ Icc δ' R' := fun s hs ↦ by
      have hsq1 : (7 * r_in) ^ 2 ≤ δ / 2 := hr_sq.trans (min_le_left _ _)
      exact ⟨by dsimp [δ']; linarith [hz₀.2.1, hs.1], by dsimp [R']; linarith [hz₀.2.2, hs.2]⟩
    have hy_in_big : ∀ y ∈ Icc (-(7 * r_in)) (7 * r_in), z₀.1 + y ∈ Icc c' d' := fun y hy ↦
      ⟨by dsimp [c']; linarith [hz₀.1.1, hy.1], by dsimp [d']; linarith [hz₀.1.2, hy.2]⟩
    have hs6_in_7 : ∀ s ∈ Icc (-(6 * r_in) ^ 2) 0, s ∈ Icc (-(7 * r_in) ^ 2) 0 := fun s hs ↦
      ⟨by nlinarith [hs.1, sq_nonneg r_in], hs.2⟩
    have hy6_in_7 : ∀ y ∈ Icc (-(6 * r_in)) (6 * r_in), y ∈ Icc (-(7 * r_in)) (7 * r_in) :=
      fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hU_cd : ∀ y ∈ Icc (-(7 * r_in)) (7 * r_in), ∀ s ∈ Icc (-(7 * r_in) ^ 2) 0,
        ContDiffAt ℝ ∞ (uncurry U) (y, s) := fun y hy s hs ↦ by
      have h1 := hu_cd_big j hj (z₀.1 + y) (z₀.2 + s) (hs_in_big s hs)
      exact h1.comp (y, s) ((contDiffAt_const.add contDiffAt_fst).prodMk
        (contDiffAt_const.add contDiffAt_snd))
    have hη_cd : ∀ s ∈ Icc (-(7 * r_in) ^ 2) 0, ContDiffAt ℝ ∞ η s := fun s hs ↦
      (hη_cd_big j hj (z₀.2 + s) (hs_in_big s hs)).comp s (contDiffAt_const.add contDiffAt_id)
    have hU_deriv_sp : ∀ y ∈ Icc (-(7 * r_in)) (7 * r_in), ∀ s ∈ Icc (-(7 * r_in) ^ 2) 0,
        deriv (fun z ↦ U z s) y = U1 j (z₀.1 + y, z₀.2 + s) := fun y hy s hs ↦
      deriv_comp_const_add ((contDiffAt_space (hu_cd_big j hj (z₀.1 + y) (z₀.2 + s)
        (hs_in_big s hs))).differentiableAt (by simp))
    have hU_deriv_sp2 : ∀ y ∈ Icc (-(7 * r_in)) (7 * r_in), ∀ s ∈ Icc (-(7 * r_in) ^ 2) 0,
        deriv (deriv (fun z ↦ U z s)) y = U2 j (z₀.1 + y, z₀.2 + s) := fun y hy s hs ↦ by
      have hev : (fun z ↦ deriv (fun w ↦ U w s) z) =ᶠ[𝓝 y]
          fun z ↦ U1 j (z₀.1 + z, z₀.2 + s) := Filter.Eventually.of_forall fun z ↦
        deriv_comp_const_add ((contDiffAt_space (hu_cd_big j hj (z₀.1 + z) (z₀.2 + s)
          (hs_in_big s hs))).differentiableAt (by simp))
      rw [hev.deriv_eq]
      have hU1_cd := contDiffAt_deriv_space (k := 1)
        ((hu_cd_big j hj (z₀.1 + y) (z₀.2 + s) (hs_in_big s hs)).of_le (by simp))
      exact deriv_comp_const_add ((contDiffAt_space hU1_cd).differentiableAt (by simp))
    have hU_deriv_tm : ∀ y ∈ Icc (-(7 * r_in)) (7 * r_in), ∀ s ∈ Icc (-(7 * r_in) ^ 2) 0,
        deriv (U y) s = Ut j (z₀.1 + y, z₀.2 + s) := fun y hy s hs ↦
      deriv_comp_const_add ((contDiffAt_time (hu_cd_big j hj (z₀.1 + y) (z₀.2 + s)
        (hs_in_big s hs))).differentiableAt (by simp))
    have hη_bd : ∀ s ∈ Icc (-(7 * r_in) ^ 2) 0, |η s| ≤ 1 ∧ |deriv η s| ≤ 1 := fun s hs ↦ by
      have hbd := (hj_props j hj).2 c' ⟨le_rfl, by linarith [hc]⟩ (z₀.2 + s) (hs_in_big s hs)
      have hd_η : deriv η s = deriv (rescaledNonlocal flow seq (φ j)) (z₀.2 + s) :=
        deriv_comp_const_add ((hη_cd_big j hj (z₀.2 + s) (hs_in_big s hs)).differentiableAt
          (by simp))
      exact ⟨hbd.2.2.2.1, hd_η ▸ hbd.2.2.2.2⟩
    have hpde_7 : ∀ y ∈ Ioo (-(7 * r_in)) (7 * r_in), ∀ s ∈ Ioc (-(7 * r_in) ^ 2) 0,
        deriv (U y) s = b y * (U y s) ^ flow.p *
          (deriv (deriv (fun z ↦ U z s)) y + U y s - η s) := fun y hy s hs ↦ by
      have hy_icc := Ioo_subset_Icc_self hy
      have hs_icc := Ioc_subset_Icc_self hs
      have hτ_big :=
        (hbox_sub (Set.mk_mem_prod (hy_in_big y hy_icc) (hs_in_big s hs_icc))).2
      have ht_ioo := (hj_props j hj).1 (z₀.2 + s) hτ_big
      rw [hU_deriv_tm y hy_icc s hs_icc, hU_deriv_sp2 y hy_icc s hs_icc]
      have hpde := deriv_uStar_eq flow seq θStar ht_ioo (ξ := z₀.1 + y)
      simpa only [U, b, η, Ut, U2, add_assoc] using hpde
    have hMt_bd := hbern U b η
      (fun p hp ↦ hU_cd p.1 hp.1 p.2 hp.2)
      (fun _ _ ↦ hb_cd.contDiffAt)
      hη_cd
      (fun y hy s hs ↦ by
        have hbd := (hj_props j hj).2 (z₀.1 + y) (hy_in_big y hy) (z₀.2 + s) (hs_in_big s hs)
        rw [hU_deriv_sp y hy s hs]
        exact ⟨hbd.1, hbd.2.1, hbd.2.2.1⟩)
      (fun y _ ↦ ⟨(hb_bd y).1, (hb_bd y).2.1, (hb_bd y).2.2.1⟩)
      hη_bd hpde_7
    have hsch_res := hsch U η
      (fun y hy s hs ↦ hU_cd y (hy6_in_7 y hy) s (hs6_in_7 s hs))
      (fun s hs ↦ hη_cd s (hs6_in_7 s hs))
      (fun s hs ↦ hη_bd s (hs6_in_7 s hs))
      (fun y hy s hs ↦ by
        have hbd := (hj_props j hj).2 (z₀.1 + y) (hy_in_big y (hy6_in_7 y hy))
          (z₀.2 + s) (hs_in_big s (hs6_in_7 s hs))
        rw [hU_deriv_sp y (hy6_in_7 y hy) s (hs6_in_7 s hs)]
        exact ⟨hbd.1, hbd.2.1, hbd.2.2.1, hMt_bd y hy s hs⟩)
      (fun y hy s hs ↦ by
        have hy7 := hy6_in_7 y hy
        have hs7 := hs6_in_7 s hs
        have hτ_big := (hbox_sub (Set.mk_mem_prod (hy_in_big y hy7) (hs_in_big s hs7))).2
        have ht_ioo := (hj_props j hj).1 (z₀.2 + s) hτ_big
        rw [hU_deriv_tm y hy7 s hs7, hU_deriv_sp2 y hy7 s hs7]
        have hpde := deriv_uStar_eq flow seq θStar ht_ioo (ξ := z₀.1 + y)
        simpa only [U, b, η, Ut, U2, add_assoc] using hpde)
    exact ⟨hsch_res.2.1, hsch_res.2.2.1, hsch_res.2.2.2.1, hsch_res.2.2.2.2.1,
      hsch_res.2.2.2.2.2.1⟩
  let V : (ℝ × ℝ) → Set (ℝ × ℝ) := fun p ↦
    Ioo (p.1 - r_in / 2) (p.1 + r_in / 2) ×ˢ Ioo (p.2 - r_in ^ 2 / 4) (p.2 + r_in ^ 2 / 4)
  have hK_comp : IsCompact (Icc c d ×ˢ Icc δ R) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨S₀, hS₀_cov⟩ := hK_comp.elim_finite_subcover
    (fun p : ↥(Icc c d ×ˢ Icc δ R) ↦ V p.1)
    (fun _ ↦ isOpen_Ioo.prod isOpen_Ioo)
    fun p hp ↦ Set.mem_iUnion.mpr ⟨⟨p, hp⟩,
      ⟨by linarith, by linarith⟩, ⟨by nlinarith [sq_pos_of_pos hr_in],
        by nlinarith [sq_pos_of_pos hr_in]⟩⟩
  let S : Finset (ℝ × ℝ) := S₀.image Subtype.val
  have hS_sub : ∀ p ∈ S, p ∈ Icc c d ×ˢ Icc δ R := by
    rintro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact q.2
  have hS_cov : Icc c d ×ˢ Icc δ R ⊆ ⋃ p ∈ S, V p := by
    intro p hp
    obtain ⟨q, hqS, hpq⟩ := Set.mem_iUnion₂.mp (hS₀_cov hp)
    exact Set.mem_iUnion₂.mpr ⟨q.1, Finset.mem_image_of_mem _ hqS, hpq⟩
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hmem := @hS_cov (c, δ) ⟨⟨le_rfl, hc⟩, ⟨le_rfl, hδ.le⟩⟩
    simp [hemp] at hmem
  have hcenter_mem : ∀ p ∈ S, (p.1, p.2 + r_in ^ 2 / 2) ∈ Icc c d ×ˢ Icc δ (R + 1 / 2) := by
    intro p hp
    have hpk := hS_sub p hp
    have hr_half : r_in ^ 2 / 2 ≤ 1 / 2 := by
      have h1 : (7 * r_in) ^ 2 ≤ 1 / 2 := hr_sq.trans (min_le_right _ _)
      nlinarith
    exact ⟨hpk.1, ⟨by nlinarith [hpk.2.1, sq_nonneg r_in], by linarith [hpk.2.2]⟩⟩
  choose β_of C_of hβ0_of hβ1_of hCB_of hsch_of using fun p : {p // p ∈ S} ↦
    hcenter_sch (p.1.1, p.1.2 + r_in ^ 2 / 2) (hcenter_mem p.1 p.2)
  set C_max : ℝ := max 1 (S.attach.sup' (Finset.attach_nonempty_iff.mpr hS_ne) C_of)
  have hCmax_pos : 0 < C_max := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let xOf : ℝ → EuclideanSpace ℝ (Fin 1) := fun r ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
  have hxOf_norm : ∀ r : ℝ, ‖xOf r‖ = |r| := fun r ↦ by
    have hsq : ‖xOf r‖ ^ 2 = |r| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [xOf, sq_abs]
    nlinarith [norm_nonneg (xOf r), abs_nonneg r]
  have hxOf_sub : ∀ r₁ r₂ : ℝ, xOf r₁ - xOf r₂ = xOf (r₁ - r₂) := fun r₁ r₂ ↦ by
    ext i; fin_cases i; simp [xOf]
  have hshift_U : ∀ (j : ℕ) (hj : j ≥ J₀) (z₀ : ℝ × ℝ), z₀ ∈ Icc c d ×ˢ Icc δ (R + 1 / 2) →
      ∀ (x : EuclideanSpace ℝ (Fin 1)) (s : ℝ), (x, s) ∈ TauCeti.PDE.parCyl (n := 1) r_in →
      let U : ℝ → ℝ → ℝ := fun y t ↦ uStar j (z₀.1 + y) (z₀.2 + t)
      let q : ℝ × ℝ := (z₀.1 + x 0, z₀.2 + s)
      deriv (fun z ↦ U z s) (x 0) = U1 j q ∧
      deriv (deriv (fun z ↦ U z s)) (x 0) = U2 j q ∧
      deriv (U (x 0)) s = Ut j q ∧
      deriv (fun t ↦ deriv (fun z ↦ U z t) (x 0)) s = Utx j q ∧
      deriv (fun t ↦ deriv (deriv (fun z ↦ U z t)) (x 0)) s = Utxx j q := by
    intro j hj z₀ hz₀ x s hxs U q
    have hx_abs : |x 0| ≤ r_in := by
      rw [TauCeti.PDE.mem_parCyl] at hxs
      simpa [EuclideanSpace.norm_sq_eq, sq_abs] using
        (show |x 0| ≤ ‖x‖ from by
          have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [sq_abs]
          nlinarith [norm_nonneg x, abs_nonneg (x 0)]).trans hxs.1
    have hs_mem : s ∈ Icc (-r_in ^ 2) 0 := (TauCeti.PDE.mem_parCyl.mp hxs).2
    have hsq1 : (7 * r_in) ^ 2 ≤ δ / 2 := hr_sq.trans (min_le_left _ _)
    have hs_big : z₀.2 + s ∈ Icc δ' R' := by
      dsimp [δ', R']
      exact ⟨by nlinarith [hz₀.2.1, hs_mem.1], by linarith [hz₀.2.2, hs_mem.2]⟩
    have hcd_loc : ∀ t ∈ Ioo (z₀.2 + s - r_in ^ 2) (z₀.2 + s + r_in ^ 2),
        ∀ y : ℝ, ContDiffAt ℝ ∞ (uncurry (uStar j)) (y, t) := fun t ht y ↦ by
      have ht_big : t ∈ Icc (-R_big) R_big := by
        have ht_lo : -R_big ≤ t := by
          have hδ' : 0 ≤ δ' := by positivity
          have hr2_le : r_in ^ 2 ≤ δ / 4 := by nlinarith
          dsimp [δ', R_big] at *
          linarith [hz₀.2.1, hs_mem.1, ht.1, le_max_right (max |c'| |d'|) R']
        have ht_hi : t ≤ R_big := by
          have hr2_le : r_in ^ 2 ≤ 1 / 2 := by nlinarith [hr_sq.trans (min_le_right _ _)]
          dsimp [R', R_big] at *
          linarith [hz₀.2.2, hs_mem.2, ht.2, le_max_right (max |c'| |d'|) R']
        exact ⟨ht_lo, ht_hi⟩
      have hmem_T := (rescaledTime_mem_Ioo_T_iff flow seq (φ j) t).mp ((hj_props j hj).1 t ht_big)
      exact (uStar_smoothOn flow seq θStar (φ j)).contDiffAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ y, hmem_T⟩)
    have h_sp1 : ∀ w t, t ∈ Ioo (z₀.2 + s - r_in ^ 2) (z₀.2 + s + r_in ^ 2) →
        deriv (fun z ↦ uStar j (z₀.1 + z) t) w = U1 j (z₀.1 + w, t) := fun w t ht ↦
      deriv_comp_const_add ((contDiffAt_space (hcd_loc t ht (z₀.1 + w))).differentiableAt
        (by simp))
    have h_sp2 : ∀ w t, t ∈ Ioo (z₀.2 + s - r_in ^ 2) (z₀.2 + s + r_in ^ 2) →
        deriv (deriv (fun z ↦ uStar j (z₀.1 + z) t)) w = U2 j (z₀.1 + w, t) := fun w t ht ↦ by
      have hev : deriv (fun z ↦ uStar j (z₀.1 + z) t) =
          fun z ↦ U1 j (z₀.1 + z, t) := funext fun z ↦ h_sp1 z t ht
      rw [hev]
      have hU1_cd := contDiffAt_deriv_space (k := 1)
        ((hcd_loc t ht (z₀.1 + w)).of_le (by simp))
      exact deriv_comp_const_add ((contDiffAt_space hU1_cd).differentiableAt (by simp))
    have hs_in_nhd : z₀.2 + s ∈ Ioo (z₀.2 + s - r_in ^ 2) (z₀.2 + s + r_in ^ 2) :=
      ⟨by nlinarith [sq_pos_of_pos hr_in], by nlinarith [sq_pos_of_pos hr_in]⟩
    have ht_nhds : ∀ᶠ t in 𝓝 s, z₀.2 + t ∈ Ioo (z₀.2 + s - r_in ^ 2) (z₀.2 + s + r_in ^ 2) :=
      (continuousAt_const.add continuousAt_id).eventually
        (isOpen_Ioo.mem_nhds hs_in_nhd)
    refine ⟨h_sp1 (x 0) (z₀.2 + s) hs_in_nhd, h_sp2 (x 0) (z₀.2 + s) hs_in_nhd, ?_, ?_, ?_⟩
    · exact deriv_comp_const_add ((contDiffAt_time (hcd_loc (z₀.2 + s) hs_in_nhd
        (z₀.1 + x 0))).differentiableAt (by simp))
    · have hev : (fun t ↦ deriv (fun z ↦ U z t) (x 0)) =ᶠ[𝓝 s]
          fun t ↦ U1 j (z₀.1 + x 0, z₀.2 + t) :=
        ht_nhds.mono fun t ht ↦ h_sp1 (x 0) (z₀.2 + t) ht
      rw [hev.deriv_eq]
      have hU1_cd := contDiffAt_deriv_space (k := 1)
        ((hcd_loc (z₀.2 + s) hs_in_nhd (z₀.1 + x 0)).of_le (by simp))
      exact deriv_comp_const_add ((contDiffAt_time hU1_cd).differentiableAt (by simp))
    · have hev : (fun t ↦ deriv (deriv (fun z ↦ U z t)) (x 0)) =ᶠ[𝓝 s]
          fun t ↦ U2 j (z₀.1 + x 0, z₀.2 + t) :=
        ht_nhds.mono fun t ht ↦ h_sp2 (x 0) (z₀.2 + t) ht
      rw [hev.deriv_eq]
      have hU1_cd := contDiffAt_deriv_space (k := 2)
        ((hcd_loc (z₀.2 + s) hs_in_nhd (z₀.1 + x 0)).of_le (by simp))
      have hU2_cd := contDiffAt_deriv_space (k := 1) hU1_cd
      exact deriv_comp_const_add ((contDiffAt_time hU2_cd).differentiableAt (by simp))
  refine ⟨J₀, C_max, hCmax_pos, ?_, ?_, ?_⟩
  · intro j hj p hp
    have hbd_u := (hj_props j hj).2 p.1
      ⟨by dsimp [c']; linarith [hp.1.1], by dsimp [d']; linarith [hp.1.2]⟩
      p.2 ⟨by dsimp [δ']; linarith [hp.2.1], by dsimp [R']; linarith [hp.2.2]⟩
    obtain ⟨p_k, hp_k_mem, hp_in_V⟩ := Set.mem_iUnion₂.mp (hS_cov hp)
    set z₀ : ℝ × ℝ := (p_k.1, p_k.2 + r_in ^ 2 / 2)
    have hz₀_mem := hcenter_mem p_k hp_k_mem
    let x := xOf (p.1 - z₀.1)
    let s := p.2 - z₀.2
    have hxs_cyl : (x, s) ∈ TauCeti.PDE.parCyl (n := 1) r_in := by
      rw [TauCeti.PDE.mem_parCyl, hxOf_norm]
      have h1 : |p.1 - p_k.1| < r_in / 2 := abs_sub_lt_iff.mpr
        ⟨by linarith only [hp_in_V.1.2], by linarith only [hp_in_V.1.1]⟩
      have h2 : |p.2 - p_k.2| < r_in ^ 2 / 4 := abs_sub_lt_iff.mpr
        ⟨by linarith only [hp_in_V.2.2], by linarith only [hp_in_V.2.1]⟩
      exact ⟨by dsimp only [z₀]; exact h1.le.trans (half_le_self hr_in.le),
        ⟨by dsimp only [s, z₀]; nlinarith only [abs_lt.mp h2, sq_nonneg r_in],
         by dsimp only [s, z₀]; nlinarith only [abs_lt.mp h2, sq_nonneg r_in]⟩⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hsch_of ⟨p_k, hp_k_mem⟩ j hj
    have hsh := hshift_U j hj z₀ hz₀_mem x s hxs_cyl
    have hq_eq : (z₀.1 + x 0, z₀.2 + s) = p := by
      ext <;> simp [x, xOf, s]
    rw [hq_eq] at hsh
    have hC_le : C_of ⟨p_k, hp_k_mem⟩ ≤ C_max :=
      (Finset.le_sup' C_of (Finset.mem_attach S ⟨p_k, hp_k_mem⟩)).trans (le_max_right _ _)
    refine ⟨hbd_u.1, hbd_u.2.1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hsh.1]; exact (h1.2.1 (x, s) hxs_cyl).trans hC_le
    · rw [← hsh.2.1]; exact (h2.2.1 (x, s) hxs_cyl).trans hC_le
    · rw [← hsh.2.2.1]; exact (h3.2.1 (x, s) hxs_cyl).trans hC_le
    · rw [← hsh.2.2.2.1]; exact (h4.2.1 (x, s) hxs_cyl).trans hC_le
    · rw [← hsh.2.2.2.2]; exact (h5.2.1 (x, s) hxs_cyl).trans hC_le
  · intro j hj
    have hcd_all : ∀ p ∈ Icc c d ×ˢ Icc δ R, ContDiffAt ℝ ∞ (uncurry (uStar j)) p := fun p hp ↦
      hu_cd_big j hj p.1 p.2 ⟨by dsimp [δ']; linarith [hp.2.1], by dsimp [R']; linarith [hp.2.2]⟩
    have hc_U1 : ContinuousOn (U1 j) (Icc c d ×ˢ Icc δ R) := fun p hp ↦
      (contDiffAt_deriv_space (k := 0)
        ((hcd_all p hp).of_le (by simp))).continuousAt.continuousWithinAt
    have hc_U2 : ContinuousOn (U2 j) (Icc c d ×ˢ Icc δ R) := fun p hp ↦ by
      have h1 := contDiffAt_deriv_space (k := 1) ((hcd_all p hp).of_le (by simp))
      exact (contDiffAt_deriv_space (k := 0) h1).continuousAt.continuousWithinAt
    have hc_Ut : ContinuousOn (Ut j) (Icc c d ×ˢ Icc δ R) := fun p hp ↦
      (contDiffAt_deriv_time (k := 0)
        ((hcd_all p hp).of_le (by simp))).continuousAt.continuousWithinAt
    have hc_Utx : ContinuousOn (Utx j) (Icc c d ×ˢ Icc δ R) := fun p hp ↦ by
      have h1 := contDiffAt_deriv_space (k := 1) ((hcd_all p hp).of_le (by simp))
      exact (contDiffAt_deriv_time (k := 0) h1).continuousAt.continuousWithinAt
    have hc_Utxx : ContinuousOn (Utxx j) (Icc c d ×ˢ Icc δ R) := fun p hp ↦ by
      have h1 := contDiffAt_deriv_space (k := 2) ((hcd_all p hp).of_le (by simp))
      have h2 := contDiffAt_deriv_space (k := 1) h1
      exact (contDiffAt_deriv_time (k := 0) h2).continuousAt.continuousWithinAt
    exact ⟨hc_U1, hc_U2, hc_Ut, hc_Utx, hc_Utxx⟩
  · intro ε hε
    let ηOf : {p // p ∈ S} → ℝ := fun pk ↦
      let u_k := (ε / (2 * C_of pk)) ^ (1 / β_of pk)
      min (r_in / 2) (min (r_in ^ 2 / 4) (min (u_k / 2) ((u_k / 2) ^ 2)))
    have hη_pos : ∀ pk : {p // p ∈ S}, 0 < ηOf pk := fun pk ↦ by
      have hC := hCB_of pk
      have hβ := hβ0_of pk
      have hu_pos : 0 < (ε / (2 * C_of pk)) ^ (1 / β_of pk) :=
        Real.rpow_pos_of_pos (by positivity) _
      dsimp only [ηOf]; positivity
    set η : ℝ := S.attach.inf' (Finset.attach_nonempty_iff.mpr hS_ne) ηOf
    have hη_gt : 0 < η := by
      rw [Finset.lt_inf'_iff]; exact fun pk _ ↦ hη_pos pk
    refine ⟨η, hη_gt, fun j hj p hp q hq hpq ↦ ?_⟩
    obtain ⟨p_k, hp_k_mem, hp_in_V⟩ := Set.mem_iUnion₂.mp (hS_cov hp)
    let pk : {p // p ∈ S} := ⟨p_k, hp_k_mem⟩
    have hη_le : η ≤ ηOf pk := Finset.inf'_le ηOf (Finset.mem_attach S pk)
    have hpq_k : dist p q < ηOf pk := hpq.trans_le hη_le
    set z₀ : ℝ × ℝ := (p_k.1, p_k.2 + r_in ^ 2 / 2)
    have hz₀_mem := hcenter_mem p_k hp_k_mem
    have hp_x : |p.1 - p_k.1| < r_in / 2 := abs_sub_lt_iff.mpr
      ⟨by linarith only [hp_in_V.1.2], by linarith only [hp_in_V.1.1]⟩
    have hp_t : |p.2 - p_k.2| < r_in ^ 2 / 4 := abs_sub_lt_iff.mpr
      ⟨by linarith only [hp_in_V.2.2], by linarith only [hp_in_V.2.1]⟩
    have hpq_x : |p.1 - q.1| < ηOf pk := by
      rw [Prod.dist_eq] at hpq_k
      exact Real.dist_eq p.1 q.1 ▸ (le_max_left _ _).trans_lt hpq_k
    have hpq_t : |p.2 - q.2| < ηOf pk := by
      rw [Prod.dist_eq] at hpq_k
      exact Real.dist_eq p.2 q.2 ▸ (le_max_right _ _).trans_lt hpq_k
    have hpq_x1 : |p.1 - q.1| < r_in / 2 := hpq_x.trans_le (min_le_left _ _)
    have hpq_t1 : |p.2 - q.2| < r_in ^ 2 / 4 :=
      hpq_t.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    let x₁ := xOf (p.1 - z₀.1); let s₁ := p.2 - z₀.2
    let x₂ := xOf (q.1 - z₀.1); let s₂ := q.2 - z₀.2
    have hx1_cyl : (x₁, s₁) ∈ TauCeti.PDE.parCyl (n := 1) r_in := by
      rw [TauCeti.PDE.mem_parCyl, hxOf_norm]
      exact ⟨by dsimp only [z₀]; exact hp_x.le.trans (half_le_self hr_in.le),
        ⟨by dsimp only [s₁, z₀]; nlinarith only [abs_lt.mp hp_t, sq_nonneg r_in],
         by dsimp only [s₁, z₀]; nlinarith only [abs_lt.mp hp_t, sq_nonneg r_in]⟩⟩
    have hx2_cyl : (x₂, s₂) ∈ TauCeti.PDE.parCyl (n := 1) r_in := by
      rw [TauCeti.PDE.mem_parCyl, hxOf_norm]
      have hqx : |q.1 - p_k.1| < r_in := by
        calc |q.1 - p_k.1| ≤ |q.1 - p.1| + |p.1 - p_k.1| := abs_sub_le _ _ _
          _ = |p.1 - q.1| + |p.1 - p_k.1| := by rw [abs_sub_comm]
          _ < r_in / 2 + r_in / 2 := add_lt_add hpq_x1 hp_x
          _ = r_in := by ring
      have hqt : |q.2 - p_k.2| < r_in ^ 2 / 2 := by
        calc |q.2 - p_k.2| ≤ |q.2 - p.2| + |p.2 - p_k.2| := abs_sub_le _ _ _
          _ = |p.2 - q.2| + |p.2 - p_k.2| := by rw [abs_sub_comm]
          _ < r_in ^ 2 / 4 + r_in ^ 2 / 4 := add_lt_add hpq_t1 hp_t
          _ = r_in ^ 2 / 2 := by ring
      exact ⟨by dsimp only [z₀]; exact hqx.le,
        ⟨by dsimp only [s₂, z₀]; nlinarith only [abs_lt.mp hqt, sq_nonneg r_in],
         by dsimp only [s₂, z₀]; nlinarith only [abs_lt.mp hqt, sq_nonneg r_in]⟩⟩
    have hpdist_lt : TauCeti.PDE.parabolicDist (x₁, s₁) (x₂, s₂) <
        (ε / (2 * C_of pk)) ^ (1 / β_of pk) := by
      set u_k : ℝ := (ε / (2 * C_of pk)) ^ (1 / β_of pk)
      have hu_pos : 0 < u_k := Real.rpow_pos_of_pos
        (div_pos hε (mul_pos two_pos (hCB_of pk))) _
      have h1 : |p.1 - q.1| < u_k / 2 :=
        hpq_x.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have h2 : |p.2 - q.2| < (u_k / 2) ^ 2 :=
        hpq_t.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hsqrt : Real.sqrt |p.2 - q.2| < u_k / 2 :=
        (Real.sqrt_lt' (half_pos hu_pos)).mpr h2
      rw [TauCeti.PDE.parabolicDist_def, hxOf_sub, hxOf_norm]
      have hdx : (p.1 - z₀.1) - (q.1 - z₀.1) = p.1 - q.1 := by ring
      have hdt : s₁ - s₂ = p.2 - q.2 := by dsimp only [s₁, s₂]; ring
      rw [hdx, hdt]
      linarith only [h1, hsqrt]
    have hrpow_lt : C_of pk * TauCeti.PDE.parabolicDist (x₁, s₁) (x₂, s₂) ^ β_of pk < ε := by
      set u_k : ℝ := (ε / (2 * C_of pk)) ^ (1 / β_of pk)
      have hβ := hβ0_of pk
      have hC := hCB_of pk
      have hpow : TauCeti.PDE.parabolicDist (x₁, s₁) (x₂, s₂) ^ β_of pk ≤ u_k ^ β_of pk :=
        Real.rpow_le_rpow (TauCeti.PDE.parabolicDist_nonneg _ _) hpdist_lt.le hβ.le
      have hu_pow : u_k ^ β_of pk = ε / (2 * C_of pk) := by
        dsimp only [u_k]
        rw [← Real.rpow_mul (div_nonneg hε.le (mul_nonneg zero_le_two hC.le)),
          one_div_mul_cancel hβ.ne', Real.rpow_one]
      have hmul : C_of pk * TauCeti.PDE.parabolicDist (x₁, s₁) (x₂, s₂) ^ β_of pk ≤ ε / 2 := by
        calc C_of pk * TauCeti.PDE.parabolicDist (x₁, s₁) (x₂, s₂) ^ β_of pk
            ≤ C_of pk * (ε / (2 * C_of pk)) :=
              mul_le_mul_of_nonneg_left (hpow.trans_eq hu_pow) hC.le
          _ = ε / 2 := by field_simp [hC.ne']
      linarith only [hmul, hε]
    obtain ⟨h1, h2, h3, h4, h5⟩ := hsch_of pk j hj
    have hsh1 := hshift_U j hj z₀ hz₀_mem x₁ s₁ hx1_cyl
    have hsh2 := hshift_U j hj z₀ hz₀_mem x₂ s₂ hx2_cyl
    have hq1 : (z₀.1 + x₁ 0, z₀.2 + s₁) = p := by ext <;> simp [x₁, xOf, s₁]
    have hq2 : (z₀.1 + x₂ 0, z₀.2 + s₂) = q := by ext <;> simp [x₂, xOf, s₂]
    rw [hq1] at hsh1; rw [hq2] at hsh2
    exact ⟨by rw [← hsh1.1, ← hsh2.1]; exact (h1.2.2 _ hx1_cyl _ hx2_cyl).trans_lt hrpow_lt,
      by rw [← hsh1.2.1, ← hsh2.2.1]; exact (h2.2.2 _ hx1_cyl _ hx2_cyl).trans_lt hrpow_lt,
      by rw [← hsh1.2.2.1, ← hsh2.2.2.1]; exact (h3.2.2 _ hx1_cyl _ hx2_cyl).trans_lt hrpow_lt,
      by rw [← hsh1.2.2.2.1, ← hsh2.2.2.2.1]; exact (h4.2.2 _ hx1_cyl _ hx2_cyl).trans_lt hrpow_lt,
      by rw [← hsh1.2.2.2.2, ← hsh2.2.2.2.2]; exact (h5.2.2 _ hx1_cyl _ hx2_cyl).trans_lt hrpow_lt⟩

/-- On any box where `uInf ≥ c_min > 0` (including the 7-`r_in` parabolic collar), `∂_τ uInf = 0`
and `(uInf)_{ξξ} + uInf = 0`. -/
lemma rescaledLimit_deriv_time_eq_zero_and_ode_on_box
    {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (seq : HamiltonRescalingSeq flow)
    (hl₀ : ∃ l₀ > 0, ∀ t ∈ Ico 0 T, l₀ ≤ flow.L t)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    {θStar : ℝ} (hθ_lim : Tendsto (seq.θ_j ∘ φ) atTop (𝓝 θStar))
    {uInf : ℝ → ℝ → ℝ} (hu_cont : Continuous (uncurry uInf))
    (hu_unif : ∀ R > 0, TendstoUniformlyOn
      (fun j (p : ℝ × ℝ) ↦ shiftedRescaledSpeed flow seq (φ j) p.1 p.2)
      (uncurry uInf) atTop (Icc (-R) R ×ˢ Icc (-R) R))
    (hu_bounds : ∀ ξ τ : ℝ, 0 ≤ uInf ξ τ ∧ uInf ξ τ ≤ 1)
    (hu_mono : ∀ ξ τ₁ τ₂ : ℝ, τ₁ < τ₂ → uInf ξ τ₁ ≤ uInf ξ τ₂)
    (hu_origin : ∀ τ : ℝ, 0 ≤ τ → uInf 0 τ = 1)
    {c d δ R₀ R r_in c_min : ℝ} (hc0 : c < 0) (h0d : 0 < d)
    (hδ : 0 < δ) (hR0 : δ < R₀) (hR : R₀ < R)
    (hr_in : 0 < r_in) (hr_sq : (7 * r_in) ^ 2 ≤ min (δ / 2) (1 / 2))
    (hc_min_pos : 0 < c_min) (hc_min_le : c_min ≤ 1)
    (hu_lower : ∀ ξ ∈ Icc (c - 7 * r_in) (d + 7 * r_in),
      ∀ τ ∈ Icc (δ / 2) (R + 1), c_min ≤ uInf ξ τ) :
    (∀ τ ∈ Ioo δ R₀, ∀ ξ ∈ Ioo c d, deriv (uInf ξ) τ = 0) ∧
    ∃ g₁ g₂ : ℝ × ℝ → ℝ,
      ∀ ξ ∈ Ioo c d, ∀ τ ∈ Ioo δ R₀,
        HasDerivAt (fun r ↦ uInf r τ) (g₁ (ξ, τ)) ξ ∧
        HasDerivAt (fun r ↦ g₁ (r, τ)) (g₂ (ξ, τ)) ξ ∧
        (α / a.φ (θStar + ξ)) * (uInf ξ τ) ^ flow.p * (g₂ (ξ, τ) + uInf ξ τ) = 0 := by
  have hc_le_d : c ≤ d := (hc0.trans h0d).le
  have hδ_lt_R : δ < R := hR0.trans hR
  set R_big : ℝ := max (max |c - 7 * r_in| |d + 7 * r_in|) (R + 1) + 1
  have hRbig_pos : 0 < R_big := by positivity
  let uStar : ℕ → ℝ → ℝ → ℝ := fun j ξ τ ↦ rescaledSpeed flow seq (φ j) (θStar + ξ) τ
  let U1 : ℕ → ℝ × ℝ → ℝ := fun j p ↦ deriv (fun z ↦ uStar j z p.2) p.1
  let U2 : ℕ → ℝ × ℝ → ℝ := fun j p ↦ deriv (deriv (fun z ↦ uStar j z p.2)) p.1
  let Ut : ℕ → ℝ × ℝ → ℝ := fun j p ↦ deriv (uStar j p.1) p.2
  let Utx : ℕ → ℝ × ℝ → ℝ := fun j p ↦ deriv (fun s ↦ deriv (fun z ↦ uStar j z s) p.1) p.2
  let Utxx : ℕ → ℝ × ℝ → ℝ := fun j p ↦
    deriv (fun s ↦ deriv (deriv (fun z ↦ uStar j z s)) p.1) p.2
  obtain ⟨J₀, C_max, hCmax_pos, hbd, hcont, heq⟩ :=
    uStar_box_schauder_equicont flow seq hl₀ hφ_mono hθ_lim hu_cont hu_unif hu_bounds
      hc_le_d hδ_lt_R hr_in hr_sq hc_min_pos hc_min_le hu_lower
  obtain ⟨J_T, hJ_T⟩ := eventually_rescaledTime_mem_Ioo flow seq hRbig_pos
  obtain ⟨hη_lim, _⟩ := rescaled_nonlocal_tendsto_zero flow seq hl₀ hRbig_pos
  have huStar_unif := rescaledSpeed_at_thetaStar_tendsto flow seq hθ_lim hu_cont hu_unif hRbig_pos
  let K : Set (ℝ × ℝ) := Icc c d ×ˢ Icc δ R
  have hK_sub_big : K ⊆ Icc (-R_big) R_big ×ˢ Icc (-R_big) R_big := fun p hp ↦ by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · linarith [hp.1.1, neg_abs_le (c - 7 * r_in), le_max_left |c - 7 * r_in| |d + 7 * r_in|,
        le_max_left (max |c - 7 * r_in| |d + 7 * r_in|) (R + 1)]
    · linarith [hp.1.2, le_abs_self (d + 7 * r_in), le_max_right |c - 7 * r_in| |d + 7 * r_in|,
        le_max_left (max |c - 7 * r_in| |d + 7 * r_in|) (R + 1)]
    · linarith [hp.2.1, le_max_right (max |c - 7 * r_in| |d + 7 * r_in|) (R + 1)]
    · linarith [hp.2.2, le_max_right (max |c - 7 * r_in| |d + 7 * r_in|) (R + 1)]
  have hshift_eq : ∀ {F : ℕ → ℝ × ℝ → ℝ} (hcontF : ∀ j ≥ J₀, ContinuousOn (F j) K)
      (hbdF : ∀ j ≥ J₀, ∀ p ∈ K, |F j p| ≤ C_max)
      (heqF : ∀ ε > 0, ∃ η > 0, ∀ j ≥ J₀, ∀ p ∈ K, ∀ q ∈ K,
        dist p q < η → |F j p - F j q| < ε)
      (ρ : ℕ → ℕ) (hρ : StrictMono ρ),
      ∃ (σ : ℕ → ℕ) (g : ℝ × ℝ → ℝ),
        StrictMono σ ∧ Continuous g ∧ TendstoUniformlyOn (fun j ↦ F (ρ (σ j))) g atTop K := by
    intro F hcontF hbdF heqF ρ hρ
    let F_sh : ℕ → ℝ × ℝ → ℝ := fun j ↦ F (ρ (j + J₀))
    have h1 : ∀ j, ContinuousOn (F_sh j) K :=
      fun j ↦ hcontF _ (le_trans (Nat.le_add_left J₀ j) (hρ.id_le _))
    have h2 : ∀ j, ∀ p ∈ K, |F_sh j p| ≤ C_max := fun j p hp ↦
      hbdF _ (le_trans (Nat.le_add_left J₀ j) (hρ.id_le _)) p hp
    have h3 : ∀ ε > 0, ∃ η > 0, ∀ j, ∀ p ∈ K, ∀ q ∈ K,
        dist p q < η → |F_sh j p - F_sh j q| < ε := fun ε hε ↦ by
      obtain ⟨η, hη_pos, hη⟩ := heqF ε hε
      exact ⟨η, hη_pos, fun j p hp q hq hpq ↦
        hη _ (le_trans (Nat.le_add_left J₀ j) (hρ.id_le _)) p hp q hq hpq⟩
    obtain ⟨σ₀, g, hσ₀_mono, hg_cont, hg_unif⟩ :=
      exists_tendstoUniformlyOn_subseq_box hc_le_d hδ_lt_R.le hCmax_pos.le h1 h2 h3
    refine ⟨fun j ↦ σ₀ j + J₀, g, ?_, hg_cont, hg_unif⟩
    exact strictMono_nat_of_lt_succ fun j ↦ by linarith [hσ₀_mono (Nat.lt_succ_self j)]
  obtain ⟨σ₁, g₁, hσ₁, hg₁_c, hg₁_u⟩ := hshift_eq
    (fun j hj ↦ (hcont j hj).1) (fun j hj p hp ↦ (hbd j hj p hp).2.2.1)
    (fun ε hε ↦ let ⟨η, hηp, h⟩ := heq ε hε
      ⟨η, hηp, fun j hj p hp q hq hpq ↦ (h j hj p hp q hq hpq).1⟩)
    id strictMono_id
  obtain ⟨σ₂, g₂, hσ₂, hg₂_c, hg₂_u⟩ := hshift_eq
    (fun j hj ↦ (hcont j hj).2.1) (fun j hj p hp ↦ (hbd j hj p hp).2.2.2.1)
    (fun ε hε ↦ let ⟨η, hηp, h⟩ := heq ε hε
      ⟨η, hηp, fun j hj p hp q hq hpq ↦ (h j hj p hp q hq hpq).2.1⟩)
    σ₁ hσ₁
  let ψ₂ := σ₁ ∘ σ₂
  have hψ₂ : StrictMono ψ₂ := hσ₁.comp hσ₂
  obtain ⟨σ₃, g_t, hσ₃, hgt_c, hgt_u⟩ := hshift_eq
    (fun j hj ↦ (hcont j hj).2.2.1) (fun j hj p hp ↦ (hbd j hj p hp).2.2.2.2.1)
    (fun ε hε ↦ let ⟨η, hηp, h⟩ := heq ε hε
      ⟨η, hηp, fun j hj p hp q hq hpq ↦ (h j hj p hp q hq hpq).2.2.1⟩)
    ψ₂ hψ₂
  let ψ₃ := ψ₂ ∘ σ₃
  have hψ₃ : StrictMono ψ₃ := hψ₂.comp hσ₃
  obtain ⟨σ₄, g_xt, hσ₄, hgxt_c, hgxt_u⟩ := hshift_eq
    (fun j hj ↦ (hcont j hj).2.2.2.1) (fun j hj p hp ↦ (hbd j hj p hp).2.2.2.2.2.1)
    (fun ε hε ↦ let ⟨η, hηp, h⟩ := heq ε hε
      ⟨η, hηp, fun j hj p hp q hq hpq ↦ (h j hj p hp q hq hpq).2.2.2.1⟩)
    ψ₃ hψ₃
  let ψ₄ := ψ₃ ∘ σ₄
  have hψ₄ : StrictMono ψ₄ := hψ₃.comp hσ₄
  obtain ⟨σ₅, g_xxt, hσ₅, hgxxt_c, hgxxt_u⟩ := hshift_eq
    (fun j hj ↦ (hcont j hj).2.2.2.2) (fun j hj p hp ↦ (hbd j hj p hp).2.2.2.2.2.2)
    (fun ε hε ↦ let ⟨η, hηp, h⟩ := heq ε hε
      ⟨η, hηp, fun j hj p hp q hq hpq ↦ (h j hj p hp q hq hpq).2.2.2.2⟩)
    ψ₄ hψ₄
  let ψ := ψ₄ ∘ σ₅
  have hψ : StrictMono ψ := hψ₄.comp hσ₅
  have hU0_u : TendstoUniformlyOn (fun j (p : ℝ × ℝ) ↦ uStar (ψ j) p.1 p.2) (uncurry uInf)
      atTop K :=
    fun u hu ↦ hψ.tendsto_atTop.eventually ((huStar_unif.mono hK_sub_big) u hu)
  have hU1_u : TendstoUniformlyOn (fun j ↦ U1 (ψ j)) g₁ atTop K :=
    fun u hu ↦ (hσ₂.comp (hσ₃.comp (hσ₄.comp hσ₅))).tendsto_atTop.eventually (hg₁_u u hu)
  have hU2_u : TendstoUniformlyOn (fun j ↦ U2 (ψ j)) g₂ atTop K :=
    fun u hu ↦ (hσ₃.comp (hσ₄.comp hσ₅)).tendsto_atTop.eventually (hg₂_u u hu)
  have hUt_u : TendstoUniformlyOn (fun j ↦ Ut (ψ j)) g_t atTop K :=
    fun u hu ↦ (hσ₄.comp hσ₅).tendsto_atTop.eventually (hgt_u u hu)
  have hUtx_u : TendstoUniformlyOn (fun j ↦ Utx (ψ j)) g_xt atTop K :=
    fun u hu ↦ hσ₅.tendsto_atTop.eventually (hgxt_u u hu)
  have hUtxx_u : TendstoUniformlyOn (fun j ↦ Utxx (ψ j)) g_xxt atTop K := hgxxt_u
  have hψ_smooth : ∃ J₁ : ℕ, ∀ j ≥ J₁, ∀ p : ℝ × ℝ, p.2 ∈ Icc δ R →
      ContDiffAt ℝ ∞ (uncurry (uStar (ψ j))) p ∧
      rescaledTime flow seq (φ (ψ j)) p.2 ∈ Ioo 0 T := by
    refine ⟨max J₀ J_T, fun j hj p hp ↦ ?_⟩
    have hj_T : J_T ≤ φ (ψ j) :=
      le_trans (le_of_max_le_right hj) ((hφ_mono.comp hψ).id_le j)
    have hp_big := (hK_sub_big (Set.mk_mem_prod ⟨hc_le_d, le_rfl⟩ hp)).2
    have hτ_ioo := hJ_T (φ (ψ j)) hj_T p.2 hp_big
    have ht_ioo : rescaledTime flow seq (φ (ψ j)) p.2 ∈ Ioo 0 T :=
      ⟨hτ_ioo.1, lt_trans hτ_ioo.2 (seq.T_j_lt_T (φ (ψ j)))⟩
    have hmem_T := (rescaledTime_mem_Ioo_T_iff flow seq (φ (ψ j)) p.2).mp ht_ioo
    exact ⟨(uStar_smoothOn flow seq θStar (φ (ψ j))).contDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ p.1, hmem_T⟩), ht_ioo⟩
  obtain ⟨J₁, hJ₁⟩ := hψ_smooth
  have hschwarz1 : ∀ j ≥ J₁, ∀ p ∈ K,
      Utx (ψ j) p = deriv (fun y ↦ Ut (ψ j) (y, p.2)) p.1 := fun j hj p hp ↦
    deriv_time_deriv_space_eq ((hJ₁ j hj p hp.2).1.of_le (by simp))
  have hschwarz2 : ∀ j ≥ J₁, ∀ p ∈ K,
      Utxx (ψ j) p = deriv (fun y ↦ Utx (ψ j) (y, p.2)) p.1 := fun j hj p hp ↦ by
    have h1 : ∀ y : ℝ, Utx (ψ j) (y, p.2) = deriv (fun w ↦ Ut (ψ j) (w, p.2)) y := fun y ↦
      deriv_time_deriv_space_eq ((hJ₁ j hj (y, p.2) hp.2).1.of_le (by simp))
    have hev : (fun y ↦ Utx (ψ j) (y, p.2)) = fun y ↦ deriv (fun w ↦ Ut (ψ j) (w, p.2)) y :=
      funext h1
    rw [hev]
    have h2 := deriv_time_iteratedDeriv_space_eq (u := uStar (ψ j)) (x := p.1) (t := p.2) 2
      fun y ↦ (hJ₁ j hj (y, p.2) hp.2).1
    simpa only [Utxx, Ut, iteratedDeriv_succ, iteratedDeriv_zero] using h2
  have hd_u_x : ∀ τ ∈ Ioo δ R, ∀ ξ ∈ Ioo c d,
      HasDerivAt (fun r ↦ uInf r τ) (g₁ (ξ, τ)) ξ := fun τ hτ ξ hξ ↦ by
    have h_unif : TendstoUniformlyOn (fun j r ↦ U1 (ψ j) (r, τ))
        (fun r ↦ g₁ (r, τ)) atTop (Ioo c d) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hU1_u ε hε)
      exact eventually_atTop.mpr ⟨N, fun j hj r hr ↦
        hN j hj (r, τ) (Set.mk_mem_prod (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self hτ))⟩
    have h_deriv : ∀ᶠ j in atTop, ∀ r ∈ Ioo c d,
        HasDerivAt (fun x ↦ uStar (ψ j) x τ) (U1 (ψ j) (r, τ)) r := by
      refine eventually_atTop.mpr ⟨J₁, fun j hj r _ ↦ ?_⟩
      exact ((contDiffAt_space (hJ₁ j hj (r, τ) (Ioo_subset_Icc_self hτ)).1).differentiableAt
        (by simp)).hasDerivAt
    have h_pt : ∀ r ∈ Ioo c d,
        Tendsto (fun j ↦ uStar (ψ j) r τ) atTop (𝓝 (uInf r τ)) := fun r hr ↦
      hU0_u.tendsto_at (Set.mk_mem_prod (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self hτ))
    exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo h_unif h_deriv h_pt hξ
  have hd_g1_x : ∀ τ ∈ Ioo δ R, ∀ ξ ∈ Ioo c d,
      HasDerivAt (fun r ↦ g₁ (r, τ)) (g₂ (ξ, τ)) ξ := fun τ hτ ξ hξ ↦ by
    have h_unif : TendstoUniformlyOn (fun j r ↦ U2 (ψ j) (r, τ))
        (fun r ↦ g₂ (r, τ)) atTop (Ioo c d) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hU2_u ε hε)
      exact eventually_atTop.mpr ⟨N, fun j hj r hr ↦
        hN j hj (r, τ) (Set.mk_mem_prod (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self hτ))⟩
    have h_deriv : ∀ᶠ j in atTop, ∀ r ∈ Ioo c d,
        HasDerivAt (fun x ↦ U1 (ψ j) (x, τ)) (U2 (ψ j) (r, τ)) r := by
      refine eventually_atTop.mpr ⟨J₁, fun j hj r _ ↦ ?_⟩
      have hU1_cd := contDiffAt_deriv_space (k := 1)
        ((hJ₁ j hj (r, τ) (Ioo_subset_Icc_self hτ)).1.of_le (by simp))
      exact ((contDiffAt_space hU1_cd).differentiableAt (by simp)).hasDerivAt
    have h_pt : ∀ r ∈ Ioo c d,
        Tendsto (fun j ↦ U1 (ψ j) (r, τ)) atTop (𝓝 (g₁ (r, τ))) := fun r hr ↦
      hU1_u.tendsto_at (Set.mk_mem_prod (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self hτ))
    exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo h_unif h_deriv h_pt hξ
  have hd_u_t : ∀ ξ ∈ Ioo c d, ∀ τ ∈ Ioo δ R,
      HasDerivAt (uInf ξ) (g_t (ξ, τ)) τ := fun ξ hξ τ hτ ↦ by
    have h_unif : TendstoUniformlyOn (fun j s ↦ Ut (ψ j) (ξ, s))
        (fun s ↦ g_t (ξ, s)) atTop (Ioo δ R) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hUt_u ε hε)
      exact eventually_atTop.mpr ⟨N, fun j hj s hs ↦
        hN j hj (ξ, s) (Set.mk_mem_prod (Ioo_subset_Icc_self hξ) (Ioo_subset_Icc_self hs))⟩
    have h_deriv : ∀ᶠ j in atTop, ∀ s ∈ Ioo δ R,
        HasDerivAt (uStar (ψ j) ξ) (Ut (ψ j) (ξ, s)) s := by
      refine eventually_atTop.mpr ⟨J₁, fun j hj s hs ↦ ?_⟩
      exact ((contDiffAt_time (hJ₁ j hj (ξ, s) (Ioo_subset_Icc_self hs)).1).differentiableAt
        (by simp)).hasDerivAt
    have h_pt : ∀ s ∈ Ioo δ R,
        Tendsto (fun j ↦ uStar (ψ j) ξ s) atTop (𝓝 (uInf ξ s)) := fun s hs ↦
      hU0_u.tendsto_at (Set.mk_mem_prod (Ioo_subset_Icc_self hξ) (Ioo_subset_Icc_self hs))
    exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo h_unif h_deriv h_pt hτ
  have hd_g2_t : ∀ ξ ∈ Ioo c d, ∀ τ ∈ Ioo δ R,
      HasDerivAt (fun s ↦ g₂ (ξ, s)) (g_xxt (ξ, τ)) τ := fun ξ hξ τ hτ ↦ by
    have h_unif : TendstoUniformlyOn (fun j s ↦ Utxx (ψ j) (ξ, s))
        (fun s ↦ g_xxt (ξ, s)) atTop (Ioo δ R) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hUtxx_u ε hε)
      exact eventually_atTop.mpr ⟨N, fun j hj s hs ↦
        hN j hj (ξ, s) (Set.mk_mem_prod (Ioo_subset_Icc_self hξ) (Ioo_subset_Icc_self hs))⟩
    have h_deriv : ∀ᶠ j in atTop, ∀ s ∈ Ioo δ R,
        HasDerivAt (fun t ↦ U2 (ψ j) (ξ, t)) (Utxx (ψ j) (ξ, s)) s := by
      refine eventually_atTop.mpr ⟨J₁, fun j hj s hs ↦ ?_⟩
      have h1 := contDiffAt_deriv_space (k := 2)
        ((hJ₁ j hj (ξ, s) (Ioo_subset_Icc_self hs)).1.of_le (by simp))
      have h2 := contDiffAt_deriv_space (k := 1) h1
      exact ((contDiffAt_time h2).differentiableAt (by simp)).hasDerivAt
    have h_pt : ∀ s ∈ Ioo δ R,
        Tendsto (fun j ↦ U2 (ψ j) (ξ, s)) atTop (𝓝 (g₂ (ξ, s))) := fun s hs ↦
      hU2_u.tendsto_at (Set.mk_mem_prod (Ioo_subset_Icc_self hξ) (Ioo_subset_Icc_self hs))
    exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo h_unif h_deriv h_pt hτ
  have hd_gt_x : ∀ τ ∈ Ioo δ R, ∀ ξ ∈ Ioo c d,
      HasDerivAt (fun r ↦ g_t (r, τ)) (g_xt (ξ, τ)) ξ := fun τ hτ ξ hξ ↦ by
    have h_unif : TendstoUniformlyOn (fun j r ↦ Utx (ψ j) (r, τ))
        (fun r ↦ g_xt (r, τ)) atTop (Ioo c d) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hUtx_u ε hε)
      exact eventually_atTop.mpr ⟨N, fun j hj r hr ↦
        hN j hj (r, τ) (Set.mk_mem_prod (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self hτ))⟩
    have h_deriv : ∀ᶠ j in atTop, ∀ r ∈ Ioo c d,
        HasDerivAt (fun x ↦ Ut (ψ j) (x, τ)) (Utx (ψ j) (r, τ)) r := by
      refine eventually_atTop.mpr ⟨J₁, fun j hj r hr ↦ ?_⟩
      have hUt_cd := contDiffAt_deriv_time (k := 1)
        ((hJ₁ j hj (r, τ) (Ioo_subset_Icc_self hτ)).1.of_le (by simp))
      have hd := ((contDiffAt_space hUt_cd).differentiableAt (by simp)).hasDerivAt
      rwa [← hschwarz1 j hj (r, τ)
        (Set.mk_mem_prod (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self hτ))] at hd
    have h_pt : ∀ r ∈ Ioo c d,
        Tendsto (fun j ↦ Ut (ψ j) (r, τ)) atTop (𝓝 (g_t (r, τ))) := fun r hr ↦
      hUt_u.tendsto_at (Set.mk_mem_prod (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self hτ))
    exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo h_unif h_deriv h_pt hξ
  have hd_gxt_x : ∀ τ ∈ Ioo δ R, ∀ ξ ∈ Ioo c d,
      HasDerivAt (fun r ↦ g_xt (r, τ)) (g_xxt (ξ, τ)) ξ := fun τ hτ ξ hξ ↦ by
    have h_unif : TendstoUniformlyOn (fun j r ↦ Utxx (ψ j) (r, τ))
        (fun r ↦ g_xxt (r, τ)) atTop (Ioo c d) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hUtxx_u ε hε)
      exact eventually_atTop.mpr ⟨N, fun j hj r hr ↦
        hN j hj (r, τ) (Set.mk_mem_prod (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self hτ))⟩
    have h_deriv : ∀ᶠ j in atTop, ∀ r ∈ Ioo c d,
        HasDerivAt (fun x ↦ Utx (ψ j) (x, τ)) (Utxx (ψ j) (r, τ)) r := by
      refine eventually_atTop.mpr ⟨J₁, fun j hj r hr ↦ ?_⟩
      have h1 := contDiffAt_deriv_space (k := 2)
        ((hJ₁ j hj (r, τ) (Ioo_subset_Icc_self hτ)).1.of_le (by simp))
      have hUtx_cd := contDiffAt_deriv_time (k := 1) h1
      have hd := ((contDiffAt_space hUtx_cd).differentiableAt (by simp)).hasDerivAt
      rwa [← hschwarz2 j hj (r, τ)
        (Set.mk_mem_prod (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self hτ))] at hd
    have h_pt : ∀ r ∈ Ioo c d,
        Tendsto (fun j ↦ Utx (ψ j) (r, τ)) atTop (𝓝 (g_xt (r, τ))) := fun r hr ↦
      hUtx_u.tendsto_at (Set.mk_mem_prod (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self hτ))
    exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo h_unif h_deriv h_pt hξ
  have hlimit_pde : ∀ ξ ∈ Ioo c d, ∀ τ ∈ Ioo δ R,
      g_t (ξ, τ) = (α / a.φ (θStar + ξ)) * (uInf ξ τ) ^ flow.p * (g₂ (ξ, τ) + uInf ξ τ) := by
    intro ξ hξ τ hτ
    have hp_mem : (ξ, τ) ∈ K := ⟨Ioo_subset_Icc_self hξ, Ioo_subset_Icc_self hτ⟩
    have hlim_lhs : Tendsto (fun j ↦ Ut (ψ j) (ξ, τ)) atTop (𝓝 (g_t (ξ, τ))) :=
      hUt_u.tendsto_at hp_mem
    have hlim_u : Tendsto (fun j ↦ uStar (ψ j) ξ τ) atTop (𝓝 (uInf ξ τ)) :=
      hU0_u.tendsto_at hp_mem
    have hlim_u2 : Tendsto (fun j ↦ U2 (ψ j) (ξ, τ)) atTop (𝓝 (g₂ (ξ, τ))) :=
      hU2_u.tendsto_at hp_mem
    have hlim_η : Tendsto (fun j ↦ rescaledNonlocal flow seq (φ (ψ j)) τ) atTop (𝓝 0) := by
      have hτ_big : τ ∈ Icc (-R_big) R_big := (hK_sub_big hp_mem).2
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hη_lim ε hε
      refine ⟨max N J_T, fun j hj ↦ ?_⟩
      have hj_N : N ≤ φ (ψ j) := le_trans (le_of_max_le_left hj) ((hφ_mono.comp hψ).id_le j)
      have hj_T : J_T ≤ φ (ψ j) := le_trans (le_of_max_le_right hj) ((hφ_mono.comp hψ).id_le j)
      have hsub : Icc (-R_big) R_big ⊆
          Ioo (-(seq.q_j (φ (ψ j))) ^ flow.p * seq.t_j (φ (ψ j)))
            ((seq.q_j (φ (ψ j))) ^ flow.p * (T - seq.t_j (φ (ψ j)))) := fun s hs ↦
        (rescaledTime_mem_Ioo_T_iff flow seq (φ (ψ j)) s).mp
          ⟨(hJ_T (φ (ψ j)) hj_T s hs).1,
            lt_trans (hJ_T (φ (ψ j)) hj_T s hs).2 (seq.T_j_lt_T (φ (ψ j)))⟩
      have hcont_η : ContinuousOn (fun s ↦ |rescaledNonlocal flow seq (φ (ψ j)) s|)
          (Icc (-R_big) R_big) :=
        ((contDiffOn_rescaledNonlocal flow seq (φ (ψ j))).continuousOn.mono hsub).abs
      have hbdd : BddAbove ((fun s ↦ |rescaledNonlocal flow seq (φ (ψ j)) s|) ''
          Icc (-R_big) R_big) :=
        (isCompact_Icc.image_of_continuousOn hcont_η).bddAbove
      have hsup := hN (φ (ψ j)) hj_N
      rw [Real.dist_eq, sub_zero] at hsup ⊢
      exact (le_csSup hbdd ⟨τ, hτ_big, rfl⟩).trans_lt (lt_of_le_of_lt (le_abs_self _) hsup)
    have hrhs_lim : Tendsto (fun j ↦ (α / a.φ (θStar + ξ)) * (uStar (ψ j) ξ τ) ^ flow.p *
        (U2 (ψ j) (ξ, τ) + uStar (ψ j) ξ τ - rescaledNonlocal flow seq (φ (ψ j)) τ))
        atTop (𝓝 ((α / a.φ (θStar + ξ)) * (uInf ξ τ) ^ flow.p *
          (g₂ (ξ, τ) + uInf ξ τ - 0))) := by
      have hp_nn : 0 ≤ flow.p := by linarith [flow.two_le_p]
      have hrpow : Tendsto (fun j ↦ (uStar (ψ j) ξ τ) ^ flow.p) atTop
          (𝓝 ((uInf ξ τ) ^ flow.p)) :=
        ((Real.continuous_rpow_const hp_nn).tendsto (uInf ξ τ)).comp hlim_u
      exact (tendsto_const_nhds.mul hrpow).mul ((hlim_u2.add hlim_u).sub hlim_η)
    have hev_eq : (fun j ↦ Ut (ψ j) (ξ, τ)) =ᶠ[atTop]
        fun j ↦ (α / a.φ (θStar + ξ)) * (uStar (ψ j) ξ τ) ^ flow.p *
          (U2 (ψ j) (ξ, τ) + uStar (ψ j) ξ τ - rescaledNonlocal flow seq (φ (ψ j)) τ) :=
      eventually_atTop.mpr ⟨J₁, fun j hj ↦
        deriv_uStar_eq flow seq θStar (hJ₁ j hj (ξ, τ) (Ioo_subset_Icc_self hτ)).2⟩
    have heq := tendsto_nhds_unique (hlim_lhs.congr' hev_eq) hrhs_lim
    simpa only [sub_zero] using heq
  let w : ℝ → ℝ → ℝ := fun τ ξ ↦ g_t (ξ, τ)
  have hw_cont : ContinuousOn (uncurry w) (Ioo δ R ×ˢ Ioo c d) :=
    (hgt_c.comp continuous_swap).continuousOn
  have hw_nonneg : ∀ τ ∈ Ioo δ R, ∀ ξ ∈ Ioo c d, 0 ≤ w τ ξ := fun τ hτ ξ hξ ↦ by
    have hslope := (hasDerivAt_iff_tendsto_slope.mp (hd_u_t ξ hξ τ hτ)).mono_left
      (nhdsWithin_mono τ (s := Ioi τ) (t := {τ}ᶜ) fun _ (hs : τ < _) ↦ ne_of_gt hs)
    refine ge_of_tendsto hslope (eventually_nhdsWithin_of_forall fun s (hs : τ < s) ↦ ?_)
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hu_mono ξ τ s hs)) (sub_pos.mpr hs).le
  have hw_c2 : ∀ τ ∈ Ioo δ R, ∀ ξ ∈ Ioo c d, ContDiffAt ℝ 2 (w τ) ξ := fun τ hτ ξ hξ ↦
    contDiffAt_two_of_hasDerivAt (Ioo_mem_nhds hξ.1 hξ.2) (hd_gt_x τ hτ) (hd_gxt_x τ hτ)
      (hgxxt_c.comp (continuous_id.prodMk continuous_const)).continuousOn
  have hw_dx : ∀ τ ∈ Ioo δ R, ∀ ξ ∈ Ioo c d, deriv (w τ) ξ = g_xt (ξ, τ) :=
    fun τ hτ ξ hξ ↦ (hd_gt_x τ hτ ξ hξ).deriv
  have hw_dxx : ∀ τ ∈ Ioo δ R, ∀ ξ ∈ Ioo c d, deriv (deriv (w τ)) ξ = g_xxt (ξ, τ) :=
    fun τ hτ ξ hξ ↦ by
      have hev : deriv (w τ) =ᶠ[𝓝 ξ] fun r ↦ g_xt (r, τ) :=
        Filter.eventually_of_mem (Ioo_mem_nhds hξ.1 hξ.2) fun r hr ↦ hw_dx τ hτ r hr
      rw [hev.deriv_eq]
      exact (hd_gxt_x τ hτ ξ hξ).deriv
  obtain ⟨a_min, a_max, _, _, ha_min, ha_le, _, _, hb_all⟩ :=
    phi_coeff_translate_bounds a flow.hm flow.hα_pos
  have hu_box_pos : ∀ τ ∈ Ioo δ R, ∀ ξ ∈ Ioo c d, c_min ≤ uInf ξ τ := fun τ hτ ξ hξ ↦
    hu_lower ξ ⟨by linarith [hξ.1, hr_in], by linarith [hξ.2, hr_in]⟩
      τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hg2_bd : ∀ τ ∈ Ioo δ R, ∀ ξ ∈ Ioo c d, |g₂ (ξ, τ)| ≤ C_max := fun τ hτ ξ hξ ↦ by
    have hmem : (ξ, τ) ∈ K := ⟨Ioo_subset_Icc_self hξ, Ioo_subset_Icc_self hτ⟩
    exact le_of_tendsto (hU2_u.tendsto_at hmem).norm
      (eventually_atTop.mpr ⟨J₀, fun j hj ↦
        (hbd (ψ j) (le_trans hj (hψ.id_le j)) (ξ, τ) hmem).2.2.2.1⟩)
  let a_coeff : ℝ → ℝ → ℝ := fun τ ξ ↦ (α / a.φ (θStar + ξ)) * (uInf ξ τ) ^ flow.p
  let b_coeff : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let c_coeff : ℝ → ℝ → ℝ := fun τ ξ ↦
    (α / a.φ (θStar + ξ)) *
      (flow.p * (uInf ξ τ) ^ (flow.p - 1) * (g₂ (ξ, τ) + uInf ξ τ) + (uInf ξ τ) ^ flow.p)
  have hw_dt_has : ∀ τ ∈ Ioo δ R, ∀ ξ ∈ Ioo c d,
      HasDerivAt (fun s ↦ w s ξ) (a_coeff τ ξ * g_xxt (ξ, τ) + c_coeff τ ξ * w τ ξ) τ :=
    fun τ hτ ξ hξ ↦ by
      have hu_ne : uInf ξ τ ≠ 0 := (hc_min_pos.trans_le (hu_box_pos τ hτ ξ hξ)).ne'
      have h_pow : HasDerivAt (fun s ↦ (uInf ξ s) ^ flow.p)
          (flow.p * (uInf ξ τ) ^ (flow.p - 1) * g_t (ξ, τ)) τ :=
        (Real.hasDerivAt_rpow_const (p := flow.p) (Or.inl hu_ne)).comp τ (hd_u_t ξ hξ τ hτ)
      have h_lhs : HasDerivAt (fun s ↦ (α / a.φ (θStar + ξ)) * (uInf ξ s) ^ flow.p)
          ((α / a.φ (θStar + ξ)) * (flow.p * (uInf ξ τ) ^ (flow.p - 1) * g_t (ξ, τ))) τ :=
        h_pow.const_mul _
      have h_rhs : HasDerivAt (fun s ↦ g₂ (ξ, s) + uInf ξ s) (g_xxt (ξ, τ) + g_t (ξ, τ)) τ :=
        (hd_g2_t ξ hξ τ hτ).add (hd_u_t ξ hξ τ hτ)
      have h_prod : HasDerivAt
          (fun s ↦ (α / a.φ (θStar + ξ)) * (uInf ξ s) ^ flow.p * (g₂ (ξ, s) + uInf ξ s))
          (a_coeff τ ξ * g_xxt (ξ, τ) + c_coeff τ ξ * w τ ξ) τ :=
        (h_lhs.mul h_rhs).congr_deriv (by dsimp only [a_coeff, c_coeff, w]; ring)
      exact h_prod.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hτ.1 hτ.2) fun s hs ↦ hlimit_pde ξ hξ s hs)
  have hw_dt : ∀ τ ∈ Ioo δ R, ∀ ξ ∈ Ioo c d, DifferentiableAt ℝ (fun s ↦ w s ξ) τ :=
    fun τ hτ ξ hξ ↦ (hw_dt_has τ hτ ξ hξ).differentiableAt
  have hw_dt_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ w s p.2) p.1) (Ioo δ R ×ˢ Ioo c d) := by
    have hp_nn : 0 ≤ flow.p := by linarith [flow.two_le_p]
    have hp1_nn : 0 ≤ flow.p - 1 := by linarith [flow.two_le_p]
    have hcont_rhs : Continuous (fun p : ℝ × ℝ ↦
        a_coeff p.1 p.2 * g_xxt (p.2, p.1) + c_coeff p.1 p.2 * w p.1 p.2) := by
      have hb_c : Continuous (fun p : ℝ × ℝ ↦ α / a.φ (θStar + p.2)) :=
        continuous_const.div (a.φ_smooth.continuous.comp (continuous_const.add continuous_snd))
          fun p ↦ (a.φ_pos _).ne'
      have hu_c : Continuous (fun p : ℝ × ℝ ↦ uInf p.2 p.1) := hu_cont.comp continuous_swap
      have hup_c : Continuous (fun p : ℝ × ℝ ↦ (uInf p.2 p.1) ^ flow.p) :=
        hu_c.rpow_const fun _ ↦ Or.inr hp_nn
      have hup1_c : Continuous (fun p : ℝ × ℝ ↦ (uInf p.2 p.1) ^ (flow.p - 1)) :=
        hu_c.rpow_const fun _ ↦ Or.inr hp1_nn
      have ha_c : Continuous (fun p : ℝ × ℝ ↦ a_coeff p.1 p.2) := hb_c.mul hup_c
      have hc_c : Continuous (fun p : ℝ × ℝ ↦ c_coeff p.1 p.2) :=
        hb_c.mul (((continuous_const.mul hup1_c).mul
          ((hg₂_c.comp continuous_swap).add hu_c)).add hup_c)
      exact (ha_c.mul (hgxxt_c.comp continuous_swap)).add (hc_c.mul (hgt_c.comp continuous_swap))
    exact hcont_rhs.continuousOn.congr fun p hp ↦ (hw_dt_has p.1 hp.1 p.2 hp.2).deriv
  have hw_dx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (w p.1) p.2) (Ioo δ R ×ˢ Ioo c d) :=
    (hgxt_c.comp continuous_swap).continuousOn.congr fun p hp ↦ hw_dx p.1 hp.1 p.2 hp.2
  have ha_bd : ∀ τ ∈ Ioo δ R, ∀ ξ ∈ Ioo c d,
      a_min * c_min ^ flow.p ≤ a_coeff τ ξ ∧ a_coeff τ ξ ≤ a_max := fun τ hτ ξ hξ ↦ by
    have hb := (hb_all θStar ξ).2
    have hp_nn : 0 ≤ flow.p := by linarith [flow.two_le_p]
    have hu_lo : c_min ^ flow.p ≤ (uInf ξ τ) ^ flow.p :=
      Real.rpow_le_rpow hc_min_pos.le (hu_box_pos τ hτ ξ hξ) hp_nn
    have hu_hi : (uInf ξ τ) ^ flow.p ≤ 1 := by
      simpa using Real.rpow_le_rpow (hu_bounds ξ τ).1 (hu_bounds ξ τ).2 hp_nn
    refine ⟨mul_le_mul hb.1 hu_lo (Real.rpow_nonneg hc_min_pos.le _)
      (ha_min.trans_le hb.1).le, ?_⟩
    simpa using mul_le_mul hb.2.1 hu_hi (Real.rpow_nonneg (hu_bounds ξ τ).1 _)
      (ha_min.le.trans ha_le)
  have hC_coeff_nn : 0 ≤ a_max * (flow.p * (C_max + 1) + 1) := by
    have hp_pos : 0 < flow.p := by linarith [flow.two_le_p]
    have ha_max_pos : 0 < a_max := ha_min.trans_le ha_le
    positivity
  have hc_bd : ∀ τ ∈ Ioo δ R, ∀ ξ ∈ Ioo c d,
      -(a_max * (flow.p * (C_max + 1) + 1)) ≤ c_coeff τ ξ ∧
        c_coeff τ ξ ≤ a_max * (flow.p * (C_max + 1) + 1) := fun τ hτ ξ hξ ↦ by
    have hb := (hb_all θStar ξ).2
    have hp_nn : 0 ≤ flow.p := by linarith [flow.two_le_p]
    have hp1_nn : 0 ≤ flow.p - 1 := by linarith [flow.two_le_p]
    have hb_pos : 0 < α / a.φ (θStar + ξ) := ha_min.trans_le hb.1
    have hup_le : (uInf ξ τ) ^ flow.p ≤ 1 := by
      simpa using Real.rpow_le_rpow (hu_bounds ξ τ).1 (hu_bounds ξ τ).2 hp_nn
    have hup1_le : (uInf ξ τ) ^ (flow.p - 1) ≤ 1 := by
      simpa using Real.rpow_le_rpow (hu_bounds ξ τ).1 (hu_bounds ξ τ).2 hp1_nn
    have hsum_bd : |g₂ (ξ, τ) + uInf ξ τ| ≤ C_max + 1 := by
      calc |g₂ (ξ, τ) + uInf ξ τ| ≤ |g₂ (ξ, τ)| + |uInf ξ τ| := abs_add_le _ _
        _ ≤ C_max + 1 := add_le_add (hg2_bd τ hτ ξ hξ)
            (abs_le.mpr ⟨by linarith [(hu_bounds ξ τ).1], (hu_bounds ξ τ).2⟩)
    have hinner_bd : |flow.p * (uInf ξ τ) ^ (flow.p - 1) * (g₂ (ξ, τ) + uInf ξ τ) +
        (uInf ξ τ) ^ flow.p| ≤ flow.p * (C_max + 1) + 1 := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_nonneg hp_nn,
          abs_of_nonneg (Real.rpow_nonneg (hu_bounds ξ τ).1 _)]
        exact (mul_le_mul_of_nonneg_left hsum_bd
          (mul_nonneg hp_nn (Real.rpow_nonneg (hu_bounds ξ τ).1 _))).trans
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp_nn hup1_le)
            (add_nonneg hCmax_pos.le zero_le_one))
      · rw [abs_of_nonneg (Real.rpow_nonneg (hu_bounds ξ τ).1 _)]
        exact hup_le
    refine abs_le.mp ?_
    dsimp only [c_coeff]
    rw [abs_mul, abs_of_pos hb_pos]
    exact mul_le_mul hb.2.1 hinner_bd (abs_nonneg _) (ha_min.le.trans ha_le)
  have hpde : ∀ τ ∈ Ioo δ R, ∀ ξ ∈ Ioo c d,
      a_coeff τ ξ * deriv (deriv (w τ)) ξ + b_coeff τ ξ * deriv (w τ) ξ +
        c_coeff τ ξ * w τ ξ ≤ deriv (fun s ↦ w s ξ) τ := fun τ hτ ξ hξ ↦ by
    rw [hw_dxx τ hτ ξ hξ, (hw_dt_has τ hτ ξ hξ).deriv]
    dsimp only [b_coeff]
    linarith
  set s₁ : ℝ := (R₀ + R) / 2
  have hs₁ : s₁ ∈ Ioo δ R := ⟨by dsimp [s₁]; linarith, by dsimp [s₁]; linarith⟩
  have hx₁ : (0 : ℝ) ∈ Ioo c d := ⟨hc0, h0d⟩
  have hw_zero : w s₁ 0 = 0 := by
    have hev_one : uInf 0 =ᶠ[𝓝 s₁] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds (hδ.trans hs₁.1)) fun s hs ↦ hu_origin s hs.le
    have hd_zero := (hasDerivAt_const s₁ (1 : ℝ)).congr_of_eventuallyEq hev_one
    exact (hd_u_t 0 hx₁ s₁ hs₁).unique hd_zero
  have hvanish := PDE.eq_zero_of_nonneg_supersol_Ioo (hc0.trans h0d)
    (mul_pos ha_min (Real.rpow_pos_of_pos hc_min_pos _)) le_rfl hC_coeff_nn
    hw_cont hw_nonneg hw_c2 hw_dt hw_dt_cont hw_dx_cont ha_bd (fun _ _ _ _ ↦ by simp [b_coeff])
    hc_bd hpde hs₁ hx₁ hw_zero
  refine ⟨fun τ hτ ξ hξ ↦ ?_, g₁, g₂, fun ξ hξ τ hτ ↦ ?_⟩
  · have hτ_R : τ ∈ Ioo δ R := ⟨hτ.1, hτ.2.trans hR⟩
    have hτ_s₁ : τ ∈ Ioo δ s₁ := ⟨hτ.1, hτ.2.trans (by dsimp [s₁]; linarith)⟩
    rw [(hd_u_t ξ hξ τ hτ_R).deriv]
    exact hvanish τ hτ_s₁ ξ hξ
  · have hτ_R : τ ∈ Ioo δ R := ⟨hτ.1, hτ.2.trans hR⟩
    have hτ_s₁ : τ ∈ Ioo δ s₁ := ⟨hτ.1, hτ.2.trans (by dsimp [s₁]; linarith)⟩
    refine ⟨hd_u_x τ hτ_R ξ hξ, hd_g1_x τ hτ_R ξ hξ, ?_⟩
    rw [← hlimit_pde ξ hξ τ hτ_R]
    exact hvanish τ hτ_s₁ ξ hξ

end Papers.arxiv_2610_35064

end
