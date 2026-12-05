module

/- Source paper attribution (adapted work):
Title: Pure-swirl loss of boundedness under $L^1_tL^2_x$ forcing: exact mixed-norm ranges
Authors: Hugo Beirão da Veiga, Jiaqi Yang
Source: arXiv:2608.11553 (August 2026), https://arxiv.org/abs/2608.11553
Copyright: Copyright (c) 2026 Hugo Beirão da Veiga, Jiaqi Yang
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2608_11553.WeakSolution

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Weak--Strong Energy Identity via Smooth Temporal Cutoffs

Smooth temporal cutoff test fields $\varphi_\varepsilon(x, s) = \chi_\varepsilon(s) v(x, s)$,
passage to the limit $\varepsilon \downarrow 0$ in the Leray--Hopf weak formulation, and
derivation of the exact weak--strong energy identity on $(0, t)$ for every $0 < t < T$
(`prop:extension`).

## Main declarations

* `cutoffFn`, `cutoffSwirlTestField`, `cutoffSwirlTestField_isAdmissible`: smooth temporal cutoff
  $\chi_\varepsilon(s) v(x, s)$ as an admissible space-time test field on $[0, T]$.
* `swirlVelExt_weak_strong_identity`: exact weak--strong energy identity on $(0, t)$ for
  $0 < t < T$.

## Source correspondence (`main.tex`)

* Section 4, Proposition `\label{prop:extension}` (`\eqref{eq:weak-strong}`):
  `swirlVelExt_weak_strong_identity`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_11553

open EuclideanSpace Filter IncompressibleNavierStokes InnerProductSpace Laplacian MeasureTheory
  Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### 1. Smooth temporal cutoff test fields
$\varphi_\varepsilon(x, s) = \chi_\varepsilon(s) v(x, s)$ -/

/-- Smooth temporal cutoff $\chi_\varepsilon(s) = \eta((t - s)/\varepsilon)$ equal to $1$ for
$s \le t - \varepsilon$ and $0$ for $s \ge t$. -/
def cutoffFn (t ε s : ℝ) : ℝ :=
  Real.smoothTransition ((t - s) / ε)

theorem contDiff_cutoffFn (t ε : ℝ) : ContDiff ℝ ∞ (cutoffFn t ε) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const ε)

theorem cutoffFn_nonneg (t ε s : ℝ) : 0 ≤ cutoffFn t ε s :=
  Real.smoothTransition.nonneg _

theorem cutoffFn_le_one (t ε s : ℝ) : cutoffFn t ε s ≤ 1 :=
  Real.smoothTransition.le_one _

theorem cutoffFn_of_le_sub {t ε s : ℝ} (hε : 0 < ε) (hs : s ≤ t - ε) :
    cutoffFn t ε s = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [one_le_div hε]
  linarith

theorem cutoffFn_of_ge {t ε s : ℝ} (hε : 0 < ε) (hs : t ≤ s) :
    cutoffFn t ε s = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le

theorem hasDerivAt_cutoffFn (t ε s : ℝ) :
    HasDerivAt (cutoffFn t ε)
      (deriv Real.smoothTransition ((t - s) / ε) * (-1 / ε)) s := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ (t - τ) / ε) (-1 / ε) s := by
    simpa [neg_div] using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).div_const ε
  exact (Real.smoothTransition.contDiff.differentiable one_ne_zero).differentiableAt.hasDerivAt.comp
    s h1

theorem deriv_cutoffFn_eq (t ε s : ℝ) :
    deriv (cutoffFn t ε) s = deriv Real.smoothTransition ((t - s) / ε) * (-1 / ε) :=
  (hasDerivAt_cutoffFn t ε s).deriv

theorem deriv_cutoffFn_nonpos {t ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    deriv (cutoffFn t ε) s ≤ 0 := by
  rw [deriv_cutoffFn_eq]
  have hd_nonneg : 0 ≤ deriv Real.smoothTransition ((t - s) / ε) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have hneg : -1 / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hε.le
  exact mul_nonpos_of_nonneg_of_nonpos hd_nonneg hneg

theorem deriv_cutoffFn_eq_zero_of_lt {t ε s : ℝ} (hε : 0 < ε) (hs : s < t - ε) :
    deriv (cutoffFn t ε) s = 0 := by
  have hev : cutoffFn t ε =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) := by
    filter_upwards [gt_mem_nhds hs] with τ hτ
    exact cutoffFn_of_le_sub hε hτ.le
  rw [hev.deriv_eq, deriv_const]

theorem deriv_cutoffFn_eq_zero_of_gt {t ε s : ℝ} (hε : 0 < ε) (hs : t < s) :
    deriv (cutoffFn t ε) s = 0 := by
  have hev : cutoffFn t ε =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
    filter_upwards [lt_mem_nhds hs] with τ hτ
    exact cutoffFn_of_ge hε hτ.le
  rw [hev.deriv_eq, deriv_const]

theorem integral_neg_deriv_cutoffFn_Ioo {T t ε : ℝ} (htT : t < T) (hε : 0 < ε) (hεt : ε ≤ t) :
    ∫ s in Ioo 0 T, (-deriv (cutoffFn t ε) s) = 1 := by
  have hT_pos : 0 < T := lt_of_le_of_lt (by linarith) htT
  have hint_c : IntervalIntegrable (fun s ↦ -deriv (cutoffFn t ε) s) volume 0 T :=
    ((contDiff_cutoffFn t ε).continuous_deriv (by simp)).neg.intervalIntegrable 0 T
  have hd (s : ℝ) : HasDerivAt (fun τ ↦ -cutoffFn t ε τ) (-deriv (cutoffFn t ε) s) s := by
    rw [deriv_cutoffFn_eq]
    exact (hasDerivAt_cutoffFn t ε s).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) hint_c
  rw [intervalIntegral.integral_of_le hT_pos.le, integral_Ioc_eq_integral_Ioo] at hftc
  have h0 : cutoffFn t ε 0 = 1 := cutoffFn_of_le_sub hε (by linarith)
  have hT : cutoffFn t ε T = 0 := cutoffFn_of_ge hε htT.le
  linarith

/-- Smooth truncated test field $\varphi_\varepsilon(x, s) = \chi_\varepsilon(s) v(x, s)$
extended by $0$ for $s \ge t$. -/
def cutoffSwirlTestField (P : AnnularBump) (α t ε : ℝ) : Spacetime3 → Vec3 :=
  fun z ↦ cutoffFn t ε z.2 • swirlVel P α z

theorem contDiff_cutoffSwirlTestField (P : AnnularBump) (α : ℝ) {t ε : ℝ}
    (htT : t < P.T) (hε : 0 < ε) :
    ContDiff ℝ ∞ (cutoffSwirlTestField P α t ε) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  let T' : ℝ := (t + P.T) / 2
  have hT'_lt : T' < P.T := by dsimp [T']; linarith
  have ht_lt : t < T' := by dsimp [T']; linarith
  rcases lt_or_ge z.2 T' with hz | hz
  · have hopen : IsOpen (univ ×ˢ Iio T' : Set Spacetime3) := isOpen_univ.prod isOpen_Iio
    have hcd : ContDiffOn ℝ ∞ (cutoffSwirlTestField P α t ε) (univ ×ˢ Iio T') :=
      ((contDiff_cutoffFn t ε).comp contDiff_snd).contDiffOn.smul
        (contDiffOn_swirlVel_spacetime α hT'_lt)
    exact hcd.contDiffAt (hopen.mem_nhds ⟨mem_univ _, hz⟩)
  · have hopen : IsOpen (univ ×ˢ Ioi t : Set Spacetime3) := isOpen_univ.prod isOpen_Ioi
    have hzero : EqOn (cutoffSwirlTestField P α t ε) 0 (univ ×ˢ Ioi t) := by
      intro q hq
      simp [cutoffSwirlTestField, cutoffFn_of_ge hε hq.2.le]
    exact (contDiffOn_const (c := (0 : Vec3)).congr hzero).contDiffAt
      (hopen.mem_nhds ⟨mem_univ _, lt_of_lt_of_le ht_lt hz⟩)

theorem cutoffSwirlTestField_isAdmissible (P : AnnularBump) (α : ℝ) {t ε : ℝ}
    (_ht0 : 0 < t) (htT : t < P.T) (hε : 0 < ε) :
    IsAdmissibleTestField P.T (cutoffSwirlTestField P α t ε) := by
  refine ⟨⟨univ, univ, isOpen_univ, subset_univ _, isOpen_univ, subset_univ _,
    (contDiff_cutoffSwirlTestField P α htT hε).contDiffOn⟩, ?_, ?_⟩
  · intro s hs
    rcases lt_or_ge s t with hst | hts
    · have hv := swirlVel_mem_scriptV P α hs.1 (hst.trans htT)
      obtain ⟨U₁, hU₁, hc₁, hv_cd⟩ := hv.1
      refine ⟨⟨U₁, hU₁, hc₁, (contDiffOn_const (c := cutoffFn t ε s)).smul hv_cd⟩, ?_, ?_, ?_⟩
      · intro x hx
        have hdiff : DifferentiableAt ℝ (fun y ↦ swirlVel P α (y, s)) x :=
          (hv_cd.differentiableOn (by simp)).differentiableAt
            (hU₁.mem_nhds (hc₁ (cylinderSet_subset_cylinderClosure hx)))
        have hfd : fderiv ℝ (fun y ↦ cutoffFn t ε s • swirlVel P α (y, s)) x =
            cutoffFn t ε s • fderiv ℝ (fun y ↦ swirlVel P α (y, s)) x :=
          (hdiff.hasFDerivAt.const_smul (cutoffFn t ε s)).fderiv
        have hdiv0 : (LinearMap.trace ℝ Vec3) ↑(fderiv ℝ (fun y ↦ swirlVel P α (y, s)) x) = 0 :=
          hv.2.1 x hx
        dsimp only [cutoffSwirlTestField]
        rw [TauCeti.PDE.pointwiseDiv_apply, hfd]
        change (LinearMap.trace ℝ Vec3)
          (cutoffFn t ε s • (fderiv ℝ (fun y ↦ swirlVel P α (y, s)) x).toLinearMap) = 0
        rw [map_smul, smul_eq_mul, hdiv0, mul_zero]
      · intro x hx
        simp [cutoffSwirlTestField, hv.2.2.1 x hx]
      · intro x hx
        dsimp only [cutoffSwirlTestField]
        rw [real_inner_smul_left, hv.2.2.2 x hx, mul_zero]
    · have hzero : (fun x ↦ cutoffSwirlTestField P α t ε (x, s)) = 0 := by
        ext x
        simp [cutoffSwirlTestField, cutoffFn_of_ge hε hts]
      rw [hzero]
      exact (0 : scriptV).2
  · intro x _
    simp [cutoffSwirlTestField, cutoffFn_of_ge hε htT.le]

private def swirlSliceV (P : AnnularBump) (α s : ℝ) (hs0 : 0 ≤ s) (hsT : s < P.T) : scriptV :=
  ⟨fun x ↦ swirlVel P α (x, s), swirlVel_mem_scriptV P α hs0 hsT⟩

private lemma weakGrad_swirlVelExtV_ae (P : AnnularBump) (α s : ℝ) (hs0 : 0 ≤ s) (hsT : s < P.T) :
    weakGrad (swirlVelExtV P α s).1 =ᵐ[cylDomainMeas]
      velGradOfField (fun x ↦ swirlVel P α (x, s)) := by
  have h : swirlVelExtV P α s =
      ⟨toCylH1ₗ (swirlSliceV P α s hs0 hsT), Submodule.le_topologicalClosure _ ⟨_, rfl⟩⟩ :=
    dite_eq_left ⟨hs0, hsT⟩
  rw [congrArg Subtype.val h]
  exact weakGrad_toCylH1ₗ_ae (swirlSliceV P α s hs0 hsT)

/-! ### 2. Convergence of the temporal cutoff pairing -/

private lemma hu_inner_swirlVelExt_continuousOn (P : AnnularBump) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {u : Spacetime3 → Vec3}
    (hu : IsLerayHopfSolution P.T (swirlVel0 P α) (swirlForce P α) u) :
    ContinuousOn (fun s ↦ ∫ x in cylinderSet, ⟪u (x, s), swirlVelExt P α (x, s)⟫_ℝ)
      (Icc 0 P.T) := by
  obtain ⟨_, _, _, _, ⟨Cu, hCu⟩, hu_cw, _⟩ := hu
  let γ : ℝ → CylL2 := fun s ↦ if hs : s ≤ P.T then swirlVelExtL2 P hα0 hα1 hs else 0
  have hγ_cont : ContinuousOn γ (Icc 0 P.T) := swirlVelExtL2_continuousOn P hα0 hα1
  rw [Metric.continuousOn_iff]
  intro s₀ hs₀ ε hε
  let M : ℝ := max 1 Cu
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousOn_iff.mp hγ_cont s₀ hs₀ (ε / (2 * M))
    (div_pos hε (by positivity))
  let vs₀ : CylH := ⟨swirlVelExtL2 P hα0 hα1 hs₀.2, swirlVelExtL2_mem_H P hα0 hα1 hs₀.1 hs₀.2⟩
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousOn_iff.mp (hu_cw vs₀) s₀ hs₀ (ε / 2)
    (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun s hs hdist ↦ ?_⟩
  obtain ⟨hs_H, hae_s, hnorm_s⟩ := hCu s hs
  have hγs : γ s = swirlVelExtL2 P hα0 hα1 (mem_Icc.mp hs).2 :=
    dite_eq_left (mem_Icc.mp hs).2
  have hγs₀ : γ s₀ = swirlVelExtL2 P hα0 hα1 (mem_Icc.mp hs₀).2 :=
    dite_eq_left (mem_Icc.mp hs₀).2
  have hdiff_v : ‖swirlVelExtL2 P hα0 hα1 hs.2 - swirlVelExtL2 P hα0 hα1 hs₀.2‖ < ε / (2 * M) := by
    rw [← hγs, ← hγs₀, ← dist_eq_norm]
    exact hδ₁ s hs (lt_of_lt_of_le hdist (min_le_left _ _))
  have h1 : ∫ x in cylinderSet, ⟪u (x, s), swirlVelExt P α (x, s)⟫_ℝ =
      ⟪hs_H.1, swirlVelExtL2 P hα0 hα1 hs.2⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hae_s, swirlVelExtL2_coeFn_ae P hα0 hα1 hs.2] with x hx1 hx2
    rw [hx1, hx2, real_inner_comm]
  have h2 : ∫ x in cylinderSet, ⟪u (x, s), swirlVelExt P α (x, s₀)⟫_ℝ =
      ⟪hs_H.1, swirlVelExtL2 P hα0 hα1 hs₀.2⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hae_s, swirlVelExtL2_coeFn_ae P hα0 hα1 hs₀.2] with x hx1 hx2
    rw [hx1, hx2, real_inner_comm]
  have h3 : ∫ x in cylinderSet, ⟪u (x, s), swirlVelExt P α (x, s₀)⟫_ℝ =
      ∫ x in cylinderSet, ⟪u (x, s), (vs₀.1 : Vec3 → Vec3) x⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [swirlVelExtL2_coeFn_ae P hα0 hα1 hs₀.2] with x hx
    change ⟪u (x, s), swirlVelExt P α (x, s₀)⟫_ℝ =
      ⟪u (x, s), (swirlVelExtL2 P hα0 hα1 hs₀.2 : Vec3 → Vec3) x⟫_ℝ
    rw [hx]
  have hterm1 : |⟪hs_H.1, swirlVelExtL2 P hα0 hα1 hs.2 - swirlVelExtL2 P hα0 hα1 hs₀.2⟫_ℝ| <
      ε / 2 := by
    calc |⟪hs_H.1, swirlVelExtL2 P hα0 hα1 hs.2 - swirlVelExtL2 P hα0 hα1 hs₀.2⟫_ℝ|
        ≤ ‖hs_H.1‖ * ‖swirlVelExtL2 P hα0 hα1 hs.2 - swirlVelExtL2 P hα0 hα1 hs₀.2‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ M * ‖swirlVelExtL2 P hα0 hα1 hs.2 - swirlVelExtL2 P hα0 hα1 hs₀.2‖ :=
          mul_le_mul_of_nonneg_right (hnorm_s.trans (le_max_right _ _)) (norm_nonneg _)
      _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hdiff_v hM_pos
      _ = ε / 2 := by field_simp
  have hterm2 :
      |(∫ x in cylinderSet, ⟪u (x, s), (vs₀.1 : Vec3 → Vec3) x⟫_ℝ) -
        (∫ x in cylinderSet, ⟪u (x, s₀), (vs₀.1 : Vec3 → Vec3) x⟫_ℝ)| < ε / 2 := by
    rw [← Real.dist_eq]
    exact hδ₂ s hs (lt_of_lt_of_le hdist (min_le_right _ _))
  have hgt_eq : ∫ x in cylinderSet, ⟪u (x, s₀), swirlVelExt P α (x, s₀)⟫_ℝ =
      ∫ x in cylinderSet, ⟪u (x, s₀), (vs₀.1 : Vec3 → Vec3) x⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [swirlVelExtL2_coeFn_ae P hα0 hα1 hs₀.2] with x hx
    change ⟪u (x, s₀), swirlVelExt P α (x, s₀)⟫_ℝ =
      ⟪u (x, s₀), (swirlVelExtL2 P hα0 hα1 hs₀.2 : Vec3 → Vec3) x⟫_ℝ
    rw [hx]
  rw [Real.dist_eq, h1,
    ← sub_add_sub_cancel _ (∫ x in cylinderSet, ⟪u (x, s), swirlVelExt P α (x, s₀)⟫_ℝ),
    h2, ← inner_sub_right, ← h2, h3, hgt_eq]
  exact (abs_add_le _ _).trans_lt (by linarith)

private lemma tendsto_neg_deriv_cutoff_mul {T t : ℝ} (ht0 : 0 < t) (htT : t < T)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc 0 T)) :
    Tendsto (fun ε ↦ ∫ s in Ioo 0 T, (-deriv (cutoffFn t ε) s) * g s) (𝓝[>] 0) (𝓝 (g t)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hg_cont t ⟨ht0.le, htT.le⟩ (η / 2)
    (half_pos hη)
  refine ⟨min t δ, lt_min ht0 hδ_pos, fun ε hε_pos hε_lt ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_lt] at hε_lt
  have hε_t : ε < t := lt_of_lt_of_le hε_lt.2 (min_le_left _ _)
  have hε_δ : ε < δ := lt_of_lt_of_le hε_lt.2 (min_le_right _ _)
  have hint_k : IntegrableOn (fun s ↦ -deriv (cutoffFn t ε) s) (Ioo 0 T) volume :=
    ((contDiff_cutoffFn t ε).continuous_deriv
      (by simp)).neg.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_kg : IntegrableOn (fun s ↦ (-deriv (cutoffFn t ε) s) * g s) (Ioo 0 T) volume :=
    (((contDiff_cutoffFn t ε).continuous_deriv (by simp)).neg.continuousOn.mul
      hg_cont).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_kgt : IntegrableOn (fun s ↦ (-deriv (cutoffFn t ε) s) * g t) (Ioo 0 T) volume :=
    hint_k.mul_const (g t)
  have hint_one : ∫ s in Ioo 0 T, (-deriv (cutoffFn t ε) s) = 1 :=
    integral_neg_deriv_cutoffFn_Ioo htT hε_pos hε_t.le
  have hsub_eq : (∫ s in Ioo 0 T, (-deriv (cutoffFn t ε) s) * g s) - g t =
      ∫ s in Ioo 0 T, (-deriv (cutoffFn t ε) s) * (g s - g t) := by
    have hgt : g t = ∫ s in Ioo 0 T, (-deriv (cutoffFn t ε) s) * g t := by
      rw [integral_mul_const, hint_one, one_mul]
    nth_rw 1 [hgt]
    rw [← integral_sub hint_kg hint_kgt]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
  rw [Real.dist_eq, hsub_eq, ← Real.norm_eq_abs]
  have hdom : IntegrableOn (fun s ↦ (-deriv (cutoffFn t ε) s) * (η / 2)) (Ioo 0 T) volume :=
    hint_k.mul_const (η / 2)
  have hle_int : ‖∫ s in Ioo 0 T, (-deriv (cutoffFn t ε) s) * (g s - g t)‖ ≤
      ∫ s in Ioo 0 T, (-deriv (cutoffFn t ε) s) * (η / 2) := by
    refine norm_integral_le_of_norm_le hdom ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (neg_nonneg.mpr (deriv_cutoffFn_nonpos hε_pos s))]
    rcases lt_or_ge s (t - ε) with hlt | hge1
    · simp [deriv_cutoffFn_eq_zero_of_lt hε_pos hlt]
    · rcases lt_or_ge t s with hgt | hle2
      · simp [deriv_cutoffFn_eq_zero_of_gt hε_pos hgt]
      · refine mul_le_mul_of_nonneg_left ?_ (neg_nonneg.mpr (deriv_cutoffFn_nonpos hε_pos s))
        rw [← Real.dist_eq]
        refine (hδ s ⟨hs.1.le, hs.2.le⟩ ?_).le
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
  calc ‖∫ s in Ioo 0 T, (-deriv (cutoffFn t ε) s) * (g s - g t)‖
      ≤ ∫ s in Ioo 0 T, (-deriv (cutoffFn t ε) s) * (η / 2) := hle_int
    _ = η / 2 := by rw [integral_mul_const, hint_one, one_mul]
    _ < η := half_lt_self hη

private lemma tendsto_cutoffFn_mul_integral {T t : ℝ} (ht0 : 0 < t) (htT : t < T)
    {h : ℝ → ℝ} (hh : Integrable h (timeIntervalMeas T)) :
    Tendsto (fun ε ↦ ∫ s in Ioo 0 T, cutoffFn t ε s * h s) (𝓝[>] 0)
      (𝓝 (∫ s in Ioo 0 t, h s)) := by
  have hlim_ind :
      Tendsto (fun ε ↦ ∫ s in Ioo 0 T, cutoffFn t ε s * h s) (𝓝[>] 0)
        (𝓝 (∫ s in Ioo 0 T, (Ioo 0 t).indicator (fun _ ↦ (1 : ℝ)) s * h s)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun s ↦ ‖h s‖) ?_ ?_ hh.norm ?_
    · refine Filter.Eventually.of_forall fun ε ↦ ?_
      exact ((contDiff_cutoffFn t ε).continuous.aestronglyMeasurable.mul hh.aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards with s
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutoffFn_nonneg t ε s)]
      exact mul_le_of_le_one_left (abs_nonneg (h s)) (cutoffFn_le_one t ε s)
    · have hae_ne : ∀ᵐ s ∂timeIntervalMeas T, s ≠ t := by
        rw [ae_iff]
        simp_rw [ne_eq, not_not]
        exact le_antisymm ((Measure.restrict_apply_le _ _).trans (measure_singleton t).le) zero_le
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_ne] with s hs hne
      rcases lt_trichotomy s t with hlt | rfl | hgt
      · have h1 : (Ioo 0 t).indicator (fun _ ↦ (1 : ℝ)) s * h s = h s := by
          simp [indicator_of_mem (show s ∈ Ioo 0 t from ⟨hs.1, hlt⟩)]
        rw [h1, Metric.tendsto_nhdsWithin_nhds]
        intro η hη
        refine ⟨t - s, sub_pos.mpr hlt, fun ε hε_pos hε_lt ↦ ?_⟩
        rw [Real.dist_eq, abs_lt] at hε_lt
        rw [cutoffFn_of_le_sub hε_pos (by linarith), one_mul, dist_self]
        exact hη
      · exact absurd rfl hne
      · have h0 : (Ioo 0 t).indicator (fun _ ↦ (1 : ℝ)) s * h s = 0 := by
          simp [indicator_of_notMem (show s ∉ Ioo 0 t from fun h ↦ not_lt.mpr hgt.le h.2)]
        rw [h0]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        rw [cutoffFn_of_ge hε hgt.le, zero_mul]
  have heq_rhs : (∫ s in Ioo 0 T, (Ioo 0 t).indicator (fun _ ↦ (1 : ℝ)) s * h s) =
      ∫ s in Ioo 0 t, h s := by
    have hfun : (fun s ↦ (Ioo 0 t).indicator (fun _ ↦ (1 : ℝ)) s * h s) =
        (Ioo 0 t).indicator h := by
      ext s
      by_cases hs : s ∈ Ioo 0 t <;> simp [hs]
    rw [hfun, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo_right htT.le)]
  rwa [heq_rhs] at hlim_ind

/-! ### 3. Truncated integrability helpers on $(0, T')$ for $T' < T$ -/

private lemma integrable_u_inner_deriv_swirlVel_tr (P : AnnularBump) (α : ℝ)
    {u : Spacetime3 → Vec3}
    (hu_aes : AEStronglyMeasurable u (cylDomainMeas.prod (timeIntervalMeas P.T)))
    {Cu : ℝ} (hCu : ∀ t ∈ Icc 0 P.T,
      ∃ ht : CylH, ((ht.1 : Vec3 → Vec3) =ᵐ[cylDomainMeas] fun x ↦ u (x, t)) ∧ ‖ht‖ ≤ Cu)
    {T' : ℝ} (hT'_lt : T' < P.T) :
    Integrable
      (fun s ↦ if s < T' then
        ∫ x in cylinderSet, ⟪u (x, s), deriv (fun τ ↦ swirlVel P α (x, τ)) s⟫_ℝ else 0)
      (timeIntervalMeas P.T) := by
  have hv_s : ContDiffOn ℝ 1 (swirlVel P α) (univ ×ˢ Iio T') :=
    (contDiffOn_swirlVel_spacetime α hT'_lt).of_le (WithTop.coe_le_coe.mpr le_top)
  have hopen : IsOpen (univ ×ˢ Iio T' : Set Spacetime3) := isOpen_univ.prod isOpen_Iio
  have hdtv_cont : ContinuousOn
      (fun z : Spacetime3 ↦ deriv (fun τ ↦ swirlVel P α (z.1, τ)) z.2) (univ ×ˢ Iio T') := by
    have hfd := (hv_s.continuousOn_fderiv_of_isOpen hopen le_rfl).clm_apply
      (continuousOn_const (c := ((0 : Vec3), (1 : ℝ))))
    refine hfd.congr fun z hz ↦ ?_
    have hdiff : DifferentiableAt ℝ (swirlVel P α) (z.1, z.2) :=
      (hv_s.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds ⟨mem_univ _, hz.2⟩)
    have hline : HasDerivAt (fun τ : ℝ ↦ (z.1, τ)) ((0 : Vec3), (1 : ℝ)) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt z.2 hline).deriv
  let T'' : ℝ := (T' + P.T) / 2
  have hT''_lt : T'' < P.T := by dsimp [T'']; linarith
  have hT'_lt'' : T' < T'' := by dsimp [T'']; linarith
  have hv_s'' : ContDiffOn ℝ 1 (swirlVel P α) (univ ×ˢ Iio T'') :=
    (contDiffOn_swirlVel_spacetime α hT''_lt).of_le (WithTop.coe_le_coe.mpr le_top)
  have hdtv_cont'' : ContinuousOn
      (fun z : Spacetime3 ↦ deriv (fun τ ↦ swirlVel P α (z.1, τ)) z.2) (univ ×ˢ Iio T'') := by
    have hfd := (hv_s''.continuousOn_fderiv_of_isOpen
      (isOpen_univ.prod isOpen_Iio) le_rfl).clm_apply
      (continuousOn_const (c := ((0 : Vec3), (1 : ℝ))))
    refine hfd.congr fun z hz ↦ ?_
    have hdiff : DifferentiableAt ℝ (swirlVel P α) (z.1, z.2) :=
      (hv_s''.differentiableOn one_ne_zero).differentiableAt
        ((isOpen_univ.prod isOpen_Iio).mem_nhds ⟨mem_univ _, hz.2⟩)
    have hline : HasDerivAt (fun τ : ℝ ↦ (z.1, τ)) ((0 : Vec3), (1 : ℝ)) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt z.2 hline).deriv
  obtain ⟨Mdt, hMdt⟩ :=
    (isCompact_cylinderClosure.prod (isCompact_Icc (a := 0) (b := T'))).exists_bound_of_continuousOn
      (hdtv_cont''.mono fun _ hz ↦ ⟨mem_univ _, lt_of_le_of_lt hz.2.2 hT'_lt''⟩)
  have haes_dt : AEStronglyMeasurable
      (fun z : Spacetime3 ↦ if z.2 < T' then deriv (fun τ ↦ swirlVel P α (z.1, τ)) z.2 else 0)
      (cylDomainMeas.prod (timeIntervalMeas P.T)) := by
    have hmeas_set : MeasurableSet (univ ×ˢ Iio T' : Set Spacetime3) :=
      MeasurableSet.univ.prod measurableSet_Iio
    have heq : (fun z : Spacetime3 ↦
        if z.2 < T' then deriv (fun τ ↦ swirlVel P α (z.1, τ)) z.2 else 0) =
        (univ ×ˢ Iio T').indicator (fun z ↦ deriv (fun τ ↦ swirlVel P α (z.1, τ)) z.2) := by
      ext z; by_cases hz : z.2 < T' <;> simp [hz]
    rw [heq]
    have hmeas_le : cylDomainMeas.prod (timeIntervalMeas P.T) ≤
        (volume : Measure Vec3).prod (volume : Measure ℝ) :=
      Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
    exact ((aestronglyMeasurable_indicator_iff hmeas_set).mpr
      (hdtv_cont.aestronglyMeasurable hmeas_set)).mono_measure hmeas_le
  have haes_swap : AEStronglyMeasurable
      (fun p : ℝ × Vec3 ↦ ⟪u (p.2, p.1),
        if p.1 < T' then deriv (fun τ ↦ swirlVel P α (p.2, τ)) p.1 else 0⟫_ℝ)
      ((timeIntervalMeas P.T).prod cylDomainMeas) :=
    (hu_aes.inner haes_dt).comp_quasiMeasurePreserving
      Measure.measurePreserving_swap.quasiMeasurePreserving
  have haes_int : AEStronglyMeasurable
      (fun s ↦ if s < T' then
        ∫ x in cylinderSet, ⟪u (x, s), deriv (fun τ ↦ swirlVel P α (x, τ)) s⟫_ℝ else 0)
      (timeIntervalMeas P.T) :=
    haes_swap.integral_prod_right'.congr (Filter.Eventually.of_forall fun s ↦ by
      rw [cylDomainMeas_def]; by_cases hs : s < T' <;> simp [hs])
  let B : ℝ := max 0 Cu * (max 0 Mdt * (cylDomainMeas univ).toReal ^ ((1 : ℝ) / 2))
  refine (integrable_const B).mono' haes_int ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_eq_abs]
  by_cases hsT' : s < T'
  · obtain ⟨hs_H, hae_s, hnorm_s⟩ := hCu s ⟨hs.1.le, hs.2.le⟩
    have hu_mem : MemLp (fun x ↦ u (x, s)) 2 cylDomainMeas := (Lp.memLp hs_H.1).ae_eq hae_s
    have hdt_mem : MemLp (fun x ↦ deriv (fun τ ↦ swirlVel P α (x, τ)) s) 2 cylDomainMeas := by
      refine MemLp.of_bound
        ((hdtv_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun _ _ ↦ ⟨mem_univ _, hsT'⟩)).aestronglyMeasurable measurableSet_cylinderSet)
        (max 0 Mdt) ?_
      filter_upwards [ae_restrict_mem measurableSet_cylinderSet] with x hx
      exact (hMdt (x, s) ⟨cylinderSet_subset_cylinderClosure hx, ⟨hs.1.le, hsT'.le⟩⟩).trans
        (le_max_right 0 Mdt)
    have hu_eLp : (eLpNorm (fun x ↦ u (x, s)) 2 cylDomainMeas).toReal ≤ max 0 Cu := by
      rw [eLpNorm_congr_ae hae_s.symm, ← Lp.norm_def]
      exact hnorm_s.trans (le_max_right 0 Cu)
    have hdt_eLp :
        (eLpNorm (fun x ↦ deriv (fun τ ↦ swirlVel P α (x, τ)) s) 2 cylDomainMeas).toReal ≤
          max 0 Mdt * (cylDomainMeas univ).toReal ^ ((1 : ℝ) / 2) := by
      have h0 := eLpNorm_le_of_ae_bound hdt_mem.aestronglyMeasurable
        (p := 2) (C := max 0 Mdt) ?_
      · have hfin : cylDomainMeas univ ^ ((2 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal (max 0 Mdt) ≠
            (∞ : ℝ≥0∞) :=
          ENNReal.mul_ne_top
            (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))
            ENNReal.ofReal_ne_top
        calc (eLpNorm (fun x ↦ deriv (fun τ ↦ swirlVel P α (x, τ)) s) 2 cylDomainMeas).toReal
            ≤ (cylDomainMeas univ ^ ((2 : ℝ≥0∞).toReal)⁻¹ *
                ENNReal.ofReal (max 0 Mdt)).toReal := ENNReal.toReal_mono hfin h0
          _ = max 0 Mdt * (cylDomainMeas univ).toReal ^ ((1 : ℝ) / 2) := by
              rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
                ENNReal.toReal_ofReal (le_max_left 0 Mdt), mul_comm]
              norm_num
      · filter_upwards [ae_restrict_mem measurableSet_cylinderSet] with x hx
        exact (hMdt (x, s) ⟨cylinderSet_subset_cylinderClosure hx, ⟨hs.1.le, hsT'.le⟩⟩).trans
          (le_max_right 0 Mdt)
    have hle_abs :
        |∫ x in cylinderSet, ⟪u (x, s),
          if s < T' then deriv (fun τ ↦ swirlVel P α (x, τ)) s else 0⟫_ℝ| ≤
          ∫ x in cylinderSet, ‖u (x, s)‖ * ‖deriv (fun τ ↦ swirlVel P α (x, τ)) s‖ := by
      simp_rw [ite_eq_left_iff.mpr fun h ↦ absurd hsT' h]
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le
        (((hu_mem.integrable_norm_pow two_ne_zero).add
          (hdt_mem.integrable_norm_pow two_ne_zero)).mono'
          (hu_mem.aestronglyMeasurable.norm.mul hdt_mem.aestronglyMeasurable.norm)
          (Filter.Eventually.of_forall fun x ↦ by
            change ‖‖u (x, s)‖ * ‖deriv (fun τ ↦ swirlVel P α (x, τ)) s‖‖ ≤
              ‖u (x, s)‖ ^ 2 + ‖deriv (fun τ ↦ swirlVel P α (x, τ)) s‖ ^ 2
            rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            nlinarith [sq_nonneg (‖u (x, s)‖ - ‖deriv (fun τ ↦ swirlVel P α (x, τ)) s‖)]))
        (Filter.Eventually.of_forall fun x ↦ abs_real_inner_le_norm _ _)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hsT' h]
    calc |∫ x in cylinderSet, ⟪u (x, s), deriv (fun τ ↦ swirlVel P α (x, τ)) s⟫_ℝ|
        ≤ ∫ x in cylinderSet, ‖u (x, s)‖ * ‖deriv (fun τ ↦ swirlVel P α (x, τ)) s‖ := by
            simpa [ite_eq_left_iff.mpr fun h ↦ absurd hsT' h] using hle_abs
      _ ≤ (eLpNorm (fun x ↦ u (x, s)) 2 cylDomainMeas).toReal *
            (eLpNorm (fun x ↦ deriv (fun τ ↦ swirlVel P α (x, τ)) s) 2 cylDomainMeas).toReal :=
          integral_norm_mul_norm_le_eLpNorm_two hu_mem hdt_mem
      _ ≤ max 0 Cu * (max 0 Mdt * (cylDomainMeas univ).toReal ^ ((1 : ℝ) / 2)) :=
          mul_le_mul hu_eLp hdt_eLp ENNReal.toReal_nonneg (le_max_left 0 Cu)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsT', abs_zero]
    exact mul_nonneg (le_max_left 0 Cu)
      (mul_nonneg (le_max_left 0 Mdt) (Real.rpow_nonneg ENNReal.toReal_nonneg _))

private lemma aestronglyMeasurable_cylH1GradInner_wu_swirlVelExtV_tr (P : AnnularBump) (α : ℝ)
    {wu : ℝ → CylV} (hwu_aes : AEStronglyMeasurable wu (timeIntervalMeas P.T)) (T' : ℝ) :
    AEStronglyMeasurable
      (fun s ↦ cylH1GradInner (wu s).1 (if s < T' then (swirlVelExtV P α s).1 else 0))
      (timeIntervalMeas P.T) := by
  have haes_w1 : AEStronglyMeasurable (fun s ↦ (wu s).1) (timeIntervalMeas P.T) :=
    continuous_subtype_val.comp_aestronglyMeasurable hwu_aes
  have haes_w2 : AEStronglyMeasurable
      (fun s ↦ if s < T' then (swirlVelExtV P α s).1 else 0) (timeIntervalMeas P.T) := by
    have heq : (fun s ↦ if s < T' then (swirlVelExtV P α s).1 else 0) =
        (Iio T').indicator (fun s ↦ (swirlVelExtV P α s).1) := by
      ext s; by_cases hs : s < T' <;> simp [hs]
    rw [heq]
    exact (continuous_subtype_val.comp_aestronglyMeasurable
      (swirlVelExtV_aestronglyMeasurable P α)).indicator measurableSet_Iio
  change AEStronglyMeasurable
    (fun s ↦ ∑ i : Fin 3,
      ⟪TauCeti.W1p.gradient ((wu s).1 i),
        TauCeti.W1p.gradient ((if s < T' then (swirlVelExtV P α s).1 else 0) i)⟫_ℝ)
    (timeIntervalMeas P.T)
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
  have hgrad_cont : Continuous (fun w : CylH1Ambient ↦ TauCeti.W1p.gradient (w i)) := by
    simp_rw [← TauCeti.W1p.gradientL_apply]
    exact TauCeti.W1p.gradientL.continuous.comp (PiLp.continuous_apply 2 _ i)
  exact (hgrad_cont.comp_aestronglyMeasurable haes_w1).inner
    (hgrad_cont.comp_aestronglyMeasurable haes_w2)

private lemma integrable_cylH1GradInner_wu_swirlVelExtV_tr (P : AnnularBump) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    {wu : ℝ → CylV} (hwu_aes : AEStronglyMeasurable wu (timeIntervalMeas P.T))
    (hwu_int : Integrable (fun t ↦ ‖wu t‖ ^ 2) (timeIntervalMeas P.T))
    (T' : ℝ) :
    Integrable
      (fun s ↦ cylH1GradInner (wu s).1 (if s < T' then (swirlVelExtV P α s).1 else 0))
      (timeIntervalMeas P.T) := by
  refine (hwu_int.add (swirlVelExtV_integrable_norm_sq P hα0 hα1)).mono'
    (aestronglyMeasurable_cylH1GradInner_wu_swirlVelExtV_tr P α hwu_aes T') ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs]
  by_cases hsT' : s < T'
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsT' h]
    calc |cylH1GradInner (wu s).1 (swirlVelExtV P α s).1|
        ≤ ‖(wu s).1‖ * ‖(swirlVelExtV P α s).1‖ := abs_cylH1GradInner_le _ _
      _ ≤ ‖(wu s).1‖ ^ 2 + ‖(swirlVelExtV P α s).1‖ ^ 2 := by
          nlinarith [sq_nonneg (‖(wu s).1‖ - ‖(swirlVelExtV P α s).1‖)]
      _ = ‖wu s‖ ^ 2 + ‖swirlVelExtV P α s‖ ^ 2 := rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsT']
    have h0 : cylH1GradInner (wu s).1 0 = 0 :=
      abs_nonpos_iff.mp
        ((abs_cylH1GradInner_le (wu s).1 0).trans (by rw [norm_zero, mul_zero]))
    rw [h0, abs_zero]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Truncated time-integrability of $\int_D \nabla w_u(s) : \nabla v(s)\,dx$ for $s < T' < T$. -/
theorem integrable_grad_pairing_wu_swirlVel_tr (P : AnnularBump) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    {wu : ℝ → CylV} (hwu_aes : AEStronglyMeasurable wu (timeIntervalMeas P.T))
    (hwu_int : Integrable (fun t ↦ ‖wu t‖ ^ 2) (timeIntervalMeas P.T))
    {T' : ℝ} (hT'_lt : T' < P.T) :
    Integrable
      (fun s ↦ if s < T' then
        ∫ x in cylinderSet,
          velGradPairing (weakGrad (wu s).1 x) (velGradOfField (fun y ↦ swirlVel P α (y, s)) x)
        else 0)
      (timeIntervalMeas P.T) := by
  refine (integrable_cylH1GradInner_wu_swirlVelExtV_tr P hα0 hα1 hwu_aes hwu_int T').congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  by_cases hsT' : s < T'
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsT' h, ite_eq_left_iff.mpr fun h ↦ absurd hsT' h,
      cylH1GradInner_eq_integral]
    refine setIntegral_congr_ae measurableSet_cylinderSet ?_
    filter_upwards [(ae_restrict_iff' measurableSet_cylinderSet).mp
      (weakGrad_swirlVelExtV_ae P α s hs.1.le (hsT'.trans hT'_lt))] with x hx hx_mem
    rw [hx hx_mem]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsT', ite_eq_right_iff.mpr fun h ↦ absurd h hsT']
    exact abs_nonpos_iff.mp
      ((abs_cylH1GradInner_le (wu s).1 0).trans (by rw [norm_zero, mul_zero]))

private lemma integrable_convPairing_u_swirlVel_tr (P : AnnularBump) (α : ℝ)
    {u : Spacetime3 → Vec3}
    (hu_aes : AEStronglyMeasurable u (cylDomainMeas.prod (timeIntervalMeas P.T)))
    {Cu : ℝ} (hCu : ∀ t ∈ Icc 0 P.T,
      ∃ ht : CylH, ((ht.1 : Vec3 → Vec3) =ᵐ[cylDomainMeas] fun x ↦ u (x, t)) ∧ ‖ht‖ ≤ Cu)
    {T' : ℝ} (hT'_lt : T' < P.T) :
    Integrable
      (fun s ↦ if s < T' then
        ∫ x in cylinderSet,
          convPairing (u (x, s)) (velGradOfField (fun y ↦ swirlVel P α (y, s)) x)
        else 0)
      (timeIntervalMeas P.T) := by
  let T'' : ℝ := (T' + P.T) / 2
  have hT''_lt : T'' < P.T := by dsimp [T'']; linarith
  have hT'_lt'' : T' < T'' := by dsimp [T'']; linarith
  have hv_s : ContDiffOn ℝ 1 (swirlVel P α) (univ ×ˢ Iio T'') :=
    (contDiffOn_swirlVel_spacetime α hT''_lt).of_le (WithTop.coe_le_coe.mpr le_top)
  have hopen : IsOpen (univ ×ˢ Iio T'' : Set Spacetime3) := isOpen_univ.prod isOpen_Iio
  have hg_cd : ContinuousOn
      (fun z : Spacetime3 ↦ velGradOfField (fun y ↦ swirlVel P α (y, z.2)) z.1)
      (univ ×ˢ Iio T'') := by
    rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
    have hfd := (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hv_s
      ).continuousOn_fderiv_of_isOpen hopen le_rfl).clm_apply
      (continuousOn_const (c := ContinuousLinearMap.inl ℝ Vec3 ℝ (single j (1 : ℝ))))
    refine hfd.congr fun z hz ↦ ?_
    rw [velGradOfField_def, gradient]
    have hproj : ((toDual ℝ Vec3).symm (fderiv ℝ (fun y ↦ swirlVel P α (y, z.2) i) z.1)) j =
        fderiv ℝ (fun y ↦ swirlVel P α (y, z.2) i) z.1 (single j (1 : ℝ)) := by
      have h1 : ⟪(toDual ℝ Vec3).symm (fderiv ℝ (fun y ↦ swirlVel P α (y, z.2) i) z.1),
          single j (1 : ℝ)⟫_ℝ =
          fderiv ℝ (fun y ↦ swirlVel P α (y, z.2) i) z.1 (single j (1 : ℝ)) := by
        rw [toDual_symm_apply]
      rw [← h1, PiLp.inner_apply, Fin.sum_univ_three]
      fin_cases j <;> simp
    rw [hproj]
    have hdiff : DifferentiableAt ℝ (fun q : Spacetime3 ↦ swirlVel P α q i) (z.1, z.2) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hv_s).differentiableOn
        one_ne_zero).differentiableAt (hopen.mem_nhds ⟨mem_univ _, hz.2⟩)
    have hline : HasFDerivAt (fun y : Vec3 ↦ (y, z.2))
        (ContinuousLinearMap.inl ℝ Vec3 ℝ) z.1 :=
      (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
    exact congrArg (fun L : Vec3 →L[ℝ] ℝ ↦ L (single j (1 : ℝ)))
      (hdiff.hasFDerivAt.comp z.1 hline).fderiv
  have hgnorm_cont : ContinuousOn
      (fun z : Spacetime3 ↦ velGradNorm (velGradOfField (fun y ↦ swirlVel P α (y, z.2)) z.1))
      (univ ×ˢ Iio T'') :=
    (Real.continuous_sqrt.comp_continuousOn (continuousOn_sum_fin3 fun i ↦
      continuousOn_sum_fin3 fun j ↦
        (((continuous_apply j).comp_continuousOn
          ((continuous_apply i).comp_continuousOn hg_cd)).pow 2))).congr fun _ _ ↦ rfl
  obtain ⟨Mg, hMg⟩ :=
    (isCompact_cylinderClosure.prod (isCompact_Icc (a := 0) (b := T'))).exists_bound_of_continuousOn
      (hgnorm_cont.mono fun _ hz ↦ ⟨mem_univ _, lt_of_le_of_lt hz.2.2 hT'_lt''⟩)
  have haes_g : AEStronglyMeasurable
      (fun z : Spacetime3 ↦
        if z.2 < T' then velGradOfField (fun y ↦ swirlVel P α (y, z.2)) z.1 else 0)
      (cylDomainMeas.prod (timeIntervalMeas P.T)) := by
    have hmeas_s : MeasurableSet (univ ×ˢ Iio T' : Set Spacetime3) :=
      MeasurableSet.univ.prod measurableSet_Iio
    have heq : (fun z : Spacetime3 ↦
        if z.2 < T' then velGradOfField (fun y ↦ swirlVel P α (y, z.2)) z.1 else 0) =
        (univ ×ˢ Iio T').indicator
          (fun z ↦ velGradOfField (fun y ↦ swirlVel P α (y, z.2)) z.1) := by
      ext z; by_cases hz : z.2 < T' <;> simp [hz]
    rw [heq]
    have hg_sub : ContinuousOn
        (fun z : Spacetime3 ↦ velGradOfField (fun y ↦ swirlVel P α (y, z.2)) z.1)
        (univ ×ˢ Iio T' : Set Spacetime3) :=
      hg_cd.mono fun _ hz ↦ ⟨mem_univ _, hz.2.trans hT'_lt''⟩
    have hmeas_le : cylDomainMeas.prod (timeIntervalMeas P.T) ≤
        (volume : Measure Vec3).prod (volume : Measure ℝ) :=
      Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
    exact ((aestronglyMeasurable_indicator_iff hmeas_s).mpr
      (hg_sub.aestronglyMeasurable hmeas_s)).mono_measure hmeas_le
  have haes_pair : AEStronglyMeasurable
      (fun z : Spacetime3 ↦ convPairing (u z)
        (if z.2 < T' then velGradOfField (fun y ↦ swirlVel P α (y, z.2)) z.1 else 0))
      (cylDomainMeas.prod (timeIntervalMeas P.T)) := by
    change AEStronglyMeasurable
      (fun z : Spacetime3 ↦ ∑ i : Fin 3, ∑ j : Fin 3,
        u z i * u z j *
          (if z.2 < T' then velGradOfField (fun y ↦ swirlVel P α (y, z.2)) z.1 else 0) i j)
      (cylDomainMeas.prod (timeIntervalMeas P.T))
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
    have hui : AEStronglyMeasurable (fun z : Spacetime3 ↦ u z i)
        (cylDomainMeas.prod (timeIntervalMeas P.T)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hu_aes
    have huj : AEStronglyMeasurable (fun z : Spacetime3 ↦ u z j)
        (cylDomainMeas.prod (timeIntervalMeas P.T)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable hu_aes
    have hgij : AEStronglyMeasurable
        (fun z : Spacetime3 ↦
          (if z.2 < T' then velGradOfField (fun y ↦ swirlVel P α (y, z.2)) z.1 else 0) i j)
        (cylDomainMeas.prod (timeIntervalMeas P.T)) :=
      ((continuous_apply (A := fun _ : Fin 3 ↦ ℝ) j).comp
        (continuous_apply (A := fun _ : Fin 3 ↦ Fin 3 → ℝ) i)).comp_aestronglyMeasurable haes_g
    exact (hui.mul huj).mul hgij
  have haes_swap : AEStronglyMeasurable
      (fun p : ℝ × Vec3 ↦ convPairing (u (p.2, p.1))
        (if p.1 < T' then velGradOfField (fun y ↦ swirlVel P α (y, p.1)) p.2 else 0))
      ((timeIntervalMeas P.T).prod cylDomainMeas) :=
    haes_pair.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
  have haes_int : AEStronglyMeasurable
      (fun s ↦ if s < T' then
        ∫ x in cylinderSet,
          convPairing (u (x, s)) (velGradOfField (fun y ↦ swirlVel P α (y, s)) x)
        else 0)
      (timeIntervalMeas P.T) :=
    haes_swap.integral_prod_right'.congr (Filter.Eventually.of_forall fun s ↦ by
      rw [cylDomainMeas_def]; by_cases hs : s < T' <;> simp [hs])
  let Bc : ℝ := max 0 Mg * max 0 Cu ^ 2
  refine (integrable_const Bc).mono' haes_int ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_eq_abs]
  by_cases hsT' : s < T'
  · obtain ⟨hs_H, hae_s, hnorm_s⟩ := hCu s ⟨hs.1.le, hs.2.le⟩
    have hu_mem : MemLp (fun x ↦ u (x, s)) 2 cylDomainMeas := (Lp.memLp hs_H.1).ae_eq hae_s
    have hu_sq : ∫ x in cylinderSet, ‖u (x, s)‖ ^ 2 ≤ max 0 Cu ^ 2 := by
      have h1 : ∫ x in cylinderSet, ‖u (x, s)‖ ^ 2 = ‖hs_H.1‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hae_s] with x hx
        rw [hx, real_inner_self_eq_norm_sq]
      rw [h1]
      exact pow_le_pow_left₀ (norm_nonneg _) (hnorm_s.trans (le_max_right 0 Cu)) 2
    have htop_le :
        (eLpNorm (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVel P α (y, s)) x))
          (∞ : ℝ≥0∞) cylDomainMeas).toReal ≤ max 0 Mg := by
      have haes_s : AEStronglyMeasurable
          (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVel P α (y, s)) x))
          cylDomainMeas :=
        ((hgnorm_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun _ _ ↦ ⟨mem_univ _, hsT'.trans hT'_lt''⟩)).aestronglyMeasurable
          measurableSet_cylinderSet)
      have h0 :
          eLpNorm (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVel P α (y, s)) x))
            (∞ : ℝ≥0∞) cylDomainMeas ≤ ENNReal.ofReal (max 0 Mg) := by
        rw [eLpNorm_exponent_top haes_s]
        refine eLpNormEssSup_le_of_ae_bound ?_
        filter_upwards [ae_restrict_mem measurableSet_cylinderSet] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (velGradNorm_nonneg _)]
        have hMg_xs := hMg (x, s) ⟨cylinderSet_subset_cylinderClosure hx, ⟨hs.1.le, hsT'.le⟩⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (velGradNorm_nonneg _)] at hMg_xs
        exact hMg_xs.trans (le_max_right 0 Mg)
      calc (eLpNorm (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVel P α (y, s)) x))
            (∞ : ℝ≥0∞) cylDomainMeas).toReal
          ≤ (ENNReal.ofReal (max 0 Mg)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h0
        _ = max 0 Mg := ENNReal.toReal_ofReal (le_max_left 0 Mg)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hsT' h]
    calc |∫ x in cylinderSet,
            convPairing (u (x, s)) (velGradOfField (fun y ↦ swirlVel P α (y, s)) x)|
        ≤ (eLpNorm (fun x ↦ velGradNorm (velGradOfField (fun y ↦ swirlVel P α (y, s)) x))
            (∞ : ℝ≥0∞) cylDomainMeas).toReal * ∫ x in cylinderSet, ‖u (x, s)‖ ^ 2 :=
          abs_setIntegral_convPairing_le_eLpNorm_top isOpen_univ (subset_univ _)
            ((contDiff_swirlVel_space α (hsT'.trans hT'_lt)).contDiffOn.of_le
              (WithTop.coe_le_coe.mpr le_top)) hu_mem
      _ ≤ max 0 Mg * max 0 Cu ^ 2 :=
          mul_le_mul htop_le hu_sq (integral_nonneg fun _ ↦ sq_nonneg _) (le_max_left 0 Mg)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsT', abs_zero]
    exact mul_nonneg (le_max_left 0 Mg) (sq_nonneg _)

/-! ### 4. Weak--strong identity and inequality `\eqref{eq:weak-strong}` -/

/-- Passage to the limit $\varepsilon \downarrow 0$ in the weak formulation tested against
$\varphi_\varepsilon(x, s) = \chi_\varepsilon(s) v(x, s)$ for $0 < t < T$. -/
private lemma swirlVelExt_weak_strong_limit_Ioo (P : AnnularBump) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {u : Spacetime3 → Vec3}
    (hu : IsLerayHopfSolution P.T (swirlVel0 P α) (swirlForce P α) u)
    {wu : ℝ → CylV}
    (hwu_aes : AEStronglyMeasurable wu (timeIntervalMeas P.T))
    (hwu_int : Integrable (fun t ↦ ‖wu t‖ ^ 2) (timeIntervalMeas P.T))
    (hu_weak : ∀ φ : Spacetime3 → Vec3, IsAdmissibleTestField P.T φ →
      Integrable (fun z ↦ ⟪swirlForce P α z, φ z⟫_ℝ)
        (cylDomainMeas.prod (timeIntervalMeas P.T)) ∧
      -(∫ t in Ioo 0 P.T, ∫ x in cylinderSet, ⟪u (x, t), deriv (fun s ↦ φ (x, s)) t⟫_ℝ) +
        (∫ t in Ioo 0 P.T, ∫ x in cylinderSet,
          velGradPairing (weakGrad (wu t).1 x) (velGradOfField (fun y ↦ φ (y, t)) x)) -
        (∫ t in Ioo 0 P.T, ∫ x in cylinderSet,
          convPairing (u (x, t)) (velGradOfField (fun y ↦ φ (y, t)) x)) =
        (∫ x in cylinderSet, ⟪swirlVel0 P α x, φ (x, 0)⟫_ℝ) +
        (∫ t in Ioo 0 P.T, ∫ x in cylinderSet, ⟪swirlForce P α (x, t), φ (x, t)⟫_ℝ))
    {t : ℝ} (ht0 : 0 < t) (htT : t < P.T) :
    (∫ x in cylinderSet, ⟪u (x, t), swirlVelExt P α (x, t)⟫_ℝ) -
      (∫ s in Ioo 0 t, ∫ x in cylinderSet,
        ⟪u (x, s), deriv (fun τ ↦ swirlVel P α (x, τ)) s⟫_ℝ) +
      (∫ s in Ioo 0 t, ∫ x in cylinderSet,
        velGradPairing (weakGrad (wu s).1 x) (velGradOfField (fun y ↦ swirlVel P α (y, s)) x)) -
      (∫ s in Ioo 0 t, ∫ x in cylinderSet,
        convPairing (u (x, s)) (velGradOfField (fun y ↦ swirlVel P α (y, s)) x)) =
    (∫ x in cylinderSet, ‖swirlVel0 P α x‖ ^ 2) +
      (∫ s in Ioo 0 t, ∫ x in cylinderSet,
        ⟪swirlForce P α (x, s), swirlVelExt P α (x, s)⟫_ℝ) := by
  have hu_aes : AEStronglyMeasurable u (cylDomainMeas.prod (timeIntervalMeas P.T)) := hu.2.2.2.1
  have ⟨Cu, hCu⟩ := hu.2.2.2.2.1
  let T' : ℝ := (t + P.T) / 2
  have hT'_lt : T' < P.T := by dsimp [T']; linarith
  have ht_lt : t < T' := by dsimp [T']; linarith
  let g (s : ℝ) : ℝ := ∫ x in cylinderSet, ⟪u (x, s), swirlVelExt P α (x, s)⟫_ℝ
  let I_dtv_tr (s : ℝ) : ℝ := if s < T' then
    ∫ x in cylinderSet, ⟪u (x, s), deriv (fun τ ↦ swirlVel P α (x, τ)) s⟫_ℝ else 0
  let I_grad_tr (s : ℝ) : ℝ := if s < T' then
    ∫ x in cylinderSet,
      velGradPairing (weakGrad (wu s).1 x) (velGradOfField (fun y ↦ swirlVel P α (y, s)) x)
    else 0
  let I_conv_tr (s : ℝ) : ℝ := if s < T' then
    ∫ x in cylinderSet,
      convPairing (u (x, s)) (velGradOfField (fun y ↦ swirlVel P α (y, s)) x)
    else 0
  let I_fv_tr (s : ℝ) : ℝ := if s < T' then
    ∫ x in cylinderSet, ⟪swirlForce P α (x, s), swirlVelExt P α (x, s)⟫_ℝ else 0
  have hint_dtv : Integrable I_dtv_tr (timeIntervalMeas P.T) :=
    integrable_u_inner_deriv_swirlVel_tr P α hu_aes hCu hT'_lt
  have hint_grad : Integrable I_grad_tr (timeIntervalMeas P.T) :=
    integrable_grad_pairing_wu_swirlVel_tr P hα0 hα1 hwu_aes hwu_int hT'_lt
  have hint_conv : Integrable I_conv_tr (timeIntervalMeas P.T) :=
    integrable_convPairing_u_swirlVel_tr P α hu_aes hCu hT'_lt
  have hint_fv : Integrable I_fv_tr (timeIntervalMeas P.T) := by
    have hmp : MeasurePreserving (MeasurableEquiv.prodComm : Spacetime3 ≃ᵐ ℝ × Vec3)
        (cylDomainMeas.prod (timeIntervalMeas P.T))
        ((timeIntervalMeas P.T).prod cylDomainMeas) :=
      Measure.measurePreserving_swap
    have hfv_int' : Integrable
        ((fun p : ℝ × Vec3 ↦
            ⟪swirlForce P α (p.2, p.1), swirlVelExt P α (p.2, p.1)⟫_ℝ) ∘
          ⇑MeasurableEquiv.prodComm)
        (cylDomainMeas.prod (timeIntervalMeas P.T)) :=
      integrable_force_inner_swirlVelExt P hα0 hα1
    have hint_all : Integrable
        (fun s ↦ ∫ x in cylinderSet, ⟪swirlForce P α (x, s), swirlVelExt P α (x, s)⟫_ℝ)
        (timeIntervalMeas P.T) :=
      ((hmp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mp
        hfv_int').integral_prod_left
    have haes_ind : AEStronglyMeasurable I_fv_tr (timeIntervalMeas P.T) := by
      have heq : I_fv_tr = (Iio T').indicator
          (fun s ↦ ∫ x in cylinderSet, ⟪swirlForce P α (x, s), swirlVelExt P α (x, s)⟫_ℝ) := by
        ext s; dsimp [I_fv_tr]; by_cases hs : s < T' <;> simp [hs]
      rw [heq]
      exact hint_all.aestronglyMeasurable.indicator measurableSet_Iio
    refine hint_all.norm.mono' haes_ind ?_
    filter_upwards with s
    dsimp [I_fv_tr]
    by_cases hs : s < T' <;> simp [hs]
  have hweak_cut : ∀ ε ∈ Ioo 0 t,
      (∫ s in Ioo 0 P.T, (-deriv (cutoffFn t ε) s) * g s) -
        (∫ s in Ioo 0 P.T, cutoffFn t ε s * I_dtv_tr s) +
        (∫ s in Ioo 0 P.T, cutoffFn t ε s * I_grad_tr s) -
        (∫ s in Ioo 0 P.T, cutoffFn t ε s * I_conv_tr s) =
      (∫ x in cylinderSet, ‖swirlVel0 P α x‖ ^ 2) +
        (∫ s in Ioo 0 P.T, cutoffFn t ε s * I_fv_tr s) := by
    intro ε hε
    have hw := (hu_weak (cutoffSwirlTestField P α t ε)
      (cutoffSwirlTestField_isAdmissible P α ht0 htT hε.1)).2
    have hinit : ∫ x in cylinderSet,
        ⟪swirlVel0 P α x, cutoffSwirlTestField P α t ε (x, 0)⟫_ℝ =
        ∫ x in cylinderSet, ‖swirlVel0 P α x‖ ^ 2 := by
      refine setIntegral_congr_fun measurableSet_cylinderSet fun x _ ↦ ?_
      have hc0 : cutoffFn t ε 0 = 1 := cutoffFn_of_le_sub hε.1 (by linarith [hε.2])
      simp [cutoffSwirlTestField, hc0, swirlVel0_def]
    have h1 : -(∫ s in Ioo 0 P.T, ∫ x in cylinderSet,
        ⟪u (x, s), deriv (fun τ ↦ cutoffSwirlTestField P α t ε (x, τ)) s⟫_ℝ) =
        (∫ s in Ioo 0 P.T, (-deriv (cutoffFn t ε) s) * g s) -
          (∫ s in Ioo 0 P.T, cutoffFn t ε s * I_dtv_tr s) := by
      have hint_g : Integrable (fun s ↦ (-deriv (cutoffFn t ε) s) * g s)
          (timeIntervalMeas P.T) :=
        (((contDiff_cutoffFn t ε).continuous_deriv (by decide)).neg.continuousOn.mul
          (hu_inner_swirlVelExt_continuousOn P hα0 hα1 hu)).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      have hint_d : Integrable (fun s ↦ cutoffFn t ε s * I_dtv_tr s) (timeIntervalMeas P.T) := by
        refine hint_dtv.norm.mono'
          ((contDiff_cutoffFn t ε).continuous.aestronglyMeasurable.mul
            hint_dtv.aestronglyMeasurable) ?_
        filter_upwards with s
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutoffFn_nonneg t ε s)]
        exact mul_le_of_le_one_left (abs_nonneg (I_dtv_tr s)) (cutoffFn_le_one t ε s)
      have hsub_int :
          (∫ s in Ioo 0 P.T, ((-deriv (cutoffFn t ε) s) * g s - cutoffFn t ε s * I_dtv_tr s)) =
          (∫ s in Ioo 0 P.T, (-deriv (cutoffFn t ε) s) * g s) -
            (∫ s in Ioo 0 P.T, cutoffFn t ε s * I_dtv_tr s) :=
        integral_sub hint_g hint_d
      rw [← integral_neg, ← hsub_int]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      by_cases hsT' : s < T'
      · have hdiff_v (x : Vec3) : DifferentiableAt ℝ (fun τ ↦ swirlVel P α (x, τ)) s :=
          ((contDiffOn_swirlVel_spacetime α hT'_lt).differentiableOn (by simp) |>.differentiableAt
            ((isOpen_univ.prod isOpen_Iio).mem_nhds ⟨mem_univ x, mem_Iio.mpr hsT'⟩)).comp s
            ((differentiableAt_const x).prodMk differentiableAt_id)
        have hderiv_s (x : Vec3) :
            deriv (fun τ ↦ cutoffSwirlTestField P α t ε (x, τ)) s =
              deriv (cutoffFn t ε) s • swirlVel P α (x, s) +
                cutoffFn t ε s • deriv (fun τ ↦ swirlVel P α (x, τ)) s := by
          have h1 := ((hasDerivAt_cutoffFn t ε s).smul (hdiff_v x).hasDerivAt).deriv
          rw [← deriv_cutoffFn_eq, add_comm] at h1
          exact h1
        obtain ⟨hs_H, hae_s, _⟩ := hCu s ⟨hs.1.le, hs.2.le⟩
        have hu_mem : MemLp (fun x ↦ u (x, s)) 2 cylDomainMeas := (Lp.memLp hs_H.1).ae_eq hae_s
        have hv_mem : MemLp (fun x ↦ swirlVelExt P α (x, s)) 2 cylDomainMeas :=
          swirlVelExt_memLp_slice P hα0 hα1 hs.2.le
        have hdt_mem : MemLp (fun x ↦ deriv (fun τ ↦ swirlVel P α (x, τ)) s) 2 cylDomainMeas := by
          have hv_s1 : ContDiffOn ℝ 1 (swirlVel P α) (univ ×ˢ Iio T') :=
            (contDiffOn_swirlVel_spacetime α hT'_lt).of_le (WithTop.coe_le_coe.mpr le_top)
          have hdtv_c : ContinuousOn
              (fun z : Spacetime3 ↦ deriv (fun τ ↦ swirlVel P α (z.1, τ)) z.2)
              (univ ×ˢ Iio T') := by
            have hfd := (hv_s1.continuousOn_fderiv_of_isOpen
              (isOpen_univ.prod isOpen_Iio) le_rfl).clm_apply
              (continuousOn_const (c := ((0 : Vec3), (1 : ℝ))))
            refine hfd.congr fun z hz ↦ ?_
            have hdiff : DifferentiableAt ℝ (swirlVel P α) (z.1, z.2) :=
              (hv_s1.differentiableOn one_ne_zero).differentiableAt
                ((isOpen_univ.prod isOpen_Iio).mem_nhds ⟨mem_univ _, hz.2⟩)
            have hline : HasDerivAt (fun τ : ℝ ↦ (z.1, τ)) ((0 : Vec3), (1 : ℝ)) z.2 :=
              (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
            exact (hdiff.hasFDerivAt.comp_hasDerivAt z.2 hline).deriv
          obtain ⟨M0, hM0⟩ := isCompact_cylinderClosure.exists_bound_of_continuousOn
            (hdtv_c.comp (continuous_id.prodMk continuous_const).continuousOn
              (fun _ _ ↦ ⟨mem_univ _, hsT'⟩))
          refine MemLp.of_bound
            ((hdtv_c.comp (continuous_id.prodMk continuous_const).continuousOn
              (fun _ _ ↦ ⟨mem_univ _, hsT'⟩)).aestronglyMeasurable measurableSet_cylinderSet)
            (max 0 M0) ?_
          filter_upwards [ae_restrict_mem measurableSet_cylinderSet] with x hx
          exact (hM0 x (cylinderSet_subset_cylinderClosure hx)).trans (le_max_right 0 M0)
        have hint_a : IntegrableOn
            (fun x ↦ (-deriv (cutoffFn t ε) s) * ⟪u (x, s), swirlVelExt P α (x, s)⟫_ℝ)
            cylinderSet volume := by
          refine (((hu_mem.integrable_norm_pow two_ne_zero).add
            (hv_mem.integrable_norm_pow two_ne_zero)).const_mul
            |deriv (cutoffFn t ε) s|).mono'
            (AEStronglyMeasurable.const_mul (hu_mem.aestronglyMeasurable.inner
              hv_mem.aestronglyMeasurable) _) ?_
          filter_upwards [ae_restrict_mem measurableSet_cylinderSet] with x _
          rw [Real.norm_eq_abs, abs_mul, abs_neg]
          calc |deriv (cutoffFn t ε) s| * |⟪u (x, s), swirlVelExt P α (x, s)⟫_ℝ|
              ≤ |deriv (cutoffFn t ε) s| * (‖u (x, s)‖ * ‖swirlVelExt P α (x, s)‖) :=
                mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
            _ ≤ |deriv (cutoffFn t ε) s| * (‖u (x, s)‖ ^ 2 + ‖swirlVelExt P α (x, s)‖ ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (by nlinarith [sq_nonneg (‖u (x, s)‖ - ‖swirlVelExt P α (x, s)‖)]) (abs_nonneg _)
        have hint_b : IntegrableOn
            (fun x ↦ cutoffFn t ε s * ⟪u (x, s), deriv (fun τ ↦ swirlVel P α (x, τ)) s⟫_ℝ)
            cylinderSet volume := by
          refine (((hu_mem.integrable_norm_pow two_ne_zero).add
            (hdt_mem.integrable_norm_pow two_ne_zero)).const_mul (cutoffFn t ε s)).mono'
            (AEStronglyMeasurable.const_mul (hu_mem.aestronglyMeasurable.inner
              hdt_mem.aestronglyMeasurable) _) ?_
          filter_upwards [ae_restrict_mem measurableSet_cylinderSet] with x _
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutoffFn_nonneg t ε s)]
          calc cutoffFn t ε s * |⟪u (x, s), deriv (fun τ ↦ swirlVel P α (x, τ)) s⟫_ℝ|
              ≤ cutoffFn t ε s * (‖u (x, s)‖ * ‖deriv (fun τ ↦ swirlVel P α (x, τ)) s‖) :=
                mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (cutoffFn_nonneg t ε s)
            _ ≤ cutoffFn t ε s *
                  (‖u (x, s)‖ ^ 2 + ‖deriv (fun τ ↦ swirlVel P α (x, τ)) s‖ ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (by nlinarith [sq_nonneg (‖u (x, s)‖ - ‖deriv (fun τ ↦ swirlVel P α (x, τ)) s‖)])
                  (cutoffFn_nonneg t ε s)
        have hpt : ∀ x ∈ cylinderSet,
            -⟪u (x, s), deriv (fun τ ↦ cutoffSwirlTestField P α t ε (x, τ)) s⟫_ℝ =
              (-deriv (cutoffFn t ε) s) * ⟪u (x, s), swirlVelExt P α (x, s)⟫_ℝ -
                cutoffFn t ε s * ⟪u (x, s), deriv (fun τ ↦ swirlVel P α (x, τ)) s⟫_ℝ := by
          intro x _
          rw [hderiv_s x, inner_add_right, inner_smul_right, inner_smul_right,
            swirlVelExt_of_lt (hsT'.trans hT'_lt)]
          ring
        dsimp only [g, I_dtv_tr]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hsT' h, ← integral_neg,
          setIntegral_congr_fun measurableSet_cylinderSet hpt,
          integral_sub hint_a hint_b, integral_const_mul, integral_const_mul]
      · have h0_cut : cutoffFn t ε s = 0 := cutoffFn_of_ge hε.1 (by linarith)
        have h0_der : deriv (cutoffFn t ε) s = 0 := deriv_cutoffFn_eq_zero_of_gt hε.1 (by linarith)
        have hderiv_0 : ∀ x : Vec3,
            deriv (fun τ ↦ cutoffSwirlTestField P α t ε (x, τ)) s = 0 := by
          intro x
          have hev : (fun τ ↦ cutoffSwirlTestField P α t ε (x, τ)) =ᶠ[𝓝 s] fun _ ↦ (0 : Vec3) := by
            filter_upwards [lt_mem_nhds (show t < s by linarith)] with τ hτ
            have hc0 : cutoffFn t ε τ = 0 := cutoffFn_of_ge hε.1 hτ.le
            simp only [cutoffSwirlTestField, hc0, zero_smul]
          rw [hev.deriv_eq, deriv_const]
        dsimp only [I_dtv_tr]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsT', h0_cut, h0_der, neg_zero, zero_mul,
          zero_mul, sub_zero]
        simp only [hderiv_0, inner_zero_right, integral_zero, neg_zero]
    have hvg_smul (c : ℝ) (f : Vec3 → Vec3) (x : Vec3) :
        velGradOfField (fun y ↦ c • f y) x = c • velGradOfField f x := by
      ext i j
      simp only [velGradOfField_def, PiLp.smul_apply, smul_eq_mul, gradient,
        Pi.smul_apply]
      by_cases hd : DifferentiableAt ℝ (fun y ↦ (f y).ofLp i) x
      · have hfd : fderiv ℝ (fun y ↦ c * (f y).ofLp i) x =
            c • fderiv ℝ (fun y ↦ (f y).ofLp i) x :=
          (hd.hasFDerivAt.const_mul c).fderiv
        rw [hfd, map_smul, PiLp.smul_apply, smul_eq_mul]
      · by_cases hc : c = 0
        · simp [hc]
        · have hnd : ¬DifferentiableAt ℝ (fun y ↦ c * (f y).ofLp i) x := by
            intro hdiff
            apply hd
            have heq : (fun y ↦ (f y).ofLp i) = fun y ↦ c⁻¹ * (c * (f y).ofLp i) := by
              ext y; field_simp [hc]
            rw [heq]
            exact hdiff.const_mul c⁻¹
          rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd]
          simp
    have hvg0 : ∀ x : Vec3, velGradOfField (fun _ : Vec3 ↦ (0 : Vec3)) x = 0 := fun x ↦ by
      ext i j; simp [velGradOfField_def, gradient]
    have h2 : (∫ s in Ioo 0 P.T, ∫ x in cylinderSet,
        velGradPairing (weakGrad (wu s).1 x)
          (velGradOfField (fun y ↦ cutoffSwirlTestField P α t ε (y, s)) x)) =
        ∫ s in Ioo 0 P.T, cutoffFn t ε s * I_grad_tr s := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hcut_f : (fun y ↦ cutoffSwirlTestField P α t ε (y, s)) =
          fun y ↦ cutoffFn t ε s • swirlVel P α (y, s) := by
        ext y; simp [cutoffSwirlTestField]
      rw [hcut_f]
      by_cases hsT' : s < T'
      · dsimp only [I_grad_tr]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hsT' h, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_cylinderSet fun x _ ↦ ?_
        rw [hvg_smul]
        simp only [velGradPairing_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      · dsimp only [I_grad_tr]
        have hc0 : cutoffFn t ε s = 0 := cutoffFn_of_ge hε.1 (by linarith)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsT', hc0, zero_mul]
        simp only [zero_smul, hvg0, velGradPairing_apply, Pi.zero_apply, mul_zero,
          Finset.sum_const_zero, integral_zero]
    have h3 : (∫ s in Ioo 0 P.T, ∫ x in cylinderSet,
        convPairing (u (x, s))
          (velGradOfField (fun y ↦ cutoffSwirlTestField P α t ε (y, s)) x)) =
        ∫ s in Ioo 0 P.T, cutoffFn t ε s * I_conv_tr s := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hcut_f : (fun y ↦ cutoffSwirlTestField P α t ε (y, s)) =
          fun y ↦ cutoffFn t ε s • swirlVel P α (y, s) := by
        ext y; simp [cutoffSwirlTestField]
      rw [hcut_f]
      by_cases hsT' : s < T'
      · dsimp only [I_conv_tr]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hsT' h, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_cylinderSet fun x _ ↦ ?_
        rw [hvg_smul]
        simp only [convPairing_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      · dsimp only [I_conv_tr]
        have hc0 : cutoffFn t ε s = 0 := cutoffFn_of_ge hε.1 (by linarith)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsT', hc0, zero_mul]
        simp only [zero_smul, hvg0, convPairing_apply, Pi.zero_apply, mul_zero,
          Finset.sum_const_zero, integral_zero]
    have h4 : (∫ s in Ioo 0 P.T, ∫ x in cylinderSet,
        ⟪swirlForce P α (x, s), cutoffSwirlTestField P α t ε (x, s)⟫_ℝ) =
        ∫ s in Ioo 0 P.T, cutoffFn t ε s * I_fv_tr s := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      by_cases hsT' : s < T'
      · dsimp only [I_fv_tr]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hsT' h, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_cylinderSet fun x _ ↦ ?_
        simp [cutoffSwirlTestField, inner_smul_right, swirlVelExt_of_lt (hsT'.trans hT'_lt)]
      · dsimp only [I_fv_tr]
        have hc0 : cutoffFn t ε s = 0 := cutoffFn_of_ge hε.1 (by linarith)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsT', hc0, zero_mul]
        have hcut0 : ∀ x : Vec3, cutoffSwirlTestField P α t ε (x, s) = 0 := fun x ↦ by
          simp [cutoffSwirlTestField, hc0]
        simp only [hcut0, inner_zero_right, integral_zero]
    rw [hinit, h1, h2, h3, h4] at hw
    exact hw
  -- Pass `ε → 0` in `𝓝[>] 0`
  have hlim1 := tendsto_neg_deriv_cutoff_mul ht0 htT
    (hu_inner_swirlVelExt_continuousOn P hα0 hα1 hu)
  have hlim2 := tendsto_cutoffFn_mul_integral ht0 htT hint_dtv
  have hlim3 := tendsto_cutoffFn_mul_integral ht0 htT hint_grad
  have hlim4 := tendsto_cutoffFn_mul_integral ht0 htT hint_conv
  have hlim5 := tendsto_cutoffFn_mul_integral ht0 htT hint_fv
  have heq_ev :
      (fun ε ↦ (∫ s in Ioo 0 P.T, (-deriv (cutoffFn t ε) s) * g s) -
        (∫ s in Ioo 0 P.T, cutoffFn t ε s * I_dtv_tr s) +
        (∫ s in Ioo 0 P.T, cutoffFn t ε s * I_grad_tr s) -
        (∫ s in Ioo 0 P.T, cutoffFn t ε s * I_conv_tr s)) =ᶠ[𝓝[>] 0]
      (fun ε ↦ (∫ x in cylinderSet, ‖swirlVel0 P α x‖ ^ 2) +
        (∫ s in Ioo 0 P.T, cutoffFn t ε s * I_fv_tr s)) := by
    filter_upwards [Ioo_mem_nhdsGT ht0] with ε hε
    exact hweak_cut ε hε
  have hfin := tendsto_nhds_unique
    (((hlim1.sub hlim2).add hlim3).sub hlim4 |>.congr' heq_ev)
    (tendsto_const_nhds.add hlim5)
  have heq_tr (f : ℝ → ℝ) : (∫ s in Ioo 0 t, if s < T' then f s else 0) = ∫ s in Ioo 0 t, f s :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (hs.2.trans ht_lt) h
  dsimp only [I_dtv_tr, I_grad_tr, I_conv_tr, I_fv_tr] at hfin
  rw [heq_tr, heq_tr, heq_tr, heq_tr] at hfin
  exact hfin

/-- Convective slice identity at $s \in (0, T)$ where $u(\cdot, s) = h_1\text{ToL2}(w_u(s))$. -/
private lemma swirlVelExt_weak_strong_conv_slice (P : AnnularBump) {α : ℝ}
    {u : Spacetime3 → Vec3} {wu : ℝ → CylV} {s : ℝ} (hs0 : 0 < s) (hsT : s < P.T)
    (hws : ((h1ToL2 (wu s)).1 : Vec3 → Vec3) =ᵐ[cylDomainMeas] fun x ↦ u (x, s)) :
    (∫ x in cylinderSet,
      ⟪u (x, s), TauCeti.PDE.directionalConvection (fun y ↦ swirlVel P α (y, s))
        (fun y ↦ swirlVel P α (y, s)) x⟫_ℝ) -
    (∫ x in cylinderSet,
      convPairing (u (x, s)) (velGradOfField (fun y ↦ swirlVel P α (y, s)) x)) =
    -(∫ x in cylinderSet,
      convPairing (u (x, s) - swirlVelExt P α (x, s))
        (velGradOfField (fun y ↦ swirlVel P α (y, s)) x)) := by
  let vs : scriptV := ⟨fun x ↦ swirlVel P α (x, s), swirlVel_mem_scriptV P α hs0.le hsT⟩
  have h0 := setIntegral_convectiveDifference_eq_neg_convPairing (h1ToL2 (wu s)) vs
  dsimp only [vs] at h0
  have ha : ∫ x in cylinderSet,
      ⟪u (x, s), TauCeti.PDE.directionalConvection (fun y ↦ swirlVel P α (y, s))
        (fun y ↦ swirlVel P α (y, s)) x⟫_ℝ =
      ∫ x in cylinderSet,
        ⟪((h1ToL2 (wu s)).1 : Vec3 → Vec3) x,
          TauCeti.PDE.directionalConvection (fun y ↦ swirlVel P α (y, s))
            (fun y ↦ swirlVel P α (y, s)) x⟫_ℝ := by
    refine setIntegral_congr_ae measurableSet_cylinderSet ?_
    filter_upwards [(ae_restrict_iff' measurableSet_cylinderSet).mp hws] with x hx hx_mem
    rw [hx hx_mem]
  have hb : ∫ x in cylinderSet,
      convPairing (u (x, s)) (velGradOfField (fun y ↦ swirlVel P α (y, s)) x) =
      ∫ x in cylinderSet,
        convPairing (((h1ToL2 (wu s)).1 : Vec3 → Vec3) x)
          (velGradOfField (fun y ↦ swirlVel P α (y, s)) x) := by
    refine setIntegral_congr_ae measurableSet_cylinderSet ?_
    filter_upwards [(ae_restrict_iff' measurableSet_cylinderSet).mp hws] with x hx hx_mem
    rw [hx hx_mem]
  have hc : ∫ x in cylinderSet,
      convPairing (u (x, s) - swirlVelExt P α (x, s))
        (velGradOfField (fun y ↦ swirlVel P α (y, s)) x) =
      ∫ x in cylinderSet,
        convPairing (((h1ToL2 (wu s)).1 : Vec3 → Vec3) x - swirlVel P α (x, s))
          (velGradOfField (fun y ↦ swirlVel P α (y, s)) x) := by
    refine setIntegral_congr_ae measurableSet_cylinderSet ?_
    filter_upwards [(ae_restrict_iff' measurableSet_cylinderSet).mp hws] with x hx hx_mem
    rw [hx hx_mem, swirlVelExt_of_lt hsT]
  linarith [ha, hb, hc, h0]

private lemma velGradPairing_comm (A B : VelGrad3) :
    velGradPairing A B = velGradPairing B A := by
  simp only [velGradPairing_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Pointwise Navier--Stokes momentum identity for the swirl velocity at time $s \in (0, T)$. -/
private lemma deriv_swirlVel_eq_ns_rhs (P : AnnularBump) (α : ℝ) {s : ℝ}
    (hs0 : 0 ≤ s) (hsT : s < P.T) {x : Vec3} (hx : x ∈ cylinderSet) :
    deriv (fun τ ↦ swirlVel P α (x, τ)) s =
      laplacian (fun y ↦ swirlVel P α (y, s)) x -
        TauCeti.PDE.directionalConvection (fun y ↦ swirlVel P α (y, s))
          (fun y ↦ swirlVel P α (y, s)) x -
        ∇ (fun y ↦ swirlPress P α (y, s)) x + swirlForce P α (x, s) := by
  obtain ⟨⟨hEqNS0, _⟩, _⟩ := swirl_isClassicalNS_and_Stokes (P := P) (α := α)
  obtain ⟨_, _, _, hEqNS⟩ := hEqNS0 s ⟨hs0, hsT⟩
  have h1 := (hEqNS x hx).2
  dsimp only [] at h1
  rw [one_smul] at h1
  have h2 : deriv (fun τ ↦ swirlVel P α (x, τ)) s =
      swirlForce P α (x, s) - ∇ (fun y ↦ swirlPress P α (y, s)) x +
        laplacian (fun y ↦ swirlVel P α (y, s)) x -
        TauCeti.PDE.directionalConvection (fun y ↦ swirlVel P α (y, s))
          (fun y ↦ swirlVel P α (y, s)) x :=
    eq_sub_of_add_eq (eq_add_of_sub_eq (eq_sub_of_add_eq h1))
  rw [h2]
  generalize laplacian (fun y ↦ swirlVel P α (y, s)) x = L,
    TauCeti.PDE.directionalConvection (fun y ↦ swirlVel P α (y, s))
      (fun y ↦ swirlVel P α (y, s)) x = C,
    ∇ (fun y ↦ swirlPress P α (y, s)) x = G,
    swirlForce P α (x, s) = F
  abel

/-- Viscous integration by parts at slice $s \in [0, T)$ for
$u(\cdot, s) = h_1\text{ToL2}(w_u(s))$. -/
private lemma integral_u_inner_laplacian_swirlVel (P : AnnularBump) {α : ℝ}
    {u : Spacetime3 → Vec3} {wu : ℝ → CylV} {s : ℝ} (hs0 : 0 ≤ s) (hsT : s < P.T)
    (hws : ((h1ToL2 (wu s)).1 : Vec3 → Vec3) =ᵐ[cylDomainMeas] fun x ↦ u (x, s)) :
    ∫ x in cylinderSet, ⟪u (x, s), laplacian (fun y ↦ swirlVel P α (y, s)) x⟫_ℝ =
      -cylH1GradInner (wu s).1 (swirlVelExtV P α s).1 := by
  obtain ⟨⟨_, hBdryNS⟩, _⟩ := swirl_isClassicalNS_and_Stokes (P := P) (α := α)
  have h0 := setIntegral_inner_laplacian_eq_neg_velGradPairing_of_mem_V
    isOpen_univ (subset_univ _)
    ((contDiff_swirlVel_space α hsT).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))
    (hBdryNS s ⟨hs0, hsT⟩) (wu s)
  have h1 : ∫ x in cylinderSet, ⟪u (x, s), laplacian (fun y ↦ swirlVel P α (y, s)) x⟫_ℝ =
      ∫ x in cylinderSet,
        ⟪((h1ToL2 (wu s)).1 : Vec3 → Vec3) x, laplacian (fun y ↦ swirlVel P α (y, s)) x⟫_ℝ := by
    refine setIntegral_congr_ae measurableSet_cylinderSet ?_
    filter_upwards [(ae_restrict_iff' measurableSet_cylinderSet).mp hws] with x hx hx_mem
    rw [hx hx_mem]
  have hcomm_lap :
      (∫ x in cylinderSet,
        ⟪((h1ToL2 (wu s)).1 : Vec3 → Vec3) x, laplacian (fun y ↦ swirlVel P α (y, s)) x⟫_ℝ) =
      ∫ x in cylinderSet,
        ⟪laplacian (fun y ↦ swirlVel P α (y, s)) x, ((h1ToL2 (wu s)).1 : Vec3 → Vec3) x⟫_ℝ :=
    setIntegral_congr_fun measurableSet_cylinderSet fun x _ ↦ real_inner_comm _ _
  rw [h1, hcomm_lap, h0, cylH1GradInner_eq_integral]
  congr 1
  refine setIntegral_congr_ae measurableSet_cylinderSet ?_
  filter_upwards [(ae_restrict_iff' measurableSet_cylinderSet).mp
    (weakGrad_swirlVelExtV_ae P α s hs0 hsT)] with x hx hx_mem
  rw [hx hx_mem]
  exact velGradPairing_comm _ _

/-- Time-derivative slice identity at $s \in (0, T)$ via the classical Navier--Stokes equation. -/
private lemma swirlVelExt_weak_strong_dt_slice (P : AnnularBump) {α : ℝ}
    {u : Spacetime3 → Vec3} {wu : ℝ → CylV} {s : ℝ} (hs0 : 0 < s) (hsT : s < P.T)
    (hws : ((h1ToL2 (wu s)).1 : Vec3 → Vec3) =ᵐ[cylDomainMeas] fun x ↦ u (x, s)) :
    ∫ x in cylinderSet, ⟪u (x, s), deriv (fun τ ↦ swirlVel P α (x, τ)) s⟫_ℝ =
      -cylH1GradInner (wu s).1 (swirlVelExtV P α s).1 -
      (∫ x in cylinderSet,
        ⟪u (x, s), TauCeti.PDE.directionalConvection (fun y ↦ swirlVel P α (y, s))
          (fun y ↦ swirlVel P α (y, s)) x⟫_ℝ) +
      (∫ x in cylinderSet, ⟪swirlForce P α (x, s), u (x, s)⟫_ℝ) := by
  have hu_memLp : MemLp (fun x ↦ u (x, s)) 2 cylDomainMeas :=
    (Lp.memLp (h1ToL2 (wu s)).1).ae_eq hws
  have hv_c2 : ContDiffOn ℝ 2 (fun y ↦ swirlVel P α (y, s)) univ :=
    (contDiff_swirlVel_space α hsT).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)
  have hpress : ∫ x in cylinderSet, ⟪u (x, s), ∇ (fun y ↦ swirlPress P α (y, s)) x⟫_ℝ = 0 := by
    have h0 := setIntegral_inner_gradient_eq_zero_of_mem_H (h1ToL2 (wu s))
      isOpen_univ (subset_univ _)
      ((contDiff_swirlPress_space α hsT).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))
    rw [← h0]
    refine setIntegral_congr_ae measurableSet_cylinderSet ?_
    filter_upwards [(ae_restrict_iff' measurableSet_cylinderSet).mp hws] with x hx hx_mem
    rw [hx hx_mem]
  have h_ibp_int (g : Vec3 → Vec3) (hg : ContinuousOn g cylinderClosure) :
      IntegrableOn (fun x ↦ ⟪u (x, s), g x⟫_ℝ) cylinderSet volume := by
    obtain ⟨Mg, hMg⟩ := isCompact_cylinderClosure.exists_bound_of_continuousOn hg
    have hg_mem : MemLp g 2 cylDomainMeas := by
      refine MemLp.of_bound
        (hg.aestronglyMeasurable isClosed_cylinderClosure.measurableSet |>.mono_measure
          (Measure.restrict_mono cylinderSet_subset_cylinderClosure le_rfl))
        (max 0 Mg) ?_
      filter_upwards [ae_restrict_mem measurableSet_cylinderSet] with x hx
      exact (hMg x (cylinderSet_subset_cylinderClosure hx)).trans (le_max_right 0 Mg)
    refine ((hu_memLp.integrable_norm_pow two_ne_zero).add
      (hg_mem.integrable_norm_pow two_ne_zero)).mono'
      (hu_memLp.aestronglyMeasurable.inner hg_mem.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_cylinderSet] with x _
    rw [Real.norm_eq_abs]
    calc |⟪u (x, s), g x⟫_ℝ|
        ≤ ‖u (x, s)‖ * ‖g x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u (x, s)‖ ^ 2 + ‖g x‖ ^ 2 := by
          nlinarith [sq_nonneg (‖u (x, s)‖ - ‖g x‖)]
  have hint_lap : IntegrableOn
      (fun x ↦ ⟪u (x, s), laplacian (fun y ↦ swirlVel P α (y, s)) x⟫_ℝ) cylinderSet volume :=
    h_ibp_int _ ((hv_c2.continuousOn_laplacian isOpen_univ).mono (subset_univ _))
  have hint_dc : IntegrableOn
      (fun x ↦ ⟪u (x, s), TauCeti.PDE.directionalConvection (fun y ↦ swirlVel P α (y, s))
        (fun y ↦ swirlVel P α (y, s)) x⟫_ℝ) cylinderSet volume := by
    have hfd : ContinuousOn
        (fun x ↦ fderiv ℝ (fun y ↦ swirlVel P α (y, s)) x (swirlVel P α (x, s))) univ :=
      (hv_c2.continuousOn_fderiv_of_isOpen isOpen_univ (by decide)).clm_apply
        ((contDiff_swirlVel_space α hsT).continuous.continuousOn)
    exact h_ibp_int _ (hfd.mono (subset_univ _))
  have hint_gr : IntegrableOn
      (fun x ↦ ⟪u (x, s), ∇ (fun y ↦ swirlPress P α (y, s)) x⟫_ℝ) cylinderSet volume :=
    h_ibp_int _ (((toDual ℝ Vec3).symm.continuous.comp_continuousOn
      (((contDiff_swirlPress_space α hsT).contDiffOn.of_le
        (WithTop.coe_le_coe.mpr le_top)).continuousOn_fderiv_of_isOpen
        isOpen_univ le_rfl)).mono (subset_univ _))
  have hint_f : IntegrableOn
      (fun x ↦ ⟪u (x, s), swirlForce P α (x, s)⟫_ℝ) cylinderSet volume :=
    h_ibp_int _ (((contDiffOn_swirlForce_spacetime α
      (show (s + P.T) / 2 < P.T by linarith [hsT])).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun _ _ ↦ ⟨mem_univ _, show s < (s + P.T) / 2 by linarith [hsT]⟩)))
  have hpt_ip : ∀ x ∈ cylinderSet,
      ⟪u (x, s), deriv (fun τ ↦ swirlVel P α (x, τ)) s⟫_ℝ =
        ⟪u (x, s), laplacian (fun y ↦ swirlVel P α (y, s)) x⟫_ℝ -
        ⟪u (x, s), TauCeti.PDE.directionalConvection (fun y ↦ swirlVel P α (y, s))
          (fun y ↦ swirlVel P α (y, s)) x⟫_ℝ -
        ⟪u (x, s), ∇ (fun y ↦ swirlPress P α (y, s)) x⟫_ℝ +
        ⟪u (x, s), swirlForce P α (x, s)⟫_ℝ := by
    intro x hx
    rw [deriv_swirlVel_eq_ns_rhs P α hs0.le hsT hx, inner_add_right, inner_sub_right,
      inner_sub_right]
  have hint12 : IntegrableOn
      (fun x ↦ ⟪u (x, s), laplacian (fun y ↦ swirlVel P α (y, s)) x⟫_ℝ -
        ⟪u (x, s), TauCeti.PDE.directionalConvection (fun y ↦ swirlVel P α (y, s))
          (fun y ↦ swirlVel P α (y, s)) x⟫_ℝ) cylinderSet volume :=
    hint_lap.sub hint_dc
  have hint123 : IntegrableOn
      (fun x ↦ ⟪u (x, s), laplacian (fun y ↦ swirlVel P α (y, s)) x⟫_ℝ -
        ⟪u (x, s), TauCeti.PDE.directionalConvection (fun y ↦ swirlVel P α (y, s))
          (fun y ↦ swirlVel P α (y, s)) x⟫_ℝ -
        ⟪u (x, s), ∇ (fun y ↦ swirlPress P α (y, s)) x⟫_ℝ) cylinderSet volume :=
    hint12.sub hint_gr
  rw [setIntegral_congr_fun measurableSet_cylinderSet hpt_ip,
    integral_add hint123 hint_f, integral_sub hint12 hint_gr, integral_sub hint_lap hint_dc,
    integral_u_inner_laplacian_swirlVel P hs0.le hsT hws, hpress, sub_zero]
  have hcomm : ∫ x in cylinderSet, ⟪u (x, s), swirlForce P α (x, s)⟫_ℝ =
      ∫ x in cylinderSet, ⟪swirlForce P α (x, s), u (x, s)⟫_ℝ :=
    setIntegral_congr_fun measurableSet_cylinderSet fun x _ ↦ real_inner_comm _ _
  rw [hcomm]

/-- Spatial PDE identity at a time slice $s \in (0, T)$ where
$u(\cdot, s) = h_1\text{ToL2}(w_u(s))$. -/
private lemma swirlVelExt_weak_strong_pde_slice (P : AnnularBump) {α : ℝ}
    {u : Spacetime3 → Vec3} {wu : ℝ → CylV} {s : ℝ} (hs0 : 0 < s) (hsT : s < P.T)
    (hws : ((h1ToL2 (wu s)).1 : Vec3 → Vec3) =ᵐ[cylDomainMeas] fun x ↦ u (x, s)) :
    -(∫ x in cylinderSet, ⟪u (x, s), deriv (fun τ ↦ swirlVel P α (x, τ)) s⟫_ℝ) +
      (∫ x in cylinderSet,
        velGradPairing (weakGrad (wu s).1 x) (velGradOfField (fun y ↦ swirlVel P α (y, s)) x)) -
      (∫ x in cylinderSet,
        convPairing (u (x, s)) (velGradOfField (fun y ↦ swirlVel P α (y, s)) x)) =
    2 * cylH1GradInner (wu s).1 (swirlVelExtV P α s).1 -
      (∫ x in cylinderSet, ⟪swirlForce P α (x, s), u (x, s)⟫_ℝ) -
      (∫ x in cylinderSet,
        convPairing (u (x, s) - swirlVelExt P α (x, s))
          (velGradOfField (fun y ↦ swirlVel P α (y, s)) x)) := by
  have hdt_int := swirlVelExt_weak_strong_dt_slice P (α := α) hs0 hsT hws
  have hconv_diff := swirlVelExt_weak_strong_conv_slice P (α := α) hs0 hsT hws
  have hgrad_ip :
      (∫ x in cylinderSet,
        velGradPairing (weakGrad (wu s).1 x) (velGradOfField (fun y ↦ swirlVel P α (y, s)) x)) =
      cylH1GradInner (wu s).1 (swirlVelExtV P α s).1 := by
    rw [cylH1GradInner_eq_integral]
    refine setIntegral_congr_ae measurableSet_cylinderSet ?_
    filter_upwards [(ae_restrict_iff' measurableSet_cylinderSet).mp
      (weakGrad_swirlVelExtV_ae P α s hs0.le hsT)] with x hx hx_mem
    rw [hx hx_mem]
  rw [hdt_int, hgrad_ip]
  linarith

/-- Exact weak--strong energy identity on $(0, t)$ for $0 < t < T$. -/
theorem swirlVelExt_weak_strong_identity (P : AnnularBump) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {u : Spacetime3 → Vec3}
    (hu : IsLerayHopfSolution P.T (swirlVel0 P α) (swirlForce P α) u)
    {wu : ℝ → CylV}
    (hwu_aes : AEStronglyMeasurable wu (timeIntervalMeas P.T))
    (hwu_int : Integrable (fun t ↦ ‖wu t‖ ^ 2) (timeIntervalMeas P.T))
    (hwu_ae : ∀ᵐ t ∂timeIntervalMeas P.T,
      ((h1ToL2 (wu t)).1 : Vec3 → Vec3) =ᵐ[cylDomainMeas] fun x ↦ u (x, t))
    (hu_weak : ∀ φ : Spacetime3 → Vec3, IsAdmissibleTestField P.T φ →
      Integrable (fun z ↦ ⟪swirlForce P α z, φ z⟫_ℝ)
        (cylDomainMeas.prod (timeIntervalMeas P.T)) ∧
      -(∫ t in Ioo 0 P.T, ∫ x in cylinderSet, ⟪u (x, t), deriv (fun s ↦ φ (x, s)) t⟫_ℝ) +
        (∫ t in Ioo 0 P.T, ∫ x in cylinderSet,
          velGradPairing (weakGrad (wu t).1 x) (velGradOfField (fun y ↦ φ (y, t)) x)) -
        (∫ t in Ioo 0 P.T, ∫ x in cylinderSet,
          convPairing (u (x, t)) (velGradOfField (fun y ↦ φ (y, t)) x)) =
        (∫ x in cylinderSet, ⟪swirlVel0 P α x, φ (x, 0)⟫_ℝ) +
        (∫ t in Ioo 0 P.T, ∫ x in cylinderSet, ⟪swirlForce P α (x, t), φ (x, t)⟫_ℝ))
    {t : ℝ} (ht0 : 0 < t) (htT : t < P.T) :
    (∫ x in cylinderSet, ⟪u (x, t), swirlVelExt P α (x, t)⟫_ℝ) +
      2 * (∫ s in Ioo 0 t, cylH1GradInner (wu s).1 (swirlVelExtV P α s).1) =
    (∫ x in cylinderSet, ‖swirlVel0 P α x‖ ^ 2) +
      (∫ s in Ioo 0 t, ∫ x in cylinderSet,
        ⟪swirlForce P α (x, s), u (x, s) + swirlVelExt P α (x, s)⟫_ℝ) +
      (∫ s in Ioo 0 t, ∫ x in cylinderSet,
        convPairing (u (x, s) - swirlVelExt P α (x, s))
          (velGradOfField (fun y ↦ swirlVel P α (y, s)) x)) := by
  have hu_aes : AEStronglyMeasurable u (cylDomainMeas.prod (timeIntervalMeas P.T)) := hu.2.2.2.1
  have ⟨Cu, hCu⟩ := hu.2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hfu_int, _⟩ := id hu
  have hlim := swirlVelExt_weak_strong_limit_Ioo P hα0 hα1 hu hwu_aes hwu_int hu_weak ht0 htT
  let T' : ℝ := (t + P.T) / 2
  have hT'_lt : T' < P.T := by dsimp [T']; linarith
  have ht_lt : t < T' := by dsimp [T']; linarith
  have h_ioo_tr {f : ℝ → ℝ}
      (hf : Integrable (fun s ↦ if s < T' then f s else 0) (timeIntervalMeas P.T)) :
      IntegrableOn f (Ioo 0 t) volume :=
    (IntegrableOn.mono_set hf (Ioo_subset_Ioo_right htT.le)).congr_fun
      (fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hs.2.trans ht_lt) h) measurableSet_Ioo
  have hint_dtv := h_ioo_tr (integrable_u_inner_deriv_swirlVel_tr P α hu_aes hCu hT'_lt)
  have hint_grad :=
    h_ioo_tr (integrable_grad_pairing_wu_swirlVel_tr P hα0 hα1 hwu_aes hwu_int hT'_lt)
  have hint_conv := h_ioo_tr (integrable_convPairing_u_swirlVel_tr P α hu_aes hCu hT'_lt)
  have hmp : MeasurePreserving (MeasurableEquiv.prodComm : Spacetime3 ≃ᵐ ℝ × Vec3)
      (cylDomainMeas.prod (timeIntervalMeas P.T))
      ((timeIntervalMeas P.T).prod cylDomainMeas) :=
    Measure.measurePreserving_swap
  have hint_fu : IntegrableOn
      (fun s ↦ ∫ x in cylinderSet, ⟪swirlForce P α (x, s), u (x, s)⟫_ℝ) (Ioo 0 t) volume := by
    have hfu_int' : Integrable
        ((fun p : ℝ × Vec3 ↦ ⟪swirlForce P α (p.2, p.1), u (p.2, p.1)⟫_ℝ) ∘
          ⇑MeasurableEquiv.prodComm)
        (cylDomainMeas.prod (timeIntervalMeas P.T)) := hfu_int
    exact IntegrableOn.mono_set
      ((hmp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mp
        hfu_int').integral_prod_left
      (Ioo_subset_Ioo_right htT.le)
  have hint_fv : IntegrableOn
      (fun s ↦ ∫ x in cylinderSet, ⟪swirlForce P α (x, s), swirlVelExt P α (x, s)⟫_ℝ)
      (Ioo 0 t) volume := by
    have hfv_int' : Integrable
        ((fun p : ℝ × Vec3 ↦
            ⟪swirlForce P α (p.2, p.1), swirlVelExt P α (p.2, p.1)⟫_ℝ) ∘
          ⇑MeasurableEquiv.prodComm)
        (cylDomainMeas.prod (timeIntervalMeas P.T)) :=
      integrable_force_inner_swirlVelExt P hα0 hα1
    exact IntegrableOn.mono_set
      ((hmp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mp
        hfv_int').integral_prod_left
      (Ioo_subset_Ioo_right htT.le)
  have hint_ip : IntegrableOn
      (fun s ↦ cylH1GradInner (wu s).1 (swirlVelExtV P α s).1) (Ioo 0 t) volume := by
    refine hint_grad.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
    rw [cylH1GradInner_eq_integral]
    refine setIntegral_congr_ae measurableSet_cylinderSet ?_
    filter_upwards [(ae_restrict_iff' measurableSet_cylinderSet).mp
      (weakGrad_swirlVelExtV_ae P α s hs.1.le (hs.2.trans htT))] with x hx hx_mem
    rw [hx hx_mem]
  have hae_wu_t : ∀ᵐ s ∂volume.restrict (Ioo 0 t),
      ((h1ToL2 (wu s)).1 : Vec3 → Vec3) =ᵐ[cylDomainMeas] fun x ↦ u (x, s) :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right htT.le) hwu_ae
  have hpde_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 t),
      -(∫ x in cylinderSet, ⟪u (x, s), deriv (fun τ ↦ swirlVel P α (x, τ)) s⟫_ℝ) +
        (∫ x in cylinderSet,
          velGradPairing (weakGrad (wu s).1 x) (velGradOfField (fun y ↦ swirlVel P α (y, s)) x)) -
        (∫ x in cylinderSet,
          convPairing (u (x, s)) (velGradOfField (fun y ↦ swirlVel P α (y, s)) x)) =
      2 * cylH1GradInner (wu s).1 (swirlVelExtV P α s).1 -
        (∫ x in cylinderSet, ⟪swirlForce P α (x, s), u (x, s)⟫_ℝ) -
        (∫ x in cylinderSet,
          convPairing (u (x, s) - swirlVelExt P α (x, s))
            (velGradOfField (fun y ↦ swirlVel P α (y, s)) x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_wu_t] with s hs hws
    exact swirlVelExt_weak_strong_pde_slice P hs.1 (hs.2.trans htT) hws
  have hint_diff : IntegrableOn
      (fun s ↦ ∫ x in cylinderSet,
        convPairing (u (x, s) - swirlVelExt P α (x, s))
          (velGradOfField (fun y ↦ swirlVel P α (y, s)) x))
      (Ioo 0 t) volume := by
    refine (((hint_ip.const_mul 2).sub hint_fu).sub
      ((hint_dtv.neg.add hint_grad).sub hint_conv)).congr ?_
    filter_upwards [hpde_ae] with s hs
    dsimp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply]
    linarith
  have h_lhs_split :
      -(∫ s in Ioo 0 t, ∫ x in cylinderSet, ⟪u (x, s), deriv (fun τ ↦ swirlVel P α (x, τ)) s⟫_ℝ) +
        (∫ s in Ioo 0 t, ∫ x in cylinderSet,
          velGradPairing (weakGrad (wu s).1 x) (velGradOfField (fun y ↦ swirlVel P α (y, s)) x)) -
        (∫ s in Ioo 0 t, ∫ x in cylinderSet,
          convPairing (u (x, s)) (velGradOfField (fun y ↦ swirlVel P α (y, s)) x)) =
      ∫ s in Ioo 0 t,
        (-(∫ x in cylinderSet, ⟪u (x, s), deriv (fun τ ↦ swirlVel P α (x, τ)) s⟫_ℝ) +
          (∫ x in cylinderSet,
            velGradPairing (weakGrad (wu s).1 x) (velGradOfField (fun y ↦ swirlVel P α (y, s)) x)) -
          (∫ x in cylinderSet,
            convPairing (u (x, s)) (velGradOfField (fun y ↦ swirlVel P α (y, s)) x))) := by
    have h1 := (integral_add hint_dtv.neg hint_grad).symm
    have h2 := (integral_sub (hint_dtv.neg.add hint_grad) hint_conv).symm
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at h1 h2
    rw [← integral_neg, h1, h2]
  have h_rhs_split :
      (∫ s in Ioo 0 t,
        (2 * cylH1GradInner (wu s).1 (swirlVelExtV P α s).1 -
          (∫ x in cylinderSet, ⟪swirlForce P α (x, s), u (x, s)⟫_ℝ) -
          (∫ x in cylinderSet,
            convPairing (u (x, s) - swirlVelExt P α (x, s))
              (velGradOfField (fun y ↦ swirlVel P α (y, s)) x)))) =
      2 * (∫ s in Ioo 0 t, cylH1GradInner (wu s).1 (swirlVelExtV P α s).1) -
        (∫ s in Ioo 0 t, ∫ x in cylinderSet, ⟪swirlForce P α (x, s), u (x, s)⟫_ℝ) -
        (∫ s in Ioo 0 t, ∫ x in cylinderSet,
          convPairing (u (x, s) - swirlVelExt P α (x, s))
            (velGradOfField (fun y ↦ swirlVel P α (y, s)) x)) := by
    have h1 := integral_sub ((hint_ip.const_mul 2).sub hint_fu) hint_diff
    have h2 := integral_sub (hint_ip.const_mul 2) hint_fu
    dsimp only [Pi.sub_apply] at h1 h2
    rw [h1, h2, integral_const_mul]
  have hpde_int := integral_congr_ae hpde_ae
  rw [← h_lhs_split, h_rhs_split] at hpde_int
  have h_force_slice (s : ℝ) (hs : s ∈ Ioo 0 t) (g : Vec3 → Vec3) (hg : MemLp g 2 cylDomainMeas) :
      IntegrableOn (fun x ↦ ⟪swirlForce P α (x, s), g x⟫_ℝ) cylinderSet volume := by
    have hfc : ContinuousOn (fun x ↦ swirlForce P α (x, s)) cylinderClosure :=
      (contDiffOn_swirlForce_spacetime α
        (show (s + P.T) / 2 < P.T by linarith [hs.2, htT])).continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn
        (fun _ _ ↦ ⟨mem_univ _, show s < (s + P.T) / 2 by linarith [hs.2, htT]⟩)
    obtain ⟨Mf, hMf⟩ := isCompact_cylinderClosure.exists_bound_of_continuousOn hfc
    have hf_mem : MemLp (fun x ↦ swirlForce P α (x, s)) 2 cylDomainMeas := by
      refine MemLp.of_bound
        (hfc.aestronglyMeasurable isClosed_cylinderClosure.measurableSet |>.mono_measure
          (Measure.restrict_mono cylinderSet_subset_cylinderClosure le_rfl))
        (max 0 Mf) ?_
      filter_upwards [ae_restrict_mem measurableSet_cylinderSet] with x hx
      exact (hMf x (cylinderSet_subset_cylinderClosure hx)).trans (le_max_right 0 Mf)
    refine ((hf_mem.integrable_norm_pow two_ne_zero).add
      (hg.integrable_norm_pow two_ne_zero)).mono'
      (hf_mem.aestronglyMeasurable.inner hg.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_cylinderSet] with x _
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (by nlinarith [sq_nonneg (‖swirlForce P α (x, s)‖ - ‖g x‖)])
  have hf_sum :
      (∫ s in Ioo 0 t, ∫ x in cylinderSet,
        ⟪swirlForce P α (x, s), u (x, s) + swirlVelExt P α (x, s)⟫_ℝ) =
      (∫ s in Ioo 0 t, ∫ x in cylinderSet, ⟪swirlForce P α (x, s), u (x, s)⟫_ℝ) +
        (∫ s in Ioo 0 t, ∫ x in cylinderSet,
          ⟪swirlForce P α (x, s), swirlVelExt P α (x, s)⟫_ℝ) := by
    rw [← integral_add hint_fu hint_fv]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    obtain ⟨hs_H, hae_s, _⟩ := hCu s ⟨hs.1.le, (hs.2.trans htT).le⟩
    rw [setIntegral_congr_fun measurableSet_cylinderSet (fun x _ ↦ inner_add_right _ _ _),
      integral_add (h_force_slice s hs _ ((Lp.memLp hs_H.1).ae_eq hae_s))
        (h_force_slice s hs _ (swirlVelExt_memLp_slice P hα0 hα1 (hs.2.trans htT).le))]
  linarith [hlim, hpde_int, hf_sum]

end Papers.arxiv_2608_11553
