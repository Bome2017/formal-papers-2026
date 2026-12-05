module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gopal Datt, Ritesh Pal, "On φ-Normality
   of Harmonic Mappings and Their Families", arXiv:2609.19829 (v1),
   https://arxiv.org/abs/2609.19829. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19829.Defs
public import PaperLib.Analysis.HarmonicMapping.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Analytic and Harmonic Lemmas for `arXiv:2609.19829v1`

Core Section 2 analytic and harmonic mapping lemmas for Gopal Datt and Ritesh Pal,
*On φ-Normality of Harmonic Mappings and Their Families* (`arXiv:2609.19829v1`):

1. Poisson interior gradient estimates for harmonic functions on closed balls and locally uniform
   convergence of Fréchet, Wirtinger, and harmonic spherical derivatives, together with constancy
   from vanishing harmonic spherical derivative.
2. The forward (`⇒`) Zalcman–Pang rescaling implication (`Lemma 2.1`,
   `Results_on_harmonic.tex:653-663`) for `φ`-normal harmonic mappings.
3. Hurwitz-type theorem on clustering of zeros of locally uniformly convergent harmonic mappings
   with sense-preserving limit (`Lemma 2.3`, `Results_on_harmonic.tex:697-702`), proved via
   Banach's contraction mapping principle.
4. Entire harmonic representation `f = h + conj g` and the Liouville-based algebraic reduction
   `g = c (h - h 0)` (`eq: hequivf`, `Results_on_harmonic.tex:805-817`).
-/

namespace Papers.arxiv_2609_19829

open Complex Filter Metric Set Topology InnerProductSpace
open scoped NNReal

public section

/-! ### 1. Poisson interior gradient estimate and locally uniform derivative convergence -/

private lemma abs_poissonKernel_sub_one_le {w h z : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hz : z ∈ sphere w δ) (hh : ‖h‖ ≤ δ / 2) :
    |poissonKernel w (w + h) z - 1| ≤ (12 / δ) * ‖h‖ := by
  have hzw : ‖z - w‖ = δ := by simpa [mem_sphere_iff_norm] using hz
  set a : ℂ := z - w
  have ha : ‖a‖ = δ := hzw
  have hden_lo : δ / 2 ≤ ‖a - h‖ := by
    have htri : ‖a‖ - ‖h‖ ≤ ‖a - h‖ := norm_sub_norm_le a h
    linarith
  have hden_pos : 0 < ‖a - h‖ := lt_of_lt_of_le (half_pos hδ) hden_lo
  have hden_hi : ‖a - h‖ ≤ δ + δ / 2 := (norm_sub_le a h).trans (by linarith)
  have hpk : poissonKernel w (w + h) z - 1 =
      (‖a‖ ^ 2 - ‖h‖ ^ 2 - ‖a - h‖ ^ 2) / ‖a - h‖ ^ 2 := by
    rw [poissonKernel_def, add_sub_cancel_left]
    change (‖a‖ ^ 2 - ‖h‖ ^ 2) / ‖a - h‖ ^ 2 - 1 = _
    have hne : ‖a - h‖ ^ 2 ≠ 0 := pow_ne_zero 2 hden_pos.ne'
    field_simp [hne]
  have hnum_le : |‖a‖ ^ 2 - ‖h‖ ^ 2 - ‖a - h‖ ^ 2| ≤ 3 * δ * ‖h‖ := by
    have hsub1 : |‖a‖ ^ 2 - ‖h‖ ^ 2 - ‖a - h‖ ^ 2| ≤
        |‖a‖ ^ 2 - ‖a - h‖ ^ 2| + ‖h‖ ^ 2 := by
      calc
        |‖a‖ ^ 2 - ‖h‖ ^ 2 - ‖a - h‖ ^ 2|
            = |(‖a‖ ^ 2 - ‖a - h‖ ^ 2) - ‖h‖ ^ 2| := by ring_nf
        _ ≤ |‖a‖ ^ 2 - ‖a - h‖ ^ 2| + |‖h‖ ^ 2| := abs_sub _ _
        _ = |‖a‖ ^ 2 - ‖a - h‖ ^ 2| + ‖h‖ ^ 2 := by rw [abs_of_nonneg (sq_nonneg ‖h‖)]
    have hdiff_norm : |‖a‖ - ‖a - h‖| ≤ ‖h‖ := by
      have h1 := abs_norm_sub_norm_le a (a - h)
      simpa [sub_sub_cancel] using h1
    have hsq_diff : |‖a‖ ^ 2 - ‖a - h‖ ^ 2| ≤ (5 / 2 * δ) * ‖h‖ := by
      have hfac : ‖a‖ ^ 2 - ‖a - h‖ ^ 2 = (‖a‖ - ‖a - h‖) * (‖a‖ + ‖a - h‖) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg (a - h)))]
      have hsum : ‖a‖ + ‖a - h‖ ≤ 5 / 2 * δ := by linarith
      calc
        |‖a‖ - ‖a - h‖| * (‖a‖ + ‖a - h‖)
            ≤ ‖h‖ * (5 / 2 * δ) := mul_le_mul hdiff_norm hsum (by positivity) (by positivity)
        _ = (5 / 2 * δ) * ‖h‖ := by ring
    have hh2 : ‖h‖ ^ 2 ≤ (δ / 2) * ‖h‖ := by nlinarith [norm_nonneg h]
    linarith
  have hden_sq : δ ^ 2 / 4 ≤ ‖a - h‖ ^ 2 := by nlinarith
  rw [hpk, abs_div, abs_of_nonneg (sq_nonneg ‖a - h‖)]
  calc
    |‖a‖ ^ 2 - ‖h‖ ^ 2 - ‖a - h‖ ^ 2| / ‖a - h‖ ^ 2
        ≤ (3 * δ * ‖h‖) / (δ ^ 2 / 4) := by
          exact div_le_div₀ (by positivity) hnum_le (by positivity) hden_sq
    _ = (12 / δ) * ‖h‖ := by
          have hδ0 : δ ≠ 0 := hδ.ne'
          field_simp [hδ0]
          ring

/-- Poisson interior gradient bound for real-valued harmonic functions on closed balls. -/
theorem norm_fderiv_real_le_of_harmonicOnNhd_closedBall {ψ : ℂ → ℝ} {z₀ : ℂ} {r δ ε : ℝ}
    (hr : 0 ≤ r) (hδ : 0 < δ) (hψ : HarmonicOnNhd ψ (closedBall z₀ (r + δ)))
    (hbnd : ∀ z ∈ closedBall z₀ (r + δ), |ψ z| ≤ ε) :
    ∀ w ∈ closedBall z₀ r, ‖fderiv ℝ ψ w‖ ≤ (12 / δ) * ε := by
  intro w hw
  have hε : 0 ≤ ε := (abs_nonneg (ψ z₀)).trans (hbnd z₀ (mem_closedBall_self (by linarith)))
  have hsub : closedBall w δ ⊆ closedBall z₀ (r + δ) := by
    intro z hz
    rw [mem_closedBall] at hw hz ⊢
    exact (dist_triangle z w z₀).trans (by linarith)
  have hψw : HarmonicOnNhd ψ (closedBall w δ) := hψ.mono hsub
  have hcont_ψ : ContinuousOn ψ (sphere w δ) :=
    hψw.continuousOn.mono sphere_subset_closedBall
  have hci_ψ : CircleIntegrable ψ w δ := hcont_ψ.circleIntegrable hδ.le
  have hdiff_est : ∀ h : ℂ, ‖h‖ ≤ δ / 2 → |ψ (w + h) - ψ w| ≤ (12 / δ) * ε * ‖h‖ := by
    intro h hh
    have hwh : w + h ∈ ball w δ := by
      rw [mem_ball_iff_norm, add_sub_cancel_left]
      linarith
    have hpoisson : Real.circleAverage (poissonKernel w (w + h) • ψ) w δ = ψ (w + h) :=
      hψw.circleAverage_poissonKernel_smul hwh
    have hmean : Real.circleAverage ψ w δ = ψ w := by
      apply InnerProductSpace.HarmonicOnNhd.circleAverage_eq
      simpa [abs_of_pos hδ] using hψw
    have hwh_not : w + h ∉ sphere w |δ| := by
      rw [abs_of_pos hδ, mem_sphere_iff_norm, add_sub_cancel_left]
      linarith
    have hcont_pk : ContinuousOn (poissonKernel w (w + h)) (sphere w |δ|) := by
      rw [poissonKernel_eq_re_herglotzRieszKernel]
      exact Complex.continuous_re.comp_continuousOn
        (continuousOn_herglotzRieszKernel_sphere hwh_not)
    have hci_pk : CircleIntegrable (poissonKernel w (w + h) • ψ) w δ :=
      hci_ψ.continuousOn_smul hcont_pk
    have hsub_avg : ψ (w + h) - ψ w =
        Real.circleAverage (poissonKernel w (w + h) • ψ - ψ) w δ := by
      rw [← hpoisson, ← hmean, Real.circleAverage_sub hci_pk hci_ψ]
    rw [hsub_avg]
    refine Real.abs_circleAverage_le_circleAverage_abs.trans ?_
    refine Real.circleAverage_mono_on_of_le_circle (hci_pk.sub hci_ψ).abs ?_
    intro z hz
    rw [abs_of_pos hδ] at hz
    have hzk : |poissonKernel w (w + h) z - 1| ≤ (12 / δ) * ‖h‖ :=
      abs_poissonKernel_sub_one_le hδ hz hh
    have hzb : |ψ z| ≤ ε := hbnd z (hsub (sphere_subset_closedBall hz))
    have hval : (|poissonKernel w (w + h) • ψ - ψ|) z =
        |poissonKernel w (w + h) z - 1| * |ψ z| := by
      change |poissonKernel w (w + h) z * ψ z - ψ z| = _
      rw [← sub_one_mul, abs_mul]
    calc
      (|(poissonKernel w (w + h) • ψ - ψ)| z)
          = |poissonKernel w (w + h) z - 1| * |ψ z| := hval
      _ ≤ ((12 / δ) * ‖h‖) * ε := mul_le_mul hzk hzb (abs_nonneg _) (by positivity)
      _ = (12 / δ) * ε * ‖h‖ := by ring
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hw_diff : DifferentiableAt ℝ ψ w := (hψw w (mem_closedBall_self hδ.le)).1.differentiableAt
    two_ne_zero
  have hline : HasDerivAt (fun t : ℝ ↦ w + (t : ℂ) * v) v 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    simpa using (h1.mul_const v).const_add w
  have hw_fderiv : HasFDerivAt ψ (fderiv ℝ ψ w) (w + ((0 : ℝ) : ℂ) * v) := by
    simpa using hw_diff.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ ψ (w + (t : ℂ) * v)) (fderiv ℝ ψ w v) 0 :=
    hw_fderiv.comp_hasDerivAt 0 hline
  have htend : Tendsto (fun t : ℝ ↦ |(ψ (w + (t : ℂ) * v) - ψ w) / t|)
      (𝓝[>] (0 : ℝ)) (𝓝 |fderiv ℝ ψ w v|) := by
    have ht1 : Tendsto (fun t : ℝ ↦ slope (fun s : ℝ ↦ ψ (w + (s : ℂ) * v)) 0 t)
        (𝓝[≠] (0 : ℝ)) (𝓝 (fderiv ℝ ψ w v)) := hasDerivAt_iff_tendsto_slope.mp hcomp
    have ht2 := (continuous_abs.tendsto (fderiv ℝ ψ w v)).comp
      (ht1.mono_left (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ (mem_Ioi.mp ht).ne'))
    refine ht2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [slope_def_field, div_eq_inv_mul]
  let c : ℝ := δ / (2 * (‖v‖ + 1))
  have hc : 0 < c := div_pos hδ (by positivity)
  have hbound_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      |(ψ (w + (t : ℂ) * v) - ψ w) / t| ≤ (12 / δ) * ε * ‖v‖ := by
    filter_upwards [Ioo_mem_nhdsGT hc] with t ht
    have htnorm : ‖(t : ℂ) * v‖ ≤ δ / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      have hv1 : ‖v‖ ≤ ‖v‖ + 1 := by linarith
      calc
        t * ‖v‖ ≤ c * (‖v‖ + 1) := mul_le_mul ht.2.le hv1 (norm_nonneg v) hc.le
        _ = δ / 2 := by simp only [c]; field_simp [show ‖v‖ + 1 ≠ 0 by positivity]
    rw [abs_div, abs_of_pos ht.1]
    exact (div_le_iff₀ ht.1).mpr ((hdiff_est ((t : ℂ) * v) htnorm).trans_eq (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      ring))
  have hlim : |fderiv ℝ ψ w v| ≤ (12 / δ) * ε * ‖v‖ := le_of_tendsto htend hbound_ev
  simpa [Real.norm_eq_abs] using hlim

/-- Poisson interior gradient bound for complex-valued harmonic functions on closed balls. -/
theorem norm_fderiv_complex_le_of_harmonicOnNhd_closedBall {ψ : ℂ → ℂ} {z₀ : ℂ} {r δ ε : ℝ}
    (hr : 0 ≤ r) (hδ : 0 < δ) (hψ : HarmonicOnNhd ψ (closedBall z₀ (r + δ)))
    (hbnd : ∀ z ∈ closedBall z₀ (r + δ), ‖ψ z‖ ≤ ε) :
    ∀ w ∈ closedBall z₀ r, ‖fderiv ℝ ψ w‖ ≤ (24 / δ) * ε := by
  intro w hw
  have hε : 0 ≤ ε := (norm_nonneg (ψ z₀)).trans (hbnd z₀ (mem_closedBall_self (by linarith)))
  have hre : HarmonicOnNhd (reCLM ∘ ψ) (closedBall z₀ (r + δ)) := hψ.comp_CLM reCLM
  have him : HarmonicOnNhd (imCLM ∘ ψ) (closedBall z₀ (r + δ)) := hψ.comp_CLM imCLM
  have hre_bnd : ∀ z ∈ closedBall z₀ (r + δ), |(reCLM ∘ ψ) z| ≤ ε := fun z hz ↦
    (Complex.abs_re_le_norm (ψ z)).trans (hbnd z hz)
  have him_bnd : ∀ z ∈ closedBall z₀ (r + δ), |(imCLM ∘ ψ) z| ≤ ε := fun z hz ↦
    (Complex.abs_im_le_norm (ψ z)).trans (hbnd z hz)
  have hre_est := norm_fderiv_real_le_of_harmonicOnNhd_closedBall hr hδ hre hre_bnd w hw
  have him_est := norm_fderiv_real_le_of_harmonicOnNhd_closedBall hr hδ him him_bnd w hw
  have hw_mem : w ∈ closedBall z₀ (r + δ) := by
    rw [mem_closedBall] at hw ⊢
    linarith
  have hw_diff : DifferentiableAt ℝ ψ w := (hψ w hw_mem).1.differentiableAt two_ne_zero
  have hf_re : fderiv ℝ (reCLM ∘ ψ) w = reCLM.comp (fderiv ℝ ψ w) :=
    (reCLM.hasFDerivAt.comp w hw_diff.hasFDerivAt).fderiv
  have hf_im : fderiv ℝ (imCLM ∘ ψ) w = imCLM.comp (fderiv ℝ ψ w) :=
    (imCLM.hasFDerivAt.comp w hw_diff.hasFDerivAt).fderiv
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hdec : fderiv ℝ ψ w v = ((fderiv ℝ ψ w v).re : ℂ) + ((fderiv ℝ ψ w v).im : ℂ) * I :=
    (Complex.re_add_im (fderiv ℝ ψ w v)).symm
  have h1 : ‖((fderiv ℝ ψ w v).re : ℂ)‖ = ‖fderiv ℝ (reCLM ∘ ψ) w v‖ := by
    simp [hf_re]
  have h2 : ‖((fderiv ℝ ψ w v).im : ℂ) * I‖ = ‖fderiv ℝ (imCLM ∘ ψ) w v‖ := by
    simp [hf_im]
  calc
    ‖fderiv ℝ ψ w v‖
        = ‖((fderiv ℝ ψ w v).re : ℂ) + ((fderiv ℝ ψ w v).im : ℂ) * I‖ := by
            conv_lhs => rw [hdec]
    _ ≤ ‖((fderiv ℝ ψ w v).re : ℂ)‖ + ‖((fderiv ℝ ψ w v).im : ℂ) * I‖ := norm_add_le _ _
    _ = ‖fderiv ℝ (reCLM ∘ ψ) w v‖ + ‖fderiv ℝ (imCLM ∘ ψ) w v‖ := by rw [h1, h2]
    _ ≤ ‖fderiv ℝ (reCLM ∘ ψ) w‖ * ‖v‖ + ‖fderiv ℝ (imCLM ∘ ψ) w‖ * ‖v‖ := by
          gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ ((12 / δ) * ε) * ‖v‖ + ((12 / δ) * ε) * ‖v‖ := by gcongr
    _ = (24 / δ) * ε * ‖v‖ := by ring

/-- Locally uniform convergence of harmonic mappings on an open set implies locally uniform
convergence of their real Fréchet derivatives. -/
theorem tendstoLocallyUniformlyOn_fderiv_of_harmonicOnNhd {U : Set ℂ} {f_n : ℕ → ℂ → ℂ}
    {f : ℂ → ℂ} (hU : IsOpen U) (hf_n : ∀ n, HarmonicOnNhd (f_n n) U) (hf : HarmonicOnNhd f U)
    (hconv : TendstoLocallyUniformlyOn f_n f atTop U) :
    TendstoLocallyUniformlyOn (fun n z ↦ fderiv ℝ (f_n n) z) (fderiv ℝ f) atTop U := by
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun z₀ hz₀ ↦ ?_
  obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  let δ : ℝ := R / 3
  have hδ : 0 < δ := by positivity
  have hsub : closedBall z₀ (δ + δ) ⊆ U := by
    refine Subset.trans ?_ hRsub
    intro z hz
    rw [mem_closedBall] at hz
    rw [mem_ball]
    have hlt : δ + δ < R := by simp only [δ]; linarith
    linarith
  refine ⟨closedBall z₀ δ, nhdsWithin_le_nhds (closedBall_mem_nhds z₀ hδ), ?_⟩
  have htu : TendstoUniformlyOn f_n f atTop (closedBall z₀ (δ + δ)) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall z₀ (δ + δ))).mp (hconv.mono hsub)
  rw [Metric.tendstoUniformlyOn_iff] at htu ⊢
  intro ε hε
  let ε' : ℝ := ε * δ / 25
  have hε' : 0 < ε' := by positivity
  filter_upwards [htu ε' hε'] with n hn w hw
  have hdiff_harm : HarmonicOnNhd (fun z ↦ f_n n z - f z) (closedBall z₀ (δ + δ)) :=
    ((hf_n n).sub hf).mono hsub
  have hdiff_bnd : ∀ z ∈ closedBall z₀ (δ + δ), ‖f_n n z - f z‖ ≤ ε' := fun z hz ↦ by
    rw [← dist_eq_norm, dist_comm]
    exact (hn z hz).le
  have hest :=
    norm_fderiv_complex_le_of_harmonicOnNhd_closedBall hδ.le hδ hdiff_harm hdiff_bnd w hw
  have hwU : w ∈ U := hsub (closedBall_subset_closedBall (by linarith) hw)
  have hdn : DifferentiableAt ℝ (f_n n) w := (hf_n n w hwU).1.differentiableAt two_ne_zero
  have hdf : DifferentiableAt ℝ f w := (hf w hwU).1.differentiableAt two_ne_zero
  have hfsub : fderiv ℝ (fun z ↦ f_n n z - f z) w = fderiv ℝ (f_n n) w - fderiv ℝ f w :=
    fderiv_sub hdn hdf
  rw [hfsub] at hest
  rw [dist_eq_norm, norm_sub_rev]
  calc
    ‖fderiv ℝ (f_n n) w - fderiv ℝ f w‖ ≤ (24 / δ) * ε' := hest
    _ = 24 / 25 * ε := by
          simp only [ε']
          field_simp [hδ.ne']
    _ < ε := by linarith

private lemma lipschitzWith_wirtinger_eval :
    LipschitzWith 1 (fun L : ℂ →L[ℝ] ℂ ↦ (2 : ℂ)⁻¹ * (L 1 - I * L I)) := by
  refine LipschitzWith.of_dist_le_mul fun L₁ L₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hrewrite : (2 : ℂ)⁻¹ * (L₁ 1 - I * L₁ I) - (2 : ℂ)⁻¹ * (L₂ 1 - I * L₂ I) =
      (2 : ℂ)⁻¹ * ((L₁ - L₂) 1 - I * (L₁ - L₂) I) := by
    simp only [sub_apply]
    ring
  rw [hrewrite, norm_mul, norm_inv, Complex.norm_ofNat]
  have h1 : ‖(L₁ - L₂) 1‖ ≤ ‖L₁ - L₂‖ := by
    simpa using (L₁ - L₂).le_opNorm 1
  have h2 : ‖I * (L₁ - L₂) I‖ ≤ ‖L₁ - L₂‖ := by
    rw [norm_mul, norm_I, one_mul]
    simpa using (L₁ - L₂).le_opNorm I
  calc
    2⁻¹ * ‖(L₁ - L₂) 1 - I * (L₁ - L₂) I‖
        ≤ 2⁻¹ * (‖(L₁ - L₂) 1‖ + ‖I * (L₁ - L₂) I‖) := by gcongr; exact norm_sub_le _ _
    _ ≤ 2⁻¹ * (‖L₁ - L₂‖ + ‖L₁ - L₂‖) := by gcongr
    _ = ‖L₁ - L₂‖ := by ring

private lemma lipschitzWith_wirtingerBar_eval :
    LipschitzWith 1 (fun L : ℂ →L[ℝ] ℂ ↦ (2 : ℂ)⁻¹ * (L 1 + I * L I)) := by
  refine LipschitzWith.of_dist_le_mul fun L₁ L₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hrewrite : (2 : ℂ)⁻¹ * (L₁ 1 + I * L₁ I) - (2 : ℂ)⁻¹ * (L₂ 1 + I * L₂ I) =
      (2 : ℂ)⁻¹ * ((L₁ - L₂) 1 + I * (L₁ - L₂) I) := by
    simp only [sub_apply]
    ring
  rw [hrewrite, norm_mul, norm_inv, Complex.norm_ofNat]
  have h1 : ‖(L₁ - L₂) 1‖ ≤ ‖L₁ - L₂‖ := by
    simpa using (L₁ - L₂).le_opNorm 1
  have h2 : ‖I * (L₁ - L₂) I‖ ≤ ‖L₁ - L₂‖ := by
    rw [norm_mul, norm_I, one_mul]
    simpa using (L₁ - L₂).le_opNorm I
  calc
    2⁻¹ * ‖(L₁ - L₂) 1 + I * (L₁ - L₂) I‖
        ≤ 2⁻¹ * (‖(L₁ - L₂) 1‖ + ‖I * (L₁ - L₂) I‖) := by gcongr; exact norm_add_le _ _
    _ ≤ 2⁻¹ * (‖L₁ - L₂‖ + ‖L₁ - L₂‖) := by gcongr
    _ = ‖L₁ - L₂‖ := by ring

/-- Locally uniform convergence of harmonic mappings on an open set implies locally uniform
convergence of their holomorphic Wirtinger derivatives `planarWirtingerDeriv`. -/
theorem tendstoLocallyUniformlyOn_planarWirtingerDeriv {U : Set ℂ} {f_n : ℕ → ℂ → ℂ}
    {f : ℂ → ℂ} (hU : IsOpen U) (hf_n : ∀ n, HarmonicOnNhd (f_n n) U) (hf : HarmonicOnNhd f U)
    (hconv : TendstoLocallyUniformlyOn f_n f atTop U) :
    TendstoLocallyUniformlyOn (fun n z ↦ planarWirtingerDeriv (f_n n) z)
      (planarWirtingerDeriv f) atTop U := by
  have hfd := tendstoLocallyUniformlyOn_fderiv_of_harmonicOnNhd hU hf_n hf hconv
  have huc := lipschitzWith_wirtinger_eval.uniformContinuous.comp_tendstoLocallyUniformlyOn hfd
  have heq : ∀ g : ℂ → ℂ, (fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ g z 1 - I * fderiv ℝ g z I)) =
      planarWirtingerDeriv g :=
    fun g ↦ funext fun z ↦ (Complex.planarWirtingerDeriv_eq_fderiv g z).symm
  simpa [Function.comp_def, heq] using huc

/-- Locally uniform convergence of harmonic mappings on an open set implies locally uniform
convergence of their antiholomorphic Wirtinger derivatives `planarWirtingerDerivBar`. -/
theorem tendstoLocallyUniformlyOn_planarWirtingerDerivBar {U : Set ℂ} {f_n : ℕ → ℂ → ℂ}
    {f : ℂ → ℂ} (hU : IsOpen U) (hf_n : ∀ n, HarmonicOnNhd (f_n n) U) (hf : HarmonicOnNhd f U)
    (hconv : TendstoLocallyUniformlyOn f_n f atTop U) :
    TendstoLocallyUniformlyOn (fun n z ↦ planarWirtingerDerivBar (f_n n) z)
      (planarWirtingerDerivBar f) atTop U := by
  have hfd := tendstoLocallyUniformlyOn_fderiv_of_harmonicOnNhd hU hf_n hf hconv
  have huc := lipschitzWith_wirtingerBar_eval.uniformContinuous.comp_tendstoLocallyUniformlyOn hfd
  have heq : ∀ g : ℂ → ℂ, (fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ g z 1 + I * fderiv ℝ g z I)) =
      planarWirtingerDerivBar g :=
    fun g ↦ funext fun z ↦ (Complex.planarWirtingerDerivBar_eq_fderiv g z).symm
  simpa [Function.comp_def, heq] using huc

/-- Locally uniform convergence of harmonic mappings on an open set implies locally uniform
convergence of their harmonic spherical derivatives `harmonicSphericalDeriv`. -/
theorem tendstoLocallyUniformlyOn_harmonicSphericalDeriv {U : Set ℂ} {f_n : ℕ → ℂ → ℂ}
    {f : ℂ → ℂ} (hU : IsOpen U) (hf_n : ∀ n, HarmonicOnNhd (f_n n) U) (hf : HarmonicOnNhd f U)
    (hconv : TendstoLocallyUniformlyOn f_n f atTop U) :
    TendstoLocallyUniformlyOn (fun n z ↦ harmonicSphericalDeriv (f_n n) z)
      (harmonicSphericalDeriv f) atTop U := by
  have hW := tendstoLocallyUniformlyOn_planarWirtingerDeriv hU hf_n hf hconv
  have hWb := tendstoLocallyUniformlyOn_planarWirtingerDerivBar hU hf_n hf hconv
  have htriple : TendstoLocallyUniformlyOn
      (fun n z ↦ (f_n n z, planarWirtingerDeriv (f_n n) z, planarWirtingerDerivBar (f_n n) z))
      (fun z ↦ (f z, planarWirtingerDeriv f z, planarWirtingerDerivBar f z)) atTop U :=
    hconv.prodMk (hW.prodMk hWb)
  let Φ : ℂ × ℂ × ℂ → ℝ := fun p ↦ (‖p.2.1‖ + ‖p.2.2‖) / (1 + ‖p.1‖ ^ 2)
  have hΦ_cont : Continuous Φ := by
    refine Continuous.div
      ((continuous_norm.comp (continuous_fst.comp continuous_snd)).add
        (continuous_norm.comp (continuous_snd.comp continuous_snd)))
      (continuous_const.add ((continuous_norm.comp continuous_fst).pow 2)) fun p ↦ by positivity
  have hfderiv_cont : ContinuousOn (fderiv ℝ f) U := fun z hz ↦
    ((hf z hz).1.continuousAt_fderiv (by norm_num)).continuousWithinAt
  have hW_cont : ContinuousOn (planarWirtingerDeriv f) U := by
    have heq : planarWirtingerDeriv f =
        fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 - I * fderiv ℝ f z I) :=
      funext (Complex.planarWirtingerDeriv_eq_fderiv f)
    rw [heq]
    exact lipschitzWith_wirtinger_eval.continuous.comp_continuousOn hfderiv_cont
  have hWb_cont : ContinuousOn (planarWirtingerDerivBar f) U := by
    have heq : planarWirtingerDerivBar f =
        fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 + I * fderiv ℝ f z I) :=
      funext (Complex.planarWirtingerDerivBar_eq_fderiv f)
    rw [heq]
    exact lipschitzWith_wirtingerBar_eval.continuous.comp_continuousOn hfderiv_cont
  let g : ℂ → ℂ × ℂ × ℂ := fun z ↦ (f z, planarWirtingerDeriv f z, planarWirtingerDerivBar f z)
  let g_n : ℕ → ℂ → ℂ × ℂ × ℂ :=
    fun n z ↦ (f_n n z, planarWirtingerDeriv (f_n n) z, planarWirtingerDerivBar (f_n n) z)
  have hg_cont : ContinuousOn g U := hf.continuousOn.prodMk (hW_cont.prodMk hWb_cont)
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K hKU hK
  have hK_img : IsCompact (g '' K) := hK.image_of_continuousOn (hg_cont.mono hKU)
  obtain ⟨M, hM⟩ := hK_img.isBounded.exists_norm_le
  let R : ℝ := max M 0 + 1
  have hS_comp : IsCompact (closedBall (0 : ℂ × ℂ × ℂ) R) := isCompact_closedBall 0 R
  have hΦ_uc : UniformContinuousOn Φ (closedBall (0 : ℂ × ℂ × ℂ) R) :=
    hS_comp.uniformContinuousOn_of_continuous hΦ_cont.continuousOn
  have htu_g : TendstoUniformlyOn g_n g atTop K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp (htriple.mono hKU)
  have hmaps_g : MapsTo g K (closedBall (0 : ℂ × ℂ × ℂ) R) := fun z hz ↦ by
    rw [mem_closedBall_zero_iff]
    exact (hM (g z) ⟨z, hz, rfl⟩).trans (by linarith [le_max_left M 0])
  have hmaps_gn : ∀ᶠ n in atTop, MapsTo (g_n n) K (closedBall (0 : ℂ × ℂ × ℂ) R) := by
    rw [Metric.tendstoUniformlyOn_iff] at htu_g
    filter_upwards [htu_g 1 one_pos] with n hn z hz
    rw [mem_closedBall_zero_iff]
    have hdist : ‖g_n n z - g z‖ < 1 := by simpa [dist_eq_norm, norm_sub_rev] using hn z hz
    have hgz : ‖g z‖ ≤ max M 0 := (hM (g z) ⟨z, hz, rfl⟩).trans (le_max_left M 0)
    calc
      ‖g_n n z‖ = ‖(g_n n z - g z) + g z‖ := by ring_nf
      _ ≤ ‖g_n n z - g z‖ + ‖g z‖ := norm_add_le _ _
      _ ≤ 1 + max M 0 := by linarith
      _ = R := by ring
  have hloc :=
    hΦ_uc.comp_tendstoLocallyUniformlyOn htu_g.tendstoLocallyUniformlyOn hmaps_g hmaps_gn
  have hcomp_unif := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp hloc
  have hlim_eq : Φ ∘ g = harmonicSphericalDeriv f := by
    funext z
    simp [Φ, g, harmonicSphericalDeriv_apply]
  have hseq_eq : ∀ n, Φ ∘ g_n n = fun z ↦ harmonicSphericalDeriv (f_n n) z := fun n ↦ by
    funext z
    simp [Φ, g_n, harmonicSphericalDeriv_apply]
  simpa [hlim_eq, hseq_eq] using hcomp_unif

/-- An entire harmonic mapping whose harmonic spherical derivative vanishes identically is
constant. -/
theorem const_of_harmonicSphericalDeriv_eq_zero {F : ℂ → ℂ} (hF : HarmonicOnNhd F univ)
    (h0 : ∀ ζ : ℂ, harmonicSphericalDeriv F ζ = 0) :
    ∃ c : ℂ, ∀ ζ : ℂ, F ζ = c := by
  have hfd0 : ∀ ζ : ℂ, fderiv ℝ F ζ = 0 := fun ζ ↦ by
    have hζ := h0 ζ
    rw [harmonicSphericalDeriv_apply, div_eq_zero_iff] at hζ
    have hden : 1 + ‖F ζ‖ ^ 2 ≠ 0 := by positivity
    have hnum : ‖planarWirtingerDeriv F ζ‖ + ‖planarWirtingerDerivBar F ζ‖ = 0 :=
      hζ.resolve_right hden
    have h1 : planarWirtingerDeriv F ζ = 0 := norm_eq_zero.mp (by
      linarith [norm_nonneg (planarWirtingerDeriv F ζ),
        norm_nonneg (planarWirtingerDerivBar F ζ)])
    have h2 : planarWirtingerDerivBar F ζ = 0 := norm_eq_zero.mp (by
      linarith [norm_nonneg (planarWirtingerDeriv F ζ),
        norm_nonneg (planarWirtingerDerivBar F ζ)])
    ext v
    rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar, h1, h2]
    simp
  have hdiff : Differentiable ℝ F := fun ζ ↦ (hF ζ (mem_univ ζ)).1.differentiableAt two_ne_zero
  exact ⟨F 0, fun ζ ↦ is_const_of_fderiv_eq_zero hdiff hfd0 ζ 0⟩

/-! ### 2. Lemma 2.1 (`⇒` direction): rescaling obstruction for `φ`-normal harmonic maps -/

private lemma tendstoLocallyUniformlyOn_comp_subseq {α β : Type*} [TopologicalSpace α]
    [UniformSpace β] {F_n : ℕ → α → β} {F : α → β} {s : Set α}
    (h : TendstoLocallyUniformlyOn F_n F atTop s) {τ : ℕ → ℕ} (hτ : Tendsto τ atTop atTop) :
    TendstoLocallyUniformlyOn (fun k ↦ F_n (τ k)) F atTop s := by
  intro u hu x hx
  obtain ⟨t, ht, H⟩ := h u hu x hx
  exact ⟨t, ht, hτ.eventually H⟩

/-- Forward implication of Lemma 2.1 (`\label{zalharfun}`, `Results_on_harmonic.tex:653-663`):
if `f` is a `φ`-normal harmonic mapping on `𝔻`, no rescaled sequence
`ζ ↦ f (z_n + ρ_n ζ / φ |z_n|)` with `z_n ∈ 𝔻` and `ρ_n → 0⁺` can converge locally uniformly
on `ℂ` to a non-constant entire harmonic mapping `F`. -/
theorem not_exists_rescaling_of_isPhiNormalHarmonic {φ : ℝ → ℝ} {f : ℂ → ℂ}
    (hφ : IsSmoothlyIncreasing φ) (hf : HarmonicOnNhd f (ball (0 : ℂ) 1))
    (hnorm : IsPhiNormalHarmonic φ f) :
    ¬ ∃ (z : ℕ → ℂ) (ρ : ℕ → ℝ) (F : ℂ → ℂ),
      (∀ n, z n ∈ ball (0 : ℂ) 1) ∧ (∀ n, 0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧
        HarmonicOnNhd F univ ∧ (¬ ∃ c : ℂ, ∀ ζ, F ζ = c) ∧
        TendstoLocallyUniformlyOn
          (fun n ζ ↦ f (z n + (ρ n : ℂ) * ζ / (φ ‖z n‖ : ℂ))) F atTop univ := by
  rintro ⟨z, ρ, F, hz, hρ_pos, hρ_lim, hF_harm, hF_nonconst, hconv⟩
  rw [isSmoothlyIncreasing_def] at hφ
  rw [isPhiNormalHarmonic_iff] at hnorm
  have hφ_cont := hφ.1
  have hφ_pos := hφ.2.1
  have hφ_lb := hφ.2.2.2.1
  have hφ_ratio := hφ.2.2.2.2.2
  obtain ⟨M₀, hM₀⟩ := hnorm.2
  let M : ℝ := max M₀ 0
  have hbdd : ∀ w ∈ ball (0 : ℂ) 1, harmonicSphericalDeriv f w / φ ‖w‖ ≤ M := fun w hw ↦
    (hM₀ ⟨w, hw, rfl⟩).trans (le_max_left M₀ 0)
  obtain ⟨r, hr_mem, ψ, hψ_mono, hψ_lim⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n ↦ ‖z n‖) (fun n ↦ ⟨norm_nonneg (z n), (mem_ball_zero_iff.mp (hz n)).le⟩)
  have hF_zero : ∀ ζ₀ : ℂ, harmonicSphericalDeriv F ζ₀ = 0 := fun ζ₀ ↦ by
    let R : ℝ := ‖ζ₀‖ + 1
    have hR : 0 < R := by positivity
    have hball_mem : ∀ᶠ n in atTop, ∀ ζ ∈ ball (0 : ℂ) R,
        z n + (ρ n : ℂ) * ζ / (φ ‖z n‖ : ℂ) ∈ ball (0 : ℂ) 1 := by
      have hρR : Tendsto (fun n ↦ ρ n * R) atTop (𝓝 0) := by
        simpa using hρ_lim.mul_const R
      filter_upwards [hρR.eventually (gt_mem_nhds zero_lt_one)] with n hn ζ hζ
      rw [mem_ball_zero_iff] at hζ ⊢
      have hzn_Ico : ‖z n‖ ∈ Ico (0 : ℝ) 1 := ⟨norm_nonneg _, mem_ball_zero_iff.mp (hz n)⟩
      have hφ_zn_pos : 0 < φ ‖z n‖ := hφ_pos _ hzn_Ico
      have h1_sub_pos : 0 < 1 - ‖z n‖ := sub_pos.mpr hzn_Ico.2
      have hinv_le : 1 / φ ‖z n‖ ≤ 1 - ‖z n‖ :=
        (div_le_iff₀ hφ_zn_pos).mpr (by simpa [mul_comm] using hφ_lb _ hzn_Ico)
      have hstep : ‖(ρ n : ℂ) * ζ / (φ ‖z n‖ : ℂ)‖ ≤ ρ n * R * (1 - ‖z n‖) := by
        rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (hρ_pos n).le, Real.norm_of_nonneg hφ_zn_pos.le, div_eq_mul_inv]
        have ha : ρ n * ‖ζ‖ ≤ ρ n * R :=
          mul_le_mul_of_nonneg_left hζ.le (hρ_pos n).le
        have hb : (φ ‖z n‖)⁻¹ ≤ 1 - ‖z n‖ := by simpa [one_div] using hinv_le
        exact mul_le_mul ha hb (inv_nonneg.mpr hφ_zn_pos.le) (mul_nonneg (hρ_pos n).le hR.le)
      calc
        ‖z n + (ρ n : ℂ) * ζ / (φ ‖z n‖ : ℂ)‖
            ≤ ‖z n‖ + ‖(ρ n : ℂ) * ζ / (φ ‖z n‖ : ℂ)‖ := norm_add_le _ _
        _ ≤ ‖z n‖ + (ρ n * R) * (1 - ‖z n‖) := by linarith
        _ < ‖z n‖ + 1 * (1 - ‖z n‖) := by gcongr
        _ = 1 := by ring
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hball_mem
    let τ : ℕ → ℕ := fun k ↦ ψ (k + K₀)
    have hτ_top : Tendsto τ atTop atTop :=
      hψ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat K₀)
    have hk_ball : ∀ k : ℕ, ∀ ζ ∈ ball (0 : ℂ) R,
        z (τ k) + (ρ (τ k) : ℂ) * ζ / (φ ‖z (τ k)‖ : ℂ) ∈ ball (0 : ℂ) 1 := fun k ζ hζ ↦
      hK₀ (τ k) (le_trans (Nat.le_add_left K₀ k) (hψ_mono.id_le _)) ζ hζ
    let G_n : ℕ → ℂ → ℂ := fun k ζ ↦ f (z (τ k) + (ρ (τ k) : ℂ) * ζ / (φ ‖z (τ k)‖ : ℂ))
    have hG_harm : ∀ k : ℕ, HarmonicOnNhd (G_n k) (ball (0 : ℂ) R) := fun k ↦ by
      have heq : G_n k = fun ζ ↦ f (z (τ k) + ((ρ (τ k) / φ ‖z (τ k)‖ : ℝ) : ℂ) * ζ) := by
        funext ζ
        simp only [G_n]
        congr 2
        push_cast
        ring
      rw [heq]
      refine harmonicOnNhd_comp_affine (z (τ k)) hf fun ζ hζ ↦ ?_
      have hw := hk_ball k ζ hζ
      simpa [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using hw
    have hG_conv : TendstoLocallyUniformlyOn G_n F atTop (ball (0 : ℂ) R) :=
      (tendstoLocallyUniformlyOn_comp_subseq hconv hτ_top).mono (subset_univ _)
    have hGsph_conv : TendstoLocallyUniformlyOn (fun k ζ ↦ harmonicSphericalDeriv (G_n k) ζ)
        (harmonicSphericalDeriv F) atTop (ball (0 : ℂ) R) :=
      tendstoLocallyUniformlyOn_harmonicSphericalDeriv isOpen_ball hG_harm
        (hF_harm.mono (subset_univ _)) hG_conv
    have hζ₀_ball : ζ₀ ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff]
      linarith
    have hlim_sph : Tendsto (fun k ↦ harmonicSphericalDeriv (G_n k) ζ₀) atTop
        (𝓝 (harmonicSphericalDeriv F ζ₀)) := hGsph_conv.tendsto_at hζ₀_ball
    let w : ℕ → ℂ := fun k ↦ z (τ k) + (ρ (τ k) : ℂ) * ζ₀ / (φ ‖z (τ k)‖ : ℂ)
    have hw_mem : ∀ k : ℕ, w k ∈ ball (0 : ℂ) 1 := fun k ↦ hk_ball k ζ₀ hζ₀_ball
    have hratio_bdd : ∀ᶠ k in atTop, φ ‖w k‖ / φ ‖z (τ k)‖ ≤ 2 := by
      rcases eq_or_lt_of_le hr_mem.2 with rfl | hr_lt
      · have hK_comp : IsCompact (closedBall (0 : ℂ) ‖ζ₀‖) := isCompact_closedBall 0 ‖ζ₀‖
        obtain ⟨δ, hδ_Ico, hδ_spec⟩ := hφ_ratio (closedBall (0 : ℂ) ‖ζ₀‖) hK_comp 1 one_pos
        have hτ_norm : Tendsto (fun k ↦ ‖z (τ k)‖) atTop (𝓝 1) :=
          hψ_lim.comp (tendsto_add_atTop_nat K₀)
        have hτ_ρ : Tendsto (fun k ↦ ρ (τ k)) atTop (𝓝 0) := hρ_lim.comp hτ_top
        have hδ_lt : δ < 1 := hδ_Ico.2
        have hev_δ : ∀ᶠ k in atTop, δ ≤ ‖z (τ k)‖ :=
          hτ_norm.eventually (le_mem_nhds hδ_lt)
        have hev_ρ : ∀ᶠ k in atTop, ρ (τ k) ≤ 1 :=
          hτ_ρ.eventually (ge_mem_nhds zero_lt_one)
        filter_upwards [hev_δ, hev_ρ] with k hkδ hkρ
        have hlt1 : ‖z (τ k)‖ < 1 := mem_ball_zero_iff.mp (hz (τ k))
        have hu_mem : (ρ (τ k) : ℂ) * ζ₀ ∈ closedBall (0 : ℂ) ‖ζ₀‖ := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hρ_pos (τ k)).le]
          exact mul_le_of_le_one_left (norm_nonneg _) hkρ
        have hspec := (hδ_spec (z (τ k)) hkδ hlt1 ((ρ (τ k) : ℂ) * ζ₀) hu_mem).2
        have hwk_eq : w k = z (τ k) + ((ρ (τ k) : ℂ) * ζ₀) / (φ ‖z (τ k)‖ : ℂ) := by
          simp only [w, mul_div_assoc]
        rw [hwk_eq]
        linarith [(abs_lt.mp hspec).2]
      · have hr_Ico : r ∈ Ico (0 : ℝ) 1 := ⟨hr_mem.1, hr_lt⟩
        have hφr_pos : 0 < φ r := hφ_pos r hr_Ico
        have hτ_norm : Tendsto (fun k ↦ ‖z (τ k)‖) atTop (𝓝 r) :=
          hψ_lim.comp (tendsto_add_atTop_nat K₀)
        have hτ_ρ : Tendsto (fun k ↦ ρ (τ k)) atTop (𝓝 0) := hρ_lim.comp hτ_top
        have hw_diff_lim : Tendsto (fun k ↦ ‖w k - z (τ k)‖) atTop (𝓝 0) := by
          have h0 : Tendsto (fun k ↦ ρ (τ k) * ‖ζ₀‖) atTop (𝓝 0) := by
            simpa using hτ_ρ.mul_const ‖ζ₀‖
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
            (fun k ↦ norm_nonneg _) fun k ↦ ?_
          have hzn_Ico : ‖z (τ k)‖ ∈ Ico (0 : ℝ) 1 :=
            ⟨norm_nonneg _, mem_ball_zero_iff.mp (hz (τ k))⟩
          have hφ_zn_pos : 0 < φ ‖z (τ k)‖ := hφ_pos _ hzn_Ico
          have h1_sub_le : 1 - ‖z (τ k)‖ ≤ 1 := by linarith [norm_nonneg (z (τ k))]
          have hinv_le : (φ ‖z (τ k)‖)⁻¹ ≤ 1 := by
            have := hφ_lb _ hzn_Ico
            have hinv1 : (φ ‖z (τ k)‖)⁻¹ ≤ 1 - ‖z (τ k)‖ :=
              (inv_le_iff_one_le_mul₀ hφ_zn_pos).mpr (by simpa [mul_comm] using this)
            linarith
          simp only [w, add_sub_cancel_left, norm_div, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hρ_pos (τ k)).le, Real.norm_of_nonneg hφ_zn_pos.le]
          rw [div_eq_mul_inv]
          calc
            ρ (τ k) * ‖ζ₀‖ * (φ ‖z (τ k)‖)⁻¹ ≤ ρ (τ k) * ‖ζ₀‖ * 1 := by
              gcongr
              exact mul_nonneg (hρ_pos (τ k)).le (norm_nonneg _)
            _ = ρ (τ k) * ‖ζ₀‖ := mul_one _
        have hw_norm_lim : Tendsto (fun k ↦ ‖w k‖) atTop (𝓝 r) := by
          have hdiff0 : Tendsto (fun k ↦ ‖w k‖ - ‖z (τ k)‖) atTop (𝓝 0) := by
            refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw_diff_lim
              (fun k ↦ norm_nonneg _) fun k ↦ ?_
            simpa [Real.norm_eq_abs] using abs_norm_sub_norm_le (w k) (z (τ k))
          simpa using hdiff0.add hτ_norm
        have hτ_within : Tendsto (fun k ↦ ‖z (τ k)‖) atTop (𝓝[Ico 0 1] r) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hτ_norm
            (.of_forall fun k ↦ ⟨norm_nonneg _, mem_ball_zero_iff.mp (hz (τ k))⟩)
        have hw_within : Tendsto (fun k ↦ ‖w k‖) atTop (𝓝[Ico 0 1] r) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hw_norm_lim
            (.of_forall fun k ↦ ⟨norm_nonneg _, mem_ball_zero_iff.mp (hw_mem k)⟩)
        have hφ_z_lim : Tendsto (fun k ↦ φ ‖z (τ k)‖) atTop (𝓝 (φ r)) :=
          (hφ_cont r hr_Ico).tendsto.comp hτ_within
        have hφ_w_lim : Tendsto (fun k ↦ φ ‖w k‖) atTop (𝓝 (φ r)) :=
          (hφ_cont r hr_Ico).tendsto.comp hw_within
        have hrat_lim : Tendsto (fun k ↦ φ ‖w k‖ / φ ‖z (τ k)‖) atTop (𝓝 1) := by
          simpa [Pi.div_def, div_self hφr_pos.ne'] using hφ_w_lim.div hφ_z_lim hφr_pos.ne'
        exact hrat_lim.eventually (ge_mem_nhds one_lt_two)
    have hupper : ∀ᶠ k in atTop, harmonicSphericalDeriv (G_n k) ζ₀ ≤ ρ (τ k) * (2 * M) := by
      filter_upwards [hratio_bdd] with k hk
      have hzn_Ico : ‖z (τ k)‖ ∈ Ico (0 : ℝ) 1 :=
        ⟨norm_nonneg _, mem_ball_zero_iff.mp (hz (τ k))⟩
      have hwk_Ico : ‖w k‖ ∈ Ico (0 : ℝ) 1 :=
        ⟨norm_nonneg _, mem_ball_zero_iff.mp (hw_mem k)⟩
      have hφ_zn_pos : 0 < φ ‖z (τ k)‖ := hφ_pos _ hzn_Ico
      have hφ_wk_pos : 0 < φ ‖w k‖ := hφ_pos _ hwk_Ico
      have hc_nonneg : 0 ≤ ρ (τ k) / φ ‖z (τ k)‖ := div_nonneg (hρ_pos (τ k)).le hφ_zn_pos.le
      have heq_G : G_n k = fun ζ ↦ f (z (τ k) + ((ρ (τ k) / φ ‖z (τ k)‖ : ℝ) : ℂ) * ζ) := by
        funext ζ
        simp only [G_n]
        congr 2
        push_cast
        ring
      have hGsph_eq : harmonicSphericalDeriv (G_n k) ζ₀ =
          (ρ (τ k) / φ ‖z (τ k)‖) * harmonicSphericalDeriv f (w k) := by
        rw [heq_G]
        have hw_eq : z (τ k) + ((ρ (τ k) / φ ‖z (τ k)‖ : ℝ) : ℂ) * ζ₀ = w k := by
          simp only [w]; push_cast; ring
        have haff := harmonicSphericalDeriv_comp_real_affine (f := f) (z₀ := z (τ k)) (ζ := ζ₀)
          hc_nonneg (by rw [hw_eq]; exact hf (w k) (hw_mem k))
        rw [hw_eq] at haff
        exact haff
      rw [hGsph_eq]
      have hfac : (ρ (τ k) / φ ‖z (τ k)‖) * harmonicSphericalDeriv f (w k) =
          ρ (τ k) * ((φ ‖w k‖ / φ ‖z (τ k)‖) * (harmonicSphericalDeriv f (w k) / φ ‖w k‖)) := by
        field_simp [hφ_zn_pos.ne', hφ_wk_pos.ne']
      rw [hfac]
      have h1 : 0 ≤ harmonicSphericalDeriv f (w k) / φ ‖w k‖ :=
        div_nonneg (harmonicSphericalDeriv_nonneg _ _) hφ_wk_pos.le
      have h2 : harmonicSphericalDeriv f (w k) / φ ‖w k‖ ≤ M := hbdd (w k) (hw_mem k)
      have h4 : (φ ‖w k‖ / φ ‖z (τ k)‖) * (harmonicSphericalDeriv f (w k) / φ ‖w k‖) ≤ 2 * M :=
        mul_le_mul hk h2 h1 zero_le_two
      exact mul_le_mul_of_nonneg_left h4 (hρ_pos (τ k)).le
    have hlim_rhs : Tendsto (fun k ↦ ρ (τ k) * (2 * M)) atTop (𝓝 0) := by
      simpa using (hρ_lim.comp hτ_top).mul_const (2 * M)
    have hle0 : harmonicSphericalDeriv F ζ₀ ≤ 0 :=
      le_of_tendsto_of_tendsto hlim_sph hlim_rhs hupper
    exact le_antisymm hle0 (harmonicSphericalDeriv_nonneg F ζ₀)
  exact hF_nonconst (const_of_harmonicSphericalDeriv_eq_zero hF_harm hF_zero)

/-! ### 3. Lemma 2.3 (`hurwitz`): zero clustering for locally uniform limits -/

private noncomputable def sensePreservingFderivEquiv {f : ℂ → ℂ} {z₀ : ℂ}
    (hsp : ‖planarWirtingerDerivBar f z₀‖ < ‖planarWirtingerDeriv f z₀‖) :
    ℂ ≃L[ℝ] ℂ :=
  let L : ℂ →L[ℝ] ℂ := fderiv ℝ f z₀
  let lam : ℝ := minDirectionalStretch f z₀
  have hlam : 0 < lam := by
    simp only [lam, minDirectionalStretch_apply]
    exact abs_pos.mpr (sub_ne_zero.mpr hsp.ne')
  have hlow : ∀ v : ℂ, lam * ‖v‖ ≤ ‖L v‖ :=
    minDirectionalStretch_mul_norm_le_norm_fderiv f z₀
  have hinj : Function.Injective L.toLinearMap := by
    intro v₁ v₂ hv
    have h0 : L (v₁ - v₂) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hv
    have hle : lam * ‖v₁ - v₂‖ ≤ 0 := by simpa [h0] using hlow (v₁ - v₂)
    have hn : ‖v₁ - v₂‖ ≤ 0 := nonpos_of_mul_nonpos_right hle hlam
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hn)
  let e : ℂ ≃ₗ[ℝ] ℂ := L.toLinearMap.linearEquivOfInjective hinj rfl
  e.toContinuousLinearEquivOfBounds ‖L‖ lam⁻¹
    (fun v ↦ L.le_opNorm v)
    (fun w ↦ by
      have h1 : lam * ‖e.symm w‖ ≤ ‖L (e.symm w)‖ := hlow (e.symm w)
      have h2 : L (e.symm w) = w := e.apply_symm_apply w
      rw [h2] at h1
      exact (le_inv_mul_iff₀ hlam).mpr (by simpa [mul_comm] using h1))

private lemma sensePreservingFderivEquiv_toCLM {f : ℂ → ℂ} {z₀ : ℂ}
    (hsp : ‖planarWirtingerDerivBar f z₀‖ < ‖planarWirtingerDeriv f z₀‖) :
    (sensePreservingFderivEquiv hsp : ℂ →L[ℝ] ℂ) = fderiv ℝ f z₀ := by
  ext v
  rfl

private lemma hurwitz_exists_zero_closedBall_with_bound {U : Set ℂ} {f_n : ℕ → ℂ → ℂ}
    {f : ℂ → ℂ} {z₀ : ℂ} (hU : IsOpen U) (hf_n : ∀ n, HarmonicOnNhd (f_n n) U)
    (hf : HarmonicOnNhd f U) (hsp : IsSensePreservingOn f U)
    (hconv : TendstoLocallyUniformlyOn f_n f atTop U) (hz₀ : z₀ ∈ U) (hf0 : f z₀ = 0) :
    ∃ r > 0, closedBall z₀ r ⊆ U ∧ ∃ L_inv : ℂ →L[ℝ] ℂ,
      Tendsto (fun n ↦ L_inv (f_n n z₀)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∃ z ∈ closedBall z₀ r,
        f_n n z = 0 ∧ ‖z - z₀‖ ≤ 2 * ‖L_inv (f_n n z₀)‖ := by
  let L_equiv : ℂ ≃L[ℝ] ℂ := sensePreservingFderivEquiv (hsp z₀ hz₀)
  let L_inv : ℂ →L[ℝ] ℂ := L_equiv.symm.toContinuousLinearMap
  have hL_inv_f : L_inv.comp (fderiv ℝ f z₀) = ContinuousLinearMap.id ℝ ℂ := by
    ext v
    change L_equiv.symm (fderiv ℝ f z₀ v) = v
    rw [← sensePreservingFderivEquiv_toCLM (hsp z₀ hz₀)]
    exact L_equiv.symm_apply_apply v
  have hcont_fd : ContinuousAt (fderiv ℝ f) z₀ :=
    (hf z₀ hz₀).1.continuousAt_fderiv (by norm_num)
  let g : ℂ → (ℂ →L[ℝ] ℂ) :=
    fun z ↦ ContinuousLinearMap.id ℝ ℂ - L_inv.comp (fderiv ℝ f z)
  have hg_cont : ContinuousAt g z₀ := by
    let L_comp : (ℂ →L[ℝ] ℂ) →L[ℝ] (ℂ →L[ℝ] ℂ) := ContinuousLinearMap.compL ℝ ℂ ℂ ℂ L_inv
    exact continuousAt_const.sub (L_comp.continuous.continuousAt.comp hcont_fd)
  have hg_zero : g z₀ = 0 := by simp [g, hL_inv_f]
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  obtain ⟨r₂, hr₂, hr₂_bnd⟩ := Metric.continuousAt_iff.mp hg_cont (1 / 4) (by norm_num)
  let r : ℝ := min (r₁ / 2) (r₂ / 2)
  have hr_pos : 0 < r := by positivity
  have hr_sub : closedBall z₀ r ⊆ U := by
    refine Subset.trans ?_ hr₁_sub
    intro z hz
    rw [mem_closedBall] at hz
    rw [mem_ball]
    linarith [min_le_left (r₁ / 2) (r₂ / 2)]
  have hg_quarter : ∀ z ∈ closedBall z₀ r, ‖g z‖ ≤ 1 / 4 := fun z hz ↦ by
    have hmem : dist z z₀ < r₂ := by
      rw [mem_closedBall] at hz
      linarith [min_le_right (r₁ / 2) (r₂ / 2)]
    have hdist := hr₂_bnd hmem
    rw [hg_zero, dist_zero_right] at hdist
    exact hdist.le
  have hfd_conv := tendstoLocallyUniformlyOn_fderiv_of_harmonicOnNhd hU hf_n hf hconv
  have hfd_unif : TendstoUniformlyOn (fun n z ↦ fderiv ℝ (f_n n) z) (fderiv ℝ f) atTop
      (closedBall z₀ r) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall z₀ r)).mp (hfd_conv.mono hr_sub)
  rw [Metric.tendstoUniformlyOn_iff] at hfd_unif
  let η : ℝ := 1 / (4 * (‖L_inv‖ + 1))
  have hη : 0 < η := by positivity
  have hev_fd := hfd_unif η hη
  have hev_z₀ : Tendsto (fun n ↦ f_n n z₀) atTop (𝓝 0) := by
    simpa [hf0] using hconv.tendsto_at hz₀
  have hlim_Linv : Tendsto (fun n ↦ L_inv (f_n n z₀)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using L_inv.continuous.continuousAt.tendsto.comp hev_z₀
  have hev_disp : ∀ᶠ n in atTop, ‖L_inv (f_n n z₀)‖ ≤ r / 2 :=
    (by simpa using hlim_Linv.norm : Tendsto (fun n ↦ ‖L_inv (f_n n z₀)‖) atTop (𝓝 0)).eventually
      (ge_mem_nhds (half_pos hr_pos))
  refine ⟨r, hr_pos, hr_sub, L_inv, hlim_Linv, ?_⟩
  filter_upwards [hev_fd, hev_disp] with n hfd_n hdisp_n
  let Φ : ℂ → ℂ := fun z ↦ z - L_inv (f_n n z)
  have hΦ_diff : ∀ z ∈ closedBall z₀ r, DifferentiableAt ℝ Φ z := fun z hz ↦
    differentiableAt_id.sub (L_inv.differentiableAt.comp z
      ((hf_n n z (hr_sub hz)).1.differentiableAt two_ne_zero))
  have hΦ_fderiv : ∀ z ∈ closedBall z₀ r,
      fderiv ℝ Φ z = ContinuousLinearMap.id ℝ ℂ - L_inv.comp (fderiv ℝ (f_n n) z) := by
    intro z hz
    have hd1 : HasFDerivAt (fun x : ℂ ↦ x) (ContinuousLinearMap.id ℝ ℂ) z := hasFDerivAt_id z
    have hd2 : HasFDerivAt (fun x : ℂ ↦ L_inv (f_n n x))
        (L_inv.comp (fderiv ℝ (f_n n) z)) z :=
      L_inv.hasFDerivAt.comp z
        ((hf_n n z (hr_sub hz)).1.differentiableAt two_ne_zero).hasFDerivAt
    exact (hd1.sub hd2).fderiv
  have hΦ_norm : ∀ z ∈ closedBall z₀ r, ‖fderiv ℝ Φ z‖ ≤ 1 / 2 := fun z hz ↦ by
    rw [hΦ_fderiv z hz]
    have hdecomp : ContinuousLinearMap.id ℝ ℂ - L_inv.comp (fderiv ℝ (f_n n) z) =
        g z + L_inv.comp (fderiv ℝ f z - fderiv ℝ (f_n n) z) := by
      ext v
      simp [g]
    rw [hdecomp]
    have h2 : ‖L_inv.comp (fderiv ℝ f z - fderiv ℝ (f_n n) z)‖ ≤ 1 / 4 := by
      have hfd_bnd : ‖fderiv ℝ f z - fderiv ℝ (f_n n) z‖ ≤ η := by
        simpa [dist_eq_norm] using (hfd_n z hz).le
      calc
        ‖L_inv.comp (fderiv ℝ f z - fderiv ℝ (f_n n) z)‖
            ≤ ‖L_inv‖ * ‖fderiv ℝ f z - fderiv ℝ (f_n n) z‖ := L_inv.opNorm_comp_le _
        _ ≤ ‖L_inv‖ * η := mul_le_mul_of_nonneg_left hfd_bnd (norm_nonneg _)
        _ ≤ (‖L_inv‖ + 1) * η := by gcongr; linarith
        _ = 1 / 4 := by simp only [η]; field_simp [show ‖L_inv‖ + 1 ≠ 0 by positivity]
    calc
      ‖g z + L_inv.comp (fderiv ℝ f z - fderiv ℝ (f_n n) z)‖
          ≤ ‖g z‖ + ‖L_inv.comp (fderiv ℝ f z - fderiv ℝ (f_n n) z)‖ := norm_add_le _ _
      _ ≤ 1 / 4 + 1 / 4 := add_le_add (hg_quarter z hz) h2
      _ = 1 / 2 := by norm_num
  have hΦ_lip : LipschitzOnWith (2⁻¹ : NNReal) Φ (closedBall z₀ r) :=
    (convex_closedBall z₀ r).lipschitzOnWith_of_nnNorm_fderiv_le hΦ_diff
      fun z hz ↦ by
        rw [← NNReal.coe_le_coe]
        simpa [one_div] using hΦ_norm z hz
  have hΦ_maps : MapsTo Φ (closedBall z₀ r) (closedBall z₀ r) := fun z hz ↦ by
    rw [mem_closedBall] at hz ⊢
    have hlip := (convex_closedBall z₀ r).norm_image_sub_le_of_norm_fderiv_le hΦ_diff hΦ_norm
      (mem_closedBall_self hr_pos.le) hz
    have hΦz₀ : Φ z₀ - z₀ = -L_inv (f_n n z₀) := by simp [Φ]
    calc
      dist (Φ z) z₀ = ‖Φ z - z₀‖ := dist_eq_norm _ _
      _ = ‖(Φ z - Φ z₀) + (Φ z₀ - z₀)‖ := by ring_nf
      _ ≤ ‖Φ z - Φ z₀‖ + ‖Φ z₀ - z₀‖ := norm_add_le _ _
      _ ≤ (1 / 2) * ‖z - z₀‖ + ‖L_inv (f_n n z₀)‖ := by
            rw [hΦz₀, norm_neg]
            exact add_le_add hlip le_rfl
      _ ≤ (1 / 2) * r + r / 2 := by
            gcongr
            simpa [dist_eq_norm] using hz
      _ = r := by ring
  have hcontract : ContractingWith (2⁻¹ : NNReal) (hΦ_maps.restrict Φ _ _) :=
    ⟨by norm_num, fun x y ↦ hΦ_lip x.2 y.2⟩
  obtain ⟨z, hz_mem, hz_fix, _⟩ := hcontract.exists_fixedPoint' isClosed_closedBall.isComplete
    hΦ_maps (mem_closedBall_self hr_pos.le) (edist_ne_top z₀ (Φ z₀))
  have hfz0 : f_n n z = 0 := by
    have hsub0 : L_inv (f_n n z) = 0 := sub_eq_zero.mp (by
      have h1 : z - L_inv (f_n n z) = z := hz_fix
      linear_combination -h1)
    exact L_equiv.symm.injective (hsub0.trans (map_zero L_inv).symm)
  have hdist_z : ‖z - z₀‖ ≤ 2 * ‖L_inv (f_n n z₀)‖ := by
    have hlip := (convex_closedBall z₀ r).norm_image_sub_le_of_norm_fderiv_le hΦ_diff hΦ_norm
      (mem_closedBall_self hr_pos.le) hz_mem
    have hΦz : Φ z = z := hz_fix
    have hΦz₀ : Φ z₀ - z₀ = -L_inv (f_n n z₀) := by simp [Φ]
    have htri : ‖z - z₀‖ ≤ (1 / 2) * ‖z - z₀‖ + ‖L_inv (f_n n z₀)‖ := by
      calc
        ‖z - z₀‖ = ‖(Φ z - Φ z₀) + (Φ z₀ - z₀)‖ := by rw [hΦz]; ring_nf
        _ ≤ ‖Φ z - Φ z₀‖ + ‖Φ z₀ - z₀‖ := norm_add_le _ _
        _ ≤ (1 / 2) * ‖z - z₀‖ + ‖L_inv (f_n n z₀)‖ := by
              rw [hΦz₀, norm_neg]
              exact add_le_add hlip le_rfl
    linarith
  exact ⟨z, hz_mem, hfz0, hdist_z⟩

/-- General open-set Hurwitz forward clustering theorem: if harmonic mappings `f_n` converge
locally uniformly on an open set `U` to a sense-preserving harmonic mapping `f` with `f z₀ = 0`
(`z₀ ∈ U`), then eventually `f_n` has zeros on a compact neighborhood `closedBall z₀ r ⊆ U`. -/
theorem hurwitz_eventually_zero_closedBall_on {U : Set ℂ} {f_n : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hf_n : ∀ n, HarmonicOnNhd (f_n n) U) (hf : HarmonicOnNhd f U)
    (hsp : IsSensePreservingOn f U) (hconv : TendstoLocallyUniformlyOn f_n f atTop U)
    (hz₀ : z₀ ∈ U) (hf0 : f z₀ = 0) :
    ∃ r > 0, closedBall z₀ r ⊆ U ∧
      ∀ᶠ n in atTop, ∃ z ∈ closedBall z₀ r, f_n n z = 0 := by
  obtain ⟨r, hr, hsub, _, _, hev⟩ :=
    hurwitz_exists_zero_closedBall_with_bound hU hf_n hf hsp hconv hz₀ hf0
  exact ⟨r, hr, hsub, hev.mono fun _ ⟨z, hz, hfz, _⟩ ↦ ⟨z, hz, hfz⟩⟩

/-- Hurwitz forward clustering theorem on `𝔻` (`Lemma 2.3`, `Results_on_harmonic.tex:697-702`):
if `f_n → f` locally uniformly on `𝔻` with `f` sense-preserving and `f z₀ = 0`, then on some
closed disk `closedBall z₀ r ⊆ 𝔻`, `f_n` eventually has a zero. -/
theorem hurwitz_eventually_zero_closedBall {f_n : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {z₀ : ℂ}
    (hf_n : ∀ n, HarmonicOnNhd (f_n n) (ball (0 : ℂ) 1)) (hf : HarmonicOnNhd f (ball (0 : ℂ) 1))
    (hsp : IsSensePreservingOn f (ball (0 : ℂ) 1))
    (hconv : TendstoLocallyUniformlyOn f_n f atTop (ball (0 : ℂ) 1))
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hf0 : f z₀ = 0) :
    ∃ r > 0, closedBall z₀ r ⊆ ball (0 : ℂ) 1 ∧
      ∀ᶠ n in atTop, ∃ z ∈ closedBall z₀ r, f_n n z = 0 :=
  hurwitz_eventually_zero_closedBall_on isOpen_ball hf_n hf hsp hconv hz₀ hf0

/-- General open-set Hurwitz theorem producing a convergent sequence of zeros `z_seq n → z₀`. -/
theorem hurwitz_tendsto_zeros_of_zero_on {U : Set ℂ} {f_n : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hf_n : ∀ n, HarmonicOnNhd (f_n n) U) (hf : HarmonicOnNhd f U)
    (hsp : IsSensePreservingOn f U) (hconv : TendstoLocallyUniformlyOn f_n f atTop U)
    (hz₀ : z₀ ∈ U) (hf0 : f z₀ = 0) :
    ∃ z_seq : ℕ → ℂ, (∀ᶠ n in atTop, z_seq n ∈ U ∧ f_n n (z_seq n) = 0) ∧
      Tendsto z_seq atTop (𝓝 z₀) := by
  obtain ⟨r, _, hr_sub, L_inv, hlim_Linv, hev_sol⟩ :=
    hurwitz_exists_zero_closedBall_with_bound hU hf_n hf hsp hconv hz₀ hf0
  classical
  let z_seq : ℕ → ℂ := fun n ↦
    if h : ∃ z ∈ closedBall z₀ r, f_n n z = 0 ∧ ‖z - z₀‖ ≤ 2 * ‖L_inv (f_n n z₀)‖
    then Classical.choose h else z₀
  refine ⟨z_seq, ?_, ?_⟩
  · filter_upwards [hev_sol] with n hn
    dsimp only [z_seq]
    split_ifs
    have hs := Classical.choose_spec hn
    exact ⟨hr_sub hs.1, hs.2.1⟩
  · have hlim_bnd : Tendsto (fun n ↦ 2 * ‖L_inv (f_n n z₀)‖) atTop (𝓝 0) := by
      simpa using hlim_Linv.norm.const_mul 2
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_bnd
      (.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hev_sol] with n hn
    dsimp only [z_seq]
    split_ifs
    exact (Classical.choose_spec hn).2.2

/-- Strong forward Hurwitz theorem on `𝔻` (`Lemma 2.3`, `Results_on_harmonic.tex:697-702`):
if `f_n → f` locally uniformly on `𝔻` with `f` sense-preserving and `f z₀ = 0`, then there is a
sequence `z_seq n ∈ 𝔻` tending to `z₀` such that eventually `f_n n (z_seq n) = 0`. -/
theorem hurwitz_tendsto_zeros_of_zero {f_n : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {z₀ : ℂ}
    (hf_n : ∀ n, HarmonicOnNhd (f_n n) (ball (0 : ℂ) 1)) (hf : HarmonicOnNhd f (ball (0 : ℂ) 1))
    (hsp : IsSensePreservingOn f (ball (0 : ℂ) 1))
    (hconv : TendstoLocallyUniformlyOn f_n f atTop (ball (0 : ℂ) 1))
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hf0 : f z₀ = 0) :
    ∃ z_seq : ℕ → ℂ, (∀ᶠ n in atTop, z_seq n ∈ ball (0 : ℂ) 1 ∧ f_n n (z_seq n) = 0) ∧
      Tendsto z_seq atTop (𝓝 z₀) :=
  hurwitz_tendsto_zeros_of_zero_on isOpen_ball hf_n hf hsp hconv hz₀ hf0

private lemma f_eq_zero_of_clusterPt {U : Set ℂ} {f_n : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hf : HarmonicOnNhd f U) (hconv : TendstoLocallyUniformlyOn f_n f atTop U)
    (hz₀ : z₀ ∈ U)
    (hclust : ∀ r > 0, ∀ N : ℕ, ∃ n ≥ N, ∃ z ∈ ball z₀ r, z ∈ U ∧ f_n n z = 0) :
    f z₀ = 0 := by
  have hnorm0 : ‖f z₀‖ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
    rw [zero_add]
    obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
    have hK_sub : closedBall z₀ (R / 2) ⊆ U := Subset.trans (fun z hz ↦ by
      rw [mem_closedBall] at hz
      rw [mem_ball]
      linarith) hRsub
    have htu : TendstoUniformlyOn f_n f atTop (closedBall z₀ (R / 2)) :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
        (isCompact_closedBall z₀ (R / 2))).mp (hconv.mono hK_sub)
    rw [Metric.tendstoUniformlyOn_iff] at htu
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htu (ε / 2) (half_pos hε))
    have hcont_f : ContinuousAt f z₀ := (hf z₀ hz₀).1.continuousAt
    obtain ⟨δ, hδ, hδ_bnd⟩ := Metric.continuousAt_iff.mp hcont_f (ε / 2) (half_pos hε)
    let r : ℝ := min δ (R / 2)
    have hr : 0 < r := lt_min hδ (half_pos hR)
    obtain ⟨n, hnN, z, hz_ball, _, hfnz⟩ := hclust r hr N
    have hz_δ : dist z z₀ < δ := lt_of_lt_of_le hz_ball (min_le_left _ _)
    have hz_cb : z ∈ closedBall z₀ (R / 2) := by
      rw [mem_closedBall]
      exact le_of_lt (lt_of_lt_of_le hz_ball (min_le_right _ _))
    have h1 : dist (f z₀) (f z) < ε / 2 := by
      rw [dist_comm]
      exact hδ_bnd hz_δ
    have h2 : dist (f z) (f_n n z) < ε / 2 := hN n hnN z hz_cb
    calc
      ‖f z₀‖ = dist (f z₀) (f_n n z) := by simp [hfnz, dist_zero_right]
      _ ≤ dist (f z₀) (f z) + dist (f z) (f_n n z) := dist_triangle _ _ _
      _ ≤ ε / 2 + ε / 2 := by linarith
      _ = ε := by ring
  exact norm_eq_zero.mp hnorm0

/-- Lemma 2.3 (`\label{hurwitz}`, `Results_on_harmonic.tex:697-702`): `z₀ ∈ 𝔻` is a zero of `f`
if and only if `z₀` is a cluster point of zeros of `{f_n}`. -/
theorem hurwitz_zero_iff_clusterPt {f_n : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {z₀ : ℂ}
    (hf_n : ∀ n, HarmonicOnNhd (f_n n) (ball (0 : ℂ) 1))
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1))
    (hsp : IsSensePreservingOn f (ball (0 : ℂ) 1))
    (hconv : TendstoLocallyUniformlyOn f_n f atTop (ball (0 : ℂ) 1))
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    f z₀ = 0 ↔
      ∀ r > 0, ∀ N : ℕ, ∃ n ≥ N, ∃ z ∈ ball z₀ r, z ∈ ball (0 : ℂ) 1 ∧ f_n n z = 0 := by
  constructor
  · intro hf0 r hr N
    obtain ⟨z_seq, hev, hlim⟩ := hurwitz_tendsto_zeros_of_zero hf_n hf hsp hconv hz₀ hf0
    have hball : ∀ᶠ n in atTop, z_seq n ∈ ball z₀ r := hlim.eventually (ball_mem_nhds z₀ hr)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hev.and hball)
    let n := max N N₁
    exact ⟨n, le_max_left _ _, z_seq n, (hN₁ n (le_max_right _ _)).2,
      (hN₁ n (le_max_right _ _)).1.1, (hN₁ n (le_max_right _ _)).1.2⟩
  · exact f_eq_zero_of_clusterPt isOpen_ball hf hconv hz₀

private noncomputable def clusterPair {f_n : ℕ → ℂ → ℂ} {z₀ : ℂ}
    (hclust : ∀ r > 0, ∀ N : ℕ, ∃ n ≥ N, ∃ z ∈ ball z₀ r, z ∈ ball (0 : ℂ) 1 ∧ f_n n z = 0) :
    ℕ → ℕ × ℂ
  | 0 => by
      classical
      have ex := hclust 1 one_pos 0
      let n := Nat.find ex
      have hn := (Nat.find_spec ex).2
      exact (n, Classical.choose hn)
  | k + 1 => by
      classical
      let prev := clusterPair hclust k
      have ex := hclust (1 / ((k : ℝ) + 2)) (by positivity) (prev.1 + 1)
      let n := Nat.find ex
      have hn := (Nat.find_spec ex).2
      exact (n, Classical.choose hn)

private lemma clusterPair_zero_spec {f_n : ℕ → ℂ → ℂ} {z₀ : ℂ}
    (hclust : ∀ r > 0, ∀ N : ℕ, ∃ n ≥ N, ∃ z ∈ ball z₀ r, z ∈ ball (0 : ℂ) 1 ∧ f_n n z = 0) :
    (clusterPair hclust 0).2 ∈ ball z₀ 1 ∧
      (clusterPair hclust 0).2 ∈ ball (0 : ℂ) 1 ∧
      f_n (clusterPair hclust 0).1 (clusterPair hclust 0).2 = 0 := by
  classical
  dsimp only [clusterPair]
  have hn := Nat.find_spec (hclust 1 one_pos 0)
  have hz := Classical.choose_spec hn.2
  exact ⟨hz.1, hz.2.1, hz.2.2⟩

private lemma clusterPair_succ_spec {f_n : ℕ → ℂ → ℂ} {z₀ : ℂ}
    (hclust : ∀ r > 0, ∀ N : ℕ, ∃ n ≥ N, ∃ z ∈ ball z₀ r, z ∈ ball (0 : ℂ) 1 ∧ f_n n z = 0)
    (k : ℕ) :
    (clusterPair hclust k).1 + 1 ≤ (clusterPair hclust (k + 1)).1 ∧
      (clusterPair hclust (k + 1)).2 ∈ ball z₀ (1 / ((k : ℝ) + 2)) ∧
      (clusterPair hclust (k + 1)).2 ∈ ball (0 : ℂ) 1 ∧
      f_n (clusterPair hclust (k + 1)).1 (clusterPair hclust (k + 1)).2 = 0 := by
  classical
  dsimp only [clusterPair]
  have hn := Nat.find_spec
    (hclust (1 / ((k : ℝ) + 2)) (by positivity) ((clusterPair hclust k).1 + 1))
  have hz := Classical.choose_spec hn.2
  exact ⟨hn.1, hz.1, hz.2.1, hz.2.2⟩

/-- Subsequence formulation of Lemma 2.3 (`\label{hurwitz}`): `z₀ ∈ 𝔻` is a zero of `f` if and
only if there exist a strictly increasing subsequence `φ` and points `z k ∈ 𝔻` with `z k → z₀`
and `f_n (φ k) (z k) = 0`. -/
theorem hurwitz_zero_iff_exists_subseq {f_n : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {z₀ : ℂ}
    (hf_n : ∀ n, HarmonicOnNhd (f_n n) (ball (0 : ℂ) 1))
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1))
    (hsp : IsSensePreservingOn f (ball (0 : ℂ) 1))
    (hconv : TendstoLocallyUniformlyOn f_n f atTop (ball (0 : ℂ) 1))
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    f z₀ = 0 ↔
      ∃ (φ : ℕ → ℕ) (z : ℕ → ℂ),
        StrictMono φ ∧ Tendsto z atTop (𝓝 z₀) ∧
          ∀ k, z k ∈ ball (0 : ℂ) 1 ∧ f_n (φ k) (z k) = 0 := by
  rw [hurwitz_zero_iff_clusterPt hf_n hf hsp hconv hz₀]
  constructor
  · intro hclust
    let φ : ℕ → ℕ := fun k ↦ (clusterPair hclust k).1
    let z : ℕ → ℂ := fun k ↦ (clusterPair hclust k).2
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_succ_le (clusterPair_succ_spec hclust k).1
    have hz_ball : ∀ k, dist (z k) z₀ < 1 / ((k : ℝ) + 1) := fun k ↦ by
      cases k with
      | zero => simpa [z] using (clusterPair_zero_spec hclust).1
      | succ k =>
          have h1 := (clusterPair_succ_spec hclust k).2.1
          rw [mem_ball] at h1
          simpa [z, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using h1
    have hz_mem : ∀ k, z k ∈ ball (0 : ℂ) 1 ∧ f_n (φ k) (z k) = 0 := fun k ↦ by
      cases k with
      | zero => exact ⟨(clusterPair_zero_spec hclust).2.1, (clusterPair_zero_spec hclust).2.2⟩
      | succ k =>
          exact ⟨(clusterPair_succ_spec hclust k).2.2.1, (clusterPair_succ_spec hclust k).2.2.2⟩
    have hz_lim : Tendsto z atTop (𝓝 z₀) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
      filter_upwards [eventually_ge_atTop K] with k hk
      have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by gcongr
      exact (hz_ball k).trans_le (hle.trans hK.le)
    exact ⟨φ, z, hφ_mono, hz_lim, hz_mem⟩
  · rintro ⟨φ, z, hφ_mono, hz_lim, hz_mem⟩ r hr N
    have hball : ∀ᶠ k in atTop, z k ∈ ball z₀ r := hz_lim.eventually (ball_mem_nhds z₀ hr)
    obtain ⟨K, hK⟩ := eventually_atTop.mp hball
    let k := max N K
    exact ⟨φ k, le_trans (le_max_left _ _) (hφ_mono.id_le k), z k, hK k (le_max_right _ _),
      (hz_mem k).1, (hz_mem k).2⟩

/-! ### 4. Entire harmonic representation and Liouville algebraic reduction -/

/-- Canonical entire decomposition: every complex-valued harmonic mapping on `ℂ` is of the form
`f z = h z + conj (g z)` with `h, g` entire and `g 0 = 0`. -/
theorem exists_analyticOnNhd_add_conj_of_harmonicOnNhd_univ {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f univ) :
    ∃ h g : ℂ → ℂ, AnalyticOnNhd ℂ h univ ∧ AnalyticOnNhd ℂ g univ ∧ g 0 = 0 ∧
      ∀ z, f z = h z + starRingEnd ℂ (g z) := by
  obtain ⟨U, hU_an, hU_re⟩ := (hf.comp_CLM reCLM).exists_analyticOnNhd_univ_re_eq
  obtain ⟨V, hV_an, hV_re⟩ := (hf.comp_CLM imCLM).exists_analyticOnNhd_univ_re_eq
  let a : ℂ := (U 0 - I * V 0) / 2
  let h : ℂ → ℂ := fun z ↦ (U z + I * V z) / 2 + starRingEnd ℂ a
  let g : ℂ → ℂ := fun z ↦ (U z - I * V z) / 2 - a
  have hre_half (w : ℂ) : (w + starRingEnd ℂ w) / 2 = (w.re : ℂ) := by
    rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have hdeq : ∀ z : ℂ, f z = h z + starRingEnd ℂ (g z) := fun z ↦ by
    have hUz : (U z).re = (f z).re := congrFun hU_re z
    have hVz : (V z).re = (f z).im := congrFun hV_re z
    have hsum : h z + starRingEnd ℂ (g z) =
        ((U z + starRingEnd ℂ (U z)) / 2) + I * ((V z + starRingEnd ℂ (V z)) / 2) := by
      simp only [h, g, map_sub, map_div₀, map_mul, Complex.conj_I, map_ofNat]
      ring
    rw [hsum, hre_half (U z), hre_half (V z), hUz, hVz, mul_comm I, Complex.re_add_im]
  exact ⟨h, g,
    ((hU_an.add (analyticOnNhd_const.mul hV_an)).div_const).add analyticOnNhd_const,
    ((hU_an.sub (analyticOnNhd_const.mul hV_an)).div_const).sub analyticOnNhd_const,
    sub_self a, hdeq⟩

/-- Liouville reduction (`\label{eq: hequivf}`, `Results_on_harmonic.tex:805-817`): every entire
sense-preserving harmonic mapping `f = h + conj g` (`g 0 = 0`) satisfies `g z = c * (h z - h 0)`
for a constant `c` with `‖c‖ < 1`, yields the bijective affine equivalence `f z = a ↔ h z = a*`,
and transfers all higher-order harmonic derivatives to `iteratedDeriv i h`. -/
theorem liouville_sensePreserving_entire {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f univ) (hsp : IsSensePreservingOn f univ) :
    ∃ (h g : ℂ → ℂ) (c : ℂ),
      AnalyticOnNhd ℂ h univ ∧ AnalyticOnNhd ℂ g univ ∧ g 0 = 0 ∧
      (∀ z, f z = h z + starRingEnd ℂ (g z)) ∧
      ‖c‖ < 1 ∧ (∀ z, g z = c * (h z - h 0)) ∧
      (∀ z, deriv g z = c * deriv h z) ∧ (∀ z, deriv h z ≠ 0) ∧
      (¬ ∃ w : ℂ, ∀ z, h z = w) ∧
      (∀ a z, f z = a ↔
        h z = (a - starRingEnd ℂ (c * a) + starRingEnd ℂ (c * h 0) -
          ((‖c‖ ^ 2 : ℝ) : ℂ) * h 0) / (1 - ((‖c‖ ^ 2 : ℝ) : ℂ))) ∧
      Function.Bijective (fun a : ℂ ↦
        (a - starRingEnd ℂ (c * a) + starRingEnd ℂ (c * h 0) -
          ((‖c‖ ^ 2 : ℝ) : ℂ) * h 0) / (1 - ((‖c‖ ^ 2 : ℝ) : ℂ))) ∧
      (∀ i : ℕ, 1 ≤ i → ∀ z : ℂ,
        harmonicAnalyticDeriv f i z = iteratedDeriv i h z ∧
        harmonicCoanalyticDeriv f i z = c * iteratedDeriv i h z) := by
  obtain ⟨h, g, hh_an, hg_an, hg0, hfg⟩ := exists_analyticOnNhd_add_conj_of_harmonicOnNhd_univ hf
  have hh_diff : Differentiable ℂ h := fun z ↦ (hh_an z (mem_univ z)).differentiableAt
  have hg_diff : Differentiable ℂ g := fun z ↦ (hg_an z (mem_univ z)).differentiableAt
  have hf_eq : f = fun z ↦ h z + starRingEnd ℂ (g z) := funext hfg
  have hsp_hg : ∀ z, ‖deriv g z‖ < ‖deriv h z‖ := by
    intro z
    have hsp' : IsSensePreservingOn (fun w ↦ h w + starRingEnd ℂ (g w)) univ := by
      simpa [← hf_eq] using hsp
    exact (isSensePreservingOn_add_conj_iff (fun w _ ↦ hh_diff w)
      (fun w _ ↦ hg_diff w)).mp hsp' z (mem_univ z)
  have hderiv_ne : ∀ z, deriv h z ≠ 0 := fun z ↦ by
    have hpos : 0 < ‖deriv h z‖ := (norm_nonneg (deriv g z)).trans_lt (hsp_hg z)
    exact norm_pos_iff.mp hpos
  let ω : ℂ → ℂ := fun z ↦ deriv g z / deriv h z
  have hω_diff : Differentiable ℂ ω := by
    have hdg_diff : Differentiable ℂ (deriv g) := fun z ↦
      (hg_an z (mem_univ z)).deriv.differentiableAt
    have hdh_diff : Differentiable ℂ (deriv h) := fun z ↦
      (hh_an z (mem_univ z)).deriv.differentiableAt
    exact hdg_diff.div hdh_diff hderiv_ne
  have hω_bdd : Bornology.IsBounded (range ω) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [norm_div]
    exact (div_le_one ((norm_nonneg _).trans_lt (hsp_hg z))).mpr (hsp_hg z).le
  obtain ⟨c, hc_const⟩ := hω_diff.exists_const_forall_eq_of_bounded hω_bdd
  have hc_norm : ‖c‖ < 1 := by
    have h0 := hc_const 0
    rw [← h0, norm_div]
    exact (div_lt_one ((norm_nonneg _).trans_lt (hsp_hg 0))).mpr (hsp_hg 0)
  have hderiv_eq : ∀ z, deriv g z = c * deriv h z := fun z ↦ by
    have hz := hc_const z
    dsimp only [ω] at hz
    exact (div_eq_iff (hderiv_ne z)).mp hz
  have hg_formula : ∀ z, g z = c * (h z - h 0) := fun z ↦ by
    let φ : ℂ → ℂ := fun w ↦ g w - c * (h w - h 0)
    have hφ_diff : Differentiable ℂ φ :=
      hg_diff.sub (differentiable_const c |>.mul (hh_diff.sub_const (h 0)))
    have hφ_deriv : ∀ w, deriv φ w = 0 := fun w ↦ by
      have hd : HasDerivAt φ (deriv g w - c * deriv h w) w := by
        have h1 := (hg_diff w).hasDerivAt
        have h2 := ((hh_diff w).hasDerivAt.sub_const (h 0)).const_mul c
        exact h1.sub h2
      rw [hd.deriv, hderiv_eq w, sub_self]
    have hφ_const := is_const_of_deriv_eq_zero hφ_diff hφ_deriv z 0
    have hφ0 : φ 0 = 0 := by simp [φ, hg0]
    rw [hφ0] at hφ_const
    exact sub_eq_zero.mp hφ_const
  have hh_nonconst : ¬ ∃ w : ℂ, ∀ z, h z = w := by
    rintro ⟨w, hw⟩
    have hfun : h = fun _ ↦ w := funext hw
    have h0 : deriv h 0 = 0 := by simp [hfun]
    exact hderiv_ne 0 h0
  let d : ℂ := 1 - ((‖c‖ ^ 2 : ℝ) : ℂ)
  have hd_ne : d ≠ 0 := by
    have hd_real : (1 : ℝ) - ‖c‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg c]
    change (1 : ℂ) - ((‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0
    exact_mod_cast hd_real
  have hd_conj : starRingEnd ℂ d = d := by
    simp only [d, map_sub, map_one, Complex.conj_ofReal]
  have hcc : starRingEnd ℂ c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', Complex.ofReal_pow]
  let T : ℂ → ℂ := fun w ↦ w + starRingEnd ℂ (c * (w - h 0))
  let S : ℂ → ℂ := fun a ↦
    (a - starRingEnd ℂ (c * a) + starRingEnd ℂ (c * h 0) - ((‖c‖ ^ 2 : ℝ) : ℂ) * h 0) / d
  have hTS : ∀ a, T (S a) = a := fun a ↦ by
    have hdSa : d * S a =
        a - starRingEnd ℂ (c * a) + starRingEnd ℂ (c * h 0) - ((‖c‖ ^ 2 : ℝ) : ℂ) * h 0 :=
      mul_div_cancel₀ _ hd_ne
    have hdiff_mul : d * (S a - h 0) =
        a - starRingEnd ℂ (c * a) + starRingEnd ℂ (c * h 0) - h 0 := by
      calc
        d * (S a - h 0) = d * S a - d * h 0 := by ring
        _ = (a - starRingEnd ℂ (c * a) + starRingEnd ℂ (c * h 0) -
              ((‖c‖ ^ 2 : ℝ) : ℂ) * h 0) - (1 - ((‖c‖ ^ 2 : ℝ) : ℂ)) * h 0 := by rw [hdSa]
        _ = a - starRingEnd ℂ (c * a) + starRingEnd ℂ (c * h 0) - h 0 := by ring
    have hconj_mul : d * starRingEnd ℂ (S a - h 0) =
        starRingEnd ℂ a - c * a + c * h 0 - starRingEnd ℂ (h 0) := by
      have hc := congrArg (starRingEnd ℂ) hdiff_mul
      rw [map_mul, hd_conj] at hc
      conv_rhs at hc => simp only [map_sub, map_add, map_mul, Complex.conj_conj]
      exact hc
    have hd_TS : d * T (S a) = d * a := by
      calc
        d * T (S a) = d * S a + starRingEnd ℂ c * (d * starRingEnd ℂ (S a - h 0)) := by
              simp only [T, map_mul]
              ring
        _ = (a - starRingEnd ℂ (c * a) + starRingEnd ℂ (c * h 0) -
              ((‖c‖ ^ 2 : ℝ) : ℂ) * h 0) +
              starRingEnd ℂ c * (starRingEnd ℂ a - c * a + c * h 0 - starRingEnd ℂ (h 0)) := by
              rw [hdSa, hconj_mul]
        _ = a - (starRingEnd ℂ c * c) * a +
              ((starRingEnd ℂ c * c) - ((‖c‖ ^ 2 : ℝ) : ℂ)) * h 0 := by
              simp only [map_mul]
              ring
        _ = (1 - ((‖c‖ ^ 2 : ℝ) : ℂ)) * a := by rw [hcc]; ring
        _ = d * a := rfl
    exact mul_left_cancel₀ hd_ne hd_TS
  have hST : ∀ w, S (T w) = w := fun w ↦ by
    have h1 : w + starRingEnd ℂ c * starRingEnd ℂ w = T w + starRingEnd ℂ (c * h 0) := by
      simp only [T, map_mul, map_sub]
      ring
    have h2 : starRingEnd ℂ w + c * w = starRingEnd ℂ (T w) + c * h 0 := by
      have hc := congrArg (starRingEnd ℂ) h1
      simp only [map_add, map_mul, Complex.conj_conj] at hc
      exact hc
    have h3 : d * w = T w - starRingEnd ℂ (c * T w) + starRingEnd ℂ (c * h 0) -
        ((‖c‖ ^ 2 : ℝ) : ℂ) * h 0 := by
      calc
        d * w = (1 - starRingEnd ℂ c * c) * w := by rw [hcc]
        _ = (w + starRingEnd ℂ c * starRingEnd ℂ w) -
              starRingEnd ℂ c * (starRingEnd ℂ w + c * w) := by ring
        _ = (T w + starRingEnd ℂ (c * h 0)) -
              starRingEnd ℂ c * (starRingEnd ℂ (T w) + c * h 0) := by rw [h1, h2]
        _ = T w - starRingEnd ℂ (c * T w) + starRingEnd ℂ (c * h 0) -
              (starRingEnd ℂ c * c) * h 0 := by
              simp only [map_mul]
              ring
        _ = T w - starRingEnd ℂ (c * T w) + starRingEnd ℂ (c * h 0) -
              ((‖c‖ ^ 2 : ℝ) : ℂ) * h 0 := by rw [hcc]
    refine mul_left_cancel₀ hd_ne ?_
    calc
      d * S (T w) = T w - starRingEnd ℂ (c * T w) + starRingEnd ℂ (c * h 0) -
            ((‖c‖ ^ 2 : ℝ) : ℂ) * h 0 := mul_div_cancel₀ _ hd_ne
      _ = d * w := h3.symm
  have hequiv : ∀ a z, f z = a ↔ h z = S a := fun a z ↦ by
    have hfz : f z = T (h z) := by rw [hfg z, hg_formula z]
    rw [hfz]
    constructor
    · intro h1
      rw [← h1, hST]
    · intro h1
      rw [h1, hTS]
  have hbij : Function.Bijective S :=
    Function.bijective_iff_has_inverse.mpr ⟨T, hTS, hST⟩
  have hiter : ∀ i : ℕ, 1 ≤ i → ∀ z : ℂ,
      harmonicAnalyticDeriv f i z = iteratedDeriv i h z ∧
      harmonicCoanalyticDeriv f i z = c * iteratedDeriv i h z := by
    intro i hi z
    have heq_nhds : f =ᶠ[𝓝 z] fun w ↦ h w + starRingEnd ℂ (g w) :=
      Filter.Eventually.of_forall hfg
    refine ⟨harmonicAnalyticDeriv_add_conj (hh_an z (mem_univ z)) (hg_an z (mem_univ z))
      heq_nhds hi, ?_⟩
    rw [harmonicCoanalyticDeriv_add_conj (hh_an z (mem_univ z)) (hg_an z (mem_univ z))
      heq_nhds hi]
    cases i with
    | zero => omega
    | succ m =>
        have hdg_fun : deriv g = fun w ↦ c * deriv h w := funext hderiv_eq
        rw [iteratedDeriv_succ', hdg_fun, iteratedDeriv_const_mul_field, ← iteratedDeriv_succ']
  exact ⟨h, g, c, hh_an, hg_an, hg0, hfg, hc_norm, hg_formula, hderiv_eq, hderiv_ne, hh_nonconst,
    hequiv, hbij, hiter⟩

end

end Papers.arxiv_2609_19829
