module

/- Source paper attribution (adapted work):
Author: Abhishek Pandey
Title: A complete classification of isometries of quasihyperbolic domains
Source: arXiv:2611.24282 (v1), https://arxiv.org/abs/2611.24282v1
Copyright © 2026 Abhishek Pandey (retained under CC BY 4.0)
License: CC BY 4.0 — https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Adaptation: AI-generated Lean 4 formalization adapted from the source preprint.
Provided as-is without warranties (CC BY 4.0 Sec. 5); no author endorsement is implied.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2611_24282.Domains
public import TauCeti.Analysis.Complex.Conformal.Schwarzian

import PaperLib.Analysis.Complex.SchwarzianZero
import PaperLib.Analysis.GromovHyperbolicDomains.QuasihyperbolicIsometryPillar
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Papers.arxiv_2611_24282.DifferentialIdentity

/-!
# Classification of Planar Quasihyperbolic Isometries

This module formalizes the planar classification of surjective quasihyperbolic isometries between
proper planar domains from `arXiv_QH-isometries.tex`
(`arXiv:2611.24282v1`):

- **Affine pre-Schwarzian reciprocal vector (`lem:affine-vector`, `eq:global-vector`)**: if
  $P = f'' / f'$ does not vanish identically on $\Omega$, then $P$ has no zeros on $\Omega$ and
  $P(z) = -2 / ((1 + i\sigma)(z - p))$ for some $\sigma \in \mathbb{R}$ and $p \notin \Omega$.
- **Spiral flow invariance (`lem:flow`, `eq:flow-hypothesis`, `eq:flow-invariance`)**: any domain
  $\Omega \subsetneq \mathbb{C}$ satisfying
  $\langle \nabla \delta_\Omega(z), (1 + i\sigma)(z - p) \rangle = \delta_\Omega(z)$ a.e. has
  $p \in \partial \Omega$, is invariant under $\Phi_t(z) = p + e^{(1+i\sigma)t}(z - p)$, and
  scales boundary distance by $\delta_\Omega(\Phi_t(z)) = e^t \delta_\Omega(z)$.
- **Flow-invariant domain classification (`lem:spiral-domains`, `eq:domain-classification`)**: a
  proper domain invariant under $\Phi_t$ is either $\mathbb{C} \setminus \{p\}$ or a shifted spiral
  sector $p + D_{\sigma,\theta,\alpha}$ ($0 < \alpha \le 2\pi$).
- **Main classification and non-Möbius Schwarzian (`thm:main`, `rem:non-Mobius-remark`)**: every
  surjective quasihyperbolic isometry $f : \Omega \to \Omega'$ between proper planar domains, after
  postcomposition with complex conjugation if necessary, falls into exactly one of the similarity,
  reciprocal, or spiral-sector cases; conversely, every map in these three cases is a surjective
  quasihyperbolic isometry onto its image, and the spiral-sector maps with $\sigma \neq 0$ have
  nonzero Schwarzian derivative and are not Möbius.

## Main declarations

- `Arxiv261124282.affine_vector_of_boundaryDist_scaling`,
  `Arxiv261124282.affine_vector_of_preSchwarzian_ne_zero`
- `Arxiv261124282.spiralFlow`, `Arxiv261124282.frontier_and_spiralFlow_invariance`
- `Arxiv261124282.eq_compl_singleton_or_spiralDomain_of_spiralFlow_invariant`
- `Arxiv261124282.schwarzian_spiralPower`, `Arxiv261124282.not_isMobiusMapOn_spiralPower`
- `Arxiv261124282.IsPlanarSimilarityCase`, `Arxiv261124282.IsPlanarReciprocalCase`,
  `Arxiv261124282.IsPlanarSpiralSectorCase`
- `Arxiv261124282.not_similarity_and_reciprocal`, `Arxiv261124282.not_similarity_and_spiralSector`,
  `Arxiv261124282.not_reciprocal_and_spiralSector`
- `Arxiv261124282.IsQuasihyperbolicIsometry.comp_star`,
  `Arxiv261124282.planar_quasihyperbolicIsometry_classification`,
  `Arxiv261124282.isQuasihyperbolicIsometry_of_planar_classification_cases`

## Source correspondence

Read against `arXiv_QH-isometries.tex` (`arXiv:2611.24282v1`):

- `\label{lem:affine-vector}`, `\label{eq:global-vector}`:
  `Arxiv261124282.affine_vector_of_boundaryDist_scaling`,
  `Arxiv261124282.affine_vector_of_preSchwarzian_ne_zero`
- `\label{lem:flow}`, `\label{eq:flow-invariance}`:
  `Arxiv261124282.spiralFlow`, `Arxiv261124282.frontier_and_spiralFlow_invariance`
- `\label{lem:spiral-domains}`, `\label{eq:domain-classification}`:
  `Arxiv261124282.eq_compl_singleton_or_spiralDomain_of_spiralFlow_invariant`
- `\label{rem:non-Mobius-remark}`, `\label{eq:main-schwarzian}`:
  `Arxiv261124282.schwarzian_spiralPower`, `Arxiv261124282.not_isMobiusMapOn_spiralPower`
- `\label{thm:main}`,
  `\label{thm:main-spiral}`:
  `Arxiv261124282.IsPlanarSimilarityCase`, `Arxiv261124282.IsPlanarReciprocalCase`,
  `Arxiv261124282.IsPlanarSpiralSectorCase`,
  `Arxiv261124282.planar_quasihyperbolicIsometry_classification`,
  `Arxiv261124282.isQuasihyperbolicIsometry_of_planar_classification_cases`

## Formalization Notes

None.
-/

namespace Arxiv261124282

@[expose] public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate RealInnerProductSpace

private lemma one_add_I_mul_ne_zero (σ : ℝ) : (1 + Complex.I * (σ : ℂ)) ≠ 0 := by
  intro h0
  have := congr_arg Complex.re h0
  simp at this

private lemma hasDerivAt_comp_real {f : ℂ → ℂ} {f' : ℂ} {γ : ℝ → ℂ} {γ' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' (γ t)) (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun s : ℝ ↦ f (γ s)) (f' * γ') t := by
  have hc := (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hγ
  simpa [Function.comp_def, smul_eq_mul, mul_comm] using hc

private lemma hasDerivAt_cexp_const_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) (c * Complex.exp (c * (t : ℂ))) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
  have hexp := hasDerivAt_comp_real (Complex.hasDerivAt_exp (c * (t : ℂ))) harg
  simpa [mul_comm] using hexp

/-! ### 1. Affine pre-Schwarzian reciprocal vector (`lem:affine-vector`, `eq:global-vector`) -/

section AffineVector

private lemma deriv_eq_zero_of_re_const {V : Set ℂ} (hVo : IsOpen V) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h V) {c : ℝ} (hre : ∀ z ∈ V, (h z).re = c)
    {z : ℂ} (hz : z ∈ V) : deriv h z = 0 := by
  have hh_at : DifferentiableAt ℂ h z := hh.differentiableAt (hVo.mem_nhds hz)
  have hre_dir : ∀ v : ℂ, (deriv h z * v).re = 0 := fun v ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ z + (t : ℂ) * v) v 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const v).const_add z
    have hh0 : HasDerivAt h (deriv h z) (z + ((0 : ℝ) : ℂ) * v) := by
      simpa using hh_at.hasDerivAt
    have hre_map := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_comp_real hh0 hline)
    have hcont : ContinuousAt (fun t : ℝ ↦ z + (t : ℂ) * v) 0 :=
      continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    have hev : (fun t : ℝ ↦ (h (z + (t : ℂ) * v)).re) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ c := by
      filter_upwards [hcont.preimage_mem_nhds (by simpa using hVo.mem_nhds hz)] with t ht
      exact hre _ ht
    have h0 := (hasDerivAt_const (0 : ℝ) c).congr_of_eventuallyEq hev
    simpa [Function.comp_def] using hre_map.unique h0
  exact Complex.ext (by simpa using hre_dir 1)
    (by have hmul := hre_dir Complex.I; simpa [Complex.mul_re] using hmul)

private lemma re_deriv_eq_one_on_preSchwarzian_ne_zero {Ω Ω' : Set ℂ}
    (hΩo : IsOpen Ω) (hΩne : Ωᶜ.Nonempty) (hΩ'o : IsOpen Ω') (hΩ'ne : Ω'ᶜ.Nonempty)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω) (hbij : Set.BijOn f Ω Ω')
    (hbd : ∀ z ∈ Ω, Metric.boundaryDist Ω' (f z) = ‖deriv f z‖ * Metric.boundaryDist Ω z)
    {x : ℂ} (hxΩ : x ∈ Ω) (hxP : deriv (deriv f) x / deriv f x ≠ 0) :
    let q : ℂ → ℂ := fun z ↦ -2 / (deriv (deriv f) z / deriv f z)
    (deriv q x).re = 1 := by
  intro q
  let P : ℂ → ℂ := fun z ↦ deriv (deriv f) z / deriv f z
  have hderiv_ne : ∀ z ∈ Ω, deriv f z ≠ 0 := fun z hz h0 ↦ by
    have hδ' : 0 < Metric.boundaryDist Ω' (f z) :=
      Metric.boundaryDist_pos_of_isOpen hΩ'o hΩ'ne (hbij.mapsTo hz)
    have hbdz := hbd z hz; rw [h0, norm_zero, zero_mul] at hbdz; linarith
  have hf_an : AnalyticOnNhd ℂ f Ω := (Complex.analyticOnNhd_iff_differentiableOn hΩo).mpr hf
  have hP_an : AnalyticOnNhd ℂ P Ω := hf_an.deriv.deriv.div hf_an.deriv hderiv_ne
  let G : Set ℂ := Ω ∩ P ⁻¹' ({0}ᶜ : Set ℂ)
  have hGo : IsOpen G := hP_an.continuousOn.isOpen_inter_preimage hΩo isOpen_compl_singleton
  have hxG : x ∈ G := ⟨hxΩ, hxP⟩
  have hq_an : AnalyticOnNhd ℂ q G :=
    analyticOnNhd_const.div (hP_an.mono inter_subset_left) fun _ hz ↦ hz.2
  have hΩ_ne_univ : Ω ≠ Set.univ := fun h ↦ by obtain ⟨w, hw⟩ := hΩne; exact hw (h ▸ mem_univ w)
  obtain ⟨ξ, hξ, hdist_inf⟩ := exists_mem_frontier_infDist_compl_eq_dist hxΩ hΩ_ne_univ
  have hdist : dist x ξ = Metric.boundaryDist Ω x := by rw [Metric.boundaryDist_def, hdist_inf]
  let r : ℝ := Metric.boundaryDist Ω x
  have hr : 0 < r := Metric.boundaryDist_pos_of_isOpen hΩo hΩne hxΩ
  let ν : ℂ := r⁻¹ • (x - ξ)
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← dist_eq_norm, hdist,
      inv_mul_cancel₀ hr.ne']
  have hν_mul_conj : ν * star ν = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hν_norm]; norm_num
  let γ : ℝ → ℂ := fun t ↦ ξ + (t : ℂ) * ν
  have hγ_cont : Continuous γ := by fun_prop
  have hγr : γ r = x := by
    dsimp only [γ, ν]
    rw [Complex.real_smul, ← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀
      (Complex.ofReal_ne_zero.mpr hr.ne'), one_mul, add_sub_cancel]
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp
    (hγ_cont.continuousAt.preimage_mem_nhds (hγr ▸ hGo.mem_nhds hxG))
  let t₀ : ℝ := max 0 (r - δ / 2)
  have ht₀_lt : t₀ < r := max_lt hr (by linarith)
  have hγ_Ioo : ∀ t ∈ Ioo t₀ r, γ t ∈ G := fun t ht ↦ hδ_ball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have ht_ge : r - δ / 2 < t := (le_max_right 0 (r - δ / 2)).trans_lt ht.1
    exact ⟨by linarith, by linarith [ht.2]⟩)
  have hre_Ioo : ∀ t ∈ Ioo t₀ r, (deriv q (γ t)).re = 1 := fun t ht ↦ by
    have hvec : ∀ s ∈ Ioo t₀ r, (q (γ s) * star ν).re = s := fun s hs ↦ by
      have hs0 : 0 < s := (le_max_left 0 (r - δ / 2)).trans_lt hs.1
      obtain ⟨hsΩ, hs_bd, -, -, hs_diff, hs_grad⟩ :=
        boundaryDist_and_gradient_on_segment hΩo hΩne hxΩ hξ hdist hs0 hs.2
      have hzs_eq : ξ + s • (Metric.boundaryDist Ω x)⁻¹ • (x - ξ) = γ s := by
        dsimp only [γ, ν, r]; rw [Complex.real_smul]
      have hs_bd' : Metric.boundaryDist Ω (γ s) = s := by rw [← hzs_eq, hs_bd]
      have hs_grad' : gradient (Metric.boundaryDist Ω) (γ s) = ν := by
        rw [← hzs_eq, hs_grad]
      have hvi := vector_identity hΩo hΩne hΩ'o hΩ'ne hf hbij hbd hsΩ hs_diff (hγ_Ioo s hs).2
      dsimp only at hvi
      rw [hzs_eq, hs_grad', hs_bd'] at hvi
      simpa [Complex.inner, Complex.mul_re, Complex.star_def, q, P, mul_comm] using hvi
    have hq_at : HasDerivAt q (deriv q (γ t)) (γ t) :=
      (hq_an (γ t) (hγ_Ioo t ht)).differentiableAt.hasDerivAt
    have hγ_deriv : HasDerivAt γ ν t := by
      simpa [γ] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const ν).const_add ξ
    have hre_map := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_comp_real hq_at hγ_deriv).mul_const (star ν))
    have hre_deriv : HasDerivAt (fun s : ℝ ↦ (q (γ s) * star ν).re) (deriv q (γ t)).re t := by
      have hmul_eq : deriv q (γ t) * ν * star ν = deriv q (γ t) := by
        rw [mul_assoc, hν_mul_conj, mul_one]
      have hre_val : Complex.reCLM (deriv q (γ t) * ν * star ν) = (deriv q (γ t)).re := by
        rw [hmul_eq]; rfl
      have hfn : (fun s : ℝ ↦ (q (γ s) * star ν).re) = Complex.reCLM ∘ fun y ↦ q (γ y) * star ν :=
        rfl
      rw [hfn, ← hre_val]
      exact hre_map
    have hev : (fun s : ℝ ↦ (q (γ s) * star ν).re) =ᶠ[𝓝 t] id := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact hvec s hs
    exact hre_deriv.unique ((hasDerivAt_id t).congr_of_eventuallyEq hev)
  have hcont_re : ContinuousAt (fun t : ℝ ↦ (deriv q (γ t)).re) r := by
    have hdq_cont : ContinuousAt (deriv q) x := (hq_an x hxG).deriv.continuousAt
    rw [← hγr] at hdq_cont
    exact Complex.continuous_re.continuousAt.comp (hdq_cont.comp hγ_cont.continuousAt)
  have hseq_lim : Tendsto (fun n : ℕ ↦ r - (r - t₀) / ((n : ℝ) + 2)) atTop (𝓝 r) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (r - t₀) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsub := (tendsto_const_nhds (x := r)).sub hdiv
    simpa only [sub_zero] using hsub
  have hseq_val : ∀ n : ℕ, (deriv q (γ (r - (r - t₀) / ((n : ℝ) + 2)))).re = 1 := fun n ↦ by
    apply hre_Ioo
    have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpos : 0 < (r - t₀) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr ht₀_lt) (by positivity)
    have hlt : (r - t₀) / ((n : ℝ) + 2) < r - t₀ := div_lt_self (sub_pos.mpr ht₀_lt) hn2
    exact ⟨by linarith, by linarith⟩
  have hlim1 : Tendsto (fun n : ℕ ↦ (deriv q (γ (r - (r - t₀) / ((n : ℝ) + 2)))).re)
      atTop (𝓝 (deriv q x).re) := by
    simpa [hγr, Function.comp_def] using hcont_re.tendsto.comp hseq_lim
  have hlim2 : Tendsto (fun n : ℕ ↦ (deriv q (γ (r - (r - t₀) / ((n : ℝ) + 2)))).re)
      atTop (𝓝 (1 : ℝ)) := by
    simp only [hseq_val]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim1 hlim2

/-- **Affine pre-Schwarzian reciprocal vector (`lem:affine-vector`, `eq:global-vector`)**:
given a holomorphic bijection $f : \Omega \to \Omega'$ between open proper domains ($\Omega$
connected) satisfying the boundary-distance scaling identity
$\delta_{\Omega'}(f(z)) = \|f'(z)\| \delta_\Omega(z)$, if $P(z) = f''(z) / f'(z)$ does not
vanish identically on $\Omega$, then $P$ has no zeros in $\Omega$ and there exist $\sigma \in
\mathbb{R}$ and $p \notin \Omega$ such that
$$P(z) = -\frac{2}{(1 + i\sigma)(z - p)} \quad (z \in \Omega).$$ -/
theorem affine_vector_of_boundaryDist_scaling {Ω Ω' : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'ne : Ω'ᶜ.Nonempty)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω) (hbij : Set.BijOn f Ω Ω')
    (hbd : ∀ z ∈ Ω, Metric.boundaryDist Ω' (f z) = ‖deriv f z‖ * Metric.boundaryDist Ω z)
    (hP0 : ∃ z₀ ∈ Ω, deriv (deriv f) z₀ / deriv f z₀ ≠ 0) :
    (∀ z ∈ Ω, deriv (deriv f) z / deriv f z ≠ 0) ∧
      ∃ (σ : ℝ) (p : ℂ), p ∉ Ω ∧
        ∀ z ∈ Ω, deriv (deriv f) z / deriv f z = -2 / ((1 + Complex.I * (σ : ℂ)) * (z - p)) := by
  let P : ℂ → ℂ := fun z ↦ deriv (deriv f) z / deriv f z
  let q : ℂ → ℂ := fun z ↦ -2 / P z
  have hderiv_ne : ∀ z ∈ Ω, deriv f z ≠ 0 := fun z hz h0 ↦ by
    have hδ' : 0 < Metric.boundaryDist Ω' (f z) :=
      Metric.boundaryDist_pos_of_isOpen hΩ'o hΩ'ne (hbij.mapsTo hz)
    have hbdz := hbd z hz; rw [h0, norm_zero, zero_mul] at hbdz; linarith
  have hf_an : AnalyticOnNhd ℂ f Ω := (Complex.analyticOnNhd_iff_differentiableOn hΩo).mpr hf
  have hP_an : AnalyticOnNhd ℂ P Ω := hf_an.deriv.deriv.div hf_an.deriv hderiv_ne
  let G : Set ℂ := Ω ∩ P ⁻¹' ({0}ᶜ : Set ℂ)
  have hGo : IsOpen G := hP_an.continuousOn.isOpen_inter_preimage hΩo isOpen_compl_singleton
  obtain ⟨z₀, hz₀Ω, hz₀P⟩ := hP0
  have hq_an : AnalyticOnNhd ℂ q G :=
    analyticOnNhd_const.div (hP_an.mono inter_subset_left) fun _ hz ↦ hz.2
  have hre_G : ∀ x ∈ G, (deriv q x).re = 1 := fun x hx ↦
    re_deriv_eq_one_on_preSchwarzian_ne_zero hΩo hΩne hΩ'o hΩ'ne hf hbij hbd hx.1 hx.2
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hGo z₀ ⟨hz₀Ω, hz₀P⟩
  let V : Set ℂ := Metric.ball z₀ r₀
  have hVo : IsOpen V := isOpen_ball
  have hVc : IsPreconnected V := (convex_ball z₀ r₀).isPreconnected
  have hq_diffV : DifferentiableOn ℂ q V := (hq_an.mono hball).differentiableOn
  have hdq_diffV : DifferentiableOn ℂ (deriv q) V := ((hq_an.mono hball).deriv).differentiableOn
  obtain ⟨c, hc⟩ := hVo.exists_is_const_of_deriv_eq_zero hVc hdq_diffV fun z hz ↦
    deriv_eq_zero_of_re_const hVo hdq_diffV (fun w hw ↦ hre_G w (hball hw)) hz
  have hc_re : c.re = 1 := by
    rw [← hc z₀ (mem_ball_self hr₀)]; exact hre_G z₀ ⟨hz₀Ω, hz₀P⟩
  let σ : ℝ := c.im
  have hc_eq : c = 1 + Complex.I * (σ : ℂ) := by apply Complex.ext <;> simp [σ, hc_re]
  obtain ⟨b, hb⟩ := hVo.exists_eq_add_of_deriv_eq hVc hq_diffV
    (differentiableOn_id.const_mul (1 + Complex.I * (σ : ℂ)))
    fun z hz ↦ by rw [hc z hz, hc_eq]; simp
  let F : ℂ → ℂ := fun z ↦ ((1 + Complex.I * (σ : ℂ)) * z + b) * deriv (deriv f) z + 2 * deriv f z
  have hF_an : AnalyticOnNhd ℂ F Ω :=
    (((analyticOnNhd_const.mul analyticOnNhd_id).add analyticOnNhd_const).mul
      hf_an.deriv.deriv).add (analyticOnNhd_const.mul hf_an.deriv)
  have hF_ev : F =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [ball_mem_nhds z₀ hr₀] with z hz
    have hqz : q z = (1 + Complex.I * (σ : ℂ)) * z + b := by simpa [add_comm] using hb hz
    have hmul : q z * P z = -2 := div_mul_cancel₀ (-2) (hball hz).2
    rw [hqz] at hmul
    have hdf : deriv f z ≠ 0 := hderiv_ne z (hball hz).1
    have hmul' : ((1 + Complex.I * (σ : ℂ)) * z + b) * deriv (deriv f) z / deriv f z = -2 := by
      simpa [P, mul_div_assoc] using hmul
    dsimp only [F, Pi.zero_apply]
    rw [← div_mul_cancel₀ (((1 + Complex.I * (σ : ℂ)) * z + b) * deriv (deriv f) z) hdf, hmul']
    ring
  have hF_zero : ∀ z ∈ Ω, F z = 0 :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hF_an hΩc.isPreconnected hz₀Ω hF_ev
  have hP_ne_all : ∀ z ∈ Ω, P z ≠ 0 := fun z hz hPz0 ↦ by
    have hd2z0 : deriv (deriv f) z = 0 := (div_eq_zero_iff.mp hPz0).resolve_right (hderiv_ne z hz)
    have hFz := hF_zero z hz; dsimp only [F] at hFz; rw [hd2z0, mul_zero, zero_add] at hFz
    exact hderiv_ne z hz (by simpa using hFz)
  let p : ℂ := -b / (1 + Complex.I * (σ : ℂ))
  have hlin_factor : ∀ z : ℂ, (1 + Complex.I * (σ : ℂ)) * z + b =
      (1 + Complex.I * (σ : ℂ)) * (z - p) := fun z ↦ by
    dsimp only [p]; field_simp [one_add_I_mul_ne_zero σ]; ring
  have hp_not : p ∉ Ω := fun hpΩ ↦ by
    have hFp := hF_zero p hpΩ; dsimp only [F] at hFp
    rw [hlin_factor p, sub_self, mul_zero, zero_mul, zero_add] at hFp
    exact hderiv_ne p hpΩ (by simpa using hFp)
  refine ⟨hP_ne_all, σ, p, hp_not, fun z hz ↦ ?_⟩
  have hFz := hF_zero z hz; dsimp only [F] at hFz; rw [hlin_factor z] at hFz
  have hzp : z - p ≠ 0 := sub_ne_zero.mpr fun h ↦ hp_not (h ▸ hz)
  rw [div_eq_div_iff (hderiv_ne z hz) (mul_ne_zero (one_add_I_mul_ne_zero σ) hzp)]
  linear_combination hFz

/-- **Affine pre-Schwarzian reciprocal vector (`lem:affine-vector`, `eq:global-vector`)** for
a surjective holomorphic quasihyperbolic isometry between open connected proper planar domains. -/
theorem affine_vector_of_preSchwarzian_ne_zero {Ω Ω' : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'c : IsConnected Ω') (hΩ'ne : Ω'ᶜ.Nonempty)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω) (hiso : IsQuasihyperbolicIsometry Ω Ω' f)
    (hP0 : ∃ z₀ ∈ Ω, deriv (deriv f) z₀ / deriv f z₀ ≠ 0) :
    (∀ z ∈ Ω, deriv (deriv f) z / deriv f z ≠ 0) ∧
      ∃ (σ : ℝ) (p : ℂ), p ∉ Ω ∧
        ∀ z ∈ Ω, deriv (deriv f) z / deriv f z = -2 / ((1 + Complex.I * (σ : ℂ)) * (z - p)) :=
  affine_vector_of_boundaryDist_scaling hΩo hΩc hΩne hΩ'o hΩ'ne hf hiso.1
    ((boundaryDist_eq_norm_deriv_mul_iff_isQuasihyperbolicIsometry hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne
      hf hiso.1).mp hiso.2)
    hP0

end AffineVector

/-! ### 2. Spiral flow invariance (`lem:flow`, `eq:flow-hypothesis`, `eq:flow-invariance`) -/

section SpiralFlow

/-- The spiral similarity flow $\Phi_t(z) = p + e^{(1 + i\sigma)t}(z - p)$ centered at $p \in
\mathbb{C}$ with twist parameter $\sigma \in \mathbb{R}$. -/
noncomputable def spiralFlow (p : ℂ) (σ t : ℝ) (z : ℂ) : ℂ :=
  p + Complex.exp ((1 + Complex.I * (σ : ℂ)) * (t : ℂ)) * (z - p)

/-- Definitional unfolding of `spiralFlow`. -/
lemma spiralFlow_def (p : ℂ) (σ t : ℝ) (z : ℂ) :
    spiralFlow p σ t z = p + Complex.exp ((1 + Complex.I * (σ : ℂ)) * (t : ℂ)) * (z - p) :=
  rfl

/-- At time $t = 0$, `spiralFlow` is the identity. -/
@[simp]
theorem spiralFlow_zero (p : ℂ) (σ : ℝ) (z : ℂ) : spiralFlow p σ 0 z = z := by
  simp [spiralFlow_def]

/-- Group property of `spiralFlow`: $\Phi_s(\Phi_t(z)) = \Phi_{s + t}(z)$. -/
@[simp]
theorem spiralFlow_add (p : ℂ) (σ s t : ℝ) (z : ℂ) :
    spiralFlow p σ s (spiralFlow p σ t z) = spiralFlow p σ (s + t) z := by
  simp only [spiralFlow_def, add_sub_cancel_left, ← mul_assoc, ← Complex.exp_add,
    Complex.ofReal_add, mul_add]

private lemma spiralFlow_preimage_null (p : ℂ) (σ t : ℝ) {N₀ : Set ℂ}
    (hN₀ : (volume : Measure ℂ) N₀ = 0) :
    (volume : Measure ℂ) (spiralFlow p σ t ⁻¹' N₀) = 0 := by
  let c : ℂ := Complex.exp ((1 + Complex.I * (σ : ℂ)) * (t : ℂ))
  have hc : c ≠ 0 := Complex.exp_ne_zero _
  let L : ℂ ≃ₗ[ℝ] ℂ :=
    { toFun := (c * ·), invFun := (c⁻¹ * ·),
      left_inv := fun z ↦ by simp [hc], right_inv := fun z ↦ by simp [hc],
      map_add' := mul_add c, map_smul' := fun r x ↦ by simp [Complex.real_smul]; ring }
  have hpre : spiralFlow p σ t ⁻¹' N₀ = L ⁻¹' ((p - c * p + ·) ⁻¹' N₀) := by
    ext z; simp only [Set.mem_preimage, spiralFlow_def, LinearEquiv.coe_mk, L]
    have heq : p - c * p + c * z = p + c * (z - p) := by ring
    change p + c * (z - p) ∈ N₀ ↔ p - c * p + c * z ∈ N₀; rw [heq]
  rw [hpre, Measure.addHaar_preimage_linearEquiv (volume : Measure ℂ) L,
    measure_preimage_add (volume : Measure ℂ), hN₀, mul_zero]

private lemma spiralFlow_local_scaling {Ω : Set ℂ} (hΩo : IsOpen Ω) (p : ℂ) (σ : ℝ)
    (hflow : ∀ᵐ z ∂(volume.restrict Ω),
      DifferentiableAt ℝ (Metric.boundaryDist Ω) z →
        ⟪gradient (Metric.boundaryDist Ω) z, (1 + Complex.I * (σ : ℂ)) * (z - p)⟫ =
          Metric.boundaryDist Ω z)
    {x₀ : ℂ} (hx₀ : x₀ ∈ Ω) :
    ∃ h > 0, ∀ t ∈ Icc (-h) h,
      spiralFlow p σ t x₀ ∈ Ω ∧
        Metric.boundaryDist Ω (spiralFlow p σ t x₀) = Real.exp t * Metric.boundaryDist Ω x₀ := by
  have hcont : Continuous (fun q : ℝ × ℂ ↦ spiralFlow p σ q.1 q.2) := by unfold spiralFlow; fun_prop
  have hnhds : (fun q : ℝ × ℂ ↦ spiralFlow p σ q.1 q.2) ⁻¹' Ω ∈ 𝓝 ((0 : ℝ), x₀) :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using hΩo.mem_nhds hx₀)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
  rcases hnhds with ⟨U, hU, V, hV, hUV⟩
  obtain ⟨h, hh, hIh⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨r, hr, hVr⟩ := Metric.mem_nhds_iff.mp hV
  let h' : ℝ := h / 2
  have hh' : 0 < h' := half_pos hh
  have hI : uIcc (-h') h' = Icc (-h') h' := uIcc_of_le (by linarith)
  have hmem : ∀ t ∈ Icc (-h') h', ∀ y ∈ ball x₀ r, spiralFlow p σ t y ∈ Ω := fun t ht y hy ↦ by
    dsimp only [h'] at ht
    exact hUV (mk_mem_prod (hIh (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)) (hVr hy))
  have hN₁_null :
      (volume : Measure ℂ) {z | ¬ DifferentiableAt ℝ (Metric.boundaryDist Ω) z} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    simpa using (lipschitzWith_one_boundaryDist Ω).ae_differentiableAt (μ := (volume : Measure ℂ))
  have hN₂_null : (volume : Measure ℂ) (Ω ∩ {z | ¬ (DifferentiableAt ℝ (Metric.boundaryDist Ω) z →
      ⟪gradient (Metric.boundaryDist Ω) z, (1 + Complex.I * (σ : ℂ)) * (z - p)⟫ =
        Metric.boundaryDist Ω z)}) = 0 := by
    have hrest : (volume.restrict Ω) {z | ¬ (DifferentiableAt ℝ (Metric.boundaryDist Ω) z →
        ⟪gradient (Metric.boundaryDist Ω) z, (1 + Complex.I * (σ : ℂ)) * (z - p)⟫ =
          Metric.boundaryDist Ω z)} = 0 := by rw [measure_eq_zero_iff_ae_notMem]; simpa using hflow
    rwa [Measure.restrict_apply' hΩo.measurableSet, inter_comm] at hrest
  obtain ⟨N₀, hNN₀, hN₀_meas, hN₀_null⟩ :=
    exists_measurable_superset_of_null (measure_union_null hN₁_null hN₂_null)
  let S : Set (ℂ × ℝ) := {q | spiralFlow p σ q.2 q.1 ∈ N₀}
  have hS_cont : Continuous (fun q : ℂ × ℝ ↦ spiralFlow p σ q.2 q.1) := by
    unfold spiralFlow; fun_prop
  have hS_meas : MeasurableSet S := hN₀_meas.preimage hS_cont.measurable
  have hS_null : ((volume : Measure ℂ).prod (volume : Measure ℝ)) S = 0 := by
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap hS_meas,
      Measure.prod_apply (hS_meas.preimage measurable_swap)]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun t ↦ ?_)
    have hpre : Prod.mk t ⁻¹' (Prod.swap ⁻¹' S) = spiralFlow p σ t ⁻¹' N₀ := rfl
    dsimp only; rw [hpre, spiralFlow_preimage_null p σ t hN₀_null]; rfl
  have hae : ∀ᵐ y ∂(volume : Measure ℂ), ∀ᵐ t ∂(volume : Measure ℝ), spiralFlow p σ t y ∉ N₀ := by
    simpa [S] using (Measure.ae_prod_mem_iff_ae_ae_mem hS_meas.compl).mp
      (measure_eq_zero_iff_ae_notMem.mp hS_null)
  have hG : ∀ y ∈ ball x₀ r, (∀ᵐ t ∂(volume : Measure ℝ), spiralFlow p σ t y ∉ N₀) →
      ∀ t ∈ Icc (-h') h',
        Metric.boundaryDist Ω (spiralFlow p σ t y) = Real.exp t * Metric.boundaryDist Ω y := by
    intro y hy hae_y t ht
    let ψ : ℝ → ℝ := fun s ↦ Real.exp (-s) * Metric.boundaryDist Ω (spiralFlow p σ s y)
    let K₁ : NNReal := ⟨Real.exp h', (Real.exp_pos h').le⟩
    have hLip₁ : LipschitzOnWith K₁ (fun s : ℝ ↦ Real.exp (-s)) (uIcc (-h') h') := by
      rw [hI]
      refine (convex_Icc (-h') h').lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun s _ ↦ ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).hasDerivWithinAt)
        fun s hs ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, norm_mul, norm_neg, norm_one, mul_one,
        Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos (-s)).le]
      exact Real.exp_le_exp.mpr (by linarith [hs.1])
    have hflow_deriv : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ spiralFlow p σ u y)
        ((1 + Complex.I * (σ : ℂ)) * (spiralFlow p σ s y - p)) s := fun s ↦ by
      have hderiv_eq : (1 + Complex.I * (σ : ℂ)) * (spiralFlow p σ s y - p) =
          (1 + Complex.I * (σ : ℂ)) * Complex.exp ((1 + Complex.I * (σ : ℂ)) * (s : ℂ)) *
            (y - p) := by simp [spiralFlow_def]; ring
      rw [hderiv_eq]
      exact ((hasDerivAt_cexp_const_mul (1 + Complex.I * (σ : ℂ)) s).mul_const (y - p)).const_add p
    let K₂ : NNReal := ⟨‖1 + Complex.I * (σ : ℂ)‖ * Real.exp h' * ‖y - p‖, by positivity⟩
    have hLip_flow : LipschitzOnWith K₂ (fun s : ℝ ↦ spiralFlow p σ s y) (uIcc (-h') h') := by
      rw [hI]
      refine (convex_Icc (-h') h').lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun s _ ↦ (hflow_deriv s).hasDerivWithinAt) fun s hs ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      change ‖(1 + Complex.I * (σ : ℂ)) * (spiralFlow p σ s y - p)‖ ≤
        ‖1 + Complex.I * (σ : ℂ)‖ * Real.exp h' * ‖y - p‖
      have hre : ((1 + Complex.I * (σ : ℂ)) * (s : ℂ)).re = s := by
        simp [Complex.add_re, Complex.mul_re]
      rw [norm_mul, spiralFlow_def, add_sub_cancel_left, norm_mul, Complex.norm_exp, hre, mul_assoc]
      gcongr; exact hs.2
    have hAC : AbsolutelyContinuousOnInterval ψ (-h') h' :=
      hLip₁.absolutelyContinuousOnInterval.fun_mul
        ((lipschitzWith_one_boundaryDist Ω).lipschitzOnWith.comp hLip_flow
          (mapsTo_univ _ _)).absolutelyContinuousOnInterval
    have hae_deriv : ∀ᵐ s, s ∈ uIcc (-h') h' → HasDerivAt ψ 0 s := by
      filter_upwards [hae_y] with s hs_not hs_mem
      rw [hI] at hs_mem
      have hsΩ : spiralFlow p σ s y ∈ Ω := hmem s hs_mem y hy
      have hs_diff : DifferentiableAt ℝ (Metric.boundaryDist Ω) (spiralFlow p σ s y) := by
        by_contra hnot; exact hs_not (hNN₀ (Or.inl hnot))
      have hs_eq :
          ⟪gradient (Metric.boundaryDist Ω) (spiralFlow p σ s y),
            (1 + Complex.I * (σ : ℂ)) * (spiralFlow p σ s y - p)⟫ =
            Metric.boundaryDist Ω (spiralFlow p σ s y) := by
        by_contra hnot; exact hs_not (hNN₀ (Or.inr ⟨hsΩ, fun himp ↦ hnot (himp hs_diff)⟩))
      have hgrad := hs_diff.hasGradientAt
      rw [hasGradientAt_iff_hasFDerivAt] at hgrad
      have hcomp : HasDerivAt (fun u : ℝ ↦ Metric.boundaryDist Ω (spiralFlow p σ u y))
          (Metric.boundaryDist Ω (spiralFlow p σ s y)) s := by
        have hc := hgrad.comp_hasDerivAt s (hflow_deriv s)
        rw [InnerProductSpace.toDual_apply_apply, hs_eq] at hc
        exact hc
      have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-s)) s := by
        have := (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
        simpa [Function.comp_def] using this
      convert hexp.mul hcomp using 1; ring
    obtain ⟨C, hC⟩ := hAC.const_of_ae_hasDerivAt_zero hae_deriv
    have h0_mem : (0 : ℝ) ∈ uIcc (-h') h' := hI.symm ▸ ⟨by linarith, by linarith⟩
    have hψ_eq : ψ t = ψ 0 := (hC t (hI.symm ▸ ht)).trans (hC 0 h0_mem).symm
    dsimp only [ψ] at hψ_eq
    rw [neg_zero, Real.exp_zero, one_mul, spiralFlow_zero] at hψ_eq
    calc Metric.boundaryDist Ω (spiralFlow p σ t y)
        = Real.exp t * (Real.exp (-t) * Metric.boundaryDist Ω (spiralFlow p σ t y)) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ = Real.exp t * Metric.boundaryDist Ω y := by rw [hψ_eq]
  have hdense_val : ∀ t ∈ Icc (-h') h',
      Metric.boundaryDist Ω (spiralFlow p σ t x₀) = Real.exp t * Metric.boundaryDist Ω x₀ := by
    intro t ht
    let G : Set ℂ := {y : ℂ | ∀ᵐ s ∂(volume : Measure ℝ), spiralFlow p σ s y ∉ N₀}
    have h_ev : ∀ δ > 0, ∃ y ∈ ball x₀ r ∩ G, dist x₀ y < δ := by
      intro δ hδ
      let ρ := min r δ
      have hpos : 0 < (volume : Measure ℂ) (ball x₀ ρ) :=
        isOpen_ball.measure_pos (volume : Measure ℂ) (nonempty_ball.mpr (lt_min hr hδ))
      have hbad : (volume : Measure ℂ) (ball x₀ ρ ∩ Gᶜ) = 0 :=
        measure_mono_null inter_subset_right
          (by simpa [G, measure_eq_zero_iff_ae_notMem] using hae)
      have hne : (ball x₀ ρ ∩ G).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have hsub : ball x₀ ρ ⊆ ball x₀ ρ ∩ Gᶜ := fun z hz ↦ ⟨hz, fun hG ↦ by
          have hmem : z ∈ ball x₀ ρ ∩ G := ⟨hz, hG⟩
          rw [hempty] at hmem; exact hmem⟩
        have hzero : (volume : Measure ℂ) (ball x₀ ρ) = 0 := measure_mono_null hsub hbad
        exact hpos.ne' hzero
      obtain ⟨y, hyρ, hyG⟩ := hne
      exact ⟨y, ⟨mem_ball'.mpr ((mem_ball'.mp hyρ).trans_le (min_le_left _ _)), hyG⟩,
        (mem_ball'.mp hyρ).trans_le (min_le_right _ _)⟩
    choose y hy_mem hy_lt using fun n : ℕ ↦ h_ev ((n + 1 : ℝ)⁻¹) (by positivity)
    have hy_lim : Tendsto y atTop (𝓝 x₀) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hε
      refine ⟨N₁, fun n hn ↦ ?_⟩
      rw [dist_comm]
      exact (hy_lt n).trans_le ((by gcongr : ((n : ℝ) + 1)⁻¹ ≤ ((N₁ : ℝ) + 1)⁻¹).trans
        (by simpa [one_div] using hN₁.le))
    have hc1 : Continuous (fun z : ℂ ↦ Metric.boundaryDist Ω (spiralFlow p σ t z)) :=
      (Metric.continuous_boundaryDist Ω).comp (by unfold spiralFlow; fun_prop)
    have hc2 : Continuous (fun z : ℂ ↦ Real.exp t * Metric.boundaryDist Ω z) :=
      continuous_const.mul (Metric.continuous_boundaryDist Ω)
    exact tendsto_nhds_unique (hc1.continuousAt.tendsto.comp hy_lim)
      ((hc2.continuousAt.tendsto.comp hy_lim).congr fun n ↦
        (hG (y n) (hy_mem n).1 (hy_mem n).2 t ht).symm)
  exact ⟨h', hh', fun t ht ↦ ⟨hmem t ht x₀ (mem_ball_self hr), hdense_val t ht⟩⟩

/-- **Spiral flow invariance (`lem:flow`, `eq:flow-hypothesis`, `eq:flow-invariance`)**: if
$\Omega \subsetneq \mathbb{C}$ is an open connected proper domain, $p \in \mathbb{C}$,
$\sigma \in \mathbb{R}$, and
$\langle \nabla \delta_\Omega(z), (1 + i\sigma)(z - p) \rangle = \delta_\Omega(z)$ for almost
every $z \in \Omega$, then $p \in \partial \Omega$, $\Phi_t(\Omega) = \Omega$, and
$\delta_\Omega(\Phi_t(z)) = e^t \delta_\Omega(z)$ for all $t \in \mathbb{R}$ and $z \in \Omega$.
-/
theorem frontier_and_spiralFlow_invariance {Ω : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty) (p : ℂ) (σ : ℝ)
    (hflow : ∀ᵐ z ∂(volume.restrict Ω),
      DifferentiableAt ℝ (Metric.boundaryDist Ω) z →
        ⟪gradient (Metric.boundaryDist Ω) z, (1 + Complex.I * (σ : ℂ)) * (z - p)⟫ =
          Metric.boundaryDist Ω z) :
    p ∈ frontier Ω ∧ (∀ t : ℝ, spiralFlow p σ t '' Ω = Ω) ∧
      (∀ t : ℝ, ∀ z ∈ Ω,
        Metric.boundaryDist Ω (spiralFlow p σ t z) = Real.exp t * Metric.boundaryDist Ω z) := by
  have hflow_all : ∀ z ∈ Ω, ∀ t : ℝ, spiralFlow p σ t z ∈ Ω ∧
      Metric.boundaryDist Ω (spiralFlow p σ t z) = Real.exp t * Metric.boundaryDist Ω z := by
    intro z hz
    let S_z : Set ℝ := {t : ℝ | spiralFlow p σ t z ∈ Ω ∧
      Metric.boundaryDist Ω (spiralFlow p σ t z) = Real.exp t * Metric.boundaryDist Ω z}
    have hS_open : IsOpen S_z := by
      rw [Metric.isOpen_iff]
      intro t₀ ht₀
      obtain ⟨h, hh, hloc⟩ := spiralFlow_local_scaling hΩo p σ hflow ht₀.1
      refine ⟨h, hh, fun t ht ↦ ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      obtain ⟨hmem_s, hbd_s⟩ := hloc (t - t₀) ⟨by linarith, by linarith⟩
      have hexp_eq : spiralFlow p σ t z = spiralFlow p σ (t - t₀) (spiralFlow p σ t₀ z) := by
        rw [spiralFlow_add, sub_add_cancel]
      refine ⟨hexp_eq ▸ hmem_s, ?_⟩
      rw [hexp_eq, hbd_s, ht₀.2, ← mul_assoc, ← Real.exp_add, sub_add_cancel]
    have hS_closed : IsClosed S_z := by
      rw [← closure_subset_iff_isClosed]
      intro t₀ ht₀
      have hc1 : Continuous (fun t : ℝ ↦ Metric.boundaryDist Ω (spiralFlow p σ t z)) :=
        (Metric.continuous_boundaryDist Ω).comp (by unfold spiralFlow; fun_prop)
      have hc2 : Continuous (fun t : ℝ ↦ Real.exp t * Metric.boundaryDist Ω z) :=
        Real.continuous_exp.mul continuous_const
      have hbd_eq : Metric.boundaryDist Ω (spiralFlow p σ t₀ z) =
          Real.exp t₀ * Metric.boundaryDist Ω z :=
        EqOn.closure (fun t (ht : t ∈ S_z) ↦ ht.2) hc1 hc2 ht₀
      have hpos : 0 < Metric.boundaryDist Ω (spiralFlow p σ t₀ z) :=
        hbd_eq ▸ mul_pos (Real.exp_pos t₀) (Metric.boundaryDist_pos_of_isOpen hΩo hΩne hz)
      exact ⟨(Metric.boundaryDist_pos_iff_of_isOpen hΩo hΩne).mp hpos, hbd_eq⟩
    have hS_univ : S_z = univ :=
      (isClopen_iff.mp ⟨hS_closed, hS_open⟩).resolve_left
        (Set.nonempty_iff_ne_empty.mp ⟨0, by simp [S_z, hz]⟩)
    intro t
    have ht : t ∈ S_z := hS_univ ▸ mem_univ t
    exact ht
  have himg : ∀ t : ℝ, spiralFlow p σ t '' Ω = Ω := fun t ↦ by
    ext w
    exact ⟨fun ⟨z, hz, h⟩ ↦ h ▸ (hflow_all z hz t).1,
      fun hw ↦ ⟨spiralFlow p σ (-t) w, (hflow_all w hw (-t)).1,
        by rw [spiralFlow_add, add_neg_cancel, spiralFlow_zero]⟩⟩
  have hp_front : p ∈ frontier Ω := by
    obtain ⟨z₀, hz₀⟩ := hΩc.nonempty
    have hlim : Tendsto (fun t : ℝ ↦ spiralFlow p σ t z₀) atBot (𝓝 p) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hfn : (fun t : ℝ ↦ ‖spiralFlow p σ t z₀ - p‖) = fun t : ℝ ↦ Real.exp t * ‖z₀ - p‖ := by
        ext t
        have hre : ((1 + Complex.I * (σ : ℂ)) * (t : ℂ)).re = t := by
          simp [Complex.add_re, Complex.mul_re]
        rw [spiralFlow_def, add_sub_cancel_left, norm_mul, Complex.norm_exp, hre]
      rw [hfn]; simpa using Real.tendsto_exp_atBot.mul tendsto_const_nhds
    have hp_cl : p ∈ closure Ω := by
      rw [mem_closure_iff_nhds]; intro U hU
      obtain ⟨t, htU⟩ := (hlim.eventually hU).exists
      exact ⟨spiralFlow p σ t z₀, htU, (hflow_all z₀ hz₀ t).1⟩
    have hbd_lim0 : Tendsto (fun t : ℝ ↦ Metric.boundaryDist Ω (spiralFlow p σ t z₀))
        atBot (𝓝 0) := by
      have hfn : (fun t : ℝ ↦ Metric.boundaryDist Ω (spiralFlow p σ t z₀)) =
          fun t : ℝ ↦ Real.exp t * Metric.boundaryDist Ω z₀ := funext fun t ↦ (hflow_all z₀ hz₀ t).2
      rw [hfn]; simpa using Real.tendsto_exp_atBot.mul tendsto_const_nhds
    have hbd_p : Metric.boundaryDist Ω p = 0 :=
      tendsto_nhds_unique ((Metric.continuous_boundaryDist Ω).continuousAt.tendsto.comp hlim)
        hbd_lim0
    have hp_not : p ∉ Ω := fun hpΩ ↦ (Metric.boundaryDist_pos_of_isOpen hΩo hΩne hpΩ).ne' hbd_p
    refine ⟨hp_cl, ?_⟩
    rwa [hΩo.interior_eq]
  exact ⟨hp_front, himg, fun t z hz ↦ (hflow_all z hz t).2⟩

end SpiralFlow

/-! ### 3. Flow-invariant domains (`lem:spiral-domains`, `eq:domain-classification`) -/

section SpiralDomainClassification

private noncomputable def spiralUntwistCircle (σ : ℝ) (z : ℂ) : Circle :=
  if hz : z = 0 then 1 else
  ⟨(z / ‖z‖) * Complex.exp (-Complex.I * (σ : ℂ) * (Real.log ‖z‖ : ℂ)), by
    have hnorm_z : ‖z / (‖z‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
        div_self (norm_ne_zero_iff.mpr hz)]
    have hre : (-Complex.I * (σ : ℂ) * (Real.log ‖z‖ : ℂ)).re = 0 := by simp [Complex.mul_re]
    have hnorm_total :
        ‖(z / (‖z‖ : ℂ)) * Complex.exp (-Complex.I * (σ : ℂ) * (Real.log ‖z‖ : ℂ))‖ = 1 := by
      rw [norm_mul, hnorm_z, Complex.norm_exp, hre, Real.exp_zero, mul_one]
    simpa [Submonoid.unitSphere] using hnorm_total⟩

private lemma spiralUntwistCircle_coe {σ : ℝ} {z : ℂ} (hz : z ≠ 0) :
    (spiralUntwistCircle σ z : ℂ) =
      Complex.exp ((1 + Complex.I * (σ : ℂ)) * ((-Real.log ‖z‖ : ℝ) : ℂ)) * z := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hval : (spiralUntwistCircle σ z : ℂ) =
      (z / ‖z‖) * Complex.exp (-Complex.I * (σ : ℂ) * (Real.log ‖z‖ : ℂ)) := by
    simp [spiralUntwistCircle, hz]
  rw [hval, Complex.ofReal_neg, mul_neg, Complex.exp_neg, add_mul, one_mul, Complex.exp_add,
    ← Complex.ofReal_exp, Real.exp_log hnorm_pos, mul_inv, ← Complex.exp_neg]
  have h1 : -(Complex.I * (σ : ℂ) * (Real.log ‖z‖ : ℂ)) =
      -Complex.I * (σ : ℂ) * (Real.log ‖z‖ : ℂ) := by ring
  rw [h1]; ring

private lemma spiralUntwistCircle_inv {σ : ℝ} {z : ℂ} (hz : z ≠ 0) :
    Complex.exp ((1 + Complex.I * (σ : ℂ)) * (Real.log ‖z‖ : ℂ)) *
        (spiralUntwistCircle σ z : ℂ) = z := by
  rw [spiralUntwistCircle_coe hz, ← mul_assoc, ← Complex.exp_add, Complex.ofReal_neg,
    mul_neg, add_neg_cancel, Complex.exp_zero, one_mul]

private lemma spiralUntwistCircle_coe_circle {σ : ℝ} (ζ : Circle) :
    spiralUntwistCircle σ (ζ : ℂ) = ζ := by
  apply Subtype.ext
  simp [spiralUntwistCircle, Circle.coe_ne_zero ζ, Circle.norm_coe ζ]

private lemma continuousOn_spiralUntwistCircle (σ : ℝ) :
    ContinuousOn (spiralUntwistCircle σ) ({0}ᶜ : Set ℂ) := by
  have hcont_val : ContinuousOn (fun w : ℂ ↦ (spiralUntwistCircle σ w : ℂ)) ({0}ᶜ : Set ℂ) := by
    intro z hz
    have hnorm_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have h1 : ContinuousAt (fun w : ℂ ↦ (w / (‖w‖ : ℂ)) *
        Complex.exp (-Complex.I * (σ : ℂ) * (Real.log ‖w‖ : ℂ))) z :=
      (continuousAt_id.div
        (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt)
        (Complex.ofReal_ne_zero.mpr hnorm_ne)).mul
        (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
          (Complex.continuous_ofReal.continuousAt.comp
            ((Real.continuousAt_log hnorm_ne).comp continuous_norm.continuousAt))))
    have hev : (fun w : ℂ ↦ (spiralUntwistCircle σ w : ℂ)) =ᶠ[𝓝 z]
        fun w ↦ (w / (‖w‖ : ℂ)) * Complex.exp (-Complex.I * (σ : ℂ) * (Real.log ‖w‖ : ℂ)) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
      simp [spiralUntwistCircle, show w ≠ 0 from hw]
    exact (h1.congr hev.symm).continuousWithinAt
  exact continuousOn_iff_continuous_domRestrict.mpr
    ((continuousOn_iff_continuous_domRestrict.mp hcont_val).subtype_mk _)

private lemma mem_slitPlane_of_norm_eq_one_ne_neg_one {w : ℂ} (hw : ‖w‖ = 1) (hne : w ≠ -1) :
    w ∈ Complex.slitPlane := by
  by_cases him : w.im = 0
  · left
    have hsq : w.re ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq w
      rw [hw, one_pow, Complex.normSq_apply, him, mul_zero, add_zero, ← sq] at h; exact h
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · linarith
    · exact absurd (Complex.ext hm1 (by simp [him])) hne
  · exact Or.inr him

private lemma circle_open_connected_subset_eq_exp_Ioo {V : Set Circle}
    (hVo : IsOpen V) (hVc : IsConnected V) (hVne : V ≠ Set.univ) :
    ∃ (θ α : ℝ), 0 < α ∧ α ≤ 2 * Real.pi ∧ V = Circle.exp '' Ioo θ (θ + α) := by
  obtain ⟨ζ₀, hζ₀⟩ := Set.nonempty_compl.mpr hVne
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective ζ₀
  let g : Circle → ℝ := fun ζ ↦ θ₀ + Real.pi + Complex.arg (-((ζ / ζ₀ : Circle) : ℂ))
  have hslit_of_mem : ∀ ζ ∈ V, -((ζ / ζ₀ : Circle) : ℂ) ∈ Complex.slitPlane := fun ζ hζ ↦ by
    have hne : ζ ≠ ζ₀ := fun h ↦ hζ₀ (h ▸ hζ)
    have hne_neg1 : -((ζ / ζ₀ : Circle) : ℂ) ≠ -1 := fun h1 ↦
      hne (div_eq_one.mp (Subtype.ext (neg_inj.mp h1)))
    exact mem_slitPlane_of_norm_eq_one_ne_neg_one (by rw [norm_neg, Circle.norm_coe]) hne_neg1
  have hg_cont : ContinuousOn g V := fun ζ hζ ↦ by
    have harg : ContinuousAt Complex.arg (-((ζ / ζ₀ : Circle) : ℂ)) :=
      Complex.continuousAt_arg (hslit_of_mem ζ hζ)
    have hdiv_cont : ContinuousAt (fun ξ : Circle ↦ -((ξ / ζ₀ : Circle) : ℂ)) ζ :=
      (continuous_subtype_val.continuousAt.comp (continuousAt_id.div_const ζ₀)).neg
    exact (continuousAt_const.add (ContinuousAt.comp
      (f := fun ξ : Circle ↦ -((ξ / ζ₀ : Circle) : ℂ)) harg hdiv_cont)).continuousWithinAt
  have hg_left : ∀ t ∈ Ioo θ₀ (θ₀ + 2 * Real.pi), g (Circle.exp t) = t := fun t ht ↦ by
    let s : ℝ := t - (θ₀ + Real.pi)
    have hdiv : Circle.exp t / ζ₀ = Circle.exp (s + Real.pi) := by
      rw [← hθ₀, ← Circle.exp_sub]; congr 1; ring
    have hcoe : -((Circle.exp t / ζ₀ : Circle) : ℂ) = (Circle.exp s : ℂ) := by
      rw [hdiv, Circle.coe_exp, Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add,
        Complex.exp_pi_mul_I]; ring
    dsimp only [g]; rw [hcoe, Circle.arg_exp (by linarith [ht.1]) (by linarith [ht.2])]
    dsimp only [s]; ring
  have hg_right : ∀ ζ ∈ V, Circle.exp (g ζ) = ζ := fun ζ _ ↦ by
    let w : ℂ := -((ζ / ζ₀ : Circle) : ℂ)
    have hpolar : Complex.exp (Complex.arg w * Complex.I) = w := by
      have h := Complex.norm_mul_exp_arg_mul_I w
      rwa [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul] at h
    apply Subtype.ext; dsimp only [g]
    rw [Circle.coe_exp, Complex.ofReal_add, Complex.ofReal_add, add_mul, add_mul, Complex.exp_add,
      Complex.exp_add, Complex.exp_pi_mul_I, ← Circle.coe_exp, hθ₀, hpolar]
    dsimp only [w]; simp only [Circle.coe_div, mul_neg, mul_one, neg_mul, neg_neg]
    exact mul_div_cancel₀ (ζ : ℂ) (Circle.coe_ne_zero ζ₀)
  have hg_mem_Ioo : ∀ ζ ∈ V, g ζ ∈ Ioo θ₀ (θ₀ + 2 * Real.pi) := fun ζ hζ ↦ by
    let w : ℂ := -((ζ / ζ₀ : Circle) : ℂ)
    have harg_lt : Complex.arg w < Real.pi :=
      lt_of_le_of_ne (Complex.arg_le_pi w) (Complex.slitPlane_arg_ne_pi (hslit_of_mem ζ hζ))
    have harg_gt : -Real.pi < Complex.arg w := Complex.neg_pi_lt_arg w
    dsimp only [g]; exact ⟨by linarith, by linarith⟩
  let W : Set ℝ := Circle.exp ⁻¹' V ∩ Ioo θ₀ (θ₀ + 2 * Real.pi)
  have hWg : g '' V = W := by
    ext t
    exact ⟨fun ⟨ζ, hζ, h⟩ ↦ h ▸ ⟨by simpa [hg_right ζ hζ] using hζ, hg_mem_Ioo ζ hζ⟩,
      fun ⟨htV, ht_Ioo⟩ ↦ ⟨Circle.exp t, htV, hg_left t ht_Ioo⟩⟩
  have hWo : IsOpen W := (hVo.preimage Circle.exp.continuous).inter isOpen_Ioo
  have hWc : IsConnected W := hWg ▸ hVc.image g hg_cont
  have hW_bddB : BddBelow W := ⟨θ₀, fun _ ht ↦ ht.2.1.le⟩
  have hW_bddA : BddAbove W := ⟨θ₀ + 2 * Real.pi, fun _ ht ↦ ht.2.2.le⟩
  let θ : ℝ := sInf W
  let β : ℝ := sSup W
  let α : ℝ := β - θ
  have hW_eq : W = Ioo θ β := by
    ext t; constructor
    · intro ht
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hWo t ht
      have h1 : t - ε / 2 ∈ W :=
        hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      have h2 : t + ε / 2 ∈ W :=
        hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      exact ⟨lt_of_le_of_lt (csInf_le hW_bddB h1) (by linarith),
        lt_of_lt_of_le (by linarith) (le_csSup hW_bddA h2)⟩
    · rintro ⟨ht1, ht2⟩
      obtain ⟨w₁, hw₁, hw₁_lt⟩ := (csInf_lt_iff hW_bddB hWc.nonempty).mp ht1
      obtain ⟨w₂, hw₂, hw₂_gt⟩ := (lt_csSup_iff hW_bddA hWc.nonempty).mp ht2
      exact hWc.isPreconnected.ordConnected.out hw₁ hw₂ ⟨hw₁_lt.le, hw₂_gt.le⟩
  obtain ⟨t₁, ht₁⟩ := hWc.nonempty
  have hθβ : θ < β := (hW_eq ▸ ht₁).1.trans (hW_eq ▸ ht₁).2
  have hθ_ge : θ₀ ≤ θ := le_csInf hWc.nonempty fun _ ht ↦ ht.2.1.le
  have hβ_le : β ≤ θ₀ + 2 * Real.pi := csSup_le hWc.nonempty fun _ ht ↦ ht.2.2.le
  have hV_eq : V = Circle.exp '' W := by
    rw [← hWg]; ext ζ
    exact ⟨fun hζ ↦ ⟨g ζ, ⟨ζ, hζ, rfl⟩, hg_right ζ hζ⟩,
      fun ⟨_, ⟨ξ, hξ, rfl⟩, h⟩ ↦ h ▸ by rwa [hg_right ξ hξ]⟩
  refine ⟨θ, α, sub_pos.mpr hθβ, by linarith, ?_⟩
  rw [hV_eq, hW_eq, show θ + α = β by dsimp only [α]; ring]

/-- **Flow-invariant domain classification (`lem:spiral-domains`, `eq:domain-classification`)**:
any open connected proper planar domain $\Omega \subsetneq \mathbb{C}$ invariant under the
spiral similarity flow $\Phi_t(z) = p + e^{(1 + i\sigma)t}(z - p)$ for all $t \in \mathbb{R}$ is
either $\mathbb{C} \setminus \{p\}$ or a shifted spiral sector $p + D_{\sigma,\theta,\alpha}$ for
some $\theta \in \mathbb{R}$ and $0 < \alpha \le 2\pi$. -/
theorem eq_compl_singleton_or_spiralDomain_of_spiralFlow_invariant (p : ℂ) (σ : ℝ)
    {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hinv : ∀ t : ℝ, spiralFlow p σ t '' Ω = Ω) :
    Ω = ({p}ᶜ : Set ℂ) ∨
      ∃ (θ α : ℝ), 0 < α ∧ α ≤ 2 * Real.pi ∧ Ω = (p + ·) '' spiralDomain σ θ α := by
  have hp_not : p ∉ Ω := by
    intro hpΩ
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩo p hpΩ
    obtain ⟨z₀, hz₀⟩ := hΩne
    have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-t) * ‖z₀ - p‖) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul tendsto_const_nhds
    obtain ⟨t, ht⟩ := (hlim.eventually (gt_mem_nhds hr)).exists
    have hw_mem : spiralFlow p σ (-t) z₀ ∈ Ω := by
      apply hball
      have hre : ((1 + Complex.I * (σ : ℂ)) * ((-t : ℝ) : ℂ)).re = -t := by
        simp [Complex.add_re, Complex.mul_re]
      rw [Metric.mem_ball, dist_eq_norm, spiralFlow_def, add_sub_cancel_left, norm_mul,
        Complex.norm_exp, hre]
      exact ht
    exact hz₀ (hinv t ▸ ⟨spiralFlow p σ (-t) z₀, hw_mem,
      by rw [spiralFlow_add, add_neg_cancel, spiralFlow_zero]⟩)
  let D : Set ℂ := (-p + ·) '' Ω
  have hD_eq : D = (p + ·) ⁻¹' Ω := by
    ext w; simp only [D, mem_image, mem_preimage]
    exact ⟨fun ⟨z, hz, h⟩ ↦ by simpa [← h] using hz, fun hw ↦ ⟨p + w, hw, by simp⟩⟩
  have hDo : IsOpen D := hD_eq ▸ hΩo.preimage (continuous_const.add continuous_id)
  have hDc : IsConnected D := hΩc.image (-p + ·) (continuous_const.add continuous_id).continuousOn
  have h0_not : (0 : ℂ) ∉ D := by rwa [hD_eq, mem_preimage, add_zero]
  have hD_sub : D ⊆ ({0}ᶜ : Set ℂ) := fun z hz h0 ↦ h0_not (h0 ▸ hz)
  have hD_inv : ∀ t : ℝ,
      (fun w : ℂ ↦ Complex.exp ((1 + Complex.I * (σ : ℂ)) * (t : ℂ)) * w) '' D = D := by
    intro t; ext w; simp only [D, mem_image]; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨spiralFlow p σ t z, hinv t ▸ ⟨z, hz, rfl⟩,
        by simp [spiralFlow_def, sub_eq_add_neg, add_comm]⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨-p + spiralFlow p σ (-t) z,
        ⟨spiralFlow p σ (-t) z, hinv (-t) ▸ ⟨z, hz, rfl⟩, rfl⟩, ?_⟩
      simp only [spiralFlow_def]
      have heq : -p + (p + Complex.exp ((1 + Complex.I * (σ : ℂ)) * ((-t : ℝ) : ℂ)) * (z - p)) =
          Complex.exp (-((1 + Complex.I * (σ : ℂ)) * (t : ℂ))) * (-p + z) := by
        simp [Complex.ofReal_neg, mul_neg]; ring
      rw [heq, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  let V : Set Circle := {ζ : Circle | (ζ : ℂ) ∈ D}
  have hVo : IsOpen V := hDo.preimage continuous_subtype_val
  have hV_eq : V = spiralUntwistCircle σ '' D := by
    ext ζ; constructor
    · exact fun hζ ↦ ⟨(ζ : ℂ), hζ, spiralUntwistCircle_coe_circle ζ⟩
    · rintro ⟨z, hz, rfl⟩
      change (spiralUntwistCircle σ z : ℂ) ∈ D
      rw [spiralUntwistCircle_coe (hD_sub hz), ← hD_inv (-Real.log ‖z‖)]
      exact ⟨z, hz, rfl⟩
  have hVc : IsConnected V :=
    hV_eq ▸ hDc.image (spiralUntwistCircle σ) ((continuousOn_spiralUntwistCircle σ).mono hD_sub)
  have hD_char : ∀ z : ℂ, z ∈ D ↔ z ≠ 0 ∧ spiralUntwistCircle σ z ∈ V := fun z ↦
    ⟨fun hz ↦ ⟨hD_sub hz, hV_eq ▸ ⟨z, hz, rfl⟩⟩,
     fun ⟨hz0, hζ⟩ ↦ by
       rw [← spiralUntwistCircle_inv hz0 (σ := σ), ← hD_inv (Real.log ‖z‖)]
       exact ⟨(spiralUntwistCircle σ z : ℂ), hζ, rfl⟩⟩
  have hΩ_from_D : Ω = (p + ·) '' D := by
    ext z; simp only [D, mem_image]
    exact ⟨fun hz ↦ ⟨-p + z, ⟨z, hz, rfl⟩, by simp⟩, fun ⟨_, ⟨w, hw, rfl⟩, h⟩ ↦ by simpa [← h]⟩
  by_cases hV_univ : V = Set.univ
  · left
    have hD_univ : D = ({0}ᶜ : Set ℂ) := by ext z; rw [hD_char, hV_univ]; simp
    rw [hΩ_from_D, hD_univ]; ext z
    simp only [mem_image, mem_compl_iff, mem_singleton_iff]
    exact ⟨fun ⟨w, hw, h⟩ hzp ↦ hw (by linear_combination h + hzp),
      fun hz ↦ ⟨z - p, sub_ne_zero.mpr hz, by ring⟩⟩
  · right
    obtain ⟨θ, α, hα, hα2, hV_arc⟩ := circle_open_connected_subset_eq_exp_Ioo hVo hVc hV_univ
    refine ⟨θ, α, hα, hα2, ?_⟩
    rw [hΩ_from_D]; congr 1; ext z; constructor
    · intro hz
      obtain ⟨hz0, hζ⟩ := (hD_char z).mp hz
      rw [hV_arc] at hζ
      obtain ⟨β, hβ, hβ_eq⟩ := hζ
      let s : ℝ := Real.log ‖z‖
      let w : ℂ := (s : ℂ) + Complex.I * ((σ * s + β : ℝ) : ℂ)
      have hw_strip : w ∈ spiralStrip σ θ α := by
        have hre : w.re = s := by simp [w, Complex.mul_re]
        have him : w.im = σ * s + β := by simp [w, Complex.mul_im]
        rw [mem_spiralStrip, hre, him]; simpa [sub_eq_add_neg] using hβ
      refine ⟨w, hw_strip, ?_⟩
      have hexp_w : Complex.exp w =
          Complex.exp ((1 + Complex.I * (σ : ℂ)) * (s : ℂ)) * (Circle.exp β : ℂ) := by
        rw [Circle.coe_exp, ← Complex.exp_add]; congr 1
        simp only [w, Complex.ofReal_add, Complex.ofReal_mul]; ring
      rw [hexp_w, hβ_eq]; exact spiralUntwistCircle_inv hz0
    · rintro ⟨w, hw, rfl⟩
      let s : ℝ := w.re
      let β : ℝ := w.im - σ * s
      have hζV : Circle.exp β ∈ V := hV_arc ▸ ⟨β, hw, rfl⟩
      have hexp_eq : Complex.exp w =
          Complex.exp ((1 + Complex.I * (σ : ℂ)) * (s : ℂ)) * (Circle.exp β : ℂ) := by
        rw [Circle.coe_exp, ← Complex.exp_add]; congr 1
        apply Complex.ext
        · simp [s, β, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
        · simp [s, β, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
      rw [hexp_eq, ← hD_inv s]
      exact ⟨(Circle.exp β : ℂ), hζV, rfl⟩

end SpiralDomainClassification

/-! ### 4. Non-Möbius Schwarzian and Main Classification (`rem:non-Mobius-remark`, `thm:main`) -/

section MainClassification

/-- **Schwarzian derivative of spiral-power maps (`rem:non-Mobius-remark`, `eq:main-schwarzian`)**:
for $A \neq 0$, $0 < \alpha \le 2\pi$, and $z \in p + D_{\sigma,\theta,\alpha}$, the map
$g(z) = B + A \exp(\lambda_\sigma L_{\sigma,\theta,\alpha}(z - p))$ satisfies
$$S_g(z) = \frac{1 - \lambda_\sigma^2}{2(z - p)^2}.$$ -/
theorem schwarzian_spiralPower {A : ℂ} (hA : A ≠ 0) (B p : ℂ) {σ θ α : ℝ}
    (hα : 0 < α) (hα2 : α ≤ 2 * Real.pi) {z : ℂ}
    (hz : z ∈ (p + ·) '' spiralDomain σ θ α) :
    TauCeti.schwarzian (fun w ↦ B + A * spiralPower σ θ α (w - p)) z =
      (1 - spiralParam σ ^ 2) / (2 * (z - p) ^ 2) := by
  let F : ℂ → ℂ := spiralPower σ θ α
  have hz' : z - p ∈ spiralDomain σ θ α := by obtain ⟨u, hu, rfl⟩ := hz; simpa using hu
  have hF_an : AnalyticOnNhd ℂ F (spiralDomain σ θ α) := analyticOnNhd_spiralPower hα hα2
  have hF_open : IsOpen (spiralDomain σ θ α) := isOpen_spiralDomain σ θ α
  have hF_deriv_ne : ∀ w ∈ spiralDomain σ θ α, deriv F w ≠ 0 := fun w hw ↦ by
    have hw0 : w ≠ 0 := fun h0 ↦ zero_notMem_spiralDomain σ θ α (h0 ▸ hw)
    rw [deriv_spiralPower hα hα2 hw]
    exact div_ne_zero (mul_ne_zero (spiralParam_ne_zero σ) (Complex.exp_ne_zero _)) hw0
  have hlogDeriv_ev :
      logDeriv (deriv F) =ᶠ[𝓝 (z - p)] fun w : ℂ ↦ (spiralParam σ - 1) / w := by
    filter_upwards [hF_open.mem_nhds hz'] with w hw
    have hw0 : w ≠ 0 := fun h0 ↦ zero_notMem_spiralDomain σ θ α (h0 ▸ hw)
    have hd_ev : deriv F =ᶠ[𝓝 w] fun u ↦ spiralParam σ * F u / u := by
      filter_upwards [hF_open.mem_nhds hw] with u hu; exact deriv_spiralPower hα hα2 hu
    have hF_at : HasDerivAt F (deriv F w) w := (hF_an w hw).differentiableAt.hasDerivAt
    have hd_at : HasDerivAt (fun u : ℂ ↦ spiralParam σ * F u / u)
        ((spiralParam σ * deriv F w * w - spiralParam σ * F w * 1) / w ^ 2) w :=
      (hF_at.const_mul (spiralParam σ)).div (hasDerivAt_id w) hw0
    have hd2 : deriv (deriv F) w =
        (spiralParam σ * deriv F w * w - spiralParam σ * F w * 1) / w ^ 2 := by
      rw [hd_ev.deriv_eq, hd_at.deriv]
    rw [logDeriv_apply, hd2, deriv_spiralPower hα hα2 hw]
    have hFw0 : F w ≠ 0 := Complex.exp_ne_zero _
    have hlam0 : spiralParam σ ≠ 0 := spiralParam_ne_zero σ
    dsimp only [F] at hFw0 ⊢
    field_simp [hw0, hFw0, hlam0]
  have hS_F : TauCeti.schwarzian F (z - p) = (1 - spiralParam σ ^ 2) / (2 * (z - p) ^ 2) := by
    have hz0 : z - p ≠ 0 := fun h0 ↦ zero_notMem_spiralDomain σ θ α (h0 ▸ hz')
    rw [TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub (hF_an (z - p) hz')
      (hF_deriv_ne (z - p) hz')]
    have hdiv_deriv : HasDerivAt (fun w : ℂ ↦ (spiralParam σ - 1) / w)
        (-(spiralParam σ - 1) / (z - p) ^ 2) (z - p) := by
      have hinv := (hasDerivAt_inv hz0).const_mul (spiralParam σ - 1)
      have hfn : (fun w : ℂ ↦ (spiralParam σ - 1) / w) = fun w ↦ (spiralParam σ - 1) * w⁻¹ :=
        funext fun _ ↦ div_eq_mul_inv _ _
      rw [hfn]
      convert hinv using 1
      ring
    have hd_log : deriv (logDeriv (deriv F)) (z - p) = -(spiralParam σ - 1) / (z - p) ^ 2 := by
      rw [hlogDeriv_ev.deriv_eq, hdiv_deriv.deriv]
    rw [hd_log, hlogDeriv_ev.eq_of_nhds]; field_simp [hz0]; ring
  have haff : (fun w ↦ B + A * F (w - p)) = fun w ↦ A * (F ∘ fun u ↦ u - p) w + B := by
    ext w; simp [Function.comp_apply]; ring
  rw [haff, TauCeti.schwarzian_const_mul_add hA B]
  have hsub_an : AnalyticAt ℂ (fun u : ℂ ↦ u - p) z := analyticAt_id.sub analyticAt_const
  rw [TauCeti.schwarzian_comp (f := F) (g := fun u : ℂ ↦ u - p)
    (hF_an (z - p) hz') hsub_an (hF_deriv_ne (z - p) hz')]
  have hsub_deriv : deriv (fun u : ℂ ↦ u - p) z = 1 := by simp
  have hsub_S : TauCeti.schwarzian (fun u : ℂ ↦ u - p) z = 0 := by
    simpa [one_mul, sub_eq_add_neg] using TauCeti.schwarzian_affine 1 (-p) z
  rw [hsub_deriv, hsub_S, hS_F]; ring

/-- **Non-Möbius property (`rem:non-Mobius-remark`, `eq:main-schwarzian`)**: for $\sigma \neq 0$,
$A \neq 0$, and $0 < \alpha \le 2\pi$, the spiral-sector map
$g(z) = B + A \exp(\lambda_\sigma L_{\sigma,\theta,\alpha}(z - p))$ is not the restriction of any
Möbius or anti-Möbius transformation on $p + D_{\sigma,\theta,\alpha}$. -/
theorem not_isMobiusMapOn_spiralPower {A : ℂ} (hA : A ≠ 0) (B p : ℂ) {σ θ α : ℝ}
    (hσ : σ ≠ 0) (hα : 0 < α) (hα2 : α ≤ 2 * Real.pi) :
    ¬ IsMobiusMapOn (fun w ↦ B + A * spiralPower σ θ α (w - p))
        ((p + ·) '' spiralDomain σ θ α) := by
  let Ω : Set ℂ := (p + ·) '' spiralDomain σ θ α
  let g : ℂ → ℂ := fun w ↦ B + A * spiralPower σ θ α (w - p)
  intro hmob
  obtain ⟨u, hu⟩ := (isConnected_spiralDomain hα (σ := σ) (θ := θ)).nonempty
  let z : ℂ := p + u
  have hz : z ∈ Ω := ⟨u, hu, rfl⟩
  have hΩo : IsOpen Ω := by
    have heq : Ω = (fun w ↦ w - p) ⁻¹' spiralDomain σ θ α := by
      ext w
      exact ⟨fun ⟨v, hv, hv_eq⟩ ↦ by simpa [← hv_eq] using hv,
        fun hw ↦ ⟨w - p, hw, add_sub_cancel p w⟩⟩
    exact heq ▸ (isOpen_spiralDomain σ θ α).preimage (continuous_id.sub continuous_const)
  have hzu : z - p = u := add_sub_cancel_left p u
  have hg_deriv : HasDerivAt g (A * (spiralParam σ * spiralPower σ θ α u / u)) z := by
    have hpow := (hasDerivAt_spiralPower hα hα2 (hzu ▸ hu)).comp z ((hasDerivAt_id z).sub_const p)
    simpa [g, hzu] using (hpow.const_mul A).const_add B
  have hu0 : u ≠ 0 := fun h0 ↦ zero_notMem_spiralDomain σ θ α (h0 ▸ hu)
  have hg_deriv_ne : deriv g z ≠ 0 := by
    rw [hg_deriv.deriv]
    exact mul_ne_zero hA (div_ne_zero (mul_ne_zero (spiralParam_ne_zero σ)
      (Complex.exp_ne_zero _)) hu0)
  rw [isMobiusMapOn_complex_iff] at hmob
  rcases hmob with ⟨a, b, c, d, hdet, hhol⟩ | ⟨a, b, c, d, -, hanti⟩
  · have hev : g =ᶠ[𝓝 z] fun w ↦ (a * w + b) / (c * w + d) := by
      filter_upwards [hΩo.mem_nhds hz] with w hw; exact (hhol w hw).2
    have hS0 : TauCeti.schwarzian g z = 0 := by
      rw [hev.schwarzian_eq]; exact Complex.schwarzian_moebius_eq_zero hdet (hhol z hz).1
    rw [schwarzian_spiralPower hA B p hα hα2 hz, hzu] at hS0
    exact div_ne_zero (sub_ne_zero.mpr (spiralParam_sq_ne_one hσ).symm)
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 hu0)) hS0
  · let h : ℂ → ℂ := fun w ↦ (a * w + b) / (c * w + d)
    have hev : g =ᶠ[𝓝 z] fun w ↦ h (star w) := by
      filter_upwards [hΩo.mem_nhds hz] with w hw; exact (hanti w hw).2
    have hh_diff : DifferentiableAt ℂ h (star z) :=
      (differentiableAt_id.const_mul a |>.add_const b).div
        (differentiableAt_id.const_mul c |>.add_const d) (hanti z hz).1
    have hconj : (star : ℂ → ℂ) = Complex.conjCLE := by ext w; exact (Complex.conjCLE_apply w).symm
    have hfd_g : fderiv ℝ g z = (fderiv ℝ h (star z)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
      rw [hev.fderiv_eq]
      exact ((hh_diff.restrictScalars ℝ).hasFDerivAt.comp z
        (by rw [hconj]; exact Complex.conjCLE.hasFDerivAt)).fderiv
    have hCR_g : fderiv ℝ g z Complex.I = Complex.I * fderiv ℝ g z 1 := by
      simpa [smul_eq_mul] using
        (_root_.differentiableAt_complex_iff_differentiableAt_real.mp hg_deriv.differentiableAt).2
    have hCR_h : fderiv ℝ h (star z) Complex.I = Complex.I * fderiv ℝ h (star z) 1 := by
      simpa [smul_eq_mul] using
        (_root_.differentiableAt_complex_iff_differentiableAt_real.mp hh_diff).2
    have hantiCR_g : fderiv ℝ g z Complex.I = -Complex.I * fderiv ℝ g z 1 := by
      rw [hfd_g, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.conj_I,
        map_one, map_neg, hCR_h]; ring
    have hfd1_zero : fderiv ℝ g z 1 = 0 := by
      rw [hCR_g] at hantiCR_g
      have h2I : (2 : ℂ) * Complex.I * fderiv ℝ g z 1 = 0 :=
        calc (2 : ℂ) * Complex.I * fderiv ℝ g z 1
            = Complex.I * fderiv ℝ g z 1 - (-Complex.I * fderiv ℝ g z 1) := by ring
          _ = 0 := sub_eq_zero.mpr hantiCR_g
      exact (mul_eq_zero.mp h2I).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    have hcr :=
      _root_.differentiableAt_complex_iff_differentiableAt_real.mp hg_deriv.differentiableAt
    exact hg_deriv_ne ((_root_.complexOfReal_deriv hcr.1 hcr.2).trans hfd1_zero)

/-- Case 1 of the planar quasihyperbolic classification (`thm:main-similarity`): $g$ restricts on
$\Omega$ to a nonconstant complex affine map $z \mapsto a z + b$ ($a \neq 0$). -/
def IsPlanarSimilarityCase (g : ℂ → ℂ) (Ω : Set ℂ) : Prop :=
  ∃ a b : ℂ, a ≠ 0 ∧ ∀ z ∈ Ω, g z = a * z + b

/-- Definitional unfolding of `IsPlanarSimilarityCase`. -/
lemma isPlanarSimilarityCase_def (g : ℂ → ℂ) (Ω : Set ℂ) :
    IsPlanarSimilarityCase g Ω ↔ ∃ a b : ℂ, a ≠ 0 ∧ ∀ z ∈ Ω, g z = a * z + b :=
  Iff.rfl

/-- Case 2 of the classification (`thm:main-reciprocal`, `eq:main-reciprocal`): for some
$p \in \partial \Omega$, $A \neq 0$, and $B \in \mathbb{C}$, $\Omega$ is either
$\mathbb{C} \setminus \{p\}$ or a sector $p + D_{0,\theta,\alpha}$ ($0 < \alpha \le 2\pi$), and
$g(z) = B + A / (z - p)$ on $\Omega$. -/
def IsPlanarReciprocalCase (g : ℂ → ℂ) (Ω : Set ℂ) : Prop :=
  ∃ p ∈ frontier Ω, ∃ A B : ℂ, A ≠ 0 ∧
    (Ω = ({p}ᶜ : Set ℂ) ∨
      ∃ θ α : ℝ, 0 < α ∧ α ≤ 2 * Real.pi ∧ Ω = (p + ·) '' spiralDomain 0 θ α) ∧
    ∀ z ∈ Ω, g z = B + A / (z - p)

/-- Definitional unfolding of `IsPlanarReciprocalCase`. -/
lemma isPlanarReciprocalCase_def (g : ℂ → ℂ) (Ω : Set ℂ) :
    IsPlanarReciprocalCase g Ω ↔
      ∃ p ∈ frontier Ω, ∃ A B : ℂ, A ≠ 0 ∧
        (Ω = ({p}ᶜ : Set ℂ) ∨
          ∃ θ α : ℝ, 0 < α ∧ α ≤ 2 * Real.pi ∧ Ω = (p + ·) '' spiralDomain 0 θ α) ∧
        ∀ z ∈ Ω, g z = B + A / (z - p) :=
  Iff.rfl

/-- Case 3 of the planar quasihyperbolic classification (`thm:main-spiral`, `eq:main-power`):
for some $p \in \partial \Omega$, $A \neq 0$, $B \in \mathbb{C}$, $\sigma \in \mathbb{R}
\setminus \{0\}$, $\theta \in \mathbb{R}$, and $0 < \alpha \le 2\pi$, $\Omega = p +
D_{\sigma,\theta,\alpha}$ and $g(z) = B + A \exp(\lambda_\sigma L_{\sigma,\theta,\alpha}(z - p))$
on $\Omega$. -/
def IsPlanarSpiralSectorCase (g : ℂ → ℂ) (Ω : Set ℂ) : Prop :=
  ∃ p ∈ frontier Ω, ∃ A B : ℂ, ∃ σ θ α : ℝ, A ≠ 0 ∧ σ ≠ 0 ∧ 0 < α ∧ α ≤ 2 * Real.pi ∧
    Ω = (p + ·) '' spiralDomain σ θ α ∧
    ∀ z ∈ Ω, g z = B + A * spiralPower σ θ α (z - p)

/-- Definitional unfolding of `IsPlanarSpiralSectorCase`. -/
lemma isPlanarSpiralSectorCase_def (g : ℂ → ℂ) (Ω : Set ℂ) :
    IsPlanarSpiralSectorCase g Ω ↔
      ∃ p ∈ frontier Ω, ∃ A B : ℂ, ∃ σ θ α : ℝ, A ≠ 0 ∧ σ ≠ 0 ∧ 0 < α ∧ α ≤ 2 * Real.pi ∧
        Ω = (p + ·) '' spiralDomain σ θ α ∧
        ∀ z ∈ Ω, g z = B + A * spiralPower σ θ α (z - p) :=
  Iff.rfl

private lemma second_deriv_affine_eq_zero {Ω : Set ℂ} (hΩo : IsOpen Ω) {g : ℂ → ℂ}
    {a b : ℂ} (hg : ∀ z ∈ Ω, g z = a * z + b) {z : ℂ} (hz : z ∈ Ω) :
    deriv (deriv g) z = 0 := by
  have hd_ev : deriv g =ᶠ[𝓝 z] fun _ ↦ a := by
    filter_upwards [hΩo.mem_nhds hz] with w hw
    have hev_w : g =ᶠ[𝓝 w] fun u ↦ a * u + b := by
      filter_upwards [hΩo.mem_nhds hw] with u hu; exact hg u hu
    rw [hev_w.deriv_eq]; simp
  rw [hd_ev.deriv_eq]; simp

/-- Mutual exclusiveness of the similarity and reciprocal cases on nonempty open domains. -/
theorem not_similarity_and_reciprocal {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩne : Ω.Nonempty)
    {g : ℂ → ℂ} : ¬ (IsPlanarSimilarityCase g Ω ∧ IsPlanarReciprocalCase g Ω) := by
  rintro ⟨⟨a, b, -, hsim⟩, ⟨p, hp, A, B, hA, -, hrec⟩⟩
  obtain ⟨z, hz⟩ := hΩne
  have hp_not : p ∉ Ω := by have hnot := hp.2; rwa [hΩo.interior_eq] at hnot
  have hzp : z - p ≠ 0 := sub_ne_zero.mpr fun h ↦ hp_not (h ▸ hz)
  have hd2_zero : deriv (deriv g) z = 0 := second_deriv_affine_eq_zero hΩo hsim hz
  have hd_ev : deriv g =ᶠ[𝓝 z] fun w ↦ -A / (w - p) ^ 2 := by
    filter_upwards [hΩo.mem_nhds hz] with w hw
    have hwp : w - p ≠ 0 := sub_ne_zero.mpr fun h ↦ hp_not (h ▸ hw)
    have hev_w : g =ᶠ[𝓝 w] fun u ↦ B + A / (u - p) := by
      filter_upwards [hΩo.mem_nhds hw] with u hu; exact hrec u hu
    have hsub : HasDerivAt (fun u : ℂ ↦ u - p) 1 w := (hasDerivAt_id w).sub_const p
    have hinv : HasDerivAt (fun u : ℂ ↦ (u - p)⁻¹) (-(1 : ℂ) / (w - p) ^ 2) w :=
      hsub.inv hwp
    have hderiv_at : HasDerivAt (fun u : ℂ ↦ B + A / (u - p)) (-A / (w - p) ^ 2) w := by
      have hfn : (fun u : ℂ ↦ B + A / (u - p)) = fun u ↦ B + A * (u - p)⁻¹ :=
        funext fun _ ↦ by rw [div_eq_mul_inv]
      rw [hfn]
      convert (hinv.const_mul A).const_add B using 1; ring
    rw [hev_w.deriv_eq, hderiv_at.deriv]
  have hd2_eq : deriv (deriv g) z = 2 * A / (z - p) ^ 3 := by
    have hsub : HasDerivAt (fun w : ℂ ↦ w - p) 1 z := (hasDerivAt_id z).sub_const p
    have hsq : HasDerivAt (fun w : ℂ ↦ (w - p) ^ 2) (2 * (z - p) ^ 1 * 1) z := hsub.pow 2
    have hinv := hsq.inv (pow_ne_zero 2 hzp)
    have hd2_at : HasDerivAt (fun w : ℂ ↦ -A / (w - p) ^ 2) (2 * A / (z - p) ^ 3) z := by
      have hfn : (fun w : ℂ ↦ -A / (w - p) ^ 2) = fun w ↦ (-A) * ((w - p) ^ 2)⁻¹ :=
        funext fun _ ↦ by rw [div_eq_mul_inv]
      rw [hfn]
      convert hinv.const_mul (-A) using 1
      field_simp [hzp]
    rw [hd_ev.deriv_eq, hd2_at.deriv]
  rw [hd2_eq] at hd2_zero
  exact div_ne_zero (mul_ne_zero two_ne_zero hA) (pow_ne_zero 3 hzp) hd2_zero

/-- Mutual exclusiveness of the similarity and spiral-sector cases on nonempty open domains. -/
theorem not_similarity_and_spiralSector {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩne : Ω.Nonempty)
    {g : ℂ → ℂ} : ¬ (IsPlanarSimilarityCase g Ω ∧ IsPlanarSpiralSectorCase g Ω) := by
  rintro ⟨⟨a, b, -, hsim⟩, ⟨p, _, A, B, σ, θ, α, hA, hσ, hα, hα2, rfl, hsp⟩⟩
  obtain ⟨z, hz⟩ := hΩne
  have hz' : z - p ∈ spiralDomain σ θ α := by obtain ⟨u, hu, rfl⟩ := hz; simpa using hu
  have hzp : z - p ≠ 0 := fun h0 ↦ zero_notMem_spiralDomain σ θ α (h0 ▸ hz')
  have hd2_zero : deriv (deriv g) z = 0 := second_deriv_affine_eq_zero hΩo hsim hz
  have hd_ev : deriv g =ᶠ[𝓝 z] fun w ↦
      A * (spiralParam σ * spiralPower σ θ α (w - p) / (w - p)) := by
    filter_upwards [hΩo.mem_nhds hz] with w hw
    have hw' : w - p ∈ spiralDomain σ θ α := by obtain ⟨u, hu, rfl⟩ := hw; simpa using hu
    have hev_w : g =ᶠ[𝓝 w] fun u ↦ B + A * spiralPower σ θ α (u - p) := by
      filter_upwards [hΩo.mem_nhds hw] with u hu; exact hsp u hu
    have hsub : HasDerivAt (fun u : ℂ ↦ u - p) 1 w := (hasDerivAt_id w).sub_const p
    have hpow := (hasDerivAt_spiralPower hα hα2 hw').comp w hsub
    have hderiv_at : HasDerivAt (fun u : ℂ ↦ B + A * spiralPower σ θ α (u - p))
        (A * (spiralParam σ * spiralPower σ θ α (w - p) / (w - p))) w := by
      simpa [Function.comp_def] using (hpow.const_mul A).const_add B
    rw [hev_w.deriv_eq, hderiv_at.deriv]
  have hd2_val : deriv (deriv g) z =
      A * spiralParam σ * (spiralParam σ - 1) * spiralPower σ θ α (z - p) / (z - p) ^ 2 := by
    have hsub : HasDerivAt (fun u : ℂ ↦ u - p) 1 z := (hasDerivAt_id z).sub_const p
    have hpow := (hasDerivAt_spiralPower hα hα2 hz').comp z hsub
    have hquo := ((hpow.const_mul (spiralParam σ)).div hsub hzp).const_mul A
    have hfn : (fun w : ℂ ↦ A * (spiralParam σ * spiralPower σ θ α (w - p) / (w - p))) =
        fun w ↦
          A * ((fun y ↦ spiralParam σ * (spiralPower σ θ α ∘ fun u ↦ u - p) y) w / (w - p)) :=
      rfl
    have hderiv_at : HasDerivAt (fun w : ℂ ↦
        A * (spiralParam σ * spiralPower σ θ α (w - p) / (w - p)))
        (A * spiralParam σ * (spiralParam σ - 1) * spiralPower σ θ α (z - p) / (z - p) ^ 2) z := by
      rw [hfn]
      convert hquo using 1
      simp only [Function.comp_apply, mul_one, mul_div_assoc', div_mul_cancel₀ _ hzp]
      ring
    rw [hd_ev.deriv_eq, hderiv_at.deriv]
  rw [hd2_val] at hd2_zero
  have hlam1 : spiralParam σ - 1 ≠ 0 := fun h0 ↦
    spiralParam_sq_ne_one hσ (by rw [sub_eq_zero.mp h0, one_pow])
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hA (spiralParam_ne_zero σ)) hlam1)
    (Complex.exp_ne_zero _)) (pow_ne_zero 2 hzp) hd2_zero

/-- Mutual exclusiveness of the reciprocal and spiral-sector cases on nonempty open domains. -/
theorem not_reciprocal_and_spiralSector {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩne : Ω.Nonempty)
    {g : ℂ → ℂ} : ¬ (IsPlanarReciprocalCase g Ω ∧ IsPlanarSpiralSectorCase g Ω) := by
  rintro ⟨⟨p₁, hp₁, A₁, B₁, hA₁, -, hrec⟩, ⟨p₂, _, A₂, B₂, σ, θ, α, hA₂, hσ, hα, hα2, rfl, hsp⟩⟩
  obtain ⟨z, hz⟩ := hΩne
  have hp₁_not : p₁ ∉ (p₂ + ·) '' spiralDomain σ θ α := by
    have hnot := hp₁.2; rwa [hΩo.interior_eq] at hnot
  have hzp₁ : z - p₁ ≠ 0 := sub_ne_zero.mpr fun h ↦ hp₁_not (h ▸ hz)
  have hev_mob : g =ᶠ[𝓝 z] fun w ↦ (B₁ * w + (A₁ - B₁ * p₁)) / (1 * w + -p₁) := by
    filter_upwards [hΩo.mem_nhds hz] with w hw
    have hwp₁ : w - p₁ ≠ 0 := sub_ne_zero.mpr fun h ↦ hp₁_not (h ▸ hw)
    have h1 : 1 * w + -p₁ = w - p₁ := by ring
    rw [hrec w hw, h1]; field_simp [hwp₁]; ring
  have hdet : B₁ * (-p₁) - (A₁ - B₁ * p₁) * 1 ≠ 0 := by
    rw [show B₁ * (-p₁) - (A₁ - B₁ * p₁) * 1 = -A₁ by ring]
    exact neg_ne_zero.mpr hA₁
  have hS0 : TauCeti.schwarzian g z = 0 := by
    rw [hev_mob.schwarzian_eq]
    exact Complex.schwarzian_moebius_eq_zero hdet (by simpa [sub_eq_add_neg] using hzp₁)
  have hev_sp : g =ᶠ[𝓝 z] fun w ↦ B₂ + A₂ * spiralPower σ θ α (w - p₂) := by
    filter_upwards [hΩo.mem_nhds hz] with w hw; exact hsp w hw
  rw [hev_sp.schwarzian_eq, schwarzian_spiralPower hA₂ B₂ p₂ hα hα2 hz] at hS0
  have hz' : z - p₂ ∈ spiralDomain σ θ α := by obtain ⟨u, hu, rfl⟩ := hz; simpa using hu
  have hzp₂ : z - p₂ ≠ 0 := fun h0 ↦ zero_notMem_spiralDomain σ θ α (h0 ▸ hz')
  exact div_ne_zero (sub_ne_zero.mpr (spiralParam_sq_ne_one hσ).symm)
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 hzp₂)) hS0

/-- Postcomposing a planar quasihyperbolic isometry $f : \Omega \to \Omega'$ with complex
conjugation gives a quasihyperbolic isometry $\overline{f} : \Omega \to (\Omega')^*$. -/
theorem IsQuasihyperbolicIsometry.comp_star {Ω Ω' : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasihyperbolicIsometry Ω Ω' f) :
    IsQuasihyperbolicIsometry Ω (domainConj Ω') (star ∘ f) := by
  have hstar_sim : IsEuclideanSimilarity (star : ℂ → ℂ) :=
    isEuclideanSimilarity_complex_iff.mpr ⟨1, 0, one_ne_zero, Or.inr fun z ↦ by simp⟩
  have hstar_iso : IsQuasihyperbolicIsometry Ω' (domainConj Ω') star := by
    simpa [domainConj_def] using isQuasihyperbolicIsometry_of_similarity hstar_sim Ω'
  exact hstar_iso.comp hf

private lemma period_obstruction_sigma_zero {Ω : Set ℂ} (hΩo : IsOpen Ω)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g Ω) (hderiv_ne : ∀ z ∈ Ω, deriv g z ≠ 0)
    {σ : ℝ} {p : ℂ} (hΩeq : Ω = ({p}ᶜ : Set ℂ))
    (hP : ∀ z ∈ Ω, deriv (deriv g) z / deriv g z = -2 / ((1 + Complex.I * (σ : ℂ)) * (z - p))) :
    σ = 0 := by
  let c : ℂ := -2 / (1 + Complex.I * (σ : ℂ))
  let γ : ℝ → ℂ := fun t ↦ p + Complex.exp (Complex.I * (t : ℂ))
  have hγ_mem : ∀ t : ℝ, γ t ∈ Ω := fun t ↦ by
    rw [hΩeq]; intro h
    have h0 : Complex.exp (Complex.I * (t : ℂ)) = 0 := by
      have h' : p + Complex.exp (Complex.I * (t : ℂ)) = p := h
      linear_combination h'
    exact Complex.exp_ne_zero _ h0
  let φ : ℝ → ℂ := fun t ↦ Complex.exp (-(Complex.I * c) * (t : ℂ)) * deriv g (γ t)
  have hdg_an := ((Complex.analyticOnNhd_iff_differentiableOn hΩo).mpr hg).deriv
  have hφ_hasDeriv : ∀ t : ℝ, HasDerivAt φ 0 t := fun t ↦ by
    have hγ_at : HasDerivAt γ (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
      simpa [γ] using (hasDerivAt_cexp_const_mul Complex.I t).const_add p
    have hdg_at : HasDerivAt (deriv g) (deriv (deriv g) (γ t)) (γ t) :=
      (hdg_an (γ t) (hγ_mem t)).differentiableAt.hasDerivAt
    have hcomp := hasDerivAt_comp_real hdg_at hγ_at
    have hexp_at := hasDerivAt_cexp_const_mul (-(Complex.I * c)) t
    have hd2_eq : deriv (deriv g) (γ t) =
        (c / Complex.exp (Complex.I * (t : ℂ))) * deriv g (γ t) := by
      have hPt := hP (γ t) (hγ_mem t)
      have hsub : γ t - p = Complex.exp (Complex.I * (t : ℂ)) := by dsimp [γ]; ring
      rw [hsub, div_eq_iff (hderiv_ne (γ t) (hγ_mem t))] at hPt
      rw [hPt]; dsimp only [c]; field_simp [one_add_I_mul_ne_zero σ, Complex.exp_ne_zero _]
    convert hexp_at.mul hcomp using 1
    rw [hd2_eq]; field_simp [Complex.exp_ne_zero _]; ring
  have hφ_eq : φ (2 * Real.pi) = φ 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hφ_hasDeriv t).differentiableAt)
      (fun t ↦ (hφ_hasDeriv t).deriv) (2 * Real.pi) 0
  have hγ_per : γ (2 * Real.pi) = γ 0 := by
    dsimp only [γ]
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_mul, Complex.ofReal_ofNat,
      show Complex.I * (2 * (Real.pi : ℂ)) = 2 * (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_two_pi_mul_I]
  have hexp_one : Complex.exp (-(Complex.I * c) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    dsimp only [φ] at hφ_eq
    rw [hγ_per, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hφ_eq
    exact mul_right_cancel₀ (hderiv_ne (γ 0) (hγ_mem 0)) (by simpa using hφ_eq)
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_one
  have hc_real : c = -(k : ℂ) := by
    have h2piI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    apply mul_right_cancel₀ h2piI
    have hk' : -(Complex.I * c) * ((2 : ℂ) * (Real.pi : ℂ)) =
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using hk
    linear_combination -hk'
  have hc_im0 : c.im = 0 := by rw [hc_real]; simp
  have hc_mul : c * ((1 + σ ^ 2 : ℝ) : ℂ) = -2 * (1 - Complex.I * (σ : ℂ)) := by
    have hconj : (1 + Complex.I * (σ : ℂ)) * (1 - Complex.I * (σ : ℂ)) =
        ((1 + σ ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow]
      linear_combination -Complex.I_sq * (σ : ℂ) ^ 2
    dsimp only [c]; rw [← hconj]; field_simp [one_add_I_mul_ne_zero σ]
  have him_eq := congr_arg Complex.im hc_mul
  have him_lhs : (c * ((1 + σ ^ 2 : ℝ) : ℂ)).im = c.im * (1 + σ ^ 2) := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  have him_rhs : (-2 * (1 - Complex.I * (σ : ℂ))).im = 2 * σ := by
    simp [Complex.mul_im, Complex.sub_im]
  rw [him_lhs, him_rhs, hc_im0, zero_mul] at him_eq
  linarith

private lemma holomorphic_quasihyperbolicIsometry_classification {Ω Ω' : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'c : IsConnected Ω') (hΩ'ne : Ω'ᶜ.Nonempty)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g Ω) (hiso : IsQuasihyperbolicIsometry Ω Ω' g) :
    IsPlanarSimilarityCase g Ω ∨ IsPlanarReciprocalCase g Ω ∨ IsPlanarSpiralSectorCase g Ω := by
  have hbd : ∀ z ∈ Ω, Metric.boundaryDist Ω' (g z) = ‖deriv g z‖ * Metric.boundaryDist Ω z :=
    (boundaryDist_eq_norm_deriv_mul_iff_isQuasihyperbolicIsometry hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne
      hg hiso.1).mp hiso.2
  have hderiv_ne : ∀ z ∈ Ω, deriv g z ≠ 0 := fun z hz h0 ↦ by
    have hδ' : 0 < Metric.boundaryDist Ω' (g z) :=
      Metric.boundaryDist_pos_of_isOpen hΩ'o hΩ'ne (hiso.1.mapsTo hz)
    have hbdz := hbd z hz; rw [h0, norm_zero, zero_mul] at hbdz; linarith
  have hdg_diff : DifferentiableOn ℂ (deriv g) Ω :=
    ((Complex.analyticOnNhd_iff_differentiableOn hΩo).mpr hg).deriv.differentiableOn
  by_cases hP_exists : ∃ z₀ ∈ Ω, deriv (deriv g) z₀ / deriv g z₀ ≠ 0
  · obtain ⟨hP_ne, σ, p, hp_not, hP⟩ :=
      affine_vector_of_preSchwarzian_ne_zero hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hg hiso hP_exists
    have hflow : ∀ᵐ z ∂(volume.restrict Ω),
        DifferentiableAt ℝ (Metric.boundaryDist Ω) z →
          ⟪gradient (Metric.boundaryDist Ω) z, (1 + Complex.I * (σ : ℂ)) * (z - p)⟫ =
            Metric.boundaryDist Ω z := by
      rw [ae_restrict_iff' hΩo.measurableSet]
      refine Eventually.of_forall fun z hz hdiff ↦ ?_
      have hvi := vector_identity_of_isQuasihyperbolicIsometry hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hg
        hiso.1 hiso.2 hz hdiff (hP_ne z hz)
      dsimp only at hvi
      have hzp : z - p ≠ 0 := sub_ne_zero.mpr fun h ↦ hp_not (h ▸ hz)
      have hq : -2 / (deriv (deriv g) z / deriv g z) = (1 + Complex.I * (σ : ℂ)) * (z - p) := by
        rw [hP z hz]; field_simp [one_add_I_mul_ne_zero σ, hzp]
      rwa [hq] at hvi
    obtain ⟨hp_front, hflow_inv, -⟩ :=
      frontier_and_spiralFlow_invariance hΩo hΩc hΩne p σ hflow
    have hdom := eq_compl_singleton_or_spiralDomain_of_spiralFlow_invariant p σ hΩo hΩc hΩne
      hflow_inv
    by_cases hσ0 : σ = 0
    · subst hσ0
      have hP0 : ∀ z ∈ Ω, deriv (deriv g) z / deriv g z = -2 / (z - p) := fun z hz ↦ by
        simpa using hP z hz
      let h : ℂ → ℂ := fun z ↦ deriv g z * (z - p) ^ 2
      have hh_diff : DifferentiableOn ℂ h Ω :=
        hdg_diff.mul ((differentiableOn_id.sub (differentiableOn_const p)).pow 2)
      have hh_deriv : Ω.EqOn (deriv h) 0 := fun z hz ↦ by
        have hdg_at := (hdg_diff.differentiableAt (hΩo.mem_nhds hz)).hasDerivAt
        have hsub : HasDerivAt (fun w : ℂ ↦ w - p) 1 z := (hasDerivAt_id z).sub_const p
        have hsq : HasDerivAt (fun w : ℂ ↦ (w - p) ^ 2) (2 * (z - p) ^ 1 * 1) z := hsub.pow 2
        have hzp : z - p ≠ 0 := sub_ne_zero.mpr fun h ↦ hp_not (h ▸ hz)
        have hd2z : deriv (deriv g) z = -2 / (z - p) * deriv g z :=
          (div_eq_iff (hderiv_ne z hz)).mp (hP0 z hz)
        have hh_at : HasDerivAt h 0 z := by
          convert hdg_at.mul hsq using 1
          rw [hd2z]; field_simp [hzp]; ring
        exact hh_at.deriv
      obtain ⟨C, hC⟩ := hΩo.exists_is_const_of_deriv_eq_zero hΩc.isPreconnected hh_diff hh_deriv
      obtain ⟨z₀, hz₀⟩ := hΩc.nonempty
      have hC_ne : C ≠ 0 := by
        rw [← hC z₀ hz₀]
        exact mul_ne_zero (hderiv_ne z₀ hz₀)
          (pow_ne_zero 2 (sub_ne_zero.mpr fun h ↦ hp_not (h ▸ hz₀)))
      let A : ℂ := -C
      have hzp_all : ∀ z ∈ Ω, z - p ≠ 0 := fun z hz h ↦ hp_not (sub_eq_zero.mp h ▸ hz)
      have hrec_diff : DifferentiableOn ℂ (fun z : ℂ ↦ A / (z - p)) Ω :=
        (differentiableOn_const A).div (differentiableOn_id.sub (differentiableOn_const p)) hzp_all
      have hderiv_eq : Ω.EqOn (deriv g) (deriv (fun z : ℂ ↦ A / (z - p))) := fun z hz ↦ by
        have hsub : HasDerivAt (fun w : ℂ ↦ w - p) 1 z := (hasDerivAt_id z).sub_const p
        have hinv := (hsub.inv (hzp_all z hz)).const_mul A
        have hrec_at : HasDerivAt (fun w : ℂ ↦ A / (w - p)) (-A / (z - p) ^ 2) z := by
          have hfn : (fun w : ℂ ↦ A / (w - p)) = fun w ↦ A * (w - p)⁻¹ :=
            funext fun _ ↦ div_eq_mul_inv _ _
          rw [hfn]
          convert hinv using 1
          ring
        rw [hrec_at.deriv, show -A = C by dsimp [A]; ring, ← hC z hz,
          mul_div_cancel_right₀ _ (pow_ne_zero 2 (hzp_all z hz))]
      obtain ⟨B, hB⟩ := hΩo.exists_eq_add_of_deriv_eq hΩc.isPreconnected hg hrec_diff hderiv_eq
      right; left
      exact ⟨p, hp_front, A, B, neg_ne_zero.mpr hC_ne, hdom,
        fun z hz ↦ by simpa [add_comm] using hB hz⟩
    · have hΩ_not_compl : Ω ≠ ({p}ᶜ : Set ℂ) := fun heq ↦
        hσ0 (period_obstruction_sigma_zero hΩo hg hderiv_ne heq hP)
      obtain ⟨θ, α, hα, hα2, rfl⟩ := hdom.resolve_left hΩ_not_compl
      let F : ℂ → ℂ := fun z ↦ spiralPower σ θ α (z - p)
      have hF_at_mem : ∀ z ∈ (p + ·) '' spiralDomain σ θ α,
          HasDerivAt F (spiralParam σ * F z / (z - p)) z := fun z hz ↦ by
        obtain ⟨u, hu, rfl⟩ := hz
        have hsub : HasDerivAt (fun w : ℂ ↦ w - p) 1 (p + u) := (hasDerivAt_id (p + u)).sub_const p
        have hpow : HasDerivAt (spiralPower σ θ α)
            (spiralParam σ * spiralPower σ θ α (p + u - p) / (p + u - p)) (p + u - p) := by
          simpa [add_sub_cancel_left] using hasDerivAt_spiralPower hα hα2 hu
        simpa [F, Function.comp_def] using hpow.comp (p + u) hsub
      have hF_diff : DifferentiableOn ℂ F ((p + ·) '' spiralDomain σ θ α) := fun z hz ↦
        (hF_at_mem z hz).differentiableAt.differentiableWithinAt
      have hF_deriv : ∀ z ∈ (p + ·) '' spiralDomain σ θ α,
          deriv F z = spiralParam σ * F z / (z - p) := fun z hz ↦ (hF_at_mem z hz).deriv
      have hF_deriv_ne : ∀ z ∈ (p + ·) '' spiralDomain σ θ α, deriv F z ≠ 0 := fun z hz ↦ by
        rw [hF_deriv z hz]
        exact div_ne_zero (mul_ne_zero (spiralParam_ne_zero σ) (Complex.exp_ne_zero _))
          (sub_ne_zero.mpr fun h ↦ hp_not (h ▸ hz))
      have hdF_diff : DifferentiableOn ℂ (deriv F) ((p + ·) '' spiralDomain σ θ α) :=
        ((Complex.analyticOnNhd_iff_differentiableOn hΩo).mpr hF_diff).deriv.differentiableOn
      let h : ℂ → ℂ := fun z ↦ deriv g z / deriv F z
      have hh_diff : DifferentiableOn ℂ h ((p + ·) '' spiralDomain σ θ α) :=
        hdg_diff.div hdF_diff hF_deriv_ne
      have hh_deriv : ((p + ·) '' spiralDomain σ θ α).EqOn (deriv h) 0 := fun z hz ↦ by
        have hzp : z - p ≠ 0 := sub_ne_zero.mpr fun h ↦ hp_not (h ▸ hz)
        have hdF_ev : deriv F =ᶠ[𝓝 z] fun w ↦ spiralParam σ * F w / (w - p) := by
          filter_upwards [hΩo.mem_nhds hz] with w hw; exact hF_deriv w hw
        have hF_at := (hF_diff.differentiableAt (hΩo.mem_nhds hz)).hasDerivAt
        have hsub : HasDerivAt (fun w : ℂ ↦ w - p) 1 z := (hasDerivAt_id z).sub_const p
        have hdF_at : HasDerivAt (fun w : ℂ ↦ spiralParam σ * F w / (w - p))
            ((spiralParam σ * deriv F z * (z - p) - spiralParam σ * F z * 1) / (z - p) ^ 2) z :=
          (hF_at.const_mul (spiralParam σ)).div hsub hzp
        have hd2F_eq_num : deriv (deriv F) z =
            (spiralParam σ * deriv F z * (z - p) - spiralParam σ * F z * 1) / (z - p) ^ 2 := by
          rw [hdF_ev.deriv_eq, hdF_at.deriv]
        have hd2F : deriv (deriv F) z / deriv F z = (spiralParam σ - 1) / (z - p) := by
          rw [hd2F_eq_num, hF_deriv z hz]
          have hFz0 : F z ≠ 0 := Complex.exp_ne_zero _
          field_simp [hzp, hFz0, spiralParam_ne_zero σ]
        have hd2F_eq_g : deriv (deriv F) z / deriv F z = deriv (deriv g) z / deriv g z := by
          rw [hd2F, hP z hz, spiralParam_def]
          field_simp [one_add_I_mul_ne_zero σ, hzp]; ring
        have hcross : deriv (deriv g) z * deriv F z - deriv g z * deriv (deriv F) z = 0 := by
          rw [div_eq_div_iff (hF_deriv_ne z hz) (hderiv_ne z hz)] at hd2F_eq_g
          linear_combination -hd2F_eq_g
        have hh_at : HasDerivAt h 0 z := by
          have hquo := (hdg_diff.differentiableAt (hΩo.mem_nhds hz)).hasDerivAt.div
            (hdF_diff.differentiableAt (hΩo.mem_nhds hz)).hasDerivAt (hF_deriv_ne z hz)
          convert hquo using 1
          rw [hcross, zero_div]
        exact hh_at.deriv
      obtain ⟨A, hA⟩ := hΩo.exists_is_const_of_deriv_eq_zero hΩc.isPreconnected hh_diff hh_deriv
      obtain ⟨z₀, hz₀⟩ := hΩc.nonempty
      have hA_ne : A ≠ 0 := by
        rw [← hA z₀ hz₀]; exact div_ne_zero (hderiv_ne z₀ hz₀) (hF_deriv_ne z₀ hz₀)
      have hderiv_eq : ((p + ·) '' spiralDomain σ θ α).EqOn (deriv g) (deriv (fun z ↦ A * F z)) :=
        fun z hz ↦ by
          rw [((hF_diff.differentiableAt (hΩo.mem_nhds hz)).hasDerivAt.const_mul A).deriv]
          exact (div_eq_iff (hF_deriv_ne z hz)).mp (hA z hz)
      obtain ⟨B, hB⟩ :=
        hΩo.exists_eq_add_of_deriv_eq hΩc.isPreconnected hg (hF_diff.const_mul A) hderiv_eq
      right; right
      exact ⟨p, hp_front, A, B, σ, θ, α, hA_ne, hσ0, hα, hα2, rfl,
        fun z hz ↦ by simpa [add_comm] using hB hz⟩
  · push Not at hP_exists
    have hd2_zero : Ω.EqOn (deriv (deriv g)) 0 := fun z hz ↦
      (div_eq_zero_iff.mp (hP_exists z hz)).resolve_right (hderiv_ne z hz)
    obtain ⟨a, ha⟩ := hΩo.exists_is_const_of_deriv_eq_zero hΩc.isPreconnected hdg_diff hd2_zero
    obtain ⟨z₀, hz₀⟩ := hΩc.nonempty
    have ha_ne : a ≠ 0 := by rw [← ha z₀ hz₀]; exact hderiv_ne z₀ hz₀
    have hderiv_eq : Ω.EqOn (deriv g) (deriv (fun z : ℂ ↦ a * z)) := fun z hz ↦ by
      simp [ha z hz]
    obtain ⟨b, hb⟩ := hΩo.exists_eq_add_of_deriv_eq hΩc.isPreconnected hg
      (differentiableOn_id.const_mul a) hderiv_eq
    left; exact ⟨a, b, ha_ne, fun z hz ↦ by simpa [add_comm] using hb hz⟩

/-- **Planar quasihyperbolic isometry classification (`thm:main`, forward direction)**:
let $\Omega, \Omega' \subsetneq \mathbb{C}$ be open connected proper domains, and let
$f : (\Omega, k_\Omega) \to (\Omega', k_{\Omega'})$ be a surjective quasihyperbolic isometry.
Then after postcomposition with complex conjugation if necessary ($g = f$ or $g = \overline{f}$),
$g$ is holomorphic on $\Omega$ and satisfies **exactly one** of `IsPlanarSimilarityCase`,
`IsPlanarReciprocalCase`, or `IsPlanarSpiralSectorCase`. -/
theorem planar_quasihyperbolicIsometry_classification {Ω Ω' : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩne : Ωᶜ.Nonempty)
    (hΩ'o : IsOpen Ω') (hΩ'c : IsConnected Ω') (hΩ'ne : Ω'ᶜ.Nonempty)
    {f : ℂ → ℂ} (hiso : IsQuasihyperbolicIsometry Ω Ω' f) :
    ∃ g : ℂ → ℂ, (g = f ∨ g = star ∘ f) ∧ DifferentiableOn ℂ g Ω ∧
      ((IsPlanarSimilarityCase g Ω ∧ ¬ IsPlanarReciprocalCase g Ω ∧
          ¬ IsPlanarSpiralSectorCase g Ω) ∨
       (¬ IsPlanarSimilarityCase g Ω ∧ IsPlanarReciprocalCase g Ω ∧
          ¬ IsPlanarSpiralSectorCase g Ω) ∨
       (¬ IsPlanarSimilarityCase g Ω ∧ ¬ IsPlanarReciprocalCase g Ω ∧
          IsPlanarSpiralSectorCase g Ω)) := by
  have htrich : ∀ (g : ℂ → ℂ),
      (IsPlanarSimilarityCase g Ω ∨ IsPlanarReciprocalCase g Ω ∨ IsPlanarSpiralSectorCase g Ω) →
      (IsPlanarSimilarityCase g Ω ∧ ¬ IsPlanarReciprocalCase g Ω ∧
          ¬ IsPlanarSpiralSectorCase g Ω) ∨
      (¬ IsPlanarSimilarityCase g Ω ∧ IsPlanarReciprocalCase g Ω ∧
          ¬ IsPlanarSpiralSectorCase g Ω) ∨
      (¬ IsPlanarSimilarityCase g Ω ∧ ¬ IsPlanarReciprocalCase g Ω ∧
          IsPlanarSpiralSectorCase g Ω) := by
    intro g hdisj
    rcases hdisj with h1 | h2 | h3
    · exact Or.inl ⟨h1, fun h2 ↦ not_similarity_and_reciprocal hΩo hΩc.nonempty ⟨h1, h2⟩,
        fun h3 ↦ not_similarity_and_spiralSector hΩo hΩc.nonempty ⟨h1, h3⟩⟩
    · exact Or.inr (Or.inl ⟨fun h1 ↦ not_similarity_and_reciprocal hΩo hΩc.nonempty ⟨h1, h2⟩,
        h2, fun h3 ↦ not_reciprocal_and_spiralSector hΩo hΩc.nonempty ⟨h2, h3⟩⟩)
    · exact Or.inr (Or.inr ⟨fun h1 ↦ not_similarity_and_spiralSector hΩo hΩc.nonempty ⟨h1, h3⟩,
        fun h2 ↦ not_reciprocal_and_spiralSector hΩo hΩc.nonempty ⟨h2, h3⟩, h3⟩)
  rcases Metric.martinOsgood_complex_holomorphic_or_antiholomorphic
      hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hiso.1 hiso.2 with ⟨hf, -⟩ | ⟨hf_conj, -⟩
  · exact ⟨f, Or.inl rfl, hf, htrich f
      (holomorphic_quasihyperbolicIsometry_classification hΩo hΩc hΩne hΩ'o hΩ'c hΩ'ne hf hiso)⟩
  · refine ⟨star ∘ f, Or.inr rfl, hf_conj, htrich (star ∘ f) ?_⟩
    exact holomorphic_quasihyperbolicIsometry_classification hΩo hΩc hΩne
      (isOpen_domainConj hΩ'o) (isConnected_domainConj hΩ'c) (domainConj_compl_nonempty hΩ'ne)
      hf_conj hiso.comp_star

/-- **Converse of the planar quasihyperbolic classification (`thm:main`, converse)**: every map
$f : \Omega \to \mathbb{C}$ such that $g = f$ or $g = \overline{f}$ falls into
`IsPlanarSimilarityCase`, `IsPlanarReciprocalCase`, or `IsPlanarSpiralSectorCase` is a surjective
quasihyperbolic isometry from $\Omega$ onto its image $f(\Omega)$. -/
theorem isQuasihyperbolicIsometry_of_planar_classification_cases
    {Ω : Set ℂ} {f g : ℂ → ℂ} (hconj : g = f ∨ g = star ∘ f)
    (hcase : IsPlanarSimilarityCase g Ω ∨ IsPlanarReciprocalCase g Ω ∨
      IsPlanarSpiralSectorCase g Ω) :
    IsQuasihyperbolicIsometry Ω (f '' Ω) f := by
  have hg_iso : IsQuasihyperbolicIsometry Ω (g '' Ω) g := by
    rcases hcase with ⟨a, b, ha, hsim⟩ | ⟨p, -, A, B, hA, hdom, hrec⟩ |
        ⟨p, -, A, B, σ, θ, α, hA, _, hα, hα2, rfl, hsp⟩
    · have hbase := (isQuasihyperbolicIsometry_affine_complex ha Ω (b := b)).congr
        fun z hz ↦ (hsim z hz).symm
      rw [← Set.EqOn.image_eq fun z hz ↦ (hsim z hz).symm]; exact hbase
    · rcases hdom with rfl | ⟨θ, α, hα, hα2, rfl⟩
      · have hbase := (isQuasihyperbolicIsometry_inv_compl_singleton hA B p).congr
          fun z hz ↦ (hrec z hz).symm
        rwa [← hbase.1.image_eq] at hbase
      · have hbase := (isQuasihyperbolicIsometry_reciprocal_sector hA B p hα hα2).congr
          fun z hz ↦ (hrec z hz).symm
        rwa [← hbase.1.image_eq] at hbase
    · have hbase := (isQuasihyperbolicIsometry_spiralPower hA B p hα hα2 (σ := σ)).congr
        fun z hz ↦ (hsp z hz).symm
      rwa [← hbase.1.image_eq] at hbase
  rcases hconj with rfl | rfl
  · exact hg_iso
  · have hstar_comp : star ∘ (star ∘ f) = f := by ext z; simp
    have himg : domainConj ((star ∘ f) '' Ω) = f '' Ω := by ext z; simp [domainConj_def]
    convert hg_iso.comp_star using 1; exacts [himg.symm, hstar_comp.symm]

end MainClassification

end

end Arxiv261124282
