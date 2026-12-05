module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanchun Wang, Ronojoy Adhikari, Michael E.
   Cates, "Coupling between Phase Separation and Geometry on a Closed Elastic Curve: Free Energy
   Minimization and Dynamics", arXiv:2602.22977 (v2), https://arxiv.org/abs/2602.22977, DOI:
   https://doi.org/10.1063/5.0331589. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22977.VariationalForce
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Leibniz Loop-Integral First Variations of the Coupled Free Energies

This module formalizes the parametric Leibniz differentiation theorem under the interval integral
sign on an open time domain and proves the genuine `HasDerivAt` first-variation laws for the
nondimensional stretching energy $E_{\mathrm{metric}}$, Helfrich bending energy
$E_{\mathrm{bending}}$, Cahn-Hilliard composition energy $E_{\mathrm{field}}$, and total coupled
free energy $\mathcal{E}$ along any $C^2$ closed evolving planar curve from H. Wang, R. Adhikari,
and M. E. Cates, *Coupling between Phase Separation and Geometry on a Closed Elastic Curve: Free
Energy Minimization and Dynamics* (`arXiv:2602.22977v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.22977».hasDerivAt_intervalIntegral_of_contDiffOn_one`: Leibniz
  differentiation under $\int_{\sigma_1}^{\sigma_2} F(t, s)\,ds$ for $C^1$ integrands on
  $U \times \mathbb{R}$.
* `Papers.«arxiv-2602.22977».hasDerivAt_ndMetricEnergy`: time derivative of $E_{\mathrm{metric}}$
  along an `EvolvingPlanarCurve`.
* `Papers.«arxiv-2602.22977».hasDerivAt_ndBendingEnergy`,
  `Papers.«arxiv-2602.22977».hasDerivAt_ndBendingEnergy_advection`: time derivative of
  $E_{\mathrm{bending}}$ and its pure-advection specialization ($\delta c_{\mathrm{rel}} = 0$).
* `Papers.«arxiv-2602.22977».hasDerivAt_ndFieldEnergy`,
  `Papers.«arxiv-2602.22977».hasDerivAt_ndFieldEnergy_advection`: time derivative of
  $E_{\mathrm{field}}$ via Schwarz symmetry on $c$ and its pure-advection specialization.
* `Papers.«arxiv-2602.22977».hasDerivAt_ndTotalEnergy`,
  `Papers.«arxiv-2602.22977».hasDerivAt_ndTotalEnergy_advection`: combined first-variation theorem
  for the total nondimensional free energy $\mathcal{E}$ and its pure-advection specialization.

## Source correspondence

* Section II.D (`sec: fieldenergy`, lines 340–349; `eq:shape_deriv_def`): first-variation
  definition $\delta E = \int_\Gamma (F_t\xi + F_n\eta)\,ds + \int_\Gamma \mu\,\delta c\,ds$.
* Appendix A.2 (`secapp: variation`, lines 849–951; `eq:energy_full_nd_appendix`,
  `eq:stretch_gradients`, `eq: bend_gradient`, `eq: field_gradient`): complete variational
  derivation of $(F_t, F_n, \mu)$ for the closed-loop integrals.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_22977

open Real MeasureTheory intervalIntegral Filter Topology Set Function
open scoped ContDiff

private theorem hasDerivAt_partial_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → ℝ → E} {t s : ℝ} (hG : DifferentiableAt ℝ (uncurry F) (t, s)) :
    HasDerivAt (fun t' ↦ F t' s) (fderiv ℝ (uncurry F) (t, s) (1, 0)) t := by
  simpa [comp_def] using
    hG.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t s))

private theorem hasDerivAt_partial_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → ℝ → E} {t s : ℝ} (hG : DifferentiableAt ℝ (uncurry F) (t, s)) :
    HasDerivAt (F t) (fderiv ℝ (uncurry F) (t, s) (0, 1)) s := by
  simpa [comp_def] using
    hG.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s t).prodMk (hasDerivAt_id' s))

private theorem deriv_deriv_comm_on_open {U : Set ℝ} (hU : IsOpen U) {F : ℝ → ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 (uncurry F) (U ×ˢ univ)) {t₀ : ℝ} (ht₀ : t₀ ∈ U) (σ : ℝ) :
    deriv (fun t ↦ deriv (F t) σ) t₀ = deriv (fun s ↦ deriv (fun t ↦ F t s) t₀) σ ∧
      DifferentiableAt ℝ (fun t ↦ deriv (F t) σ) t₀ := by
  let G := uncurry F
  have hopen := hU.prod (isOpen_univ : IsOpen (univ : Set ℝ))
  have dAt (t s) (ht : t ∈ U) :=
    (hF.contDiffAt (hopen.mem_nhds (x := (t, s)) ⟨ht, trivial⟩)).differentiableAt (by simp)
  have hF_at := hF.contDiffAt (hopen.mem_nhds (x := (t₀, σ)) ⟨ht₀, trivial⟩)
  have df := ((hF_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hev_t : (fun t ↦ deriv (F t) σ) =ᶠ[𝓝 t₀] fun t ↦ fderiv ℝ G (t, σ) (0, 1) := by
    filter_upwards [hU.mem_nhds ht₀] with t ht
    exact (hasDerivAt_partial_snd (dAt t σ ht)).deriv
  have heq_s : (fun s ↦ deriv (fun t ↦ F t s) t₀) = fun s ↦ fderiv ℝ G (t₀, s) (1, 0) :=
    funext fun s ↦ (hasDerivAt_partial_fst (dAt t₀ s ht₀)).deriv
  have hd_t :
      HasDerivAt (fun t ↦ deriv (F t) σ)
        (fderiv ℝ (fderiv ℝ G) (t₀, σ) (1, 0) (0, 1)) t₀ :=
    (by
      simpa [comp_def] using ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp
        (t₀, σ) df).comp_hasDerivAt t₀ ((hasDerivAt_id' t₀).prodMk
          (hasDerivAt_const t₀ σ)) : HasDerivAt _ _ t₀).congr_of_eventuallyEq hev_t
  have hd_s : HasDerivAt (fun s ↦ fderiv ℝ G (t₀, s) (1, 0))
      (fderiv ℝ (fderiv ℝ G) (t₀, σ) (0, 1) (1, 0)) σ := by
    simpa [comp_def] using ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp
      (t₀, σ) df).comp_hasDerivAt σ ((hasDerivAt_const σ t₀).prodMk (hasDerivAt_id' σ))
  exact ⟨by rw [hd_t.deriv, heq_s, hd_s.deriv]; exact (hF_at.isSymmSndFDerivAt (by simp)).eq _ _,
    hd_t.differentiableAt⟩

/-- Leibniz differentiation under the interval integral sign over an open time domain
$U \subseteq \mathbb{R}$ for a $C^1$ bivariate integrand $(t, s) \mapsto F(t, s)$. -/
theorem hasDerivAt_intervalIntegral_of_contDiffOn_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set ℝ} {F : ℝ → ℝ → E} (hU : IsOpen U) {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    (hF : ContDiffOn ℝ 1 (uncurry F) (U ×ˢ univ)) (σ₁ σ₂ : ℝ) :
    HasDerivAt (fun t ↦ ∫ s in σ₁..σ₂, F t s)
      (∫ s in σ₁..σ₂, deriv (fun t ↦ F t s) t₀) t₀ := by
  have hfderiv_raw := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (a := σ₁)
    (b := σ₂) (hU.mem_nhds ht₀) (hF.mono (prod_mono_right (subset_univ _)))
  have hopen : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
  have hφ_eq : (fun s ↦ fderiv ℝ (fun t ↦ F t s) t₀) = fun s ↦ ContinuousLinearMap.smulRight
      (1 : ℝ →L[ℝ] ℝ) (fderiv ℝ (uncurry F) (t₀, s) (1, 0)) := funext fun s ↦ by
    rw [(hasDerivAt_partial_fst ((hF.contDiffAt (hopen.mem_nhds (x := (t₀, s))
      ⟨ht₀, trivial⟩)).differentiableAt (by simp))).hasFDerivAt.fderiv]
    rfl
  have hcont_φ : Continuous (fun s ↦ fderiv ℝ (fun t ↦ F t s) t₀) := by
    rw [hφ_eq]
    exact (ContinuousLinearMap.smulRightL ℝ ℝ E 1).continuous.comp
      ((ContinuousLinearMap.apply ℝ E (1, 0)).continuous.comp
        ((hF.continuousOn_fderiv_of_isOpen hopen (by simp)).comp_continuous
          ((continuous_const (y := t₀)).prodMk continuous_id') fun _ ↦ ⟨ht₀, trivial⟩))
  have happly := ContinuousLinearMap.intervalIntegral_apply
    (hcont_φ.intervalIntegrable (μ := volume) σ₁ σ₂) (1 : ℝ)
  exact (show (∫ s in σ₁..σ₂, fderiv ℝ (fun t ↦ F t s) t₀) 1 =
    ∫ s in σ₁..σ₂, deriv (fun t ↦ F t s) t₀ by rw [happly]; rfl) ▸ hfderiv_raw.hasDerivAt

private theorem integral_add_cont {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ σ in 0..(2 * π), (f σ + g σ)) = (∫ σ in 0..(2 * π), f σ) + ∫ σ in 0..(2 * π), g σ :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

private theorem integral_zero_of_contDiff_one {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hper : F.Periodic (2 * π)) : (∫ σ in 0..(2 * π), deriv F σ) = 0 :=
  integral_deriv_eq_zero_of_two_pi_eq (fun σ _ ↦ hF.differentiable (by simp) σ)
    ((hF.continuous_deriv (by simp)).intervalIntegrable _ _) (by simpa using hper 0)

private theorem contDiff_space {U : Set ℝ} {k : ℕ∞ω} {F : ℝ → ℝ → ℝ}
    (hF : ContDiffOn ℝ k (uncurry F) (U ×ˢ univ)) {t₀ : ℝ} (ht₀ : t₀ ∈ U) : ContDiff ℝ k (F t₀) :=
  hF.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ ↦ ⟨ht₀, trivial⟩)

private theorem diffAt_time {U : Set ℝ} (hU : IsOpen U) {k : ℕ∞ω} (hk : k ≠ 0) {F : ℝ → ℝ → ℝ}
    (hF : ContDiffOn ℝ k (uncurry F) (U ×ˢ univ)) {t₀ : ℝ} (ht₀ : t₀ ∈ U) (σ : ℝ) :
    DifferentiableAt ℝ (fun t ↦ F t σ) t₀ :=
  ((hF.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht₀, trivial⟩)).comp t₀
    (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt hk

private theorem contDiffOn_snd_deriv {U : Set ℝ} (hU : IsOpen U) {F : ℝ → ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 (uncurry F) (U ×ˢ univ)) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ deriv (F p.1) p.2) (U ×ˢ univ) := by
  have hopen := hU.prod (isOpen_univ : IsOpen (univ : Set ℝ))
  refine ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff.comp_contDiffOn
    (hF.fderiv_of_isOpen hopen (m := 1) (by norm_num))).congr fun p hp ↦ ?_
  exact (hasDerivAt_partial_snd ((hF.contDiffAt (hopen.mem_nhds hp)).differentiableAt
    (by simp))).deriv

/-- Joint $C^1$ regularity of curvature on an `EvolvingPlanarCurve`. -/
@[fun_prop]
theorem contDiffOn_curvature_one {U : Set ℝ} (C : EvolvingPlanarCurve U) :
    ContDiffOn ℝ 1 (uncurry C.curvature) (U ×ˢ univ) :=
  C.contDiffOn_curvature_one

private theorem continuous_relRate {U : Set ℝ} (C : EvolvingPlanarCurve U) {k : ℕ∞ω} (hk : 1 ≤ k)
    {c : ℝ → ℝ → ℝ} {δc_rel : ℝ → ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    (hc : ContDiffOn ℝ k (uncurry c) (U ×ˢ univ)) (hc_t : ∀ σ, deriv (fun t ↦ c t σ) t₀ =
      -c t₀ σ * (arcDeriv (C.stretch t₀) (C.velT t₀) σ - C.curvature t₀ σ * C.velN t₀ σ) +
        δc_rel σ) : Continuous δc_rel := by
  have hopen := C.isOpen_domain.prod (isOpen_univ : IsOpen (univ : Set ℝ))
  have hk0 : k ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hk)
  have hdc : Continuous (fun σ ↦ deriv (fun t ↦ c t σ) t₀) := by
    rw [funext fun σ ↦ (hasDerivAt_partial_fst ((hc.contDiffAt
      (hopen.mem_nhds ⟨ht₀, trivial⟩)).differentiableAt hk0)).deriv]
    exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp ((hc.continuousOn_fderiv_of_isOpen
      hopen hk).comp_continuous (continuous_const.prodMk continuous_id') fun _ ↦ ⟨ht₀, trivial⟩)
  rw [show δc_rel = fun σ ↦ deriv (fun t ↦ c t σ) t₀ +
    c t₀ σ * (arcDeriv (C.stretch t₀) (C.velT t₀) σ - C.curvature t₀ σ * C.velN t₀ σ) by
      ext σ; linarith [hc_t σ]]
  exact hdc.add ((contDiff_space hc ht₀).continuous.mul
    ((continuous_arcDeriv (C.contDiff_stretch_space ht₀).continuous (C.stretch_ne_zero t₀ ht₀)
      ((C.contDiff_velT_space ht₀).continuous_deriv (by simp))).sub
      ((C.continuous_curvature_space ht₀).mul (C.contDiff_velN_space ht₀).continuous)))

private theorem continuous_stretchForce_integrand (β : ℝ) {h₀ h κ vt vn : ℝ → ℝ}
    (hh₀ : ContDiff ℝ 1 h₀) (hh : ContDiff ℝ 1 h) (hh_ne : ∀ σ, h σ ≠ 0)
    (hκ : Continuous κ) (hvt : Continuous vt) (hvn : Continuous vn) :
    Continuous
      (fun σ ↦ (stretchForceT β h₀ h σ * vt σ + stretchForceN β h₀ h κ σ * vn σ) * h σ) := by
  have had := continuous_arcDeriv hh.continuous hh_ne
    (((contDiff_const (c := β)).mul (hh.sub hh₀)).continuous_deriv (by simp))
  exact (((continuous_stretchForceT β had).mul hvt).add
    ((continuous_stretchForceN β hh₀.continuous hh.continuous hκ).mul hvn)).mul hh.continuous

private theorem continuous_bendForce_integrand (κ₀ : ℝ) {h κ c vt vn : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (hh_ne : ∀ σ, h σ ≠ 0) (hκ : ContDiff ℝ 2 κ) (hc : ContDiff ℝ 2 c)
    (hvt : Continuous vt) (hvn : Continuous vn) :
    Continuous
      (fun σ ↦ (bendForceT κ₀ h κ c σ * vt σ + bendForceN κ₀ h κ c σ * vn σ) * h σ) := by
  have hdG := contDiff_arcDeriv (hh.of_le (by norm_num)) hh_ne
    (hκ.sub ((contDiff_const (c := κ₀)).mul hc))
  have hddG : Continuous (arcDeriv2 h (fun s ↦ κ s - κ₀ * c s)) :=
    continuous_arcDeriv2 (hh.of_le (by norm_num)) hh_ne
      (hκ.sub ((contDiff_const (c := κ₀)).mul hc))
  exact (((continuous_bendForceT κ₀ hc.continuous hdG.continuous).mul hvt).add
    ((continuous_bendForceN κ₀ hκ.continuous hc.continuous hddG).mul hvn)).mul hh.continuous

private theorem continuous_fieldForce_integrand (α ε : ℝ) {h κ c vt vn : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (hh_ne : ∀ σ, h σ ≠ 0) (hκ : Continuous κ) (hc : ContDiff ℝ 3 c)
    (hvt : Continuous vt) (hvn : Continuous vn) :
    Continuous
      (fun σ ↦ (fieldForceT α ε h c σ * vt σ + fieldForceN α ε h κ c σ * vn σ) * h σ) := by
  have hP := contDiff_chemStress ε hh hh_ne hc
  have hadP := continuous_arcDeriv hh.continuous hh_ne (hP.continuous_deriv (by simp))
  exact (((continuous_fieldForceT α ε hadP).mul hvt).add
    ((continuous_fieldForceN α ε hκ hP.continuous).mul hvn)).mul hh.continuous

private theorem continuous_fieldRel_integrand (α ε : ℝ) {h c δc : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hh_ne : ∀ σ, h σ ≠ 0) (hc : ContDiff ℝ 3 c) (hδc : Continuous δc) :
    Continuous (fun σ ↦ (α * fieldChemPotential ε h c σ) * δc σ * h σ) := by
  have had2 : Continuous (arcDeriv2 h c) :=
    continuous_arcDeriv2 (hh.of_le (by norm_num)) hh_ne (hc.of_le (by norm_num))
  exact ((continuous_const.mul
    (continuous_fieldChemPotential ε hc.continuous had2)).mul hδc).mul hh.continuous

/-- Metric-stretching first variation on an `EvolvingPlanarCurve`. -/
theorem hasDerivAt_ndMetricEnergy {U : Set ℝ} (C : EvolvingPlanarCurve U) (β : ℝ) {h₀ : ℝ → ℝ}
    {t₀ : ℝ} (ht₀ : t₀ ∈ U) (hh₀ : ContDiff ℝ 1 h₀) (hper_h₀ : h₀.Periodic (2 * π))
    (hper_h : (C.stretch t₀).Periodic (2 * π)) (hper_vt : (C.velT t₀).Periodic (2 * π)) :
    HasDerivAt (fun t ↦ ndMetricEnergy β h₀ (C.stretch t))
      (∫ σ in 0..(2 * π), (stretchForceT β h₀ (C.stretch t₀) σ * C.velT t₀ σ +
        stretchForceN β h₀ (C.stretch t₀) (C.curvature t₀) σ * C.velN t₀ σ) * C.stretch t₀ σ)
      t₀ := by
  have hF : ContDiffOn ℝ 1 (uncurry fun t σ ↦ (C.stretch t σ - h₀ σ) ^ 2) (U ×ˢ univ) :=
    ((C.contDiffOn_stretch.of_le (by norm_num)).sub (hh₀.comp contDiff_snd).contDiffOn).pow 2
  refine hasDerivAt_ndMetricEnergy_of_integrand ?_
  convert (hasDerivAt_intervalIntegral_of_contDiffOn_one C.isOpen_domain ht₀ hF 0 (2 * π)).const_mul
    (β / 2) using 1
  have hh_s : ContDiff ℝ 1 (C.stretch t₀) := (C.contDiff_stretch_space ht₀).of_le (by norm_num)
  have hvt_s := C.contDiff_velT_space ht₀
  have hh_ne := C.stretch_ne_zero t₀ ht₀
  have hstr_s : ContDiff ℝ 1 (fun s ↦ β * (C.stretch t₀ s - h₀ s)) :=
    contDiff_const.mul (hh_s.sub hh₀)
  have hpt : ∀ σ, (β / 2) * deriv (fun t ↦ (C.stretch t σ - h₀ σ) ^ 2) t₀ =
      (stretchForceT β h₀ (C.stretch t₀) σ * C.velT t₀ σ +
        stretchForceN β h₀ (C.stretch t₀) (C.curvature t₀) σ * C.velN t₀ σ) * C.stretch t₀ σ +
      deriv (fun s ↦ β * (C.stretch t₀ s - h₀ s) * C.velT t₀ s) σ := fun σ ↦ by
    have hd : HasDerivAt (fun t ↦ (C.stretch t σ - h₀ σ) ^ 2) _ t₀ :=
      ((C.diffAt_stretch_time ht₀ σ).hasDerivAt.sub (hasDerivAt_const t₀ (h₀ σ))).pow 2
    rw [hd.deriv, C.deriv_stretch_eq ht₀ σ]
    dsimp
    linarith [stretchVariation_eq_add_deriv β (κ := C.curvature t₀) (η := C.velN t₀) (hh_ne σ)
      (hstr_s.differentiable (by simp) σ) (hvt_s.differentiable (by simp) σ)]
  have hB_s : ContDiff ℝ 1 (fun s ↦ β * (C.stretch t₀ s - h₀ s) * C.velT t₀ s) := hstr_s.mul hvt_s
  rw [← intervalIntegral.integral_const_mul, funext hpt,
    integral_add_cont (continuous_stretchForce_integrand β hh₀ hh_s hh_ne
      (C.continuous_curvature_space ht₀) hvt_s.continuous (C.contDiff_velN_space ht₀).continuous)
      (hB_s.continuous_deriv (by simp)),
    integral_zero_of_contDiff_one hB_s (fun x ↦ by simp only [hper_h x, hper_h₀ x, hper_vt x]),
    add_zero]

/-- Helfrich bending first variation on an `EvolvingPlanarCurve`. -/
theorem hasDerivAt_ndBendingEnergy {U : Set ℝ} (C : EvolvingPlanarCurve U) (κ₀ : ℝ)
    {c : ℝ → ℝ → ℝ} {δc_rel : ℝ → ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    (hc : ContDiffOn ℝ 1 (uncurry c) (U ×ˢ univ)) (hκ_s : ContDiff ℝ 2 (C.curvature t₀))
    (hc_s : ContDiff ℝ 2 (c t₀)) (hper_h : (C.stretch t₀).Periodic (2 * π))
    (hper_κ : (C.curvature t₀).Periodic (2 * π)) (hper_c : (c t₀).Periodic (2 * π))
    (hper_vt : (C.velT t₀).Periodic (2 * π)) (hper_vn : (C.velN t₀).Periodic (2 * π))
    (hc_t : ∀ σ, deriv (fun t ↦ c t σ) t₀ =
      -c t₀ σ * (arcDeriv (C.stretch t₀) (C.velT t₀) σ - C.curvature t₀ σ * C.velN t₀ σ) +
        δc_rel σ) :
    HasDerivAt (fun t ↦ ndBendingEnergy κ₀ (C.stretch t) (C.curvature t) (c t))
      ((∫ σ in 0..(2 * π), (bendForceT κ₀ (C.stretch t₀) (C.curvature t₀) (c t₀) σ * C.velT t₀ σ +
          bendForceN κ₀ (C.stretch t₀) (C.curvature t₀) (c t₀) σ * C.velN t₀ σ) * C.stretch t₀ σ) +
        ∫ σ in 0..(2 * π), (-κ₀ * (C.curvature t₀ σ - κ₀ * c t₀ σ)) * δc_rel σ * C.stretch t₀ σ)
      t₀ := by
  let h := C.stretch t₀
  let κ := C.curvature t₀
  let vt := C.velT t₀
  let vn := C.velN t₀
  have hκ_on := C.contDiffOn_curvature_one
  have hF : ContDiffOn ℝ 1 (uncurry fun t σ ↦ (C.curvature t σ - κ₀ * c t σ) ^ 2 * C.stretch t σ)
      (U ×ˢ univ) :=
    ((hκ_on.sub (contDiffOn_const.mul hc)).pow 2).mul (C.contDiffOn_stretch.of_le (by norm_num))
  refine hasDerivAt_ndBendingEnergy_of_integrand ?_
  convert (hasDerivAt_intervalIntegral_of_contDiffOn_one C.isOpen_domain ht₀ hF 0 (2 * π)).const_mul
    (1 / 2 : ℝ) using 1
  have hh_s : ContDiff ℝ 2 h := C.contDiff_stretch_space ht₀
  have hvt_s : ContDiff ℝ 1 vt := C.contDiff_velT_space ht₀
  have hvn_s : ContDiff ℝ 2 vn := C.contDiff_velN_space ht₀
  have hh_ne := C.stretch_ne_zero t₀ ht₀
  have hdG_s : ContDiff ℝ 1 (arcDeriv h (fun s ↦ κ s - κ₀ * c t₀ s)) :=
    contDiff_arcDeriv (hh_s.of_le (by norm_num)) hh_ne (hκ_s.sub (contDiff_const.mul hc_s))
  have hdvn_s : ContDiff ℝ 1 (arcDeriv h vn) :=
    contDiff_arcDeriv (hh_s.of_le (by norm_num)) hh_ne hvn_s
  have hB_s : ContDiff ℝ 1 (bendBoundaryFlux κ₀ h κ (c t₀) vt vn) :=
    contDiff_bendBoundaryFlux κ₀ (hκ_s.of_le (by norm_num)) (hc_s.of_le (by norm_num)) hvt_s
      (hvn_s.of_le (by norm_num)) hdvn_s hdG_s
  have hpt : ∀ σ, (1 / 2 : ℝ) *
      deriv (fun t ↦ (C.curvature t σ - κ₀ * c t σ) ^ 2 * C.stretch t σ) t₀ =
      ((bendForceT κ₀ h κ (c t₀) σ * vt σ + bendForceN κ₀ h κ (c t₀) σ * vn σ) * h σ +
        (-κ₀ * (κ σ - κ₀ * c t₀ σ)) * δc_rel σ * h σ) +
      deriv (bendBoundaryFlux κ₀ h κ (c t₀) vt vn) σ := fun σ ↦ by
    have hdG2 : HasDerivAt (fun t ↦ (C.curvature t σ - κ₀ * c t σ) ^ 2 * C.stretch t σ) _ t₀ :=
      (((C.diffAt_curvature_time ht₀ σ).hasDerivAt.sub
        ((diffAt_time C.isOpen_domain (by simp) hc ht₀ σ).hasDerivAt.const_mul κ₀)).pow 2).mul
        (C.diffAt_stretch_time ht₀ σ).hasDerivAt
    rw [hdG2.deriv, C.deriv_curvature_eq ht₀ σ, C.deriv_stretch_eq ht₀ σ, hc_t σ]
    dsimp
    linarith [bendVariation_eq_add_deriv κ₀ (hh_ne σ) (hκ_s.differentiable (by simp) σ)
      (hc_s.differentiable (by simp) σ) (hvt_s.differentiable (by simp) σ)
      (hvn_s.differentiable (by simp) σ) (hdvn_s.differentiable (by simp) σ)
      (hdG_s.differentiable (by simp) σ)]
  have hδc_c := continuous_relRate C le_rfl ht₀ hc hc_t
  have hcf := continuous_bendForce_integrand κ₀ hh_s hh_ne hκ_s hc_s hvt_s.continuous
    hvn_s.continuous
  have hcr : Continuous (fun σ ↦ (-κ₀ * (κ σ - κ₀ * c t₀ σ)) * δc_rel σ * h σ) :=
    ((continuous_const.mul (hκ_s.continuous.sub (continuous_const.mul hc_s.continuous))).mul
      hδc_c).mul hh_s.continuous
  have hsum_c : Continuous (fun σ ↦
      (bendForceT κ₀ h κ (c t₀) σ * vt σ + bendForceN κ₀ h κ (c t₀) σ * vn σ) * h σ +
      (-κ₀ * (κ σ - κ₀ * c t₀ σ)) * δc_rel σ * h σ) := hcf.add hcr
  have hper_B : (bendBoundaryFlux κ₀ h κ (c t₀) vt vn).Periodic (2 * π) :=
    periodic_bendBoundaryFlux κ₀ hper_h hper_κ hper_c hper_vt hper_vn
  rw [← intervalIntegral.integral_const_mul, funext hpt,
    integral_add_cont hsum_c (hB_s.continuous_deriv (by simp)),
    integral_zero_of_contDiff_one hB_s hper_B, add_zero, integral_add_cont hcf hcr]

/-- Pure-advection specialization ($\delta c_{\mathrm{rel}} = 0$) of
`hasDerivAt_ndBendingEnergy`. -/
theorem hasDerivAt_ndBendingEnergy_advection {U : Set ℝ} (C : EvolvingPlanarCurve U) (κ₀ : ℝ)
    {c : ℝ → ℝ → ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ U) (hc : ContDiffOn ℝ 1 (uncurry c) (U ×ˢ univ))
    (hκ_s : ContDiff ℝ 2 (C.curvature t₀)) (hc_s : ContDiff ℝ 2 (c t₀))
    (hper_h : (C.stretch t₀).Periodic (2 * π)) (hper_κ : (C.curvature t₀).Periodic (2 * π))
    (hper_c : (c t₀).Periodic (2 * π)) (hper_vt : (C.velT t₀).Periodic (2 * π))
    (hper_vn : (C.velN t₀).Periodic (2 * π)) (hc_t : ∀ σ, deriv (fun t ↦ c t σ) t₀ =
      -c t₀ σ * (arcDeriv (C.stretch t₀) (C.velT t₀) σ - C.curvature t₀ σ * C.velN t₀ σ)) :
    HasDerivAt (fun t ↦ ndBendingEnergy κ₀ (C.stretch t) (C.curvature t) (c t))
      (∫ σ in 0..(2 * π), (bendForceT κ₀ (C.stretch t₀) (C.curvature t₀) (c t₀) σ * C.velT t₀ σ +
        bendForceN κ₀ (C.stretch t₀) (C.curvature t₀) (c t₀) σ * C.velN t₀ σ) * C.stretch t₀ σ)
      t₀ := by
  simpa using hasDerivAt_ndBendingEnergy C κ₀ ht₀ hc hκ_s hc_s hper_h hper_κ hper_c hper_vt
    hper_vn (δc_rel := fun _ ↦ 0) (fun σ ↦ by rw [hc_t σ, add_zero])

/-- Composition-field first variation on an `EvolvingPlanarCurve` via Schwarz symmetry on $c$. -/
theorem hasDerivAt_ndFieldEnergy {U : Set ℝ} (C : EvolvingPlanarCurve U) (α ε : ℝ)
    {c : ℝ → ℝ → ℝ} {δc_rel : ℝ → ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    (hc : ContDiffOn ℝ 2 (uncurry c) (U ×ˢ univ)) (hc_s : ContDiff ℝ 3 (c t₀))
    (hper_h : (C.stretch t₀).Periodic (2 * π)) (hper_κ : (C.curvature t₀).Periodic (2 * π))
    (hper_c : (c t₀).Periodic (2 * π)) (hper_vt : (C.velT t₀).Periodic (2 * π))
    (hper_vn : (C.velN t₀).Periodic (2 * π)) (hper_δc : δc_rel.Periodic (2 * π))
    (hc_t : ∀ σ, deriv (fun t ↦ c t σ) t₀ =
      -c t₀ σ * (arcDeriv (C.stretch t₀) (C.velT t₀) σ - C.curvature t₀ σ * C.velN t₀ σ) +
        δc_rel σ) :
    HasDerivAt (fun t ↦ ndFieldEnergy α ε (C.stretch t) (c t))
      ((∫ σ in 0..(2 * π), (fieldForceT α ε (C.stretch t₀) (c t₀) σ * C.velT t₀ σ +
          fieldForceN α ε (C.stretch t₀) (C.curvature t₀) (c t₀) σ * C.velN t₀ σ) *
            C.stretch t₀ σ) +
        ∫ σ in 0..(2 * π), (α * fieldChemPotential ε (C.stretch t₀) (c t₀) σ) * δc_rel σ *
          C.stretch t₀ σ) t₀ := by
  let h := C.stretch t₀
  let κ := C.curvature t₀
  let vt := C.velT t₀
  let vn := C.velN t₀
  have had_on : ContDiffOn ℝ 1 (uncurry fun t σ ↦ arcDeriv (C.stretch t) (c t) σ) (U ×ˢ univ) :=
    contDiffOn_arcDeriv_uncurry (C.contDiffOn_stretch.of_le (by norm_num))
      (fun p hp ↦ C.stretch_ne_zero p.1 hp.1 p.2) (contDiffOn_snd_deriv C.isOpen_domain hc)
  have hF : ContDiffOn ℝ 1 (uncurry fun t σ ↦
      (doubleWell (c t σ) + (ε ^ 2 / 2) * (arcDeriv (C.stretch t) (c t) σ) ^ 2) * C.stretch t σ)
      (U ×ˢ univ) :=
    ((contDiff_doubleWell.comp_contDiffOn (hc.of_le (by norm_num))).add
      (contDiffOn_const.mul (had_on.pow 2))).mul (C.contDiffOn_stretch.of_le (by norm_num))
  refine hasDerivAt_ndFieldEnergy_of_integrand ?_
  convert (hasDerivAt_intervalIntegral_of_contDiffOn_one C.isOpen_domain ht₀ hF 0 (2 * π)).const_mul
    α using 1
  let dc : ℝ → ℝ := fun σ ↦ deriv (fun t ↦ c t σ) t₀
  have hopen := C.isOpen_domain.prod (isOpen_univ : IsOpen (univ : Set ℝ))
  have hh_ne := C.stretch_ne_zero t₀ ht₀
  have hh_s : ContDiff ℝ 2 h := C.contDiff_stretch_space ht₀
  have hvt_s : ContDiff ℝ 1 vt := C.contDiff_velT_space ht₀
  have hvn_s : ContDiff ℝ 2 vn := C.contDiff_velN_space ht₀
  have hκ_c : Continuous κ := C.continuous_curvature_space ht₀
  have hdc_s : ContDiff ℝ 1 dc := by
    rw [show dc = fun σ ↦ fderiv ℝ (uncurry c) (t₀, σ) (1, 0) from funext fun σ ↦
      (hasDerivAt_partial_fst ((hc.contDiffAt (hopen.mem_nhds ⟨ht₀, trivial⟩)).differentiableAt
        (by simp))).deriv]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).contDiff.comp_contDiffOn
      (hc.fderiv_of_isOpen hopen (m := 1) (by norm_num))).comp_contDiff
        (contDiff_const.prodMk contDiff_id) fun _ ↦ ⟨ht₀, trivial⟩
  have hadc_s : ContDiff ℝ 2 (arcDeriv h (c t₀)) := contDiff_arcDeriv hh_s hh_ne hc_s
  have hP_s := contDiff_chemStress ε hh_s hh_ne hc_s
  have hB_s : ContDiff ℝ 1 (fun s ↦ α * ε ^ 2 * arcDeriv h (c t₀) s * dc s -
      α * chemStress ε h (c t₀) s * vt s) :=
    ((contDiff_const.mul (hadc_s.of_le (by norm_num))).mul hdc_s).sub
      ((contDiff_const.mul hP_s).mul hvt_s)
  have hpt : ∀ σ, α * deriv (fun t ↦ (doubleWell (c t σ) +
      (ε ^ 2 / 2) * (arcDeriv (C.stretch t) (c t) σ) ^ 2) * C.stretch t σ) t₀ =
      ((fieldForceT α ε h (c t₀) σ * vt σ + fieldForceN α ε h κ (c t₀) σ * vn σ) * h σ +
        (α * fieldChemPotential ε h (c t₀) σ) * δc_rel σ * h σ) +
      deriv (fun s ↦ α * ε ^ 2 * arcDeriv h (c t₀) s * dc s -
        α * chemStress ε h (c t₀) s * vt s) σ := fun σ ↦ by
    obtain ⟨hcomm_c, hddc_t⟩ := deriv_deriv_comm_on_open C.isOpen_domain hc ht₀ σ
    have hdh_t := C.diffAt_stretch_time ht₀ σ
    have hdc_t_at := diffAt_time C.isOpen_domain (by simp) hc ht₀ σ
    have had_t : HasDerivAt (fun t ↦ arcDeriv (C.stretch t) (c t) σ)
        (-(arcDeriv h vt σ - κ σ * vn σ) * arcDeriv h (c t₀) σ + arcDeriv h dc σ) t₀ := by
      have had_raw := hasDerivAt_arcDeriv_both (hh_ne σ) hdh_t.hasDerivAt hddc_t.hasDerivAt
      convert had_raw using 1
      have hderiv_dc : deriv (fun t ↦ deriv (c t) σ) t₀ = h σ * arcDeriv h dc σ :=
        hcomm_c.trans (mul_arcDeriv_eq_deriv h dc (hh_ne σ)).symm
      rw [C.deriv_stretch_eq ht₀ σ, hderiv_dc, inv_mul_cancel_left₀ (hh_ne σ), inv_mul_eq_div,
        stretchEvolutionRate_div_stretch (hh_ne σ)]
      ring
    have htot : HasDerivAt (fun t ↦ (doubleWell (c t σ) +
        (ε ^ 2 / 2) * (arcDeriv (C.stretch t) (c t) σ) ^ 2) * C.stretch t σ) _ t₀ :=
      (((hasDerivAt_doubleWell (c t₀ σ)).comp t₀ hdc_t_at.hasDerivAt).add
        ((had_t.pow 2).const_mul (ε ^ 2 / 2))).mul hdh_t.hasDerivAt
    have htot_eq :
        deriv (fun t ↦ (doubleWell (c t σ) +
          (ε ^ 2 / 2) * (arcDeriv (C.stretch t) (c t) σ) ^ 2) * C.stretch t σ) t₀ =
          (doubleWellDeriv (c t₀ σ) * dc σ +
            ε ^ 2 * arcDeriv h (c t₀) σ *
              (-(arcDeriv h vt σ - κ σ * vn σ) * arcDeriv h (c t₀) σ + arcDeriv h dc σ)) *
            h σ +
            (doubleWell (c t₀ σ) + (ε ^ 2 / 2) * (arcDeriv h (c t₀) σ) ^ 2) *
              stretchEvolutionRate h κ vt vn σ := by
      rw [htot.deriv, C.deriv_stretch_eq ht₀ σ]
      dsimp
      ring
    rw [htot_eq]
    exact fieldVariation_rel_eq_add_deriv α ε (hh_ne σ) (hc_t σ)
      (hadc_s.differentiable (by simp) σ) (hdc_s.differentiable (by simp) σ)
      (hP_s.differentiable (by simp) σ) (hvt_s.differentiable (by simp) σ)
  have hcf := continuous_fieldForce_integrand α ε hh_s hh_ne hκ_c hc_s hvt_s.continuous
    hvn_s.continuous
  have hcr := continuous_fieldRel_integrand α ε hh_s hh_ne hc_s
    (continuous_relRate C (by norm_num) ht₀ hc hc_t)
  have hsum_c : Continuous (fun σ ↦
      (fieldForceT α ε h (c t₀) σ * vt σ + fieldForceN α ε h κ (c t₀) σ * vn σ) * h σ +
      (α * fieldChemPotential ε h (c t₀) σ) * δc_rel σ * h σ) := hcf.add hcr
  have hper_B : Periodic (fun s ↦ α * ε ^ 2 * arcDeriv h (c t₀) s * dc s -
      α * chemStress ε h (c t₀) s * vt s) (2 * π) := fun x ↦ by
    have hper_dc : dc.Periodic (2 * π) := fun y ↦ by
      simp only [dc, hc_t, hper_c y, periodic_arcDeriv hper_h hper_vt y, hper_κ y, hper_vn y,
        hper_δc y]
    simp only [h, vt, hper_vt x, hper_dc x, periodic_arcDeriv hper_h hper_c x,
      periodic_chemStress ε hper_h hper_c x]
  rw [← intervalIntegral.integral_const_mul, funext hpt,
    integral_add_cont hsum_c (hB_s.continuous_deriv (by simp)),
    integral_zero_of_contDiff_one hB_s hper_B, add_zero, integral_add_cont hcf hcr]

/-- Pure-advection specialization ($\delta c_{\mathrm{rel}} = 0$) of `hasDerivAt_ndFieldEnergy`. -/
theorem hasDerivAt_ndFieldEnergy_advection {U : Set ℝ} (C : EvolvingPlanarCurve U) (α ε : ℝ)
    {c : ℝ → ℝ → ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ U) (hc : ContDiffOn ℝ 2 (uncurry c) (U ×ˢ univ))
    (hc_s : ContDiff ℝ 3 (c t₀)) (hper_h : (C.stretch t₀).Periodic (2 * π))
    (hper_κ : (C.curvature t₀).Periodic (2 * π)) (hper_c : (c t₀).Periodic (2 * π))
    (hper_vt : (C.velT t₀).Periodic (2 * π)) (hper_vn : (C.velN t₀).Periodic (2 * π))
    (hc_t : ∀ σ, deriv (fun t ↦ c t σ) t₀ =
      -c t₀ σ * (arcDeriv (C.stretch t₀) (C.velT t₀) σ - C.curvature t₀ σ * C.velN t₀ σ)) :
    HasDerivAt (fun t ↦ ndFieldEnergy α ε (C.stretch t) (c t))
      (∫ σ in 0..(2 * π), (fieldForceT α ε (C.stretch t₀) (c t₀) σ * C.velT t₀ σ +
        fieldForceN α ε (C.stretch t₀) (C.curvature t₀) (c t₀) σ * C.velN t₀ σ) * C.stretch t₀ σ)
      t₀ := by
  simpa using hasDerivAt_ndFieldEnergy C α ε ht₀ hc hc_s hper_h hper_κ hper_c hper_vt hper_vn
    (δc_rel := fun _ ↦ 0) (fun _ ↦ rfl) (fun σ ↦ by rw [hc_t σ, add_zero])

/-- Total coupled free-energy first variation on an `EvolvingPlanarCurve`. -/
theorem hasDerivAt_ndTotalEnergy {U : Set ℝ} (C : EvolvingPlanarCurve U) (α β ε κ₀ : ℝ)
    {h₀ : ℝ → ℝ} {c : ℝ → ℝ → ℝ} {δc_rel : ℝ → ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    (hh₀ : ContDiff ℝ 1 h₀) (hc : ContDiffOn ℝ 2 (uncurry c) (U ×ˢ univ))
    (hκ_s : ContDiff ℝ 2 (C.curvature t₀)) (hc_s : ContDiff ℝ 3 (c t₀))
    (hper_h₀ : h₀.Periodic (2 * π)) (hper_h : (C.stretch t₀).Periodic (2 * π))
    (hper_κ : (C.curvature t₀).Periodic (2 * π)) (hper_c : (c t₀).Periodic (2 * π))
    (hper_vt : (C.velT t₀).Periodic (2 * π)) (hper_vn : (C.velN t₀).Periodic (2 * π))
    (hper_δc : δc_rel.Periodic (2 * π))
    (hc_t : ∀ σ, deriv (fun t ↦ c t σ) t₀ =
      -c t₀ σ * (arcDeriv (C.stretch t₀) (C.velT t₀) σ - C.curvature t₀ σ * C.velN t₀ σ) +
        δc_rel σ) :
    HasDerivAt (fun t ↦ ndTotalEnergy α β ε κ₀ h₀ (C.stretch t) (C.curvature t) (c t))
      ((∫ σ in 0..(2 * π), (totalForceT α β ε κ₀ h₀ (C.stretch t₀) (C.curvature t₀) (c t₀) σ *
          C.velT t₀ σ + totalForceN α β ε κ₀ h₀ (C.stretch t₀) (C.curvature t₀) (c t₀) σ *
            C.velN t₀ σ) * C.stretch t₀ σ) +
        ∫ σ in 0..(2 * π), chemPotential α ε κ₀ (C.stretch t₀) (C.curvature t₀) (c t₀) σ *
          δc_rel σ * C.stretch t₀ σ) t₀ := by
  let h := C.stretch t₀
  let κ := C.curvature t₀
  let vt := C.velT t₀
  let vn := C.velN t₀
  have hsum := hasDerivAt_ndTotalEnergy_of_parts
    (hasDerivAt_ndBendingEnergy C κ₀ ht₀ (hc.of_le (by norm_num)) hκ_s
      (hc_s.of_le (by norm_num)) hper_h hper_κ hper_c hper_vt hper_vn hc_t)
    (hasDerivAt_ndMetricEnergy C β ht₀ hh₀ hper_h₀ hper_h hper_vt)
    (hasDerivAt_ndFieldEnergy C α ε ht₀ hc hc_s hper_h hper_κ hper_c hper_vt hper_vn hper_δc hc_t)
  convert hsum using 1
  have hh_ne := C.stretch_ne_zero t₀ ht₀
  have hh_s : ContDiff ℝ 2 h := C.contDiff_stretch_space ht₀
  have hvt_c : Continuous vt := (C.contDiff_velT_space ht₀).continuous
  have hvn_c : Continuous vn := (C.contDiff_velN_space ht₀).continuous
  have hδc_c := continuous_relRate C (by norm_num) ht₀ hc hc_t
  have hcb_f := continuous_bendForce_integrand κ₀ hh_s hh_ne hκ_s (hc_s.of_le (by norm_num))
    hvt_c hvn_c
  have hcs_f := continuous_stretchForce_integrand β hh₀ (hh_s.of_le (by norm_num)) hh_ne
    hκ_s.continuous hvt_c hvn_c
  have hcf_f := continuous_fieldForce_integrand α ε hh_s hh_ne hκ_s.continuous hc_s hvt_c hvn_c
  have hcb_r : Continuous (fun σ ↦ (-κ₀ * (κ σ - κ₀ * c t₀ σ)) * δc_rel σ * h σ) :=
    ((continuous_const.mul (hκ_s.continuous.sub (continuous_const.mul hc_s.continuous))).mul
      hδc_c).mul hh_s.continuous
  have hcf_r := continuous_fieldRel_integrand α ε hh_s hh_ne hc_s hδc_c
  have hcb_cs : Continuous (fun σ ↦
      (bendForceT κ₀ h κ (c t₀) σ * vt σ + bendForceN κ₀ h κ (c t₀) σ * vn σ) * h σ +
      (stretchForceT β h₀ h σ * vt σ + stretchForceN β h₀ h κ σ * vn σ) * h σ) := hcb_f.add hcs_f
  have h1 : (∫ σ in 0..(2 * π), (totalForceT α β ε κ₀ h₀ h κ (c t₀) σ * vt σ +
        totalForceN α β ε κ₀ h₀ h κ (c t₀) σ * vn σ) * h σ) =
      ((∫ σ in 0..(2 * π), (bendForceT κ₀ h κ (c t₀) σ * vt σ +
          bendForceN κ₀ h κ (c t₀) σ * vn σ) * h σ) +
        ∫ σ in 0..(2 * π), (stretchForceT β h₀ h σ * vt σ +
          stretchForceN β h₀ h κ σ * vn σ) * h σ) +
      ∫ σ in 0..(2 * π), (fieldForceT α ε h (c t₀) σ * vt σ +
        fieldForceN α ε h κ (c t₀) σ * vn σ) * h σ := by
    calc (∫ σ in 0..(2 * π), (totalForceT α β ε κ₀ h₀ h κ (c t₀) σ * vt σ +
          totalForceN α β ε κ₀ h₀ h κ (c t₀) σ * vn σ) * h σ)
        = ∫ σ in 0..(2 * π),
            (((bendForceT κ₀ h κ (c t₀) σ * vt σ + bendForceN κ₀ h κ (c t₀) σ * vn σ) * h σ +
              (stretchForceT β h₀ h σ * vt σ + stretchForceN β h₀ h κ σ * vn σ) * h σ) +
            (fieldForceT α ε h (c t₀) σ * vt σ +
              fieldForceN α ε h κ (c t₀) σ * vn σ) * h σ) := by
          refine intervalIntegral.integral_congr fun σ _ ↦ ?_
          rw [totalForceT_mul_add_totalForceN_mul]
      _ = _ := by rw [integral_add_cont hcb_cs hcf_f, integral_add_cont hcb_f hcs_f]
  have h2 : (∫ σ in 0..(2 * π), chemPotential α ε κ₀ h κ (c t₀) σ * δc_rel σ * h σ) =
      (∫ σ in 0..(2 * π), (-κ₀ * (κ σ - κ₀ * c t₀ σ)) * δc_rel σ * h σ) +
      ∫ σ in 0..(2 * π), (α * fieldChemPotential ε h (c t₀) σ) * δc_rel σ * h σ := by
    calc (∫ σ in 0..(2 * π), chemPotential α ε κ₀ h κ (c t₀) σ * δc_rel σ * h σ)
        = ∫ σ in 0..(2 * π), ((-κ₀ * (κ σ - κ₀ * c t₀ σ)) * δc_rel σ * h σ +
            (α * fieldChemPotential ε h (c t₀) σ) * δc_rel σ * h σ) := by
          refine intervalIntegral.integral_congr fun σ _ ↦ ?_
          rw [chemPotential_mul_eq]
      _ = _ := integral_add_cont hcb_r hcf_r
  rw [h1, h2]
  ring

/-- Pure-advection specialization ($\delta c_{\mathrm{rel}} = 0$) of `hasDerivAt_ndTotalEnergy`. -/
theorem hasDerivAt_ndTotalEnergy_advection {U : Set ℝ} (C : EvolvingPlanarCurve U) (α β ε κ₀ : ℝ)
    {h₀ : ℝ → ℝ} {c : ℝ → ℝ → ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    (hh₀ : ContDiff ℝ 1 h₀) (hc : ContDiffOn ℝ 2 (uncurry c) (U ×ˢ univ))
    (hκ_s : ContDiff ℝ 2 (C.curvature t₀)) (hc_s : ContDiff ℝ 3 (c t₀))
    (hper_h₀ : h₀.Periodic (2 * π)) (hper_h : (C.stretch t₀).Periodic (2 * π))
    (hper_κ : (C.curvature t₀).Periodic (2 * π)) (hper_c : (c t₀).Periodic (2 * π))
    (hper_vt : (C.velT t₀).Periodic (2 * π)) (hper_vn : (C.velN t₀).Periodic (2 * π))
    (hc_t : ∀ σ, deriv (fun t ↦ c t σ) t₀ =
      -c t₀ σ * (arcDeriv (C.stretch t₀) (C.velT t₀) σ - C.curvature t₀ σ * C.velN t₀ σ)) :
    HasDerivAt (fun t ↦ ndTotalEnergy α β ε κ₀ h₀ (C.stretch t) (C.curvature t) (c t))
      (∫ σ in 0..(2 * π), (totalForceT α β ε κ₀ h₀ (C.stretch t₀) (C.curvature t₀) (c t₀) σ *
        C.velT t₀ σ + totalForceN α β ε κ₀ h₀ (C.stretch t₀) (C.curvature t₀) (c t₀) σ *
          C.velN t₀ σ) * C.stretch t₀ σ) t₀ := by
  simpa using hasDerivAt_ndTotalEnergy C α β ε κ₀ ht₀ hh₀ hc hκ_s hc_s hper_h₀ hper_h hper_κ
    hper_c hper_vt hper_vn (δc_rel := fun _ ↦ 0) (fun _ ↦ rfl) (fun σ ↦ by rw [hc_t σ, add_zero])

end Papers.arxiv_2602_22977
