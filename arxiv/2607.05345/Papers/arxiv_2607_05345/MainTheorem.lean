module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Pedrotti, Justin Salez, "The
   local product condition implies cutoff", arXiv:2607.05345, https://arxiv.org/abs/2607.05345.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05345.CurvatureAndSubcommutation
public import Papers.arxiv_2607_05345.ExponentialDecay
public import Papers.arxiv_2607_05345.HypercubeAsymptotics

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Main Cutoff Theorem, Curvature Corollaries, and Hypercube Cutoff (`arXiv:2607.05345v1`)

This module completes the formalization of Francesco Pedrotti and Justin Salez, *The local product
condition implies cutoff* (`arXiv:2607.05345v1`), establishing:
- **Theorem 1**: the universal mixing
  window bound $\mathrm{w}_{\mathrm{mix}}(\varepsilon) \le \frac{3}{2\gamma_\star}
  \log(1/\varepsilon)$ for $0 < \varepsilon \le 1/2$, invariance of the local product condition
  across $\varepsilon \in (0, 1)$, and the cutoff implication
  $\gamma_{\star, n} \times \mathrm{t}_{\mathrm{mix}, n}(\varepsilon) \to \infty \implies
  \mathrm{t}_{\mathrm{mix}, n}(1 - \varepsilon) / \mathrm{t}_{\mathrm{mix}, n}(\varepsilon) \to 1$.
- **Remark 2**: refinement replacing $\gamma_\star$ with the window-restricted local Poincaré
  constant $\gamma_\varepsilon = \gamma \wedge
  \inf_{t \in [\mathrm{t}_{\mathrm{mix}}(1-\varepsilon), \mathrm{t}_{\mathrm{mix}}(\varepsilon)]}
  \gamma(\mu_t)$.
- **Corollary 1 & Remark 1**:
  the Bakry–Émery curvature lower bound $\gamma_\star \ge \kappa$, the curvature mixing-window
  estimate $\mathrm{w}_{\mathrm{mix}}(\varepsilon) \le \frac{3}{2\kappa}\log(1/\varepsilon)$ for
  $\kappa > 0$, and its relaxed exponential sub-commutation extension $\psi(t) \le C e^{-2\kappa t}
  \implies \gamma_\star \ge \kappa / C$.
- **Remark 3**: uniform worst-case initialization mixing window bound
  $\mathrm{w}_{\mathrm{mix}}^{(\star)}(\varepsilon) \le \frac{3}{2\kappa}\log(1/\varepsilon)$ on
  finite state spaces.
- **Example 1**: full assembly of the local product condition and cutoff for
  the continuous-time random walk on $\{0, 1\}^n$.

## Main declarations

* `Papers.arxiv_2607_05345.localPoincareConst_le_poincareConst_invariant`: stationary Poincaré
  upper bound $\gamma_\star \le \gamma(\pi)$ under total-variation ergodicity.
* `Papers.arxiv_2607_05345.ennreal_mixingWindow_le`,
  `Papers.arxiv_2607_05345.mixingWindow_le`: Theorem 1 mixing window bound.
* `Papers.arxiv_2607_05345.tendsto_localPoincareConst_mul_mixingTime_of_exists`,
  `hasMixingTimeCutoff_of_hasLocalProductCondition`: Theorem 1 equivalence across $\varepsilon
  \in (0, 1)$ and cutoff implication.
* `Papers.arxiv_2607_05345.localPoincareConst_le_restrictedPoincareConst`,
  `Papers.arxiv_2607_05345.mixingWindow_le_restricted`: Remark 2 window bound with
  `restrictedPoincareConst`.
* `Papers.arxiv_2607_05345.ennreal_le_localPoincareConst_of_hasCurvatureBound`,
  `Papers.arxiv_2607_05345.bakryEmeryCurvature_le_toEReal_localPoincareConst`,
  `Papers.arxiv_2607_05345.mixingWindow_le_of_hasCurvatureBound`,
  `Papers.arxiv_2607_05345.mixingWindow_le_of_bakryEmeryCurvature`: Corollary 1.
* `Papers.arxiv_2607_05345.ennreal_div_le_localPoincareConst_of_subCommConst_le_mul_exp`,
  `Papers.arxiv_2607_05345.mixingWindow_le_of_subCommConst_le_mul_exp`: Remark 1.
* `Papers.arxiv_2607_05345.worstCaseMixingWindow_le_of_hasCurvatureBound`,
  `Papers.arxiv_2607_05345.worstCaseMixingWindow_le_of_bakryEmeryCurvature`: Remark 3.
* `Papers.arxiv_2607_05345.mixingWindow_hypercube_dirac_le`,
  `Papers.arxiv_2607_05345.hasLocalProductCondition_hypercube_dirac`,
  `Papers.arxiv_2607_05345.hasMixingTimeCutoff_hypercube_dirac`: Example 1
  cutoff conclusion.

## Source correspondence

* Section 2, Theorem 1, Corollary 1, Remarks 1–3, Example 1, and Section 3 (Proof of Theorem 1)
  of `main.tex` (`arXiv:2607.05345v1`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology ProbabilityTheory

namespace Papers.arxiv_2607_05345

section WindowHelpers

variable {X : Type*} [MeasurableSpace X]

private lemma localPoincareConst_comp_ge {P : ℝ → Kernel X X} {L : (X → ℝ) → X → ℝ}
    {π : Measure X} {A : Subalgebra ℝ (X → ℝ)} (h : IsGeneratorAlgebra P L π A)
    (μ₀ : Measure X) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    localPoincareConst P L A μ₀ ≤ localPoincareConst P L A ((P t₀) ∘ₘ μ₀) := by
  refine le_localPoincareConst_iff.mpr fun s hs ↦ ?_
  have hts : 0 < t₀ + s := add_pos_of_nonneg_of_pos ht₀ hs
  have hcomp : (P s) ∘ₘ ((P t₀) ∘ₘ μ₀) = (P (t₀ + s)) ∘ₘ μ₀ := by
    rw [Measure.comp_assoc, ← h.isMarkovSemigroup.add_eq_comp ht₀ hs.le]
  rw [hcomp]
  exact localPoincareConst_le_poincareConst P L A μ₀ hts

private lemma probTvDist_comp_le_of_mixingTime_lt {P : ℝ → Kernel X X} {L : (X → ℝ) → X → ℝ}
    {π : Measure X} {A : Subalgebra ℝ (X → ℝ)} (h : IsGeneratorAlgebra P L π A)
    {μ₀ : Measure X} [IsProbabilityMeasure μ₀]
    (htend : Tendsto (fun t ↦ probTvDist ((P t) ∘ₘ μ₀) π) atTop (𝓝 0))
    {η t₀ : ℝ} (hη : 0 < η) (ht₀ : mixingTime P π μ₀ η < t₀) :
    probTvDist ((P t₀) ∘ₘ μ₀) π ≤ η := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  obtain ⟨T, hT0, hT_lt⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (htend.eventually (Iio_mem_nhds hη))).exists
  have hne : {t : ℝ | 0 ≤ t ∧ probTvDist ((P t) ∘ₘ μ₀) π ≤ η}.Nonempty := ⟨T, hT0, hT_lt.le⟩
  obtain ⟨s, hs, hs_lt⟩ := exists_lt_of_csInf_lt hne ht₀
  have hanti := antitoneOn_probTvDist_semigroup h.isMarkovSemigroup
    (fun t ht ↦ h.invariant ht) μ₀
  exact (hanti hs.1 (hs.1.trans hs_lt.le) hs_lt.le).trans hs.2

private lemma probTvDist_comp_add_le_of_two_bounds {P : ℝ → Kernel X X} {L : (X → ℝ) → X → ℝ}
    {π : Measure X} {A : Subalgebra ℝ (X → ℝ)} (h : IsGeneratorAlgebra P L π A)
    {μ₀ : Measure X} [IsProbabilityMeasure μ₀] (hμ_ac : ∀ t > 0, (P t) ∘ₘ μ₀ ≪ π)
    {ε : ℝ} (hε0 : 0 < ε) {t₀ u : ℝ} (ht₀ : 0 < t₀) (hu : 0 < u)
    (htv₀ : probTvDist ((P t₀) ∘ₘ μ₀) π ≤ 1 - ε) {c : ℝ≥0∞}
    (hc_pi : c * ENNReal.ofReal u ≤
      ∫⁻ s in Set.Ioc (0 : ℝ) u, poincareConst L A ((P s) ∘ₘ π))
    (hc_mu : c * ENNReal.ofReal u ≤
      ∫⁻ s in Set.Ioc (0 : ℝ) u, poincareConst L A ((P s) ∘ₘ ((P t₀) ∘ₘ μ₀)))
    (hc_case : c = ⊤ ∨ (0 < c ∧ c ≠ ⊤ ∧ (3 / 2 : ℝ) * Real.log (1 / ε) ≤ c.toReal * u)) :
    probTvDist ((P (t₀ + u)) ∘ₘ μ₀) π ≤ ε := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  have : IsMarkovKernel (P t₀) := h.isMarkovSemigroup.isMarkovKernel ht₀.le
  have : IsMarkovKernel (P u) := h.isMarkovSemigroup.isMarkovKernel hu.le
  let μt₀ : Measure X := (P t₀) ∘ₘ μ₀
  let ν : Measure X := interpMeasure μt₀ π
  have htv_lt : probTvDist μt₀ π < 1 := by linarith
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_interpMeasure htv_lt
  have hν_mu : ν ≪ μt₀ := absolutelyContinuous_interpMeasure_left μt₀ π
  have hν_pi : ν ≪ π := absolutelyContinuous_interpMeasure_right μt₀ π
  have hμt₀_pi : μt₀ ≪ π := hμ_ac t₀ ht₀
  have hmax_χ := max_chiSqDiv_interpMeasure_le hε0 htv₀
  have hχ_pi : InformationTheory.chiSqDiv ν π ≤ ENNReal.ofReal (1 / ε) :=
    (le_max_left _ _).trans hmax_χ
  have hχ_mu : InformationTheory.chiSqDiv ν μt₀ ≤ ENNReal.ofReal (1 / ε) :=
    (le_max_right _ _).trans hmax_χ
  have hcomp_mu : (P (t₀ + u)) ∘ₘ μ₀ = (P u) ∘ₘ μt₀ := by
    rw [h.isMarkovSemigroup.add_eq_comp ht₀.le hu.le, Measure.comp_assoc]
  have hcomp_pi : (P u) ∘ₘ π = π := (h.invariant hu.le).def
  have hdecay : ∀ {μ : Measure X} [IsProbabilityMeasure μ], ν ≪ μ → μ ≪ π →
      (c * ENNReal.ofReal u ≤ ∫⁻ s in Set.Ioc (0 : ℝ) u, poincareConst L A ((P s) ∘ₘ μ)) →
      InformationTheory.chiSqDiv ν μ ≤ ENNReal.ofReal (1 / ε) →
      probTvDist ((P u) ∘ₘ ν) ((P u) ∘ₘ μ) ≤ ε / 2 := by
    intro μ _ hνμ hμπ hc_bound hχ_bound
    have hstep := h.chiSqDiv_comp_le_mul_exp_lintegral_poincareConst hνμ hμπ hu.le
    dsimp only at hstep
    rcases hc_case with rfl | ⟨_, _, hcu⟩
    · have htop : (⊤ : ℝ≥0∞) * ENNReal.ofReal u = ⊤ :=
        ENNReal.top_mul (ENNReal.ofReal_pos.mpr hu).ne'
      rw [htop, top_le_iff] at hc_bound
      simp only [hc_bound, ↓reduceIte, mul_zero, nonpos_iff_eq_zero] at hstep
      have htv0 := probTvDist_le_half_sqrt_toReal_chiSqDiv (hstep ▸ ENNReal.zero_ne_top)
      rw [hstep, ENNReal.toReal_zero, Real.sqrt_zero, mul_zero] at htv0
      exact htv0.trans (by linarith)
    · have hchi_le : InformationTheory.chiSqDiv ((P u) ∘ₘ ν) ((P u) ∘ₘ μ) ≤
          ENNReal.ofReal (ε ^ 2) := by
        split_ifs at hstep with hI
        · rw [mul_zero] at hstep; exact hstep.trans zero_le
        · have htr := ENNReal.toReal_mono hI hc_bound
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hu.le] at htr
          have hexp_arg : -2 *
              (∫⁻ s in Set.Ioc (0 : ℝ) u, poincareConst L A ((P s) ∘ₘ μ)).toReal ≤
              -3 * Real.log (1 / ε) := by linarith
          have hlog_inv : Real.log (1 / ε) = -Real.log ε := by
            rw [one_div, Real.log_inv]
          have hexp_eq : Real.exp (-3 * Real.log (1 / ε)) = ε ^ 3 := by
            rw [hlog_inv, show -3 * -Real.log ε = (3 : ℕ) * Real.log ε by norm_num,
              ← Real.log_pow, Real.exp_log (pow_pos hε0 3)]
          have hprod_eq : (1 / ε) * Real.exp (-3 * Real.log (1 / ε)) = ε ^ 2 := by
            rw [hexp_eq]; field_simp [hε0.ne']
          calc InformationTheory.chiSqDiv ((P u) ∘ₘ ν) ((P u) ∘ₘ μ)
              ≤ InformationTheory.chiSqDiv ν μ *
                  ENNReal.ofReal (Real.exp (-2 *
                    (∫⁻ s in Set.Ioc (0 : ℝ) u, poincareConst L A ((P s) ∘ₘ μ)).toReal)) :=
                hstep
            _ ≤ ENNReal.ofReal (1 / ε) * ENNReal.ofReal (Real.exp (-3 * Real.log (1 / ε))) :=
                mul_le_mul' hχ_bound (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexp_arg))
            _ = ENNReal.ofReal ((1 / ε) * Real.exp (-3 * Real.log (1 / ε))) :=
                (ENNReal.ofReal_mul (by positivity)).symm
            _ = ENNReal.ofReal (ε ^ 2) := by rw [hprod_eq]
      have htv_le := probTvDist_le_half_sqrt_toReal_chiSqDiv
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hchi_le)
      have hsqrt_le : √((InformationTheory.chiSqDiv ((P u) ∘ₘ ν) ((P u) ∘ₘ μ)).toReal) ≤ ε := by
        have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hchi_le
        rw [ENNReal.toReal_ofReal (sq_nonneg ε)] at htr
        exact (Real.sqrt_le_sqrt htr).trans_eq (Real.sqrt_sq hε0.le)
      linarith
  have hd1 := hdecay hν_mu hμt₀_pi hc_mu hχ_mu
  have hd2 := hdecay hν_pi Measure.AbsolutelyContinuous.rfl hc_pi hχ_pi
  rw [hcomp_mu, ← hcomp_pi]
  calc probTvDist ((P u) ∘ₘ μt₀) ((P u) ∘ₘ π)
      ≤ probTvDist ((P u) ∘ₘ μt₀) ((P u) ∘ₘ ν) + probTvDist ((P u) ∘ₘ ν) ((P u) ∘ₘ π) :=
        probTvDist_triangle _ _ _
    _ = probTvDist ((P u) ∘ₘ ν) ((P u) ∘ₘ μt₀) + probTvDist ((P u) ∘ₘ ν) ((P u) ∘ₘ π) := by
        rw [probTvDist_def, tvDist_comm, ← probTvDist_def]
    _ ≤ ε / 2 + ε / 2 := add_le_add hd1 hd2
    _ = ε := add_halves ε

private lemma le_lintegral_poincareConst_invariant {P : ℝ → Kernel X X} {L : (X → ℝ) → X → ℝ}
    {π : Measure X} {A : Subalgebra ℝ (X → ℝ)} (h : IsGeneratorAlgebra P L π A)
    {c : ℝ≥0∞} (hc : c ≤ poincareConst L A π) (u : ℝ) :
    c * ENNReal.ofReal u ≤ ∫⁻ s in Set.Ioc (0 : ℝ) u, poincareConst L A ((P s) ∘ₘ π) := by
  have hconst : ∫⁻ _ in Set.Ioc (0 : ℝ) u, c = c * ENNReal.ofReal u := by
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  rw [← hconst]
  refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
  rw [(h.invariant hs.1.le).def]
  exact hc

private lemma le_lintegral_poincareConst_comp {P : ℝ → Kernel X X} {L : (X → ℝ) → X → ℝ}
    {π : Measure X} {A : Subalgebra ℝ (X → ℝ)} (h : IsGeneratorAlgebra P L π A)
    (μ₀ : Measure X) {t₀ u : ℝ} (ht₀ : 0 ≤ t₀) {c : ℝ≥0∞}
    (hc : ∀ s ∈ Set.Ioc (0 : ℝ) u, c ≤ poincareConst L A ((P (t₀ + s)) ∘ₘ μ₀)) :
    c * ENNReal.ofReal u ≤
      ∫⁻ s in Set.Ioc (0 : ℝ) u, poincareConst L A ((P s) ∘ₘ ((P t₀) ∘ₘ μ₀)) := by
  have hconst : ∫⁻ _ in Set.Ioc (0 : ℝ) u, c = c * ENNReal.ofReal u := by
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  rw [← hconst]
  refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
  have hcomp : (P s) ∘ₘ ((P t₀) ∘ₘ μ₀) = (P (t₀ + s)) ∘ₘ μ₀ := by
    rw [Measure.comp_assoc, ← h.isMarkovSemigroup.add_eq_comp ht₀ hs.1.le]
  rw [hcomp]
  exact hc s hs

end WindowHelpers

/-! ### 1. Theorem 1: Universal Mixing-Window Bound and Cutoff from the Local Product Condition -/

section MainTheorem

variable {X : Type*} [MeasurableSpace X]

/-- Stationary Poincaré upper bound $\gamma_\star \le \gamma(\pi)$ under total-variation
ergodicity (`main.tex` line 215). -/
theorem localPoincareConst_le_poincareConst_invariant {P : ℝ → Kernel X X}
    {L : (X → ℝ) → X → ℝ} {π : Measure X} {A : Subalgebra ℝ (X → ℝ)}
    (h : IsGeneratorAlgebra P L π A) {μ₀ : Measure X} [IsProbabilityMeasure μ₀]
    (hμ_ac : ∀ t > 0, (P t) ∘ₘ μ₀ ≪ π)
    (htend : Tendsto (fun t ↦ probTvDist ((P t) ∘ₘ μ₀) π) atTop (𝓝 0)) :
    localPoincareConst P L A μ₀ ≤ poincareConst L A π := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  refine le_poincareConst_iff.mpr fun f hf ↦ ?_
  have hfm : Measurable f := h.measurable_of_mem hf
  have hΓm : Measurable (carreDuChamp L f) := h.measurable_carreDuChamp hf
  have hae_bd : ∀ g : X → ℝ, Measurable g → MemLp g ⊤ π →
      ∀ᵐ x ∂π, |g x| ≤ (eLpNorm g ⊤ π).toReal := fun g hgm hglp ↦ by
    rw [eLpNorm_exponent_top hgm.aestronglyMeasurable]
    have htop : eLpNormEssSup g π ≠ ⊤ := by
      have hlt := hglp.eLpNorm_lt_top
      rwa [eLpNorm_exponent_top hgm.aestronglyMeasurable, lt_top_iff_ne_top] at hlt
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := π)] with x hx
    simpa only [toReal_eNorm, Real.norm_eq_abs] using ENNReal.toReal_mono htop hx
  have hint_tend : ∀ g : X → ℝ, Measurable g → MemLp g ⊤ π →
      Tendsto (fun t ↦ ∫ x, g x ∂((P t) ∘ₘ μ₀)) atTop (𝓝 (∫ x, g x ∂π)) := fun g hgm hglp ↦ by
    let M : ℝ := (eLpNorm g ⊤ π).toReal
    have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
    have hbd_π : ∀ᵐ x ∂π, |g x| ≤ M := hae_bd g hgm hglp
    have htv : Tendsto (fun t ↦ 2 * M * probTvDist ((P t) ∘ₘ μ₀) π) atTop (𝓝 0) := by
      simpa only [mul_zero] using htend.const_mul (2 * M)
    have hdiff : Tendsto (fun t ↦ |∫ x, g x ∂((P t) ∘ₘ μ₀) - ∫ x, g x ∂π|) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htv
        (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have : IsMarkovKernel (P t) := h.isMarkovSemigroup.isMarkovKernel ht.le
      exact abs_integral_sub_integral_le_two_mul_probTvDist ((P t) ∘ₘ μ₀) π hgm hM0
        (hμ_ac t ht hbd_π) hbd_π
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hdiff)
  have hf_lp : MemLp f 2 π := h.memLp_two hf
  have hvar_tend : Tendsto (fun t ↦ variance f ((P t) ∘ₘ μ₀)) atTop (𝓝 (variance f π)) := by
    let Mf : ℝ := (eLpNorm f ⊤ π).toReal
    have hf2_top : MemLp (fun x ↦ f x ^ 2) ⊤ π :=
      memLp_top_of_bound (hfm.pow_const 2).aestronglyMeasurable (Mf ^ 2)
        ((hae_bd f hfm (h.memLp_top hf)).mono fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
    have hsub := (hint_tend (fun x ↦ f x ^ 2) (hfm.pow_const 2) hf2_top).sub
      ((hint_tend f hfm (h.memLp_top hf)).pow 2)
    simp_rw [← Pi.pow_apply] at hsub
    change Tendsto (fun t ↦ ((P t) ∘ₘ μ₀)[f ^ 2] - ((P t) ∘ₘ μ₀)[f] ^ 2) atTop
      (𝓝 (π[f ^ 2] - π[f] ^ 2)) at hsub
    rw [← variance_eq_sub hf_lp] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have : IsMarkovKernel (P t) := h.isMarkovSemigroup.isMarkovKernel ht.le
    have hlp_t : MemLp f 2 ((P t) ∘ₘ μ₀) :=
      (memLp_top_of_bound hfm.aestronglyMeasurable (eLpNorm f ⊤ π).toReal
        ((hμ_ac t ht).ae_le (hae_bd f hfm (h.memLp_top hf)))).mono_exponent le_top
    exact (variance_eq_sub hlp_t).symm
  have hΓ_tend : Tendsto
      (fun t ↦ ∫⁻ x, ENNReal.ofReal (carreDuChamp L f x) ∂((P t) ∘ₘ μ₀)) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (carreDuChamp L f x) ∂π)) := by
    have hreal := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (hint_tend (carreDuChamp L f) hΓm (h.memLp_top_carreDuChamp hf))
    rw [Function.comp_def, ofReal_integral_eq_lintegral_ofReal (h.integrable_carreDuChamp hf)
      (h.carreDuChamp_ae_nonneg hf)] at hreal
    refine hreal.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have : IsMarkovKernel (P t) := h.isMarkovSemigroup.isMarkovKernel ht.le
    have hΓ_int_t : Integrable (carreDuChamp L f) ((P t) ∘ₘ μ₀) :=
      (memLp_top_of_bound hΓm.aestronglyMeasurable (eLpNorm (carreDuChamp L f) ⊤ π).toReal
        ((hμ_ac t ht).ae_le (hae_bd _ hΓm (h.memLp_top_carreDuChamp hf)))).integrable le_top
    exact ofReal_integral_eq_lintegral_ofReal hΓ_int_t
      ((hμ_ac t ht).ae_le (h.carreDuChamp_ae_nonneg hf))
  have hineq : ∀ᶠ t in atTop,
      localPoincareConst P L A μ₀ * ENNReal.ofReal (variance f ((P t) ∘ₘ μ₀)) ≤
        ∫⁻ x, ENNReal.ofReal (carreDuChamp L f x) ∂((P t) ∘ₘ μ₀) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have : IsMarkovKernel (P t) := h.isMarkovSemigroup.isMarkovKernel ht.le
    have hlp_t : MemLp f 2 ((P t) ∘ₘ μ₀) :=
      (memLp_top_of_bound hfm.aestronglyMeasurable (eLpNorm f ⊤ π).toReal
        ((hμ_ac t ht).ae_le (hae_bd f hfm (h.memLp_top hf)))).mono_exponent le_top
    rw [ofReal_variance hlp_t]
    exact localPoincareConst_mul_evariance_le P L A μ₀ hf ht
  rw [← ofReal_variance hf_lp]
  rcases eq_top_or_lt_top (localPoincareConst P L A μ₀) with htop | hlt
  · rw [htop]
    rcases eq_or_lt_of_le (variance_nonneg f π) with hv0 | hv_pos
    · rw [← hv0, ENNReal.ofReal_zero, mul_zero]; exact zero_le
    · exfalso
      obtain ⟨t, ⟨ht0, ht_var⟩, ht_ineq⟩ :=
        (((eventually_gt_atTop (0 : ℝ)).and
          (hvar_tend.eventually (Ioi_mem_nhds (half_lt_self hv_pos)))).and hineq).exists
      have : IsMarkovKernel (P t) := h.isMarkovSemigroup.isMarkovKernel ht0.le
      have hpos : 0 < ENNReal.ofReal (variance f ((P t) ∘ₘ μ₀)) :=
        ENNReal.ofReal_pos.mpr (by linarith)
      rw [htop, ENNReal.top_mul hpos.ne'] at ht_ineq
      have hΓ_le_M : ∫⁻ x, ENNReal.ofReal (carreDuChamp L f x) ∂((P t) ∘ₘ μ₀) ≤
          ENNReal.ofReal (eLpNorm (carreDuChamp L f) ⊤ π).toReal := by
        have hae_M := (hμ_ac t ht0).ae_le (hae_bd _ hΓm (h.memLp_top_carreDuChamp hf))
        calc ∫⁻ x, ENNReal.ofReal (carreDuChamp L f x) ∂((P t) ∘ₘ μ₀)
            ≤ ∫⁻ _, ENNReal.ofReal (eLpNorm (carreDuChamp L f) ⊤ π).toReal ∂((P t) ∘ₘ μ₀) :=
              lintegral_mono_ae (Filter.Eventually.mono hae_M fun x hx ↦
                ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hx))
          _ = ENNReal.ofReal (eLpNorm (carreDuChamp L f) ⊤ π).toReal := by
              rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.ofReal_ne_top (top_unique (ht_ineq.trans hΓ_le_M))
  · have hlim_lhs : Tendsto
        (fun t ↦ localPoincareConst P L A μ₀ * ENNReal.ofReal (variance f ((P t) ∘ₘ μ₀)))
        atTop (𝓝 (localPoincareConst P L A μ₀ * ENNReal.ofReal (variance f π))) :=
      ENNReal.Tendsto.const_mul (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hvar_tend)
        (Or.inr hlt.ne)
    exact le_of_tendsto_of_tendsto hlim_lhs hΓ_tend hineq

/-- **Theorem 1** in `ℝ≥0∞`: for any $0 < \varepsilon
\le 1/2$, the mixing window satisfies
$\mathrm{w}_{\mathrm{mix}}(\varepsilon) \le \frac{3}{2\gamma_\star}\log\frac{1}{\varepsilon}$
without requiring positivity or finiteness of $\gamma_\star$. -/
theorem ennreal_mixingWindow_le {P : ℝ → Kernel X X} {L : (X → ℝ) → X → ℝ}
    {π : Measure X} {A : Subalgebra ℝ (X → ℝ)} (h : IsGeneratorAlgebra P L π A)
    {μ₀ : Measure X} [IsProbabilityMeasure μ₀] (hμ_ac : ∀ t > 0, (P t) ∘ₘ μ₀ ≪ π)
    (htend : Tendsto (fun t ↦ probTvDist ((P t) ∘ₘ μ₀) π) atTop (𝓝 0))
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (1 / 2)) :
    ENNReal.ofReal (mixingWindow P π μ₀ ε) ≤
      ENNReal.ofReal ((3 / 2 : ℝ) * Real.log (1 / ε)) / localPoincareConst P L A μ₀ := by
  have hγ_le : localPoincareConst P L A μ₀ ≤ poincareConst L A π :=
    localPoincareConst_le_poincareConst_invariant h hμ_ac htend
  set γ_star : ℝ≥0∞ := localPoincareConst P L A μ₀
  rcases eq_or_lt_of_le hε.2 with rfl | hε_lt
  · rw [mixingWindow_def]
    have h0 : mixingTime P π μ₀ (1 / 2) - mixingTime P π μ₀ (1 - 1 / 2) = 0 := by norm_num
    rw [h0, ENNReal.ofReal_zero]; exact zero_le
  · have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 := by linarith
    have h1ε : 0 < 1 - ε := by linarith
    rcases eq_zero_or_pos γ_star with hγ0 | hγ_pos
    · rw [hγ0, ENNReal.div_zero (ENNReal.ofReal_pos.mpr
        (mul_pos (by norm_num) (Real.log_pos ((one_lt_div hε0).mpr hε1)))).ne']
      exact le_top
    · have hstep_u : ∀ u : ℝ, 0 < u →
          (γ_star = ⊤ ∨ (0 < γ_star ∧ γ_star ≠ ⊤ ∧
            (3 / 2 : ℝ) * Real.log (1 / ε) ≤ γ_star.toReal * u)) →
          mixingWindow P π μ₀ ε ≤ u := fun u hu hcase ↦ by
        rw [mixingWindow_def, sub_le_iff_le_add]
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        let h_shift : ℝ := δ / 2
        have hh_pos : 0 < h_shift := half_pos hδ
        let t₀ : ℝ := mixingTime P π μ₀ (1 - ε) + h_shift
        have ht₀_pos : 0 < t₀ := add_pos_of_nonneg_of_pos (mixingTime_nonneg _ _ _ _) hh_pos
        have htv₀ : probTvDist ((P t₀) ∘ₘ μ₀) π ≤ 1 - ε :=
          probTvDist_comp_le_of_mixingTime_lt h htend h1ε (by dsimp [t₀]; linarith)
        have htv_end : probTvDist ((P (t₀ + u)) ∘ₘ μ₀) π ≤ ε :=
          probTvDist_comp_add_le_of_two_bounds h hμ_ac hε0 ht₀_pos hu htv₀
            (le_lintegral_poincareConst_invariant h hγ_le u)
            (le_lintegral_poincareConst_comp h μ₀ ht₀_pos.le fun s hs ↦
              localPoincareConst_le_poincareConst P L A μ₀ (add_pos ht₀_pos hs.1))
            hcase
        have htmix_le := mixingTime_le_of_probTvDist_le (add_pos ht₀_pos hu).le htv_end
        dsimp [t₀, h_shift] at htmix_le
        linarith
      rcases eq_top_or_lt_top γ_star with hγ_top | hγ_lt_top
      · rw [hγ_top, ENNReal.div_top, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
        refine le_of_forall_pos_le_add fun u hu ↦ ?_
        rw [zero_add]
        exact hstep_u u hu (Or.inl hγ_top)
      · have hγ_ne_top : γ_star ≠ ⊤ := hγ_lt_top.ne
        have hγ_real_pos : 0 < γ_star.toReal := ENNReal.toReal_pos hγ_pos.ne' hγ_ne_top
        have hlog_pos : 0 < Real.log (1 / ε) :=
          Real.log_pos ((one_lt_div hε0).mpr hε1)
        let u : ℝ := ((3 / 2 : ℝ) / γ_star.toReal) * Real.log (1 / ε)
        have hu_pos : 0 < u := mul_pos (div_pos (by norm_num) hγ_real_pos) hlog_pos
        have hcu : (3 / 2 : ℝ) * Real.log (1 / ε) ≤ γ_star.toReal * u := by
          dsimp [u]; field_simp [hγ_real_pos.ne']; exact le_rfl
        have hwin_le : mixingWindow P π μ₀ ε ≤ u :=
          hstep_u u hu_pos (Or.inr ⟨hγ_pos, hγ_ne_top, hcu⟩)
        have hrhs_eq : ENNReal.ofReal ((3 / 2 : ℝ) * Real.log (1 / ε)) / γ_star =
            ENNReal.ofReal u := by
          rw [← ENNReal.ofReal_toReal hγ_ne_top,
            ← ENNReal.ofReal_div_of_pos hγ_real_pos]
          congr 1; dsimp [u]; ring
        rw [hrhs_eq]
        exact ENNReal.ofReal_le_ofReal hwin_le

/-- **Theorem 1** in real-valued form: for any
$0 < \varepsilon \le 1/2$ and $\gamma_\star > 0$,
$\mathrm{w}_{\mathrm{mix}}(\varepsilon) \le \frac{3}{2\gamma_\star}\log\frac{1}{\varepsilon}$. -/
theorem mixingWindow_le {P : ℝ → Kernel X X} {L : (X → ℝ) → X → ℝ}
    {π : Measure X} {A : Subalgebra ℝ (X → ℝ)} (h : IsGeneratorAlgebra P L π A)
    {μ₀ : Measure X} [IsProbabilityMeasure μ₀] (hμ_ac : ∀ t > 0, (P t) ∘ₘ μ₀ ≪ π)
    (htend : Tendsto (fun t ↦ probTvDist ((P t) ∘ₘ μ₀) π) atTop (𝓝 0))
    (hγ_pos : 0 < localPoincareConst P L A μ₀)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (1 / 2)) :
    mixingWindow P π μ₀ ε ≤
      ((3 / 2 : ℝ) / (localPoincareConst P L A μ₀).toReal) * Real.log (1 / ε) := by
  have henn := ennreal_mixingWindow_le h hμ_ac htend hε
  rcases eq_top_or_lt_top (localPoincareConst P L A μ₀) with htop | hlt
  · rw [htop, ENNReal.div_top, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at henn
    rw [htop, ENNReal.toReal_top, div_zero, zero_mul]
    exact henn
  · have hγ_real_pos : 0 < (localPoincareConst P L A μ₀).toReal :=
      ENNReal.toReal_pos hγ_pos.ne' hlt.ne
    have hlog_nn : 0 ≤ Real.log (1 / ε) :=
      Real.log_nonneg ((one_le_div hε.1).mpr (by linarith [hε.2]))
    have hrhs_nn : 0 ≤ ((3 / 2 : ℝ) / (localPoincareConst P L A μ₀).toReal) * Real.log (1 / ε) :=
      mul_nonneg (div_nonneg (by norm_num) hγ_real_pos.le) hlog_nn
    have hrhs_eq : ENNReal.ofReal ((3 / 2 : ℝ) * Real.log (1 / ε)) /
        localPoincareConst P L A μ₀ =
        ENNReal.ofReal (((3 / 2 : ℝ) / (localPoincareConst P L A μ₀).toReal) *
          Real.log (1 / ε)) := by
      rw [← ENNReal.ofReal_toReal hlt.ne, ← ENNReal.ofReal_div_of_pos hγ_real_pos]
      congr 1
      simp only [ENNReal.ofReal_toReal hlt.ne]
      ring
    rw [hrhs_eq] at henn
    exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp henn

end MainTheorem

/-! ### 2. Theorem 1 Cutoff Consequence and Invariance Across $\varepsilon \in (0, 1)$ -/

section CutoffFromLocalProduct

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]

private lemma tendsto_mixingTime_ratio_small {P : ∀ n, ℝ → Kernel (X n) (X n)}
    {L : ∀ n, (X n → ℝ) → X n → ℝ} {π : ∀ n, Measure (X n)}
    {A : ∀ n, Subalgebra ℝ (X n → ℝ)} {μ₀ : ∀ n, Measure (X n)}
    (h : ∀ n, IsGeneratorAlgebra (P n) (L n) (π n) (A n))
    (hμ : ∀ n, IsProbabilityMeasure (μ₀ n))
    (hμ_ac : ∀ n, ∀ t > 0, (P n t) ∘ₘ μ₀ n ≪ π n)
    (htend : ∀ n, Tendsto (fun t ↦ probTvDist ((P n t) ∘ₘ μ₀ n) (π n)) atTop (𝓝 0))
    {ε₀ δ : ℝ} (hε₀ : ε₀ ∈ Ioo (0 : ℝ) 1)
    (hlpc : Tendsto (fun n ↦ localPoincareConst (P n) (L n) (A n) (μ₀ n) *
      ENNReal.ofReal (mixingTime (P n) (π n) (μ₀ n) ε₀)) atTop (𝓝 ⊤))
    (hδ0 : 0 < δ) (hδ_le : δ ≤ min ε₀ (1 - ε₀)) :
    Tendsto (fun n ↦ mixingTime (P n) (π n) (μ₀ n) (1 - δ) /
      mixingTime (P n) (π n) (μ₀ n) δ) atTop (𝓝 1) := by
  have hδ_half : δ ≤ 1 / 2 := by
    have h1 := min_le_left ε₀ (1 - ε₀)
    have h2 := min_le_right ε₀ (1 - ε₀)
    linarith
  have hlog_nn : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hprod_pos : ∀ᶠ n in atTop,
      0 < localPoincareConst (P n) (L n) (A n) (μ₀ n) *
        ENNReal.ofReal (mixingTime (P n) (π n) (μ₀ n) ε₀) :=
    hlpc.eventually (Ioi_mem_nhds ENNReal.zero_lt_top)
  have hbound_ev : ∀ᶠ n in atTop,
      ENNReal.ofReal (1 - mixingTime (P n) (π n) (μ₀ n) (1 - δ) /
        mixingTime (P n) (π n) (μ₀ n) δ) ≤
      ENNReal.ofReal ((3 / 2 : ℝ) * Real.log (1 / δ)) /
        (localPoincareConst (P n) (L n) (A n) (μ₀ n) *
          ENNReal.ofReal (mixingTime (P n) (π n) (μ₀ n) ε₀)) := by
    filter_upwards [hprod_pos] with n hpos
    have : IsProbabilityMeasure (μ₀ n) := hμ n
    have hγ_pos : 0 < localPoincareConst (P n) (L n) (A n) (μ₀ n) :=
      pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hpos
    have htm_ε₀_pos : 0 < mixingTime (P n) (π n) (μ₀ n) ε₀ := by
      by_contra hle; push Not at hle
      have h0 : ENNReal.ofReal (mixingTime (P n) (π n) (μ₀ n) ε₀) = 0 :=
        ENNReal.ofReal_of_nonpos hle
      simp [h0] at hpos
    have hanti := mixingTime_antitone_on (htend n)
    have htm_ge : mixingTime (P n) (π n) (μ₀ n) ε₀ ≤ mixingTime (P n) (π n) (μ₀ n) δ :=
      hanti hδ0 hε₀.1 (hδ_le.trans (min_le_left _ _))
    have htm_δ_pos : 0 < mixingTime (P n) (π n) (μ₀ n) δ := htm_ε₀_pos.trans_le htm_ge
    have hwin := ennreal_mixingWindow_le (h n) (hμ_ac n) (htend n) ⟨hδ0, hδ_half⟩
    have hdiff_eq : 1 - mixingTime (P n) (π n) (μ₀ n) (1 - δ) /
        mixingTime (P n) (π n) (μ₀ n) δ =
        mixingWindow (P n) (π n) (μ₀ n) δ / mixingTime (P n) (π n) (μ₀ n) δ := by
      rw [mixingWindow_def]; field_simp [htm_δ_pos.ne']
    rw [hdiff_eq, ENNReal.ofReal_div_of_pos htm_δ_pos]
    calc ENNReal.ofReal (mixingWindow (P n) (π n) (μ₀ n) δ) /
          ENNReal.ofReal (mixingTime (P n) (π n) (μ₀ n) δ)
        ≤ (ENNReal.ofReal ((3 / 2 : ℝ) * Real.log (1 / δ)) /
            localPoincareConst (P n) (L n) (A n) (μ₀ n)) /
          ENNReal.ofReal (mixingTime (P n) (π n) (μ₀ n) δ) :=
          ENNReal.div_le_div_right hwin _
      _ = ENNReal.ofReal ((3 / 2 : ℝ) * Real.log (1 / δ)) /
          (localPoincareConst (P n) (L n) (A n) (μ₀ n) *
            ENNReal.ofReal (mixingTime (P n) (π n) (μ₀ n) δ)) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
            ← ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top)
              (Or.inr (ENNReal.ofReal_pos.mpr htm_δ_pos).ne'), ← div_eq_mul_inv]
      _ ≤ ENNReal.ofReal ((3 / 2 : ℝ) * Real.log (1 / δ)) /
          (localPoincareConst (P n) (L n) (A n) (μ₀ n) *
            ENNReal.ofReal (mixingTime (P n) (π n) (μ₀ n) ε₀)) :=
          ENNReal.div_le_div_left (mul_le_mul_of_nonneg_left
            (ENNReal.ofReal_le_ofReal htm_ge) zero_le) _
  have hrhs_tend : Tendsto (fun n ↦
      ENNReal.ofReal ((3 / 2 : ℝ) * Real.log (1 / δ)) /
        (localPoincareConst (P n) (L n) (A n) (μ₀ n) *
          ENNReal.ofReal (mixingTime (P n) (π n) (μ₀ n) ε₀))) atTop (𝓝 0) := by
    have hc := ENNReal.Tendsto.const_div (a := ENNReal.ofReal ((3 / 2 : ℝ) * Real.log (1 / δ)))
      hlpc (Or.inr ENNReal.ofReal_ne_top)
    rwa [ENNReal.div_top] at hc
  have henn_tend : Tendsto (fun n ↦
      ENNReal.ofReal (1 - mixingTime (P n) (π n) (μ₀ n) (1 - δ) /
        mixingTime (P n) (π n) (μ₀ n) δ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
      (Eventually.of_forall fun _ ↦ zero_le) hbound_ev
  have hreal_tend : Tendsto (fun n ↦
      1 - mixingTime (P n) (π n) (μ₀ n) (1 - δ) /
        mixingTime (P n) (π n) (μ₀ n) δ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp henn_tend) ?_ ?_
    · filter_upwards [hprod_pos] with n hpos
      have htm_ε₀_pos : 0 < mixingTime (P n) (π n) (μ₀ n) ε₀ := by
        by_contra hle; push Not at hle
        simp [ENNReal.ofReal_of_nonpos hle] at hpos
      have hanti := mixingTime_antitone_on (htend n)
      have htm_ge := hanti hδ0 hε₀.1 (hδ_le.trans (min_le_left _ _))
      have htm_δ_pos : 0 < mixingTime (P n) (π n) (μ₀ n) δ := htm_ε₀_pos.trans_le htm_ge
      have h1δ_le : mixingTime (P n) (π n) (μ₀ n) (1 - δ) ≤ mixingTime (P n) (π n) (μ₀ n) δ :=
        hanti hδ0 (sub_pos.mpr (by linarith [hδ_half])) (by linarith [hδ_half])
      rw [sub_nonneg]
      exact (div_le_one htm_δ_pos).mpr h1δ_le
    · refine Eventually.of_forall fun n ↦ ?_
      dsimp only [Function.comp_def]
      rw [ENNReal.toReal_ofReal']
      exact le_max_left _ 0
  have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub hreal_tend
  rw [sub_zero] at hsub
  exact hsub.congr fun n ↦ sub_sub_cancel 1 _

/-- **Theorem 1**: the local product condition
$\gamma_{\star, n} \times \mathrm{t}_{\mathrm{mix}, n}(\varepsilon) \to +\infty$ implies the
cutoff phenomenon $\mathrm{t}_{\mathrm{mix}, n}(1 - \varepsilon) /
\mathrm{t}_{\mathrm{mix}, n}(\varepsilon) \to 1$ for every $\varepsilon \in (0, 1)$. -/
theorem hasMixingTimeCutoff_of_hasLocalProductCondition {P : ∀ n, ℝ → Kernel (X n) (X n)}
    {L : ∀ n, (X n → ℝ) → X n → ℝ} {π : ∀ n, Measure (X n)}
    {A : ∀ n, Subalgebra ℝ (X n → ℝ)} {μ₀ : ∀ n, Measure (X n)}
    (h : ∀ n, IsGeneratorAlgebra (P n) (L n) (π n) (A n))
    (hμ : ∀ n, IsProbabilityMeasure (μ₀ n))
    (hμ_ac : ∀ n, ∀ t > 0, (P n t) ∘ₘ μ₀ n ≪ π n)
    (htend : ∀ n, Tendsto (fun t ↦ probTvDist ((P n t) ∘ₘ μ₀ n) (π n)) atTop (𝓝 0))
    (hlpc : HasLocalProductCondition P L π A μ₀) :
    HasMixingTimeCutoff P π μ₀ := by
  obtain ⟨ε₀, hε₀, hlpc₀⟩ := hlpc
  intro ε hε
  let δ : ℝ := min (min ε (1 - ε)) (min ε₀ (1 - ε₀)) / 2
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    have : 0 < min (min ε (1 - ε)) (min ε₀ (1 - ε₀)) :=
      lt_min (lt_min hε.1 (by linarith [hε.2])) (lt_min hε₀.1 (by linarith [hε₀.2]))
    linarith
  have hδ_le_ε : δ ≤ min ε (1 - ε) :=
    (half_le_self (le_min (le_min hε.1.le (by linarith [hε.2]))
      (le_min hε₀.1.le (by linarith [hε₀.2])))).trans (min_le_left _ _)
  have hδ_le_ε₀ : δ ≤ min ε₀ (1 - ε₀) :=
    (half_le_self (le_min (le_min hε.1.le (by linarith [hε.2]))
      (le_min hε₀.1.le (by linarith [hε₀.2])))).trans (min_le_right _ _)
  have hsmall := tendsto_mixingTime_ratio_small h hμ hμ_ac htend hε₀ hlpc₀ hδ_pos hδ_le_ε₀
  have hinv_small : Tendsto (fun n ↦ mixingTime (P n) (π n) (μ₀ n) δ /
      mixingTime (P n) (π n) (μ₀ n) (1 - δ)) atTop (𝓝 1) := by
    have hcomp := (tendsto_inv₀ one_ne_zero).comp hsmall
    rw [inv_one] at hcomp
    exact hcomp.congr fun n ↦ by simp [inv_div]
  have hprod_pos : ∀ᶠ n in atTop,
      0 < localPoincareConst (P n) (L n) (A n) (μ₀ n) *
        ENNReal.ofReal (mixingTime (P n) (π n) (μ₀ n) ε₀) :=
    hlpc₀.eventually (Ioi_mem_nhds ENNReal.zero_lt_top)
  have hratio_pos : ∀ᶠ n in atTop,
      0 < mixingTime (P n) (π n) (μ₀ n) (1 - δ) / mixingTime (P n) (π n) (μ₀ n) δ :=
    hsmall.eventually (Ioi_mem_nhds zero_lt_one)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsmall hinv_small ?_ ?_
  · filter_upwards [hprod_pos, hratio_pos] with n hpos hr_pos
    have htm_ε₀_pos : 0 < mixingTime (P n) (π n) (μ₀ n) ε₀ := by
      by_contra hle; push Not at hle
      simp [ENNReal.ofReal_of_nonpos hle] at hpos
    have hanti := mixingTime_antitone_on (htend n)
    have htm_δ_pos : 0 < mixingTime (P n) (π n) (μ₀ n) δ :=
      htm_ε₀_pos.trans_le (hanti hδ_pos hε₀.1 (hδ_le_ε₀.trans (min_le_left _ _)))
    have htm_1δ_pos : 0 < mixingTime (P n) (π n) (μ₀ n) (1 - δ) :=
      (div_pos_iff_of_pos_right htm_δ_pos).mp hr_pos
    have hδ_le_ε' : δ ≤ ε := hδ_le_ε.trans (min_le_left _ _)
    have hδ_le_1ε' : δ ≤ 1 - ε := hδ_le_ε.trans (min_le_right _ _)
    have h1δ_pos : 0 < 1 - δ := sub_pos.mpr (hδ_le_1ε'.trans_lt (sub_lt_self 1 hε.1))
    have h1 : mixingTime (P n) (π n) (μ₀ n) (1 - δ) ≤ mixingTime (P n) (π n) (μ₀ n) (1 - ε) :=
      hanti (sub_pos.mpr hε.2) h1δ_pos (sub_le_sub_left hδ_le_ε' 1)
    have h2 : mixingTime (P n) (π n) (μ₀ n) ε ≤ mixingTime (P n) (π n) (μ₀ n) δ :=
      hanti hδ_pos hε.1 hδ_le_ε'
    have htm_ε_pos : 0 < mixingTime (P n) (π n) (μ₀ n) ε :=
      htm_1δ_pos.trans_le (hanti hε.1 h1δ_pos (le_sub_comm.mp hδ_le_1ε'))
    exact div_le_div₀ (mixingTime_nonneg _ _ _ _) h1 htm_ε_pos h2
  · filter_upwards [hprod_pos, hratio_pos] with n hpos hr_pos
    have htm_ε₀_pos : 0 < mixingTime (P n) (π n) (μ₀ n) ε₀ := by
      by_contra hle; push Not at hle
      simp [ENNReal.ofReal_of_nonpos hle] at hpos
    have hanti := mixingTime_antitone_on (htend n)
    have htm_δ_pos : 0 < mixingTime (P n) (π n) (μ₀ n) δ :=
      htm_ε₀_pos.trans_le (hanti hδ_pos hε₀.1 (hδ_le_ε₀.trans (min_le_left _ _)))
    have htm_1δ_pos : 0 < mixingTime (P n) (π n) (μ₀ n) (1 - δ) :=
      (div_pos_iff_of_pos_right htm_δ_pos).mp hr_pos
    have hδ_le_ε' : δ ≤ ε := hδ_le_ε.trans (min_le_left _ _)
    have hδ_le_1ε' : δ ≤ 1 - ε := hδ_le_ε.trans (min_le_right _ _)
    have h1δ_pos : 0 < 1 - δ := sub_pos.mpr (hδ_le_1ε'.trans_lt (sub_lt_self 1 hε.1))
    have h1 : mixingTime (P n) (π n) (μ₀ n) (1 - ε) ≤ mixingTime (P n) (π n) (μ₀ n) δ :=
      hanti hδ_pos (sub_pos.mpr hε.2) hδ_le_1ε'
    have h2 : mixingTime (P n) (π n) (μ₀ n) (1 - δ) ≤ mixingTime (P n) (π n) (μ₀ n) ε :=
      hanti hε.1 h1δ_pos (le_sub_comm.mp hδ_le_1ε')
    exact div_le_div₀ (mixingTime_nonneg _ _ _ _) h1 htm_1δ_pos h2

/-- **Invariance of the local product condition across $\varepsilon \in (0, 1)$**
(`\label{def:LPC}`, "for some (hence every) $\varepsilon \in (0, 1)$"): if
$\gamma_{\star, n} \times \mathrm{t}_{\mathrm{mix}, n}(\varepsilon_0) \to \infty$ for some
$\varepsilon_0 \in (0, 1)$, then the same divergence holds for every $\varepsilon \in (0, 1)$. -/
theorem tendsto_localPoincareConst_mul_mixingTime_of_exists {P : ∀ n, ℝ → Kernel (X n) (X n)}
    {L : ∀ n, (X n → ℝ) → X n → ℝ} {π : ∀ n, Measure (X n)}
    {A : ∀ n, Subalgebra ℝ (X n → ℝ)} {μ₀ : ∀ n, Measure (X n)}
    (h : ∀ n, IsGeneratorAlgebra (P n) (L n) (π n) (A n))
    (hμ : ∀ n, IsProbabilityMeasure (μ₀ n))
    (hμ_ac : ∀ n, ∀ t > 0, (P n t) ∘ₘ μ₀ n ≪ π n)
    (htend : ∀ n, Tendsto (fun t ↦ probTvDist ((P n t) ∘ₘ μ₀ n) (π n)) atTop (𝓝 0))
    (hlpc : HasLocalProductCondition P L π A μ₀) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ localPoincareConst (P n) (L n) (A n) (μ₀ n) *
      ENNReal.ofReal (mixingTime (P n) (π n) (μ₀ n) ε)) atTop (𝓝 ⊤) := by
  have hcut := hasMixingTimeCutoff_of_hasLocalProductCondition h hμ hμ_ac htend hlpc
  obtain ⟨ε₀, hε₀, hlpc₀⟩ := hlpc
  let δ : ℝ := min (min ε (1 - ε)) (min ε₀ (1 - ε₀)) / 2
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    have : 0 < min (min ε (1 - ε)) (min ε₀ (1 - ε₀)) :=
      lt_min (lt_min hε.1 (by linarith [hε.2])) (lt_min hε₀.1 (by linarith [hε₀.2]))
    linarith
  have hδ_le_ε : δ ≤ min ε (1 - ε) :=
    (half_le_self (le_min (le_min hε.1.le (by linarith [hε.2]))
      (le_min hε₀.1.le (by linarith [hε₀.2])))).trans (min_le_left _ _)
  have hδ_le_ε₀ : δ ≤ min ε₀ (1 - ε₀) :=
    (half_le_self (le_min (le_min hε.1.le (by linarith [hε.2]))
      (le_min hε₀.1.le (by linarith [hε₀.2])))).trans (min_le_right _ _)
  have hratio := hcut δ ⟨hδ_pos, hδ_le_ε.trans_lt
    ((min_le_left _ _).trans_lt hε.2)⟩
  have hhalf : ∀ᶠ n in atTop,
      (1 / 2 : ℝ) ≤ mixingTime (P n) (π n) (μ₀ n) (1 - δ) /
        mixingTime (P n) (π n) (μ₀ n) δ :=
    hratio.eventually (Ici_mem_nhds (by norm_num))
  have hprod_pos : ∀ᶠ n in atTop,
      0 < localPoincareConst (P n) (L n) (A n) (μ₀ n) *
        ENNReal.ofReal (mixingTime (P n) (π n) (μ₀ n) ε₀) :=
    hlpc₀.eventually (Ioi_mem_nhds ENNReal.zero_lt_top)
  have hhalf_prod : Tendsto (fun n ↦
      ENNReal.ofReal (1 / 2 : ℝ) *
        (localPoincareConst (P n) (L n) (A n) (μ₀ n) *
          ENNReal.ofReal (mixingTime (P n) (π n) (μ₀ n) ε₀))) atTop (𝓝 ⊤) := by
    have hmul := ENNReal.Tendsto.const_mul hlpc₀
      (Or.inr (by norm_num : ENNReal.ofReal (1 / 2 : ℝ) ≠ ⊤))
    rwa [ENNReal.mul_top (by norm_num)] at hmul
  refine ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun b ↦ ?_
  filter_upwards [hhalf, hprod_pos, ENNReal.tendsto_nhds_top_iff_nnreal.mp hhalf_prod b]
    with n hr hpos hnb
  have htm_ε₀_pos : 0 < mixingTime (P n) (π n) (μ₀ n) ε₀ := by
    by_contra hle; push Not at hle
    simp [ENNReal.ofReal_of_nonpos hle] at hpos
  have hanti := mixingTime_antitone_on (htend n)
  have htm_δ_ge : mixingTime (P n) (π n) (μ₀ n) ε₀ ≤ mixingTime (P n) (π n) (μ₀ n) δ :=
    hanti hδ_pos hε₀.1 (hδ_le_ε₀.trans (min_le_left _ _))
  have htm_δ_pos : 0 < mixingTime (P n) (π n) (μ₀ n) δ := htm_ε₀_pos.trans_le htm_δ_ge
  have htm_1δ_ge : (1 / 2 : ℝ) * mixingTime (P n) (π n) (μ₀ n) δ ≤
      mixingTime (P n) (π n) (μ₀ n) (1 - δ) := (le_div_iff₀ htm_δ_pos).mp hr
  have hδ_le_ε' : δ ≤ ε := hδ_le_ε.trans (min_le_left _ _)
  have hδ_le_1ε' : δ ≤ 1 - ε := hδ_le_ε.trans (min_le_right _ _)
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr (hδ_le_1ε'.trans_lt (sub_lt_self 1 hε.1))
  have htm_ε_ge : mixingTime (P n) (π n) (μ₀ n) (1 - δ) ≤ mixingTime (P n) (π n) (μ₀ n) ε :=
    hanti hε.1 h1δ_pos (le_sub_comm.mp hδ_le_1ε')
  have hreal_ge : (1 / 2 : ℝ) * mixingTime (P n) (π n) (μ₀ n) ε₀ ≤
      mixingTime (P n) (π n) (μ₀ n) ε := by linarith
  refine hnb.trans_le ?_
  calc ENNReal.ofReal (1 / 2 : ℝ) *
        (localPoincareConst (P n) (L n) (A n) (μ₀ n) *
          ENNReal.ofReal (mixingTime (P n) (π n) (μ₀ n) ε₀))
      = localPoincareConst (P n) (L n) (A n) (μ₀ n) *
          (ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (mixingTime (P n) (π n) (μ₀ n) ε₀)) := by
        ring
    _ = localPoincareConst (P n) (L n) (A n) (μ₀ n) *
          ENNReal.ofReal ((1 / 2 : ℝ) * mixingTime (P n) (π n) (μ₀ n) ε₀) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
    _ ≤ localPoincareConst (P n) (L n) (A n) (μ₀ n) *
          ENNReal.ofReal (mixingTime (P n) (π n) (μ₀ n) ε) :=
        mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hreal_ge) zero_le

end CutoffFromLocalProduct

/-! ### 3. Remark 2: Restricted Local Poincaré Constant $\gamma_\varepsilon$ -/

section RestrictedPoincare

variable {X : Type*} [MeasurableSpace X]

/-- **Remark 2 (Comparison $\gamma_\star \le \gamma_\varepsilon$)**: whenever
$\gamma_\star \le \gamma(\pi)$ and $0 < \mathrm{t}_{\mathrm{mix}}(1 - \varepsilon)$, the
window-restricted local Poincaré constant satisfies $\gamma_\star \le \gamma_\varepsilon$. -/
theorem localPoincareConst_le_restrictedPoincareConst {P : ℝ → Kernel X X}
    {L : (X → ℝ) → X → ℝ} {π : Measure X} {A : Subalgebra ℝ (X → ℝ)} (μ₀ : Measure X)
    (hγ_le : localPoincareConst P L A μ₀ ≤ poincareConst L A π) {ε : ℝ}
    (htm_pos : 0 < mixingTime P π μ₀ (1 - ε)) :
    localPoincareConst P L A μ₀ ≤ restrictedPoincareConst P L π A μ₀ ε := by
  rw [restrictedPoincareConst_def]
  refine le_min hγ_le (le_sInf ?_)
  rintro _ ⟨t, ht, rfl⟩
  exact localPoincareConst_le_poincareConst P L A μ₀ (htm_pos.trans_le ht.1)

/-- **Remark 2 (Refined window estimate with $\gamma_\varepsilon$)**: for any $0 < \varepsilon
\le 1/2$ with $\gamma_\varepsilon > 0$,
$\mathrm{w}_{\mathrm{mix}}(\varepsilon) \le \frac{3}{2\gamma_\varepsilon}
\log\frac{1}{\varepsilon}$. -/
theorem mixingWindow_le_restricted {P : ℝ → Kernel X X} {L : (X → ℝ) → X → ℝ}
    {π : Measure X} {A : Subalgebra ℝ (X → ℝ)} (h : IsGeneratorAlgebra P L π A)
    {μ₀ : Measure X} [IsProbabilityMeasure μ₀] (hμ_ac : ∀ t > 0, (P t) ∘ₘ μ₀ ≪ π)
    (htend : Tendsto (fun t ↦ probTvDist ((P t) ∘ₘ μ₀) π) atTop (𝓝 0))
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (1 / 2))
    (hγ_pos : 0 < restrictedPoincareConst P L π A μ₀ ε) :
    mixingWindow P π μ₀ ε ≤
      ((3 / 2 : ℝ) / (restrictedPoincareConst P L π A μ₀ ε).toReal) * Real.log (1 / ε) := by
  set γ_eps : ℝ≥0∞ := restrictedPoincareConst P L π A μ₀ ε
  rcases eq_or_lt_of_le hε.2 with rfl | hε_lt
  · rw [mixingWindow_def]
    have h0 : mixingTime P π μ₀ (1 / 2) - mixingTime P π μ₀ (1 - 1 / 2) = 0 := by norm_num
    rw [h0]
    have hlog_nn : 0 ≤ Real.log (1 / (1 / 2 : ℝ)) := Real.log_nonneg (by norm_num)
    exact mul_nonneg (div_nonneg (by norm_num) ENNReal.toReal_nonneg) hlog_nn
  · have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 := by linarith
    have h1ε : 0 < 1 - ε := by linarith
    have hγ_le_pi : γ_eps ≤ poincareConst L A π := min_le_left _ _
    have hstep_u : ∀ u : ℝ, 0 < u →
        (γ_eps = ⊤ ∨ (0 < γ_eps ∧ γ_eps ≠ ⊤ ∧
          (3 / 2 : ℝ) * Real.log (1 / ε) ≤ γ_eps.toReal * u)) →
        mixingWindow P π μ₀ ε ≤ u := fun u hu hcase ↦ by
      rw [mixingWindow_def, sub_le_iff_le_add]
      by_contra hlt; push Not at hlt
      let h_shift : ℝ := (mixingTime P π μ₀ ε - (mixingTime P π μ₀ (1 - ε) + u)) / 2
      have hh_pos : 0 < h_shift := half_pos (sub_pos.mpr (by linarith))
      let t₀ : ℝ := mixingTime P π μ₀ (1 - ε) + h_shift
      have ht₀_pos : 0 < t₀ := add_pos_of_nonneg_of_pos (mixingTime_nonneg _ _ _ _) hh_pos
      have ht₀u_lt : t₀ + u < mixingTime P π μ₀ ε := by dsimp [t₀, h_shift]; linarith
      have htv₀ : probTvDist ((P t₀) ∘ₘ μ₀) π ≤ 1 - ε :=
        probTvDist_comp_le_of_mixingTime_lt h htend h1ε (by dsimp [t₀]; linarith)
      have htv_end : probTvDist ((P (t₀ + u)) ∘ₘ μ₀) π ≤ ε :=
        probTvDist_comp_add_le_of_two_bounds h hμ_ac hε0 ht₀_pos hu htv₀
          (le_lintegral_poincareConst_invariant h hγ_le_pi u)
          (le_lintegral_poincareConst_comp h μ₀ ht₀_pos.le fun s hs ↦ by
            have hmem1 : mixingTime P π μ₀ (1 - ε) ≤ t₀ + s := by
              dsimp [t₀]; linarith [hs.1, hh_pos]
            have hmem : t₀ + s ∈ Icc (mixingTime P π μ₀ (1 - ε)) (mixingTime P π μ₀ ε) :=
              ⟨hmem1, (add_le_add_right hs.2 t₀).trans ht₀u_lt.le⟩
            exact (min_le_right _ _).trans (sInf_le ⟨t₀ + s, hmem, rfl⟩))
          hcase
      exact not_le_of_gt ht₀u_lt (mixingTime_le_of_probTvDist_le (add_pos ht₀_pos hu).le htv_end)
    rcases eq_top_or_lt_top γ_eps with hγ_top | hγ_lt_top
    · rw [hγ_top, ENNReal.toReal_top, div_zero, zero_mul]
      refine le_of_forall_pos_le_add fun u hu ↦ ?_
      rw [zero_add]
      exact hstep_u u hu (Or.inl hγ_top)
    · have hγ_ne_top : γ_eps ≠ ⊤ := hγ_lt_top.ne
      have hγ_real_pos : 0 < γ_eps.toReal := ENNReal.toReal_pos hγ_pos.ne' hγ_ne_top
      have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε0).mpr hε1)
      let u : ℝ := ((3 / 2 : ℝ) / γ_eps.toReal) * Real.log (1 / ε)
      have hu_pos : 0 < u := mul_pos (div_pos (by norm_num) hγ_real_pos) hlog_pos
      have hcu : (3 / 2 : ℝ) * Real.log (1 / ε) ≤ γ_eps.toReal * u := by
        dsimp [u]; field_simp [hγ_real_pos.ne']; exact le_rfl
      exact hstep_u u hu_pos (Or.inr ⟨hγ_pos, hγ_ne_top, hcu⟩)

end RestrictedPoincare

/-! ### 4. Corollary 1 and Remarks 1 & 3: Bakry–Émery Curvature and Relaxed Sub-Commutation -/

section CurvatureCorollaries

variable {X : Type*} [MeasurableSpace X]

private lemma lintegral_ofReal_mul_exp_le {C κ t : ℝ} (hC : 0 < C) (hκ : 0 < κ) (ht : 0 ≤ t) :
    (∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (C * Real.exp (-2 * κ * s))) ≤
      ENNReal.ofReal (C / (2 * κ)) := by
  have hint : IntervalIntegrable (fun s ↦ C * Real.exp (-2 * κ * s)) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have hcont : ContinuousOn (fun r ↦ -(C / (2 * κ)) * Real.exp (-2 * κ * r)) (Icc (0 : ℝ) t) :=
    Continuous.continuousOn (by fun_prop)
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun r ↦ -(C / (2 * κ)) * Real.exp (-2 * κ * r))
        (C * Real.exp (-2 * κ * s)) s := fun s _ ↦ by
    have hd : HasDerivAt (fun r : ℝ ↦ -2 * κ * r) (-2 * κ) s := by
      simpa using (hasDerivAt_id s).const_mul (-2 * κ)
    convert (hd.exp).const_mul (-(C / (2 * κ))) using 1
    field_simp [hκ.ne']
  have heval : ∫ s in (0 : ℝ)..t, C * Real.exp (-2 * κ * s) =
      (C / (2 * κ)) * (1 - Real.exp (-2 * κ * t)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hcont
      (fun s hs ↦ (hderiv s (uIcc_of_le ht ▸ Ioo_subset_Icc_self hs)).hasDerivWithinAt) hint]
    simp only [mul_zero, Real.exp_zero, mul_one]
    ring
  have hle_real : ∫ s in (0 : ℝ)..t, C * Real.exp (-2 * κ * s) ≤ C / (2 * κ) := by
    rw [heval]
    have hexp_pos : 0 < Real.exp (-2 * κ * t) := Real.exp_pos _
    nlinarith [div_pos hC (mul_pos zero_lt_two hκ)]
  rw [← ofReal_integral_eq_lintegral_ofReal hint.1
    (ae_of_all _ fun _ ↦ mul_nonneg hC.le (Real.exp_nonneg _)),
    ← intervalIntegral.integral_of_le ht]
  exact ENNReal.ofReal_le_ofReal hle_real

/-- **Remark 1 (`\label{def:CDrelaxed}`, Beyond positive curvature)**: if
$\psi(t) \le C e^{-2\kappa t}$ for all $t \ge 0$ ($C > 0, \kappa > 0$) and the deterministic-start
variance condition `\eqref{eq:ass-det-init}` holds, then $\gamma_\star \ge \kappa / C$. -/
theorem ennreal_div_le_localPoincareConst_of_subCommConst_le_mul_exp {P : ℝ → Kernel X X}
    {L : (X → ℝ) → X → ℝ} {π : Measure X} {A : Subalgebra ℝ (X → ℝ)}
    (h : IsGeneratorAlgebra P L π A) {μ₀ : Measure X} [IsProbabilityMeasure μ₀]
    (hμ_ac : ∀ s > 0, (P s) ∘ₘ μ₀ ≪ π)
    (hdet : ∀ f ∈ A, Tendsto (fun s ↦ variance f ((P s) ∘ₘ μ₀)) (𝓝[>] 0) (𝓝 0))
    {C κ : ℝ} (hC : 0 < C) (hκ : 0 < κ)
    (hψ : ∀ t ≥ 0, subCommConst P L π A t ≤ ENNReal.ofReal (C * Real.exp (-2 * κ * t))) :
    ENNReal.ofReal (κ / C) ≤ localPoincareConst P L A μ₀ := by
  refine le_localPoincareConst_iff.mpr fun t ht ↦ ?_
  have hinv := inv_poincareConst_comp_le_of_tendsto_variance h hμ_ac hdet ht
  have hint_le : (∫⁻ s in Set.Ioc (0 : ℝ) t, subCommConst P L π A s) ≤
      ENNReal.ofReal (C / (2 * κ)) :=
    (setLIntegral_mono' measurableSet_Ioc fun s hs ↦ hψ s hs.1.le).trans
      (lintegral_ofReal_mul_exp_le hC hκ ht.le)
  have h2_le : 2 * ∫⁻ s in Set.Ioc (0 : ℝ) t, subCommConst P L π A s ≤
      ENNReal.ofReal (C / κ) := by
    calc 2 * ∫⁻ s in Set.Ioc (0 : ℝ) t, subCommConst P L π A s
        ≤ 2 * ENNReal.ofReal (C / (2 * κ)) := mul_le_mul_of_nonneg_left hint_le zero_le
      _ = ENNReal.ofReal (2 * (C / (2 * κ))) := by
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
      _ = ENNReal.ofReal (C / κ) := by congr 1; field_simp [hκ.ne']
  have hinv_le : (poincareConst L A ((P t) ∘ₘ μ₀))⁻¹ ≤ (ENNReal.ofReal (κ / C))⁻¹ := by
    rw [← inv_div κ C, ENNReal.ofReal_inv_of_pos (div_pos hκ hC)] at h2_le
    exact hinv.trans h2_le
  exact (ENNReal.inv_le_inv.mp hinv_le)

/-- **Remark 1** mixing-window bound: under $\psi(t) \le C e^{-2\kappa t}$
($C > 0, \kappa > 0$) and `\eqref{eq:ass-det-init}`,
$\mathrm{w}_{\mathrm{mix}}(\varepsilon) \le \frac{3 C}{2 \kappa} \log \frac{1}{\varepsilon}$ for
all $\varepsilon \in (0, 1/2]$. -/
theorem mixingWindow_le_of_subCommConst_le_mul_exp {P : ℝ → Kernel X X}
    {L : (X → ℝ) → X → ℝ} {π : Measure X} {A : Subalgebra ℝ (X → ℝ)}
    (h : IsGeneratorAlgebra P L π A) {μ₀ : Measure X} [IsProbabilityMeasure μ₀]
    (hμ_ac : ∀ s > 0, (P s) ∘ₘ μ₀ ≪ π)
    (htend : Tendsto (fun t ↦ probTvDist ((P t) ∘ₘ μ₀) π) atTop (𝓝 0))
    (hdet : ∀ f ∈ A, Tendsto (fun s ↦ variance f ((P s) ∘ₘ μ₀)) (𝓝[>] 0) (𝓝 0))
    {C κ : ℝ} (hC : 0 < C) (hκ : 0 < κ)
    (hψ : ∀ t ≥ 0, subCommConst P L π A t ≤ ENNReal.ofReal (C * Real.exp (-2 * κ * t)))
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (1 / 2)) :
    mixingWindow P π μ₀ ε ≤ ((3 * C) / (2 * κ)) * Real.log (1 / ε) := by
  have hlow := ennreal_div_le_localPoincareConst_of_subCommConst_le_mul_exp h hμ_ac hdet hC hκ hψ
  have hγ_pos : 0 < localPoincareConst P L A μ₀ :=
    (ENNReal.ofReal_pos.mpr (div_pos hκ hC)).trans_le hlow
  have hwin := mixingWindow_le h hμ_ac htend hγ_pos hε
  have hlog_nn : 0 ≤ Real.log (1 / ε) :=
    Real.log_nonneg ((one_le_div hε.1).mpr (by linarith [hε.2]))
  rcases eq_top_or_lt_top (localPoincareConst P L A μ₀) with htop | hlt
  · rw [htop, ENNReal.toReal_top, div_zero, zero_mul] at hwin
    exact hwin.trans (mul_nonneg (by positivity) hlog_nn)
  · have htr := ENNReal.toReal_mono hlt.ne hlow
    rw [ENNReal.toReal_ofReal (div_nonneg hκ.le hC.le)] at htr
    have hdiv_le : (3 / 2 : ℝ) / (localPoincareConst P L A μ₀).toReal ≤
        (3 / 2 : ℝ) / (κ / C) :=
      div_le_div_of_nonneg_left (by norm_num) (div_pos hκ hC) htr
    have hdiv_eq : (3 / 2 : ℝ) / (κ / C) = (3 * C) / (2 * κ) := by
      field_simp [hC.ne', hκ.ne']
    rw [hdiv_eq] at hdiv_le
    exact hwin.trans (mul_le_mul_of_nonneg_right hdiv_le hlog_nn)

/-- **Corollary 1**: under $\mathrm{CD}(\kappa, \infty)$ and the
deterministic-start variance condition `\eqref{eq:ass-det-init}`, the local Poincaré constant
satisfies $\gamma_\star \ge \kappa$. -/
theorem ennreal_le_localPoincareConst_of_hasCurvatureBound {P : ℝ → Kernel X X}
    {L : (X → ℝ) → X → ℝ} {π : Measure X} {A : Subalgebra ℝ (X → ℝ)}
    (h : IsGeneratorAlgebra P L π A) (hL_mem : ∀ g ∈ A, L g ∈ A)
    (hΓ_mem : ∀ g ∈ A, carreDuChamp L g ∈ A)
    (hΓ_cont : ∀ g ∈ A, ∀ u ≥ 0,
      Tendsto (fun v ↦ eLpNorm (carreDuChamp L (markovStepOp (P v) g) -
        carreDuChamp L (markovStepOp (P u) g)) 1 π) (𝓝[Ici 0] u) (𝓝 0))
    (hΓ_diff : ∀ g ∈ A, ∀ u > 0,
      Tendsto (fun δ ↦ eLpNorm
        (δ⁻¹ • (markovStepOp (P δ) (carreDuChamp L (markovStepOp (P (u - δ)) g)) -
          carreDuChamp L (markovStepOp (P u) g)) -
        2 • iterCarreDuChamp L (markovStepOp (P u) g)) 1 π) (𝓝[>] 0) (𝓝 0))
    {μ₀ : Measure X} [IsProbabilityMeasure μ₀]
    (hμ_ac : ∀ s > 0, (P s) ∘ₘ μ₀ ≪ π)
    (hdet : ∀ f ∈ A, Tendsto (fun s ↦ variance f ((P s) ∘ₘ μ₀)) (𝓝[>] 0) (𝓝 0))
    {κ : ℝ} (hκ : HasCurvatureBound L π A κ) :
    ENNReal.ofReal κ ≤ localPoincareConst P L A μ₀ := by
  rcases le_or_gt κ 0 with hκ_le | hκ_pos
  · rw [ENNReal.ofReal_of_nonpos hκ_le]; exact zero_le
  · have h1 := ennreal_div_le_localPoincareConst_of_subCommConst_le_mul_exp h hμ_ac hdet
      zero_lt_one hκ_pos fun t ht ↦ by
      simpa only [one_mul] using
        subCommConst_le_exp_of_hasCurvatureBound h hL_mem hΓ_mem hΓ_cont hΓ_diff hκ ht
    rwa [div_one] at h1

/-- **Corollary 1** stated directly with the Bakry–Émery curvature
$\kappa = \mathrm{bakryEmeryCurvature}\;L\;\pi\;A \in [-\infty, +\infty]$:
$\kappa \le \gamma_\star$. -/
theorem bakryEmeryCurvature_le_toEReal_localPoincareConst {P : ℝ → Kernel X X}
    {L : (X → ℝ) → X → ℝ} {π : Measure X} {A : Subalgebra ℝ (X → ℝ)}
    (h : IsGeneratorAlgebra P L π A) (hL_mem : ∀ g ∈ A, L g ∈ A)
    (hΓ_mem : ∀ g ∈ A, carreDuChamp L g ∈ A)
    (hΓ_cont : ∀ g ∈ A, ∀ u ≥ 0,
      Tendsto (fun v ↦ eLpNorm (carreDuChamp L (markovStepOp (P v) g) -
        carreDuChamp L (markovStepOp (P u) g)) 1 π) (𝓝[Ici 0] u) (𝓝 0))
    (hΓ_diff : ∀ g ∈ A, ∀ u > 0,
      Tendsto (fun δ ↦ eLpNorm
        (δ⁻¹ • (markovStepOp (P δ) (carreDuChamp L (markovStepOp (P (u - δ)) g)) -
          carreDuChamp L (markovStepOp (P u) g)) -
        2 • iterCarreDuChamp L (markovStepOp (P u) g)) 1 π) (𝓝[>] 0) (𝓝 0))
    {μ₀ : Measure X} [IsProbabilityMeasure μ₀]
    (hμ_ac : ∀ s > 0, (P s) ∘ₘ μ₀ ≪ π)
    (hdet : ∀ f ∈ A, Tendsto (fun s ↦ variance f ((P s) ∘ₘ μ₀)) (𝓝[>] 0) (𝓝 0)) :
    bakryEmeryCurvature L π A ≤ (localPoincareConst P L A μ₀).toEReal := by
  rw [bakryEmeryCurvature_le_iff]
  intro κ hκ
  have hle := ennreal_le_localPoincareConst_of_hasCurvatureBound h hL_mem hΓ_mem hΓ_cont
    hΓ_diff hμ_ac hdet hκ
  have hle' : ((ENNReal.ofReal κ : ℝ≥0∞) : EReal) ≤ (localPoincareConst P L A μ₀ : EReal) :=
    EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle
  calc (κ : EReal) ≤ ((max κ 0 : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (le_max_left κ 0)
    _ = (ENNReal.ofReal κ).toEReal := (EReal.coe_ennreal_ofReal (x := κ)).symm
    _ ≤ (localPoincareConst P L A μ₀).toEReal := hle'

/-- **Corollary 1**: under $\mathrm{CD}(\kappa, \infty)$
with $\kappa > 0$ and `\eqref{eq:ass-det-init}`,
$\mathrm{w}_{\mathrm{mix}}(\varepsilon) \le \frac{3}{2\kappa}\log\frac{1}{\varepsilon}$ for all
$\varepsilon \in (0, 1/2]$. -/
theorem mixingWindow_le_of_hasCurvatureBound {P : ℝ → Kernel X X}
    {L : (X → ℝ) → X → ℝ} {π : Measure X} {A : Subalgebra ℝ (X → ℝ)}
    (h : IsGeneratorAlgebra P L π A) (hL_mem : ∀ g ∈ A, L g ∈ A)
    (hΓ_mem : ∀ g ∈ A, carreDuChamp L g ∈ A)
    (hΓ_cont : ∀ g ∈ A, ∀ u ≥ 0,
      Tendsto (fun v ↦ eLpNorm (carreDuChamp L (markovStepOp (P v) g) -
        carreDuChamp L (markovStepOp (P u) g)) 1 π) (𝓝[Ici 0] u) (𝓝 0))
    (hΓ_diff : ∀ g ∈ A, ∀ u > 0,
      Tendsto (fun δ ↦ eLpNorm
        (δ⁻¹ • (markovStepOp (P δ) (carreDuChamp L (markovStepOp (P (u - δ)) g)) -
          carreDuChamp L (markovStepOp (P u) g)) -
        2 • iterCarreDuChamp L (markovStepOp (P u) g)) 1 π) (𝓝[>] 0) (𝓝 0))
    {μ₀ : Measure X} [IsProbabilityMeasure μ₀]
    (hμ_ac : ∀ s > 0, (P s) ∘ₘ μ₀ ≪ π)
    (htend : Tendsto (fun t ↦ probTvDist ((P t) ∘ₘ μ₀) π) atTop (𝓝 0))
    (hdet : ∀ f ∈ A, Tendsto (fun s ↦ variance f ((P s) ∘ₘ μ₀)) (𝓝[>] 0) (𝓝 0))
    {κ : ℝ} (hκ_pos : 0 < κ) (hκ : HasCurvatureBound L π A κ)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (1 / 2)) :
    mixingWindow P π μ₀ ε ≤ ((3 / 2 : ℝ) / κ) * Real.log (1 / ε) := by
  have h1 := mixingWindow_le_of_subCommConst_le_mul_exp h hμ_ac htend hdet
    zero_lt_one hκ_pos (fun t ht ↦ by
      simpa only [one_mul] using
        subCommConst_le_exp_of_hasCurvatureBound h hL_mem hΓ_mem hΓ_cont hΓ_diff hκ ht) hε
  convert h1 using 2; ring

/-- **Corollary 1** stated directly with
$\kappa = \mathrm{bakryEmeryCurvature}\;L\;\pi\;A$: whenever $0 < \kappa < \infty$ and
`\eqref{eq:ass-det-init}` holds,
$\mathrm{w}_{\mathrm{mix}}(\varepsilon) \le \frac{3}{2\kappa}\log\frac{1}{\varepsilon}$ for all
$\varepsilon \in (0, 1/2]$. -/
theorem mixingWindow_le_of_bakryEmeryCurvature {P : ℝ → Kernel X X}
    {L : (X → ℝ) → X → ℝ} {π : Measure X} {A : Subalgebra ℝ (X → ℝ)}
    (h : IsGeneratorAlgebra P L π A) (hL_mem : ∀ g ∈ A, L g ∈ A)
    (hΓ_mem : ∀ g ∈ A, carreDuChamp L g ∈ A)
    (hΓ_cont : ∀ g ∈ A, ∀ u ≥ 0,
      Tendsto (fun v ↦ eLpNorm (carreDuChamp L (markovStepOp (P v) g) -
        carreDuChamp L (markovStepOp (P u) g)) 1 π) (𝓝[Ici 0] u) (𝓝 0))
    (hΓ_diff : ∀ g ∈ A, ∀ u > 0,
      Tendsto (fun δ ↦ eLpNorm
        (δ⁻¹ • (markovStepOp (P δ) (carreDuChamp L (markovStepOp (P (u - δ)) g)) -
          carreDuChamp L (markovStepOp (P u) g)) -
        2 • iterCarreDuChamp L (markovStepOp (P u) g)) 1 π) (𝓝[>] 0) (𝓝 0))
    {μ₀ : Measure X} [IsProbabilityMeasure μ₀]
    (hμ_ac : ∀ s > 0, (P s) ∘ₘ μ₀ ≪ π)
    (htend : Tendsto (fun t ↦ probTvDist ((P t) ∘ₘ μ₀) π) atTop (𝓝 0))
    (hdet : ∀ f ∈ A, Tendsto (fun s ↦ variance f ((P s) ∘ₘ μ₀)) (𝓝[>] 0) (𝓝 0))
    (hκ_pos : 0 < bakryEmeryCurvature L π A) (hκ_ne_top : bakryEmeryCurvature L π A ≠ ⊤)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (1 / 2)) :
    mixingWindow P π μ₀ ε ≤
      ((3 / 2 : ℝ) / (bakryEmeryCurvature L π A).toReal) * Real.log (1 / ε) := by
  have hκ_real_pos : 0 < (bakryEmeryCurvature L π A).toReal :=
    EReal.toReal_pos hκ_pos hκ_ne_top
  have hκ_bound : HasCurvatureBound L π A (bakryEmeryCurvature L π A).toReal :=
    (hasCurvatureBound_iff_coe_le_bakryEmeryCurvature h).mpr
      (EReal.coe_toReal hκ_ne_top (lt_trans EReal.bot_lt_zero hκ_pos).ne').le
  exact mixingWindow_le_of_hasCurvatureBound h hL_mem hΓ_mem hΓ_cont hΓ_diff hμ_ac htend
    hdet hκ_real_pos hκ_bound hε

/-- **Remark 3 (`\label{wmixkappa-worst}`, Worst-case initialization)**: when $X$ is finite and
nonempty, $\mathrm{CD}(\kappa, \infty)$ with $\kappa > 0$ implies
$\mathrm{w}_{\mathrm{mix}}^{(\star)}(\varepsilon) \le \frac{3}{2\kappa}\log\frac{1}{\varepsilon}$
for all $\varepsilon \in (0, 1/2]$. -/
theorem worstCaseMixingWindow_le_of_hasCurvatureBound [Fintype X] [Nonempty X]
    {P : ℝ → Kernel X X} {L : (X → ℝ) → X → ℝ} {π : Measure X} {A : Subalgebra ℝ (X → ℝ)}
    (h : IsGeneratorAlgebra P L π A) (hL_mem : ∀ g ∈ A, L g ∈ A)
    (hΓ_mem : ∀ g ∈ A, carreDuChamp L g ∈ A)
    (hΓ_cont : ∀ g ∈ A, ∀ u ≥ 0,
      Tendsto (fun v ↦ eLpNorm (carreDuChamp L (markovStepOp (P v) g) -
        carreDuChamp L (markovStepOp (P u) g)) 1 π) (𝓝[Ici 0] u) (𝓝 0))
    (hΓ_diff : ∀ g ∈ A, ∀ u > 0,
      Tendsto (fun δ ↦ eLpNorm
        (δ⁻¹ • (markovStepOp (P δ) (carreDuChamp L (markovStepOp (P (u - δ)) g)) -
          carreDuChamp L (markovStepOp (P u) g)) -
        2 • iterCarreDuChamp L (markovStepOp (P u) g)) 1 π) (𝓝[>] 0) (𝓝 0))
    (hμ_ac : ∀ x : X, ∀ s > 0, (P s) ∘ₘ Measure.dirac x ≪ π)
    (htend : ∀ x : X, Tendsto (fun t ↦ probTvDist ((P t) ∘ₘ Measure.dirac x) π) atTop (𝓝 0))
    (hdet : ∀ x : X, ∀ f ∈ A,
      Tendsto (fun s ↦ variance f ((P s) ∘ₘ Measure.dirac x)) (𝓝[>] 0) (𝓝 0))
    {κ : ℝ} (hκ_pos : 0 < κ) (hκ : HasCurvatureBound L π A κ)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (1 / 2)) :
    worstCaseMixingWindow P π ε ≤ ((3 / 2 : ℝ) / κ) * Real.log (1 / ε) :=
  worstCaseMixingWindow_le_of_forall_mixingWindow_le fun x ↦
    mixingWindow_le_of_hasCurvatureBound h hL_mem hΓ_mem hΓ_cont hΓ_diff (hμ_ac x) (htend x)
      (hdet x) hκ_pos hκ hε

/-- **Remark 3** stated directly with
$\kappa = \mathrm{bakryEmeryCurvature}\;L\;\pi\;A$. -/
theorem worstCaseMixingWindow_le_of_bakryEmeryCurvature [Fintype X] [Nonempty X]
    {P : ℝ → Kernel X X} {L : (X → ℝ) → X → ℝ} {π : Measure X} {A : Subalgebra ℝ (X → ℝ)}
    (h : IsGeneratorAlgebra P L π A) (hL_mem : ∀ g ∈ A, L g ∈ A)
    (hΓ_mem : ∀ g ∈ A, carreDuChamp L g ∈ A)
    (hΓ_cont : ∀ g ∈ A, ∀ u ≥ 0,
      Tendsto (fun v ↦ eLpNorm (carreDuChamp L (markovStepOp (P v) g) -
        carreDuChamp L (markovStepOp (P u) g)) 1 π) (𝓝[Ici 0] u) (𝓝 0))
    (hΓ_diff : ∀ g ∈ A, ∀ u > 0,
      Tendsto (fun δ ↦ eLpNorm
        (δ⁻¹ • (markovStepOp (P δ) (carreDuChamp L (markovStepOp (P (u - δ)) g)) -
          carreDuChamp L (markovStepOp (P u) g)) -
        2 • iterCarreDuChamp L (markovStepOp (P u) g)) 1 π) (𝓝[>] 0) (𝓝 0))
    (hμ_ac : ∀ x : X, ∀ s > 0, (P s) ∘ₘ Measure.dirac x ≪ π)
    (htend : ∀ x : X, Tendsto (fun t ↦ probTvDist ((P t) ∘ₘ Measure.dirac x) π) atTop (𝓝 0))
    (hdet : ∀ x : X, ∀ f ∈ A,
      Tendsto (fun s ↦ variance f ((P s) ∘ₘ Measure.dirac x)) (𝓝[>] 0) (𝓝 0))
    (hκ_pos : 0 < bakryEmeryCurvature L π A) (hκ_ne_top : bakryEmeryCurvature L π A ≠ ⊤)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (1 / 2)) :
    worstCaseMixingWindow P π ε ≤
      ((3 / 2 : ℝ) / (bakryEmeryCurvature L π A).toReal) * Real.log (1 / ε) :=
  worstCaseMixingWindow_le_of_forall_mixingWindow_le fun x ↦
    mixingWindow_le_of_bakryEmeryCurvature h hL_mem hΓ_mem hΓ_cont hΓ_diff (hμ_ac x) (htend x)
      (hdet x) hκ_pos hκ_ne_top hε

end CurvatureCorollaries

/-! ### 5. Example 1: Hypercube Random Walk Mixing Window and Cutoff -/

section HypercubeCutoff

/-- **Example 1 mixing-window bound**: for $1 \le n$, any initial vertex
$x_0 : \mathrm{Fin}\ n \to \mathrm{Bool}$, and any $\varepsilon \in (0, 1/2]$,
$\mathrm{w}_{\mathrm{mix}}(\varepsilon) \le \frac{3}{4} \log \frac{1}{\varepsilon}$. -/
theorem mixingWindow_hypercube_dirac_le {n : ℕ} (hn : 1 ≤ n) (x₀ : Fin n → Bool)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (1 / 2)) :
    mixingWindow (hypercubeSemigroup n) (hypercubeUniform n) (Measure.dirac x₀) ε ≤
      (3 / 4 : ℝ) * Real.log (1 / ε) := by
  have hγ_eq := localPoincareConst_hypercube_dirac hn x₀
  have hγ_pos : 0 < localPoincareConst (hypercubeSemigroup n) (hypercubeGenerator n) ⊤
      (Measure.dirac x₀) := by
    rw [hγ_eq]; exact zero_lt_two
  have hwin := mixingWindow_le (isGeneratorAlgebra_hypercubeSemigroup n)
    (fun t _ ↦ absolutelyContinuous_hypercubeUniform n _)
    (tendsto_probTvDist_hypercubeSemigroup n (Measure.dirac x₀))
    hγ_pos hε
  rw [hγ_eq, ENNReal.toReal_ofNat] at hwin
  convert hwin using 2; norm_num

/-- **Example 1 local product condition**: the continuous-time hypercube
random walk started from any sequence of vertices $x_0 : \forall n, \mathrm{Fin}\ n \to
\mathrm{Bool}$ satisfies `HasLocalProductCondition`. -/
theorem hasLocalProductCondition_hypercube_dirac (x₀ : ∀ n, Fin n → Bool) :
    HasLocalProductCondition hypercubeSemigroup hypercubeGenerator hypercubeUniform
      (fun _ ↦ ⊤) (fun n ↦ Measure.dirac (x₀ n)) := by
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  have htm : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (2 * mixingTime (hypercubeSemigroup n) (hypercubeUniform n)
        (Measure.dirac (x₀ n)) (1 / 2))) atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp
      ((tendsto_mixingTime_hypercube_atTop ⟨by norm_num, by norm_num⟩ x₀).const_mul_atTop
        zero_lt_two)
  refine ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun b ↦ ?_
  filter_upwards [eventually_ge_atTop 1, ENNReal.tendsto_nhds_top_iff_nnreal.mp htm b]
    with n hn hnb
  rw [localPoincareConst_hypercube_dirac hn (x₀ n),
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
  exact hnb

/-- **Example 1 cutoff**: by Theorem 1, the
continuous-time random walk on $\{0, 1\}^n$ started from any sequence of vertices $x_0 : \forall n,
\mathrm{Fin}\ n \to \mathrm{Bool}$ exhibits the cutoff phenomenon. -/
theorem hasMixingTimeCutoff_hypercube_dirac (x₀ : ∀ n, Fin n → Bool) :
    HasMixingTimeCutoff hypercubeSemigroup hypercubeUniform (fun n ↦ Measure.dirac (x₀ n)) :=
  hasMixingTimeCutoff_of_hasLocalProductCondition
    (fun n ↦ isGeneratorAlgebra_hypercubeSemigroup n)
    (fun _ ↦ Measure.dirac.isProbabilityMeasure)
    (fun n _ _ ↦ absolutelyContinuous_hypercubeUniform n _)
    (fun n ↦ tendsto_probTvDist_hypercubeSemigroup n (Measure.dirac (x₀ n)))
    (hasLocalProductCondition_hypercube_dirac x₀)

end HypercubeCutoff

end Papers.arxiv_2607_05345

end
