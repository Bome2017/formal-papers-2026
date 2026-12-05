/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Edoardo Proietti Lippi,
   Caterina Sportelli, Enrico Valdinoci, "A free boundary analysis of tumor invasion driven by
   angiogenesis", arXiv:2607.05610, https://arxiv.org/abs/2607.05610, DOI:
   https://doi.org/10.1016/j.nonrwa.2026.104782. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05610.VolumeIdentity
public import Papers.arxiv_2607_05610.Invasion
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Data.EReal.Basic
import Mathlib.Analysis.Calculus.MeanValue
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz

/-!
# Spatial Gradient Barriers and Boundary Velocity Dichotomy

Exponential boundary barriers controlling the radial derivative `\partial_r u` at the moving
outer tumor surface `r = s(t)` and at the fixed necrotic-core interface `r = \varepsilon`,
together with the subcritical dichotomy asserting that for `\kappa` in any compact subset of
`(0, \lambda / (\mu(\overline u - \widetilde u)))`, either `\inf_{t > 0} \dot s(t) = -\infty` or
`s(t)` remains uniformly bounded for all `t > 0`, formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_05610.outerLayerDerivSupNorm`,
  `Papers.arxiv_2607_05610.eLpNorm_outerLayerDeriv_lt_top`,
  `Papers.arxiv_2607_05610.abs_derivWithin_le_outerLayerDerivSupNorm`: real-valued essential
  supremum norm `\|u_0'\|_{L^\infty([s_0 - C_K, s_0])}` on the outer layer, finiteness for `C^1`
  profiles, and sharp pointwise derivative domination across `[s_0 - C_K, s_0]`.
* `Papers.arxiv_2607_05610.outerGradientBoundBeta`,
  `Papers.arxiv_2607_05610.outerGradientBoundBeta_pos`,
  `Papers.arxiv_2607_05610.lemma_5_2`: steepness parameter `\beta` and uniform upper radial
  gradient bound `\partial_r u(s(t), t) \le \beta(\overline u - \Gamma u_B / \lambda)` when
  `\dot s(t) \ge -S`.
* `Papers.arxiv_2607_05610.inner_radial_deriv_ge_of_subbarrier`,
  `Papers.arxiv_2607_05610.lemma_5_3`,
  `Papers.arxiv_2607_05610.lemma_5_3_of_uUnder_le`,
  `Papers.arxiv_2607_05610.lemma_5_3_of_gt_equilDensity`: uniform lower radial gradient bounds
  at `r = \varepsilon` via stationary exponential sub-barriers.
* `Papers.arxiv_2607_05610.equilDensity_lt_u₀_of_outerLayer_lip`,
  `Papers.arxiv_2607_05610.dichotomyThresholdM`,
  `Papers.arxiv_2607_05610.theorem_1_3_of_lower_bound`: automatic strict positivity
  `u_0 > \Gamma u_B / \lambda` from the outer-layer Lipschitz condition, explicit volume threshold
  `\overline M`, and exclusive dichotomy between `\inf_{t > 0} \dot s(t) = -\infty` and uniform
  boundedness `\sup_{t > 0} s(t) \le C`.
* `Papers.arxiv_2607_05610.lemma_5_3_subbarrier_init_counterexample`,
  `Papers.arxiv_2607_05610.lemma_5_3_unguarded_solution_disproof`,
  `Papers.arxiv_2607_05610.lemma_5_2_subbarrier_init_counterexample`: genuine-carrier
  counterexamples documenting the local initial-datum hypotheses omitted in the standalone barrier
  lemmas.

## Source correspondence

* **Section 1.2 (`JULY_31.tex`, `arXiv:2607.05610v2`, lines 538–561)**: Theorem `\label{main3}`
  (Theorem 1.3), `\eqref{kolmjopjnhbgyugfcdrtesxzwea}`,
  `\eqref{okpijhugyftdruyjmlò,.àxqBHJKNGVCUhbjnaekfml}`, `\eqref{either1}`, and
  `\eqref{s(t)bounded}`.
* **Section 5 (`JULY_31.tex`, `arXiv:2607.05610v2`, lines 1996–2254)**: Lemma
  `\label{barrieradasopra}` (Lemma 5.2), `\eqref{2fhojabkcsbhigfueabjckvgòu}`,
  `\eqref{PKA:SNFVBAol2dPjmsd}`, `\eqref{kpmnojbixhvubijnokmòlcvgjklmò,.}`,
  `\eqref{phidefbnjhbiugs}`, `\eqref{qòwlwakpmofjnibhcduxjzkmox}`,
  `\eqref{pèlkmn .kjopkjnbhuygfchtdfxseswaz<erdtfcgyuhij}`, `\eqref{èq+DOPWEFT67CDYU8KOL}`,
  Lemma `\label{barrieradasotto}` (Lemma 5.3), `\eqref{pqkd-32i5mb96n-8mnbJHvm689mbS8}`,
  `\eqref{òpèloiuytdreszawxrdcftvbhjnkm}`, and the proof of Theorem `\label{main3}`
  (`\eqref{kxjiquhftypijhugyftdrseawsdrtfygfcdxsexdrcftg}`, `\eqref{okpuyftcdvklmòà.-}`,
  `\eqref{drfytguyhijokp,lM2}`, `\eqref{gBCFhòfiòOFJEHò1}`, `\eqref{ctfvygbhunjmk}`,
  `\eqref{overlineMdefn}`, `\eqref{vgbhnjmk,òl.à-}`, `\eqref{ctvtybuhinjmokp,l.ò}`,
  `\eqref{lokpijplèòlkoiopèòà+}`, `\eqref{asrdtfyguhijmkolp1}`, `\eqref{asrdtfyguhijmkolp2}`,
  `\eqref{sdrftgyhunijmko,l}`, `\eqref{ytguhinjomkpl,ò.CDHBNJM}`, `\eqref{lkoftnjbhgvcfdx}`, and
  `\eqref{gtuhijomkp,l}`).

## Formalization Notes

* **Standalone statement of Lemma 5.2 (`\label{barrieradasopra}`, `JULY_31.tex` lines 2000–2018,
  `arXiv:2607.05610v2`)**: At line 2043 (`\eqref{qòwlwakpmofjnibhcduxjzkmox}`), the proof uses
  `\underline u \le u_0(r)` on `[\varepsilon, s(0) - C_K]` (`\eqref{kolmjopjnhbgyugfcdrtesxzwea}`),
  which is explicitly assumed in Theorem 1.3 (`\label{main3}`, line 544) where Lemma 5.2 is
  invoked, but is omitted from the standalone statement of Lemma 5.2. Without that inner-layer
  bound, `lemma_5_2_subbarrier_init_counterexample` constructs survival-regime parameters and a
  smooth polynomial initial datum satisfying all stated assumptions of Lemma 5.2 for which the
  initial barrier comparison `\phi(r, 0) \le u_0(r)` fails on `[\varepsilon, s(0) - C_K]`. Adding
  `∀ r ∈ Icc P.ε (s 0 - C_K), P.uUnder ≤ u₀ r` makes Lemma 5.2 exact (`lemma_5_2`).
* **Standalone statement of Lemma 5.3 (`\label{barrieradasotto}`, `JULY_31.tex` lines 2094–2102,
  `arXiv:2607.05610v2`)**: At line 2126, the proof writes `\psi(r) \le \underline u \le u_0(r)` on
  `[\varepsilon, s(0)]`, which does not follow from the standing initial bounds
  `\Gamma u_B / \lambda \le u_0(r) \le \overline u` (`\eqref{mainfinal1:DUE}`). In fact,
  `lemma_5_3_subbarrier_init_counterexample` shows that `\psi(r) \le u_0(r)` can fail even under
  all hypotheses of Theorem 1.3, and `lemma_5_3_unguarded_solution_disproof` exhibits survival
  parameters and a smooth polynomial initial profile `u_0` satisfying `\eqref{mainfinal1:DUE}` and
  boundary compatibility `u_0(\varepsilon) = \underline u`, `u_0(s(0)) = \overline u` for which
  every classical radial solution violates
  `\partial_r u(\varepsilon, t) \ge -\sqrt{\lambda}(\underline u - \Gamma u_B / \lambda)` at small
  positive times. Including `\psi(r) \le u_0(r)` (or `\underline u \le u_0(r)`) gives `lemma_5_3`
  and `lemma_5_3_of_uUnder_le`. Moreover, Theorem 1.3 (`theorem_1_3_of_lower_bound`) holds
  verbatim with zero additional hypotheses on `u_0`: Theorem 1.3's stated inner-layer bound and
  outer-layer Lipschitz bound automatically imply `u_0(r) > \Gamma u_B / \lambda` across
  `[\varepsilon, s(0)]` (`equilDensity_lt_u₀_of_outerLayer_lip`), so the steeper exponential
  sub-barrier `\psi_{\alpha_0}` yields the uniform lower gradient bound
  `\partial_r u(\varepsilon, t) \ge -\sqrt{\lambda + \alpha_0}(\underline u - \Gamma u_B / \lambda)`
  (`lemma_5_3_of_gt_equilDensity`), completing the dichotomy proof with `\omega = \sqrt{\lambda +
  \alpha_0}` in `\overline M` (`dichotomyThresholdM`).
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2607_05610

/-! ### Canonical essential supremum derivative bound near the outer boundary -/

/-- Essential supremum norm `\|u_0'\|_{L^\infty([s_0 - C_K, s_0])}` of the spatial derivative of
`u_0` on the outer boundary layer `[s_0 - C_K, s_0]`. -/
def outerLayerDerivSupNorm (s₀ C_K : ℝ) (u₀ : ℝ → ℝ) : ℝ :=
  (eLpNorm (derivWithin u₀ (Icc (s₀ - C_K) s₀)) ∞
    (volume.restrict (Icc (s₀ - C_K) s₀))).toReal

/-- Explicit formula for `outerLayerDerivSupNorm`. -/
theorem outerLayerDerivSupNorm_def (s₀ C_K : ℝ) (u₀ : ℝ → ℝ) :
    outerLayerDerivSupNorm s₀ C_K u₀ =
      (eLpNorm (derivWithin u₀ (Icc (s₀ - C_K) s₀)) ∞
        (volume.restrict (Icc (s₀ - C_K) s₀))).toReal := by
  unfold outerLayerDerivSupNorm
  rfl

/-- Nonnegativity of `outerLayerDerivSupNorm`. -/
theorem outerLayerDerivSupNorm_nonneg (s₀ C_K : ℝ) (u₀ : ℝ → ℝ) :
    0 ≤ outerLayerDerivSupNorm s₀ C_K u₀ := by
  rw [outerLayerDerivSupNorm_def]
  exact ENNReal.toReal_nonneg

/-- On `[s_0 - C_K, s_0] \subseteq [\varepsilon, s_0]` with `C_K > 0`, `derivWithin u_0` relative
to `[s_0 - C_K, s_0]` agrees with `derivWithin u_0` relative to `[\varepsilon, s_0]` and is
continuous on `[s_0 - C_K, s_0]`. -/
theorem derivWithin_outerLayer_eq {ε s₀ C_K : ℝ} {u₀ : ℝ → ℝ}
    (hε : ε ≤ s₀ - C_K) (hCK : 0 < C_K) (hu₀ : ContDiffOn ℝ 1 u₀ (Icc ε s₀)) :
    (∀ r ∈ Icc (s₀ - C_K) s₀,
      derivWithin u₀ (Icc (s₀ - C_K) s₀) r = derivWithin u₀ (Icc ε s₀) r) ∧
    ContinuousOn (derivWithin u₀ (Icc (s₀ - C_K) s₀)) (Icc (s₀ - C_K) s₀) := by
  have hsub : Icc (s₀ - C_K) s₀ ⊆ Icc ε s₀ := Icc_subset_Icc_left hε
  have hlt : s₀ - C_K < s₀ := sub_lt_self s₀ hCK
  have hu₀_sub : ContDiffOn ℝ 1 u₀ (Icc (s₀ - C_K) s₀) := hu₀.mono hsub
  refine ⟨fun r hr ↦ ?_, hu₀_sub.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl⟩
  have hd : HasDerivWithinAt u₀ (derivWithin u₀ (Icc ε s₀) r) (Icc (s₀ - C_K) s₀) r :=
    ((hu₀.differentiableOn one_ne_zero r (hsub hr)).hasDerivWithinAt).mono hsub
  exact hd.derivWithin (uniqueDiffOn_Icc hlt r hr)

/-- Upper bound on the `L^\infty` norm of `derivWithin u_0 (Icc (s_0 - C_K) s_0)` from a pointwise
bound on `[s_0 - C_K, s_0]` when `u_0` is `C^1`. -/
private theorem eLpNorm_outerLayerDeriv_le_of_bound {s₀ C_K C : ℝ} {u₀ : ℝ → ℝ}
    (hCK : 0 < C_K) (hu₀ : ContDiffOn ℝ 1 u₀ (Icc (s₀ - C_K) s₀))
    (hC : ∀ r ∈ Icc (s₀ - C_K) s₀, |derivWithin u₀ (Icc (s₀ - C_K) s₀) r| ≤ C) :
    eLpNorm (derivWithin u₀ (Icc (s₀ - C_K) s₀)) ∞
      (volume.restrict (Icc (s₀ - C_K) s₀)) ≤ ENNReal.ofReal C := by
  have hlt : s₀ - C_K < s₀ := sub_lt_self s₀ hCK
  have hg_cont : ContinuousOn (derivWithin u₀ (Icc (s₀ - C_K) s₀)) (Icc (s₀ - C_K) s₀) :=
    hu₀.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
  rw [eLpNorm_exponent_top (hg_cont.aestronglyMeasurable measurableSet_Icc)]
  refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  exact Real.norm_eq_abs _ ▸ hC r hr

/-- Finiteness of the `L^\infty` norm of `derivWithin u_0 (Icc (s_0 - C_K) s_0)` whenever
`C_K > 0` and `u_0` is `C^1` on `[s_0 - C_K, s_0]`. -/
theorem eLpNorm_outerLayerDeriv_lt_top {s₀ C_K : ℝ} {u₀ : ℝ → ℝ}
    (hCK : 0 < C_K) (hu₀ : ContDiffOn ℝ 1 u₀ (Icc (s₀ - C_K) s₀)) :
    eLpNorm (derivWithin u₀ (Icc (s₀ - C_K) s₀)) ∞
      (volume.restrict (Icc (s₀ - C_K) s₀)) < ∞ := by
  have hlt : s₀ - C_K < s₀ := sub_lt_self s₀ hCK
  have hg_cont : ContinuousOn (derivWithin u₀ (Icc (s₀ - C_K) s₀)) (Icc (s₀ - C_K) s₀) :=
    hu₀.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  refine (eLpNorm_outerLayerDeriv_le_of_bound (C := M) hCK hu₀ fun r hr ↦ ?_).trans_lt
    ENNReal.ofReal_lt_top
  exact Real.norm_eq_abs _ ▸ hM r hr

/-- Every point of `[s_0 - C_K, s_0]` satisfies
`|derivWithin u_0 (Icc (s_0 - C_K) s_0) r| \le outerLayerDerivSupNorm s_0 C_K u_0` when `C_K > 0`
and `u_0` is `C^1` on `[s_0 - C_K, s_0]`. -/
theorem abs_derivWithin_le_outerLayerDerivSupNorm {s₀ C_K : ℝ} {u₀ : ℝ → ℝ}
    (hCK : 0 < C_K) (hu₀ : ContDiffOn ℝ 1 u₀ (Icc (s₀ - C_K) s₀))
    {r₀ : ℝ} (hr₀ : r₀ ∈ Icc (s₀ - C_K) s₀) :
    |derivWithin u₀ (Icc (s₀ - C_K) s₀) r₀| ≤ outerLayerDerivSupNorm s₀ C_K u₀ := by
  set J := Icc (s₀ - C_K) s₀
  set g := derivWithin u₀ J
  set L := outerLayerDerivSupNorm s₀ C_K u₀
  have hlt : s₀ - C_K < s₀ := sub_lt_self s₀ hCK
  have hg_cont : ContinuousOn g J :=
    hu₀.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
  have hfin : eLpNorm g ∞ (volume.restrict J) < ∞ := eLpNorm_outerLayerDeriv_lt_top hCK hu₀
  have hL_nonneg : 0 ≤ L := outerLayerDerivSupNorm_nonneg s₀ C_K u₀
  by_contra hgt
  push Not at hgt
  have hgap : 0 < (|g r₀| - L) / 2 := by linarith
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousWithinAt_iff.mp (hg_cont.abs r₀ hr₀) ((|g r₀| - L) / 2) hgap
  set a' := max (s₀ - C_K) (r₀ - δ / 2)
  set b' := min s₀ (r₀ + δ / 2)
  have ha'b' : a' < b' :=
    max_lt (lt_min hlt (by linarith [hr₀.1])) (lt_min (by linarith [hr₀.2]) (by linarith))
  have hsub_J : Icc a' b' ⊆ J := fun r hr ↦
    ⟨(le_max_left _ _).trans hr.1, hr.2.trans (min_le_left _ _)⟩
  have hgt_on : ∀ r ∈ Icc a' b', L < |g r| := by
    intro r hr
    have hdist : dist r r₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [(le_max_right (s₀ - C_K) (r₀ - δ / 2)).trans hr.1],
        by linarith [hr.2.trans (min_le_right s₀ (r₀ + δ / 2))]⟩
    have hclose := hδ (hsub_J hr) hdist
    rw [Real.dist_eq] at hclose
    linarith [(abs_lt.mp hclose).1]
  have hae : ∀ᵐ r ∂(volume.restrict J), ‖g r‖ₑ ≤ ENNReal.ofReal L := by
    have h0 : eLpNormEssSup g (volume.restrict J) = ENNReal.ofReal L := by
      rw [← eLpNorm_exponent_top (hg_cont.aestronglyMeasurable measurableSet_Icc)]
      exact (ENNReal.ofReal_toReal hfin.ne).symm
    simpa only [h0] using ae_le_eLpNormEssSup (f := g) (μ := volume.restrict J)
  have hzero : (volume.restrict J) {r | ¬ ‖g r‖ₑ ≤ ENNReal.ofReal L} = 0 := ae_iff.mp hae
  have hsub_bad : Icc a' b' ⊆ {r | ¬ ‖g r‖ₑ ≤ ENNReal.ofReal L} := by
    intro r hr
    simp only [mem_ofPred_eq, not_le]
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact (ENNReal.ofReal_lt_ofReal_iff (hL_nonneg.trans_lt (hgt_on r hr))).mpr (hgt_on r hr)
  have hvol_pos : 0 < (volume.restrict J) (Icc a' b') := by
    rw [Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hsub_J, Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ha'b')
  exact absurd (measure_mono_null hsub_bad hzero) hvol_pos.ne'

/-- Conversion of the `ℝ≥0∞` outer-layer Lipschitz condition into the real inequality
`C_K * outerLayerDerivSupNorm s_0 C_K u_0 < \overline u - \Gamma u_B / \lambda`. -/
theorem outerLayerDerivSupNorm_lt_of_eLpNorm_lt {P : AngiogenesisParams} {s₀ C_K : ℝ}
    {u₀ : ℝ → ℝ} (hsurv : P.HasSurvivalRegime) (hCK_pos : 0 < C_K)
    (hu₀_lip : eLpNorm (derivWithin u₀ (Icc (s₀ - C_K) s₀)) ∞
      (volume.restrict (Icc (s₀ - C_K) s₀)) <
        ENNReal.ofReal ((P.lam * P.uOver - P.Γ * P.uB) / (P.lam * C_K))) :
    outerLayerDerivSupNorm s₀ C_K u₀ < (P.uOver - P.equilDensity) / C_K ∧
    0 < P.uOver - P.equilDensity - C_K * outerLayerDerivSupNorm s₀ C_K u₀ := by
  have hrhs_eq : (P.lam * P.uOver - P.Γ * P.uB) / (P.lam * C_K) =
      (P.uOver - P.equilDensity) / C_K := by
    rw [AngiogenesisParams.equilDensity_def]
    have hlam : P.lam ≠ 0 := P.lam_pos.ne'
    have hCK : C_K ≠ 0 := hCK_pos.ne'
    field_simp [hlam, hCK]
  rw [hrhs_eq] at hu₀_lip
  have hpos_rhs : 0 < (P.uOver - P.equilDensity) / C_K :=
    div_pos hsurv.uOver_sub_equilDensity_pos hCK_pos
  have hfin : eLpNorm (derivWithin u₀ (Icc (s₀ - C_K) s₀)) ∞
      (volume.restrict (Icc (s₀ - C_K) s₀)) ≠ ⊤ :=
    (hu₀_lip.trans ENNReal.ofReal_lt_top).ne
  have hlt : outerLayerDerivSupNorm s₀ C_K u₀ < (P.uOver - P.equilDensity) / C_K := by
    rw [outerLayerDerivSupNorm_def, ← ENNReal.toReal_ofReal hpos_rhs.le]
    exact (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hu₀_lip
  have hmul : C_K * outerLayerDerivSupNorm s₀ C_K u₀ < P.uOver - P.equilDensity := by
    have h1 := (lt_div_iff₀ hCK_pos).mp hlt
    linarith
  exact ⟨hlt, sub_pos.mpr hmul⟩

/-- Mean-value increment bound `u_0(s_0) - u_0(r) \le L (s_0 - r)` across `[s_0 - C_K, s_0]`. -/
private theorem sub_le_outerLayerDerivSupNorm_mul {s₀ C_K : ℝ} {u₀ : ℝ → ℝ}
    (hCK : 0 < C_K) (hu₀ : ContDiffOn ℝ 1 u₀ (Icc (s₀ - C_K) s₀))
    {r : ℝ} (hr : r ∈ Icc (s₀ - C_K) s₀) :
    u₀ s₀ - u₀ r ≤ outerLayerDerivSupNorm s₀ C_K u₀ * (s₀ - r) := by
  rcases eq_or_lt_of_le hr.2 with rfl | hr_lt
  · simp
  · have hsub : Icc r s₀ ⊆ Icc (s₀ - C_K) s₀ := Icc_subset_Icc_left hr.1
    have hcont : ContinuousOn u₀ (Icc r s₀) := hu₀.continuousOn.mono hsub
    have hdiff : DifferentiableOn ℝ u₀ (Ioo r s₀) := fun x hx ↦
      ((hu₀.differentiableOn one_ne_zero x (hsub (Ioo_subset_Icc_self hx))).differentiableAt
        (Icc_mem_nhds (lt_of_le_of_lt hr.1 hx.1) hx.2)).differentiableWithinAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope u₀ hr_lt hcont hdiff
    have hc_J : c ∈ Icc (s₀ - C_K) s₀ := hsub (Ioo_subset_Icc_self hc_mem)
    have hdw_eq : derivWithin u₀ (Icc (s₀ - C_K) s₀) c = deriv u₀ c :=
      derivWithin_of_mem_nhds (Icc_mem_nhds (lt_of_le_of_lt hr.1 hc_mem.1) hc_mem.2)
    have habs := abs_derivWithin_le_outerLayerDerivSupNorm hCK hu₀ hc_J
    rw [hdw_eq] at habs
    have hle_c : deriv u₀ c ≤ outerLayerDerivSupNorm s₀ C_K u₀ := (le_abs_self _).trans habs
    rw [hc_eq, div_le_iff₀ (sub_pos.mpr hr_lt)] at hle_c
    exact hle_c

/-! ### Uniform upper gradient bound at the moving tumor boundary -/

/-- Steepness parameter `\beta` controlling the exponential lower barrier near the moving tumor
boundary `r = s(t)`. -/
def outerGradientBoundBeta (P : AngiogenesisParams) (κ C_K S s₀ : ℝ) (u₀ : ℝ → ℝ) : ℝ :=
  let L := outerLayerDerivSupNorm s₀ C_K u₀
  max (max ((κ * S + Real.sqrt ((κ * S) ^ 2 + 4 * P.lam)) / 2)
      ((1 / C_K) * Real.log ((P.uOver - P.equilDensity) / (P.uUnder - P.equilDensity))))
    (L / (P.uOver - P.equilDensity - C_K * L))

/-- Explicit formula for `outerGradientBoundBeta`. -/
theorem outerGradientBoundBeta_def (P : AngiogenesisParams) (κ C_K S s₀ : ℝ) (u₀ : ℝ → ℝ) :
    outerGradientBoundBeta P κ C_K S s₀ u₀ =
      let L := outerLayerDerivSupNorm s₀ C_K u₀
      max (max ((κ * S + Real.sqrt ((κ * S) ^ 2 + 4 * P.lam)) / 2)
          ((1 / C_K) * Real.log ((P.uOver - P.equilDensity) / (P.uUnder - P.equilDensity))))
        (L / (P.uOver - P.equilDensity - C_K * L)) := by
  unfold outerGradientBoundBeta
  rfl

/-- Strict positivity of `outerGradientBoundBeta`. -/
theorem outerGradientBoundBeta_pos (P : AngiogenesisParams) (κ C_K S s₀ : ℝ) (u₀ : ℝ → ℝ) :
    0 < outerGradientBoundBeta P κ C_K S s₀ u₀ := by
  rw [outerGradientBoundBeta_def]
  have hsq_lt : (κ * S) ^ 2 < (κ * S) ^ 2 + 4 * P.lam := by linarith [P.lam_pos]
  have hsqrt_gt : |κ * S| < Real.sqrt ((κ * S) ^ 2 + 4 * P.lam) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  have hterm1 : 0 < (κ * S + Real.sqrt ((κ * S) ^ 2 + 4 * P.lam)) / 2 := by
    linarith [neg_abs_le (κ * S)]
  exact hterm1.trans_le (le_max_of_le_left (le_max_left _ _))

/-- Uniform upper bound `\partial_r u(s(t), t) \le \beta(\overline u - \Gamma u_B / \lambda)` at
the moving outer boundary `r = s(t)` for all `t > 0` whenever the viable shell thickness stays at
least `C_K > 0`, the boundary velocity satisfies `\dot s(t) \ge -S`, `u_0 \ge \underline u` on
`[\varepsilon, s(0) - C_K]`, and the outer-layer derivative norm of `u_0` is strictly below
`(\lambda \overline u - \Gamma u_B) / (\lambda C_K)`. -/
theorem lemma_5_2 {P : AngiogenesisParams} {κ C_K S : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsurv : P.HasSurvivalRegime)
    (hsol : IsClassicalRadialSolution P κ u₀ u s)
    (hCK_pos : 0 < C_K) (hs_ge : ∀ t ≥ 0, C_K ≤ s t - P.ε)
    (hu₀_inner : ∀ r ∈ Icc P.ε (s 0 - C_K), P.uUnder ≤ u₀ r)
    (hu₀_lip : eLpNorm (derivWithin u₀ (Icc (s 0 - C_K) (s 0))) ∞
      (volume.restrict (Icc (s 0 - C_K) (s 0))) <
        ENNReal.ofReal ((P.lam * P.uOver - P.Γ * P.uB) / (P.lam * C_K)))
    (hS_pos : 0 < S) (hs_deriv : ∀ t > 0, -S ≤ deriv s t) :
    ∀ t > 0, derivWithin (fun r ↦ u r t) (Icc P.ε (s t)) (s t) ≤
      outerGradientBoundBeta P κ C_K S (s 0) u₀ * (P.uOver - P.equilDensity) := by
  set β := outerGradientBoundBeta P κ C_K S (s 0) u₀
  set L := outerLayerDerivSupNorm (s 0) C_K u₀
  have hβ_pos : 0 < β := by
    have hκS : 0 < κ * S := mul_pos hsol.κ_pos hS_pos
    have hsq_pos : 0 < Real.sqrt ((κ * S) ^ 2 + 4 * P.lam) :=
      Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (κ * S), P.lam_pos])
    have hr_pos : 0 < (κ * S + Real.sqrt ((κ * S) ^ 2 + 4 * P.lam)) / 2 :=
      half_pos (add_pos hκS hsq_pos)
    dsimp only [β]
    rw [outerGradientBoundBeta_def]
    exact hr_pos.trans_le (le_max_of_le_left (le_max_left _ _))
  have hs_gt : ∀ τ ≥ 0, P.ε < s τ := fun τ hτ ↦ by linarith [hs_ge τ hτ]
  have hε_le_sub : P.ε ≤ s 0 - C_K := by linarith [hs_ge 0 le_rfl]
  have hu₀_sub_cd : ContDiffOn ℝ 1 u₀ (Icc (s 0 - C_K) (s 0)) :=
    hsol.contDiffOn_u₀.mono (Icc_subset_Icc_left hε_le_sub)
  obtain ⟨_, hden_pos⟩ := outerLayerDerivSupNorm_lt_of_eLpNorm_lt hsurv hCK_pos hu₀_lip
  let φ : ℝ → ℝ → ℝ := fun r τ ↦
    P.equilDensity + (P.uOver - P.equilDensity) * Real.exp (-β * (s τ - r))
  -- Decay below `uUnder` whenever `C_K ≤ s τ - r`.
  have hφ_le_uUnder : ∀ r τ : ℝ, C_K ≤ s τ - r → φ r τ ≤ P.uUnder := by
    intro r τ hdist
    have hβ_ge : (1 / C_K) *
        Real.log ((P.uOver - P.equilDensity) / (P.uUnder - P.equilDensity)) ≤ β := by
      dsimp only [β]
      rw [outerGradientBoundBeta_def]
      exact le_max_of_le_left (le_max_right _ _)
    have hmul1 : Real.log ((P.uOver - P.equilDensity) / (P.uUnder - P.equilDensity)) ≤
        β * C_K := by
      have h0 := mul_le_mul_of_nonneg_right hβ_ge hCK_pos.le
      field_simp [hCK_pos.ne'] at h0
      linarith
    have hmul2 : -β * (s τ - r) ≤
        -Real.log ((P.uOver - P.equilDensity) / (P.uUnder - P.equilDensity)) := by
      nlinarith
    have hexp : Real.exp (-β * (s τ - r)) ≤
        (P.uUnder - P.equilDensity) / (P.uOver - P.equilDensity) := by
      calc Real.exp (-β * (s τ - r))
          ≤ Real.exp (-Real.log ((P.uOver - P.equilDensity) / (P.uUnder - P.equilDensity))) :=
            Real.exp_le_exp.mpr hmul2
        _ = (P.uUnder - P.equilDensity) / (P.uOver - P.equilDensity) := by
            rw [Real.exp_neg, Real.exp_log
              (div_pos hsurv.uOver_sub_equilDensity_pos hsurv.uUnder_sub_equilDensity_pos),
              inv_div]
    have hprod := mul_le_mul_of_nonneg_left hexp hsurv.uOver_sub_equilDensity_pos.le
    rw [mul_div_cancel₀ _ hsurv.uOver_sub_equilDensity_pos.ne'] at hprod
    dsimp only [φ]
    linarith
  -- Quadratic root inequality `κ S β - β² + λ ≤ 0`.
  have hquad_nonpos : κ * S * β - β ^ 2 + P.lam ≤ 0 := by
    set rPlus := (κ * S + Real.sqrt ((κ * S) ^ 2 + 4 * P.lam)) / 2
    set rMinus := (κ * S - Real.sqrt ((κ * S) ^ 2 + 4 * P.lam)) / 2
    have hβ_ge_rPlus : rPlus ≤ β := by
      dsimp only [β, rPlus]
      rw [outerGradientBoundBeta_def]
      exact le_max_of_le_left (le_max_left _ _)
    have hdisc_pos : 0 ≤ (κ * S) ^ 2 + 4 * P.lam := by nlinarith [sq_nonneg (κ * S), P.lam_pos]
    have hsq : Real.sqrt ((κ * S) ^ 2 + 4 * P.lam) ^ 2 = (κ * S) ^ 2 + 4 * P.lam :=
      Real.sq_sqrt hdisc_pos
    have hrMinus_neg : rMinus < 0 := by
      have hlt : κ * S < Real.sqrt ((κ * S) ^ 2 + 4 * P.lam) := by
        refine (le_abs_self _).trans_lt ?_
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [P.lam_pos])
      dsimp only [rMinus]
      linarith
    have hfac : κ * S * β - β ^ 2 + P.lam = -(β - rPlus) * (β - rMinus) := by
      dsimp only [rPlus, rMinus]
      linear_combination -(1 / 4 : ℝ) * hsq
    rw [hfac]
    nlinarith
  -- Initial condition `φ r 0 ≤ u₀ r` across `[ε, s 0]`.
  have hφ_ic : ∀ r ∈ Icc P.ε (s 0), φ r 0 ≤ u₀ r := by
    intro r hr
    rcases le_or_gt r (s 0 - C_K) with hr_in | hr_out
    · exact (hφ_le_uUnder r 0 (by linarith)).trans (hu₀_inner r ⟨hr.1, hr_in⟩)
    · have hr_J : r ∈ Icc (s 0 - C_K) (s 0) := ⟨hr_out.le, hr.2⟩
      have hmvt := sub_le_outerLayerDerivSupNorm_mul hCK_pos hu₀_sub_cd hr_J
      rw [hsol.u₀_s_zero_eq] at hmvt
      have hβ_ge_lip : L / (P.uOver - P.equilDensity - C_K * L) ≤ β := by
        dsimp only [β, L]
        rw [outerGradientBoundBeta_def]
        exact le_max_right _ _
      have hL_le : L * (1 + β * C_K) ≤ β * (P.uOver - P.equilDensity) := by
        have h0 := (div_le_iff₀ hden_pos).mp hβ_ge_lip
        linarith
      set x := β * (s 0 - r)
      have hx_nonneg : 0 ≤ x := mul_nonneg hβ_pos.le (sub_nonneg.mpr hr.2)
      have h1x_pos : 0 < 1 + x := by linarith
      have hexp_bound : (1 + x) * Real.exp (-x) ≤ 1 := by
        have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-x)).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
      have hx_le : x ≤ (1 + x) * (1 - Real.exp (-x)) := by linarith
      have hL_nonneg : 0 ≤ L := outerLayerDerivSupNorm_nonneg (s 0) C_K u₀
      have h1x_le : L * (1 + x) ≤ β * (P.uOver - P.equilDensity) := by
        have hsr_le : s 0 - r ≤ C_K := by linarith
        have hbx : 1 + x ≤ 1 + β * C_K := by dsimp only [x]; nlinarith
        exact (mul_le_mul_of_nonneg_left hbx hL_nonneg).trans hL_le
      have hmul_1x : (L * (s 0 - r)) * (1 + x) ≤
          ((P.uOver - P.equilDensity) * (1 - Real.exp (-x))) * (1 + x) := by
        have hsr : 0 ≤ s 0 - r := sub_nonneg.mpr hr.2
        have hΔ : 0 ≤ P.uOver - P.equilDensity := hsurv.uOver_sub_equilDensity_pos.le
        calc (L * (s 0 - r)) * (1 + x)
            = (L * (1 + x)) * (s 0 - r) := by ring
          _ ≤ (β * (P.uOver - P.equilDensity)) * (s 0 - r) :=
              mul_le_mul_of_nonneg_right h1x_le hsr
          _ = (P.uOver - P.equilDensity) * x := by dsimp only [x]; ring
          _ ≤ (P.uOver - P.equilDensity) * ((1 + x) * (1 - Real.exp (-x))) :=
              mul_le_mul_of_nonneg_left hx_le hΔ
          _ = ((P.uOver - P.equilDensity) * (1 - Real.exp (-x))) * (1 + x) := by ring
      have hLsr : L * (s 0 - r) ≤ (P.uOver - P.equilDensity) * (1 - Real.exp (-x)) :=
        le_of_mul_le_mul_right hmul_1x h1x_pos
      dsimp only [φ]
      have harg : -β * (s 0 - r) = -x := by dsimp only [x]; ring
      rw [harg]
      linarith
  -- Spatial derivatives of `φ`.
  have hφ_d1 : ∀ τ r : ℝ, HasDerivAt (fun ρ ↦ φ ρ τ)
      (β * (P.uOver - P.equilDensity) * Real.exp (-β * (s τ - r))) r := by
    intro τ r
    have hlin : HasDerivAt (fun ρ ↦ -β * (s τ - ρ)) β r := by
      refine (((hasDerivAt_id' r).const_sub (s τ)).const_mul (-β)).congr_deriv ?_
      ring
    refine (((Real.hasDerivAt_exp _).comp r hlin).const_mul
      (P.uOver - P.equilDensity)).const_add P.equilDensity |>.congr_deriv ?_
    ring
  have hφ_d2 : ∀ τ r : ℝ, HasDerivAt (deriv (fun ρ ↦ φ ρ τ))
      (β ^ 2 * (P.uOver - P.equilDensity) * Real.exp (-β * (s τ - r))) r := by
    intro τ r
    have hd1_eq : deriv (fun ρ ↦ φ ρ τ) = fun ρ ↦
        β * (P.uOver - P.equilDensity) * Real.exp (-β * (s τ - ρ)) := by
      funext ρ
      exact (hφ_d1 τ ρ).deriv
    rw [hd1_eq]
    have hlin : HasDerivAt (fun ρ ↦ -β * (s τ - ρ)) β r := by
      refine (((hasDerivAt_id' r).const_sub (s τ)).const_mul (-β)).congr_deriv ?_
      ring
    refine (((Real.hasDerivAt_exp _).comp r hlin).const_mul
      (β * (P.uOver - P.equilDensity))).congr_deriv ?_
    ring
  intro t ht
  have hst : P.ε < s t := hs_gt t ht.le
  have hs_cont : ContinuousOn s (Icc 0 t) := hsol.continuousOn_s.mono Icc_subset_Ici_self
  let dom : Set (ℝ × ℝ) := {p | p.2 ∈ Icc 0 t ∧ p.1 ∈ Icc P.ε (s p.2)}
  have hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) dom :=
    hsol.continuousOn_u.mono fun p hp ↦ ⟨hp.1.1, hs_gt p.2 hp.1.1, hp.2.1, hp.2.2⟩
  have hφ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ φ p.1 p.2) dom := by
    have hs_snd : ContinuousOn (fun p : ℝ × ℝ ↦ s p.2) dom :=
      hs_cont.comp continuous_snd.continuousOn fun _ hp ↦ hp.1
    have harg : ContinuousOn (fun p : ℝ × ℝ ↦ -β * (s p.2 - p.1)) dom :=
      continuousOn_const.mul (hs_snd.sub continuous_fst.continuousOn)
    exact continuousOn_const.add
      (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn harg))
  have hφ_dt : ∀ τ > 0, ∀ r : ℝ, HasDerivAt (fun θ ↦ φ r θ)
      (-β * deriv s τ * (P.uOver - P.equilDensity) * Real.exp (-β * (s τ - r))) τ := by
    intro τ hτ r
    have hs_d := (hsol.differentiableAt_s hτ).hasDerivAt
    have hlin : HasDerivAt (fun θ ↦ -β * (s θ - r)) (-β * deriv s τ) τ := by
      refine ((hs_d.sub_const r).const_mul (-β)).congr_deriv ?_
      ring
    refine (((Real.hasDerivAt_exp _).comp τ hlin).const_mul
      (P.uOver - P.equilDensity)).const_add P.equilDensity |>.congr_deriv ?_
    ring
  have hcomp : ∀ r ∈ Icc P.ε (s t), φ r t ≤ u r t :=
    parabolic_sub_super_comparison_radial (T₀ := 0) (T₁ := t) (r₁ := P.ε) (κ := κ) (s := s)
      (c := fun _ _ ↦ P.lam) (v := φ) (u := u)
      ht.le hsol.κ_pos hs_cont (fun _ _ _ _ ↦ P.lam_pos.le) hφ_cont hu_cont
      (fun r hr ↦ by rw [hsol.ic_eq r hr]; exact hφ_ic r hr)
      (fun τ hτ ↦ by
        have hsτ := hs_gt τ hτ.1.le
        rw [hsol.bc_inner τ hτ.1.le hsτ, hsol.bc_outer τ hτ.1.le hsτ]
        refine ⟨hφ_le_uUnder P.ε τ (hs_ge τ hτ.1.le), ?_⟩
        simp [φ])
      (fun τ _ r _ ↦ (hφ_d1 τ r).differentiableAt)
      (fun τ hτ r hr ↦ (hsol.contDiffAt_r_two τ hτ.1 r hr).differentiableAt (by norm_num))
      (fun τ _ r _ ↦ (hφ_d2 τ r).differentiableAt)
      (fun τ hτ r hr ↦ ((hsol.contDiffAt_r_two τ hτ.1 r hr).derivWithin
        (m := 1) (by norm_num)).differentiableAt (by norm_num))
      (fun τ hτ r _ ↦ (hφ_dt τ hτ.1 r).differentiableAt)
      (fun τ hτ r hr ↦ hsol.differentiableAt_t τ hτ.1 r hr)
      (fun τ hτ r hr ↦ by
        rw [(hφ_dt τ hτ.1 r).deriv, (hφ_d2 τ r).deriv]
        have hpde := hsol.pde_eq τ hτ.1 r hr
        have hlam : P.lam * P.equilDensity = P.Γ * P.uB := by
          rw [AngiogenesisParams.equilDensity_def, mul_div_cancel₀ _ P.lam_pos.ne']
        have hds := hs_deriv τ hτ.1
        have hκβ_pos : 0 < κ * β := mul_pos hsol.κ_pos hβ_pos
        have hκβ : -κ * β * deriv s τ ≤ κ * S * β := by nlinarith
        have hcoef : -κ * β * deriv s τ - β ^ 2 + P.lam ≤ 0 := by linarith
        have hw_pos : 0 < (P.uOver - P.equilDensity) * Real.exp (-β * (s τ - r)) :=
          mul_pos hsurv.uOver_sub_equilDensity_pos (Real.exp_pos _)
        have hprod : (-κ * β * deriv s τ - β ^ 2 + P.lam) *
            ((P.uOver - P.equilDensity) * Real.exp (-β * (s τ - r))) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hcoef hw_pos.le
        dsimp only [φ]
        linarith)
      t ⟨ht.le, le_rfl⟩
  -- Left-hand difference quotient at `r = s t`.
  have hdiff_u : DifferentiableWithinAt ℝ (fun r ↦ u r t) (Icc P.ε (s t)) (s t) :=
    hsol.differentiableOn_r t ht.le hst (s t) ⟨hst.le, le_rfl⟩
  have hsl_u : Tendsto (slope (fun r ↦ u r t) (s t)) (𝓝[Icc P.ε (s t) \ {s t}] (s t))
      (𝓝 (derivWithin (fun r ↦ u r t) (Icc P.ε (s t)) (s t))) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hdiff_u.hasDerivWithinAt
  have hsl_φ : Tendsto (slope (fun r ↦ φ r t) (s t)) (𝓝[Icc P.ε (s t) \ {s t}] (s t))
      (𝓝 (β * (P.uOver - P.equilDensity))) := by
    have hd_st : HasDerivWithinAt (fun r ↦ φ r t)
        (β * (P.uOver - P.equilDensity)) (Icc P.ε (s t)) (s t) := by
      simpa using (hφ_d1 t (s t)).hasDerivWithinAt (s := Icc P.ε (s t))
    exact hasDerivWithinAt_iff_tendsto_slope.mp hd_st
  have hnhds_ne : (𝓝[Icc P.ε (s t) \ {s t}] (s t)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    exact closure_mono (s := Ioo P.ε (s t))
      (fun r hr ↦ And.intro (Ioo_subset_Icc_self hr) hr.2.ne)
      (by rw [closure_Ioo hst.ne]; exact ⟨hst.le, le_rfl⟩)
  refine tendsto_le_of_eventuallyLE hsl_u hsl_φ ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr_lt : r < s t := lt_of_le_of_ne hr.1.2 hr.2
  have hst_sub_pos : 0 < s t - r := sub_pos.mpr hr_lt
  have hφ_st : φ (s t) t = P.uOver := by simp [φ]
  rw [slope_def_field, slope_def_field, hsol.bc_outer t ht.le hst, hφ_st]
  have h1 : (u r t - P.uOver) / (r - s t) = (P.uOver - u r t) / (s t - r) := by
    field_simp [hst_sub_pos.ne', (sub_ne_zero.mpr hr_lt.ne)]
    ring
  have h2 : (φ r t - P.uOver) / (r - s t) = (P.uOver - φ r t) / (s t - r) := by
    field_simp [hst_sub_pos.ne', (sub_ne_zero.mpr hr_lt.ne)]
    ring
  rw [h1, h2]
  exact div_le_div_of_nonneg_right (by linarith [hcomp r hr.1]) hst_sub_pos.le

/-! ### Uniform lower gradient bounds at the necrotic-core interface -/

/-- General uniform lower bound `\partial_r u(\varepsilon, t) \ge -\sqrt{\lambda + \alpha}
(\underline u - \Gamma u_B / \lambda)` for any steepness `\alpha \ge 0` whose stationary
exponential sub-barrier `\psi_\alpha` lies below `u_0` across `[\varepsilon, s(0)]`. -/
theorem inner_radial_deriv_ge_of_subbarrier {P : AngiogenesisParams} {κ α : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime) (hα : 0 ≤ α)
    (hsol : IsClassicalRadialSolution P κ u₀ u s)
    (hu₀_sub : ∀ r ∈ Icc P.ε (s 0), kappaIndepSubBarrier P α r ≤ u₀ r) :
    ∀ t > 0, -Real.sqrt (P.lam + α) * (P.uUnder - P.equilDensity) ≤
      derivWithin (fun r ↦ u r t) (Icc P.ε (s t)) P.ε := by
  have hlower : ∀ r ∈ Icc P.ε (s 0), P.equilDensity ≤ u₀ r := by
    intro r hr
    refine (le_add_of_nonneg_right ?_).trans
      (by rw [← kappaIndepSubBarrier_def]; exact hu₀_sub r hr)
    exact mul_nonneg hsurv.uUnder_sub_equilDensity_pos.le (Real.exp_pos _).le
  have hs_gt : ∀ τ ≥ 0, P.ε < s τ := eps_lt_radius_of_lower hsurv hsol hlower
  intro t ht
  have hst : P.ε < s t := hs_gt t ht.le
  have hs_cont : ContinuousOn s (Icc 0 t) := hsol.continuousOn_s.mono Icc_subset_Ici_self
  have hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2)
      {p | p.2 ∈ Icc 0 t ∧ p.1 ∈ Icc P.ε (s p.2)} :=
    hsol.continuousOn_u.mono fun p hp ↦ ⟨hp.1.1, hs_gt p.2 hp.1.1, hp.2.1, hp.2.2⟩
  have hψ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ kappaIndepSubBarrier P α p.1)
      {p | p.2 ∈ Icc 0 t ∧ p.1 ∈ Icc P.ε (s p.2)} :=
    (contDiff_kappaIndepSubBarrier P α (n := 1)).continuous.comp continuous_fst |>.continuousOn
  have hcomp : ∀ r ∈ Icc P.ε (s t), kappaIndepSubBarrier P α r ≤ u r t :=
    parabolic_sub_super_comparison_radial (T₀ := 0) (T₁ := t) (r₁ := P.ε) (κ := κ) (s := s)
      (c := fun _ _ ↦ P.lam) (v := fun r _ ↦ kappaIndepSubBarrier P α r) (u := u)
      ht.le hsol.κ_pos hs_cont (fun _ _ _ _ ↦ P.lam_pos.le) hψ_cont hu_cont
      (fun r hr ↦ by rw [hsol.ic_eq r hr]; exact hu₀_sub r hr)
      (fun τ hτ ↦ by
        have hsτ := hs_gt τ hτ.1.le
        rw [hsol.bc_inner τ hτ.1.le hsτ, hsol.bc_outer τ hτ.1.le hsτ, kappaIndepSubBarrier_eps]
        exact ⟨le_rfl, (kappaIndepSubBarrier_le_uUnder P hsurv hα hsτ.le).trans hsurv.2.2.le⟩)
      (fun _ _ r _ ↦ (contDiff_kappaIndepSubBarrier P α (n := 1)).differentiable one_ne_zero r)
      (fun τ hτ r hr ↦ (hsol.contDiffAt_r_two τ hτ.1 r hr).differentiableAt (by norm_num))
      (fun _ _ r _ ↦ (((contDiff_kappaIndepSubBarrier P α (n := 2)).contDiffAt).derivWithin
        (m := 1) (by norm_num)).differentiableAt (by norm_num))
      (fun τ hτ r hr ↦ ((hsol.contDiffAt_r_two τ hτ.1 r hr).derivWithin
        (m := 1) (by norm_num)).differentiableAt (by norm_num))
      (fun _ _ _ _ ↦ differentiableAt_const _)
      (fun τ hτ r hr ↦ hsol.differentiableAt_t τ hτ.1 r hr)
      (fun τ hτ r hr ↦ by
        simp only [deriv_const', mul_zero]
        have hpde := hsol.pde_eq τ hτ.1 r hr
        have hode := kappaIndepSubBarrier_ode P hα r
        have hexp_nonneg : 0 ≤ α * (P.uUnder - P.equilDensity) *
            Real.exp (-Real.sqrt (P.lam + α) * (r - P.ε)) :=
          mul_nonneg (mul_nonneg hα hsurv.uUnder_sub_equilDensity_pos.le) (Real.exp_pos _).le
        linarith)
      t ⟨ht.le, le_rfl⟩
  have hdiff_u : DifferentiableWithinAt ℝ (fun r ↦ u r t) (Icc P.ε (s t)) P.ε :=
    hsol.differentiableOn_r t ht.le hst P.ε ⟨le_rfl, hst.le⟩
  have hsl_u : Tendsto (slope (fun r ↦ u r t) P.ε) (𝓝[Icc P.ε (s t) \ {P.ε}] P.ε)
      (𝓝 (derivWithin (fun r ↦ u r t) (Icc P.ε (s t)) P.ε)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hdiff_u.hasDerivWithinAt
  have hsl_ψ : Tendsto (slope (kappaIndepSubBarrier P α) P.ε) (𝓝[Icc P.ε (s t) \ {P.ε}] P.ε)
      (𝓝 (-Real.sqrt (P.lam + α) * (P.uUnder - P.equilDensity))) := by
    have hd : HasDerivWithinAt (kappaIndepSubBarrier P α)
        (-Real.sqrt (P.lam + α) * (P.uUnder - P.equilDensity)) (Icc P.ε (s t)) P.ε := by
      refine ((hasDerivAt_kappaIndepSubBarrier P α P.ε).congr_deriv ?_).hasDerivWithinAt
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
      ring
    exact hasDerivWithinAt_iff_tendsto_slope.mp hd
  have hnhds_ne : (𝓝[Icc P.ε (s t) \ {P.ε}] P.ε).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    exact closure_mono (s := Ioo P.ε (s t))
      (fun r hr ↦ And.intro (Ioo_subset_Icc_self hr) hr.1.ne')
      (by rw [closure_Ioo hst.ne]; exact ⟨le_rfl, hst.le⟩)
  refine tendsto_le_of_eventuallyLE hsl_ψ hsl_u ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [slope_def_field, slope_def_field, hsol.bc_inner t ht.le hst, kappaIndepSubBarrier_eps]
  exact div_le_div_of_nonneg_right (by linarith [hcomp r hr.1]) (sub_nonneg.mpr hr.1.1)

/-- Uniform lower bound `\partial_r u(\varepsilon, t) \ge -\sqrt{\lambda}
(\underline u - \Gamma u_B / \lambda)` for all `t > 0` when the initial profile dominates the
exact stationary exponential subsolution `\Gamma u_B / \lambda + (\underline u - \Gamma u_B /
\lambda) e^{-\sqrt{\lambda}(r - \varepsilon)}` across `[\varepsilon, s(0)]`. -/
theorem lemma_5_3 {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hsol : IsClassicalRadialSolution P κ u₀ u s)
    (hu₀_sub : ∀ r ∈ Icc P.ε (s 0),
      P.equilDensity + (P.uUnder - P.equilDensity) *
        Real.exp (-Real.sqrt P.lam * (r - P.ε)) ≤ u₀ r) :
    ∀ t > 0, -Real.sqrt P.lam * (P.uUnder - P.equilDensity) ≤
      derivWithin (fun r ↦ u r t) (Icc P.ε (s t)) P.ε := by
  have h0 := inner_radial_deriv_ge_of_subbarrier (α := 0) hsurv le_rfl hsol fun r hr ↦ by
    rw [kappaIndepSubBarrier_def, add_zero]
    exact hu₀_sub r hr
  simpa only [add_zero] using h0

/-- Uniform lower bound `\partial_r u(\varepsilon, t) \ge -\sqrt{\lambda}
(\underline u - \Gamma u_B / \lambda)` whenever `u_0 \ge \underline u` across
`[\varepsilon, s(0)]`. -/
theorem lemma_5_3_of_uUnder_le {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hsol : IsClassicalRadialSolution P κ u₀ u s)
    (hu₀_ge : ∀ r ∈ Icc P.ε (s 0), P.uUnder ≤ u₀ r) :
    ∀ t > 0, -Real.sqrt P.lam * (P.uUnder - P.equilDensity) ≤
      derivWithin (fun r ↦ u r t) (Icc P.ε (s t)) P.ε := by
  refine lemma_5_3 hsurv hsol fun r hr ↦ ?_
  have hle := kappaIndepSubBarrier_le_uUnder P hsurv (α := 0) le_rfl hr.1
  rw [kappaIndepSubBarrier_def, add_zero] at hle
  exact hle.trans (hu₀_ge r hr)

/-- Uniform lower bound `\partial_r u(\varepsilon, t) \ge -\sqrt{\lambda + \alpha_0}
(\underline u - \Gamma u_B / \lambda)` for all `t > 0` assuming only `u_0 > \Gamma u_B / \lambda`
across `[\varepsilon, s(0)]`. -/
theorem lemma_5_3_of_gt_equilDensity {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hsol : IsClassicalRadialSolution P κ u₀ u s)
    (hu₀_gt : ∀ r ∈ Icc P.ε (s 0), P.equilDensity < u₀ r) :
    ∀ t > 0,
      -Real.sqrt (P.lam + kappaIndepBarrierAlpha P (s 0) u₀) * (P.uUnder - P.equilDensity) ≤
        derivWithin (fun r ↦ u r t) (Icc P.ε (s t)) P.ε := by
  have hα_nonneg : 0 ≤ kappaIndepBarrierAlpha P (s 0) u₀ :=
    zero_le_one.trans (one_le_kappaIndepBarrierAlpha P (s 0) u₀)
  exact inner_radial_deriv_ge_of_subbarrier hsurv hα_nonneg hsol
    (kappaIndepSubBarrier_le_init P hsurv hsol.ε_lt_s_zero hsol.contDiffOn_u₀
      hsol.u₀_ε_eq hsol.u₀_s_zero_eq hu₀_gt)

/-! ### Subcritical boundary velocity and radius dichotomy -/

/-- The inner-layer bound `u_0 \ge \underline u` on `[\varepsilon, s(0) - C_K]` together with the
outer-layer Lipschitz bound `\|u_0'\|_{L^\infty([s(0) - C_K, s(0)])} <
(\lambda \overline u - \Gamma u_B) / (\lambda C_K)` automatically ensures strict positivity
`u_0(r) > \Gamma u_B / \lambda` across all of `[\varepsilon, s(0)]`. -/
theorem equilDensity_lt_u₀_of_outerLayer_lip {P : AngiogenesisParams} {κ C_K : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsurv : P.HasSurvivalRegime) (hsol : IsClassicalRadialSolution P κ u₀ u s)
    (hCK_pos : 0 < C_K) (hCK_le : C_K ≤ s 0 - P.ε)
    (hu₀_inner : ∀ r ∈ Icc P.ε (s 0 - C_K), P.uUnder ≤ u₀ r)
    (hu₀_lip : eLpNorm (derivWithin u₀ (Icc (s 0 - C_K) (s 0))) ∞
      (volume.restrict (Icc (s 0 - C_K) (s 0))) <
        ENNReal.ofReal ((P.lam * P.uOver - P.Γ * P.uB) / (P.lam * C_K))) :
    ∀ r ∈ Icc P.ε (s 0), P.equilDensity < u₀ r := by
  have hε_le_sub : P.ε ≤ s 0 - C_K := by linarith
  have hu₀_sub_cd : ContDiffOn ℝ 1 u₀ (Icc (s 0 - C_K) (s 0)) :=
    hsol.contDiffOn_u₀.mono (Icc_subset_Icc_left hε_le_sub)
  obtain ⟨_, hden_pos⟩ := outerLayerDerivSupNorm_lt_of_eLpNorm_lt hsurv hCK_pos hu₀_lip
  have hL_nonneg : 0 ≤ outerLayerDerivSupNorm (s 0) C_K u₀ :=
    outerLayerDerivSupNorm_nonneg (s 0) C_K u₀
  intro r hr
  rcases le_or_gt r (s 0 - C_K) with hr_in | hr_out
  · exact (hsurv.1.trans hsurv.2.1).trans_le (hu₀_inner r ⟨hr.1, hr_in⟩)
  · have hmvt := sub_le_outerLayerDerivSupNorm_mul hCK_pos hu₀_sub_cd ⟨hr_out.le, hr.2⟩
    rw [hsol.u₀_s_zero_eq] at hmvt
    have hsr_lt : s 0 - r < C_K := by linarith
    have hmul_le : outerLayerDerivSupNorm (s 0) C_K u₀ * (s 0 - r) ≤
        C_K * outerLayerDerivSupNorm (s 0) C_K u₀ := by nlinarith
    linarith

/-- Explicit normalized-volume threshold `\overline M` above which a solution with bounded negative
boundary velocity cannot expand from `M` to `M^2` in the subcritical `\kappa`-regime. -/
def dichotomyThresholdM (P : AngiogenesisParams) (κ β ω : ℝ) : ℝ :=
  max (((3 * (β + ω) * (P.uOver - P.equilDensity) / (P.lam * P.uTilde - P.Γ * P.uB) + P.ε) ^ 3 -
      P.ε ^ 3) / 3)
    (1 + 3 * κ * (P.uOver - P.uTilde) / |κ * (P.uOver - P.uTilde) - P.lam / P.μ|)

/-- Explicit formula for `dichotomyThresholdM`. -/
theorem dichotomyThresholdM_def (P : AngiogenesisParams) (κ β ω : ℝ) :
    dichotomyThresholdM P κ β ω =
      max (((3 * (β + ω) * (P.uOver - P.equilDensity) / (P.lam * P.uTilde - P.Γ * P.uB) +
          P.ε) ^ 3 - P.ε ^ 3) / 3)
        (1 + 3 * κ * (P.uOver - P.uTilde) / |κ * (P.uOver - P.uTilde) - P.lam / P.μ|) := by
  unfold dichotomyThresholdM
  rfl

/-- Lower bound `1 \le dichotomyThresholdM P \kappa \beta \omega` when `\kappa > 0` under
`P.HasSurvivalRegime`. -/
theorem one_le_dichotomyThresholdM (P : AngiogenesisParams) (hsurv : P.HasSurvivalRegime)
    {κ : ℝ} (hκ : 0 < κ) (β ω : ℝ) :
    1 ≤ dichotomyThresholdM P κ β ω := by
  rw [dichotomyThresholdM_def]
  have hnonneg : 0 ≤ 3 * κ * (P.uOver - P.uTilde) / |κ * (P.uOver - P.uTilde) - P.lam / P.μ| :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hκ.le) hsurv.uOver_sub_uTilde_pos.le)
      (abs_nonneg _)
  exact (le_add_of_nonneg_right hnonneg).trans (le_max_right _ _)

/-- Characterization of `\inf_{t > 0} \dot s(t) = -\infty` in `EReal` via arbitrarily large
negative velocities. -/
private theorem iInf_deriv_eq_bot_iff (s : ℝ → ℝ) :
    (⨅ t ∈ Ioi (0 : ℝ), ((deriv s t : ℝ) : EReal)) = ⊥ ↔ ∀ S > 0, ∃ t > 0, deriv s t < -S := by
  constructor
  · intro hbot S hS
    by_contra hall
    push Not at hall
    have hle : ((-S : ℝ) : EReal) ≤ ⨅ t ∈ Ioi (0 : ℝ), ((deriv s t : ℝ) : EReal) :=
      le_iInf₂ fun t ht ↦ EReal.coe_le_coe_iff.mpr (hall t ht)
    rw [hbot, le_bot_iff] at hle
    exact EReal.coe_ne_bot (-S) hle
  · intro hunb
    generalize hz : (⨅ t ∈ Ioi (0 : ℝ), ((deriv s t : ℝ) : EReal)) = z
    induction z using EReal.rec with
    | bot => rfl
    | coe x =>
      exfalso
      set S := max (-x) 1
      have hS_pos : 0 < S := zero_lt_one.trans_le (le_max_right _ _)
      obtain ⟨t, ht_pos, ht_lt⟩ := hunb S hS_pos
      have hz_le : (x : EReal) ≤ ((deriv s t : ℝ) : EReal) := by
        rw [← hz]
        exact iInf₂_le (f := fun τ (_ : τ ∈ Ioi (0 : ℝ)) ↦ ((deriv s τ : ℝ) : EReal)) t ht_pos
      have hx_le : x ≤ deriv s t := EReal.coe_le_coe_iff.mp hz_le
      have hnegS : -S ≤ x := by dsimp only [S]; linarith [le_max_left (-x) 1]
      linarith
    | top =>
      exfalso
      have hz_le : (⊤ : EReal) ≤ ((deriv s 1 : ℝ) : EReal) := by
        rw [← hz]
        exact iInf₂_le (f := fun τ (_ : τ ∈ Ioi (0 : ℝ)) ↦ ((deriv s τ : ℝ) : EReal))
          1 zero_lt_one
      exact EReal.coe_ne_top (deriv s 1) (top_le_iff.mp hz_le)

/-- First-upcrossing and last-departure times `0 < t_1 < t_2` across `[M, M^2]` for a continuous
differentiable trajectory starting below `M` and exceeding `M^2`. -/
private theorem exists_crossing_interval {h : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Ici 0))
    (hh_diff : ∀ t > 0, DifferentiableAt ℝ h t)
    {M T_big : ℝ} (h0_lt_M : h 0 < M) (hM_lt_M2 : M < M ^ 2)
    (hT_pos : 0 < T_big) (hT_gt : M ^ 2 < h T_big) :
    ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ h t₁ = M ∧ h t₂ = M ^ 2 ∧
      (∀ τ ∈ Icc t₁ t₂, M ≤ h τ) ∧ 0 ≤ deriv h t₂ := by
  let Z₂ : Set ℝ := {t | 0 ≤ t ∧ M ^ 2 ≤ h t}
  have hZ₂_closed : IsClosed Z₂ := isClosed_Ici.isClosed_le continuousOn_const hh_cont
  have hZ₂_ne : Z₂.Nonempty := ⟨T_big, hT_pos.le, hT_gt.le⟩
  have hZ₂_bdd : BddBelow Z₂ := ⟨0, fun _ ht ↦ ht.1⟩
  set t₂ := sInf Z₂
  have ht₂_mem : t₂ ∈ Z₂ := hZ₂_closed.csInf_mem hZ₂_ne hZ₂_bdd
  have ht₂_pos : 0 < t₂ := lt_of_le_of_ne ht₂_mem.1 fun h0 ↦ by
    have hm := ht₂_mem.2
    rw [← h0] at hm
    linarith
  have hbefore_t₂ : ∀ τ ∈ Ico 0 t₂, h τ < M ^ 2 := fun τ hτ ↦ by
    by_contra hge
    push Not at hge
    linarith [csInf_le hZ₂_bdd ⟨hτ.1, hge⟩, hτ.2]
  have hlim_t₂ : Tendsto h (𝓝[<] t₂) (𝓝 (h t₂)) :=
    (hh_cont t₂ ht₂_mem.1).tendsto.mono_left (nhdsWithin_le_iff.mpr (by
      filter_upwards [Ioo_mem_nhdsLT ht₂_pos] with τ hτ using hτ.1.le))
  have ht₂_eq : h t₂ = M ^ 2 := le_antisymm
    (le_of_tendsto hlim_t₂ (by
      filter_upwards [Ioo_mem_nhdsLT ht₂_pos] with τ hτ using (hbefore_t₂ τ ⟨hτ.1.le, hτ.2⟩).le))
    ht₂_mem.2
  have hderiv_t₂ : 0 ≤ deriv h t₂ := by
    have hsl : Tendsto (slope h t₂) (𝓝[<] t₂) (𝓝 (deriv h t₂)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hh_diff t₂ ht₂_pos).hasDerivAt).mono_left
        (nhdsWithin_mono t₂ fun τ hτ ↦ ne_of_lt hτ)
    refine ge_of_tendsto hsl ?_
    filter_upwards [Ioo_mem_nhdsLT ht₂_pos] with τ hτ
    rw [slope_def_field, ht₂_eq]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (hbefore_t₂ τ ⟨hτ.1.le, hτ.2⟩).le)
      (sub_nonpos.mpr hτ.2.le)
  let Z₁ : Set ℝ := {t | t ∈ Icc 0 t₂ ∧ h t ≤ M}
  have hZ₁_closed : IsClosed Z₁ :=
    isClosed_Icc.isClosed_le (hh_cont.mono Icc_subset_Ici_self) continuousOn_const
  have hZ₁_ne : Z₁.Nonempty := ⟨0, ⟨le_rfl, ht₂_pos.le⟩, h0_lt_M.le⟩
  have hZ₁_bdd : BddAbove Z₁ := ⟨t₂, fun _ ht ↦ ht.1.2⟩
  set t₁ := sSup Z₁
  have ht₁_mem : t₁ ∈ Z₁ := hZ₁_closed.csSup_mem hZ₁_ne hZ₁_bdd
  have ht₁_lt_t₂ : t₁ < t₂ := lt_of_le_of_ne ht₁_mem.1.2 fun heq ↦ by
    have hm := ht₁_mem.2
    rw [heq, ht₂_eq] at hm
    linarith
  have hafter_t₁ : ∀ τ ∈ Ioc t₁ t₂, M < h τ := fun τ hτ ↦ by
    by_contra hle
    push Not at hle
    have hmem : τ ∈ Z₁ := ⟨⟨ht₁_mem.1.1.trans hτ.1.le, hτ.2⟩, hle⟩
    linarith [le_csSup hZ₁_bdd hmem, hτ.1]
  have hlim_t₁ : Tendsto h (𝓝[>] t₁) (𝓝 (h t₁)) :=
    (hh_cont t₁ ht₁_mem.1.1).tendsto.mono_left (nhdsWithin_le_iff.mpr (by
      filter_upwards [Ioo_mem_nhdsGT ht₁_lt_t₂] with τ hτ using ht₁_mem.1.1.trans hτ.1.le))
  have ht₁_eq : h t₁ = M := le_antisymm ht₁_mem.2
    (ge_of_tendsto hlim_t₁ (by
      filter_upwards [Ioo_mem_nhdsGT ht₁_lt_t₂] with τ hτ using (hafter_t₁ τ ⟨hτ.1, hτ.2.le⟩).le))
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦ by
    rw [← h0] at ht₁_eq
    linarith
  refine ⟨t₁, t₂, ht₁_pos, ht₁_lt_t₂, ht₁_eq, ht₂_eq, ?_, hderiv_t₂⟩
  intro τ hτ
  rcases eq_or_lt_of_le hτ.1 with rfl | hgt
  · exact ht₁_eq.ge
  · exact (hafter_t₁ τ ⟨hgt, hτ.2⟩).le

/-- Continuity of the boundary-flux integrand appearing in the normalized volume identity across
`[0, T]` when `s > \varepsilon` on `[0, T]`. -/
private theorem continuousOn_volume_flux {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsol : IsClassicalRadialSolution P κ u₀ u s)
    {T : ℝ} (hT : 0 ≤ T) (hs_gt : ∀ τ ∈ Icc 0 T, P.ε < s τ) :
    ContinuousOn
      (fun τ ↦ s τ ^ 2 * derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) (s τ) -
        P.ε ^ 2 * derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) P.ε -
        2 * P.uOver * s τ + 2 * P.ε * P.uUnder +
        2 * ∫ r in P.ε..(s τ), u r τ) (Icc 0 T) := by
  have hs_cont : ContinuousOn s (Icc 0 T) := hsol.continuousOn_s.mono Icc_subset_Ici_self
  have hdr_outer : ContinuousOn
      (fun τ ↦ derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) (s τ)) (Icc 0 T) :=
    hsol.continuousOn_deriv_r.comp (hs_cont.prodMk continuousOn_id)
      fun τ hτ ↦ ⟨hτ.1, hs_gt τ hτ, (hs_gt τ hτ).le, le_rfl⟩
  have hdr_inner : ContinuousOn
      (fun τ ↦ derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) P.ε) (Icc 0 T) :=
    hsol.continuousOn_deriv_r.comp (continuousOn_const.prodMk continuousOn_id)
      fun τ hτ ↦ ⟨hτ.1, hs_gt τ hτ, le_rfl, (hs_gt τ hτ).le⟩
  obtain ⟨B_s, hB_s⟩ := isCompact_Icc.exists_bound_of_continuousOn hs_cont
  set B := max B_s (s 0)
  have hs_le_B : ∀ τ ∈ Icc 0 T, s τ ≤ B := fun τ hτ ↦
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hB_s τ hτ).trans (le_max_left _ _))
  have hε_le_B : P.ε ≤ B := (hs_gt 0 ⟨le_rfl, hT⟩).le.trans (le_max_right _ _)
  let uClamp : ℝ → ℝ → ℝ := fun r τ ↦ u (max P.ε (min (s τ) r)) τ
  have huClamp_cont : ContinuousOn (Function.uncurry uClamp) (Icc P.ε B ×ˢ Icc 0 T) := by
    have hs_snd : ContinuousOn (fun p : ℝ × ℝ ↦ s p.2) (Icc P.ε B ×ˢ Icc 0 T) :=
      hs_cont.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
    have hmin : ContinuousOn (fun p : ℝ × ℝ ↦ min (s p.2) p.1) (Icc P.ε B ×ˢ Icc 0 T) :=
      continuous_min.comp_continuousOn (hs_snd.prodMk continuous_fst.continuousOn)
    have hmax : ContinuousOn (fun p : ℝ × ℝ ↦ max P.ε (min (s p.2) p.1))
        (Icc P.ε B ×ˢ Icc 0 T) :=
      continuous_max.comp_continuousOn (continuousOn_const.prodMk hmin)
    refine hsol.continuousOn_u.comp (hmax.prodMk continuous_snd.continuousOn) ?_
    intro p hp
    exact ⟨hp.2.1, hs_gt p.2 hp.2, le_max_left _ _,
      max_le (hs_gt p.2 hp.2).le (min_le_left _ _)⟩
  have hint_clamp : ContinuousOn (fun τ ↦ ∫ r in P.ε..(s τ), uClamp r τ) (Icc 0 T) :=
    intervalIntegral.continuousOn_integral_upper_of_continuousOn huClamp_cont
      ⟨le_rfl, hε_le_B⟩ hs_cont fun τ hτ ↦ ⟨(hs_gt τ hτ).le, hs_le_B τ hτ⟩
  have hu_avg : ContinuousOn (fun τ ↦ ∫ r in P.ε..(s τ), u r τ) (Icc 0 T) := by
    refine hint_clamp.congr fun τ hτ ↦ ?_
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le (hs_gt τ hτ).le] at hr
    simp only [uClamp, min_eq_right hr.2, max_eq_right hr.1]
  exact (((((hs_cont.pow 2).mul hdr_outer).sub
    (continuousOn_const.mul hdr_inner)).sub
    (continuousOn_const.mul hs_cont)).add continuousOn_const).add
    (continuousOn_const.mul hu_avg)

private theorem sq_mul_sub_lt_cube_sub {ε r : ℝ} (hε : 0 < ε) (hr : ε < r) :
    r ^ 2 * (r - ε) < r ^ 3 - ε ^ 3 ∧ ε ^ 2 * (r - ε) < r ^ 3 - ε ^ 3 := by
  have hpos : 0 < r - ε := sub_pos.mpr hr
  have hr_pos : 0 < r := hε.trans hr
  have h1 : 0 < (r - ε) * (r * ε + ε ^ 2) := by positivity
  have h2 : 0 < (r - ε) * (r ^ 2 + r * ε) := by positivity
  have heq1 : r ^ 3 - ε ^ 3 - r ^ 2 * (r - ε) = (r - ε) * (r * ε + ε ^ 2) := by ring
  have heq2 : r ^ 3 - ε ^ 3 - ε ^ 2 * (r - ε) = (r - ε) * (r ^ 2 + r * ε) := by ring
  exact ⟨by linarith, by linarith⟩

/-- Pointwise dominance of the volume dissipation `(λ ũ - Γ u_B) h(τ)` over the boundary-flux
integrand whenever `h(τ)` exceeds the cubic volume threshold. -/
private theorem dissipation_sub_flux_pos {P : AngiogenesisParams} {κ β ω M : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {τ : ℝ}
    (hsurv : P.HasSurvivalRegime) (hinit : P.HasInitialBounds (s 0) u₀)
    (hsol : IsClassicalRadialSolution P κ u₀ u s)
    (hβ_pos : 0 < β) (hω_pos : 0 < ω) (hτ_pos : 0 < τ)
    (houter : derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) (s τ) ≤
      β * (P.uOver - P.equilDensity))
    (hinner : -ω * (P.uUnder - P.equilDensity) ≤
      derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) P.ε)
    (hM_gt : dichotomyThresholdM P κ β ω < M)
    (hM_le_h : M ≤ scaledTumorVolume P s τ) :
    0 < (P.lam * P.uTilde - P.Γ * P.uB) * scaledTumorVolume P s τ -
      (s τ ^ 2 * derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) (s τ) -
        P.ε ^ 2 * derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) P.ε -
        2 * P.uOver * s τ + 2 * P.ε * P.uUnder + 2 * ∫ r in P.ε..(s τ), u r τ) := by
  have hsτ : P.ε < s τ := eps_lt_radius hsurv hinit hsol τ hτ_pos.le
  have hsτ_pos : 0 < s τ := P.ε_pos.trans hsτ
  have hu_cont_τ : ContinuousOn (fun r ↦ u r τ) (Icc P.ε (s τ)) :=
    hsol.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr ↦ ⟨hτ_pos.le, hsτ, hr.1, hr.2⟩
  have hint_u : (∫ r in P.ε..(s τ), u r τ) ≤ P.uOver * (s τ - P.ε) := by
    calc ∫ r in P.ε..(s τ), u r τ
        ≤ ∫ _ in P.ε..(s τ), P.uOver :=
          intervalIntegral.integral_mono_on hsτ.le
            (uIcc_of_le hsτ.le ▸ hu_cont_τ).intervalIntegrable
            (continuous_const.intervalIntegrable P.ε (s τ))
            fun r hr ↦ (radial_solution_bounds hsurv hinit hsol τ hτ_pos.le r hr).2
      _ = P.uOver * (s τ - P.ε) := by simp [mul_comm]
  have hshell_nonpos : -2 * P.uOver * s τ + 2 * P.ε * P.uUnder +
      2 * (∫ r in P.ε..(s τ), u r τ) ≤ 0 := by nlinarith [P.ε_pos, hsurv.2.2]
  have hdr_s := mul_le_mul_of_nonneg_left houter (sq_nonneg (s τ))
  have hdr_ε : -P.ε ^ 2 * derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) P.ε ≤
      P.ε ^ 2 * (ω * (P.uOver - P.equilDensity)) := by
    have h1 : ω * (P.uUnder - P.equilDensity) ≤ ω * (P.uOver - P.equilDensity) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hsurv.2.2.le P.equilDensity) hω_pos.le
    have h2 : -derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) P.ε ≤
        ω * (P.uOver - P.equilDensity) := by linarith only [hinner, h1]
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg P.ε)
    linarith only [h3]
  have hlam_gap : 0 < P.lam * P.uTilde - P.Γ * P.uB := by
    have hlam_eq : P.lam * P.equilDensity = P.Γ * P.uB := by
      rw [AngiogenesisParams.equilDensity_def, mul_div_cancel₀ _ P.lam_pos.ne']
    nlinarith [P.lam_pos, hsurv.uTilde_sub_equilDensity_pos]
  let D : ℝ := 3 * (β + ω) * (P.uOver - P.equilDensity) / (P.lam * P.uTilde - P.Γ * P.uB)
  have hD_pos : 0 < D := div_pos
    (mul_pos (mul_pos (by linarith) (by linarith)) hsurv.uOver_sub_equilDensity_pos) hlam_gap
  have hbar_first : ((D + P.ε) ^ 3 - P.ε ^ 3) / 3 ≤ dichotomyThresholdM P κ β ω := by
    rw [dichotomyThresholdM_def]; exact le_max_left _ _
  have hhτ_gt : ((D + P.ε) ^ 3 - P.ε ^ 3) / 3 < scaledTumorVolume P s τ :=
    (hbar_first.trans_lt hM_gt).trans_le hM_le_h
  have hcube_lt : (D + P.ε) ^ 3 < s τ ^ 3 := by
    rw [scaledTumorVolume_def] at hhτ_gt; linarith only [hhτ_gt]
  have hD_lt_sub : D < s τ - P.ε := by
    have hlt_s : D + P.ε < s τ := by
      by_contra hge; push Not at hge
      exact absurd (pow_le_pow_left₀ hsτ_pos.le hge 3) (not_le_of_gt hcube_lt)
    linarith only [hlt_s]
  obtain ⟨hcub1, hcub2⟩ := sq_mul_sub_lt_cube_sub P.ε_pos hsτ
  have h3h_eq : s τ ^ 3 - P.ε ^ 3 = 3 * scaledTumorVolume P s τ := by
    rw [scaledTumorVolume_def]; ring
  have hs2_lt : s τ ^ 2 * D < 3 * scaledTumorVolume P s τ :=
    (mul_lt_mul_of_pos_left hD_lt_sub (sq_pos_of_pos hsτ_pos)).trans (h3h_eq ▸ hcub1)
  have hε2_lt : P.ε ^ 2 * D < 3 * scaledTumorVolume P s τ :=
    (mul_lt_mul_of_pos_left hD_lt_sub (sq_pos_of_pos P.ε_pos)).trans (h3h_eq ▸ hcub2)
  have hΔ_pos : 0 < P.uOver - P.equilDensity := hsurv.uOver_sub_equilDensity_pos
  have hcomb1 : (s τ ^ 2 * (β * (P.uOver - P.equilDensity))) * D <
      3 * β * (P.uOver - P.equilDensity) * scaledTumorVolume P s τ := by
    linarith only [mul_lt_mul_of_pos_left hs2_lt (mul_pos hβ_pos hΔ_pos)]
  have hcomb2 : (P.ε ^ 2 * (ω * (P.uOver - P.equilDensity))) * D <
      3 * ω * (P.uOver - P.equilDensity) * scaledTumorVolume P s τ := by
    linarith only [mul_lt_mul_of_pos_left hε2_lt (mul_pos hω_pos hΔ_pos)]
  have hD_def : 3 * (β + ω) * (P.uOver - P.equilDensity) =
      (P.lam * P.uTilde - P.Γ * P.uB) * D := by
    dsimp only [D]; field_simp [hlam_gap.ne']
  have hcomb_D : (s τ ^ 2 * (β * (P.uOver - P.equilDensity)) +
      P.ε ^ 2 * (ω * (P.uOver - P.equilDensity))) * D <
      (P.lam * P.uTilde - P.Γ * P.uB) * scaledTumorVolume P s τ * D := by
    calc (s τ ^ 2 * (β * (P.uOver - P.equilDensity)) +
            P.ε ^ 2 * (ω * (P.uOver - P.equilDensity))) * D
        = (s τ ^ 2 * (β * (P.uOver - P.equilDensity))) * D +
            (P.ε ^ 2 * (ω * (P.uOver - P.equilDensity))) * D := by ring
      _ < 3 * (β + ω) * (P.uOver - P.equilDensity) * scaledTumorVolume P s τ := by
          linarith only [hcomb1, hcomb2]
      _ = (P.lam * P.uTilde - P.Γ * P.uB) * scaledTumorVolume P s τ * D := by
          rw [hD_def]; ring
  have hlt_main := lt_of_mul_lt_mul_right hcomb_D hD_pos.le
  linarith only [hshell_nonpos, hdr_s, hdr_ε, hlt_main]

/-- Exclusive dichotomy between unbounded negative boundary velocities `\inf_{t > 0} \dot s(t) =
-\infty` and uniform outer-radius boundedness `\sup_{t > 0} s(t) \le C` for classical radial
solutions in the subcritical regime `\kappa \in K \subset (0, \lambda / (\mu(\overline u -
\widetilde u)))` satisfying a uniform shell-thickness lower bound `s(t) - \varepsilon \ge C_K > 0`.
-/
theorem theorem_1_3_of_lower_bound {P : AngiogenesisParams} {K : Set ℝ} {κ C_K : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsurv : P.HasSurvivalRegime) (hinit : P.HasInitialBounds (s 0) u₀)
    (hK_compact : IsCompact K)
    (hK_sub : K ⊆ Ioo 0 (P.lam / (P.μ * (P.uOver - P.uTilde))))
    (hκ_mem : κ ∈ K) (hCK_pos : 0 < C_K) (hs_ge : ∀ t ≥ 0, C_K ≤ s t - P.ε)
    (hu₀_inner : ∀ r ∈ Icc P.ε (s 0 - C_K), P.uUnder ≤ u₀ r)
    (hu₀_lip : eLpNorm (derivWithin u₀ (Icc (s 0 - C_K) (s 0))) ∞
      (volume.restrict (Icc (s 0 - C_K) (s 0))) <
        ENNReal.ofReal ((P.lam * P.uOver - P.Γ * P.uB) / (P.lam * C_K)))
    (hsol : IsClassicalRadialSolution P κ u₀ u s) :
    Xor ((⨅ t ∈ Ioi (0 : ℝ), ((deriv s t : ℝ) : EReal)) = ⊥)
      (∃ C > 0, (∀ t > 0, s t ≤ C) ∧ BddAbove (s '' Ioi 0) ∧ sSup (s '' Ioi 0) ≤ C) := by
  obtain ⟨κMax, hκMax_mem, hκMax_max⟩ := hK_compact.exists_isMaxOn ⟨κ, hκ_mem⟩ continuousOn_id
  have hκ_lt_crit : κ < P.lam / (P.μ * (P.uOver - P.uTilde)) :=
    (hκMax_max hκ_mem).trans_lt (hK_sub hκMax_mem).2
  have hκ_subcrit : κ * (P.uOver - P.uTilde) - P.lam / P.μ < 0 := by
    have h1 := (lt_div_iff₀ (mul_pos P.μ_pos hsurv.uOver_sub_uTilde_pos)).mp hκ_lt_crit
    have h2 := (lt_div_iff₀ P.μ_pos).mpr (by linarith : κ * (P.uOver - P.uTilde) * P.μ < P.lam)
    linarith
  have hnot_both : ¬ (((⨅ t ∈ Ioi (0 : ℝ), ((deriv s t : ℝ) : EReal)) = ⊥) ∧
      (∃ C > 0, (∀ t > 0, s t ≤ C) ∧ BddAbove (s '' Ioi 0) ∧ sSup (s '' Ioi 0) ≤ C)) := by
    rintro ⟨hbot, C, _, hC_le, _, _⟩
    set S := max (P.μ * (P.uTilde - P.equilDensity) * |C - P.ε|) 1
    obtain ⟨t, ht_pos, ht_lt⟩ :=
      (iInf_deriv_eq_bot_iff s).mp hbot S (zero_lt_one.trans_le (le_max_right _ _))
    have hlo := (radius_deriv_bounds hsurv hinit hsol t ht_pos).1
    have hst_le : s t - P.ε ≤ |C - P.ε| :=
      (sub_le_sub_right (hC_le t ht_pos) P.ε).trans (le_abs_self _)
    have hprod_le : P.μ * (P.uTilde - P.equilDensity) * (s t - P.ε) ≤ S :=
      (mul_le_mul_of_nonneg_left hst_le
        (mul_pos P.μ_pos hsurv.uTilde_sub_equilDensity_pos).le).trans (le_max_left _ _)
    linarith
  have hbounded_of_not_bot :
      ¬ ((⨅ t ∈ Ioi (0 : ℝ), ((deriv s t : ℝ) : EReal)) = ⊥) →
        ∃ C > 0, (∀ t > 0, s t ≤ C) ∧ BddAbove (s '' Ioi 0) ∧ sSup (s '' Ioi 0) ≤ C := by
    intro hnot_bot
    rw [iInf_deriv_eq_bot_iff] at hnot_bot; push Not at hnot_bot
    obtain ⟨S, hS_pos, hs_deriv⟩ := hnot_bot
    have hu₀_gt :=
      equilDensity_lt_u₀_of_outerLayer_lip hsurv hsol hCK_pos (hs_ge 0 le_rfl) hu₀_inner hu₀_lip
    let β : ℝ := outerGradientBoundBeta P κ C_K S (s 0) u₀
    let ω : ℝ := Real.sqrt (P.lam + kappaIndepBarrierAlpha P (s 0) u₀)
    let M_bar : ℝ := dichotomyThresholdM P κ β ω
    let h : ℝ → ℝ := scaledTumorVolume P s
    by_contra hunb
    have hall_unb : ∀ C > 0, ∃ T > 0, C < s T := by
      intro C hC_pos; by_contra hle; push Not at hle
      refine hunb ⟨C, hC_pos, hle, ⟨C, ?_⟩, csSup_le ⟨s 1, 1, zero_lt_one, rfl⟩ ?_⟩ <;>
        (rintro _ ⟨t, ht, rfl⟩; exact hle t ht)
    let M : ℝ := max (max M_bar (h 0)) 1 + 1
    have hM_gt_bar : M_bar < M :=
      lt_add_of_le_of_pos (le_max_of_le_left (le_max_left _ _)) zero_lt_one
    have hh0_lt_M : h 0 < M :=
      lt_add_of_le_of_pos (le_max_of_le_left (le_max_right _ _)) zero_lt_one
    have h1_lt_M : 1 < M := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
    have hM_pos : 0 < M := zero_lt_one.trans h1_lt_M
    have hM_lt_M2 : M < M ^ 2 := by nlinarith only [h1_lt_M]
    obtain ⟨T_big, hT_pos, hT_gt_R⟩ :=
      hall_unb (max (3 * M ^ 2 + P.ε ^ 3) 1) (zero_lt_one.trans_le (le_max_right _ _))
    have hT_gt_M2 : M ^ 2 < h T_big := by
      have hsT_gt_1 : 1 < s T_big := (le_max_right _ _).trans_lt hT_gt_R
      have hsT_gt_lin : 3 * M ^ 2 + P.ε ^ 3 < s T_big := (le_max_left _ _).trans_lt hT_gt_R
      have hsT_cube : s T_big < s T_big ^ 3 := by
        nlinarith only [hsT_gt_1, sq_nonneg (s T_big - 1)]
      change M ^ 2 < scaledTumorVolume P s T_big
      rw [scaledTumorVolume_def]; linarith only [hsT_gt_lin, hsT_cube]
    have hh_cont : ContinuousOn h (Ici 0) :=
      continuousOn_scaledTumorVolume P hsol.continuousOn_s
    have hh_diff : ∀ t > 0, DifferentiableAt ℝ h t := fun t ht ↦
      (hasDerivAt_scaledTumorVolume P (hsol.differentiableAt_s ht)).differentiableAt
    obtain ⟨t₁, t₂, ht₁_pos, ht₁_lt_t₂, ht₁_eq, ht₂_eq, hM_le_on, hderiv_t₂⟩ :=
      exists_crossing_interval hh_cont hh_diff hh0_lt_M hM_lt_M2 hT_pos hT_gt_M2
    have ht₂_pos : 0 < t₂ := ht₁_pos.trans ht₁_lt_t₂
    have hs_gt_all : ∀ τ ≥ 0, P.ε < s τ := eps_lt_radius hsurv hinit hsol
    let flux : ℝ → ℝ := fun τ ↦
      s τ ^ 2 * derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) (s τ) -
        P.ε ^ 2 * derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) P.ε -
        2 * P.uOver * s τ + 2 * P.ε * P.uUnder + 2 * ∫ r in P.ε..(s τ), u r τ
    have hflux_cont : ContinuousOn flux (Icc 0 t₂) :=
      continuousOn_volume_flux hsol ht₂_pos.le fun τ hτ ↦ hs_gt_all τ hτ.1
    have hflux_int_01 : IntervalIntegrable flux volume 0 t₁ :=
      (uIcc_of_le ht₁_pos.le ▸
        hflux_cont.mono (Icc_subset_Icc_right ht₁_lt_t₂.le)).intervalIntegrable
    have hflux_int_12 : IntervalIntegrable flux volume t₁ t₂ :=
      (uIcc_of_le ht₁_lt_t₂.le ▸
        hflux_cont.mono (Icc_subset_Icc_left ht₁_pos.le)).intervalIntegrable
    have hh_cont_02 : ContinuousOn h (Icc 0 t₂) := hh_cont.mono Icc_subset_Ici_self
    have hh_int_01 : IntervalIntegrable h volume 0 t₁ :=
      (uIcc_of_le ht₁_pos.le ▸
        hh_cont_02.mono (Icc_subset_Icc_right ht₁_lt_t₂.le)).intervalIntegrable
    have hh_int_12 : IntervalIntegrable h volume t₁ t₂ :=
      (uIcc_of_le ht₁_lt_t₂.le ▸
        hh_cont_02.mono (Icc_subset_Icc_left ht₁_pos.le)).intervalIntegrable
    have hid_t₁ := lemma_5_1 hsurv hinit hsol ht₁_pos
    have hid_t₂ := lemma_5_1 hsurv hinit hsol ht₂_pos
    change (κ / P.μ) * deriv h t₁ = (∫ τ in (0 : ℝ)..t₁, flux τ) +
      (κ * (P.uOver - P.uTilde) - P.lam / P.μ) * h t₁ -
      (P.lam * P.uTilde - P.Γ * P.uB) * (∫ τ in (0 : ℝ)..t₁, h τ) -
      initialVolumeConstant P κ (s 0) u₀ at hid_t₁
    change (κ / P.μ) * deriv h t₂ = (∫ τ in (0 : ℝ)..t₂, flux τ) +
      (κ * (P.uOver - P.uTilde) - P.lam / P.μ) * h t₂ -
      (P.lam * P.uTilde - P.Γ * P.uB) * (∫ τ in (0 : ℝ)..t₂, h τ) -
      initialVolumeConstant P κ (s 0) u₀ at hid_t₂
    have hadj_flux := intervalIntegral.integral_add_adjacent_intervals hflux_int_01 hflux_int_12
    have hadj_h := intervalIntegral.integral_add_adjacent_intervals hh_int_01 hh_int_12
    have hdiff_id : (κ / P.μ) * (deriv h t₂ - deriv h t₁) =
        ((∫ τ in t₁..t₂, flux τ) - (P.lam * P.uTilde - P.Γ * P.uB) * (∫ τ in t₁..t₂, h τ)) +
          (κ * (P.uOver - P.uTilde) - P.lam / P.μ) * (h t₂ - h t₁) := by
      linear_combination hid_t₂ - hid_t₁ - hadj_flux + (P.lam * P.uTilde - P.Γ * P.uB) * hadj_h
    have houter_grad := lemma_5_2 hsurv hsol hCK_pos hs_ge hu₀_inner hu₀_lip hS_pos hs_deriv
    have hinner_grad := lemma_5_3_of_gt_equilDensity hsurv hsol hu₀_gt
    have hβ_pos : 0 < β := outerGradientBoundBeta_pos P κ C_K S (s 0) u₀
    have hω_pos : 0 < ω := Real.sqrt_pos.mpr
      (by linarith [P.lam_pos, one_le_kappaIndepBarrierAlpha P (s 0) u₀])
    let gap : ℝ → ℝ := fun τ ↦ (P.lam * P.uTilde - P.Γ * P.uB) * h τ - flux τ
    have hpointwise_pos : ∀ τ ∈ Icc t₁ t₂, 0 < gap τ := fun τ hτ ↦
      dissipation_sub_flux_pos hsurv hinit hsol hβ_pos hω_pos (ht₁_pos.trans_le hτ.1)
        (houter_grad τ (ht₁_pos.trans_le hτ.1)) (hinner_grad τ (ht₁_pos.trans_le hτ.1))
        hM_gt_bar (hM_le_on τ hτ)
    have hgap_cont : ContinuousOn gap (Icc t₁ t₂) :=
      ((continuousOn_const.mul hh_cont_02).sub hflux_cont).mono (Icc_subset_Icc_left ht₁_pos.le)
    obtain ⟨τMin, hτMin_mem, hτMin_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨t₁, le_rfl, ht₁_lt_t₂.le⟩ hgap_cont
    have hint_gap_pos : 0 < ∫ τ in t₁..t₂, gap τ := by
      refine (mul_pos (hpointwise_pos τMin hτMin_mem) (sub_pos.mpr ht₁_lt_t₂)).trans_le ?_
      calc gap τMin * (t₂ - t₁)
          = ∫ _ in t₁..t₂, gap τMin := by simp [mul_comm]
        _ ≤ ∫ τ in t₁..t₂, gap τ :=
            intervalIntegral.integral_mono_on ht₁_lt_t₂.le
              (continuous_const.intervalIntegrable t₁ t₂)
              (uIcc_of_le ht₁_lt_t₂.le ▸ hgap_cont).intervalIntegrable
              fun τ hτ ↦ hτMin_min hτ
    have hint_gap_eq : (∫ τ in t₁..t₂, gap τ) =
        (P.lam * P.uTilde - P.Γ * P.uB) * (∫ τ in t₁..t₂, h τ) - ∫ τ in t₁..t₂, flux τ := by
      dsimp only [gap]
      rw [intervalIntegral.integral_sub (hh_int_12.const_mul _) hflux_int_12,
        intervalIntegral.integral_const_mul]
    have hdiff_strict : (κ / P.μ) * (deriv h t₂ - deriv h t₁) <
        (κ * (P.uOver - P.uTilde) - P.lam / P.μ) * (M ^ 2 - M) := by
      rw [ht₁_eq, ht₂_eq] at hdiff_id
      linarith only [hdiff_id, hint_gap_pos, hint_gap_eq]
    have hdh_t₁_le : (κ / P.μ) * deriv h t₁ ≤ 3 * κ * (P.uOver - P.uTilde) * M := by
      have hd_eq : deriv h t₁ = s t₁ ^ 2 * deriv s t₁ :=
        deriv_scaledTumorVolume P (hsol.differentiableAt_s ht₁_pos)
      have hds_hi := (radius_deriv_bounds hsurv hinit hsol t₁ ht₁_pos).2
      have hs_t₁ : P.ε < s t₁ := hs_gt_all t₁ ht₁_pos.le
      have hs2_sub : s t₁ ^ 2 * (s t₁ - P.ε) ≤ 3 * M := by
        have h3M : s t₁ ^ 3 - P.ε ^ 3 = 3 * M := by
          have h0 : scaledTumorVolume P s t₁ = M := ht₁_eq
          rw [scaledTumorVolume_def] at h0; linarith only [h0]
        linarith only [(sq_mul_sub_lt_cube_sub P.ε_pos hs_t₁).1.le, h3M]
      have hdh_le : deriv h t₁ ≤ 3 * P.μ * (P.uOver - P.uTilde) * M := by
        rw [hd_eq]
        have h0 := mul_le_mul_of_nonneg_left hds_hi (sq_nonneg (s t₁))
        have h2 := mul_le_mul_of_nonneg_left hs2_sub
          (mul_pos P.μ_pos hsurv.uOver_sub_uTilde_pos).le
        linarith only [h0, h2]
      have hmul := mul_le_mul_of_nonneg_left hdh_le (div_pos hsol.κ_pos P.μ_pos).le
      have hsimp : (κ / P.μ) * (3 * P.μ * (P.uOver - P.uTilde) * M) =
          3 * κ * (P.uOver - P.uTilde) * M := by field_simp [P.μ_pos.ne']
      rwa [hsimp] at hmul
    have hlhs_ge : -3 * κ * (P.uOver - P.uTilde) * M ≤
        (κ / P.μ) * (deriv h t₂ - deriv h t₁) := by
      have h0 : 0 ≤ (κ / P.μ) * deriv h t₂ :=
        mul_nonneg (div_pos hsol.κ_pos P.μ_pos).le hderiv_t₂
      linarith only [h0, hdh_t₁_le]
    have habs_eq : |κ * (P.uOver - P.uTilde) - P.lam / P.μ| =
        -(κ * (P.uOver - P.uTilde) - P.lam / P.μ) := abs_of_neg hκ_subcrit
    have habs_pos : 0 < |κ * (P.uOver - P.uTilde) - P.lam / P.μ| := abs_pos.mpr hκ_subcrit.ne
    have hineq_M : |κ * (P.uOver - P.uTilde) - P.lam / P.μ| * (M - 1) * M <
        3 * κ * (P.uOver - P.uTilde) * M := by
      have hrew : (κ * (P.uOver - P.uTilde) - P.lam / P.μ) * (M ^ 2 - M) =
          -|κ * (P.uOver - P.uTilde) - P.lam / P.μ| * (M - 1) * M := by rw [habs_eq]; ring
      linarith only [hlhs_ge, hdiff_strict, hrew]
    have hcancel := lt_of_mul_lt_mul_right hineq_M hM_pos.le
    have hdiv : M - 1 <
        3 * κ * (P.uOver - P.uTilde) / |κ * (P.uOver - P.uTilde) - P.lam / P.μ| :=
      (lt_div_iff₀ habs_pos).mpr (by linarith only [hcancel])
    have hbar_second :
        1 + 3 * κ * (P.uOver - P.uTilde) / |κ * (P.uOver - P.uTilde) - P.lam / P.μ| ≤ M_bar := by
      change _ ≤ dichotomyThresholdM P κ β ω
      rw [dichotomyThresholdM_def]; exact le_max_right _ _
    linarith only [hM_gt_bar, hdiv, hbar_second]
  by_cases hbot : (⨅ t ∈ Ioi (0 : ℝ), ((deriv s t : ℝ) : EReal)) = ⊥
  · exact Or.inl ⟨hbot, fun hbdd ↦ hnot_both ⟨hbot, hbdd⟩⟩
  · exact Or.inr ⟨hbounded_of_not_bot hbot, hbot⟩

/-! ### Counterexamples for omitted initial-datum hypotheses -/

/-- Helper constructor for concrete normalized parameter sets with `\mu = \varepsilon = u_B = 1`
and `\Gamma = \lambda`, so `\Gamma u_B / \lambda = 1`. -/
private def mkUnitEquilParams (lam uTilde uUnder uOver : ℝ)
    (hlam : 0 < lam) (huT : 0 < uTilde) (huU : 0 < uUnder) (huO : 0 < uOver) :
    AngiogenesisParams :=
  { μ := 1, ε := 1, Γ := lam, uB := 1, lam := lam, uTilde := uTilde,
    uUnder := uUnder, uOver := uOver, μ_pos := zero_lt_one, ε_pos := zero_lt_one,
    Γ_pos := hlam, uB_pos := zero_lt_one, lam_pos := hlam, uTilde_pos := huT,
    uUnder_pos := huU, uOver_pos := huO }

private theorem mkUnitEquilParams_equilDensity {lam uTilde uUnder uOver : ℝ}
    (hlam : 0 < lam) (huT : 0 < uTilde) (huU : 0 < uUnder) (huO : 0 < uOver) :
    (mkUnitEquilParams lam uTilde uUnder uOver hlam huT huU huO).equilDensity = 1 := by
  rw [AngiogenesisParams.equilDensity_def]; dsimp only [mkUnitEquilParams]; field_simp [hlam.ne']

/-- Smooth polynomial initial datum satisfying the survival parameter regime, global initial
density bounds, Dirichlet endpoint compatibility, inner-layer lower bound `u_0 \ge \underline u`
on `[\varepsilon, s_0 - C_K]`, and outer-layer Lipschitz bound
`\|u_0'\|_{L^\infty([s_0 - C_K, s_0])} < (\lambda \overline u - \Gamma u_B) / (\lambda C_K)`, yet
violating the unsteepened stationary sub-barrier inequality
`\Gamma u_B / \lambda + (\underline u - \Gamma u_B / \lambda) e^{-\sqrt{\lambda}(r - \varepsilon)}
\le u_0(r)` inside `[\varepsilon, s_0]`. -/
theorem lemma_5_3_subbarrier_init_counterexample :
    ∃ (P : AngiogenesisParams) (s₀ C_K : ℝ) (u₀ : ℝ → ℝ),
      P.ε < s₀ ∧ C_K ∈ Ioo 0 (s₀ - P.ε) ∧ ContDiff ℝ (⊤ : ℕ∞) u₀ ∧
      P.HasSurvivalRegime ∧ P.HasInitialBounds s₀ u₀ ∧
      u₀ P.ε = P.uUnder ∧ u₀ s₀ = P.uOver ∧
      (∀ r ∈ Icc P.ε (s₀ - C_K), P.uUnder ≤ u₀ r) ∧
      eLpNorm (derivWithin u₀ (Icc (s₀ - C_K) s₀)) ∞
        (volume.restrict (Icc (s₀ - C_K) s₀)) <
          ENNReal.ofReal ((P.lam * P.uOver - P.Γ * P.uB) / (P.lam * C_K)) ∧
      ∃ r ∈ Icc P.ε s₀,
        u₀ r < P.equilDensity +
          (P.uUnder - P.equilDensity) * Real.exp (-Real.sqrt P.lam * (r - P.ε)) := by
  let P := mkUnitEquilParams (1 / 1000000) 2 10 11
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let u₀ : ℝ → ℝ := fun r ↦ 10 + (r - 1) * (r - 2) * (r - 5 / 2)
  have heq : P.equilDensity = 1 :=
    mkUnitEquilParams_equilDensity (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hu₀_smooth : ContDiff ℝ (⊤ : ℕ∞) u₀ := by dsimp only [u₀]; fun_prop
  have hu₀_deriv : ∀ r : ℝ, HasDerivAt u₀ (3 * r ^ 2 - 11 * r + 19 / 2) r := by
    intro r
    have hpoly : u₀ = fun x ↦ x ^ 3 - (11 / 2) * x ^ 2 + (19 / 2) * x + 5 := by
      funext x; dsimp only [u₀]; ring
    rw [hpoly]
    refine (((((hasDerivAt_pow 3 r).sub ((hasDerivAt_pow 2 r).const_mul (11 / 2))).add
      ((hasDerivAt_id' r).const_mul (19 / 2))).add_const 5)).congr_deriv ?_
    push_cast
    ring
  refine ⟨P, 3, 1, u₀, by dsimp [P, mkUnitEquilParams]; norm_num,
    by dsimp [P, mkUnitEquilParams]; norm_num, hu₀_smooth, ?_, ?_,
    by dsimp [P, mkUnitEquilParams, u₀]; norm_num,
    by dsimp [P, mkUnitEquilParams, u₀]; norm_num, ?_, ?_, ?_⟩
  · rw [AngiogenesisParams.hasSurvivalRegime_iff, heq]
    dsimp only [P, mkUnitEquilParams]; norm_num
  · rw [AngiogenesisParams.hasInitialBounds_iff, heq]
    intro r hr
    dsimp only [P, mkUnitEquilParams] at hr ⊢
    dsimp only [u₀]
    rcases le_or_gt r 2 with hr2 | hr2
    · set q := (r - 1) * (2 - r)
      have hq0 : 0 ≤ q := mul_nonneg (by linarith [hr.1]) (by linarith [hr2])
      have hq1 : q ≤ 1 / 4 := by dsimp only [q]; nlinarith [sq_nonneg (r - 3 / 2)]
      have hrew : (r - 1) * (r - 2) * (r - 5 / 2) = q * (5 / 2 - r) := by dsimp only [q]; ring
      rw [hrew]
      constructor <;> nlinarith [hr.1, hr2]
    · rcases le_or_gt r (5 / 2) with hr52 | hr52
      · set q := (r - 1) * (r - 2)
        have hq0 : 0 ≤ q := mul_nonneg (by linarith [hr2]) (by linarith [hr2])
        have hq1 : q ≤ 3 / 4 := by dsimp only [q]; nlinarith [hr2, hr52]
        have hrew : (r - 1) * (r - 2) * (r - 5 / 2) = -q * (5 / 2 - r) := by dsimp only [q]; ring
        rw [hrew]
        constructor <;> nlinarith [hr2, hr52]
      · set q := (r - 1) * (r - 2)
        have hq0 : 0 ≤ q := mul_nonneg (by linarith [hr52]) (by linarith [hr52])
        have hq1 : q ≤ 2 := by dsimp only [q]; nlinarith [hr52, hr.2]
        have hrew : (r - 1) * (r - 2) * (r - 5 / 2) = q * (r - 5 / 2) := rfl
        rw [hrew]
        constructor <;> nlinarith [hr52, hr.2]
  · intro r hr
    dsimp only [P, mkUnitEquilParams] at hr ⊢
    dsimp only [u₀]
    have hprod : 0 ≤ (r - 1) * (2 - r) * (5 / 2 - r) :=
      mul_nonneg (mul_nonneg (by linarith [hr.1]) (by linarith [hr.2])) (by linarith [hr.2])
    linarith [show (r - 1) * (r - 2) * (r - 5 / 2) = (r - 1) * (2 - r) * (5 / 2 - r) by ring]
  · have hle : eLpNorm (derivWithin u₀ (Icc (3 - 1) 3)) ∞
        (volume.restrict (Icc (3 - 1) 3)) ≤ ENNReal.ofReal (7 / 2) := by
      refine eLpNorm_outerLayerDeriv_le_of_bound (by norm_num)
        ((hu₀_smooth.of_le (by norm_num)).contDiffOn) fun r hr ↦ ?_
      have hdw : derivWithin u₀ (Icc (3 - 1) 3) r = 3 * r ^ 2 - 11 * r + 19 / 2 :=
        (hu₀_deriv r).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) r hr)
      rw [hdw, abs_le]
      constructor <;> nlinarith [hr.1, hr.2]
    have hrhs : (P.lam * P.uOver - P.Γ * P.uB) / (P.lam * 1) = 10 := by
      dsimp only [P, mkUnitEquilParams]; norm_num
    rw [hrhs]
    exact hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
  · refine ⟨9 / 4, by dsimp [P, mkUnitEquilParams]; norm_num, ?_⟩
    rw [heq]
    have hsqrt : Real.sqrt P.lam = 1 / 1000 := by
      dsimp only [P, mkUnitEquilParams]
      rw [show (1 / 1000000 : ℝ) = (1 / 1000 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    dsimp only [P, mkUnitEquilParams, u₀]
    have hexp : 799 / 800 ≤ Real.exp (-(1 / 1000 : ℝ) * (9 / 4 - 1)) := by
      rw [show -(1 / 1000 : ℝ) * (9 / 4 - 1) = -1 / 800 by norm_num]
      linarith [Real.add_one_le_exp (-1 / 800 : ℝ)]
    linarith

/-- Smooth polynomial initial datum satisfying the survival parameter regime, global initial
density bounds, and Dirichlet endpoint compatibility such that every classical radial solution with
that initial profile violates `\partial_r u(\varepsilon, t) \ge -\sqrt{\lambda}(\underline u -
\Gamma u_B / \lambda)` at small positive times. -/
theorem lemma_5_3_unguarded_solution_disproof :
    ∃ (P : AngiogenesisParams) (s₀ : ℝ) (u₀ : ℝ → ℝ),
      P.ε < s₀ ∧ ContDiff ℝ (⊤ : ℕ∞) u₀ ∧ P.HasSurvivalRegime ∧ P.HasInitialBounds s₀ u₀ ∧
      u₀ P.ε = P.uUnder ∧ u₀ s₀ = P.uOver ∧
      ∀ (κ : ℝ) (u : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
        s 0 = s₀ → IsClassicalRadialSolution P κ u₀ u s →
          ∃ t > 0, derivWithin (fun r ↦ u r t) (Icc P.ε (s t)) P.ε <
            -Real.sqrt P.lam * (P.uUnder - P.equilDensity) := by
  let P := mkUnitEquilParams 1 2 3 5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let u₀ : ℝ → ℝ := fun r ↦ 3 - 3 * (r - 1) + 5 * (r - 1) ^ 2
  have heq : P.equilDensity = 1 :=
    mkUnitEquilParams_equilDensity (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsurv : P.HasSurvivalRegime := by
    rw [AngiogenesisParams.hasSurvivalRegime_iff, heq]
    dsimp only [P, mkUnitEquilParams]; norm_num
  have hinit : P.HasInitialBounds 2 u₀ := by
    rw [AngiogenesisParams.hasInitialBounds_iff, heq]
    intro r hr
    dsimp only [P, mkUnitEquilParams] at hr ⊢
    dsimp only [u₀]
    exact ⟨by nlinarith [sq_nonneg (r - 1 - 3 / 10)], by nlinarith [hr.1, hr.2]⟩
  have hu₀_smooth : ContDiff ℝ (⊤ : ℕ∞) u₀ := by dsimp only [u₀]; fun_prop
  refine ⟨P, 2, u₀, by dsimp [P, mkUnitEquilParams]; norm_num, hu₀_smooth, hsurv, hinit,
    by dsimp [P, mkUnitEquilParams, u₀]; norm_num,
    by dsimp [P, mkUnitEquilParams, u₀]; norm_num, ?_⟩
  intro κ u s hs₀ hsol
  have hinit_s : P.HasInitialBounds (s 0) u₀ := hs₀.symm ▸ hinit
  have hs_gt : ∀ t ≥ 0, P.ε < s t := eps_lt_radius hsurv hinit_s hsol
  let g : ℝ → ℝ := fun t ↦ derivWithin (fun r ↦ u r t) (Icc P.ε (s t)) P.ε
  have hg_cont : ContinuousOn g (Ici 0) :=
    hsol.continuousOn_deriv_r.comp (continuousOn_const.prodMk continuousOn_id)
      fun t ht ↦ ⟨ht, hs_gt t ht, le_rfl, (hs_gt t ht).le⟩
  have hg0 : g 0 = -3 := by
    have heq_on : EqOn (fun r ↦ u r 0) u₀ (Icc P.ε (s 0)) := fun r hr ↦ hsol.ic_eq r hr
    have hd0 : HasDerivAt u₀ (-3) P.ε := by
      dsimp only [u₀, P, mkUnitEquilParams]
      refine (((((hasDerivAt_id' (1 : ℝ)).sub_const 1).const_mul 3).const_sub 3).add
        ((((hasDerivAt_id' (1 : ℝ)).sub_const 1).pow 2).const_mul 5)).congr_deriv ?_
      norm_num
    have hdw_u : HasDerivWithinAt (fun r ↦ u r 0) (-3) (Icc P.ε (s 0)) P.ε :=
      hd0.hasDerivWithinAt.congr heq_on (hsol.ic_eq P.ε ⟨le_rfl, hsol.ε_lt_s_zero.le⟩)
    exact hdw_u.derivWithin (uniqueDiffOn_Icc hsol.ε_lt_s_zero P.ε ⟨le_rfl, hsol.ε_lt_s_zero.le⟩)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousWithinAt_iff.mp (hg_cont 0 (le_rfl : (0 : ℝ) ∈ Ici 0)) (1 / 2) (by norm_num)
  refine ⟨δ / 2, half_pos hδ_pos, ?_⟩
  have hdist : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
    linarith
  have hclose := hδ (half_pos hδ_pos).le hdist
  rw [hg0, Real.dist_eq] at hclose
  have hrhs : -Real.sqrt P.lam * (P.uUnder - P.equilDensity) = -2 := by
    rw [heq]; dsimp only [P, mkUnitEquilParams]; rw [Real.sqrt_one]; norm_num
  rw [hrhs]
  linarith [(abs_lt.mp hclose).2]

/-- Smooth polynomial initial datum satisfying the survival parameter regime, global initial
density bounds, Dirichlet endpoint compatibility, and the outer-layer Lipschitz condition on
`[s_0 - C_K, s_0]`, yet violating the initial barrier inequality
`\Gamma u_B / \lambda + (\overline u - \Gamma u_B / \lambda) e^{-\beta(s_0 - r)} \le u_0(r)` on
`[\varepsilon, s_0 - C_K]` when the inner-layer hypothesis `u_0 \ge \underline u` on
`[\varepsilon, s_0 - C_K]` is omitted. -/
theorem lemma_5_2_subbarrier_init_counterexample :
    ∃ (P : AngiogenesisParams) (κ S s₀ C_K : ℝ) (u₀ : ℝ → ℝ),
      0 < κ ∧ 0 < S ∧ P.ε < s₀ ∧ C_K ∈ Ioo 0 (s₀ - P.ε) ∧ ContDiff ℝ (⊤ : ℕ∞) u₀ ∧
      P.HasSurvivalRegime ∧ P.HasInitialBounds s₀ u₀ ∧
      u₀ P.ε = P.uUnder ∧ u₀ s₀ = P.uOver ∧
      eLpNorm (derivWithin u₀ (Icc (s₀ - C_K) s₀)) ∞
        (volume.restrict (Icc (s₀ - C_K) s₀)) <
          ENNReal.ofReal ((P.lam * P.uOver - P.Γ * P.uB) / (P.lam * C_K)) ∧
      ∃ r ∈ Icc P.ε (s₀ - C_K),
        u₀ r < P.equilDensity +
          (P.uOver - P.equilDensity) *
            Real.exp (-outerGradientBoundBeta P κ C_K S s₀ u₀ * (s₀ - r)) := by
  let P := mkUnitEquilParams (1 / 16) 2 11 12
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let u₀ : ℝ → ℝ := fun r ↦ 2 + (19 / 2) * (r - 2) ^ 2 + (1 / 2) * (r - 2)
  have heq : P.equilDensity = 1 :=
    mkUnitEquilParams_equilDensity (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hu₀_smooth : ContDiff ℝ (⊤ : ℕ∞) u₀ := by dsimp only [u₀]; fun_prop
  have hu₀_deriv : ∀ r : ℝ, HasDerivAt u₀ (19 * (r - 2) + 1 / 2) r := by
    intro r
    dsimp only [u₀]
    refine ((((((hasDerivAt_id' r).sub_const 2).pow 2).const_mul (19 / 2)).const_add 2).add
      (((hasDerivAt_id' r).sub_const 2).const_mul (1 / 2))).congr_deriv ?_
    push_cast
    ring
  have heLp_le : eLpNorm (derivWithin u₀ (Icc (3 - (1 / 20 : ℝ)) 3)) ∞
      (volume.restrict (Icc (3 - (1 / 20 : ℝ)) 3)) ≤ ENNReal.ofReal 20 := by
    refine eLpNorm_outerLayerDeriv_le_of_bound (by norm_num)
      ((hu₀_smooth.of_le (by norm_num)).contDiffOn) fun r hr ↦ ?_
    have hdw : derivWithin u₀ (Icc (3 - (1 / 20 : ℝ)) 3) r = 19 * (r - 2) + 1 / 2 :=
      (hu₀_deriv r).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) r hr)
    rw [hdw, abs_le]
    constructor <;> nlinarith [hr.1, hr.2]
  refine ⟨P, 1 / 4, 1, 3, 1 / 20, u₀, by norm_num, by norm_num,
    by dsimp [P, mkUnitEquilParams]; norm_num, by dsimp [P, mkUnitEquilParams]; norm_num,
    hu₀_smooth, ?_, ?_, by dsimp [P, mkUnitEquilParams, u₀]; norm_num,
    by dsimp [P, mkUnitEquilParams, u₀]; norm_num, ?_, ?_⟩
  · rw [AngiogenesisParams.hasSurvivalRegime_iff, heq]
    dsimp only [P, mkUnitEquilParams]; norm_num
  · rw [AngiogenesisParams.hasInitialBounds_iff, heq]
    intro r hr
    dsimp only [P, mkUnitEquilParams] at hr ⊢
    dsimp only [u₀]
    exact ⟨by nlinarith [sq_nonneg (r - 2 + 1 / 38)], by nlinarith [hr.1, hr.2]⟩
  · have hrhs : (P.lam * P.uOver - P.Γ * P.uB) / (P.lam * (1 / 20)) = 220 := by
      dsimp only [P, mkUnitEquilParams]; norm_num
    rw [hrhs]
    exact heLp_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
  · refine ⟨2, by dsimp [P, mkUnitEquilParams]; norm_num, ?_⟩
    have hL_le : outerLayerDerivSupNorm 3 (1 / 20) u₀ ≤ 20 := by
      rw [outerLayerDerivSupNorm_def]
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp_le
      rwa [ENNReal.toReal_ofReal (by norm_num)] at h1
    have hL_nonneg : 0 ≤ outerLayerDerivSupNorm 3 (1 / 20) u₀ :=
      outerLayerDerivSupNorm_nonneg 3 (1 / 20) u₀
    have hβ_le : outerGradientBoundBeta P (1 / 4) (1 / 20) 1 3 u₀ ≤ 2 := by
      rw [outerGradientBoundBeta_def, heq]
      refine max_le (max_le ?_ ?_) ?_
      · have hsq : Real.sqrt (((1 / 4 : ℝ) * 1) ^ 2 + 4 * P.lam) ≤ 3 / 4 := by
          dsimp only [P, mkUnitEquilParams]
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)]
          exact Real.sqrt_le_sqrt (by norm_num)
        linarith
      · dsimp only [P, mkUnitEquilParams]
        have hlog : Real.log ((12 - 1 : ℝ) / (11 - 1)) ≤ 1 / 10 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (12 - 1) / (11 - 1))]
        linarith
      · dsimp only [P, mkUnitEquilParams]
        rw [div_le_iff₀ (by linarith)]
        linarith
    have hexp_ge : 6561 / 65536 ≤
        Real.exp (-outerGradientBoundBeta P (1 / 4) (1 / 20) 1 3 u₀ * (3 - 2)) := by
      have h1 : Real.exp (-2 : ℝ) ≤
          Real.exp (-outerGradientBoundBeta P (1 / 4) (1 / 20) 1 3 u₀ * (3 - 2)) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4 : ℝ) := by
        linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
      have h3 : (6561 / 65536 : ℝ) ≤ Real.exp (-2 : ℝ) := by
        have hpow : (3 / 4 : ℝ) ^ 8 ≤ Real.exp (-1 / 4 : ℝ) ^ 8 :=
          pow_le_pow_left₀ (by norm_num) h2 8
        rw [← Real.exp_nat_mul] at hpow
        norm_num at hpow
        exact hpow
      exact h3.trans h1
    have hu₀2 : u₀ 2 = 2 := by dsimp only [u₀]; norm_num
    have huOver : P.uOver = 12 := rfl
    rw [hu₀2, huOver, heq]
    linarith only [hexp_ge]

end Papers.arxiv_2607_05610
