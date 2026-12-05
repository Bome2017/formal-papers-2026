module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sushil Pandit, "On the pre-Schwarzian norm
estimate of special close-to-convex harmonic mappings", arXiv:2606.19022 (v1),
https://arxiv.org/abs/2606.19022. Original paper copyright (c) 2026 Sushil Pandit, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2606.19022/README.md. -/

public import PaperLib.Analysis.HarmonicMapping.Basic
public import PaperLib.Analysis.UnivalentFunctions.CloseToConvex

import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Harmonic Mappings, Pre-Schwarzian Derivatives, and the Special Class $\mathcal{H}_c$

This module develops the foundational definitions, canonical analytic/co-analytic decomposition
projected to `Metric.ball (0 : ℂ) 1`, dilatation, harmonic Bloch seminorm, pre-Schwarzian
derivatives and norms, and the special close-to-convex harmonic class $\mathcal{H}_c$
(`-1 / 2 ≤ c ≤ 0`) studied in Sushil Pandit, *"On the pre-Schwarzian norm estimate of special
close-to-convex harmonic mappings"* (`arXiv:2606.19022v1`).

## Main declarations

* `Papers.arxiv_2606_19022.IsNormalizedSensePreservingHarmonic`,
  `Papers.arxiv_2606_19022.analyticPart`, `Papers.arxiv_2606_19022.coanalyticPart`,
  `Papers.arxiv_2606_19022.IsUnivalentHarmonic`: the normalized sense-preserving harmonic class
  $\mathcal{H}$, canonical decomposition $f = h + \overline{g}$ on `Metric.ball (0 : ℂ) 1` with
  $g(0) = 0$, and the univalent harmonic class $\mathcal{S}_{\mathcal{H}}$.
* `Papers.arxiv_2606_19022.harmonicDilatation`: the second complex dilatation
  $\omega_f = \overline{\partial_{\bar z} f} / \partial_z f = g' / h'$ and its holomorphicity and
  unit-ball range on $\mathcal{H}$.
* `Papers.arxiv_2606_19022.harmonicBlochWeight`,
  `Papers.arxiv_2606_19022.IsHarmonicBlochBoundedBy`, `Papers.arxiv_2606_19022.IsHarmonicBloch`,
  `Papers.arxiv_2606_19022.diskHarmonicBlochSeminorm`: harmonic Bloch weight
  $(1 - |z|^2)\Lambda_f(z)$, boundedness predicate, harmonic Bloch class, and seminorm $\beta_f$.
* `Papers.arxiv_2606_19022.analyticPreSchwarzian`,
  `Papers.arxiv_2606_19022.analyticPreSchwarzianNorm`,
  `Papers.arxiv_2606_19022.kanasPreSchwarzian`, `Papers.arxiv_2606_19022.harmonicPreSchwarzian`,
  `Papers.arxiv_2606_19022.harmonicPreSchwarzianWeight`,
  `Papers.arxiv_2606_19022.harmonicPreSchwarzianNorm`,
  `Papers.arxiv_2606_19022.planarWirtingerDeriv_log_complexJacobian`: analytic, Kanas--Klimek-Smęt,
  and Hernández--Martín pre-Schwarzian derivatives and norms, together with the identity
  $\partial_z (\log J_f) = P_f$.
* `Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic`,
  `Papers.arxiv_2606_19022.coanalyticFromDilatation`,
  `Papers.arxiv_2606_19022.harmonicFromDilatation`,
  `Papers.arxiv_2606_19022.extremalAnalyticPart`: the class $\mathcal{H}_c$ of normalized
  sense-preserving harmonic mappings with analytic part in $\mathcal{A}_c$ (`-1 / 2 ≤ c ≤ 0`),
  primitive construction from $(h, \omega)$, and the extremal analytic part
  $h_c(z) = ((1 - z)^{2c - 1} - 1) / (1 - 2c)$ together with its $c = 0$ half-plane specialization
  $z / (1 - z)$.

## Source correspondence

In `8th.tex`:
* `\label{P800}` (Section 1.1): reuses `Complex.IsNormalizedAnalytic` ($\mathcal{A}$),
  `Complex.IsSchlicht` ($\mathcal{S}$), and `Complex.IsConvexAnalytic` ($\mathcal{C}$), and proves
  `Papers.arxiv_2606_19022.isConvexAnalytic_div_one_sub` and
  `Papers.arxiv_2606_19022.image_div_one_sub_ball` for $z \mapsto z / (1 - z)$.
* `\label{P-151}` (Section 1.2–1.3):
  `Papers.arxiv_2606_19022.IsNormalizedSensePreservingHarmonic`,
  `Papers.arxiv_2606_19022.analyticPart`, `Papers.arxiv_2606_19022.coanalyticPart`,
  `Papers.arxiv_2606_19022.IsUnivalentHarmonic`, `Papers.arxiv_2606_19022.harmonicDilatation`,
  `Papers.arxiv_2606_19022.harmonicBlochWeight`,
  `Papers.arxiv_2606_19022.IsHarmonicBlochBoundedBy`, `Papers.arxiv_2606_19022.IsHarmonicBloch`,
  `Papers.arxiv_2606_19022.diskHarmonicBlochSeminorm`.
* `\label{P-141}` (Section 1.4): `Papers.arxiv_2606_19022.analyticPreSchwarzian`,
  `Papers.arxiv_2606_19022.analyticPreSchwarzianNorm`.
* `\label{p1-020}` (Section 1.4): `Papers.arxiv_2606_19022.kanasPreSchwarzian`.
* `\label{p1-027}` (Section 1.4): `Papers.arxiv_2606_19022.harmonicPreSchwarzian`,
  `Papers.arxiv_2606_19022.harmonicPreSchwarzianWeight`,
  `Papers.arxiv_2606_19022.harmonicPreSchwarzianNorm`,
  `IsNormalizedSensePreservingHarmonic.harmonicPreSchwarzian_eq_analyticPart`,
  `IsNormalizedSensePreservingHarmonic.planarWirtingerDeriv_log_complexJacobian`.
* `\label{Sect-2}` (Section 2 background):
  `Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic`,
  `Papers.arxiv_2606_19022.coanalyticFromDilatation`,
  `Papers.arxiv_2606_19022.harmonicFromDilatation`,
  `Papers.arxiv_2606_19022.isSpecialCloseToConvexHarmonic_harmonicFromDilatation`,
  `Papers.arxiv_2606_19022.extremalAnalyticPart`,
  `Papers.arxiv_2606_19022.isConvexOfOrder_extremalAnalyticPart`,
  `Papers.arxiv_2606_19022.exists_nonholomorphic_isSpecialCloseToConvexHarmonic`,
  `Papers.arxiv_2606_19022.not_isSpecialCloseToConvexHarmonic_zero`.
-/

public section

namespace Papers.arxiv_2606_19022

open Complex Filter InnerProductSpace Metric Set
open scoped ComplexConjugate Topology

/-! ### Normalized sense-preserving harmonic class $\mathcal{H}$ and canonical parts -/

section CanonicalParts

private lemma deriv_eqOn_of_eqOn_ball {f₁ f₂ : ℂ → ℂ} (heq : EqOn f₁ f₂ (ball (0 : ℂ) 1)) :
    EqOn (deriv f₁) (deriv f₂) (ball (0 : ℂ) 1) :=
  fun _ hz ↦ (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq

/-- The class $\mathcal{H}$ of normalized sense-preserving planar harmonic mappings on the open unit
disk `Metric.ball (0 : ℂ) 1`: harmonic on neighborhoods of `ball 0 1`, sense-preserving on
`ball 0 1`, and normalized by `f 0 = 0` and `∂_z f(0) = 1`. -/
def IsNormalizedSensePreservingHarmonic (f : ℂ → ℂ) : Prop :=
  HarmonicOnNhd f (ball (0 : ℂ) 1) ∧ IsSensePreservingOn f (ball (0 : ℂ) 1) ∧
    f 0 = 0 ∧ planarWirtingerDeriv f 0 = 1

/-- Definitional unfolding of `Papers.arxiv_2606_19022.IsNormalizedSensePreservingHarmonic`. -/
theorem isNormalizedSensePreservingHarmonic_def (f : ℂ → ℂ) :
    IsNormalizedSensePreservingHarmonic f ↔
      HarmonicOnNhd f (ball (0 : ℂ) 1) ∧ IsSensePreservingOn f (ball (0 : ℂ) 1) ∧
        f 0 = 0 ∧ planarWirtingerDeriv f 0 = 1 := by
  rw [IsNormalizedSensePreservingHarmonic]

@[simp, grind =]
theorem isNormalizedSensePreservingHarmonic_iff {f : ℂ → ℂ} :
    IsNormalizedSensePreservingHarmonic f ↔
      HarmonicOnNhd f (ball (0 : ℂ) 1) ∧ IsSensePreservingOn f (ball (0 : ℂ) 1) ∧
        f 0 = 0 ∧ planarWirtingerDeriv f 0 = 1 := by
  rw [IsNormalizedSensePreservingHarmonic]

/-- Every mapping in `Papers.arxiv_2606_19022.IsNormalizedSensePreservingHarmonic` is harmonic on
neighborhoods of `Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedSensePreservingHarmonic.harmonicOnNhd {f : ℂ → ℂ}
    (hf : IsNormalizedSensePreservingHarmonic f) :
    HarmonicOnNhd f (ball (0 : ℂ) 1) := hf.1

/-- Every mapping in `Papers.arxiv_2606_19022.IsNormalizedSensePreservingHarmonic` is
sense-preserving on `Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedSensePreservingHarmonic.isSensePreservingOn {f : ℂ → ℂ}
    (hf : IsNormalizedSensePreservingHarmonic f) :
    IsSensePreservingOn f (ball (0 : ℂ) 1) := hf.2.1

/-- Every mapping in `Papers.arxiv_2606_19022.IsNormalizedSensePreservingHarmonic` maps `0` to
`0`. -/
theorem IsNormalizedSensePreservingHarmonic.map_zero {f : ℂ → ℂ}
    (hf : IsNormalizedSensePreservingHarmonic f) :
    f 0 = 0 := hf.2.2.1

/-- Every mapping in `Papers.arxiv_2606_19022.IsNormalizedSensePreservingHarmonic` satisfies
`planarWirtingerDeriv f 0 = 1`. -/
theorem IsNormalizedSensePreservingHarmonic.planarWirtingerDeriv_zero {f : ℂ → ℂ}
    (hf : IsNormalizedSensePreservingHarmonic f) :
    planarWirtingerDeriv f 0 = 1 := hf.2.2.2

/-- Membership in `Papers.arxiv_2606_19022.IsNormalizedSensePreservingHarmonic` depends only on
values on `Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedSensePreservingHarmonic.congr {f₁ f₂ : ℂ → ℂ}
    (hf : IsNormalizedSensePreservingHarmonic f₁) (heq : EqOn f₁ f₂ (ball (0 : ℂ) 1)) :
    IsNormalizedSensePreservingHarmonic f₂ := by
  have hev : ∀ z ∈ ball (0 : ℂ) 1, f₁ =ᶠ[𝓝 z] f₂ :=
    fun _ hz ↦ heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  refine ⟨fun z hz ↦
      (InnerProductSpace.harmonicAt_congr_nhds (hev z hz)).mp (hf.harmonicOnNhd z hz),
    fun z hz ↦ ?_, (heq h0).symm.trans hf.map_zero,
    (hev 0 h0).planarWirtingerDeriv.symm.trans hf.planarWirtingerDeriv_zero⟩
  rw [← (hev z hz).planarWirtingerDerivBar, ← (hev z hz).planarWirtingerDeriv]
  exact hf.isSensePreservingOn z hz

/-- Canonical analytic part `h` in the decomposition `f = h + conj g` on `Metric.ball (0 : ℂ) 1`
normalized by `g 0 = 0` when `f` is harmonic on neighborhoods of `ball 0 1` (and `0` otherwise). -/
noncomputable def analyticPart (f : ℂ → ℂ) : ℂ → ℂ := by
  classical
  exact if hf : HarmonicOnNhd f (ball (0 : ℂ) 1) then
    (exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf).choose
  else 0

/-- Definitional unfolding of `Papers.arxiv_2606_19022.analyticPart`. -/
theorem analyticPart_def (f : ℂ → ℂ) :
    analyticPart f = by
      classical
      exact if hf : HarmonicOnNhd f (ball (0 : ℂ) 1) then
        (exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf).choose
      else 0 := by
  rw [analyticPart]

/-- Canonical co-analytic part `g` in the decomposition `f = h + conj g` on `Metric.ball (0 : ℂ) 1`
normalized by `g 0 = 0` when `f` is harmonic on neighborhoods of `ball 0 1` (and `0` otherwise). -/
noncomputable def coanalyticPart (f : ℂ → ℂ) : ℂ → ℂ := by
  classical
  exact if hf : HarmonicOnNhd f (ball (0 : ℂ) 1) then
    (exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf).choose_spec.choose
  else 0

/-- Definitional unfolding of `Papers.arxiv_2606_19022.coanalyticPart`. -/
theorem coanalyticPart_def (f : ℂ → ℂ) :
    coanalyticPart f = by
      classical
      exact if hf : HarmonicOnNhd f (ball (0 : ℂ) 1) then
        (exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf).choose_spec.choose
      else 0 := by
  rw [coanalyticPart]

private lemma canonicalParts_spec {f : ℂ → ℂ} (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) :
    AnalyticOnNhd ℂ (analyticPart f) (ball (0 : ℂ) 1) ∧
      AnalyticOnNhd ℂ (coanalyticPart f) (ball (0 : ℂ) 1) ∧
      coanalyticPart f 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) 1, f z = analyticPart f z + conj (coanalyticPart f z) := by
  classical
  simp only [analyticPart, coanalyticPart, hf, ↓reduceDIte]
  exact (exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf).choose_spec.choose_spec

/-- For `f` harmonic on neighborhoods of `ball 0 1`, `analyticPart f` is complex-analytic on
`ball 0 1`. -/
theorem analyticOnNhd_analyticPart {f : ℂ → ℂ} (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) :
    AnalyticOnNhd ℂ (analyticPart f) (ball (0 : ℂ) 1) :=
  (canonicalParts_spec hf).1

/-- For `f` harmonic on neighborhoods of `ball 0 1`, `coanalyticPart f` is complex-analytic on
`ball 0 1`. -/
theorem analyticOnNhd_coanalyticPart {f : ℂ → ℂ} (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) :
    AnalyticOnNhd ℂ (coanalyticPart f) (ball (0 : ℂ) 1) :=
  (canonicalParts_spec hf).2.1

/-- For `f` harmonic on neighborhoods of `ball 0 1`, `analyticPart f` is complex-differentiable on
`ball 0 1`. -/
theorem differentiableOn_analyticPart {f : ℂ → ℂ} (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (analyticPart f) (ball (0 : ℂ) 1) :=
  (analyticOnNhd_analyticPart hf).differentiableOn

/-- For `f` harmonic on neighborhoods of `ball 0 1`, `coanalyticPart f` is complex-differentiable on
`ball 0 1`. -/
theorem differentiableOn_coanalyticPart {f : ℂ → ℂ} (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (coanalyticPart f) (ball (0 : ℂ) 1) :=
  (analyticOnNhd_coanalyticPart hf).differentiableOn

/-- The canonical co-analytic part vanishes at `0`. -/
@[simp, grind =]
theorem coanalyticPart_zero (f : ℂ → ℂ) : coanalyticPart f 0 = 0 := by
  classical
  by_cases hf : HarmonicOnNhd f (ball (0 : ℂ) 1)
  · exact (canonicalParts_spec hf).2.2.1
  · simp [coanalyticPart, hf]

/-- On `ball 0 1`, a harmonic mapping decomposes as
`f z = analyticPart f z + conj (coanalyticPart f z)`. -/
theorem eq_analyticPart_add_conj_coanalyticPart {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    f z = analyticPart f z + conj (coanalyticPart f z) :=
  (canonicalParts_spec hf).2.2.2 z hz

/-- On `ball 0 1`, `deriv (analyticPart f) z = planarWirtingerDeriv f z` for harmonic `f`. -/
theorem deriv_analyticPart_eq_planarWirtingerDeriv {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (analyticPart f) z = planarWirtingerDeriv f z := by
  have hev : f =ᶠ[𝓝 z] fun w ↦ analyticPart f w + conj (coanalyticPart f w) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz)
      fun w hw ↦ eq_analyticPart_add_conj_coanalyticPart hf hw
  rw [hev.planarWirtingerDeriv, planarWirtingerDeriv_add_conj
    ((analyticOnNhd_analyticPart hf z hz).differentiableAt)
    ((analyticOnNhd_coanalyticPart hf z hz).differentiableAt)]

/-- On `ball 0 1`, `deriv (coanalyticPart f) z = conj (planarWirtingerDerivBar f z)` for harmonic
`f`. -/
theorem deriv_coanalyticPart_eq_conj_planarWirtingerDerivBar {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (coanalyticPart f) z = conj (planarWirtingerDerivBar f z) := by
  have hev : f =ᶠ[𝓝 z] fun w ↦ analyticPart f w + conj (coanalyticPart f w) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz)
      fun w hw ↦ eq_analyticPart_add_conj_coanalyticPart hf hw
  rw [hev.planarWirtingerDerivBar, planarWirtingerDerivBar_add_conj
    ((analyticOnNhd_analyticPart hf z hz).differentiableAt)
    ((analyticOnNhd_coanalyticPart hf z hz).differentiableAt), conj_conj]

/-- Identification of canonical analytic and co-analytic parts: if `h, g` are holomorphic on
`ball 0 1` with `g 0 = 0` and `f z = h z + conj (g z)` on `ball 0 1`, then `f` is harmonic on
neighborhoods of `ball 0 1` and `(analyticPart f, coanalyticPart f)` together with their derivatives
agree with `(h, g)` on `ball 0 1`. -/
theorem eqOn_analyticPart_and_coanalyticPart {f h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg0 : g 0 = 0)
    (hf_eq : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) :
    HarmonicOnNhd f (ball (0 : ℂ) 1) ∧
      EqOn (analyticPart f) h (ball (0 : ℂ) 1) ∧
      EqOn (coanalyticPart f) g (ball (0 : ℂ) 1) ∧
      EqOn (deriv (analyticPart f)) (deriv h) (ball (0 : ℂ) 1) ∧
      EqOn (deriv (coanalyticPart f)) (deriv g) (ball (0 : ℂ) 1) := by
  have hh_an : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) := hh.analyticOnNhd isOpen_ball
  have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) := hg.analyticOnNhd isOpen_ball
  have hsum_harm : HarmonicOnNhd (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1) :=
    harmonicOnNhd_add_conj_of_analyticOnNhd hh_an hg_an
  have hf_harm : HarmonicOnNhd f (ball (0 : ℂ) 1) := fun z hz ↦ by
    have hev : (fun w ↦ h w + conj (g w)) =ᶠ[𝓝 z] f :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ (hf_eq w hw).symm
    exact (InnerProductSpace.harmonicAt_congr_nhds hev).mp (hsum_harm z hz)
  obtain ⟨heq_h, heq_g⟩ := eqOn_of_add_conj_eqOn_ball one_pos
    (analyticOnNhd_analyticPart hf_harm) (analyticOnNhd_coanalyticPart hf_harm)
    hh_an hg_an ((coanalyticPart_zero f).trans hg0.symm)
    fun z hz ↦ (eq_analyticPart_add_conj_coanalyticPart hf_harm hz).symm.trans (hf_eq z hz)
  exact ⟨hf_harm, heq_h, heq_g, deriv_eqOn_of_eqOn_ball heq_h, deriv_eqOn_of_eqOn_ball heq_g⟩

/-- For `hf : IsNormalizedSensePreservingHarmonic f`, `analyticPart f` belongs to the normalized
analytic class `Complex.IsNormalizedAnalytic`. -/
theorem IsNormalizedSensePreservingHarmonic.isNormalizedAnalytic_analyticPart {f : ℂ → ℂ}
    (hf : IsNormalizedSensePreservingHarmonic f) :
    IsNormalizedAnalytic (analyticPart f) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  rw [isNormalizedAnalytic_iff]
  refine ⟨differentiableOn_analyticPart hf.harmonicOnNhd, ?_, ?_⟩
  · have hsum := eq_analyticPart_add_conj_coanalyticPart hf.harmonicOnNhd h0
    rw [hf.map_zero, coanalyticPart_zero f, RingHom.map_zero, add_zero] at hsum
    exact hsum.symm
  · rw [deriv_analyticPart_eq_planarWirtingerDeriv hf.harmonicOnNhd h0,
      hf.planarWirtingerDeriv_zero]

/-- For `hf : IsNormalizedSensePreservingHarmonic f`,
`‖deriv (coanalyticPart f) z‖ < ‖deriv (analyticPart f) z‖` at every `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedSensePreservingHarmonic.norm_deriv_coanalyticPart_lt {f : ℂ → ℂ}
    (hf : IsNormalizedSensePreservingHarmonic f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv (coanalyticPart f) z‖ < ‖deriv (analyticPart f) z‖ := by
  rw [deriv_coanalyticPart_eq_conj_planarWirtingerDerivBar hf.harmonicOnNhd hz,
    deriv_analyticPart_eq_planarWirtingerDeriv hf.harmonicOnNhd hz, norm_conj]
  exact hf.isSensePreservingOn z hz

/-- For `hf : IsNormalizedSensePreservingHarmonic f`, `deriv (analyticPart f) z ≠ 0` throughout
`Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedSensePreservingHarmonic.deriv_analyticPart_ne_zero {f : ℂ → ℂ}
    (hf : IsNormalizedSensePreservingHarmonic f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (analyticPart f) z ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt (hf.norm_deriv_coanalyticPart_lt hz))

/-- Characterization of `Papers.arxiv_2606_19022.IsNormalizedSensePreservingHarmonic` via canonical
holomorphic decompositions `f = h + conj g` on `Metric.ball (0 : ℂ) 1`. -/
theorem isNormalizedSensePreservingHarmonic_iff_exists_add_conj {f : ℂ → ℂ} :
    IsNormalizedSensePreservingHarmonic f ↔
      ∃ h g : ℂ → ℂ, IsNormalizedAnalytic h ∧ DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
        g 0 = 0 ∧ (∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ < ‖deriv h z‖) ∧
        ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z) := by
  constructor
  · intro hf
    exact ⟨analyticPart f, coanalyticPart f, hf.isNormalizedAnalytic_analyticPart,
      differentiableOn_coanalyticPart hf.harmonicOnNhd, coanalyticPart_zero f,
      fun _ hz ↦ hf.norm_deriv_coanalyticPart_lt hz,
      fun _ hz ↦ eq_analyticPart_add_conj_coanalyticPart hf.harmonicOnNhd hz⟩
  · rintro ⟨h, g, hh, hg, hg0, hlt, hfeq⟩
    obtain ⟨hf_harm, _, _, _, _⟩ :=
      eqOn_analyticPart_and_coanalyticPart hh.differentiableOn hg hg0 hfeq
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hh_at : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ h z :=
      fun _ hz ↦ hh.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
    have hg_at : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ g z :=
      fun _ hz ↦ hg.differentiableAt (isOpen_ball.mem_nhds hz)
    have hsp_sum : IsSensePreservingOn (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1) :=
      (isSensePreservingOn_add_conj_iff hh_at hg_at).mpr hlt
    have hev0 : f =ᶠ[𝓝 (0 : ℂ)] fun w ↦ h w + conj (g w) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) fun w hw ↦ hfeq w hw
    have hsp : IsSensePreservingOn f (ball (0 : ℂ) 1) := fun z hz ↦ by
      have hevz : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ hfeq w hw
      rw [hevz.planarWirtingerDerivBar, hevz.planarWirtingerDeriv]
      exact hsp_sum z hz
    refine ⟨hf_harm, hsp, ?_, ?_⟩
    · rw [hfeq 0 h0, hh.map_zero, hg0, map_zero, add_zero]
    · rw [hev0.planarWirtingerDeriv, planarWirtingerDeriv_add_conj (hh_at 0 h0) (hg_at 0 h0),
        hh.deriv_zero]

/-- The class $\mathcal{S}_{\mathcal{H}}$ of normalized univalent sense-preserving harmonic mappings
on `Metric.ball (0 : ℂ) 1`. -/
def IsUnivalentHarmonic (f : ℂ → ℂ) : Prop :=
  IsNormalizedSensePreservingHarmonic f ∧ InjOn f (ball (0 : ℂ) 1)

/-- Definitional unfolding of `Papers.arxiv_2606_19022.IsUnivalentHarmonic`. -/
theorem isUnivalentHarmonic_def (f : ℂ → ℂ) :
    IsUnivalentHarmonic f ↔
      IsNormalizedSensePreservingHarmonic f ∧ InjOn f (ball (0 : ℂ) 1) := by
  rw [IsUnivalentHarmonic]

@[simp, grind =]
theorem isUnivalentHarmonic_iff {f : ℂ → ℂ} :
    IsUnivalentHarmonic f ↔
      IsNormalizedSensePreservingHarmonic f ∧ InjOn f (ball (0 : ℂ) 1) := by
  rw [IsUnivalentHarmonic]

end CanonicalParts

/-! ### Second complex dilatation, harmonic Bloch class, and pre-Schwarzian norms -/

section DilatationBlochPreSchwarzian

/-- The second complex dilatation
$\omega_f(z) = \overline{\partial_{\bar z} f(z)} / \partial_z f(z)$ of `f : ℂ → ℂ` at `z`. -/
noncomputable def harmonicDilatation (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  conj (planarWirtingerDerivBar f z) / planarWirtingerDeriv f z

/-- Function-level unfolding of `Papers.arxiv_2606_19022.harmonicDilatation`. -/
theorem harmonicDilatation_def (f : ℂ → ℂ) :
    harmonicDilatation f =
      fun z ↦ conj (planarWirtingerDerivBar f z) / planarWirtingerDeriv f z := by
  ext z; rw [harmonicDilatation]

@[simp, grind =]
theorem harmonicDilatation_apply (f : ℂ → ℂ) (z : ℂ) :
    harmonicDilatation f z = conj (planarWirtingerDerivBar f z) / planarWirtingerDeriv f z := by
  rw [harmonicDilatation]

/-- For `f` harmonic on neighborhoods of `ball 0 1`, `harmonicDilatation f z` equals
`deriv (coanalyticPart f) z / deriv (analyticPart f) z` at every `z ∈ ball 0 1`. -/
theorem harmonicDilatation_eq_deriv_coanalyticPart_div {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicDilatation f z = deriv (coanalyticPart f) z / deriv (analyticPart f) z := by
  rw [harmonicDilatation_apply, ← deriv_coanalyticPart_eq_conj_planarWirtingerDerivBar hf hz,
    ← deriv_analyticPart_eq_planarWirtingerDeriv hf hz]

/-- On `ball 0 1`, the second dilatation of `w ↦ h w + conj (g w)` for holomorphic `h, g` equals
`deriv g z / deriv h z`. -/
theorem harmonicDilatation_add_conj {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicDilatation (fun w ↦ h w + conj (g w)) z = deriv g z / deriv h z := by
  have hh_at := hh.differentiableAt (isOpen_ball.mem_nhds hz)
  have hg_at := hg.differentiableAt (isOpen_ball.mem_nhds hz)
  rw [harmonicDilatation_apply, planarWirtingerDerivBar_add_conj hh_at hg_at,
    planarWirtingerDeriv_add_conj hh_at hg_at, conj_conj]

/-- For `hf : IsNormalizedSensePreservingHarmonic f`, `harmonicDilatation f` is holomorphic on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedSensePreservingHarmonic.differentiableOn_harmonicDilatation {f : ℂ → ℂ}
    (hf : IsNormalizedSensePreservingHarmonic f) :
    DifferentiableOn ℂ (harmonicDilatation f) (ball (0 : ℂ) 1) := by
  have hdiff : DifferentiableOn ℂ
      (fun z ↦ deriv (coanalyticPart f) z / deriv (analyticPart f) z) (ball (0 : ℂ) 1) :=
    ((differentiableOn_coanalyticPart hf.harmonicOnNhd).deriv isOpen_ball).div
      ((differentiableOn_analyticPart hf.harmonicOnNhd).deriv isOpen_ball)
      fun _ hz ↦ hf.deriv_analyticPart_ne_zero hz
  exact hdiff.congr fun _ hz ↦ harmonicDilatation_eq_deriv_coanalyticPart_div hf.harmonicOnNhd hz

/-- For `hf : IsNormalizedSensePreservingHarmonic f`, `‖harmonicDilatation f z‖ < 1` at every
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedSensePreservingHarmonic.norm_harmonicDilatation_lt_one {f : ℂ → ℂ}
    (hf : IsNormalizedSensePreservingHarmonic f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖harmonicDilatation f z‖ < 1 := by
  rw [harmonicDilatation_eq_deriv_coanalyticPart_div hf.harmonicOnNhd hz, norm_div,
    div_lt_one (norm_pos_iff.mpr (hf.deriv_analyticPart_ne_zero hz))]
  exact hf.norm_deriv_coanalyticPart_lt hz

/-- For `hf : IsNormalizedSensePreservingHarmonic f`, `harmonicDilatation f` maps `ball 0 1` into
`ball 0 1`. -/
theorem IsNormalizedSensePreservingHarmonic.mapsTo_harmonicDilatation {f : ℂ → ℂ}
    (hf : IsNormalizedSensePreservingHarmonic f) :
    MapsTo (harmonicDilatation f) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  fun _ hz ↦ mem_ball_zero_iff.mpr (hf.norm_harmonicDilatation_lt_one hz)

/-- The pointwise harmonic Bloch weight $(1 - |z|^2)\Lambda_f(z)$ on `ℂ`. -/
noncomputable def harmonicBlochWeight (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  (1 - ‖z‖ ^ 2) * maxDirectionalStretch f z

/-- Function-level unfolding of `Papers.arxiv_2606_19022.harmonicBlochWeight`. -/
theorem harmonicBlochWeight_def (f : ℂ → ℂ) :
    harmonicBlochWeight f = fun z ↦ (1 - ‖z‖ ^ 2) * maxDirectionalStretch f z := by
  ext z; rw [harmonicBlochWeight]

@[simp, grind =]
theorem harmonicBlochWeight_apply (f : ℂ → ℂ) (z : ℂ) :
    harmonicBlochWeight f z = (1 - ‖z‖ ^ 2) * maxDirectionalStretch f z := by
  rw [harmonicBlochWeight]

/-- On `ball 0 1`, the harmonic Bloch weight of a harmonic mapping equals
`(1 - ‖z‖^2) * (‖deriv (analyticPart f) z‖ + ‖deriv (coanalyticPart f) z‖)`. -/
theorem harmonicBlochWeight_eq_norm_deriv {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicBlochWeight f z =
      (1 - ‖z‖ ^ 2) * (‖deriv (analyticPart f) z‖ + ‖deriv (coanalyticPart f) z‖) := by
  rw [harmonicBlochWeight_apply, maxDirectionalStretch_apply,
    ← deriv_analyticPart_eq_planarWirtingerDeriv hf hz,
    deriv_coanalyticPart_eq_conj_planarWirtingerDerivBar hf hz, norm_conj]

/-- Predicate asserting that the harmonic Bloch weight of `f` on `Metric.ball (0 : ℂ) 1` is bounded
above by `B`. -/
def IsHarmonicBlochBoundedBy (f : ℂ → ℂ) (B : ℝ) : Prop :=
  ∀ z ∈ ball (0 : ℂ) 1, harmonicBlochWeight f z ≤ B

/-- Definitional unfolding of `Papers.arxiv_2606_19022.IsHarmonicBlochBoundedBy`. -/
theorem isHarmonicBlochBoundedBy_def (f : ℂ → ℂ) (B : ℝ) :
    IsHarmonicBlochBoundedBy f B ↔ ∀ z ∈ ball (0 : ℂ) 1, harmonicBlochWeight f z ≤ B := by
  rw [IsHarmonicBlochBoundedBy]

@[simp, grind =]
theorem isHarmonicBlochBoundedBy_iff {f : ℂ → ℂ} {B : ℝ} :
    IsHarmonicBlochBoundedBy f B ↔ ∀ z ∈ ball (0 : ℂ) 1, harmonicBlochWeight f z ≤ B := by
  rw [IsHarmonicBlochBoundedBy]

/-- A mapping `f : ℂ → ℂ` is *harmonic Bloch* on `Metric.ball (0 : ℂ) 1` if its harmonic Bloch
weight is bounded above on `Metric.ball (0 : ℂ) 1`. -/
def IsHarmonicBloch (f : ℂ → ℂ) : Prop :=
  ∃ B : ℝ, IsHarmonicBlochBoundedBy f B

/-- Definitional unfolding of `Papers.arxiv_2606_19022.IsHarmonicBloch`. -/
theorem isHarmonicBloch_def (f : ℂ → ℂ) :
    IsHarmonicBloch f ↔ ∃ B : ℝ, IsHarmonicBlochBoundedBy f B := by
  rw [IsHarmonicBloch]

@[simp, grind =]
theorem isHarmonicBloch_iff {f : ℂ → ℂ} :
    IsHarmonicBloch f ↔ ∃ B : ℝ, IsHarmonicBlochBoundedBy f B := by
  rw [IsHarmonicBloch]

/-- `IsHarmonicBloch f` is equivalent to `BddAbove (harmonicBlochWeight f '' ball 0 1)`. -/
theorem isHarmonicBloch_iff_bddAbove {f : ℂ → ℂ} :
    IsHarmonicBloch f ↔ BddAbove (harmonicBlochWeight f '' ball (0 : ℂ) 1) := by
  constructor
  · rintro ⟨B, hB⟩
    exact ⟨B, by rintro _ ⟨z, hz, rfl⟩; exact hB z hz⟩
  · rintro ⟨B, hB⟩
    exact ⟨B, fun z hz ↦ hB ⟨z, hz, rfl⟩⟩

/-- The harmonic Bloch seminorm $\beta_f = \sup_{z \in \mathbb{D}} (1 - |z|^2)\Lambda_f(z)$ on the
open unit disk `Metric.ball (0 : ℂ) 1`. -/
noncomputable def diskHarmonicBlochSeminorm (f : ℂ → ℂ) : ℝ :=
  sSup (harmonicBlochWeight f '' ball (0 : ℂ) 1)

/-- Definitional unfolding of `Papers.arxiv_2606_19022.diskHarmonicBlochSeminorm`. -/
theorem diskHarmonicBlochSeminorm_def (f : ℂ → ℂ) :
    diskHarmonicBlochSeminorm f = sSup (harmonicBlochWeight f '' ball (0 : ℂ) 1) := by
  rw [diskHarmonicBlochSeminorm]

/-- `IsHarmonicBlochBoundedBy f B` holds if and only if the harmonic Bloch weight image on
`ball 0 1` is bounded above and `diskHarmonicBlochSeminorm f ≤ B`. -/
theorem isHarmonicBlochBoundedBy_iff_bddAbove_and_seminorm_le {f : ℂ → ℂ} {B : ℝ} :
    IsHarmonicBlochBoundedBy f B ↔
      BddAbove (harmonicBlochWeight f '' ball (0 : ℂ) 1) ∧ diskHarmonicBlochSeminorm f ≤ B := by
  have hne : (harmonicBlochWeight f '' ball (0 : ℂ) 1).Nonempty :=
    ⟨harmonicBlochWeight f 0, 0, mem_ball_self one_pos, rfl⟩
  constructor
  · intro hB
    have hbdd : BddAbove (harmonicBlochWeight f '' ball (0 : ℂ) 1) :=
      ⟨B, by rintro _ ⟨z, hz, rfl⟩; exact hB z hz⟩
    refine ⟨hbdd, csSup_le hne ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hB z hz
  · rintro ⟨hbdd, hle⟩ z hz
    exact (le_csSup hbdd ⟨z, hz, rfl⟩).trans hle

/-- The analytic pre-Schwarzian derivative $P_h(z) = h''(z) / h'(z)$. -/
noncomputable def analyticPreSchwarzian (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (deriv h) z / deriv h z

/-- Function-level unfolding of `Papers.arxiv_2606_19022.analyticPreSchwarzian`. -/
theorem analyticPreSchwarzian_def (h : ℂ → ℂ) :
    analyticPreSchwarzian h = fun z ↦ deriv (deriv h) z / deriv h z := by
  ext z; rw [analyticPreSchwarzian]

@[simp, grind =]
theorem analyticPreSchwarzian_apply (h : ℂ → ℂ) (z : ℂ) :
    analyticPreSchwarzian h z = deriv (deriv h) z / deriv h z := by
  rw [analyticPreSchwarzian]

/-- The analytic pre-Schwarzian norm $\|P_h\| = \sup_{z \in \mathbb{D}} (1 - |z|^2)|P_h(z)|$. -/
noncomputable def analyticPreSchwarzianNorm (h : ℂ → ℂ) : ℝ :=
  sSup ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * ‖analyticPreSchwarzian h z‖) '' ball (0 : ℂ) 1)

/-- Definitional unfolding of `Papers.arxiv_2606_19022.analyticPreSchwarzianNorm`. -/
theorem analyticPreSchwarzianNorm_def (h : ℂ → ℂ) :
    analyticPreSchwarzianNorm h =
      sSup ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * ‖analyticPreSchwarzian h z‖) '' ball (0 : ℂ) 1) := by
  rw [analyticPreSchwarzianNorm]

/-- The Kanas--Klimek-Smęt pre-Schwarzian expression
$\mathbf{P}_f(z) = h''(z)/h'(z) + 2\overline{p(z)}p'(z)/(1 + |p(z)|^2)$ for a harmonic mapping with
analytic part $h$ and dilatation square-root $p$ ($\omega = p^2$). -/
noncomputable def kanasPreSchwarzian (h p : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (deriv h) z / deriv h z + 2 * conj (p z) * deriv p z / (1 + (‖p z‖ ^ 2 : ℂ))

/-- Function-level unfolding of `Papers.arxiv_2606_19022.kanasPreSchwarzian`. -/
theorem kanasPreSchwarzian_def (h p : ℂ → ℂ) :
    kanasPreSchwarzian h p =
      fun z ↦ deriv (deriv h) z / deriv h z +
        2 * conj (p z) * deriv p z / (1 + (‖p z‖ ^ 2 : ℂ)) := by
  ext z; rw [kanasPreSchwarzian]

@[simp, grind =]
theorem kanasPreSchwarzian_apply (h p : ℂ → ℂ) (z : ℂ) :
    kanasPreSchwarzian h p z =
      deriv (deriv h) z / deriv h z + 2 * conj (p z) * deriv p z / (1 + (‖p z‖ ^ 2 : ℂ)) := by
  rw [kanasPreSchwarzian]

/-- The Hernández--Martín harmonic pre-Schwarzian derivative
$P_f(z) = (\partial_z f)'(z) / \partial_z f(z)
  - \overline{\omega_f(z)}\omega_f'(z) / (1 - |\omega_f(z)|^2)$. -/
noncomputable def harmonicPreSchwarzian (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (planarWirtingerDeriv f) z / planarWirtingerDeriv f z -
    conj (harmonicDilatation f z) * deriv (harmonicDilatation f) z /
      (1 - (‖harmonicDilatation f z‖ ^ 2 : ℂ))

/-- Function-level unfolding of `Papers.arxiv_2606_19022.harmonicPreSchwarzian`. -/
theorem harmonicPreSchwarzian_def (f : ℂ → ℂ) :
    harmonicPreSchwarzian f =
      fun z ↦ deriv (planarWirtingerDeriv f) z / planarWirtingerDeriv f z -
        conj (harmonicDilatation f z) * deriv (harmonicDilatation f) z /
          (1 - (‖harmonicDilatation f z‖ ^ 2 : ℂ)) := by
  ext z; rw [harmonicPreSchwarzian]

@[simp, grind =]
theorem harmonicPreSchwarzian_apply (f : ℂ → ℂ) (z : ℂ) :
    harmonicPreSchwarzian f z =
      deriv (planarWirtingerDeriv f) z / planarWirtingerDeriv f z -
        conj (harmonicDilatation f z) * deriv (harmonicDilatation f) z /
          (1 - (‖harmonicDilatation f z‖ ^ 2 : ℂ)) := by
  rw [harmonicPreSchwarzian]

/-- The hyperbolic pre-Schwarzian weight $(1 - |z|^2)|P_f(z)|$. -/
noncomputable def harmonicPreSchwarzianWeight (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  (1 - ‖z‖ ^ 2) * ‖harmonicPreSchwarzian f z‖

/-- Function-level unfolding of `Papers.arxiv_2606_19022.harmonicPreSchwarzianWeight`. -/
theorem harmonicPreSchwarzianWeight_def (f : ℂ → ℂ) :
    harmonicPreSchwarzianWeight f = fun z ↦ (1 - ‖z‖ ^ 2) * ‖harmonicPreSchwarzian f z‖ := by
  ext z; rw [harmonicPreSchwarzianWeight]

@[simp, grind =]
theorem harmonicPreSchwarzianWeight_apply (f : ℂ → ℂ) (z : ℂ) :
    harmonicPreSchwarzianWeight f z = (1 - ‖z‖ ^ 2) * ‖harmonicPreSchwarzian f z‖ := by
  rw [harmonicPreSchwarzianWeight]

/-- The harmonic pre-Schwarzian norm $\|P_f\| = \sup_{z \in \mathbb{D}} (1 - |z|^2)|P_f(z)|$. -/
noncomputable def harmonicPreSchwarzianNorm (f : ℂ → ℂ) : ℝ :=
  sSup (harmonicPreSchwarzianWeight f '' ball (0 : ℂ) 1)

/-- Definitional unfolding of `Papers.arxiv_2606_19022.harmonicPreSchwarzianNorm`. -/
theorem harmonicPreSchwarzianNorm_def (f : ℂ → ℂ) :
    harmonicPreSchwarzianNorm f = sSup (harmonicPreSchwarzianWeight f '' ball (0 : ℂ) 1) := by
  rw [harmonicPreSchwarzianNorm]

/-- On `Metric.ball (0 : ℂ) 1`, the harmonic pre-Schwarzian derivative of
`hf : IsNormalizedSensePreservingHarmonic f` is expressed in terms of `analyticPart f` and
`harmonicDilatation f` as $h''(z)/h'(z) - \overline{\omega(z)}\omega'(z)/(1 - |\omega(z)|^2)$. -/
theorem IsNormalizedSensePreservingHarmonic.harmonicPreSchwarzian_eq_analyticPart {f : ℂ → ℂ}
    (hf : IsNormalizedSensePreservingHarmonic f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicPreSchwarzian f z =
      deriv (deriv (analyticPart f)) z / deriv (analyticPart f) z -
        conj (harmonicDilatation f z) * deriv (harmonicDilatation f) z /
          (1 - (‖harmonicDilatation f z‖ ^ 2 : ℂ)) := by
  have heq : EqOn (deriv (analyticPart f)) (planarWirtingerDeriv f) (ball (0 : ℂ) 1) :=
    fun _ hw ↦ deriv_analyticPart_eq_planarWirtingerDeriv hf.harmonicOnNhd hw
  rw [harmonicPreSchwarzian_apply, ← heq hz, ← deriv_eqOn_of_eqOn_ball heq hz]

private lemma planarWirtingerDeriv_mul_of_differentiableAt {u v : ℂ → ℂ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    planarWirtingerDeriv (fun w ↦ u w * v w) z =
      u z * planarWirtingerDeriv v z + v z * planarWirtingerDeriv u z := by
  simp only [planarWirtingerDeriv_eq_fderiv]
  change (2 : ℂ)⁻¹ * (fderiv ℝ (u * v) z 1 - I * fderiv ℝ (u * v) z I) = _
  rw [fderiv_mul hu hv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

private lemma planarWirtingerDeriv_ofReal_log {φ : ℂ → ℝ} {z : ℂ}
    (hφ_pos : 0 < φ z) (hφ_diff : DifferentiableAt ℝ φ z) :
    planarWirtingerDeriv (fun w ↦ ((Real.log (φ w)) : ℂ)) z =
      planarWirtingerDeriv (fun w ↦ (φ w : ℂ)) z / (φ z : ℂ) := by
  have hlog : HasFDerivAt (fun w ↦ Real.log (φ w)) ((φ z)⁻¹ • fderiv ℝ φ z) z :=
    (Real.hasStrictDerivAt_log hφ_pos.ne').hasDerivAt.comp_hasFDerivAt z hφ_diff.hasFDerivAt
  have hlogC : HasFDerivAt (fun w ↦ ((Real.log (φ w)) : ℂ))
      (ofRealCLM.comp ((φ z)⁻¹ • fderiv ℝ φ z)) z :=
    ofRealCLM.hasFDerivAt.comp z hlog
  have hφC : HasFDerivAt (fun w ↦ (φ w : ℂ)) (ofRealCLM.comp (fderiv ℝ φ z)) z :=
    ofRealCLM.hasFDerivAt.comp z hφ_diff.hasFDerivAt
  rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv, hlogC.fderiv, hφC.fderiv]
  have hne : (φ z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hφ_pos.ne'
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, ofRealCLM_apply, smul_eq_mul,
    ofReal_mul, ofReal_inv]
  field_simp [hne]

private lemma differentiableAt_normSq_of_differentiableAt {u : ℂ → ℂ} {z : ℂ}
    (hu : DifferentiableAt ℂ u z) :
    DifferentiableAt ℝ (fun w ↦ ‖u w‖ ^ 2) z ∧
      planarWirtingerDeriv (fun w ↦ ((‖u w‖ ^ 2 : ℝ) : ℂ)) z = conj (u z) * deriv u z := by
  have huR : DifferentiableAt ℝ u z := hu.restrictScalars ℝ
  have hconj_u : DifferentiableAt ℝ (fun w ↦ conj (u w)) z :=
    conjCLE.differentiableAt.comp z huR
  have hprod_eq : (fun w ↦ ((‖u w‖ ^ 2 : ℝ) : ℂ)) = fun w ↦ u w * conj (u w) := by
    ext w
    rw [mul_conj, normSq_eq_norm_sq]
  have hprodR : DifferentiableAt ℝ (fun w ↦ ((‖u w‖ ^ 2 : ℝ) : ℂ)) z := by
    rw [hprod_eq]
    exact huR.mul hconj_u
  have hreal : DifferentiableAt ℝ (fun w ↦ ‖u w‖ ^ 2) z := by
    change DifferentiableAt ℝ (Complex.reCLM ∘ fun w ↦ ((‖u w‖ ^ 2 : ℝ) : ℂ)) z
    exact Complex.reCLM.differentiableAt.comp z hprodR
  refine ⟨hreal, ?_⟩
  rw [hprod_eq, planarWirtingerDeriv_mul_of_differentiableAt huR hconj_u,
    planarWirtingerDeriv_of_differentiableAt hu]
  have hconj_comp : (fun w ↦ conj (u w)) = (conj : ℂ → ℂ) ∘ u := rfl
  have hconj_diff : DifferentiableAt ℝ (conj : ℂ → ℂ) (u z) := conjCLE.differentiableAt
  rw [hconj_comp, planarWirtingerDeriv_comp hconj_diff huR,
    planarWirtingerDeriv_conj, planarWirtingerDerivBar_of_differentiableAt hu,
    zero_mul, map_zero, mul_zero, add_zero, mul_zero, zero_add]

/-- **Hernández--Martín log-Jacobian formula.** For every normalized sense-preserving harmonic
mapping `f` on `Metric.ball (0 : ℂ) 1` and every `z ∈ Metric.ball (0 : ℂ) 1`,
$\partial_z (\log J_f)(z) = P_f(z)$. -/
theorem IsNormalizedSensePreservingHarmonic.planarWirtingerDeriv_log_complexJacobian {f : ℂ → ℂ}
    (hf : IsNormalizedSensePreservingHarmonic f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    planarWirtingerDeriv (fun w ↦ ((Real.log (complexJacobian f w)) : ℂ)) z =
      harmonicPreSchwarzian f z := by
  let h' : ℂ → ℂ := deriv (analyticPart f)
  let ω : ℂ → ℂ := harmonicDilatation f
  have hh'_diff : DifferentiableAt ℂ h' z :=
    ((differentiableOn_analyticPart hf.harmonicOnNhd).deriv isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds hz)
  have hω_diff : DifferentiableAt ℂ ω z :=
    hf.differentiableOn_harmonicDilatation.differentiableAt (isOpen_ball.mem_nhds hz)
  obtain ⟨hh'_real, hh'_wirt⟩ := differentiableAt_normSq_of_differentiableAt hh'_diff
  obtain ⟨hω_real, hω_wirt⟩ := differentiableAt_normSq_of_differentiableAt hω_diff
  have hh'_ne : h' z ≠ 0 := hf.deriv_analyticPart_ne_zero hz
  have hh'_pos : 0 < ‖h' z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh'_ne)
  have hω_lt : ‖ω z‖ < 1 := hf.norm_harmonicDilatation_lt_one hz
  have h1ω_pos : 0 < 1 - ‖ω z‖ ^ 2 := by nlinarith [norm_nonneg (ω z)]
  have hJ_eq : ∀ w ∈ ball (0 : ℂ) 1, complexJacobian f w = ‖h' w‖ ^ 2 * (1 - ‖ω w‖ ^ 2) := by
    intro w hw
    have hh'w_ne : h' w ≠ 0 := hf.deriv_analyticPart_ne_zero hw
    have hgw : ‖planarWirtingerDerivBar f w‖ = ‖ω w‖ * ‖h' w‖ := by
      have h1 := harmonicDilatation_eq_deriv_coanalyticPart_div hf.harmonicOnNhd hw
      rw [deriv_coanalyticPart_eq_conj_planarWirtingerDerivBar hf.harmonicOnNhd hw] at h1
      have hmul : ω w * h' w = conj (planarWirtingerDerivBar f w) := by
        dsimp [ω, h']; rw [h1, div_mul_cancel₀ _ hh'w_ne]
      simpa [norm_mul, norm_conj] using congrArg norm hmul.symm
    rw [complexJacobian_apply, ← deriv_analyticPart_eq_planarWirtingerDeriv hf.harmonicOnNhd hw,
      hgw]
    dsimp [h']
    ring
  have hlog_ev : (fun w ↦ ((Real.log (complexJacobian f w)) : ℂ)) =ᶠ[𝓝 z]
      fun w ↦ ((Real.log (‖h' w‖ ^ 2)) : ℂ) + ((Real.log (1 - ‖ω w‖ ^ 2)) : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have hw_h' : 0 < ‖h' w‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (hf.deriv_analyticPart_ne_zero hw))
    have hw_ω : 0 < 1 - ‖ω w‖ ^ 2 := by
      have := hf.norm_harmonicDilatation_lt_one hw
      nlinarith [norm_nonneg (ω w)]
    rw [hJ_eq w hw, Real.log_mul hw_h'.ne' hw_ω.ne', ofReal_add]
  have hlog1_diff : DifferentiableAt ℝ (fun w ↦ ((Real.log (‖h' w‖ ^ 2)) : ℂ)) z :=
    ofRealCLM.differentiableAt.comp z (hh'_real.log hh'_pos.ne')
  have h1ω_real : DifferentiableAt ℝ (fun w ↦ 1 - ‖ω w‖ ^ 2) z :=
    hω_real.const_sub (1 : ℝ)
  have hlog2_diff : DifferentiableAt ℝ (fun w ↦ ((Real.log (1 - ‖ω w‖ ^ 2)) : ℂ)) z :=
    ofRealCLM.differentiableAt.comp z (h1ω_real.log h1ω_pos.ne')
  rw [hlog_ev.planarWirtingerDeriv, planarWirtingerDeriv_add hlog1_diff hlog2_diff,
    planarWirtingerDeriv_ofReal_log hh'_pos hh'_real,
    planarWirtingerDeriv_ofReal_log h1ω_pos h1ω_real]
  have hsub_wirt : planarWirtingerDeriv (fun w ↦ ((1 - ‖ω w‖ ^ 2 : ℝ) : ℂ)) z =
      -planarWirtingerDeriv (fun w ↦ ((‖ω w‖ ^ 2 : ℝ) : ℂ)) z := by
    have h1ωC : HasFDerivAt (fun w ↦ ((1 - ‖ω w‖ ^ 2 : ℝ) : ℂ))
        (ofRealCLM.comp (fderiv ℝ (fun w ↦ 1 - ‖ω w‖ ^ 2) z)) z :=
      ofRealCLM.hasFDerivAt.comp z h1ω_real.hasFDerivAt
    have hωC : HasFDerivAt (fun w ↦ ((‖ω w‖ ^ 2 : ℝ) : ℂ))
        (ofRealCLM.comp (fderiv ℝ (fun w ↦ ‖ω w‖ ^ 2) z)) z :=
      ofRealCLM.hasFDerivAt.comp z hω_real.hasFDerivAt
    rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv, h1ωC.fderiv, hωC.fderiv,
      fderiv_const_sub]
    simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply, ofRealCLM_apply, ofReal_neg]
    ring
  rw [hh'_wirt, hsub_wirt, hω_wirt, hf.harmonicPreSchwarzian_eq_analyticPart hz]
  push_cast
  have hconj_ne : conj (h' z) ≠ 0 := fun hc ↦ hh'_ne (by simpa using congrArg conj hc)
  have hns : ((‖h' z‖ : ℂ) ^ 2) = h' z * conj (h' z) := by
    rw [mul_conj, normSq_eq_norm_sq]; push_cast; rfl
  rw [hns]
  have hcancel : conj (h' z) * deriv h' z / (h' z * conj (h' z)) = deriv h' z / h' z := by
    field_simp [hh'_ne, hconj_ne]
  rw [hcancel]
  dsimp [h', ω]
  ring

/-- **Hernández--Martín log-Jacobian formula.** For every normalized sense-preserving harmonic
mapping `f` on `Metric.ball (0 : ℂ) 1` and every `z ∈ Metric.ball (0 : ℂ) 1`,
$\partial_z (\log J_f)(z) = P_f(z)$. -/
theorem planarWirtingerDeriv_log_complexJacobian {f : ℂ → ℂ}
    (hf : IsNormalizedSensePreservingHarmonic f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    planarWirtingerDeriv (fun w ↦ ((Real.log (complexJacobian f w)) : ℂ)) z =
      harmonicPreSchwarzian f z :=
  hf.planarWirtingerDeriv_log_complexJacobian hz

end DilatationBlochPreSchwarzian

/-! ### Special close-to-convex harmonic class $\mathcal{H}_c$, constructor, and extremal part -/

section SpecialCloseToConvex

/-- The special close-to-convex harmonic class $\mathcal{H}_c$ (`-1 / 2 ≤ c ≤ 0`): normalized
sense-preserving harmonic mappings `f` on `Metric.ball (0 : ℂ) 1` whose canonical analytic part
belongs to `Complex.IsConvexOfOrder c`. -/
def IsSpecialCloseToConvexHarmonic (c : ℝ) (f : ℂ → ℂ) : Prop :=
  c ∈ Icc (-1 / 2 : ℝ) 0 ∧ IsNormalizedSensePreservingHarmonic f ∧
    IsConvexOfOrder c (analyticPart f)

/-- Definitional unfolding of `Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic`. -/
theorem isSpecialCloseToConvexHarmonic_def (c : ℝ) (f : ℂ → ℂ) :
    IsSpecialCloseToConvexHarmonic c f ↔
      c ∈ Icc (-1 / 2 : ℝ) 0 ∧ IsNormalizedSensePreservingHarmonic f ∧
        IsConvexOfOrder c (analyticPart f) := by
  rw [IsSpecialCloseToConvexHarmonic]

@[simp, grind =]
theorem isSpecialCloseToConvexHarmonic_iff {c : ℝ} {f : ℂ → ℂ} :
    IsSpecialCloseToConvexHarmonic c f ↔
      c ∈ Icc (-1 / 2 : ℝ) 0 ∧ IsNormalizedSensePreservingHarmonic f ∧
        IsConvexOfOrder c (analyticPart f) := by
  rw [IsSpecialCloseToConvexHarmonic]

/-- Parameter range `-1 / 2 ≤ c ≤ 0` for
`Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic c f`. -/
theorem IsSpecialCloseToConvexHarmonic.mem_Icc {c : ℝ} {f : ℂ → ℂ}
    (hf : IsSpecialCloseToConvexHarmonic c f) :
    c ∈ Icc (-1 / 2 : ℝ) 0 := hf.1

/-- Underlying `Papers.arxiv_2606_19022.IsNormalizedSensePreservingHarmonic` membership from
`Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic`. -/
theorem IsSpecialCloseToConvexHarmonic.isNormalizedSensePreservingHarmonic {c : ℝ} {f : ℂ → ℂ}
    (hf : IsSpecialCloseToConvexHarmonic c f) :
    IsNormalizedSensePreservingHarmonic f := hf.2.1

/-- The canonical analytic part of `f ∈ Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic c`
belongs to `Complex.IsConvexOfOrder c`. -/
theorem IsSpecialCloseToConvexHarmonic.isConvexOfOrder_analyticPart {c : ℝ} {f : ℂ → ℂ}
    (hf : IsSpecialCloseToConvexHarmonic c f) :
    IsConvexOfOrder c (analyticPart f) := hf.2.2

/-- Membership in `Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic c` is preserved by
agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsSpecialCloseToConvexHarmonic.congr {c : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsSpecialCloseToConvexHarmonic c f₁) (heq : EqOn f₁ f₂ (ball (0 : ℂ) 1)) :
    IsSpecialCloseToConvexHarmonic c f₂ := by
  have hf₂ := hf.isNormalizedSensePreservingHarmonic.congr heq
  obtain ⟨_, heq_h, _, _, _⟩ := eqOn_analyticPart_and_coanalyticPart
    (differentiableOn_analyticPart hf.isNormalizedSensePreservingHarmonic.harmonicOnNhd)
    (differentiableOn_coanalyticPart hf.isNormalizedSensePreservingHarmonic.harmonicOnNhd)
    (coanalyticPart_zero f₁)
    fun z hz ↦ (heq hz).symm.trans
      (eq_analyticPart_add_conj_coanalyticPart
        hf.isNormalizedSensePreservingHarmonic.harmonicOnNhd hz)
  exact ⟨hf.mem_Icc, hf₂, hf.isConvexOfOrder_analyticPart.congr heq_h.symm⟩

/-- Characterization of `Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic c f` via decomposed
pairs `(h, g)` with `h ∈ IsConvexOfOrder c`. -/
theorem isSpecialCloseToConvexHarmonic_iff_exists_add_conj {c : ℝ} {f : ℂ → ℂ} :
    IsSpecialCloseToConvexHarmonic c f ↔
      c ∈ Icc (-1 / 2 : ℝ) 0 ∧
        ∃ h g : ℂ → ℂ, IsConvexOfOrder c h ∧ DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
          g 0 = 0 ∧ (∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ < ‖deriv h z‖) ∧
          ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z) := by
  constructor
  · intro hf
    exact ⟨hf.mem_Icc, analyticPart f, coanalyticPart f, hf.isConvexOfOrder_analyticPart,
      differentiableOn_coanalyticPart hf.isNormalizedSensePreservingHarmonic.harmonicOnNhd,
      coanalyticPart_zero f,
      fun _ hz ↦ hf.isNormalizedSensePreservingHarmonic.norm_deriv_coanalyticPart_lt hz,
      fun _ hz ↦ eq_analyticPart_add_conj_coanalyticPart
        hf.isNormalizedSensePreservingHarmonic.harmonicOnNhd hz⟩
  · rintro ⟨hc, h, g, hh, hg, hg0, hlt, hfeq⟩
    have hf_norm : IsNormalizedSensePreservingHarmonic f :=
      isNormalizedSensePreservingHarmonic_iff_exists_add_conj.mpr
        ⟨h, g, hh.isNormalizedAnalytic, hg, hg0, hlt, hfeq⟩
    obtain ⟨_, heq_h, _, _, _⟩ :=
      eqOn_analyticPart_and_coanalyticPart hh.isNormalizedAnalytic.differentiableOn hg hg0 hfeq
    exact ⟨hc, hf_norm, hh.congr heq_h.symm⟩

private lemma exists_primitive_zero_on_ball {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) :
    ∃ G : ℂ → ℂ, G 0 = 0 ∧ ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt G (F z) z := by
  obtain ⟨G, hG⟩ := hF.isExactOn_ball
  exact ⟨fun z ↦ G z - G 0, sub_self (G 0), fun z hz ↦ (hG z hz).sub_const (G 0)⟩

/-- Holomorphic primitive `g` on `Metric.ball (0 : ℂ) 1` solving `g 0 = 0` and
`g' z = ω z * deriv h z` when `z ↦ ω z * deriv h z` is complex-differentiable on `ball 0 1`
(and `0` otherwise). -/
noncomputable def coanalyticFromDilatation (h ω : ℂ → ℂ) : ℂ → ℂ := by
  classical
  exact if hd : DifferentiableOn ℂ (fun z ↦ ω z * deriv h z) (ball (0 : ℂ) 1) then
    (exists_primitive_zero_on_ball hd).choose
  else 0

/-- Definitional unfolding of `Papers.arxiv_2606_19022.coanalyticFromDilatation`: when
`hd : DifferentiableOn ℂ (fun z ↦ ω z * deriv h z) (ball 0 1)` fails,
`coanalyticFromDilatation h ω = 0`, and otherwise it selects a `0`-normalized primitive on
`ball 0 1`. -/
theorem coanalyticFromDilatation_def (h ω : ℂ → ℂ) :
    (¬ DifferentiableOn ℂ (fun z ↦ ω z * deriv h z) (ball (0 : ℂ) 1) →
        coanalyticFromDilatation h ω = 0) ∧
      (DifferentiableOn ℂ (fun z ↦ ω z * deriv h z) (ball (0 : ℂ) 1) →
        coanalyticFromDilatation h ω 0 = 0 ∧
          ∀ z ∈ ball (0 : ℂ) 1,
            HasDerivAt (coanalyticFromDilatation h ω) (ω z * deriv h z) z) := by
  classical
  refine ⟨fun hnd ↦ by simp [coanalyticFromDilatation, hnd], fun hd ↦ ?_⟩
  simp only [coanalyticFromDilatation, hd, ↓reduceDIte]
  exact (exists_primitive_zero_on_ball hd).choose_spec

/-- `coanalyticFromDilatation h ω` vanishes at `0`. -/
@[simp, grind =]
theorem coanalyticFromDilatation_zero (h ω : ℂ → ℂ) :
    coanalyticFromDilatation h ω 0 = 0 := by
  by_cases hd : DifferentiableOn ℂ (fun z ↦ ω z * deriv h z) (ball (0 : ℂ) 1)
  · exact ((coanalyticFromDilatation_def h ω).2 hd).1
  · rw [(coanalyticFromDilatation_def h ω).1 hd]; rfl

/-- When `h` and `ω` are complex-differentiable on `ball 0 1`, `coanalyticFromDilatation h ω` has
complex derivative `ω z * deriv h z` at every `z ∈ ball 0 1`. -/
theorem hasDerivAt_coanalyticFromDilatation {h ω : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hω : DifferentiableOn ℂ ω (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (coanalyticFromDilatation h ω) (ω z * deriv h z) z :=
  ((coanalyticFromDilatation_def h ω).2 (hω.mul (hh.deriv isOpen_ball))).2 z hz

/-- When `h` and `ω` are complex-differentiable on `ball 0 1`, `coanalyticFromDilatation h ω` is
complex-differentiable on `ball 0 1`. -/
theorem differentiableOn_coanalyticFromDilatation {h ω : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hω : DifferentiableOn ℂ ω (ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (coanalyticFromDilatation h ω) (ball (0 : ℂ) 1) :=
  fun _ hz ↦ (hasDerivAt_coanalyticFromDilatation hh hω hz).differentiableAt.differentiableWithinAt

/-- Harmonic mapping `z ↦ h z + conj (coanalyticFromDilatation h ω z)` constructed from an analytic
part `h` and a prescribed dilatation `ω`. -/
noncomputable def harmonicFromDilatation (h ω : ℂ → ℂ) (z : ℂ) : ℂ :=
  h z + conj (coanalyticFromDilatation h ω z)

/-- Function-level unfolding of `Papers.arxiv_2606_19022.harmonicFromDilatation`. -/
theorem harmonicFromDilatation_def (h ω : ℂ → ℂ) :
    harmonicFromDilatation h ω = fun z ↦ h z + conj (coanalyticFromDilatation h ω z) := by
  ext z; rw [harmonicFromDilatation]

@[simp, grind =]
theorem harmonicFromDilatation_apply (h ω : ℂ → ℂ) (z : ℂ) :
    harmonicFromDilatation h ω z = h z + conj (coanalyticFromDilatation h ω z) := by
  rw [harmonicFromDilatation]

/-- Given `h ∈ IsNormalizedAnalytic` with nonvanishing derivative on `ball 0 1` and a holomorphic
map `ω : ball 0 1 → ball 0 1`, `harmonicFromDilatation h ω` belongs to
`IsNormalizedSensePreservingHarmonic`, has canonical parts `h` and `coanalyticFromDilatation h ω`
on `ball 0 1`, and has second dilatation equal to `ω` on `ball 0 1`. -/
theorem isNormalizedSensePreservingHarmonic_harmonicFromDilatation {h ω : ℂ → ℂ}
    (hh : IsNormalizedAnalytic h)
    (hh_ne : ∀ z ∈ ball (0 : ℂ) 1, deriv h z ≠ 0)
    (hω_diff : DifferentiableOn ℂ ω (ball (0 : ℂ) 1))
    (hω_maps : MapsTo ω (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    IsNormalizedSensePreservingHarmonic (harmonicFromDilatation h ω) ∧
      EqOn (analyticPart (harmonicFromDilatation h ω)) h (ball (0 : ℂ) 1) ∧
      EqOn (coanalyticPart (harmonicFromDilatation h ω))
        (coanalyticFromDilatation h ω) (ball (0 : ℂ) 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, harmonicDilatation (harmonicFromDilatation h ω) z = ω z := by
  have hg_diff : DifferentiableOn ℂ (coanalyticFromDilatation h ω) (ball (0 : ℂ) 1) :=
    differentiableOn_coanalyticFromDilatation hh.differentiableOn hω_diff
  have hg_deriv : ∀ z ∈ ball (0 : ℂ) 1,
      deriv (coanalyticFromDilatation h ω) z = ω z * deriv h z :=
    fun _ hz ↦ (hasDerivAt_coanalyticFromDilatation hh.differentiableOn hω_diff hz).deriv
  have hlt : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv (coanalyticFromDilatation h ω) z‖ < ‖deriv h z‖ := by
    intro z hz
    rw [hg_deriv z hz, norm_mul]
    have hω_lt : ‖ω z‖ < 1 := mem_ball_zero_iff.mp (hω_maps hz)
    have hh_pos : 0 < ‖deriv h z‖ := norm_pos_iff.mpr (hh_ne z hz)
    simpa only [one_mul] using mul_lt_mul_of_pos_right hω_lt hh_pos
  have hf_norm : IsNormalizedSensePreservingHarmonic (harmonicFromDilatation h ω) :=
    isNormalizedSensePreservingHarmonic_iff_exists_add_conj.mpr
      ⟨h, coanalyticFromDilatation h ω, hh, hg_diff, coanalyticFromDilatation_zero h ω, hlt,
        fun z _ ↦ harmonicFromDilatation_apply h ω z⟩
  obtain ⟨_, heq_h, heq_g, _, _⟩ := eqOn_analyticPart_and_coanalyticPart
    hh.differentiableOn hg_diff (coanalyticFromDilatation_zero h ω)
    (fun z _ ↦ harmonicFromDilatation_apply h ω z)
  refine ⟨hf_norm, heq_h, heq_g, fun z hz ↦ ?_⟩
  rw [harmonicFromDilatation_def, harmonicDilatation_add_conj hh.differentiableOn hg_diff hz,
    hg_deriv z hz, mul_div_cancel_right₀ _ (hh_ne z hz)]

/-- Constructing mappings in `Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic c` from any
`h ∈ IsConvexOfOrder c` (`c ∈ Icc (-1 / 2) 0`) and any holomorphic `ω : ball 0 1 → ball 0 1`. -/
theorem isSpecialCloseToConvexHarmonic_harmonicFromDilatation {c : ℝ} {h ω : ℂ → ℂ}
    (hc : c ∈ Icc (-1 / 2 : ℝ) 0) (hh : IsConvexOfOrder c h)
    (hω_diff : DifferentiableOn ℂ ω (ball (0 : ℂ) 1))
    (hω_maps : MapsTo ω (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    IsSpecialCloseToConvexHarmonic c (harmonicFromDilatation h ω) := by
  obtain ⟨hf_norm, heq_h, _, _⟩ := isNormalizedSensePreservingHarmonic_harmonicFromDilatation
    hh.isNormalizedAnalytic (fun _ hz ↦ hh.deriv_ne_zero hz) hω_diff hω_maps
  exact ⟨hc, hf_norm, hh.congr heq_h.symm⟩

/-- The extremal analytic part $h_c(z) = \frac{(1 - z)^{2c - 1} - 1}{1 - 2c}$ in $\mathcal{A}_c$
for $c < 1 / 2$. -/
noncomputable def extremalAnalyticPart (c : ℝ) (z : ℂ) : ℂ :=
  ((1 - z) ^ ((2 * c - 1 : ℝ) : ℂ) - 1) / ((1 - 2 * c : ℝ) : ℂ)

/-- Function-level unfolding of `Papers.arxiv_2606_19022.extremalAnalyticPart`. -/
theorem extremalAnalyticPart_def (c : ℝ) :
    extremalAnalyticPart c =
      fun z ↦ ((1 - z) ^ ((2 * c - 1 : ℝ) : ℂ) - 1) / ((1 - 2 * c : ℝ) : ℂ) := by
  ext z; rw [extremalAnalyticPart]

@[simp, grind =]
theorem extremalAnalyticPart_apply (c : ℝ) (z : ℂ) :
    extremalAnalyticPart c z =
      ((1 - z) ^ ((2 * c - 1 : ℝ) : ℂ) - 1) / ((1 - 2 * c : ℝ) : ℂ) := by
  rw [extremalAnalyticPart]

private lemma one_sub_mem_slitPlane_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  left
  have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  simp only [sub_re, one_re]
  linarith

private lemma one_sub_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - z ≠ 0 :=
  slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hz)

private lemma cayley_re_pos_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < ((1 + z) / (1 - z)).re := by
  have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 1 - z ≠ 0 := one_sub_ne_zero_of_mem_ball hz
  have hns : 0 < normSq (1 - z) := normSq_pos.mpr h1z
  rw [div_re]
  have hid : (1 + z).re * (1 - z).re + (1 + z).im * (1 - z).im = 1 - ‖z‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [add_re, sub_re, one_re, add_im, sub_im, one_im]
    ring
  have hpos_num : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hdiv : (1 + z).re * (1 - z).re / normSq (1 - z) +
      (1 + z).im * (1 - z).im / normSq (1 - z) = (1 - ‖z‖ ^ 2) / normSq (1 - z) := by
    rw [← add_div, hid]
  rw [hdiv]
  exact div_pos hpos_num hns

/-- For `c < 1 / 2` and `z ∈ ball 0 1`, `extremalAnalyticPart c` has derivative
`(1 - z) ^ (2 * c - 2)` at `z`. -/
theorem hasDerivAt_extremalAnalyticPart {c : ℝ} (hc : c < 1 / 2) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (extremalAnalyticPart c) ((1 - z) ^ ((2 * c - 2 : ℝ) : ℂ)) z := by
  have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := (hasDerivAt_id' z).const_sub (1 : ℂ)
  have hpow := (hsub.cpow_const (one_sub_mem_slitPlane_of_mem_ball hz)
    (c := ((2 * c - 1 : ℝ) : ℂ))).sub_const 1
  have hdiv := hpow.div_const (((1 - 2 * c : ℝ) : ℂ))
  rw [extremalAnalyticPart_def]
  refine hdiv.congr_deriv ?_
  have hne : ((1 - 2 * c : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  have hexp : ((2 * c - 1 : ℝ) : ℂ) - 1 = ((2 * c - 2 : ℝ) : ℂ) := by push_cast; ring
  have hcoeff : ((2 * c - 1 : ℝ) : ℂ) = -((1 - 2 * c : ℝ) : ℂ) := by push_cast; ring
  rw [hexp, hcoeff]
  field_simp [hne]

/-- Derivative of `extremalAnalyticPart c` on `Metric.ball (0 : ℂ) 1` (`c < 1 / 2`). -/
theorem deriv_extremalAnalyticPart {c : ℝ} (hc : c < 1 / 2) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (extremalAnalyticPart c) z = (1 - z) ^ ((2 * c - 2 : ℝ) : ℂ) :=
  (hasDerivAt_extremalAnalyticPart hc hz).deriv

/-- Second derivative `HasDerivAt` formula for `extremalAnalyticPart c` on `Metric.ball (0 : ℂ) 1`
(`c < 1 / 2`). -/
theorem hasDerivAt_deriv_extremalAnalyticPart {c : ℝ} (hc : c < 1 / 2) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (deriv (extremalAnalyticPart c))
      (((2 * (1 - c) : ℝ) : ℂ) * (1 - z) ^ ((2 * c - 3 : ℝ) : ℂ)) z := by
  have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := (hasDerivAt_id' z).const_sub (1 : ℂ)
  have hpow := hsub.cpow_const (one_sub_mem_slitPlane_of_mem_ball hz) (c := ((2 * c - 2 : ℝ) : ℂ))
  have hev : (fun w ↦ (1 - w) ^ ((2 * c - 2 : ℝ) : ℂ)) =ᶠ[𝓝 z] deriv (extremalAnalyticPart c) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz)
      fun _ hw ↦ (deriv_extremalAnalyticPart hc hw).symm
  refine (hpow.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hexp : ((2 * c - 2 : ℝ) : ℂ) - 1 = ((2 * c - 3 : ℝ) : ℂ) := by push_cast; ring
  have hcoeff : ((2 * c - 2 : ℝ) : ℂ) * (-1) = ((2 * (1 - c) : ℝ) : ℂ) := by push_cast; ring
  rw [hexp]
  linear_combination (1 - z) ^ ((2 * c - 3 : ℝ) : ℂ) * hcoeff

/-- Analytic pre-Schwarzian derivative of `extremalAnalyticPart c` on `ball 0 1`:
$P_{h_c}(z) = \frac{2(1 - c)}{1 - z}$. -/
theorem analyticPreSchwarzian_extremalAnalyticPart {c : ℝ} (hc : c < 1 / 2) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    analyticPreSchwarzian (extremalAnalyticPart c) z = ((2 * (1 - c) : ℝ) : ℂ) / (1 - z) := by
  have h1z_ne : 1 - z ≠ 0 := one_sub_ne_zero_of_mem_ball hz
  have hpow_ne : (1 - z) ^ ((2 * c - 2 : ℝ) : ℂ) ≠ 0 := by
    rw [cpow_def_of_ne_zero h1z_ne]
    exact exp_ne_zero _
  have hpow_split : (1 - z) ^ ((2 * c - 2 : ℝ) : ℂ) =
      (1 - z) ^ ((2 * c - 3 : ℝ) : ℂ) * (1 - z) := by
    have hexp : ((2 * c - 2 : ℝ) : ℂ) = ((2 * c - 3 : ℝ) : ℂ) + 1 := by push_cast; ring
    rw [hexp, cpow_add _ _ h1z_ne, cpow_one]
  rw [analyticPreSchwarzian_apply, (hasDerivAt_deriv_extremalAnalyticPart hc hz).deriv,
    deriv_extremalAnalyticPart hc hz]
  rw [div_eq_div_iff hpow_ne h1z_ne, hpow_split]
  ring

/-- For every `c < 1 / 2`, `extremalAnalyticPart c` belongs to `Complex.IsConvexOfOrder c`. -/
theorem isConvexOfOrder_extremalAnalyticPart {c : ℝ} (hc : c < 1 / 2) :
    IsConvexOfOrder c (extremalAnalyticPart c) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hnorm : IsNormalizedAnalytic (extremalAnalyticPart c) := by
    rw [isNormalizedAnalytic_iff]
    refine ⟨fun _ hz ↦
        (hasDerivAt_extremalAnalyticPart hc hz).differentiableAt.differentiableWithinAt,
      ?_, ?_⟩
    · simp [extremalAnalyticPart_apply]
    · rw [deriv_extremalAnalyticPart hc h0, sub_zero, one_cpow]
  rw [isConvexOfOrder_iff]
  refine ⟨hnorm, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [deriv_extremalAnalyticPart hc hz, cpow_def_of_ne_zero (one_sub_ne_zero_of_mem_ball hz)]
    exact exp_ne_zero _
  · have hpre : deriv (deriv (extremalAnalyticPart c)) z / deriv (extremalAnalyticPart c) z =
        ((2 * (1 - c) : ℝ) : ℂ) / (1 - z) := by
      simpa [analyticPreSchwarzian_apply] using analyticPreSchwarzian_extremalAnalyticPart hc hz
    have hlin : 1 + z * deriv (deriv (extremalAnalyticPart c)) z /
        deriv (extremalAnalyticPart c) z =
        (c : ℂ) + ((1 - c : ℝ) : ℂ) * ((1 + z) / (1 - z)) := by
      have h1z_ne : 1 - z ≠ 0 := one_sub_ne_zero_of_mem_ball hz
      rw [mul_div_assoc, hpre]
      push_cast
      field_simp [h1z_ne]
      ring
    rw [hlin, add_re, ofReal_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    have h1mc : 0 < 1 - c := by linarith
    linarith [mul_pos h1mc (cayley_re_pos_of_mem_ball hz)]

/-- At `c = 0`, `extremalAnalyticPart 0` agrees with `z ↦ z / (1 - z)` on
`Metric.ball (0 : ℂ) 1`. -/
theorem extremalAnalyticPart_zero_eqOn :
    EqOn (extremalAnalyticPart 0) (fun z ↦ z / (1 - z)) (ball (0 : ℂ) 1) := by
  intro z hz
  have h1z_ne : 1 - z ≠ 0 := one_sub_ne_zero_of_mem_ball hz
  rw [extremalAnalyticPart_apply]
  have hexp : ((2 * (0 : ℝ) - 1 : ℝ) : ℂ) = -1 := by norm_num
  have hden : ((1 - 2 * (0 : ℝ) : ℝ) : ℂ) = 1 := by norm_num
  rw [hexp, hden, div_one, cpow_neg_one]
  field_simp [h1z_ne]
  ring

/-- The half-plane Möbius mapping `z ↦ z / (1 - z)` belongs to `Complex.IsConvexAnalytic`
($\mathcal{C}$). -/
theorem isConvexAnalytic_div_one_sub :
    IsConvexAnalytic (fun z : ℂ ↦ z / (1 - z)) := by
  have hc0 : IsConvexOfOrder 0 (extremalAnalyticPart 0) :=
    isConvexOfOrder_extremalAnalyticPart (by norm_num)
  exact (isConvexOfOrder_zero_iff_isConvexAnalytic.mp hc0).congr extremalAnalyticPart_zero_eqOn

/-- The Möbius mapping `z ↦ z / (1 - z)` maps `Metric.ball (0 : ℂ) 1` onto the open half-plane
`{w : ℂ | -1 / 2 < w.re}`. -/
theorem image_div_one_sub_ball :
    (fun z : ℂ ↦ z / (1 - z)) '' ball (0 : ℂ) 1 = {w : ℂ | -1 / 2 < w.re} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h1z_ne : 1 - z ≠ 0 := one_sub_ne_zero_of_mem_ball hz
    have hdecomp : z / (1 - z) = ((1 + z) / (1 - z) - 1) / 2 := by
      field_simp [h1z_ne]; ring
    have hcayley_pos : 0 < ((1 + z) / (1 - z)).re := cayley_re_pos_of_mem_ball hz
    simp only [mem_ofPred_eq, hdecomp, div_ofNat_re, sub_re, one_re]
    linarith
  · intro hw
    simp only [mem_ofPred_eq] at hw
    have hw1_re : (1 / 2 : ℝ) < (w + 1).re := by
      simp only [add_re, one_re]; linarith
    have hw1_ne : w + 1 ≠ 0 := by
      intro h0
      rw [h0, zero_re] at hw1_re
      linarith
    refine ⟨w / (w + 1), ?_, ?_⟩
    · rw [mem_ball_zero_iff]
      have hrewrite : w / (w + 1) = 1 - (w + 1)⁻¹ := by
        field_simp [hw1_ne]; ring
      rw [hrewrite, norm_sub_rev]
      exact (re_gt_half_iff_norm_inv_sub_one_lt_one.mp hw1_re).2
    · dsimp only
      have h1sub : 1 - w / (w + 1) = 1 / (w + 1) := by
        field_simp [hw1_ne]; ring
      rw [h1sub, div_div_div_cancel_right₀ hw1_ne, div_one]

/-- Non-degenerate inhabitation of `Complex.IsSpecialCloseToConvexHarmonic c`: for every
`c ∈ Set.Icc (-1 / 2 : ℝ) 0`, there exists `f ∈ IsSpecialCloseToConvexHarmonic c` that is genuinely
non-holomorphic (`planarWirtingerDerivBar f 0 ≠ 0`). -/
theorem exists_nonholomorphic_isSpecialCloseToConvexHarmonic {c : ℝ}
    (hc : c ∈ Icc (-1 / 2 : ℝ) 0) :
    ∃ f : ℂ → ℂ, IsSpecialCloseToConvexHarmonic c f ∧ planarWirtingerDerivBar f 0 ≠ 0 := by
  let h := extremalAnalyticPart c
  let ω : ℂ → ℂ := fun _ ↦ (1 / 2 : ℂ)
  let f := harmonicFromDilatation h ω
  have hc_lt : c < 1 / 2 := by linarith [hc.2]
  have hh : IsConvexOfOrder c h := isConvexOfOrder_extremalAnalyticPart hc_lt
  have hω_maps : MapsTo ω (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro _ _
    rw [mem_ball_zero_iff]
    norm_num [ω]
  have hf_mem : IsSpecialCloseToConvexHarmonic c f :=
    isSpecialCloseToConvexHarmonic_harmonicFromDilatation hc hh (differentiableOn_const _) hω_maps
  refine ⟨f, hf_mem, ?_⟩
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨hf_norm, _, _, hdil⟩ := isNormalizedSensePreservingHarmonic_harmonicFromDilatation
    hh.isNormalizedAnalytic (fun _ hz ↦ hh.deriv_ne_zero hz) (differentiableOn_const _) hω_maps
  have hd0 := hdil 0 h0
  rw [harmonicDilatation_apply, hf_norm.planarWirtingerDeriv_zero, div_one] at hd0
  intro hbar0
  rw [hbar0, map_zero] at hd0
  norm_num [ω] at hd0

/-- Negative non-tautology witness: the zero mapping does not belong to
`Complex.IsSpecialCloseToConvexHarmonic c`. -/
theorem not_isSpecialCloseToConvexHarmonic_zero (c : ℝ) :
    ¬ IsSpecialCloseToConvexHarmonic c 0 := by
  intro hf
  have h0 := hf.isNormalizedSensePreservingHarmonic.planarWirtingerDeriv_zero
  rw [planarWirtingerDeriv_zero] at h0
  exact zero_ne_one h0

end SpecialCloseToConvex

end Papers.arxiv_2606_19022
