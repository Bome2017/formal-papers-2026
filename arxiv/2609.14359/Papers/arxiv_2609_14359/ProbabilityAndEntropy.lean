/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shankhadeep Mondal, P. D. Johnson, R. N.
   Mohapatra, David Guinovart, "Jensen-type inequalities on pairs of measure spaces and their
   applications", arXiv:2609.14359, https://arxiv.org/abs/2609.14359. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14359.MeasureSpaceJensen
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Probabilistic Moment, Relative Entropy, and Variance-Gap Applications

This module formalizes Section 2.3 of Shankhadeep Mondal, P. D. Johnson, R. N. Mohapatra, and
David Guinovart, *Jensen-type inequalities on pairs of measure spaces and their applications*
(`arXiv:2609.14359`):

1. **Moment lower bound and equality criterion**:
   `probability_moment_lower_bound` and `probability_moment_eq_iff`.
2. **Normalized degree density, uniform density, and KL divergence**: `normalizedDegreeDensity`,
`uniformDensity`,
   `klDivergenceDensity`, `normalizedDegreeDensity_integral_eq_one`,
   `uniformDensity_integral_eq_one`, `klDivergenceDensity_nonneg`, and
   `klDivergenceDensity_eq_zero_iff`.
3. **Quantitative second-derivative variance gap**:
   `measureSpace_jensen_variance_gap`.

## Main declarations

* `Papers.arxiv_2609_14359.probability_moment_lower_bound`,
  `Papers.arxiv_2609_14359.probability_moment_eq_iff`
* `Papers.arxiv_2609_14359.normalizedDegreeDensity`,
  `Papers.arxiv_2609_14359.uniformDensity`,
  `Papers.arxiv_2609_14359.klDivergenceDensity`,
  `Papers.arxiv_2609_14359.normalizedDegreeDensity_integral_eq_one`,
  `Papers.arxiv_2609_14359.uniformDensity_integral_eq_one`,
  `Papers.arxiv_2609_14359.klDivergenceDensity_nonneg`,
  `Papers.arxiv_2609_14359.klDivergenceDensity_eq_zero_iff`
* `Papers.arxiv_2609_14359.measureSpace_jensen_variance_gap`

## Source correspondence (`jensen.tex`, `arXiv:2609.14359`)

* `\label{cor:probability-moment}`: `probability_moment_lower_bound`,
  `probability_moment_eq_iff`.
* `\label{prop:probability-entropy}`: `normalizedDegreeDensity`, `uniformDensity`,
  `klDivergenceDensity`, `normalizedDegreeDensity_integral_eq_one`,
  `uniformDensity_integral_eq_one`, `klDivergenceDensity_nonneg`,
  `klDivergenceDensity_eq_zero_iff`.
* `\label{prop:variance-gap}`: `measureSpace_jensen_variance_gap`.
-/

namespace Papers.arxiv_2609_14359

public section

noncomputable section

open MeasureTheory Filter Function Set
open scoped BigOperators ENNReal

section ProbabilityAndEntropy

variable {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]

private lemma mul_rpow_sub_one_eqOn {p : ℝ} (hp : 1 ≤ p) :
    EqOn (fun t : ℝ ↦ t * t ^ (p - 1)) (fun t : ℝ ↦ t ^ p) (Ici 0) := by
  intro t ht
  dsimp only
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [zero_mul, Real.zero_rpow hp_pos.ne']
  · calc t * t ^ (p - 1)
        = t ^ (1 : ℝ) * t ^ (p - 1) := by rw [Real.rpow_one]
      _ = t ^ (1 + (p - 1)) := (Real.rpow_add hpos _ _).symm
      _ = t ^ p := by ring_nf

private lemma convexOn_mul_rpow_sub_one {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ (Ici 0) (fun t : ℝ ↦ t * t ^ (p - 1)) :=
  (convexOn_rpow hp).congr (mul_rpow_sub_one_eqOn hp).symm

private lemma strictConvexOn_mul_rpow_sub_one {p : ℝ} (hp : 1 < p) :
    StrictConvexOn ℝ (Ici 0) (fun t : ℝ ↦ t * t ^ (p - 1)) :=
  (strictConvexOn_rpow hp).congr (mul_rpow_sub_one_eqOn hp.le).symm

private lemma integral_generalizedDegree_mul_rpow_sub_one {μ : Measure V} {τ : Measure E}
    {M : V → E → ℝ} {wt : E → ℝ} {p : ℝ} (hp : 0 < p)
    (hδ_nonneg : ∀ᵐ v ∂μ, 0 ≤ generalizedDegree M wt τ v) :
    ∫ v, generalizedDegree M wt τ v * generalizedDegree M wt τ v ^ (p - 1) ∂μ =
      ∫ v, generalizedDegree M wt τ v ^ p ∂μ := by
  refine integral_congr_ae (hδ_nonneg.mono fun v hv ↦ ?_)
  dsimp only
  rcases eq_or_lt_of_le hv with h0 | hpos
  · rw [← h0]; simp [hp.ne']
  · rw [← Real.rpow_one_add' hpos.le (by linarith : (1 : ℝ) + (p - 1) ≠ 0)]; ring_nf

/-- **Proposition (`\label{cor:probability-moment}`, moment lower bound)**: when `μ(V) = 1`,
`c s = 1`, `δ ≥ 0` `μ`-a.e., and `p ≥ 1`, `∫_V δ(v)^p dμ(v) ≥ 1`. -/
theorem probability_moment_lower_bound {μ : Measure V} {τ : Measure E}
    [IsFiniteMeasure μ] [NeZero μ] [SFinite τ]
    {M : V → E → ℝ} {wt : E → ℝ} {c p : ℝ}
    (hp : 1 ≤ p) (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun q : V × E ↦ M q.1 q.2 * wt q.2) (μ.prod τ))
    (hcol : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hμ : μ univ = 1) (hcs : c * (∫ e, wt e ∂τ) = 1)
    (hδ_nonneg : ∀ᵐ v ∂μ, 0 ≤ generalizedDegree M wt τ v)
    (hφMwt : Integrable (fun q : V × E ↦
      generalizedDegree M wt τ q.1 ^ (p - 1) * M q.1 q.2 * wt q.2) (μ.prod τ)) :
    1 ≤ ∫ v, generalizedDegree M wt τ v ^ p ∂μ := by
  set s := ∫ e, wt e ∂τ
  have hj := measureSpace_jensen (convexOn_mul_rpow_sub_one hp) hs hMwt hcol
    (hδ_nonneg.mono fun v hv ↦ mem_Ici.mpr hv) hφMwt
  have havg : avgGeneralizedDegree M wt μ τ = 1 := by
    rw [avgGeneralizedDegree_eq hMwt hcol, show μ.real univ = 1 by simp [Measure.real, hμ],
      hcs, div_one]
  rw [havg, Real.one_rpow, mul_one,
    integral_mul_generalizedDegree_eq (μ := μ) (τ := τ) (M := M) (wt := wt)
      (φ := fun t ↦ t ^ (p - 1)) hφMwt,
    le_inv_mul_iff₀ hs, integral_generalizedDegree_mul_rpow_sub_one (by linarith) hδ_nonneg,
    mul_comm s c, hcs] at hj
  exact hj

/-- **Proposition (`\label{cor:probability-moment}`, moment equality criterion)**: for `p > 1`,
`∫_V δ(v)^p dμ(v) = 1` if and only if `δ(v) = 1` for `μ`-a.e. `v ∈ V`. -/
theorem probability_moment_eq_iff {μ : Measure V} {τ : Measure E}
    [IsFiniteMeasure μ] [NeZero μ] [SFinite τ]
    {M : V → E → ℝ} {wt : E → ℝ} {c p : ℝ}
    (hp : 1 < p) (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun q : V × E ↦ M q.1 q.2 * wt q.2) (μ.prod τ))
    (hcol : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hμ : μ univ = 1) (hcs : c * (∫ e, wt e ∂τ) = 1)
    (hδ_nonneg : ∀ᵐ v ∂μ, 0 ≤ generalizedDegree M wt τ v)
    (hφMwt : Integrable (fun q : V × E ↦
      generalizedDegree M wt τ q.1 ^ (p - 1) * M q.1 q.2 * wt q.2) (μ.prod τ)) :
    (∫ v, generalizedDegree M wt τ v ^ p ∂μ = 1) ↔
      generalizedDegree M wt τ =ᵐ[μ] Function.const V 1 := by
  set s := ∫ e, wt e ∂τ
  have hiff := strictConvexOn_measureSpace_jensen_eq_iff (strictConvexOn_mul_rpow_sub_one hp)
    hs hMwt hcol (hδ_nonneg.mono fun v hv ↦ mem_Ici.mpr hv) hφMwt
  have havg : avgGeneralizedDegree M wt μ τ = 1 := by
    rw [avgGeneralizedDegree_eq hMwt hcol, show μ.real univ = 1 by simp [Measure.real, hμ],
      hcs, div_one]
  rw [havg, Real.one_rpow, mul_one,
    integral_mul_generalizedDegree_eq (μ := μ) (τ := τ) (M := M) (wt := wt)
      (φ := fun t ↦ t ^ (p - 1)) hφMwt,
    inv_mul_eq_iff_eq_mul₀ hs.ne',
    integral_generalizedDegree_mul_rpow_sub_one (by linarith) hδ_nonneg,
    mul_comm s c, hcs] at hiff
  exact hiff

/-- The normalized degree density `q(v) = δ(v) / (c s)` on `(V, μ)`. -/
@[expose] def normalizedDegreeDensity (M : V → E → ℝ) (wt : E → ℝ) (τ : Measure E)
    (c : ℝ) (v : V) : ℝ :=
  generalizedDegree M wt τ v / (c * ∫ e, wt e ∂τ)

/-- The uniform probability density `u(v) = μ(V)⁻¹` on `(V, μ)`. -/
@[expose] def uniformDensity (μ : Measure V) (_v : V) : ℝ :=
  (μ.real univ)⁻¹

/-- The Kullback–Leibler divergence `D(q ‖ u) = ∫_V q(v) log(q(v) / u(v)) dμ(v)` of densities
`q, u : V → ℝ` with respect to `μ`. -/
@[expose] def klDivergenceDensity (q u : V → ℝ) (μ : Measure V) : ℝ :=
  ∫ v, q v * Real.log (q v / u v) ∂μ

omit [MeasurableSpace V] in
lemma normalizedDegreeDensity_def (M : V → E → ℝ) (wt : E → ℝ) (τ : Measure E)
    (c : ℝ) (v : V) :
    normalizedDegreeDensity M wt τ c v = generalizedDegree M wt τ v / (c * ∫ e, wt e ∂τ) :=
  rfl

lemma uniformDensity_def (μ : Measure V) (v : V) :
    uniformDensity μ v = (μ.real univ)⁻¹ :=
  rfl

lemma klDivergenceDensity_def (q u : V → ℝ) (μ : Measure V) :
    klDivergenceDensity q u μ = ∫ v, q v * Real.log (q v / u v) ∂μ :=
  rfl

private lemma pos_of_ae_pos_generalizedDegree {μ : Measure V} {τ : Measure E}
    [IsFiniteMeasure μ] [NeZero μ] [SFinite τ]
    {M : V → E → ℝ} {wt : E → ℝ} {c : ℝ}
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun q : V × E ↦ M q.1 q.2 * wt q.2) (μ.prod τ))
    (hcol : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hδ_pos : ∀ᵐ v ∂μ, 0 < generalizedDegree M wt τ v) :
    0 < c * ∫ e, wt e ∂τ ∧ 0 < c := by
  have hsupp : Function.support (generalizedDegree M wt τ) =ᵐ[μ] (univ : Set V) :=
    hδ_pos.mono fun v hv ↦ by simp [Function.mem_support, hv.ne']
  have hμ_supp : 0 < μ (Function.support (generalizedDegree M wt τ)) := by
    rw [measure_congr hsupp]; exact Measure.measure_univ_pos.mpr ‹NeZero μ›.out
  have hint_pos : 0 < ∫ v, generalizedDegree M wt τ v ∂μ :=
    (integral_pos_iff_support_of_nonneg_ae (hδ_pos.mono fun _ hv ↦ hv.le)
      (integrable_generalizedDegree hMwt)).mpr hμ_supp
  rw [integral_generalizedDegree_eq hMwt hcol] at hint_pos
  exact ⟨hint_pos, pos_of_mul_pos_left hint_pos hs.le⟩

/-- **Corollary**: `q(v) = δ(v) / (c s)` integrates to `1`
on `(V, μ)`. -/
theorem normalizedDegreeDensity_integral_eq_one {μ : Measure V} {τ : Measure E}
    [IsFiniteMeasure μ] [NeZero μ] [SFinite τ]
    {M : V → E → ℝ} {wt : E → ℝ} {c : ℝ}
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun q : V × E ↦ M q.1 q.2 * wt q.2) (μ.prod τ))
    (hcol : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hδ_pos : ∀ᵐ v ∂μ, 0 < generalizedDegree M wt τ v) :
    ∫ v, normalizedDegreeDensity M wt τ c v ∂μ = 1 := by
  obtain ⟨hcs_pos, _⟩ := pos_of_ae_pos_generalizedDegree hs hMwt hcol hδ_pos
  simp_rw [normalizedDegreeDensity_def]
  rw [integral_div, integral_generalizedDegree_eq hMwt hcol, div_self hcs_pos.ne']

/-- **Corollary**: `u(v) = μ(V)⁻¹` integrates to `1`
on `(V, μ)`. -/
theorem uniformDensity_integral_eq_one (μ : Measure V) [IsFiniteMeasure μ] [NeZero μ] :
    ∫ v, uniformDensity μ v ∂μ = 1 := by
  simp_rw [uniformDensity_def]
  rw [integral_const, smul_eq_mul, mul_inv_cancel₀ (measureReal_univ_pos (μ := μ)).ne']

private lemma strictConvexOn_mul_log_prob_ratio {μV cs : ℝ} (hμV : 0 < μV) (hcs : 0 < cs) :
    StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun t : ℝ ↦ t * Real.log (μV * t / cs)) := by
  have h1 : StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun t : ℝ ↦ t * Real.log t) :=
    Real.strictConvexOn_mul_log.subset Ioi_subset_Ici_self (convex_Ioi (0 : ℝ))
  have h2 : ConvexOn ℝ (Ioi (0 : ℝ)) (fun t : ℝ ↦ Real.log (μV / cs) * t) :=
    (LinearMap.mulLeft ℝ (Real.log (μV / cs))).convexOn (convex_Ioi (0 : ℝ))
  refine (h1.add_convexOn h2).congr fun t ht ↦ ?_
  dsimp only [Pi.add_apply]
  rw [show μV * t / cs = t * (μV / cs) by ring,
    Real.log_mul (mem_Ioi.mp ht).ne' (div_pos hμV hcs).ne']
  ring

private lemma klDivergenceDensity_rel {μ : Measure V} {τ : Measure E}
    [IsFiniteMeasure μ] [NeZero μ] [SFinite τ]
    {M : V → E → ℝ} {wt : E → ℝ} {c : ℝ}
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun q : V × E ↦ M q.1 q.2 * wt q.2) (μ.prod τ))
    (hcol : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hδ_pos : ∀ᵐ v ∂μ, 0 < generalizedDegree M wt τ v) :
    (∫ e, wt e ∂τ)⁻¹ * ∫ v, generalizedDegree M wt τ v *
        Real.log (μ.real univ * generalizedDegree M wt τ v / (c * ∫ e, wt e ∂τ)) ∂μ =
      c * klDivergenceDensity (normalizedDegreeDensity M wt τ c) (uniformDensity μ) μ := by
  set s := ∫ e, wt e ∂τ
  obtain ⟨hcs_pos, hc_pos⟩ := pos_of_ae_pos_generalizedDegree hs hMwt hcol hδ_pos
  have hμ_pos : 0 < μ.real univ := measureReal_univ_pos (μ := μ)
  rw [klDivergenceDensity_def, ← integral_const_mul (μ := μ) s⁻¹, ← integral_const_mul (μ := μ) c]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  simp only [normalizedDegreeDensity_def, uniformDensity_def]
  rw [show (generalizedDegree M wt τ v / (c * s)) / (μ.real univ)⁻¹ =
      μ.real univ * generalizedDegree M wt τ v / (c * s) by
    field_simp [hμ_pos.ne', hcs_pos.ne']]
  field_simp [hs.ne', hc_pos.ne']
  rw [mul_assoc, mul_div_cancel_left₀ _ hs.ne']

/-- **Corollary (`\label{prop:probability-entropy}`, nonnegativity of relative entropy)**:
`D(q ‖ u) ≥ 0`. -/
theorem klDivergenceDensity_nonneg {μ : Measure V} {τ : Measure E}
    [IsFiniteMeasure μ] [NeZero μ] [SFinite τ]
    {M : V → E → ℝ} {wt : E → ℝ} {c : ℝ}
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun q : V × E ↦ M q.1 q.2 * wt q.2) (μ.prod τ))
    (hcol : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hδ_pos : ∀ᵐ v ∂μ, 0 < generalizedDegree M wt τ v)
    (hφMwt : Integrable (fun p : V × E ↦
      Real.log (μ.real univ * generalizedDegree M wt τ p.1 / (c * ∫ e, wt e ∂τ)) *
        M p.1 p.2 * wt p.2) (μ.prod τ)) :
    0 ≤ klDivergenceDensity (normalizedDegreeDensity M wt τ c) (uniformDensity μ) μ := by
  set s := ∫ e, wt e ∂τ
  obtain ⟨hcs_pos, hc_pos⟩ := pos_of_ae_pos_generalizedDegree hs hMwt hcol hδ_pos
  have hμ_pos : 0 < μ.real univ := measureReal_univ_pos (μ := μ)
  have hj := measureSpace_jensen
    (strictConvexOn_mul_log_prob_ratio hμ_pos hcs_pos).convexOn hs hMwt hcol
    (hδ_pos.mono fun v hv ↦ mem_Ioi.mpr hv) hφMwt
  have hint_eq := integral_mul_generalizedDegree_eq (μ := μ) (τ := τ) (M := M) (wt := wt)
    (φ := fun t ↦ Real.log (μ.real univ * t / (c * s))) hφMwt
  rw [avgGeneralizedDegree_eq hMwt hcol, hint_eq,
    show μ.real univ * (c * s / μ.real univ) / (c * s) = 1 by
      field_simp [hμ_pos.ne', hcs_pos.ne'],
    Real.log_one, mul_zero, klDivergenceDensity_rel hs hMwt hcol hδ_pos] at hj
  exact nonneg_of_mul_nonneg_right hj hc_pos

/-- **Corollary (`\label{prop:probability-entropy}`, relative entropy equality criterion)**:
`D(q ‖ u) = 0 ↔ q = u` `μ`-a.e. `↔ δ(v) = c s / μ(V)` `μ`-a.e. -/
theorem klDivergenceDensity_eq_zero_iff {μ : Measure V} {τ : Measure E}
    [IsFiniteMeasure μ] [NeZero μ] [SFinite τ]
    {M : V → E → ℝ} {wt : E → ℝ} {c : ℝ}
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun q : V × E ↦ M q.1 q.2 * wt q.2) (μ.prod τ))
    (hcol : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hδ_pos : ∀ᵐ v ∂μ, 0 < generalizedDegree M wt τ v)
    (hφMwt : Integrable (fun p : V × E ↦
      Real.log (μ.real univ * generalizedDegree M wt τ p.1 / (c * ∫ e, wt e ∂τ)) *
        M p.1 p.2 * wt p.2) (μ.prod τ)) :
    (klDivergenceDensity (normalizedDegreeDensity M wt τ c) (uniformDensity μ) μ = 0 ↔
        normalizedDegreeDensity M wt τ c =ᵐ[μ] uniformDensity μ) ∧
      (klDivergenceDensity (normalizedDegreeDensity M wt τ c) (uniformDensity μ) μ = 0 ↔
        generalizedDegree M wt τ =ᵐ[μ]
          Function.const V (c * (∫ e, wt e ∂τ) / μ.real univ)) := by
  set s := ∫ e, wt e ∂τ
  obtain ⟨hcs_pos, hc_pos⟩ := pos_of_ae_pos_generalizedDegree hs hMwt hcol hδ_pos
  have hμ_pos : 0 < μ.real univ := measureReal_univ_pos (μ := μ)
  have hiff := strictConvexOn_measureSpace_jensen_eq_iff
    (strictConvexOn_mul_log_prob_ratio hμ_pos hcs_pos) hs hMwt hcol
    (hδ_pos.mono fun v hv ↦ mem_Ioi.mpr hv) hφMwt
  have hint_eq := integral_mul_generalizedDegree_eq (μ := μ) (τ := τ) (M := M) (wt := wt)
    (φ := fun t ↦ Real.log (μ.real univ * t / (c * s))) hφMwt
  rw [avgGeneralizedDegree_eq hMwt hcol, hint_eq,
    show μ.real univ * (c * s / μ.real univ) / (c * s) = 1 by
      field_simp [hμ_pos.ne', hcs_pos.ne'],
    Real.log_one, mul_zero, klDivergenceDensity_rel hs hMwt hcol hδ_pos,
    mul_eq_zero, or_iff_right hc_pos.ne'] at hiff
  have hqu_iff : (normalizedDegreeDensity M wt τ c =ᵐ[μ] uniformDensity μ) ↔
      (generalizedDegree M wt τ =ᵐ[μ] Function.const V (c * s / μ.real univ)) := by
    refine ⟨fun hqu ↦ hqu.mono fun v hv ↦ ?_, fun hδ ↦ hδ.mono fun v hv ↦ ?_⟩
    · simp only [normalizedDegreeDensity_def, uniformDensity_def, Function.const_apply] at hv ⊢
      have this := congrArg (fun x ↦ x * (c * s)) hv
      rw [div_mul_cancel₀ _ hcs_pos.ne'] at this
      rw [this]; ring
    · simp only [normalizedDegreeDensity_def, uniformDensity_def, Function.const_apply] at hv ⊢
      rw [hv]
      field_simp [hμ_pos.ne', hcs_pos.ne']
      exact div_self hs.ne'
  exact ⟨hiff.trans hqu_iff.symm, hiff⟩

/-- **Proposition (`\label{prop:variance-gap}`, quantitative variance refinement)**:
when `f(t) = t φ(t)` is `C²` on an interval `I` containing `δ` a.e. with `f''(t) ≥ α > 0`,
`s⁻¹ ∫_{V × E} φ(δ(v)) M(v, e) wt(e) d(μ × τ) - c φ(δ̄) ≥ (α μ(V) / (2 s)) Var_ℙ(δ)`. -/
theorem measureSpace_jensen_variance_gap {μ : Measure V} {τ : Measure E}
    [IsFiniteMeasure μ] [NeZero μ] [SFinite τ]
    {M : V → E → ℝ} {wt : E → ℝ} {I : Set ℝ} {φ : ℝ → ℝ} {c α : ℝ}
    (hI : Convex ℝ I) (hc : ContDiffOn ℝ 2 (fun t ↦ t * φ t) I)
    (hα : 0 < α) (hderiv2 : ∀ t ∈ interior I, α ≤ deriv^[2] (fun u ↦ u * φ u) t)
    (hs : 0 < ∫ e, wt e ∂τ)
    (hMwt : Integrable (fun p : V × E ↦ M p.1 p.2 * wt p.2) (μ.prod τ))
    (hcol : ∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c)
    (hδI : ∀ᵐ v ∂μ, generalizedDegree M wt τ v ∈ I)
    (hφMwt : Integrable (fun p : V × E ↦
      φ (generalizedDegree M wt τ p.1) * M p.1 p.2 * wt p.2) (μ.prod τ)) :
    (α * μ.real univ / (2 * ∫ e, wt e ∂τ)) *
        ProbabilityTheory.variance (generalizedDegree M wt τ) ((μ univ)⁻¹ • μ) ≤
      (∫ e, wt e ∂τ)⁻¹ *
          ∫ p : V × E, φ (generalizedDegree M wt τ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) -
        c * φ (avgGeneralizedDegree M wt μ τ) := by
  set s := ∫ e, wt e ∂τ
  have hμ_pos : 0 < μ.real univ := measureReal_univ_pos (μ := μ)
  have hvar := ProbabilityTheory.variance_smul_le_of_contDiffOn hI hc hα hderiv2 hδI
    (integrable_generalizedDegree hMwt) (integrable_mul_generalizedDegree hφMwt)
  have hscaled := mul_le_mul_of_nonneg_left hvar (div_nonneg hμ_pos.le hs.le)
  have hlhs :
      (μ.real univ / s) * ((α / 2) *
        ProbabilityTheory.variance (generalizedDegree M wt τ) ((μ univ)⁻¹ • μ)) =
      (α * μ.real univ / (2 * s)) *
        ProbabilityTheory.variance (generalizedDegree M wt τ) ((μ univ)⁻¹ • μ) := by
    ring
  have hrhs :
      (μ.real univ / s) * ((μ.real univ)⁻¹ *
          ∫ v, generalizedDegree M wt τ v * φ (generalizedDegree M wt τ v) ∂μ -
        avgGeneralizedDegree M wt μ τ * φ (avgGeneralizedDegree M wt μ τ)) =
      s⁻¹ * ∫ p : V × E, φ (generalizedDegree M wt τ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) -
        c * φ (avgGeneralizedDegree M wt μ τ) := by
    rw [integral_mul_generalizedDegree_eq (μ := μ) (τ := τ) (M := M) (wt := wt) hφMwt,
      avgGeneralizedDegree_eq hMwt hcol]
    field_simp [hμ_pos.ne', hs.ne']
    ring
  dsimp only [← avgGeneralizedDegree_def] at hscaled
  rw [hlhs, hrhs] at hscaled
  exact hscaled

end ProbabilityAndEntropy

end

end

end Papers.arxiv_2609_14359
