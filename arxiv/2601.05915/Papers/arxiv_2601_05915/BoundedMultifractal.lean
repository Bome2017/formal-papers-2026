module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Alvarado, Nicolás Arévalo-Hurtado,
   "The Lyapunov spectrum for Schneider map on $p\mathbb{Z}_p$", arXiv:2601.05915,
   https://arxiv.org/abs/2601.05915, DOI: https://doi.org/10.3934/dcds.2026169. Original paper
   copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2601_05915.BoundedPointwiseDim

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic

/-!
# Pesin–Weiss Multifractal Spectrum, Ball-Cover Scaling, and Weiss Pointwise Dimension Formula

Complete multifractal analysis of equilibrium measures $\nu_\rho$ for Hölder potentials on the
bounded-valuation Schneider subsystems $(T_{p,n}, p\mathbb{Z}_{p,n} \setminus F)$ under standard
Lean axioms:
1. **Exact dimensionality, real analyticity, convexity, support, and Legendre spectrum**:
   `isExactDimensional_boundedAmbientEquilibrium`, `isExactDimensional_boundedAmbientEquilibrium'`,
   `analyticAt_boundedTemp`, `analyticOnNhd_boundedTemp`, `convexOn_boundedTemp`,
   `deriv_deriv_boundedTemp_nonneg`, `deriv_deriv_boundedTemp_zero_nonneg`,
   `support_boundedEquilibrium_eq_univ`, `support_boundedAmbientEquilibrium`, and
   `pointwiseDimSpectrum_boundedAmbientEquilibrium`
   ($f_{\nu_\rho}(\alpha(q)) = \mathcal{T}(q) + q \alpha(q)$).
2. **Ultrametric finite-radius ball-cover partition scaling**:
   `IsFiniteRadiusBallCover`, `ballCoverPartitionFn`,
   `tendsto_ballCoverPartitionFn_boundedTemp`
   ($\lim_{r \to 0^+} -\log \inf_{\mathcal{V}} \sum_{B \in \mathcal{V}} \nu_\rho(B)^q / \log r
   = \mathcal{T}(q)$), and the combined package `principal_pesin_weiss_bounded` (plus its
   $p$-adic Hölder specialization `principal_pesin_weiss_bounded_of_padicHolder`).
3. **Weiss almost-everywhere pointwise-dimension and entropy formula**:
   `isProbabilityMeasure_boundedEquilibrium`, `measurePreserving_boundedEquilibrium`,
   `kolmogorovSinaiEntropy_boundedEquilibrium`, `boundedPressure_eq_entropy_add_integral`,
   `ae_weiss_pointwiseDim_boundedEquilibrium`, `ae_weiss_pointwiseDim_boundedAmbientEquilibrium`,
   and `ae_weiss_pointwiseDim_boundedEquilibrium_of_padicHolder`.

## Main declarations
- `Papers.arxiv_2601_05915.isExactDimensional_boundedAmbientEquilibrium`,
  `Papers.arxiv_2601_05915.analyticOnNhd_boundedTemp`,
  `Papers.arxiv_2601_05915.convexOn_boundedTemp`,
  `Papers.arxiv_2601_05915.deriv_deriv_boundedTemp_zero_nonneg`,
  `Papers.arxiv_2601_05915.support_boundedEquilibrium_eq_univ`,
  `Papers.arxiv_2601_05915.support_boundedAmbientEquilibrium`,
  `Papers.arxiv_2601_05915.pointwiseDimSpectrum_boundedAmbientEquilibrium`.
- `Papers.arxiv_2601_05915.IsFiniteRadiusBallCover`,
  `Papers.arxiv_2601_05915.ballCoverPartitionFn`,
  `Papers.arxiv_2601_05915.tendsto_ballCoverPartitionFn_boundedTemp`,
  `Papers.arxiv_2601_05915.principal_pesin_weiss_bounded`,
  `Papers.arxiv_2601_05915.principal_pesin_weiss_bounded_of_padicHolder`.
- `Papers.arxiv_2601_05915.kolmogorovSinaiEntropy_boundedEquilibrium`,
  `Papers.arxiv_2601_05915.boundedPressure_eq_entropy_add_integral`,
  `Papers.arxiv_2601_05915.ae_weiss_pointwiseDim_boundedEquilibrium`,
  `Papers.arxiv_2601_05915.ae_weiss_pointwiseDim_boundedAmbientEquilibrium`,
  `Papers.arxiv_2601_05915.ae_weiss_pointwiseDim_boundedEquilibrium_of_padicHolder`.

## Source correspondence
Section 3 (`\label{PrincipalPesinWeiss}`, lines 662--680; `\label{Theorem 2.3 Weiss}`,
lines 683--688) and Section 6.2 (lines 1204--1268) of Matias Alvarado and Nicolás Arévalo-Hurtado,
*The Lyapunov spectrum for Schneider map on $p\mathbb{Z}_p$* (`arXiv:2601.05915`).

## Formalization Notes
In `arXiv:2601.05915`, Section 3, Item 3 of Theorem 3.2 (line 671), the range claim
$\alpha(q) \in [\log p, n \log p]$ conflates $\alpha(q) = -\mathcal{T}'(q)$ with the Lyapunov
exponent $\int \log(\psi \circ \pi_n)\,d\mu_q \in [\log p, n \log p]$; Theorem 3.2 is proved here
with the sharp unconditional bound $0 \le \alpha(q)$ (see `BoundedPointwiseDim.lean` for the
explicit $p = 3, n = 2$ counterexample `boundedAlpha_clampedGeomPotential_notMem_Icc`).
-/

public section

open Dynamics Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2601_05915

/-! ### 1. Exact Dimensionality, Analyticity, Convexity, Support, and Legendre Spectrum -/

section ExactDimAndSpectrum
variable (p : ℕ) [hp : Fact p.Prime]

private lemma isOneSidedHolder_boundedPullback_of_isPadicHolder {n : ℕ} {β : ℝ}
    {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ} (hρ : IsPadicHolder p β ρ) :
    0 < (p : ℝ) ^ (-β) ∧ (p : ℝ) ^ (-β) < 1 ∧
      IsOneSidedHolder ((p : ℝ) ^ (-β)) (boundedPullback p n ρ) :=
  ⟨Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.out.pos) (-β),
    Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr hp.out.one_lt) (neg_lt_zero.mpr hρ.1),
    (boundedPullback_def p n ρ).symm ▸ hρ.isOneSidedHolder_comp_boundedCodingHomeomorph⟩

/-- At $q = 1$, the symbolic multifractal equilibrium measure $\mu_1$ coincides with $\mu_\zeta$. -/
theorem boundedMultifractalSymMeasure_one {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) :
    boundedMultifractalSymMeasure p n ρ 1 =
      boundedSymEquilibrium p n (boundedPullback p n ρ) := by
  have hpot : boundedMultifractalPotential p n ρ 1 = boundedNormPotential p n ρ := by
    ext ω
    rw [boundedMultifractalPotential_apply, boundedTemp_one_eq_zero p hn hθ0 hθ1 hρ]
    ring
  rw [boundedMultifractalSymMeasure_def, hpot,
    boundedSymEquilibrium_boundedNormPotential p hn hθ0 hθ1 hρ]

/-- Exact dimensionality of $\nu_\rho$ with dimension
$\left(\int \log\vartheta\,d\mu_\zeta\right) /
\left(-\int \log(\psi \circ \pi_n)\,d\mu_\zeta\right)$. -/
theorem isExactDimensional_boundedAmbientEquilibrium {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) :
    IsExactDimensional (boundedAmbientEquilibrium p n ρ)
      ((∫ ω, boundedNormPotential p n ρ ω ∂boundedSymEquilibrium p n (boundedPullback p n ρ)) /
        (-∫ ω, boundedLogPsi p n ω ∂boundedSymEquilibrium p n (boundedPullback p n ρ))) := by
  have hex := isExactDimensional_boundedMultifractalAmbientMeasure p hn hθ0 hθ1 hρ 1
  rw [boundedMultifractalAmbientMeasure_one p hn hθ0 hθ1 hρ,
    boundedTemp_one_eq_zero p hn hθ0 hθ1 hρ, zero_add, one_mul,
    boundedAlpha_eq_neg_integral_div p hn hθ0 hθ1 hρ 1,
    boundedMultifractalSymMeasure_one p hn hθ0 hθ1 hρ, neg_div, ← div_neg] at hex
  exact hex

/-- Subsystem pushforward integral form of exact dimensionality of $\nu_\rho$. -/
theorem isExactDimensional_boundedAmbientEquilibrium' {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) :
    IsExactDimensional (boundedAmbientEquilibrium p n ρ)
      ((∫ x, (ρ (boundedIncl p n x) - boundedPressure p n ρ) ∂boundedEquilibrium p n ρ) /
        (-∫ x, Real.log (geomPotential p x.1) ∂boundedEquilibrium p n ρ)) := by
  have hint1 : (∫ x, (ρ (boundedIncl p n x) - boundedPressure p n ρ) ∂boundedEquilibrium p n ρ) =
      ∫ ω, boundedNormPotential p n ρ ω ∂boundedSymEquilibrium p n (boundedPullback p n ρ) := by
    rw [boundedEquilibrium_def, integral_map_equiv]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
      simp [boundedNormPotential_apply, boundedPullback_apply])
  have hint2 : (∫ x, Real.log (geomPotential p x.1) ∂boundedEquilibrium p n ρ) =
      ∫ ω, boundedLogPsi p n ω ∂boundedSymEquilibrium p n (boundedPullback p n ρ) := by
    rw [boundedEquilibrium_def, integral_map_equiv]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by simp)
  rw [hint1, hint2]
  exact isExactDimensional_boundedAmbientEquilibrium p hn hθ0 hθ1 hρ

/-- Pointwise real analyticity of the subsystem temperature function $\mathcal{T}$ at every
$q \in \mathbb{R}$. -/
theorem analyticAt_boundedTemp {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) (q : ℝ) :
    AnalyticAt ℝ (boundedTemp p n ρ) q := by
  have : Nonempty (BoundedSymbol p n) := nonempty_boundedSymbol p hn
  rw [show boundedTemp p n ρ = symbolicTemp (boundedLogPsi p n) (boundedNormPotential p n ρ)
    from funext (boundedTemp_def p n ρ)]
  exact analyticAt_symbolicTemp hθ0 hθ1 (isOneSidedHolder_boundedLogPsi p n hθ0)
    (isOneSidedHolder_boundedNormPotential p hθ0 hρ) (exists_pos_le_boundedLogPsi p n) q

/-- Global real analyticity of $\mathcal{T}$ on $\mathbb{R}$. -/
theorem analyticOnNhd_boundedTemp {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) :
    AnalyticOnNhd ℝ (boundedTemp p n ρ) Set.univ :=
  fun q _ ↦ analyticAt_boundedTemp p hn hθ0 hθ1 hρ q

/-- Global convexity of $\mathcal{T}$ on $\mathbb{R}$. -/
theorem convexOn_boundedTemp {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) :
    ConvexOn ℝ Set.univ (boundedTemp p n ρ) := by
  have : Nonempty (BoundedSymbol p n) := nonempty_boundedSymbol p hn
  rw [show boundedTemp p n ρ = symbolicTemp (boundedLogPsi p n) (boundedNormPotential p n ρ)
    from funext (boundedTemp_def p n ρ)]
  exact convexOn_symbolicTemp hθ0 hθ1 (isOneSidedHolder_boundedLogPsi p n hθ0)
    (isOneSidedHolder_boundedNormPotential p hθ0 hρ) (exists_pos_le_boundedLogPsi p n)

/-- Second-derivative nonnegativity $\mathcal{T}''(q) \ge 0$ for all $q \in \mathbb{R}$. -/
theorem deriv_deriv_boundedTemp_nonneg {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) (q : ℝ) :
    0 ≤ deriv (deriv (boundedTemp p n ρ)) q := by
  have : Nonempty (BoundedSymbol p n) := nonempty_boundedSymbol p hn
  rw [show boundedTemp p n ρ = symbolicTemp (boundedLogPsi p n) (boundedNormPotential p n ρ)
    from funext (boundedTemp_def p n ρ)]
  exact deriv_deriv_symbolicTemp_nonneg hθ0 hθ1 (isOneSidedHolder_boundedLogPsi p n hθ0)
    (isOneSidedHolder_boundedNormPotential p hθ0 hρ) (exists_pos_le_boundedLogPsi p n) q

/-- Second-derivative nonnegativity at the origin $\mathcal{T}''(0) \ge 0$. -/
theorem deriv_deriv_boundedTemp_zero_nonneg {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) :
    0 ≤ deriv (deriv (boundedTemp p n ρ)) 0 :=
  deriv_deriv_boundedTemp_nonneg p hn hθ0 hθ1 hρ 0

/-- Full topological support of `boundedEquilibrium p n ρ` on
`↥(boundedValSet p n \ finiteExpansionSet p)`. -/
theorem support_boundedEquilibrium_eq_univ {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) :
    (boundedEquilibrium p n ρ).support = Set.univ := by
  have : Nonempty (BoundedSymbol p n) := nonempty_boundedSymbol p hn
  obtain ⟨⟨hμ_prob, hμ_mp, hμ_fe⟩, _⟩ := boundedSymEquilibrium_spec p hn hθ0 hθ1 hρ
  rw [Measure.support_eq_forall_isOpen]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro u hxu hu
  obtain ⟨r₀, hr₀, hball_sub⟩ := Metric.isOpen_iff.mp hu x hxu
  let r : ℝ := min r₀ 1
  have hr0 : 0 < r := lt_min hr₀ zero_lt_one
  have hr1 : r ≤ 1 := min_le_right _ _
  let ω := (boundedSymHomeomorph p n).symm x
  have hx_eq : boundedSymHomeomorph p n ω = x := (boundedSymHomeomorph p n).apply_symm_apply x
  have hpiece_sub : moranPiece p n r ω ⊆ u := fun z hz ↦ by
    apply hball_sub
    rw [Metric.mem_ball, Subtype.dist_eq]
    rw [moranPiece_def, Set.mem_preimage] at hz
    have hz_ball := (wordCylinder_moranStopTime_subset_ball_and_subset p n hr0 hr1 ω).1 hz
    rw [hx_eq, Metric.mem_ball] at hz_ball
    exact hz_ball.trans_le (min_le_left _ _)
  have hpre_eq : (boundedSymMeasurableEquiv p n) ⁻¹' moranPiece p n r ω =
      oneSidedCylinder (FullRel (BoundedSymbol p n))
        (fun i : Fin (moranStopTime p n r ω) ↦ ω.1 i.1) := by
    rw [show (⇑(boundedSymMeasurableEquiv p n) : _ → _) = ⇑(boundedSymHomeomorph p n) by
      ext ω'; simp, preimage_boundedSymHomeomorph_moranPiece]
  have hc_pos := cylinder_measureReal_pos hθ0 hθ1 hρ hμ_mp hμ_fe
    (fun i : Fin (moranStopTime p n r ω) ↦ ω.1 i.1)
  have hm_pos : 0 < boundedSymEquilibrium p n (boundedPullback p n ρ)
      (oneSidedCylinder (FullRel (BoundedSymbol p n))
        (fun i : Fin (moranStopTime p n r ω) ↦ ω.1 i.1)) :=
    pos_iff_ne_zero.mpr fun h0 ↦ by simp [Measure.real, h0] at hc_pos
  refine hm_pos.trans_le ?_
  rw [← hpre_eq, ← MeasurableEquiv.map_apply, ← boundedEquilibrium_def]
  exact measure_mono hpiece_sub

/-- The ambient equilibrium measure $\nu_\rho$ has topological support equal to
$p\mathbb{Z}_{p,n} \setminus F$. -/
theorem support_boundedAmbientEquilibrium {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) :
    (boundedAmbientEquilibrium p n ρ).support = boundedValSet p n \ finiteExpansionSet p := by
  apply Set.Subset.antisymm
  · refine Measure.support_subset_of_isClosed (isClosed_boundedValSet_sdiff p n) ?_
    rw [mem_ae_iff, boundedAmbientEquilibrium_def,
      Measure.map_apply measurable_subtype_coe
        (isClosed_boundedValSet_sdiff p n).measurableSet.compl]
    have hemp : (Subtype.val : ↥(boundedValSet p n \ finiteExpansionSet p) →
        ↥(IsLocalRing.maximalIdeal ℤ_[p])) ⁻¹' (boundedValSet p n \ finiteExpansionSet p)ᶜ = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hx x.2
    rw [hemp, measure_empty]
  · intro y hy
    rw [Measure.support_eq_forall_isOpen]
    intro u hyu hu
    let x : ↥(boundedValSet p n \ finiteExpansionSet p) := ⟨y, hy⟩
    have hx_supp : x ∈ (boundedEquilibrium p n ρ).support := by
      rw [support_boundedEquilibrium_eq_univ p hn hθ0 hθ1 hρ]; trivial
    rw [Measure.support_eq_forall_isOpen] at hx_supp
    rw [boundedAmbientEquilibrium_def,
      Measure.map_apply measurable_subtype_coe hu.measurableSet]
    exact hx_supp (Subtype.val ⁻¹' u) hyu (hu.preimage continuous_subtype_val)

/-- Multifractal Legendre spectrum formula
$f_{\nu_\rho}(\alpha(q)) = \mathcal{T}(q) + q \alpha(q)$ for every $q \in \mathbb{R}$. -/
theorem pointwiseDimSpectrum_boundedAmbientEquilibrium {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) (q : ℝ) :
    pointwiseDimSpectrum p n (boundedAmbientEquilibrium p n ρ) (boundedAlpha p n ρ q) =
      boundedTemp p n ρ q + q * boundedAlpha p n ρ q := by
  rw [pointwiseDimSpectrum_def,
    ← image_symbolicRatioLevelSet_eq_pointwiseDimLevelSet p hn hθ0 hθ1 hρ,
    dimH_image_symbolicRatioLevelSet p hn hθ0 hθ1 hρ q]

end ExactDimAndSpectrum

/-! ### 2. Finite-Radius Ball-Cover Partition Scaling -/

section BallCoverScaling
variable (p n : ℕ) [hp : Fact p.Prime]

/-- Predicate asserting that a finite family $\mathcal{V}$ of subsets of $p\mathbb{Z}_p$ consists
of radius-$r$ open balls covering $p\mathbb{Z}_{p,n} \setminus F$. -/
def IsFiniteRadiusBallCover (r : ℝ)
    (V : Finset (Set ↥(IsLocalRing.maximalIdeal ℤ_[p]))) : Prop :=
  (∀ B ∈ V, ∃ z : ↥(IsLocalRing.maximalIdeal ℤ_[p]), B = Metric.ball z r) ∧
    boundedValSet p n \ finiteExpansionSet p ⊆ ⋃ B ∈ V, B

lemma isFiniteRadiusBallCover_def (r : ℝ)
    (V : Finset (Set ↥(IsLocalRing.maximalIdeal ℤ_[p]))) :
    IsFiniteRadiusBallCover p n r V =
      ((∀ B ∈ V, ∃ z : ↥(IsLocalRing.maximalIdeal ℤ_[p]), B = Metric.ball z r) ∧
        boundedValSet p n \ finiteExpansionSet p ⊆ ⋃ B ∈ V, B) := by
  unfold IsFiniteRadiusBallCover; rfl

@[simp, grind =]
theorem isFiniteRadiusBallCover_iff {r : ℝ}
    {V : Finset (Set ↥(IsLocalRing.maximalIdeal ℤ_[p]))} :
    IsFiniteRadiusBallCover p n r V ↔
      (∀ B ∈ V, ∃ z : ↥(IsLocalRing.maximalIdeal ℤ_[p]), B = Metric.ball z r) ∧
        boundedValSet p n \ finiteExpansionSet p ⊆ ⋃ B ∈ V, B := by
  unfold IsFiniteRadiusBallCover; rfl

/-- Infimal $q$-th moment ball-cover partition sum
$\inf_{\mathcal{V}} \sum_{B \in \mathcal{V}} \nu(B)^q$ at radius $r$, valued in `ℝ`. -/
noncomputable def ballCoverPartitionFn
    (ν : Measure ↥(IsLocalRing.maximalIdeal ℤ_[p])) (q r : ℝ) : ℝ :=
  (⨅ (V : Finset (Set ↥(IsLocalRing.maximalIdeal ℤ_[p])))
    (_ : IsFiniteRadiusBallCover p n r V), ∑ B ∈ V, (ν B) ^ q).toReal

lemma ballCoverPartitionFn_def
    (ν : Measure ↥(IsLocalRing.maximalIdeal ℤ_[p])) (q r : ℝ) :
    ballCoverPartitionFn p n ν q r =
      (⨅ (V : Finset (Set ↥(IsLocalRing.maximalIdeal ℤ_[p])))
        (_ : IsFiniteRadiusBallCover p n r V), ∑ B ∈ V, (ν B) ^ q).toReal := by
  unfold ballCoverPartitionFn; rfl

private noncomputable def moranPieceBall (r : ℝ)
    (R : Set ↥(boundedValSet p n \ finiteExpansionSet p)) :
    Set ↥(IsLocalRing.maximalIdeal ℤ_[p]) := by
  classical
  exact if hR : R.Nonempty then Metric.ball hR.some.1 r else ∅

private noncomputable def ultrametricBallCover (r : ℝ) :
    Finset (Set ↥(IsLocalRing.maximalIdeal ℤ_[p])) := by
  classical
  exact (moranCover p n r).image (moranPieceBall p n r)

private lemma moranPieceBall_eq_of_mem {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {R : Set ↥(boundedValSet p n \ finiteExpansionSet p)} (hR : R ∈ moranCover p n r)
    {x : ↥(boundedValSet p n \ finiteExpansionSet p)} (hx : x ∈ R) :
    moranPieceBall p n r R = Metric.ball x.1 r := by
  classical
  have hne : R.Nonempty := ⟨x, hx⟩
  unfold moranPieceBall
  rw [dite_eq_left hne]
  obtain ⟨ω, rfl⟩ := (mem_moranCover_iff p n).mp hR
  have hsub := (wordCylinder_moranStopTime_subset_ball_and_subset p n hr0 hr1 ω).1
  have hs_mem : hne.some.1 ∈
      wordCylinder (boundedPrefixWord p n ω (moranStopTime p n r ω)) := by
    simpa [moranPiece_def] using hne.some_mem
  have hx_mem : x.1 ∈
      wordCylinder (boundedPrefixWord p n ω (moranStopTime p n r ω)) := by
    simpa [moranPiece_def] using hx
  have hb1 : Metric.ball (boundedSymHomeomorph p n ω).1 r = Metric.ball hne.some.1 r :=
    IsUltrametricDist.ball_eq_of_mem (hsub hs_mem)
  have hb2 : Metric.ball (boundedSymHomeomorph p n ω).1 r = Metric.ball x.1 r :=
    IsUltrametricDist.ball_eq_of_mem (hsub hx_mem)
  exact hb1.symm.trans hb2

private lemma mem_ultrametricBallCover_iff {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {B : Set ↥(IsLocalRing.maximalIdeal ℤ_[p])} :
    B ∈ ultrametricBallCover p n r ↔
      ∃ x : ↥(boundedValSet p n \ finiteExpansionSet p), B = Metric.ball x.1 r := by
  classical
  unfold ultrametricBallCover
  rw [Finset.mem_image]
  constructor
  · rintro ⟨R, hR, rfl⟩
    obtain ⟨ω, hω⟩ := (mem_moranCover_iff p n).mp hR
    refine ⟨boundedSymHomeomorph p n ω, ?_⟩
    exact moranPieceBall_eq_of_mem p n hr0 hr1 hR (hω ▸ self_mem_moranPiece p n r ω)
  · rintro ⟨x, rfl⟩
    let ω := (boundedSymHomeomorph p n).symm x
    have hx_eq : boundedSymHomeomorph p n ω = x := (boundedSymHomeomorph p n).apply_symm_apply x
    have hR : moranPiece p n r ω ∈ moranCover p n r := (mem_moranCover_iff p n).mpr ⟨ω, rfl⟩
    exact ⟨moranPiece p n r ω, hR,
      moranPieceBall_eq_of_mem p n hr0 hr1 hR (hx_eq ▸ self_mem_moranPiece p n r ω)⟩

private lemma isFiniteRadiusBallCover_ultrametricBallCover {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    IsFiniteRadiusBallCover p n r (ultrametricBallCover p n r) := by
  rw [isFiniteRadiusBallCover_iff]
  refine ⟨fun B hB ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := (mem_ultrametricBallCover_iff p n hr0 hr1).mp hB
    exact ⟨x.1, rfl⟩
  · let x : ↥(boundedValSet p n \ finiteExpansionSet p) := ⟨y, hy⟩
    exact Set.mem_biUnion ((mem_ultrametricBallCover_iff p n hr0 hr1).mpr ⟨x, rfl⟩)
      (Metric.mem_ball_self hr0)

private lemma ultrametricBallCover_subset {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {V : Finset (Set ↥(IsLocalRing.maximalIdeal ℤ_[p]))}
    (hV : IsFiniteRadiusBallCover p n r V) :
    ultrametricBallCover p n r ⊆ V := by
  intro B₀ hB₀
  obtain ⟨x, rfl⟩ := (mem_ultrametricBallCover_iff p n hr0 hr1).mp hB₀
  obtain ⟨B, hBV, hxB⟩ := Set.mem_iUnion₂.mp (hV.2 x.2)
  obtain ⟨z, rfl⟩ := hV.1 B hBV
  rwa [← IsUltrametricDist.ball_eq_of_mem hxB]

private lemma ballCoverPartitionFn_eq_sum_ultrametricBallCover {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) (ν : Measure ↥(IsLocalRing.maximalIdeal ℤ_[p])) [IsFiniteMeasure ν]
    (hpos : ∀ B ∈ ultrametricBallCover p n r, 0 < ν.real B) (q : ℝ) :
    ballCoverPartitionFn p n ν q r =
      ∑ B ∈ ultrametricBallCover p n r, (ν.real B) ^ q := by
  have hiInf : (⨅ (V : Finset (Set ↥(IsLocalRing.maximalIdeal ℤ_[p])))
      (_ : IsFiniteRadiusBallCover p n r V), ∑ B ∈ V, (ν B) ^ q) =
      ∑ B ∈ ultrametricBallCover p n r, (ν B) ^ q :=
    le_antisymm
      (iInf₂_le (ultrametricBallCover p n r)
        (isFiniteRadiusBallCover_ultrametricBallCover p n hr0 hr1))
      (le_iInf₂ fun V hV ↦ Finset.sum_le_sum_of_subset
        (ultrametricBallCover_subset p n hr0 hr1 hV))
  rw [ballCoverPartitionFn_def, hiInf]
  have hsum_ofReal : (∑ B ∈ ultrametricBallCover p n r, (ν B) ^ q) =
      ENNReal.ofReal (∑ B ∈ ultrametricBallCover p n r, (ν.real B) ^ q) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun B hB ↦ Real.rpow_nonneg (hpos B hB).le q]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_pos (hpos B hB), Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top ν B)]
  rw [hsum_ofReal, ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun B hB ↦ Real.rpow_nonneg (hpos B hB).le q)]

private lemma sum_image_sum_filter {α β : Type*} [DecidableEq β]
    (s : Finset α) (g : α → β) (F : α → ℝ) :
    (∑ b ∈ s.image g, ∑ a ∈ s.filter (fun a ↦ g a = b), F a) = ∑ a ∈ s, F a := by
  classical
  have hdisj : (s.image g : Set β).PairwiseDisjoint (fun b ↦ s.filter (fun a ↦ g a = b)) :=
    fun b₁ _ b₂ _ hne ↦ Finset.disjoint_left.mpr fun a h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hbi : (s.image g).biUnion (fun b ↦ s.filter (fun a ↦ g a = b)) = s := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨_, _, ha, _⟩ ↦ ha, fun ha ↦ ⟨g a, ⟨a, ha, rfl⟩, ha, rfl⟩⟩
  rw [← Finset.sum_biUnion hdisj, hbi]

end BallCoverScaling

section BallCoverScalingTheorem
variable (p : ℕ) [hp : Fact p.Prime]

/-- **Finite-radius ball-cover scaling formula**: for $1 \le n$, $0 < \theta < 1$, any observable
$\rho$ whose symbolic pullback is $\theta$-Hölder, and every $q \in \mathbb{R}$,
$\lim_{r \to 0^+} -\log \left(\inf_{\mathcal{V}} \sum_{B \in \mathcal{V}} \nu_\rho(B)^q\right) /
\log r = \mathcal{T}(q)$. -/
theorem tendsto_ballCoverPartitionFn_boundedTemp {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) (q : ℝ) :
    Tendsto (fun r : ℝ ↦
      -Real.log (ballCoverPartitionFn p n (boundedAmbientEquilibrium p n ρ) q r) / Real.log r)
      (𝓝[>] 0) (𝓝 (boundedTemp p n ρ q)) := by
  classical
  have : Nonempty (BoundedSymbol p n) := nonempty_boundedSymbol p hn
  set σ := oneSidedMarkovShift (FullRel (BoundedSymbol p n))
  set η := boundedNormPotential p n ρ
  set ϕ_q := boundedMultifractalPotential p n ρ q
  set T := boundedTemp p n ρ q
  have hη : IsOneSidedHolder θ η := isOneSidedHolder_boundedNormPotential p hθ0 hρ
  have hϕ : IsOneSidedHolder θ ϕ_q := isOneSidedHolder_boundedMultifractalPotential p hθ0 hρ q
  have hPη : sftTopologicalPressure (FullRel (BoundedSymbol p n)) η = 0 :=
    sftTopologicalPressure_boundedNormPotential p hn hθ0 hθ1 hρ
  have hPϕ : sftTopologicalPressure (FullRel (BoundedSymbol p n)) ϕ_q = 0 :=
    sftTopologicalPressure_boundedMultifractalPotential p hn hθ0 hθ1 hρ q
  obtain ⟨⟨hμη_prob, hμη_mp, hμη_fe⟩, _⟩ := boundedSymEquilibrium_spec p hn hθ0 hθ1 hη
  obtain ⟨⟨hμq_prob, hμq_mp, hμq_fe⟩, _⟩ := boundedSymEquilibrium_spec p hn hθ0 hθ1 hϕ
  set μ_η := boundedSymEquilibrium p n η
  set μ_q := boundedSymEquilibrium p n ϕ_q
  set ν_ρ := boundedAmbientEquilibrium p n ρ
  set μ_q_sub := boundedMultifractalMeasure p n ρ q
  have hν_eq : ν_ρ = (μ_η.map (boundedSymMeasurableEquiv p n)).map Subtype.val := by
    dsimp only [ν_ρ, μ_η, η]
    rw [boundedAmbientEquilibrium_def, boundedEquilibrium_def,
      boundedSymEquilibrium_boundedNormPotential p hn hθ0 hθ1 hρ]
  have hν_prob : IsProbabilityMeasure ν_ρ :=
    ⟨by rw [hν_eq, Measure.map_apply measurable_subtype_coe .univ, Set.preimage_univ,
      Measure.map_apply (boundedSymMeasurableEquiv p n).measurable .univ, Set.preimage_univ,
      measure_univ]⟩
  have hμq_sub_prob : IsProbabilityMeasure μ_q_sub :=
    ⟨by dsimp only [μ_q_sub]; rw [boundedMultifractalMeasure_def, boundedMultifractalSymMeasure_def,
      Measure.map_apply (boundedSymMeasurableEquiv p n).measurable .univ, Set.preimage_univ,
      measure_univ]⟩
  obtain ⟨Cη, hCη1, hGη⟩ := exists_gibbs_cylinder_bounds hθ0 hθ1 hη hμη_mp hμη_fe
  obtain ⟨Cq, hCq1, hGq⟩ := exists_gibbs_cylinder_bounds hθ0 hθ1 hϕ hμq_mp hμq_fe
  have hCη_pos : 0 < Cη := zero_lt_one.trans_le hCη1
  have hCq_pos : 0 < Cq := zero_lt_one.trans_le hCq1
  let Mη := oneSidedSupNorm η
  have hMη0 : 0 ≤ Mη := oneSidedSupNorm_nonneg η
  have hlogp : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.mpr hp.out.one_lt)
  let K : ℝ := |q| * (Real.log Cη + Mη) + Real.log Cq + |T| * ((n : ℝ) * Real.log p)
  have hcard_pos : (0 : ℝ) < (n * (p - 1) : ℕ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero (by omega))
      (Nat.sub_pos_of_lt hp.out.one_lt))
  let c₁ : ℝ := Real.exp (-K) / ((n * (p - 1) : ℕ) : ℝ)
  let c₂ : ℝ := Real.exp K
  have hc₁_pos : 0 < c₁ := div_pos (Real.exp_pos _) hcard_pos
  have hc₂_pos : 0 < c₂ := Real.exp_pos K
  have hcyl_η (m : ℕ) (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) :
      |Real.log (μ_η.real (oneSidedCylinder _ (fun i : Fin m ↦ ω.1 i.1))) -
        birkhoffSum σ η m ω| ≤ Real.log Cη := by
    obtain ⟨hlo, hhi⟩ := hGη m (fun i : Fin m ↦ ω.1 i.1) ω
      (mem_oneSidedCylinder_iff.mpr fun _ ↦ rfl)
    rw [hPη, mul_zero, sub_zero] at hlo hhi
    have hlo' := (le_div_iff₀ (Real.exp_pos _)).mp hlo
    have hhi' := (div_le_iff₀ (Real.exp_pos _)).mp hhi
    have hm_pos : 0 < μ_η.real (oneSidedCylinder _ (fun i : Fin m ↦ ω.1 i.1)) :=
      lt_of_lt_of_le (mul_pos (inv_pos.mpr hCη_pos) (Real.exp_pos _)) hlo'
    have h1 := Real.log_le_log (mul_pos (inv_pos.mpr hCη_pos) (Real.exp_pos _)) hlo'
    have h2 := Real.log_le_log hm_pos hhi'
    rw [Real.log_mul (inv_ne_zero hCη_pos.ne') (Real.exp_pos _).ne', Real.log_inv,
      Real.log_exp] at h1
    rw [Real.log_mul hCη_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcyl_q (m : ℕ) (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) :
      |Real.log (μ_q.real (oneSidedCylinder _ (fun i : Fin m ↦ ω.1 i.1))) -
        birkhoffSum σ ϕ_q m ω| ≤ Real.log Cq := by
    obtain ⟨hlo, hhi⟩ := hGq m (fun i : Fin m ↦ ω.1 i.1) ω
      (mem_oneSidedCylinder_iff.mpr fun _ ↦ rfl)
    rw [hPϕ, mul_zero, sub_zero] at hlo hhi
    have hlo' := (le_div_iff₀ (Real.exp_pos _)).mp hlo
    have hhi' := (div_le_iff₀ (Real.exp_pos _)).mp hhi
    have hm_pos : 0 < μ_q.real (oneSidedCylinder _ (fun i : Fin m ↦ ω.1 i.1)) :=
      lt_of_lt_of_le (mul_pos (inv_pos.mpr hCq_pos) (Real.exp_pos _)) hlo'
    have h1 := Real.log_le_log (mul_pos (inv_pos.mpr hCq_pos) (Real.exp_pos _)) hlo'
    have h2 := Real.log_le_log hm_pos hhi'
    rw [Real.log_mul (inv_ne_zero hCq_pos.ne') (Real.exp_pos _).ne', Real.log_inv,
      Real.log_exp] at h1
    rw [Real.log_mul hCq_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hZ_bounds : ∀ {r : ℝ}, 0 < r → r < 1 →
      c₁ * r ^ (-T) ≤ ballCoverPartitionFn p n ν_ρ q r ∧
        ballCoverPartitionFn p n ν_ρ q r ≤ c₂ * r ^ (-T) := by
    intro r hr0 hr1
    have hMoran := isMoranCover_moranCover p hn hr0
    have hball_pos : ∀ B ∈ ultrametricBallCover p n r, 0 < ν_ρ.real B := fun B hB ↦ by
      obtain ⟨x, rfl⟩ := (mem_ultrametricBallCover_iff p n hr0 hr1.le).mp hB
      let ω := (boundedSymHomeomorph p n).symm x
      have hx_eq : (boundedSymHomeomorph p n ω).1 = x.1 :=
        congrArg Subtype.val ((boundedSymHomeomorph p n).apply_symm_apply x)
      rw [← hx_eq, hν_eq]
      have hs := (measure_ball_moranStopTime_sandwich p n μ_η hr0 hr1.le ω).1
      exact (cylinder_measureReal_pos hθ0 hθ1 hη hμη_mp hμη_fe
        (fun i : Fin (moranStopTime p n r ω) ↦ ω.1 i.1)).trans_le
          (ENNReal.toReal_mono (measure_ne_top _ _) hs)
    rw [ballCoverPartitionFn_eq_sum_ultrametricBallCover p n hr0 hr1.le ν_ρ hball_pos q]
    have hpiece_cmp : ∀ R ∈ moranCover p n r,
        Real.exp (-K) * r ^ (-T) * μ_q_sub.real R ≤ (ν_ρ.real (moranPieceBall p n r R)) ^ q ∧
          (ν_ρ.real (moranPieceBall p n r R)) ^ q ≤ Real.exp K * r ^ (-T) * μ_q_sub.real R := by
      intro R hR
      obtain ⟨ω, hω_eq⟩ := (mem_moranCover_iff p n).mp hR
      have hB_eq : moranPieceBall p n r R = Metric.ball (boundedSymHomeomorph p n ω).1 r :=
        moranPieceBall_eq_of_mem p n hr0 hr1.le hR (hω_eq ▸ self_mem_moranPiece p n r ω)
      set m := moranStopTime p n r ω
      obtain ⟨hm1, _, _⟩ := moranStopTime_spec p n hr0 hr1.le ω
      obtain ⟨hL_gt, hL_le⟩ := birkhoffSum_boundedLogPsi_moranStopTime_bounds p n hr0 hr1.le ω
      obtain ⟨hs1, hs2⟩ := measure_ball_moranStopTime_sandwich p n μ_η hr0 hr1.le ω
      rw [← hν_eq, ← hB_eq] at hs1 hs2
      have hcη_pos := cylinder_measureReal_pos hθ0 hθ1 hη hμη_mp hμη_fe (fun i : Fin m ↦ ω.1 i.1)
      have hB_pos : 0 < ν_ρ.real (moranPieceBall p n r R) :=
        hcη_pos.trans_le (ENNReal.toReal_mono (measure_ne_top ν_ρ _) hs1)
      have hlogB_lo := (abs_le.mp (hcyl_η m ω)).1
      have hlogB_hi := (abs_le.mp (hcyl_η (m - 1) ω)).2
      have hstep_η : |birkhoffSum σ η (m - 1) ω - birkhoffSum σ η m ω| ≤ Mη := by
        have hm_eq : m = (m - 1) + 1 := by omega
        have h1 : birkhoffSum σ η m ω - birkhoffSum σ η (m - 1) ω = η (σ^[m - 1] ω) := by
          simp only [birkhoffSum]
          conv_lhs => arg 1; rw [hm_eq, Finset.sum_range_succ]
          ring
        rw [abs_sub_comm, h1]
        exact abs_apply_le_oneSidedSupNorm hη (σ^[m - 1] ω)
      have hlogB_diff : |Real.log (ν_ρ.real (moranPieceBall p n r R)) - birkhoffSum σ η m ω| ≤
          Real.log Cη + Mη := by
        have hle1 := Real.log_le_log hcη_pos (ENNReal.toReal_mono (measure_ne_top ν_ρ _) hs1)
        have hle2 := Real.log_le_log hB_pos (ENNReal.toReal_mono (measure_ne_top μ_η _) hs2)
        simp only [← Measure.real_def] at hle1 hle2
        have hst := abs_le.mp hstep_η
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hR_meas_eq : μ_q_sub.real R =
          μ_q.real (oneSidedCylinder _ (fun i : Fin m ↦ ω.1 i.1)) := by
        dsimp only [μ_q_sub, Measure.real]
        rw [boundedMultifractalMeasure_def, boundedMultifractalSymMeasure_def,
          MeasurableEquiv.map_apply, ← hω_eq,
          show (⇑(boundedSymMeasurableEquiv p n) : _ → _) = ⇑(boundedSymHomeomorph p n) by
            ext ω'; simp,
          preimage_boundedSymHomeomorph_moranPiece]
      have hR_pos : 0 < μ_q_sub.real R := by
        rw [hR_meas_eq]
        exact cylinder_measureReal_pos hθ0 hθ1 hϕ hμq_mp hμq_fe (fun i : Fin m ↦ ω.1 i.1)
      have hlogR_diff : |Real.log (μ_q_sub.real R) - birkhoffSum σ ϕ_q m ω| ≤ Real.log Cq := by
        rw [hR_meas_eq]; exact hcyl_q m ω
      have hϕ_sum : birkhoffSum σ ϕ_q m ω =
          -T * birkhoffSum σ (boundedLogPsi p n) m ω + q * birkhoffSum σ η m ω := by
        dsimp only [ϕ_q, T, η]
        simp only [birkhoffSum, boundedMultifractalPotential_apply, Finset.sum_add_distrib,
          ← Finset.mul_sum]
      have hL_diff : |birkhoffSum σ (boundedLogPsi p n) m ω + Real.log r| ≤
          (n : ℝ) * Real.log p :=
        abs_le.mpr ⟨by linarith [mul_nonneg (Nat.cast_nonneg n) hlogp.le], by linarith⟩
      have htot_diff : |q * Real.log (ν_ρ.real (moranPieceBall p n r R)) -
          (Real.log (μ_q_sub.real R) - T * Real.log r)| ≤ K := by
        have hid : q * Real.log (ν_ρ.real (moranPieceBall p n r R)) -
            (Real.log (μ_q_sub.real R) - T * Real.log r) =
            q * (Real.log (ν_ρ.real (moranPieceBall p n r R)) - birkhoffSum σ η m ω) -
              (Real.log (μ_q_sub.real R) - birkhoffSum σ ϕ_q m ω) +
              T * (birkhoffSum σ (boundedLogPsi p n) m ω + Real.log r) := by
          rw [hϕ_sum]; ring
        rw [hid]
        have ht1 : |q * (Real.log (ν_ρ.real (moranPieceBall p n r R)) - birkhoffSum σ η m ω)| ≤
            |q| * (Real.log Cη + Mη) := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hlogB_diff (abs_nonneg q)
        have ht3 : |T * (birkhoffSum σ (boundedLogPsi p n) m ω + Real.log r)| ≤
            |T| * ((n : ℝ) * Real.log p) := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hL_diff (abs_nonneg T)
        calc |q * (Real.log (ν_ρ.real (moranPieceBall p n r R)) - birkhoffSum σ η m ω) -
              (Real.log (μ_q_sub.real R) - birkhoffSum σ ϕ_q m ω) +
              T * (birkhoffSum σ (boundedLogPsi p n) m ω + Real.log r)|
            ≤ |q * (Real.log (ν_ρ.real (moranPieceBall p n r R)) - birkhoffSum σ η m ω) -
                (Real.log (μ_q_sub.real R) - birkhoffSum σ ϕ_q m ω)| +
                |T * (birkhoffSum σ (boundedLogPsi p n) m ω + Real.log r)| := abs_add_le _ _
          _ ≤ |q * (Real.log (ν_ρ.real (moranPieceBall p n r R)) - birkhoffSum σ η m ω)| +
                |Real.log (μ_q_sub.real R) - birkhoffSum σ ϕ_q m ω| +
                |T * (birkhoffSum σ (boundedLogPsi p n) m ω + Real.log r)| :=
              add_le_add (abs_sub _ _) le_rfl
          _ ≤ |q| * (Real.log Cη + Mη) + Real.log Cq + |T| * ((n : ℝ) * Real.log p) :=
              add_le_add (add_le_add ht1 hlogR_diff) ht3
      obtain ⟨hd_lo, hd_hi⟩ := abs_le.mp htot_diff
      have hrpow_B : (ν_ρ.real (moranPieceBall p n r R)) ^ q =
          Real.exp (q * Real.log (ν_ρ.real (moranPieceBall p n r R))) := by
        rw [Real.rpow_def_of_pos hB_pos, mul_comm]
      have hexp_R : ∀ c : ℝ,
          Real.exp (c + (Real.log (μ_q_sub.real R) - T * Real.log r)) =
            Real.exp c * r ^ (-T) * μ_q_sub.real R := fun c ↦ by
        have hrpow_r : r ^ (-T) = Real.exp (-T * Real.log r) := by
          rw [Real.rpow_def_of_pos hr0, mul_comm]
        rw [hrpow_r, Real.exp_add, sub_eq_add_neg, Real.exp_add, Real.exp_log hR_pos, neg_mul]
        ring
      rw [hrpow_B, ← hexp_R (-K), ← hexp_R K]
      exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩
    have hfiber_card : ∀ B ∈ ultrametricBallCover p n r,
        1 ≤ ((moranCover p n r).filter (fun R ↦ moranPieceBall p n r R = B)).card ∧
          ((moranCover p n r).filter (fun R ↦ moranPieceBall p n r R = B)).card ≤
            n * (p - 1) := by
      intro B hB
      obtain ⟨x, hxB⟩ := (mem_ultrametricBallCover_iff p n hr0 hr1.le).mp hB
      have hne_fib : ((moranCover p n r).filter (fun R ↦ moranPieceBall p n r R = B)).Nonempty := by
        obtain ⟨R, hR, hRB⟩ := Finset.mem_image.mp hB
        exact ⟨R, Finset.mem_filter.mpr ⟨hR, hRB⟩⟩
      have hsub_int : (moranCover p n r).filter (fun R ↦ moranPieceBall p n r R = B) ⊆
          moranIntersectingPieces p n r x := fun R hRf ↦ by
        obtain ⟨hR, hRB⟩ := Finset.mem_filter.mp hRf
        obtain ⟨y, hyR⟩ := (hMoran.1 R hR).1
        have hy_ball : y.1 ∈ Metric.ball x.1 r := by
          rw [← hxB, ← hRB, moranPieceBall_eq_of_mem p n hr0 hr1.le hR hyR]
          exact Metric.mem_ball_self hr0
        exact (mem_moranIntersectingPieces_iff p n).mpr ⟨hR, y, hyR, hy_ball⟩
      exact ⟨Finset.card_pos.mpr hne_fib,
        (Finset.card_le_card hsub_int).trans (hMoran.2.2.2 x)⟩
    have hsum_one : ∑ R ∈ moranCover p n r, μ_q_sub.real R = 1 := by
      have h1 : μ_q_sub (⋃ R ∈ moranCover p n r, R) = ∑ R ∈ moranCover p n r, μ_q_sub R :=
        measure_biUnion_finset hMoran.2.1 fun R hR ↦ (hMoran.1 R hR).2.isOpen.measurableSet
      rw [hMoran.2.2.1, measure_univ] at h1
      have htr := congrArg ENNReal.toReal h1.symm
      rwa [ENNReal.toReal_sum fun R _ ↦ measure_ne_top μ_q_sub R, ENNReal.toReal_one] at htr
    have hfib_sum : (∑ B ∈ ultrametricBallCover p n r,
        ∑ R ∈ (moranCover p n r).filter (fun R ↦ moranPieceBall p n r R = B), μ_q_sub.real R) =
        1 :=
      (sum_image_sum_filter (moranCover p n r) (moranPieceBall p n r) _).trans hsum_one
    refine ⟨?_, ?_⟩
    · have hpt_lo : ∀ B ∈ ultrametricBallCover p n r,
          c₁ * r ^ (-T) *
            (∑ R ∈ (moranCover p n r).filter (fun R ↦ moranPieceBall p n r R = B),
              μ_q_sub.real R) ≤ (ν_ρ.real B) ^ q := fun B hB ↦ by
        have hf_lo : Real.exp (-K) * r ^ (-T) *
            (∑ R ∈ (moranCover p n r).filter (fun R ↦ moranPieceBall p n r R = B),
              μ_q_sub.real R) ≤
            (((n * (p - 1) : ℕ) : ℝ)) * (ν_ρ.real B) ^ q := by
          rw [Finset.mul_sum]
          calc ∑ R ∈ (moranCover p n r).filter (fun R ↦ moranPieceBall p n r R = B),
                Real.exp (-K) * r ^ (-T) * μ_q_sub.real R
              ≤ ∑ _R ∈ (moranCover p n r).filter (fun R ↦ moranPieceBall p n r R = B),
                  (ν_ρ.real B) ^ q := Finset.sum_le_sum fun R hRf ↦ by
                    obtain ⟨hR, hRB⟩ := Finset.mem_filter.mp hRf
                    simpa [hRB] using (hpiece_cmp R hR).1
            _ = (((moranCover p n r).filter (fun R ↦ moranPieceBall p n r R = B)).card : ℝ) *
                  (ν_ρ.real B) ^ q := by simp
            _ ≤ (((n * (p - 1) : ℕ) : ℝ)) * (ν_ρ.real B) ^ q :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hfiber_card B hB).2)
                    (Real.rpow_nonneg (hball_pos B hB).le q)
        dsimp only [c₁]
        have hdiv_eq : Real.exp (-K) / ((n * (p - 1) : ℕ) : ℝ) * r ^ (-T) *
            (∑ R ∈ (moranCover p n r).filter (fun R ↦ moranPieceBall p n r R = B),
              μ_q_sub.real R) =
            (Real.exp (-K) * r ^ (-T) *
              (∑ R ∈ (moranCover p n r).filter (fun R ↦ moranPieceBall p n r R = B),
                μ_q_sub.real R)) / ((n * (p - 1) : ℕ) : ℝ) := by ring
        rw [hdiv_eq, div_le_iff₀ hcard_pos]
        linarith [hf_lo]
      calc c₁ * r ^ (-T)
          = c₁ * r ^ (-T) * (∑ B ∈ ultrametricBallCover p n r,
              ∑ R ∈ (moranCover p n r).filter (fun R ↦ moranPieceBall p n r R = B),
                μ_q_sub.real R) := by rw [hfib_sum, mul_one]
        _ = ∑ B ∈ ultrametricBallCover p n r, c₁ * r ^ (-T) *
              (∑ R ∈ (moranCover p n r).filter (fun R ↦ moranPieceBall p n r R = B),
                μ_q_sub.real R) := Finset.mul_sum _ _ _
        _ ≤ ∑ B ∈ ultrametricBallCover p n r, (ν_ρ.real B) ^ q := Finset.sum_le_sum hpt_lo
    · have hpt_hi : ∀ B ∈ ultrametricBallCover p n r,
          (ν_ρ.real B) ^ q ≤ c₂ * r ^ (-T) *
            (∑ R ∈ (moranCover p n r).filter (fun R ↦ moranPieceBall p n r R = B),
              μ_q_sub.real R) := fun B hB ↦ by
        have h1_le : (1 : ℝ) ≤
            (((moranCover p n r).filter (fun R ↦ moranPieceBall p n r R = B)).card : ℝ) :=
          Nat.one_le_cast.mpr (hfiber_card B hB).1
        rw [Finset.mul_sum]
        calc (ν_ρ.real B) ^ q = 1 * (ν_ρ.real B) ^ q := (one_mul _).symm
          _ ≤ (((moranCover p n r).filter (fun R ↦ moranPieceBall p n r R = B)).card : ℝ) *
                (ν_ρ.real B) ^ q :=
              mul_le_mul_of_nonneg_right h1_le (Real.rpow_nonneg (hball_pos B hB).le q)
          _ = ∑ _R ∈ (moranCover p n r).filter (fun R ↦ moranPieceBall p n r R = B),
                (ν_ρ.real B) ^ q := by simp
          _ ≤ ∑ R ∈ (moranCover p n r).filter (fun R ↦ moranPieceBall p n r R = B),
                c₂ * r ^ (-T) * μ_q_sub.real R := Finset.sum_le_sum fun R hRf ↦ by
                  obtain ⟨hR, hRB⟩ := Finset.mem_filter.mp hRf
                  simpa [c₂, hRB] using (hpiece_cmp R hR).2
      calc ∑ B ∈ ultrametricBallCover p n r, (ν_ρ.real B) ^ q
          ≤ ∑ B ∈ ultrametricBallCover p n r, c₂ * r ^ (-T) *
              (∑ R ∈ (moranCover p n r).filter (fun R ↦ moranPieceBall p n r R = B),
                μ_q_sub.real R) := Finset.sum_le_sum hpt_hi
        _ = c₂ * r ^ (-T) * (∑ B ∈ ultrametricBallCover p n r,
              ∑ R ∈ (moranCover p n r).filter (fun R ↦ moranPieceBall p n r R = B),
                μ_q_sub.real R) := (Finset.mul_sum _ _ _).symm
        _ = c₂ * r ^ (-T) := by rw [hfib_sum, mul_one]
  have htend_bound : ∀ c : ℝ,
      Tendsto (fun r : ℝ ↦ -c / Real.log r + T) (𝓝[>] 0) (𝓝 T) := fun c ↦ by
    have h0 : Tendsto (fun r : ℝ ↦ c / (-Real.log r)) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_const_nhds (x := c)).div_atTop
        (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    simpa [zero_add] using (h0.congr fun r ↦ by rw [div_neg, neg_div]).add tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (htend_bound (Real.log c₁)) (htend_bound (Real.log c₂)) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r ⟨hr0, hr1⟩
    obtain ⟨hlo, _⟩ := hZ_bounds hr0 hr1
    have hlog_c₁ : Real.log (c₁ * r ^ (-T)) = Real.log c₁ - T * Real.log r := by
      rw [Real.log_mul hc₁_pos.ne' (Real.rpow_pos_of_pos hr0 _).ne', Real.log_rpow hr0]; ring
    have hlog_lo : Real.log c₁ - T * Real.log r ≤
        Real.log (ballCoverPartitionFn p n ν_ρ q r) :=
      hlog_c₁ ▸ Real.log_le_log (mul_pos hc₁_pos (Real.rpow_pos_of_pos hr0 _)) hlo
    have hlogr_neg : Real.log r < 0 := Real.log_neg hr0 hr1
    rw [le_div_iff_of_neg hlogr_neg, add_mul, div_mul_cancel₀ _ hlogr_neg.ne]
    linarith
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r ⟨hr0, hr1⟩
    obtain ⟨hlo, hhi⟩ := hZ_bounds hr0 hr1
    have hZ_pos : 0 < ballCoverPartitionFn p n ν_ρ q r :=
      (mul_pos hc₁_pos (Real.rpow_pos_of_pos hr0 _)).trans_le hlo
    have hlog_hi : Real.log (ballCoverPartitionFn p n ν_ρ q r) ≤
        Real.log c₂ - T * Real.log r := by
      refine (Real.log_le_log hZ_pos hhi).trans_eq ?_
      rw [Real.log_mul hc₂_pos.ne' (Real.rpow_pos_of_pos hr0 _).ne', Real.log_rpow hr0]; ring
    have hlogr_neg : Real.log r < 0 := Real.log_neg hr0 hr1
    rw [div_le_iff_of_neg hlogr_neg, add_mul, div_mul_cancel₀ _ hlogr_neg.ne]
    linarith

/-- **Complete Pesin–Weiss multifractal package** for equilibrium states on bounded-valuation
Schneider subsystems $(T_{p,n}, p\mathbb{Z}_{p,n} \setminus F)$. -/
theorem principal_pesin_weiss_bounded {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) :
    IsExactDimensional (boundedAmbientEquilibrium p n ρ)
        ((∫ ω, boundedNormPotential p n ρ ω ∂boundedSymEquilibrium p n (boundedPullback p n ρ)) /
          (-∫ ω, boundedLogPsi p n ω ∂boundedSymEquilibrium p n (boundedPullback p n ρ))) ∧
      (AnalyticOnNhd ℝ (boundedTemp p n ρ) Set.univ ∧
        ConvexOn ℝ Set.univ (boundedTemp p n ρ) ∧
        boundedTemp p n ρ 1 = 0 ∧
        0 ≤ deriv (deriv (boundedTemp p n ρ)) 0) ∧
      ((boundedEquilibrium p n ρ).support = Set.univ ∧
        (boundedAmbientEquilibrium p n ρ).support = boundedValSet p n \ finiteExpansionSet p ∧
        (∀ q : ℝ, 0 ≤ boundedAlpha p n ρ q) ∧
        ∀ q : ℝ,
          pointwiseDimSpectrum p n (boundedAmbientEquilibrium p n ρ) (boundedAlpha p n ρ q) =
            boundedTemp p n ρ q + q * boundedAlpha p n ρ q) ∧
      ∀ q : ℝ, Tendsto (fun r : ℝ ↦
        -Real.log (ballCoverPartitionFn p n (boundedAmbientEquilibrium p n ρ) q r) / Real.log r)
        (𝓝[>] 0) (𝓝 (boundedTemp p n ρ q)) :=
  ⟨isExactDimensional_boundedAmbientEquilibrium p hn hθ0 hθ1 hρ,
    ⟨analyticOnNhd_boundedTemp p hn hθ0 hθ1 hρ,
      convexOn_boundedTemp p hn hθ0 hθ1 hρ,
      boundedTemp_one_eq_zero p hn hθ0 hθ1 hρ,
      deriv_deriv_boundedTemp_zero_nonneg p hn hθ0 hθ1 hρ⟩,
    ⟨support_boundedEquilibrium_eq_univ p hn hθ0 hθ1 hρ,
      support_boundedAmbientEquilibrium p hn hθ0 hθ1 hρ,
      boundedAlpha_nonneg p hn hθ0 hθ1 hρ,
      pointwiseDimSpectrum_boundedAmbientEquilibrium p hn hθ0 hθ1 hρ⟩,
    tendsto_ballCoverPartitionFn_boundedTemp p hn hθ0 hθ1 hρ⟩

/-- Specialization of `principal_pesin_weiss_bounded` to any $p$-adic $\beta$-Hölder potential
`IsPadicHolder p β ρ` on $p\mathbb{Z}_p \setminus F$. -/
theorem principal_pesin_weiss_bounded_of_padicHolder {n : ℕ} (hn : 1 ≤ n)
    {β : ℝ} {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ} (hρ : IsPadicHolder p β ρ) :
    IsExactDimensional (boundedAmbientEquilibrium p n ρ)
        ((∫ ω, boundedNormPotential p n ρ ω ∂boundedSymEquilibrium p n (boundedPullback p n ρ)) /
          (-∫ ω, boundedLogPsi p n ω ∂boundedSymEquilibrium p n (boundedPullback p n ρ))) ∧
      (AnalyticOnNhd ℝ (boundedTemp p n ρ) Set.univ ∧
        ConvexOn ℝ Set.univ (boundedTemp p n ρ) ∧
        boundedTemp p n ρ 1 = 0 ∧
        0 ≤ deriv (deriv (boundedTemp p n ρ)) 0) ∧
      ((boundedEquilibrium p n ρ).support = Set.univ ∧
        (boundedAmbientEquilibrium p n ρ).support = boundedValSet p n \ finiteExpansionSet p ∧
        (∀ q : ℝ, 0 ≤ boundedAlpha p n ρ q) ∧
        ∀ q : ℝ,
          pointwiseDimSpectrum p n (boundedAmbientEquilibrium p n ρ) (boundedAlpha p n ρ q) =
            boundedTemp p n ρ q + q * boundedAlpha p n ρ q) ∧
      ∀ q : ℝ, Tendsto (fun r : ℝ ↦
        -Real.log (ballCoverPartitionFn p n (boundedAmbientEquilibrium p n ρ) q r) / Real.log r)
        (𝓝[>] 0) (𝓝 (boundedTemp p n ρ q)) := by
  obtain ⟨hθ0, hθ1, hpull⟩ := isOneSidedHolder_boundedPullback_of_isPadicHolder p hρ
  exact principal_pesin_weiss_bounded p hn hθ0 hθ1 hpull

end BallCoverScalingTheorem

/-! ### 3. Weiss Pointwise-Dimension and Kolmogorov–Sinai Entropy Formula -/

section WeissPointwiseDim
variable (p : ℕ) [hp : Fact p.Prime]

/-- `boundedEquilibrium p n ρ` is a probability measure on
`↥(boundedValSet p n \ finiteExpansionSet p)`. -/
theorem isProbabilityMeasure_boundedEquilibrium {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) :
    IsProbabilityMeasure (boundedEquilibrium p n ρ) := by
  obtain ⟨⟨hμ_prob, _, _⟩, _⟩ := boundedSymEquilibrium_spec p hn hθ0 hθ1 hρ
  refine ⟨?_⟩
  rw [boundedEquilibrium_def,
    Measure.map_apply (boundedSymMeasurableEquiv p n).measurable MeasurableSet.univ,
    Set.preimage_univ, @measure_univ _ _ _ hμ_prob]

/-- `boundedEquilibrium p n ρ` is invariant under `schneiderBoundedRestrict p n`. -/
theorem measurePreserving_boundedEquilibrium {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) :
    MeasurePreserving (schneiderBoundedRestrict p n)
      (boundedEquilibrium p n ρ) (boundedEquilibrium p n ρ) := by
  obtain ⟨⟨_, hμ_mp, _⟩, _⟩ := boundedSymEquilibrium_spec p hn hθ0 hθ1 hρ
  have hmeas_T := (continuous_schneiderBoundedRestrict p n).measurable
  refine ⟨hmeas_T, ?_⟩
  rw [boundedEquilibrium_def,
    Measure.map_map hmeas_T (boundedSymMeasurableEquiv p n).measurable]
  have hcoe (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) :
      boundedSymMeasurableEquiv p n ω = boundedSymHomeomorph p n ω := by simp
  have hcomp : schneiderBoundedRestrict p n ∘ boundedSymMeasurableEquiv p n =
      boundedSymMeasurableEquiv p n ∘ oneSidedMarkovShift (FullRel (BoundedSymbol p n)) := by
    ext ω
    rw [Function.comp_apply, Function.comp_apply, hcoe, hcoe, boundedSymHomeomorph_shift]
  rw [hcomp,
    ← Measure.map_map (boundedSymMeasurableEquiv p n).measurable
      (measurable_oneSidedMarkovShift _),
    hμ_mp.map_eq]

/-- Conjugacy equality of Kolmogorov–Sinai entropies between the symbolic equilibrium state and
`boundedEquilibrium p n ρ`. -/
theorem kolmogorovSinaiEntropy_boundedEquilibrium {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) :
    kolmogorovSinaiEntropy (schneiderBoundedRestrict p n) (boundedEquilibrium p n ρ) =
      kolmogorovSinaiEntropy (oneSidedMarkovShift (FullRel (BoundedSymbol p n)))
        (boundedSymEquilibrium p n (boundedPullback p n ρ)) := by
  obtain ⟨⟨_, hμ_mp, _⟩, _⟩ := boundedSymEquilibrium_spec p hn hθ0 hθ1 hρ
  have hν_mp := measurePreserving_boundedEquilibrium p hn hθ0 hθ1 hρ
  have he_mp : MeasurePreserving (boundedSymMeasurableEquiv p n)
      (boundedSymEquilibrium p n (boundedPullback p n ρ)) (boundedEquilibrium p n ρ) :=
    ⟨(boundedSymMeasurableEquiv p n).measurable, (boundedEquilibrium_def p n ρ).symm⟩
  have hcoe (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) :
      boundedSymMeasurableEquiv p n ω = boundedSymHomeomorph p n ω := by simp
  exact (hμ_mp.kolmogorovSinaiEntropy_congr_equiv hν_mp he_mp fun ω ↦ by
    rw [hcoe, hcoe, boundedSymHomeomorph_shift]).symm

/-- Variational equilibrium identity on $(T_{p,n}, p\mathbb{Z}_{p,n} \setminus F)$:
$P_n(\rho) = h_{\nu_\rho}(T_{p,n}) + \int \rho\,d\nu_\rho$. -/
theorem boundedPressure_eq_entropy_add_integral {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) :
    boundedPressure p n ρ =
      (kolmogorovSinaiEntropy (schneiderBoundedRestrict p n) (boundedEquilibrium p n ρ)).toReal +
        ∫ x, ρ (boundedIncl p n x) ∂boundedEquilibrium p n ρ := by
  obtain ⟨⟨_, _, hμ_fe⟩, _⟩ := boundedSymEquilibrium_spec p hn hθ0 hθ1 hρ
  rw [boundedPressure_def, ← hμ_fe, measureFreeEnergy_def,
    kolmogorovSinaiEntropy_boundedEquilibrium p hn hθ0 hθ1 hρ,
    boundedEquilibrium_def, integral_map_equiv]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by simp [boundedPullback_apply])

private lemma iterate_boundedSymHomeomorph_shift (n k : ℕ)
    (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) :
    (schneiderBoundedRestrict p n)^[k] (boundedSymHomeomorph p n ω) =
      boundedSymHomeomorph p n ((oneSidedMarkovShift (FullRel (BoundedSymbol p n)))^[k] ω) :=
  ((semiconj_boundedSymHomeomorph p n).iterate_right k ω).symm

/-- **Weiss almost-everywhere pointwise dimension formula** on
`↥(boundedValSet p n \ finiteExpansionSet p)`: for $\nu_\rho$-almost every $x$, the Lyapunov
exponent $\lambda_p(x) > 0$ and Birkhoff average of $\rho$ exist, and
$d_{\nu_\rho}(x) = \frac{P_n(\rho) - \lim_{m \to \infty} \frac{1}{m} \sum_{j=0}^{m-1} \rho(T_p^j x)}
{\lambda_p(x)} = \frac{h_{\nu_\rho}(T_{p,n}) + \int \rho\,d\nu_\rho -
\lim_{m \to \infty} \frac{1}{m} \sum_{j=0}^{m-1} \rho(T_p^j x)}{\lambda_p(x)}$. -/
theorem ae_weiss_pointwiseDim_boundedEquilibrium {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) :
    ∀ᵐ x ∂boundedEquilibrium p n ρ,
      HasLyapunovExp p x.1 (∫ y, Real.log (geomPotential p y.1) ∂boundedEquilibrium p n ρ) ∧
      0 < lyapunovExp p x.1 ∧
      Tendsto (fun m : ℕ ↦
        birkhoffAverage ℝ (schneiderBoundedRestrict p n) (ρ ∘ boundedIncl p n) m x)
        atTop (𝓝 (∫ y, ρ (boundedIncl p n y) ∂boundedEquilibrium p n ρ)) ∧
      HasPointwiseDim (boundedAmbientEquilibrium p n ρ) x.1
        ((boundedPressure p n ρ -
            limUnder atTop (fun m : ℕ ↦
              birkhoffAverage ℝ (schneiderBoundedRestrict p n) (ρ ∘ boundedIncl p n) m x)) /
          lyapunovExp p x.1) ∧
      ((boundedPressure p n ρ -
          limUnder atTop (fun m : ℕ ↦
            birkhoffAverage ℝ (schneiderBoundedRestrict p n) (ρ ∘ boundedIncl p n) m x)) /
        lyapunovExp p x.1) =
        (((kolmogorovSinaiEntropy (schneiderBoundedRestrict p n)
              (boundedEquilibrium p n ρ)).toReal +
            (∫ y, ρ (boundedIncl p n y) ∂boundedEquilibrium p n ρ) -
            limUnder atTop (fun m : ℕ ↦
              birkhoffAverage ℝ (schneiderBoundedRestrict p n) (ρ ∘ boundedIncl p n) m x)) /
          lyapunovExp p x.1) := by
  have : Nonempty (BoundedSymbol p n) := nonempty_boundedSymbol p hn
  obtain ⟨⟨hμ_prob, hμ_mp, hμ_fe⟩, _⟩ := boundedSymEquilibrium_spec p hn hθ0 hθ1 hρ
  set μ := boundedSymEquilibrium p n (boundedPullback p n ρ)
  let ν_ρ := boundedEquilibrium p n ρ
  set σ := oneSidedMarkovShift (FullRel (BoundedSymbol p n))
  have herg : Ergodic σ μ := ergodic_of_equilibrium_fullRel hθ0 hθ1 hρ hμ_mp hμ_fe
  have hL_int : Integrable (boundedLogPsi p n) μ :=
    (isOneSidedHolder_boundedLogPsi p n hθ0).integrable hθ1 μ
  have hζ_int : Integrable (boundedPullback p n ρ) μ := hρ.integrable hθ1 μ
  have hint_L : (∫ y, Real.log (geomPotential p y.1) ∂ν_ρ) = ∫ ω, boundedLogPsi p n ω ∂μ := by
    dsimp only [ν_ρ]
    rw [boundedEquilibrium_def, integral_map_equiv]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by simp)
  have hint_ρ : (∫ y, ρ (boundedIncl p n y) ∂ν_ρ) = ∫ ω, boundedPullback p n ρ ω ∂μ := by
    dsimp only [ν_ρ]
    rw [boundedEquilibrium_def, integral_map_equiv]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by simp [boundedPullback_apply])
  let P (x : ↥(boundedValSet p n \ finiteExpansionSet p)) : Prop :=
    HasLyapunovExp p x.1 (∫ y, Real.log (geomPotential p y.1) ∂ν_ρ) ∧
    0 < lyapunovExp p x.1 ∧
    Tendsto (fun m : ℕ ↦
      birkhoffAverage ℝ (schneiderBoundedRestrict p n) (ρ ∘ boundedIncl p n) m x)
      atTop (𝓝 (∫ y, ρ (boundedIncl p n y) ∂ν_ρ)) ∧
    HasPointwiseDim (boundedAmbientEquilibrium p n ρ) x.1
      ((boundedPressure p n ρ -
          limUnder atTop (fun m : ℕ ↦
            birkhoffAverage ℝ (schneiderBoundedRestrict p n) (ρ ∘ boundedIncl p n) m x)) /
        lyapunovExp p x.1) ∧
    ((boundedPressure p n ρ -
        limUnder atTop (fun m : ℕ ↦
          birkhoffAverage ℝ (schneiderBoundedRestrict p n) (ρ ∘ boundedIncl p n) m x)) /
      lyapunovExp p x.1) =
      (((kolmogorovSinaiEntropy (schneiderBoundedRestrict p n) ν_ρ).toReal +
          (∫ y, ρ (boundedIncl p n y) ∂ν_ρ) -
          limUnder atTop (fun m : ℕ ↦
            birkhoffAverage ℝ (schneiderBoundedRestrict p n) (ρ ∘ boundedIncl p n) m x)) /
        lyapunovExp p x.1)
  have hae_ω : ∀ᵐ ω ∂μ, P (boundedSymHomeomorph p n ω) := by
    filter_upwards [herg.ae_tendsto_birkhoffAverage_integral hL_int,
      herg.ae_tendsto_birkhoffAverage_integral hζ_int] with ω ht_L ht_ζ
    set x := boundedSymHomeomorph p n ω
    have hbirk_L (m : ℕ) : birkhoffAverage ℝ (schneiderMap p)
        (fun z ↦ Real.log (geomPotential p z)) m x.1 =
          birkhoffAverage ℝ σ (boundedLogPsi p n) m ω := by
      simp only [birkhoffAverage, birkhoffSum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← coe_iterate_schneiderBoundedRestrict, iterate_boundedSymHomeomorph_shift p n k ω,
        boundedLogPsi_def, boundedPullback_apply, boundedSymHomeomorph_apply, coe_boundedIncl]
    have hbirk_ρ (m : ℕ) :
        birkhoffAverage ℝ (schneiderBoundedRestrict p n) (ρ ∘ boundedIncl p n) m x =
          birkhoffAverage ℝ σ (boundedPullback p n ρ) m ω := by
      simp only [birkhoffAverage, birkhoffSum, Function.comp_apply]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [iterate_boundedSymHomeomorph_shift p n k ω, boundedPullback_apply,
        boundedSymHomeomorph_apply]
    have hLyap : HasLyapunovExp p x.1 (∫ y, Real.log (geomPotential p y.1) ∂ν_ρ) := by
      rw [hasLyapunovExp_def, hint_L]
      exact ht_L.congr fun m ↦ (hbirk_L m).symm
    have hLyap_eq : lyapunovExp p x.1 = ∫ ω', boundedLogPsi p n ω' ∂μ :=
      hLyap.lyapunovExp_eq.trans hint_L
    have hLyap_pos : 0 < lyapunovExp p x.1 :=
      (Real.log_pos (Nat.one_lt_cast.mpr hp.out.one_lt)).trans_le
        (hLyap.lyapunovExp_eq ▸ hLyap.log_le x.2.2)
    have ht_ρ_x : Tendsto (fun m : ℕ ↦
        birkhoffAverage ℝ (schneiderBoundedRestrict p n) (ρ ∘ boundedIncl p n) m x)
        atTop (𝓝 (∫ y, ρ (boundedIncl p n y) ∂ν_ρ)) := by
      rw [hint_ρ]; exact ht_ζ.congr fun m ↦ (hbirk_ρ m).symm
    have hlim_ρ : limUnder atTop (fun m : ℕ ↦
        birkhoffAverage ℝ (schneiderBoundedRestrict p n) (ρ ∘ boundedIncl p n) m x) =
        ∫ ω', boundedPullback p n ρ ω' ∂μ :=
      ht_ρ_x.limUnder_eq.trans hint_ρ
    have hdim : HasPointwiseDim (boundedAmbientEquilibrium p n ρ) x.1
        ((boundedPressure p n ρ -
            limUnder atTop (fun m : ℕ ↦
              birkhoffAverage ℝ (schneiderBoundedRestrict p n) (ρ ∘ boundedIncl p n) m x)) /
          lyapunovExp p x.1) := by
      rw [← mem_symbolicRatioLevelSet_iff_hasPointwiseDim p hn hθ0 hθ1 hρ ω,
        mem_symbolicRatioLevelSet_iff, hlim_ρ, hLyap_eq]
      refine ((tendsto_const_nhds.sub ht_ζ).div ht_L (hLyap_eq ▸ hLyap_pos.ne')).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hminv_ne : ((m : ℝ))⁻¹ ≠ 0 := inv_ne_zero hm_ne
      have hnorm_sum : -birkhoffSum σ (boundedNormPotential p n ρ) m ω =
          (m : ℝ) * boundedPressure p n ρ - birkhoffSum σ (boundedPullback p n ρ) m ω := by
        simp only [birkhoffSum, boundedNormPotential_apply, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      dsimp only [birkhoffAverage, smul_eq_mul]
      rw [hnorm_sum, ← mul_div_mul_left (_ - _) _ hminv_ne, mul_sub]
      simp only [Pi.div_apply, ← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]; rfl
    exact ⟨hLyap, hLyap_pos, ht_ρ_x, hdim,
      by dsimp only [ν_ρ]; rw [boundedPressure_eq_entropy_add_integral p hn hθ0 hθ1 hρ]⟩
  change ∀ᵐ x ∂ν_ρ, P x
  rw [ae_iff]; dsimp only [ν_ρ]; rw [boundedEquilibrium_def, MeasurableEquiv.map_apply]
  refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae_ω)
  have hx_eq : boundedSymMeasurableEquiv p n ω = boundedSymHomeomorph p n ω := by simp
  simpa only [Set.mem_preimage, Set.mem_ofPred_eq, hx_eq] using hω

/-- Ambient version of `ae_weiss_pointwiseDim_boundedEquilibrium` for
`boundedAmbientEquilibrium p n ρ`-almost every $z \in p\mathbb{Z}_p$. -/
theorem ae_weiss_pointwiseDim_boundedAmbientEquilibrium {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) :
    ∀ᵐ z ∂boundedAmbientEquilibrium p n ρ,
      ∃ hz : z ∈ boundedValSet p n \ finiteExpansionSet p,
        HasLyapunovExp p z (∫ y, Real.log (geomPotential p y.1) ∂boundedEquilibrium p n ρ) ∧
        0 < lyapunovExp p z ∧
        HasPointwiseDim (boundedAmbientEquilibrium p n ρ) z
          (((kolmogorovSinaiEntropy (schneiderBoundedRestrict p n)
                (boundedEquilibrium p n ρ)).toReal +
              (∫ y, ρ (boundedIncl p n y) ∂boundedEquilibrium p n ρ) -
              limUnder atTop (fun m : ℕ ↦
                birkhoffAverage ℝ (schneiderBoundedRestrict p n) (ρ ∘ boundedIncl p n) m
                  ⟨z, hz⟩)) /
            lyapunovExp p z) := by
  have hae := ae_weiss_pointwiseDim_boundedEquilibrium p hn hθ0 hθ1 hρ
  obtain ⟨s, hs_sub, hs_meas, hs_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hae)
  let t : Set ↥(IsLocalRing.maximalIdeal ℤ_[p]) :=
    (boundedValSet p n \ finiteExpansionSet p)ᶜ ∪ Subtype.val '' s
  have ht_meas : MeasurableSet t :=
    (isClosed_boundedValSet_sdiff p n).measurableSet.compl.union
      ((MeasurableEmbedding.subtype_coe
        (isClosed_boundedValSet_sdiff p n).measurableSet).measurableSet_image.mpr hs_meas)
  have ht_zero : boundedAmbientEquilibrium p n ρ t = 0 := by
    rw [boundedAmbientEquilibrium_def, Measure.map_apply measurable_subtype_coe ht_meas]
    have hpre : (Subtype.val : ↥(boundedValSet p n \ finiteExpansionSet p) → _) ⁻¹' t = s := by
      ext x
      simp only [t, Set.mem_preimage, Set.mem_union, Set.mem_compl_iff, x.2, not_true_eq_false,
        false_or, Set.mem_image, Subtype.coe_inj, exists_eq_right]
    rwa [hpre]
  refine ae_iff.mpr (measure_mono_null (fun z hz ↦ ?_) ht_zero)
  by_cases hmem : z ∈ boundedValSet p n \ finiteExpansionSet p
  · refine Or.inr ⟨⟨z, hmem⟩, hs_sub fun hgood ↦ hz ?_, rfl⟩
    obtain ⟨h1, h2, _, h4, h5⟩ := hgood
    exact ⟨hmem, h1, h2, h5 ▸ h4⟩
  · exact Or.inl hmem

/-- Specialization of `ae_weiss_pointwiseDim_boundedEquilibrium` to any $p$-adic $\beta$-Hölder
potential `IsPadicHolder p β ρ` on $p\mathbb{Z}_p \setminus F$. -/
theorem ae_weiss_pointwiseDim_boundedEquilibrium_of_padicHolder {n : ℕ} (hn : 1 ≤ n)
    {β : ℝ} {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ} (hρ : IsPadicHolder p β ρ) :
    ∀ᵐ x ∂boundedEquilibrium p n ρ,
      HasLyapunovExp p x.1 (∫ y, Real.log (geomPotential p y.1) ∂boundedEquilibrium p n ρ) ∧
      0 < lyapunovExp p x.1 ∧
      Tendsto (fun m : ℕ ↦
        birkhoffAverage ℝ (schneiderBoundedRestrict p n) (ρ ∘ boundedIncl p n) m x)
        atTop (𝓝 (∫ y, ρ (boundedIncl p n y) ∂boundedEquilibrium p n ρ)) ∧
      HasPointwiseDim (boundedAmbientEquilibrium p n ρ) x.1
        ((boundedPressure p n ρ -
            limUnder atTop (fun m : ℕ ↦
              birkhoffAverage ℝ (schneiderBoundedRestrict p n) (ρ ∘ boundedIncl p n) m x)) /
          lyapunovExp p x.1) ∧
      ((boundedPressure p n ρ -
          limUnder atTop (fun m : ℕ ↦
            birkhoffAverage ℝ (schneiderBoundedRestrict p n) (ρ ∘ boundedIncl p n) m x)) /
        lyapunovExp p x.1) =
        (((kolmogorovSinaiEntropy (schneiderBoundedRestrict p n)
              (boundedEquilibrium p n ρ)).toReal +
            (∫ y, ρ (boundedIncl p n y) ∂boundedEquilibrium p n ρ) -
            limUnder atTop (fun m : ℕ ↦
              birkhoffAverage ℝ (schneiderBoundedRestrict p n) (ρ ∘ boundedIncl p n) m x)) /
          lyapunovExp p x.1) := by
  obtain ⟨hθ0, hθ1, hpull⟩ := isOneSidedHolder_boundedPullback_of_isPadicHolder p hρ
  exact ae_weiss_pointwiseDim_boundedEquilibrium p hn hθ0 hθ1 hpull

end WeissPointwiseDim

end Papers.arxiv_2601_05915
