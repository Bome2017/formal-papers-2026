module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Zwierzyński, "Singularities of the
   Wigner Caustic and the Centre Symmetry Set of Frontal Curves in the Euclidean Plane",
   arXiv:2609.14653, https://arxiv.org/abs/2609.14653. Original paper copyright (c) 2026
   Michał Zwierzyński, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.BorelLemma
public import PaperLib.Geometry.WaveFront.CuspFiveFour
public import PaperLib.Geometry.WaveFront.FiveFourC1
public import Papers.arxiv_2609_14653.CSSEnvelope
public import Papers.arxiv_2609_14653.Defs
public import Papers.arxiv_2609_14653.FrontalCuspCriteria
public import Papers.arxiv_2609_14653.LegendreCuspCriteria
public import Papers.arxiv_2609_14653.ProjectiveCSS

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Singularity Classifications and Cuspidal Curvatures of the Wigner Caustic and CSS

Complete local singularity classification and cuspidal curvature formulas for the Wigner caustic
and the finite centre symmetry set (CSS) of an angularly regular parallel pair of cooriented
planar frontals, proved under standard Lean axioms.

## Main declarations
- `wignerFiveFourInvariant`, `wignerFiveFourInvariant_apply`,
  `universalFiveFourInvariant_half_radiusDiff`: the Wigner $5/4$-invariant $Q_{E_{1/2}}$ and its
  quadratic relation to `universalFiveFourInvariant`.
- `HasCommonAnglePairAt.wignerCaustic_isFrontAt_of_contDiffAt`,
  `HasCommonAnglePairAt.wignerCaustic_isFrontAt_eventually`,
  `HasCommonAnglePairAt.wignerCaustic_isRegularCurveAt_iff`,
  `HasCommonAnglePairAt.wignerCaustic_isCusp32At_iff`,
  `HasCommonAnglePairAt.wignerCaustic_isCusp32At_iff_vanishingOrder`,
  `HasCommonAnglePairAt.wignerCaustic_isCusp43At_iff`,
  `HasCommonAnglePairAt.wignerCaustic_isCusp43At_iff_vanishingOrder`,
  `HasCommonAnglePairAt.wignerCaustic_isCusp54C1At_iff`,
  `HasCommonAnglePairAt.wignerCaustic_isCusp54C1At_iff_vanishingOrder`,
  `HasCommonAnglePairAt.wignerCaustic_isCusp54_smooth_iff`,
  `HasCommonAnglePairAt.wignerCaustic_cuspidalCurvature_of_isCusp32At`: front property,
  singularity classification up to smooth $(4, 5)$-cusps, and cuspidal curvature of the Wigner
  caustic.
- `cssFiveFourInvariant`, `cssFiveFourInvariant_apply`,
  `HasCommonAnglePairAt.cssCurve_isRegularCurveAt_iff`,
  `HasCommonAnglePairAt.cssCurve_isCusp32At_iff`,
  `HasCommonAnglePairAt.cssCurve_isCusp32At_iff_vanishingOrder`,
  `HasCommonAnglePairAt.cssCurve_isCusp43At_iff`,
  `HasCommonAnglePairAt.cssCurve_isCusp43At_iff_vanishingOrder`,
  `HasCommonAnglePairAt.cssCurve_isCusp54C1At_iff`,
  `HasCommonAnglePairAt.cssCurve_isCusp54C1At_iff_vanishingOrder`,
  `HasCommonAnglePairAt.cssCurve_isCusp54_smooth_iff`,
  `HasCommonAnglePairAt.cssCurve_singular_iff_deriv_div_eq_zero`,
  `HasCommonAnglePairAt.cssCurve_singular_iff_deriv_inv_div_eq_zero`,
  `HasCommonAnglePairAt.cssCurve_cuspidalCurvature_of_isCusp32At`: singularity classification,
  projective radius-ratio critical-point characterizations, and cuspidal curvature of the CSS.

## Source correspondence
- `Z_WC_CSS_for_frontals.tex` (`arXiv:2609.14653`):
  `\label{thm:Wigner-difference}`,
  and `\label{prop:CSS-cuspidal-curvature}`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2609_14653

open Filter Topology
open scoped ContDiff

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Local Calculus and Vanishing-Order Helpers -/

private lemma iteratedDeriv_const_mul_apply (c : ℝ) (f : ℝ → ℝ) (k : ℕ) (u : ℝ) :
    iteratedDeriv k (fun t ↦ c * f t) u = c * iteratedDeriv k f u := by
  simp [← smul_eq_mul, iteratedDeriv_fun_const_smul_field]

private lemma hasVanishingOrderAt_const_mul_iff {c : ℝ} (hc : c ≠ 0) (f : ℝ → ℝ) (u₀ : ℝ)
    (m : ℕ) :
    ContDiff.HasVanishingOrderAt (fun t ↦ c * f t) u₀ m ↔
      ContDiff.HasVanishingOrderAt f u₀ m := by
  simp only [ContDiff.hasVanishingOrderAt_iff, iteratedDeriv_const_mul_apply, ne_eq, mul_eq_zero,
    hc, false_or]

private lemma hasVanishingOrderAt_one_iff (f : ℝ → ℝ) (u₀ : ℝ) :
    ContDiff.HasVanishingOrderAt f u₀ 1 ↔ f u₀ = 0 ∧ deriv f u₀ ≠ 0 := by
  rw [ContDiff.hasVanishingOrderAt_iff, iteratedDeriv_one]
  constructor
  · rintro ⟨hvan, h1⟩
    exact ⟨by simpa [iteratedDeriv_zero] using hvan 0 Nat.zero_lt_one, h1⟩
  · rintro ⟨h0, h1⟩
    refine ⟨fun k hk ↦ ?_, h1⟩
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    simpa [iteratedDeriv_zero] using h0

private lemma hasVanishingOrderAt_two_iff (f : ℝ → ℝ) (u₀ : ℝ) :
    ContDiff.HasVanishingOrderAt f u₀ 2 ↔
      f u₀ = 0 ∧ deriv f u₀ = 0 ∧ iteratedDeriv 2 f u₀ ≠ 0 := by
  rw [ContDiff.hasVanishingOrderAt_iff]
  constructor
  · rintro ⟨hvan, h2⟩
    exact ⟨by simpa [iteratedDeriv_zero] using hvan 0 (by decide),
      by simpa [iteratedDeriv_one] using hvan 1 (by decide), h2⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun k hk ↦ ?_, h2⟩
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simpa [iteratedDeriv_zero] using h0
    · simpa [iteratedDeriv_one] using h1

private lemma hasVanishingOrderAt_three_iff (f : ℝ → ℝ) (u₀ : ℝ) :
    ContDiff.HasVanishingOrderAt f u₀ 3 ↔
      f u₀ = 0 ∧ deriv f u₀ = 0 ∧ iteratedDeriv 2 f u₀ = 0 ∧ iteratedDeriv 3 f u₀ ≠ 0 := by
  rw [ContDiff.hasVanishingOrderAt_iff]
  constructor
  · rintro ⟨hvan, h3⟩
    exact ⟨by simpa [iteratedDeriv_zero] using hvan 0 (by decide),
      by simpa [iteratedDeriv_one] using hvan 1 (by decide),
      hvan 2 (by decide), h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨fun k hk ↦ ?_, h3⟩
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · simpa [iteratedDeriv_zero] using h0
    · simpa [iteratedDeriv_one] using h1
    · exact h2

/-! ### Wigner Caustic $5/4$-Invariant and Classification -/

/-- Smooth $(4, 5)$-cusp invariant $Q_{E_{1/2}}$ of the Wigner caustic expressed in terms of
derivatives of the radius difference $\Delta_\rho = \rho_+ - \rho_-$ at `0`. -/
noncomputable def wignerFiveFourInvariant (ρp ρm : ℝ → ℝ) : ℝ :=
  35 * iteratedDeriv 4 (radiusDiff ρp ρm) 0 ^ 2 -
    48 * iteratedDeriv 3 (radiusDiff ρp ρm) 0 * iteratedDeriv 5 (radiusDiff ρp ρm) 0 +
    2400 * iteratedDeriv 3 (radiusDiff ρp ρm) 0 ^ 2

/-- Evaluation of `wignerFiveFourInvariant`. -/
theorem wignerFiveFourInvariant_apply (ρp ρm : ℝ → ℝ) :
    wignerFiveFourInvariant ρp ρm =
      35 * iteratedDeriv 4 (radiusDiff ρp ρm) 0 ^ 2 -
        48 * iteratedDeriv 3 (radiusDiff ρp ρm) 0 * iteratedDeriv 5 (radiusDiff ρp ρm) 0 +
        2400 * iteratedDeriv 3 (radiusDiff ρp ρm) 0 ^ 2 := by
  rfl

/-- Homogeneity identity relating the universal angular $(4, 5)$-invariant of
`(1 / 2) * Δ_ρ` to `wignerFiveFourInvariant ρp ρm`. -/
theorem universalFiveFourInvariant_half_radiusDiff (ρp ρm : ℝ → ℝ) :
    universalFiveFourInvariant (fun u ↦ (1 / 2 : ℝ) * radiusDiff ρp ρm u) =
      wignerFiveFourInvariant ρp ρm / 4 := by
  rw [universalFiveFourInvariant_const_mul, universalFiveFourInvariant_apply,
    wignerFiveFourInvariant_apply]
  ring

/-- Near `0`, the Wigner caustic of an angularly regular parallel pair is a front at every point
where both branches are smooth, including at every singular point. -/
theorem HasCommonAnglePairAt.wignerCaustic_isFrontAt_of_contDiffAt
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) :
    ∀ᶠ u in 𝓝 0, ContDiffAt ℝ ∞ γp u → ContDiffAt ℝ ∞ γm u →
      IsFrontAt (wignerCaustic γp γm) (unitNormal ∘ fun s ↦ s + θ₀) u := by
  have hd := (hasAngularParamAt_iff.mp hpair.wignerCaustic_hasAngularParamAt).2.2
  filter_upwards [hd.eventually_nhds] with u hu hγp hγm
  rw [isFrontAt_iff]
  refine ⟨?_, Or.inr ?_⟩
  · rw [isCoorientedFrontalAt_iff]
    refine ⟨by rw [wignerCaustic_def]; exact (hγp.add hγm).const_smul ((1 : ℝ) / 2),
      contDiff_unitNormal.contDiffAt.comp u (contDiffAt_id.add contDiffAt_const), ?_⟩
    filter_upwards [hu] with s hs
    exact ⟨norm_unitNormal (s + θ₀), by simp [hs, inner_smul_left]⟩
  · have hθd : DifferentiableAt ℝ (fun s : ℝ ↦ s + θ₀) u := differentiableAt_id.add_const θ₀
    have hdθ : deriv (fun s : ℝ ↦ s + θ₀) u = 1 := ((hasDerivAt_id u).add_const θ₀).deriv
    have hdn : deriv (unitNormal ∘ fun s ↦ s + θ₀) u = -unitTangent (u + θ₀) := by
      change deriv (fun s ↦ unitNormal (s + θ₀)) u = _
      rw [deriv_unitNormal_comp hθd, hdθ, neg_smul, one_smul]
    rw [hdn]
    exact neg_ne_zero.mpr (unitTangent_ne_zero (u + θ₀))

/-- For an angularly regular parallel pair whose branches are smooth on a neighborhood of `0`,
the Wigner caustic is a front at every point near `0`, including at every singular point. -/
theorem HasCommonAnglePairAt.wignerCaustic_isFrontAt_eventually
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (hγp : ∀ᶠ u in 𝓝 0, ContDiffAt ℝ ∞ γp u)
    (hγm : ∀ᶠ u in 𝓝 0, ContDiffAt ℝ ∞ γm u) :
    ∀ᶠ u in 𝓝 0, IsFrontAt (wignerCaustic γp γm) (unitNormal ∘ fun s ↦ s + θ₀) u := by
  filter_upwards [hpair.wignerCaustic_isFrontAt_of_contDiffAt, hγp, hγm] with u hu hp hm
  exact hu hp hm

/-- Regular-point criterion for the Wigner caustic: `E_{1/2}` is regular at `0` iff
`Δ_ρ(0) ≠ 0`. -/
theorem HasCommonAnglePairAt.wignerCaustic_isRegularCurveAt_iff
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) :
    WaveFront.IsRegularCurveAt (wignerCaustic γp γm) 0 ↔ radiusDiff ρp ρm 0 ≠ 0 := by
  rw [hpair.wignerCaustic_hasAngularParamAt.isRegularCurveAt_iff]
  simp [mul_eq_zero]

/-- Ordinary `3/2`-cusp criterion for the Wigner caustic: `E_{1/2}` is a `3/2`-cusp at `0` iff
`Δ_ρ(0) = 0` and `Δ_ρ'(0) ≠ 0`. -/
theorem HasCommonAnglePairAt.wignerCaustic_isCusp32At_iff
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) :
    WaveFront.IsCusp32At (wignerCaustic γp γm) 0 ↔
      radiusDiff ρp ρm 0 = 0 ∧ deriv (radiusDiff ρp ρm) 0 ≠ 0 := by
  rw [hpair.wignerCaustic_hasAngularParamAt.isCusp32At_iff, deriv_const_mul_field]
  simp [mul_eq_zero]

/-- Vanishing-order characterization of a `3/2`-cusp of the Wigner caustic: `E_{1/2}` has a
`3/2`-cusp at `0` iff `Δ_ρ` vanishes to exact order `1` at `0`. -/
theorem HasCommonAnglePairAt.wignerCaustic_isCusp32At_iff_vanishingOrder
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) :
    WaveFront.IsCusp32At (wignerCaustic γp γm) 0 ↔
      ContDiff.HasVanishingOrderAt (radiusDiff ρp ρm) 0 1 := by
  rw [hpair.wignerCaustic_hasAngularParamAt.isCusp32At_iff_vanishingOrder,
    hasVanishingOrderAt_const_mul_iff (by norm_num)]

/-- `4/3`-cusp criterion for the Wigner caustic: `E_{1/2}` is a `4/3`-cusp at `0` iff
`Δ_ρ(0) = Δ_ρ'(0) = 0` and `Δ_ρ''(0) ≠ 0`. -/
theorem HasCommonAnglePairAt.wignerCaustic_isCusp43At_iff
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) :
    WaveFront.IsCusp43At (wignerCaustic γp γm) 0 ↔
      radiusDiff ρp ρm 0 = 0 ∧ deriv (radiusDiff ρp ρm) 0 = 0 ∧
        iteratedDeriv 2 (radiusDiff ρp ρm) 0 ≠ 0 := by
  rw [hpair.wignerCaustic_hasAngularParamAt.isCusp43At_iff, deriv_const_mul_field,
    iteratedDeriv_const_mul_apply]
  simp [mul_eq_zero]

/-- Vanishing-order characterization of a `4/3`-cusp of the Wigner caustic: `E_{1/2}` has a
`4/3`-cusp at `0` iff `Δ_ρ` vanishes to exact order `2` at `0`. -/
theorem HasCommonAnglePairAt.wignerCaustic_isCusp43At_iff_vanishingOrder
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) :
    WaveFront.IsCusp43At (wignerCaustic γp γm) 0 ↔
      ContDiff.HasVanishingOrderAt (radiusDiff ρp ρm) 0 2 := by
  rw [hpair.wignerCaustic_hasAngularParamAt.isCusp43At_iff_vanishingOrder,
    hasVanishingOrderAt_const_mul_iff (by norm_num)]

/-- $C^1$ $(4, 5)$-cusp criterion for the Wigner caustic: `E_{1/2}` is $C^1$-equivalent to a
$5/4$-cusp at `0` iff `Δ_ρ(0) = Δ_ρ'(0) = Δ_ρ''(0) = 0` and `Δ_ρ'''(0) ≠ 0`. -/
theorem HasCommonAnglePairAt.wignerCaustic_isCusp54C1At_iff
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) :
    WaveFront.IsCusp54C1At (wignerCaustic γp γm) 0 ↔
      radiusDiff ρp ρm 0 = 0 ∧ deriv (radiusDiff ρp ρm) 0 = 0 ∧
        iteratedDeriv 2 (radiusDiff ρp ρm) 0 = 0 ∧
        iteratedDeriv 3 (radiusDiff ρp ρm) 0 ≠ 0 := by
  rw [hpair.wignerCaustic_hasAngularParamAt.isCusp54C1At_iff, deriv_const_mul_field,
    iteratedDeriv_const_mul_apply, iteratedDeriv_const_mul_apply]
  simp [mul_eq_zero]

/-- Vanishing-order characterization of a $C^1$ $(4, 5)$-cusp of the Wigner caustic: `E_{1/2}`
is $C^1$-equivalent to a $5/4$-cusp at `0` iff `Δ_ρ` vanishes to exact order `3` at `0`. -/
theorem HasCommonAnglePairAt.wignerCaustic_isCusp54C1At_iff_vanishingOrder
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀) :
    WaveFront.IsCusp54C1At (wignerCaustic γp γm) 0 ↔
      ContDiff.HasVanishingOrderAt (radiusDiff ρp ρm) 0 3 := by
  rw [hpair.wignerCaustic_hasAngularParamAt.isCusp54C1At_iff_vanishingOrder,
    hasVanishingOrderAt_const_mul_iff (by norm_num)]

/-- Smooth $(4, 5)$-cusp classification for the Wigner caustic: when `Δ_ρ` vanishes to exact
order `3` at `0`, `E_{1/2}` is a $5/4$-, $(5/4; +7)$-, or $(5/4; -7)$-cusp according as
`wignerFiveFourInvariant ρp ρm` is zero, positive, or negative. -/
theorem HasCommonAnglePairAt.wignerCaustic_isCusp54_smooth_iff
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (h0 : radiusDiff ρp ρm 0 = 0) (h1 : deriv (radiusDiff ρp ρm) 0 = 0)
    (h2 : iteratedDeriv 2 (radiusDiff ρp ρm) 0 = 0)
    (h3 : iteratedDeriv 3 (radiusDiff ρp ρm) 0 ≠ 0) :
    (WaveFront.IsCusp54At (wignerCaustic γp γm) 0 ↔ wignerFiveFourInvariant ρp ρm = 0) ∧
      (WaveFront.IsCusp54PlusAt (wignerCaustic γp γm) 0 ↔ 0 < wignerFiveFourInvariant ρp ρm) ∧
      (WaveFront.IsCusp54MinusAt (wignerCaustic γp γm) 0 ↔ wignerFiveFourInvariant ρp ρm < 0) := by
  have hang := hpair.wignerCaustic_hasAngularParamAt
  have hs0 : (1 / 2 : ℝ) * radiusDiff ρp ρm 0 = 0 := by rw [h0, mul_zero]
  have hs1 : deriv (fun u ↦ (1 / 2 : ℝ) * radiusDiff ρp ρm u) 0 = 0 := by
    rw [deriv_const_mul_field, h1, mul_zero]
  have hs2 : iteratedDeriv 2 (fun u ↦ (1 / 2 : ℝ) * radiusDiff ρp ρm u) 0 = 0 := by
    rw [iteratedDeriv_const_mul_apply, h2, mul_zero]
  have hs3 : iteratedDeriv 3 (fun u ↦ (1 / 2 : ℝ) * radiusDiff ρp ρm u) 0 ≠ 0 := by
    rw [iteratedDeriv_const_mul_apply]
    exact mul_ne_zero (by norm_num) h3
  rw [hang.isCusp54At_iff hs0 hs1 hs2 hs3, hang.isCusp54PlusAt_iff hs0 hs1 hs2 hs3,
    hang.isCusp54MinusAt_iff hs0 hs1 hs2 hs3, universalFiveFourInvariant_half_radiusDiff]
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

/-- Cuspidal curvature of the Wigner caustic at a `3/2`-cusp: if `E_{1/2}` has a `3/2`-cusp at
`0`, then `E_{1/2}` is of A-type with cuspidal curvature `2√2 / √|Δ_ρ'(0)|`. -/
theorem HasCommonAnglePairAt.wignerCaustic_cuspidalCurvature_of_isCusp32At
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (hcusp : WaveFront.IsCusp32At (wignerCaustic γp γm) 0) :
    IsATypeAt (wignerCaustic γp γm) 0 ∧
      cuspidalCurvature (wignerCaustic γp γm) 0 =
        2 * Real.sqrt 2 / Real.sqrt |deriv (radiusDiff ρp ρm) 0| := by
  obtain ⟨h0, h1⟩ := hpair.wignerCaustic_isCusp32At_iff.mp hcusp
  exact hpair.wignerCaustic_isATypeAt_and_cuspidalCurvature h0 h1

/-! ### Centre Symmetry Set $5/4$-Invariant and Classification -/

/-- Smooth $(4, 5)$-cusp invariant $Q_S$ of the centre symmetry set expressed in terms of the
chord-angle signed-speed jets $\sigma_j = (\mathcal{D}_\varphi^j \sigma)(0)$. -/
noncomputable def cssFiveFourInvariant (γp γm : ℝ → ℝ²) (ρp ρm : ℝ → ℝ) (θ₀ : ℝ) : ℝ :=
  35 * cssSigmaJet γp γm ρp ρm θ₀ 4 ^ 2 -
    48 * cssSigmaJet γp γm ρp ρm θ₀ 3 * cssSigmaJet γp γm ρp ρm θ₀ 5 +
    2400 * cssSigmaJet γp γm ρp ρm θ₀ 3 ^ 2

/-- Evaluation of `cssFiveFourInvariant`. -/
theorem cssFiveFourInvariant_apply (γp γm : ℝ → ℝ²) (ρp ρm : ℝ → ℝ) (θ₀ : ℝ) :
    cssFiveFourInvariant γp γm ρp ρm θ₀ =
      35 * cssSigmaJet γp γm ρp ρm θ₀ 4 ^ 2 -
        48 * cssSigmaJet γp γm ρp ρm θ₀ 3 * cssSigmaJet γp γm ρp ρm θ₀ 5 +
        2400 * cssSigmaJet γp γm ρp ρm θ₀ 3 ^ 2 := by
  rfl

private lemma hasVanishingOrderAt_cssSignedSpeed_comp_iff
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ} {τ : ℝ → ℝ} {m : ℕ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (htrans : IsTransverseChordAt γp γm θ₀ 0) (hsum : radiusSum ρp ρm 0 ≠ 0)
    (hτ0 : τ 0 = 0) (hτ_cd : ContDiffAt ℝ ∞ τ 0) (hτ' : deriv τ 0 ≠ 0) :
    ContDiff.HasVanishingOrderAt (cssSignedSpeed γp γm ρp ρm θ₀ ∘ τ) 0 m ↔
      ContDiff.HasVanishingOrderAt (radiusWronskian ρp ρm) 0 m := by
  have hσ_cd : ContDiffAt ℝ ∞ (cssSignedSpeed γp γm ρp ρm θ₀) (τ 0) := by
    rw [hτ0]
    exact hpair.contDiffAt_cssSignedSpeed htrans hsum
  rw [ContDiff.HasVanishingOrderAt.comp_diffeo hσ_cd hτ_cd hτ', hτ0,
    hpair.hasVanishingOrderAt_cssSignedSpeed_iff htrans hsum]

/-- Regular-point criterion for the finite centre symmetry set: under chord transversality and
`Σ_ρ(0) ≠ 0`, `S` is regular at `0` iff `J_ρ(0) ≠ 0`. -/
theorem HasCommonAnglePairAt.cssCurve_isRegularCurveAt_iff
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (htrans : IsTransverseChordAt γp γm θ₀ 0) (hsum : radiusSum ρp ρm 0 ≠ 0) :
    WaveFront.IsRegularCurveAt (cssCurve γp γm ρp ρm) 0 ↔ radiusWronskian ρp ρm 0 ≠ 0 := by
  obtain ⟨_, τ, _, hτ0, hτ_cd, _, hτ', hang, _⟩ :=
    hpair.exists_cssAngularParamAt htrans hsum
  have hord := hasVanishingOrderAt_cssSignedSpeed_comp_iff hpair htrans hsum hτ0 hτ_cd hτ' (m := 0)
  simp only [ContDiff.hasVanishingOrderAt_iff, iteratedDeriv_zero, Nat.not_lt_zero,
    IsEmpty.forall_iff, implies_true, true_and] at hord
  have hcomp : WaveFront.IsRegularCurveAt (cssCurve γp γm ρp ρm) 0 ↔
      WaveFront.IsRegularCurveAt (cssCurve γp γm ρp ρm ∘ τ) 0 := by
    simpa [hτ0] using (WaveFront.IsRegularCurveAt.comp_reparam (f := cssCurve γp γm ρp ρm)
      hτ_cd hτ').symm
  rw [hcomp, hang.isRegularCurveAt_iff]
  exact hord

/-- Vanishing-order characterization of a `3/2`-cusp of the finite centre symmetry set: under
chord transversality and `Σ_ρ(0) ≠ 0`, `S` has a `3/2`-cusp at `0` iff `J_ρ` vanishes to exact
order `1` at `0`. -/
theorem HasCommonAnglePairAt.cssCurve_isCusp32At_iff_vanishingOrder
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (htrans : IsTransverseChordAt γp γm θ₀ 0) (hsum : radiusSum ρp ρm 0 ≠ 0) :
    WaveFront.IsCusp32At (cssCurve γp γm ρp ρm) 0 ↔
      ContDiff.HasVanishingOrderAt (radiusWronskian ρp ρm) 0 1 := by
  obtain ⟨_, τ, _, hτ0, hτ_cd, _, hτ', hang, _⟩ :=
    hpair.exists_cssAngularParamAt htrans hsum
  have hcomp : WaveFront.IsCusp32At (cssCurve γp γm ρp ρm) 0 ↔
      WaveFront.IsCusp32At (cssCurve γp γm ρp ρm ∘ τ) 0 := by
    simpa [hτ0] using (WaveFront.IsCusp32At.comp_reparam (f := cssCurve γp γm ρp ρm)
      hτ_cd hτ').symm
  rw [hcomp, hang.isCusp32At_iff_vanishingOrder,
    hasVanishingOrderAt_cssSignedSpeed_comp_iff hpair htrans hsum hτ0 hτ_cd hτ']

/-- Ordinary `3/2`-cusp criterion for the finite centre symmetry set: under chord transversality
and `Σ_ρ(0) ≠ 0`, `S` is a `3/2`-cusp at `0` iff `J_ρ(0) = 0` and `J_ρ'(0) ≠ 0`. -/
theorem HasCommonAnglePairAt.cssCurve_isCusp32At_iff
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (htrans : IsTransverseChordAt γp γm θ₀ 0) (hsum : radiusSum ρp ρm 0 ≠ 0) :
    WaveFront.IsCusp32At (cssCurve γp γm ρp ρm) 0 ↔
      radiusWronskian ρp ρm 0 = 0 ∧ deriv (radiusWronskian ρp ρm) 0 ≠ 0 := by
  rw [hpair.cssCurve_isCusp32At_iff_vanishingOrder htrans hsum, hasVanishingOrderAt_one_iff]

/-- Vanishing-order characterization of a `4/3`-cusp of the finite centre symmetry set: under
chord transversality and `Σ_ρ(0) ≠ 0`, `S` has a `4/3`-cusp at `0` iff `J_ρ` vanishes to exact
order `2` at `0`. -/
theorem HasCommonAnglePairAt.cssCurve_isCusp43At_iff_vanishingOrder
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (htrans : IsTransverseChordAt γp γm θ₀ 0) (hsum : radiusSum ρp ρm 0 ≠ 0) :
    WaveFront.IsCusp43At (cssCurve γp γm ρp ρm) 0 ↔
      ContDiff.HasVanishingOrderAt (radiusWronskian ρp ρm) 0 2 := by
  obtain ⟨_, τ, _, hτ0, hτ_cd, _, hτ', hang, _⟩ :=
    hpair.exists_cssAngularParamAt htrans hsum
  have hcomp : WaveFront.IsCusp43At (cssCurve γp γm ρp ρm) 0 ↔
      WaveFront.IsCusp43At (cssCurve γp γm ρp ρm ∘ τ) 0 := by
    simpa [hτ0] using (WaveFront.IsCusp43At.comp_reparam (f := cssCurve γp γm ρp ρm)
      hτ_cd hτ').symm
  rw [hcomp, hang.isCusp43At_iff_vanishingOrder,
    hasVanishingOrderAt_cssSignedSpeed_comp_iff hpair htrans hsum hτ0 hτ_cd hτ']

/-- `4/3`-cusp criterion for the finite centre symmetry set: under chord transversality and
`Σ_ρ(0) ≠ 0`, `S` is a `4/3`-cusp at `0` iff `J_ρ(0) = J_ρ'(0) = 0` and `J_ρ''(0) ≠ 0`. -/
theorem HasCommonAnglePairAt.cssCurve_isCusp43At_iff
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (htrans : IsTransverseChordAt γp γm θ₀ 0) (hsum : radiusSum ρp ρm 0 ≠ 0) :
    WaveFront.IsCusp43At (cssCurve γp γm ρp ρm) 0 ↔
      radiusWronskian ρp ρm 0 = 0 ∧ deriv (radiusWronskian ρp ρm) 0 = 0 ∧
        iteratedDeriv 2 (radiusWronskian ρp ρm) 0 ≠ 0 := by
  rw [hpair.cssCurve_isCusp43At_iff_vanishingOrder htrans hsum, hasVanishingOrderAt_two_iff]

/-- Vanishing-order characterization of a $C^1$ $(4, 5)$-cusp of the finite centre symmetry set:
under chord transversality and `Σ_ρ(0) ≠ 0`, `S` is $C^1$-equivalent to a $5/4$-cusp at `0` iff
`J_ρ` vanishes to exact order `3` at `0`. -/
theorem HasCommonAnglePairAt.cssCurve_isCusp54C1At_iff_vanishingOrder
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (htrans : IsTransverseChordAt γp γm θ₀ 0) (hsum : radiusSum ρp ρm 0 ≠ 0) :
    WaveFront.IsCusp54C1At (cssCurve γp γm ρp ρm) 0 ↔
      ContDiff.HasVanishingOrderAt (radiusWronskian ρp ρm) 0 3 := by
  obtain ⟨_, τ, _, hτ0, hτ_cd, _, hτ', hang, _⟩ :=
    hpair.exists_cssAngularParamAt htrans hsum
  have hcomp : WaveFront.IsCusp54C1At (cssCurve γp γm ρp ρm) 0 ↔
      WaveFront.IsCusp54C1At (cssCurve γp γm ρp ρm ∘ τ) 0 := by
    simpa [hτ0] using (WaveFront.IsCusp54C1At.comp_reparam (f := cssCurve γp γm ρp ρm)
      (hτ_cd.of_le (by simp)) hτ').symm
  rw [hcomp, hang.isCusp54C1At_iff_vanishingOrder,
    hasVanishingOrderAt_cssSignedSpeed_comp_iff hpair htrans hsum hτ0 hτ_cd hτ']

/-- $C^1$ $(4, 5)$-cusp criterion for the finite centre symmetry set: under chord transversality
and `Σ_ρ(0) ≠ 0`, `S` is $C^1$-equivalent to a $5/4$-cusp at `0` iff
`J_ρ(0) = J_ρ'(0) = J_ρ''(0) = 0` and `J_ρ'''(0) ≠ 0`. -/
theorem HasCommonAnglePairAt.cssCurve_isCusp54C1At_iff
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (htrans : IsTransverseChordAt γp γm θ₀ 0) (hsum : radiusSum ρp ρm 0 ≠ 0) :
    WaveFront.IsCusp54C1At (cssCurve γp γm ρp ρm) 0 ↔
      radiusWronskian ρp ρm 0 = 0 ∧ deriv (radiusWronskian ρp ρm) 0 = 0 ∧
        iteratedDeriv 2 (radiusWronskian ρp ρm) 0 = 0 ∧
        iteratedDeriv 3 (radiusWronskian ρp ρm) 0 ≠ 0 := by
  rw [hpair.cssCurve_isCusp54C1At_iff_vanishingOrder htrans hsum, hasVanishingOrderAt_three_iff]

/-- Smooth $(4, 5)$-cusp classification for the finite centre symmetry set: under chord
transversality, `Σ_ρ(0) ≠ 0`, and vanishing of `J_ρ` to exact order `3` at `0`, `S` is a
$5/4$-, $(5/4; +7)$-, or $(5/4; -7)$-cusp according as `cssFiveFourInvariant γp γm ρp ρm θ₀`
is zero, positive, or negative. -/
theorem HasCommonAnglePairAt.cssCurve_isCusp54_smooth_iff
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (htrans : IsTransverseChordAt γp γm θ₀ 0) (hsum : radiusSum ρp ρm 0 ≠ 0)
    (h0 : radiusWronskian ρp ρm 0 = 0) (h1 : deriv (radiusWronskian ρp ρm) 0 = 0)
    (h2 : iteratedDeriv 2 (radiusWronskian ρp ρm) 0 = 0)
    (h3 : iteratedDeriv 3 (radiusWronskian ρp ρm) 0 ≠ 0) :
    (WaveFront.IsCusp54At (cssCurve γp γm ρp ρm) 0 ↔
        cssFiveFourInvariant γp γm ρp ρm θ₀ = 0) ∧
      (WaveFront.IsCusp54PlusAt (cssCurve γp γm ρp ρm) 0 ↔
        0 < cssFiveFourInvariant γp γm ρp ρm θ₀) ∧
      (WaveFront.IsCusp54MinusAt (cssCurve γp γm ρp ρm) 0 ↔
        cssFiveFourInvariant γp γm ρp ρm θ₀ < 0) := by
  obtain ⟨_, τ, _, hτ0, hτ_cd, _, hτ', hang, hjet⟩ :=
    hpair.exists_cssAngularParamAt htrans hsum
  have hordJ : ContDiff.HasVanishingOrderAt (radiusWronskian ρp ρm) 0 3 :=
    (hasVanishingOrderAt_three_iff _ 0).mpr ⟨h0, h1, h2, h3⟩
  have hordσ : ContDiff.HasVanishingOrderAt (cssSignedSpeed γp γm ρp ρm θ₀ ∘ τ) 0 3 :=
    (hasVanishingOrderAt_cssSignedSpeed_comp_iff hpair htrans hsum hτ0 hτ_cd hτ').mpr hordJ
  obtain ⟨hs0, hs1, hs2, hs3⟩ := (hasVanishingOrderAt_three_iff _ 0).mp hordσ
  have hQ : universalFiveFourInvariant (cssSignedSpeed γp γm ρp ρm θ₀ ∘ τ) =
      cssFiveFourInvariant γp γm ρp ρm θ₀ := by
    rw [universalFiveFourInvariant_apply, cssFiveFourInvariant_apply, hjet 3, hjet 4, hjet 5]
  have h54 : WaveFront.IsCusp54At (cssCurve γp γm ρp ρm) 0 ↔
      WaveFront.IsCusp54At (cssCurve γp γm ρp ρm ∘ τ) 0 := by
    simpa [hτ0] using (WaveFront.IsCusp54At.comp_reparam (f := cssCurve γp γm ρp ρm)
      hτ_cd hτ').symm
  have h54p : WaveFront.IsCusp54PlusAt (cssCurve γp γm ρp ρm) 0 ↔
      WaveFront.IsCusp54PlusAt (cssCurve γp γm ρp ρm ∘ τ) 0 := by
    simpa [hτ0] using (WaveFront.IsCusp54PlusAt.comp_reparam (f := cssCurve γp γm ρp ρm)
      hτ_cd hτ').symm
  have h54m : WaveFront.IsCusp54MinusAt (cssCurve γp γm ρp ρm) 0 ↔
      WaveFront.IsCusp54MinusAt (cssCurve γp γm ρp ρm ∘ τ) 0 := by
    simpa [hτ0] using (WaveFront.IsCusp54MinusAt.comp_reparam (f := cssCurve γp γm ρp ρm)
      hτ_cd hτ').symm
  refine ⟨?_, ?_, ?_⟩
  · rw [h54, hang.isCusp54At_iff hs0 hs1 hs2 hs3, hQ]
  · rw [h54p, hang.isCusp54PlusAt_iff hs0 hs1 hs2 hs3, hQ]
  · rw [h54m, hang.isCusp54MinusAt_iff hs0 hs1 hs2 hs3, hQ]

/-- Projective-ratio critical-point characterization in the affine chart `ρ_+ / ρ_-`: under
chord transversality, `Σ_ρ(0) ≠ 0`, and `ρ_-(0) ≠ 0`, `S` is singular at `0` iff
`(ρ_+ / ρ_-)'(0) = 0`. -/
theorem HasCommonAnglePairAt.cssCurve_singular_iff_deriv_div_eq_zero
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (htrans : IsTransverseChordAt γp γm θ₀ 0) (hsum : radiusSum ρp ρm 0 ≠ 0)
    (hm0 : ρm 0 ≠ 0) :
    ¬ WaveFront.IsRegularCurveAt (cssCurve γp γm ρp ρm) 0 ↔
      deriv (fun u ↦ ρp u / ρm u) 0 = 0 := by
  have hp : DifferentiableAt ℝ ρp 0 :=
    (hasCommonAnglePairAt_iff.mp hpair).2.2.1.differentiableAt (by simp)
  have hm : DifferentiableAt ℝ ρm 0 :=
    (hasCommonAnglePairAt_iff.mp hpair).2.2.2.1.differentiableAt (by simp)
  rw [hpair.cssCurve_isRegularCurveAt_iff htrans hsum, not_not]
  exact (deriv_div_radii_eq_zero_iff hp hm hm0).symm

/-- Projective-ratio critical-point characterization in the affine chart `ρ_- / ρ_+`: under
chord transversality, `Σ_ρ(0) ≠ 0`, and `ρ_+(0) ≠ 0`, `S` is singular at `0` iff
`(ρ_- / ρ_+)'(0) = 0`. -/
theorem HasCommonAnglePairAt.cssCurve_singular_iff_deriv_inv_div_eq_zero
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (htrans : IsTransverseChordAt γp γm θ₀ 0) (hsum : radiusSum ρp ρm 0 ≠ 0)
    (hp0 : ρp 0 ≠ 0) :
    ¬ WaveFront.IsRegularCurveAt (cssCurve γp γm ρp ρm) 0 ↔
      deriv (fun u ↦ ρm u / ρp u) 0 = 0 := by
  have hp : DifferentiableAt ℝ ρp 0 :=
    (hasCommonAnglePairAt_iff.mp hpair).2.2.1.differentiableAt (by simp)
  have hm : DifferentiableAt ℝ ρm 0 :=
    (hasCommonAnglePairAt_iff.mp hpair).2.2.2.1.differentiableAt (by simp)
  rw [hpair.cssCurve_isRegularCurveAt_iff htrans hsum, not_not]
  exact (deriv_inv_div_radii_eq_zero_iff hp hm hp0).symm

/-- Cuspidal curvature of the finite centre symmetry set at a `3/2`-cusp: under chord
transversality and `Σ_ρ(0) ≠ 0`, if `S` has a `3/2`-cusp at `0`, then `S` is of A-type with
cuspidal curvature `2 Σ_ρ(0) det(Δ_γ(0), e(0)) / (√|(ρ_- / Σ_ρ)''(0)| ‖Δ_γ(0)‖^(5/2))` and
`(ρ_- / Σ_ρ)''(0) = J_ρ'(0) / Σ_ρ(0)^2`. -/
theorem HasCommonAnglePairAt.cssCurve_cuspidalCurvature_of_isCusp32At
    {γp γm : ℝ → ℝ²} {ρp ρm : ℝ → ℝ} {θ₀ : ℝ}
    (hpair : HasCommonAnglePairAt γp γm ρp ρm θ₀)
    (htrans : IsTransverseChordAt γp γm θ₀ 0) (hsum : radiusSum ρp ρm 0 ≠ 0)
    (hcusp : WaveFront.IsCusp32At (cssCurve γp γm ρp ρm) 0) :
    IsATypeAt (cssCurve γp γm ρp ρm) 0 ∧
      cuspidalCurvature (cssCurve γp γm ρp ρm) 0 =
        2 * radiusSum ρp ρm 0 * det2 (chordVec γp γm 0) (unitTangent θ₀) /
          (Real.sqrt |iteratedDeriv 2 (fun u ↦ ρm u / radiusSum ρp ρm u) 0| *
            ‖chordVec γp γm 0‖ ^ ((5 : ℝ) / 2)) ∧
      iteratedDeriv 2 (fun u ↦ ρm u / radiusSum ρp ρm u) 0 =
        deriv (radiusWronskian ρp ρm) 0 / (radiusSum ρp ρm 0) ^ 2 := by
  obtain ⟨hJ0, hJ1⟩ := (hpair.cssCurve_isCusp32At_iff htrans hsum).mp hcusp
  obtain ⟨hatype, hcurv⟩ := hpair.cssCurve_isATypeAt_and_cuspidalCurvature htrans hsum hJ0 hJ1
  exact ⟨hatype, hcurv, hpair.cssRatio_second_deriv hsum hJ0⟩

end Papers.arxiv_2609_14653
