module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratyay Datta, Aniruddha Deshmukh, Ashisha
   Kumar, "On certain mapping properties of a weighted totally geodesic $k$-plane transform on
   the real hyperbolic space", arXiv:2610.39502, https://arxiv.org/abs/2610.39502v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2610_39502.RadialTransforms
public import Papers.arxiv_2610_39502.SphericalCapXRay

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Probability.Distributions.Beta
import Papers.arxiv_2610_39502.Existence
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Weighted `L^p → L^p` Boundedness of `R_α` for General Functions (`§7`)

Formalizes sufficiency and operator-norm bounds for Theorem 7.3 (`\label{LPLPBoundednessTheorem}`,
Eqs. `(7.5)`–`(7.6)`) and Eq. `(7.1)` from Section 7
(`\label{LPLPBoundednessSection}`, lines 1354–1491) of Datta, Deshmukh, and Kumar
(`arXiv:2610.39502v1`) under standard Lean axioms (Theorem 7.3(B) necessity/equivalence and
Erratum 5 counterexamples live in `GeneralLpBoundednessErrata`):

1. **Necessary conditions, predicates & constants**: `LpLpNecessaryConditions`,
   `WeightedLpLpBounded`, `WeightedLpLpBoundedComplex`, `lpBoundedSharpConstA`, `lpBoundedConstA`
   (repaired denominator `-`), `lpBoundedPrintedConstA` (printed `+`), `lpBoundedSharpConstB`,
   `lpBoundedConstB`.
2. **Theorem 7.3(A)**: for `1 ≤ k ≤ m`, `α ≥ 1`, `μ₁ + μ₂ > α - n`,
   `1 ≤ p ≤ (μ₁ + μ₂ + n + 1) / (α + 1)` (`p ≠ ⊤`), Eq. `(7.1)`, and
   `p - n - 1 < ν₁ + ν₂ < p (α + 1) - n - 1`, `R_α` maps `L^p_{μ₁, μ₂}(ℍ^{m+1})` boundedly into
   `L^p_{ν₁, ν₂}(Ξ_k(ℍ^{m+1}))` with both sharp (`lpBoundedSharpConstA`) and repaired
   (`lpBoundedConstA`) bounds.
3. **Theorem 7.3(B)**: for `ν₁ + ν₂ ≤ p - n - 1`, proves sufficiency of
   `LpLpNecessaryConditions` for `WeightedLpLpBounded` / `WeightedLpLpBoundedComplex`, with
   sharp (`lpBoundedSharpConstB`) and un-halved (`lpBoundedConstB`) operator norm bounds.

## Main declarations

* `Papers.arxiv_2610_39502.LpLpNecessaryConditions`,
  `Papers.arxiv_2610_39502.WeightedLpLpBounded`,
  `Papers.arxiv_2610_39502.WeightedLpLpBoundedComplex`.
* `Papers.arxiv_2610_39502.lpBoundedConstA`, `Papers.arxiv_2610_39502.lpBoundedSharpConstA`,
  `Papers.arxiv_2610_39502.lpBoundedPrintedConstA`, `Papers.arxiv_2610_39502.lpBoundedConstB`,
  `Papers.arxiv_2610_39502.lpBoundedSharpConstB`.
* `Papers.arxiv_2610_39502.lpLpBoundedness_partA_sharp`,
  `Papers.arxiv_2610_39502.lpLpBoundedness_partA`,
  `Papers.arxiv_2610_39502.weightedLpLpBounded_partA`,
  `Papers.arxiv_2610_39502.weightedLpLpBoundedComplex_partA`,
  `Papers.arxiv_2610_39502.lpLpBoundedness_partB_sharp`,
  `Papers.arxiv_2610_39502.lpLpBoundedness_partB`,
  `Papers.arxiv_2610_39502.weightedLpLpBounded_partB`,
  `Papers.arxiv_2610_39502.weightedLpLpBoundedComplex_partB`.

## Source correspondence & errata

* §7 (`\label{LPLPBoundednessSection}`, L1354–1491):
  Eq. `(7.1)`,
  Theorem 7.3(A)–(B) (`\label{LPLPBoundednessTheorem}`, Eqs. `(7.5)`–`(7.6)`).
* **Erratum 5 (Thm 7.3(A), Eq. `(7.5)`)**: printed Eq. `(7.5)` has `+` instead of `-` in
  `Γ((α + 1)/2 + (ν₂ + k + 1)/(2p))` (proof L1481 gets `-`); hemisphere `S^k_+` gives sharp `1/2`
  factor (`lpBoundedSharpConstA`, implying `lpBoundedConstA`). Necessity/`iff`/witnesses are in
  `GeneralLpBoundednessErrata`.
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory Metric Set Filter Topology
open TauCeti TauCeti.Manifold TauCeti.Mostow
open scoped ENNReal InnerProductSpace Manifold Matrix Real

namespace Papers.arxiv_2610_39502

/-! ### 1. Necessary Conditions, Boundedness Predicates, and Constants -/

/-- Necessary parameter conditions (`ν₁ > k - n`, `ν₁ ≥ μ₁ + k - p α`, `ν₁ + ν₂ ≤ μ₁ + μ₂`)
for weighted `L^p → L^p` boundedness (`n = m + 1`). -/
def LpLpNecessaryConditions (m k : ℕ) (α μ₁ μ₂ ν₁ ν₂ p : ℝ) : Prop :=
  (k : ℝ) - ((m + 1 : ℕ) : ℝ) < ν₁ ∧ μ₁ + (k : ℝ) - p * α ≤ ν₁ ∧ ν₁ + ν₂ ≤ μ₁ + μ₂

theorem lpLpNecessaryConditions_def (m k : ℕ) (α μ₁ μ₂ ν₁ ν₂ p : ℝ) :
    LpLpNecessaryConditions m k α μ₁ μ₂ ν₁ ν₂ p ↔
      (k : ℝ) - ((m + 1 : ℕ) : ℝ) < ν₁ ∧ μ₁ + (k : ℝ) - p * α ≤ ν₁ ∧ ν₁ + ν₂ ≤ μ₁ + μ₂ :=
  Iff.rfl

/-- Weighted `L^p_{μ₁, μ₂}(ℍ^{m+1}) → L^p_{ν₁, ν₂}(Ξ_k(ℍ^{m+1}))` boundedness predicate on
real-valued functions. -/
def WeightedLpLpBounded (m k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ m)
    (α μ₁ μ₂ ν₁ ν₂ : ℝ) (p : ℝ≥0∞) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : HypSpace m → ℝ}, MemWeightedLpHyp m p μ₁ μ₂ f →
    MemWeightedLpXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ∧
      weightedELpNormXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ≤
        ENNReal.ofReal C * weightedELpNormHyp m p μ₁ μ₂ f

theorem weightedLpLpBounded_def (m k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ m)
    (α μ₁ μ₂ ν₁ ν₂ : ℝ) (p : ℝ≥0∞) :
    WeightedLpLpBounded m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : HypSpace m → ℝ}, MemWeightedLpHyp m p μ₁ μ₂ f →
        MemWeightedLpXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ∧
          weightedELpNormXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ≤
            ENNReal.ofReal C * weightedELpNormHyp m p μ₁ μ₂ f :=
  Iff.rfl

/-- Weighted `L^p_{μ₁, μ₂}(ℍ^{m+1}) → L^p_{ν₁, ν₂}(Ξ_k(ℍ^{m+1}))` boundedness predicate on
complex-valued functions. -/
def WeightedLpLpBoundedComplex (m k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ m)
    (α μ₁ μ₂ ν₁ ν₂ : ℝ) (p : ℝ≥0∞) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : HypSpace m → ℂ}, MemWeightedLpHyp m p μ₁ μ₂ f →
    MemWeightedLpXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ∧
      weightedELpNormXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ≤
        ENNReal.ofReal C * weightedELpNormHyp m p μ₁ μ₂ f

theorem weightedLpLpBoundedComplex_def (m k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ m)
    (α μ₁ μ₂ ν₁ ν₂ : ℝ) (p : ℝ≥0∞) :
    WeightedLpLpBoundedComplex m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : HypSpace m → ℂ}, MemWeightedLpHyp m p μ₁ μ₂ f →
        MemWeightedLpXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ∧
          weightedELpNormXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ≤
            ENNReal.ofReal C * weightedELpNormHyp m p μ₁ μ₂ f :=
  Iff.rfl

/-- Repaired Part (A) constant (with `-` in denominator Gamma argument, without `1 / 2`). -/
def lpBoundedConstA (m k : ℕ) (α ν₁ ν₂ p : ℝ) : ℝ :=
  (sphereArea (m - k + 1) / sphereArea (m + 1)) ^ (1 / p) * sphereArea k *
    (Real.Gamma ((ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / (2 * p)) *
      Real.Gamma ((α + 1) / 2 - (ν₁ + ν₂ + ((m + 1 : ℕ) : ℝ) + 1) / (2 * p)) /
      Real.Gamma ((α + 1) / 2 - (ν₂ + (k : ℝ) + 1) / (2 * p)))

theorem lpBoundedConstA_def (m k : ℕ) (α ν₁ ν₂ p : ℝ) :
    lpBoundedConstA m k α ν₁ ν₂ p =
      (sphereArea (m - k + 1) / sphereArea (m + 1)) ^ (1 / p) * sphereArea k *
        (Real.Gamma ((ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / (2 * p)) *
          Real.Gamma ((α + 1) / 2 - (ν₁ + ν₂ + ((m + 1 : ℕ) : ℝ) + 1) / (2 * p)) /
          Real.Gamma ((α + 1) / 2 - (ν₂ + (k : ℝ) + 1) / (2 * p))) := by rfl

/-- Sharp Part (A) constant `(1 / 2) * lpBoundedConstA` from the hemisphere `S^k_+` integral. -/
def lpBoundedSharpConstA (m k : ℕ) (α ν₁ ν₂ p : ℝ) : ℝ :=
  (1 / 2 : ℝ) * lpBoundedConstA m k α ν₁ ν₂ p

theorem lpBoundedSharpConstA_def (m k : ℕ) (α ν₁ ν₂ p : ℝ) :
    lpBoundedSharpConstA m k α ν₁ ν₂ p = (1 / 2 : ℝ) * lpBoundedConstA m k α ν₁ ν₂ p := by rfl

/-- Printed Part (A) constant carrying `+` instead of `-` in the denominator Gamma argument. -/
def lpBoundedPrintedConstA (m k : ℕ) (α ν₁ ν₂ p : ℝ) : ℝ :=
  (sphereArea (m - k + 1) / sphereArea (m + 1)) ^ (1 / p) * sphereArea k *
    (Real.Gamma ((ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / (2 * p)) *
      Real.Gamma ((α + 1) / 2 - (ν₁ + ν₂ + ((m + 1 : ℕ) : ℝ) + 1) / (2 * p)) /
      Real.Gamma ((α + 1) / 2 + (ν₂ + (k : ℝ) + 1) / (2 * p)))

theorem lpBoundedPrintedConstA_def (m k : ℕ) (α ν₁ ν₂ p : ℝ) :
    lpBoundedPrintedConstA m k α ν₁ ν₂ p =
      (sphereArea (m - k + 1) / sphereArea (m + 1)) ^ (1 / p) * sphereArea k *
        (Real.Gamma ((ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / (2 * p)) *
          Real.Gamma ((α + 1) / 2 - (ν₁ + ν₂ + ((m + 1 : ℕ) : ℝ) + 1) / (2 * p)) /
          Real.Gamma ((α + 1) / 2 + (ν₂ + (k : ℝ) + 1) / (2 * p))) := by rfl

/-- Part (B) constant (without `1 / 2`). -/
def lpBoundedConstB (m k : ℕ) (α ν₁ p : ℝ) : ℝ :=
  (sphereArea (m - k + 1) / sphereArea (m + 1)) ^ (1 / p) * sphereArea k *
    (Real.Gamma ((ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / (2 * p)) * Real.Gamma (α / 2) /
      Real.Gamma (α / 2 + (ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / (2 * p)))

theorem lpBoundedConstB_def (m k : ℕ) (α ν₁ p : ℝ) :
    lpBoundedConstB m k α ν₁ p =
      (sphereArea (m - k + 1) / sphereArea (m + 1)) ^ (1 / p) * sphereArea k *
        (Real.Gamma ((ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / (2 * p)) * Real.Gamma (α / 2) /
          Real.Gamma (α / 2 + (ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / (2 * p))) := by rfl

/-- Sharp Part (B) constant `(1 / 2) * lpBoundedConstB` from the hemisphere `S^k_+` integral. -/
def lpBoundedSharpConstB (m k : ℕ) (α ν₁ p : ℝ) : ℝ :=
  (1 / 2 : ℝ) * lpBoundedConstB m k α ν₁ p

theorem lpBoundedSharpConstB_def (m k : ℕ) (α ν₁ p : ℝ) :
    lpBoundedSharpConstB m k α ν₁ p = (1 / 2 : ℝ) * lpBoundedConstB m k α ν₁ p := by rfl

/-- Positivity of `lpBoundedConstA` under the Part (A) parameter assumptions. -/
theorem lpBoundedConstA_pos {m k : ℕ} (hk1 : 1 ≤ k) {α ν₁ ν₂ p : ℝ}
    (hp : 0 < p) (hν₁ : (k : ℝ) - ((m + 1 : ℕ) : ℝ) < ν₁)
    (hν_hi : ν₁ + ν₂ < p * (α + 1) - ((m + 1 : ℕ) : ℝ) - 1) :
    0 < lpBoundedConstA m k α ν₁ ν₂ p := by
  have h1 : 0 < (ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / (2 * p) :=
    div_pos (by linarith) (by positivity)
  have h2 : 0 < (α + 1) / 2 - (ν₁ + ν₂ + ((m + 1 : ℕ) : ℝ) + 1) / (2 * p) := by
    rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  have h3 : 0 < (α + 1) / 2 - (ν₂ + (k : ℝ) + 1) / (2 * p) := by
    have heq : (α + 1) / 2 - (ν₂ + (k : ℝ) + 1) / (2 * p) =
        (ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / (2 * p) +
          ((α + 1) / 2 - (ν₁ + ν₂ + ((m + 1 : ℕ) : ℝ) + 1) / (2 * p)) := by
      field_simp [hp.ne']; ring
    rw [heq]; exact add_pos h1 h2
  rw [lpBoundedConstA_def]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (div_pos (sphereArea_pos (by omega))
    (sphereArea_pos (Nat.le_add_left 1 m))) _) (sphereArea_pos hk1))
    (div_pos (mul_pos (Real.Gamma_pos_of_pos h1) (Real.Gamma_pos_of_pos h2))
      (Real.Gamma_pos_of_pos h3))

/-- Positivity of the sharp Part (A) constant `lpBoundedSharpConstA`. -/
theorem lpBoundedSharpConstA_pos {m k : ℕ} (hk1 : 1 ≤ k) {α ν₁ ν₂ p : ℝ}
    (hp : 0 < p) (hν₁ : (k : ℝ) - ((m + 1 : ℕ) : ℝ) < ν₁)
    (hν_hi : ν₁ + ν₂ < p * (α + 1) - ((m + 1 : ℕ) : ℝ) - 1) :
    0 < lpBoundedSharpConstA m k α ν₁ ν₂ p :=
  mul_pos (by norm_num) (lpBoundedConstA_pos hk1 hp hν₁ hν_hi)

/-- Sharp Part (A) constant is bounded above by the un-halved Part (A) constant. -/
theorem lpBoundedSharpConstA_le {m k : ℕ} (hk1 : 1 ≤ k) {α ν₁ ν₂ p : ℝ}
    (hp : 0 < p) (hν₁ : (k : ℝ) - ((m + 1 : ℕ) : ℝ) < ν₁)
    (hν_hi : ν₁ + ν₂ < p * (α + 1) - ((m + 1 : ℕ) : ℝ) - 1) :
    lpBoundedSharpConstA m k α ν₁ ν₂ p ≤ lpBoundedConstA m k α ν₁ ν₂ p := by
  have hpos := lpBoundedConstA_pos hk1 hp hν₁ hν_hi; rw [lpBoundedSharpConstA_def]; linarith

/-- Positivity of `lpBoundedConstB` under the Part (B) parameter assumptions. -/
theorem lpBoundedConstB_pos {m k : ℕ} (hk1 : 1 ≤ k) {α ν₁ p : ℝ}
    (hα : 0 < α) (hp : 0 < p) (hν₁ : (k : ℝ) - ((m + 1 : ℕ) : ℝ) < ν₁) :
    0 < lpBoundedConstB m k α ν₁ p := by
  have h1 : 0 < (ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / (2 * p) :=
    div_pos (by linarith) (by positivity)
  have h2 : 0 < α / 2 := by positivity
  rw [lpBoundedConstB_def]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (div_pos (sphereArea_pos (by omega))
    (sphereArea_pos (Nat.le_add_left 1 m))) _) (sphereArea_pos hk1))
    (div_pos (mul_pos (Real.Gamma_pos_of_pos h1) (Real.Gamma_pos_of_pos h2))
      (Real.Gamma_pos_of_pos (add_pos h2 h1)))

/-- Positivity of the sharp Part (B) constant `lpBoundedSharpConstB`. -/
theorem lpBoundedSharpConstB_pos {m k : ℕ} (hk1 : 1 ≤ k) {α ν₁ p : ℝ}
    (hα : 0 < α) (hp : 0 < p) (hν₁ : (k : ℝ) - ((m + 1 : ℕ) : ℝ) < ν₁) :
    0 < lpBoundedSharpConstB m k α ν₁ p :=
  mul_pos (by norm_num) (lpBoundedConstB_pos hk1 hα hp hν₁)

/-- Sharp Part (B) constant is bounded above by the un-halved Part (B) constant. -/
theorem lpBoundedSharpConstB_le {m k : ℕ} (hk1 : 1 ≤ k) {α ν₁ p : ℝ}
    (hα : 0 < α) (hp : 0 < p) (hν₁ : (k : ℝ) - ((m + 1 : ℕ) : ℝ) < ν₁) :
    lpBoundedSharpConstB m k α ν₁ p ≤ lpBoundedConstB m k α ν₁ p := by
  have hpos := lpBoundedConstB_pos hk1 hα hp hν₁; rw [lpBoundedSharpConstB_def]; linarith

/-! ### 2. Spherical-Cap Beta Integrals and Polar/Orthogonal Integration Helpers -/

private def lastCoord {k : ℕ} (ω : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) : ℝ :=
  (ω : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)

@[fun_prop]
private lemma measurable_lastCoord (k : ℕ) : Measurable (lastCoord (k := k)) :=
  ((EuclideanSpace.proj (Fin.last k)).continuous.comp continuous_subtype_val).measurable

private def stdHemisphere (k : ℕ) : Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
  {ω | 0 < lastCoord ω}

private lemma measurableSet_stdHemisphere (k : ℕ) : MeasurableSet (stdHemisphere k) :=
  (isOpen_lt continuous_const
    ((EuclideanSpace.proj (Fin.last k)).continuous.comp continuous_subtype_val)).measurableSet

private lemma beta_eq_gamma_mul_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ProbabilityTheory.beta a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  rw [ProbabilityTheory.beta_eq_betaIntegralReal a b ha hb,
    Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ) (by simpa) (by simpa),
    ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  norm_cast

private lemma lintegral_Ioo_beta_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (u ^ (a - 1) * (1 - u) ^ (b - 1)) =
      ENNReal.ofReal (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) := by
  have hB : 0 < ProbabilityTheory.beta a b := ProbabilityTheory.beta_pos ha hb
  have h1 := ProbabilityTheory.lintegral_betaPDF_eq_one ha hb
  rw [ProbabilityTheory.lintegral_betaPDF] at h1
  have heq : (∫⁻ x in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (1 / ProbabilityTheory.beta a b * x ^ (a - 1) * (1 - x) ^ (b - 1))) =
      ENNReal.ofReal (1 / ProbabilityTheory.beta a b) *
        ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (a - 1) * (1 - x) ^ (b - 1)) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rw [mul_assoc, ENNReal.ofReal_mul (div_nonneg zero_le_one hB.le)]
  rw [heq, one_div, ENNReal.ofReal_inv_of_pos hB] at h1
  have hmul := congrArg (ENNReal.ofReal (ProbabilityTheory.beta a b) * ·) h1
  rwa [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hB).ne' ENNReal.ofReal_ne_top,
    one_mul, mul_one, beta_eq_gamma_mul_div ha hb] at hmul

private lemma lintegral_toSphere_hemisphere_beta {k : ℕ} (hk1 : 1 ≤ k) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ ω in stdHemisphere k,
      ENNReal.ofReal (lastCoord ω ^ (2 * a - 1) * (1 - lastCoord ω ^ 2) ^ (b - (k : ℝ) / 2))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).toSphere =
      ENNReal.ofReal ((1 / 2 : ℝ) * sphereArea k * Real.Gamma a * Real.Gamma b /
        Real.Gamma (a + b)) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = d + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
  have hhem : MeasurableSet (stdHemisphere (d + 1)) := measurableSet_stdHemisphere (d + 1)
  let G : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → ℝ≥0∞ := fun ω ↦
    ENNReal.ofReal (lastCoord ω ^ (2 * a - 1) *
      (1 - lastCoord ω ^ 2) ^ (b - ((d + 1 : ℕ) : ℝ) / 2))
  have hG : Measurable G := by fun_prop
  rw [← lintegral_indicator hhem, MeasureTheory.lintegral_toSphere_fin_succ d (hG.indicator hhem)]
  have hsin_pos_iff : ∀ {s : ℝ}, s ∈ Ioo (-Real.pi / 2) (Real.pi / 2) →
      (0 < Real.sin s ↔ s ∈ Ioo 0 (Real.pi / 2)) := fun {s} hs ↦ by
    refine ⟨fun hsin ↦ ⟨?_, hs.2⟩,
      fun h0 ↦ Real.sin_pos_of_pos_of_lt_pi h0.1 (by linarith [h0.2, Real.pi_pos])⟩
    by_contra hle; push Not at hle
    have h1 : 0 ≤ Real.sin (-s) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hle) (by linarith [hs.1, Real.pi_pos])
    rw [Real.sin_neg] at h1; linarith
  have hsplit : (∫⁻ s in Ioo (-Real.pi / 2) (Real.pi / 2),
        ENNReal.ofReal (Real.cos s ^ d) *
          ∫⁻ η, (stdHemisphere (d + 1)).indicator G (sphereSlice η s)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) =
      ENNReal.ofReal (sphereArea (d + 1)) * ∫⁻ s in Ioo 0 (Real.pi / 2),
        ENNReal.ofReal (Real.cos s ^ d) * ENNReal.ofReal (Real.sin s ^ (2 * a - 1) *
          (1 - Real.sin s ^ 2) ^ (b - ((d + 1 : ℕ) : ℝ) / 2)) := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_const_mul _ (by fun_prop),
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s ∈ Ioo (-Real.pi / 2) (Real.pi / 2)
    · rw [indicator_of_mem hs]
      by_cases hs0 : s ∈ Ioo 0 (Real.pi / 2)
      · rw [indicator_of_mem hs0]
        have hin : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
            (stdHemisphere (d + 1)).indicator G (sphereSlice η s) =
              ENNReal.ofReal (Real.sin s ^ (2 * a - 1) *
                (1 - Real.sin s ^ 2) ^ (b - ((d + 1 : ℕ) : ℝ) / 2)) := fun η ↦ by
          have hmem : sphereSlice η s ∈ stdHemisphere (d + 1) := by
            change 0 < lastCoord (sphereSlice η s)
            rw [lastCoord, sphereSlice_last]; exact (hsin_pos_iff hs).mpr hs0
          rw [indicator_of_mem hmem]; dsimp [G, lastCoord]; rw [sphereSlice_last]
        simp_rw [hin]; rw [lintegral_const, ← ofReal_sphereArea (d + 1)]; ring
      · rw [indicator_of_notMem hs0]
        have h0 : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
            (stdHemisphere (d + 1)).indicator G (sphereSlice η s) = 0 := fun η ↦
          indicator_of_notMem (fun hm ↦ hs0 ((hsin_pos_iff hs).mp <| by
            simpa [stdHemisphere, lastCoord, sphereSlice_last] using hm)) G
        simp [h0]
    · have hs0 : s ∉ Ioo 0 (Real.pi / 2) := fun hm ↦ hs ⟨by linarith [hm.1, Real.pi_pos], hm.2⟩
      rw [indicator_of_notMem hs, indicator_of_notMem hs0]
  rw [hsplit]
  let φ : ℝ → ℝ := fun s ↦ Real.sin s ^ 2
  have him : φ '' Ioo 0 (Real.pi / 2) = Ioo 0 1 := by
    ext u; simp only [φ, mem_image, mem_Ioo]
    constructor
    · rintro ⟨s, ⟨hs0, hs2⟩, rfl⟩
      have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_pos])
      have hsin_lt : Real.sin s < 1 := by
        rw [← Real.sin_pi_div_two]
        exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl hs2
      exact ⟨sq_pos_of_pos hsin_pos, by nlinarith⟩
    · rintro ⟨hu0, hu1⟩
      have hsq1 : Real.sqrt u < 1 := (Real.sqrt_lt hu0.le zero_le_one).mpr (by simpa)
      refine ⟨Real.arcsin (Real.sqrt u), ⟨Real.arcsin_pos.mpr (Real.sqrt_pos.mpr hu0),
        Real.arcsin_lt_pi_div_two.mpr hsq1⟩, ?_⟩
      rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg u]) hsq1.le, Real.sq_sqrt hu0.le]
  have hderiv : ∀ s ∈ Ioo 0 (Real.pi / 2),
      HasDerivWithinAt φ (2 * Real.sin s * Real.cos s) (Ioo 0 (Real.pi / 2)) s := fun s _ ↦ by
    convert ((Real.hasDerivAt_sin s).pow 2).hasDerivWithinAt using 1; ring
  have hmono : MonotoneOn φ (Ioo 0 (Real.pi / 2)) := fun s₁ hs₁ s₂ hs₂ hle ↦ by
    have h1 := (Real.sin_pos_of_pos_of_lt_pi hs₁.1 (by linarith [hs₁.2, Real.pi_pos])).le
    have h2 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hs₁.1, Real.pi_pos])
      hs₂.2.le hle
    nlinarith
  have hsub := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo
    hderiv hmono (fun u ↦ ENNReal.ofReal (u ^ (a - 1) * (1 - u) ^ (b - 1)))
  rw [him, lintegral_Ioo_beta_eq ha hb] at hsub
  have hcongr : (∫⁻ s in Ioo 0 (Real.pi / 2), ENNReal.ofReal (Real.cos s ^ d) *
        ENNReal.ofReal (Real.sin s ^ (2 * a - 1) *
          (1 - Real.sin s ^ 2) ^ (b - ((d + 1 : ℕ) : ℝ) / 2))) =
      ENNReal.ofReal (1 / 2 : ℝ) * ∫⁻ s in Ioo 0 (Real.pi / 2),
        ENNReal.ofReal (2 * Real.sin s * Real.cos s) *
          ENNReal.ofReal (φ s ^ (a - 1) * (1 - φ s) ^ (b - 1)) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s (hs : s ∈ Ioo 0 (Real.pi / 2)) ↦ ?_
    have hsin : 0 < Real.sin s :=
      Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2, Real.pi_pos])
    have hcos : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
    have hcos_sq : 1 - Real.sin s ^ 2 = Real.cos s ^ 2 := by linarith [Real.sin_sq_add_cos_sq s]
    rw [← ENNReal.ofReal_mul (pow_nonneg hcos.le d), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; dsimp only [φ]
    rw [hcos_sq, ← Real.rpow_natCast (Real.sin s) 2, ← Real.rpow_mul hsin.le,
      ← Real.rpow_natCast (Real.cos s) 2, ← Real.rpow_mul hcos.le,
      ← Real.rpow_mul hcos.le, ← Real.rpow_natCast (Real.cos s) d]
    have h1 : Real.sin s * Real.sin s ^ (2 * (a - 1)) = Real.sin s ^ (2 * a - 1) := by
      nth_rw 1 [← Real.rpow_one (Real.sin s)]; rw [← Real.rpow_add hsin]; congr 1; ring
    have h2 : Real.cos s ^ (d : ℝ) * Real.cos s ^ (2 * (b - ((d + 1 : ℕ) : ℝ) / 2)) =
        Real.cos s ^ (2 * b - 1) := by rw [← Real.rpow_add hcos]; congr 1; push_cast; ring
    have h3 : Real.cos s * Real.cos s ^ (2 * (b - 1)) = Real.cos s ^ (2 * b - 1) := by
      nth_rw 1 [← Real.rpow_one (Real.cos s)]; rw [← Real.rpow_add hcos]; congr 1; ring
    calc Real.cos s ^ (d : ℝ) *
          (Real.sin s ^ (2 * a - 1) * Real.cos s ^ (2 * (b - ((d + 1 : ℕ) : ℝ) / 2)))
        = Real.sin s ^ (2 * a - 1) *
            (Real.cos s ^ (d : ℝ) * Real.cos s ^ (2 * (b - ((d + 1 : ℕ) : ℝ) / 2))) := by ring
      _ = (1 / 2 : ℝ) * (2 * Real.sin s * Real.cos s *
            (Real.sin s ^ (2 * (a - 1)) * Real.cos s ^ (2 * (b - 1)))) := by
          rw [h2, ← h1, ← h3]; ring
  rw [hcongr, ← hsub, ← mul_assoc, ← ENNReal.ofReal_mul (sphereArea_nonneg (d + 1)),
    ← ENNReal.ofReal_mul (mul_nonneg (sphereArea_nonneg (d + 1)) (by norm_num))]
  congr 1; ring

private lemma ae_last_lt_one_hemisphere {k : ℕ} (hk1 : 1 ≤ k) :
    ∀ᵐ (ω : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
      ∂(((volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).toSphere).restrict
        (stdHemisphere k)),
      lastCoord ω < 1 := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = d + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
  let S1 : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) := {ω | lastCoord ω = 1}
  have hS1 : MeasurableSet S1 :=
    (measurableSet_singleton 1).preimage (measurable_lastCoord (d + 1))
  have hzero : (volume : Measure (EuclideanSpace ℝ (Fin (d + 2)))).toSphere S1 = 0 := by
    rw [← setLIntegral_one, ← lintegral_indicator hS1,
      MeasureTheory.lintegral_toSphere_fin_succ d
        ((measurable_const (a := (1 : ℝ≥0∞))).indicator hS1)]
    refine (setLIntegral_eq_zero_iff measurableSet_Ioo (by fun_prop)).mpr
      (Filter.Eventually.of_forall fun s (hs : s ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) ↦ ?_)
    have hlt1 : Real.sin s < 1 := by
      rw [← Real.sin_pi_div_two]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hs.1, Real.pi_pos]) le_rfl hs.2
    have hind0 : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        S1.indicator (fun _ ↦ (1 : ℝ≥0∞)) (sphereSlice η s) = 0 := fun η ↦
      indicator_of_notMem
        (fun hm ↦ hlt1.ne (by simpa [S1, lastCoord, sphereSlice_last] using hm)) _
    simp_rw [hind0]; simp
  have hae : ∀ᵐ (ω : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 2)))).toSphere, lastCoord ω ≠ 1 :=
    ae_iff.mpr (by simpa [S1] using hzero)
  refine (ae_restrict_of_ae hae).mono fun ω hω ↦ ?_
  have hle : lastCoord ω ≤ 1 := by
    have hn := PiLp.norm_apply_le (p := 2) (ω : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))
    rw [Real.norm_eq_abs, norm_eq_of_mem_sphere ω] at hn
    exact (le_abs_self _).trans hn
  exact lt_of_le_of_ne hle hω

private lemma measurable_hypPolarOrigin {m : ℕ} :
    Measurable (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
      hypPolarOrigin q.1 q.2) := by
  have heq : (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
      hypPolarOrigin q.1 q.2) = fun q ↦ hypPolarAt (hypOrigin m) q.1 q.2 :=
    funext fun q ↦ (hypPolarAt_hypOrigin q.1 q.2).symm
  rw [heq]; exact (contMDiff_hypPolarAt (hypOrigin m)).continuous.measurable

private lemma lintegral_hypWeightMeasure_eq_orth_polar {m : ℕ} (μ₁ μ₂ : ℝ)
    (u₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) {G : HypSpace m → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
      (∫⁻ t in Set.Ioi (0 : ℝ), G (hypPolarOrigin t (orthSphereAct Q u₀)) *
        ENNReal.ofReal (Real.sinh t ^ (μ₁ + (m : ℝ)) * Real.cosh t ^ μ₂))
      ∂MeasureTheory.orthogonalHaarProbMeasure (m + 1) =
      (ENNReal.ofReal (sphereArea (m + 1)))⁻¹ * ∫⁻ x, G x ∂hypWeightMeasure m μ₁ μ₂ := by
  let w : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.sinh t ^ (μ₁ + (m : ℝ)) * Real.cosh t ^ μ₂)
  have hm_pol : Measurable (fun p : Matrix.orthogonalGroup (Fin (m + 1)) ℝ × ℝ ↦
      hypPolarOrigin p.2 (orthSphereAct p.1 u₀)) :=
    measurable_hypPolarOrigin.comp (continuous_snd.measurable.prodMk
      ((continuous_orthSphereAct (m + 1)).comp
        (continuous_fst.prodMk continuous_const)).measurable)
  have hprod : Measurable (fun p : Matrix.orthogonalGroup (Fin (m + 1)) ℝ × ℝ ↦
      G (hypPolarOrigin p.2 (orthSphereAct p.1 u₀)) * w p.2) :=
    (hG.comp hm_pol).mul
      (((Real.continuous_sinh.measurable.pow_const _).mul
        (Real.continuous_cosh.measurable.pow_const _)).ennreal_ofReal.comp measurable_snd)
  rw [← lintegral_prod (μ := MeasureTheory.orthogonalHaarProbMeasure (m + 1))
      (ν := volume.restrict (Ioi 0)) _ hprod.aemeasurable,
    lintegral_prod_symm _ hprod.aemeasurable]
  have h_inner : ∀ t : ℝ, (∫⁻ Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
        G (hypPolarOrigin t (orthSphereAct Q u₀)) * w t
        ∂MeasureTheory.orthogonalHaarProbMeasure (m + 1)) =
      (ENNReal.ofReal (sphereArea (m + 1)))⁻¹ *
        ((∫⁻ η : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
          G (hypPolarOrigin t η) ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere) *
          w t) :=
    fun t ↦ by
      have hm_t : Measurable (fun Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦
          G (hypPolarOrigin t (orthSphereAct Q u₀))) :=
        hG.comp (measurable_hypPolarOrigin.comp (measurable_const.prodMk
          ((continuous_orthSphereAct (m + 1)).comp
            (continuous_id.prodMk continuous_const)).measurable))
      have hm_η : Measurable (fun η : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
          G (hypPolarOrigin t η)) :=
        hG.comp (measurable_hypPolarOrigin.comp (measurable_const.prodMk measurable_id))
      rw [lintegral_mul_const _ hm_t, lintegral_orthSphereAct (Nat.le_add_left 1 m) u₀ hm_η,
        mul_assoc]
  simp_rw [h_inner]
  have hm_Gpol : Measurable (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
      G (hypPolarOrigin q.1 q.2)) := hG.comp measurable_hypPolarOrigin
  have hm_y : Measurable (fun y : ℝ ↦
      (∫⁻ η : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, G (hypPolarOrigin y η)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere) * w y) :=
    hm_Gpol.lintegral_prod_right'.mul
      (((Real.continuous_sinh.measurable.pow_const (μ₁ + (m : ℝ))).mul
        (Real.continuous_cosh.measurable.pow_const μ₂)).ennreal_ofReal)
  rw [lintegral_const_mul _ hm_y]
  congr 1
  have hw_m : Measurable (fun x : HypSpace m ↦ ENNReal.ofReal (hypWeight m μ₁ μ₂ x)) :=
    (measurable_hypWeight m μ₁ μ₂).ennreal_ofReal
  rw [hypWeightMeasure_def,
    lintegral_withDensity_eq_lintegral_mul₀' hw_m.aemeasurable hG.aemeasurable,
    TauCeti.Mostow.lintegral_hypSpace_eq_polar (hypOrigin m)
      (F := (fun x ↦ ENNReal.ofReal (hypWeight m μ₁ μ₂ x)) * G) (hw_m.mul hG)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have hsh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hch : 0 < Real.cosh t := Real.cosh_pos t
  have hin : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      ((fun x ↦ ENNReal.ofReal (hypWeight m μ₁ μ₂ x)) * G) (hypPolarAt (hypOrigin m) t η) =
      G (hypPolarOrigin t η) * ENNReal.ofReal (Real.sinh t ^ μ₁ * Real.cosh t ^ μ₂) := fun η ↦ by
    rw [Pi.mul_apply, hypPolarAt_hypOrigin, hypWeight_def,
      hypDist_hypOrigin_hypPolarOrigin ht.le η, mul_comm]
  simp_rw [hin]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast (Real.sinh t) m]
  congr 2; dsimp [w]; congr 1
  rw [show Real.sinh t ^ μ₁ * Real.cosh t ^ μ₂ * Real.sinh t ^ (m : ℝ) =
      (Real.sinh t ^ μ₁ * Real.sinh t ^ (m : ℝ)) * Real.cosh t ^ μ₂ by ring, ← Real.rpow_add hsh]

/-! ### 3. Master Minkowski & Change-of-Variables Bound and Sufficiency of Theorem 7.3 -/

private lemma psi_image_Ioi {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (fun t : ℝ ↦ Real.artanh (c * Real.tanh t)) '' Set.Ioi 0 = Set.Ioo 0 (Real.artanh c) := by
  ext h; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hth0 : 0 < Real.tanh t :=
      Real.tanh_eq_sinh_div_cosh t ▸ div_pos (Real.sinh_pos_iff.mpr ht) (Real.cosh_pos t)
    have hth1 : Real.tanh t < 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos t)]
      nlinarith [Real.cosh_sq_sub_sinh_sq t, Real.cosh_pos t]
    exact ⟨Real.artanh_pos ⟨mul_pos hc0 hth0, by nlinarith⟩,
      Real.artanh_lt_artanh (by nlinarith) hc1 (by nlinarith)⟩
  · rintro ⟨hh0, hhc⟩
    have hth0 : 0 < Real.tanh h :=
      Real.tanh_eq_sinh_div_cosh h ▸ div_pos (Real.sinh_pos_iff.mpr hh0) (Real.cosh_pos h)
    have hth_lt : Real.tanh h < c := by
      have h1 := Real.tanh_strictMono hhc
      rwa [Real.tanh_artanh ⟨by linarith, hc1⟩] at h1
    refine ⟨Real.artanh (Real.tanh h / c),
      Real.artanh_pos ⟨div_pos hth0 hc0, (div_lt_one hc0).mpr hth_lt⟩, ?_⟩
    rw [Real.tanh_artanh ⟨by linarith [div_pos hth0 hc0], (div_lt_one hc0).mpr hth_lt⟩,
      mul_div_cancel₀ _ hc0.ne', Real.artanh_tanh]

private lemma psi_hasDerivWithinAt {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {t : ℝ} (ht : t ∈ Ioi 0) :
    HasDerivWithinAt (fun s : ℝ ↦ Real.artanh (c * Real.tanh s))
      (c / (Real.cosh t ^ 2 * (1 - (c * Real.tanh t) ^ 2))) (Ioi 0) t := by
  have hth0 : 0 < Real.tanh t :=
    Real.tanh_eq_sinh_div_cosh t ▸ div_pos (Real.sinh_pos_iff.mpr ht) (Real.cosh_pos t)
  have hth1 : Real.tanh t < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos t)]
    nlinarith [Real.cosh_sq_sub_sinh_sq t, Real.cosh_pos t]
  have hd := ((Real.hasDerivAt_tanh t).const_mul c).artanh
    (⟨by nlinarith, by nlinarith⟩ : c * Real.tanh t ∈ Ioo (-1 : ℝ) 1)
  refine hd.hasDerivWithinAt.congr_deriv ?_
  field_simp [(Real.cosh_pos t).ne']

private lemma psi_monotoneOn {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    MonotoneOn (fun t : ℝ ↦ Real.artanh (c * Real.tanh t)) (Ioi 0) := fun t₁ _ t₂ _ hle ↦ by
  obtain ⟨hl1, hr1⟩ := abs_lt.mp (Real.abs_tanh_lt_one t₁)
  obtain ⟨hl2, hr2⟩ := abs_lt.mp (Real.abs_tanh_lt_one t₂)
  exact Real.artanh_le_artanh (by nlinarith) (by nlinarith)
    (mul_le_mul_of_nonneg_left (Real.tanh_strictMono.monotone hle) hc0.le)

private lemma kernel_substitution_identity {m k : ℕ} (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ p c t : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (ht : 0 < t) :
    let h := Real.artanh (c * Real.tanh t)
    let Δ := 1 - c ^ 2 * Real.tanh t ^ 2
    let nR : ℝ := ((m + 1 : ℕ) : ℝ)
    ((((Real.tanh h)⁻¹ ^ 2 * c ^ 2 - 1) ^ (-((α + 1) / 2)) *
        (1 - c ^ 2) ^ ((α - (k : ℝ)) / 2) / Real.sinh h) ^ p *
      (Real.sinh h ^ (ν₁ + ((m - k : ℕ) : ℝ)) * Real.cosh h ^ (ν₂ + (k : ℝ))) *
      (c / (Real.cosh t ^ 2 * (1 - (c * Real.tanh t) ^ 2)))) =
      (1 - c ^ 2) ^ (p * ((α - (k : ℝ)) / 2)) * c ^ (ν₁ + nR - (k : ℝ) - p) *
        (Real.sinh t ^ (μ₁ + (m : ℝ)) * Real.cosh t ^ μ₂) *
        (Real.tanh t ^ (p * α + ν₁ - (k : ℝ) - μ₁) *
          Real.cosh t ^ (p * (α + 1) - μ₁ - μ₂ - nR - 1)) *
        Δ ^ ((p - ν₁ - ν₂ - nR - 1) / 2) := by
  intro h Δ nR
  have hsh_t : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hch_t : 0 < Real.cosh t := Real.cosh_pos t
  have hth_pos : 0 < Real.tanh t := Real.tanh_eq_sinh_div_cosh t ▸ div_pos hsh_t hch_t
  have hth_lt1 : Real.tanh t < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_one hch_t]; nlinarith [Real.cosh_sq_sub_sinh_sq t]
  have hct_mem : c * Real.tanh t ∈ Ioo (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hth_h : Real.tanh h = c * Real.tanh t := Real.tanh_artanh hct_mem
  have hΔ_pos : 0 < Δ := by
    dsimp [Δ]; rw [sub_pos, ← mul_pow]; nlinarith [mul_nonneg hc0.le hth_pos.le, hct_mem.2]
  have hΔ_eq : 1 - (c * Real.tanh t) ^ 2 = Δ := by dsimp [Δ]; ring
  have hh_pos : 0 < h := Real.artanh_pos ⟨mul_pos hc0 hth_pos, hct_mem.2⟩
  have hsh_h : 0 < Real.sinh h := Real.sinh_pos_iff.mpr hh_pos
  have hch_h : 0 < Real.cosh h := Real.cosh_pos h
  have hch_h_eq : Real.cosh h = Δ ^ (-(1 / 2 : ℝ)) := by
    have hsq : Real.cosh h ^ 2 = Δ⁻¹ := by
      rw [← hΔ_eq, ← hth_h, Real.tanh_eq_sinh_div_cosh]; field_simp [hch_h.ne']
      linarith [Real.cosh_sq_sub_sinh_sq h]
    rw [Real.rpow_neg hΔ_pos.le, ← Real.inv_rpow hΔ_pos.le, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_sq hch_h.le, hsq, Real.sqrt_inv]
  have hsh_h_eq : Real.sinh h = c * Real.tanh t * Δ ^ (-(1 / 2 : ℝ)) := by
    rw [← hch_h_eq, ← hth_h, Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ hch_h.ne']
  have hker_f1 : (Real.tanh h)⁻¹ ^ 2 * c ^ 2 - 1 = (Real.sinh t ^ 2)⁻¹ := by
    rw [hth_h, mul_inv, mul_pow]
    have hc2 : c⁻¹ ^ 2 * (Real.tanh t)⁻¹ ^ 2 * c ^ 2 = (Real.tanh t)⁻¹ ^ 2 := by
      field_simp [hc0.ne']
    rw [hc2, Real.tanh_eq_sinh_div_cosh, inv_div, div_pow]; field_simp [hsh_t.ne']
    linarith [Real.cosh_sq_sub_sinh_sq t]
  have hker_p1 : ((Real.tanh h)⁻¹ ^ 2 * c ^ 2 - 1) ^ (-((α + 1) / 2)) =
      Real.sinh t ^ (α + 1) := by
    rw [hker_f1, ← Real.rpow_natCast (Real.sinh t) 2, ← Real.rpow_neg hsh_t.le,
      ← Real.rpow_mul hsh_t.le]
    congr 1; push_cast; ring
  have h1c_nn : 0 ≤ 1 - c ^ 2 := by nlinarith
  rw [hker_p1, Real.div_rpow (mul_nonneg (Real.rpow_nonneg hsh_t.le _)
      (Real.rpow_nonneg h1c_nn _)) hsh_h.le,
    Real.mul_rpow (Real.rpow_nonneg hsh_t.le _) (Real.rpow_nonneg h1c_nn _),
    ← Real.rpow_mul hsh_t.le, ← Real.rpow_mul h1c_nn,
    show ((α + 1) * p) = p * (α + 1) by ring,
    show ((α - (k : ℝ)) / 2 * p) = p * ((α - (k : ℝ)) / 2) by ring,
    div_eq_mul_inv, ← Real.rpow_neg hsh_h.le, hΔ_eq, hsh_h_eq, hch_h_eq]
  have hcth : 0 < c * Real.tanh t := mul_pos hc0 hth_pos
  have hΔh : 0 < Δ ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hΔ_pos _
  rw [Real.mul_rpow hcth.le hΔh.le, Real.mul_rpow hcth.le hΔh.le,
    ← Real.rpow_mul hΔ_pos.le, ← Real.rpow_mul hΔ_pos.le, ← Real.rpow_mul hΔ_pos.le,
    Real.mul_rpow hc0.le hth_pos.le, Real.mul_rpow hc0.le hth_pos.le]
  have hch_inv : (Real.cosh t ^ 2)⁻¹ = Real.cosh t ^ (-2 : ℝ) := by
    rw [← Real.rpow_natCast (Real.cosh t) 2, ← Real.rpow_neg hch_t.le]; norm_cast
  rw [show c / (Real.cosh t ^ 2 * Δ) = c * Real.cosh t ^ (-2 : ℝ) * Δ ^ (-1 : ℝ) by
    rw [div_eq_mul_inv, mul_inv_rev, ← Real.rpow_neg_one Δ, hch_inv]; ring]
  have hth_rpow : ∀ e : ℝ, Real.tanh t ^ e = Real.sinh t ^ e * Real.cosh t ^ (-e) := fun e ↦ by
    rw [Real.tanh_eq_sinh_div_cosh, Real.div_rpow hsh_t.le hch_t.le, div_eq_mul_inv,
      ← Real.rpow_neg hch_t.le]
  rw [hth_rpow (-p), hth_rpow (ν₁ + ((m - k : ℕ) : ℝ)),
    hth_rpow (p * α + ν₁ - (k : ℝ) - μ₁)]
  have hmk : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub hk
  have hnR : nR = (m : ℝ) + 1 := by dsimp [nR]; push_cast; ring
  have hc_comb : c ^ (-p) * c ^ (ν₁ + ((m - k : ℕ) : ℝ)) * c = c ^ (ν₁ + nR - (k : ℝ) - p) := by
    nth_rw 3 [← Real.rpow_one c]; rw [← Real.rpow_add hc0, ← Real.rpow_add hc0]
    congr 1; linarith [hmk, hnR]
  have hΔ_comb : Δ ^ (-(1 / 2 : ℝ) * (-p)) * Δ ^ (-(1 / 2 : ℝ) * (ν₁ + ((m - k : ℕ) : ℝ))) *
      Δ ^ (-(1 / 2 : ℝ) * (ν₂ + (k : ℝ))) * Δ ^ (-1 : ℝ) =
      Δ ^ ((p - ν₁ - ν₂ - nR - 1) / 2) := by
    rw [← Real.rpow_add hΔ_pos, ← Real.rpow_add hΔ_pos, ← Real.rpow_add hΔ_pos]
    congr 1; linarith [hmk, hnR]
  have hsh_comb : Real.sinh t ^ (p * (α + 1)) * Real.sinh t ^ (-p) *
      Real.sinh t ^ (ν₁ + ((m - k : ℕ) : ℝ)) =
      Real.sinh t ^ (μ₁ + (m : ℝ)) * Real.sinh t ^ (p * α + ν₁ - (k : ℝ) - μ₁) := by
    rw [← Real.rpow_add hsh_t, ← Real.rpow_add hsh_t, ← Real.rpow_add hsh_t]; congr 1; linarith
  have hch_comb : Real.cosh t ^ (-(-p)) * Real.cosh t ^ (-(ν₁ + ((m - k : ℕ) : ℝ))) *
      Real.cosh t ^ (-2 : ℝ) = Real.cosh t ^ μ₂ * Real.cosh t ^ (-(p * α + ν₁ - (k : ℝ) - μ₁)) *
        Real.cosh t ^ (p * (α + 1) - μ₁ - μ₂ - nR - 1) := by
    rw [← Real.rpow_add hch_t, ← Real.rpow_add hch_t, ← Real.rpow_add hch_t, ← Real.rpow_add hch_t]
    congr 1; linarith [hmk, hnR]
  calc
    Real.sinh t ^ (p * (α + 1)) * (1 - c ^ 2) ^ (p * ((α - (k : ℝ)) / 2)) *
        (c ^ (-p) * (Real.sinh t ^ (-p) * Real.cosh t ^ (-(-p))) * Δ ^ (-(1 / 2 : ℝ) * (-p))) *
        (c ^ (ν₁ + ((m - k : ℕ) : ℝ)) *
          (Real.sinh t ^ (ν₁ + ((m - k : ℕ) : ℝ)) * Real.cosh t ^ (-(ν₁ + ((m - k : ℕ) : ℝ)))) *
          Δ ^ (-(1 / 2 : ℝ) * (ν₁ + ((m - k : ℕ) : ℝ))) * Δ ^ (-(1 / 2 : ℝ) * (ν₂ + (k : ℝ)))) *
        (c * Real.cosh t ^ (-2 : ℝ) * Δ ^ (-1 : ℝ))
      = (1 - c ^ 2) ^ (p * ((α - (k : ℝ)) / 2)) * (c ^ (-p) * c ^ (ν₁ + ((m - k : ℕ) : ℝ)) * c) *
          (Real.sinh t ^ (p * (α + 1)) * Real.sinh t ^ (-p) *
            Real.sinh t ^ (ν₁ + ((m - k : ℕ) : ℝ))) *
          (Real.cosh t ^ (-(-p)) * Real.cosh t ^ (-(ν₁ + ((m - k : ℕ) : ℝ))) *
            Real.cosh t ^ (-2 : ℝ)) *
          (Δ ^ (-(1 / 2 : ℝ) * (-p)) * Δ ^ (-(1 / 2 : ℝ) * (ν₁ + ((m - k : ℕ) : ℝ))) *
            Δ ^ (-(1 / 2 : ℝ) * (ν₂ + (k : ℝ))) * Δ ^ (-1 : ℝ)) := by ring
    _ = _ := by rw [hc_comb, hsh_comb, hch_comb, hΔ_comb]; ring

private lemma stdCap_kernel_rpow_bound {m k : ℕ} (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ p B_omega c t : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (ht : 0 < t)
    (hν₁_ge : μ₁ + (k : ℝ) - p * α ≤ ν₁)
    (hp_le : (α + 1) * p ≤ μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) + 1)
    (hΔ_le : (1 - c ^ 2 * Real.tanh t ^ 2) ^ ((p - ν₁ - ν₂ - ((m + 1 : ℕ) : ℝ) - 1) / 2) ≤
      (1 - c ^ 2) ^ B_omega) :
    let h := Real.artanh (c * Real.tanh t)
    ((((Real.tanh h)⁻¹ ^ 2 * c ^ 2 - 1) ^ (-((α + 1) / 2)) *
        (1 - c ^ 2) ^ ((α - (k : ℝ)) / 2) / Real.sinh h) ^ p *
      (Real.sinh h ^ (ν₁ + ((m - k : ℕ) : ℝ)) * Real.cosh h ^ (ν₂ + (k : ℝ))) *
      (c / (Real.cosh t ^ 2 * (1 - (c * Real.tanh t) ^ 2)))) ≤
      c ^ (ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ) - p) *
        (1 - c ^ 2) ^ (p * ((α - (k : ℝ)) / 2) + B_omega) *
        (Real.sinh t ^ (μ₁ + (m : ℝ)) * Real.cosh t ^ μ₂) := by
  intro h
  have hsh_t : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hch_t : 0 < Real.cosh t := Real.cosh_pos t
  have hth_pos : 0 < Real.tanh t := Real.tanh_eq_sinh_div_cosh t ▸ div_pos hsh_t hch_t
  have hth_lt1 : Real.tanh t < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_one hch_t]; nlinarith [Real.cosh_sq_sub_sinh_sq t]
  have h1c_pos : 0 < 1 - c ^ 2 := by nlinarith
  have htan_le : Real.tanh t ^ (p * α + ν₁ - (k : ℝ) - μ₁) ≤ 1 :=
    Real.rpow_le_one hth_pos.le hth_lt1.le (by linarith)
  have hcosh_le : Real.cosh t ^ (p * (α + 1) - μ₁ - μ₂ - ((m + 1 : ℕ) : ℝ) - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (Real.one_le_cosh t) (by linarith)
  have hΔ_nn : 0 ≤ (1 - c ^ 2 * Real.tanh t ^ 2) ^
      ((p - ν₁ - ν₂ - ((m + 1 : ℕ) : ℝ) - 1) / 2) :=
    Real.rpow_nonneg (by nlinarith [mul_pow c (Real.tanh t) 2]) _
  have h1 : Real.tanh t ^ (p * α + ν₁ - (k : ℝ) - μ₁) *
        Real.cosh t ^ (p * (α + 1) - μ₁ - μ₂ - ((m + 1 : ℕ) : ℝ) - 1) *
      (1 - c ^ 2 * Real.tanh t ^ 2) ^ ((p - ν₁ - ν₂ - ((m + 1 : ℕ) : ℝ) - 1) / 2) ≤
      (1 - c ^ 2) ^ B_omega := by
    calc _ ≤ 1 * 1 * (1 - c ^ 2) ^ B_omega :=
          mul_le_mul (mul_le_mul htan_le hcosh_le (Real.rpow_nonneg hch_t.le _) zero_le_one)
            hΔ_le hΔ_nn (by positivity)
      _ = (1 - c ^ 2) ^ B_omega := by ring
  rw [kernel_substitution_identity hk hc0 hc1 ht]
  calc _ = ((1 - c ^ 2) ^ (p * ((α - (k : ℝ)) / 2)) *
          c ^ (ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ) - p) *
          (Real.sinh t ^ (μ₁ + (m : ℝ)) * Real.cosh t ^ μ₂)) *
          (Real.tanh t ^ (p * α + ν₁ - (k : ℝ) - μ₁) *
            Real.cosh t ^ (p * (α + 1) - μ₁ - μ₂ - ((m + 1 : ℕ) : ℝ) - 1) *
            (1 - c ^ 2 * Real.tanh t ^ 2) ^ ((p - ν₁ - ν₂ - ((m + 1 : ℕ) : ℝ) - 1) / 2)) := by
          ring
    _ ≤ ((1 - c ^ 2) ^ (p * ((α - (k : ℝ)) / 2)) *
          c ^ (ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ) - p) *
          (Real.sinh t ^ (μ₁ + (m : ℝ)) * Real.cosh t ^ μ₂)) * (1 - c ^ 2) ^ B_omega :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = c ^ (ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ) - p) *
          ((1 - c ^ 2) ^ (p * ((α - (k : ℝ)) / 2)) * (1 - c ^ 2) ^ B_omega) *
          (Real.sinh t ^ (μ₁ + (m : ℝ)) * Real.cosh t ^ μ₂) := by ring
    _ = _ := by rw [← Real.rpow_add h1c_pos]

private lemma measurable_artanh' : Measurable Real.artanh := by
  change Measurable (fun x : ℝ ↦ Real.log (Real.sqrt ((1 + x) / (1 - x))))
  exact Real.measurable_log.comp (Real.continuous_sqrt.measurable.comp
    ((measurable_const.add measurable_id).div (measurable_const.sub measurable_id)))

private def stdCapG {m k : ℕ} (hk : k ≤ m) (α ν₁ ν₂ p : ℝ) (F : HypSpace m → ℝ≥0∞)
    (q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ × ℝ)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) : ℝ≥0∞ :=
  let c := lastCoord ω
  if Real.tanh q.2 < c then
    F (hypPolarOrigin (Real.artanh (Real.tanh q.2 / c))
        (orthSphereAct q.1 (stdCapSphereEmbed m k hk ω))) *
      ENNReal.ofReal ((((Real.tanh q.2)⁻¹ ^ 2 * c ^ 2 - 1) ^ (-((α + 1) / 2)) *
        (1 - c ^ 2) ^ ((α - (k : ℝ)) / 2)) / Real.sinh q.2) *
      ENNReal.ofReal ((Real.sinh q.2 ^ (ν₁ + ((m - k : ℕ) : ℝ)) *
        Real.cosh q.2 ^ (ν₂ + (k : ℝ))) ^ (1 / p))
  else 0

private lemma measurable_stdCapG {m k : ℕ} (hk : k ≤ m) (α ν₁ ν₂ p : ℝ)
    {F : HypSpace m → ℝ≥0∞} (hF : Measurable F) :
    Measurable (Function.uncurry (stdCapG hk α ν₁ ν₂ p F)) := by
  have hm_c : Measurable (fun q : (Matrix.orthogonalGroup (Fin (m + 1)) ℝ × ℝ) ×
      sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦ lastCoord q.2) :=
    (measurable_lastCoord k).comp measurable_snd
  have hm_h : Measurable (fun q : (Matrix.orthogonalGroup (Fin (m + 1)) ℝ × ℝ) ×
      sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦ q.1.2) :=
    measurable_snd.comp measurable_fst
  have hm_set : MeasurableSet {q : (Matrix.orthogonalGroup (Fin (m + 1)) ℝ × ℝ) ×
      sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 | Real.tanh q.1.2 < lastCoord q.2} :=
    measurableSet_lt (Real.continuous_tanh.measurable.comp hm_h) hm_c
  have hm_dir : Continuous (fun q : (Matrix.orthogonalGroup (Fin (m + 1)) ℝ × ℝ) ×
      sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦
      orthSphereAct q.1.1 (stdCapSphereEmbed m k hk q.2)) :=
    (continuous_orthSphereAct (m + 1)).comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_stdCapSphereEmbed m k hk).comp continuous_snd))
  have hm_F : Measurable (fun q : (Matrix.orthogonalGroup (Fin (m + 1)) ℝ × ℝ) ×
      sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦
      F (hypPolarOrigin (Real.artanh (Real.tanh q.1.2 / lastCoord q.2))
        (orthSphereAct q.1.1 (stdCapSphereEmbed m k hk q.2)))) :=
    hF.comp (measurable_hypPolarOrigin.comp
      ((measurable_artanh'.comp ((Real.continuous_tanh.measurable.comp hm_h).div hm_c)).prodMk
        hm_dir.measurable))
  have hm_ker : Measurable (fun q : (Matrix.orthogonalGroup (Fin (m + 1)) ℝ × ℝ) ×
      sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦
      ENNReal.ofReal ((((Real.tanh q.1.2)⁻¹ ^ 2 * lastCoord q.2 ^ 2 - 1) ^ (-((α + 1) / 2)) *
        (1 - lastCoord q.2 ^ 2) ^ ((α - (k : ℝ)) / 2)) / Real.sinh q.1.2)) :=
    (((((((Real.continuous_tanh.measurable.comp hm_h).inv.pow_const 2).mul (hm_c.pow_const 2)).sub
          measurable_const).pow_const _).mul
        ((measurable_const.sub (hm_c.pow_const 2)).pow_const _)).div
      (Real.continuous_sinh.measurable.comp hm_h)).ennreal_ofReal
  have hm_w : Measurable (fun q : (Matrix.orthogonalGroup (Fin (m + 1)) ℝ × ℝ) ×
      sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦
      ENNReal.ofReal ((Real.sinh q.1.2 ^ (ν₁ + ((m - k : ℕ) : ℝ)) *
        Real.cosh q.1.2 ^ (ν₂ + (k : ℝ))) ^ (1 / p))) :=
    ((((Real.continuous_sinh.measurable.comp hm_h).pow_const (ν₁ + ((m - k : ℕ) : ℝ))).mul
      ((Real.continuous_cosh.measurable.comp hm_h).pow_const (ν₂ + (k : ℝ)))).pow_const
        (1 / p)).ennreal_ofReal
  exact Measurable.ite hm_set ((hm_F.mul hm_ker).mul hm_w) measurable_const

private lemma lintegral_xiKWeight_eq_stdCapG {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α ν₁ ν₂ p : ℝ} (hp0 : 0 < p) {F : HypSpace m → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ξ, eWeightedKPlaneTransform hk1 α F ξ ^ p * ENNReal.ofReal (xiKWeight ν₁ ν₂ ξ)
        ∂xiKMeasure m k hk =
      ENNReal.ofReal (sphereArea (m - k + 1)) *
        ∫⁻ q, (∫⁻ ω, stdCapG hk α ν₁ ν₂ p F q ω
          ∂((volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).toSphere.restrict
            (stdHemisphere k))) ^ p
          ∂((MeasureTheory.orthogonalHaarProbMeasure (m + 1)).prod (volume.restrict (Ioi 0))) := by
  let σ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).toSphere
  let σ_hem := σ.restrict (stdHemisphere k)
  have hG_meas := measurable_stdCapG hk α ν₁ ν₂ p hF
  have hmeas_outer : Measurable (fun ξ ↦
      eWeightedKPlaneTransform hk1 α F ξ ^ p * ENNReal.ofReal (xiKWeight ν₁ ν₂ ξ)) :=
    ((measurable_eWeightedKPlaneTransform hk1 α hF).pow_const p).mul
      (measurable_xiKWeight m k ν₁ ν₂).ennreal_ofReal
  rw [lintegral_xiKMeasure m k hk hmeas_outer]
  congr 1
  have hprod_meas : Measurable (fun q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ × ℝ ↦
      (∫⁻ ω, stdCapG hk α ν₁ ν₂ p F q ω ∂σ_hem) ^ p) :=
    (hG_meas.lintegral_prod_right' (ν := σ_hem)).pow_const p
  rw [lintegral_prod _ hprod_meas.aemeasurable]
  refine lintegral_congr fun Q ↦ setLIntegral_congr_fun measurableSet_Ioi fun h (hh : 0 < h) ↦ ?_
  have hsh : 0 < Real.sinh h := Real.sinh_pos_iff.mpr hh
  have hch : 0 < Real.cosh h := Real.cosh_pos h
  have hw_nn : 0 ≤ Real.sinh h ^ (ν₁ + ((m - k : ℕ) : ℝ)) * Real.cosh h ^ (ν₂ + (k : ℝ)) :=
    mul_nonneg (Real.rpow_nonneg hsh.le _) (Real.rpow_nonneg hch.le _)
  have hw_eq : ENNReal.ofReal (xiKWeight ν₁ ν₂ (orthActXiK Q (stdXiKAt m k hk h))) *
      ENNReal.ofReal (Real.sinh h ^ (m - k) * Real.cosh h ^ k) =
      ENNReal.ofReal (Real.sinh h ^ (ν₁ + ((m - k : ℕ) : ℝ)) * Real.cosh h ^ (ν₂ + (k : ℝ))) := by
    rw [xiKWeight_def, distOriginXiK_orthActXiK, distOriginXiK_stdXiKAt m k hk hh.le,
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hsh.le _) (Real.rpow_nonneg hch.le _)),
      ← Real.rpow_natCast (Real.sinh h) (m - k), ← Real.rpow_natCast (Real.cosh h) k]
    congr 1
    calc (Real.sinh h ^ ν₁ * Real.cosh h ^ ν₂) *
          (Real.sinh h ^ ((m - k : ℕ) : ℝ) * Real.cosh h ^ (k : ℝ))
        = (Real.sinh h ^ ν₁ * Real.sinh h ^ ((m - k : ℕ) : ℝ)) *
            (Real.cosh h ^ ν₂ * Real.cosh h ^ (k : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hsh, ← Real.rpow_add hch]
  rw [mul_assoc, hw_eq, eWeightedKPlaneTransform_orthAct_stdXiKAt_eq_cap hk1 hk α hF Q hh]
  let w_h : ℝ≥0∞ := ENNReal.ofReal
    ((Real.sinh h ^ (ν₁ + ((m - k : ℕ) : ℝ)) * Real.cosh h ^ (ν₂ + (k : ℝ))) ^ (1 / p))
  have hw_pos : 0 < w_h := ENNReal.ofReal_pos.mpr
    (Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos hsh _) (Real.rpow_pos_of_pos hch _)) _)
  have hw_top : w_h ≠ ⊤ := ENNReal.ofReal_ne_top
  have hw_pow : w_h ^ p =
      ENNReal.ofReal (Real.sinh h ^ (ν₁ + ((m - k : ℕ) : ℝ)) * Real.cosh h ^ (ν₂ + (k : ℝ))) := by
    dsimp only [w_h]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hw_nn _) hp0.le,
      ← Real.rpow_mul hw_nn, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hcap_eq : (∫⁻ ω in {ω : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 |
          Real.tanh h < lastCoord ω},
        F (hypPolarOrigin (Real.artanh (Real.tanh h / lastCoord ω))
            (orthSphereAct Q (stdCapSphereEmbed m k hk ω))) *
          ENNReal.ofReal ((((Real.tanh h)⁻¹ ^ 2 * lastCoord ω ^ 2 - 1) ^ (-((α + 1) / 2)) *
            (1 - lastCoord ω ^ 2) ^ ((α - (k : ℝ)) / 2)) / Real.sinh h) ∂σ) * w_h =
      ∫⁻ ω, stdCapG hk α ν₁ ν₂ p F (Q, h) ω ∂σ_hem := by
    have hth_pos : 0 < Real.tanh h := Real.tanh_eq_sinh_div_cosh h ▸ div_pos hsh hch
    have hset : MeasurableSet {ω : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 |
        Real.tanh h < lastCoord ω} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last k) |>.continuous.comp
        continuous_subtype_val) |>.measurableSet
    have hG_Qh : Measurable (stdCapG hk α ν₁ ν₂ p F (Q, h)) :=
      hG_meas.comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_indicator hset]
    have hcongr_cap : ({ω : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 |
        Real.tanh h < lastCoord ω}).indicator (fun ω ↦
          F (hypPolarOrigin (Real.artanh (Real.tanh h / lastCoord ω))
              (orthSphereAct Q (stdCapSphereEmbed m k hk ω))) *
            ENNReal.ofReal ((((Real.tanh h)⁻¹ ^ 2 * lastCoord ω ^ 2 - 1) ^ (-((α + 1) / 2)) *
              (1 - lastCoord ω ^ 2) ^ ((α - (k : ℝ)) / 2)) / Real.sinh h)) =
        fun ω ↦ stdCapG hk α ν₁ ν₂ p F (Q, h) ω * w_h⁻¹ := by
      ext ω
      by_cases hω : Real.tanh h < lastCoord ω
      · rw [indicator_of_mem hω]; dsimp only [stdCapG, w_h]
        rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hω).elim,
          mul_assoc (F _ * _), ENNReal.mul_inv_cancel hw_pos.ne' hw_top, mul_one]
      · rw [indicator_of_notMem hω]; dsimp only [stdCapG]
        rw [ite_eq_right_iff.mpr fun hm ↦ (hω hm).elim, zero_mul]
    rw [hcongr_cap, lintegral_mul_const _ hG_Qh, mul_assoc,
      ENNReal.inv_mul_cancel hw_pos.ne' hw_top, mul_one,
      ← lintegral_indicator (measurableSet_stdHemisphere k)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hhem : ω ∈ stdHemisphere k
    · rw [indicator_of_mem hhem]
    · rw [indicator_of_notMem hhem]; dsimp only [stdCapG]
      rw [ite_eq_right_iff.mpr fun hω ↦ (hhem (lt_trans hth_pos hω)).elim]
  rw [← hw_pow, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  exact congrArg (· ^ p) hcap_eq

private lemma lintegral_stdCapG_Q_le {m k : ℕ} (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ p B_omega : ℝ} (hp0 : 0 < p)
    (hν₁_ge : μ₁ + (k : ℝ) - p * α ≤ ν₁)
    (hp_le : (α + 1) * p ≤ μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) + 1)
    (hΔ_bound : ∀ {c t : ℝ}, 0 < c → c < 1 → 0 < t →
      (1 - c ^ 2 * Real.tanh t ^ 2) ^ ((p - ν₁ - ν₂ - ((m + 1 : ℕ) : ℝ) - 1) / 2) ≤
        (1 - c ^ 2) ^ B_omega)
    {F : HypSpace m → ℝ≥0∞} (hF : Measurable F)
    {ω : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1} (hc0 : 0 < lastCoord ω)
    (hc1 : lastCoord ω < 1) :
    (∫⁻ q, stdCapG hk α ν₁ ν₂ p F q ω ^ p
        ∂((MeasureTheory.orthogonalHaarProbMeasure (m + 1)).prod (volume.restrict (Ioi 0)))) ^
        (1 / p) ≤
      ENNReal.ofReal (lastCoord ω ^ ((ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / p - 1) *
          (1 - lastCoord ω ^ 2) ^ ((α - (k : ℝ)) / 2 + B_omega / p)) *
        ((ENNReal.ofReal (sphereArea (m + 1)))⁻¹ *
          ∫⁻ x, F x ^ p ∂hypWeightMeasure m μ₁ μ₂) ^ (1 / p) := by
  set c : ℝ := lastCoord ω
  set nR : ℝ := ((m + 1 : ℕ) : ℝ)
  have hG_meas := measurable_stdCapG hk α ν₁ ν₂ p hF
  have hm_Gω : Measurable (fun q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ × ℝ ↦
      stdCapG hk α ν₁ ν₂ p F q ω ^ p) :=
    (hG_meas.comp (measurable_id.prodMk measurable_const)).pow_const p
  have h1c_pos : 0 < 1 - c ^ 2 := by nlinarith
  have hct_mem : c ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hc1⟩
  let K₀ : Matrix.orthogonalGroup (Fin (m + 1)) ℝ → ℝ → ℝ≥0∞ := fun Q h ↦
    F (hypPolarOrigin (Real.artanh (Real.tanh h / c))
        (orthSphereAct Q (stdCapSphereEmbed m k hk ω))) ^ p *
      ENNReal.ofReal (((((Real.tanh h)⁻¹ ^ 2 * c ^ 2 - 1) ^ (-((α + 1) / 2)) *
          (1 - c ^ 2) ^ ((α - (k : ℝ)) / 2)) / Real.sinh h) ^ p *
        (Real.sinh h ^ (ν₁ + ((m - k : ℕ) : ℝ)) * Real.cosh h ^ (ν₂ + (k : ℝ))))
  have h_inner_Q : ∀ Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
      (∫⁻ h in Set.Ioi (0 : ℝ), stdCapG hk α ν₁ ν₂ p F (Q, h) ω ^ p) ≤
        ENNReal.ofReal (c ^ (ν₁ + nR - (k : ℝ) - p) *
            (1 - c ^ 2) ^ (p * ((α - (k : ℝ)) / 2) + B_omega)) *
          ∫⁻ t in Set.Ioi (0 : ℝ),
            F (hypPolarOrigin t (orthSphereAct Q (stdCapSphereEmbed m k hk ω))) ^ p *
              ENNReal.ofReal (Real.sinh t ^ (μ₁ + (m : ℝ)) * Real.cosh t ^ μ₂) := fun Q ↦ by
    have h_eq_Ioo : (∫⁻ h in Set.Ioi (0 : ℝ), stdCapG hk α ν₁ ν₂ p F (Q, h) ω ^ p) =
        ∫⁻ h in Set.Ioo (0 : ℝ) (Real.artanh c), K₀ Q h := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun h ↦ ?_
      by_cases hh0 : 0 < h
      · have hsh := Real.sinh_pos_iff.mpr hh0
        have hth_pos : 0 < Real.tanh h :=
          Real.tanh_eq_sinh_div_cosh h ▸ div_pos hsh (Real.cosh_pos h)
        have hiff : Real.tanh h < c ↔ h < Real.artanh c := by
          nth_rw 1 [← Real.tanh_artanh hct_mem]; exact Real.tanh_strictMono.lt_iff_lt
        by_cases hhc : h < Real.artanh c
        · have htc := hiff.mpr hhc
          rw [indicator_of_mem hh0, indicator_of_mem (⟨hh0, hhc⟩ : h ∈ Ioo 0 (Real.artanh c))]
          dsimp only [stdCapG, K₀]
          rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot htc).elim]
          have hker_nn : 0 ≤ (((Real.tanh h)⁻¹ ^ 2 * c ^ 2 - 1) ^ (-((α + 1) / 2)) *
              (1 - c ^ 2) ^ ((α - (k : ℝ)) / 2)) / Real.sinh h := by
            have hgt1 : 1 < (Real.tanh h)⁻¹ * c := by
              rw [inv_mul_eq_div, one_lt_div hth_pos]; exact htc
            have hfac : 0 < (Real.tanh h)⁻¹ ^ 2 * c ^ 2 - 1 := by
              have : 1 < ((Real.tanh h)⁻¹ * c) ^ 2 := by nlinarith
              linarith [mul_pow (Real.tanh h)⁻¹ c 2]
            exact div_nonneg (mul_nonneg (Real.rpow_nonneg hfac.le _)
              (Real.rpow_nonneg h1c_pos.le _)) hsh.le
          have hw_nn : 0 ≤ Real.sinh h ^ (ν₁ + ((m - k : ℕ) : ℝ)) *
              Real.cosh h ^ (ν₂ + (k : ℝ)) :=
            mul_nonneg (Real.rpow_nonneg hsh.le _) (Real.rpow_nonneg (Real.cosh_pos h).le _)
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
            ENNReal.ofReal_rpow_of_nonneg hker_nn hp0.le,
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hw_nn _) hp0.le,
            ← Real.rpow_mul hw_nn, one_div_mul_cancel hp0.ne', Real.rpow_one, mul_assoc,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hker_nn _)]
        · rw [indicator_of_mem hh0,
            indicator_of_notMem (s := Ioo 0 (Real.artanh c)) (fun hm ↦ hhc hm.2)]
          dsimp only [stdCapG]
          rw [ite_eq_right_iff.mpr fun ht ↦ (hhc (hiff.mp ht)).elim, ENNReal.zero_rpow_of_pos hp0]
      · rw [indicator_of_notMem hh0,
          indicator_of_notMem (s := Ioo 0 (Real.artanh c)) (fun hm ↦ hh0 hm.1)]
    rw [h_eq_Ioo, ← psi_image_Ioi hc0 hc1,
      lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi
        (fun t ht ↦ psi_hasDerivWithinAt hc0 hc1 ht) (psi_monotoneOn hc0 hc1)]
    have hm_sub : Measurable (fun t : ℝ ↦
        F (hypPolarOrigin t (orthSphereAct Q (stdCapSphereEmbed m k hk ω))) ^ p *
          ENNReal.ofReal (Real.sinh t ^ (μ₁ + (m : ℝ)) * Real.cosh t ^ μ₂)) :=
      ((hF.comp (measurable_hypPolarOrigin.comp (measurable_id.prodMk measurable_const))).pow_const
        p).mul (((Real.continuous_sinh.measurable.pow_const _).mul
          (Real.continuous_cosh.measurable.pow_const _)).ennreal_ofReal)
    rw [← lintegral_const_mul _ hm_sub]
    refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    dsimp only [K₀]
    have hsh_t := Real.sinh_pos_iff.mpr ht
    have hch_t := Real.cosh_pos t
    have hth_pos : 0 < Real.tanh t := Real.tanh_eq_sinh_div_cosh t ▸ div_pos hsh_t hch_t
    have hth_lt1 : Real.tanh t < 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_lt_one hch_t]; nlinarith [Real.cosh_sq_sub_sinh_sq t]
    have hct_mem' : c * Real.tanh t ∈ Ioo (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
    nth_rw 1 [Real.tanh_artanh hct_mem']
    rw [mul_div_cancel_left₀ _ hc0.ne', Real.artanh_tanh]
    set h := Real.artanh (c * Real.tanh t)
    have hh_pos : 0 < h := Real.artanh_pos ⟨mul_pos hc0 hth_pos, hct_mem'.2⟩
    have hker_nn : 0 ≤ (((Real.tanh h)⁻¹ ^ 2 * c ^ 2 - 1) ^ (-((α + 1) / 2)) *
        (1 - c ^ 2) ^ ((α - (k : ℝ)) / 2)) / Real.sinh h := by
      have hfac : 0 < (Real.tanh h)⁻¹ ^ 2 * c ^ 2 - 1 := by
        rw [Real.tanh_artanh hct_mem', mul_inv, mul_pow]
        have hc2 : c⁻¹ ^ 2 * (Real.tanh t)⁻¹ ^ 2 * c ^ 2 = (Real.tanh t)⁻¹ ^ 2 := by
          field_simp [hc0.ne']
        rw [hc2]
        have hgt1 : 1 < (Real.tanh t)⁻¹ := (one_lt_inv₀ hth_pos).mpr hth_lt1
        nlinarith [sq_pos_of_pos (inv_pos.mpr hth_pos)]
      exact div_nonneg (mul_nonneg (Real.rpow_nonneg hfac.le _)
        (Real.rpow_nonneg h1c_pos.le _)) (Real.sinh_pos_iff.mpr hh_pos).le
    have h_alg_le := stdCap_kernel_rpow_bound hk hc0 hc1 ht hν₁_ge hp_le (hΔ_bound hc0 hc1 ht)
    rw [mul_left_comm (ENNReal.ofReal (c / _)), mul_left_comm (ENNReal.ofReal (c ^ _ * _))]
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    rw [mul_comm (ENNReal.ofReal (c / _)),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hker_nn _)
        (mul_nonneg (Real.rpow_nonneg (Real.sinh_pos_iff.mpr hh_pos).le _)
          (Real.rpow_nonneg (Real.cosh_pos h).le _))),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal h_alg_le
  have hm_Q : Measurable (fun Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦
      ∫⁻ t in Set.Ioi (0 : ℝ),
        F (hypPolarOrigin t (orthSphereAct Q (stdCapSphereEmbed m k hk ω))) ^ p *
          ENNReal.ofReal (Real.sinh t ^ (μ₁ + (m : ℝ)) * Real.cosh t ^ μ₂)) :=
    (((hF.comp (measurable_hypPolarOrigin.comp (measurable_snd.prodMk
      ((continuous_orthSphereAct (m + 1)).comp
        (continuous_fst.prodMk continuous_const)).measurable))).pow_const p).mul
      (((Real.continuous_sinh.measurable.pow_const _).mul
        (Real.continuous_cosh.measurable.pow_const _)).ennreal_ofReal.comp
        measurable_snd)).lintegral_prod_right'
  have h_outer_Q : (∫⁻ q, stdCapG hk α ν₁ ν₂ p F q ω ^ p
      ∂((MeasureTheory.orthogonalHaarProbMeasure (m + 1)).prod (volume.restrict (Ioi 0)))) ≤
      ENNReal.ofReal (c ^ (ν₁ + nR - (k : ℝ) - p) *
          (1 - c ^ 2) ^ (p * ((α - (k : ℝ)) / 2) + B_omega)) *
        ((ENNReal.ofReal (sphereArea (m + 1)))⁻¹ * ∫⁻ x, F x ^ p ∂hypWeightMeasure m μ₁ μ₂) := by
    rw [lintegral_prod _ hm_Gω.aemeasurable]
    calc (∫⁻ Q, (∫⁻ h in Set.Ioi (0 : ℝ), stdCapG hk α ν₁ ν₂ p F (Q, h) ω ^ p)
            ∂MeasureTheory.orthogonalHaarProbMeasure (m + 1))
        ≤ ∫⁻ Q, ENNReal.ofReal (c ^ (ν₁ + nR - (k : ℝ) - p) *
              (1 - c ^ 2) ^ (p * ((α - (k : ℝ)) / 2) + B_omega)) *
            (∫⁻ t in Set.Ioi (0 : ℝ),
              F (hypPolarOrigin t (orthSphereAct Q (stdCapSphereEmbed m k hk ω))) ^ p *
                ENNReal.ofReal (Real.sinh t ^ (μ₁ + (m : ℝ)) * Real.cosh t ^ μ₂))
            ∂MeasureTheory.orthogonalHaarProbMeasure (m + 1) := lintegral_mono h_inner_Q
      _ = ENNReal.ofReal (c ^ (ν₁ + nR - (k : ℝ) - p) *
              (1 - c ^ 2) ^ (p * ((α - (k : ℝ)) / 2) + B_omega)) *
            ∫⁻ Q, (∫⁻ t in Set.Ioi (0 : ℝ),
              F (hypPolarOrigin t (orthSphereAct Q (stdCapSphereEmbed m k hk ω))) ^ p *
                ENNReal.ofReal (Real.sinh t ^ (μ₁ + (m : ℝ)) * Real.cosh t ^ μ₂))
            ∂MeasureTheory.orthogonalHaarProbMeasure (m + 1) := lintegral_const_mul _ hm_Q
      _ = _ := by
            rw [lintegral_hypWeightMeasure_eq_orth_polar μ₁ μ₂ (stdCapSphereEmbed m k hk ω)
              (hF.pow_const p)]
  refine (ENNReal.rpow_le_rpow h_outer_Q (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.mul_rpow (Real.rpow_nonneg hc0.le _) (Real.rpow_nonneg h1c_pos.le _),
    ← Real.rpow_mul hc0.le, ← Real.rpow_mul h1c_pos.le]
  congr 3 <;> field_simp [hp0.ne']

private lemma lintegral_eWeightedKPlaneTransform_rpow_finish {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ : ℝ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hν₁_ge : μ₁ + (k : ℝ) - p.toReal * α ≤ ν₁)
    (hp_le : (α + 1) * p.toReal ≤ μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) + 1)
    {B_omega a b C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hΔ_bound : ∀ {c t : ℝ}, 0 < c → c < 1 → 0 < t →
      (1 - c ^ 2 * Real.tanh t ^ 2) ^ ((p.toReal - ν₁ - ν₂ - ((m + 1 : ℕ) : ℝ) - 1) / 2) ≤
        (1 - c ^ 2) ^ B_omega)
    (hexp1 : 2 * a - 1 = (ν₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / p.toReal - 1)
    (hexp2 : b - (k : ℝ) / 2 = (α - (k : ℝ)) / 2 + B_omega / p.toReal)
    (hC : C = (1 / 2 : ℝ) * (sphereArea (m - k + 1) / sphereArea (m + 1)) ^ (1 / p.toReal) *
      sphereArea k * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)))
    {F : HypSpace m → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ξ, eWeightedKPlaneTransform hk1 α F ξ ^ p.toReal ∂xiKWeightMeasure m k hk ν₁ ν₂) ^
        (1 / p.toReal) ≤
      ENNReal.ofReal C *
        (∫⁻ x, F x ^ p.toReal ∂hypWeightMeasure m μ₁ μ₂) ^ (1 / p.toReal) := by
  have hp_ne0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp_ne0 hp_top
  have hp_real1 : 1 ≤ p.toReal := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, ← ENNReal.ofReal_toReal hp_top] at hp1
    exact (ENNReal.ofReal_le_ofReal_iff hp0.le).mp hp1
  set nR : ℝ := ((m + 1 : ℕ) : ℝ)
  let σ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).toSphere
  let σ_hem := σ.restrict (stdHemisphere k)
  let μ₀ := (MeasureTheory.orthogonalHaarProbMeasure (m + 1)).prod
    (volume.restrict (Ioi (0 : ℝ)))
  have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := μ₀) (ν := σ_hem)
    (f := stdCapG hk α ν₁ ν₂ p.toReal F) (measurable_stdCapG hk α ν₁ ν₂ p.toReal hF).aemeasurable
    hp_real1
  rw [xiKWeightMeasure_def, lintegral_withDensity_eq_lintegral_mul₀'
    (measurable_xiKWeight m k ν₁ ν₂).ennreal_ofReal.aemeasurable
    ((measurable_eWeightedKPlaneTransform hk1 α hF).pow_const _).aemeasurable]
  simp_rw [Pi.mul_apply]
  rw [show (∫⁻ ξ, ENNReal.ofReal (xiKWeight ν₁ ν₂ ξ) *
        eWeightedKPlaneTransform hk1 α F ξ ^ p.toReal ∂xiKMeasure m k hk) =
      ∫⁻ ξ, eWeightedKPlaneTransform hk1 α F ξ ^ p.toReal *
        ENNReal.ofReal (xiKWeight ν₁ ν₂ ξ) ∂xiKMeasure m k hk from
    lintegral_congr fun _ ↦ mul_comm _ _,
    lintegral_xiKWeight_eq_stdCapG hk1 hk hp0 hF, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  have hae_ω : ∀ᵐ ω ∂σ_hem, 0 < lastCoord ω ∧ lastCoord ω < 1 :=
    (ae_restrict_mem (measurableSet_stdHemisphere k)).and (ae_last_lt_one_hemisphere hk1)
  have h_ω_le : ∀ᵐ ω ∂σ_hem,
      (∫⁻ q, stdCapG hk α ν₁ ν₂ p.toReal F q ω ^ p.toReal ∂μ₀) ^ (1 / p.toReal) ≤
        ENNReal.ofReal (lastCoord ω ^ ((ν₁ + nR - (k : ℝ)) / p.toReal - 1) *
            (1 - lastCoord ω ^ 2) ^ ((α - (k : ℝ)) / 2 + B_omega / p.toReal)) *
          ((ENNReal.ofReal (sphereArea (m + 1)))⁻¹ *
            ∫⁻ x, F x ^ p.toReal ∂hypWeightMeasure m μ₁ μ₂) ^ (1 / p.toReal) := by
    filter_upwards [hae_ω] with ω ⟨hc0, hc1⟩
    exact lintegral_stdCapG_Q_le hk hp0 hν₁_ge hp_le hΔ_bound hF hc0 hc1
  have hm_J : Measurable (fun ω : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦
      ENNReal.ofReal (lastCoord ω ^ ((ν₁ + nR - (k : ℝ)) / p.toReal - 1) *
        (1 - lastCoord ω ^ 2) ^ ((α - (k : ℝ)) / 2 + B_omega / p.toReal))) := by fun_prop
  have h_int_ω : ∫⁻ ω, ENNReal.ofReal (lastCoord ω ^ ((ν₁ + nR - (k : ℝ)) / p.toReal - 1) *
        (1 - lastCoord ω ^ 2) ^ ((α - (k : ℝ)) / 2 + B_omega / p.toReal)) *
      ((ENNReal.ofReal (sphereArea (m + 1)))⁻¹ *
        ∫⁻ x, F x ^ p.toReal ∂hypWeightMeasure m μ₁ μ₂) ^ (1 / p.toReal) ∂σ_hem =
      ((ENNReal.ofReal (sphereArea (m + 1)))⁻¹ *
          ∫⁻ x, F x ^ p.toReal ∂hypWeightMeasure m μ₁ μ₂) ^ (1 / p.toReal) *
        ∫⁻ ω in stdHemisphere k,
          ENNReal.ofReal (lastCoord ω ^ ((ν₁ + nR - (k : ℝ)) / p.toReal - 1) *
            (1 - lastCoord ω ^ 2) ^ ((α - (k : ℝ)) / 2 + B_omega / p.toReal)) ∂σ := by
    rw [← lintegral_const_mul _ hm_J]; exact lintegral_congr fun _ ↦ mul_comm _ _
  have hbeta := lintegral_toSphere_hemisphere_beta hk1 ha hb
  rw [hexp1, hexp2] at hbeta
  have houter_mono :
      (∫⁻ q, (∫⁻ ω, stdCapG hk α ν₁ ν₂ p.toReal F q ω ∂σ_hem) ^ p.toReal ∂μ₀) ^
        (1 / p.toReal) ≤
      ((ENNReal.ofReal (sphereArea (m + 1)))⁻¹ *
          ∫⁻ x, F x ^ p.toReal ∂hypWeightMeasure m μ₁ μ₂) ^ (1 / p.toReal) *
        ENNReal.ofReal ((1 / 2 : ℝ) * sphereArea k * Real.Gamma a * Real.Gamma b /
          Real.Gamma (a + b)) := by
    calc (∫⁻ q, (∫⁻ ω, stdCapG hk α ν₁ ν₂ p.toReal F q ω ∂σ_hem) ^ p.toReal ∂μ₀) ^
          (1 / p.toReal)
        ≤ ∫⁻ ω, (∫⁻ q, stdCapG hk α ν₁ ν₂ p.toReal F q ω ^ p.toReal ∂μ₀) ^ (1 / p.toReal)
            ∂σ_hem := hmink
      _ ≤ ∫⁻ ω, ENNReal.ofReal (lastCoord ω ^ ((ν₁ + nR - (k : ℝ)) / p.toReal - 1) *
              (1 - lastCoord ω ^ 2) ^ ((α - (k : ℝ)) / 2 + B_omega / p.toReal)) *
            ((ENNReal.ofReal (sphereArea (m + 1)))⁻¹ *
              ∫⁻ x, F x ^ p.toReal ∂hypWeightMeasure m μ₁ μ₂) ^ (1 / p.toReal) ∂σ_hem :=
          lintegral_mono_ae h_ω_le
      _ = ((ENNReal.ofReal (sphereArea (m + 1)))⁻¹ *
            ∫⁻ x, F x ^ p.toReal ∂hypWeightMeasure m μ₁ μ₂) ^ (1 / p.toReal) *
          ENNReal.ofReal ((1 / 2 : ℝ) * sphereArea k * Real.Gamma a * Real.Gamma b /
            Real.Gamma (a + b)) := by
        rw [h_int_ω, hbeta]
  change ENNReal.ofReal (sphereArea (m - k + 1)) ^ (1 / p.toReal) *
      (∫⁻ q, (∫⁻ ω, stdCapG hk α ν₁ ν₂ p.toReal F q ω ∂σ_hem) ^ p.toReal ∂μ₀) ^
        (1 / p.toReal) ≤ _
  refine (mul_le_mul_of_nonneg_left houter_mono bot_le).trans_eq ?_
  have hs1 := sphereArea_pos (show 1 ≤ m - k + 1 by omega)
  have hs2 := sphereArea_pos (Nat.le_add_left 1 m)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.ofReal_inv_of_pos hs2,
    ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hs2.le) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hs1.le (by positivity)]
  calc ENNReal.ofReal (sphereArea (m - k + 1) ^ (1 / p.toReal)) *
        ((ENNReal.ofReal ((sphereArea (m + 1))⁻¹ ^ (1 / p.toReal)) *
          (∫⁻ x, F x ^ p.toReal ∂hypWeightMeasure m μ₁ μ₂) ^ (1 / p.toReal)) *
        ENNReal.ofReal ((1 / 2 : ℝ) * sphereArea k * Real.Gamma a * Real.Gamma b /
          Real.Gamma (a + b)))
      = (ENNReal.ofReal (sphereArea (m - k + 1) ^ (1 / p.toReal)) *
          ENNReal.ofReal ((sphereArea (m + 1))⁻¹ ^ (1 / p.toReal)) *
          ENNReal.ofReal ((1 / 2 : ℝ) * sphereArea k * Real.Gamma a * Real.Gamma b /
            Real.Gamma (a + b))) *
        (∫⁻ x, F x ^ p.toReal ∂hypWeightMeasure m μ₁ μ₂) ^ (1 / p.toReal) := by ring
    _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs1.le _),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hs1.le _)
            (Real.rpow_nonneg (inv_nonneg.mpr hs2.le) _)),
          ← Real.mul_rpow hs1.le (inv_nonneg.mpr hs2.le), ← div_eq_mul_inv, hC]
        congr 2; ring

/-- `ℝ≥0∞` weighted `L^p → L^p` bound for `eWeightedKPlaneTransform` (intermediate weight). -/
theorem eWeightedKPlaneTransform_weightedELp_le_partA {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ : ℝ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hν₁ : (k : ℝ) - ((m + 1 : ℕ) : ℝ) < ν₁)
    (hν₁_ge : μ₁ + (k : ℝ) - p.toReal * α ≤ ν₁)
    (hp_le : (α + 1) * p.toReal ≤ μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) + 1)
    (hν_lo : p.toReal - ((m + 1 : ℕ) : ℝ) - 1 < ν₁ + ν₂)
    (hν_hi : ν₁ + ν₂ < p.toReal * (α + 1) - ((m + 1 : ℕ) : ℝ) - 1)
    {F : HypSpace m → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ξ, eWeightedKPlaneTransform hk1 α F ξ ^ p.toReal ∂xiKWeightMeasure m k hk ν₁ ν₂) ^
        (1 / p.toReal) ≤
      ENNReal.ofReal (lpBoundedSharpConstA m k α ν₁ ν₂ p.toReal) *
        (∫⁻ x, F x ^ p.toReal ∂hypWeightMeasure m μ₁ μ₂) ^ (1 / p.toReal) := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp_top
  set nR : ℝ := ((m + 1 : ℕ) : ℝ)
  set B_omega : ℝ := (p.toReal - ν₁ - ν₂ - nR - 1) / 2
  have hB_neg : B_omega < 0 := by dsimp [B_omega]; linarith
  set a : ℝ := (ν₁ + nR - (k : ℝ)) / (2 * p.toReal)
  set b : ℝ := (α + 1) / 2 - (ν₁ + ν₂ + nR + 1) / (2 * p.toReal)
  have ha : 0 < a := div_pos (by linarith) (by positivity)
  have hb : 0 < b := by
    dsimp [b]; rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  refine lintegral_eWeightedKPlaneTransform_rpow_finish hk1 hk hp1 hp_top hν₁_ge hp_le ha hb
    (fun {c t} hc0 hc1 _ ↦ by
      have hth := abs_lt.mp (Real.abs_tanh_lt_one t)
      have hth1 : Real.tanh t ^ 2 ≤ 1 := by nlinarith
      exact Real.rpow_le_rpow_of_nonpos (by nlinarith) (by nlinarith [sq_nonneg c]) hB_neg.le)
    (by dsimp [a, nR]; field_simp [hp0.ne'])
    (by dsimp [b, B_omega, nR]; field_simp [hp0.ne']; ring) ?_ hF
  have hab : a + b = (α + 1) / 2 - (ν₂ + (k : ℝ) + 1) / (2 * p.toReal) := by
    dsimp [a, b, nR]; field_simp [hp0.ne']; ring
  rw [hab, lpBoundedSharpConstA_def, lpBoundedConstA_def]; ring

/-- `ℝ≥0∞` weighted `L^p → L^p` bound for `eWeightedKPlaneTransform` (low-weight regime). -/
theorem eWeightedKPlaneTransform_weightedELp_le_partB {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ : ℝ} (hα : 0 < α) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hν₁ : (k : ℝ) - ((m + 1 : ℕ) : ℝ) < ν₁)
    (hν₁_ge : μ₁ + (k : ℝ) - p.toReal * α ≤ ν₁)
    (hp_le : (α + 1) * p.toReal ≤ μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) + 1)
    (hν_hi : ν₁ + ν₂ ≤ p.toReal - ((m + 1 : ℕ) : ℝ) - 1)
    {F : HypSpace m → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ξ, eWeightedKPlaneTransform hk1 α F ξ ^ p.toReal ∂xiKWeightMeasure m k hk ν₁ ν₂) ^
        (1 / p.toReal) ≤
      ENNReal.ofReal (lpBoundedSharpConstB m k α ν₁ p.toReal) *
        (∫⁻ x, F x ^ p.toReal ∂hypWeightMeasure m μ₁ μ₂) ^ (1 / p.toReal) := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp_top
  set nR : ℝ := ((m + 1 : ℕ) : ℝ)
  have hexp_nn : 0 ≤ (p.toReal - ν₁ - ν₂ - nR - 1) / 2 := by linarith
  set a : ℝ := (ν₁ + nR - (k : ℝ)) / (2 * p.toReal)
  set b : ℝ := α / 2
  have ha : 0 < a := div_pos (by dsimp [nR]; linarith) (by positivity)
  have hb : 0 < b := by positivity
  refine lintegral_eWeightedKPlaneTransform_rpow_finish (B_omega := 0) hk1 hk hp1 hp_top
    hν₁_ge hp_le ha hb
    (fun {c t} hc0 hc1 _ ↦ by
      have hth := abs_lt.mp (Real.abs_tanh_lt_one t)
      have hth1 : Real.tanh t ^ 2 ≤ 1 := by nlinarith
      have h_le : 1 - c ^ 2 * Real.tanh t ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg c, sq_nonneg (Real.tanh t)]
      rw [Real.rpow_zero]
      exact Real.rpow_le_one (by nlinarith [sq_nonneg c]) h_le hexp_nn)
    (by dsimp [a, nR]; field_simp [hp0.ne']) (by dsimp [b]; ring) ?_ hF
  rw [lpBoundedSharpConstB_def, lpBoundedConstB_def]; dsimp [a, b, nR]; ring_nf

theorem xiKWeightMeasure_absolutelyContinuous_xiKMeasure {m k : ℕ} (hk : k ≤ m) (ν₁ ν₂ : ℝ) :
    xiKWeightMeasure m k hk ν₁ ν₂ ≪ xiKMeasure m k hk := by
  rw [xiKWeightMeasure_def]; exact withDensity_absolutelyContinuous _ _

private lemma lpLpBoundedness_of_eWeighted_bound {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ C : ℝ} (hC : 0 ≤ C) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hE_bound : ∀ {F : HypSpace m → ℝ≥0∞}, Measurable F →
      (∫⁻ ξ, eWeightedKPlaneTransform hk1 α F ξ ^ p.toReal ∂xiKWeightMeasure m k hk ν₁ ν₂) ^
          (1 / p.toReal) ≤
        ENNReal.ofReal C * (∫⁻ x, F x ^ p.toReal ∂hypWeightMeasure m μ₁ μ₂) ^ (1 / p.toReal))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : HypSpace m → E}
    (hf : MemWeightedLpHyp m p μ₁ μ₂ f) :
    MemWeightedLpXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ∧
      weightedELpNormXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ≤
        ENNReal.ofReal C * weightedELpNormHyp m p μ₁ μ₂ f ∧
      (weightedELpNormXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f)).toReal ≤
        C * (weightedELpNormHyp m p μ₁ μ₂ f).toReal ∧
      weightedELpNormXiK m k hk p ν₁ ν₂ (eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ)) ≤
        ENNReal.ofReal C * weightedELpNormHyp m p μ₁ μ₂ f := by
  have hp_ne0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp_ne0 hp_top
  have hf_ae := aestronglyMeasurable_riemannianVolume_of_memWeightedLpHyp hf
  let f₀ := hf_ae.mk f
  have hF₀_meas : Measurable (fun x ↦ ‖f₀ x‖ₑ) := hf_ae.stronglyMeasurable_mk.eNorm
  have hf_hyp_ae : f =ᵐ[hypWeightMeasure m μ₁ μ₂] f₀ :=
    (hypWeightMeasure_absolutelyContinuous_riemannianVolume m μ₁ μ₂) hf_ae.ae_eq_mk
  have hf_eLp : (∫⁻ x, ‖f₀ x‖ₑ ^ p.toReal ∂hypWeightMeasure m μ₁ μ₂) ^ (1 / p.toReal) =
      weightedELpNormHyp m p μ₁ μ₂ f := by
    change _ = eLpNorm f p (hypWeightMeasure m μ₁ μ₂)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top hf.aestronglyMeasurable]
    exact congrArg (· ^ (1 / p.toReal))
      (lintegral_congr_ae (hf_hyp_ae.mono fun x hx ↦ by dsimp only; rw [hx]))
  have hae_sub := (xiKWeightMeasure_absolutelyContinuous_xiKMeasure hk ν₁ ν₂)
    (ae_xiKSubmanifoldMeasure_of_ae_riemannianVolume hk1 hk hf_ae.ae_eq_mk)
  have he_ae_eq : (fun ξ ↦ eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ) ξ) =ᵐ[
        xiKWeightMeasure m k hk ν₁ ν₂]
      fun ξ ↦ eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f₀ x‖ₑ) ξ := by
    filter_upwards [hae_sub] with ξ hξ
    simp only [eWeightedKPlaneTransform_def]
    exact lintegral_congr_ae (hξ.mono fun x hx ↦ by dsimp only; rw [hx])
  have hm_e : AEStronglyMeasurable (eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ))
      (xiKWeightMeasure m k hk ν₁ ν₂) :=
    ((aemeasurable_eWeightedKPlaneTransform hk1 hk α hf_ae.eNorm).mono_ac
      (xiKWeightMeasure_absolutelyContinuous_xiKMeasure hk ν₁ ν₂)).aestronglyMeasurable
  have he_bound : weightedELpNormXiK m k hk p ν₁ ν₂
        (eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ)) ≤
      ENNReal.ofReal C * weightedELpNormHyp m p μ₁ μ₂ f := by
    change eLpNorm _ p (xiKWeightMeasure m k hk ν₁ ν₂) ≤ _
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top hm_e]
    simp_rw [eNorm_eq_self]
    rw [lintegral_congr_ae (he_ae_eq.mono fun ξ hξ ↦ congrArg (· ^ p.toReal) hξ), ← hf_eLp]
    exact hE_bound hF₀_meas
  have hsm_R : AEStronglyMeasurable (weightedKPlaneTransform hk1 α f)
      (xiKWeightMeasure m k hk ν₁ ν₂) :=
    (aestronglyMeasurable_weightedKPlaneTransform hk1 hk α hf_ae).mono_ac
      (xiKWeightMeasure_absolutelyContinuous_xiKMeasure hk ν₁ ν₂)
  have hR_le_e : weightedELpNormXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ≤
      weightedELpNormXiK m k hk p ν₁ ν₂ (eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ)) := by
    change eLpNorm _ p (xiKWeightMeasure m k hk ν₁ ν₂) ≤
      eLpNorm _ p (xiKWeightMeasure m k hk ν₁ ν₂)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top hsm_R,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top hm_e]
    refine ENNReal.rpow_le_rpow (lintegral_mono fun ξ ↦ ENNReal.rpow_le_rpow ?_ hp0.le)
      (by positivity)
    rw [eNorm_eq_self]; exact enorm_weightedKPlaneTransform_le_eWeightedKPlaneTransform hk1 α f ξ
  have hR_bound := hR_le_e.trans he_bound
  have hMem : MemWeightedLpXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f) :=
    lt_of_le_of_lt hR_bound (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)
  have hR_real : (weightedELpNormXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f)).toReal ≤
      C * (weightedELpNormHyp m p μ₁ μ₂ f).toReal := by
    calc (weightedELpNormXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f)).toReal
        ≤ (ENNReal.ofReal C * weightedELpNormHyp m p μ₁ μ₂ f).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top).ne
            hR_bound
      _ = C * (weightedELpNormHyp m p μ₁ μ₂ f).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]
  exact ⟨hMem, hR_bound, hR_real, he_bound⟩

private lemma lpLpBoundedness_mono_const {m k : ℕ} {hk1 : 1 ≤ k} {hk : k ≤ m}
    {α μ₁ μ₂ ν₁ ν₂ C₁ C₂ : ℝ} {p : ℝ≥0∞} (hle : C₁ ≤ C₂)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : HypSpace m → E}
    (h : MemWeightedLpXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ∧
      weightedELpNormXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ≤
        ENNReal.ofReal C₁ * weightedELpNormHyp m p μ₁ μ₂ f ∧
      (weightedELpNormXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f)).toReal ≤
        C₁ * (weightedELpNormHyp m p μ₁ μ₂ f).toReal ∧
      weightedELpNormXiK m k hk p ν₁ ν₂ (eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ)) ≤
        ENNReal.ofReal C₁ * weightedELpNormHyp m p μ₁ μ₂ f) :
    MemWeightedLpXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ∧
      weightedELpNormXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ≤
        ENNReal.ofReal C₂ * weightedELpNormHyp m p μ₁ μ₂ f ∧
      (weightedELpNormXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f)).toReal ≤
        C₂ * (weightedELpNormHyp m p μ₁ μ₂ f).toReal ∧
      weightedELpNormXiK m k hk p ν₁ ν₂ (eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ)) ≤
        ENNReal.ofReal C₂ * weightedELpNormHyp m p μ₁ μ₂ f :=
  ⟨h.1, h.2.1.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hle) bot_le),
    h.2.2.1.trans (mul_le_mul_of_nonneg_right hle ENNReal.toReal_nonneg),
    h.2.2.2.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hle) bot_le)⟩

/-- Sharp `L^p → L^p` weighted boundedness in the intermediate weight regime (with `1 / 2`
factor and minus sign in the denominator Gamma). -/
theorem lpLpBoundedness_partA_sharp {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ : ℝ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hp_le : (α + 1) * p.toReal ≤ μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) + 1)
    (hnec : LpLpNecessaryConditions m k α μ₁ μ₂ ν₁ ν₂ p.toReal)
    (hν_lo : p.toReal - ((m + 1 : ℕ) : ℝ) - 1 < ν₁ + ν₂)
    (hν_hi : ν₁ + ν₂ < p.toReal * (α + 1) - ((m + 1 : ℕ) : ℝ) - 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : HypSpace m → E}
    (hf : MemWeightedLpHyp m p μ₁ μ₂ f) :
    MemWeightedLpXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ∧
      weightedELpNormXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ≤
        ENNReal.ofReal (lpBoundedSharpConstA m k α ν₁ ν₂ p.toReal) *
          weightedELpNormHyp m p μ₁ μ₂ f ∧
      (weightedELpNormXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f)).toReal ≤
        lpBoundedSharpConstA m k α ν₁ ν₂ p.toReal * (weightedELpNormHyp m p μ₁ μ₂ f).toReal ∧
      weightedELpNormXiK m k hk p ν₁ ν₂ (eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ)) ≤
        ENNReal.ofReal (lpBoundedSharpConstA m k α ν₁ ν₂ p.toReal) *
          weightedELpNormHyp m p μ₁ μ₂ f :=
  lpLpBoundedness_of_eWeighted_bound hk1 hk
    (lpBoundedSharpConstA_pos hk1
      (ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp_top) hnec.1 hν_hi).le hp1 hp_top
    (fun hF ↦ eWeightedKPlaneTransform_weightedELp_le_partA hk1 hk hp1 hp_top
      hnec.1 hnec.2.1 hp_le hν_lo hν_hi hF) hf

/-- Repaired `L^p → L^p` weighted boundedness in the intermediate weight regime (minus sign in
the denominator Gamma, normalized without the `1 / 2` factor). -/
theorem lpLpBoundedness_partA {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ : ℝ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hp_le : (α + 1) * p.toReal ≤ μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) + 1)
    (hnec : LpLpNecessaryConditions m k α μ₁ μ₂ ν₁ ν₂ p.toReal)
    (hν_lo : p.toReal - ((m + 1 : ℕ) : ℝ) - 1 < ν₁ + ν₂)
    (hν_hi : ν₁ + ν₂ < p.toReal * (α + 1) - ((m + 1 : ℕ) : ℝ) - 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : HypSpace m → E}
    (hf : MemWeightedLpHyp m p μ₁ μ₂ f) :
    MemWeightedLpXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ∧
      weightedELpNormXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ≤
        ENNReal.ofReal (lpBoundedConstA m k α ν₁ ν₂ p.toReal) *
          weightedELpNormHyp m p μ₁ μ₂ f ∧
      (weightedELpNormXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f)).toReal ≤
        lpBoundedConstA m k α ν₁ ν₂ p.toReal * (weightedELpNormHyp m p μ₁ μ₂ f).toReal ∧
      weightedELpNormXiK m k hk p ν₁ ν₂ (eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ)) ≤
        ENNReal.ofReal (lpBoundedConstA m k α ν₁ ν₂ p.toReal) *
          weightedELpNormHyp m p μ₁ μ₂ f :=
  lpLpBoundedness_mono_const (lpBoundedSharpConstA_le hk1
      (ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp_top) hnec.1 hν_hi)
    (lpLpBoundedness_partA_sharp hk1 hk hp1 hp_top hp_le hnec hν_lo hν_hi hf)

/-- Sharp `L^p → L^p` weighted boundedness in the low-weight regime (with `1 / 2` factor). -/
theorem lpLpBoundedness_partB_sharp {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ : ℝ} (hα : 1 ≤ α) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hp_le : (α + 1) * p.toReal ≤ μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) + 1)
    (hnec : LpLpNecessaryConditions m k α μ₁ μ₂ ν₁ ν₂ p.toReal)
    (hν_hi : ν₁ + ν₂ ≤ p.toReal - ((m + 1 : ℕ) : ℝ) - 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : HypSpace m → E}
    (hf : MemWeightedLpHyp m p μ₁ μ₂ f) :
    MemWeightedLpXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ∧
      weightedELpNormXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ≤
        ENNReal.ofReal (lpBoundedSharpConstB m k α ν₁ p.toReal) *
          weightedELpNormHyp m p μ₁ μ₂ f ∧
      (weightedELpNormXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f)).toReal ≤
        lpBoundedSharpConstB m k α ν₁ p.toReal * (weightedELpNormHyp m p μ₁ μ₂ f).toReal ∧
      weightedELpNormXiK m k hk p ν₁ ν₂ (eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ)) ≤
        ENNReal.ofReal (lpBoundedSharpConstB m k α ν₁ p.toReal) *
          weightedELpNormHyp m p μ₁ μ₂ f :=
  lpLpBoundedness_of_eWeighted_bound hk1 hk
    (lpBoundedSharpConstB_pos hk1 (zero_lt_one.trans_le hα)
      (ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp_top) hnec.1).le hp1 hp_top
    (fun hF ↦ eWeightedKPlaneTransform_weightedELp_le_partB hk1 hk (zero_lt_one.trans_le hα)
      hp1 hp_top hnec.1 hnec.2.1 hp_le hν_hi hF) hf

/-- `L^p → L^p` weighted boundedness in the low-weight regime (without `1 / 2` factor). -/
theorem lpLpBoundedness_partB {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ : ℝ} (hα : 1 ≤ α) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hp_le : (α + 1) * p.toReal ≤ μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) + 1)
    (hnec : LpLpNecessaryConditions m k α μ₁ μ₂ ν₁ ν₂ p.toReal)
    (hν_hi : ν₁ + ν₂ ≤ p.toReal - ((m + 1 : ℕ) : ℝ) - 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : HypSpace m → E}
    (hf : MemWeightedLpHyp m p μ₁ μ₂ f) :
    MemWeightedLpXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ∧
      weightedELpNormXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f) ≤
        ENNReal.ofReal (lpBoundedConstB m k α ν₁ p.toReal) *
          weightedELpNormHyp m p μ₁ μ₂ f ∧
      (weightedELpNormXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f)).toReal ≤
        lpBoundedConstB m k α ν₁ p.toReal * (weightedELpNormHyp m p μ₁ μ₂ f).toReal ∧
      weightedELpNormXiK m k hk p ν₁ ν₂ (eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ)) ≤
        ENNReal.ofReal (lpBoundedConstB m k α ν₁ p.toReal) *
          weightedELpNormHyp m p μ₁ μ₂ f :=
  lpLpBoundedness_mono_const (lpBoundedSharpConstB_le hk1 (zero_lt_one.trans_le hα)
      (ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp_top) hnec.1)
    (lpLpBoundedness_partB_sharp hk1 hk hα hp1 hp_top hp_le hnec hν_hi hf)

/-- Complex-valued `L^p → L^p` boundedness implies real-valued `L^p → L^p` boundedness. -/
theorem weightedLpLpBounded_of_complex {m k : ℕ} {hk1 : 1 ≤ k} {hk : k ≤ m}
    {α μ₁ μ₂ ν₁ ν₂ : ℝ} {p : ℝ≥0∞}
    (hC : WeightedLpLpBoundedComplex m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p) :
    WeightedLpLpBounded m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p := by
  obtain ⟨C, hC0, hC_bound⟩ := hC
  refine ⟨C, hC0, fun {f} hf ↦ ?_⟩
  let fC : HypSpace m → ℂ := fun x ↦ (f x : ℂ)
  have hfC_sm : AEStronglyMeasurable fC (hypWeightMeasure m μ₁ μ₂) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hfC_eLp : weightedELpNormHyp m p μ₁ μ₂ fC = weightedELpNormHyp m p μ₁ μ₂ f :=
    eLpNorm_congr_norm_ae hfC_sm hf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by simp [fC])
  obtain ⟨hMemC, hBoundC⟩ := hC_bound (lt_of_eq_of_lt hfC_eLp hf.eLpNorm_lt_top)
  have hRC_eq : ∀ ξ : XiK m k,
      weightedKPlaneTransform hk1 α fC ξ = ((weightedKPlaneTransform hk1 α f ξ : ℝ) : ℂ) :=
    fun ξ ↦ by
      rw [weightedKPlaneTransform_def, weightedKPlaneTransform_def]
      by_cases hint : Integrable
          (fun x ↦ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) • f x)
          (xiKSubmanifoldMeasure hk1 ξ)
      · exact (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          simp [fC, Complex.real_smul])).trans (Complex.ofRealCLM.integral_comp_comm hint)
      · have hintC : ¬ Integrable (fun x ↦
            Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) • fC x)
            (xiKSubmanifoldMeasure hk1 ξ) := fun hC_int ↦
          hint ((Complex.reCLM.integrable_comp hC_int).congr
            (Filter.Eventually.of_forall fun x ↦ by simp [fC, Complex.real_smul]))
        rw [integral_undef hint, integral_undef hintC, Complex.ofReal_zero]
  have hR_sm : AEStronglyMeasurable (weightedKPlaneTransform hk1 α f)
      (xiKWeightMeasure m k hk ν₁ ν₂) :=
    (Complex.reCLM.continuous.comp_aestronglyMeasurable hMemC.aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun ξ ↦ by
        dsimp only [Function.comp_apply]; rw [hRC_eq ξ, Complex.reCLM_apply, Complex.ofReal_re])
  have hR_eLp : weightedELpNormXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α f) =
      weightedELpNormXiK m k hk p ν₁ ν₂ (weightedKPlaneTransform hk1 α fC) :=
    eLpNorm_congr_norm_ae hR_sm hMemC.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ by rw [hRC_eq ξ, Complex.norm_real])
  rw [hR_eLp, ← hfC_eLp]
  exact ⟨lt_of_eq_of_lt hR_eLp hMemC.eLpNorm_lt_top, hBoundC⟩

/-- Complex-valued `L^p → L^p` weighted boundedness in the intermediate weight regime. -/
theorem weightedLpLpBoundedComplex_partA {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ : ℝ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hp_le : (α + 1) * p.toReal ≤ μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) + 1)
    (hnec : LpLpNecessaryConditions m k α μ₁ μ₂ ν₁ ν₂ p.toReal)
    (hν_lo : p.toReal - ((m + 1 : ℕ) : ℝ) - 1 < ν₁ + ν₂)
    (hν_hi : ν₁ + ν₂ < p.toReal * (α + 1) - ((m + 1 : ℕ) : ℝ) - 1) :
    WeightedLpLpBoundedComplex m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p :=
  ⟨lpBoundedSharpConstA m k α ν₁ ν₂ p.toReal,
    (lpBoundedSharpConstA_pos hk1 (ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp_top)
      hnec.1 hν_hi).le,
    fun {f} hf ↦ by
      have h := lpLpBoundedness_partA_sharp hk1 hk hp1 hp_top hp_le hnec hν_lo hν_hi hf
      exact ⟨h.1, h.2.1⟩⟩

/-- Real-valued `L^p → L^p` weighted boundedness in the intermediate weight regime. -/
theorem weightedLpLpBounded_partA {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ : ℝ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hp_le : (α + 1) * p.toReal ≤ μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) + 1)
    (hnec : LpLpNecessaryConditions m k α μ₁ μ₂ ν₁ ν₂ p.toReal)
    (hν_lo : p.toReal - ((m + 1 : ℕ) : ℝ) - 1 < ν₁ + ν₂)
    (hν_hi : ν₁ + ν₂ < p.toReal * (α + 1) - ((m + 1 : ℕ) : ℝ) - 1) :
    WeightedLpLpBounded m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p :=
  weightedLpLpBounded_of_complex
    (weightedLpLpBoundedComplex_partA hk1 hk hp1 hp_top hp_le hnec hν_lo hν_hi)

/-- Complex-valued `L^p → L^p` weighted boundedness in the low-weight regime. -/
theorem weightedLpLpBoundedComplex_partB {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ : ℝ} (hα : 1 ≤ α) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hp_le : (α + 1) * p.toReal ≤ μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) + 1)
    (hnec : LpLpNecessaryConditions m k α μ₁ μ₂ ν₁ ν₂ p.toReal)
    (hν_hi : ν₁ + ν₂ ≤ p.toReal - ((m + 1 : ℕ) : ℝ) - 1) :
    WeightedLpLpBoundedComplex m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p :=
  ⟨lpBoundedSharpConstB m k α ν₁ p.toReal,
    (lpBoundedSharpConstB_pos hk1 (zero_lt_one.trans_le hα)
      (ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp_top) hnec.1).le,
    fun {f} hf ↦ by
      have h := lpLpBoundedness_partB_sharp hk1 hk hα hp1 hp_top hp_le hnec hν_hi hf
      exact ⟨h.1, h.2.1⟩⟩

/-- Real-valued `L^p → L^p` weighted boundedness in the low-weight regime. -/
theorem weightedLpLpBounded_partB {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ : ℝ} (hα : 1 ≤ α) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hp_le : (α + 1) * p.toReal ≤ μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) + 1)
    (hnec : LpLpNecessaryConditions m k α μ₁ μ₂ ν₁ ν₂ p.toReal)
    (hν_hi : ν₁ + ν₂ ≤ p.toReal - ((m + 1 : ℕ) : ℝ) - 1) :
    WeightedLpLpBounded m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p :=
  weightedLpLpBounded_of_complex
    (weightedLpLpBoundedComplex_partB hk1 hk hα hp1 hp_top hp_le hnec hν_hi)

end Papers.arxiv_2610_39502

end
