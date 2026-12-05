module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Malandii, Stan Uryasev, "Biased Mean
   Quadrangle and Applications", arXiv:2603.26901 (v1), https://arxiv.org/abs/2603.26901.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Minimax.SionMinimax
public import PaperLib.Probability.Decision.RiskMeasure
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.Convex.Subdifferential

/-!
# Core Definitions for the Biased Mean Quadrangle

This module sets up the foundational definitions and basic algebraic/analytic calculus on
`Lp ℝ 1 P` for the Risk Quadrangle framework, the Quantile Quadrangle, the Superexpectation
functional, and the Biased Mean Quadrangle (BMQ).

## Main declarations

* `Papers.arxiv_2603_26901.posPart`, `Papers.arxiv_2603_26901.negPart`: positive and negative
  parts `x₊ = max 0 x` and `x₋ = max 0 (-x)` on `ℝ`.
* `Papers.arxiv_2603_26901.l1Mean`, `Papers.arxiv_2603_26901.l1PosPartMean`,
  `Papers.arxiv_2603_26901.l1NegPartMean`: expectation and partial moments on `Lp ℝ 1 P`.
* `Papers.arxiv_2603_26901.varLower`, `Papers.arxiv_2603_26901.varUpper`,
  `Papers.arxiv_2603_26901.varInterval`, `Papers.arxiv_2603_26901.cvar`,
  `Papers.arxiv_2603_26901.cvarScaled`: Value-at-Risk interval endpoints and Conditional
  Value-at-Risk on `Lp ℝ 1 P` bridged to `TauCeti.Probability.Quantile` and
  `PaperLib.Probability.Decision.RiskMeasure`.
* `Papers.arxiv_2603_26901.superExp`: the Rockafellar–Royset superexpectation functional
  `E_X(x) = 𝔼[(X - x)₊] + x`.
* `Papers.arxiv_2603_26901.fenchelTransform`: 1D Fenchel–Legendre transform bridged to
  `TauCeti.fenchelConjugate`.
* `Papers.arxiv_2603_26901.IsRiskQuadrangle`, `Papers.arxiv_2603_26901.IsRegularRiskQuadrangle`,
  `Papers.arxiv_2603_26901.IsSubregularRiskQuadrangle`,
  `Papers.arxiv_2603_26901.IsCoherentRiskQuadrangle`: risk quadrangle axioms (Q1)–(Q4),
  regularity, subregularity, and coherence.
* `Papers.arxiv_2603_26901.quantileRisk`, `Papers.arxiv_2603_26901.quantileDeviation`,
  `Papers.arxiv_2603_26901.quantileRegret`, `Papers.arxiv_2603_26901.quantileError`,
  `Papers.arxiv_2603_26901.quantileStatistic`: components of the Quantile Quadrangle.
* `Papers.arxiv_2603_26901.bmqStatistic`, `Papers.arxiv_2603_26901.bmqRisk`,
  `Papers.arxiv_2603_26901.bmqDeviation`, `Papers.arxiv_2603_26901.bmqRegret`,
  `Papers.arxiv_2603_26901.bmqError`: components of the Biased Mean Quadrangle.

## Source correspondence

* `\label{var}`, `\label{quantile+}` (`main.tex:439-464`): `varLower`, `varUpper`, `varInterval`.
* `\label{cvar}` (`main.tex:466-479`): `cvar`, `cvarScaled`.
* `\label{regular risk measure}`–`\label{def:subregquadrangle}` (`main.tex:491-546`):
  `IsRegularRisk`, `IsRegularDeviation`, `IsRegularRegret`, `IsRegularError`,
  `IsRiskQuadrangle`, `IsRegularRiskQuadrangle`, `IsSubregularRiskQuadrangle`,
  `IsCoherentRiskQuadrangle`.
* `\label{remark proj cert}` (`main.tex:547-552`): `isRiskQuadrangle_of_proj_center`.
* `\label{diag 2}` (`main.tex:554-579`): `quantileStatistic`, `quantileRisk`, `quantileDeviation`,
  `quantileRegret`, `quantileError`.
* `\label{superexp}` (`main.tex:593-596`) & Definition 2.11 (`main.tex:603-609`): `superExp`,
  `fenchelTransform`.
* `\label{diag 3}` (`main.tex:636-655`): `bmqStatistic`, `bmqRisk`, `bmqDeviation`, `bmqRegret`,
  `bmqError`.

## Formalization Notes

* Definition 2.9 (`\label{def:subregquadrangle}`, `main.tex:541`) swaps the positivity domains of
  `D` and `V`, writing `R(λ X) > 𝔼[λ X], V(λ X) > 𝔼[λ X]` for non-constant `X` and
  `D(λ X) > 0, E(λ X) > 0` for non-zero `X`. Since `D(C) = 0` for constant `C`
  (`bmqDeviation_l1Const`), strict positivity of `D` applies to non-constant `X` while strict
  positivity of `V - 𝔼` applies to non-zero `X` (`IsSubregularRiskQuadrangle`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2603_26901

/-! ### Positive and negative parts on `ℝ` -/

section RealParts

/-- Positive part `x₊ = max 0 x` of a real number `x`. -/
def posPart (x : ℝ) : ℝ := max 0 x

/-- Definitional equality for `posPart`. -/
lemma posPart_def : posPart = fun x : ℝ ↦ max 0 x := by rfl

/-- Pointwise evaluation of `posPart`. -/
@[simp, grind =] lemma posPart_apply (x : ℝ) : posPart x = max 0 x := by rfl

/-- Negative part `x₋ = max 0 (-x)` of a real number `x`. -/
def negPart (x : ℝ) : ℝ := max 0 (-x)

/-- Definitional equality for `negPart`. -/
lemma negPart_def : negPart = fun x : ℝ ↦ max 0 (-x) := by rfl

/-- Pointwise evaluation of `negPart`. -/
@[simp, grind =] lemma negPart_apply (x : ℝ) : negPart x = max 0 (-x) := by rfl

lemma posPart_nonneg (x : ℝ) : 0 ≤ posPart x := le_max_left 0 x

lemma negPart_nonneg (x : ℝ) : 0 ≤ negPart x := le_max_left 0 (-x)

lemma posPart_zero : posPart 0 = 0 := by simp

lemma negPart_zero : negPart 0 = 0 := by simp

lemma posPart_sub_negPart (x : ℝ) : posPart x - negPart x = x := by
  simp only [posPart_apply, negPart_apply]
  rcases le_total 0 x with hx | hx
  · rw [max_eq_right hx, max_eq_left (by linarith), sub_zero]
  · rw [max_eq_left hx, max_eq_right (by linarith), zero_sub, neg_neg]

lemma posPart_add_negPart (x : ℝ) : posPart x + negPart x = |x| := by
  simp only [posPart_apply, negPart_apply]
  rcases le_total 0 x with hx | hx
  · rw [max_eq_right hx, max_eq_left (by linarith), add_zero, abs_of_nonneg hx]
  · rw [max_eq_left hx, max_eq_right (by linarith), zero_add, abs_of_nonpos hx]

lemma negPart_neg (x : ℝ) : negPart (-x) = posPart x := by
  simp [posPart_apply, negPart_apply]

lemma posPart_neg (x : ℝ) : posPart (-x) = negPart x := by
  simp [posPart_apply, negPart_apply]

lemma posPart_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : posPart (c * x) = c * posPart x := by
  simp only [posPart_apply]
  rw [← mul_zero c, ← mul_max_of_nonneg 0 x hc, mul_zero]

lemma negPart_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : negPart (c * x) = c * negPart x := by
  rw [← posPart_neg, ← mul_neg, posPart_smul_of_nonneg hc, posPart_neg]

lemma posPart_add_le (x y : ℝ) : posPart (x + y) ≤ posPart x + posPart y := by
  simp only [posPart_apply]
  exact max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
    (add_le_add (le_max_right _ _) (le_max_right _ _))

lemma negPart_add_le (x y : ℝ) : negPart (x + y) ≤ negPart x + negPart y := by
  rw [← posPart_neg, neg_add, ← posPart_neg, ← posPart_neg]
  exact posPart_add_le (-x) (-y)

lemma abs_posPart_sub_posPart_le (x y : ℝ) : |posPart x - posPart y| ≤ |x - y| := by
  rw [abs_sub_le_iff]
  constructor
  · have h1 : posPart x = posPart ((x - y) + y) := by ring_nf
    linarith [posPart_add_le (x - y) y, show posPart (x - y) ≤ |x - y| from
      max_le (abs_nonneg _) (le_abs_self _)]
  · have h2 : posPart y = posPart ((y - x) + x) := by ring_nf
    rw [abs_sub_comm]
    linarith [posPart_add_le (y - x) x, show posPart (y - x) ≤ |y - x| from
      max_le (abs_nonneg _) (le_abs_self _)]

lemma abs_negPart_sub_negPart_le (x y : ℝ) : |negPart x - negPart y| ≤ |x - y| := by
  rw [← posPart_neg, ← posPart_neg]
  exact (abs_posPart_sub_posPart_le (-x) (-y)).trans_eq (by rw [neg_sub_neg, abs_sub_comm])

lemma max_eq_half_add_half_abs (a b : ℝ) : max a b = (a + b) / 2 + |a - b| / 2 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

end RealParts

/-! ### Expectation and partial moments on `Lp ℝ 1 P` -/

section L1Moments

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

/-- Expectation functional `𝔼[X] = ∫ ω, X ω ∂P` on `Lp ℝ 1 P`. -/
noncomputable def l1Mean (X : Lp ℝ 1 P) : ℝ := ∫ ω, X ω ∂P

/-- Definitional equality for `l1Mean`. -/
lemma l1Mean_def : l1Mean P = fun X : Lp ℝ 1 P ↦ ∫ ω, X ω ∂P := by rfl

/-- Pointwise evaluation of `l1Mean`. -/
@[simp, grind =] lemma l1Mean_apply (X : Lp ℝ 1 P) : l1Mean P X = ∫ ω, X ω ∂P := by rfl

/-- Constant element `C` in `Lp ℝ 1 P` (finite measure space). -/
noncomputable def l1Const [IsFiniteMeasure P] (C : ℝ) : Lp ℝ 1 P := Lp.const 1 P C

/-- Definitional equality for `l1Const`. -/
lemma l1Const_def [IsFiniteMeasure P] : l1Const P = fun C : ℝ ↦ Lp.const 1 P C := by rfl

/-- Pointwise evaluation of `l1Const`. -/
@[simp, grind =] lemma l1Const_apply [IsFiniteMeasure P] (C : ℝ) :
    l1Const P C = Lp.const 1 P C := by rfl

/-- Positive-part partial moment `𝔼[X₊]` on `Lp ℝ 1 P`. -/
noncomputable def l1PosPartMean (X : Lp ℝ 1 P) : ℝ := ∫ ω, posPart (X ω) ∂P

/-- Definitional equality for `l1PosPartMean`. -/
lemma l1PosPartMean_def : l1PosPartMean P = fun X : Lp ℝ 1 P ↦ ∫ ω, posPart (X ω) ∂P := by rfl

/-- Pointwise evaluation of `l1PosPartMean`. -/
@[simp, grind =] lemma l1PosPartMean_apply (X : Lp ℝ 1 P) :
    l1PosPartMean P X = ∫ ω, posPart (X ω) ∂P := by rfl

/-- Negative-part partial moment `𝔼[X₋]` on `Lp ℝ 1 P`. -/
noncomputable def l1NegPartMean (X : Lp ℝ 1 P) : ℝ := ∫ ω, negPart (X ω) ∂P

/-- Definitional equality for `l1NegPartMean`. -/
lemma l1NegPartMean_def : l1NegPartMean P = fun X : Lp ℝ 1 P ↦ ∫ ω, negPart (X ω) ∂P := by rfl

/-- Pointwise evaluation of `l1NegPartMean`. -/
@[simp, grind =] lemma l1NegPartMean_apply (X : Lp ℝ 1 P) :
    l1NegPartMean P X = ∫ ω, negPart (X ω) ∂P := by rfl

lemma integrable_posPart_of_integrable {f : Ω → ℝ} (hf : Integrable f P) :
    Integrable (fun ω ↦ posPart (f ω)) P := by
  have h : (fun ω ↦ posPart (f ω)) = fun ω ↦ max (0 : ℝ) (f ω) := by rfl
  rw [h]
  exact (integrable_zero Ω ℝ P).sup hf

lemma integrable_negPart_of_integrable {f : Ω → ℝ} (hf : Integrable f P) :
    Integrable (fun ω ↦ negPart (f ω)) P :=
  integrable_posPart_of_integrable P hf.neg

lemma integrable_posPart_coeFn (X : Lp ℝ 1 P) : Integrable (fun ω ↦ posPart (X ω)) P :=
  integrable_posPart_of_integrable P (L1.integrable_coeFn X)

lemma integrable_negPart_coeFn (X : Lp ℝ 1 P) : Integrable (fun ω ↦ negPart (X ω)) P :=
  integrable_negPart_of_integrable P (L1.integrable_coeFn X)

lemma l1PosPartMean_nonneg (X : Lp ℝ 1 P) : 0 ≤ l1PosPartMean P X :=
  integral_nonneg fun ω ↦ posPart_nonneg (X ω)

lemma l1NegPartMean_nonneg (X : Lp ℝ 1 P) : 0 ≤ l1NegPartMean P X :=
  integral_nonneg fun ω ↦ negPart_nonneg (X ω)

lemma l1Mean_zero : l1Mean P 0 = 0 := by
  rw [l1Mean_apply]
  exact (integral_congr_ae (Lp.coeFn_zero ℝ 1 P)).trans (by simp)

lemma l1PosPartMean_zero : l1PosPartMean P 0 = 0 := by
  rw [l1PosPartMean_apply]
  have hae : (fun ω ↦ posPart ((0 : Lp ℝ 1 P) ω)) =ᵐ[P] 0 := by
    filter_upwards [Lp.coeFn_zero ℝ 1 P] with ω hω
    rw [hω, Pi.zero_apply, posPart_zero]
  exact (integral_congr_ae hae).trans (by simp)

lemma l1NegPartMean_zero : l1NegPartMean P 0 = 0 := by
  rw [l1NegPartMean_apply]
  have hae : (fun ω ↦ negPart ((0 : Lp ℝ 1 P) ω)) =ᵐ[P] 0 := by
    filter_upwards [Lp.coeFn_zero ℝ 1 P] with ω hω
    rw [hω, Pi.zero_apply, negPart_zero]
  exact (integral_congr_ae hae).trans (by simp)

lemma l1Mean_l1Const [IsProbabilityMeasure P] (C : ℝ) :
    l1Mean P (l1Const P C) = C := by
  rw [l1Mean_apply, l1Const_apply]
  have hae : ((Lp.const 1 P C : Lp ℝ 1 P) : Ω → ℝ) =ᵐ[P] fun _ ↦ C := Lp.coeFn_const 1 P C
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

lemma l1Mean_add (X Y : Lp ℝ 1 P) : l1Mean P (X + Y) = l1Mean P X + l1Mean P Y := by
  simp only [l1Mean_apply]
  rw [← integral_add (L1.integrable_coeFn X) (L1.integrable_coeFn Y)]
  exact integral_congr_ae (Lp.coeFn_add X Y)

lemma l1Mean_sub (X Y : Lp ℝ 1 P) : l1Mean P (X - Y) = l1Mean P X - l1Mean P Y := by
  simp only [l1Mean_apply]
  rw [← integral_sub (L1.integrable_coeFn X) (L1.integrable_coeFn Y)]
  exact integral_congr_ae (Lp.coeFn_sub X Y)

lemma l1Mean_smul (c : ℝ) (X : Lp ℝ 1 P) : l1Mean P (c • X) = c * l1Mean P X := by
  simp only [l1Mean_apply]
  rw [integral_congr_ae (Lp.coeFn_smul c X)]
  simpa [smul_eq_mul] using integral_const_mul c (fun ω ↦ X ω)

lemma l1Mean_neg (X : Lp ℝ 1 P) : l1Mean P (-X) = -l1Mean P X := by
  simpa using l1Mean_smul P (-1) X

lemma l1Mean_eq_posPart_sub_negPart (X : Lp ℝ 1 P) :
    l1Mean P X = l1PosPartMean P X - l1NegPartMean P X := by
  rw [l1Mean_apply, l1PosPartMean_apply, l1NegPartMean_apply,
    ← integral_sub (integrable_posPart_coeFn P X) (integrable_negPart_coeFn P X)]
  congr 1 with ω
  exact (posPart_sub_negPart (X ω)).symm

lemma l1Norm_eq_posPart_add_negPart (X : Lp ℝ 1 P) :
    ‖X‖ = l1PosPartMean P X + l1NegPartMean P X := by
  rw [L1.norm_eq_integral_norm, l1PosPartMean_apply, l1NegPartMean_apply,
    ← integral_add (integrable_posPart_coeFn P X) (integrable_negPart_coeFn P X)]
  congr 1 with ω
  rw [Real.norm_eq_abs, posPart_add_negPart]

lemma l1PosPartMean_neg (X : Lp ℝ 1 P) : l1PosPartMean P (-X) = l1NegPartMean P X := by
  rw [l1PosPartMean_apply, l1NegPartMean_apply]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg X] with ω hω
  rw [hω, Pi.neg_apply, posPart_neg]

lemma l1NegPartMean_neg (X : Lp ℝ 1 P) : l1NegPartMean P (-X) = l1PosPartMean P X := by
  rw [l1NegPartMean_apply, l1PosPartMean_apply]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg X] with ω hω
  rw [hω, Pi.neg_apply, negPart_neg]

lemma l1PosPartMean_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (X : Lp ℝ 1 P) :
    l1PosPartMean P (c • X) = c * l1PosPartMean P X := by
  rw [l1PosPartMean_apply, l1PosPartMean_apply, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c X] with ω hω
  rw [hω, Pi.smul_apply, smul_eq_mul, posPart_smul_of_nonneg hc]

lemma l1NegPartMean_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (X : Lp ℝ 1 P) :
    l1NegPartMean P (c • X) = c * l1NegPartMean P X := by
  rw [← l1PosPartMean_neg, ← smul_neg, l1PosPartMean_smul_of_nonneg P hc, l1PosPartMean_neg]

lemma l1PosPartMean_add_le (X Y : Lp ℝ 1 P) :
    l1PosPartMean P (X + Y) ≤ l1PosPartMean P X + l1PosPartMean P Y := by
  rw [l1PosPartMean_apply, l1PosPartMean_apply, l1PosPartMean_apply,
    ← integral_add (integrable_posPart_coeFn P X) (integrable_posPart_coeFn P Y)]
  refine integral_mono_ae (integrable_posPart_coeFn P (X + Y))
    ((integrable_posPart_coeFn P X).add (integrable_posPart_coeFn P Y)) ?_
  filter_upwards [Lp.coeFn_add X Y] with ω hω
  rw [hω]
  exact posPart_add_le (X ω) (Y ω)

lemma l1NegPartMean_add_le (X Y : Lp ℝ 1 P) :
    l1NegPartMean P (X + Y) ≤ l1NegPartMean P X + l1NegPartMean P Y := by
  rw [← l1PosPartMean_neg, neg_add, ← l1PosPartMean_neg, ← l1PosPartMean_neg]
  exact l1PosPartMean_add_le P (-X) (-Y)

lemma lipschitzWith_l1PosPartMean : LipschitzWith 1 (l1PosPartMean P) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro X Y
  rw [NNReal.coe_one, one_mul, Real.dist_eq, l1PosPartMean_apply, l1PosPartMean_apply,
    ← integral_sub (integrable_posPart_coeFn P X) (integrable_posPart_coeFn P Y),
    dist_eq_norm, L1.norm_eq_integral_norm]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
    ((integrable_posPart_coeFn P X).sub (integrable_posPart_coeFn P Y)).norm
    (L1.integrable_coeFn (X - Y)).norm ?_)
  filter_upwards [Lp.coeFn_sub X Y] with ω hω
  simp only [Real.norm_eq_abs, Pi.sub_apply, hω]
  exact abs_posPart_sub_posPart_le (X ω) (Y ω)

lemma lipschitzWith_l1NegPartMean : LipschitzWith 1 (l1NegPartMean P) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro X Y
  have hdist : dist (-X) (-Y) = dist X Y := by
    rw [dist_eq_norm, dist_eq_norm, show -X - -Y = -(X - Y) by abel, norm_neg]
  rw [NNReal.coe_one, one_mul, ← hdist, ← l1PosPartMean_neg, ← l1PosPartMean_neg]
  simpa using (lipschitzWith_l1PosPartMean P).dist_le_mul (-X) (-Y)

lemma lipschitzWith_l1Mean : LipschitzWith 1 (l1Mean P) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro X Y
  rw [NNReal.coe_one, one_mul, Real.dist_eq, ← l1Mean_sub, l1Mean_apply, dist_eq_norm,
    L1.norm_eq_integral_norm]
  exact norm_integral_le_integral_norm (fun ω ↦ (X - Y) ω)

lemma convexOn_l1PosPartMean : ConvexOn ℝ Set.univ (l1PosPartMean P) := by
  refine ⟨convex_univ, fun X _ Y _ a b ha hb _ ↦ ?_⟩
  calc l1PosPartMean P (a • X + b • Y)
      ≤ l1PosPartMean P (a • X) + l1PosPartMean P (b • Y) := l1PosPartMean_add_le P _ _
    _ = a * l1PosPartMean P X + b * l1PosPartMean P Y := by
        rw [l1PosPartMean_smul_of_nonneg P ha, l1PosPartMean_smul_of_nonneg P hb]
    _ = a • l1PosPartMean P X + b • l1PosPartMean P Y := rfl

lemma convexOn_l1NegPartMean : ConvexOn ℝ Set.univ (l1NegPartMean P) := by
  refine ⟨convex_univ, fun X _ Y _ a b ha hb _ ↦ ?_⟩
  calc l1NegPartMean P (a • X + b • Y)
      ≤ l1NegPartMean P (a • X) + l1NegPartMean P (b • Y) := l1NegPartMean_add_le P _ _
    _ = a * l1NegPartMean P X + b * l1NegPartMean P Y := by
        rw [l1NegPartMean_smul_of_nonneg P ha, l1NegPartMean_smul_of_nonneg P hb]
    _ = a • l1NegPartMean P X + b • l1NegPartMean P Y := rfl

end L1Moments

/-! ### VaR, CVaR, Superexpectation, and Fenchel–Legendre transform -/

section VaRCVaRSuperExp

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

/-- Lower Value-at-Risk `VaR_α⁻(X)` of `X : Lp ℝ 1 P` at level `α`. -/
noncomputable def varLower (α : ℝ) (X : Lp ℝ 1 P) : ℝ := rvValueAtRisk P α X

/-- Definitional equality for `varLower`. -/
lemma varLower_def (α : ℝ) : varLower P α = fun X : Lp ℝ 1 P ↦ rvValueAtRisk P α X := by rfl

/-- Pointwise evaluation of `varLower`. -/
@[simp, grind =] lemma varLower_apply (α : ℝ) (X : Lp ℝ 1 P) :
    varLower P α X = rvValueAtRisk P α X := by rfl

/-- Upper Value-at-Risk `VaR_α⁺(X)` of `X : Lp ℝ 1 P` at level `α`. -/
noncomputable def varUpper (α : ℝ) (X : Lp ℝ 1 P) : ℝ := (P.map X).upperQuantile α

/-- Definitional equality for `varUpper`. -/
lemma varUpper_def (α : ℝ) :
    varUpper P α = fun X : Lp ℝ 1 P ↦ (P.map X).upperQuantile α := by rfl

/-- Pointwise evaluation of `varUpper`. -/
@[simp, grind =] lemma varUpper_apply (α : ℝ) (X : Lp ℝ 1 P) :
    varUpper P α X = (P.map X).upperQuantile α := by rfl

/-- Value-at-Risk interval `VaR_α(X) = [VaR_α⁻(X), VaR_α⁺(X)]` for `α ∈ (0, 1)`. -/
noncomputable def varInterval (α : ℝ) (X : Lp ℝ 1 P) : Set ℝ :=
  Set.Icc (varLower P α X) (varUpper P α X)

/-- Definitional equality for `varInterval`. -/
lemma varInterval_def (α : ℝ) (X : Lp ℝ 1 P) :
    varInterval P α X = Set.Icc (varLower P α X) (varUpper P α X) := by rfl

/-- Membership characterization for `varInterval`. -/
@[simp, grind =] lemma mem_varInterval_iff {α : ℝ} {X : Lp ℝ 1 P} {z : ℝ} :
    z ∈ varInterval P α X ↔ varLower P α X ≤ z ∧ z ≤ varUpper P α X := Iff.rfl

/-- Conditional Value-at-Risk `CVaR_α(X)` on `Lp ℝ 1 P` for `α ∈ [0, 1)`. -/
noncomputable def cvar (α : ℝ) (X : Lp ℝ 1 P) : ℝ := l1ExpectedShortfall P α X

/-- Definitional equality for `cvar`. -/
lemma cvar_def (α : ℝ) : cvar P α = l1ExpectedShortfall P α := by rfl

/-- Pointwise evaluation of `cvar`. -/
@[simp, grind =] lemma cvar_apply (α : ℝ) (X : Lp ℝ 1 P) :
    cvar P α X = l1ExpectedShortfall P α X := by rfl

/-- Continuous tail-integral `(1 - α) * CVaR_α(X) = ∫ u in Ioo α 1, (P.map X).quantile u`,
well-defined on all of `α ∈ [0, 1]` including `α = 1` (where it vanishes). -/
noncomputable def cvarScaled (α : ℝ) (X : Lp ℝ 1 P) : ℝ :=
  ∫ u in Set.Ioo α 1, (P.map X).quantile u

/-- Definitional equality for `cvarScaled`. -/
lemma cvarScaled_def (α : ℝ) :
    cvarScaled P α = fun X : Lp ℝ 1 P ↦ ∫ u in Set.Ioo α 1, (P.map X).quantile u := by rfl

/-- Pointwise evaluation of `cvarScaled`. -/
@[simp, grind =] lemma cvarScaled_apply (α : ℝ) (X : Lp ℝ 1 P) :
    cvarScaled P α X = ∫ u in Set.Ioo α 1, (P.map X).quantile u := by rfl

lemma cvarScaled_eq_mul_cvar {α : ℝ} (hα : α ≠ 1) (X : Lp ℝ 1 P) :
    cvarScaled P α X = (1 - α) * cvar P α X := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  rw [cvarScaled_apply, cvar_apply, l1ExpectedShortfall_apply, rvExpectedShortfall_apply,
    expectedShortfall_apply, mul_inv_cancel_left₀ h1α]

lemma cvarScaled_one (X : Lp ℝ 1 P) : cvarScaled P 1 X = 0 := by
  simp [cvarScaled_apply]

lemma cvarScaled_zero [IsProbabilityMeasure P] (X : Lp ℝ 1 P) :
    cvarScaled P 0 X = l1Mean P X := by
  rw [cvarScaled_eq_mul_cvar P zero_ne_one, sub_zero, one_mul, cvar_apply,
    l1ExpectedShortfall_apply, rvExpectedShortfall_apply, expectedShortfall_zero, l1Mean_apply]
  exact integral_map (L1.aemeasurable_coeFn X) aestronglyMeasurable_id

/-- The superexpectation function `E_X(x) = 𝔼[(X - x)₊] + x` on `Lp ℝ 1 P`. -/
noncomputable def superExp [IsFiniteMeasure P] (X : Lp ℝ 1 P) (x : ℝ) : ℝ :=
  l1PosPartMean P (X - l1Const P x) + x

/-- Definitional equality for `superExp`. -/
lemma superExp_def [IsFiniteMeasure P] (X : Lp ℝ 1 P) :
    superExp P X = fun x : ℝ ↦ l1PosPartMean P (X - l1Const P x) + x := by rfl

/-- Pointwise evaluation of `superExp`. -/
@[simp, grind =] lemma superExp_apply [IsFiniteMeasure P] (X : Lp ℝ 1 P) (x : ℝ) :
    superExp P X x = l1PosPartMean P (X - l1Const P x) + x := by rfl

/-- 1D Fenchel–Legendre transform `f*(α) = sup_{x ∈ ℝ} (α * x - f x)` via
`TauCeti.fenchelConjugate`. -/
noncomputable def fenchelTransform (f : ℝ → EReal) (α : ℝ) : EReal :=
  TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) f α

/-- Definitional equality for `fenchelTransform`. -/
lemma fenchelTransform_def (f : ℝ → EReal) :
    fenchelTransform f = TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) f := by rfl

/-- Pointwise evaluation of `fenchelTransform`. -/
@[simp, grind =] lemma fenchelTransform_apply (f : ℝ → EReal) (α : ℝ) :
    fenchelTransform f α = ⨆ x : ℝ, (((x * α : ℝ) : EReal) - f x) :=
  TauCeti.fenchelConjugate_apply (LinearMap.mul ℝ ℝ) f α

end VaRCVaRSuperExp

/-! ### Risk Quadrangle Definitions and Remark 1 -/

section RiskQuadrangleDefs

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

/-- A functional `R : Lp ℝ 1 P → ℝ` is a regular measure of risk (Definition 2.3):
continuous, convex, `R(C) = C` for constants `C`, and `R(X) > 𝔼[X]` for non-constant `X`. -/
def IsRegularRisk [IsFiniteMeasure P] (R : Lp ℝ 1 P → ℝ) : Prop :=
  Continuous R ∧ ConvexOn ℝ Set.univ R ∧
    (∀ C : ℝ, R (l1Const P C) = C) ∧
    (∀ X : Lp ℝ 1 P, (∀ C : ℝ, X ≠ l1Const P C) → l1Mean P X < R X)

@[simp, grind =] lemma isRegularRisk_iff [IsFiniteMeasure P] {R : Lp ℝ 1 P → ℝ} :
    IsRegularRisk P R ↔
      Continuous R ∧ ConvexOn ℝ Set.univ R ∧
        (∀ C : ℝ, R (l1Const P C) = C) ∧
        (∀ X : Lp ℝ 1 P, (∀ C : ℝ, X ≠ l1Const P C) → l1Mean P X < R X) := Iff.rfl

/-- A functional `D : Lp ℝ 1 P → ℝ` is a regular measure of deviation (Definition 2.5):
continuous, convex, `D(C) = 0` for constants `C`, and `D(X) > 0` for non-constant `X`. -/
def IsRegularDeviation [IsFiniteMeasure P] (D : Lp ℝ 1 P → ℝ) : Prop :=
  Continuous D ∧ ConvexOn ℝ Set.univ D ∧
    (∀ C : ℝ, D (l1Const P C) = 0) ∧
    (∀ X : Lp ℝ 1 P, (∀ C : ℝ, X ≠ l1Const P C) → 0 < D X)

@[simp, grind =] lemma isRegularDeviation_iff [IsFiniteMeasure P] {D : Lp ℝ 1 P → ℝ} :
    IsRegularDeviation P D ↔
      Continuous D ∧ ConvexOn ℝ Set.univ D ∧
        (∀ C : ℝ, D (l1Const P C) = 0) ∧
        (∀ X : Lp ℝ 1 P, (∀ C : ℝ, X ≠ l1Const P C) → 0 < D X) := Iff.rfl

/-- A functional `V : Lp ℝ 1 P → ℝ` is a regular measure of regret (Definition 2.6):
continuous, convex, `V(0) = 0`, and `V(X) > 𝔼[X]` for `X ≠ 0`. -/
def IsRegularRegret (V : Lp ℝ 1 P → ℝ) : Prop :=
  Continuous V ∧ ConvexOn ℝ Set.univ V ∧ V 0 = 0 ∧ (∀ X : Lp ℝ 1 P, X ≠ 0 → l1Mean P X < V X)

@[simp, grind =] lemma isRegularRegret_iff {V : Lp ℝ 1 P → ℝ} :
    IsRegularRegret P V ↔
      Continuous V ∧ ConvexOn ℝ Set.univ V ∧ V 0 = 0 ∧
        (∀ X : Lp ℝ 1 P, X ≠ 0 → l1Mean P X < V X) := Iff.rfl

/-- A functional `E : Lp ℝ 1 P → ℝ` is a regular measure of error (Definition 2.7):
continuous, convex, `E(0) = 0`, and `E(X) > 0` for `X ≠ 0`. -/
def IsRegularError (E : Lp ℝ 1 P → ℝ) : Prop :=
  Continuous E ∧ ConvexOn ℝ Set.univ E ∧ E 0 = 0 ∧ (∀ X : Lp ℝ 1 P, X ≠ 0 → 0 < E X)

@[simp, grind =] lemma isRegularError_iff {E : Lp ℝ 1 P → ℝ} :
    IsRegularError P E ↔
      Continuous E ∧ ConvexOn ℝ Set.univ E ∧ E 0 = 0 ∧ (∀ X : Lp ℝ 1 P, X ≠ 0 → 0 < E X) := Iff.rfl

/-- Risk quadrangle relationship formulae (Q1)–(Q4) with set-valued statistic `S`
(Definition 2.8). -/
def IsRiskQuadrangle [IsFiniteMeasure P] (R D V E : Lp ℝ 1 P → ℝ)
    (S : Lp ℝ 1 P → Set ℝ) : Prop :=
  (∀ X : Lp ℝ 1 P, IsGLB (Set.range fun C : ℝ ↦ E (X - l1Const P C)) (D X)) ∧
  (∀ X : Lp ℝ 1 P, IsGLB (Set.range fun C : ℝ ↦ C + V (X - l1Const P C)) (R X)) ∧
  (∀ X : Lp ℝ 1 P, R X = D X + l1Mean P X ∧ V X = E X + l1Mean P X) ∧
  (∀ X : Lp ℝ 1 P,
    S X = {C : ℝ | IsMinOn (fun c : ℝ ↦ E (X - l1Const P c)) Set.univ C} ∧
    S X = {C : ℝ | IsMinOn (fun c : ℝ ↦ c + V (X - l1Const P c)) Set.univ C})

@[simp, grind =] lemma isRiskQuadrangle_iff [IsFiniteMeasure P] {R D V E : Lp ℝ 1 P → ℝ}
    {S : Lp ℝ 1 P → Set ℝ} :
    IsRiskQuadrangle P R D V E S ↔
      (∀ X : Lp ℝ 1 P, IsGLB (Set.range fun C : ℝ ↦ E (X - l1Const P C)) (D X)) ∧
      (∀ X : Lp ℝ 1 P, IsGLB (Set.range fun C : ℝ ↦ C + V (X - l1Const P C)) (R X)) ∧
      (∀ X : Lp ℝ 1 P, R X = D X + l1Mean P X ∧ V X = E X + l1Mean P X) ∧
      (∀ X : Lp ℝ 1 P,
        S X = {C : ℝ | IsMinOn (fun c : ℝ ↦ E (X - l1Const P c)) Set.univ C} ∧
        S X = {C : ℝ | IsMinOn (fun c : ℝ ↦ c + V (X - l1Const P c)) Set.univ C}) := Iff.rfl

/-- Regular risk quadrangle (Definition 2.8). -/
def IsRegularRiskQuadrangle [IsFiniteMeasure P] (R D V E : Lp ℝ 1 P → ℝ)
    (S : Lp ℝ 1 P → Set ℝ) : Prop :=
  IsRegularRisk P R ∧ IsRegularDeviation P D ∧ IsRegularRegret P V ∧ IsRegularError P E ∧
    IsRiskQuadrangle P R D V E S

@[simp, grind =] lemma isRegularRiskQuadrangle_iff [IsFiniteMeasure P] {R D V E : Lp ℝ 1 P → ℝ}
    {S : Lp ℝ 1 P → Set ℝ} :
    IsRegularRiskQuadrangle P R D V E S ↔
      IsRegularRisk P R ∧ IsRegularDeviation P D ∧ IsRegularRegret P V ∧ IsRegularError P E ∧
        IsRiskQuadrangle P R D V E S := Iff.rfl

/-- Subregular risk quadrangle (Definition 2.9): non-strict positivity/dominance everywhere,
strictness after positive scaling `λ > 0` (with corrected domains for `D` on non-constant `X` and
`V` on non-zero `X`), and quadrangle relations (Q1)–(Q4) with set-valued statistic `S`. -/
def IsSubregularRiskQuadrangle [IsFiniteMeasure P] (R D V E : Lp ℝ 1 P → ℝ)
    (S : Lp ℝ 1 P → Set ℝ) : Prop :=
  Continuous R ∧ ConvexOn ℝ Set.univ R ∧ (∀ C : ℝ, R (l1Const P C) = C) ∧
  (∀ X : Lp ℝ 1 P, l1Mean P X ≤ R X) ∧
  (∀ X : Lp ℝ 1 P, (∀ C : ℝ, X ≠ l1Const P C) → ∃ lam : ℝ, 0 < lam ∧
    l1Mean P (lam • X) < R (lam • X)) ∧
  Continuous D ∧ ConvexOn ℝ Set.univ D ∧ (∀ C : ℝ, D (l1Const P C) = 0) ∧
  (∀ X : Lp ℝ 1 P, 0 ≤ D X) ∧
  (∀ X : Lp ℝ 1 P, (∀ C : ℝ, X ≠ l1Const P C) → ∃ lam : ℝ, 0 < lam ∧ 0 < D (lam • X)) ∧
  Continuous V ∧ ConvexOn ℝ Set.univ V ∧ V 0 = 0 ∧
  (∀ X : Lp ℝ 1 P, l1Mean P X ≤ V X) ∧
  (∀ X : Lp ℝ 1 P, X ≠ 0 → ∃ lam : ℝ, 0 < lam ∧ l1Mean P (lam • X) < V (lam • X)) ∧
  Continuous E ∧ ConvexOn ℝ Set.univ E ∧ E 0 = 0 ∧
  (∀ X : Lp ℝ 1 P, 0 ≤ E X) ∧
  (∀ X : Lp ℝ 1 P, X ≠ 0 → ∃ lam : ℝ, 0 < lam ∧ 0 < E (lam • X)) ∧
  (∀ X : Lp ℝ 1 P, IsGLB (Set.range fun C : ℝ ↦ E (X - l1Const P C)) (D X)) ∧
  (∀ X : Lp ℝ 1 P, IsGLB (Set.range fun C : ℝ ↦ C + V (X - l1Const P C)) (R X)) ∧
  (∀ X : Lp ℝ 1 P, R X = D X + l1Mean P X ∧ V X = E X + l1Mean P X) ∧
  (∀ X : Lp ℝ 1 P,
    S X = {C : ℝ | IsMinOn (fun c : ℝ ↦ E (X - l1Const P c)) Set.univ C} ∧
    S X = {C : ℝ | IsMinOn (fun c : ℝ ↦ c + V (X - l1Const P c)) Set.univ C})

@[simp, grind =] lemma isSubregularRiskQuadrangle_iff [IsFiniteMeasure P] {R D V E : Lp ℝ 1 P → ℝ}
    {S : Lp ℝ 1 P → Set ℝ} :
    IsSubregularRiskQuadrangle P R D V E S ↔
      Continuous R ∧ ConvexOn ℝ Set.univ R ∧ (∀ C : ℝ, R (l1Const P C) = C) ∧
      (∀ X : Lp ℝ 1 P, l1Mean P X ≤ R X) ∧
      (∀ X : Lp ℝ 1 P, (∀ C : ℝ, X ≠ l1Const P C) → ∃ lam : ℝ, 0 < lam ∧
        l1Mean P (lam • X) < R (lam • X)) ∧
      Continuous D ∧ ConvexOn ℝ Set.univ D ∧ (∀ C : ℝ, D (l1Const P C) = 0) ∧
      (∀ X : Lp ℝ 1 P, 0 ≤ D X) ∧
      (∀ X : Lp ℝ 1 P, (∀ C : ℝ, X ≠ l1Const P C) → ∃ lam : ℝ, 0 < lam ∧ 0 < D (lam • X)) ∧
      Continuous V ∧ ConvexOn ℝ Set.univ V ∧ V 0 = 0 ∧
      (∀ X : Lp ℝ 1 P, l1Mean P X ≤ V X) ∧
      (∀ X : Lp ℝ 1 P, X ≠ 0 → ∃ lam : ℝ, 0 < lam ∧ l1Mean P (lam • X) < V (lam • X)) ∧
      Continuous E ∧ ConvexOn ℝ Set.univ E ∧ E 0 = 0 ∧
      (∀ X : Lp ℝ 1 P, 0 ≤ E X) ∧
      (∀ X : Lp ℝ 1 P, X ≠ 0 → ∃ lam : ℝ, 0 < lam ∧ 0 < E (lam • X)) ∧
      (∀ X : Lp ℝ 1 P, IsGLB (Set.range fun C : ℝ ↦ E (X - l1Const P C)) (D X)) ∧
      (∀ X : Lp ℝ 1 P, IsGLB (Set.range fun C : ℝ ↦ C + V (X - l1Const P C)) (R X)) ∧
      (∀ X : Lp ℝ 1 P, R X = D X + l1Mean P X ∧ V X = E X + l1Mean P X) ∧
      (∀ X : Lp ℝ 1 P,
        S X = {C : ℝ | IsMinOn (fun c : ℝ ↦ E (X - l1Const P c)) Set.univ C} ∧
        S X = {C : ℝ | IsMinOn (fun c : ℝ ↦ c + V (X - l1Const P c)) Set.univ C}) := Iff.rfl

/-- Coherent risk quadrangle (Definition 2.10). -/
def IsCoherentRiskQuadrangle [IsFiniteMeasure P] (R D V E : Lp ℝ 1 P → ℝ)
    (S : Lp ℝ 1 P → Set ℝ) : Prop :=
  IsRiskQuadrangle P R D V E S ∧ IsCoherentRiskMeasure (l1Const P 1) R

@[simp, grind =] lemma isCoherentRiskQuadrangle_iff [IsFiniteMeasure P] {R D V E : Lp ℝ 1 P → ℝ}
    {S : Lp ℝ 1 P → Set ℝ} :
    IsCoherentRiskQuadrangle P R D V E S ↔
      IsRiskQuadrangle P R D V E S ∧ IsCoherentRiskMeasure (l1Const P 1) R := Iff.rfl

/-- Remark 1: Under centerness (Q3), error projection (Q1) and
the regret formula (Q2) are equivalent and determine the statistic argmin sets (Q4). -/
theorem isRiskQuadrangle_of_proj_center [IsProbabilityMeasure P] {R D V E : Lp ℝ 1 P → ℝ}
    (hQ1 : ∀ X : Lp ℝ 1 P, IsGLB (Set.range fun C : ℝ ↦ E (X - l1Const P C)) (D X))
    (hQ3 : ∀ X : Lp ℝ 1 P, R X = D X + l1Mean P X ∧ V X = E X + l1Mean P X) :
    IsRiskQuadrangle P R D V E
      (fun X ↦ {C : ℝ | IsMinOn (fun c : ℝ ↦ E (X - l1Const P c)) Set.univ C}) := by
  have hid : ∀ (X : Lp ℝ 1 P) (C : ℝ),
      C + V (X - l1Const P C) = E (X - l1Const P C) + l1Mean P X := by
    intro X C
    rw [(hQ3 (X - l1Const P C)).2, l1Mean_sub, l1Mean_l1Const]
    ring
  refine ⟨hQ1, fun X ↦ ?_, hQ3, fun X ↦ ⟨rfl, ?_⟩⟩
  · refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨C, rfl⟩
      dsimp only
      rw [hid, (hQ3 X).1]
      have hle : D X ≤ E (X - l1Const P C) := (hQ1 X).1 ⟨C, rfl⟩
      linarith
    · rw [(hQ3 X).1]
      have hb' : ∀ C : ℝ, b - l1Mean P X ≤ E (X - l1Const P C) := fun C ↦ by
        have hC : b ≤ C + V (X - l1Const P C) := hb ⟨C, rfl⟩
        rw [hid] at hC
        linarith
      have hle : b - l1Mean P X ≤ D X := (hQ1 X).2 (by rintro _ ⟨C, rfl⟩; exact hb' C)
      linarith
  · ext C
    simp only [Set.mem_ofPred_eq, IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ,
      forall_true_left, hid, add_le_add_iff_right]

end RiskQuadrangleDefs

/-! ### Quantile Quadrangle and Biased Mean Quadrangle Components -/

section QuadrangleComponents

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

/-- Quantile Quadrangle statistic `S_α(X) = VaR_α(X)` (Diagram 2). -/
noncomputable def quantileStatistic (α : ℝ) (X : Lp ℝ 1 P) : Set ℝ := varInterval P α X

/-- Definitional equality for `quantileStatistic`. -/
lemma quantileStatistic_def (α : ℝ) : quantileStatistic P α = varInterval P α := by rfl

/-- Pointwise evaluation of `quantileStatistic`. -/
@[simp, grind =] lemma quantileStatistic_apply (α : ℝ) (X : Lp ℝ 1 P) :
    quantileStatistic P α X = varInterval P α X := by rfl

/-- Quantile Quadrangle risk `R_α(X) = CVaR_α(X)` (Diagram 2). -/
noncomputable def quantileRisk (α : ℝ) (X : Lp ℝ 1 P) : ℝ := cvar P α X

/-- Definitional equality for `quantileRisk`. -/
lemma quantileRisk_def (α : ℝ) : quantileRisk P α = cvar P α := by rfl

/-- Pointwise evaluation of `quantileRisk`. -/
@[simp, grind =] lemma quantileRisk_apply (α : ℝ) (X : Lp ℝ 1 P) :
    quantileRisk P α X = cvar P α X := by rfl

/-- Quantile Quadrangle deviation `D_α(X) = CVaR_α(X) - 𝔼[X]` (Diagram 2). -/
noncomputable def quantileDeviation (α : ℝ) (X : Lp ℝ 1 P) : ℝ := cvar P α X - l1Mean P X

/-- Definitional equality for `quantileDeviation`. -/
lemma quantileDeviation_def (α : ℝ) :
    quantileDeviation P α = fun X : Lp ℝ 1 P ↦ cvar P α X - l1Mean P X := by rfl

/-- Pointwise evaluation of `quantileDeviation`. -/
@[simp, grind =] lemma quantileDeviation_apply (α : ℝ) (X : Lp ℝ 1 P) :
    quantileDeviation P α X = cvar P α X - l1Mean P X := by rfl

/-- Quantile Quadrangle regret `V_α(X) = (1 - α)⁻¹ * 𝔼[X₊]` (Diagram 2). -/
noncomputable def quantileRegret (α : ℝ) (X : Lp ℝ 1 P) : ℝ := (1 - α)⁻¹ * l1PosPartMean P X

/-- Definitional equality for `quantileRegret`. -/
lemma quantileRegret_def (α : ℝ) :
    quantileRegret P α = fun X : Lp ℝ 1 P ↦ (1 - α)⁻¹ * l1PosPartMean P X := by rfl

/-- Pointwise evaluation of `quantileRegret`. -/
@[simp, grind =] lemma quantileRegret_apply (α : ℝ) (X : Lp ℝ 1 P) :
    quantileRegret P α X = (1 - α)⁻¹ * l1PosPartMean P X := by rfl

/-- Quantile Quadrangle normalized Koenker–Bassett error
`E_α(X) = (α / (1 - α)) * 𝔼[X₊] + 𝔼[X₋]` (Diagram 2). -/
noncomputable def quantileError (α : ℝ) (X : Lp ℝ 1 P) : ℝ :=
  (α / (1 - α)) * l1PosPartMean P X + l1NegPartMean P X

/-- Definitional equality for `quantileError`. -/
lemma quantileError_def (α : ℝ) :
    quantileError P α = fun X : Lp ℝ 1 P ↦
      (α / (1 - α)) * l1PosPartMean P X + l1NegPartMean P X := by rfl

/-- Pointwise evaluation of `quantileError`. -/
@[simp, grind =] lemma quantileError_apply (α : ℝ) (X : Lp ℝ 1 P) :
    quantileError P α X = (α / (1 - α)) * l1PosPartMean P X + l1NegPartMean P X := by rfl

lemma quantileRegret_eq_quantileError_add_l1Mean {α : ℝ} (hα : α ≠ 1) (X : Lp ℝ 1 P) :
    quantileRegret P α X = quantileError P α X + l1Mean P X := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  rw [quantileRegret_apply, quantileError_apply, l1Mean_eq_posPart_sub_negPart]
  field_simp [h1α]
  ring

/-- Biased Mean Quadrangle statistic `S_x(X) = x + 𝔼[X]` (Diagram 3). -/
noncomputable def bmqStatistic (x : ℝ) (X : Lp ℝ 1 P) : ℝ := x + l1Mean P X

/-- Definitional equality for `bmqStatistic`. -/
lemma bmqStatistic_def (x : ℝ) : bmqStatistic P x = fun X : Lp ℝ 1 P ↦ x + l1Mean P X := by rfl

/-- Pointwise evaluation of `bmqStatistic`. -/
@[simp, grind =] lemma bmqStatistic_apply (x : ℝ) (X : Lp ℝ 1 P) :
    bmqStatistic P x X = x + l1Mean P X := by rfl

/-- Biased Mean Quadrangle superexpectation deviation
`D_x(X) = E_{X - 𝔼[X]}(x) - x₊ = 𝔼[(X - 𝔼[X] - x)₊] - x₋` (Diagram 3). -/
noncomputable def bmqDeviation [IsFiniteMeasure P] (x : ℝ) (X : Lp ℝ 1 P) : ℝ :=
  l1PosPartMean P (X - l1Const P (l1Mean P X + x)) - negPart x

/-- Definitional equality for `bmqDeviation`. -/
lemma bmqDeviation_def [IsFiniteMeasure P] (x : ℝ) :
    bmqDeviation P x = fun X : Lp ℝ 1 P ↦
      l1PosPartMean P (X - l1Const P (l1Mean P X + x)) - negPart x := by rfl

/-- Pointwise evaluation of `bmqDeviation`. -/
@[simp, grind =] lemma bmqDeviation_apply [IsFiniteMeasure P] (x : ℝ) (X : Lp ℝ 1 P) :
    bmqDeviation P x X = l1PosPartMean P (X - l1Const P (l1Mean P X + x)) - negPart x := by rfl

/-- Biased Mean Quadrangle superexpectation risk `R_x(X) = D_x(X) + 𝔼[X]` (Diagram 3). -/
noncomputable def bmqRisk [IsFiniteMeasure P] (x : ℝ) (X : Lp ℝ 1 P) : ℝ :=
  bmqDeviation P x X + l1Mean P X

/-- Definitional equality for `bmqRisk`. -/
lemma bmqRisk_def [IsFiniteMeasure P] (x : ℝ) :
    bmqRisk P x = fun X : Lp ℝ 1 P ↦ bmqDeviation P x X + l1Mean P X := by rfl

/-- Pointwise evaluation of `bmqRisk`. -/
@[simp, grind =] lemma bmqRisk_apply [IsFiniteMeasure P] (x : ℝ) (X : Lp ℝ 1 P) :
    bmqRisk P x X = bmqDeviation P x X + l1Mean P X := by rfl

/-- Biased Mean Quadrangle superexpectation error
`E_x(X) = max (𝔼[X₋] - x₊) (𝔼[X₊] - x₋)` (Diagram 3). -/
noncomputable def bmqError (x : ℝ) (X : Lp ℝ 1 P) : ℝ :=
  max (l1NegPartMean P X - posPart x) (l1PosPartMean P X - negPart x)

/-- Definitional equality for `bmqError`. -/
lemma bmqError_def (x : ℝ) :
    bmqError P x = fun X : Lp ℝ 1 P ↦
      max (l1NegPartMean P X - posPart x) (l1PosPartMean P X - negPart x) := by rfl

/-- Pointwise evaluation of `bmqError`. -/
@[simp, grind =] lemma bmqError_apply (x : ℝ) (X : Lp ℝ 1 P) :
    bmqError P x X = max (l1NegPartMean P X - posPart x) (l1PosPartMean P X - negPart x) := by rfl

/-- Biased Mean Quadrangle superexpectation regret `V_x(X) = E_x(X) + 𝔼[X]` (Diagram 3). -/
noncomputable def bmqRegret (x : ℝ) (X : Lp ℝ 1 P) : ℝ :=
  bmqError P x X + l1Mean P X

/-- Definitional equality for `bmqRegret`. -/
lemma bmqRegret_def (x : ℝ) :
    bmqRegret P x = fun X : Lp ℝ 1 P ↦ bmqError P x X + l1Mean P X := by rfl

/-- Pointwise evaluation of `bmqRegret`. -/
@[simp, grind =] lemma bmqRegret_apply (x : ℝ) (X : Lp ℝ 1 P) :
    bmqRegret P x X = bmqError P x X + l1Mean P X := by rfl

lemma l1Const_add [IsFiniteMeasure P] (a b : ℝ) :
    l1Const P (a + b) = l1Const P a + l1Const P b := by
  rw [Lp.ext_iff]
  filter_upwards [Lp.coeFn_const 1 P (a + b),
    Lp.coeFn_add (Lp.const 1 P a) (Lp.const 1 P b),
    Lp.coeFn_const 1 P a, Lp.coeFn_const 1 P b] with ω h1 h2 h3 h4
  simp only [l1Const_apply]
  rw [h1, h2, Pi.add_apply, h3, h4]
  rfl

lemma bmqDeviation_eq_superExp_sub [IsProbabilityMeasure P] (x : ℝ) (X : Lp ℝ 1 P) :
    bmqDeviation P x X = superExp P (X - l1Const P (l1Mean P X)) x - posPart x := by
  rw [bmqDeviation_apply, superExp_apply, l1Const_add, sub_add_eq_sub_sub]
  have hx : x - posPart x = -negPart x := by linarith [posPart_sub_negPart x]
  linarith

end QuadrangleComponents

end Papers.arxiv_2603_26901
