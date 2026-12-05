module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nyanga Honda Masasila and István Fazekas,
"Strong law of large numbers for φ-sub-Gaussian random variables under sub-linear expectation
spaces", arXiv:2602.18175 (v1), https://arxiv.org/abs/2602.18175v1. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2602_18175/README.md.
-/

public import PaperLib.Analysis.FunctionSpace.QuadraticNFunction
public import PaperLib.Probability.SublinearExpectation.Extended

/-!
# Capacities, Extended Sublinear Expectations, and Quadratic $N$-Functions (Recalls)

Thin 1-to-1 paper-namespace recalls for every compiled Section 2, Section 3, and Section 4
result of Nyanga Honda Masasila and István Fazekas, *Strong law of large numbers for
$\varphi$-sub-Gaussian random variables under sub-linear expectation spaces* (`arXiv:2602.18175v1`,
`openwork.tex`) whose general proof lives in
`PaperLib.Probability.SublinearExpectation.Extended` and
`PaperLib.Analysis.QuadraticNFunction.Basic`.

All declarations are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* **Section 2 — Subadditive probabilities, capacities, and extended sublinear expectations**
  (`openwork.tex:127-231`):
  * `Papers.arxiv_2602_18175.subadditiveProb_ofReal_iUnion_le_tsum`,
    `Papers.arxiv_2602_18175.subadditiveProb_iUnion_le_tsum`: countable subadditivity of
    axiomatic subadditive probabilities in `ℝ≥0∞` and `ℝ`.
  * `Papers.arxiv_2602_18175.credalUpperProb_isSubadditiveProb`,
    `Papers.arxiv_2602_18175.credalConjLowerCapacity_eq_lowerProb`: credal supremum
    realization of subadditive probabilities and conjugate lower capacity identification.
  * `Papers.arxiv_2602_18175.sublinearChebyshev_upperProb_ge_le_div`,
    `Papers.arxiv_2602_18175.subadditiveBorelCantelli_limsup_eq_zero`: extended Chebyshev/Markov
    tail inequality and axiomatic First Borel--Cantelli lemma.
  * `Papers.arxiv_2602_18175.inducedUpperProb_isSubadditiveProb`,
    `Papers.arxiv_2602_18175.credalExtendedExpectation_isSublinear`,
    `Papers.arxiv_2602_18175.credalExtendedExpectation_indicator_one`,
    `Papers.arxiv_2602_18175.submean_le_supermean_of_real`: induced upper probability, credal
    extended sublinear expectation realization, indicator identity, and submean--supermean
    ordering.
* **Section 3 — Quadratic $N$-functions and Legendre--Fenchel conjugates**
  (`openwork.tex:267-323`):
  * `Papers.arxiv_2602_18175.quadPowerNFunction_isQuadratic`,
    `Papers.arxiv_2602_18175.quadPowerNFunction_two_eq`: Zajkowski's standardized
    power-quadratic family $\varphi_p$ and its Gaussian specialization at $p = 2$.
  * `Papers.arxiv_2602_18175.quadraticNFunction_convexConjugate`,
    `Papers.arxiv_2602_18175.quadPowerNFunction_convexConjugate`,
    `Papers.arxiv_2602_18175.convexConjugate_antitone`,
    `Papers.arxiv_2602_18175.convexConjugate_scaling`: quadratic duality, exact Hölder
    conjugacy $\varphi_p^* = \varphi_q$, order reversal, and two-parameter scaling.
* **Section 4 — Stretched-exponential Gamma integral and series bounds**
  (`openwork.tex:439-461`):
  * `Papers.arxiv_2602_18175.stretchedExp_integral_Ioi_eq_gamma`,
    `Papers.arxiv_2602_18175.stretchedExp_summable_nat`,
    `Papers.arxiv_2602_18175.stretchedExp_tsum_le_gamma`: exact Gamma evaluation, series
    summability, and integral-test upper bound for stretched exponentials.
-/

public section

namespace Papers.arxiv_2602_18175

open MeasureTheory PaperLib.Analysis.FunctionSpace ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Capacities, Borel--Cantelli, and extended sublinear expectations -/

section CapacitiesAndSublinearExpectations

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Countable subadditivity in `ℝ≥0∞` for an axiomatic subadditive probability `V`. -/
theorem subadditiveProb_ofReal_iUnion_le_tsum {V : Set Ω → ℝ} (hV : IsSubadditiveProb V)
    {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n)) :
    ENNReal.ofReal (V (⋃ n, A n)) ≤ ∑' n, ENNReal.ofReal (V (A n)) :=
  hV.ofReal_iUnion_le_tsum hA

/-- Countable subadditivity in `ℝ` for an axiomatic subadditive probability `V` along a summable
sequence of measurable events. -/
theorem subadditiveProb_iUnion_le_tsum {V : Set Ω → ℝ} (hV : IsSubadditiveProb V)
    {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n)) (hsum : Summable (fun n ↦ V (A n))) :
    V (⋃ n, A n) ≤ ∑' n, V (A n) :=
  hV.iUnion_le_tsum hA hsum

/-- The credal upper probability `upperProb 𝓟` over any nonempty family `𝓟` of probability
measures is an axiomatic subadditive probability. -/
theorem credalUpperProb_isSubadditiveProb {𝓟 : Set (Measure Ω)} (hne : 𝓟.Nonempty)
    (hprob : ∀ Q ∈ 𝓟, IsProbabilityMeasure Q) :
    IsSubadditiveProb (upperProb 𝓟) :=
  isSubadditiveProb_upperProb hne hprob

/-- The conjugate lower capacity of `upperProb 𝓟` coincides with `lowerProb 𝓟` on every
measurable event. -/
theorem credalConjLowerCapacity_eq_lowerProb {𝓟 : Set (Measure Ω)} (hne : 𝓟.Nonempty)
    (hprob : ∀ Q ∈ 𝓟, IsProbabilityMeasure Q) {A : Set Ω} (hA : MeasurableSet A) :
    conjLowerCapacity (upperProb 𝓟) A = lowerProb 𝓟 A :=
  conjLowerCapacity_upperProb_eq_lowerProb hne hprob hA

/-- Extended Chebyshev--Markov upper-tail inequality under an extended sublinear expectation `Eh`
and its compatible upper probability `V`. -/
theorem sublinearChebyshev_upperProb_ge_le_div {𝓗 : Set (Ω → EReal)} {Eh : (Ω → EReal) → EReal}
    (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {V : Set Ω → ℝ}
    (hVE : ∀ ⦃A : Set Ω⦄, MeasurableSet A → (V A : EReal) = Eh (A.indicator (1 : Ω → EReal)))
    {Y : Ω → ℝ} (hY : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω) {t B : ℝ} (ht : 0 < t)
    (hB : Eh (fun ω ↦ (Y ω : EReal)) ≤ (B : EReal)) :
    V {ω | t ≤ Y ω} ≤ B / t :=
  hEh.upperProb_ge_le_div hVE hY hY0 ht hB

/-- Axiomatic First Borel--Cantelli lemma for an axiomatic subadditive probability `V`. -/
theorem subadditiveBorelCantelli_limsup_eq_zero {V : Set Ω → ℝ} (hV : IsSubadditiveProb V)
    {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n)) (hsum : Summable (fun n ↦ V (A n))) :
    V (Filter.limsup A Filter.atTop) = 0 :=
  hV.limsup_eq_zero hA hsum

/-- The indicator-induced upper probability `inducedUpperProb Eh` of any extended sublinear
expectation `Eh` is an axiomatic subadditive probability. -/
theorem inducedUpperProb_isSubadditiveProb {𝓗 : Set (Ω → EReal)} {Eh : (Ω → EReal) → EReal}
    (hEh : IsExtendedSublinearExpectation 𝓗 Eh) :
    IsSubadditiveProb (inducedUpperProb Eh) :=
  hEh.isSubadditiveProb_inducedUpperProb

/-- The credal supremum expectation `(credalExtendedDom 𝓟, credalExtendedUpperExpectation 𝓟)`
over any nonempty family `𝓟` of probability measures is an extended sublinear expectation. -/
theorem credalExtendedExpectation_isSublinear {𝓟 : Set (Measure Ω)} (hne : 𝓟.Nonempty)
    (hprob : ∀ Q ∈ 𝓟, IsProbabilityMeasure Q) :
    IsExtendedSublinearExpectation (credalExtendedDom 𝓟) (credalExtendedUpperExpectation 𝓟) :=
  isExtendedSublinearExpectation_credalExtendedUpperExpectation hne hprob

/-- Evaluating `credalExtendedUpperExpectation 𝓟` on the indicator of a measurable event `A`
recovers the credal upper probability `upperProb 𝓟 A`. -/
theorem credalExtendedExpectation_indicator_one {𝓟 : Set (Measure Ω)} (hne : 𝓟.Nonempty)
    (hprob : ∀ Q ∈ 𝓟, IsProbabilityMeasure Q) {A : Set Ω} (hA : MeasurableSet A) :
    credalExtendedUpperExpectation 𝓟 (A.indicator (1 : Ω → EReal)) = (upperProb 𝓟 A : EReal) :=
  credalExtendedUpperExpectation_indicator_one hne hprob hA

/-- Ordering between submean and supermean for a real-valued observable whose positive and
negated versions both belong to the domain `𝓗` of an extended sublinear expectation `Eh`. -/
theorem submean_le_supermean_of_real {𝓗 : Set (Ω → EReal)} {Eh : (Ω → EReal) → EReal}
    (hEh : IsExtendedSublinearExpectation 𝓗 Eh) {ξ : Ω → ℝ}
    (hξ : (fun ω ↦ (ξ ω : EReal)) ∈ 𝓗) (hneg : (fun ω ↦ (-ξ ω : EReal)) ∈ 𝓗) :
    extendedLowerExpectation Eh (fun ω ↦ (ξ ω : EReal)) ≤ Eh (fun ω ↦ (ξ ω : EReal)) :=
  hEh.extendedLowerExpectation_le_of_real hξ hneg

end CapacitiesAndSublinearExpectations

/-! ### Quadratic $N$-functions and Legendre--Fenchel conjugates -/

section QuadraticNFunctions

/-- For `1 < p`, the standardized power-quadratic function `quadPowerNFunction p` is a
quadratic $N$-function. -/
theorem quadPowerNFunction_isQuadratic {p : ℝ} (hp : 1 < p) :
    IsQuadraticNFunction (quadPowerNFunction p) :=
  isQuadraticNFunction_quadPowerNFunction hp

/-- Gaussian specialization: `quadPowerNFunction 2 x = x ^ 2 / 2` for all `x : ℝ`. -/
theorem quadPowerNFunction_two_eq (x : ℝ) :
    quadPowerNFunction 2 x = x ^ 2 / 2 :=
  quadPowerNFunction_two x

/-- The real Legendre--Fenchel convex conjugate of a quadratic $N$-function is again a
quadratic $N$-function. -/
theorem quadraticNFunction_convexConjugate {φ : ℝ → ℝ} (hφ : IsQuadraticNFunction φ) :
    IsQuadraticNFunction (realConvexConjugate φ) :=
  hφ.realConvexConjugate

/-- Exact Hölder--Legendre conjugacy: for `1 < p`, `1 < q` with `1 / p + 1 / q = 1`, the real
convex conjugate of `quadPowerNFunction p` equals `quadPowerNFunction q`. -/
theorem quadPowerNFunction_convexConjugate {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) :
    realConvexConjugate (quadPowerNFunction p) = quadPowerNFunction q :=
  realConvexConjugate_quadPowerNFunction hp hq hpq

/-- Pointwise order reversal of `realConvexConjugate`, guarded by boundedness of the dominating
conjugate range `x ↦ x * y - φ₂ x`. -/
theorem convexConjugate_antitone {φ₁ φ₂ : ℝ → ℝ} {y : ℝ} (hle : ∀ x : ℝ, φ₂ x ≤ φ₁ x)
    (hbdd : BddAbove (Set.range fun x : ℝ ↦ x * y - φ₂ x)) :
    realConvexConjugate φ₁ y ≤ realConvexConjugate φ₂ y :=
  realConvexConjugate_le_of_le hle hbdd

/-- Two-parameter scaling identity for `realConvexConjugate` with `0 < a` and `b ≠ 0`. -/
theorem convexConjugate_scaling {φ : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) (y : ℝ) :
    realConvexConjugate (fun x : ℝ ↦ a * φ (b * x)) y =
      a * realConvexConjugate φ (y / (a * b)) :=
  realConvexConjugate_scale ha hb y

end QuadraticNFunctions

/-! ### Stretched-exponential Gamma integral and series bounds -/

section StretchedExponentialSeries

/-- Exact Gamma evaluation of the improper stretched-exponential integral on `(0, ∞)` for
`0 < K` and `0 < β`. -/
theorem stretchedExp_integral_Ioi_eq_gamma {K β : ℝ} (hK : 0 < K) (hβ : 0 < β) :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-K * x ^ β)) =
      (1 / β) * K ^ (-(1 / β)) * Real.Gamma (1 / β) :=
  integral_exp_neg_const_mul_rpow_Ioi hK hβ

/-- Summability of the stretched-exponential series `n ↦ Real.exp (-K * (n : ℝ) ^ β)` for
`0 < K` and `0 < β`. -/
theorem stretchedExp_summable_nat {K β : ℝ} (hK : 0 < K) (hβ : 0 < β) :
    Summable (fun n : ℕ ↦ Real.exp (-K * (n : ℝ) ^ β)) :=
  summable_exp_neg_const_mul_rpow_nat hK hβ

/-- Integral-test Gamma upper bound for the positive-index stretched-exponential series for
`0 < K` and `0 < β`. -/
theorem stretchedExp_tsum_le_gamma {K β : ℝ} (hK : 0 < K) (hβ : 0 < β) :
    (∑' n : ℕ, Real.exp (-K * ((n + 1 : ℕ) : ℝ) ^ β)) ≤
      (1 / β) * K ^ (-(1 / β)) * Real.Gamma (1 / β) :=
  tsum_add_one_exp_neg_const_mul_rpow_le hK hβ

end StretchedExponentialSeries

end Papers.arxiv_2602_18175
