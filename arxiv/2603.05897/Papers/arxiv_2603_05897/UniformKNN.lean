module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Zamolodtchikov, "A Minimax Theory of
   Nonparametric Regression Under Covariate Shift", arXiv:2603.05897v1,
   https://arxiv.org/abs/2603.05897. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.NearestNeighborConcentration
public import PaperLib.Statistics.Nonparametric.NearestNeighborOrdering
public import Papers.arxiv_2603_05897.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform $k$-Nearest-Neighbor Concentration and Bias–Variance Decomposition

Formalization under standard Lean axioms of the non-asymptotic $k$-NN concentration machinery
and bias–variance decomposition from Appendices A.1–A.2 of Petr Zamolodtchikov's preprint
*A Minimax Theory of Nonparametric Regression Under Covariate Shift* (`arXiv:2603.05897v1`):

1. **Concentration constants and uniform radius bounds** (Appendix A.1): `constB`, `constV`,
   `constC1`, `constS`, `constC2`, `constNoiseA`, `constNoiseC`, `constThresh`, events
   `upperRadiusEvent`, `upperRadiusEventAll`, `lowerRadiusEvent`, `lowerRadiusEventAll`,
   high-density sets `highDensityLevel` and `varHighDensitySet`, and density-adapted upper/lower
   radius bounds (`lem_bound_neighbours_density`, `lem_bound_variable_k_density`,
   `lem_lower_bound_neighbours_density`).
2. **Bias, sub-exponential noise concentration, and bias–variance decomposition** (Appendix A.2):
   `nnRegEstimator`, `nnCondMean`, Hölder bias bounds (`lem_bias_term_part1`,
   `lem_bias_term_part2` with the repaired Hölder constant factor `L`), repaired sub-exponential
   Bernstein and logarithmic noise tails (`prop_variance_bound_general`, `cor_variance_bound_log`),
   and `prop_decomp_knn`.

## Main declarations

* `Papers.«arxiv-2603.05897».constB`, `Papers.«arxiv-2603.05897».constV`,
  `Papers.«arxiv-2603.05897».constC1`, `Papers.«arxiv-2603.05897».constS`,
  `Papers.«arxiv-2603.05897».constC2`, `Papers.«arxiv-2603.05897».constNoiseA`,
  `Papers.«arxiv-2603.05897».constNoiseC`, `Papers.«arxiv-2603.05897».constThresh`
* `Papers.«arxiv-2603.05897».upperRadiusEvent`,
  `Papers.«arxiv-2603.05897».upperRadiusEventAll`,
  `Papers.«arxiv-2603.05897».lowerRadiusEvent`,
  `Papers.«arxiv-2603.05897».lowerRadiusEventAll`,
  `Papers.«arxiv-2603.05897».highDensityLevel`,
  `Papers.«arxiv-2603.05897».varHighDensitySet`
* `Papers.«arxiv-2603.05897».lem_bound_neighbours_density`,
  `Papers.«arxiv-2603.05897».lem_bound_variable_k_density`,
  `Papers.«arxiv-2603.05897».lem_lower_bound_neighbours_density`
* `Papers.«arxiv-2603.05897».lem_bias_term_part1`,
  `Papers.«arxiv-2603.05897».lem_bias_term_part2`,
  `Papers.«arxiv-2603.05897».prop_variance_bound_general`,
  `Papers.«arxiv-2603.05897».cor_variance_bound_log`,
  `Papers.«arxiv-2603.05897».prop_decomp_knn`

## Source correspondence

From `main.tex`:

* Appendix A.1: `\label{prop.neighbours.distance.bound.zeta}`, `\label{rem.bound.variable.k}`,
  `\label{prop.neighbours.distance.lower.bound.zeta}`, `\label{lem.bound.neighbours.density}`,
  `\label{rem.bound.variable.k.density}`, `\label{lem.lower.bound.neighbours.density}`.
* Appendix A.2: `\label{lem.bias.term}`, `\label{prop.variance.bound.general.case}`,
  `\label{cor.variance.bound.nice.version}`, `\label{prop.decomp.knn}`.

## Source notes

* `\label{lem.bias.term}` (ii): omits the Hölder constant $L$ on the right-hand side; formalized
  with the factor $L$ restored.
* `\label{prop.variance.bound.general.case}` and `\label{cor.variance.bound.nice.version}`:
  under sub-exponential noise, the tail bound requires a two-regime sub-gamma Bernstein exponent
  (with $k_{\min} \le k \le n$) and a quadratic-in-$\tau$ logarithmic constant `constNoiseC` (with
  $\lceil \log n \rceil \le k \le n$), formalized via `PaperLib.Statistics.Nonparametric`.
* `\label{rem.bound.variable.k.density}`: the variable-$k$ density bound requires $S_\tau \le c$ so
  $\zeta_{h_+}(x) \le 1$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2603_05897

/-! ### 1. Concentration constants and auxiliary real inequalities -/

section Constants

/-- Upper quantile multiplier `B_τ = 128 * (2 * d + 3 + τ)`. -/
@[expose] noncomputable def constB (d : ℕ) (τ : ℝ) : ℝ := 128 * (2 * (d : ℝ) + 3 + τ)

/-- Definitional unfolding of `constB`. -/
lemma constB_def (d : ℕ) (τ : ℝ) : constB d τ = 128 * (2 * (d : ℝ) + 3 + τ) := rfl

/-- Positivity of `constB`. -/
lemma constB_pos (d : ℕ) {τ : ℝ} (hτ : 0 < τ) : 0 < constB d τ := by
  rw [constB_def]; positivity

/-- Lower sample-size logarithmic multiplier `V_τ = 12 * (2 * d + 3 + τ)`. -/
@[expose] noncomputable def constV (d : ℕ) (τ : ℝ) : ℝ := 12 * (2 * (d : ℝ) + 3 + τ)

/-- Definitional unfolding of `constV`. -/
lemma constV_def (d : ℕ) (τ : ℝ) : constV d τ = 12 * (2 * (d : ℝ) + 3 + τ) := rfl

/-- Lower bound `1 ≤ constV d τ` for `0 < τ`. -/
lemma one_le_constV (d : ℕ) {τ : ℝ} (hτ : 0 < τ) : 1 ≤ constV d τ := by
  rw [constV_def]; linarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]

/-- Positivity of `constV`. -/
lemma constV_pos (d : ℕ) {τ : ℝ} (hτ : 0 < τ) : 0 < constV d τ :=
  lt_of_lt_of_le zero_lt_one (one_le_constV d hτ)

/-- Lower quantile multiplier `c₁ = 1 / (2 + √10)`. -/
@[expose] noncomputable def constC1 : ℝ := 1 / (2 + √10)

/-- Definitional unfolding of `constC1`. -/
lemma constC1_def : constC1 = 1 / (2 + √10) := rfl

/-- Positivity and strict upper bound `constC1 < 1`. -/
lemma constC1_pos_lt_one : 0 < constC1 ∧ constC1 < 1 := by
  rw [constC1_def]
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
  linarith [Real.sqrt_nonneg 10]

/-- Upper density multiplier `S_τ = θ * B_τ`. -/
@[expose] noncomputable def constS (d : ℕ) (θ τ : ℝ) : ℝ := θ * constB d τ

/-- Definitional unfolding of `constS`. -/
lemma constS_def (d : ℕ) (θ τ : ℝ) : constS d θ τ = θ * constB d τ := rfl

/-- Positivity of `constS`. -/
lemma constS_pos (d : ℕ) {θ τ : ℝ} (hθ : 0 < θ) (hτ : 0 < τ) : 0 < constS d θ τ :=
  mul_pos hθ (constB_pos d hτ)

/-- Lower density multiplier `c₂ = θ * c₁`. -/
@[expose] noncomputable def constC2 (θ : ℝ) : ℝ := θ * constC1

/-- Definitional unfolding of `constC2`. -/
lemma constC2_def (θ : ℝ) : constC2 θ = θ * constC1 := rfl

/-- Positivity of `constC2`. -/
lemma constC2_pos {θ : ℝ} (hθ : 0 < θ) : 0 < constC2 θ :=
  mul_pos hθ constC1_pos_lt_one.1

/-- Dimension–tail exponent `A_{d, τ}` for sub-gamma logarithmic noise concentration. -/
@[expose] noncomputable def constNoiseA (d : ℕ) (τ : ℝ) : ℝ :=
  Real.log 2 + max (Real.log (((25 : ℝ) / (d : ℝ)) ^ d)) 0 + 2 * (d : ℝ) + 1 + τ

/-- Definitional unfolding of `constNoiseA`. -/
lemma constNoiseA_def (d : ℕ) (τ : ℝ) :
    constNoiseA d τ =
      Real.log 2 + max (Real.log (((25 : ℝ) / (d : ℝ)) ^ d)) 0 + 2 * (d : ℝ) + 1 + τ := rfl

/-- Positivity of `constNoiseA`. -/
lemma constNoiseA_pos (d : ℕ) {τ : ℝ} (hτ : 0 < τ) : 0 < constNoiseA d τ := by
  rw [constNoiseA_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmax : 0 ≤ max (Real.log (((25 : ℝ) / (d : ℝ)) ^ d)) 0 := le_max_right _ _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  linarith

/-- Quadratic sub-exponential logarithmic noise constant
`C_τ = (√(2 * ν ^ 2 * A_{d, τ}) + α * A_{d, τ}) ^ 2`. -/
@[expose] noncomputable def constNoiseC (d : ℕ) (α ν τ : ℝ) : ℝ :=
  (√(2 * ν ^ 2 * constNoiseA d τ) + α * constNoiseA d τ) ^ 2

/-- Definitional unfolding of `constNoiseC`. -/
lemma constNoiseC_def (d : ℕ) (α ν τ : ℝ) :
    constNoiseC d α ν τ = (√(2 * ν ^ 2 * constNoiseA d τ) + α * constNoiseA d τ) ^ 2 := rfl

/-- Nonnegativity of `constNoiseC`. -/
lemma constNoiseC_nonneg (d : ℕ) (α ν τ : ℝ) : 0 ≤ constNoiseC d α ν τ :=
  sq_nonneg _

/-- Positivity of `constNoiseC` when `0 < α` or `0 < ν` and `0 < τ`. -/
lemma constNoiseC_pos (d : ℕ) {α ν τ : ℝ} (hα : 0 ≤ α) (hpos : 0 < ν ∨ 0 < α) (hτ : 0 < τ) :
    0 < constNoiseC d α ν τ := by
  rw [constNoiseC_def]
  have hA := constNoiseA_pos d hτ
  refine sq_pos_of_pos ?_
  rcases hpos with hν | hαp
  · exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by positivity)) (mul_nonneg hα hA.le)
  · exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (mul_pos hαp hA)

/-- Density threshold constant `C(κ)` appearing in the plug-in neighbor inclusion lemma. -/
@[expose] noncomputable def constThresh (d : ℕ) (θ β τ κ : ℝ) : ℝ :=
  max (max (constS d θ τ) (constC2 θ))
    (max (constS d θ τ / (κ ^ ((2 * β + (d : ℝ)) / (2 * β)) * constV d τ))
      (((2 * constS d θ τ * κ) ^ ((2 * β + (d : ℝ)) / (d : ℝ)) / constV d τ) *
        (θ / constC1) ^ (2 * β / (d : ℝ))))

/-- Definitional unfolding of `constThresh`. -/
lemma constThresh_def (d : ℕ) (θ β τ κ : ℝ) :
    constThresh d θ β τ κ =
      max (max (constS d θ τ) (constC2 θ))
        (max (constS d θ τ / (κ ^ ((2 * β + (d : ℝ)) / (2 * β)) * constV d τ))
          (((2 * constS d θ τ * κ) ^ ((2 * β + (d : ℝ)) / (d : ℝ)) / constV d τ) *
            (θ / constC1) ^ (2 * β / (d : ℝ)))) := rfl

/-- Positivity of `constThresh`. -/
lemma constThresh_pos (d : ℕ) {θ τ : ℝ} (β κ : ℝ) (hθ : 0 < θ) (hτ : 0 < τ) :
    0 < constThresh d θ β τ κ := by
  rw [constThresh_def]
  exact lt_of_lt_of_le (constS_pos d hθ hτ) ((le_max_left _ _).trans (le_max_left _ _))

/-- Component bounds extracted from `constThresh`. -/
lemma constThresh_components (d : ℕ) (θ β τ κ : ℝ) :
    constS d θ τ ≤ constThresh d θ β τ κ ∧
      constC2 θ ≤ constThresh d θ β τ κ ∧
      constS d θ τ / (κ ^ ((2 * β + (d : ℝ)) / (2 * β)) * constV d τ) ≤
        constThresh d θ β τ κ ∧
      ((2 * constS d θ τ * κ) ^ ((2 * β + (d : ℝ)) / (d : ℝ)) / constV d τ) *
        (θ / constC1) ^ (2 * β / (d : ℝ)) ≤ constThresh d θ β τ κ := by
  rw [constThresh_def]
  exact ⟨(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _),
    (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

/-- For `1 ≤ a`, `⌈a⌉ ≤ 2 * a`. -/
lemma nat_ceil_le_two_mul {a : ℝ} (ha : 1 ≤ a) : (Nat.ceil a : ℝ) ≤ 2 * a :=
  (Nat.ceil_lt_add_one (zero_le_one.trans ha)).le.trans (by linarith)

/-- For `3 ≤ n`, `1 ≤ Real.log n`. -/
lemma one_le_real_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log (n : ℝ) :=
  (Real.le_log_iff_exp_le (by positivity)).mpr
    (Real.exp_one_lt_three.trans_le (by exact_mod_cast hn)).le

end Constants

/-! ### 2. Uniform neighbor radius events and density-adapted bounds -/

section RadiusEvents

/-- Upper radius event `U_n^P(k)`: everywhere on `ℝ^d`, `nnDist X x k ≤ ζ_{B_τ k / n}^P(x)`. -/
@[expose] def upperRadiusEvent (d n k : ℕ) (P : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ) :
    Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
  {X | ∀ x : EuclideanSpace ℝ (Fin d),
    ENNReal.ofReal (nnDist X x k) ≤ quantileBallRadius P (constB d τ * (k : ℝ) / (n : ℝ)) x}

/-- Uniform upper radius event `U_n^P = ⋂_{k = ⌈log n⌉}^n U_n^P(k)`. -/
@[expose] def upperRadiusEventAll (d n : ℕ) (P : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ) :
    Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
  ⋂ k ∈ Finset.Icc (Nat.ceil (Real.log (n : ℝ))) n, upperRadiusEvent d n k P τ

/-- Lower radius event `L_n^P(k)`: everywhere on `ℝ^d`, `ζ_{c₁ k / n}^P(x) < nnDist X x k`. -/
@[expose] def lowerRadiusEvent (d n k : ℕ) (P : Measure (EuclideanSpace ℝ (Fin d))) :
    Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
  {X | ∀ x : EuclideanSpace ℝ (Fin d),
    quantileBallRadius P (constC1 * (k : ℝ) / (n : ℝ)) x < ENNReal.ofReal (nnDist X x k)}

/-- Uniform lower radius event `L_n^P = ⋂_{k = ⌈V_τ log n⌉}^n L_n^P(k)`. -/
@[expose] def lowerRadiusEventAll (d n : ℕ) (P : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ) :
    Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
  ⋂ k ∈ Finset.Icc (Nat.ceil (constV d τ * Real.log (n : ℝ))) n, lowerRadiusEvent d n k P

/-- High-density level set `Δ_n^P(c, k) = {x | c * k / n ≤ p(x)}`. -/
@[expose] def highDensityLevel {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) (c : ℝ)
    (k : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | c * (k : ℝ) / (n : ℝ) ≤ p x}

/-- Variable-`k` high-density level set `Θ_n^P(c, k) = {x | c * k(x) / n ≤ p(x)}`. -/
@[expose] def varHighDensitySet {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) (c : ℝ)
    (k : EuclideanSpace ℝ (Fin d) → ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | c * (k x : ℝ) / (n : ℝ) ≤ p x}

/-- Membership characterization for `upperRadiusEvent`. -/
@[simp, grind =]
lemma mem_upperRadiusEvent_iff {d n k : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))} {τ : ℝ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} :
    X ∈ upperRadiusEvent d n k P τ ↔
      ∀ x : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (nnDist X x k) ≤ quantileBallRadius P (constB d τ * (k : ℝ) / (n : ℝ)) x :=
  Iff.rfl

/-- Membership characterization for `upperRadiusEventAll`. -/
@[simp, grind =]
lemma mem_upperRadiusEventAll_iff {d n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))} {τ : ℝ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} :
    X ∈ upperRadiusEventAll d n P τ ↔
      ∀ k ∈ Finset.Icc (Nat.ceil (Real.log (n : ℝ))) n, X ∈ upperRadiusEvent d n k P τ := by
  simp [upperRadiusEventAll]

/-- Membership characterization for `lowerRadiusEvent`. -/
@[simp, grind =]
lemma mem_lowerRadiusEvent_iff {d n k : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} :
    X ∈ lowerRadiusEvent d n k P ↔
      ∀ x : EuclideanSpace ℝ (Fin d),
        quantileBallRadius P (constC1 * (k : ℝ) / (n : ℝ)) x < ENNReal.ofReal (nnDist X x k) :=
  Iff.rfl

/-- Membership characterization for `lowerRadiusEventAll`. -/
@[simp, grind =]
lemma mem_lowerRadiusEventAll_iff {d n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))} {τ : ℝ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} :
    X ∈ lowerRadiusEventAll d n P τ ↔
      ∀ k ∈ Finset.Icc (Nat.ceil (constV d τ * Real.log (n : ℝ))) n,
        X ∈ lowerRadiusEvent d n k P := by
  simp [lowerRadiusEventAll]

/-- Membership characterization for `highDensityLevel`. -/
@[simp, grind =]
lemma mem_highDensityLevel_iff {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ} {n : ℕ} {c : ℝ} {k : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ highDensityLevel p n c k ↔ c * (k : ℝ) / (n : ℝ) ≤ p x := Iff.rfl

/-- Membership characterization for `varHighDensitySet`. -/
@[simp, grind =]
lemma mem_varHighDensitySet_iff {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ} {n : ℕ} {c : ℝ}
    {k : EuclideanSpace ℝ (Fin d) → ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ varHighDensitySet p n c k ↔ c * (k x : ℝ) / (n : ℝ) ≤ p x := Iff.rfl

/-- Monotonicity of `highDensityLevel` in the multiplier `c`. -/
lemma highDensityLevel_subset_of_le {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (k : ℕ) :
    highDensityLevel p n c₂ k ⊆ highDensityLevel p n c₁ k := fun x hx ↦ by
  rw [mem_highDensityLevel_iff] at hx ⊢
  refine le_trans ?_ hx
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg k))
    (Nat.cast_nonneg n)

/-- Monotonicity of `varHighDensitySet` in the multiplier `c`. -/
lemma varHighDensitySet_subset_of_le {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (k : EuclideanSpace ℝ (Fin d) → ℕ) :
    varHighDensitySet p n c₂ k ⊆ varHighDensitySet p n c₁ k := fun x hx ↦
  highDensityLevel_subset_of_le p n hc (k x) hx

/-- Measurability of `highDensityLevel` for a measurable density `p`. -/
lemma measurableSet_highDensityLevel {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : Measurable p) (n : ℕ) (c : ℝ) (k : ℕ) :
    MeasurableSet (highDensityLevel p n c k) :=
  measurableSet_le measurable_const hp

/-- Tail probability of `(upperRadiusEvent d n k P τ)ᶜ` under `P^⊗n`. -/
theorem measureReal_compl_upperRadiusEvent_le {d n k : ℕ} (hd : 1 ≤ d)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] (hP : P ≪ volume)
    (hn : max 3 (2 * d) ≤ n) {τ : ℝ} (hτ : 0 < τ)
    (hk_lo : Nat.ceil (Real.log (n : ℝ)) ≤ k) (hk_hi : k ≤ n) :
    (Measure.pi fun _ : Fin n ↦ P).real (upperRadiusEvent d n k P τ)ᶜ ≤ (n : ℝ) ^ (-τ) := by
  have heq : (upperRadiusEvent d n k P τ)ᶜ =
      {X : Fin n → EuclideanSpace ℝ (Fin d) | ∃ x : EuclideanSpace ℝ (Fin d),
        quantileBallRadius P (constB d τ * (k : ℝ) / (n : ℝ)) x <
          ENNReal.ofReal (nnDist X x k)} := by
    ext X; simp [upperRadiusEvent]
  rw [heq]
  exact measureReal_exists_nnDist_gt_quantileBallRadius_le hd P hP hn hτ hk_lo hk_hi

/-- Tail probability of `(upperRadiusEventAll d n P τ)ᶜ` under `P^⊗n`. -/
theorem measureReal_compl_upperRadiusEventAll_le {d n : ℕ} (hd : 1 ≤ d)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] (hP : P ≪ volume)
    (hn : max 3 (2 * d) ≤ n) {τ : ℝ} (hτ : 0 < τ) :
    (Measure.pi fun _ : Fin n ↦ P).real (upperRadiusEventAll d n P τ)ᶜ ≤ (n : ℝ) ^ (1 - τ) := by
  have hn3 : 3 ≤ n := (le_max_left 3 (2 * d)).trans hn
  have hlog : 1 ≤ Real.log (n : ℝ) := one_le_real_log_of_three_le hn3
  have hsub : (upperRadiusEventAll d n P τ)ᶜ ⊆
      ⋃ k ∈ Finset.Icc (Nat.ceil (Real.log (n : ℝ))) n, (upperRadiusEvent d n k P τ)ᶜ := by
    intro X hX
    simp only [upperRadiusEventAll, Set.mem_compl_iff, Set.mem_iInter, not_forall] at hX
    rcases hX with ⟨k, hk, hXk⟩
    exact Set.mem_biUnion hk hXk
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  have hsum : ∑ k ∈ Finset.Icc (Nat.ceil (Real.log (n : ℝ))) n,
      (Measure.pi fun _ : Fin n ↦ P).real (upperRadiusEvent d n k P τ)ᶜ ≤
      ∑ _ ∈ Finset.Icc (Nat.ceil (Real.log (n : ℝ))) n, (n : ℝ) ^ (-τ) :=
    Finset.sum_le_sum fun k hk ↦
      measureReal_compl_upperRadiusEvent_le hd P hP hn hτ
        (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
  have hcard : ((Finset.Icc (Nat.ceil (Real.log (n : ℝ))) n).card : ℝ) ≤ (n : ℝ) := by
    have ha : 1 ≤ Nat.ceil (Real.log (n : ℝ)) := Nat.one_le_ceil_iff.mpr (by linarith)
    exact_mod_cast (Finset.card_le_card (Finset.Icc_subset_Icc_left ha)).trans_eq (by simp)
  have hn_pos : (0 : ℝ) < n := by positivity
  calc ∑ k ∈ Finset.Icc (Nat.ceil (Real.log (n : ℝ))) n,
        (Measure.pi fun _ : Fin n ↦ P).real (upperRadiusEvent d n k P τ)ᶜ
      ≤ ((Finset.Icc (Nat.ceil (Real.log (n : ℝ))) n).card : ℝ) * (n : ℝ) ^ (-τ) := by
        simpa [Finset.sum_const, nsmul_eq_mul] using hsum
    _ ≤ (n : ℝ) * (n : ℝ) ^ (-τ) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (n : ℝ) ^ (1 - τ) := by
        nth_rw 1 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos, sub_eq_add_neg]

/-- Tail probability of `(lowerRadiusEvent d n k P)ᶜ` under `P^⊗n`. -/
theorem measureReal_compl_lowerRadiusEvent_le {d n k : ℕ} (hd : 1 ≤ d)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] (hP : P ≪ volume)
    (hn : max 3 (2 * d) ≤ n) {τ : ℝ} (hτ : 0 < τ)
    (hk_lo : Nat.ceil (constV d τ * Real.log (n : ℝ)) ≤ k) (hk_hi : k ≤ n) :
    (Measure.pi fun _ : Fin n ↦ P).real (lowerRadiusEvent d n k P)ᶜ ≤ (n : ℝ) ^ (-τ) := by
  have heq : (lowerRadiusEvent d n k P)ᶜ =
      {X : Fin n → EuclideanSpace ℝ (Fin d) | ∃ x : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (nnDist X x k) ≤ quantileBallRadius P (constC1 * (k : ℝ) / (n : ℝ)) x} := by
    ext X; simp [lowerRadiusEvent]
  rw [heq]
  exact measureReal_exists_nnDist_le_quantileBallRadius_le hd P hP hn hτ hk_lo hk_hi

/-- Tail probability of `(lowerRadiusEventAll d n P τ)ᶜ` under `P^⊗n`. -/
theorem measureReal_compl_lowerRadiusEventAll_le {d n : ℕ} (hd : 1 ≤ d)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] (hP : P ≪ volume)
    (hn : max 3 (2 * d) ≤ n) {τ : ℝ} (hτ : 0 < τ) :
    (Measure.pi fun _ : Fin n ↦ P).real (lowerRadiusEventAll d n P τ)ᶜ ≤ (n : ℝ) ^ (1 - τ) := by
  have hn3 : 3 ≤ n := (le_max_left 3 (2 * d)).trans hn
  have hlog : 1 ≤ Real.log (n : ℝ) := one_le_real_log_of_three_le hn3
  have hsub : (lowerRadiusEventAll d n P τ)ᶜ ⊆
      ⋃ k ∈ Finset.Icc (Nat.ceil (constV d τ * Real.log (n : ℝ))) n,
        (lowerRadiusEvent d n k P)ᶜ := by
    intro X hX
    simp only [lowerRadiusEventAll, Set.mem_compl_iff, Set.mem_iInter, not_forall] at hX
    rcases hX with ⟨k, hk, hXk⟩
    exact Set.mem_biUnion hk hXk
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  have hsum : ∑ k ∈ Finset.Icc (Nat.ceil (constV d τ * Real.log (n : ℝ))) n,
      (Measure.pi fun _ : Fin n ↦ P).real (lowerRadiusEvent d n k P)ᶜ ≤
      ∑ _ ∈ Finset.Icc (Nat.ceil (constV d τ * Real.log (n : ℝ))) n, (n : ℝ) ^ (-τ) :=
    Finset.sum_le_sum fun k hk ↦
      measureReal_compl_lowerRadiusEvent_le hd P hP hn hτ
        (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
  have hcard : ((Finset.Icc (Nat.ceil (constV d τ * Real.log (n : ℝ))) n).card : ℝ) ≤ (n : ℝ) := by
    have hV : 0 < constV d τ := constV_pos d hτ
    have ha : 1 ≤ Nat.ceil (constV d τ * Real.log (n : ℝ)) :=
      Nat.one_le_ceil_iff.mpr (mul_pos hV (by linarith))
    exact_mod_cast (Finset.card_le_card (Finset.Icc_subset_Icc_left ha)).trans_eq (by simp)
  have hn_pos : (0 : ℝ) < n := by positivity
  calc ∑ k ∈ Finset.Icc (Nat.ceil (constV d τ * Real.log (n : ℝ))) n,
        (Measure.pi fun _ : Fin n ↦ P).real (lowerRadiusEvent d n k P)ᶜ
      ≤ ((Finset.Icc (Nat.ceil (constV d τ * Real.log (n : ℝ))) n).card : ℝ) * (n : ℝ) ^ (-τ) := by
        simpa [Finset.sum_const, nsmul_eq_mul] using hsum
    _ ≤ (n : ℝ) * (n : ℝ) ^ (-τ) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (n : ℝ) ^ (1 - τ) := by
        nth_rw 1 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos, sub_eq_add_neg]

/-- Upper density-adapted neighbor distance bound: on `upperRadiusEvent d n k P τ`, for every
`x ∈ highDensityLevel (localDensity hP) n (constS d θ τ) k` (`1 ≤ k`, `1 ≤ n`),
`localDensity hP x * nnDist X x k ^ d ≤ constS d θ τ * k / n`. -/
theorem lem_bound_neighbours_density {d n k : ℕ} (hd : 1 ≤ d) {D θ τ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P)
    (hk1 : 1 ≤ k) (hn1 : 1 ≤ n) (hτ : 0 < τ)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hU : X ∈ upperRadiusEvent d n k P τ)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ highDensityLevel (localDensity hP) n (constS d θ τ) k) :
    localDensity hP x * (nnDist X x k) ^ d ≤ constS d θ τ * (k : ℝ) / (n : ℝ) := by
  have _hprob := hP.isProbabilityMeasure
  have hθ := hP.theta_pos
  let p := localDensity hP
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hS_pos : 0 < constS d θ τ := constS_pos d hθ hτ
  have hpx_pos : 0 < p x := lt_of_lt_of_le (by positivity) hx
  have hx_supp : x ∈ P.support := by
    by_contra hnot
    linarith [localDensity_eq_zero_of_notMem_support hP hnot]
  let hplus : ℝ := constB d τ * (k : ℝ) / (n : ℝ)
  have hhplus_pos : 0 < hplus := div_pos (mul_pos (constB_pos d hτ) hk_pos) hn_pos
  have hball1_ge : hplus ≤ P.real (Metric.closedBall x 1) := by
    have hlow := localMass_lower hP hx_supp ⟨zero_lt_one, le_rfl⟩
    simp only [one_pow, mul_one] at hlow
    have hS : hplus ≤ θ⁻¹ * p x := by
      have h1 : constS d θ τ * (k : ℝ) / (n : ℝ) = θ * hplus := by
        dsimp [hplus]; rw [constS_def]; ring
      rw [mem_highDensityLevel_iff, h1] at hx
      rw [mul_comm θ⁻¹ (p x)]
      exact (le_mul_inv_iff₀ hθ).mpr (by linarith)
    exact hS.trans hlow
  have hball1_le_one : P.real (Metric.closedBall x 1) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hhplus_le_one : hplus ≤ 1 := hball1_ge.trans hball1_le_one
  have hq_le_one : quantileBallRadius P hplus x ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact iInf₂_le 1 ⟨zero_lt_one, hball1_ge⟩
  have hq_lt_top : quantileBallRadius P hplus x < ⊤ := hq_le_one.trans_lt ENNReal.one_lt_top
  have hq_pos : 0 < quantileBallRadius P hplus x :=
    quantileBallRadius_pos_of_absCont hd P hP.absolutelyContinuous hhplus_pos x
  let ζ : ℝ := (quantileBallRadius P hplus x).toReal
  have hζ_pos : 0 < ζ := ENNReal.toReal_pos hq_pos.ne' hq_lt_top.ne
  have hζ_le_one : ζ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hq_le_one)
  have hζ_eq : ENNReal.ofReal ζ = quantileBallRadius P hplus x := ENNReal.ofReal_toReal hq_lt_top.ne
  have hballζ_le : P.real (Metric.closedBall x ζ) ≤ hplus := by
    rcases hhplus_le_one.eq_or_lt with hh1 | hh_lt
    · rw [hh1]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    · exact (measureReal_closedBall_quantileBallRadius_eq hd P hP.absolutelyContinuous
        hhplus_pos hh_lt x).le
  have hp_ζ : θ⁻¹ * p x * ζ ^ d ≤ hplus :=
    (localMass_lower hP hx_supp ⟨hζ_pos, hζ_le_one⟩).trans hballζ_le
  have hnn_le : nnDist X x k ≤ ζ := by
    have hUx := hU x
    rw [← hζ_eq] at hUx
    exact (ENNReal.ofReal_le_ofReal_iff hζ_pos.le).mp hUx
  have hpow_le : (nnDist X x k) ^ d ≤ ζ ^ d :=
    pow_le_pow_left₀ (nnDist_nonneg X x k) hnn_le d
  have hp_pow : p x * ζ ^ d ≤ constS d θ τ * (k : ℝ) / (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hp_ζ hθ.le
    have h1 : θ * (θ⁻¹ * p x * ζ ^ d) = p x * ζ ^ d := by field_simp [hθ.ne']
    have h2 : θ * hplus = constS d θ τ * (k : ℝ) / (n : ℝ) := by
      dsimp [hplus]; rw [constS_def]; ring
    linarith
  exact (mul_le_mul_of_nonneg_left hpow_le hpx_pos.le).trans hp_pow

/-- Variable-`k` version of `lem_bound_neighbours_density`: for `constS d θ τ ≤ c`, on
`upperRadiusEventAll d n P τ`, every `x ∈ varHighDensitySet (localDensity hP) n c k` with
`⌈log n⌉ ≤ k x ≤ n` satisfies
`localDensity hP x * nnDist X x (k x) ^ d ≤ constS d θ τ * k x / n`. -/
theorem lem_bound_variable_k_density {d n : ℕ} (hd : 1 ≤ d) {D θ τ c : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P)
    (hn : 3 ≤ n) (hτ : 0 < τ) (hc : constS d θ τ ≤ c)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hU : X ∈ upperRadiusEventAll d n P τ)
    {k : EuclideanSpace ℝ (Fin d) → ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ varHighDensitySet (localDensity hP) n c k)
    (hk_lo : Nat.ceil (Real.log (n : ℝ)) ≤ k x) (hk_hi : k x ≤ n) :
    localDensity hP x * (nnDist X x (k x)) ^ d ≤ constS d θ τ * (k x : ℝ) / (n : ℝ) := by
  have hlog : 1 ≤ Real.log (n : ℝ) := one_le_real_log_of_three_le hn
  have hk1 : 1 ≤ k x := (Nat.one_le_ceil_iff.mpr (by linarith)).trans hk_lo
  have hUx : X ∈ upperRadiusEvent d n (k x) P τ := by
    rw [upperRadiusEventAll, Set.mem_iInter₂] at hU
    exact hU (k x) (Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩)
  exact lem_bound_neighbours_density hd hP hk1 (by omega) hτ hUx
    (varHighDensitySet_subset_of_le (localDensity hP) n hc k hx)

/-- Lower density-adapted neighbor distance bound: on `lowerRadiusEvent d n k P`, for every
`x ∈ highDensityLevel (localDensity hP) n (constC2 θ) k` (`1 ≤ k ≤ n`),
`constC1 * k / (θ * n) ≤ localDensity hP x * nnDist X x k ^ d` and `0 < nnDist X x k`. -/
theorem lem_lower_bound_neighbours_density {d n k : ℕ} (hd : 1 ≤ d) {D θ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P)
    (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hL : X ∈ lowerRadiusEvent d n k P)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ highDensityLevel (localDensity hP) n (constC2 θ) k) :
    constC1 * (k : ℝ) / (θ * (n : ℝ)) ≤ localDensity hP x * (nnDist X x k) ^ d ∧
      0 < nnDist X x k := by
  have _hprob := hP.isProbabilityMeasure
  have hθ := hP.theta_pos
  have hn1 : 1 ≤ n := hk1.trans hkn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  let p := localDensity hP
  have hpx_pos : 0 < p x :=
    lt_of_lt_of_le (div_pos (mul_pos (constC2_pos hθ) hk_pos) hn_pos) hx
  have hx_supp : x ∈ P.support := by
    by_contra hnot
    linarith [localDensity_eq_zero_of_notMem_support hP hnot]
  let hminus : ℝ := constC1 * (k : ℝ) / (n : ℝ)
  have hhminus_pos : 0 < hminus :=
    div_pos (mul_pos constC1_pos_lt_one.1 hk_pos) hn_pos
  have hhminus_lt : hminus < 1 := by
    have hkn_real : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hkn)
    dsimp [hminus]
    rw [mul_div_assoc]
    exact (mul_le_of_le_one_right constC1_pos_lt_one.1.le hkn_real).trans_lt
      constC1_pos_lt_one.2
  have hball1_ge : hminus ≤ P.real (Metric.closedBall x 1) := by
    have hlow := localMass_lower hP hx_supp ⟨zero_lt_one, le_rfl⟩
    simp only [one_pow, mul_one] at hlow
    have hC : hminus ≤ θ⁻¹ * p x := by
      have h1 : constC2 θ * (k : ℝ) / (n : ℝ) = θ * hminus := by
        dsimp [hminus]; rw [constC2_def]; ring
      rw [mem_highDensityLevel_iff, h1] at hx
      rw [mul_comm θ⁻¹ (p x)]
      exact (le_mul_inv_iff₀ hθ).mpr (by linarith)
    exact hC.trans hlow
  have hq_le_one : quantileBallRadius P hminus x ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact iInf₂_le 1 ⟨zero_lt_one, hball1_ge⟩
  have hq_lt_top : quantileBallRadius P hminus x < ⊤ := hq_le_one.trans_lt ENNReal.one_lt_top
  have hq_pos : 0 < quantileBallRadius P hminus x :=
    quantileBallRadius_pos_of_absCont hd P hP.absolutelyContinuous hhminus_pos x
  let ζ : ℝ := (quantileBallRadius P hminus x).toReal
  have hζ_pos : 0 < ζ := ENNReal.toReal_pos hq_pos.ne' hq_lt_top.ne
  have hζ_le_one : ζ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hq_le_one)
  have hζ_eq : ENNReal.ofReal ζ = quantileBallRadius P hminus x :=
    ENNReal.ofReal_toReal hq_lt_top.ne
  have hballζ : P.real (Metric.closedBall x ζ) = hminus :=
    measureReal_closedBall_quantileBallRadius_eq hd P hP.absolutelyContinuous
      hhminus_pos hhminus_lt x
  have hhminus_le : hminus ≤ θ * p x * ζ ^ d := by
    rw [← hballζ]
    exact localMass_upper hP hx_supp ⟨hζ_pos, hζ_le_one⟩
  have hζ_lt_nn : ζ < nnDist X x k := by
    have hLx := hL x
    rw [← hζ_eq] at hLx
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp hLx).1
  have hnn_pos : 0 < nnDist X x k := hζ_pos.trans hζ_lt_nn
  have hpow_le : ζ ^ d ≤ (nnDist X x k) ^ d :=
    pow_le_pow_left₀ hζ_pos.le hζ_lt_nn.le d
  have hp_pow : constC1 * (k : ℝ) / (θ * (n : ℝ)) ≤ p x * ζ ^ d := by
    have hdiv := div_le_div_of_nonneg_right hhminus_le hθ.le
    rw [show θ * p x * ζ ^ d / θ = p x * ζ ^ d by field_simp [hθ.ne'],
      show hminus / θ = constC1 * (k : ℝ) / (θ * (n : ℝ)) by dsimp [hminus]; ring] at hdiv
    exact hdiv
  exact ⟨hp_pow.trans (mul_le_mul_of_nonneg_left hpow_le hpx_pos.le), hnn_pos⟩

end RadiusEvents

/-! ### 3. Regression bias, sub-exponential noise concentration, and decomposition -/

section RegressionDecomp

/-- The `k`-NN regression estimator on sample `(X, Y)`. -/
@[expose] noncomputable def nnRegEstimator {Ω E : Type*} [PseudoMetricSpace E] {n : ℕ}
    (k : E → ℕ) (X : Fin n → Ω → E) (Y : Fin n → Ω → ℝ) (ω : Ω) (x : E) : ℝ :=
  nnEstimator k (fun i ↦ X i ω) (fun i ↦ Y i ω) x

/-- The conditional mean `k`-NN estimator `x ↦ k(x)⁻¹ ∑_{i < k(x)} f_star(X_{(i)}(x))`. -/
@[expose] noncomputable def nnCondMean {Ω E : Type*} [PseudoMetricSpace E] {n : ℕ}
    (k : E → ℕ) (X : Fin n → Ω → E) (f_star : E → ℝ) (ω : Ω) (x : E) : ℝ :=
  nnEstimator k (fun i ↦ X i ω) (fun i ↦ f_star (X i ω)) x

/-- Definitional unfolding of `nnRegEstimator`. -/
lemma nnRegEstimator_def {Ω E : Type*} [PseudoMetricSpace E] {n : ℕ}
    (k : E → ℕ) (X : Fin n → Ω → E) (Y : Fin n → Ω → ℝ) (ω : Ω) (x : E) :
    nnRegEstimator k X Y ω x = nnEstimator k (fun i ↦ X i ω) (fun i ↦ Y i ω) x := rfl

/-- Definitional unfolding of `nnCondMean`. -/
lemma nnCondMean_def {Ω E : Type*} [PseudoMetricSpace E] {n : ℕ}
    (k : E → ℕ) (X : Fin n → Ω → E) (f_star : E → ℝ) (ω : Ω) (x : E) :
    nnCondMean k X f_star ω x = nnEstimator k (fun i ↦ X i ω) (fun i ↦ f_star (X i ω)) x := rfl

/-- Under `Y = f_star(X) + ε`, `nnRegEstimator - nnCondMean` equals the pure-noise `k`-NN
average `nnEstimator k X ε`. -/
lemma nnRegEstimator_sub_nnCondMean {Ω E : Type*} [PseudoMetricSpace E] {n : ℕ}
    (k : E → ℕ) (X : Fin n → Ω → E) (ε Y : Fin n → Ω → ℝ) (f_star : E → ℝ)
    (hY : ∀ i ω, Y i ω = f_star (X i ω) + ε i ω) (ω : Ω) (x : E) :
    nnRegEstimator k X Y ω x - nnCondMean k X f_star ω x =
      nnEstimator k (fun i ↦ X i ω) (fun i ↦ ε i ω) x := by
  have hfn : (fun i ↦ Y i ω) = (fun i ↦ f_star (X i ω)) + fun i ↦ ε i ω :=
    funext fun i ↦ hY i ω
  rw [nnRegEstimator_def, nnCondMean_def, hfn, nnEstimator_add]
  ring

/-- Distance from `z` to its rank-`i` neighbor equals `nnDist x z (i + 1)`. -/
lemma dist_nnOrder_eq_nnDist {α : Type*} [PseudoMetricSpace α] {n : ℕ}
    (x : Fin n → α) (z : α) (i : Fin n) :
    dist z (x (nnOrder x z i)) = nnDist x z ((i : ℕ) + 1) := by
  rw [nnDist_of_pos_le (Nat.succ_pos _) i.isLt]
  simp

/-- Pointwise Hölder bias bound (Part 1): for `f_star ∈ holderBall d L β` (`0 ≤ β`) and
`1 ≤ k x ≤ n`, `|f̄(x) - f_star(x)|` is bounded by `2 * L`, by the averaged neighbor distance power
`L * (k x)⁻¹ * ∑_{i < k x} nnDist X x (i + 1) ^ β`, and by `L * nnDist X x (k x) ^ β`. -/
theorem lem_bias_term_part1 {d n : ℕ} {L β : ℝ} (hβ : 0 ≤ β)
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f_star ∈ holderBall d L β)
    {k : EuclideanSpace ℝ (Fin d) → ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hk1 : 1 ≤ k x) (hkn : k x ≤ n) :
    |nnEstimator k X (fun i ↦ f_star (X i)) x - f_star x| ≤ 2 * L ∧
      |nnEstimator k X (fun i ↦ f_star (X i)) x - f_star x| ≤
        L * ((k x : ℝ)⁻¹ *
          ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k x,
            (nnDist X x ((i : ℕ) + 1)) ^ β) ∧
      |nnEstimator k X (fun i ↦ f_star (X i)) x - f_star x| ≤ L * (nnDist X x (k x)) ^ β := by
  have hL : 0 ≤ L := nonneg_of_mem_holderBall hf
  have hk_pos : (0 : ℝ) < k x := Nat.cast_pos.mpr hk1
  have hdev := abs_nnEstimator_sub_le (x := X) (y := fun i ↦ f_star (X i)) hk1 hkn (f_star x)
  have hcard : ((Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k x).card : ℝ) = (k x : ℝ) := by
    have himg : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k x) =
        Finset.univ.image (Fin.castLE hkn : Fin (k x) → Fin n) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun hi ↦ ⟨⟨i, hi⟩, Fin.ext rfl⟩, ?_⟩
      rintro ⟨a, ha⟩; rw [← congrArg Fin.val ha]; exact a.isLt
    rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hkn), Finset.card_univ,
      Fintype.card_fin]
  have h1 : |nnEstimator k X (fun i ↦ f_star (X i)) x - f_star x| ≤ 2 * L := by
    refine hdev.trans ?_
    calc (k x : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k x,
            |f_star (X (nnOrder X x i)) - f_star x|
        ≤ (k x : ℝ)⁻¹ * ∑ _ ∈ Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k x, (2 * L) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            abs_sub_le_two_mul_of_mem_holderBall hf _ _) (by positivity)
      _ = 2 * L := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard, ← mul_assoc, inv_mul_cancel₀ hk_pos.ne',
            one_mul]
  have h2 : |nnEstimator k X (fun i ↦ f_star (X i)) x - f_star x| ≤
      L * ((k x : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k x,
        (nnDist X x ((i : ℕ) + 1)) ^ β) := by
    refine hdev.trans ?_
    have hsum : ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k x,
          |f_star (X (nnOrder X x i)) - f_star x| ≤
        ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k x,
          L * (nnDist X x ((i : ℕ) + 1)) ^ β := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← dist_nnOrder_eq_nnDist, dist_comm x]
      exact abs_sub_le_of_mem_holderBall hf _ _
    rw [← Finset.mul_sum] at hsum
    calc (k x : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k x,
            |f_star (X (nnOrder X x i)) - f_star x|
        ≤ (k x : ℝ)⁻¹ * (L * ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k x,
            (nnDist X x ((i : ℕ) + 1)) ^ β) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = L * ((k x : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k x,
            (nnDist X x ((i : ℕ) + 1)) ^ β) := by ring
  have h3 : |nnEstimator k X (fun i ↦ f_star (X i)) x - f_star x| ≤ L * (nnDist X x (k x)) ^ β := by
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hL)
    calc (k x : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k x,
            (nnDist X x ((i : ℕ) + 1)) ^ β
        ≤ (k x : ℝ)⁻¹ * ∑ _ ∈ Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k x,
            (nnDist X x (k x)) ^ β := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (by positivity)
          exact Real.rpow_le_rpow (nnDist_nonneg X x _)
            (nnDist_mono X x (Finset.mem_filter.mp hi).2 hkn) hβ
      _ = (nnDist X x (k x)) ^ β := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard, ← mul_assoc, inv_mul_cancel₀ hk_pos.ne',
            one_mul]
  exact ⟨h1, h2, h3⟩

/-- Uniform density-weighted Hölder bias bound (repaired Part 2 with the missing factor `L`):
on `upperRadiusEventAll d n P τ`, for every
`x ∈ varHighDensitySet (localDensity hP) n (constS d θ τ) k` with `⌈log n⌉ ≤ k x ≤ n`,
`(localDensity hP x) ^ (β / d) * |f̄(x) - f_star(x)| / (k x) ^ (β / d) ≤`
`L * (constS d θ τ / n) ^ (β / d)`. -/
theorem lem_bias_term_part2 {d n : ℕ} (hd : 1 ≤ d) {D θ τ L β : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P)
    (hn : 3 ≤ n) (hτ : 0 < τ) (hβ : 0 < β)
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f_star ∈ holderBall d L β)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hU : X ∈ upperRadiusEventAll d n P τ)
    {k : EuclideanSpace ℝ (Fin d) → ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ varHighDensitySet (localDensity hP) n (constS d θ τ) k)
    (hk_lo : Nat.ceil (Real.log (n : ℝ)) ≤ k x) (hk_hi : k x ≤ n) :
    (localDensity hP x) ^ (β / (d : ℝ)) *
        |nnEstimator k X (fun i ↦ f_star (X i)) x - f_star x| / (k x : ℝ) ^ (β / (d : ℝ)) ≤
      L * (constS d θ τ / (n : ℝ)) ^ (β / (d : ℝ)) := by
  have hθ := hP.theta_pos
  have hL : 0 ≤ L := nonneg_of_mem_holderBall hf
  have hlog : 1 ≤ Real.log (n : ℝ) := one_le_real_log_of_three_le hn
  have hk1 : 1 ≤ k x := (Nat.one_le_ceil_iff.mpr (by linarith)).trans hk_lo
  have hk_pos : (0 : ℝ) < k x := Nat.cast_pos.mpr hk1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hS_pos : 0 < constS d θ τ := constS_pos d hθ hτ
  have hpx_pos : 0 < localDensity hP x :=
    lt_of_lt_of_le (div_pos (mul_pos hS_pos hk_pos) hn_pos) hx
  have hdist := lem_bound_variable_k_density hd hP hn hτ le_rfl hU hx hk_lo hk_hi
  have hpow_d : (localDensity hP x * (nnDist X x (k x)) ^ d) ^ (β / (d : ℝ)) ≤
      (constS d θ τ * (k x : ℝ) / (n : ℝ)) ^ (β / (d : ℝ)) :=
    Real.rpow_le_rpow (mul_nonneg hpx_pos.le (pow_nonneg (nnDist_nonneg _ _ _) d))
      hdist (by positivity)
  have hLHS_eq : (localDensity hP x * (nnDist X x (k x)) ^ d) ^ (β / (d : ℝ)) =
      (localDensity hP x) ^ (β / (d : ℝ)) * (nnDist X x (k x)) ^ β := by
    rw [Real.mul_rpow hpx_pos.le (pow_nonneg (nnDist_nonneg _ _ _) d),
      ← Real.rpow_natCast (nnDist X x (k x)) d, ← Real.rpow_mul (nnDist_nonneg _ _ _),
      mul_div_cancel₀ β hd_pos.ne']
  have hRHS_eq : (constS d θ τ * (k x : ℝ) / (n : ℝ)) ^ (β / (d : ℝ)) =
      (constS d θ τ / (n : ℝ)) ^ (β / (d : ℝ)) * (k x : ℝ) ^ (β / (d : ℝ)) := by
    rw [show constS d θ τ * (k x : ℝ) / (n : ℝ) = (constS d θ τ / (n : ℝ)) * (k x : ℝ) by ring,
      Real.mul_rpow (by positivity) hk_pos.le]
  rw [hLHS_eq, hRHS_eq] at hpow_d
  have hbias := (lem_bias_term_part1 (X := X) hβ.le hf hk1 hk_hi).2.2
  have hk_pow_pos : 0 < (k x : ℝ) ^ (β / (d : ℝ)) := Real.rpow_pos_of_pos hk_pos _
  refine (div_le_iff₀ hk_pow_pos).mpr ?_
  calc (localDensity hP x) ^ (β / (d : ℝ)) * |nnEstimator k X (fun i ↦ f_star (X i)) x - f_star x|
      ≤ (localDensity hP x) ^ (β / (d : ℝ)) * (L * (nnDist X x (k x)) ^ β) :=
        mul_le_mul_of_nonneg_left hbias (Real.rpow_nonneg hpx_pos.le _)
    _ = L * ((localDensity hP x) ^ (β / (d : ℝ)) * (nnDist X x (k x)) ^ β) := by ring
    _ ≤ L * ((constS d θ τ / (n : ℝ)) ^ (β / (d : ℝ)) * (k x : ℝ) ^ (β / (d : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow_d hL
    _ = L * (constS d θ τ / (n : ℝ)) ^ (β / (d : ℝ)) * (k x : ℝ) ^ (β / (d : ℝ)) := by ring

private lemma isRegressionSample_measurable_witness {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} {P_ε : Measure ℝ}
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ε Y : Fin n → Ω → ℝ} {μ : Measure Ω}
    (hreg : IsRegressionSample d n P_X P_ε f_star X ε Y μ) (hn : 1 ≤ n) :
    let i₀ : Fin n := ⟨0, hn⟩
    ∃ (X' : Ω → Fin n → EuclideanSpace ℝ (Fin d)) (ε' : Fin n → Ω → ℝ),
      Measurable X' ∧ (∀ i, Measurable (ε' i)) ∧
      iIndepFun ε' μ ∧ (∀ i j, IdentDistrib (ε' i) (ε' j) μ μ) ∧
      IndepFun X' (fun ω i ↦ ε' i ω) μ ∧
      (∀ᵐ ω ∂μ, (fun i ↦ X i ω) = X' ω ∧ ∀ i, ε i ω = ε' i ω) ∧
      ∀ {α ν : ℝ}, IsSubExpNoise α ν P_ε →
        HasTwoSidedSubGammaMGF (ε' i₀) (Real.toNNReal (ν ^ 2)) (Real.toNNReal α) μ := by
  have _hprob := hreg.1.1
  let i₀ : Fin n := ⟨0, hn⟩
  have hX_vec : AEMeasurable (fun ω i ↦ X i ω) μ :=
    aemeasurable_pi_iff.mpr fun i ↦ (hreg.1.hasLaw_covariate i).aemeasurable
  have hε_ae : ∀ i : Fin n, AEMeasurable (ε i) μ := fun i ↦ (hreg.1.hasLaw_noise i).aemeasurable
  let X' : Ω → Fin n → EuclideanSpace ℝ (Fin d) := hX_vec.mk _
  let ε' : Fin n → Ω → ℝ := fun i ↦ (hε_ae i).mk _
  have hX_meas : Measurable X' := hX_vec.measurable_mk
  have hε_meas : ∀ i, Measurable (ε' i) := fun i ↦ (hε_ae i).measurable_mk
  have hX_ae_eq : (fun ω i ↦ X i ω) =ᵐ[μ] X' := hX_vec.ae_eq_mk
  have hε_ae_eq : ∀ i, ε i =ᵐ[μ] ε' i := fun i ↦ (hε_ae i).ae_eq_mk
  have hε_vec_ae : (fun ω i ↦ ε i ω) =ᵐ[μ] fun ω i ↦ ε' i ω := by
    have hall : ∀ᵐ ω ∂μ, ∀ i : Fin n, ε i ω = ε' i ω := ae_all_iff.mpr hε_ae_eq
    filter_upwards [hall] with ω hω
    funext i; exact hω i
  have hε_indep : iIndepFun ε' μ := hreg.1.iIndepFun_noise.congr hε_ae_eq
  have hε_ident : ∀ i j, IdentDistrib (ε' i) (ε' j) μ μ := fun i j ↦ by
    have hi := hreg.1.hasLaw_noise i; have hj := hreg.1.hasLaw_noise j
    refine ⟨(hε_meas i).aemeasurable, (hε_meas j).aemeasurable, ?_⟩
    calc μ.map (ε' i) = μ.map (ε i) := Measure.map_congr (hε_ae_eq i).symm
      _ = P_ε := hi.map_eq
      _ = μ.map (ε j) := hj.map_eq.symm
      _ = μ.map (ε' j) := Measure.map_congr (hε_ae_eq j)
  have hXε : IndepFun X' (fun ω i ↦ ε' i ω) μ :=
    hreg.1.indepFun_covariate_noise.congr hX_ae_eq hε_vec_ae
  have hae_both : ∀ᵐ ω ∂μ, (fun i ↦ X i ω) = X' ω ∧ ∀ i, ε i ω = ε' i ω := by
    have hall : ∀ᵐ ω ∂μ, ∀ i : Fin n, ε i ω = ε' i ω := ae_all_iff.mpr hε_ae_eq
    filter_upwards [hX_ae_eq, hall] with ω hω1 hω2
    exact ⟨hω1, hω2⟩
  refine ⟨X', ε', hX_meas, hε_meas, hε_indep, hε_ident, hXε, hae_both, fun hε ↦ ?_⟩
  exact (hreg.1.hasTwoSidedSubGammaMGF_noise hε i₀).congr (hε_ae_eq i₀)

/-- Repaired general uniform variance bound for a local `k`-NN regression estimator under
sub-exponential noise (two-regime sub-gamma Bernstein tail). -/
theorem prop_variance_bound_general {Ω : Type*} [MeasurableSpace Ω] {d n k_min : ℕ}
    (hd : 1 ≤ d) (hn : 2 * d ≤ n) (hk_min1 : 1 ≤ k_min) (hk_min_n : k_min ≤ n)
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} {P_ε : Measure ℝ}
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ε Y : Fin n → Ω → ℝ} {μ : Measure Ω}
    (hreg : IsRegressionSample d n P_X P_ε f_star X ε Y μ)
    {α ν : ℝ} (hε : IsSubExpNoise α ν P_ε)
    (k : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℕ)
    {η : ℝ} (hη : 0 ≤ η) :
    μ.real {ω | ∃ x : EuclideanSpace ℝ (Fin d),
        k_min ≤ k (fun i ↦ X i ω) x ∧ k (fun i ↦ X i ω) x ≤ n ∧
        η ≤ √(k (fun i ↦ X i ω) x : ℝ) *
          |nnRegEstimator (k (fun i ↦ X i ω)) X Y ω x -
            nnCondMean (k (fun i ↦ X i ω)) X f_star ω x|} ≤
      2 * ((25 : ℝ) / (d : ℝ)) ^ d * (n : ℝ) ^ (2 * d + 1) *
        Real.exp (-η ^ 2 / (2 * (ν ^ 2 + α / √(k_min : ℝ) * η))) := by
  have _hprob := hreg.1.1
  have hn1 : 1 ≤ n := hk_min1.trans hk_min_n
  obtain ⟨X', ε', hX_meas, hε_meas, hε_indep, hε_ident, hXε, hae, hsg⟩ :=
    isRegressionSample_measurable_witness hreg hn1
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hconc := measureReal_exists_sqrt_mul_nnEstimator_sub_le (E := EuclideanSpace ℝ (Fin d))
    (by rw [hfin]; exact hd) (by rw [hfin]; exact hn) hk_min1 hk_min_n
    hX_meas hε_meas hε_indep hε_ident hXε (hsg hε) k hη
  have hcongr : μ.real {ω | ∃ x : EuclideanSpace ℝ (Fin d),
        k_min ≤ k (fun i ↦ X i ω) x ∧ k (fun i ↦ X i ω) x ≤ n ∧
        η ≤ √(k (fun i ↦ X i ω) x : ℝ) *
          |nnRegEstimator (k (fun i ↦ X i ω)) X Y ω x -
            nnCondMean (k (fun i ↦ X i ω)) X f_star ω x|} =
      μ.real {ω | ∃ z : EuclideanSpace ℝ (Fin d),
        k_min ≤ k (X' ω) z ∧ k (X' ω) z ≤ n ∧
        η ≤ √(k (X' ω) z : ℝ) * |nnEstimator (k (X' ω)) (X' ω) (fun i ↦ ε' i ω) z|} := by
    refine measureReal_congr ?_
    filter_upwards [hae] with ω ⟨hXeq, hεeq⟩
    have hεfun : (fun i ↦ ε i ω) = fun i ↦ ε' i ω := funext hεeq
    simp_rw [nnRegEstimator_sub_nnCondMean _ X ε Y f_star hreg.2, hXeq, hεfun]
  rw [hcongr]
  have hcoe_v : ((Real.toNNReal (ν ^ 2) : ℝ≥0) : ℝ) = ν ^ 2 :=
    Real.coe_toNNReal _ (sq_nonneg ν)
  have hcoe_a : ((Real.toNNReal α : ℝ≥0) : ℝ) = α :=
    Real.coe_toNNReal _ hε.alpha_pos.le
  rw [hfin, hcoe_v, hcoe_a] at hconc
  exact hconc

/-- Uniform logarithmic variance event `V_n^P(f̂)`: for all `x` with `⌈log n⌉ ≤ k(X, x) ≤ n`,
`√k(x) * |f̂(x) - f̄(x)| ≤ √(C_τ * log n)`. -/
@[expose] def varNoiseEvent {Ω : Type*} {d n : ℕ} (α ν τ : ℝ)
    (k : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℕ)
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (f_star : EuclideanSpace ℝ (Fin d) → ℝ)
    (Y : Fin n → Ω → ℝ) : Set Ω :=
  {ω | ∀ x : EuclideanSpace ℝ (Fin d),
    Nat.ceil (Real.log (n : ℝ)) ≤ k (fun i ↦ X i ω) x → k (fun i ↦ X i ω) x ≤ n →
      √(k (fun i ↦ X i ω) x : ℝ) *
        |nnRegEstimator (k (fun i ↦ X i ω)) X Y ω x -
          nnCondMean (k (fun i ↦ X i ω)) X f_star ω x| ≤
        √(constNoiseC d α ν τ * Real.log (n : ℝ))}

/-- Membership characterization for `varNoiseEvent`. -/
@[simp, grind =]
lemma mem_varNoiseEvent_iff {Ω : Type*} {d n : ℕ} {α ν τ : ℝ}
    {k : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℕ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {f_star : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y : Fin n → Ω → ℝ} {ω : Ω} :
    ω ∈ varNoiseEvent α ν τ k X f_star Y ↔
      ∀ x : EuclideanSpace ℝ (Fin d),
        Nat.ceil (Real.log (n : ℝ)) ≤ k (fun i ↦ X i ω) x → k (fun i ↦ X i ω) x ≤ n →
          √(k (fun i ↦ X i ω) x : ℝ) *
            |nnRegEstimator (k (fun i ↦ X i ω)) X Y ω x -
              nnCondMean (k (fun i ↦ X i ω)) X f_star ω x| ≤
            √(constNoiseC d α ν τ * Real.log (n : ℝ)) := Iff.rfl

/-- Repaired logarithmic uniform variance bound for sub-exponential noise: when
`max 3 (2 * d) ≤ n` and `0 < τ`, `μ.real (varNoiseEvent α ν τ k X f_star Y)ᶜ ≤ n ^ (-τ)`. -/
theorem cor_variance_bound_log {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ}
    (hd : 1 ≤ d) (hn : max 3 (2 * d) ≤ n)
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} {P_ε : Measure ℝ}
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {ε Y : Fin n → Ω → ℝ} {μ : Measure Ω}
    (hreg : IsRegressionSample d n P_X P_ε f_star X ε Y μ)
    {α ν τ : ℝ} (hε : IsSubExpNoise α ν P_ε) (hτ : 0 < τ)
    (k : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℕ) :
    μ.real (varNoiseEvent α ν τ k X f_star Y)ᶜ ≤ (n : ℝ) ^ (-τ) := by
  have _hprob := hreg.1.1
  have hn1 : 1 ≤ n := by omega
  obtain ⟨X', ε', hX_meas, hε_meas, hε_indep, hε_ident, hXε, hae, hsg⟩ :=
    isRegressionSample_measurable_witness hreg hn1
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hsg' :
      HasTwoSidedSubGammaMGF (ε' ⟨0, hn1⟩) ⟨ν ^ 2, sq_nonneg ν⟩ ⟨α, hε.alpha_pos.le⟩ μ :=
    (hsg hε).mono (le_of_eq (NNReal.coe_inj.mp (Real.coe_toNNReal _ (sq_nonneg ν))))
      (le_of_eq (NNReal.coe_inj.mp (Real.coe_toNNReal _ hε.alpha_pos.le)))
  have hconc := measureReal_exists_sqrt_mul_nnEstimator_sub_log_le (E := EuclideanSpace ℝ (Fin d))
    (by rw [hfin]; exact hd) (by rw [hfin]; exact hn) hX_meas hε_meas hε_indep hε_ident hXε
    hε.nu_pos.le hε.alpha_pos.le (Or.inl hε.nu_pos) hτ hsg' k
  let badPrime : Set Ω := {ω | ∃ z : EuclideanSpace ℝ (Fin d),
    Nat.ceil (Real.log (n : ℝ)) ≤ k (X' ω) z ∧ k (X' ω) z ≤ n ∧
    √(constNoiseC d α ν τ * Real.log (n : ℝ)) ≤
      √(k (X' ω) z : ℝ) * |nnEstimator (k (X' ω)) (X' ω) (fun i ↦ ε' i ω) z|}
  have hsub : (varNoiseEvent α ν τ k X f_star Y)ᶜ \
      {ω | (fun i ↦ X i ω) = X' ω ∧ ∀ i, ε i ω = ε' i ω}ᶜ ⊆ badPrime := by
    rintro ω ⟨hbad, hok⟩
    rw [Set.notMem_compl_iff] at hok
    rcases hok with ⟨hXeq, hεeq⟩
    rw [Set.mem_compl_iff, mem_varNoiseEvent_iff] at hbad
    push Not at hbad
    rcases hbad with ⟨z, hz1, hz2, hlt⟩
    refine ⟨z, hXeq ▸ hz1, hXeq ▸ hz2, ?_⟩
    have hεfun : (fun i ↦ ε i ω) = fun i ↦ ε' i ω := funext hεeq
    rw [nnRegEstimator_sub_nnCondMean _ X ε Y f_star hreg.2, hXeq, hεfun] at hlt
    exact hlt.le
  have hnull_le : μ.real (varNoiseEvent α ν τ k X f_star Y)ᶜ ≤ μ.real badPrime := by
    have hsub2 : (varNoiseEvent α ν τ k X f_star Y)ᶜ ⊆
        badPrime ∪ {ω | (fun i ↦ X i ω) = X' ω ∧ ∀ i, ε i ω = ε' i ω}ᶜ := fun ω hω ↦ by
      by_cases hok : ω ∈ {ω | (fun i ↦ X i ω) = X' ω ∧ ∀ i, ε i ω = ε' i ω}ᶜ
      · exact Or.inr hok
      · exact Or.inl (hsub ⟨hω, hok⟩)
    have hnull : μ.real {ω | (fun i ↦ X i ω) = X' ω ∧ ∀ i, ε i ω = ε' i ω}ᶜ = 0 := by
      change μ.real {ω | ¬((fun i ↦ X i ω) = X' ω ∧ ∀ i, ε i ω = ε' i ω)} = 0
      rw [measureReal_def, ae_iff.mp hae, ENNReal.toReal_zero]
    refine (measureReal_mono hsub2 (measure_ne_top _ _)).trans ?_
    exact (measureReal_union_le _ _).trans (by rw [hnull, add_zero])
  rw [hfin] at hconc
  exact hnull_le.trans hconc

/-- Pointwise bias–variance decomposition for a local `k`-NN regression estimator on
`upperRadiusEventAll d n P τ ∩ varNoiseEvent α ν τ k X f_star Y`. -/
theorem prop_decomp_knn {Ω : Type*} {d n : ℕ} (hd : 1 ≤ d) (hn : 3 ≤ n)
    {D θ τ α ν L β : ℝ} {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : InLocalMassClass D θ P)
    (hτ : 0 < τ) (hβ : 0 < β) {f_star : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f_star ∈ holderBall d L β)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
    {k : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℕ}
    {Δ : Set (EuclideanSpace ℝ (Fin d))} [DecidablePred (· ∈ Δ)] {ω : Ω}
    (hk_bounds : ∀ x, Nat.ceil (Real.log (n : ℝ)) ≤ k (fun i ↦ X i ω) x ∧
      k (fun i ↦ X i ω) x ≤ n)
    (hΔ : Δ ⊆ varHighDensitySet (localDensity hP) n (constS d θ τ) (k (fun i ↦ X i ω)))
    (hU : (fun i ↦ X i ω) ∈ upperRadiusEventAll d n P τ)
    (hV : ω ∈ varNoiseEvent α ν τ k X f_star Y) (x : EuclideanSpace ℝ (Fin d)) :
    (nnRegEstimator (k (fun i ↦ X i ω)) X Y ω x - f_star x) ^ 2 ≤
      2 * constNoiseC d α ν τ * Real.log (n : ℝ) / (k (fun i ↦ X i ω) x : ℝ) +
        (if x ∈ Δ then
          8 * L ^ 2 * (constS d θ τ * (k (fun i ↦ X i ω) x : ℝ) /
            ((n : ℝ) * localDensity hP x)) ^ (2 * β / (d : ℝ))
        else 8 * L ^ 2) := by
  let kω := k (fun i ↦ X i ω)
  let Xω := fun i ↦ X i ω
  have hlog : 1 ≤ Real.log (n : ℝ) := one_le_real_log_of_three_le hn
  have hk_lo := (hk_bounds x).1
  have hk_hi := (hk_bounds x).2
  have hk1 : 1 ≤ kω x := (Nat.one_le_ceil_iff.mpr (by linarith)).trans hk_lo
  have hk_pos : (0 : ℝ) < kω x := Nat.cast_pos.mpr hk1
  have hsplit : (nnRegEstimator kω X Y ω x - f_star x) ^ 2 ≤
      2 * (nnRegEstimator kω X Y ω x - nnCondMean kω X f_star ω x) ^ 2 +
        2 * (nnCondMean kω X f_star ω x - f_star x) ^ 2 := by
    have ha := sq_nonneg ((nnRegEstimator kω X Y ω x - nnCondMean kω X f_star ω x) -
      (nnCondMean kω X f_star ω x - f_star x))
    nlinarith
  have hvar_bd : 2 * (nnRegEstimator kω X Y ω x - nnCondMean kω X f_star ω x) ^ 2 ≤
      2 * constNoiseC d α ν τ * Real.log (n : ℝ) / (kω x : ℝ) := by
    have hVx := hV x hk_lo hk_hi
    have hsq := pow_le_pow_left₀ (by positivity) hVx 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), sq_abs,
      Real.sq_sqrt (mul_nonneg (constNoiseC_nonneg _ _ _ _) (by linarith))] at hsq
    have hdiv : (nnRegEstimator kω X Y ω x - nnCondMean kω X f_star ω x) ^ 2 ≤
        constNoiseC d α ν τ * Real.log (n : ℝ) / (kω x : ℝ) :=
      (le_div_iff₀ hk_pos).mpr (by linarith)
    calc 2 * (nnRegEstimator kω X Y ω x - nnCondMean kω X f_star ω x) ^ 2
        ≤ 2 * (constNoiseC d α ν τ * Real.log (n : ℝ) / (kω x : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv zero_le_two
      _ = 2 * constNoiseC d α ν τ * Real.log (n : ℝ) / (kω x : ℝ) := by ring
  have hL : 0 ≤ L := nonneg_of_mem_holderBall hf
  have hbias_bd : 2 * (nnCondMean kω X f_star ω x - f_star x) ^ 2 ≤
      if x ∈ Δ then
        8 * L ^ 2 * (constS d θ τ * (kω x : ℝ) / ((n : ℝ) * localDensity hP x)) ^
          (2 * β / (d : ℝ))
      else 8 * L ^ 2 := by
    by_cases hx : x ∈ Δ
    · simp only [hx, ↓reduceIte]
      have hxΘ := hΔ hx
      have hS_pos : 0 < constS d θ τ := constS_pos d hP.theta_pos hτ
      have hn_pos : (0 : ℝ) < n := by positivity
      have hpx_pos : 0 < localDensity hP x :=
        lt_of_lt_of_le (div_pos (mul_pos hS_pos hk_pos) hn_pos) hxΘ
      have h2 := lem_bias_term_part2 hd hP hn hτ hβ hf hU hxΘ hk_lo hk_hi
      have hk_rpow_pos : 0 < (kω x : ℝ) ^ (β / (d : ℝ)) := Real.rpow_pos_of_pos hk_pos _
      have hp_rpow_pos : 0 < (localDensity hP x) ^ (β / (d : ℝ)) :=
        Real.rpow_pos_of_pos hpx_pos _
      have habs : |nnCondMean kω X f_star ω x - f_star x| ≤
          L * (constS d θ τ * (kω x : ℝ) / ((n : ℝ) * localDensity hP x)) ^ (β / (d : ℝ)) := by
        rw [nnCondMean_def]
        have hmul := (div_le_iff₀ hk_rpow_pos).mp h2
        have hle : |nnEstimator kω Xω (fun i ↦ f_star (Xω i)) x - f_star x| ≤
            L * (constS d θ τ / (n : ℝ)) ^ (β / (d : ℝ)) * (kω x : ℝ) ^ (β / (d : ℝ)) /
              (localDensity hP x) ^ (β / (d : ℝ)) :=
          (le_div_iff₀ hp_rpow_pos).mpr
            (by rw [mul_comm _ ((localDensity hP x) ^ (β / (d : ℝ)))]; exact hmul)
        refine hle.trans_eq ?_
        have hratio : (constS d θ τ / (n : ℝ)) ^ (β / (d : ℝ)) * (kω x : ℝ) ^ (β / (d : ℝ)) /
            (localDensity hP x) ^ (β / (d : ℝ)) =
            (constS d θ τ * (kω x : ℝ) / ((n : ℝ) * localDensity hP x)) ^ (β / (d : ℝ)) := by
          rw [← Real.mul_rpow (by positivity) hk_pos.le,
            ← Real.div_rpow (by positivity) hpx_pos.le]
          congr 1; ring
        rw [show L * (constS d θ τ / (n : ℝ)) ^ (β / (d : ℝ)) * (kω x : ℝ) ^ (β / (d : ℝ)) /
            (localDensity hP x) ^ (β / (d : ℝ)) =
            L * ((constS d θ τ / (n : ℝ)) ^ (β / (d : ℝ)) * (kω x : ℝ) ^ (β / (d : ℝ)) /
              (localDensity hP x) ^ (β / (d : ℝ))) by ring, hratio]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs, mul_pow, ← Real.rpow_natCast (_ ^ (β / (d : ℝ))) 2,
        ← Real.rpow_mul (by positivity)] at hsq
      rw [show (β / (d : ℝ)) * (2 : ℕ) = 2 * β / (d : ℝ) by push_cast; ring] at hsq
      have hnonneg : 0 ≤ (constS d θ τ * (kω x : ℝ) / ((n : ℝ) * localDensity hP x)) ^
          (2 * β / (d : ℝ)) := Real.rpow_nonneg (by positivity) _
      calc 2 * (nnCondMean kω X f_star ω x - f_star x) ^ 2
          ≤ 2 * (L ^ 2 * (constS d θ τ * (kω x : ℝ) / ((n : ℝ) * localDensity hP x)) ^
              (2 * β / (d : ℝ))) := mul_le_mul_of_nonneg_left hsq zero_le_two
        _ ≤ 8 * L ^ 2 * (constS d θ τ * (kω x : ℝ) / ((n : ℝ) * localDensity hP x)) ^
              (2 * β / (d : ℝ)) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg L]) hnonneg
    · simp only [hx, ↓reduceIte]
      have h1 := (lem_bias_term_part1 (X := Xω) hβ.le hf hk1 hk_hi).1
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at hsq
      rw [nnCondMean_def]
      calc 2 * (nnEstimator kω (fun i ↦ X i ω) (fun i ↦ f_star (X i ω)) x - f_star x) ^ 2
          ≤ 2 * (2 * L) ^ 2 := mul_le_mul_of_nonneg_left hsq zero_le_two
        _ = 8 * L ^ 2 := by ring
  exact hsplit.trans (add_le_add hvar_bd hbias_bd)

end RegressionDecomp

end Papers.arxiv_2603_05897
