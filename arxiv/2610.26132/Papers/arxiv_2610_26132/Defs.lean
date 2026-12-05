module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karolína Sehnalová, "On the Peak
   Estimation of Scalar Polynomial Systems via Integrability", arXiv:2610.26132,
   https://arxiv.org/abs/2610.26132. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Compactness.Compact

/-!
# Definitions for Peak Estimation of Scalar Polynomial Systems

This module defines the core mathematical objects for peak estimation of autonomous scalar
polynomial ordinary differential equations `x'(t) = f(x(t))` (`f : ℝ[X]`) over a finite time
horizon `[0, T]` (`0 < T`) from a compact initial interval `[xMin, xMax]`:

- `boundedCost`, `integrabilityExponent`, `IsPolynomialGrowthBound`, `weightedMassBound`:
  the bounded compactified cost `x ^ q / (1 + x ^ q)` for positive even `q`, the integrability
  exponent `ρ = max (d - 2) 0`, the polynomial tail bound `|f(x)| ≥ c |x| ^ d`, and the uniform
  weighted mass bound `C`.
- `IsMaximalScalarSolution`, `existsUnique_maximalScalarSolution`, `rawPeakValue`,
  `boundedPeakValue`: maximal forward solutions on `[0, t_max(x₀))` with blow-up at finite
  maximal time, and the raw and bounded peak estimation problems.
- `compactifyPoint`, `compactStateSpace`, `compactInitialSet`, `compactSpaceTime`,
  `compactInitialSpaceTime`: the compactification `(z, w) = (x, 1) / (1 + x ^ q) ^ (1 / q)`,
  the compactified state space `ℬ_q`, initial set `𝒴_0`, and space-time domain `𝒦 = [0, T] × ℬ_q`.
- `homogenizedPoly`, `compactVectorFieldZ`, `compactVectorFieldW`, `liouvilleDifferential`,
  `IsWeightedContinuitySolution`: the homogenized polynomial `f̃(z, w) = w ^ d f(z / w)`,
  polynomial compactified vector field `(F_z, F_w)`, and weighted continuity equation.

## Main declarations

- `Papers.«arxiv-2610.26132».boundedCost`
- `Papers.«arxiv-2610.26132».IsPolynomialGrowthBound`
- `Papers.«arxiv-2610.26132».exists_polynomialGrowthBound`
- `Papers.«arxiv-2610.26132».weightedMassBound`
- `Papers.«arxiv-2610.26132».IsMaximalScalarSolution`
- `Papers.«arxiv-2610.26132».existsUnique_maximalScalarSolution`
- `Papers.«arxiv-2610.26132».rawPeakValue`
- `Papers.«arxiv-2610.26132».boundedPeakValue`
- `Papers.«arxiv-2610.26132».compactifyPoint`
- `Papers.«arxiv-2610.26132».compactStateSpace`
- `Papers.«arxiv-2610.26132».compactInitialSet`
- `Papers.«arxiv-2610.26132».homogenizedPoly`
- `Papers.«arxiv-2610.26132».compactVectorFieldZ`
- `Papers.«arxiv-2610.26132».compactVectorFieldW`
- `Papers.«arxiv-2610.26132».IsWeightedContinuitySolution`

## Source correspondence

Corresponds to `root.tex` (`arXiv:2610.26132`, Sections 2–3,
`\label{eq:system}` through `\label{eq:support_support_constraints}`).
-/

@[expose] public section

open Filter MeasureTheory Polynomial Set Topology
open scoped ENNReal

namespace Papers.arxiv_2610_26132

/-! ### Bounded Cost, Growth Bound, and Weighted Mass Constant -/

/-- The bounded objective transformation `h(x) = x ^ q / (1 + x ^ q)` for even `q`. -/
noncomputable def boundedCost (q : ℕ) (x : ℝ) : ℝ :=
  x ^ q / (1 + x ^ q)

/-- Definitional formula for `boundedCost`. -/
theorem boundedCost_def (q : ℕ) (x : ℝ) :
    boundedCost q x = x ^ q / (1 + x ^ q) := rfl

/-- For even `q`, `x ^ q` is nonnegative. -/
private lemma even_pow_nonneg {q : ℕ} (hq : Even q) (x : ℝ) : 0 ≤ x ^ q :=
  hq.pow_nonneg x

/-- For even `q`, `1 + x ^ q` is strictly positive (`≥ 1`). -/
private lemma one_le_one_add_even_pow {q : ℕ} (hq : Even q) (x : ℝ) : 1 ≤ 1 + x ^ q := by
  linarith [even_pow_nonneg hq x]

/-- For even `q`, `0 ≤ boundedCost q x`. -/
theorem boundedCost_nonneg {q : ℕ} (hq : Even q) (x : ℝ) : 0 ≤ boundedCost q x :=
  div_nonneg (even_pow_nonneg hq x) (by linarith [even_pow_nonneg hq x])

/-- For even `q`, `boundedCost q x < 1`. -/
theorem boundedCost_lt_one {q : ℕ} (hq : Even q) (x : ℝ) : boundedCost q x < 1 := by
  rw [boundedCost_def, div_lt_one (by linarith [even_pow_nonneg hq x])]
  linarith

/-- For positive even `q`, `boundedCost q` depends only on `|x|`. -/
theorem boundedCost_abs {q : ℕ} (hq : Even q) (x : ℝ) :
    boundedCost q |x| = boundedCost q x := by
  simp only [boundedCost_def, hq.pow_abs]

/-- For positive even `q`, `boundedCost q` is strictly increasing in `|x|`. -/
theorem boundedCost_lt_boundedCost_iff {q : ℕ} (hq : Even q) (hq0 : 0 < q) {x y : ℝ} :
    boundedCost q x < boundedCost q y ↔ |x| < |y| := by
  rw [← boundedCost_abs hq x, ← boundedCost_abs hq y, boundedCost_def, boundedCost_def]
  have hx1 : 0 < 1 + |x| ^ q := by positivity
  have hy1 : 0 < 1 + |y| ^ q := by positivity
  rw [div_lt_div_iff₀ hx1 hy1]
  have hpow : |x| ^ q < |y| ^ q ↔ |x| < |y| :=
    pow_lt_pow_iff_left₀ (abs_nonneg x) (abs_nonneg y) hq0.ne'
  constructor
  · intro h
    exact hpow.mp (by linarith)
  · intro h
    have hp := hpow.mpr h
    linarith

/-- For positive even `q`, `boundedCost q` is monotone in `|x|`. -/
theorem boundedCost_le_boundedCost_iff {q : ℕ} (hq : Even q) (hq0 : 0 < q) {x y : ℝ} :
    boundedCost q x ≤ boundedCost q y ↔ |x| ≤ |y| := by
  rw [← not_lt, boundedCost_lt_boundedCost_iff hq hq0, not_lt]

/-- Integrability exponent `ρ = max (d - 2) 0`. -/
def integrabilityExponent (d : ℕ) : ℕ :=
  d - 2

/-- Definitional formula for `integrabilityExponent`. -/
theorem integrabilityExponent_def (d : ℕ) :
    integrabilityExponent d = d - 2 := rfl

/-- Polynomial tail growth condition (`eq:polynomial_growth_bound`): `1 ≤ R`, `0 < c`,
`[xMin, xMax] ⊆ [-R, R]`, and `c * |x| ^ f.natDegree ≤ |f.eval x|` for `R ≤ |x|`. -/
def IsPolynomialGrowthBound (f : ℝ[X]) (xMin xMax R c : ℝ) : Prop :=
  1 ≤ R ∧ 0 < c ∧ Set.Icc xMin xMax ⊆ Set.Icc (-R) R ∧
    ∀ x : ℝ, R ≤ |x| → c * |x| ^ f.natDegree ≤ |f.eval x|

/-- Definitional formula for `IsPolynomialGrowthBound`. -/
theorem isPolynomialGrowthBound_def (f : ℝ[X]) (xMin xMax R c : ℝ) :
    IsPolynomialGrowthBound f xMin xMax R c =
      (1 ≤ R ∧ 0 < c ∧ Set.Icc xMin xMax ⊆ Set.Icc (-R) R ∧
        ∀ x : ℝ, R ≤ |x| → c * |x| ^ f.natDegree ≤ |f.eval x|) := rfl

/-- Every nonzero polynomial admits an explicit tail growth bound `(R, c)` enclosing `[xMin, xMax]`.
-/
theorem exists_polynomialGrowthBound {f : ℝ[X]} (hf : f ≠ 0) (xMin xMax : ℝ) :
    ∃ R c : ℝ, IsPolynomialGrowthBound f xMin xMax R c := by
  let d := f.natDegree
  let a := |f.leadingCoeff|
  have ha : 0 < a := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf)
  let M : ℝ := ∑ i ∈ Finset.range d, |f.coeff i|
  let R : ℝ := max (max 1 (max |xMin| |xMax|)) (2 * M / a + 1)
  have hR1 : 1 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hR_xmin : |xMin| ≤ R :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hR_xmax : |xMax| ≤ R :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hR_M : 2 * M / a ≤ R := by
    have := le_max_right (max 1 (max |xMin| |xMax|)) (2 * M / a + 1)
    dsimp [R]; linarith
  refine ⟨R, a / 2, hR1, half_pos ha, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · constructor
    · linarith [neg_abs_le xMin, hx.1]
    · linarith [le_abs_self xMax, hx.2]
  · have hx_pos : 0 < |x| := lt_of_lt_of_le hR_pos hx
    have hx1 : 1 ≤ |x| := hR1.trans hx
    have hsplit : f.eval x = f.leadingCoeff * x ^ d + ∑ i ∈ Finset.range d, f.coeff i * x ^ i := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
      rfl
    have hlow_sum : |∑ i ∈ Finset.range d, f.coeff i * x ^ i| ≤ M * |x| ^ (d - 1) := by
      calc |∑ i ∈ Finset.range d, f.coeff i * x ^ i|
          ≤ ∑ i ∈ Finset.range d, |f.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.range d, |f.coeff i| * |x| ^ i := by
            simp only [abs_mul, abs_pow]
        _ ≤ ∑ i ∈ Finset.range d, |f.coeff i| * |x| ^ (d - 1) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [Finset.mem_range] at hi
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hx1 (Nat.le_sub_one_of_lt hi)) (abs_nonneg _)
        _ = M * |x| ^ (d - 1) := by rw [← Finset.sum_mul]
    have hd_pos : 1 ≤ d ∨ d = 0 := by omega
    rcases hd_pos with hd1 | hd0
    · have hM_bound : M ≤ (a / 2) * |x| := by
        have h1 : 2 * M ≤ a * R := by linarith [(div_le_iff₀ ha).mp hR_M]
        have h2 : a * R ≤ a * |x| := mul_le_mul_of_nonneg_left hx ha.le
        linarith
      have hpow_eq : |x| ^ d = |x| * |x| ^ (d - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_succ']
      have htri : a * |x| ^ d - M * |x| ^ (d - 1) ≤ |f.eval x| := by
        have hrev := abs_sub_abs_le_abs_sub (f.leadingCoeff * x ^ d)
          (-∑ i ∈ Finset.range d, f.coeff i * x ^ i)
        rw [sub_neg_eq_add, ← hsplit, abs_mul, abs_pow, abs_neg] at hrev
        linarith
      calc (a / 2) * |x| ^ d
          = a * |x| ^ d - ((a / 2) * |x|) * |x| ^ (d - 1) := by rw [hpow_eq]; ring
        _ ≤ a * |x| ^ d - M * |x| ^ (d - 1) := by
            gcongr
        _ ≤ |f.eval x| := htri
    · simp only [d, hd0, pow_zero, mul_one] at hsplit ⊢
      rw [hsplit, Finset.range_zero, Finset.sum_empty, add_zero]
      change a / 2 ≤ a
      linarith

/-- Explicit uniform weighted mass bound `C` (`eq:explicit_weighted_mass_bound`). -/
noncomputable def weightedMassBound (q d : ℕ) (T R c : ℝ) : ℝ :=
  if d ≤ 2 then T
  else T * (1 + R ^ q) ^ (((d - 2 : ℕ) : ℝ) / q) +
    (2 : ℝ) ^ (((d - 2 : ℕ) : ℝ) / q) / (c * R)

/-- Definitional formula for `weightedMassBound`. -/
theorem weightedMassBound_def (q d : ℕ) (T R c : ℝ) :
    weightedMassBound q d T R c =
      if d ≤ 2 then T
      else T * (1 + R ^ q) ^ (((d - 2 : ℕ) : ℝ) / q) +
        (2 : ℝ) ^ (((d - 2 : ℕ) : ℝ) / q) / (c * R) := rfl

/-- Positivity of `weightedMassBound` for `0 < T`, `0 < R`, `0 < c`. -/
theorem weightedMassBound_pos {q d : ℕ} {T R c : ℝ} (hT : 0 < T) (hR : 0 < R) (hc : 0 < c) :
    0 < weightedMassBound q d T R c := by
  rw [weightedMassBound_def]
  split_ifs
  · exact hT
  · positivity

/-- When `d ≤ 2`, the weighted mass bound `weightedMassBound q d T R c` simplifies to `T`. -/
theorem weightedMassBound_eq_of_le_two {q d : ℕ} (hd : d ≤ 2) (T R c : ℝ) :
    weightedMassBound q d T R c = T := by
  simp [weightedMassBound_def, hd]

/-! ### Maximal Forward Solutions and Peak Values -/

/-- `IsMaximalScalarSolution f x₀ tmax sol` means `sol : ℝ → ℝ` is the maximal forward solution of
`x'(t) = f(x(t))` starting at `sol 0 = x₀` on `[0, tmax)`, blowing up in norm as `t → tmax⁻`
whenever `tmax < ⊤`. -/
def IsMaximalScalarSolution (f : ℝ[X]) (x₀ : ℝ) (tmax : ℝ≥0∞) (sol : ℝ → ℝ) : Prop :=
  0 < tmax ∧
  sol 0 = x₀ ∧
  (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < tmax → HasDerivAt sol (f.eval (sol t)) t) ∧
  (tmax < ⊤ → Tendsto (fun t ↦ |sol t|) (𝓝[<] tmax.toReal) atTop)

/-- Definitional formula for `IsMaximalScalarSolution`. -/
theorem isMaximalScalarSolution_def (f : ℝ[X]) (x₀ : ℝ) (tmax : ℝ≥0∞) (sol : ℝ → ℝ) :
    IsMaximalScalarSolution f x₀ tmax sol =
      (0 < tmax ∧
       sol 0 = x₀ ∧
       (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < tmax → HasDerivAt sol (f.eval (sol t)) t) ∧
       (tmax < ⊤ → Tendsto (fun t ↦ |sol t|) (𝓝[<] tmax.toReal) atTop)) := rfl

/-- Uniqueness of maximal scalar polynomial ODE solutions on overlapping forward domains. -/
theorem IsMaximalScalarSolution.eqOn {f : ℝ[X]} {x₀ : ℝ} {tmax₁ tmax₂ : ℝ≥0∞}
    {sol₁ sol₂ : ℝ → ℝ} (h₁ : IsMaximalScalarSolution f x₀ tmax₁ sol₁)
    (h₂ : IsMaximalScalarSolution f x₀ tmax₂ sol₂) :
    tmax₁ = tmax₂ ∧ ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < tmax₁ → sol₁ t = sol₂ t := by
  have hf_cd : ContDiff ℝ 1 (fun x : ℝ ↦ f.eval x) := by
    have heq : (fun x : ℝ ↦ f.eval x) =
        fun x ↦ ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * x ^ i :=
      funext fun x ↦ f.eval_eq_sum_range x
    rw [heq]; fun_prop
  have hagree : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < tmax₁ → ENNReal.ofReal t < tmax₂ →
      sol₁ t = sol₂ t := by
    intro t ht ht1 ht2
    have hlt_real : ∀ s ∈ Icc 0 t, ENNReal.ofReal s < tmax₁ ∧ ENNReal.ofReal s < tmax₂ :=
      fun s hs ↦ ⟨lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2) ht1,
                  lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2) ht2⟩
    by_cases ht0 : t = 0
    · subst ht0; rw [h₁.2.1, h₂.2.1]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hcont1 : ContinuousOn sol₁ (Icc 0 t) := fun s hs ↦
        (h₁.2.2.1 s hs.1 (hlt_real s hs).1).continuousAt.continuousWithinAt
      have hcont2 : ContinuousOn sol₂ (Icc 0 t) := fun s hs ↦
        (h₂.2.2.1 s hs.1 (hlt_real s hs).2).continuousAt.continuousWithinAt
      obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.image_of_continuousOn hcont1).bddAbove
      obtain ⟨M₂, hM₂⟩ := (isCompact_Icc.image_of_continuousOn hcont2).bddAbove
      obtain ⟨m₁, hm₁⟩ := (isCompact_Icc.image_of_continuousOn hcont1).bddBelow
      obtain ⟨m₂, hm₂⟩ := (isCompact_Icc.image_of_continuousOn hcont2).bddBelow
      let lo := min m₁ m₂
      let hi := max M₁ M₂
      have hlo_hi : lo ≤ hi := le_trans (min_le_left _ _)
        (le_trans (hm₁ ⟨0, ⟨le_rfl, ht⟩, rfl⟩)
          (le_trans (hM₁ ⟨0, ⟨le_rfl, ht⟩, rfl⟩) (le_max_left _ _)))
      have hderiv_cont : ContinuousOn (fun x : ℝ ↦ ‖f.derivative.eval x‖₊) (Icc lo hi) := by
        have heq : (fun x : ℝ ↦ ‖f.derivative.eval x‖₊) =
            fun x ↦ ‖∑ i ∈ Finset.range (f.derivative.natDegree + 1),
              f.derivative.coeff i * x ^ i‖₊ :=
          funext fun x ↦ by rw [f.derivative.eval_eq_sum_range]
        rw [heq]; fun_prop
      obtain ⟨K, hK⟩ := (isCompact_Icc.image_of_continuousOn hderiv_cont).bddAbove
      have hlip : LipschitzOnWith K (fun x : ℝ ↦ f.eval x) (Icc lo hi) :=
        (convex_Icc lo hi).lipschitzOnWith_of_nnNorm_deriv_le
          (fun x _ ↦ (hf_cd.differentiable one_ne_zero).differentiableAt)
          (fun x hx ↦ by rw [(Polynomial.hasDerivAt f x).deriv]; exact hK ⟨x, hx, rfl⟩)
      let v : ℝ → ℝ → ℝ := fun _ x ↦ f.eval (projIcc lo hi hlo_hi x)
      have hv_lip : ∀ s, LipschitzWith K (v s) := fun _ x y ↦ by
        have h1 := hlip (projIcc lo hi hlo_hi x).2 (projIcc lo hi hlo_hi y).2
        have hproj : dist (projIcc lo hi hlo_hi x : ℝ) (projIcc lo hi hlo_hi y : ℝ) ≤ dist x y := by
          have hstep (a b : ℝ) (hab : a ≤ b) :
              max lo (min hi b) - max lo (min hi a) ≤ b - a := by
            have h1 : min hi b ≤ min hi a + (b - a) := by
              rcases le_total hi a with h | h
              · rw [min_eq_left h, min_eq_left (h.trans hab)]; linarith
              · rw [min_eq_right h]; exact (min_le_right hi b).trans (by linarith)
            have h2 : max lo (min hi b) ≤ max lo (min hi a) + (b - a) :=
              max_le ((le_max_left lo (min hi a)).trans (by linarith))
                (h1.trans (add_le_add_left (le_max_right lo (min hi a)) _))
            linarith
          simp only [Real.dist_eq, projIcc]
          rcases le_total x y with hxy | hxy
          · have hm : max lo (min hi x) ≤ max lo (min hi y) :=
              max_le_max_left lo (min_le_min_left hi hxy)
            rw [abs_of_nonpos (sub_nonpos.mpr hm), abs_of_nonpos (sub_nonpos.mpr hxy)]
            linarith [hstep x y hxy]
          · have hm : max lo (min hi y) ≤ max lo (min hi x) :=
              max_le_max_left lo (min_le_min_left hi hxy)
            rw [abs_of_nonneg (sub_nonneg.mpr hm), abs_of_nonneg (sub_nonneg.mpr hxy)]
            exact hstep y x hxy
        exact h1.trans (mul_le_mul_of_nonneg_left
          (by simpa only [edist_dist] using ENNReal.ofReal_le_ofReal hproj) (by positivity))
      have huniq := ODE_solution_unique hv_lip hcont1
        (fun s hs ↦ by
          have hs_mem : sol₁ s ∈ Icc lo hi :=
            ⟨le_trans (min_le_left _ _) (hm₁ ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩),
             le_trans (hM₁ ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩) (le_max_left _ _)⟩
          simpa [v, projIcc_of_mem hlo_hi hs_mem] using
            (h₁.2.2.1 s hs.1 (hlt_real s ⟨hs.1, hs.2.le⟩).1).hasDerivWithinAt)
        hcont2
        (fun s hs ↦ by
          have hs_mem : sol₂ s ∈ Icc lo hi :=
            ⟨le_trans (min_le_right _ _) (hm₂ ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩),
             le_trans (hM₂ ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩) (le_max_right _ _)⟩
          simpa [v, projIcc_of_mem hlo_hi hs_mem] using
            (h₂.2.2.1 s hs.1 (hlt_real s ⟨hs.1, hs.2.le⟩).2).hasDerivWithinAt)
        (h₁.2.1.trans h₂.2.1.symm)
      exact huniq ⟨ht, le_rfl⟩
  have hle : ∀ {tm₁ tm₂ : ℝ≥0∞} {s₁ s₂ : ℝ → ℝ},
      IsMaximalScalarSolution f x₀ tm₁ s₁ → IsMaximalScalarSolution f x₀ tm₂ s₂ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < tm₁ → ENNReal.ofReal t < tm₂ → s₁ t = s₂ t) →
      tm₁ ≤ tm₂ := by
    intro tm₁ tm₂ s₁ s₂ hs₁ hs₂ hag
    by_contra! hgt
    have htm₂_lt_top : tm₂ < ⊤ := lt_of_lt_of_le hgt le_top
    have htm₂_pos : 0 < tm₂.toReal := ENNReal.toReal_pos hs₂.1.ne' htm₂_lt_top.ne
    have hcont₁ : ContinuousAt s₁ tm₂.toReal := by
      refine (hs₁.2.2.1 tm₂.toReal htm₂_pos.le ?_).continuousAt
      rwa [ENNReal.ofReal_toReal htm₂_lt_top.ne]
    have hev : (fun t ↦ |s₁ t|) =ᶠ[𝓝[<] tm₂.toReal] (fun t ↦ |s₂ t|) := by
      filter_upwards [Ioo_mem_nhdsLT htm₂_pos] with t ht
      have ht_lt2 : ENNReal.ofReal t < tm₂ := by
        rw [← ENNReal.ofReal_toReal htm₂_lt_top.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1.le).mpr ht.2
      rw [hag t ht.1.le (lt_trans ht_lt2 hgt) ht_lt2]
    have hlim1 : Tendsto (fun t ↦ |s₁ t|) (𝓝[<] tm₂.toReal) (𝓝 |s₁ tm₂.toReal|) :=
      (continuous_abs.continuousAt.comp hcont₁).continuousWithinAt
    have hlim2 : Tendsto (fun t ↦ |s₁ t|) (𝓝[<] tm₂.toReal) atTop :=
      (hs₂.2.2.2 htm₂_lt_top).congr' hev.symm
    exact not_tendsto_nhds_of_tendsto_atTop hlim2 _ hlim1
  exact ⟨le_antisymm (hle h₁ h₂ hagree) (hle h₂ h₁ fun t ht h2 h1 ↦ (hagree t ht h1 h2).symm),
    fun t ht ht1 ↦ hagree t ht ht1 ((hle h₁ h₂ hagree).trans_lt' ht1)⟩

/-- Every scalar polynomial ODE `x'(t) = f(x(t))` with initial condition `x₀ : ℝ` admits a
maximal forward solution on `[0, tmax)`. -/
theorem existsUnique_maximalScalarSolution (f : ℝ[X]) (x₀ : ℝ) :
    ∃ (tmax : ℝ≥0∞) (sol : ℝ → ℝ), IsMaximalScalarSolution f x₀ tmax sol := by
  have hf_cd : ContDiffOn ℝ 1 (fun x : ℝ ↦ f.eval x) univ := by
    have heq : (fun x : ℝ ↦ f.eval x) =
        fun x ↦ ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * x ^ i :=
      funext fun x ↦ f.eval_eq_sum_range x
    rw [heq]; fun_prop
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, -, -, hγ_escape⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ hf_cd (mem_univ x₀)
  by_cases hbdd : BddAbove J
  · let b := sSup J
    have hb_pos : 0 < b := by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
      have hmem : ε / 2 ∈ J := hball (by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by linarith)]; linarith)
      exact lt_of_lt_of_le (half_pos hε) (le_csSup hbdd hmem)
    refine ⟨ENNReal.ofReal b, γ, ENNReal.ofReal_pos.mpr hb_pos, hγ0, ?_, ?_⟩
    · intro t ht htb
      have htb_real : t < b := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mp htb
      obtain ⟨s, hsJ, hts⟩ := exists_lt_of_lt_csSup ⟨0, h0J⟩ htb_real
      exact (hγ_sol t (hJ_ord.out h0J hsJ ⟨ht, hts.le⟩)).2
    · intro _
      rw [ENNReal.toReal_ofReal hb_pos.le, tendsto_atTop]
      intro M
      let R := max M 0
      filter_upwards [hγ_escape hbdd (Icc (-R) R) isCompact_Icc (subset_univ _)] with t ht
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with hlt | hgt
      · have : R < |γ t| := by
          rw [abs_of_neg (by linarith [le_max_right M 0])]; linarith
        exact le_trans (le_max_left M 0) this.le
      · have : R < |γ t| := by
          rw [abs_of_pos (by linarith [le_max_right M 0])]; exact hgt
        exact le_trans (le_max_left M 0) this.le
  · refine ⟨⊤, γ, ENNReal.zero_lt_top, hγ0, ?_, by simp⟩
    intro t ht _
    obtain ⟨s, hsJ, hts⟩ := not_bddAbove_iff.mp hbdd t
    exact (hγ_sol t (hJ_ord.out h0J hsJ ⟨ht, hts.le⟩)).2

/-- Canonical choice of maximal forward solution `(tmax, sol)` for `(f, x₀)`. -/
noncomputable def maximalScalarSolution (f : ℝ[X]) (x₀ : ℝ) : ℝ≥0∞ × (ℝ → ℝ) :=
  ⟨(existsUnique_maximalScalarSolution f x₀).choose,
   (existsUnique_maximalScalarSolution f x₀).choose_spec.choose⟩

/-- Specification of `maximalScalarSolution`. -/
theorem maximalScalarSolution_spec (f : ℝ[X]) (x₀ : ℝ) :
    IsMaximalScalarSolution f x₀ (maximalScalarSolution f x₀).1 (maximalScalarSolution f x₀).2 :=
  (existsUnique_maximalScalarSolution f x₀).choose_spec.choose_spec

/-- Raw peak estimation optimal value `p̄*` (`problem_state_original`) in `ℝ≥0∞`. -/
noncomputable def rawPeakValue (f : ℝ[X]) (T xMin xMax : ℝ) : ℝ≥0∞ :=
  ⨆ (x₀ : Icc xMin xMax) (τ : {τ : ℝ // 0 ≤ τ ∧ τ ≤ T ∧
    ENNReal.ofReal τ < (maximalScalarSolution f x₀.1).1}),
    ENNReal.ofReal |(maximalScalarSolution f x₀.1).2 τ.1|

/-- Definitional formula for `rawPeakValue`. -/
theorem rawPeakValue_def (f : ℝ[X]) (T xMin xMax : ℝ) :
    rawPeakValue f T xMin xMax =
      ⨆ (x₀ : Icc xMin xMax) (τ : {τ : ℝ // 0 ≤ τ ∧ τ ≤ T ∧
        ENNReal.ofReal τ < (maximalScalarSolution f x₀.1).1}),
        ENNReal.ofReal |(maximalScalarSolution f x₀.1).2 τ.1| := rfl

/-- Bounded peak estimation optimal value `p*` (`problem_state_bounded_cost`) in `ℝ`. -/
noncomputable def boundedPeakValue (f : ℝ[X]) (q : ℕ) (T xMin xMax : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ (x₀ : ℝ) (τ : ℝ), x₀ ∈ Icc xMin xMax ∧ 0 ≤ τ ∧ τ ≤ T ∧
    ENNReal.ofReal τ < (maximalScalarSolution f x₀).1 ∧
    v = boundedCost q ((maximalScalarSolution f x₀).2 τ) }

/-- Definitional formula for `boundedPeakValue`. -/
theorem boundedPeakValue_def (f : ℝ[X]) (q : ℕ) (T xMin xMax : ℝ) :
    boundedPeakValue f q T xMin xMax =
      sSup { v : ℝ | ∃ (x₀ : ℝ) (τ : ℝ), x₀ ∈ Icc xMin xMax ∧ 0 ≤ τ ∧ τ ≤ T ∧
        ENNReal.ofReal τ < (maximalScalarSolution f x₀).1 ∧
        v = boundedCost q ((maximalScalarSolution f x₀).2 τ) } := rfl

/-- When `xMin ≤ xMax` and `0 < T`, the feasible trajectory set is nonempty and bounded in `[0, 1]`,
so `0 ≤ boundedPeakValue ≤ 1`. -/
theorem boundedPeakValue_mem_Icc {f : ℝ[X]} {q : ℕ} (hq : Even q) {T xMin xMax : ℝ}
    (hT : 0 < T) (hx : xMin ≤ xMax) :
    boundedPeakValue f q T xMin xMax ∈ Icc 0 1 := by
  rw [boundedPeakValue_def]
  have hne : { v : ℝ | ∃ (x₀ : ℝ) (τ : ℝ), x₀ ∈ Icc xMin xMax ∧ 0 ≤ τ ∧ τ ≤ T ∧
      ENNReal.ofReal τ < (maximalScalarSolution f x₀).1 ∧
      v = boundedCost q ((maximalScalarSolution f x₀).2 τ) }.Nonempty :=
    ⟨boundedCost q ((maximalScalarSolution f xMin).2 0), xMin, 0,
      ⟨le_rfl, hx⟩, le_rfl, hT.le, by simpa using (maximalScalarSolution_spec f xMin).1, rfl⟩
  have hbdd : BddAbove { v : ℝ | ∃ (x₀ : ℝ) (τ : ℝ), x₀ ∈ Icc xMin xMax ∧ 0 ≤ τ ∧ τ ≤ T ∧
      ENNReal.ofReal τ < (maximalScalarSolution f x₀).1 ∧
      v = boundedCost q ((maximalScalarSolution f x₀).2 τ) } :=
    ⟨1, by rintro _ ⟨_, _, _, _, _, _, rfl⟩; exact (boundedCost_lt_one hq _).le⟩
  refine ⟨?_, csSup_le hne ?_⟩
  · obtain ⟨_, x₀, τ, hx₀, hτ0, hτT, hτm, rfl⟩ := hne
    exact le_trans (boundedCost_nonneg hq _)
      (le_csSup hbdd ⟨x₀, τ, hx₀, hτ0, hτT, hτm, rfl⟩)
  · rintro _ ⟨_, _, _, _, _, _, rfl⟩
    exact (boundedCost_lt_one hq _).le

/-! ### State-Space Compactification and Weighted Liouville Operator -/

/-- State-space compactification map
`(z, w) = (x / (1 + x ^ q) ^ (1 / q), 1 / (1 + x ^ q) ^ (1 / q))` (`eq:compactification_map`). -/
noncomputable def compactifyPoint (q : ℕ) (x : ℝ) : ℝ × ℝ :=
  (x / (1 + x ^ q) ^ ((1 : ℝ) / q), 1 / (1 + x ^ q) ^ ((1 : ℝ) / q))

/-- Definitional formula for `compactifyPoint`. -/
theorem compactifyPoint_def (q : ℕ) (x : ℝ) :
    compactifyPoint q x =
      (x / (1 + x ^ q) ^ ((1 : ℝ) / q), 1 / (1 + x ^ q) ^ ((1 : ℝ) / q)) := rfl

/-- Closure of the compactified state space `ℬ_q = {(z, w) ∈ ℝ² | z ^ q + w ^ q = 1 ∧ 0 ≤ w}`
(`eq:compact_state_space`). -/
def compactStateSpace (q : ℕ) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | p.1 ^ q + p.2 ^ q = 1 ∧ 0 ≤ p.2 }

/-- Definitional formula for `compactStateSpace`. -/
theorem compactStateSpace_def (q : ℕ) :
    compactStateSpace q = { p : ℝ × ℝ | p.1 ^ q + p.2 ^ q = 1 ∧ 0 ≤ p.2 } := rfl

/-- Characterization of membership in `compactStateSpace`. -/
@[simp] theorem mem_compactStateSpace_iff {q : ℕ} {p : ℝ × ℝ} :
    p ∈ compactStateSpace q ↔ p.1 ^ q + p.2 ^ q = 1 ∧ 0 ≤ p.2 := Iff.rfl

/-- Compactified initial set `𝒴_0 = {(z, w) ∈ ℬ_q | z - xMin * w ≥ 0 ∧ xMax * w - z ≥ 0}`
(`eq:compactified_initial_set`). -/
def compactInitialSet (q : ℕ) (xMin xMax : ℝ) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | p ∈ compactStateSpace q ∧ 0 ≤ p.1 - xMin * p.2 ∧ 0 ≤ xMax * p.2 - p.1 }

/-- Definitional formula for `compactInitialSet`. -/
theorem compactInitialSet_def (q : ℕ) (xMin xMax : ℝ) :
    compactInitialSet q xMin xMax =
      { p : ℝ × ℝ | p ∈ compactStateSpace q ∧ 0 ≤ p.1 - xMin * p.2 ∧ 0 ≤ xMax * p.2 - p.1 } := rfl

/-- Characterization of membership in `compactInitialSet`. -/
@[simp] theorem mem_compactInitialSet_iff {q : ℕ} {xMin xMax : ℝ} {p : ℝ × ℝ} :
    p ∈ compactInitialSet q xMin xMax ↔
      p ∈ compactStateSpace q ∧ 0 ≤ p.1 - xMin * p.2 ∧ 0 ≤ xMax * p.2 - p.1 := Iff.rfl

/-- Compactified space-time domain `𝒦 = [0, T] × ℬ_q`. -/
def compactSpaceTime (q : ℕ) (T : ℝ) : Set (ℝ × ℝ × ℝ) :=
  { Y : ℝ × ℝ × ℝ | Y.1 ∈ Icc 0 T ∧ Y.2 ∈ compactStateSpace q }

/-- Definitional formula for `compactSpaceTime`. -/
theorem compactSpaceTime_def (q : ℕ) (T : ℝ) :
    compactSpaceTime q T = { Y : ℝ × ℝ × ℝ | Y.1 ∈ Icc 0 T ∧ Y.2 ∈ compactStateSpace q } := rfl

/-- Characterization of membership in `compactSpaceTime`. -/
@[simp] theorem mem_compactSpaceTime_iff {q : ℕ} {T : ℝ} {Y : ℝ × ℝ × ℝ} :
    Y ∈ compactSpaceTime q T ↔ Y.1 ∈ Icc 0 T ∧ Y.2 ∈ compactStateSpace q := Iff.rfl

/-- Compactified initial space-time domain `{0} × 𝒴_0`. -/
def compactInitialSpaceTime (q : ℕ) (xMin xMax : ℝ) : Set (ℝ × ℝ × ℝ) :=
  { Y : ℝ × ℝ × ℝ | Y.1 = 0 ∧ Y.2 ∈ compactInitialSet q xMin xMax }

/-- Definitional formula for `compactInitialSpaceTime`. -/
theorem compactInitialSpaceTime_def (q : ℕ) (xMin xMax : ℝ) :
    compactInitialSpaceTime q xMin xMax =
      { Y : ℝ × ℝ × ℝ | Y.1 = 0 ∧ Y.2 ∈ compactInitialSet q xMin xMax } := rfl

/-- Characterization of membership in `compactInitialSpaceTime`. -/
@[simp] theorem mem_compactInitialSpaceTime_iff {q : ℕ} {xMin xMax : ℝ} {Y : ℝ × ℝ × ℝ} :
    Y ∈ compactInitialSpaceTime q xMin xMax ↔
      Y.1 = 0 ∧ Y.2 ∈ compactInitialSet q xMin xMax := Iff.rfl

/-- Homogenization `f̃(z, w) = ∑_{i=0}^d a_i z^i w^{d-i}` of `f : ℝ[X]` of degree `d`. -/
noncomputable def homogenizedPoly (f : ℝ[X]) (d : ℕ) : MvPolynomial (Fin 2) ℝ :=
  ∑ i ∈ Finset.range (d + 1),
    MvPolynomial.C (f.coeff i) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (d - i)

/-- Definitional formula for `homogenizedPoly`. -/
theorem homogenizedPoly_def (f : ℝ[X]) (d : ℕ) :
    homogenizedPoly f d =
      ∑ i ∈ Finset.range (d + 1),
        MvPolynomial.C (f.coeff i) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (d - i) := rfl

/-- Evaluation formula for `homogenizedPoly`. -/
@[simp] theorem eval_homogenizedPoly (f : ℝ[X]) (d : ℕ) (p : Fin 2 → ℝ) :
    MvPolynomial.eval p (homogenizedPoly f d) =
      ∑ i ∈ Finset.range (d + 1), f.coeff i * p 0 ^ i * p 1 ^ (d - i) := by
  simp [homogenizedPoly]

/-- First polynomial component `F_z(z, w) = w^{q + 1 + ρ - d} f̃(z, w)` of the weighted
compactified vector field (`eq:compactified_liouville`). -/
noncomputable def compactVectorFieldZ (f : ℝ[X]) (q : ℕ) : MvPolynomial (Fin 2) ℝ :=
  let d := f.natDegree
  let ρ := integrabilityExponent d
  MvPolynomial.X 1 ^ (q + 1 + ρ - d) * homogenizedPoly f d

/-- Definitional formula for `compactVectorFieldZ`. -/
theorem compactVectorFieldZ_def (f : ℝ[X]) (q : ℕ) :
    compactVectorFieldZ f q =
      MvPolynomial.X 1 ^ (q + 1 + integrabilityExponent f.natDegree - f.natDegree) *
        homogenizedPoly f f.natDegree := rfl

/-- Second polynomial component `F_w(z, w) = -z^{q - 1} w^{2 + ρ - d} f̃(z, w)` of the weighted
compactified vector field (`eq:compactified_liouville`). -/
noncomputable def compactVectorFieldW (f : ℝ[X]) (q : ℕ) : MvPolynomial (Fin 2) ℝ :=
  let d := f.natDegree
  let ρ := integrabilityExponent d
  0 - MvPolynomial.X 0 ^ (q - 1) * MvPolynomial.X 1 ^ (2 + ρ - d) * homogenizedPoly f d

/-- Definitional formula for `compactVectorFieldW`. -/
theorem compactVectorFieldW_def (f : ℝ[X]) (q : ℕ) :
    compactVectorFieldW f q =
      0 - MvPolynomial.X 0 ^ (q - 1) *
        MvPolynomial.X 1 ^ (2 + integrabilityExponent f.natDegree - f.natDegree) *
        homogenizedPoly f f.natDegree := rfl

/-- Weighted Liouville differential operator
`ℒ φ (t, z, w) = ∂_t φ · w^ρ + ∂_z φ · F_z(z, w) + ∂_w φ · F_w(z, w)`
(`eq:compactified_liouville`). -/
noncomputable def liouvilleDifferential (f : ℝ[X]) (q : ℕ)
    (φ : ℝ × ℝ × ℝ → ℝ) (Y : ℝ × ℝ × ℝ) : ℝ :=
  let ρ := integrabilityExponent f.natDegree
  let p : Fin 2 → ℝ := ![Y.2.1, Y.2.2]
  fderiv ℝ φ Y (1, 0, 0) * Y.2.2 ^ ρ +
    fderiv ℝ φ Y (0, 1, 0) * MvPolynomial.eval p (compactVectorFieldZ f q) +
    fderiv ℝ φ Y (0, 0, 1) * MvPolynomial.eval p (compactVectorFieldW f q)

/-- Definitional formula for `liouvilleDifferential`. -/
theorem liouvilleDifferential_def (f : ℝ[X]) (q : ℕ)
    (φ : ℝ × ℝ × ℝ → ℝ) (Y : ℝ × ℝ × ℝ) :
    liouvilleDifferential f q φ Y =
      fderiv ℝ φ Y (1, 0, 0) * Y.2.2 ^ integrabilityExponent f.natDegree +
        fderiv ℝ φ Y (0, 1, 0) * MvPolynomial.eval ![Y.2.1, Y.2.2] (compactVectorFieldZ f q) +
        fderiv ℝ φ Y (0, 0, 1) * MvPolynomial.eval ![Y.2.1, Y.2.2] (compactVectorFieldW f q) :=
  rfl

/-- Feasibility predicate for the weighted continuity equation (`eq:compactified_liouville`) and
support/mass constraints (`eq:support_support_constraints`) tested against `C¹` functions. -/
def IsWeightedContinuitySolution (f : ℝ[X]) (q : ℕ) (T xMin xMax C : ℝ)
    (η₀ ν ηT : Measure (ℝ × ℝ × ℝ)) : Prop :=
  IsProbabilityMeasure η₀ ∧
  IsFiniteMeasure ν ∧
  IsFiniteMeasure ηT ∧
  η₀ (compactInitialSpaceTime q xMin xMax)ᶜ = 0 ∧
  ν (compactSpaceTime q T)ᶜ = 0 ∧
  ηT (compactSpaceTime q T)ᶜ = 0 ∧
  ν.real univ ≤ C ∧
  ∀ φ : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ 1 φ →
    ∫ Y, liouvilleDifferential f q φ Y ∂ν = (∫ Y, φ Y ∂ηT) - ∫ Y, φ Y ∂η₀

/-- Definitional formula for `IsWeightedContinuitySolution`. -/
theorem isWeightedContinuitySolution_def (f : ℝ[X]) (q : ℕ) (T xMin xMax C : ℝ)
    (η₀ ν ηT : Measure (ℝ × ℝ × ℝ)) :
    IsWeightedContinuitySolution f q T xMin xMax C η₀ ν ηT =
      (IsProbabilityMeasure η₀ ∧
       IsFiniteMeasure ν ∧
       IsFiniteMeasure ηT ∧
       η₀ (compactInitialSpaceTime q xMin xMax)ᶜ = 0 ∧
       ν (compactSpaceTime q T)ᶜ = 0 ∧
       ηT (compactSpaceTime q T)ᶜ = 0 ∧
       ν.real univ ≤ C ∧
       ∀ φ : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ 1 φ →
         ∫ Y, liouvilleDifferential f q φ Y ∂ν = (∫ Y, φ Y ∂ηT) - ∫ Y, φ Y ∂η₀) := rfl

end Papers.arxiv_2610_26132
