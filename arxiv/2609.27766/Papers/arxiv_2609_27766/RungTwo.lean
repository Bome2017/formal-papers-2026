module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Forré, "Type-II Error Bounds for
   Test Supermartingales from Lower-Tail Hypotheses", arXiv:2609.27766 (v1),
   https://arxiv.org/abs/2609.27766. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27766.MasterPrinciple

import PaperLib.Probability.Concentration.Bennett
import PaperLib.Probability.LargeDeviations.SequentialDeviation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Function.ConditionalLExpectation

/-!
# Rung 2: Crash Tail and One-Sided `p`-th Moment

This module formalizes Rung 2 from Section 4.2 (`sec:rung2`) and Appendix A.5 (`app:rung2`) of
Patrick Forré, *Type-II Error Bounds for Test Supermartingales from Lower-Tail Hypotheses*
(`arXiv:2609.27766v1`):

1. **The constant `c_p`** (`lem:cp`): `rung2Cp p = sup_{v > 0} (e^{-v} - 1 + v) / v^p` for
   `p ∈ (1, 2]`, satisfying `0 < c_p ≤ 2^{1 - p}` and `c_2 = 1 / 2`.
2. **Crash tail and winning-side `p`-th moment** (`hyp:crash`, `eq:h2`, `eq:h2b`): conditional
   crash tail `P₁(L_n ≤ c_n - x | ℱ_n) ≤ K_n e^{-a x}` (together with its equivalent
   multiplicative form `P₁(E_n ≤ ε e^{c_n} | ℱ_n) ≤ K_n ε^a` for `ε ∈ (0, 1]`), plus the
   winning-side `p`-th moment `E_{P₁}[((L_n - c_n)_+)^p | ℱ_n] ≤ M_{p,n}`.
3. **Conditional layer-cake majorant** (`lem:maj-crash`, `eq:maj-rung2`):
   `φ_n(s) ≤ c_p M_{p,n} s^p + K_n s^2 / (a (a - s))` `P₁`-a.s. for all `s ∈ [0, a)`.
4. **Rung 2 type-II error bounds and surrogate sharpness** (`cor:rung2`, `eq:bound-rung2`,
   `eq:sstar-rung2`, `eq:sstar-rung2-exact`, `rem:rung2-regimes`): Legendre bound and explicit
   admissible tilt `s_*`, unique interior optimizing tilt when `K > 0` and `Δ_t > 0`, bounded
   surrogate ratio `≤ max 4 ((2 (p - 1) / p) (4 / p)^{1 / (p - 1)})`, and the moment-limited
   regime `exp(-Δ_t^q / (2 (4 c_p M_p)^{q - 1}))` (with `p = 2` giving `exp(-Δ_t^2 / (4 M_2))`).

Proposition `prp:p1-fails`, Rung `2''` (`hyp:crash2`, `cor:rung2pp`, `rem:rung2pp`), Rung `2'`
(`rem:rung2prime`), and the optional second majorant (`rem:optional`) live in
`Papers.«arxiv-2609.27766».RungTwoDoublePrime`.

## Main declarations

* `Papers.«arxiv-2609.27766».rung2Cp`, `Papers.«arxiv-2609.27766».rung2Cp_pos`,
  `Papers.«arxiv-2609.27766».rung2Cp_le`, `Papers.«arxiv-2609.27766».rung2Cp_two`,
  `Papers.«arxiv-2609.27766».exp_neg_sub_one_add_le_rung2Cp_mul` (`lem:cp`).
* `Papers.«arxiv-2609.27766».IsCrashTail`, `Papers.«arxiv-2609.27766».isCrashTail_iff_mul`,
  `Papers.«arxiv-2609.27766».IsCrashHyp` (`hyp:crash`).
* `Papers.«arxiv-2609.27766».condLExp_layercake_le_of_crashTail`,
  `Papers.«arxiv-2609.27766».anchoredCondMGF_le_one_add_condLExp_rem`,
  `Papers.«arxiv-2609.27766».rung2Majorant`, `Papers.«arxiv-2609.27766».isMajorant_rung2`
  (`lem:maj-crash`).
* `Papers.«arxiv-2609.27766».rung2Aggregate`, `Papers.«arxiv-2609.27766».rung2Tilt`,
  `Papers.«arxiv-2609.27766».rung2_typeII_bound`,
  `Papers.«arxiv-2609.27766».rung2_optimising_tilt_exists_unique`,
  `Papers.«arxiv-2609.27766».rung2_surrogate_ratio_le`,
  `Papers.«arxiv-2609.27766».rung2_moment_limited_bound`,
  `Papers.«arxiv-2609.27766».rung2_moment_limited_bound_two` (`cor:rung2`, `rem:rung2-regimes`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2609_27766

/-! ### 1. The constant `c_p` (`lem:cp`) -/

section ConstantCp

/-- The universal constant `c_p = sup_{v > 0} (e^{-v} - 1 + v) / v^p` (`lem:cp`, `eq:maj-rung2`). -/
noncomputable def rung2Cp (p : ℝ) : ℝ :=
  sSup ((fun v : ℝ ↦ (Real.exp (-v) - 1 + v) / v ^ p) '' Ioi 0)

/-- Definitional unfolding of `rung2Cp`. -/
theorem rung2Cp_def (p : ℝ) :
    rung2Cp p = sSup ((fun v : ℝ ↦ (Real.exp (-v) - 1 + v) / v ^ p) '' Ioi 0) := by
  rfl

/-- Elementary quadratic bound `e^{-v} - 1 + v ≤ v^2 / 2` for `v ≥ 0`. -/
theorem exp_neg_sub_one_add_le_sq_div_two {v : ℝ} (hv : 0 ≤ v) :
    Real.exp (-v) - 1 + v ≤ v ^ 2 / 2 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2 - (Real.exp (-x) - 1 + x)
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (x - 1 + Real.exp (-x)) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t) - 1 + t) (-Real.exp (-x) + 1) x := by
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_id x).neg.exp
      exact (hexp.sub_const 1).add (hasDerivAt_id x)
    convert h1.sub h2 using 1; ring
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hf_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hf_deriv x).differentiableAt.differentiableWithinAt) fun x _ ↦ ?_
    rw [(hf_deriv x).deriv]
    linarith [Real.add_one_le_exp (-x)]
  have h0 : f 0 ≤ f v := hmono (by simp : (0 : ℝ) ∈ Ici 0) hv hv
  have hf0 : f 0 = 0 := by simp [f]
  dsimp [f] at h0 hf0
  linarith

private lemma exp_neg_sub_one_add_div_rpow_le {p v : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hv : 0 < v) :
    (Real.exp (-v) - 1 + v) / v ^ p ≤ 2 ^ (1 - p) := by
  have hvp : 0 < v ^ p := Real.rpow_pos_of_pos hv p
  rcases le_total v 2 with hv2 | hv2
  · have h1 := exp_neg_sub_one_add_le_sq_div_two hv.le
    calc
      (Real.exp (-v) - 1 + v) / v ^ p ≤ (v ^ 2 / 2) / v ^ p :=
        div_le_div_of_nonneg_right h1 hvp.le
      _ = v ^ (2 - p) / 2 := by
            have hv2_eq : v ^ (2 : ℕ) = v ^ (2 : ℝ) := (Real.rpow_natCast v 2).symm
            rw [div_div, mul_comm (2 : ℝ), ← div_div, hv2_eq, ← Real.rpow_sub hv]
      _ ≤ 2 ^ (2 - p) / 2 := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact Real.rpow_le_rpow hv.le hv2 (sub_nonneg.mpr hp2)
      _ = 2 ^ (1 - p) := by
            have h2 : (2 : ℝ) ^ (2 - p) / (2 : ℝ) ^ (1 : ℝ) = (2 : ℝ) ^ (1 - p) := by
              rw [← Real.rpow_sub (by positivity : (0 : ℝ) < 2)]
              congr 1; ring
            simpa [Real.rpow_one] using h2
  · have h1 : Real.exp (-v) - 1 + v ≤ v := by
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv.le)]
    calc
      (Real.exp (-v) - 1 + v) / v ^ p ≤ v / v ^ p := div_le_div_of_nonneg_right h1 hvp.le
      _ = v ^ (1 - p) := by
            calc
              v / v ^ p = v ^ (1 : ℝ) / v ^ p := by rw [Real.rpow_one]
              _ = v ^ (1 - p) := (Real.rpow_sub hv 1 p).symm
      _ ≤ 2 ^ (1 - p) := by
            have hneg : 1 - p < 0 := sub_neg.mpr hp1
            rw [show 1 - p = -(p - 1) by ring, Real.rpow_neg hv.le,
              Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
              (Real.rpow_le_rpow (by positivity) hv2 (sub_pos.mpr hp1).le)

/-- Boundedness above of the `c_p` quotient set for `p ∈ (1, 2]`. -/
theorem bddAbove_rung2Cp_set {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    BddAbove ((fun v : ℝ ↦ (Real.exp (-v) - 1 + v) / v ^ p) '' Ioi 0) :=
  ⟨2 ^ (1 - p), by rintro _ ⟨v, hv, rfl⟩; exact exp_neg_sub_one_add_div_rpow_le hp1 hp2 hv⟩

/-- For `p ∈ (1, 2]` and `v > 0`, `(e^{-v} - 1 + v) / v^p ≤ rung2Cp p` (`lem:cp`). -/
theorem exp_neg_sub_one_add_div_rpow_le_rung2Cp {p v : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hv : 0 < v) :
    (Real.exp (-v) - 1 + v) / v ^ p ≤ rung2Cp p :=
  le_csSup (bddAbove_rung2Cp_set hp1 hp2) ⟨v, hv, rfl⟩

/-- **Pointwise `c_p` inequality** (`lem:cp`): for `p ∈ (1, 2]` and every `v ≥ 0`,
`e^{-v} - 1 + v ≤ rung2Cp p * v^p`. -/
theorem exp_neg_sub_one_add_le_rung2Cp_mul {p v : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hv : 0 ≤ v) :
    Real.exp (-v) - 1 + v ≤ rung2Cp p * v ^ p := by
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · exact (div_le_iff₀ (Real.rpow_pos_of_pos hv_pos p)).mp
      (exp_neg_sub_one_add_div_rpow_le_rung2Cp hp1 hp2 hv_pos)

/-- **Strict positivity of `c_p`** (`lem:cp`): `0 < rung2Cp p` for `p ∈ (1, 2]`. -/
theorem rung2Cp_pos {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) : 0 < rung2Cp p := by
  have h1 : (0 : ℝ) < (Real.exp (-1) - 1 + 1) / (1 : ℝ) ^ p := by
    rw [Real.one_rpow, div_one]; linarith [Real.exp_pos (-1)]
  exact h1.trans_le (exp_neg_sub_one_add_div_rpow_le_rung2Cp hp1 hp2 zero_lt_one)

/-- **Upper bound on `c_p`** (`lem:cp`): `rung2Cp p ≤ 2^{1 - p}` for `p ∈ (1, 2]`. -/
theorem rung2Cp_le {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) : rung2Cp p ≤ 2 ^ (1 - p) :=
  csSup_le ((nonempty_Ioi (a := (0 : ℝ))).image _) (by
    rintro _ ⟨v, hv, rfl⟩; exact exp_neg_sub_one_add_div_rpow_le hp1 hp2 hv)

/-- **Exact value at `p = 2`** (`lem:cp`): `rung2Cp 2 = 1 / 2`. -/
theorem rung2Cp_two : rung2Cp 2 = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · have h := rung2Cp_le (p := 2) (by norm_num) le_rfl
    have h2 : (2 : ℝ) ^ (1 - (2 : ℝ)) = 1 / 2 := by
      rw [show (1 : ℝ) - 2 = -(1 : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_one,
        one_div]
    rwa [h2] at h
  · have hlim : Tendsto (fun v : ℝ ↦ (Real.exp (-v) - 1 + v) / v ^ (2 : ℝ)) (𝓝[>] 0)
        (𝓝 (1 / 2)) := by
      have hben :=
        (ProbabilityTheory.continuous_bennettQuot.comp continuous_neg).continuousAt (x := 0)
      have h0 : (ProbabilityTheory.bennettQuot ∘ Neg.neg) (0 : ℝ) = 1 / 2 := by simp
      rw [ContinuousAt, h0] at hben
      refine (hben.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v)
      rw [Function.comp_apply, ProbabilityTheory.bennettQuot_of_ne_zero (neg_ne_zero.mpr hv.ne'),
        ProbabilityTheory.bennettPhi_def, neg_sq, Real.rpow_two]
      ring_nf
    have hne : (𝓝[>] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by simp)
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v)
    exact exp_neg_sub_one_add_div_rpow_le_rung2Cp (by norm_num) le_rfl hv

end ConstantCp

/-! ### 2. Conditional crash-tail hypothesis (`hyp:crash`) and layer-cake lemma -/

section CrashTail

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Conditional exponential crash tail** (`eq:h2`): there exist `a > 0` and predictable
`K_n ≥ 0` such that for every `n : ℕ` and `x ≥ 0`,
`P₁(L_n ≤ c_n - x | ℱ_n) ≤ K_n e^{-a x}` `P₁`-a.s. -/
def IsCrashTail (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (a : ℝ) (K : ℕ → Ω → ℝ)
    (ℱ : Filtration ℕ mΩ) (P₁ : Measure Ω) : Prop :=
  0 < a ∧
    (∀ n : ℕ, Measurable[ℱ n] (K n)) ∧
    (∀ n : ℕ, ∀ ω : Ω, 0 ≤ K n ω) ∧
    (∀ n : ℕ, ∀ x : ℝ, 0 ≤ x →
      P₁⁻[({ω | logIncrement E n ω ≤ ((c n ω - x : ℝ) : EReal)}).indicator (1 : Ω → ℝ≥0∞) | ℱ n]
        ≤ᵐ[P₁] fun ω ↦ ENNReal.ofReal (K n ω * Real.exp (-a * x)))

/-- Definitional unfolding of `IsCrashTail`. -/
theorem isCrashTail_def (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (a : ℝ) (K : ℕ → Ω → ℝ)
    (ℱ : Filtration ℕ mΩ) (P₁ : Measure Ω) :
    IsCrashTail E c a K ℱ P₁ =
      (0 < a ∧
        (∀ n : ℕ, Measurable[ℱ n] (K n)) ∧
        (∀ n : ℕ, ∀ ω : Ω, 0 ≤ K n ω) ∧
        (∀ n : ℕ, ∀ x : ℝ, 0 ≤ x →
          P₁⁻[({ω | logIncrement E n ω ≤ ((c n ω - x : ℝ) : EReal)}).indicator (1 : Ω → ℝ≥0∞)
            | ℱ n] ≤ᵐ[P₁] fun ω ↦ ENNReal.ofReal (K n ω * Real.exp (-a * x)))) := by
  rfl

/-- Characterization of `IsCrashTail`. -/
@[simp]
theorem isCrashTail_iff {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {a : ℝ} {K : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} :
    IsCrashTail E c a K ℱ P₁ ↔
      0 < a ∧
        (∀ n : ℕ, Measurable[ℱ n] (K n)) ∧
        (∀ n : ℕ, ∀ ω : Ω, 0 ≤ K n ω) ∧
        (∀ n : ℕ, ∀ x : ℝ, 0 ≤ x →
          P₁⁻[({ω | logIncrement E n ω ≤ ((c n ω - x : ℝ) : EReal)}).indicator (1 : Ω → ℝ≥0∞)
            | ℱ n] ≤ᵐ[P₁] fun ω ↦ ENNReal.ofReal (K n ω * Real.exp (-a * x))) := by
  rfl

/-- Positivity of `a` extracted from `IsCrashTail`. -/
theorem IsCrashTail.a_pos {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {a : ℝ} {K : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} (h : IsCrashTail E c a K ℱ P₁) : 0 < a :=
  h.1

/-- Predictability of `K n` extracted from `IsCrashTail`. -/
theorem IsCrashTail.measurable_K {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {a : ℝ} {K : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} (h : IsCrashTail E c a K ℱ P₁) (n : ℕ) :
    Measurable[ℱ n] (K n) :=
  h.2.1 n

/-- Nonnegativity of `K n ω` extracted from `IsCrashTail`. -/
theorem IsCrashTail.K_nonneg {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {a : ℝ} {K : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} (h : IsCrashTail E c a K ℱ P₁) (n : ℕ) (ω : Ω) :
    0 ≤ K n ω :=
  h.2.2.1 n ω

/-- Conditional crash-tail inequality extracted from `IsCrashTail`. -/
theorem IsCrashTail.tail_le {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {a : ℝ} {K : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} (h : IsCrashTail E c a K ℱ P₁) (n : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    P₁⁻[({ω | logIncrement E n ω ≤ ((c n ω - x : ℝ) : EReal)}).indicator (1 : Ω → ℝ≥0∞) | ℱ n]
      ≤ᵐ[P₁] fun ω ↦ ENNReal.ofReal (K n ω * Real.exp (-a * x)) :=
  h.2.2.2 n x hx

/-- **Equivalence with multiplicative crash tail** (`hyp:crash`): for `0 < a`, the additive log
tail `P₁(L_n ≤ c_n - x | ℱ_n) ≤ K_n e^{-a x}` for `x ≥ 0` is equivalent to the multiplicative
crash tail `P₁(E_n ≤ ε e^{c_n} | ℱ_n) ≤ K_n ε^a` for `ε ∈ (0, 1]`. -/
theorem isCrashTail_iff_mul {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {a : ℝ} {K : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} :
    IsCrashTail E c a K ℱ P₁ ↔
      0 < a ∧
        (∀ n : ℕ, Measurable[ℱ n] (K n)) ∧
        (∀ n : ℕ, ∀ ω : Ω, 0 ≤ K n ω) ∧
        (∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          P₁⁻[({ω | E n ω ≤ ENNReal.ofReal (ε * Real.exp (c n ω))}).indicator (1 : Ω → ℝ≥0∞)
            | ℱ n] ≤ᵐ[P₁] fun ω ↦ ENNReal.ofReal (K n ω * ε ^ a)) := by
  have hset : ∀ (n : ℕ) (r : ℝ),
      {ω | logIncrement E n ω ≤ ((c n ω - r : ℝ) : EReal)} =
        {ω | E n ω ≤ ENNReal.ofReal (Real.exp (-r) * Real.exp (c n ω))} := by
    intro n r; ext ω
    simp only [mem_ofPred_eq, logIncrement_def]
    rw [← Real.exp_add, show -r + c n ω = c n ω - r by ring]
    constructor
    · intro h
      have h' := EReal.expOrderIso.monotone h
      rw [EReal.expOrderIso_apply, EReal.expOrderIso_apply, ENNReal.exp_log, EReal.exp_coe] at h'
      exact h'
    · intro h
      have h' := ENNReal.logOrderIso.monotone h
      simpa [ENNReal.logOrderIso_apply, ENNReal.log_ofReal_of_pos (Real.exp_pos _),
        Real.log_exp] using h'
  constructor
  · rintro ⟨ha, hKm, hKnn, htail⟩
    refine ⟨ha, hKm, hKnn, fun n ε hε0 hε1 ↦ ?_⟩
    set x : ℝ := -Real.log ε
    have hx : 0 ≤ x := neg_nonneg.mpr (Real.log_nonpos hε0.le hε1)
    have hexp : Real.exp (-x) = ε := by dsimp [x]; rw [neg_neg, Real.exp_log hε0]
    have hpow : Real.exp (-a * x) = ε ^ a := by
      dsimp [x]; rw [Real.rpow_def_of_pos hε0]; congr 1; ring
    have h := htail n x hx
    rw [hset n x, hexp] at h
    simpa only [hpow] using h
  · rintro ⟨ha, hKm, hKnn, hmul⟩
    refine ⟨ha, hKm, hKnn, fun n x hx ↦ ?_⟩
    set ε : ℝ := Real.exp (-x)
    have hε0 : 0 < ε := Real.exp_pos _
    have hε1 : ε ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
    have hpow : ε ^ a = Real.exp (-a * x) := by
      dsimp [ε]; rw [← Real.exp_mul]; congr 1; ring
    have h := hmul n ε hε0 hε1
    rw [hset n x]
    simpa only [ε, hpow] using h

/-- **Conditional layer-cake inequality under a crash tail**: for any nonnegative measurable
weight `g : ℝ → ℝ` on `(0, ∞)` with `IntervalIntegrable g volume 0 y` for all `y > 0` and
`IntegrableOn (fun x ↦ g x * Real.exp (-a * x)) (Ioi 0) volume`, if `G(y) = ∫ x in 0..y, g x`
for `y ≥ 0` and `0` otherwise, then under `IsCrashTail`,
`P₁⁻[fun ω ↦ ENNReal.ofReal (G (max (c_n ω - L_n ω) 0)) | ℱ_n] ≤ᵐ[P₁]
  fun ω ↦ ENNReal.ofReal (K_n ω * ∫ x in Ioi 0, g x * Real.exp (-a * x))`. -/
theorem condLExp_layercake_le_of_crashTail {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {a : ℝ}
    {K : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hEmeas : ∀ n, Measurable (E n)) (hcmeas : ∀ n, Measurable[ℱ n] (c n))
    (hE_pos : ∀ n, ∀ᵐ ω ∂P₁, 0 < E n ω) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hcrash : IsCrashTail E c a K ℱ P₁) (n : ℕ)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x > 0, 0 ≤ g x)
    (hg_int : ∀ y > 0, IntervalIntegrable g volume 0 y)
    (hg_exp : IntegrableOn (fun x : ℝ ↦ g x * Real.exp (-a * x)) (Ioi 0) volume) :
    P₁⁻[fun ω ↦ ENNReal.ofReal
        (∫ x in (0 : ℝ)..(max (c n ω - logIncrementReal E n ω) 0), g x) | ℱ n] ≤ᵐ[P₁]
      fun ω ↦ ENNReal.ofReal (K n ω * ∫ x in Ioi (0 : ℝ), g x * Real.exp (-a * x)) := by
  let Y : Ω → ℝ := fun ω ↦ max (c n ω - logIncrementReal E n ω) 0
  have hL_eq : logIncrementReal E n = fun ω ↦ (ENNReal.log (E n ω)).toReal := by
    ext ω; exact logIncrementReal_def E n ω
  have hL_meas : Measurable (logIncrementReal E n) :=
    hL_eq ▸ measurable_ereal_toReal.comp (ENNReal.measurable_log.comp (hEmeas n))
  have hY_meas : Measurable Y :=
    (((hcmeas n).mono (ℱ.le n) le_rfl).sub hL_meas).max measurable_const
  let I : ℝ := ∫ x in Ioi (0 : ℝ), g x * Real.exp (-a * x)
  have hI_nn : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun x hx ↦
    mul_nonneg (hg_nn x hx) (Real.exp_pos _).le
  have hRHS_meas : Measurable[ℱ n] (fun ω ↦ ENNReal.ofReal (K n ω * I)) :=
    ENNReal.measurable_ofReal.comp ((hcrash.measurable_K n).mul_const I)
  refine ae_of_ae_trim (ℱ.le n) (ae_le_of_forall_setLIntegral_le_of_sigmaFinite
    (μ := P₁.trim (ℱ.le n)) (measurable_condLExp (ℱ n) P₁ _) fun s hs _ ↦ ?_)
  rw [setLIntegral_trim (ℱ.le n) (measurable_condLExp (ℱ n) P₁ _) hs,
    setLIntegral_trim (ℱ.le n) hRHS_meas hs,
    setLIntegral_condLExp (hm := ℱ.le n) P₁ _ hs]
  have hlc := lintegral_comp_eq_lintegral_meas_le_mul (P₁.restrict s)
    (ae_of_all _ fun ω ↦ le_max_right (c n ω - logIncrementReal E n ω) 0)
    hY_meas.aemeasurable hg_int
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ hg_nn x hx)
  rw [hlc]
  have hbound_x : ∀ x ∈ Ioi (0 : ℝ),
      P₁.restrict s {ω | x ≤ Y ω} * ENNReal.ofReal (g x) ≤
        (∫⁻ ω in s, ENNReal.ofReal (K n ω) ∂P₁) *
          ENNReal.ofReal (g x * Real.exp (-a * x)) := by
    intro x hx
    have hx0 : 0 < x := hx
    have hsub : ∀ᵐ ω ∂P₁, x ≤ Y ω →
        logIncrement E n ω ≤ ((c n ω - x : ℝ) : EReal) := by
      filter_upwards [hE_pos n, hE_lt n] with ω hpos hlt hle
      have hYeq : x ≤ c n ω - logIncrementReal E n ω := by
        dsimp [Y] at hle
        rcases le_max_iff.mp hle with h1 | h2
        · exact h1
        · linarith
      rw [logIncrement_eq_coe_logIncrementReal hpos hlt, EReal.coe_le_coe_iff]
      linarith
    have hmeas_le : P₁.restrict s {ω | x ≤ Y ω} ≤
        ∫⁻ ω in s, ENNReal.ofReal (K n ω * Real.exp (-a * x)) ∂P₁ := by
      let B : Set Ω := {ω | logIncrement E n ω ≤ ((c n ω - x : ℝ) : EReal)}
      have hlog_eq : logIncrement E n = fun ω ↦ ENNReal.log (E n ω) := by
        ext ω; exact logIncrement_def E n ω
      have hB_meas : MeasurableSet B :=
        measurableSet_le (hlog_eq ▸ ENNReal.measurable_log.comp (hEmeas n))
          (measurable_coe_real_ereal.comp (((hcmeas n).mono (ℱ.le n) le_rfl).sub measurable_const))
      calc
        P₁.restrict s {ω | x ≤ Y ω} ≤ P₁.restrict s B := by
          refine measure_mono_ae ?_
          exact ae_restrict_of_ae hsub
        _ = ∫⁻ ω in s, B.indicator (1 : Ω → ℝ≥0∞) ω ∂P₁ := by
              rw [lintegral_indicator_one hB_meas]
        _ = ∫⁻ ω in s, P₁⁻[B.indicator (1 : Ω → ℝ≥0∞) | ℱ n] ω ∂P₁ :=
              (setLIntegral_condLExp (hm := ℱ.le n) P₁ _ hs).symm
        _ ≤ ∫⁻ ω in s, ENNReal.ofReal (K n ω * Real.exp (-a * x)) ∂P₁ :=
              setLIntegral_mono_ae' (ℱ.le n s hs)
                ((hcrash.tail_le n hx0.le).mono fun _ hω _ ↦ hω)
    have hK_eq : ∫⁻ ω in s, ENNReal.ofReal (K n ω * Real.exp (-a * x)) ∂P₁ =
        (∫⁻ ω in s, ENNReal.ofReal (K n ω) ∂P₁) * ENNReal.ofReal (Real.exp (-a * x)) := by
      have hmul_eq : (fun ω ↦ ENNReal.ofReal (K n ω * Real.exp (-a * x))) =
          fun ω ↦ ENNReal.ofReal (Real.exp (-a * x)) * ENNReal.ofReal (K n ω) := by
        ext ω
        rw [mul_comm (K n ω), ENNReal.ofReal_mul (Real.exp_pos _).le]
      have hKm : Measurable (fun ω ↦ ENNReal.ofReal (K n ω)) :=
        ENNReal.measurable_ofReal.comp ((hcrash.measurable_K n).mono (ℱ.le n) le_rfl)
      rw [hmul_eq, lintegral_const_mul _ hKm, mul_comm]
    calc
      P₁.restrict s {ω | x ≤ Y ω} * ENNReal.ofReal (g x)
          ≤ (∫⁻ ω in s, ENNReal.ofReal (K n ω * Real.exp (-a * x)) ∂P₁) * ENNReal.ofReal (g x) :=
            mul_le_mul_left hmeas_le _
      _ = (∫⁻ ω in s, ENNReal.ofReal (K n ω) ∂P₁) *
            (ENNReal.ofReal (Real.exp (-a * x)) * ENNReal.ofReal (g x)) := by
            rw [hK_eq, mul_assoc]
      _ = (∫⁻ ω in s, ENNReal.ofReal (K n ω) ∂P₁) *
            ENNReal.ofReal (g x * Real.exp (-a * x)) := by
            rw [mul_comm (ENNReal.ofReal (Real.exp (-a * x))),
              ← ENNReal.ofReal_mul (hg_nn x hx0)]
  have hI_eq : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (g x * Real.exp (-a * x)) ∂volume =
      ENNReal.ofReal I :=
    (ofReal_integral_eq_lintegral_ofReal hg_exp
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
        mul_nonneg (hg_nn x hx) (Real.exp_pos _).le)).symm
  calc
    ∫⁻ x in Ioi (0 : ℝ), P₁.restrict s {ω | x ≤ Y ω} * ENNReal.ofReal (g x) ∂volume
        ≤ ∫⁻ x in Ioi (0 : ℝ),
            (∫⁻ ω in s, ENNReal.ofReal (K n ω) ∂P₁) *
              ENNReal.ofReal (g x * Real.exp (-a * x)) ∂volume :=
          setLIntegral_mono' measurableSet_Ioi hbound_x
    _ = (∫⁻ ω in s, ENNReal.ofReal (K n ω) ∂P₁) *
          ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (g x * Real.exp (-a * x)) ∂volume :=
          lintegral_const_mul _
            (ENNReal.measurable_ofReal.comp
              (hg_meas.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))))
    _ = (∫⁻ ω in s, ENNReal.ofReal (K n ω) ∂P₁) * ENNReal.ofReal I := by rw [hI_eq]
    _ = ∫⁻ ω in s, ENNReal.ofReal (K n ω * I) ∂P₁ := by
          have hKm : Measurable (fun ω ↦ ENNReal.ofReal (K n ω)) :=
            ENNReal.measurable_ofReal.comp ((hcrash.measurable_K n).mono (ℱ.le n) le_rfl)
          rw [mul_comm, ← lintegral_const_mul (ENNReal.ofReal I) hKm]
          congr 1 with ω
          rw [← ENNReal.ofReal_mul hI_nn, mul_comm]

/-- Exponential integral `∫ x in Ioi 0, Real.exp (-r * x) = 1 / r` for `r > 0`. -/
theorem integral_Ioi_exp_neg_mul {r : ℝ} (hr : 0 < r) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-r * x) = 1 / r := by
  have h := integral_exp_neg_mul_rpow (p := 1) (b := r) zero_lt_one hr
  have hG : Real.Gamma (1 / 1 + 1) = 1 := by
    rw [div_one]
    simpa using Real.Gamma_nat_eq_factorial 1
  rw [hG] at h
  simpa [Real.rpow_neg hr.le, one_div] using h

/-- Key crash-side integral `∫ x in Ioi 0, s * (exp (s x) - 1) * exp (-a x) = s^2 / (a (a - s))`
for `0 ≤ s < a`. -/
theorem integral_crash_rung2 {a s : ℝ} (hs0 : 0 ≤ s) (hsa : s < a) :
    IntegrableOn (fun x : ℝ ↦ s * (Real.exp (s * x) - 1) * Real.exp (-a * x)) (Ioi 0) volume ∧
      ∫ x in Ioi (0 : ℝ), s * (Real.exp (s * x) - 1) * Real.exp (-a * x) =
        s ^ 2 / (a * (a - s)) := by
  have ha0 : 0 < a := lt_of_le_of_lt hs0 hsa
  have has : 0 < a - s := sub_pos.mpr hsa
  have hi1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-(a - s) * x)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr has) 0
  have hi2 : IntegrableOn (fun x : ℝ ↦ Real.exp (-a * x)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha0) 0
  have hfun : (fun x : ℝ ↦ s * (Real.exp (s * x) - 1) * Real.exp (-a * x)) =
      fun x : ℝ ↦ s * (Real.exp (-(a - s) * x) - Real.exp (-a * x)) := by
    ext x
    have hmul : Real.exp (s * x) * Real.exp (-a * x) = Real.exp (-(a - s) * x) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      s * (Real.exp (s * x) - 1) * Real.exp (-a * x)
          = s * (Real.exp (s * x) * Real.exp (-a * x) - Real.exp (-a * x)) := by ring
      _ = s * (Real.exp (-(a - s) * x) - Real.exp (-a * x)) := by rw [hmul]
  rw [hfun]
  refine ⟨(hi1.sub hi2).const_mul s, ?_⟩
  rw [integral_const_mul, integral_sub hi1 hi2,
    integral_Ioi_exp_neg_mul has, integral_Ioi_exp_neg_mul ha0]
  field_simp [ha0.ne', has.ne']; ring

/-- **Conditional expectation splitting with drift** (`lem:maj-crash` helper): under
`IsDriftCertificate`, `E_n < ⊤` a.s., and `0 ≤ s`, if `f_pos` and `f_neg` are nonnegative
measurable functions matching `e^{s(c_n - L_n)} - 1 - s(c_n - L_n)` on `{L_n ≥ c_n}` and
`{L_n < c_n}` respectively, then
`anchoredCondMGF P₁ ℱ E c n s ≤ᵐ[P₁] 1 + P₁⁻[f_pos | ℱ n] + P₁⁻[f_neg | ℱ n]`. -/
theorem anchoredCondMGF_le_one_add_condLExp_rem {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hEmeas : ∀ n, Measurable (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : IsDriftCertificate E c ℱ P₁) (n : ℕ) {s : ℝ} (hs0 : 0 ≤ s) :
    anchoredCondMGF P₁ ℱ E c n s ≤ᵐ[P₁]
      fun ω ↦ 1 + P₁⁻[fun ω' ↦ ENNReal.ofReal
        (Real.exp (s * (c n ω' - logIncrementReal E n ω')) - 1 -
          s * (c n ω' - logIncrementReal E n ω')) | ℱ n] ω := by
  have hpos := hc.ae_pos hEmeas n
  obtain ⟨_, hc_fin, hc_drift⟩ := isDriftCertificate_iff.mp hc
  have hL_eq : logIncrementReal E n = fun ω ↦ (ENNReal.log (E n ω)).toReal := by
    ext ω; exact logIncrementReal_def E n ω
  have hlog_meas : Measurable (logIncrement E n) := by
    have hlog_eq : logIncrement E n = fun ω ↦ ENNReal.log (E n ω) := by
      ext ω; exact logIncrement_def E n ω
    exact hlog_eq ▸ ENNReal.measurable_log.comp (hEmeas n)
  have hY_meas : Measurable (fun ω ↦ c n ω - logIncrementReal E n ω) :=
    ((hc.measurable_pred n).mono (ℱ.le n) le_rfl).sub
      (hL_eq ▸ measurable_ereal_toReal.comp (ENNReal.measurable_log.comp (hEmeas n)))
  let R : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal
    (Real.exp (s * (c n ω - logIncrementReal E n ω)) - 1 -
      s * (c n ω - logIncrementReal E n ω))
  have hR_meas : Measurable R :=
    ENNReal.measurable_ofReal.comp
      (((Real.measurable_exp.comp (measurable_const.mul hY_meas)).sub measurable_const).sub
        (measurable_const.mul hY_meas))
  have hneg_eq' : logExcessNeg E c n =
      fun ω ↦ (max ((c n ω : EReal) - logIncrement E n ω) 0).toENNReal := by
    ext ω; exact logExcessNeg_def E c n ω
  have hpos_eq' : logExcessPos E c n =
      fun ω ↦ (max (logIncrement E n ω - (c n ω : EReal)) 0).toENNReal := by
    ext ω; exact logExcessPos_def E c n ω
  have hneg_meas : Measurable (logExcessNeg E c n) := by
    have hsub : Measurable (fun ω ↦ (c n ω : EReal) - logIncrement E n ω) :=
      (measurable_coe_real_ereal.comp ((hc.measurable_pred n).mono (ℱ.le n) le_rfl)).sub hlog_meas
    exact hneg_eq' ▸ measurable_ereal_toENNReal.comp (hsub.max measurable_const)
  have hpos_meas : Measurable (logExcessPos E c n) := by
    have hsub : Measurable (fun ω ↦ logIncrement E n ω - (c n ω : EReal)) :=
      hlog_meas.sub (measurable_coe_real_ereal.comp ((hc.measurable_pred n).mono (ℱ.le n) le_rfl))
    exact hpos_eq' ▸ measurable_ereal_toENNReal.comp (hsub.max measurable_const)
  -- Pointwise identity: `exp(s Y) + s Y_- = 1 + s Y_+ + (exp(s Y) - 1 - s Y)` a.e.
  have hpt : (fun ω ↦ ENNReal.ofReal (Real.exp (s * c n ω)) * E n ω ^ (-s) +
        ENNReal.ofReal s * logExcessPos E c n ω) =ᵐ[P₁]
      (fun ω ↦ 1 + ENNReal.ofReal s * logExcessNeg E c n ω + R ω) := by
    filter_upwards [hpos, hE_lt n] with ω hp hlt
    rw [rpow_neg_eq_ofReal_exp_logIncrementReal hp hlt s,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
      show s * c n ω + -s * logIncrementReal E n ω =
        s * (c n ω - logIncrementReal E n ω) by ring,
      logExcessPos_of_pos_lt_top hp hlt, logExcessNeg_of_pos_lt_top hp hlt]
    set y : ℝ := c n ω - logIncrementReal E n ω
    have hpos_eq : ENNReal.ofReal (logIncrementReal E n ω - c n ω) =
        ENNReal.ofReal (max (-y) 0) := by
      rw [show logIncrementReal E n ω - c n ω = -y by dsimp [y]; ring, ENNReal.ofReal_max]
      simp
    have hneg_eq : ENNReal.ofReal (c n ω - logIncrementReal E n ω) =
        ENNReal.ofReal (max y 0) := by
      change ENNReal.ofReal y = _; rw [ENNReal.ofReal_max]; simp
    rw [hpos_eq, hneg_eq, ← ENNReal.ofReal_mul hs0, ← ENNReal.ofReal_mul hs0,
      ← ENNReal.ofReal_add (Real.exp_nonneg _) (mul_nonneg hs0 (le_max_right _ _)),
      ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (mul_nonneg hs0 (le_max_right _ _)),
      ← ENNReal.ofReal_add (by positivity) (by linarith [Real.add_one_le_exp (s * y)])]
    congr 1
    rcases le_total y 0 with hy | hy
    · rw [max_eq_left (neg_nonneg.mpr hy), max_eq_right hy]; ring
    · rw [max_eq_right (neg_nonpos.mpr hy), max_eq_left hy]; ring
  have hcongr := condLExp_congr_ae (mΩ := ℱ n) hpt
  have hmgf_eq : anchoredCondMGF P₁ ℱ E c n s =
      P₁⁻[fun ω ↦ ENNReal.ofReal (Real.exp (s * c n ω)) * E n ω ^ (-s) | ℱ n] := by
    ext ω; exact anchoredCondMGF_def P₁ ℱ E c n s ω
  have haddL : P₁⁻[(fun ω ↦ ENNReal.ofReal (Real.exp (s * c n ω)) * E n ω ^ (-s)) +
        (fun ω ↦ ENNReal.ofReal s * logExcessPos E c n ω) | ℱ n] =ᵐ[P₁]
      anchoredCondMGF P₁ ℱ E c n s +
        P₁⁻[fun ω ↦ ENNReal.ofReal s * logExcessPos E c n ω | ℱ n] := by
    rw [hmgf_eq]
    exact condLExp_add_right _ (measurable_const.mul hpos_meas).aemeasurable
  have haddR1 : P₁⁻[(fun _ : Ω ↦ (1 : ℝ≥0∞)) + (fun ω ↦ ENNReal.ofReal s * logExcessNeg E c n ω) +
        R | ℱ n] =ᵐ[P₁]
      P₁⁻[(fun _ : Ω ↦ (1 : ℝ≥0∞)) + (fun ω ↦ ENNReal.ofReal s * logExcessNeg E c n ω) | ℱ n] +
        P₁⁻[R | ℱ n] :=
    condLExp_add_right _ hR_meas.aemeasurable
  have haddR2 : P₁⁻[(fun _ : Ω ↦ (1 : ℝ≥0∞)) +
        (fun ω ↦ ENNReal.ofReal s * logExcessNeg E c n ω) | ℱ n] =ᵐ[P₁]
      P₁⁻[1 | ℱ n] + P₁⁻[fun ω ↦ ENNReal.ofReal s * logExcessNeg E c n ω | ℱ n] :=
    condLExp_add_right _ (measurable_const.mul hneg_meas).aemeasurable
  have hsmulP : P₁⁻[fun ω ↦ ENNReal.ofReal s * logExcessPos E c n ω | ℱ n] =ᵐ[P₁]
      fun ω ↦ ENNReal.ofReal s * P₁⁻[logExcessPos E c n | ℱ n] ω :=
    condLExp_smul (logExcessPos E c n) hpos_meas.aemeasurable (ENNReal.ofReal s)
  have hsmulN : P₁⁻[fun ω ↦ ENNReal.ofReal s * logExcessNeg E c n ω | ℱ n] =ᵐ[P₁]
      fun ω ↦ ENNReal.ofReal s * P₁⁻[logExcessNeg E c n | ℱ n] ω :=
    condLExp_smul (logExcessNeg E c n) hneg_meas.aemeasurable (ENNReal.ofReal s)
  have h1 : P₁⁻[1 | ℱ n] = 1 := condLExp_one (ℱ.le n) P₁
  filter_upwards [hcongr, haddL, haddR1, haddR2, hsmulP, hsmulN, hc_fin n, hc_drift n] with
      ω hEq hL hR1 hR2 hP hN hfin hdrift
  have hEq' : anchoredCondMGF P₁ ℱ E c n s ω + ENNReal.ofReal s * P₁⁻[logExcessPos E c n | ℱ n] ω =
      1 + ENNReal.ofReal s * P₁⁻[logExcessNeg E c n | ℱ n] ω + P₁⁻[R | ℱ n] ω := by
    have hl' : P₁⁻[fun ω' ↦ ENNReal.ofReal (Real.exp (s * c n ω')) * E n ω' ^ (-s) +
        ENNReal.ofReal s * logExcessPos E c n ω' | ℱ n] ω =
        anchoredCondMGF P₁ ℱ E c n s ω + ENNReal.ofReal s * P₁⁻[logExcessPos E c n | ℱ n] ω := by
      change P₁⁻[(fun ω' ↦ ENNReal.ofReal (Real.exp (s * c n ω')) * E n ω' ^ (-s)) +
        (fun ω' ↦ ENNReal.ofReal s * logExcessPos E c n ω') | ℱ n] ω = _
      rw [hL, Pi.add_apply, hP]
    have hr' : P₁⁻[fun ω' ↦ 1 + ENNReal.ofReal s * logExcessNeg E c n ω' + R ω' | ℱ n] ω =
        1 + ENNReal.ofReal s * P₁⁻[logExcessNeg E c n | ℱ n] ω + P₁⁻[R | ℱ n] ω := by
      change P₁⁻[(fun _ : Ω ↦ (1 : ℝ≥0∞)) + (fun ω' ↦ ENNReal.ofReal s * logExcessNeg E c n ω') +
        R | ℱ n] ω = _
      rw [hR1, Pi.add_apply, hR2, Pi.add_apply, h1, Pi.one_apply, hN]
    rw [← hl', ← hr']
    exact hEq
  have hle_sum : anchoredCondMGF P₁ ℱ E c n s ω +
        ENNReal.ofReal s * P₁⁻[logExcessNeg E c n | ℱ n] ω ≤
      (1 + P₁⁻[R | ℱ n] ω) + ENNReal.ofReal s * P₁⁻[logExcessNeg E c n | ℱ n] ω := by
    calc
      anchoredCondMGF P₁ ℱ E c n s ω + ENNReal.ofReal s * P₁⁻[logExcessNeg E c n | ℱ n] ω
          ≤ anchoredCondMGF P₁ ℱ E c n s ω +
              ENNReal.ofReal s * P₁⁻[logExcessPos E c n | ℱ n] ω :=
            add_le_add_right (mul_le_mul_right hdrift _) _
      _ = 1 + ENNReal.ofReal s * P₁⁻[logExcessNeg E c n | ℱ n] ω + P₁⁻[R | ℱ n] ω := hEq'
      _ = (1 + P₁⁻[R | ℱ n] ω) + ENNReal.ofReal s * P₁⁻[logExcessNeg E c n | ℱ n] ω := by ring
  have hfin_term : ENNReal.ofReal s * P₁⁻[logExcessNeg E c n | ℱ n] ω ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne
  exact (ENNReal.add_le_add_iff_right hfin_term).mp hle_sum

end CrashTail

/-! ### 3. Rung 2 majorant (`hyp:crash`, `lem:maj-crash`) and bounds (`cor:rung2`) -/

section Rung2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Rung 2 hypothesis: crash tail and winning-side `p`-th moment** (`hyp:crash`, `eq:h2`,
`eq:h2b`): `a > 0`, `p ∈ (1, 2]`, `IsCrashTail E c a K ℱ P₁`, and predictable `M_{p,n} ≥ 0`
satisfying `E_{P₁}[((L_n - c_n)_+)^p | ℱ_n] ≤ M_{p,n}` `P₁`-a.s. -/
def IsCrashHyp (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (a p : ℝ) (K M : ℕ → Ω → ℝ)
    (ℱ : Filtration ℕ mΩ) (P₁ : Measure Ω) : Prop :=
  1 < p ∧ p ≤ 2 ∧
    IsCrashTail E c a K ℱ P₁ ∧
    (∀ n : ℕ, Measurable[ℱ n] (M n)) ∧
    (∀ n : ℕ, ∀ ω : Ω, 0 ≤ M n ω) ∧
    (∀ n : ℕ, P₁⁻[fun ω ↦ ENNReal.ofReal ((max (logIncrementReal E n ω - c n ω) 0) ^ p) | ℱ n]
      ≤ᵐ[P₁] fun ω ↦ ENNReal.ofReal (M n ω))

/-- Definitional unfolding of `IsCrashHyp`. -/
theorem isCrashHyp_def (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (a p : ℝ) (K M : ℕ → Ω → ℝ)
    (ℱ : Filtration ℕ mΩ) (P₁ : Measure Ω) :
    IsCrashHyp E c a p K M ℱ P₁ =
      (1 < p ∧ p ≤ 2 ∧
        IsCrashTail E c a K ℱ P₁ ∧
        (∀ n : ℕ, Measurable[ℱ n] (M n)) ∧
        (∀ n : ℕ, ∀ ω : Ω, 0 ≤ M n ω) ∧
        (∀ n : ℕ, P₁⁻[fun ω ↦ ENNReal.ofReal ((max (logIncrementReal E n ω - c n ω) 0) ^ p) | ℱ n]
          ≤ᵐ[P₁] fun ω ↦ ENNReal.ofReal (M n ω))) := by
  rfl

/-- Characterization of `IsCrashHyp`. -/
@[simp]
theorem isCrashHyp_iff {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {a p : ℝ} {K M : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} :
    IsCrashHyp E c a p K M ℱ P₁ ↔
      1 < p ∧ p ≤ 2 ∧
        IsCrashTail E c a K ℱ P₁ ∧
        (∀ n : ℕ, Measurable[ℱ n] (M n)) ∧
        (∀ n : ℕ, ∀ ω : Ω, 0 ≤ M n ω) ∧
        (∀ n : ℕ, P₁⁻[fun ω ↦ ENNReal.ofReal ((max (logIncrementReal E n ω - c n ω) 0) ^ p) | ℱ n]
          ≤ᵐ[P₁] fun ω ↦ ENNReal.ofReal (M n ω)) := by
  rfl

/-- Rung 2 majorant (`eq:maj-rung2`): `ψ_n(s) = c_p M_{p,n} s^p + K_n s^2 / (a (a - s))`. -/
noncomputable def rung2Majorant (a p : ℝ) (K M : ℕ → Ω → ℝ) (n : ℕ) (s : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (rung2Cp p * M n ω * s ^ p + K n ω * s ^ 2 / (a * (a - s)))

/-- Definitional unfolding of `rung2Majorant`. -/
theorem rung2Majorant_def (a p : ℝ) (K M : ℕ → Ω → ℝ) (n : ℕ) (s : ℝ) (ω : Ω) :
    rung2Majorant a p K M n s ω =
      ENNReal.ofReal (rung2Cp p * M n ω * s ^ p + K n ω * s ^ 2 / (a * (a - s))) := by
  rfl

/-- **Majorant for rung 2** (`lem:maj-crash`, `eq:maj-rung2`): under `IsDriftCertificate` and
`IsCrashHyp`, `rung2Majorant a p K M` is a predictable majorant on `sMax = ENNReal.ofReal a`. -/
theorem isMajorant_rung2 {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {a p : ℝ} {K M : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hEmeas : ∀ n, Measurable (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : IsDriftCertificate E c ℱ P₁) (h : IsCrashHyp E c a p K M ℱ P₁) :
    IsMajorant E c (ENNReal.ofReal a) (rung2Majorant a p K M) ℱ P₁ := by
  obtain ⟨hp1, hp2, hcrash, hMm, hMnn, hMbd⟩ := h
  have ha0 : 0 < a := hcrash.a_pos
  have hcp_nn : 0 ≤ rung2Cp p := (rung2Cp_pos hp1 hp2).le
  refine isMajorant_of_anchoredCondMGF_le (ENNReal.ofReal_pos.mpr ha0)
    (fun n s _ _ ↦ ?_) (fun n ω ↦ ?_) (fun n s hs0 hsa_enn ↦ ?_)
  · have hEq : rung2Majorant a p K M n s =
        fun ω ↦ ENNReal.ofReal (rung2Cp p * M n ω * s ^ p + K n ω * s ^ 2 / (a * (a - s))) := by
      ext ω; exact rung2Majorant_def a p K M n s ω
    rw [hEq]
    exact ENNReal.measurable_ofReal.comp
      (((measurable_const.mul (hMm n)).mul_const _).add
        (((hcrash.measurable_K n).mul_const _).div_const _))
  · simp [rung2Majorant_def, Real.zero_rpow (by linarith : p ≠ 0)]
  · have hsa : s < a := (ENNReal.ofReal_lt_ofReal_iff ha0).mp hsa_enn
    have has : 0 < a - s := sub_pos.mpr hsa
    let Y : Ω → ℝ := fun ω ↦ c n ω - logIncrementReal E n ω
    let g : ℝ → ℝ := fun x ↦ s * (Real.exp (s * x) - 1)
    have hL_eq : logIncrementReal E n = fun ω ↦ (ENNReal.log (E n ω)).toReal := by
      ext ω; exact logIncrementReal_def E n ω
    have hL_meas : Measurable (logIncrementReal E n) :=
      hL_eq ▸ measurable_ereal_toReal.comp (ENNReal.measurable_log.comp (hEmeas n))
    have hY_meas : Measurable Y := ((hc.measurable_pred n).mono (ℱ.le n) le_rfl).sub hL_meas
    have hW_meas : Measurable (fun ω ↦ ENNReal.ofReal
        (rung2Cp p * s ^ p * (max (logIncrementReal E n ω - c n ω) 0) ^ p)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul
        (((hL_meas.sub ((hc.measurable_pred n).mono (ℱ.le n) le_rfl)).max
          measurable_const).pow_const p))
    have hC_meas : Measurable (fun ω ↦ ENNReal.ofReal
        (∫ x in (0 : ℝ)..(max (Y ω) 0), g x)) := by
      have hEq : ∀ ω, ∫ x in (0 : ℝ)..(max (Y ω) 0), g x =
          Real.exp (s * max (Y ω) 0) - 1 - s * max (Y ω) 0 := fun ω ↦ by
        have hderiv : ∀ x ∈ uIcc (0 : ℝ) (max (Y ω) 0),
            HasDerivAt (fun t : ℝ ↦ Real.exp (s * t) - 1 - s * t) (g x) x := fun x _ ↦ by
          have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (s * t)) (s * Real.exp (s * x)) x := by
            simpa [mul_comm] using ((hasDerivAt_id x).const_mul s).exp
          have h2 : HasDerivAt (fun t : ℝ ↦ s * t) s x := by
            simpa using (hasDerivAt_id x).const_mul s
          convert (h1.sub_const 1).sub h2 using 1; dsimp [g]; ring
        have hcont : Continuous g := by fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
        simp
      simp_rw [hEq]
      have hYpos_meas : Measurable (fun ω ↦ max (Y ω) 0) := hY_meas.max measurable_const
      exact ENNReal.measurable_ofReal.comp
        (((Real.measurable_exp.comp (measurable_const.mul hYpos_meas)).sub measurable_const).sub
          (measurable_const.mul hYpos_meas))
    -- Pointwise split of `exp(s Y) - 1 - s Y` into winning side `{Y ≤ 0}` and crash side `{Y > 0}`.
    have hsplit_pt : (fun ω ↦ ENNReal.ofReal (Real.exp (s * Y ω) - 1 - s * Y ω)) ≤ᵐ[P₁]
        (fun ω ↦ ENNReal.ofReal
            (rung2Cp p * s ^ p * (max (logIncrementReal E n ω - c n ω) 0) ^ p) +
          ENNReal.ofReal (∫ x in (0 : ℝ)..(max (Y ω) 0), g x)) := by
      refine ae_of_all P₁ fun ω ↦ ?_
      have hint_eq : ∫ x in (0 : ℝ)..(max (Y ω) 0), g x =
          Real.exp (s * max (Y ω) 0) - 1 - s * max (Y ω) 0 := by
        have hderiv : ∀ x ∈ uIcc (0 : ℝ) (max (Y ω) 0),
            HasDerivAt (fun t : ℝ ↦ Real.exp (s * t) - 1 - s * t) (g x) x := fun x _ ↦ by
          have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (s * t)) (s * Real.exp (s * x)) x := by
            simpa [mul_comm] using ((hasDerivAt_id x).const_mul s).exp
          have h2 : HasDerivAt (fun t : ℝ ↦ s * t) s x := by
            simpa using (hasDerivAt_id x).const_mul s
          convert (h1.sub_const 1).sub h2 using 1; dsimp [g]; ring
        have hcont : Continuous g := by fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
        simp
      dsimp only
      rw [hint_eq]
      rcases le_total (Y ω) 0 with hY0 | hY0
      · have hW_eq : max (logIncrementReal E n ω - c n ω) 0 = -Y ω := by
          rw [show logIncrementReal E n ω - c n ω = -Y ω by dsimp [Y]; ring,
            max_eq_left (neg_nonneg.mpr hY0)]
        have hC_eq : max (Y ω) 0 = 0 := max_eq_right hY0
        rw [hW_eq, hC_eq, mul_zero, Real.exp_zero, sub_self, sub_zero, ENNReal.ofReal_zero,
          add_zero]
        refine ENNReal.ofReal_le_ofReal ?_
        have hv : 0 ≤ s * (-Y ω) := mul_nonneg hs0 (neg_nonneg.mpr hY0)
        have hcp := exp_neg_sub_one_add_le_rung2Cp_mul hp1 hp2 hv
        rw [show -(s * (-Y ω)) = s * Y ω by ring, Real.mul_rpow hs0 (neg_nonneg.mpr hY0)] at hcp
        linarith
      · have hW_eq : max (logIncrementReal E n ω - c n ω) 0 = 0 := by
          rw [show logIncrementReal E n ω - c n ω = -Y ω by dsimp [Y]; ring,
            max_eq_right (neg_nonpos.mpr hY0)]
        have hC_eq : max (Y ω) 0 = Y ω := max_eq_left hY0
        rw [hW_eq, hC_eq, Real.zero_rpow (by linarith : p ≠ 0), mul_zero, ENNReal.ofReal_zero,
          zero_add]
    have hsplit_cond := condLExp_mono (mΩ := ℱ n) hsplit_pt
    have hadd_cond := condLExp_add_right
      (fun ω ↦ ENNReal.ofReal (rung2Cp p * s ^ p * (max (logIncrementReal E n ω - c n ω) 0) ^ p))
      hC_meas.aemeasurable (mΩ := ℱ n) (P := P₁)
    have hwin_cond : P₁⁻[fun ω ↦ ENNReal.ofReal
          (rung2Cp p * s ^ p * (max (logIncrementReal E n ω - c n ω) 0) ^ p) | ℱ n] ≤ᵐ[P₁]
        fun ω ↦ ENNReal.ofReal (rung2Cp p * M n ω * s ^ p) := by
      have hfactor : (fun ω ↦ ENNReal.ofReal
            (rung2Cp p * s ^ p * (max (logIncrementReal E n ω - c n ω) 0) ^ p)) =
          fun ω ↦ ENNReal.ofReal (rung2Cp p * s ^ p) *
            ENNReal.ofReal ((max (logIncrementReal E n ω - c n ω) 0) ^ p) := by
        ext ω; rw [ENNReal.ofReal_mul (mul_nonneg hcp_nn (Real.rpow_nonneg hs0 p))]
      rw [hfactor]
      have hsm := condLExp_smul (P := P₁) (mΩ := ℱ n)
        (fun ω ↦ ENNReal.ofReal ((max (logIncrementReal E n ω - c n ω) 0) ^ p))
        (ENNReal.measurable_ofReal.comp
          (((hL_meas.sub ((hc.measurable_pred n).mono (ℱ.le n) le_rfl)).max
            measurable_const).pow_const p)).aemeasurable
        (ENNReal.ofReal (rung2Cp p * s ^ p))
      filter_upwards [hsm, hMbd n] with ω hsmω hMω
      calc
        P₁⁻[fun ω' ↦ ENNReal.ofReal (rung2Cp p * s ^ p) *
              ENNReal.ofReal ((max (logIncrementReal E n ω' - c n ω') 0) ^ p) | ℱ n] ω
            = ENNReal.ofReal (rung2Cp p * s ^ p) *
                P₁⁻[fun ω' ↦ ENNReal.ofReal ((max (logIncrementReal E n ω' - c n ω') 0) ^ p)
                  | ℱ n] ω := hsmω
        _ ≤ ENNReal.ofReal (rung2Cp p * s ^ p) * ENNReal.ofReal (M n ω) :=
              mul_le_mul_right hMω _
        _ = ENNReal.ofReal (rung2Cp p * M n ω * s ^ p) := by
              rw [← ENNReal.ofReal_mul (mul_nonneg hcp_nn (Real.rpow_nonneg hs0 p))]
              congr 1; ring
    have ⟨hg_exp, hg_val⟩ := integral_crash_rung2 hs0 hsa
    have hg_cont : Continuous g := by fun_prop
    have hcrash_cond := condLExp_layercake_le_of_crashTail hEmeas hc.measurable_pred
      (fun k ↦ hc.ae_pos hEmeas k) hE_lt hcrash n
      hg_cont.measurable
      (fun x hx ↦ mul_nonneg hs0 (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hs0 hx.le))))
      (fun y _ ↦ hg_cont.intervalIntegrable 0 y) hg_exp
    have hmgf := anchoredCondMGF_le_one_add_condLExp_rem hEmeas hE_lt hc n hs0
    filter_upwards [hmgf, hsplit_cond, hadd_cond, hwin_cond, hcrash_cond] with
        ω h1 h2 h3 h4 h5
    have h2' : P₁⁻[fun ω' ↦ ENNReal.ofReal (Real.exp (s * Y ω') - 1 - s * Y ω') | ℱ n] ω ≤
        ENNReal.ofReal (rung2Cp p * M n ω * s ^ p) +
          ENNReal.ofReal (K n ω * (s ^ 2 / (a * (a - s)))) := by
      have h3' : P₁⁻[fun ω' ↦ ENNReal.ofReal
            (rung2Cp p * s ^ p * (max (logIncrementReal E n ω' - c n ω') 0) ^ p) +
          ENNReal.ofReal (∫ x in (0 : ℝ)..(max (Y ω') 0), g x) | ℱ n] ω =
        P₁⁻[fun ω' ↦ ENNReal.ofReal
            (rung2Cp p * s ^ p * (max (logIncrementReal E n ω' - c n ω') 0) ^ p) | ℱ n] ω +
          P₁⁻[fun ω' ↦ ENNReal.ofReal (∫ x in (0 : ℝ)..(max (Y ω') 0), g x) | ℱ n] ω := h3
      rw [← hg_val]
      exact (h2.trans_eq h3').trans (add_le_add h4 h5)
    have hnn1 : 0 ≤ rung2Cp p * M n ω * s ^ p :=
      mul_nonneg (mul_nonneg hcp_nn (hMnn n ω)) (Real.rpow_nonneg hs0 p)
    have hnn2 : 0 ≤ K n ω * s ^ 2 / (a * (a - s)) :=
      div_nonneg (mul_nonneg (hcrash.K_nonneg n ω) (sq_nonneg s)) (mul_pos ha0 has).le
    have hpsi_val : EReal.exp (rung2Majorant a p K M n s ω : EReal) =
        ENNReal.ofReal (Real.exp (rung2Cp p * M n ω * s ^ p +
          K n ω * s ^ 2 / (a * (a - s)))) := by
      rw [rung2Majorant_def, EReal.coe_ennreal_ofReal, max_eq_left (add_nonneg hnn1 hnn2),
        EReal.exp_coe]
    rw [hpsi_val]
    calc
      anchoredCondMGF P₁ ℱ E c n s ω
          ≤ 1 + P₁⁻[fun ω' ↦ ENNReal.ofReal (Real.exp (s * Y ω') - 1 - s * Y ω') | ℱ n] ω := h1
      _ ≤ 1 + (ENNReal.ofReal (rung2Cp p * M n ω * s ^ p) +
            ENNReal.ofReal (K n ω * (s ^ 2 / (a * (a - s))))) := add_le_add_right h2' 1
      _ = ENNReal.ofReal (1 + (rung2Cp p * M n ω * s ^ p +
            K n ω * s ^ 2 / (a * (a - s)))) := by
            rw [← mul_div_assoc, ← ENNReal.ofReal_add hnn1 hnn2, ← ENNReal.ofReal_one,
              ← ENNReal.ofReal_add zero_le_one (add_nonneg hnn1 hnn2)]
      _ ≤ ENNReal.ofReal (Real.exp (rung2Cp p * M n ω * s ^ p +
            K n ω * s ^ 2 / (a * (a - s)))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hexp_le := Real.add_one_le_exp
              (rung2Cp p * M n ω * s ^ p + K n ω * s ^ 2 / (a * (a - s)))
            linarith

/-- Rung 2 deterministic aggregate `Ψ(s) = c_p M_p s^p + K s^2 / (a (a - s))` on `[0, a)`. -/
noncomputable def rung2Aggregate (a p K M : ℝ) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (rung2Cp p * M * s ^ p + K * s ^ 2 / (a * (a - s)))

/-- Definitional unfolding of `rung2Aggregate`. -/
theorem rung2Aggregate_def (a p K M s : ℝ) :
    rung2Aggregate a p K M s =
      ENNReal.ofReal (rung2Cp p * M * s ^ p + K * s ^ 2 / (a * (a - s))) := by
  rfl

/-- Explicit admissible tilt `s_*` of `cor:rung2` (`eq:sstar-rung2`), handling the degenerate
cases `M = 0` or `K = 0` by dropping the inactive cap (`min` with `a / 2` always keeps
`0 ≤ s_* ≤ a / 2 < a`). -/
noncomputable def rung2Tilt (a p K M Δ : ℝ) : ℝ :=
  min (a / 2)
    (min (if M = 0 then a / 2 else (Δ / (4 * rung2Cp p * M)) ^ (1 / (p - 1)))
         (if K = 0 then a / 2 else a ^ 2 * Δ / (8 * K)))

/-- Definitional unfolding of `rung2Tilt`. -/
theorem rung2Tilt_def (a p K M Δ : ℝ) :
    rung2Tilt a p K M Δ =
      min (a / 2)
        (min (if M = 0 then a / 2 else (Δ / (4 * rung2Cp p * M)) ^ (1 / (p - 1)))
             (if K = 0 then a / 2 else a ^ 2 * Δ / (8 * K))) := by
  rfl

/-- When `M > 0` and `K > 0`, `rung2Tilt` reduces verbatim to `eq:sstar-rung2`. -/
theorem rung2Tilt_eq_of_pos {a p K M Δ : ℝ} (hK : 0 < K) (hM : 0 < M) :
    rung2Tilt a p K M Δ =
      min ((Δ / (4 * rung2Cp p * M)) ^ (1 / (p - 1))) (min (a ^ 2 * Δ / (8 * K)) (a / 2)) := by
  simp only [rung2Tilt_def, hM.ne', hK.ne', ↓reduceIte]
  rw [min_comm (a / 2), min_assoc]

/-- Surrogate lower bound on the rung-2 rate function (`cor:rung2`, `eq:bound-rung2`):
for `a > 0`, `p ∈ (1, 2]`, `K ≥ 0`, `M ≥ 0`, and `Δ ≥ 0`,
`ENNReal.ofReal (1 / 2 * rung2Tilt a p K M Δ * Δ)` lies below
`rateFun (ENNReal.ofReal a) (rung2Aggregate a p K M) Δ`. -/
theorem half_rung2Tilt_mul_le_rateFun {a p K M Δ : ℝ} (ha : 0 < a) (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hΔ : 0 ≤ Δ) :
    ENNReal.ofReal (1 / 2 * rung2Tilt a p K M Δ * Δ) ≤
      rateFun (ENNReal.ofReal a) (rung2Aggregate a p K M) Δ := by
  set s := rung2Tilt a p K M Δ
  have hcp : 0 < rung2Cp p := rung2Cp_pos hp1 hp2
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hs_le_half : s ≤ a / 2 := min_le_left _ _
  have hs_lt_a : s < a := lt_of_le_of_lt hs_le_half (half_lt_self ha)
  have hs_nn : 0 ≤ s := by
    refine le_min (half_pos ha).le (le_min ?_ ?_)
    · split_ifs
      · exact (half_pos ha).le
      · exact Real.rpow_nonneg (div_nonneg hΔ (by positivity)) _
    · split_ifs
      · exact (half_pos ha).le
      · exact div_nonneg (mul_nonneg (sq_nonneg a) hΔ) (by positivity)
  have hterm1 : rung2Cp p * M * s ^ p ≤ s * Δ / 4 := by
    rcases eq_or_lt_of_le hM with rfl | hMpos
    · simp only [mul_zero, zero_mul]
      exact div_nonneg (mul_nonneg hs_nn hΔ) (by norm_num)
    · have hs_cap : s ≤ (Δ / (4 * rung2Cp p * M)) ^ (1 / (p - 1)) := by
        have h1 : s ≤ min (if M = 0 then a / 2 else (Δ / (4 * rung2Cp p * M)) ^ (1 / (p - 1)))
            (if K = 0 then a / 2 else a ^ 2 * Δ / (8 * K)) := min_le_right _ _
        simpa [hMpos.ne'] using h1.trans (min_le_left _ _)
      have hpow : s ^ (p - 1) ≤ Δ / (4 * rung2Cp p * M) := by
        calc
          s ^ (p - 1) ≤ ((Δ / (4 * rung2Cp p * M)) ^ (1 / (p - 1))) ^ (p - 1) :=
            Real.rpow_le_rpow hs_nn hs_cap hp1_pos.le
          _ = Δ / (4 * rung2Cp p * M) := by
                rw [← Real.rpow_mul (div_nonneg hΔ (by positivity)),
                  one_div_mul_cancel hp1_pos.ne', Real.rpow_one]
      have hsp : s ^ p = s * s ^ (p - 1) := by
        rcases eq_or_lt_of_le hs_nn with h0 | hspos
        · rw [← h0, Real.zero_rpow (by linarith), zero_mul]
        · conv_lhs => rw [show p = 1 + (p - 1) by ring]
          rw [Real.rpow_add hspos, Real.rpow_one]
      rw [hsp]
      calc
        rung2Cp p * M * (s * s ^ (p - 1))
            = (rung2Cp p * M * s) * s ^ (p - 1) := by ring
        _ ≤ (rung2Cp p * M * s) * (Δ / (4 * rung2Cp p * M)) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = s * Δ / 4 := by field_simp [hcp.ne', hMpos.ne']
  have hterm2 : K * s ^ 2 / (a * (a - s)) ≤ s * Δ / 4 := by
    rcases eq_or_lt_of_le hK with rfl | hKpos
    · simp only [zero_mul, zero_div]
      exact div_nonneg (mul_nonneg hs_nn hΔ) (by norm_num)
    · have hs_cap : s ≤ a ^ 2 * Δ / (8 * K) := by
        have h1 : s ≤ min (if M = 0 then a / 2 else (Δ / (4 * rung2Cp p * M)) ^ (1 / (p - 1)))
            (if K = 0 then a / 2 else a ^ 2 * Δ / (8 * K)) := min_le_right _ _
        simpa [hKpos.ne'] using h1.trans (min_le_right _ _)
      have has_ge : a / 2 ≤ a - s := by linarith
      calc
        K * s ^ 2 / (a * (a - s)) ≤ K * s ^ 2 / (a * (a / 2)) := by
          gcongr
        _ = 2 * K * s / a ^ 2 * s := by field_simp [ha.ne']
        _ ≤ 2 * K * s / a ^ 2 * (a ^ 2 * Δ / (8 * K)) :=
              mul_le_mul_of_nonneg_left hs_cap (by positivity)
        _ = s * Δ / 4 := by field_simp [ha.ne', hKpos.ne']; ring
  have hΨ_tr : (rung2Aggregate a p K M s).toReal =
      rung2Cp p * M * s ^ p + K * s ^ 2 / (a * (a - s)) := by
    rw [rung2Aggregate_def, ENNReal.toReal_ofReal]
    have has : 0 < a - s := sub_pos.mpr hs_lt_a
    exact add_nonneg (mul_nonneg (mul_nonneg hcp.le hM) (Real.rpow_nonneg hs_nn p))
      (div_nonneg (mul_nonneg hK (sq_nonneg s)) (mul_pos ha has).le)
  have hle_rf := le_rateFun (sMax := ENNReal.ofReal a) (Ψ := rung2Aggregate a p K M) (x := Δ)
    hs_nn ((ENNReal.ofReal_lt_ofReal_iff ha).mpr hs_lt_a) (by simp [rung2Aggregate_def])
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hle_rf
  rw [hΨ_tr]
  linarith

/-- **Rung 2 type-II error bound** (`cor:rung2`, `eq:bound-rung2`): under `IsDriftCertificate` and
`IsCrashHyp`, for deterministic aggregates `C`, `K_tot ≥ ∑_{k < t} K_k`, and
`M_tot ≥ ∑_{k < t} M_k`,
`γ̄_t(α) ≤ γ_t(α) ≤ exp(-Ψ^⋆(Δ_t)) ≤ exp(-1/2 * s_* * Δ_t)`. -/
theorem rung2_typeII_bound {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {a p : ℝ} {K M : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : IsDriftCertificate E c ℱ P₁) (h : IsCrashHyp E c a p K M ℱ P₁)
    {C Ktot Mtot : ℕ → ℝ} (hC0 : C 0 = 0) (hK0 : Ktot 0 = 0) (hM0 : Mtot 0 = 0)
    (hK_nn : ∀ t, 0 ≤ Ktot t) (hM_nn : ∀ t, 0 ≤ Mtot t)
    (hC_le : ∀ t, ∀ᵐ ω ∂P₁, C t ≤ ∑ k ∈ Finset.range t, c k ω)
    (hK_le : ∀ t, ∀ᵐ ω ∂P₁, ∑ k ∈ Finset.range t, K k ω ≤ Ktot t)
    (hM_le : ∀ t, ∀ᵐ ω ∂P₁, ∑ k ∈ Finset.range t, M k ω ≤ Mtot t)
    (t : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    sequentialTypeII P₁ E t α ≤ fixedHorizonTypeII P₁ E t α ∧
      fixedHorizonTypeII P₁ E t α ≤
        expNegRate (rateFun (ENNReal.ofReal a) (rung2Aggregate a p (Ktot t) (Mtot t))
          (deviation C α t)) ∧
      expNegRate (rateFun (ENNReal.ofReal a) (rung2Aggregate a p (Ktot t) (Mtot t))
          (deviation C α t)) ≤
        Real.exp (-(1 / 2 * rung2Tilt a p (Ktot t) (Mtot t) (deviation C α t) *
          deviation C α t)) := by
  have hEmeas : ∀ n, Measurable (E n) := fun n ↦ (hE n).mono (ℱ.le (n + 1)) le_rfl
  have hm := isMajorant_rung2 hEmeas hE_lt hc h
  obtain ⟨hp1, hp2, hcrash, _, hMnn_pt, _⟩ := h
  have ha0 : 0 < a := hcrash.a_pos
  have hcp_nn : 0 ≤ rung2Cp p := (rung2Cp_pos hp1 hp2).le
  have hagg : IsAggregate c (ENNReal.ofReal a) (rung2Majorant a p K M) C
      (fun k ↦ rung2Aggregate a p (Ktot k) (Mtot k)) P₁ := by
    refine isAggregate_iff.mpr ⟨hC0, fun s ↦ by simp [rung2Aggregate_def, hK0, hM0],
      fun k ↦ by simp [rung2Aggregate_def, Real.zero_rpow (by linarith : p ≠ 0)], hC_le,
      fun k s hs0 hsa_enn ↦ ?_⟩
    have hsa : s < a := (ENNReal.ofReal_lt_ofReal_iff ha0).mp hsa_enn
    have has : 0 < a - s := sub_pos.mpr hsa
    filter_upwards [hK_le k, hM_le k] with ω hKω hMω
    have hsum_eq : ∑ j ∈ Finset.range k, rung2Majorant a p K M j s ω =
        ENNReal.ofReal (∑ j ∈ Finset.range k,
          (rung2Cp p * M j ω * s ^ p + K j ω * s ^ 2 / (a * (a - s)))) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      · rfl
      · intro j _
        exact add_nonneg (mul_nonneg (mul_nonneg hcp_nn (hMnn_pt j ω)) (Real.rpow_nonneg hs0 p))
          (div_nonneg (mul_nonneg (hcrash.K_nonneg j ω) (sq_nonneg s)) (mul_pos ha0 has).le)
    rw [hsum_eq, rung2Aggregate_def]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Finset.sum_add_distrib]
    have h1 : ∑ j ∈ Finset.range k, rung2Cp p * M j ω * s ^ p =
        rung2Cp p * (∑ j ∈ Finset.range k, M j ω) * s ^ p := by
      rw [Finset.mul_sum, Finset.sum_mul]
    have h2 : ∑ j ∈ Finset.range k, K j ω * s ^ 2 / (a * (a - s)) =
        (∑ j ∈ Finset.range k, K j ω) * s ^ 2 / (a * (a - s)) := by
      rw [Finset.sum_mul, Finset.sum_div]
    rw [h1, h2]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMω hcp_nn) (Real.rpow_nonneg hs0 p))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKω (sq_nonneg s))
        (mul_pos ha0 has).le)
  have hmaster := master_typeII_bound_of_combined hE hE_lt hc.measurable_pred hm
    hagg.isCombinedAggregate t hα0 hα1
  have hsur := half_rung2Tilt_mul_le_rateFun ha0 hp1 hp2
    (hK_nn t) (hM_nn t) (deviation_nonneg C α t)
  have hsur_nn : 0 ≤ 1 / 2 * rung2Tilt a p (Ktot t) (Mtot t) (deviation C α t) *
      deviation C α t := by
    have hΔ := deviation_nonneg C α t
    have hK_t : 0 ≤ Ktot t := hK_nn t
    have hM_t : 0 ≤ Mtot t := hM_nn t
    have hs_nn : 0 ≤ rung2Tilt a p (Ktot t) (Mtot t) (deviation C α t) := by
      refine le_min (half_pos ha0).le (le_min ?_ ?_)
      · split_ifs
        · exact (half_pos ha0).le
        · exact Real.rpow_nonneg (div_nonneg hΔ (by positivity)) _
      · split_ifs
        · exact (half_pos ha0).le
        · exact div_nonneg (mul_nonneg (sq_nonneg a) hΔ) (by positivity)
    exact mul_nonneg (mul_nonneg (by positivity) hs_nn) hΔ
  refine ⟨hmaster.1, hmaster.2, ?_⟩
  exact (expNegRate_antitone hsur).trans_eq (expNegRate_ofReal hsur_nn)

/-- **Unique optimizing tilt for rung 2** (`cor:rung2`, `eq:sstar-rung2-exact`): when `a > 0`,
`p ∈ (1, 2]`, `K > 0`, `M ≥ 0`, and `Δ > 0`, there is a unique `s* ∈ (0, a)` solving
`p c_p M s^{p - 1} + K s (2 a - s) / (a (a - s)^2) = Δ`, and it uniquely attains
`rateFun (ENNReal.ofReal a) (rung2Aggregate a p K M) Δ`. -/
theorem rung2_optimising_tilt_exists_unique {a p K M Δ : ℝ} (ha : 0 < a) (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hK : 0 < K) (hM : 0 ≤ M) (hΔ : 0 < Δ) :
    ∃! sStar : ℝ, 0 < sStar ∧ sStar < a ∧
      p * rung2Cp p * M * sStar ^ (p - 1) + K * sStar * (2 * a - sStar) / (a * (a - sStar) ^ 2) =
        Δ ∧
      rateFun (ENNReal.ofReal a) (rung2Aggregate a p K M) Δ =
        ENNReal.ofReal (sStar * Δ - (rung2Aggregate a p K M sStar).toReal) := by
  have hcp : 0 < rung2Cp p := rung2Cp_pos hp1 hp2
  let φ : ℝ → ℝ := fun s ↦ rung2Cp p * M * s ^ p + K * s ^ 2 / (a * (a - s))
  let φ' : ℝ → ℝ := fun s ↦
    p * rung2Cp p * M * s ^ (p - 1) + K * s * (2 * a - s) / (a * (a - s) ^ 2)
  have hφ_eq : ∀ s, 0 ≤ s → s < a → (rung2Aggregate a p K M s).toReal = φ s := fun s hs0 hsa ↦ by
    rw [rung2Aggregate_def, ENNReal.toReal_ofReal]
    exact add_nonneg (mul_nonneg (mul_nonneg hcp.le hM) (Real.rpow_nonneg hs0 p))
      (div_nonneg (mul_nonneg hK.le (sq_nonneg s)) (mul_pos ha (sub_pos.mpr hsa)).le)
  have hhasDeriv : ∀ s ∈ Ioo 0 a, HasDerivAt φ (φ' s) s := fun s hs ↦ by
    have has : a - s ≠ 0 := (sub_pos.mpr hs.2).ne'
    have h1 : HasDerivAt (fun u : ℝ ↦ rung2Cp p * M * u ^ p)
        (rung2Cp p * M * (p * s ^ (p - 1))) s :=
      (Real.hasDerivAt_rpow_const (Or.inl hs.1.ne')).const_mul (rung2Cp p * M)
    have hnum : HasDerivAt (fun u : ℝ ↦ K * u ^ 2) (2 * K * s) s := by
      convert (hasDerivAt_pow 2 s).const_mul K using 1; ring
    have hden : HasDerivAt (fun u : ℝ ↦ a * (a - u)) (-a) s := by
      have hsub : HasDerivAt (fun u : ℝ ↦ a - u) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub a
      convert hsub.const_mul a using 1; ring
    have h2 : HasDerivAt (fun u : ℝ ↦ K * u ^ 2 / (a * (a - u)))
        (K * s * (2 * a - s) / (a * (a - s) ^ 2)) s := by
      convert hnum.div hden (mul_ne_zero ha.ne' has) using 1
      field_simp [ha.ne', has]; ring
    convert h1.add h2 using 1; dsimp [φ']; ring
  have hderiv_toReal : ∀ s ∈ Ioo 0 a,
      HasDerivAt (fun u ↦ (rung2Aggregate a p K M u).toReal) (φ' s) s := fun s hs ↦ by
    refine (hhasDeriv s hs).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
    exact hφ_eq u hu.1.le hu.2
  have hφ'_mono : StrictMonoOn φ' (Ico 0 a) := by
    intro s₁ hs₁ s₂ hs₂ hlt
    dsimp [φ']
    have h1 : p * rung2Cp p * M * s₁ ^ (p - 1) ≤ p * rung2Cp p * M * s₂ ^ (p - 1) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hs₁.1 hlt.le (sub_pos.mpr hp1).le) (by positivity)
    have h2 : K * s₁ * (2 * a - s₁) / (a * (a - s₁) ^ 2) <
        K * s₂ * (2 * a - s₂) / (a * (a - s₂) ^ 2) := by
      have hid : ∀ u : ℝ, u < a →
          K * u * (2 * a - u) / (a * (a - u) ^ 2) =
            K / a * (a ^ 2 / (a - u) ^ 2 - 1) := fun u hu ↦ by
        have hau : a - u ≠ 0 := (sub_pos.mpr hu).ne'
        field_simp [ha.ne', hau]; ring
      rw [hid s₁ hs₁.2, hid s₂ hs₂.2]
      refine mul_lt_mul_of_pos_left (sub_lt_sub_right ?_ 1) (div_pos hK ha)
      exact div_lt_div_of_pos_left (sq_pos_of_pos ha) (sq_pos_of_pos (sub_pos.mpr hs₂.2))
        (sq_lt_sq' (by linarith [hs₁.2, hs₂.2]) (by linarith))
    linarith
  have hφ'_cont : ContinuousOn φ' (Ico 0 a) := by
    refine ContinuousOn.add ?_ ?_
    · exact continuousOn_const.mul
        (continuous_rpow_const (sub_pos.mpr hp1).le).continuousOn
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦ ?_
      exact mul_ne_zero ha.ne' (pow_ne_zero 2 (sub_pos.mpr hs.2).ne')
  have hφ'0 : φ' 0 = 0 := by simp [φ', Real.zero_rpow (sub_pos.mpr hp1).ne']
  -- Find `b ∈ (0, a)` with `Δ < φ' b`.
  set δ : ℝ := min (a / 2) (a / (2 * (1 + Real.sqrt (a * Δ / K))))
  have hδ_pos : 0 < δ := lt_min (half_pos ha) (by positivity)
  have hδ_lt : δ < a := lt_of_le_of_lt (min_le_left _ _) (half_lt_self ha)
  set b : ℝ := a - δ
  have hb0 : 0 < b := sub_pos.mpr hδ_lt
  have hba : b < a := sub_lt_self a hδ_pos
  have hφ'b : Δ < φ' b := by
    have h1 : 0 ≤ p * rung2Cp p * M * b ^ (p - 1) := by positivity
    have h2 : Δ < K * b * (2 * a - b) / (a * (a - b) ^ 2) := by
      have hid : K * b * (2 * a - b) / (a * (a - b) ^ 2) =
          K / a * (a ^ 2 / δ ^ 2 - 1) := by
        have hab : a - b = δ := by dsimp [b]; ring
        rw [hab]
        have : b * (2 * a - b) = a ^ 2 - δ ^ 2 := by dsimp [b]; ring
        rw [mul_assoc, this]
        field_simp [ha.ne', hδ_pos.ne']
      rw [hid]
      have hδ_bound : δ ≤ a / (2 * (1 + Real.sqrt (a * Δ / K))) := min_le_right _ _
      have hden_pos : 0 < 2 * (1 + Real.sqrt (a * Δ / K)) := by positivity
      have hratio : 2 * (1 + Real.sqrt (a * Δ / K)) ≤ a / δ := by
        rw [le_div_iff₀ hδ_pos]
        have := (le_div_iff₀ hden_pos).mp hδ_bound
        linarith
      have hsq : a * Δ / K + 1 < (a / δ) ^ 2 := by
        have hsqrt_nn : 0 ≤ Real.sqrt (a * Δ / K) := Real.sqrt_nonneg _
        have hsq1 : (2 * (1 + Real.sqrt (a * Δ / K))) ^ 2 ≤ (a / δ) ^ 2 :=
          pow_le_pow_left₀ hden_pos.le hratio 2
        have hexp : (2 * (1 + Real.sqrt (a * Δ / K))) ^ 2 =
            4 + 8 * Real.sqrt (a * Δ / K) + 4 * (a * Δ / K) := by
          nlinarith [Real.sq_sqrt (div_nonneg (mul_pos ha hΔ).le hK.le)]
        have hpos_val : 0 < a * Δ / K := by positivity
        nlinarith
      have hdiv_sq : a ^ 2 / δ ^ 2 = (a / δ) ^ 2 := (div_pow a δ 2).symm
      rw [hdiv_sq]
      have : a * Δ / K < (a / δ) ^ 2 - 1 := by linarith
      calc
        Δ = K / a * (a * Δ / K) := by field_simp [ha.ne', hK.ne']
        _ < K / a * ((a / δ) ^ 2 - 1) := mul_lt_mul_of_pos_left this (div_pos hK ha)
    dsimp [φ']; linarith
  have hmem : Δ ∈ Icc (φ' 0) (φ' b) := ⟨by linarith [hφ'0], hφ'b.le⟩
  obtain ⟨sStar, hsStar_Icc, hsStar_eq⟩ :=
    intermediate_value_Icc hb0.le (hφ'_cont.mono fun u hu ↦ ⟨hu.1, lt_of_le_of_lt hu.2 hba⟩) hmem
  have hsStar0 : 0 < sStar := by
    rcases eq_or_lt_of_le hsStar_Icc.1 with h0 | hpos
    · rw [← h0, hφ'0] at hsStar_eq; linarith
    · exact hpos
  have hsStar_lt : sStar < a := lt_of_le_of_lt hsStar_Icc.2 hba
  have hS_eq : {s : ℝ | 0 < s ∧ ENNReal.ofReal s < ENNReal.ofReal a} = Ioo 0 a := by
    ext s; simp only [mem_ofPred_eq, mem_Ioo, ENNReal.ofReal_lt_ofReal_iff ha]
  have hconv : StrictConvexOn ℝ {s : ℝ | 0 < s ∧ ENNReal.ofReal s < ENNReal.ofReal a}
      (fun u ↦ (rung2Aggregate a p K M u).toReal) := by
    rw [hS_eq]
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo 0 a)
      (fun s hs ↦ (hderiv_toReal s hs).continuousAt.continuousWithinAt) ?_
    rw [interior_Ioo]
    intro s₁ hs₁ s₂ hs₂ hlt
    rw [(hderiv_toReal s₁ hs₁).deriv, (hderiv_toReal s₂ hs₂).deriv]
    exact hφ'_mono ⟨hs₁.1.le, hs₁.2⟩ ⟨hs₂.1.le, hs₂.2⟩ hlt
  have hcont0 : ContinuousWithinAt (fun u ↦ (rung2Aggregate a p K M u).toReal) (Ici 0) 0 := by
    have hφ_cont : ContinuousWithinAt φ (Ici 0) 0 := by
      refine ContinuousWithinAt.add ?_ ?_
      · exact continuousWithinAt_const.mul
          (continuous_rpow_const (by linarith : 0 ≤ p)).continuousWithinAt
      · refine ContinuousWithinAt.div (by fun_prop) (by fun_prop) ?_
        simp [ha.ne']
    refine hφ_cont.congr_of_eventuallyEq ?_ (hφ_eq 0 le_rfl ha)
    filter_upwards [Ico_mem_nhdsGE ha] with u hu
    exact hφ_eq u hu.1 hu.2
  have hmaster := master_optimising_tilt_interior
    (sMax := ENNReal.ofReal a) (Ψ := rung2Aggregate a p K M) (Δ := Δ) (sStar := sStar)
    (by simp [rung2Aggregate_def, Real.zero_rpow (by linarith : p ≠ 0)])
    (fun s _ _ ↦ by simp [rung2Aggregate_def]) hcont0
    (fun s hs0 hsa_e ↦
      (hderiv_toReal s ⟨hs0, (ENNReal.ofReal_lt_ofReal_iff ha).mp hsa_e⟩).differentiableAt)
    hconv hsStar0 ((ENNReal.ofReal_lt_ofReal_iff ha).mpr hsStar_lt)
    ((hderiv_toReal sStar ⟨hsStar0, hsStar_lt⟩).deriv.trans hsStar_eq)
  refine ⟨sStar, ⟨hsStar0, hsStar_lt, hsStar_eq, hmaster.2.2.2⟩, ?_⟩
  rintro s ⟨hs0, hsa, hcrit, _⟩
  exact hmaster.1 s hs0 ((ENNReal.ofReal_lt_ofReal_iff ha).mpr hsa)
    ((hderiv_toReal s ⟨hs0, hsa⟩).deriv.trans hcrit)

/-- **Surrogate sharpness ratio** (`cor:rung2`): for `a > 0`, `p ∈ (1, 2]`, `K > 0`, `M > 0`,
and `Δ > 0`, the ratio between the exact rung-2 rate `(Ψ^{(t)})^⋆(Δ)` and the explicit surrogate
`1/2 * s_* * Δ` is bounded by `max 4 ((2 (p - 1) / p) * (4 / p)^{1 / (p - 1)})`. -/
theorem rung2_surrogate_ratio_le {a p K M Δ : ℝ} (ha : 0 < a) (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hK : 0 < K) (hM : 0 < M) (hΔ : 0 < Δ) :
    (rateFun (ENNReal.ofReal a) (rung2Aggregate a p K M) Δ).toReal /
        (1 / 2 * rung2Tilt a p K M Δ * Δ) ≤
      max 4 ((2 * (p - 1) / p) * (4 / p) ^ (1 / (p - 1))) := by
  have hcp : 0 < rung2Cp p := rung2Cp_pos hp1 hp2
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hs_pos : 0 < rung2Tilt a p K M Δ := by
    rw [rung2Tilt_eq_of_pos hK hM]
    exact lt_min (Real.rpow_pos_of_pos (by positivity) _)
      (lt_min (by positivity) (half_pos ha))
  have hden_pos : 0 < 1 / 2 * rung2Tilt a p K M Δ * Δ := by positivity
  -- First show `rateFun ≤ ENNReal.ofReal (a * Δ)` so it is finite.
  have hfin : rateFun (ENNReal.ofReal a) (rung2Aggregate a p K M) Δ ≠ ⊤ := by
    have hle : rateFun (ENNReal.ofReal a) (rung2Aggregate a p K M) Δ ≤ ENNReal.ofReal (a * Δ) := by
      refine rateFun_le fun s hs0 hsa_e _ ↦ ?_
      have hsa : s < a := (ENNReal.ofReal_lt_ofReal_iff ha).mp hsa_e
      refine ENNReal.ofReal_le_ofReal ?_
      linarith [ENNReal.toReal_nonneg (a := rung2Aggregate a p K M s),
        mul_le_mul_of_nonneg_right hsa.le hΔ.le]
    exact (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne
  rw [div_le_iff₀ hden_pos]
  -- Bound `rateFun` above by `ENNReal.ofReal (R * (1/2 * s_* * Δ))` for each branch of `min`.
  set R : ℝ := max 4 ((2 * (p - 1) / p) * (4 / p) ^ (1 / (p - 1)))
  have hR4 : 4 ≤ R := le_max_left _ _
  have hRp : (2 * (p - 1) / p) * (4 / p) ^ (1 / (p - 1)) ≤ R := le_max_right _ _
  have hR_nn : 0 ≤ R := by linarith
  have hrate_le : rateFun (ENNReal.ofReal a) (rung2Aggregate a p K M) Δ ≤
      ENNReal.ofReal (R * (1 / 2 * rung2Tilt a p K M Δ * Δ)) := by
    -- We check the 3 branches of `s_* = min (t1, t2, t3)`.
    set t1 : ℝ := (Δ / (4 * rung2Cp p * M)) ^ (1 / (p - 1))
    set t2 : ℝ := a ^ 2 * Δ / (8 * K)
    set t3 : ℝ := a / 2
    have hs_eq : rung2Tilt a p K M Δ = min t1 (min t2 t3) := rung2Tilt_eq_of_pos hK hM
    refine rateFun_le fun s hs0 hsa_e _ ↦ ?_
    have hsa : s < a := (ENNReal.ofReal_lt_ofReal_iff ha).mp hsa_e
    have has : 0 < a - s := sub_pos.mpr hsa
    have hΨ_tr : (rung2Aggregate a p K M s).toReal =
        rung2Cp p * M * s ^ p + K * s ^ 2 / (a * (a - s)) := by
      rw [rung2Aggregate_def, ENNReal.toReal_ofReal]
      exact add_nonneg (mul_nonneg (mul_nonneg hcp.le hM.le) (Real.rpow_nonneg hs0 p))
        (div_nonneg (mul_nonneg hK.le (sq_nonneg s)) (mul_pos ha has).le)
    rw [hΨ_tr]
    refine ENNReal.ofReal_le_ofReal ?_
    -- Split by which branch achieves `min t1 (min t2 t3)`.
    rcases le_total t1 (min t2 t3) with h1 | h23
    · have hs_val : rung2Tilt a p K M Δ = t1 := by rw [hs_eq, min_eq_left h1]
      rw [hs_val]
      -- Drop the crash term `K s^2 / (a (a - s)) ≥ 0`; maximize `s Δ - c_p M s^p` over `s ≥ 0`.
      have hdrop : s * Δ - (rung2Cp p * M * s ^ p + K * s ^ 2 / (a * (a - s))) ≤
          s * Δ - rung2Cp p * M * s ^ p := by
        have : 0 ≤ K * s ^ 2 / (a * (a - s)) :=
          div_nonneg (mul_nonneg hK.le (sq_nonneg s)) (mul_pos ha has).le
        linarith
      -- Young's inequality bounds `s Δ - c_p M s^p`.
      set q : ℝ := p / (p - 1)
      have hq1 : 1 < q := (one_lt_div hp1_pos).mpr (by linarith)
      have hpq : p.HolderConjugate q := by
        refine Real.holderConjugate_iff.mpr ⟨hp1, ?_⟩
        dsimp [q]; field_simp [hp1_pos.ne', (by linarith : p ≠ 0)]; ring
      have hA_nn : 0 ≤ (p * rung2Cp p * M) ^ (1 / p) * s := by positivity
      have hB_nn : 0 ≤ Δ / (p * rung2Cp p * M) ^ (1 / p) := by positivity
      have hyoung := Real.young_inequality_of_nonneg hA_nn hB_nn hpq
      have hLHS_eq : ((p * rung2Cp p * M) ^ (1 / p) * s) * (Δ / (p * rung2Cp p * M) ^ (1 / p)) =
          s * Δ := by
        have hpos : 0 < (p * rung2Cp p * M) ^ (1 / p) := Real.rpow_pos_of_pos (by positivity) _
        field_simp [hpos.ne']
      have hA_pow : ((p * rung2Cp p * M) ^ (1 / p) * s) ^ p / p = rung2Cp p * M * s ^ p := by
        rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) hs0,
          ← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : p ≠ 0), Real.rpow_one]
        field_simp [(by linarith : p ≠ 0)]
      have hB_pow : (Δ / (p * rung2Cp p * M) ^ (1 / p)) ^ q / q =
          (p - 1) / p * (4 / p) ^ (1 / (p - 1)) * (t1 * Δ) := by
        have hp_pos : 0 < p := by linarith
        have hcM_pos : 0 < rung2Cp p * M := mul_pos hcp hM
        have hinv_q : 1 / q = (p - 1) / p := by dsimp [q]; field_simp [hp_pos.ne', hp1_pos.ne']
        rw [div_eq_mul_one_div _ q, hinv_q]
        rw [Real.div_rpow hΔ.le (Real.rpow_nonneg (by positivity) _),
          ← Real.rpow_mul (by positivity)]
        have hqp : 1 / p * q = 1 / (p - 1) := by dsimp [q]; field_simp [hp_pos.ne', hp1_pos.ne']
        have hq_split : q = 1 / (p - 1) + 1 := by dsimp [q]; field_simp [hp1_pos.ne']; ring
        rw [hqp, hq_split, Real.rpow_add hΔ, Real.rpow_one]
        have hbase : Δ ^ (1 / (p - 1)) / (p * rung2Cp p * M) ^ (1 / (p - 1)) =
            (4 / p) ^ (1 / (p - 1)) * t1 := by
          dsimp [t1]
          rw [← Real.div_rpow hΔ.le (by positivity),
            ← Real.mul_rpow (by positivity) (div_nonneg hΔ.le (by positivity))]
          congr 1; field_simp [hp_pos.ne', hcM_pos.ne']
        calc
          Δ ^ (1 / (p - 1)) * Δ / (p * rung2Cp p * M) ^ (1 / (p - 1)) * ((p - 1) / p)
              = (p - 1) / p * (Δ ^ (1 / (p - 1)) / (p * rung2Cp p * M) ^ (1 / (p - 1))) * Δ := by
                ring
          _ = (p - 1) / p * ((4 / p) ^ (1 / (p - 1)) * t1) * Δ := by rw [hbase]
          _ = (p - 1) / p * (4 / p) ^ (1 / (p - 1)) * (t1 * Δ) := by ring
      rw [hLHS_eq, hA_pow, hB_pow] at hyoung
      have hrhs_eq : (p - 1) / p * (4 / p) ^ (1 / (p - 1)) * (t1 * Δ) =
          (2 * (p - 1) / p * (4 / p) ^ (1 / (p - 1))) * (1 / 2 * t1 * Δ) := by ring
      have hbound1 : s * Δ - rung2Cp p * M * s ^ p ≤
          (2 * (p - 1) / p * (4 / p) ^ (1 / (p - 1))) * (1 / 2 * t1 * Δ) := by
        linarith
      calc
        s * Δ - (rung2Cp p * M * s ^ p + K * s ^ 2 / (a * (a - s)))
            ≤ s * Δ - rung2Cp p * M * s ^ p := hdrop
        _ ≤ (2 * (p - 1) / p * (4 / p) ^ (1 / (p - 1))) * (1 / 2 * t1 * Δ) := hbound1
        _ ≤ R * (1 / 2 * t1 * Δ) :=
              mul_le_mul_of_nonneg_right hRp (mul_nonneg (mul_nonneg (by positivity)
                (Real.rpow_nonneg (div_nonneg hΔ.le (by positivity)) _)) hΔ.le)
    · rcases le_total t2 t3 with h2 | h3
      · have hs_val : rung2Tilt a p K M Δ = t2 := by rw [hs_eq, min_eq_right h23, min_eq_left h2]
        rw [hs_val]
        -- Drop the moment term and use `K s^2 / (a (a - s)) ≥ K s^2 / a^2`.
        have hquad : s * Δ - (rung2Cp p * M * s ^ p + K * s ^ 2 / (a * (a - s))) ≤
            a ^ 2 * Δ ^ 2 / (4 * K) := by
          have h1 : 0 ≤ rung2Cp p * M * s ^ p := by positivity
          have h2' : K * s ^ 2 / a ^ 2 ≤ K * s ^ 2 / (a * (a - s)) := by
            have : a * (a - s) ≤ a ^ 2 := by nlinarith
            exact div_le_div_of_nonneg_left (mul_nonneg hK.le (sq_nonneg s)) (mul_pos ha has) this
          have hsq : 0 ≤ K / a ^ 2 * (s - a ^ 2 * Δ / (2 * K)) ^ 2 := by positivity
          have hid : a ^ 2 * Δ ^ 2 / (4 * K) - (s * Δ - K * s ^ 2 / a ^ 2) =
              K / a ^ 2 * (s - a ^ 2 * Δ / (2 * K)) ^ 2 := by
            field_simp [ha.ne', hK.ne']; ring
          linarith
        have heq4 : a ^ 2 * Δ ^ 2 / (4 * K) = 4 * (1 / 2 * t2 * Δ) := by
          dsimp [t2]; field_simp [hK.ne']; ring
        rw [heq4] at hquad
        exact hquad.trans (mul_le_mul_of_nonneg_right hR4 (by dsimp [t2]; positivity))
      · have hs_val : rung2Tilt a p K M Δ = t3 := by rw [hs_eq, min_eq_right h23, min_eq_right h3]
        rw [hs_val]
        have h1 : 0 ≤ rung2Cp p * M * s ^ p + K * s ^ 2 / (a * (a - s)) :=
          add_nonneg (by positivity)
            (div_nonneg (mul_nonneg hK.le (sq_nonneg s)) (mul_pos ha has).le)
        have h2' : s * Δ ≤ a * Δ := mul_le_mul_of_nonneg_right hsa.le hΔ.le
        have h4 : a * Δ = 4 * (1 / 2 * t3 * Δ) := by dsimp [t3]; ring
        calc
          s * Δ - (rung2Cp p * M * s ^ p + K * s ^ 2 / (a * (a - s)))
              ≤ a * Δ := by linarith
          _ = 4 * (1 / 2 * t3 * Δ) := h4
          _ ≤ R * (1 / 2 * t3 * Δ) := mul_le_mul_of_nonneg_right hR4 (by dsimp [t3]; positivity)
  have htr := (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mpr hrate_le
  rwa [ENNReal.toReal_ofReal (mul_nonneg hR_nn hden_pos.le)] at htr

/-- **Moment-limited regime** (`rem:rung2-regimes`): when the first entry of `s_*` is smallest,
i.e. `M > 0`, `K > 0`, and `(Δ / (4 c_p M))^{1 / (p - 1)} ≤ min (a^2 Δ / (8 K)) (a / 2)`,
with `q = p / (p - 1)`, the explicit rung-2 bound simplifies to
`exp(-Δ^q / (2 (4 c_p M)^{q - 1}))`. -/
theorem rung2_moment_limited_bound {a p K M Δ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hK : 0 < K) (hM : 0 < M) (hΔ : 0 ≤ Δ)
    (hreg : (Δ / (4 * rung2Cp p * M)) ^ (1 / (p - 1)) ≤ min (a ^ 2 * Δ / (8 * K)) (a / 2)) :
    1 / 2 * rung2Tilt a p K M Δ * Δ =
      Δ ^ (p / (p - 1)) / (2 * (4 * rung2Cp p * M) ^ (p / (p - 1) - 1)) := by
  have hcp : 0 < rung2Cp p := rung2Cp_pos hp1 hp2
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  rw [rung2Tilt_eq_of_pos hK hM, min_eq_left hreg]
  have hq_sub : p / (p - 1) - 1 = 1 / (p - 1) := by field_simp [hp1_pos.ne']; ring
  have hq_eq : p / (p - 1) = 1 / (p - 1) + 1 := by field_simp [hp1_pos.ne']; ring
  rw [hq_sub, Real.div_rpow hΔ (by positivity)]
  rcases eq_or_lt_of_le hΔ with rfl | hΔ_pos
  · simp [Real.zero_rpow (div_pos (by linarith : 0 < p) hp1_pos).ne']
  · rw [hq_eq, Real.rpow_add hΔ_pos, Real.rpow_one]
    ring

/-- **Moment-limited specialization at `p = 2`** (`rem:rung2-regimes`):
`Δ^2 / (2 * (4 * c_2 * M)^1) = Δ^2 / (4 * M)`. -/
theorem rung2_moment_limited_bound_two {a K M Δ : ℝ} (hK : 0 < K) (hM : 0 < M)
    (hΔ : 0 ≤ Δ) (hreg : Δ / (2 * M) ≤ min (a ^ 2 * Δ / (8 * K)) (a / 2)) :
    1 / 2 * rung2Tilt a 2 K M Δ * Δ = Δ ^ 2 / (4 * M) := by
  have hreg' : (Δ / (4 * rung2Cp 2 * M)) ^ (1 / ((2 : ℝ) - 1)) ≤
      min (a ^ 2 * Δ / (8 * K)) (a / 2) := by
    rw [rung2Cp_two, show 4 * (1 / 2 : ℝ) * M = 2 * M by ring,
      show (1 : ℝ) / (2 - 1) = 1 by norm_num, Real.rpow_one]
    exact hreg
  have h := rung2_moment_limited_bound (by norm_num) le_rfl hK hM hΔ hreg'
  rw [h, rung2Cp_two]
  norm_num
  ring

end Rung2

end Papers.arxiv_2609_27766
