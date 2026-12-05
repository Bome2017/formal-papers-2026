module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. D. Johnson, R. N. Mohapatra, Shankhadeep
   Mondal, "Inequalities for Pairs of Measure Spaces and Applications", arXiv:2603.06241,
   https://arxiv.org/abs/2603.06241. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Counterexamples for Statement Clarifications in `arxiv-2603.06241`

Formal counterexamples under standard Lean axioms for statement and proof-step clarifications
in P. D. Johnson, R. N. Mohapatra, and Shankhadeep Mondal, *Inequalities for Pairs of Measure
Spaces and Applications* (`new_main.tex`). Each construction uses
standard Mathlib measure spaces (`Measure.count` on `Fin 1` / `Fin 2` and
`volume.restrict (Set.Icc 0 1)`) and real functions satisfying every standing and local hypothesis
of the corresponding result.

## Main declarations

* `Papers.arxiv_2603_06241.erratum_stability_quad_equality_counterexample`: quadratic-bound
  equality holds without `μ`-a.e. constancy of `δ` when `f(t) = t ^ 2`.
* `Papers.arxiv_2603_06241.erratum_concave_conv_strict_vacuity`,
  `Papers.arxiv_2603_06241.erratum_concave_zero_boundary_counterexample`: mutual vacuity of
  simultaneous convexity and strict concavity on `(0, ∞)`, and failure of the reversed inequality
  when `f` is convex on `[0, ∞)` and concave on `(0, ∞)` while `δ` takes the boundary value
  `0 ∈ [0, ∞)`.
* `Papers.arxiv_2603_06241.erratum_powermean_unnormalized_counterexample`,
  `Papers.arxiv_2603_06241.erratum_powermean_zero_strictness_counterexample`: failure of the
  unnormalized power-mean inequality without the `(c * s)⁻¹` factor, and failure of `μ`-a.e.
  strictness even under `(c * s)⁻¹` normalization when `δ` vanishes on a set of positive
  `μ`-measure.
* `Papers.arxiv_2603_06241.erratum_entropy_proof_identity_counterexample`: difference between the
  product integral defining `H(δ)` and the single integral in the proof identity when `δ(v)`
  appears inside the product integrand.
* `Papers.arxiv_2603_06241.erratum_erasure_prop_counterexample`: failure of the restricted
  erasure bound when evaluated at the un-erased `δ` with `c_{E₀} = τ(E₀)`.
* `Papers.arxiv_2603_06241.erratum_geometric_missing_inv_c_counterexample`: failure of the
  exponential geometric-mean inequality without the `c⁻¹` factor in the exponent.
* `Papers.arxiv_2603_06241.erratum_lebesgue_missing_integrability_counterexample`: failure of
  `L¹` integrability of `φ(δ) * δ` (hypothesis `(vi)`) on `[0, 1]` under the stated hypotheses
  of the Lebesgue interval specialization.

## Source correspondence

Corresponds to `new_main.tex`:
* `\label{thm:stability-proof}` (L249):
  `Papers.arxiv_2603_06241.erratum_stability_quad_equality_counterexample`.
* `\label{prop:concave-proof}` (L285–292):
  `Papers.arxiv_2603_06241.erratum_concave_conv_strict_vacuity`,
  `Papers.arxiv_2603_06241.erratum_concave_zero_boundary_counterexample`.
* `\label{cor:powermean-proof}` (L364–377):
  `Papers.arxiv_2603_06241.erratum_powermean_unnormalized_counterexample`,
  `Papers.arxiv_2603_06241.erratum_powermean_zero_strictness_counterexample`.
* `\label{cor:entropy-proof}` (proof L420–424):
  `Papers.arxiv_2603_06241.erratum_entropy_proof_identity_counterexample`.
* `\label{prop:erasure-proof}` (L493–515):
  `Papers.arxiv_2603_06241.erratum_erasure_prop_counterexample`.
* `\label{cor:geometric}` (L609):
  `Papers.arxiv_2603_06241.erratum_geometric_missing_inv_c_counterexample`.
* `\label{cor:Lebesgue}` (L665–675):
  `Papers.arxiv_2603_06241.erratum_lebesgue_missing_integrability_counterexample`.

## Formalization notes

1. In `\label{thm:stability-proof}` (L249), "equality holds" applies to the baseline inequality
   `(*)` rather than the displayed quadratic bound, which holds as an equality for `f(t) = t ^ 2`
   with `α = 2` even when `δ` is nonconstant.
2. In `\label{prop:concave-proof}` (L285–292), inheriting convexity of `f` from Theorem `\ref{t3}`
   alongside strict concavity on `(0, ∞)` is jointly vacuous, and assuming concavity only on
   `(0, ∞)` (even together with convexity on `I = [0, ∞)`) does not yield the reversed inequality
   when `δ` attains the boundary value `0 ∈ I` on a set of positive `μ`-measure.
3. In `\label{cor:powermean-proof}` (L364–377), omitting the normalization `(c * s)⁻¹` can break
   the inequality when `c * s ≠ 1`, and even with `(c * s)⁻¹` normalization, `ρ`-a.e. constancy
   need not imply `μ`-a.e. constancy when `δ` vanishes on a set of positive `μ`-measure.
4. In `\label{cor:entropy-proof}` (L420–424), integrating `δ(v) log (δ(v) / δbar) M(v, e) wt(e)`
   over `V × E` produces an extra factor of `δ(v)` relative to `∫_V δ(v) log (δ(v) / δbar) dμ`.
5. In `\label{prop:erasure-proof}` (L493–515), keeping the un-erased `δ` inside the integral over
   `V × E₀` and setting `c_{E₀} = τ(E₀)` need not satisfy the lower bound.
6. In `\label{cor:geometric}` (L609), the normalization factor `c⁻¹` is needed inside the
   exponential.
7. In `\label{cor:Lebesgue}` (L665–675), integrability of `φ(δ) * δ` on `[a, b]` (corresponding to
   hypothesis `(vi)`) is not implied by the stated hypotheses alone.
-/

@[expose] public section

namespace Papers.arxiv_2603_06241

open Filter MeasureTheory Real Set
open scoped ENNReal

section Helpers

private lemma count_fin_pos_lt_top (n : ℕ) [NeZero n] :
    0 < (Measure.count : Measure (Fin n)) Set.univ ∧
      (Measure.count : Measure (Fin n)) Set.univ < ⊤ := by
  rw [Measure.count_univ]
  have hpos : (0 : ℕ∞) < (Nat.card (Fin n) : ℕ∞) := by
    simp [Nat.pos_of_ne_zero (NeZero.ne n)]
  refine ⟨by simpa using hpos, ?_⟩
  simp

private lemma integral_count_prod_fin {m n : ℕ} (g : Fin m × Fin n → ℝ) :
    ∫ p, g p ∂((Measure.count : Measure (Fin m)).prod (Measure.count : Measure (Fin n))) =
      ∑ v : Fin m, ∑ e : Fin n, g (v, e) := by
  rw [integral_prod g Integrable.of_finite]
  simp only [integral_count]

private lemma integrable_count_fin {n : ℕ} (g : Fin n → ℝ) :
    Integrable g (Measure.count : Measure (Fin n)) :=
  Integrable.of_finite

private lemma integrable_count_prod_fin {m n : ℕ} (g : Fin m × Fin n → ℝ) :
    Integrable g ((Measure.count : Measure (Fin m)).prod (Measure.count : Measure (Fin n))) :=
  Integrable.of_finite

private lemma measurable_uncurry_fin {m n : ℕ} (M : Fin m → Fin n → ℝ) :
    Measurable (Function.uncurry M) :=
  Measurable.of_discrete

private lemma measurable_fin {n : ℕ} (f : Fin n → ℝ) : Measurable f :=
  Measurable.of_discrete

private lemma not_ae_eq_const_count_fin2 {δ : Fin 2 → ℝ} (hne : δ 0 ≠ δ 1) :
    ¬ ∃ k : ℝ, δ =ᵐ[(Measure.count : Measure (Fin 2))] Function.const (Fin 2) k := by
  rintro ⟨k, hk⟩
  have h0 : (Measure.count : Measure (Fin 2)) {v | δ v ≠ k} = 0 := ae_iff.mp hk
  have h_eq : ∀ v : Fin 2, δ v = k := fun v ↦ by
    by_contra hv
    have hmem : v ∈ {w | δ w ≠ k} := hv
    have h1 : (1 : ℝ≥0∞) ≤ (Measure.count : Measure (Fin 2)) {v} := by simp
    have hle : (Measure.count : Measure (Fin 2)) {v} ≤ 0 := by
      simpa [h0] using
        measure_mono (μ := (Measure.count : Measure (Fin 2))) (Set.singleton_subset_iff.mpr hmem)
    exact one_ne_zero (le_antisymm (h1.trans hle) bot_le)
  exact hne ((h_eq 0).trans (h_eq 1).symm)

end Helpers

/-! ### 1. Quadratic Stability Equality Condition (`\label{thm:stability-proof}`, L249) -/

/-- Counterexample for the equality characterization on L249 of `\label{thm:stability-proof}`:
all hypotheses (i)–(vi) and (a)–(c) hold for `f(t) = t ^ 2`, `α = 2`,
`M i _ = if i = 0 then 1 else 3`, and equality holds in the quadratic lower bound (`10 = 10`),
yet `δ` is not `μ`-a.e. constant (`δ 0 = 1 ≠ 3 = δ 1`), while strict inequality holds in `(*)`
(`8 < 10`). -/
theorem erratum_stability_quad_equality_counterexample :
    let μ : Measure (Fin 2) := Measure.count
    let τ : Measure (Fin 1) := Measure.count
    let M : Fin 2 → Fin 1 → ℝ := fun i _ ↦ if i = 0 then 1 else 3
    let wt : Fin 1 → ℝ := fun _ ↦ 1
    let I : Set ℝ := Set.Ioi 0
    let φ : ℝ → ℝ := fun t ↦ t
    let f : ℝ → ℝ := fun t ↦ t * φ t
    let c : ℝ := 4
    let m : ℝ := 1 / 2
    let M₀ : ℝ := 4
    let α : ℝ := 2
    let s : ℝ := ∫ e, wt e ∂τ
    let δ : Fin 2 → ℝ := fun v ↦ ∫ e, M v e * wt e ∂τ
    let δbar : ℝ := (μ.real Set.univ)⁻¹ * ∫ v, δ v ∂μ
    Measurable (Function.uncurry M) ∧ Measurable wt ∧
      Convex ℝ I ∧ StrictConvexOn ℝ I f ∧
      (0 < μ Set.univ ∧ μ Set.univ < ⊤) ∧
      (Integrable wt τ ∧ 0 < s) ∧
      Integrable (fun p : Fin 2 × Fin 1 ↦ |M p.1 p.2| * |wt p.2|) (μ.prod τ) ∧
      (∀ᵐ e ∂τ, Integrable (fun v ↦ M v e) μ ∧ ∫ v, M v e ∂μ = c) ∧
      (∀ᵐ v ∂μ, Integrable (fun e ↦ M v e * wt e) τ ∧ δ v ∈ I) ∧
      Integrable (fun p : Fin 2 × Fin 1 ↦ |φ (δ p.1)| * |M p.1 p.2| * |wt p.2|) (μ.prod τ) ∧
      ContDiffOn ℝ 2 f (Set.Ioi 0) ∧
      (0 < m ∧ m < M₀ ∧ ∀ᵐ v ∂μ, m ≤ δ v ∧ δ v ≤ M₀) ∧
      (0 < α ∧ ∀ t ∈ Set.Icc m M₀, α ≤ deriv (deriv f) t) ∧
      s⁻¹ * ∫ p, φ (δ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) =
        c * φ δbar + (α / (2 * s)) * ∫ v, (δ v - δbar) ^ 2 ∂μ ∧
      δ 0 ≠ δ 1 ∧ ¬ (δ =ᵐ[μ] Function.const (Fin 2) δbar) ∧
      c * φ δbar < s⁻¹ * ∫ p, φ (δ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) := by
  intro μ τ M wt I φ f c m M₀ α s δ δbar
  have hf_eq : f = fun t : ℝ ↦ t ^ (2 : ℕ) := by
    ext t
    simp [f, φ, sq]
  have hstrict : StrictConvexOn ℝ I f := by
    rw [hf_eq]
    exact (strictConvexOn_pow (n := 2) le_rfl).subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  have hcd : ContDiffOn ℝ 2 f (Set.Ioi 0) := by
    rw [hf_eq]
    exact (contDiff_id.pow 2).contDiffOn
  have hd2 : ∀ t : ℝ, deriv (deriv f) t = 2 := by
    intro t
    have hd1 : deriv f = fun x : ℝ ↦ 2 * x := by
      ext x
      have h := ((hasDerivAt_id x).mul (hasDerivAt_id x)).deriv
      simp [f, φ, two_mul] at h ⊢
    rw [hd1]
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    exact h2.deriv
  have hs_val : s = 1 := by simp [s, τ, wt]
  have hδ0 : δ 0 = 1 := by simp [δ, τ, M, wt]
  have hδ1 : δ 1 = 3 := by simp [δ, τ, M, wt]
  have hδbar : δbar = 2 := by
    simp only [δbar, μ, Measure.count_real_univ, Nat.card_fin, Nat.cast_ofNat, integral_count,
      Fin.sum_univ_two, hδ0, hδ1]
    norm_num
  have h_prod_val : ∫ p, φ (δ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) = 10 := by
    rw [integral_count_prod_fin]
    simp [Fin.sum_univ_two, φ, M, wt, hδ0, hδ1]
    norm_num
  have h_var_val : ∫ v, (δ v - δbar) ^ 2 ∂μ = 2 := by
    simp only [μ, integral_count, Fin.sum_univ_two, hδ0, hδ1, hδbar]
    norm_num
  refine ⟨measurable_uncurry_fin M, measurable_fin wt, convex_Ioi 0, hstrict,
    count_fin_pos_lt_top 2, ⟨integrable_count_fin wt, by linarith⟩,
    integrable_count_prod_fin _, ?_, ?_, integrable_count_prod_fin _, hcd,
    ⟨by norm_num [m], by norm_num [m, M₀], ?_⟩, ⟨by norm_num [α], fun t _ ↦ by simp [hd2 t, α]⟩,
    ?_, ?_, ?_, ?_⟩
  · refine Eventually.of_forall fun _ ↦ ⟨integrable_count_fin _, ?_⟩
    simp [μ, M, Fin.sum_univ_two, c]
    norm_num
  · refine Eventually.of_forall fun v ↦ ⟨integrable_count_fin _, ?_⟩
    fin_cases v <;> simp [I, hδ0, hδ1]
  · refine Eventually.of_forall fun v ↦ ?_
    fin_cases v <;> simp [m, M₀, hδ0, hδ1] <;> norm_num
  · rw [hs_val, h_prod_val, h_var_val, hδbar]
    norm_num [c, φ, α]
  · rw [hδ0, hδ1]
    norm_num
  · intro hae
    exact not_ae_eq_const_count_fin2 (by rw [hδ0, hδ1]; norm_num) ⟨δbar, hae⟩
  · rw [hs_val, h_prod_val, hδbar]
    norm_num [c, φ]

/-! ### 2. Concave Reversal (`\label{prop:concave-proof}`, L285–292) -/

/-- No real function `f : ℝ → ℝ` can be simultaneously convex and strictly concave on `(0, ∞)`. -/
theorem erratum_concave_conv_strict_vacuity (f : ℝ → ℝ) :
    ¬ (ConvexOn ℝ (Set.Ioi (0 : ℝ)) f ∧ StrictConcaveOn ℝ (Set.Ioi (0 : ℝ)) f) := by
  rintro ⟨hconv, hconc⟩
  have hle := hconv.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (3 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hlt := hconc.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (3 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (by norm_num : (1 : ℝ) ≠ 3) (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  linarith

/-- Counterexample for `\label{prop:concave-proof}` when concavity of `f(t) = t * φ(t)` is assumed
only on `(0, ∞)` while `δ(v)` takes the boundary value `0 ∈ [0, ∞)`: all hypotheses `(i)`–`(vi)`
and `ConvexOn ℝ I f` from Theorem `\ref{t3}` as well as `ConcaveOn ℝ (Set.Ioi 0) f` hold, yet
`c * φ δbar = -2 < -1 = s⁻¹ * ∫ φ(δ) * M * wt`. -/
theorem erratum_concave_zero_boundary_counterexample :
    let μ : Measure (Fin 2) := Measure.count
    let τ : Measure (Fin 1) := Measure.count
    let M : Fin 2 → Fin 1 → ℝ := fun i _ ↦ if i = 0 then 0 else 2
    let wt : Fin 1 → ℝ := fun _ ↦ 1
    let I : Set ℝ := Set.Ici 0
    let φ : ℝ → ℝ := fun t ↦ if t = 0 then 0 else -t⁻¹
    let f : ℝ → ℝ := fun t ↦ t * φ t
    let c : ℝ := 2
    let s : ℝ := ∫ e, wt e ∂τ
    let δ : Fin 2 → ℝ := fun v ↦ ∫ e, M v e * wt e ∂τ
    let δbar : ℝ := (μ.real Set.univ)⁻¹ * ∫ v, δ v ∂μ
    Measurable (Function.uncurry M) ∧ Measurable wt ∧
      Convex ℝ I ∧ ConvexOn ℝ I f ∧ ConcaveOn ℝ (Set.Ioi 0) f ∧
      (0 < μ Set.univ ∧ μ Set.univ < ⊤) ∧
      (Integrable wt τ ∧ 0 < s) ∧
      Integrable (fun p : Fin 2 × Fin 1 ↦ |M p.1 p.2| * |wt p.2|) (μ.prod τ) ∧
      (∀ᵐ e ∂τ, Integrable (fun v ↦ M v e) μ ∧ ∫ v, M v e ∂μ = c) ∧
      (∀ᵐ v ∂μ, Integrable (fun e ↦ M v e * wt e) τ ∧ δ v ∈ I) ∧
      Integrable (fun p : Fin 2 × Fin 1 ↦ |φ (δ p.1)| * |M p.1 p.2| * |wt p.2|) (μ.prod τ) ∧
      δ 0 = 0 ∧ δ 1 = 2 ∧ δbar = 1 ∧
      s⁻¹ * ∫ p, φ (δ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) = -1 ∧
      c * φ δbar = -2 ∧
      c * φ δbar < s⁻¹ * ∫ p, φ (δ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) := by
  intro μ τ M wt I φ f c s δ δbar
  have hf_zero : f 0 = 0 := by simp [f]
  have hf_ne : ∀ {t : ℝ}, t ≠ 0 → f t = -1 := fun ht ↦ by
    simp [f, φ, ht, mul_neg]
  have hf_ge : ∀ t : ℝ, -1 ≤ f t := fun t ↦ by
    by_cases ht : t = 0
    · simp [ht, hf_zero]
    · simp [hf_ne ht]
  have hconv : ConvexOn ℝ I f := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx0 : 0 ≤ x := hx
    have hy0 : 0 ≤ y := hy
    simp only [smul_eq_mul]
    by_cases hsum : a * x + b * y = 0
    · have hax_nn : 0 ≤ a * x := mul_nonneg ha hx0
      have hby_nn : 0 ≤ b * y := mul_nonneg hb hy0
      have hax : a * x = 0 := by linarith
      have hby : b * y = 0 := by linarith
      have hafx : a * f x = 0 := by
        rcases mul_eq_zero.mp hax with ha0 | hx_eq
        · simp [ha0]
        · simp [hx_eq, hf_zero]
      have hbfy : b * f y = 0 := by
        rcases mul_eq_zero.mp hby with hb0 | hy_eq
        · simp [hb0]
        · simp [hy_eq, hf_zero]
      rw [hsum, hf_zero, hafx, hbfy, add_zero]
    · have hfx := mul_le_mul_of_nonneg_left (hf_ge x) ha
      have hfy := mul_le_mul_of_nonneg_left (hf_ge y) hb
      rw [hf_ne hsum]
      linarith
  have hconc : ConcaveOn ℝ (Set.Ioi 0) f := by
    refine (concaveOn_const (-1 : ℝ) (convex_Ioi (0 : ℝ))).congr fun t ht ↦ ?_
    exact (hf_ne (ne_of_gt ht)).symm
  have hs_val : s = 1 := by simp [s, τ, wt]
  have hδ0 : δ 0 = 0 := by simp [δ, τ, M, wt]
  have hδ1 : δ 1 = 2 := by simp [δ, τ, M, wt]
  have hδbar : δbar = 1 := by
    simp only [δbar, μ, Measure.count_real_univ, Nat.card_fin, Nat.cast_ofNat, integral_count,
      Fin.sum_univ_two, hδ0, hδ1]
    norm_num
  have h_prod_val : ∫ p, φ (δ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) = -1 := by
    rw [integral_count_prod_fin]
    simp [Fin.sum_univ_two, φ, M, wt, hδ1]
  refine ⟨measurable_uncurry_fin M, measurable_fin wt, convex_Ici 0, hconv, hconc,
    count_fin_pos_lt_top 2, ⟨integrable_count_fin wt, by linarith⟩,
    integrable_count_prod_fin _, ?_, ?_, integrable_count_prod_fin _, hδ0, hδ1, hδbar, ?_, ?_, ?_⟩
  · refine Eventually.of_forall fun _ ↦ ⟨integrable_count_fin _, ?_⟩
    simp [μ, M, Fin.sum_univ_two, c]
  · refine Eventually.of_forall fun v ↦ ⟨integrable_count_fin _, ?_⟩
    fin_cases v <;> simp [I, hδ0, hδ1]
  · rw [hs_val, h_prod_val]
    norm_num
  · rw [hδbar]
    norm_num [c, φ]
  · rw [hs_val, h_prod_val, hδbar]
    norm_num [c, φ]

/-! ### 3. Power-Mean Proposition (`\label{cor:powermean-proof}`, L364–377) -/

/-- Counterexample for `\label{cor:powermean-proof}` showing that the unnormalized inequality fails
when `c * s ≠ 1`: with `V = Fin 1`, `E = Fin 1`, `M _ _ = 3` (`c = 3`), `wt _ = 1` (`s = 1`),
`p = 2 > q = 1`, all hypotheses `(i)`–`(vi)` hold, yet
`(s⁻¹ * ∫ δ^2 * M * wt)^(1/2) = √27 < 9 = (s⁻¹ * ∫ δ^1 * M * wt)^(1/1)`. -/
theorem erratum_powermean_unnormalized_counterexample :
    let μ : Measure (Fin 1) := Measure.count
    let τ : Measure (Fin 1) := Measure.count
    let M : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 3
    let wt : Fin 1 → ℝ := fun _ ↦ 1
    let I : Set ℝ := Set.Ioi 0
    let φ : ℝ → ℝ := fun _ ↦ 1
    let f : ℝ → ℝ := fun t ↦ t * φ t
    let c : ℝ := 3
    let p : ℝ := 2
    let q : ℝ := 1
    let s : ℝ := ∫ e, wt e ∂τ
    let δ : Fin 1 → ℝ := fun v ↦ ∫ e, M v e * wt e ∂τ
    (0 : ℝ) < q ∧ q < p ∧
      Measurable (Function.uncurry M) ∧ Measurable wt ∧
      Convex ℝ I ∧ ConvexOn ℝ I f ∧
      (0 < μ Set.univ ∧ μ Set.univ < ⊤) ∧
      (Integrable wt τ ∧ 0 < s) ∧
      Integrable (fun p₀ : Fin 1 × Fin 1 ↦ |M p₀.1 p₀.2| * |wt p₀.2|) (μ.prod τ) ∧
      (∀ᵐ e ∂τ, Integrable (fun v ↦ M v e) μ ∧ ∫ v, M v e ∂μ = c) ∧
      (∀ᵐ v ∂μ, Integrable (fun e ↦ M v e * wt e) τ ∧ δ v ∈ I) ∧
      Integrable (fun p₀ : Fin 1 × Fin 1 ↦ |φ (δ p₀.1)| * |M p₀.1 p₀.2| * |wt p₀.2|) (μ.prod τ) ∧
      (s⁻¹ * ∫ p₀, δ p₀.1 ^ p * M p₀.1 p₀.2 * wt p₀.2 ∂(μ.prod τ)) ^ (1 / p) <
        (s⁻¹ * ∫ p₀, δ p₀.1 ^ q * M p₀.1 p₀.2 * wt p₀.2 ∂(μ.prod τ)) ^ (1 / q) := by
  intro μ τ M wt I φ f c p q s δ
  have hf_conv : ConvexOn ℝ I f :=
    ⟨convex_Ioi 0, fun x _ y _ a b _ _ _ ↦ by simp [f, φ, smul_eq_mul]⟩
  have hs_val : s = 1 := by simp [s, τ, wt]
  have hδ0 : δ 0 = 3 := by simp [δ, τ, M, wt]
  have h_p : ∫ p₀, δ p₀.1 ^ p * M p₀.1 p₀.2 * wt p₀.2 ∂(μ.prod τ) = 27 := by
    rw [integral_count_prod_fin]
    simp only [Fin.sum_univ_one, hδ0]
    norm_num [p, M, wt]
  have h_q : ∫ p₀, δ p₀.1 ^ q * M p₀.1 p₀.2 * wt p₀.2 ∂(μ.prod τ) = 9 := by
    rw [integral_count_prod_fin]
    simp only [Fin.sum_univ_one, hδ0]
    norm_num [q, M, wt]
  refine ⟨by norm_num [q], by norm_num [q, p], measurable_uncurry_fin M, measurable_fin wt,
    convex_Ioi 0, hf_conv, count_fin_pos_lt_top 1, ⟨integrable_count_fin wt, by linarith⟩,
    integrable_count_prod_fin _, ?_, ?_, integrable_count_prod_fin _, ?_⟩
  · refine Eventually.of_forall fun _ ↦ ⟨integrable_count_fin _, ?_⟩
    simp [μ, M, c]
  · refine Eventually.of_forall fun v ↦ ⟨integrable_count_fin _, ?_⟩
    fin_cases v
    simp [I, hδ0]
  · rw [hs_val, h_p, h_q]
    have hlt : (27 : ℝ) ^ (1 / 2 : ℝ) < (81 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
    have h81 : (81 : ℝ) ^ (1 / 2 : ℝ) = 9 := by
      rw [show (81 : ℝ) = (9 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast]
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    simpa [p, q] using hlt.trans_eq h81

/-- Counterexample for strictness in `\label{cor:powermean-proof}` even after `(c * s)⁻¹`
normalization: on `V = Fin 2`, `E = Fin 1`, `M i _ = if i = 0 then 0 else 1` (`c = 1`),
`wt _ = 1` (`s = 1`), `δ 0 = 0 ≠ 1 = δ 1` is nonconstant on the positive-measure set `V`, yet
both normalized `p = 2` and `q = 1` power means equal `1`. -/
theorem erratum_powermean_zero_strictness_counterexample :
    let μ : Measure (Fin 2) := Measure.count
    let τ : Measure (Fin 1) := Measure.count
    let M : Fin 2 → Fin 1 → ℝ := fun i _ ↦ if i = 0 then 0 else 1
    let wt : Fin 1 → ℝ := fun _ ↦ 1
    let I : Set ℝ := Set.Ici 0
    let φ : ℝ → ℝ := fun _ ↦ 1
    let f : ℝ → ℝ := fun t ↦ t * φ t
    let c : ℝ := 1
    let p : ℝ := 2
    let q : ℝ := 1
    let s : ℝ := ∫ e, wt e ∂τ
    let δ : Fin 2 → ℝ := fun v ↦ ∫ e, M v e * wt e ∂τ
    (0 : ℝ) < q ∧ q < p ∧
      Measurable (Function.uncurry M) ∧ Measurable wt ∧
      Convex ℝ I ∧ ConvexOn ℝ I f ∧
      (0 < μ Set.univ ∧ μ Set.univ < ⊤) ∧
      (Integrable wt τ ∧ 0 < s) ∧
      Integrable (fun p₀ : Fin 2 × Fin 1 ↦ |M p₀.1 p₀.2| * |wt p₀.2|) (μ.prod τ) ∧
      (∀ᵐ e ∂τ, Integrable (fun v ↦ M v e) μ ∧ ∫ v, M v e ∂μ = c) ∧
      (∀ᵐ v ∂μ, Integrable (fun e ↦ M v e * wt e) τ ∧ δ v ∈ I) ∧
      Integrable (fun p₀ : Fin 2 × Fin 1 ↦ |φ (δ p₀.1)| * |M p₀.1 p₀.2| * |wt p₀.2|) (μ.prod τ) ∧
      δ 0 = 0 ∧ δ 1 = 1 ∧ (¬ ∃ k : ℝ, δ =ᵐ[μ] Function.const (Fin 2) k) ∧
      ((c * s)⁻¹ * ∫ p₀, δ p₀.1 ^ p * M p₀.1 p₀.2 * wt p₀.2 ∂(μ.prod τ)) ^ (1 / p) =
        ((c * s)⁻¹ * ∫ p₀, δ p₀.1 ^ q * M p₀.1 p₀.2 * wt p₀.2 ∂(μ.prod τ)) ^ (1 / q) := by
  intro μ τ M wt I φ f c p q s δ
  have hf_conv : ConvexOn ℝ I f :=
    ⟨convex_Ici 0, fun x _ y _ a b _ _ _ ↦ by simp [f, φ, smul_eq_mul]⟩
  have hs_val : s = 1 := by simp [s, τ, wt]
  have hδ0 : δ 0 = 0 := by simp [δ, τ, M, wt]
  have hδ1 : δ 1 = 1 := by simp [δ, τ, M, wt]
  have h_p : ∫ p₀, δ p₀.1 ^ p * M p₀.1 p₀.2 * wt p₀.2 ∂(μ.prod τ) = 1 := by
    rw [integral_count_prod_fin]
    simp [Fin.sum_univ_two, p, M, wt, hδ1]
  have h_q : ∫ p₀, δ p₀.1 ^ q * M p₀.1 p₀.2 * wt p₀.2 ∂(μ.prod τ) = 1 := by
    rw [integral_count_prod_fin]
    simp [Fin.sum_univ_two, q, M, wt, hδ1]
  refine ⟨by norm_num [q], by norm_num [q, p], measurable_uncurry_fin M, measurable_fin wt,
    convex_Ici 0, hf_conv, count_fin_pos_lt_top 2, ⟨integrable_count_fin wt, by linarith⟩,
    integrable_count_prod_fin _, ?_, ?_, integrable_count_prod_fin _, hδ0, hδ1, ?_, ?_⟩
  · refine Eventually.of_forall fun _ ↦ ⟨integrable_count_fin _, ?_⟩
    simp [μ, M, Fin.sum_univ_two, c]
  · refine Eventually.of_forall fun v ↦ ⟨integrable_count_fin _, ?_⟩
    fin_cases v <;> simp [I, hδ0, hδ1]
  · exact not_ae_eq_const_count_fin2 (by rw [hδ0, hδ1]; norm_num)
  · rw [hs_val, h_p, h_q]
    norm_num [c, p, q]

/-! ### 4. Entropy Proof Identity (`\label{cor:entropy-proof}`, L420–424) -/

/-- Counterexample for the proof identity on L420–424 of `\label{cor:entropy-proof}`: on
`V = Fin 2`, `E = Fin 1`, `M i _ = if i = 0 then 1 else 2`, `wt _ = 1` (`c = 3`, `s = 1`,
`δbar = 3 / 2`), all product-measure kernel Jensen hypotheses hold for
`φ(t) = Real.log (t / δbar)` and `δ > 0`, yet
`-(c * s)⁻¹ * ∫ δ * log (δ / δbar) * M * wt ≠ -(c * s)⁻¹ * ∫ δ * log (δ / δbar)`. -/
theorem erratum_entropy_proof_identity_counterexample :
    let μ : Measure (Fin 2) := Measure.count
    let τ : Measure (Fin 1) := Measure.count
    let M : Fin 2 → Fin 1 → ℝ := fun i _ ↦ if i = 0 then 1 else 2
    let wt : Fin 1 → ℝ := fun _ ↦ 1
    let I : Set ℝ := Set.Ioi 0
    let c : ℝ := 3
    let s : ℝ := ∫ e, wt e ∂τ
    let δ : Fin 2 → ℝ := fun v ↦ ∫ e, M v e * wt e ∂τ
    let δbar : ℝ := (μ.real Set.univ)⁻¹ * ∫ v, δ v ∂μ
    let φ : ℝ → ℝ := fun t ↦ Real.log (t / δbar)
    let f : ℝ → ℝ := fun t ↦ t * φ t
    Measurable (Function.uncurry M) ∧ Measurable wt ∧
      Convex ℝ I ∧ StrictConvexOn ℝ I f ∧
      (0 < μ Set.univ ∧ μ Set.univ < ⊤) ∧
      (Integrable wt τ ∧ 0 < s) ∧
      Integrable (fun p : Fin 2 × Fin 1 ↦ |M p.1 p.2| * |wt p.2|) (μ.prod τ) ∧
      (∀ᵐ e ∂τ, Integrable (fun v ↦ M v e) μ ∧ ∫ v, M v e ∂μ = c) ∧
      (∀ᵐ v ∂μ, Integrable (fun e ↦ M v e * wt e) τ ∧ δ v ∈ I ∧ 0 < δ v) ∧
      Integrable (fun p : Fin 2 × Fin 1 ↦ |φ (δ p.1)| * |M p.1 p.2| * |wt p.2|) (μ.prod τ) ∧
      c = 3 ∧ s = 1 ∧ δbar = 3 / 2 ∧
      -(c * s)⁻¹ * ∫ p, δ p.1 * Real.log (δ p.1 / δbar) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) ≠
        -(c * s)⁻¹ * ∫ v, δ v * Real.log (δ v / δbar) ∂μ := by
  intro μ τ M wt I c s δ δbar φ f
  have hs_val : s = 1 := by simp [s, τ, wt]
  have hδ0 : δ 0 = 1 := by simp [δ, τ, M, wt]
  have hδ1 : δ 1 = 2 := by simp [δ, τ, M, wt]
  have hδbar : δbar = 3 / 2 := by
    simp only [δbar, μ, Measure.count_real_univ, Nat.card_fin, Nat.cast_ofNat, integral_count,
      Fin.sum_univ_two, hδ0, hδ1]
    norm_num
  have hδbar_pos : 0 < δbar := by rw [hδbar]; norm_num
  have hstrict : StrictConvexOn ℝ I f := by
    have hsub : StrictConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ t * Real.log t) :=
      strictConvexOn_mul_log.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
    refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have h_lt := hsub.2 hx hy hxy ha hb hab
    have hx_pos : 0 < x := hx
    have hy_pos : 0 < y := hy
    have hcomb_pos : 0 < a * x + b * y := by positivity
    simp only [smul_eq_mul] at h_lt ⊢
    simp only [f, φ, Real.log_div hx_pos.ne' hδbar_pos.ne',
      Real.log_div hy_pos.ne' hδbar_pos.ne', Real.log_div hcomb_pos.ne' hδbar_pos.ne']
    linarith
  have h_lhs :
      ∫ p, δ p.1 * Real.log (δ p.1 / δbar) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) =
        Real.log (2 / 3) + 4 * Real.log (4 / 3) := by
    rw [integral_count_prod_fin]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, M, wt, hδ0, hδ1, hδbar]
    norm_num
    ring
  have h_rhs :
      ∫ v, δ v * Real.log (δ v / δbar) ∂μ = Real.log (2 / 3) + 2 * Real.log (4 / 3) := by
    simp only [μ, integral_count, Fin.sum_univ_two, hδ0, hδ1, hδbar]
    norm_num
  refine ⟨measurable_uncurry_fin M, measurable_fin wt, convex_Ioi 0, hstrict,
    count_fin_pos_lt_top 2, ⟨integrable_count_fin wt, by linarith⟩,
    integrable_count_prod_fin _, ?_, ?_, integrable_count_prod_fin _, rfl, hs_val, hδbar, ?_⟩
  · refine Eventually.of_forall fun _ ↦ ⟨integrable_count_fin _, ?_⟩
    simp [μ, M, Fin.sum_univ_two, c]
    norm_num
  · refine Eventually.of_forall fun v ↦ ⟨integrable_count_fin _, ?_⟩
    fin_cases v <;> simp [I, hδ0, hδ1]
  · rw [hs_val, h_lhs, h_rhs]
    intro heq
    have hlog : Real.log (4 / 3 : ℝ) = 0 := by linarith
    have hpos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
    exact hpos.ne' hlog

/-! ### 5. Erasure Proposition (`\label{prop:erasure-proof}`, L493–515) -/

/-- Counterexample for `\label{prop:erasure-proof}`: on `V = Fin 1`, `E = Fin 2`, `E₀ = {0}`,
`M _ _ = 2` (`c = 2`), `wt _ = 1`, `φ(t) = t ^ (-2 : ℝ)`, both `φ` and `t ↦ t * φ t` are strictly
convex on `(0, ∞)` and all structural hypotheses hold on both `E` and `E₀`, yet
`s_{E₀}⁻¹ * ∫_{V × E₀} φ(δ) * M * wt = 1 / 8 < 1 = c_{E₀} * φ(δbar_{E₀})`. -/
theorem erratum_erasure_prop_counterexample :
    let μ : Measure (Fin 1) := Measure.count
    let τ : Measure (Fin 2) := Measure.count
    let E₀ : Set (Fin 2) := {0}
    let M : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 2
    let wt : Fin 2 → ℝ := fun _ ↦ 1
    let I : Set ℝ := Set.Ioi 0
    let φ : ℝ → ℝ := fun t ↦ t ^ (-2 : ℝ)
    let f : ℝ → ℝ := fun t ↦ t * φ t
    let c : ℝ := 2
    let s : ℝ := ∫ e, wt e ∂τ
    let s₀ : ℝ := ∫ e in E₀, wt e ∂τ
    let c₀ : ℝ := τ.real E₀
    let δ : Fin 1 → ℝ := fun v ↦ ∫ e, M v e * wt e ∂τ
    let δbar₀ : ℝ := c₀ * s₀ / μ.real Set.univ
    MeasurableSet E₀ ∧ Measurable (Function.uncurry M) ∧ Measurable wt ∧
      Convex ℝ I ∧ StrictConvexOn ℝ I φ ∧ StrictConvexOn ℝ I f ∧
      (0 < μ Set.univ ∧ μ Set.univ < ⊤) ∧
      (Integrable wt τ ∧ 0 < s) ∧
      (IntegrableOn wt E₀ τ ∧ 0 < s₀) ∧
      Integrable (fun p : Fin 1 × Fin 2 ↦ |M p.1 p.2| * |wt p.2|) (μ.prod τ) ∧
      IntegrableOn (fun p : Fin 1 × Fin 2 ↦ |M p.1 p.2| * |wt p.2|) (Set.univ ×ˢ E₀) (μ.prod τ) ∧
      (∀ᵐ e ∂τ, Integrable (fun v ↦ M v e) μ ∧ ∫ v, M v e ∂μ = c) ∧
      (∀ᵐ e ∂τ.restrict E₀, Integrable (fun v ↦ M v e) μ ∧ ∫ v, M v e ∂μ = c) ∧
      (∀ᵐ v ∂μ, Integrable (fun e ↦ M v e * wt e) τ ∧ δ v ∈ I) ∧
      Integrable (fun p : Fin 1 × Fin 2 ↦ |φ (δ p.1)| * |M p.1 p.2| * |wt p.2|) (μ.prod τ) ∧
      IntegrableOn (fun p : Fin 1 × Fin 2 ↦ |φ (δ p.1)| * |M p.1 p.2| * |wt p.2|)
        (Set.univ ×ˢ E₀) (μ.prod τ) ∧
      c₀ = 1 ∧ s₀ = 1 ∧ δ 0 = 4 ∧ δbar₀ = 1 ∧
      s₀⁻¹ * ∫ p in Set.univ ×ˢ E₀, φ (δ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) < c₀ * φ δbar₀ := by
  intro μ τ E₀ M wt I φ f c s s₀ c₀ δ δbar₀
  have hφ_strict : StrictConvexOn ℝ I φ := by
    refine (strictConvexOn_zpow (m := (-2 : ℤ)) (by decide) (by decide)).congr fun t _ ↦ ?_
    calc t ^ (-2 : ℤ) = t ^ ((-2 : ℤ) : ℝ) := (Real.rpow_intCast t (-2)).symm
      _ = φ t := by norm_num [φ]
  have hf_strict : StrictConvexOn ℝ I f := by
    refine (strictConvexOn_zpow (m := (-1 : ℤ)) (by decide) (by decide)).congr fun t ht ↦ ?_
    have ht_pos : 0 < t := ht
    calc t ^ (-1 : ℤ) = t ^ (-1 : ℝ) := by norm_cast
      _ = t ^ ((1 : ℝ) + (-2 : ℝ)) := by norm_num
      _ = t ^ (1 : ℝ) * t ^ (-2 : ℝ) := Real.rpow_add ht_pos 1 (-2)
      _ = t * t ^ (-2 : ℝ) := by rw [Real.rpow_one]
  have hs_val : s = 2 := by
    simp [s, τ, wt]
  have hs₀_val : s₀ = 1 := by
    simp [s₀, E₀, τ, wt]
  have hc₀_val : c₀ = 1 := by
    simp [c₀, E₀, τ]
  have hδ0 : δ 0 = 4 := by
    simp [δ, τ, M, wt]
    norm_num
  have hδbar₀ : δbar₀ = 1 := by
    simp [δbar₀, hc₀_val, hs₀_val, μ]
  have h_set_int :
      ∫ p in Set.univ ×ˢ E₀, φ (δ p.1) * M p.1 p.2 * wt p.2 ∂(μ.prod τ) = 1 / 8 := by
    rw [setIntegral_prod _ (integrable_count_prod_fin _).integrableOn]
    simp only [setIntegral_univ, integral_count, Fin.sum_univ_one, E₀,
      MeasureTheory.integral_singleton, Measure.real, Measure.count_singleton, ENNReal.toReal_one,
      one_smul]
    simp only [hδ0, φ, M, wt]
    norm_num
  refine ⟨measurableSet_singleton 0, measurable_uncurry_fin M, measurable_fin wt, convex_Ioi 0,
    hφ_strict, hf_strict, count_fin_pos_lt_top 1, ⟨integrable_count_fin wt, by linarith⟩,
    ⟨(integrable_count_fin wt).integrableOn, by linarith⟩,
    integrable_count_prod_fin _, (integrable_count_prod_fin _).integrableOn,
    ?_, ?_, ?_, integrable_count_prod_fin _, (integrable_count_prod_fin _).integrableOn,
    hc₀_val, hs₀_val, hδ0, hδbar₀, ?_⟩
  · refine Eventually.of_forall fun _ ↦ ⟨integrable_count_fin _, ?_⟩
    simp [μ, M, c]
  · refine Eventually.of_forall fun _ ↦ ⟨integrable_count_fin _, ?_⟩
    simp [μ, M, c]
  · refine Eventually.of_forall fun v ↦ ⟨integrable_count_fin _, ?_⟩
    fin_cases v
    simp [I, hδ0]
  · rw [hs₀_val, h_set_int, hc₀_val, hδbar₀]
    norm_num [φ]

/-! ### 6. Geometric-Mean Corollary (`\label{cor:geometric}`, L609) -/

/-- Counterexample for `\label{cor:geometric}` (L609): on `V = Fin 1`, `E = Fin 1`,
`M _ _ = 2` (`c = 2`), `wt _ = 1 / 4` (`s = 1 / 4`), `φ = Real.log`, all product-measure kernel
Jensen hypotheses hold with `δ 0 = 1 / 2 = δbar > 0`, yet
`Real.exp (s⁻¹ * ∫ M * wt * Real.log δ) = 1 / 4 < 1 / 2 = δbar`. -/
theorem erratum_geometric_missing_inv_c_counterexample :
    let μ : Measure (Fin 1) := Measure.count
    let τ : Measure (Fin 1) := Measure.count
    let M : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 2
    let wt : Fin 1 → ℝ := fun _ ↦ 1 / 4
    let I : Set ℝ := Set.Ioi 0
    let φ : ℝ → ℝ := Real.log
    let f : ℝ → ℝ := fun t ↦ t * φ t
    let c : ℝ := 2
    let s : ℝ := ∫ e, wt e ∂τ
    let δ : Fin 1 → ℝ := fun v ↦ ∫ e, M v e * wt e ∂τ
    let δbar : ℝ := (μ.real Set.univ)⁻¹ * ∫ v, δ v ∂μ
    Measurable (Function.uncurry M) ∧ Measurable wt ∧
      Convex ℝ I ∧ StrictConvexOn ℝ I f ∧
      (0 < μ Set.univ ∧ μ Set.univ < ⊤) ∧
      (Integrable wt τ ∧ 0 < s) ∧
      Integrable (fun p : Fin 1 × Fin 1 ↦ |M p.1 p.2| * |wt p.2|) (μ.prod τ) ∧
      (∀ᵐ e ∂τ, Integrable (fun v ↦ M v e) μ ∧ ∫ v, M v e ∂μ = c) ∧
      (∀ᵐ v ∂μ, Integrable (fun e ↦ M v e * wt e) τ ∧ δ v ∈ I ∧ 0 < δ v) ∧
      Integrable (fun p : Fin 1 × Fin 1 ↦ |φ (δ p.1)| * |M p.1 p.2| * |wt p.2|) (μ.prod τ) ∧
      δ 0 = 1 / 2 ∧ δbar = 1 / 2 ∧ 0 < δbar ∧
      Real.exp (s⁻¹ * ∫ p, M p.1 p.2 * wt p.2 * Real.log (δ p.1) ∂(μ.prod τ)) < δbar := by
  intro μ τ M wt I φ f c s δ δbar
  have hstrict : StrictConvexOn ℝ I f :=
    strictConvexOn_mul_log.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  have hs_val : s = 1 / 4 := by simp [s, τ, wt]
  have hδ0 : δ 0 = 1 / 2 := by
    simp [δ, τ, M, wt]
    norm_num
  have hδbar : δbar = 1 / 2 := by
    simp [δbar, μ, hδ0]
  have h_int : ∫ p, M p.1 p.2 * wt p.2 * Real.log (δ p.1) ∂(μ.prod τ) =
      (1 / 2 : ℝ) * Real.log (1 / 2 : ℝ) := by
    rw [integral_count_prod_fin]
    simp only [Fin.sum_univ_one]
    rw [hδ0]
    norm_num [M, wt]
  refine ⟨measurable_uncurry_fin M, measurable_fin wt, convex_Ioi 0, hstrict,
    count_fin_pos_lt_top 1, ⟨integrable_count_fin wt, by linarith⟩,
    integrable_count_prod_fin _, ?_, ?_, integrable_count_prod_fin _, hδ0, hδbar,
    by linarith, ?_⟩
  · refine Eventually.of_forall fun _ ↦ ⟨integrable_count_fin _, ?_⟩
    simp [μ, M, c]
  · refine Eventually.of_forall fun v ↦ ⟨integrable_count_fin _, ?_⟩
    fin_cases v
    simp [I, hδ0]
  · rw [hs_val, h_int, hδbar]
    have harg : (1 / 4 : ℝ)⁻¹ * ((1 / 2 : ℝ) * Real.log (1 / 2 : ℝ)) =
        ((2 : ℕ) : ℝ) * Real.log (1 / 2 : ℝ) := by norm_num; ring
    rw [harg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    norm_num

/-! ### 7. Lebesgue Interval Corollary (`\label{cor:Lebesgue}`, L665–675) -/

/-- Counterexample for `\label{cor:Lebesgue}` (L665–675): on `V = E = Set.Icc (0 : ℝ) 1` with
Lebesgue measure `μ = volume.restrict (Set.Icc 0 1)`, `M v _ = if v = 0 then 1 else (2 * √v)⁻¹`,
`wt _ = 1`, `φ(t) = t ^ 2`, all stated interval-specialization hypotheses (and non-integrability-
free product-kernel conditions) hold with `c = 1`, `s = 1`, `δ v = M v 0 ∈ (0, ∞)`, `δbar = 1`,
yet `φ(δ) * δ` is not integrable on `[0, 1]` (its Lebesgue integral is `⊤`, and the Bochner
integral equals `0 < 1 = c * φ δbar`). -/
theorem erratum_lebesgue_missing_integrability_counterexample :
    let S : Set ℝ := Set.Icc 0 1
    let μ : Measure ℝ := volume.restrict S
    let M : ℝ → ℝ → ℝ := fun v _ ↦ if v = 0 then 1 else (2 * Real.sqrt v)⁻¹
    let wt : ℝ → ℝ := fun _ ↦ 1
    let I : Set ℝ := Set.Ioi 0
    let φ : ℝ → ℝ := fun t ↦ t ^ 2
    let f : ℝ → ℝ := fun t ↦ t * φ t
    let c : ℝ := 1
    let s : ℝ := ∫ e in S, wt e ∂volume
    let δ : ℝ → ℝ := fun v ↦ ∫ e in S, M v e * wt e ∂volume
    let δbar : ℝ := (μ.real Set.univ)⁻¹ * ∫ v in S, δ v ∂volume
    Measurable (Function.uncurry M) ∧ (∀ v e, 0 ≤ M v e) ∧
      Convex ℝ I ∧ StrictConvexOn ℝ I f ∧
      (0 < μ Set.univ ∧ μ Set.univ < ⊤) ∧
      (∀ e, IntegrableOn (fun v ↦ M v e) S volume ∧ ∫ v in S, M v e ∂volume = c) ∧
      ((∀ e, 0 ≤ wt e) ∧ IntegrableOn wt S volume ∧ 0 < s ∧ s = 1) ∧
      Integrable (fun p : ℝ × ℝ ↦ |M p.1 p.2| * |wt p.2|) (μ.prod μ) ∧
      (∀ v ∈ S, δ v ∈ I) ∧ δbar = 1 ∧
      ¬ IntegrableOn (fun v ↦ φ (δ v) * δ v) S volume ∧
      ¬ Integrable (fun p : ℝ × ℝ ↦ |φ (δ p.1)| * |M p.1 p.2| * |wt p.2|) (μ.prod μ) ∧
      ∫⁻ v in S, ENNReal.ofReal (φ (δ v) * δ v) ∂volume = ⊤ ∧
      s⁻¹ * ∫ v in S, φ (δ v) * δ v ∂volume = 0 ∧ (0 : ℝ) < c * φ δbar := by
  intro S μ M wt I φ f c s δ δbar
  have hM0_meas : Measurable (fun v : ℝ ↦ M v 0) :=
    Measurable.ite (measurableSet_singleton 0) measurable_const
      (measurable_const.mul Real.continuous_sqrt.measurable).inv
  have hM_meas : Measurable (Function.uncurry M) := by
    have hfun : Function.uncurry M = fun p : ℝ × ℝ ↦ M p.1 0 := rfl
    rw [hfun]
    exact hM0_meas.comp measurable_fst
  have hM_nonneg : ∀ v e, 0 ≤ M v e := fun v _ ↦ by
    by_cases hv : v = 0
    · simp [M, hv]
    · simp only [M, hv, ↓reduceIte, inv_nonneg]
      positivity
  have hf_strict : StrictConvexOn ℝ I f := by
    have hpow : StrictConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ t ^ (3 : ℕ)) :=
      strictConvexOn_pow (n := 3) (by decide)
    exact (hpow.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)).congr fun t _ ↦ by
      simp [f, φ]; ring
  have hμ_univ : μ.real Set.univ = 1 := by
    simp [μ, S, Measure.real]
  have hμ_pos_lt_top : 0 < μ Set.univ ∧ μ Set.univ < ⊤ := by
    simp [μ, S]
  have h_rpow_int : IntervalIntegrable (fun v : ℝ ↦ (1 / 2 : ℝ) * v ^ (-1 / 2 : ℝ)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)).const_mul _
  have hM_eqOn : Set.EqOn (fun v ↦ M v 0) (fun v : ℝ ↦ (1 / 2 : ℝ) * v ^ (-1 / 2 : ℝ))
      (Set.Ioc 0 1) := by
    intro v hv
    have hv_pos : 0 < v := hv.1
    simp only [M, hv_pos.ne', ↓reduceIte, Real.sqrt_eq_rpow]
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hv_pos.le, mul_inv]
    ring
  have hM0_intOn : IntegrableOn (fun v ↦ M v 0) S volume := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    have h_ioc : IntegrableOn (fun v : ℝ ↦ (1 / 2 : ℝ) * v ^ (-1 / 2 : ℝ)) (Set.Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h_rpow_int
    exact h_ioc.congr_fun hM_eqOn.symm measurableSet_Ioc
  have hM0_integral : ∫ v in S, M v 0 ∂volume = 1 := by
    rw [integral_Icc_eq_integral_Ioc, setIntegral_congr_fun measurableSet_Ioc hM_eqOn,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
    norm_num
  have hs_val : s = 1 := by
    simp [s, wt, S]
  have hδ_eq : ∀ v, δ v = M v 0 := fun v ↦ by
    simp [δ, M, wt, S]
  have hδ_mem : ∀ v ∈ S, δ v ∈ I := fun v hv ↦ by
    rw [hδ_eq v]
    by_cases hv0 : v = 0
    · simp [M, I, hv0]
    · have hv_pos : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm hv0)
      simp only [M, hv0, ↓reduceIte, I, Set.mem_Ioi, inv_pos]
      positivity
  have hδbar : δbar = 1 := by
    have hint : ∫ v in S, δ v ∂volume = 1 := by
      simpa [hδ_eq] using hM0_integral
    rw [show δbar = (μ.real Set.univ)⁻¹ * ∫ v in S, δ v ∂volume from rfl, hμ_univ, hint]
    norm_num
  have h_prod_int : Integrable (fun p : ℝ × ℝ ↦ |M p.1 p.2| * |wt p.2|) (μ.prod μ) := by
    have hfun : (fun p : ℝ × ℝ ↦ |M p.1 p.2| * |wt p.2|) = fun p ↦ M p.1 0 * 1 := by
      ext p
      have hM_nn : 0 ≤ M p.1 p.2 := hM_nonneg p.1 p.2
      rw [abs_of_nonneg hM_nn]
      simp [wt, M]
    rw [hfun]
    have h_fst : Integrable (fun v ↦ M v 0) μ := hM0_intOn
    have h_snd : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ := integrable_const 1
    exact h_fst.mul_prod h_snd
  have h_not_int : ¬ IntegrableOn (fun v ↦ φ (δ v) * δ v) S volume := by
    intro hint
    have hint_ioc : IntegrableOn (fun v ↦ φ (δ v) * δ v) (Set.Ioc 0 1) volume :=
      hint.mono_set Set.Ioc_subset_Icc_self
    have h_le : ∀ v ∈ Set.Ioc (0 : ℝ) 1, ‖(1 / 8 : ℝ) * v⁻¹‖ ≤ φ (δ v) * δ v := by
      intro v hv
      have hv_pos : 0 < v := hv.1
      have hsqrt_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
      have hsqrt_le : Real.sqrt v ≤ 1 := Real.sqrt_le_one.mpr hv.2
      have hv_val : φ (δ v) * δ v = (8 * (v * Real.sqrt v))⁻¹ := by
        rw [hδ_eq v]
        simp only [φ, M, hv_pos.ne', ↓reduceIte]
        have hsq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv_pos.le
        field_simp
        nlinarith [hsq]
      rw [hv_val, Real.norm_of_nonneg (by positivity)]
      rw [show (1 / 8 : ℝ) * v⁻¹ = (8 * v)⁻¹ by ring, inv_le_inv₀ (by positivity) (by positivity)]
      nlinarith
    have h_inv_scale : IntegrableOn (fun v : ℝ ↦ (1 / 8 : ℝ) * v⁻¹) (Set.Ioc 0 1) volume := by
      refine hint_ioc.mono' ?_ ((ae_restrict_mem measurableSet_Ioc).mono h_le)
      exact (measurable_const.mul measurable_id.inv).aestronglyMeasurable
    have h_inv_ioc : IntegrableOn (fun v : ℝ ↦ v⁻¹) (Set.Ioc 0 1) volume := by
      refine (h_inv_scale.const_mul (8 : ℝ)).congr (Eventually.of_forall fun v ↦ ?_)
      dsimp only
      ring
    have h_inv_ii : IntervalIntegrable (fun v : ℝ ↦ v⁻¹) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h_inv_ioc
    rw [intervalIntegrable_inv_iff] at h_inv_ii
    rcases h_inv_ii with h01 | hnot
    · norm_num at h01
    · exact hnot (by simp)
  have h_not_prod :
      ¬ Integrable (fun p : ℝ × ℝ ↦ |φ (δ p.1)| * |M p.1 p.2| * |wt p.2|) (μ.prod μ) := by
    intro hprod
    have h_left : Integrable (fun v ↦ ∫ e, |φ (δ v)| * |M v e| * |wt e| ∂μ) μ :=
      hprod.integral_prod_left
    have h_eq : Set.EqOn (fun v ↦ ∫ e, |φ (δ v)| * |M v e| * |wt e| ∂μ)
        (fun v ↦ φ (δ v) * δ v) S := by
      intro v _
      have hM_nn : 0 ≤ M v 0 := hM_nonneg v 0
      have hconst : (fun e : ℝ ↦ |φ (δ v)| * |M v e| * |wt e|) =
          fun _ ↦ φ (δ v) * M v 0 := by
        ext e
        have hMe : M v e = M v 0 := rfl
        rw [hMe, abs_of_nonneg (by simp [φ, sq_nonneg]), abs_of_nonneg hM_nn]
        simp [wt]
      dsimp only
      rw [hconst, integral_const, smul_eq_mul, hμ_univ, one_mul, hδ_eq v]
    exact h_not_int (IntegrableOn.congr_fun h_left h_eq measurableSet_Icc)
  have h_lint : ∫⁻ v in S, ENNReal.ofReal (φ (δ v) * δ v) ∂volume = ⊤ := by
    by_contra hne
    have hlt : ∫⁻ v in S, ENNReal.ofReal (φ (δ v) * δ v) ∂volume < ⊤ := lt_top_iff_ne_top.mpr hne
    have hmeas : Measurable (fun v ↦ φ (δ v) * δ v) := by
      have hfun : (fun v ↦ φ (δ v) * δ v) = fun v ↦ (M v 0) ^ 2 * M v 0 := by
        ext v; simp [φ, hδ_eq v]
      rw [hfun]
      exact (hM0_meas.pow_const 2).mul hM0_meas
    have hfin : HasFiniteIntegral (fun v ↦ φ (δ v) * δ v) μ := by
      rw [HasFiniteIntegral]
      refine lt_of_le_of_lt (lintegral_mono fun v ↦ ?_) hlt
      have hnn : 0 ≤ φ (δ v) * δ v := by
        rw [hδ_eq v]
        exact mul_nonneg (sq_nonneg _) (hM_nonneg v 0)
      rw [Real.eNorm_of_nonneg hnn]
    exact h_not_int ⟨hmeas.aestronglyMeasurable, hfin⟩
  refine ⟨hM_meas, hM_nonneg, convex_Ioi 0, hf_strict, hμ_pos_lt_top,
    fun e ↦ ⟨by simpa [M] using hM0_intOn, by simpa [M, c] using hM0_integral⟩,
    ⟨fun _ ↦ zero_le_one, integrableOn_const (by simp [S]), by linarith, hs_val⟩,
    h_prod_int, hδ_mem, hδbar, h_not_int, h_not_prod, h_lint, ?_, ?_⟩
  · rw [integral_undef h_not_int, mul_zero]
  · rw [hδbar]
    norm_num [c, φ]

end Papers.arxiv_2603_06241
