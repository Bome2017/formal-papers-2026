module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "A Note on Second-Order
   Expected Maximum-Load Bounds for Binary Linear Hashing", arXiv:2605.18335,
   https://arxiv.org/abs/2605.18335. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_18335.Defs
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Papers.arxiv_2605_18335.FiniteFieldCounting

/-!
# Exponential-Potential Evolution and Strengthened Quadratic Tail Lemmas

This module formalizes Section 3.1 and Appendix A of `arXiv:2605.18335`:

- **Lemma 11 (`lem:one-step-estimate`)**: `one_step_estimate` — the one-step Lipschitz estimate
  `𝔼[F(Z / (s(2 + s)))] ≤ 48 r²` for `F(u) = min(1, 48 u²)` (`quadTrunc`).
- **Lemma 6 (`lem:quadratic-tail`)**: `quadratic_potential_tail` — the strengthened JKZ quadratic
  potential tail lemma `Pr[X_k ≥ τ^{2^k}] ≤ 48 ((X_0 - 1) / (τ - 1))²` on an arbitrary probability
  space using Mathlib's genuine `MeasureTheory.condExp`.
- **Lemma 5 (`lem:potential-evolution`)**: `potential_evolution_growth` (deterministic growth
  `Φ_{i+1} - 1 ≥ 2 (Φ_i - 1)`) and `potential_evolution_condExp` (conditional quadratic bound
  `𝔼[Φ_{i+1} | Φ_0, ..., Φ_i] ≤ Φ_i²`) along uniformly random partial flags `SubspaceFlag U k`.
- **Lemma 7 (`lem:heavy-bin-potential`)**: `heavy_bin_potential` — if some fiber of a surjective
  linear map `H : 𝔽₂^U → 𝔽₂^ℓ` has load at least `T`, then `Φ_k ≥ b^T / 2^ℓ`.
-/

public section

namespace Papers.arxiv_2605_18335

open scoped BigOperators ENNReal MeasureTheory

/-! ### Truncated quadratic function `F(u) = min(1, 48 u²)` and Lemma 11 -/

/-- The truncated quadratic function `F(u) = min(1, 48 u²)` from Appendix A (`arXiv:2605.18335`). -/
def quadTrunc (u : ℝ) : ℝ :=
  min 1 (48 * u ^ 2)

/-- `quadTrunc u` is nonnegative. -/
theorem quadTrunc_nonneg (u : ℝ) : 0 ≤ quadTrunc u := by
  unfold quadTrunc
  exact le_min zero_le_one (by positivity)

/-- `quadTrunc u ≤ 1`. -/
theorem quadTrunc_le_one (u : ℝ) : quadTrunc u ≤ 1 :=
  min_le_left _ _

/-- `quadTrunc u ≤ 48 u²`. -/
theorem quadTrunc_le_sq (u : ℝ) : quadTrunc u ≤ 48 * u ^ 2 :=
  min_le_right _ _

/-- `quadTrunc` is continuous. -/
@[fun_prop]
theorem continuous_quadTrunc : Continuous quadTrunc :=
  continuous_const.min (continuous_const.mul (continuous_pow 2))

/-- On `[0, ∞)`, `quadTrunc` satisfies the one-sided Lipschitz bound with constant `8√3`:
for `0 ≤ u ≤ v`, `F(v) ≤ F(u) + 8√3 (v - u)`. -/
theorem quadTrunc_lipschitz_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    quadTrunc v ≤ quadTrunc u + 8 * Real.sqrt 3 * (v - u) := by
  set c : ℝ := 1 / (4 * Real.sqrt 3)
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc_pos : 0 < c := by positivity
  have hc_sq : 48 * c ^ 2 = 1 := by
    simp only [c, div_pow, one_pow, mul_pow]
    have h16 : (4 : ℝ) ^ 2 * Real.sqrt 3 ^ 2 = 48 := by rw [hsqrt_sq]; norm_num
    rw [h16]
    norm_num
  have hc_lip : 96 * c = 8 * Real.sqrt 3 := by
    simp only [c]
    field_simp [hsqrt_pos.ne']
    nlinarith [hsqrt_sq]
  unfold quadTrunc
  by_cases hv : v ≤ c
  · have hu_c : u ≤ c := huv.trans hv
    have h48v : 48 * v ^ 2 ≤ 1 := by
      have : v ^ 2 ≤ c ^ 2 := sq_le_sq' (by linarith) hv
      nlinarith [hc_sq]
    have h48u : 48 * u ^ 2 ≤ 1 := by
      have : u ^ 2 ≤ c ^ 2 := sq_le_sq' (by linarith) hu_c
      nlinarith [hc_sq]
    rw [min_eq_right h48v, min_eq_right h48u]
    have hsum : u + v ≤ 2 * c := by linarith
    have hdiff : 0 ≤ v - u := by linarith
    have h1 : 48 * (v ^ 2 - u ^ 2) = 48 * (u + v) * (v - u) := by ring
    have h2 : 48 * (u + v) * (v - u) ≤ 96 * c * (v - u) := by nlinarith
    rw [hc_lip] at h2
    linarith
  · push Not at hv
    have h48v : 1 ≤ 48 * v ^ 2 := by
      have : c ^ 2 ≤ v ^ 2 := sq_le_sq' (by linarith) hv.le
      nlinarith [hc_sq]
    rw [min_eq_left h48v]
    by_cases huc : c ≤ u
    · have h48u : 1 ≤ 48 * u ^ 2 := by
        have : c ^ 2 ≤ u ^ 2 := sq_le_sq' (by linarith) huc
        nlinarith [hc_sq]
      rw [min_eq_left h48u]
      have hdiff : 0 ≤ v - u := by linarith
      nlinarith [hsqrt_pos]
    · push Not at huc
      have h48u : 48 * u ^ 2 ≤ 1 := by
        have : u ^ 2 ≤ c ^ 2 := sq_le_sq' (by linarith) huc.le
        nlinarith [hc_sq]
      rw [min_eq_right h48u, ← hc_sq]
      have h1 : 48 * c ^ 2 - 48 * u ^ 2 = 48 * (c + u) * (c - u) := by ring
      have h2 : 48 * (c + u) * (c - u) ≤ 96 * c * (c - u) := by nlinarith
      have h3 : 96 * c * (c - u) ≤ 96 * c * (v - u) := by nlinarith
      rw [hc_lip] at h2 h3
      linarith

/-- Algebraic inequality underlying Lemma 11 (`lem:one-step-estimate`), valid for all `s > 0` and
all `r : ℝ`: `F(2r / (2 + s)) + 8√3 r² s / (2 + s) ≤ 48 r²`. -/
theorem one_step_algebra {s r : ℝ} (hs : 0 < s) :
    quadTrunc (2 * r / (2 + s)) + 8 * Real.sqrt 3 * r ^ 2 * s / (2 + s) ≤ 48 * r ^ 2 := by
  have h2s : 0 < 2 + s := by linarith
  have hsqrt_lt : Real.sqrt 3 < 2 := by
    have hsq : Real.sqrt 3 ^ 2 < 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hF : quadTrunc (2 * r / (2 + s)) ≤ 48 * (2 * r / (2 + s)) ^ 2 := quadTrunc_le_sq _
  suffices h : 48 * (2 * r / (2 + s)) ^ 2 + 8 * Real.sqrt 3 * r ^ 2 * s / (2 + s) ≤ 48 * r ^ 2 by
    linarith
  have hdiff :
      48 * r ^ 2 - (48 * (2 * r / (2 + s)) ^ 2 + 8 * Real.sqrt 3 * r ^ 2 * s / (2 + s)) =
        r ^ 2 / (2 + s) ^ 2 * ((192 - 16 * Real.sqrt 3) * s + (48 - 8 * Real.sqrt 3) * s ^ 2) := by
    field_simp [h2s.ne']
    ring
  have hpos : 0 ≤ r ^ 2 / (2 + s) ^ 2 *
      ((192 - 16 * Real.sqrt 3) * s + (48 - 8 * Real.sqrt 3) * s ^ 2) := by
    refine mul_nonneg (by positivity) ?_
    nlinarith [sq_nonneg s]
  linarith

/-- **Lemma 11 (`lem:one-step-estimate`)**: Let `s > 0`, `0 ≤ r ≤ 1/4`, `d = s(2 + s)`, and let
`Z` be a random variable with `Z ≥ 2rs` and `𝔼[Z] ≤ 2rs + r² s²`. Then
`𝔼[F(Z / d)] ≤ 48 r²` where `F(u) = min(1, 48 u²)`. -/
theorem one_step_estimate {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {s r : ℝ} (hs : 0 < s) (hr0 : 0 ≤ r)
    (_hr1 : r ≤ 1 / 4) {Z : Ω → ℝ} (hZ_meas : Measurable Z)
    (hZ_int : MeasureTheory.Integrable Z μ) (hZ_lb : ∀ ω, 2 * r * s ≤ Z ω)
    (hZ_exp : ∫ ω, Z ω ∂μ ≤ 2 * r * s + r ^ 2 * s ^ 2) :
    ∫ ω, quadTrunc (Z ω / (s * (2 + s))) ∂μ ≤ 48 * r ^ 2 := by
  set d : ℝ := s * (2 + s)
  have hd_pos : 0 < d := by positivity
  have hpw : ∀ ω, quadTrunc (Z ω / d) ≤
      quadTrunc (2 * r * s / d) + 8 * Real.sqrt 3 / d * (Z ω - 2 * r * s) := by
    intro ω
    have hlip := quadTrunc_lipschitz_le (u := 2 * r * s / d) (v := Z ω / d)
      (by positivity) (div_le_div_of_nonneg_right (hZ_lb ω) hd_pos.le)
    have hsub : 8 * Real.sqrt 3 * (Z ω / d - 2 * r * s / d) =
        8 * Real.sqrt 3 / d * (Z ω - 2 * r * s) := by
      ring
    linarith
  have hF_int : MeasureTheory.Integrable (fun ω ↦ quadTrunc (Z ω / d)) μ := by
    refine MeasureTheory.Integrable.of_bound
      ((continuous_quadTrunc.comp (continuous_id.div_const d)).measurable.comp
        hZ_meas).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (quadTrunc_nonneg _)]
    exact quadTrunc_le_one _
  have hrhs_int : MeasureTheory.Integrable
      (fun ω ↦ quadTrunc (2 * r * s / d) + 8 * Real.sqrt 3 / d * (Z ω - 2 * r * s)) μ :=
    (MeasureTheory.integrable_const _).add
      ((hZ_int.sub (MeasureTheory.integrable_const _)).const_mul _)
  have hint_le : ∫ ω, quadTrunc (Z ω / d) ∂μ ≤
      ∫ ω, (quadTrunc (2 * r * s / d) + 8 * Real.sqrt 3 / d * (Z ω - 2 * r * s)) ∂μ :=
    MeasureTheory.integral_mono hF_int hrhs_int hpw
  have hint_eval :
      ∫ ω, (quadTrunc (2 * r * s / d) + 8 * Real.sqrt 3 / d * (Z ω - 2 * r * s)) ∂μ =
        quadTrunc (2 * r * s / d) + 8 * Real.sqrt 3 / d * ((∫ ω, Z ω ∂μ) - 2 * r * s) := by
    have h1 := MeasureTheory.integral_add
      (f := fun _ : Ω ↦ quadTrunc (2 * r * s / d))
      (g := fun ω : Ω ↦ 8 * Real.sqrt 3 / d * (Z ω - 2 * r * s))
      (MeasureTheory.integrable_const _)
      ((hZ_int.sub (MeasureTheory.integrable_const _)).const_mul _)
    have h2 := MeasureTheory.integral_const_mul (8 * Real.sqrt 3 / d)
      (fun ω : Ω ↦ Z ω - 2 * r * s) (μ := μ)
    have h3 := MeasureTheory.integral_sub hZ_int (MeasureTheory.integrable_const (2 * r * s))
    rw [h1, h2, h3, MeasureTheory.integral_const, MeasureTheory.integral_const]
    simp [MeasureTheory.measureReal_def, MeasureTheory.measure_univ]
  have hcancel1 : 2 * r * s / d = 2 * r / (2 + s) := by
    simp only [d]
    field_simp [hs.ne']
  have hcancel2 :
      8 * Real.sqrt 3 / d * (r ^ 2 * s ^ 2) = 8 * Real.sqrt 3 * r ^ 2 * s / (2 + s) := by
    simp only [d]
    field_simp [hs.ne']
  calc ∫ ω, quadTrunc (Z ω / d) ∂μ
      ≤ quadTrunc (2 * r * s / d) + 8 * Real.sqrt 3 / d * ((∫ ω, Z ω ∂μ) - 2 * r * s) :=
        hint_eval ▸ hint_le
    _ ≤ quadTrunc (2 * r * s / d) + 8 * Real.sqrt 3 / d * (r ^ 2 * s ^ 2) := by
        gcongr
        linarith
    _ = quadTrunc (2 * r / (2 + s)) + 8 * Real.sqrt 3 * r ^ 2 * s / (2 + s) := by
        rw [hcancel1, hcancel2]
    _ ≤ 48 * r ^ 2 := one_step_algebra hs

/-! ### Lemma 6: Strengthened JKZ quadratic potential tail lemma -/

/-- The `σ`-algebra generated by the random variables `X 0, ..., X i`. -/
@[instance_reducible]
def processSigma {Ω : Type*} {k : ℕ} (X : Fin (k + 1) → Ω → ℝ) (i : Fin (k + 1)) :
    MeasurableSpace Ω :=
  ⨆ j : {j : Fin (k + 1) // j ≤ i}, MeasurableSpace.comap (X j.val) inferInstance

/-- `processSigma X` is monotone in `i`. -/
theorem processSigma_mono {Ω : Type*} {k : ℕ} (X : Fin (k + 1) → Ω → ℝ)
    {i₁ i₂ : Fin (k + 1)} (h : i₁ ≤ i₂) :
    processSigma X i₁ ≤ processSigma X i₂ := by
  refine iSup_le fun j ↦ ?_
  exact le_iSup_of_le ⟨j.val, j.property.trans h⟩ le_rfl

/-- `processSigma X i` is a sub-`σ`-algebra of the ambient `σ`-algebra when each `X j` is
measurable. -/
theorem processSigma_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {k : ℕ}
    {X : Fin (k + 1) → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (i : Fin (k + 1)) :
    processSigma X i ≤ mΩ :=
  iSup_le fun j ↦ (hX j.val).comap_le

/-- `X j` is measurable with respect to `processSigma X i` whenever `j ≤ i`. -/
theorem measurable_processSigma_of_le {Ω : Type*} {k : ℕ} (X : Fin (k + 1) → Ω → ℝ)
    {i j : Fin (k + 1)} (hji : j ≤ i) :
    Measurable[processSigma X i] (X j) :=
  (Measurable.of_comap_le le_rfl).mono (le_iSup_of_le ⟨j, hji⟩ le_rfl) le_rfl

/-- **Lemma 6 (`lem:quadratic-tail`)**: Strengthened JKZ quadratic potential tail lemma on a
general probability space. If `X 0 = x₀ > 1`, `X (i+1) - 1 ≥ 2 (X i - 1)`, and
`𝔼[X (i+1) | X 0, ..., X i] ≤ X i ^ 2` a.e. for all `0 ≤ i < k`, then for every
`τ ≥ 1 + 4 (x₀ - 1)`, `Pr[X k ≥ τ^{2^k}] ≤ 48 ((x₀ - 1) / (τ - 1))²`. -/
theorem quadratic_potential_tail {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {k : ℕ} {X : Fin (k + 1) → Ω → ℝ} {x₀ τ : ℝ}
    (hx₀ : 1 < x₀) (hX₀ : ∀ ω, X 0 ω = x₀)
    (hX_meas : ∀ i, Measurable (X i))
    (hX_int : ∀ i, MeasureTheory.Integrable (X i) μ)
    (hX_growth : ∀ (i : Fin k) (ω : Ω), 2 * (X i.castSucc ω - 1) ≤ X i.succ ω - 1)
    (hX_quad : ∀ i : Fin k,
      μ[X i.succ | processSigma X i.castSucc] ≤ᵐ[μ] fun ω ↦ (X i.castSucc ω) ^ 2)
    (hτ : 1 + 4 * (x₀ - 1) ≤ τ) :
    μ.real {ω | τ ^ (2 ^ k) ≤ X (Fin.last k) ω} ≤ 48 * ((x₀ - 1) / (τ - 1)) ^ 2 := by
  have hτ_gt1 : 1 < τ := by linarith
  have hX_ge1 : ∀ (i : Fin (k + 1)) (ω : Ω), 1 ≤ X i ω := by
    intro i ω
    have haux : ∀ (n : ℕ) (hn : n < k + 1), 1 ≤ X ⟨n, hn⟩ ω := by
      intro n
      induction n with
      | zero =>
        intro hn
        have h0 : (⟨0, hn⟩ : Fin (k + 1)) = 0 := rfl
        rw [h0, hX₀ ω]
        linarith
      | succ n ih =>
        intro hn
        have hn' : n < k + 1 := Nat.lt_of_succ_lt hn
        have hnk : n < k := Nat.lt_of_succ_lt_succ hn
        have hprev := ih hn'
        have hstep := hX_growth ⟨n, hnk⟩ ω
        change 2 * (X ⟨n, hn'⟩ ω - 1) ≤ X ⟨n + 1, hn⟩ ω - 1 at hstep
        linarith
    exact haux i.val i.isLt
  let E : Set Ω := {ω | τ ^ (2 ^ k) ≤ X (Fin.last k) ω}
  let ind : Ω → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hE_meas_last : MeasurableSet[processSigma X (Fin.last k)] E :=
    measurableSet_le measurable_const (measurable_processSigma_of_le X le_rfl)
  have hE_meas : MeasurableSet E := processSigma_le hX_meas (Fin.last k) E hE_meas_last
  have hind_meas_last : StronglyMeasurable[processSigma X (Fin.last k)] ind :=
    (MeasureTheory.stronglyMeasurable_const).indicator hE_meas_last
  have hind_int : MeasureTheory.Integrable ind μ :=
    (MeasureTheory.integrable_const (1 : ℝ)).indicator hE_meas
  have hback : ∀ (m : ℕ) (hm : m ≤ k),
      μ[ind | processSigma X ⟨k - m, by omega⟩] ≤ᵐ[μ]
        fun ω ↦ quadTrunc ((X ⟨k - m, by omega⟩ ω - 1) / (τ ^ (2 ^ (k - m)) - 1)) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hidx : (⟨k - 0, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp)
      have hle : processSigma X (Fin.last k) ≤ mΩ := processSigma_le hX_meas (Fin.last k)
      have _ : MeasureTheory.SigmaFinite (μ.trim hle) :=
        (MeasureTheory.isFiniteMeasure_trim hle).toSigmaFinite
      simp only [Nat.sub_zero]
      change μ[ind | processSigma X (Fin.last k)] ≤ᵐ[μ]
        fun ω ↦ quadTrunc ((X (Fin.last k) ω - 1) / (τ ^ (2 ^ k) - 1))
      rw [MeasureTheory.condExp_of_stronglyMeasurable hle hind_meas_last hind_int]
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      have hτk_gt1 : 1 < τ ^ (2 ^ k) := one_lt_pow₀ hτ_gt1 (by positivity)
      by_cases hω : ω ∈ E
      · have hge1 : 1 ≤ (X (Fin.last k) ω - 1) / (τ ^ (2 ^ k) - 1) := by
          rw [one_le_div (by linarith)]
          have hmem : τ ^ (2 ^ k) ≤ X (Fin.last k) ω := hω
          linarith
        have h48 : 1 ≤ 48 * ((X (Fin.last k) ω - 1) / (τ ^ (2 ^ k) - 1)) ^ 2 := by
          nlinarith
        simp only [ind, Set.indicator, hω, ↓reduceIte, quadTrunc, min_eq_left h48, le_rfl]
      · simp only [ind, Set.indicator, hω, ↓reduceIte]
        exact quadTrunc_nonneg _
    | succ m ih =>
      intro hm
      have ih' := ih (Nat.le_of_succ_le hm)
      let i : Fin k := ⟨k - (m + 1), by omega⟩
      have hcast : i.castSucc = ⟨k - (m + 1), by omega⟩ := Fin.ext rfl
      have hsucc : i.succ = ⟨k - m, by omega⟩ := Fin.ext (by simp [i]; omega)
      set m₁ := processSigma X i.castSucc
      set m₂ := processSigma X i.succ
      have hm12 : m₁ ≤ m₂ := processSigma_mono X (Fin.castSucc_le_succ i)
      have hm1 : m₁ ≤ mΩ := processSigma_le hX_meas i.castSucc
      have hm2 : m₂ ≤ mΩ := processSigma_le hX_meas i.succ
      have _ : MeasureTheory.SigmaFinite (μ.trim hm1) :=
        (MeasureTheory.isFiniteMeasure_trim hm1).toSigmaFinite
      have _ : MeasureTheory.SigmaFinite (μ.trim hm2) :=
        (MeasureTheory.isFiniteMeasure_trim hm2).toSigmaFinite
      set s : ℝ := τ ^ (2 ^ i.val) - 1
      have hs_pos : 0 < s := by
        have h1 : 1 < τ ^ (2 ^ i.val) := one_lt_pow₀ hτ_gt1 (by positivity)
        linarith
      set d : ℝ := s * (2 + s)
      have hd_pos : 0 < d := by positivity
      have hd_eq : τ ^ (2 ^ (k - m)) - 1 = d := by
        have hpow_eq : k - m = i.val + 1 := by simp [i]; omega
        rw [hpow_eq, pow_succ, pow_mul]
        simp only [d, s]
        ring
      have hFnext_int : MeasureTheory.Integrable
          (fun ω ↦ quadTrunc ((X i.succ ω - 1) / d)) μ := by
        refine MeasureTheory.Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
        · exact ((continuous_quadTrunc.comp
            ((continuous_id.sub continuous_const).div_const d)).measurable.comp
            (hX_meas i.succ)).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_nonneg (quadTrunc_nonneg _)]
          exact quadTrunc_le_one _
      have hstep_tower :
          μ[ind | m₁] ≤ᵐ[μ] μ[fun ω ↦ quadTrunc ((X i.succ ω - 1) / d) | m₁] := by
        have ht := (MeasureTheory.condExp_condExp_of_le (μ := μ) hm12 hm2 (f := ind)).symm
        have hih_rw : μ[ind | m₂] ≤ᵐ[μ] fun ω ↦ quadTrunc ((X i.succ ω - 1) / d) := by
          simpa [m₂, hsucc, hd_eq] using ih'
        exact ht.le.trans
          (MeasureTheory.condExp_mono (MeasureTheory.integrable_condExp (μ := μ))
            hFnext_int hih_rw)
      have hle_one : μ[fun ω ↦ quadTrunc ((X i.succ ω - 1) / d) | m₁] ≤ᵐ[μ] fun _ ↦ (1 : ℝ) := by
        have h := MeasureTheory.condExp_mono (m := m₁) hFnext_int
          (MeasureTheory.integrable_const (1 : ℝ))
          (Filter.Eventually.of_forall fun ω ↦ quadTrunc_le_one _)
        rw [MeasureTheory.condExp_const hm1 (1 : ℝ)] at h
        exact h
      have hle_sq : μ[fun ω ↦ quadTrunc ((X i.succ ω - 1) / d) | m₁] ≤ᵐ[μ]
          fun ω ↦ 48 * ((X i.castSucc ω - 1) / s) ^ 2 := by
        let g₁ : Ω → ℝ := fun ω ↦ quadTrunc (2 * (X i.castSucc ω - 1) / d)
        let g₂ : Ω → ℝ :=
          fun ω ↦ (8 * Real.sqrt 3 / d) * ((X i.succ ω - 1) - 2 * (X i.castSucc ω - 1))
        have hg1_meas : StronglyMeasurable[m₁] g₁ :=
          ((continuous_quadTrunc.comp
            ((continuous_const.mul (continuous_id.sub continuous_const)).div_const
              d)).measurable.comp
            (measurable_processSigma_of_le X le_rfl)).stronglyMeasurable
        have hg1_int : MeasureTheory.Integrable g₁ μ := by
          refine MeasureTheory.Integrable.of_bound
            (hg1_meas.mono hm1).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (quadTrunc_nonneg _)]
          exact quadTrunc_le_one _
        have hXcur_sub_meas : StronglyMeasurable[m₁] (fun ω ↦ X i.castSucc ω - 1) :=
          ((measurable_processSigma_of_le X le_rfl).sub measurable_const).stronglyMeasurable
        have hXcur_sub_int : MeasureTheory.Integrable (fun ω ↦ X i.castSucc ω - 1) μ :=
          (hX_int i.castSucc).sub (MeasureTheory.integrable_const _)
        have hXnext_sub_int : MeasureTheory.Integrable (fun ω ↦ X i.succ ω - 1) μ :=
          (hX_int i.succ).sub (MeasureTheory.integrable_const _)
        have hg2_int : MeasureTheory.Integrable g₂ μ :=
          (hXnext_sub_int.sub (hXcur_sub_int.const_mul 2)).const_mul _
        have hlip_pw : ∀ ω, quadTrunc ((X i.succ ω - 1) / d) ≤ g₁ ω + g₂ ω := by
          intro ω
          have hnonneg : 0 ≤ 2 * (X i.castSucc ω - 1) / d := by
            have := hX_ge1 i.castSucc ω
            positivity
          have hle : 2 * (X i.castSucc ω - 1) / d ≤ (X i.succ ω - 1) / d :=
            div_le_div_of_nonneg_right (hX_growth i ω) hd_pos.le
          have hlip := quadTrunc_lipschitz_le hnonneg hle
          have hsub : 8 * Real.sqrt 3 *
              ((X i.succ ω - 1) / d - 2 * (X i.castSucc ω - 1) / d) = g₂ ω := by
            simp only [g₂]
            ring
          linarith
        have hc_mono := MeasureTheory.condExp_mono (m := m₁) hFnext_int (hg1_int.add hg2_int)
          (Filter.Eventually.of_forall hlip_pw)
        have hc_add := MeasureTheory.condExp_add hg1_int hg2_int m₁
        have hc_g1 : μ[g₁ | m₁] = g₁ :=
          MeasureTheory.condExp_of_stronglyMeasurable hm1 hg1_meas hg1_int
        have hc_g2 : μ[g₂ | m₁] =ᵐ[μ]
            fun ω ↦ (8 * Real.sqrt 3 / d) *
              ((μ[X i.succ | m₁] ω - 1) - 2 * (X i.castSucc ω - 1)) := by
          have h1 : μ[g₂ | m₁] =ᵐ[μ]
              (8 * Real.sqrt 3 / d) • μ[fun ω ↦ (X i.succ ω - 1) - 2 * (X i.castSucc ω - 1) | m₁] :=
            MeasureTheory.condExp_smul (8 * Real.sqrt 3 / d) _ m₁
          have h2 : μ[fun ω ↦ (X i.succ ω - 1) - 2 * (X i.castSucc ω - 1) | m₁] =ᵐ[μ]
              μ[fun ω ↦ X i.succ ω - 1 | m₁] - μ[fun ω ↦ 2 * (X i.castSucc ω - 1) | m₁] :=
            MeasureTheory.condExp_sub hXnext_sub_int (hXcur_sub_int.const_mul 2) m₁
          have h3 : μ[fun ω ↦ X i.succ ω - 1 | m₁] =ᵐ[μ]
              μ[X i.succ | m₁] - μ[fun _ ↦ (1 : ℝ) | m₁] :=
            MeasureTheory.condExp_sub (hX_int i.succ) (MeasureTheory.integrable_const (1 : ℝ)) m₁
          have h4 : μ[fun _ ↦ (1 : ℝ) | m₁] = fun _ ↦ (1 : ℝ) :=
            MeasureTheory.condExp_const hm1 (1 : ℝ)
          have h5 : μ[fun ω ↦ 2 * (X i.castSucc ω - 1) | m₁] = fun ω ↦ 2 * (X i.castSucc ω - 1) :=
            MeasureTheory.condExp_of_stronglyMeasurable hm1 (hXcur_sub_meas.const_mul 2)
              (hXcur_sub_int.const_mul 2)
          filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3
          simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, h4, h5] at hω1 hω2 hω3
          rw [hω1, hω2, hω3]
        filter_upwards [hc_mono, hc_add, hc_g2, hX_quad i] with ω hωm hωa hωg2 hωq
        have hstep1 : μ[fun ω ↦ quadTrunc ((X i.succ ω - 1) / d) | m₁] ω ≤
            g₁ ω + (8 * Real.sqrt 3 / d) *
              ((μ[X i.succ | m₁] ω - 1) - 2 * (X i.castSucc ω - 1)) := by
          rw [hωa, Pi.add_apply, hc_g1] at hωm
          linarith
        have hstep2 : (μ[X i.succ | m₁] ω - 1) - 2 * (X i.castSucc ω - 1) ≤
            (X i.castSucc ω - 1) ^ 2 := by
          have : (X i.castSucc ω) ^ 2 - 1 - 2 * (X i.castSucc ω - 1) =
              (X i.castSucc ω - 1) ^ 2 := by
            ring
          linarith
        have hstep3 : g₁ ω + (8 * Real.sqrt 3 / d) *
            ((μ[X i.succ | m₁] ω - 1) - 2 * (X i.castSucc ω - 1)) ≤
            g₁ ω + (8 * Real.sqrt 3 / d) * (X i.castSucc ω - 1) ^ 2 := by
          gcongr
        set rω : ℝ := (X i.castSucc ω - 1) / s
        have hrew1 : 2 * (X i.castSucc ω - 1) / d = 2 * rω / (2 + s) := by
          simp only [rω, d]
          field_simp [hs_pos.ne']
        have hrew2 : 8 * Real.sqrt 3 / d * (X i.castSucc ω - 1) ^ 2 =
            8 * Real.sqrt 3 * rω ^ 2 * s / (2 + s) := by
          simp only [rω, d]
          field_simp [hs_pos.ne']
        have halg := one_step_algebra (r := rω) hs_pos
        have hstep4 : g₁ ω + (8 * Real.sqrt 3 / d) * (X i.castSucc ω - 1) ^ 2 ≤ 48 * rω ^ 2 := by
          simp only [g₁]
          rw [hrew1, hrew2]
          exact halg
        exact hstep1.trans (hstep3.trans hstep4)
      have hmin : μ[ind | m₁] ≤ᵐ[μ] fun ω ↦ quadTrunc ((X i.castSucc ω - 1) / s) := by
        filter_upwards [hstep_tower, hle_one, hle_sq] with ω h1 h2 h3
        exact le_min (h1.trans h2) (h1.trans h3)
      simpa [m₁, i, hcast, s] using hmin
  have h0 := hback k le_rfl
  have hle0 : processSigma X 0 ≤ mΩ := processSigma_le hX_meas 0
  have _ : MeasureTheory.SigmaFinite (μ.trim hle0) :=
    (MeasureTheory.isFiniteMeasure_trim hle0).toSigmaFinite
  have h0' : μ[ind | processSigma X 0] ≤ᵐ[μ] fun _ ↦ quadTrunc ((x₀ - 1) / (τ - 1)) := by
    have hidx0 : (⟨k - k, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (by simp)
    filter_upwards [h0] with ω hω
    simpa [hidx0, Nat.sub_self, pow_zero, pow_one, hX₀ ω] using hω
  have hint_ind : ∫ ω, ind ω ∂μ = μ.real E :=
    MeasureTheory.integral_indicator_one hE_meas
  have hint_le : ∫ ω, μ[ind | processSigma X 0] ω ∂μ ≤
      ∫ _ω, quadTrunc ((x₀ - 1) / (τ - 1)) ∂μ :=
    MeasureTheory.integral_mono_ae MeasureTheory.integrable_condExp
      (MeasureTheory.integrable_const _) h0'
  rw [MeasureTheory.integral_condExp hle0, hint_ind, MeasureTheory.integral_const] at hint_le
  have huniv : μ.real Set.univ = 1 := by
    rw [MeasureTheory.measureReal_def, MeasureTheory.measure_univ, ENNReal.toReal_one]
  rw [huniv, one_smul] at hint_le
  exact hint_le.trans (quadTrunc_le_sq _)

/-! ### Lemma 5: JKZ potential evolution along random subspace flags -/

/-- Coset load `f_W(C) = |C ∩ S|` on the quotient `𝔽₂^U ⧸ W`, well-defined because `partialLoad`
is constant on cosets of `W`. -/
private noncomputable def cosetLoad {U : ℕ} (S : Finset (Fin U → ZMod 2))
    (W : Submodule (ZMod 2) (Fin U → ZMod 2)) (q : (Fin U → ZMod 2) ⧸ W) : ℕ :=
  partialLoad S W (Quotient.out q)

private lemma cosetLoad_mkQ {U : ℕ} (S : Finset (Fin U → ZMod 2))
    (W : Submodule (ZMod 2) (Fin U → ZMod 2)) (x : Fin U → ZMod 2) :
    cosetLoad S W (W.mkQ x) = partialLoad S W x := by
  refine partialLoad_eq_of_sub_mem S W ?_
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, sub_eq_zero]
  exact Quotient.out_eq (W.mkQ x)

private lemma partialLoad_stepExtension {U : ℕ} (S : Finset (Fin U → ZMod 2))
    (W : Submodule (ZMod 2) (Fin U → ZMod 2)) (w : {q : (Fin U → ZMod 2) ⧸ W // q ≠ 0})
    (x : Fin U → ZMod 2) :
    partialLoad S ((stepExtensionEquiv W).symm w).val x =
      cosetLoad S W (W.mkQ x) + cosetLoad S W (W.mkQ x + w.val) := by
  classical
  obtain ⟨v, hv⟩ := Submodule.mkQ_surjective W w.val
  have hmk_neg : W.mkQ (-v) = w.val := by
    have hneg_z2 : ∀ c : ZMod 2, -c = c := by decide
    have h2 : (-v : Fin U → ZMod 2) = v := funext fun j ↦ hneg_z2 (v j)
    rw [h2, hv]
  have hcoset2 : cosetLoad S W (W.mkQ x + w.val) = partialLoad S W (x + v) := by
    rw [← hv, ← map_add, cosetLoad_mkQ]
  rw [cosetLoad_mkQ, hcoset2, partialLoad_eq_card_filter, partialLoad_eq_card_filter,
    partialLoad_eq_card_filter]
  have hunion :
      S.filter (fun z ↦ z - x ∈ ((stepExtensionEquiv W).symm w).val) =
        (S.filter fun z ↦ z - x ∈ W) ∪ (S.filter fun z ↦ z - (x + v) ∈ W) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_union, mem_stepExtensionEquiv_symm]
    constructor
    · rintro ⟨hzS, h0 | hw⟩
      · left
        refine ⟨hzS, ?_⟩
        rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
      · right
        refine ⟨hzS, ?_⟩
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply,
          show z - (x + v) = (z - x) - v by abel, map_sub, hw, hv, sub_self]
    · rintro (⟨hzS, h1⟩ | ⟨hzS, h2⟩)
      · refine ⟨hzS, Or.inl ?_⟩
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact h1
      · refine ⟨hzS, Or.inr ?_⟩
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply,
          show z - (x + v) = (z - x) - v by abel, map_sub, sub_eq_zero] at h2
        rw [h2, hv]
  have hdisj : Disjoint (S.filter fun z ↦ z - x ∈ W) (S.filter fun z ↦ z - (x + v) ∈ W) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have h1 : z - x ∈ W := (Finset.mem_filter.mp hz1).2
    have h2 : z - (x + v) ∈ W := (Finset.mem_filter.mp hz2).2
    have hvW : v ∈ W := by
      have : (z - x) - (z - (x + v)) = v := by abel
      rw [← this]
      exact W.sub_mem h1 h2
    apply w.property
    rw [← hv, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hvW
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private lemma card_mkQ_fiber {U : ℕ} (W : Submodule (ZMod 2) (Fin U → ZMod 2))
    (q : (Fin U → ZMod 2) ⧸ W) [DecidablePred fun x : Fin U → ZMod 2 ↦ W.mkQ x = q] :
    (Finset.univ.filter (fun x : Fin U → ZMod 2 ↦ W.mkQ x = q)).card =
      2 ^ Module.finrank (ZMod 2) W := by
  obtain ⟨x₀, rfl⟩ := Submodule.mkQ_surjective W q
  let e : W ≃ {x : Fin U → ZMod 2 // W.mkQ x = W.mkQ x₀} :=
    { toFun := fun v ↦ ⟨x₀ + v.val, by
        rw [map_add, Submodule.mkQ_apply W v.val,
          (Submodule.Quotient.mk_eq_zero W).mpr v.property, add_zero]⟩
      invFun := fun x ↦ ⟨x.val - x₀, by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, x.property,
          sub_self]⟩
      left_inv := fun v ↦ Subtype.ext (add_sub_cancel_left x₀ v.val)
      right_inv := fun x ↦ Subtype.ext (add_sub_cancel x₀ x.val) }
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_congr e,
    natCard_eq_two_pow_finrank]

private lemma subspacePotential_eq_quotient_avg {U : ℕ} (S : Finset (Fin U → ZMod 2)) (b : ℝ)
    (W : Submodule (ZMod 2) (Fin U → ZMod 2)) :
    let _ : Fintype ((Fin U → ZMod 2) ⧸ W) := Fintype.ofFinite _
    subspacePotential S b W =
      ((2 : ℝ) ^ (U - Module.finrank (ZMod 2) W))⁻¹ *
        ∑ q : (Fin U → ZMod 2) ⧸ W, b ^ cosetLoad S W q := by
  classical
  dsimp only
  let _ : Fintype ((Fin U → ZMod 2) ⧸ W) := Fintype.ofFinite _
  rw [subspacePotential_eq]
  have hsum_eq :
      ∑ x : Fin U → ZMod 2, b ^ partialLoad S W x =
        (2 : ℝ) ^ Module.finrank (ZMod 2) W *
          ∑ q : (Fin U → ZMod 2) ⧸ W, b ^ cosetLoad S W q := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x ↦ W.mkQ x) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hconst : ∑ x ∈ Finset.univ.filter (fun x ↦ W.mkQ x = q), b ^ partialLoad S W x =
        ∑ _x ∈ Finset.univ.filter (fun x ↦ W.mkQ x = q), b ^ cosetLoad S W q := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [← cosetLoad_mkQ S W x, (Finset.mem_filter.mp hx).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, card_mkQ_fiber W q, Nat.cast_pow, Nat.cast_ofNat]
  rw [hsum_eq]
  have hle : Module.finrank (ZMod 2) W ≤ U := by
    have h := Submodule.finrank_le W
    rwa [Module.finrank_fin_fun] at h
  have hpow : (2 : ℝ) ^ U = (2 : ℝ) ^ (U - Module.finrank (ZMod 2) W) *
      (2 : ℝ) ^ Module.finrank (ZMod 2) W := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hne : (2 : ℝ) ^ Module.finrank (ZMod 2) W ≠ 0 := by positivity
  rw [hpow]
  field_simp [hne]

/-- **Lemma 5 (deterministic growth part, `lem:potential-evolution`)**: Along any subspace flag
`V : SubspaceFlag U k` and any base `b > 1`, the exponential potential satisfies
`Φ_{i+1} - 1 ≥ 2 (Φ_i - 1)`. -/
theorem potential_evolution_growth {U k : ℕ} (S : Finset (Fin U → ZMod 2)) {b : ℝ} (hb : 1 < b)
    (i : Fin k) (V : SubspaceFlag U k) :
    2 * (potential S b i.castSucc V - 1) ≤ potential S b i.succ V - 1 := by
  classical
  set W := V.subspace i.castSucc
  set W' := V.subspace i.succ
  have hWle : W ≤ W' := V.mono i
  have hWdim : Module.finrank (ZMod 2) W' = Module.finrank (ZMod 2) W + 1 := by
    rw [V.finrank_eq i.succ, V.finrank_eq i.castSucc, Fin.val_succ, Fin.val_castSucc]
  let w := stepExtensionEquiv W ⟨W', hWle, hWdim⟩
  have hW'_eq : ((stepExtensionEquiv W).symm w).val = W' :=
    congrArg Subtype.val ((stepExtensionEquiv W).symm_apply_apply ⟨W', hWle, hWdim⟩)
  let _ : Fintype ((Fin U → ZMod 2) ⧸ W) := Fintype.ofFinite _
  have hqcard : Fintype.card ((Fin U → ZMod 2) ⧸ W) = 2 ^ (U - Module.finrank (ZMod 2) W) := by
    rw [← Nat.card_eq_fintype_card, natCard_eq_two_pow_finrank]
    have hsum := Submodule.finrank_quotient_add_finrank W
    rw [Module.finrank_fin_fun] at hsum
    congr 1
    omega
  have hpot_next :
      subspacePotential S b W' =
        ((2 : ℝ) ^ (U - Module.finrank (ZMod 2) W))⁻¹ *
          ∑ q : (Fin U → ZMod 2) ⧸ W, b ^ (cosetLoad S W q + cosetLoad S W (q + w.val)) := by
    have hsum :
        ∑ x : Fin U → ZMod 2, b ^ partialLoad S W' x =
          (2 : ℝ) ^ Module.finrank (ZMod 2) W *
            ∑ q : (Fin U → ZMod 2) ⧸ W, b ^ (cosetLoad S W q + cosetLoad S W (q + w.val)) := by
      have hpw : ∀ x : Fin U → ZMod 2,
          partialLoad S W' x = cosetLoad S W (W.mkQ x) + cosetLoad S W (W.mkQ x + w.val) := by
        intro x
        rw [← hW'_eq]
        exact partialLoad_stepExtension S W w x
      simp_rw [hpw]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x ↦ W.mkQ x) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hconst :
          ∑ x ∈ Finset.univ.filter (fun x ↦ W.mkQ x = q),
            b ^ (cosetLoad S W (W.mkQ x) + cosetLoad S W (W.mkQ x + w.val)) =
          ∑ _x ∈ Finset.univ.filter (fun x ↦ W.mkQ x = q),
            b ^ (cosetLoad S W q + cosetLoad S W (q + w.val)) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [(Finset.mem_filter.mp hx).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, card_mkQ_fiber W q, Nat.cast_pow, Nat.cast_ofNat]
    rw [subspacePotential_eq, hsum]
    have hle : Module.finrank (ZMod 2) W ≤ U := by
      have h := Submodule.finrank_le W
      rwa [Module.finrank_fin_fun] at h
    have hpow : (2 : ℝ) ^ U = (2 : ℝ) ^ (U - Module.finrank (ZMod 2) W) *
        (2 : ℝ) ^ Module.finrank (ZMod 2) W := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    have hne : (2 : ℝ) ^ Module.finrank (ZMod 2) W ≠ 0 := by positivity
    rw [hpow]
    field_simp [hne]
  set N : ℝ := (2 : ℝ) ^ (U - Module.finrank (ZMod 2) W)
  have hN_pos : 0 < N := by positivity
  have hpot_cur : subspacePotential S b W = N⁻¹ * ∑ q : (Fin U → ZMod 2) ⧸ W, b ^ cosetLoad S W q :=
    subspacePotential_eq_quotient_avg S b W
  have h1_eq : (1 : ℝ) = N⁻¹ * ∑ _q : (Fin U → ZMod 2) ⧸ W, (1 : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, hqcard, nsmul_eq_mul, mul_one, Nat.cast_pow,
      Nat.cast_ofNat, inv_mul_cancel₀ hN_pos.ne']
  have hshift :
      ∑ q : (Fin U → ZMod 2) ⧸ W, (b ^ cosetLoad S W (q + w.val) - 1) =
        ∑ q : (Fin U → ZMod 2) ⧸ W, (b ^ cosetLoad S W q - 1) :=
    Equiv.sum_comp (Equiv.addRight w.val) (fun q ↦ b ^ cosetLoad S W q - 1)
  have hpw_ineq : ∀ q : (Fin U → ZMod 2) ⧸ W,
      (b ^ cosetLoad S W q - 1) + (b ^ cosetLoad S W (q + w.val) - 1) ≤
        b ^ (cosetLoad S W q + cosetLoad S W (q + w.val)) - 1 := by
    intro q
    have h1 : 1 ≤ b ^ cosetLoad S W q := one_le_pow₀ hb.le
    have h2 : 1 ≤ b ^ cosetLoad S W (q + w.val) := one_le_pow₀ hb.le
    rw [pow_add]
    nlinarith
  have hsum_ineq :
      2 * ∑ q : (Fin U → ZMod 2) ⧸ W, (b ^ cosetLoad S W q - 1) ≤
        ∑ q : (Fin U → ZMod 2) ⧸ W, (b ^ (cosetLoad S W q + cosetLoad S W (q + w.val)) - 1) := by
    calc 2 * ∑ q : (Fin U → ZMod 2) ⧸ W, (b ^ cosetLoad S W q - 1)
        = (∑ q : (Fin U → ZMod 2) ⧸ W, (b ^ cosetLoad S W q - 1)) +
          (∑ q : (Fin U → ZMod 2) ⧸ W, (b ^ cosetLoad S W (q + w.val) - 1)) := by
          rw [hshift, two_mul]
      _ = ∑ q : (Fin U → ZMod 2) ⧸ W,
            ((b ^ cosetLoad S W q - 1) + (b ^ cosetLoad S W (q + w.val) - 1)) :=
          (Finset.sum_add_distrib).symm
      _ ≤ ∑ q : (Fin U → ZMod 2) ⧸ W,
            (b ^ (cosetLoad S W q + cosetLoad S W (q + w.val)) - 1) :=
          Finset.sum_le_sum fun q _ ↦ hpw_ineq q
  simp only [potential_eq]
  rw [hpot_cur, hpot_next]
  conv_lhs => rw [h1_eq]
  conv_rhs => rw [h1_eq]
  rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left hsum_ineq (inv_nonneg.mpr hN_pos.le)

private lemma sum_stepExtensions_subspacePotential_le {U : ℕ} (S : Finset (Fin U → ZMod 2))
    (b : ℝ) (W : Submodule (ZMod 2) (Fin U → ZMod 2)) (hdim : Module.finrank (ZMod 2) W < U) :
    let _ : Fintype {W' : Submodule (ZMod 2) (Fin U → ZMod 2) //
      W ≤ W' ∧ Module.finrank (ZMod 2) W' = Module.finrank (ZMod 2) W + 1} := Fintype.ofFinite _
    ∑ W' : {W' : Submodule (ZMod 2) (Fin U → ZMod 2) //
        W ≤ W' ∧ Module.finrank (ZMod 2) W' = Module.finrank (ZMod 2) W + 1},
        subspacePotential S b W'.val ≤
      ((2 ^ (U - Module.finrank (ZMod 2) W) - 1 : ℕ) : ℝ) * (subspacePotential S b W) ^ 2 := by
  classical
  dsimp only
  let _ : Fintype {W' : Submodule (ZMod 2) (Fin U → ZMod 2) //
    W ≤ W' ∧ Module.finrank (ZMod 2) W' = Module.finrank (ZMod 2) W + 1} := Fintype.ofFinite _
  let _ : Fintype ((Fin U → ZMod 2) ⧸ W) := Fintype.ofFinite _
  let _ : Fintype {w : (Fin U → ZMod 2) ⧸ W // w ≠ 0} := Fintype.ofFinite _
  set Nnat : ℕ := 2 ^ (U - Module.finrank (ZMod 2) W)
  have hNnat_ge2 : 2 ≤ Nnat := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (U - Module.finrank (ZMod 2) W) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hqcard : Fintype.card ((Fin U → ZMod 2) ⧸ W) = Nnat := by
    rw [← Nat.card_eq_fintype_card, natCard_eq_two_pow_finrank]
    have hsum := Submodule.finrank_quotient_add_finrank W
    rw [Module.finrank_fin_fun] at hsum
    congr 1
    omega
  let a : ((Fin U → ZMod 2) ⧸ W) → ℝ := fun q ↦ b ^ cosetLoad S W q
  have hpotW : subspacePotential S b W = (Nnat : ℝ)⁻¹ * ∑ q, a q := by
    simpa [Nnat, a] using subspacePotential_eq_quotient_avg S b W
  have hpot_step : ∀ w : {q : (Fin U → ZMod 2) ⧸ W // q ≠ 0},
      subspacePotential S b ((stepExtensionEquiv W).symm w).val =
        (Nnat : ℝ)⁻¹ * ∑ q : (Fin U → ZMod 2) ⧸ W, a q * a (q + w.val) := by
    intro w
    have hsum :
        ∑ x : Fin U → ZMod 2, b ^ partialLoad S ((stepExtensionEquiv W).symm w).val x =
          (2 : ℝ) ^ Module.finrank (ZMod 2) W *
            ∑ q : (Fin U → ZMod 2) ⧸ W, a q * a (q + w.val) := by
      have hpw : ∀ x : Fin U → ZMod 2,
          b ^ partialLoad S ((stepExtensionEquiv W).symm w).val x =
            a (W.mkQ x) * a (W.mkQ x + w.val) := by
        intro x
        rw [partialLoad_stepExtension S W w x, pow_add]
      simp_rw [hpw]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x ↦ W.mkQ x) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hconst :
          ∑ x ∈ Finset.univ.filter (fun x ↦ W.mkQ x = q), a (W.mkQ x) * a (W.mkQ x + w.val) =
          ∑ _x ∈ Finset.univ.filter (fun x ↦ W.mkQ x = q), a q * a (q + w.val) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [(Finset.mem_filter.mp hx).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, card_mkQ_fiber W q, Nat.cast_pow, Nat.cast_ofNat]
    rw [subspacePotential_eq, hsum]
    have hpow : (2 : ℝ) ^ U = (Nnat : ℝ) * (2 : ℝ) ^ Module.finrank (ZMod 2) W := by
      simp only [Nnat, Nat.cast_pow, Nat.cast_ofNat]
      rw [← pow_add, Nat.sub_add_cancel hdim.le]
    have hne : (2 : ℝ) ^ Module.finrank (ZMod 2) W ≠ 0 := by positivity
    rw [hpow]
    field_simp [hne]
  have hsum_reindex :
      ∑ W' : {W' : Submodule (ZMod 2) (Fin U → ZMod 2) //
          W ≤ W' ∧ Module.finrank (ZMod 2) W' = Module.finrank (ZMod 2) W + 1},
          subspacePotential S b W'.val =
        (Nnat : ℝ)⁻¹ * ∑ w : {q : (Fin U → ZMod 2) ⧸ W // q ≠ 0},
          ∑ q : (Fin U → ZMod 2) ⧸ W, a q * a (q + w.val) := by
    rw [← Equiv.sum_comp (stepExtensionEquiv W).symm]
    simp_rw [hpot_step]
    rw [← Finset.mul_sum]
  have hdouble :
      ∑ w : {q : (Fin U → ZMod 2) ⧸ W // q ≠ 0},
        ∑ q : (Fin U → ZMod 2) ⧸ W, a q * a (q + w.val) =
      (∑ q : (Fin U → ZMod 2) ⧸ W, a q) ^ 2 - ∑ q : (Fin U → ZMod 2) ⧸ W, a q ^ 2 := by
    rw [Finset.sum_comm]
    have hinner : ∀ q : (Fin U → ZMod 2) ⧸ W,
        ∑ w : {w : (Fin U → ZMod 2) ⧸ W // w ≠ 0}, a q * a (q + w.val) =
          a q * (∑ d : (Fin U → ZMod 2) ⧸ W, a d) - a q ^ 2 := by
      intro q
      rw [← Finset.mul_sum]
      have hfull : ∑ w : (Fin U → ZMod 2) ⧸ W, a (q + w) =
          a (q + 0) + ∑ w ∈ Finset.univ.erase (0 : (Fin U → ZMod 2) ⧸ W), a (q + w) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ 0)).symm
      have hsub_eq :
          ∑ w : {w : (Fin U → ZMod 2) ⧸ W // w ≠ 0}, a (q + w.val) =
            ∑ w ∈ Finset.univ.erase (0 : (Fin U → ZMod 2) ⧸ W), a (q + w) :=
        (Finset.sum_subtype (Finset.univ.erase (0 : (Fin U → ZMod 2) ⧸ W))
          (p := fun w : (Fin U → ZMod 2) ⧸ W ↦ w ≠ 0) (fun w ↦ by simp)
          (fun w ↦ a (q + w))).symm
      have hshift : ∑ w : (Fin U → ZMod 2) ⧸ W, a (q + w) =
          ∑ d : (Fin U → ZMod 2) ⧸ W, a d :=
        Equiv.sum_comp (Equiv.addLeft q) a
      rw [hsub_eq]
      have hdiff : ∑ w ∈ Finset.univ.erase (0 : (Fin U → ZMod 2) ⧸ W), a (q + w) =
          (∑ d : (Fin U → ZMod 2) ⧸ W, a d) - a q := by
        rw [add_zero] at hfull
        linarith
      rw [hdiff]
      ring
    simp_rw [hinner, Finset.sum_sub_distrib, ← Finset.sum_mul, ← sq]
  have hcs : (∑ q : (Fin U → ZMod 2) ⧸ W, a q) ^ 2 ≤
      (Nnat : ℝ) * ∑ q : (Fin U → ZMod 2) ⧸ W, a q ^ 2 := by
    have h := Finset.sq_expect_le_expect_sq (Finset.univ : Finset ((Fin U → ZMod 2) ⧸ W)) a
    rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Finset.card_univ, hqcard] at h
    have hNpos : (0 : ℝ) < (Nnat : ℝ) := by positivity
    rw [div_pow, div_le_div_iff₀ (pow_pos hNpos 2) hNpos] at h
    nlinarith
  have hNpos : (0 : ℝ) < (Nnat : ℝ) := by positivity
  have hNsub : ((Nnat - 1 : ℕ) : ℝ) = (Nnat : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Nnat), Nat.cast_one]
  rw [hsum_reindex, hdouble, hpotW, hNsub]
  have hmul_cs : (Nnat : ℝ) * ((∑ q, a q) ^ 2 - ∑ q, a q ^ 2) ≤
      ((Nnat : ℝ) - 1) * (∑ q, a q) ^ 2 := by
    nlinarith
  have hdiv : ((∑ q, a q) ^ 2 - ∑ q, a q ^ 2) / (Nnat : ℝ) ≤
      ((Nnat : ℝ) - 1) * ((Nnat : ℝ)⁻¹ * ∑ q, a q) ^ 2 := by
    rw [div_le_iff₀ hNpos]
    have hrhs : ((Nnat : ℝ) - 1) * ((Nnat : ℝ)⁻¹ * ∑ q, a q) ^ 2 * (Nnat : ℝ) =
        ((Nnat : ℝ) - 1) * (∑ q, a q) ^ 2 / (Nnat : ℝ) := by
      field_simp [hNpos.ne']
    rw [hrhs, le_div_iff₀ hNpos]
    linarith
  simpa [div_eq_inv_mul] using hdiv

private lemma condExp_le_of_forall_setIntegral_le {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    (hm : m ≤ m₀) {g h : Ω → ℝ}
    (hg : MeasureTheory.Integrable g μ)
    (hh_meas : StronglyMeasurable[m] h) (hh_int : MeasureTheory.Integrable h μ)
    (hle : ∀ s, MeasurableSet[m] s → ∫ x in s, g x ∂μ ≤ ∫ x in s, h x ∂μ) :
    μ[g | m] ≤ᵐ[μ] h := by
  have _ : MeasureTheory.SigmaFinite (μ.trim hm) :=
    (MeasureTheory.isFiniteMeasure_trim hm).toSigmaFinite
  let u := μ[g | m]
  have hu_meas : StronglyMeasurable[m] u := MeasureTheory.stronglyMeasurable_condExp
  have hu_int : MeasureTheory.Integrable u μ := MeasureTheory.integrable_condExp
  let s : Set Ω := {x | h x < u x}
  have hs : MeasurableSet[m] s := measurableSet_lt hh_meas.measurable hu_meas.measurable
  have hs0 : MeasurableSet s := hm s hs
  by_contra hnot
  have hμs_pos : μ s ≠ 0 := by
    intro h0
    apply hnot
    have hae : ∀ᵐ x ∂μ, x ∉ s := MeasureTheory.ae_iff.mpr (by simpa [s] using h0)
    filter_upwards [hae] with x hx
    exact not_lt.mp hx
  have hpos_int : 0 < ∫ x in s, (u x - h x) ∂μ := by
    have hnonneg : 0 ≤ᵐ[μ.restrict s] fun x ↦ u x - h x := by
      filter_upwards [MeasureTheory.ae_restrict_mem hs0] with x hx
      exact sub_nonneg.mpr (le_of_lt hx)
    have hint_diff : MeasureTheory.IntegrableOn (fun x ↦ u x - h x) s μ :=
      (hu_int.sub hh_int).integrableOn
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae hnonneg hint_diff]
    have hsub : s ⊆ Function.support (fun x ↦ u x - h x) := by
      intro x hx
      exact sub_ne_zero.mpr (ne_of_gt hx)
    have hμ_ge : μ s ≤ (μ.restrict s) (Function.support fun x ↦ u x - h x) := by
      rw [← MeasureTheory.Measure.restrict_apply_self μ s]
      exact MeasureTheory.measure_mono hsub
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hμs_pos) hμ_ge
  have hle_zero : ∫ x in s, (u x - h x) ∂μ ≤ 0 := by
    rw [MeasureTheory.integral_sub hu_int.integrableOn hh_int.integrableOn,
      MeasureTheory.setIntegral_condExp hm hg hs]
    linarith [hle s hs]
  linarith

/-- **Lemma 5 (conditional expectation part, `lem:potential-evolution`)**: Under the uniform
distribution on partial subspace flags `SubspaceFlag U k` (`k ≤ U`), the exponential potential
satisfies `𝔼[Φ_{i+1} | Φ_0, ..., Φ_i] ≤ Φ_i²` almost everywhere for every `0 ≤ i < k`. -/
theorem potential_evolution_condExp {U k : ℕ} (hkU : k ≤ U) (S : Finset (Fin U → ZMod 2))
    (b : ℝ) (i : Fin k) :
    ((uniformFlag U k hkU).toMeasure)[potential S b i.succ |
        processSigma (fun j ↦ potential S b j) i.castSucc] ≤ᵐ[(uniformFlag U k hkU).toMeasure]
      fun V ↦ (potential S b i.castSucc V) ^ 2 := by
  classical
  let μ := (uniformFlag U k hkU).toMeasure
  let _ : Fintype (SubspaceFlag U k) := Fintype.ofFinite _
  have hm : processSigma (fun j ↦ potential S b j) i.castSucc ≤
      (inferInstance : MeasurableSpace (SubspaceFlag U k)) :=
    fun _ _ ↦ MeasurableSet.of_discrete
  have hsq_meas : StronglyMeasurable[processSigma (fun j ↦ potential S b j) i.castSucc]
      (fun V ↦ (potential S b i.castSucc V) ^ 2) :=
    ((measurable_processSigma_of_le (fun j ↦ potential S b j) le_rfl).pow_const
      2).stronglyMeasurable
  refine condExp_le_of_forall_setIntegral_le hm (MeasureTheory.Integrable.of_finite)
    hsq_meas (MeasureTheory.Integrable.of_finite) fun s hs ↦ ?_
  -- Express both set integrals as finite sums over flags in `s`
  have hint_eq : ∀ f : SubspaceFlag U k → ℝ,
      ∫ V in s, f V ∂μ =
        ((Nat.card (SubspaceFlag U k) : ℝ))⁻¹ *
          ∑ V ∈ Finset.univ.filter (fun V : SubspaceFlag U k ↦ V ∈ s), f V := by
    intro f
    rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
    have hmeas_sing : ∀ V : SubspaceFlag U k,
        (μ.restrict s).real {V} = if V ∈ s then ((Nat.card (SubspaceFlag U k) : ℝ))⁻¹ else 0 := by
      intro V
      rw [MeasureTheory.measureReal_def,
        MeasureTheory.Measure.restrict_apply (MeasurableSet.of_discrete : MeasurableSet {V})]
      by_cases hV : V ∈ s
      · have hinter : ({V} : Set (SubspaceFlag U k)) ∩ s = {V} := by
          ext x; simp [hV]
        rw [hinter, PMF.toMeasure_apply_singleton _ _
            (MeasurableSet.of_discrete : MeasurableSet {V}),
          uniformFlag_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
        simp only [hV, ↓reduceIte]
      · have hinter : ({V} : Set (SubspaceFlag U k)) ∩ s = ∅ := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false, not_and]; rintro rfl; exact hV
        rw [hinter, MeasureTheory.measure_empty, ENNReal.toReal_zero]
        simp only [hV, ↓reduceIte]
    simp_rw [hmeas_sing, smul_eq_mul, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun V _ ↦ ?_
    split_ifs <;> ring
  rw [hint_eq (potential S b i.succ), hint_eq (fun V ↦ (potential S b i.castSucc V) ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- Partition `s` into prefix fibers `(V 0, ..., V i)`
  let pref : SubspaceFlag U k → (Fin (i.val + 1) → Submodule (ZMod 2) (Fin U → ZMod 2)) :=
    fun V j ↦ V.subspace ⟨j.val, by omega⟩
  have hconst_on_fiber : ∀ V₁ V₂ : SubspaceFlag U k, pref V₁ = pref V₂ → (V₁ ∈ s ↔ V₂ ∈ s) := by
    have hle_comap : processSigma (fun j ↦ potential S b j) i.castSucc ≤
        MeasurableSpace.comap pref ⊤ := by
      refine iSup_le fun j ↦ ?_
      intro t ht
      rcases ht with ⟨u, _, rfl⟩
      have hji : j.val.val < i.val + 1 := by
        have hle : j.val.val ≤ i.val := j.property
        omega
      refine ⟨{p | subspacePotential S b (p ⟨j.val.val, hji⟩) ∈ u}, trivial, ?_⟩
      ext V
      simp [pref, potential_eq]
    rcases hle_comap s hs with ⟨T, _, rfl⟩
    intro V₁ V₂ hpref
    simp [hpref]
  let _ : Fintype (Fin (i.val + 1) → Submodule (ZMod 2) (Fin U → ZMod 2)) := Fintype.ofFinite _
  rw [← Finset.sum_fiberwise_of_maps_to (g := pref) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _),
    ← Finset.sum_fiberwise_of_maps_to (g := pref) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  by_cases hne : (Finset.univ.filter (fun V : SubspaceFlag U k ↦ V ∈ s ∧ pref V = p)).Nonempty
  · obtain ⟨V₀, hV₀⟩ := hne
    have hV₀_s : V₀ ∈ s := (Finset.mem_filter.mp hV₀).2.1
    have hV₀_p : pref V₀ = p := (Finset.mem_filter.mp hV₀).2.2
    have hfilt_eq :
        (Finset.univ.filter (fun V : SubspaceFlag U k ↦ V ∈ s)).filter (fun V ↦ pref V = p) =
          Finset.univ.filter (fun V : SubspaceFlag U k ↦ pref V = p) := by
      ext V
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun hp ↦ ⟨(hconst_on_fiber V V₀ (hp.trans hV₀_p.symm)).mpr hV₀_s, hp⟩⟩
    rw [hfilt_eq]
    set W := p (Fin.last i.val)
    have hW_eq : W = V₀.subspace i.castSucc := by
      dsimp only [W]
      rw [← hV₀_p]
      rfl
    have hW_dim : Module.finrank (ZMod 2) W = i.val := by
      rw [hW_eq, V₀.finrank_eq i.castSucc, Fin.val_castSucc]
    have hp_mono : ∀ j : Fin i.val, p j.castSucc ≤ p j.succ := by
      intro j
      rw [← hV₀_p]
      exact V₀.subspace_mono (by simp [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ])
    have hp_dim : ∀ j : Fin (i.val + 1), Module.finrank (ZMod 2) (p j) = j.val := by
      intro j
      rw [← hV₀_p]
      exact V₀.finrank_eq ⟨j.val, by omega⟩
    let Ext := {W' : Submodule (ZMod 2) (Fin U → ZMod 2) //
      W ≤ W' ∧ Module.finrank (ZMod 2) W' = Module.finrank (ZMod 2) W + 1}
    let _ : Fintype Ext := Fintype.ofFinite Ext
    set M := Nat.card (SubspaceFlag (U - (i.val + 1)) (k - (i.val + 1)))
    have hstep_card : ∀ W' : Ext,
        (Finset.univ.filter
          (fun V : SubspaceFlag U k ↦ pref V = p ∧ V.subspace i.succ = W'.val)).card = M := by
      intro W'
      have hdim' : Module.finrank (ZMod 2) W'.val = i.val + 1 := by
        rw [W'.property.2, hW_dim]
      have hcnt := natCard_flag_suffix i p hp_mono hp_dim W'.val W'.property.1 hdim'
      dsimp only [M]
      rw [← hcnt, Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext V
      simp [pref, funext_iff]
    -- Group fiber over `p` by `V.subspace i.succ : Ext`
    have hlhs_group :
        ∑ V ∈ Finset.univ.filter (fun V : SubspaceFlag U k ↦ pref V = p), potential S b i.succ V =
          (M : ℝ) * ∑ W' : Ext, subspacePotential S b W'.val := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun V : SubspaceFlag U k ↦ V.subspace i.succ)
        (t := (Finset.univ : Finset Ext).map ⟨Subtype.val, Subtype.val_injective⟩)
        (fun V hV ↦ by
          rw [Finset.mem_map]
          have hVi : V.subspace i.castSucc = W :=
            congr_fun (Finset.mem_filter.mp hV).2 (Fin.last i.val)
          exact ⟨⟨V.subspace i.succ, hVi ▸ V.mono i,
            by rw [V.finrank_eq i.succ, hW_dim, Fin.val_succ]⟩, Finset.mem_univ _, rfl⟩)]
      rw [Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun W' _ ↦ ?_
      have hfilt2 :
          (Finset.univ.filter (fun V : SubspaceFlag U k ↦ pref V = p)).filter
              (fun V ↦ V.subspace i.succ = W'.val) =
            Finset.univ.filter
              (fun V : SubspaceFlag U k ↦ pref V = p ∧ V.subspace i.succ = W'.val) := by
        ext V; simp
      simp only [Function.Embedding.coeFn_mk]
      rw [hfilt2]
      have hconst :
          ∑ V ∈ Finset.univ.filter
              (fun V : SubspaceFlag U k ↦ pref V = p ∧ V.subspace i.succ = W'.val),
              potential S b i.succ V =
            ∑ _V ∈ Finset.univ.filter
              (fun V : SubspaceFlag U k ↦ pref V = p ∧ V.subspace i.succ = W'.val),
              subspacePotential S b W'.val := by
        refine Finset.sum_congr rfl fun V hV ↦ ?_
        simp only [potential_eq, (Finset.mem_filter.mp hV).2.2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, hstep_card W']
    have hrhs_group :
        ∑ V ∈ Finset.univ.filter (fun V : SubspaceFlag U k ↦ pref V = p),
            (potential S b i.castSucc V) ^ 2 =
          (M : ℝ) * ((2 ^ (U - Module.finrank (ZMod 2) W) - 1 : ℕ) : ℝ) *
            (subspacePotential S b W) ^ 2 := by
      have hconst :
          ∑ V ∈ Finset.univ.filter (fun V : SubspaceFlag U k ↦ pref V = p),
              (potential S b i.castSucc V) ^ 2 =
            ∑ _V ∈ Finset.univ.filter (fun V : SubspaceFlag U k ↦ pref V = p),
              (subspacePotential S b W) ^ 2 := by
        refine Finset.sum_congr rfl fun V hV ↦ ?_
        have hVi : V.subspace i.castSucc = W :=
          congr_fun (Finset.mem_filter.mp hV).2 (Fin.last i.val)
        simp only [potential_eq, hVi]
      have hcard_p : (Finset.univ.filter (fun V : SubspaceFlag U k ↦ pref V = p)).card =
          M * (2 ^ (U - Module.finrank (ZMod 2) W) - 1) := by
        have hsum_card :
            (Finset.univ.filter (fun V : SubspaceFlag U k ↦ pref V = p)).card =
              ∑ W' : Ext,
                (Finset.univ.filter (fun V : SubspaceFlag U k ↦
                  pref V = p ∧ V.subspace i.succ = W'.val)).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext V
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
            constructor
            · intro hp
              have hVi : V.subspace i.castSucc = W := congr_fun hp (Fin.last i.val)
              exact ⟨⟨V.subspace i.succ, hVi ▸ V.mono i,
                by rw [V.finrank_eq i.succ, hW_dim, Fin.val_succ]⟩, hp, rfl⟩
            · rintro ⟨_, hp, _⟩
              exact hp
          · intro W₁ _ W₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro V hV1 hV2
            apply hne
            exact Subtype.ext
              ((Finset.mem_filter.mp hV1).2.2.symm.trans (Finset.mem_filter.mp hV2).2.2)
        have hExt_card : Fintype.card Ext = 2 ^ (U - Module.finrank (ZMod 2) W) - 1 := by
          rw [← Nat.card_eq_fintype_card, Nat.card_congr (stepExtensionEquiv W)]
          let _ : Fintype ((Fin U → ZMod 2) ⧸ W) := Fintype.ofFinite _
          have hq : Fintype.card ((Fin U → ZMod 2) ⧸ W) = 2 ^ (U - Module.finrank (ZMod 2) W) := by
            rw [← Nat.card_eq_fintype_card, natCard_eq_two_pow_finrank]
            have hsum := Submodule.finrank_quotient_add_finrank W
            rw [Module.finrank_fin_fun] at hsum
            congr 1; omega
          have hsplit := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset ((Fin U → ZMod 2) ⧸ W))) (p := fun q ↦ q = 0)
          have h0 : (Finset.univ.filter (fun q : (Fin U → ZMod 2) ⧸ W ↦ q = 0)).card = 1 := by
            have : Finset.univ.filter (fun q : (Fin U → ZMod 2) ⧸ W ↦ q = 0) = {0} := by
              ext q; simp
            rw [this, Finset.card_singleton]
          have hne0 : (Finset.univ.filter (fun q : (Fin U → ZMod 2) ⧸ W ↦ q ≠ 0)).card =
              Nat.card {q : (Fin U → ZMod 2) ⧸ W // q ≠ 0} := by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          rw [Finset.card_univ, hq, h0, hne0] at hsplit
          omega
        rw [hsum_card]
        simp_rw [hstep_card]
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hExt_card, mul_comm]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, hcard_p, Nat.cast_mul, mul_assoc]
    rw [hlhs_group, hrhs_group, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg M)
    exact sum_stepExtensions_subspacePotential_le S b W (by omega)
  · have hempty :
        (Finset.univ.filter (fun V : SubspaceFlag U k ↦ V ∈ s)).filter
          (fun V ↦ pref V = p) = ∅ := by
      rw [Finset.filter_filter]
      exact Finset.not_nonempty_iff_eq_empty.mp hne
    simp [hempty]

/-! ### Lemma 7: Heavy bin implies large potential -/

/-- **Lemma 7 (`lem:heavy-bin-potential`)**: If a surjective linear map `H : 𝔽₂^U → 𝔽₂^ℓ` has some
fiber containing at least `T` elements of `S`, then for any base `b > 1`,
`Φ_{ker H}(S, b) ≥ b^T / 2^ℓ`. -/
theorem heavy_bin_potential {U ℓ : ℕ} (S : Finset (Fin U → ZMod 2)) {b T : ℝ} (hb : 1 < b)
    (H : (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) (hH : Function.Surjective H)
    (y : Fin ℓ → ZMod 2) (hy : T ≤ (bucketLoad S H y : ℝ)) :
    b ^ T / (2 : ℝ) ^ ℓ ≤ subspacePotential S b (LinearMap.ker H) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hH y
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker H) = U - ℓ := by
    have hrk := LinearMap.finrank_range_add_finrank_ker H
    rw [LinearMap.range_eq_top.mpr hH, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hrk
    omega
  have hℓU : ℓ ≤ U := by
    have hrk := LinearMap.finrank_range_add_finrank_ker H
    rw [LinearMap.range_eq_top.mpr hH, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hrk
    omega
  let fiber := Finset.univ.filter (fun z : Fin U → ZMod 2 ↦ H z = y)
  have hfiber_card : fiber.card = 2 ^ (U - ℓ) := by
    let e : LinearMap.ker H ≃ {z : Fin U → ZMod 2 // H z = y} :=
      { toFun := fun v ↦
          ⟨x₀ + v.val, by rw [map_add, hx₀, LinearMap.mem_ker.mp v.property, add_zero]⟩
        invFun := fun z ↦
          ⟨z.val - x₀, by rw [LinearMap.mem_ker, map_sub, z.property, hx₀, sub_self]⟩
        left_inv := fun v ↦ Subtype.ext (add_sub_cancel_left x₀ v.val)
        right_inv := fun z ↦ Subtype.ext (add_sub_cancel x₀ z.val) }
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_congr e,
      natCard_eq_two_pow_finrank, hker_dim]
  have hterm_ge : ∀ z ∈ fiber, b ^ T ≤ b ^ partialLoad S (LinearMap.ker H) z := by
    intro z hz
    have hHz : H z = y := (Finset.mem_filter.mp hz).2
    rw [partialLoad_ker, hHz, ← Real.rpow_natCast b]
    exact Real.rpow_le_rpow_of_exponent_le hb.le hy
  have hsum_ge : (2 : ℝ) ^ (U - ℓ) * b ^ T ≤
      ∑ z : Fin U → ZMod 2, b ^ partialLoad S (LinearMap.ker H) z := by
    calc (2 : ℝ) ^ (U - ℓ) * b ^ T
        = ∑ _z ∈ fiber, b ^ T := by
          rw [Finset.sum_const, nsmul_eq_mul, hfiber_card, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ ∑ z ∈ fiber, b ^ partialLoad S (LinearMap.ker H) z :=
          Finset.sum_le_sum hterm_ge
      _ ≤ ∑ z : Fin U → ZMod 2, b ^ partialLoad S (LinearMap.ker H) z :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ pow_nonneg (by linarith) _
  rw [subspacePotential_eq]
  have hpow : (2 : ℝ) ^ U = (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (U - ℓ) := by
    rw [← pow_add, Nat.add_sub_cancel' hℓU]
  have h1ne : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
  have h2ne : (2 : ℝ) ^ (U - ℓ) ≠ 0 := by positivity
  calc b ^ T / (2 : ℝ) ^ ℓ
      = ((2 : ℝ) ^ U)⁻¹ * ((2 : ℝ) ^ (U - ℓ) * b ^ T) := by
        rw [hpow]
        field_simp [h1ne, h2ne]
    _ ≤ ((2 : ℝ) ^ U)⁻¹ * ∑ z : Fin U → ZMod 2, b ^ partialLoad S (LinearMap.ker H) z :=
        mul_le_mul_of_nonneg_left hsum_ge (by positivity)

end Papers.arxiv_2605_18335
