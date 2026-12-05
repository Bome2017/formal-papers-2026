module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muneya Matsui, "Can we further improve the
   central limit theorem for stationary $\rho$-mixing sequences $?$", arXiv:2609.04638,
   https://arxiv.org/abs/2609.04638. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.TimeSeries.RhoMixing
public import PaperLib.Statistics.TimeSeries.RhoMixingCLT
public import PaperLib.Statistics.TimeSeries.RhoMixingVariance
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.IdentDistrib

/-!
Copyright (c) 2026 Muneya Matsui (original LaTeX source, `arXiv:2609.04638`, CC BY 4.0)
and the Formal Papers contributors (Lean 4 formalization).
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0).
See `SOURCE_LICENSE.txt`.

# Standing Definitions, Notation, and Peligrad's Dyadic Variance Bounds (`arXiv:2609.04638`)

This module defines the paper-specific notation, the standing condition `(1.1)`
(`IbragimovCondition`), the auxiliary slowly varying functions $\overline{h}, \underline{h},
\overline{\ell}, \underline{\ell}, h_\delta, h_d$, and Peligrad's backward dyadic variance
inequality (Lemma 2 of Peligrad 1987) of Muneya Matsui,
*"Can we further improve the central limit theorem for stationary $\rho$-mixing sequences $?$"*,
`arXiv:2609.04638` (`v1`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2609_04638

section Notation

/-- Base-$2$ logarithm $\log x = \log_2(x)$ used throughout Section 1–3 of `arXiv:2609.04638`. -/
noncomputable def log2 (x : ℝ) : ℝ := Real.logb 2 x

/-- Truncated base-$2$ logarithm $\log^+ x = \log_2(x \vee 1)$. -/
noncomputable def log2Pos (x : ℝ) : ℝ := log2 (max x 1)

/-- Base-$2$ logarithm floored at $2$, $\log^{\vee 2} x = \log_2(x \vee 2)$. -/
noncomputable def log2Vee2 (x : ℝ) : ℝ := log2 (max x 2)

/-- Integer part $[y] = \lfloor y \rfloor_+$ for $y \ge 0$. -/
noncomputable def intPart (y : ℝ) : ℕ := Nat.floor y

/-- Partial sum $S_n = \sum_{i=1}^n X_i$. -/
def S {Ω : Type*} (X : ℤ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  partialSum X n ω

/-- Shifted partial sum $S_n(m) = \sum_{i=m+1}^{m+n} X_i$. -/
def S_shift {Ω : Type*} (X : ℤ → Ω → ℝ) (m : ℤ) (n : ℕ) (ω : Ω) : ℝ :=
  shiftedPartialSum X m n ω

/-- Partial-sum standard deviation $\sigma_n = \sqrt{\mathrm{Var}(S_n)}$. -/
noncomputable def sigma {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (μ : Measure Ω) (n : ℕ) : ℝ :=
  partialSumStd X μ n

/-- Maximal correlation mixing coefficient $\rho(n)$ at lag $n$. -/
noncomputable def rhoCoeff {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (μ : Measure Ω) (n : ℕ) : ℝ :=
  processRhoMixing X μ n

lemma log2_def (x : ℝ) : log2 x = Real.logb 2 x := rfl

lemma log2Pos_def (x : ℝ) : log2Pos x = log2 (max x 1) := rfl

lemma log2Vee2_def (x : ℝ) : log2Vee2 x = log2 (max x 2) := rfl

lemma intPart_def (y : ℝ) : intPart y = Nat.floor y := rfl

lemma S_def {Ω : Type*} (X : ℤ → Ω → ℝ) (n : ℕ) : S X n = partialSum X n := rfl

lemma S_shift_def {Ω : Type*} (X : ℤ → Ω → ℝ) (m : ℤ) (n : ℕ) :
    S_shift X m n = shiftedPartialSum X m n := rfl

lemma sigma_def {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ) (μ : Measure Ω) (n : ℕ) :
    sigma X μ n = partialSumStd X μ n := rfl

lemma rhoCoeff_def {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ) (μ : Measure Ω) (n : ℕ) :
    rhoCoeff X μ n = processRhoMixing X μ n := rfl

lemma log2_eq_log_div (x : ℝ) : log2 x = Real.log x / Real.log 2 := rfl

lemma log2_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ log2 x :=
  Real.logb_nonneg (by norm_num) hx

lemma log2_pos {x : ℝ} (hx : 1 < x) : 0 < log2 x :=
  Real.logb_pos (by norm_num) hx

lemma log2_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y :=
  (Real.logb_le_logb (by norm_num) hx (hx.trans_le hxy)).mpr hxy

lemma log2_two_pow (k : ℕ) : log2 ((2 : ℝ) ^ k) = (k : ℝ) := by
  rw [log2, ← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]

lemma log2Pos_nonneg (x : ℝ) : 0 ≤ log2Pos x :=
  log2_nonneg (le_max_right x 1)

lemma log2Pos_mono : Monotone log2Pos := fun _ _ hxy ↦
  log2_mono (by positivity) (max_le_max_right 1 hxy)

lemma log2Vee2_ge_one (x : ℝ) : 1 ≤ log2Vee2 x := by
  have h1 : (1 : ℝ) = log2 ((2 : ℝ) ^ (1 : ℕ)) := by rw [log2_two_pow]; simp
  rw [h1]
  refine log2_mono (by positivity) ?_
  norm_num

lemma log2Vee2_mono : Monotone log2Vee2 := fun _ _ hxy ↦
  log2_mono (by positivity) (max_le_max_right 2 hxy)

lemma intPart_log2_two_pow (k : ℕ) : intPart (log2 ((2 : ℝ) ^ k)) = k := by
  simp [intPart, log2_two_pow]

lemma intPart_log2_mono {m n : ℕ} (hmn : m ≤ n) :
    intPart (log2 (m : ℝ)) ≤ intPart (log2 (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [intPart, log2]
  · exact Nat.floor_mono (log2_mono (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hmn))

lemma two_pow_intPart_log2_le {n : ℕ} (hn : 1 ≤ n) :
    2 ^ intPart (log2 (n : ℝ)) ≤ n := by
  rw [← Nat.cast_le (α := ℝ), Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  have hfl : (intPart (log2 (n : ℝ)) : ℝ) ≤ log2 (n : ℝ) :=
    Nat.floor_le (log2_nonneg (Nat.one_le_cast.mpr hn))
  calc
    (2 : ℝ) ^ (intPart (log2 (n : ℝ)) : ℝ)
        ≤ (2 : ℝ) ^ log2 (n : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl
    _ = (n : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr hn)

lemma lt_two_pow_intPart_log2_succ {n : ℕ} (hn : 1 ≤ n) :
    n < 2 ^ (intPart (log2 (n : ℝ)) + 1) := by
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  have hfl : log2 (n : ℝ) < (intPart (log2 (n : ℝ)) : ℝ) + 1 := Nat.lt_floor_add_one _
  calc
    (n : ℝ) = (2 : ℝ) ^ log2 (n : ℝ) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr hn)).symm
    _ < (2 : ℝ) ^ ((intPart (log2 (n : ℝ)) + 1 : ℕ) : ℝ) := by
          push_cast
          exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hfl

lemma sigma_nonneg {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ) (μ : Measure Ω) (n : ℕ) :
    0 ≤ sigma X μ n :=
  partialSumStd_nonneg X μ n

lemma sigma_zero {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ) (μ : Measure Ω) :
    sigma X μ 0 = 0 :=
  partialSumStd_zero X μ

lemma sq_sigma {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ) (μ : Measure Ω) (n : ℕ) :
    sigma X μ n ^ 2 = Var[partialSum X n; μ] :=
  sq_partialSumStd X μ n

lemma rhoCoeff_nonneg {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ) (μ : Measure Ω) (n : ℕ) :
    0 ≤ rhoCoeff X μ n :=
  processRhoMixing_nonneg X μ n

lemma rhoCoeff_le_one {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ) (μ : Measure Ω) (n : ℕ) :
    rhoCoeff X μ n ≤ 1 :=
  processRhoMixing_le_one X μ n

lemma rhoCoeff_anti {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ) (μ : Measure Ω) :
    Antitone (rhoCoeff X μ) :=
  processRhoMixing_anti X μ

end Notation

section StandingCondition

/-- Standing condition `(1.1)` of `arXiv:2609.04638`:
$(X_t)_{t \in \mathbb{Z}}$ is measurable, strictly stationary, centered in $L^2(\mu)$,
with $\sigma_n \to \infty$ and $\rho(n) \to 0$ as $n \to \infty$. -/
structure IbragimovCondition {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (μ : Measure Ω) : Prop where
  measurable : ∀ t : ℤ, Measurable (X t)
  stationary : IsStationaryIntLaw (μ.map fun ω t ↦ X t ω)
  mean_zero : ∫ ω, X 0 ω ∂μ = 0
  memLp_two : MemLp (X 0) 2 μ
  sigma_tendsto_atTop : Tendsto (fun n ↦ sigma X μ n) atTop atTop
  rho_tendsto_zero : Tendsto (fun n ↦ rhoCoeff X μ n) atTop (𝓝 0)

lemma IbragimovCondition.isRhoMixing {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} (hX : IbragimovCondition X μ) :
    IsRhoMixing X μ :=
  hX.rho_tendsto_zero

lemma IbragimovCondition.variance_tendsto_atTop {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} (hX : IbragimovCondition X μ) :
    Tendsto (fun n ↦ Var[partialSum X n; μ]) atTop atTop := by
  have hsq : Tendsto (fun n ↦ sigma X μ n ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hX.sigma_tendsto_atTop
  refine hsq.congr fun n ↦ ?_
  exact sq_sigma X μ n

lemma IbragimovCondition.sigma_pos {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {n : ℕ} (hn : 1 ≤ n) :
    0 < sigma X μ n :=
  Real.sqrt_pos.mpr
    (ibragimov_variance_pos hX.measurable hX.stationary hX.memLp_two hX.variance_tendsto_atTop hn)

lemma IbragimovCondition.expect_sq_eq_sq_sigma_one {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) :
    ∫ ω, X 0 ω ^ 2 ∂μ = sigma X μ 1 ^ 2 := by
  have h01 : shiftedPartialSum X 0 1 = X 1 := by
    ext ω
    simp [shiftedPartialSum_apply]
  have hS1 : partialSum X 1 = X 1 := by
    ext ω; rw [partialSum_apply, h01]
  have hid : IdentDistrib (X 1) (X 0) μ μ := by
    refine ⟨(hX.measurable 1).aemeasurable, (hX.measurable 0).aemeasurable, ?_⟩
    have hshift := hX.stationary.map_intShift 1
    have hp0 : Measurable (fun f : ℤ → ℝ ↦ f 0) := measurable_pi_apply 0
    have hmap0 : (μ.map fun ω t ↦ X t ω).map (fun f : ℤ → ℝ ↦ f 0) = μ.map (X 0) := by
      rw [Measure.map_map hp0 (Measurable.of_eval hX.measurable)]
      rfl
    have hmap1 : ((μ.map fun ω t ↦ X t ω).map (intCoordShift 1)).map
        (fun f : ℤ → ℝ ↦ f 0) = μ.map (X 1) := by
      rw [Measure.map_map hp0 (measurable_intCoordShift 1),
        Measure.map_map (hp0.comp (measurable_intCoordShift 1)) (Measurable.of_eval hX.measurable)]
      rfl
    rw [← hmap1, ← hmap0, hshift]
  have hsq1 : ∫ ω, X 1 ω ^ 2 ∂μ = ∫ ω, X 0 ω ^ 2 ∂μ :=
    (hid.comp (u := fun x : ℝ ↦ x ^ 2) (by fun_prop)).integral_eq
  have hmem1 : MemLp (X 1) 2 μ := by
    rw [← h01]
    exact memLp_shiftedPartialSum hX.measurable hX.stationary hX.memLp_two 0 1
  rw [sq_sigma, hS1, variance_eq_sub hmem1, hid.integral_eq, hX.mean_zero]
  simp [Pi.pow_apply, hsq1]

lemma IbragimovCondition.expect_sq_pos {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) :
    0 < ∫ ω, X 0 ω ^ 2 ∂μ := by
  rw [hX.expect_sq_eq_sq_sigma_one]
  exact sq_pos_of_pos (hX.sigma_pos le_rfl)

end StandingCondition

section AuxiliaryFunctions

/-- Peligrad's upper slowly varying factor (Lemma 2.1):
$\overline{h}(n) = \overline{c}_1 \mathbb{E}[X_0^2]
\exp\bigl(\sum_{i=1}^{[(1-\varepsilon_1)\log_2 n]} \rho(2^i)/(1-\varepsilon_1)\bigr)$. -/
noncomputable def overlineH {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (μ : Measure Ω) (c₁ ε₁ : ℝ) (n : ℕ) : ℝ :=
  c₁ * (∫ ω, X 0 ω ^ 2 ∂μ) * Real.exp
    ((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (n : ℝ))), rhoCoeff X μ (2 ^ i)) / (1 - ε₁))

/-- Peligrad's lower slowly varying factor (Lemma 2.1):
$\underline{h}(n) = \overline{c}_2 \exp\bigl(-\sum_{i=1}^{[(1-\varepsilon_1)\log_2 n]}
\rho(2^i)/(1-\varepsilon_2)\bigr)$. -/
noncomputable def underlineH {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (μ : Measure Ω) (c₂ ε₁ ε₂ : ℝ) (n : ℕ) : ℝ :=
  c₂ * Real.exp
    (-((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (n : ℝ))), rhoCoeff X μ (2 ^ i)) / (1 - ε₂)))

/-- Auxiliary slowly varying factor $\overline{\ell}(m) = q(m) \overline{h}^{-1}(m)$
in Lemma 3.1. -/
noncomputable def overlineEll (q : ℕ → ℝ) (hOver : ℕ → ℝ) (m : ℕ) : ℝ :=
  q m * (hOver m)⁻¹

/-- Auxiliary slowly varying factor $\underline{\ell}(m) = \underline{h}^4(m) q_0(m)$ in
Lemma 3.2 and Theorem 2.2. -/
noncomputable def underlineEll (q₀ : ℕ → ℝ) (hUnder : ℕ → ℝ) (m : ℕ) : ℝ :=
  (hUnder m) ^ 4 * q₀ m

/-- Truncated dyadic gap $2_\dagger^i = [2^i \overline{\ell}(2^i)]$ in Lemma 3.1. -/
noncomputable def twoDagger (ellOver : ℕ → ℝ) (i : ℕ) : ℕ :=
  intPart ((2 : ℝ) ^ i * ellOver (2 ^ i))

/-- Truncated dyadic gap $2_*^i = [2^i \underline{\ell}(2^i)]$ in Lemma 3.2 and Theorem 2.2. -/
noncomputable def twoStar (ellUnder : ℕ → ℝ) (i : ℕ) : ℕ :=
  intPart ((2 : ℝ) ^ i * ellUnder (2 ^ i))

/-- Truncated dyadic gap $2_\ddagger^{i/p} = [2^{i/p} q_1(2^i)]$ in Lemma 3.3. -/
noncomputable def twoDDagger (q₁ : ℕ → ℝ) (p : ℝ) (i : ℕ) : ℕ :=
  intPart ((2 : ℝ) ^ ((i : ℝ) / p) * q₁ (2 ^ i))

/-- Moment-side slowly varying function $h_\delta(n) = \exp\bigl(5 \sum_{i=1}^{[\log_2 n]}
\rho(2^i)^{2/(2+\delta)}\bigr)$ in Theorem 2.2. -/
noncomputable def hDelta {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (μ : Measure Ω) (δ : ℝ) (n : ℕ) : ℝ :=
  Real.exp (5 * ∑ i ∈ Finset.Icc 1 (intPart (log2 (n : ℝ))),
    rhoCoeff X μ (2 ^ i) ^ (2 / (2 + δ)))

/-- Mixing-side slowly varying function $h_d(n) = \exp\bigl(-2 \sum_{i=k_0}^{[\log_2 n]}
\log(1 - \rho(2_*^i))\bigr)$ in Theorem 2.2. -/
noncomputable def hD {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (μ : Measure Ω) (ellUnder : ℕ → ℝ) (k₀ n : ℕ) : ℝ :=
  Real.exp (-2 * ∑ i ∈ Finset.Icc k₀ (intPart (log2 (n : ℝ))),
    Real.log (1 - rhoCoeff X μ (twoStar ellUnder i)))

lemma overlineH_def {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (μ : Measure Ω) (c₁ ε₁ : ℝ) (n : ℕ) :
    overlineH X μ c₁ ε₁ n =
      c₁ * (∫ ω, X 0 ω ^ 2 ∂μ) * Real.exp
        ((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (n : ℝ))), rhoCoeff X μ (2 ^ i)) /
          (1 - ε₁)) := rfl

lemma underlineH_def {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (μ : Measure Ω) (c₂ ε₁ ε₂ : ℝ) (n : ℕ) :
    underlineH X μ c₂ ε₁ ε₂ n =
      c₂ * Real.exp
        (-((∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (n : ℝ))), rhoCoeff X μ (2 ^ i)) /
          (1 - ε₂))) := rfl

lemma overlineEll_def (q : ℕ → ℝ) (hOver : ℕ → ℝ) (m : ℕ) :
    overlineEll q hOver m = q m * (hOver m)⁻¹ := rfl

lemma underlineEll_def (q₀ : ℕ → ℝ) (hUnder : ℕ → ℝ) (m : ℕ) :
    underlineEll q₀ hUnder m = (hUnder m) ^ 4 * q₀ m := rfl

lemma twoDagger_def (ellOver : ℕ → ℝ) (i : ℕ) :
    twoDagger ellOver i = intPart ((2 : ℝ) ^ i * ellOver (2 ^ i)) := rfl

lemma twoStar_def (ellUnder : ℕ → ℝ) (i : ℕ) :
    twoStar ellUnder i = intPart ((2 : ℝ) ^ i * ellUnder (2 ^ i)) := rfl

lemma twoDDagger_def (q₁ : ℕ → ℝ) (p : ℝ) (i : ℕ) :
    twoDDagger q₁ p i = intPart ((2 : ℝ) ^ ((i : ℝ) / p) * q₁ (2 ^ i)) := rfl

lemma hDelta_def {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (μ : Measure Ω) (δ : ℝ) (n : ℕ) :
    hDelta X μ δ n =
      Real.exp (5 * ∑ i ∈ Finset.Icc 1 (intPart (log2 (n : ℝ))),
        rhoCoeff X μ (2 ^ i) ^ (2 / (2 + δ))) := rfl

lemma hD_def {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (μ : Measure Ω) (ellUnder : ℕ → ℝ) (k₀ n : ℕ) :
    hD X μ ellUnder k₀ n =
      Real.exp (-2 * ∑ i ∈ Finset.Icc k₀ (intPart (log2 (n : ℝ))),
        Real.log (1 - rhoCoeff X μ (twoStar ellUnder i))) := rfl

lemma overlineH_pos {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : IbragimovCondition X μ) {c₁ ε₁ : ℝ} (hc₁ : 0 < c₁) (n : ℕ) :
    0 < overlineH X μ c₁ ε₁ n := by
  unfold overlineH
  exact mul_pos (mul_pos hc₁ hX.expect_sq_pos) (Real.exp_pos _)

lemma overlineH_mono {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : IbragimovCondition X μ) {c₁ ε₁ : ℝ}
    (hc₁ : 0 < c₁) (hε₁ : ε₁ < 1) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    overlineH X μ c₁ ε₁ m ≤ overlineH X μ c₁ ε₁ n := by
  unfold overlineH
  have h1m : 0 < 1 - ε₁ := by linarith
  have hfl : intPart ((1 - ε₁) * log2 (m : ℝ)) ≤ intPart ((1 - ε₁) * log2 (n : ℝ)) := by
    refine Nat.floor_mono ?_
    gcongr
    exact log2_mono (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hmn)
  have hsum : ∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (m : ℝ))), rhoCoeff X μ (2 ^ i) ≤
      ∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (n : ℝ))), rhoCoeff X μ (2 ^ i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (a := 1) hfl)
      fun i _ _ ↦ rhoCoeff_nonneg X μ (2 ^ i)
  have hexp_nn : 0 ≤ ∫ ω, X 0 ω ^ 2 ∂μ := hX.expect_sq_pos.le
  gcongr

lemma underlineH_pos {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ) (μ : Measure Ω)
    {c₂ ε₁ ε₂ : ℝ} (hc₂ : 0 < c₂) (n : ℕ) :
    0 < underlineH X μ c₂ ε₁ ε₂ n := by
  unfold underlineH
  exact mul_pos hc₂ (Real.exp_pos _)

lemma underlineH_anti {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ) (μ : Measure Ω)
    {c₂ ε₁ ε₂ : ℝ} (hc₂ : 0 < c₂) (hε₁ : ε₁ < 1) (hε₂ : ε₂ < 1) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    underlineH X μ c₂ ε₁ ε₂ n ≤ underlineH X μ c₂ ε₁ ε₂ m := by
  unfold underlineH
  have h1m₁ : 0 < 1 - ε₁ := by linarith
  have h1m₂ : 0 < 1 - ε₂ := by linarith
  have hfl : intPart ((1 - ε₁) * log2 (m : ℝ)) ≤ intPart ((1 - ε₁) * log2 (n : ℝ)) := by
    refine Nat.floor_mono ?_
    gcongr
    exact log2_mono (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hmn)
  have hsum : ∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (m : ℝ))), rhoCoeff X μ (2 ^ i) ≤
      ∑ i ∈ Finset.Icc 1 (intPart ((1 - ε₁) * log2 (n : ℝ))), rhoCoeff X μ (2 ^ i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (a := 1) hfl)
      fun i _ _ ↦ rhoCoeff_nonneg X μ (2 ^ i)
  gcongr

lemma hDelta_ge_one {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ) (μ : Measure Ω)
    (δ : ℝ) (n : ℕ) :
    1 ≤ hDelta X μ δ n := by
  unfold hDelta
  rw [Real.one_le_exp_iff]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact Real.rpow_nonneg (rhoCoeff_nonneg X μ (2 ^ i)) _

lemma hDelta_mono {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ) (μ : Measure Ω)
    (δ : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    hDelta X μ δ m ≤ hDelta X μ δ n := by
  unfold hDelta
  rw [Real.exp_le_exp]
  have hsum : ∑ i ∈ Finset.Icc 1 (intPart (log2 (m : ℝ))),
      rhoCoeff X μ (2 ^ i) ^ (2 / (2 + δ)) ≤
      ∑ i ∈ Finset.Icc 1 (intPart (log2 (n : ℝ))),
      rhoCoeff X μ (2 ^ i) ^ (2 / (2 + δ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (a := 1) (intPart_log2_mono hmn)) fun i _ _ ↦
      Real.rpow_nonneg (rhoCoeff_nonneg X μ (2 ^ i)) _
  linarith

lemma hD_ge_one {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ) (μ : Measure Ω)
    (ellUnder : ℕ → ℝ) (k₀ n : ℕ)
    (hrho_lt : ∀ i ∈ Finset.Icc k₀ (intPart (log2 (n : ℝ))),
      rhoCoeff X μ (twoStar ellUnder i) < 1) :
    1 ≤ hD X μ ellUnder k₀ n := by
  unfold hD
  rw [Real.one_le_exp_iff]
  have hsum_nonpos : ∑ i ∈ Finset.Icc k₀ (intPart (log2 (n : ℝ))),
      Real.log (1 - rhoCoeff X μ (twoStar ellUnder i)) ≤ 0 := by
    refine Finset.sum_nonpos fun i hi ↦ Real.log_nonpos ?_ ?_
    · linarith [hrho_lt i hi]
    · linarith [rhoCoeff_nonneg X μ (twoStar ellUnder i)]
  linarith

lemma hD_mono {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ) (μ : Measure Ω)
    (ellUnder : ℕ → ℝ) (k₀ : ℕ) {m n : ℕ} (hmn : m ≤ n)
    (hrho_lt : ∀ i ∈ Finset.Icc k₀ (intPart (log2 (n : ℝ))),
      rhoCoeff X μ (twoStar ellUnder i) < 1) :
    hD X μ ellUnder k₀ m ≤ hD X μ ellUnder k₀ n := by
  unfold hD
  have hsub : Finset.Icc k₀ (intPart (log2 (m : ℝ))) ⊆ Finset.Icc k₀ (intPart (log2 (n : ℝ))) :=
    Finset.Icc_subset_Icc_right (a := k₀) (intPart_log2_mono hmn)
  have hsum_le : ∑ i ∈ Finset.Icc k₀ (intPart (log2 (n : ℝ))),
      Real.log (1 - rhoCoeff X μ (twoStar ellUnder i)) ≤
      ∑ i ∈ Finset.Icc k₀ (intPart (log2 (m : ℝ))),
      Real.log (1 - rhoCoeff X μ (twoStar ellUnder i)) := by
    rw [← Finset.sum_sdiff hsub]
    have hdiff_nonpos : ∑ i ∈ Finset.Icc k₀ (intPart (log2 (n : ℝ))) \
        Finset.Icc k₀ (intPart (log2 (m : ℝ))),
        Real.log (1 - rhoCoeff X μ (twoStar ellUnder i)) ≤ 0 := by
      refine Finset.sum_nonpos fun i hi ↦ Real.log_nonpos ?_ ?_
      · linarith [hrho_lt i (Finset.mem_sdiff.mp hi).1]
      · linarith [rhoCoeff_nonneg X μ (twoStar ellUnder i)]
    linarith
  rw [Real.exp_le_exp]
  linarith

end AuxiliaryFunctions

section PeligradLemmas

/-- Dyadic binary decomposition bound for partial-sum standard deviations: for every
$r \in \mathbb{N}$ and $n < 2^{r + 1}$, $\sigma_n \le \sum_{j = 0}^r \sigma(2^j)$. -/
theorem sigma_le_sum_dyadic {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) (r : ℕ) :
    ∀ n : ℕ, n < 2 ^ (r + 1) → sigma X μ n ≤ ∑ j ∈ Finset.range (r + 1), sigma X μ (2 ^ j) := by
  induction r with
  | zero =>
    intro n hn
    have hcases : n = 0 ∨ n = 1 := by omega
    rcases hcases with rfl | rfl
    · simp [sigma_zero, sigma_nonneg]
    · simp
  | succ r ihr =>
    intro n hn
    by_cases hlt : n < 2 ^ (r + 1)
    · rw [Finset.sum_range_succ]
      exact (ihr n hlt).trans (le_add_of_nonneg_right (sigma_nonneg X μ (2 ^ (r + 1))))
    · have hsub_lt : n - 2 ^ (r + 1) < 2 ^ (r + 1) := by
        rw [pow_succ'] at hn; omega
      have hdecomp : 2 ^ (r + 1) + (n - 2 ^ (r + 1)) = n := by omega
      have hadd := partialSumStd_add_le hX.measurable hX.stationary hX.memLp_two
        (2 ^ (r + 1)) (n - 2 ^ (r + 1))
      rw [hdecomp] at hadd
      rw [Finset.sum_range_succ]
      dsimp only [sigma] at *
      linarith [ihr (n - 2 ^ (r + 1)) hsub_lt]

/-- Dyadic variance upper step inequality (equations (3.1)–(3.3) in `arXiv:2609.04638`):
for any $m, p \in \mathbb{N}$, $\sigma_{2m} \le \sqrt{2(1 + \rho(p))} \sigma_m + 2\sigma_p$. -/
theorem sigma_two_mul_step {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) (m p : ℕ) :
    sigma X μ (2 * m) ≤
      Real.sqrt (2 * (1 + rhoCoeff X μ p)) * sigma X μ m + 2 * sigma X μ p := by
  obtain ⟨hdiff, _, _, hup⟩ :=
    two_block_variance_bounds hX.measurable hX.stationary hX.memLp_two m p
  have hrho_le : processRhoMixing X μ (p + 1) ≤ rhoCoeff X μ p :=
    rhoCoeff_anti X μ (Nat.le_succ p)
  have hW_le : Real.sqrt Var[fun ω ↦ partialSum X m ω +
      shiftedPartialSum X ((m + p : ℕ) : ℤ) m ω; μ] ≤
      Real.sqrt (2 * (1 + rhoCoeff X μ p)) * sigma X μ m := by
    have hsq : Var[fun ω ↦ partialSum X m ω + shiftedPartialSum X ((m + p : ℕ) : ℤ) m ω; μ] ≤
        (Real.sqrt (2 * (1 + rhoCoeff X μ p)) * sigma X μ m) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by have := rhoCoeff_nonneg X μ p; positivity), sq_sigma]
      have hvar_nn : 0 ≤ Var[partialSum X m; μ] := variance_nonneg _ μ
      have hstep1 : 2 * (1 + processRhoMixing X μ (p + 1)) * Var[partialSum X m; μ] ≤
          2 * (1 + rhoCoeff X μ p) * Var[partialSum X m; μ] := by gcongr
      rw [sq_partialSumStd] at hup
      linarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq
      (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (sigma_nonneg X μ m)))
  dsimp only [sigma] at hW_le ⊢
  linarith [(abs_le.mp hdiff).2]

/-- Dyadic variance lower step inequality (`\label{eq:sigma:lower}` in `arXiv:2609.04638`):
for any $m, p \in \mathbb{N}$ with $\rho(p) < 1$,
$\sigma_m \le 2^{-1/2}(1 - \rho(p))^{-1/2}(\sigma_{2m} + 2\sigma_p)$. -/
theorem sigma_le_two_mul_step {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {m p : ℕ} (hrho : rhoCoeff X μ p < 1) :
    sigma X μ m ≤
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 - rhoCoeff X μ p) ^ (-(1 / 2 : ℝ)) *
        (sigma X μ (2 * m) + 2 * sigma X μ p) := by
  obtain ⟨hdiff, _, hlo, _⟩ :=
    two_block_variance_bounds hX.measurable hX.stationary hX.memLp_two m p
  have hrho_le : processRhoMixing X μ (p + 1) ≤ rhoCoeff X μ p :=
    rhoCoeff_anti X μ (Nat.le_succ p)
  have h1m_pos : 0 < 1 - rhoCoeff X μ p := by linarith
  have hW_ge : Real.sqrt (2 * (1 - rhoCoeff X μ p)) * sigma X μ m ≤
      Real.sqrt Var[fun ω ↦ partialSum X m ω +
        shiftedPartialSum X ((m + p : ℕ) : ℤ) m ω; μ] := by
    have hsq : (Real.sqrt (2 * (1 - rhoCoeff X μ p)) * sigma X μ m) ^ 2 ≤
        Var[fun ω ↦ partialSum X m ω + shiftedPartialSum X ((m + p : ℕ) : ℤ) m ω; μ] := by
      rw [mul_pow, Real.sq_sqrt (by positivity), sq_sigma]
      have hvar_nn : 0 ≤ Var[partialSum X m; μ] := variance_nonneg _ μ
      have hstep1 : 2 * (1 - rhoCoeff X μ p) * Var[partialSum X m; μ] ≤
          2 * (1 - processRhoMixing X μ (p + 1)) * Var[partialSum X m; μ] := by gcongr
      rw [sq_partialSumStd] at hlo
      linarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq'
      (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (sigma_nonneg X μ m)))
  have h1 : Real.sqrt (2 * (1 - rhoCoeff X μ p)) * sigma X μ m ≤
      sigma X μ (2 * m) + 2 * sigma X μ p := by
    dsimp only [sigma] at hW_ge ⊢
    linarith [(abs_le.mp hdiff).1]
  have hinv : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 - rhoCoeff X μ p) ^ (-(1 / 2 : ℝ)) =
      (Real.sqrt (2 * (1 - rhoCoeff X μ p)))⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_neg h1m_pos.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (by norm_num), mul_inv]
  rw [hinv, inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  linarith

/-- Peligrad's backward dyadic variance inequality (Lemma 2 of Peligrad 1987, cited in
Lemma 3.3 of `arXiv:2609.04638`): for any $\varepsilon \in (0, 1)$, there exists $c_1 > 0$
such that $\sigma(2^i) \le 2^{(r - i)(\varepsilon - 1) / 2} \sigma(2^r) + c_1 \sigma_1$
for all $i \le r$. -/
theorem peligrad_backward_dyadic_ineq {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ i r : ℕ, i ≤ r →
      sigma X μ (2 ^ i) ≤
        (2 : ℝ) ^ (((r - i : ℕ) : ℝ) * (ε - 1) / 2) * sigma X μ (2 ^ r) +
          c₁ * sigma X μ 1 := by
  have h2_negε : (2 : ℝ) ^ (-ε) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.mp
    ((tendsto_order.mp hX.rho_tendsto_zero).2 (1 - (2 : ℝ) ^ (-ε)) (by linarith))
  have hrho_p₀ : rhoCoeff X μ p₀ ≤ 1 - (2 : ℝ) ^ (-ε) := (hp₀ p₀ le_rfl).le
  have hrho_lt1 : rhoCoeff X μ p₀ < 1 := by
    linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-ε)]
  let q : ℝ := (2 : ℝ) ^ ((ε - 1) / 2)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hstep : ∀ m : ℕ, sigma X μ m ≤ q * (sigma X μ (2 * m) + 2 * sigma X μ p₀) := by
    intro m
    have h1 := sigma_le_two_mul_step hX (m := m) hrho_lt1
    have h1m_ge : (2 : ℝ) ^ (-ε) ≤ 1 - rhoCoeff X μ p₀ := by linarith
    have hcoeff : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 - rhoCoeff X μ p₀) ^ (-(1 / 2 : ℝ)) ≤ q := by
      have hpow_le : (1 - rhoCoeff X μ p₀) ^ (-(1 / 2 : ℝ)) ≤ ((2 : ℝ) ^ (-ε)) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by norm_num) _) h1m_ge (by norm_num)
      calc
        (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 - rhoCoeff X μ p₀) ^ (-(1 / 2 : ℝ))
            ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (-ε)) ^ (-(1 / 2 : ℝ)) := by gcongr
        _ = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (ε / 2) := by
            rw [← Real.rpow_mul (by norm_num)]; ring_nf
        _ = q := by
            dsimp only [q]; rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have hnn : 0 ≤ sigma X μ (2 * m) + 2 * sigma X μ p₀ := by
      linarith [sigma_nonneg X μ (2 * m), sigma_nonneg X μ p₀]
    exact h1.trans (mul_le_mul_of_nonneg_right hcoeff hnn)
  have hp₀_le : sigma X μ p₀ ≤ (p₀ : ℝ) * sigma X μ 1 := by
    have hlin : ∀ m : ℕ, sigma X μ m ≤ (m : ℝ) * sigma X μ 1 := by
      intro m
      induction m with
      | zero => simp [sigma_zero]
      | succ s ihs =>
        have hadd := partialSumStd_add_le hX.measurable hX.stationary hX.memLp_two s 1
        dsimp only [sigma] at ihs ⊢
        push_cast; linarith
    exact hlin p₀
  let c₁ : ℝ := 2 * (p₀ : ℝ) / (1 - q) + 1
  have hc₁_pos : 0 < c₁ := by
    have : 0 < 1 - q := by linarith
    dsimp only [c₁]; positivity
  refine ⟨c₁, hc₁_pos, fun i r hir ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hir
  rw [Nat.add_sub_cancel_left]
  clear hir
  have hiter : ∀ k : ℕ, sigma X μ (2 ^ k) ≤
      q ^ d * sigma X μ (2 ^ (k + d)) + (2 * sigma X μ p₀) * (q / (1 - q)) := by
    intro k
    induction d generalizing k with
    | zero =>
      simp only [pow_zero, one_mul, Nat.add_zero]
      have : 0 < 1 - q := by linarith
      have : 0 ≤ (2 * sigma X μ p₀) * (q / (1 - q)) := by
        have := sigma_nonneg X μ p₀; positivity
      linarith
    | succ d ihd =>
      have hpow_eq : 2 ^ (k + (d + 1)) = 2 ^ ((k + 1) + d) := by ring_nf
      have h2k : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
      have hs := hstep (2 ^ k)
      rw [h2k] at hs
      have ih1 := ihd (k + 1)
      rw [← hpow_eq] at ih1
      have h1mq : 0 < 1 - q := by linarith
      have hgeom : q * ((2 * sigma X μ p₀) * (q / (1 - q))) + q * (2 * sigma X μ p₀) ≤
          (2 * sigma X μ p₀) * (q / (1 - q)) := by
        have hid : q * ((2 * sigma X μ p₀) * (q / (1 - q))) + q * (2 * sigma X μ p₀) =
            (2 * sigma X μ p₀) * (q / (1 - q)) * (q + (1 - q)) := by
          field_simp [h1mq.ne']
        rw [hid]; ring_nf; linarith
      calc
        sigma X μ (2 ^ k)
            ≤ q * (sigma X μ (2 ^ (k + 1)) + 2 * sigma X μ p₀) := hs
        _ ≤ q * (q ^ d * sigma X μ (2 ^ (k + (d + 1))) +
              (2 * sigma X μ p₀) * (q / (1 - q)) + 2 * sigma X μ p₀) := by gcongr
        _ = q ^ (d + 1) * sigma X μ (2 ^ (k + (d + 1))) +
              (q * ((2 * sigma X μ p₀) * (q / (1 - q))) + q * (2 * sigma X μ p₀)) := by
            rw [pow_succ']; ring
        _ ≤ q ^ (d + 1) * sigma X μ (2 ^ (k + (d + 1))) +
              (2 * sigma X μ p₀) * (q / (1 - q)) := by linarith
  have hq_pow : q ^ d = (2 : ℝ) ^ ((d : ℝ) * (ε - 1) / 2) := by
    dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have h1mq : 0 < 1 - q := by linarith
  have htail : (2 * sigma X μ p₀) * (q / (1 - q)) ≤ c₁ * sigma X μ 1 := by
    have hq_le1 : q / (1 - q) ≤ 1 / (1 - q) := div_le_div_of_nonneg_right hq_lt1.le h1mq.le
    have hsig1_nn : 0 ≤ sigma X μ 1 := sigma_nonneg X μ 1
    calc
      (2 * sigma X μ p₀) * (q / (1 - q))
          ≤ (2 * ((p₀ : ℝ) * sigma X μ 1)) * (1 / (1 - q)) := by gcongr
      _ = (2 * (p₀ : ℝ) / (1 - q)) * sigma X μ 1 := by ring
      _ ≤ c₁ * sigma X μ 1 := by
            dsimp only [c₁]; nlinarith [sigma_nonneg X μ 1]
  have hi := hiter i
  rw [hq_pow] at hi
  linarith

end PeligradLemmas

end Papers.arxiv_2609_04638
