module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Genheng Zhao, "A note on large clusters of
   $E_2$-numbers", arXiv:2609.35548, https://arxiv.org/abs/2609.35548. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi

/-!
# One-Dimensional Logarithmically Reparametrized Sieve Ansatz

This module formalizes the one-dimensional profile functions, logarithmic coordinate
reparametrization, asymptotic evaluations, product simplex concentration estimate, and split
integral lower bound from Section 4 of Genheng Zhao, *A note on large clusters of $E_2$-numbers*
(`arXiv:2609.35548`).

Given a twice continuously differentiable profile $f : \mathbb{R} \to \mathbb{R}$ on $[0, 1]$ with
$f(0) = 0$, $f(1) = 1$, and $r = f'(0) \neq 0$, together with a scale parameter $A > 1$, one sets
$$
T_A = \frac{e^A - 1}{A}, \qquad y_A(s) = \frac{\log(1 + A s)}{A},
$$
defines $H_A(s) = f(y_A(s))$ on $[0, T_A)$ extended by $1$ on $[T_A, \infty)$, and sets
$g_A(s) = \frac{f'(y_A(s))}{1 + A s}$ on $[0, T_A]$ extended by $0$ outside $[0, T_A]$. All
derivatives of $f$ on $[0, 1]$ are taken within $[0, 1]$ via `derivWithin f (Set.Icc 0 1)` so that
endpoint values at $0$ and $1$ depend only on the restriction of $f$ to $[0, 1]$.

## Main declarations

* `Papers.arxiv_2609_35548.IsAnsatzFn`: predicate on $f : \mathbb{R} \to \mathbb{R}$ asserting
  that $f$ is $C^2$ on $[0, 1]$ with $f(0) = 0$, $f(1) = 1$, and nonzero right-hand derivative at
  $0$.
* `Papers.arxiv_2609_35548.slopeR`, `Papers.arxiv_2609_35548.dirichletEnergy`,
  `Papers.arxiv_2609_35548.massS`: the endpoint slope $r = f'(0)$, Dirichlet energy
  $E = \int_0^1 f'(y)^2\,dy$, and $L^2$ mass $S = \int_0^1 f(y)^2\,dy$.
* `Papers.arxiv_2609_35548.cutoffTA`, `Papers.arxiv_2609_35548.logCoordYA`,
  `Papers.arxiv_2609_35548.profileHA`, `Papers.arxiv_2609_35548.weightGA`: the cutoff $T_A$,
  logarithmic coordinate $y_A$, cumulative profile $H_A$, and derivative weight $g_A$.
* `Papers.arxiv_2609_35548.gammaA`, `Papers.arxiv_2609_35548.integralQA`,
  `Papers.arxiv_2609_35548.meanXA`, `Papers.arxiv_2609_35548.densityMeasureXA`: the $L^2$ norm
  squared $\gamma_A$, singular integral $Q_A$, mean $\mathbb{E} X_A$, and probability measure on
  $[0, T_A]$ with density $g_A(s)^2 / \gamma_A$.
* `Papers.arxiv_2609_35548.integral_weightGA_Icc_eq_one_sub_profileHA`: exact tail identity
  $\int_a^b g_A(s)\,ds = 1 - H_A(a)$ for $0 \le a \le b$ and $T_A \le b$.
* `Papers.arxiv_2609_35548.gammaA_eq_integral_exp`,
  `Papers.arxiv_2609_35548.exists_abs_gammaA_sub_le`,
  `Papers.arxiv_2609_35548.integralQA_eq_integral_exp`,
  `Papers.arxiv_2609_35548.exists_abs_integralQA_sub_le`,
  `Papers.arxiv_2609_35548.meanXA_eq`, `Papers.arxiv_2609_35548.tendsto_meanXA`: exact
  exponential integral formulas and large-$A$ asymptotics for $\gamma_A$, $Q_A$, and
  $\mathbb{E} X_A$.
* `Papers.arxiv_2609_35548.prod_weightGA_sq_simplex_concentration`: Chebyshev variance bound for
  the product weight $\prod_i g_A(x_i)^2$ outside a scaled simplex.
* `Papers.arxiv_2609_35548.exists_split_integral_profileHA_ge`: lower bound for the
  one-dimensional transformed Sono integral split at $T_A$.

## Source correspondence

* Section 4 setup (`T_A`, `y_A`, `H_A`, `g_A`, `E`, `S`, `\gamma_A`, normalization):
  `IsAnsatzFn`, `slopeR`, `dirichletEnergy`, `massS`, `cutoffTA`, `logCoordYA`, `profileHA`,
  `weightGA`, `gammaA`, `integral_weightGA_zero_cutoffTA`,
  `integral_weightGA_Icc_eq_one_sub_profileHA`.
* `\label{lem:one-d-asymptotics}` (`\eqref{eq:gamma}`, `\eqref{eq:Q}`, `\eqref{eq:mean}`):
  `gammaA_eq_integral_exp`, `exists_abs_gammaA_sub_le`, `integralQA_eq_integral_exp`,
  `exists_abs_integralQA_sub_le`, `meanXA_eq`, `tendsto_meanXA`,
  `isProbabilityMeasure_densityMeasureXA`, `integral_id_densityMeasureXA`.
* `\label{lem:concentration}` (product Chebyshev engine):
  `prod_weightGA_sq_simplex_concentration`.
* `\label{prop:transfer}` (one-dimensional split integral estimate):
  `exists_split_integral_profileHA_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_35548

open Filter MeasureTheory Set

/-! ### One-dimensional ansatz carriers and basic properties -/

/-- A one-dimensional ansatz profile on `[0, 1]`: a `C^2` function `f : ℝ → ℝ` on `[0, 1]` with
`f 0 = 0`, `f 1 = 1`, and nonzero derivative within `[0, 1]` at `0`. -/
def IsAnsatzFn (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 1 ∧ derivWithin f (Icc 0 1) 0 ≠ 0

theorem isAnsatzFn_def (f : ℝ → ℝ) :
    IsAnsatzFn f =
      (ContDiffOn ℝ 2 f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 1 ∧ derivWithin f (Icc 0 1) 0 ≠ 0) := by
  rfl

@[simp, grind =]
theorem isAnsatzFn_iff {f : ℝ → ℝ} :
    IsAnsatzFn f ↔
      ContDiffOn ℝ 2 f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 1 ∧ derivWithin f (Icc 0 1) 0 ≠ 0 := by
  rfl

theorem IsAnsatzFn.contDiffOn {f : ℝ → ℝ} (hf : IsAnsatzFn f) : ContDiffOn ℝ 2 f (Icc 0 1) :=
  hf.1

theorem IsAnsatzFn.eval_zero {f : ℝ → ℝ} (hf : IsAnsatzFn f) : f 0 = 0 :=
  hf.2.1

theorem IsAnsatzFn.eval_one {f : ℝ → ℝ} (hf : IsAnsatzFn f) : f 1 = 1 :=
  hf.2.2.1

theorem IsAnsatzFn.derivWithin_zero_ne_zero {f : ℝ → ℝ} (hf : IsAnsatzFn f) :
    derivWithin f (Icc 0 1) 0 ≠ 0 :=
  hf.2.2.2

/-- A globally `C^2` function `f : ℝ → ℝ` with `f 0 = 0`, `f 1 = 1`, and `deriv f 0 ≠ 0`
satisfies `IsAnsatzFn f`. -/
theorem IsAnsatzFn.of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (hd0 : deriv f 0 ≠ 0) : IsAnsatzFn f := by
  refine ⟨hf.contDiffOn, h0, h1, ?_⟩
  have hdiff : DifferentiableAt ℝ f 0 := (hf.differentiable two_ne_zero).differentiableAt
  rw [hdiff.derivWithin (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) 0 (by simp))]
  exact hd0

/-- The identity function on `ℝ` is a valid one-dimensional ansatz profile. -/
theorem isAnsatzFn_id : IsAnsatzFn id :=
  IsAnsatzFn.of_contDiff contDiff_id rfl rfl (by simp)

/-- Endpoint slope `r = f'(0)` of a profile `f` on `[0, 1]`. -/
noncomputable def slopeR (f : ℝ → ℝ) : ℝ :=
  derivWithin f (Icc 0 1) 0

theorem slopeR_def (f : ℝ → ℝ) : slopeR f = derivWithin f (Icc 0 1) 0 := by
  rfl

theorem IsAnsatzFn.slopeR_ne_zero {f : ℝ → ℝ} (hf : IsAnsatzFn f) : slopeR f ≠ 0 :=
  hf.2.2.2

theorem IsAnsatzFn.slopeR_sq_pos {f : ℝ → ℝ} (hf : IsAnsatzFn f) : 0 < (slopeR f) ^ 2 :=
  sq_pos_of_ne_zero hf.slopeR_ne_zero

@[simp, grind =]
theorem slopeR_id : slopeR id = 1 := by
  rw [slopeR_def]
  exact derivWithin_id 0 (Icc 0 1) (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) 0 (by simp))

/-- Dirichlet energy `E = ∫₀¹ f'(y)² dy` of a profile `f` on `[0, 1]`. -/
noncomputable def dirichletEnergy (f : ℝ → ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, (derivWithin f (Icc 0 1) y) ^ 2

theorem dirichletEnergy_def (f : ℝ → ℝ) :
    dirichletEnergy f = ∫ y in (0 : ℝ)..1, (derivWithin f (Icc 0 1) y) ^ 2 := by
  rfl

theorem dirichletEnergy_nonneg (f : ℝ → ℝ) : 0 ≤ dirichletEnergy f := by
  rw [dirichletEnergy_def]
  exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _

/-- Squared `L²` mass `S = ∫₀¹ f(y)² dy` of a profile `f` on `[0, 1]`. -/
noncomputable def massS (f : ℝ → ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, (f y) ^ 2

theorem massS_def (f : ℝ → ℝ) : massS f = ∫ y in (0 : ℝ)..1, (f y) ^ 2 := by
  rfl

theorem massS_nonneg (f : ℝ → ℝ) : 0 ≤ massS f := by
  rw [massS_def]
  exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _

/-- Upper support cutoff `T_A = (e^A - 1) / A` at scale parameter `A`. -/
noncomputable def cutoffTA (A : ℝ) : ℝ :=
  (Real.exp A - 1) / A

theorem cutoffTA_def (A : ℝ) : cutoffTA A = (Real.exp A - 1) / A := by
  rfl

/-- For every `0 < A`, the cutoff `cutoffTA A` exceeds `1`. -/
theorem one_lt_cutoffTA {A : ℝ} (hA : 0 < A) : 1 < cutoffTA A := by
  rw [cutoffTA_def, one_lt_div hA]
  linarith [Real.add_one_lt_exp hA.ne']

/-- For every `0 < A`, the cutoff `cutoffTA A` is strictly positive. -/
theorem cutoffTA_pos {A : ℝ} (hA : 0 < A) : 0 < cutoffTA A :=
  zero_lt_one.trans (one_lt_cutoffTA hA)

/-- Logarithmic coordinate `y_A(s) = log(1 + A s) / A`. -/
noncomputable def logCoordYA (A s : ℝ) : ℝ :=
  Real.log (1 + A * s) / A

theorem logCoordYA_def (A s : ℝ) : logCoordYA A s = Real.log (1 + A * s) / A := by
  rfl

@[simp, grind =]
theorem logCoordYA_zero (A : ℝ) : logCoordYA A 0 = 0 := by
  simp [logCoordYA_def]

/-- At the upper cutoff `T_A`, the logarithmic coordinate `y_A(T_A)` equals `1`. -/
theorem logCoordYA_cutoffTA {A : ℝ} (hA : 0 < A) : logCoordYA A (cutoffTA A) = 1 := by
  have hAne : A ≠ 0 := hA.ne'
  have hmul : 1 + A * cutoffTA A = Real.exp A := by
    rw [cutoffTA_def, mul_div_cancel₀ _ hAne]
    ring
  rw [logCoordYA_def, hmul, Real.log_exp, div_self hAne]

/-- For `0 < A`, `logCoordYA A` maps `[0, T_A]` into `[0, 1]`. -/
theorem logCoordYA_mem_Icc {A s : ℝ} (hA : 0 < A) (hs : s ∈ Icc 0 (cutoffTA A)) :
    logCoordYA A s ∈ Icc 0 1 := by
  rw [logCoordYA_def]
  have h1 : 1 ≤ 1 + A * s := by nlinarith [hs.1]
  have h2 : 1 + A * s ≤ Real.exp A := by
    have hmul : A * s ≤ Real.exp A - 1 := by
      have := mul_le_mul_of_nonneg_left hs.2 hA.le
      rwa [cutoffTA_def, mul_div_cancel₀ _ hA.ne'] at this
    linarith
  refine ⟨div_nonneg (Real.log_nonneg h1) hA.le, ?_⟩
  rw [div_le_one hA]
  exact (Real.log_le_log (by linarith) h2).trans_eq (Real.log_exp A)

/-- Cumulative reparametrized profile `H_A(s) = f(y_A(s))` for `s < T_A` and `1` for `s ≥ T_A`. -/
noncomputable def profileHA (f : ℝ → ℝ) (A s : ℝ) : ℝ :=
  if s < cutoffTA A then f (logCoordYA A s) else 1

theorem profileHA_def (f : ℝ → ℝ) (A s : ℝ) :
    profileHA f A s = if s < cutoffTA A then f (logCoordYA A s) else 1 := by
  rfl

theorem profileHA_of_lt {f : ℝ → ℝ} {A s : ℝ} (hs : s < cutoffTA A) :
    profileHA f A s = f (logCoordYA A s) := by
  simp [profileHA_def, hs]

/-- Above the cutoff `T_A`, `profileHA f A` is identically `1`. -/
theorem profileHA_of_ge {f : ℝ → ℝ} {A s : ℝ} (hs : cutoffTA A ≤ s) :
    profileHA f A s = 1 := by
  simp [profileHA_def, not_lt.mpr hs]

/-- When `f 1 = 1` and `0 < A`, `profileHA f A s = f (logCoordYA A s)` holds up to and including
the endpoint `s = cutoffTA A`. -/
theorem profileHA_of_le {f : ℝ → ℝ} (hf : f 1 = 1) {A : ℝ} (hA : 0 < A) {s : ℝ}
    (hs : s ≤ cutoffTA A) : profileHA f A s = f (logCoordYA A s) := by
  rcases hs.lt_or_eq with hlt | rfl
  · exact profileHA_of_lt hlt
  · rw [profileHA_of_ge le_rfl, logCoordYA_cutoffTA hA, hf]

@[simp, grind =]
theorem profileHA_cutoffTA (f : ℝ → ℝ) (A : ℝ) : profileHA f A (cutoffTA A) = 1 :=
  profileHA_of_ge le_rfl

theorem profileHA_zero {f : ℝ → ℝ} (hf : f 0 = 0) {A : ℝ} (hA : 0 < A) :
    profileHA f A 0 = 0 := by
  rw [profileHA_of_lt (cutoffTA_pos hA), logCoordYA_zero, hf]

/-- Reparametrized derivative weight `g_A(s) = f'(y_A(s)) / (1 + A s)` supported on `[0, T_A]`. -/
noncomputable def weightGA (f : ℝ → ℝ) (A s : ℝ) : ℝ :=
  if s ∈ Icc 0 (cutoffTA A) then
    derivWithin f (Icc 0 1) (logCoordYA A s) / (1 + A * s)
  else 0

theorem weightGA_def (f : ℝ → ℝ) (A s : ℝ) :
    weightGA f A s =
      if s ∈ Icc 0 (cutoffTA A) then
        derivWithin f (Icc 0 1) (logCoordYA A s) / (1 + A * s)
      else 0 := by
  rfl

theorem weightGA_of_mem {f : ℝ → ℝ} {A s : ℝ} (hs : s ∈ Icc 0 (cutoffTA A)) :
    weightGA f A s = derivWithin f (Icc 0 1) (logCoordYA A s) / (1 + A * s) := by
  simp [weightGA_def, hs.1, hs.2]

theorem weightGA_of_notMem {f : ℝ → ℝ} {A s : ℝ} (hs : s ∉ Icc 0 (cutoffTA A)) :
    weightGA f A s = 0 := by
  rw [weightGA_def, ite_eq_right_iff]
  exact fun h ↦ absurd h hs

/-- Squared `L²` norm `γ_A = ∫₀^{T_A} g_A(s)² ds` of `weightGA`. -/
noncomputable def gammaA (f : ℝ → ℝ) (A : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..cutoffTA A, (weightGA f A s) ^ 2

theorem gammaA_def (f : ℝ → ℝ) (A : ℝ) :
    gammaA f A = ∫ s in (0 : ℝ)..cutoffTA A, (weightGA f A s) ^ 2 := by
  rfl

/-- Reparametrized singular integral `Q_A = ∫₀^{T_A} H_A(s)² / s ds`. -/
noncomputable def integralQA (f : ℝ → ℝ) (A : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..cutoffTA A, (profileHA f A s) ^ 2 / s

theorem integralQA_def (f : ℝ → ℝ) (A : ℝ) :
    integralQA f A = ∫ s in (0 : ℝ)..cutoffTA A, (profileHA f A s) ^ 2 / s := by
  rfl

/-- First moment `𝔼 X_A = (∫₀^{T_A} s g_A(s)² ds) / γ_A` of the density `g_A² / γ_A`. -/
noncomputable def meanXA (f : ℝ → ℝ) (A : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..cutoffTA A, s * (weightGA f A s) ^ 2) / gammaA f A

theorem meanXA_def (f : ℝ → ℝ) (A : ℝ) :
    meanXA f A = (∫ s in (0 : ℝ)..cutoffTA A, s * (weightGA f A s) ^ 2) / gammaA f A := by
  rfl

/-- Probability measure on `ℝ` supported on `[0, T_A]` with density `g_A(s)² / γ_A`. -/
noncomputable def densityMeasureXA (f : ℝ → ℝ) (A : ℝ) : Measure ℝ :=
  (volume.restrict (Icc 0 (cutoffTA A))).withDensity
    (fun s ↦ ENNReal.ofReal ((weightGA f A s) ^ 2 / gammaA f A))

theorem densityMeasureXA_def (f : ℝ → ℝ) (A : ℝ) :
    densityMeasureXA f A =
      (volume.restrict (Icc 0 (cutoffTA A))).withDensity
        (fun s ↦ ENNReal.ofReal ((weightGA f A s) ^ 2 / gammaA f A)) := by
  rfl

/-! ### Private regularity and change-of-variables helpers -/

private theorem integral_Icc_eq_intervalIntegral {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    (∫ s in Icc a b, g s) = ∫ s in a..b, g s := by
  rw [intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc]

private theorem contDiffOn_derivWithin_Icc {f : ℝ → ℝ} (hf : IsAnsatzFn f) :
    ContDiffOn ℝ 1 (derivWithin f (Icc 0 1)) (Icc 0 1) :=
  hf.contDiffOn.derivWithin (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)) (by norm_num)

private theorem continuousOn_derivWithin_Icc {f : ℝ → ℝ} (hf : IsAnsatzFn f) :
    ContinuousOn (derivWithin f (Icc 0 1)) (Icc 0 1) :=
  (contDiffOn_derivWithin_Icc hf).continuousOn

private theorem differentiableOn_Icc {f : ℝ → ℝ} (hf : IsAnsatzFn f) :
    DifferentiableOn ℝ f (Icc 0 1) :=
  hf.contDiffOn.differentiableOn two_ne_zero

private theorem exists_abs_le_mul_of_isAnsatzFn {f : ℝ → ℝ} (hf : IsAnsatzFn f) :
    ∃ M : ℝ, 0 < M ∧ ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ M * y := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_derivWithin_Icc hf)
  refine ⟨max M₀ 1, by positivity, fun y hy ↦ ?_⟩
  have hbound : ∀ x ∈ Icc (0 : ℝ) 1, ‖derivWithin f (Icc 0 1) x‖ ≤ max M₀ 1 := fun x hx ↦
    (hM₀ x hx).trans (le_max_left _ _)
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_derivWithin_le
    (differentiableOn_Icc hf) hbound (left_mem_Icc.mpr zero_le_one) hy
  simpa [Real.norm_eq_abs, hf.eval_zero, abs_of_nonneg hy.1] using hmvt

private theorem exists_abs_derivWithin_sq_sub_slopeR_sq_le {f : ℝ → ℝ} (hf : IsAnsatzFn f) :
    ∃ L : ℝ, 0 < L ∧
      ∀ y ∈ Icc (0 : ℝ) 1, |(derivWithin f (Icc 0 1) y) ^ 2 - (slopeR f) ^ 2| ≤ L * y := by
  let g : ℝ → ℝ := fun y ↦ (derivWithin f (Icc 0 1) y) ^ 2
  have hg : ContDiffOn ℝ 1 g (Icc 0 1) := (contDiffOn_derivWithin_Icc hf).pow 2
  have hg_diff : DifferentiableOn ℝ g (Icc 0 1) := hg.differentiableOn one_ne_zero
  have hg_cont : ContinuousOn (derivWithin g (Icc 0 1)) (Icc 0 1) :=
    hg.continuousOn_derivWithin (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)) le_rfl
  obtain ⟨L₀, hL₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  refine ⟨max L₀ 1, by positivity, fun y hy ↦ ?_⟩
  have hbound : ∀ x ∈ Icc (0 : ℝ) 1, ‖derivWithin g (Icc 0 1) x‖ ≤ max L₀ 1 := fun x hx ↦
    (hL₀ x hx).trans (le_max_left _ _)
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_derivWithin_le
    hg_diff hbound (left_mem_Icc.mpr zero_le_one) hy
  simpa [g, slopeR_def, Real.norm_eq_abs, abs_of_nonneg hy.1] using hmvt

private theorem continuousOn_logCoordYA {A : ℝ} (hA : 0 < A) :
    ContinuousOn (logCoordYA A) (Icc 0 (cutoffTA A)) := by
  have heq : logCoordYA A = fun s ↦ Real.log (1 + A * s) / A := funext (logCoordYA_def A)
  rw [heq]
  refine ContinuousOn.div_const ?_ A
  refine ContinuousOn.log (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) ?_
  intro s hs
  have : 1 ≤ 1 + A * s := by nlinarith [hs.1]
  linarith

private theorem hasDerivAt_logCoordYA {A s : ℝ} (hA : 0 < A) (hs : 0 < 1 + A * s) :
    HasDerivAt (logCoordYA A) (1 / (1 + A * s)) s := by
  have heq : logCoordYA A = fun t ↦ Real.log (1 + A * t) / A := funext (logCoordYA_def A)
  rw [heq]
  have h1 : HasDerivAt (fun t ↦ 1 + A * t) A s := by
    simpa using (hasDerivAt_id s).const_mul A |>.const_add 1
  exact ((h1.log hs.ne').div_const A).congr_deriv (by field_simp [hA.ne', hs.ne'])

private theorem continuousOn_weightGA {f : ℝ → ℝ} (hf : IsAnsatzFn f) {A : ℝ} (hA : 0 < A) :
    ContinuousOn (weightGA f A) (Icc 0 (cutoffTA A)) := by
  have hcont : ContinuousOn
      (fun s ↦ derivWithin f (Icc 0 1) (logCoordYA A s) / (1 + A * s))
      (Icc 0 (cutoffTA A)) := by
    refine ContinuousOn.div ?_ (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) ?_
    · exact (continuousOn_derivWithin_Icc hf).comp (continuousOn_logCoordYA hA)
        fun s hs ↦ logCoordYA_mem_Icc hA hs
    · intro s hs
      have : 1 ≤ 1 + A * s := by nlinarith [hs.1]
      linarith
  exact hcont.congr fun s hs ↦ weightGA_of_mem hs

private theorem integrable_weightGA {f : ℝ → ℝ} (hf : IsAnsatzFn f) {A : ℝ} (hA : 0 < A) :
    Integrable (weightGA f A) := by
  have hsupp : Function.support (weightGA f A) ⊆ Icc 0 (cutoffTA A) :=
    fun s hs ↦ by_contra fun hnot ↦ hs (weightGA_of_notMem hnot)
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp
    (continuousOn_weightGA hf hA).integrableOn_Icc

private theorem integrable_mul_weightGA_sq {f h : ℝ → ℝ} (hf : IsAnsatzFn f) {A : ℝ}
    (hA : 0 < A) (hh : ContinuousOn h (Icc 0 (cutoffTA A))) :
    Integrable (fun s ↦ h s * (weightGA f A s) ^ 2) := by
  have hsupp : Function.support (fun s ↦ h s * (weightGA f A s) ^ 2) ⊆ Icc 0 (cutoffTA A) :=
    fun s hs ↦ by_contra fun hnot ↦ hs (by dsimp only; rw [weightGA_of_notMem hnot]; simp)
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp
    (hh.mul ((continuousOn_weightGA hf hA).pow 2)).integrableOn_Icc

private theorem integrable_weightGA_sq {f : ℝ → ℝ} (hf : IsAnsatzFn f) {A : ℝ} (hA : 0 < A) :
    Integrable (fun s ↦ (weightGA f A s) ^ 2) := by
  simpa using integrable_mul_weightGA_sq (h := fun _ ↦ 1) hf hA continuousOn_const

private theorem integral_mul_weightGA_sq_eq {f h : ℝ → ℝ} {A : ℝ} (hA : 0 < A) :
    (∫ s : ℝ, h s * (weightGA f A s) ^ 2) =
      ∫ s in (0 : ℝ)..cutoffTA A, h s * (weightGA f A s) ^ 2 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
      rw [weightGA_of_notMem hs]; simp,
    integral_Icc_eq_intervalIntegral (cutoffTA_pos hA).le]

private theorem logCoordYA_mem_Ioo {A s : ℝ} (hA : 0 < A) (hs : s ∈ Ioo 0 (cutoffTA A)) :
    logCoordYA A s ∈ Ioo 0 1 := by
  rw [logCoordYA_def]
  have h1 : 1 < 1 + A * s := by nlinarith [hs.1]
  have h2 : 1 + A * s < Real.exp A := by
    have hmul : A * s < Real.exp A - 1 := by
      have := mul_lt_mul_of_pos_left hs.2 hA
      rwa [cutoffTA_def, mul_div_cancel₀ _ hA.ne'] at this
    linarith
  refine ⟨div_pos (Real.log_pos h1) hA, ?_⟩
  rw [div_lt_one hA]
  exact (Real.log_lt_log (by linarith) h2).trans_eq (Real.log_exp A)

private theorem intervalIntegral_weightGA_sub {f : ℝ → ℝ} (hf : IsAnsatzFn f) {A a b : ℝ}
    (hA : 0 < A) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ cutoffTA A) :
    ∫ s in a..b, weightGA f A s = f (logCoordYA A b) - f (logCoordYA A a) := by
  have hcont : ContinuousOn (fun s ↦ f (logCoordYA A s)) (Icc a b) :=
    (hf.contDiffOn.continuousOn.comp (continuousOn_logCoordYA hA)
      fun s hs ↦ logCoordYA_mem_Icc hA hs).mono (Icc_subset_Icc ha hb)
  have hderiv : ∀ s ∈ Ioo a b, HasDerivAt (fun t ↦ f (logCoordYA A t)) (weightGA f A s) s := by
    intro s hs
    have hs_oo : s ∈ Ioo 0 (cutoffTA A) := ⟨ha.trans_lt hs.1, hs.2.trans_le hb⟩
    have hs_cc : s ∈ Icc 0 (cutoffTA A) := ⟨hs_oo.1.le, hs_oo.2.le⟩
    have hy_oo : logCoordYA A s ∈ Ioo 0 1 := logCoordYA_mem_Ioo hA hs_oo
    have hdf : HasDerivAt f (derivWithin f (Icc 0 1) (logCoordYA A s)) (logCoordYA A s) :=
      ((differentiableOn_Icc hf _ ⟨hy_oo.1.le, hy_oo.2.le⟩).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds hy_oo.1 hy_oo.2)
    have hcomp := hdf.comp s (hasDerivAt_logCoordYA hA (by nlinarith [hs_oo.1]))
    rwa [weightGA_of_mem hs_cc, div_eq_mul_one_div]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv
    (integrable_weightGA hf hA).intervalIntegrable

/-! ### Normalization and tail identities for `weightGA` and `profileHA` -/

/-- Above `cutoffTA A`, the interval integral of `weightGA f A` vanishes on `[a, b]`. -/
theorem integral_weightGA_of_cutoffTA_le {f : ℝ → ℝ} {A a b : ℝ} (ha : cutoffTA A ≤ a)
    (hab : a ≤ b) : ∫ s in a..b, weightGA f A s = 0 := by
  rw [intervalIntegral.integral_of_le hab]
  have hzero : EqOn (weightGA f A) 0 (Ioc a b) := fun s hs ↦
    weightGA_of_notMem fun hmem ↦ by linarith [hmem.2, hs.1]
  rw [setIntegral_congr_fun measurableSet_Ioc hzero]
  simp

/-- For `a ∈ [0, T_A]`, `∫_a^{T_A} g_A(s) ds = 1 - H_A(a)`. -/
theorem integral_weightGA_cutoffTA_eq_one_sub_profileHA {f : ℝ → ℝ} (hf : IsAnsatzFn f) {A a : ℝ}
    (hA : 1 < A) (ha : a ∈ Icc 0 (cutoffTA A)) :
    ∫ s in a..cutoffTA A, weightGA f A s = 1 - profileHA f A a := by
  have hA0 : 0 < A := zero_lt_one.trans hA
  rw [intervalIntegral_weightGA_sub hf hA0 ha.1 ha.2 le_rfl,
    logCoordYA_cutoffTA hA0, hf.eval_one, profileHA_of_le hf.eval_one hA0 ha.2]

/-- Fundamental normalization `∫₀^{T_A} g_A(s) ds = 1`. -/
theorem integral_weightGA_zero_cutoffTA {f : ℝ → ℝ} (hf : IsAnsatzFn f) {A : ℝ} (hA : 1 < A) :
    ∫ s in (0 : ℝ)..cutoffTA A, weightGA f A s = 1 := by
  have hA0 : 0 < A := zero_lt_one.trans hA
  rw [integral_weightGA_cutoffTA_eq_one_sub_profileHA hf hA ⟨le_rfl, (cutoffTA_pos hA0).le⟩,
    profileHA_zero hf.eval_zero hA0, sub_zero]

/-- For every `0 ≤ a ≤ b` with `T_A ≤ b`, `∫_a^b g_A(s) ds = 1 - H_A(a)`. -/
theorem intervalIntegral_weightGA_eq_one_sub_profileHA {f : ℝ → ℝ} (hf : IsAnsatzFn f) {A a b : ℝ}
    (hA : 1 < A) (ha : 0 ≤ a) (hab : a ≤ b) (hb : cutoffTA A ≤ b) :
    ∫ s in a..b, weightGA f A s = 1 - profileHA f A a := by
  have hA0 : 0 < A := zero_lt_one.trans hA
  rcases le_total a (cutoffTA A) with haT | hTa
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      (b := cutoffTA A) (integrable_weightGA hf hA0).intervalIntegrable
      (integrable_weightGA hf hA0).intervalIntegrable,
      integral_weightGA_cutoffTA_eq_one_sub_profileHA hf hA ⟨ha, haT⟩,
      integral_weightGA_of_cutoffTA_le le_rfl hb, add_zero]
  · rw [integral_weightGA_of_cutoffTA_le hTa hab, profileHA_of_ge hTa, sub_self]

/-- Set-integral tail identity `∫_{s ∈ [a, b]} g_A(s) ds = 1 - H_A(a)` for `0 ≤ a ≤ b` and
`T_A ≤ b`, covering both `a ≤ T_A` and `a > T_A` uniformly. -/
theorem integral_weightGA_Icc_eq_one_sub_profileHA {f : ℝ → ℝ} (hf : IsAnsatzFn f) {A a b : ℝ}
    (hA : 1 < A) (ha : 0 ≤ a) (hab : a ≤ b) (hb : cutoffTA A ≤ b) :
    ∫ s in Icc a b, weightGA f A s = 1 - profileHA f A a := by
  rw [integral_Icc_eq_intervalIntegral hab]
  exact intervalIntegral_weightGA_eq_one_sub_profileHA hf hA ha hab hb

/-- Strict positivity `0 < γ_A` for every `IsAnsatzFn f` and `1 < A`. -/
theorem gammaA_pos {f : ℝ → ℝ} (hf : IsAnsatzFn f) {A : ℝ} (hA : 1 < A) : 0 < gammaA f A := by
  have hA0 : 0 < A := zero_lt_one.trans hA
  have hT : 0 < cutoffTA A := cutoffTA_pos hA0
  have hg1 : IntervalIntegrable (weightGA f A) volume 0 (cutoffTA A) :=
    (integrable_weightGA hf hA0).intervalIntegrable
  have hg2 : IntervalIntegrable (fun s ↦ (weightGA f A s) ^ 2) volume 0 (cutoffTA A) :=
    (integrable_weightGA_sq hf hA0).intervalIntegrable
  have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..cutoffTA A, (weightGA f A s - (cutoffTA A)⁻¹) ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  have hexp :
      (∫ s in (0 : ℝ)..cutoffTA A, (weightGA f A s - (cutoffTA A)⁻¹) ^ 2) =
        gammaA f A - (cutoffTA A)⁻¹ := by
    have hfun : (fun s ↦ (weightGA f A s - (cutoffTA A)⁻¹) ^ 2) =
        fun s ↦ ((weightGA f A s) ^ 2 - 2 * (cutoffTA A)⁻¹ * weightGA f A s) +
          (cutoffTA A)⁻¹ ^ 2 := by
      ext s; ring
    rw [hfun, intervalIntegral.integral_add (hg2.sub (hg1.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hg2 (hg1.const_mul _),
      intervalIntegral.integral_const_mul, integral_weightGA_zero_cutoffTA hf hA,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← gammaA_def]
    field_simp [hT.ne']
    ring
  linarith [inv_pos.mpr hT]

/-- The measure `densityMeasureXA f A` with density `g_A(s)² / γ_A` on `[0, T_A]` is a probability
measure. -/
theorem isProbabilityMeasure_densityMeasureXA {f : ℝ → ℝ} (hf : IsAnsatzFn f) {A : ℝ}
    (hA : 1 < A) : IsProbabilityMeasure (densityMeasureXA f A) := by
  have hA0 : 0 < A := zero_lt_one.trans hA
  have hT : 0 ≤ cutoffTA A := (cutoffTA_pos hA0).le
  have hγ : 0 < gammaA f A := gammaA_pos hf hA
  refine ⟨?_⟩
  rw [densityMeasureXA_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : IntegrableOn (fun s ↦ (weightGA f A s) ^ 2 / gammaA f A) (Icc 0 (cutoffTA A)) :=
    ((integrable_weightGA_sq hf hA0).div_const _).integrableOn
  have hnn : 0 ≤ᶠ[ae (volume.restrict (Icc 0 (cutoffTA A)))]
      fun s ↦ (weightGA f A s) ^ 2 / gammaA f A :=
    Filter.Eventually.of_forall fun s ↦ div_nonneg (sq_nonneg _) hγ.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_div,
    integral_Icc_eq_intervalIntegral hT, ← gammaA_def, div_self hγ.ne', ENNReal.ofReal_one]

/-- The expectation of the identity under `densityMeasureXA f A` equals `meanXA f A`. -/
theorem integral_id_densityMeasureXA {f : ℝ → ℝ} (hf : IsAnsatzFn f) {A : ℝ} (hA : 1 < A) :
    (∫ s, s ∂densityMeasureXA f A) = meanXA f A := by
  have hA0 : 0 < A := zero_lt_one.trans hA
  have hT : 0 ≤ cutoffTA A := (cutoffTA_pos hA0).le
  have hγ : 0 < gammaA f A := gammaA_pos hf hA
  let w : ℝ → ℝ := fun s ↦ (weightGA f A s) ^ 2 / gammaA f A
  have hw_ae : AEMeasurable (fun s ↦ ENNReal.ofReal (w s)) (volume.restrict (Icc 0 (cutoffTA A))) :=
    ((integrable_weightGA_sq hf hA0).div_const _).integrableOn.aemeasurable.ennreal_ofReal
  have hw_top : ∀ᵐ s ∂volume.restrict (Icc 0 (cutoffTA A)), ENNReal.ofReal (w s) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [densityMeasureXA_def, integral_withDensity_eq_integral_toReal_smul₀ hw_ae hw_top]
  have hcongr : ∀ s,
      (ENNReal.ofReal (w s)).toReal • s = (s * (weightGA f A s) ^ 2) / gammaA f A := by
    intro s
    rw [ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) hγ.le), smul_eq_mul]
    ring
  simp_rw [hcongr]
  rw [integral_div, integral_Icc_eq_intervalIntegral hT, meanXA_def]

/-! ### Exponential integral representations and large-`A` asymptotics -/

private noncomputable def expCoordSA (A y : ℝ) : ℝ :=
  (Real.exp (A * y) - 1) / A

private theorem expCoordSA_zero (A : ℝ) : expCoordSA A 0 = 0 := by
  simp [expCoordSA]

private theorem expCoordSA_one (A : ℝ) : expCoordSA A 1 = cutoffTA A := by
  simp [expCoordSA, cutoffTA_def]

private theorem hasDerivAt_expCoordSA (A : ℝ) (hA : A ≠ 0) (y : ℝ) :
    HasDerivAt (expCoordSA A) (Real.exp (A * y)) y := by
  have h1 : HasDerivAt (fun t ↦ A * t) A y := by simpa using (hasDerivAt_id y).const_mul A
  exact (((h1.exp.sub_const 1).div_const A).congr_deriv (by field_simp [hA]))

private theorem expCoordSA_mem_Icc {A y : ℝ} (hA : 0 < A) (hy : y ∈ Icc 0 1) :
    expCoordSA A y ∈ Icc 0 (cutoffTA A) := by
  rw [cutoffTA_def]
  refine ⟨div_nonneg ?_ hA.le, div_le_div_of_nonneg_right ?_ hA.le⟩
  · linarith [Real.one_le_exp (mul_nonneg hA.le hy.1)]
  · linarith [Real.exp_le_exp.mpr (mul_le_of_le_one_right hA.le hy.2)]

private theorem one_add_mul_expCoordSA {A y : ℝ} (hA : A ≠ 0) :
    1 + A * expCoordSA A y = Real.exp (A * y) := by
  rw [expCoordSA, mul_div_cancel₀ _ hA]
  ring

private theorem logCoordYA_expCoordSA {A y : ℝ} (hA : A ≠ 0) :
    logCoordYA A (expCoordSA A y) = y := by
  rw [logCoordYA_def, one_add_mul_expCoordSA hA, Real.log_exp, mul_div_cancel_left₀ _ hA]

/-- Exact exponential integral formula `γ_A = ∫₀¹ f'(y)² e^{-A y} dy` for `1 < A`. -/
theorem gammaA_eq_integral_exp {f : ℝ → ℝ} (hf : IsAnsatzFn f) {A : ℝ} (hA : 1 < A) :
    gammaA f A = ∫ y in (0 : ℝ)..1, (derivWithin f (Icc 0 1) y) ^ 2 * Real.exp (-A * y) := by
  have hA0 : 0 < A := zero_lt_one.trans hA
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (a := (0 : ℝ)) (b := 1) (f := expCoordSA A) (f' := fun y ↦ Real.exp (A * y))
    (g := fun s ↦ (weightGA f A s) ^ 2)
    (fun y _ ↦ hasDerivAt_expCoordSA A hA0.ne' y)
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    (((continuousOn_weightGA hf hA0).pow 2).mono (by
      rintro _ ⟨y, hy, rfl⟩
      rw [uIcc_of_le zero_le_one] at hy
      exact expCoordSA_mem_Icc hA0 hy))
  rw [expCoordSA_zero, expCoordSA_one] at hsub
  rw [gammaA_def, ← hsub]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le zero_le_one] at hy
  simp only [Function.comp_apply]
  rw [weightGA_of_mem (expCoordSA_mem_Icc hA0 hy), logCoordYA_expCoordSA hA0.ne',
    one_add_mul_expCoordSA hA0.ne', neg_mul, Real.exp_neg]
  have hexp : Real.exp (A * y) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hexp]

private theorem integral_exp_neg_mul {A : ℝ} (hA : A ≠ 0) :
    (∫ y in (0 : ℝ)..1, Real.exp (-A * y)) = (1 - Real.exp (-A)) / A := by
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ -(Real.exp (-A * t)) / A) (Real.exp (-A * y)) y := by
    intro y _
    have h1 : HasDerivAt (fun t ↦ -A * t) (-A) y := by
      simpa using (hasDerivAt_id y).const_mul (-A)
    exact ((h1.exp.neg.div_const A).congr_deriv (by field_simp [hA]))
  have hint : IntervalIntegrable (fun y ↦ Real.exp (-A * y)) volume 0 1 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp
  ring

private theorem integral_mul_exp_neg_mul {A : ℝ} (hA : A ≠ 0) :
    (∫ y in (0 : ℝ)..1, y * Real.exp (-A * y)) = (1 - (1 + A) * Real.exp (-A)) / A ^ 2 := by
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ -((1 + A * t) * Real.exp (-A * t)) / A ^ 2)
        (y * Real.exp (-A * y)) y := by
    intro y _
    have hlin : HasDerivAt (fun t ↦ 1 + A * t) A y := by
      simpa using (hasDerivAt_id y).const_mul A |>.const_add 1
    have hexp : HasDerivAt (fun t ↦ Real.exp (-A * t)) (Real.exp (-A * y) * (-A)) y := by
      have h1 : HasDerivAt (fun t ↦ -A * t) (-A) y := by
        simpa using (hasDerivAt_id y).const_mul (-A)
      exact h1.exp
    exact (((hlin.mul hexp).neg.div_const (A ^ 2)).congr_deriv (by field_simp [hA]; ring))
  have hint : IntervalIntegrable (fun y ↦ y * Real.exp (-A * y)) volume 0 1 :=
    (continuous_id.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp
  ring

/-- Large-`A` asymptotic `γ_A = r² / A + O_f(1 / A²)` for `1 < A`. -/
theorem exists_abs_gammaA_sub_le {f : ℝ → ℝ} (hf : IsAnsatzFn f) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 1 < A → |gammaA f A - (slopeR f) ^ 2 / A| ≤ C / A ^ 2 := by
  obtain ⟨L, hLpos, hL⟩ := exists_abs_derivWithin_sq_sub_slopeR_sq_le hf
  refine ⟨L + (slopeR f) ^ 2, add_pos hLpos hf.slopeR_sq_pos, fun A hA ↦ ?_⟩
  have hA0 : 0 < A := zero_lt_one.trans hA
  have hint_f : IntervalIntegrable
      (fun y ↦ (derivWithin f (Icc 0 1) y) ^ 2 * Real.exp (-A * y)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact ((continuousOn_derivWithin_Icc hf).pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hint_r : IntervalIntegrable (fun y ↦ (slopeR f) ^ 2 * Real.exp (-A * y)) volume 0 1 :=
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  have hr_int : (∫ y in (0 : ℝ)..1, (slopeR f) ^ 2 * Real.exp (-A * y)) =
      (slopeR f) ^ 2 / A - (slopeR f) ^ 2 * Real.exp (-A) / A := by
    rw [intervalIntegral.integral_const_mul, integral_exp_neg_mul hA0.ne']
    ring
  have hsplit : gammaA f A - (slopeR f) ^ 2 / A =
      (∫ y in (0 : ℝ)..1, ((derivWithin f (Icc 0 1) y) ^ 2 - (slopeR f) ^ 2) *
        Real.exp (-A * y)) - (slopeR f) ^ 2 * Real.exp (-A) / A := by
    rw [gammaA_eq_integral_exp hf hA]
    have hsub_fn :
        (fun y ↦ ((derivWithin f (Icc 0 1) y) ^ 2 - (slopeR f) ^ 2) * Real.exp (-A * y)) =
          fun y ↦ (derivWithin f (Icc 0 1) y) ^ 2 * Real.exp (-A * y) -
            (slopeR f) ^ 2 * Real.exp (-A * y) := by
      ext y; ring
    rw [hsub_fn, intervalIntegral.integral_sub hint_f hint_r, hr_int]
    ring
  have hterm1 :
      |∫ y in (0 : ℝ)..1, ((derivWithin f (Icc 0 1) y) ^ 2 - (slopeR f) ^ 2) *
        Real.exp (-A * y)| ≤ L / A ^ 2 := by
    have hle1 : |∫ y in (0 : ℝ)..1, ((derivWithin f (Icc 0 1) y) ^ 2 - (slopeR f) ^ 2) *
        Real.exp (-A * y)| ≤
        ∫ y in (0 : ℝ)..1, |((derivWithin f (Icc 0 1) y) ^ 2 - (slopeR f) ^ 2) *
          Real.exp (-A * y)| :=
      intervalIntegral.abs_integral_le_integral_abs zero_le_one
    have hint_maj : IntervalIntegrable (fun y ↦ L * (y * Real.exp (-A * y))) volume 0 1 :=
      (continuous_const.mul (continuous_id.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
    have hint_sub : IntervalIntegrable
        (fun y ↦ ((derivWithin f (Icc 0 1) y) ^ 2 - (slopeR f) ^ 2) * Real.exp (-A * y))
        volume 0 1 := by
      simpa only [sub_mul] using hint_f.sub hint_r
    have hle2 : (∫ y in (0 : ℝ)..1,
        |((derivWithin f (Icc 0 1) y) ^ 2 - (slopeR f) ^ 2) * Real.exp (-A * y)|) ≤
        ∫ y in (0 : ℝ)..1, L * (y * Real.exp (-A * y)) := by
      refine intervalIntegral.integral_mono_on zero_le_one hint_sub.abs hint_maj
        fun y hy ↦ ?_
      rw [abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hL y hy) (Real.exp_pos _).le
    have hle3 : (∫ y in (0 : ℝ)..1, L * (y * Real.exp (-A * y))) ≤ L / A ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_mul_exp_neg_mul hA0.ne', mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg A)
      have : 0 ≤ (1 + A) * Real.exp (-A) := mul_nonneg (by linarith) (Real.exp_pos _).le
      nlinarith
    exact hle1.trans (hle2.trans hle3)
  have hterm2 : |(slopeR f) ^ 2 * Real.exp (-A) / A| ≤ (slopeR f) ^ 2 / A ^ 2 := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hA0.le)]
    have hexp_inv : Real.exp (-A) ≤ A⁻¹ := by
      rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos A) hA0]
      linarith [Real.add_one_le_exp A]
    calc
      (slopeR f) ^ 2 * Real.exp (-A) / A ≤ (slopeR f) ^ 2 * A⁻¹ / A := by gcongr
      _ = (slopeR f) ^ 2 / A ^ 2 := by field_simp [hA0.ne']
  rw [hsplit]
  calc
    |(∫ y in (0 : ℝ)..1, ((derivWithin f (Icc 0 1) y) ^ 2 - (slopeR f) ^ 2) *
        Real.exp (-A * y)) - (slopeR f) ^ 2 * Real.exp (-A) / A|
      ≤ |∫ y in (0 : ℝ)..1, ((derivWithin f (Icc 0 1) y) ^ 2 - (slopeR f) ^ 2) *
          Real.exp (-A * y)| + |(slopeR f) ^ 2 * Real.exp (-A) / A| := abs_sub _ _
    _ ≤ L / A ^ 2 + (slopeR f) ^ 2 / A ^ 2 := add_le_add hterm1 hterm2
    _ = (L + (slopeR f) ^ 2) / A ^ 2 := by ring

private theorem logCoordYA_le_self {A s : ℝ} (hA : 0 < A) (hs : 0 ≤ s) :
    logCoordYA A s ≤ s := by
  rw [logCoordYA_def, div_le_iff₀ hA]
  have h1 : 0 < 1 + A * s := by positivity
  linarith [Real.log_le_sub_one_of_pos h1]

private theorem continuousOn_profileHA_sq_div {f : ℝ → ℝ} (hf : IsAnsatzFn f) {A : ℝ}
    (hA : 0 < A) : ContinuousOn (fun s ↦ (profileHA f A s) ^ 2 / s) (Icc 0 (cutoffTA A)) := by
  obtain ⟨M, hMpos, hM⟩ := exists_abs_le_mul_of_isAnsatzFn hf
  intro s₀ hs₀
  rcases eq_or_lt_of_le hs₀.1 with rfl | hs₀_pos
  · rw [ContinuousWithinAt, profileHA_zero hf.eval_zero hA, zero_pow two_ne_zero, zero_div]
    have htend : Tendsto (fun s ↦ M ^ 2 * s) (nhdsWithin 0 (Icc 0 (cutoffTA A))) (nhds 0) := by
      simpa using ((continuous_id.const_mul (M ^ 2)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact div_nonneg (sq_nonneg _) hs.1
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simp
      · have hfy : |f (logCoordYA A s)| ≤ M * s :=
          (hM _ (logCoordYA_mem_Icc hA hs)).trans
            (mul_le_mul_of_nonneg_left (logCoordYA_le_self hA hs.1) hMpos.le)
        have hsq : (profileHA f A s) ^ 2 ≤ (M * s) ^ 2 := by
          rw [profileHA_of_le hf.eval_one hA hs.2, sq_le_sq,
            abs_of_nonneg (mul_nonneg hMpos.le hs.1)]
          exact hfy
        rw [div_le_iff₀ hs_pos]
        linarith
  · have hcont :
        ContinuousOn (fun s ↦ (f (logCoordYA A s)) ^ 2 / s) (Icc 0 (cutoffTA A) \ {0}) := by
      refine ContinuousOn.div ?_ continuousOn_id fun s hs ↦ hs.2
      exact ((hf.contDiffOn.continuousOn.comp (continuousOn_logCoordYA hA)
        fun s hs ↦ logCoordYA_mem_Icc hA hs).pow 2).mono sdiff_subset
    have hnhds : Icc 0 (cutoffTA A) \ {0} ∈ nhdsWithin s₀ (Icc 0 (cutoffTA A)) :=
      Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hs₀_pos.ne'))
    refine ((hcont s₀ ⟨hs₀, hs₀_pos.ne'⟩).mono_of_mem_nhdsWithin hnhds).congr (fun s hs ↦ ?_) ?_
    · rw [profileHA_of_le hf.eval_one hA hs.2]
    · rw [profileHA_of_le hf.eval_one hA hs₀.2]

private theorem continuousOn_sq_div_one_sub_exp {f : ℝ → ℝ} (hf : IsAnsatzFn f) {A : ℝ}
    (hA : 0 < A) : ContinuousOn (fun y ↦ (f y) ^ 2 / (1 - Real.exp (-A * y))) (Icc 0 1) := by
  obtain ⟨M, hMpos, hM⟩ := exists_abs_le_mul_of_isAnsatzFn hf
  intro y₀ hy₀
  rcases eq_or_lt_of_le hy₀.1 with rfl | hy₀_pos
  · rw [ContinuousWithinAt, hf.eval_zero, zero_pow two_ne_zero, zero_div]
    have htend : Tendsto (fun y ↦ (M ^ 2 * Real.exp A / A) * y) (nhdsWithin 0 (Icc 0 1))
        (nhds 0) := by
      simpa using ((continuous_id.const_mul (M ^ 2 * Real.exp A / A)).tendsto (0 : ℝ)).mono_left
        nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
      · simp
      · have : -A * y < 0 := by nlinarith
        exact div_nonneg (sq_nonneg _) (by linarith [Real.exp_lt_one_iff.mpr this])
    · filter_upwards [self_mem_nhdsWithin] with y hy
      rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
      · simp
      · have hAy : 0 < A * y := mul_pos hA hy_pos
        have hden_ge : Real.exp (-A) * (A * y) ≤ 1 - Real.exp (-A * y) := by
          have hden_eq : 1 - Real.exp (-A * y) = Real.exp (-A * y) * (Real.exp (A * y) - 1) := by
            rw [mul_sub, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
          rw [hden_eq]
          exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hy.2]))
            (by linarith [Real.add_one_le_exp (A * y)]) hAy.le (Real.exp_pos _).le
        have hfy : (f y) ^ 2 ≤ M ^ 2 * y ^ 2 := by
          have := sq_le_sq.mpr ((hM y hy).trans_eq (abs_of_nonneg (mul_nonneg hMpos.le hy.1)).symm)
          linarith
        calc
          (f y) ^ 2 / (1 - Real.exp (-A * y))
            ≤ (M ^ 2 * y ^ 2) / (Real.exp (-A) * (A * y)) :=
              div_le_div₀ (by positivity) hfy (mul_pos (Real.exp_pos _) hAy) hden_ge
          _ = (M ^ 2 * Real.exp A / A) * y := by
              rw [Real.exp_neg]
              field_simp [hA.ne', hy_pos.ne', (Real.exp_pos A).ne']
  · have hcont : ContinuousOn (fun y ↦ (f y) ^ 2 / (1 - Real.exp (-A * y))) (Icc 0 1 \ {0}) := by
      refine ContinuousOn.div ((hf.contDiffOn.continuousOn.pow 2).mono sdiff_subset)
        (continuousOn_const.sub
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn) ?_
      intro y hy
      have hy_pos : 0 < y := lt_of_le_of_ne hy.1.1 (Ne.symm hy.2)
      have : -A * y < 0 := by nlinarith
      linarith [Real.exp_lt_one_iff.mpr this]
    have hnhds : Icc 0 1 \ {0} ∈ nhdsWithin y₀ (Icc 0 1) :=
      Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hy₀_pos.ne'))
    exact (hcont y₀ ⟨hy₀, hy₀_pos.ne'⟩).mono_of_mem_nhdsWithin hnhds

/-- Exact exponential integral formula `Q_A = A ∫₀¹ f(y)² / (1 - e^{-A y}) dy` for `1 < A`. -/
theorem integralQA_eq_integral_exp {f : ℝ → ℝ} (hf : IsAnsatzFn f) {A : ℝ} (hA : 1 < A) :
    integralQA f A = A * ∫ y in (0 : ℝ)..1, (f y) ^ 2 / (1 - Real.exp (-A * y)) := by
  have hA0 : 0 < A := zero_lt_one.trans hA
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (a := (0 : ℝ)) (b := 1) (f := expCoordSA A) (f' := fun y ↦ Real.exp (A * y))
    (g := fun s ↦ (profileHA f A s) ^ 2 / s)
    (fun y _ ↦ hasDerivAt_expCoordSA A hA0.ne' y)
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    ((continuousOn_profileHA_sq_div hf hA0).mono (by
      rintro _ ⟨y, hy, rfl⟩
      rw [uIcc_of_le zero_le_one] at hy
      exact expCoordSA_mem_Icc hA0 hy))
  rw [expCoordSA_zero, expCoordSA_one] at hsub
  rw [integralQA_def, ← hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le zero_le_one] at hy
  simp only [Function.comp_apply]
  rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
  · simp [expCoordSA_zero, hf.eval_zero, profileHA_zero hf.eval_zero hA0]
  · have hs_mem := expCoordSA_mem_Icc hA0 hy
    rw [profileHA_of_le hf.eval_one hA0 hs_mem.2, logCoordYA_expCoordSA hA0.ne', expCoordSA]
    have hexp_gt : 1 < Real.exp (A * y) := Real.one_lt_exp_iff.mpr (mul_pos hA0 hy_pos)
    have hnum_ne : Real.exp (A * y) - 1 ≠ 0 := sub_ne_zero.mpr hexp_gt.ne'
    have hden_eq : 1 - Real.exp (-A * y) = (Real.exp (A * y) - 1) / Real.exp (A * y) := by
      rw [sub_div, div_self (Real.exp_pos _).ne', neg_mul, Real.exp_neg, one_div]
    rw [hden_eq]
    field_simp [hA0.ne', hnum_ne, (Real.exp_pos (A * y)).ne']

/-- Large-`A` asymptotic `Q_A = A S + O_f(1)` for `1 < A`. -/
theorem exists_abs_integralQA_sub_le {f : ℝ → ℝ} (hf : IsAnsatzFn f) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 1 < A → |integralQA f A - A * massS f| ≤ C := by
  obtain ⟨M, hMpos, hM⟩ := exists_abs_le_mul_of_isAnsatzFn hf
  refine ⟨M ^ 2, sq_pos_of_pos hMpos, fun A hA ↦ ?_⟩
  have hA0 : 0 < A := zero_lt_one.trans hA
  have hint1 : IntervalIntegrable (fun y ↦ (f y) ^ 2 / (1 - Real.exp (-A * y))) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_sq_div_one_sub_exp hf hA0
  have hint2 : IntervalIntegrable (fun y ↦ (f y) ^ 2) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact hf.contDiffOn.continuousOn.pow 2
  have hdiff : integralQA f A - A * massS f =
      A * ∫ y in (0 : ℝ)..1, ((f y) ^ 2 / (1 - Real.exp (-A * y)) - (f y) ^ 2) := by
    rw [integralQA_eq_integral_exp hf hA, massS_def, ← mul_sub,
      intervalIntegral.integral_sub hint1 hint2]
  have hnn : 0 ≤ ∫ y in (0 : ℝ)..1, ((f y) ^ 2 / (1 - Real.exp (-A * y)) - (f y) ^ 2) := by
    refine intervalIntegral.integral_nonneg zero_le_one fun y hy ↦ ?_
    rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
    · simp [hf.eval_zero]
    · have hden_pos : 0 < 1 - Real.exp (-A * y) := by
        have : -A * y < 0 := by nlinarith
        linarith [Real.exp_lt_one_iff.mpr this]
      have hden_le : 1 - Real.exp (-A * y) ≤ 1 := by linarith [Real.exp_pos (-A * y)]
      exact sub_nonneg.mpr (le_div_self (sq_nonneg _) hden_pos hden_le)
  have hub : (∫ y in (0 : ℝ)..1, ((f y) ^ 2 / (1 - Real.exp (-A * y)) - (f y) ^ 2)) ≤
      M ^ 2 / A := by
    have hmaj : (∫ y in (0 : ℝ)..1, ((f y) ^ 2 / (1 - Real.exp (-A * y)) - (f y) ^ 2)) ≤
        ∫ _ in (0 : ℝ)..1, M ^ 2 / A := by
      refine intervalIntegral.integral_mono_on zero_le_one (hint1.sub hint2)
        intervalIntegrable_const fun y hy ↦ ?_
      rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
      · rw [hf.eval_zero, zero_pow two_ne_zero, zero_div, sub_zero]
        positivity
      · have hAy : 0 < A * y := mul_pos hA0 hy_pos
        have hexp_sub : A * y ≤ Real.exp (A * y) - 1 := by
          linarith [Real.add_one_le_exp (A * y)]
        have hexp_pos : 0 < Real.exp (A * y) - 1 := lt_of_lt_of_le hAy hexp_sub
        have hident : (f y) ^ 2 / (1 - Real.exp (-A * y)) - (f y) ^ 2 =
            (f y) ^ 2 / (Real.exp (A * y) - 1) := by
          have hden_eq : 1 - Real.exp (-A * y) = (Real.exp (A * y) - 1) / Real.exp (A * y) := by
            rw [sub_div, div_self (Real.exp_pos _).ne', neg_mul, Real.exp_neg, one_div]
          rw [hden_eq]
          field_simp [hexp_pos.ne', (Real.exp_pos (A * y)).ne']
          ring
        have hfy : (f y) ^ 2 ≤ M ^ 2 * y ^ 2 := by
          have := sq_le_sq.mpr ((hM y hy).trans_eq (abs_of_nonneg (mul_nonneg hMpos.le hy.1)).symm)
          linarith
        rw [hident]
        calc
          (f y) ^ 2 / (Real.exp (A * y) - 1) ≤ (M ^ 2 * y ^ 2) / (A * y) :=
            div_le_div₀ (by positivity) hfy hAy hexp_sub
          _ = (M ^ 2 / A) * y := by field_simp [hA0.ne', hy_pos.ne']
          _ ≤ (M ^ 2 / A) * 1 := mul_le_mul_of_nonneg_left hy.2 (by positivity)
          _ = M ^ 2 / A := mul_one _
    simpa using hmaj
  rw [hdiff, abs_of_nonneg (mul_nonneg hA0.le hnn)]
  calc
    A * (∫ y in (0 : ℝ)..1, ((f y) ^ 2 / (1 - Real.exp (-A * y)) - (f y) ^ 2))
      ≤ A * (M ^ 2 / A) := mul_le_mul_of_nonneg_left hub hA0.le
    _ = M ^ 2 := mul_div_cancel₀ _ hA0.ne'

/-- Exact identity `𝔼 X_A = (E - γ_A) / (A γ_A)` for `1 < A`. -/
theorem meanXA_eq {f : ℝ → ℝ} (hf : IsAnsatzFn f) {A : ℝ} (hA : 1 < A) :
    meanXA f A = (dirichletEnergy f - gammaA f A) / (A * gammaA f A) := by
  have hA0 : 0 < A := zero_lt_one.trans hA
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (a := (0 : ℝ)) (b := 1) (f := expCoordSA A) (f' := fun y ↦ Real.exp (A * y))
    (g := fun s ↦ s * (weightGA f A s) ^ 2)
    (fun y _ ↦ hasDerivAt_expCoordSA A hA0.ne' y)
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    ((continuousOn_id.mul ((continuousOn_weightGA hf hA0).pow 2)).mono (by
      rintro _ ⟨y, hy, rfl⟩
      rw [uIcc_of_le zero_le_one] at hy
      exact expCoordSA_mem_Icc hA0 hy))
  have hint_E : IntervalIntegrable (fun y ↦ (derivWithin f (Icc 0 1) y) ^ 2) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact (continuousOn_derivWithin_Icc hf).pow 2
  have hint_γ : IntervalIntegrable
      (fun y ↦ (derivWithin f (Icc 0 1) y) ^ 2 * Real.exp (-A * y)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact ((continuousOn_derivWithin_Icc hf).pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hnum : A * (∫ s in (0 : ℝ)..cutoffTA A, s * (weightGA f A s) ^ 2) =
      dirichletEnergy f - gammaA f A := by
    rw [← expCoordSA_zero A, ← expCoordSA_one A, ← hsub,
      ← intervalIntegral.integral_const_mul, dirichletEnergy_def,
      gammaA_eq_integral_exp hf hA, ← intervalIntegral.integral_sub hint_E hint_γ]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le zero_le_one] at hy
    simp only [Function.comp_apply]
    rw [weightGA_of_mem (expCoordSA_mem_Icc hA0 hy), logCoordYA_expCoordSA hA0.ne',
      one_add_mul_expCoordSA hA0.ne', expCoordSA, neg_mul, Real.exp_neg]
    have hexp : Real.exp (A * y) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hA0.ne', hexp]
  rw [meanXA_def, ← hnum]
  field_simp [hA0.ne', (gammaA_pos hf hA).ne']

/-- Large-`A` limit `𝔼 X_A → E / r²` as `A → ∞`. -/
theorem tendsto_meanXA {f : ℝ → ℝ} (hf : IsAnsatzFn f) :
    Tendsto (meanXA f) atTop (nhds (dirichletEnergy f / (slopeR f) ^ 2)) := by
  obtain ⟨C, _, hC⟩ := exists_abs_gammaA_sub_le hf
  have hAγ : Tendsto (fun A ↦ A * gammaA f A) atTop (nhds ((slopeR f) ^ 2)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_gt_atTop (max 1 (C / ε))] with A hA
    have hA1 : 1 < A := (le_max_left _ _).trans_lt hA
    have hA0 : 0 < A := zero_lt_one.trans hA1
    have hAC : C / ε < A := (le_max_right _ _).trans_lt hA
    rw [Real.dist_eq, show A * gammaA f A - (slopeR f) ^ 2 =
      A * (gammaA f A - (slopeR f) ^ 2 / A) by field_simp [hA0.ne'], abs_mul, abs_of_pos hA0]
    calc
      A * |gammaA f A - (slopeR f) ^ 2 / A| ≤ A * (C / A ^ 2) :=
        mul_le_mul_of_nonneg_left (hC A hA1) hA0.le
      _ = C / A := by field_simp [hA0.ne']
      _ < ε := by
        rw [div_lt_iff₀ hA0]
        linarith [(div_lt_iff₀ hε).mp hAC]
  have hγ : Tendsto (gammaA f) atTop (nhds 0) := by
    have hdiv : Tendsto (fun A ↦ (A * gammaA f A) * A⁻¹) atTop (nhds (((slopeR f) ^ 2) * 0)) :=
      hAγ.mul tendsto_inv_atTop_zero
    rw [mul_zero] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
    field_simp [hA.ne']
  have hnum : Tendsto (fun A ↦ dirichletEnergy f - gammaA f A) atTop
      (nhds (dirichletEnergy f)) := by
    simpa using tendsto_const_nhds.sub hγ
  have hquot : Tendsto (fun A ↦ (dirichletEnergy f - gammaA f A) / (A * gammaA f A)) atTop
      (nhds (dirichletEnergy f / (slopeR f) ^ 2)) :=
    hnum.div hAγ hf.slopeR_sq_pos.ne'
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with A hA
  exact (meanXA_eq hf hA).symm

/-! ### Product simplex concentration and one-dimensional split integral helpers -/

private theorem integral_volume_weightGA_sq {f : ℝ → ℝ} {A : ℝ} (hA : 1 < A) :
    (∫ s : ℝ, (weightGA f A s) ^ 2) = gammaA f A := by
  simpa [gammaA_def] using
    integral_mul_weightGA_sq_eq (f := f) (h := fun _ ↦ 1) (zero_lt_one.trans hA)

private theorem integral_id_mul_weightGA_sq {f : ℝ → ℝ} (hf : IsAnsatzFn f) {A : ℝ}
    (hA : 1 < A) : (∫ s : ℝ, s * (weightGA f A s) ^ 2) = meanXA f A * gammaA f A := by
  rw [integral_mul_weightGA_sq_eq (zero_lt_one.trans hA), meanXA_def,
    div_mul_cancel₀ _ (gammaA_pos hf hA).ne']

private theorem integral_sub_meanXA_mul_weightGA_sq {f : ℝ → ℝ} (hf : IsAnsatzFn f) {A : ℝ}
    (hA : 1 < A) : (∫ s : ℝ, (s - meanXA f A) * (weightGA f A s) ^ 2) = 0 := by
  have hA0 : 0 < A := zero_lt_one.trans hA
  have hint_id : Integrable (fun s ↦ s * (weightGA f A s) ^ 2) :=
    integrable_mul_weightGA_sq hf hA0 continuousOn_id
  have hint_c : Integrable (fun s ↦ meanXA f A * (weightGA f A s) ^ 2) :=
    (integrable_weightGA_sq hf hA0).const_mul _
  have hfn : (fun s ↦ (s - meanXA f A) * (weightGA f A s) ^ 2) =
      fun s ↦ s * (weightGA f A s) ^ 2 - meanXA f A * (weightGA f A s) ^ 2 := by
    ext s; ring
  rw [hfn, integral_sub hint_id hint_c, integral_id_mul_weightGA_sq hf hA, integral_const_mul,
    integral_volume_weightGA_sq hA, sub_self]

private theorem integral_sub_meanXA_sq_mul_weightGA_sq_le {f : ℝ → ℝ} (hf : IsAnsatzFn f) {A : ℝ}
    (hA : 1 < A) :
    (∫ s : ℝ, (s - meanXA f A) ^ 2 * (weightGA f A s) ^ 2) ≤
      cutoffTA A * meanXA f A * gammaA f A := by
  have hA0 : 0 < A := zero_lt_one.trans hA
  have hint_sq : Integrable (fun s ↦ s ^ 2 * (weightGA f A s) ^ 2) :=
    integrable_mul_weightGA_sq hf hA0 (continuousOn_id.pow 2)
  have hint_id : Integrable (fun s ↦ s * (weightGA f A s) ^ 2) :=
    integrable_mul_weightGA_sq hf hA0 continuousOn_id
  have hint_g : Integrable (fun s ↦ (weightGA f A s) ^ 2) := integrable_weightGA_sq hf hA0
  have hexp : (∫ s : ℝ, (s - meanXA f A) ^ 2 * (weightGA f A s) ^ 2) =
      (∫ s : ℝ, s ^ 2 * (weightGA f A s) ^ 2) - (meanXA f A) ^ 2 * gammaA f A := by
    have hfn : (fun s ↦ (s - meanXA f A) ^ 2 * (weightGA f A s) ^ 2) =
        fun s ↦ (s ^ 2 * (weightGA f A s) ^ 2 - 2 * meanXA f A * (s * (weightGA f A s) ^ 2)) +
          (meanXA f A) ^ 2 * (weightGA f A s) ^ 2 := by
      ext s; ring
    rw [hfn, integral_add (f := fun s ↦ s ^ 2 * (weightGA f A s) ^ 2 -
        2 * meanXA f A * (s * (weightGA f A s) ^ 2))
        (g := fun s ↦ (meanXA f A) ^ 2 * (weightGA f A s) ^ 2)
        (hint_sq.sub (hint_id.const_mul _)) (hint_g.const_mul _),
      integral_sub hint_sq (hint_id.const_mul _), integral_const_mul, integral_const_mul,
      integral_id_mul_weightGA_sq hf hA, integral_volume_weightGA_sq hA]
    ring
  have hsq_le : (∫ s : ℝ, s ^ 2 * (weightGA f A s) ^ 2) ≤
      cutoffTA A * (meanXA f A * gammaA f A) := by
    rw [← integral_id_mul_weightGA_sq hf hA, ← integral_const_mul]
    refine integral_mono hint_sq (hint_id.const_mul _) fun s ↦ ?_
    by_cases hs : s ∈ Icc 0 (cutoffTA A)
    · calc
        s ^ 2 * (weightGA f A s) ^ 2 = s * (s * (weightGA f A s) ^ 2) := by ring
        _ ≤ cutoffTA A * (s * (weightGA f A s) ^ 2) :=
          mul_le_mul_of_nonneg_right hs.2 (mul_nonneg hs.1 (sq_nonneg _))
    · simp [weightGA_of_notMem hs]
  nlinarith [sq_nonneg (meanXA f A), (gammaA_pos hf hA).le]

private theorem integrable_and_integral_sq_sum_prod_le {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    (hf : IsAnsatzFn f) {A : ℝ} (hA : 1 < A) :
    Integrable (fun x : ι → ℝ ↦
      (∑ i : ι, (x i - meanXA f A)) ^ 2 * ∏ k : ι, (weightGA f A (x k)) ^ 2) ∧
      (∫ x : ι → ℝ, (∑ i : ι, (x i - meanXA f A)) ^ 2 * ∏ k : ι, (weightGA f A (x k)) ^ 2) ≤
        (gammaA f A) ^ Fintype.card ι * ((Fintype.card ι : ℝ) * cutoffTA A * meanXA f A) := by
  classical
  have hA0 : 0 < A := zero_lt_one.trans hA
  let μ : ℝ := meanXA f A
  let pairFn : ι → ι → ι → ℝ → ℝ := fun i j k s ↦
    if i = j then
      if k = i then (s - μ) ^ 2 * (weightGA f A s) ^ 2 else (weightGA f A s) ^ 2
    else
      if k = i ∨ k = j then (s - μ) * (weightGA f A s) ^ 2 else (weightGA f A s) ^ 2
  have hpair_eq : ∀ i j (x : ι → ℝ),
      (x i - μ) * (x j - μ) * (∏ k : ι, (weightGA f A (x k)) ^ 2) =
        ∏ k : ι, pairFn i j k (x k) := by
    intro i j x
    by_cases hij : i = j
    · subst hij
      have hG := Finset.mul_prod_erase Finset.univ (fun k ↦ (weightGA f A (x k)) ^ 2)
        (Finset.mem_univ i)
      have hP := Finset.mul_prod_erase Finset.univ (fun k ↦ pairFn i i k (x k))
        (Finset.mem_univ i)
      have herase : ∏ k ∈ Finset.univ.erase i, pairFn i i k (x k) =
          ∏ k ∈ Finset.univ.erase i, (weightGA f A (x k)) ^ 2 :=
        Finset.prod_congr rfl fun k hk ↦ by simp [pairFn, (Finset.mem_erase.mp hk).1]
      rw [← hP, herase, ← hG]
      simp only [pairFn, ↓reduceIte]
      ring
    · have hi_mem : i ∈ Finset.univ := Finset.mem_univ i
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      have hG1 := Finset.mul_prod_erase Finset.univ (fun k ↦ (weightGA f A (x k)) ^ 2) hi_mem
      have hG2 := Finset.mul_prod_erase (Finset.univ.erase i)
        (fun k ↦ (weightGA f A (x k)) ^ 2) hj_mem
      have hP1 := Finset.mul_prod_erase Finset.univ (fun k ↦ pairFn i j k (x k)) hi_mem
      have hP2 := Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ pairFn i j k (x k)) hj_mem
      have herase : ∏ k ∈ (Finset.univ.erase i).erase j, pairFn i j k (x k) =
          ∏ k ∈ (Finset.univ.erase i).erase j, (weightGA f A (x k)) ^ 2 :=
        Finset.prod_congr rfl fun k hk ↦ by
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [pairFn, hij, hki, hkj]
      rw [← hP1, ← hP2, herase, ← hG1, ← hG2]
      simp only [pairFn, hij, ↓reduceIte, true_or, or_true]
      ring
  have hpair_int : ∀ i j, Integrable (fun x : ι → ℝ ↦ ∏ k : ι, pairFn i j k (x k)) := by
    intro i j
    refine Integrable.fintype_prod fun k ↦ ?_
    by_cases hij : i = j
    · subst hij
      by_cases hki : k = i
      · simpa [pairFn, hki] using
          integrable_mul_weightGA_sq hf hA0 ((continuousOn_id.sub continuousOn_const).pow 2)
      · simpa [pairFn, hki] using integrable_weightGA_sq hf hA0
    · by_cases hkij : k = i ∨ k = j
      · simpa [pairFn, hij, hkij] using
          integrable_mul_weightGA_sq hf hA0 (continuousOn_id.sub continuousOn_const)
      · simpa [pairFn, hij, hkij] using integrable_weightGA_sq hf hA0
  have hexpand : (fun x : ι → ℝ ↦ (∑ i : ι, (x i - μ)) ^ 2 * ∏ k : ι, (weightGA f A (x k)) ^ 2) =
      fun x ↦ ∑ i : ι, ∑ j : ι, ∏ k : ι, pairFn i j k (x k) := by
    ext x
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ hpair_eq i j x
  rw [hexpand]
  refine ⟨integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hpair_int i j, ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hpair_int i j]
  have hinner : ∀ i : ι,
      (∫ x : ι → ℝ, ∑ j : ι, ∏ k : ι, pairFn i j k (x k)) ≤
        (gammaA f A) ^ Fintype.card ι * (cutoffTA A * μ) := by
    intro i
    rw [integral_finsetSum _ fun j _ ↦ hpair_int i j]
    have hterm : ∀ j : ι,
        (∫ x : ι → ℝ, ∏ k : ι, pairFn i j k (x k)) =
          if i = j then
            (∫ s : ℝ, (s - μ) ^ 2 * (weightGA f A s) ^ 2) * (gammaA f A) ^ (Fintype.card ι - 1)
          else 0 := by
      intro j
      rw [integral_fintype_prod_volume_eq_prod]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ ∫ s : ℝ, pairFn i i k s)
          (Finset.mem_univ i)]
        have hi_val : (∫ s : ℝ, pairFn i i i s) =
            ∫ s : ℝ, (s - μ) ^ 2 * (weightGA f A s) ^ 2 := by simp [pairFn]
        have herase_val : (∏ k ∈ Finset.univ.erase i, ∫ s : ℝ, pairFn i i k s) =
            (gammaA f A) ^ (Fintype.card ι - 1) := by
          have hcongr : (∏ k ∈ Finset.univ.erase i, ∫ s : ℝ, pairFn i i k s) =
              ∏ _ ∈ Finset.univ.erase i, gammaA f A :=
            Finset.prod_congr rfl fun k hk ↦ by
              simp [pairFn, (Finset.mem_erase.mp hk).1, integral_volume_weightGA_sq hA]
          rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ]
        rw [hi_val, herase_val]
      · simp only [hij, ↓reduceIte]
        exact Finset.prod_eq_zero (Finset.mem_univ i)
          (by simp [pairFn, hij, μ, integral_sub_meanXA_mul_weightGA_sq hf hA])
    simp_rw [hterm]
    rw [Finset.sum_ite_eq Finset.univ i]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hcard : 1 ≤ Fintype.card ι := Nat.succ_le_of_lt (@Fintype.card_pos ι _ ⟨i⟩)
    have hpow : gammaA f A * (gammaA f A) ^ (Fintype.card ι - 1) =
        (gammaA f A) ^ Fintype.card ι := by
      rw [← pow_succ', Nat.sub_add_cancel hcard]
    calc
      (∫ s : ℝ, (s - μ) ^ 2 * (weightGA f A s) ^ 2) * (gammaA f A) ^ (Fintype.card ι - 1)
        ≤ (cutoffTA A * μ * gammaA f A) * (gammaA f A) ^ (Fintype.card ι - 1) :=
          mul_le_mul_of_nonneg_right (integral_sub_meanXA_sq_mul_weightGA_sq_le hf hA)
            (pow_nonneg (gammaA_pos hf hA).le _)
      _ = (cutoffTA A * μ) * (gammaA f A * (gammaA f A) ^ (Fintype.card ι - 1)) := by ring
      _ = (gammaA f A) ^ Fintype.card ι * (cutoffTA A * μ) := by rw [hpow]; ring
  calc
    (∑ i : ι, ∫ x : ι → ℝ, ∑ j : ι, ∏ k : ι, pairFn i j k (x k))
      ≤ ∑ _ : ι, (gammaA f A) ^ Fintype.card ι * (cutoffTA A * μ) :=
        Finset.sum_le_sum fun i _ ↦ hinner i
    _ = (gammaA f A) ^ Fintype.card ι * ((Fintype.card ι : ℝ) * cutoffTA A * μ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- Product Chebyshev concentration bound: for any finite index type `ι` and threshold
`L > card ι * meanXA f A`, the integral of `∏ i, g_A(x_i)²` over the scaled simplex
`{x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ L}` differs from `γ_A ^ card ι` by a nonnegative
quantity at most `γ_A ^ card ι * (card ι * T_A * meanXA f A) / (L - card ι * meanXA f A)²`. -/
theorem prod_weightGA_sq_simplex_concentration {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    (hf : IsAnsatzFn f) {A : ℝ} (hA : 1 < A) {L : ℝ}
    (hL : (Fintype.card ι : ℝ) * meanXA f A < L) :
    0 ≤ (gammaA f A) ^ Fintype.card ι -
        ∫ x in {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ L},
          ∏ i : ι, (weightGA f A (x i)) ^ 2 ∧
      (gammaA f A) ^ Fintype.card ι -
          ∫ x in {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ L},
            ∏ i : ι, (weightGA f A (x i)) ^ 2 ≤
        (gammaA f A) ^ Fintype.card ι * ((Fintype.card ι : ℝ) * cutoffTA A * meanXA f A) /
          (L - (Fintype.card ι : ℝ) * meanXA f A) ^ 2 := by
  have hA0 : 0 < A := zero_lt_one.trans hA
  let S_L : Set (ι → ℝ) := {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ L}
  let G : (ι → ℝ) → ℝ := fun x ↦ ∏ i : ι, (weightGA f A (x i)) ^ 2
  have hS_meas : MeasurableSet S_L := by
    have h1 : IsClosed {x : ι → ℝ | ∀ i, 0 ≤ x i} := by
      simpa only [ofPred_forall] using
        isClosed_iInter fun i ↦ isClosed_le (continuous_const (y := (0 : ℝ))) (continuous_apply i)
    have h2 : IsClosed {x : ι → ℝ | ∑ i, x i ≤ L} :=
      isClosed_le (by fun_prop) continuous_const
    exact (h1.inter h2).measurableSet
  have hG_int : Integrable G := Integrable.fintype_prod fun _ ↦ integrable_weightGA_sq hf hA0
  have hG_univ : (∫ x, G x) = (gammaA f A) ^ Fintype.card ι :=
    (integral_fintype_prod_volume_eq_pow (fun s ↦ (weightGA f A s) ^ 2)).trans
      (by rw [integral_volume_weightGA_sq hA])
  have hrem_eq :
      (gammaA f A) ^ Fintype.card ι - (∫ x in S_L, G x) = ∫ x in S_Lᶜ, G x := by
    linarith [integral_add_compl hS_meas hG_int]
  have hG_nonneg : ∀ x, 0 ≤ G x := fun _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨by rw [hrem_eq]; exact setIntegral_nonneg hS_meas.compl fun x _ ↦ hG_nonneg x, ?_⟩
  rw [hrem_eq]
  let Δ : ℝ := L - (Fintype.card ι : ℝ) * meanXA f A
  have hΔ : 0 < Δ := sub_pos.mpr hL
  obtain ⟨hQ_int, hQ_le⟩ := integrable_and_integral_sq_sum_prod_le (ι := ι) hf hA
  let M : (ι → ℝ) → ℝ := fun x ↦ ((∑ i : ι, (x i - meanXA f A)) ^ 2 * G x) / Δ ^ 2
  have hM_int : Integrable M := hQ_int.div_const (Δ ^ 2)
  have hpt : ∀ x ∈ S_Lᶜ, G x ≤ M x := by
    intro x hx
    by_cases hcube : ∀ i : ι, x i ∈ Icc 0 (cutoffTA A)
    · have hsum_gt : L < ∑ i : ι, x i := by
        by_contra hle
        push Not at hle
        exact hx ⟨fun i ↦ (hcube i).1, hle⟩
      have hdiff_gt : Δ < ∑ i : ι, (x i - meanXA f A) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        linarith
      have h1 : 1 ≤ ((∑ i : ι, (x i - meanXA f A)) / Δ) ^ 2 := by
        have : 1 < (∑ i : ι, (x i - meanXA f A)) / Δ := (one_lt_div hΔ).mpr hdiff_gt
        nlinarith
      calc
        G x ≤ ((∑ i : ι, (x i - meanXA f A)) / Δ) ^ 2 * G x :=
          le_mul_of_one_le_left (hG_nonneg x) h1
        _ = M x := by dsimp only [M]; rw [div_pow, div_mul_eq_mul_div]
    · push Not at hcube
      obtain ⟨i, hi⟩ := hcube
      have hGi : G x = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [weightGA_of_notMem hi]; simp)
      simp [M, hGi]
  calc
    (∫ x in S_Lᶜ, G x) ≤ ∫ x in S_Lᶜ, M x :=
      setIntegral_mono_on hG_int.integrableOn hM_int.integrableOn hS_meas.compl hpt
    _ ≤ ∫ x, M x :=
      setIntegral_le_integral hM_int (Filter.Eventually.of_forall fun x ↦
        div_nonneg (mul_nonneg (sq_nonneg _) (hG_nonneg x)) (sq_nonneg _))
    _ = (∫ x, (∑ i : ι, (x i - meanXA f A)) ^ 2 * G x) / Δ ^ 2 := integral_div _ _
    _ ≤ (gammaA f A) ^ Fintype.card ι *
          ((Fintype.card ι : ℝ) * cutoffTA A * meanXA f A) / Δ ^ 2 :=
      div_le_div_of_nonneg_right hQ_le (sq_nonneg _)

private theorem integral_inv_mul_one_sub_eq {θ K T : ℝ} (hT : 0 < T) (hTK : T ≤ K)
    (hD : ∀ s ∈ Icc T K, 0 < 1 - θ * s / (2 * K)) :
    (∫ s in T..K, (1 / (s * (1 - θ * s / (2 * K))))) =
      (Real.log K - Real.log (1 - θ * K / (2 * K))) -
        (Real.log T - Real.log (1 - θ * T / (2 * K))) := by
  have hK : 0 < K := hT.trans_le hTK
  let D : ℝ → ℝ := fun s ↦ 1 - θ * s / (2 * K)
  have hderiv : ∀ s ∈ uIcc T K,
      HasDerivAt (fun t ↦ Real.log t - Real.log (D t)) (1 / (s * D s)) s := by
    intro s hs
    rw [uIcc_of_le hTK] at hs
    have hs_pos : 0 < s := hT.trans_le hs.1
    have hD_pos : 0 < D s := hD s hs
    have hd1 : HasDerivAt Real.log (1 / s) s := by
      simpa [one_div] using Real.hasDerivAt_log hs_pos.ne'
    have hdD : HasDerivAt D (-(θ / (2 * K))) s := by
      have hlin : HasDerivAt (fun t ↦ θ * t / (2 * K)) (θ * 1 / (2 * K)) s :=
        ((hasDerivAt_id s).const_mul θ).div_const (2 * K)
      simpa [D] using hlin.const_sub 1
    refine ((hd1.sub (hdD.log hD_pos.ne')).congr_deriv ?_)
    have halg : D s * (2 * K) + s * θ = 2 * K := by
      dsimp only [D]
      field_simp [hK.ne']
      ring
    field_simp [hs_pos.ne', hD_pos.ne', hK.ne']
    linarith
  have hint : IntervalIntegrable (fun s ↦ 1 / (s * D s)) volume T K := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hTK]
    refine ContinuousOn.div continuousOn_const
      (continuousOn_id.mul
        (continuousOn_const.sub ((continuousOn_const.mul continuousOn_id).div_const _))) ?_
    intro s hs
    exact (mul_pos (hT.trans_le hs.1) (hD s hs)).ne'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- One-dimensional split integral lower bound: for `hf : IsAnsatzFn f`, there is a constant `0 < C`
depending only on `f` such that for all `θ ∈ (0, 1]`, `k : ℕ`, and `1 < A` with `cutoffTA A ≤ k`,
`∫_{1/k}^k H_A(s)² / (s (1 - θ s / (2 k))) ds + log ((2 - θ) / θ)` is bounded below by
`log k - A (1 - massS f) - C (log A + 1)`. -/
theorem exists_split_integral_profileHA_ge {f : ℝ → ℝ} (hf : IsAnsatzFn f) :
    ∃ C : ℝ, 0 < C ∧ ∀ θ : ℝ, θ ∈ Ioc 0 1 → ∀ k : ℕ, ∀ A : ℝ, 1 < A →
      cutoffTA A ≤ (k : ℝ) →
        Real.log (k : ℝ) - A * (1 - massS f) - C * (Real.log A + 1) ≤
          (∫ s in (1 / (k : ℝ))..(k : ℝ),
            (profileHA f A s) ^ 2 / (s * (1 - θ * s / (2 * (k : ℝ))))) +
          Real.log ((2 - θ) / θ) := by
  obtain ⟨C₁, hC₁pos, hC₁⟩ := exists_abs_integralQA_sub_le hf
  obtain ⟨M, hMpos, hM⟩ := exists_abs_le_mul_of_isAnsatzFn hf
  refine ⟨C₁ + M ^ 2, add_pos hC₁pos (sq_pos_of_pos hMpos), fun θ hθ k A hA hk ↦ ?_⟩
  have hA0 : 0 < A := zero_lt_one.trans hA
  let K : ℝ := (k : ℝ)
  let T : ℝ := cutoffTA A
  have hT_gt_one : 1 < T := one_lt_cutoffTA hA0
  have hT_pos : 0 < T := zero_lt_one.trans hT_gt_one
  have hK_gt_one : 1 < K := hT_gt_one.trans_le hk
  have hK_pos : 0 < K := zero_lt_one.trans hK_gt_one
  have hinvK_pos : 0 < 1 / K := div_pos one_pos hK_pos
  have hinvK_lt_one : 1 / K < 1 := (div_lt_one hK_pos).mpr hK_gt_one
  have hinvK_le_T : 1 / K ≤ T := (hinvK_lt_one.trans hT_gt_one).le
  let D : ℝ → ℝ := fun s ↦ 1 - θ * s / (2 * K)
  have hD_bounds : ∀ s ∈ Icc (0 : ℝ) K, 1 / 2 ≤ D s ∧ D s ≤ 1 := by
    intro s hs
    have hfrac_nn : 0 ≤ θ * s / (2 * K) :=
      div_nonneg (mul_nonneg hθ.1.le hs.1) (by positivity)
    have hfrac_le : θ * s / (2 * K) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [hθ.1, hθ.2, hs.1, hs.2]
    exact ⟨by linarith, by linarith⟩
  let F : ℝ → ℝ := fun s ↦ (profileHA f A s) ^ 2 / (s * D s)
  have hF_int1 : IntervalIntegrable F volume (1 / K) T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hinvK_le_T]
    have hcongr : EqOn (fun s ↦ (f (logCoordYA A s)) ^ 2 / (s * D s)) F (Icc (1 / K) T) :=
      fun s hs ↦ by simp [F, profileHA_of_le hf.eval_one hA0 hs.2]
    refine (ContinuousOn.div ?_
      (continuousOn_id.mul
        (continuousOn_const.sub ((continuousOn_const.mul continuousOn_id).div_const _)))
      ?_).congr hcongr.symm
    · exact ((hf.contDiffOn.continuousOn.comp (continuousOn_logCoordYA hA0)
        fun s hs ↦ logCoordYA_mem_Icc hA0 hs).pow 2).mono (Icc_subset_Icc hinvK_pos.le le_rfl)
    · intro s hs
      have hs_pos : 0 < s := hinvK_pos.trans_le hs.1
      have hD_pos : 0 < D s := by linarith [(hD_bounds s ⟨hs_pos.le, hs.2.trans hk⟩).1]
      exact (mul_pos hs_pos hD_pos).ne'
  have hF_int2 : IntervalIntegrable F volume T K := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hk]
    have hcongr : EqOn (fun s ↦ 1 / (s * D s)) F (Icc T K) :=
      fun s hs ↦ by simp [F, profileHA_of_ge hs.1]
    refine (ContinuousOn.div continuousOn_const
      (continuousOn_id.mul
        (continuousOn_const.sub ((continuousOn_const.mul continuousOn_id).div_const _)))
      ?_).congr hcongr.symm
    intro s hs
    have hs_pos : 0 < s := hT_pos.trans_le hs.1
    have hD_pos : 0 < D s := by linarith [(hD_bounds s ⟨hs_pos.le, hs.2⟩).1]
    exact (mul_pos hs_pos hD_pos).ne'
  have hsplit : (∫ s in (1 / K)..K, F s) =
      (∫ s in (1 / K)..T, F s) + (∫ s in T..K, F s) :=
    (intervalIntegral.integral_add_adjacent_intervals hF_int1 hF_int2).symm
  have hQ_cont : ContinuousOn (fun s ↦ (profileHA f A s) ^ 2 / s) (Icc 0 T) :=
    continuousOn_profileHA_sq_div hf hA0
  have hQ_int0 : IntervalIntegrable (fun s ↦ (profileHA f A s) ^ 2 / s) volume 0 (1 / K) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hinvK_pos.le]
    exact hQ_cont.mono (Icc_subset_Icc le_rfl hinvK_le_T)
  have hQ_int1 : IntervalIntegrable (fun s ↦ (profileHA f A s) ^ 2 / s) volume (1 / K) T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hinvK_le_T]
    exact hQ_cont.mono (Icc_subset_Icc hinvK_pos.le le_rfl)
  have hpiece1_mono : (∫ s in (1 / K)..T, (profileHA f A s) ^ 2 / s) ≤
      ∫ s in (1 / K)..T, F s := by
    refine intervalIntegral.integral_mono_on hinvK_le_T hQ_int1 hF_int1 fun s hs ↦ ?_
    have hs_pos : 0 < s := hinvK_pos.trans_le hs.1
    obtain ⟨hD_lo, hD_hi⟩ := hD_bounds s ⟨hs_pos.le, hs.2.trans hk⟩
    exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hs_pos (by linarith))
      (mul_le_of_le_one_right hs_pos.le hD_hi)
  have hhead_le : (∫ s in (0 : ℝ)..(1 / K), (profileHA f A s) ^ 2 / s) ≤ M ^ 2 := by
    have hmaj : (∫ s in (0 : ℝ)..(1 / K), (profileHA f A s) ^ 2 / s) ≤
        ∫ _ in (0 : ℝ)..(1 / K), M ^ 2 := by
      refine intervalIntegral.integral_mono_on hinvK_pos.le hQ_int0 intervalIntegrable_const
        fun s hs ↦ ?_
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · rw [div_zero]
        positivity
      · have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hinvK_le_T⟩
        have hfy : |f (logCoordYA A s)| ≤ M * s :=
          (hM _ (logCoordYA_mem_Icc hA0 hsT)).trans
            (mul_le_mul_of_nonneg_left (logCoordYA_le_self hA0 hs.1) hMpos.le)
        have hsq : (profileHA f A s) ^ 2 ≤ M ^ 2 * s ^ 2 := by
          rw [profileHA_of_le hf.eval_one hA0 hsT.2]
          calc
            (f (logCoordYA A s)) ^ 2 ≤ (M * s) ^ 2 :=
              sq_le_sq.mpr (by rwa [abs_of_nonneg (mul_nonneg hMpos.le hs.1)])
            _ = M ^ 2 * s ^ 2 := by ring
        calc
          (profileHA f A s) ^ 2 / s ≤ (M ^ 2 * s ^ 2) / s :=
            div_le_div_of_nonneg_right hsq hs_pos.le
          _ = M ^ 2 * s := by field_simp [hs_pos.ne']
          _ ≤ M ^ 2 * 1 := mul_le_mul_of_nonneg_left (hs.2.trans hinvK_lt_one.le) (by positivity)
          _ = M ^ 2 := mul_one _
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmaj
    have : 1 / K * M ^ 2 ≤ 1 * M ^ 2 := mul_le_mul_of_nonneg_right hinvK_lt_one.le (by positivity)
    linarith
  have hQ_split : integralQA f A =
      (∫ s in (0 : ℝ)..(1 / K), (profileHA f A s) ^ 2 / s) +
        (∫ s in (1 / K)..T, (profileHA f A s) ^ 2 / s) := by
    rw [integralQA_def]
    exact (intervalIntegral.integral_add_adjacent_intervals hQ_int0 hQ_int1).symm
  have hpiece1 : A * massS f - C₁ - M ^ 2 ≤ ∫ s in (1 / K)..T, F s := by
    linarith [(abs_le.mp (hC₁ A hA)).1]
  have hpiece2_eq : (∫ s in T..K, F s) =
      (Real.log K - Real.log (D K)) - (Real.log T - Real.log (D T)) := by
    have hcongr : (∫ s in T..K, F s) = ∫ s in T..K, (1 / (s * D s)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hk] at hs
      simp [F, profileHA_of_ge hs.1]
    rw [hcongr]
    exact integral_inv_mul_one_sub_eq hT_pos hk fun s hs ↦ by
      linarith [(hD_bounds s ⟨(hT_pos.trans_le hs.1).le, hs.2⟩).1]
  have hDK : D K = (2 - θ) / 2 := by
    dsimp only [D]
    field_simp [hK_pos.ne']
  have hlog_theta :
      0 ≤ -Real.log (D K) + Real.log (D T) + Real.log ((2 - θ) / θ) := by
    have h2sub : 0 < 2 - θ := by linarith [hθ.2]
    have hlogDK : Real.log (D K) = Real.log (2 - θ) - Real.log 2 := by
      rw [hDK, Real.log_div h2sub.ne' two_ne_zero]
    have hlog_ratio : Real.log ((2 - θ) / θ) = Real.log (2 - θ) - Real.log θ :=
      Real.log_div h2sub.ne' hθ.1.ne'
    have hlogθ_le : Real.log θ ≤ 0 := by
      rw [← Real.log_one]
      exact Real.log_le_log hθ.1 hθ.2
    have hDT_ge : 1 / 2 ≤ D T := (hD_bounds T ⟨hT_pos.le, hk⟩).1
    have hlogDT : -Real.log 2 ≤ Real.log (D T) := by
      have : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
      rw [← this]
      exact Real.log_le_log (by norm_num) hDT_ge
    linarith
  have hlogT_le : Real.log T ≤ A - Real.log A := by
    have hexp_sub_pos : 0 < Real.exp A - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hA0)
    have hlog_num : Real.log (Real.exp A - 1) ≤ A := by
      calc
        Real.log (Real.exp A - 1) ≤ Real.log (Real.exp A) :=
          Real.log_le_log hexp_sub_pos (by linarith)
        _ = A := Real.log_exp A
    have hT_def : T = (Real.exp A - 1) / A := cutoffTA_def A
    rw [hT_def, Real.log_div hexp_sub_pos.ne' hA0.ne']
    linarith
  have hrem_cost : 0 ≤ (C₁ + M ^ 2) * (Real.log A + 1) + Real.log A - (C₁ + M ^ 2) := by
    have hC_pos : 0 < C₁ + M ^ 2 := add_pos hC₁pos (sq_pos_of_pos hMpos)
    have hlogA_pos : 0 < Real.log A := Real.log_pos hA
    nlinarith
  linarith

end Papers.arxiv_2609_35548
