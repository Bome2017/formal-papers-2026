module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Eduardo Nakano, Chang C. Y.
   Dorea, "Unified formulas for conditional quantities and transportation functionals",
   arXiv:2606.06346, https://arxiv.org/abs/2606.06346. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.OneDimDistribution
public import TauCeti.Analysis.Distribution.LineDeriv

import PaperLib.Analysis.Distribution.Leibniz
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Distributional Derivatives, Heaviside Step Calculus, and Fréchet–Hoeffding Kernels

This module formalizes distributional differentiation on the real line and on the open unit
square `(0, 1)²` in support of unified conditional and transportation formulas:

1. **Classical vs. distributional derivatives**: for `g : ℝ → ℝ` with `ContDiff ℝ n g` (and more
   generally whenever `iteratedDeriv k g` is differentiable for `k < n` and `iteratedDeriv n g`
   is locally integrable), `iteratedDeriv n g` is locally integrable and induces the `n`-th
   distributional derivative `(∂_1)^[n] (ofFun (⊤ : Opens ℝ) g volume ⊤)` via repeated
   integration by parts against compactly supported test functions `φ ∈ 𝓓((⊤ : Opens ℝ), ℝ)`.
2. **Heaviside step function and Dirac delta**: `heavisideStepFun x₀ x = if x₀ ≤ x then 1 else 0`
   is measurable and locally integrable (though not differentiable at `x₀`), defines
   `heavisideDist x₀ ∈ 𝓓'((⊤ : Opens ℝ), ℝ)`, and satisfies `∂_1 (heavisideDist x₀) = delta x₀`.
   At `x₀ = 0`, complexifying `heavisideDist 0` agrees with `TemperedDistribution.heavisideReal`
   under `TemperedDistribution.toDistributionLM`.
3. **Distributional difference quotient of the Heaviside step**: for every test function
   `φ ∈ 𝓓((⊤ : Opens ℝ), ℝ)` and `x₀ : ℝ`, the pairing against the forward difference quotient
   `heavisideDiffQuot x₀ ε x = (H_{x₀}(x) - H_{x₀}(x - ε)) / ε` converges to
   `φ x₀ = (∂_1 (heavisideDist x₀)) φ = delta x₀ φ` as `ε → 0⁺`.
4. **Mixed distributional derivatives of Fréchet–Hoeffding bounds**: on `openUnitSquare = (0, 1)²`,
   `frechetUpperKernel (u, v) = min u v` and `frechetLowerKernel (u, v) = max 0 (u + v - 1)` admit
   Heaviside integral representations and induce distributions `frechetUpperDist` and
   `frechetLowerDist` whose mixed second partial derivatives pair with `φ ∈ 𝓓(openUnitSquare, ℝ)`
   as `∫ u in 0..1, φ (u, u)` and `∫ u in 0..1, φ (u, 1 - u)`, respectively, witnessed to be
   strictly positive on an explicit nonnegative bump centered at `(1/2, 1/2)`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2606.06346»`:

* `locallyIntegrable_iteratedDeriv`,
  `iterate_lineDerivOp_ofFun_apply`,
  `ofFun_iteratedDeriv_eq_iterate_lineDerivOp_of_differentiable`,
  `ofFun_iteratedDeriv_eq_iterate_lineDerivOp`
* `heavisideStepFun`, `measurable_heavisideStepFun`,
  `locallyIntegrable_heavisideStepFun`,
  `locallyIntegrableOn_heavisideStepFun`,
  `not_differentiableAt_heavisideStepFun`,
  `heavisideDist`, `heavisideDist_apply`,
  `lineDerivOp_heavisideDist_apply`,
  `lineDerivOp_heavisideDist_apply_eq`,
  `lineDerivOp_heavisideDist`,
  `mapCLM_ofReal_heavisideDist_zero`
* `heavisideDiffQuot`, `heavisideDiffQuot_eq_indicator`,
  `locallyIntegrableOn_heavisideDiffQuot`,
  `integral_heavisideDiffQuot_mul`,
  `tendsto_integral_heavisideDiffQuot_mul`,
  `tendsto_ofFun_heavisideDiffQuot_apply`,
  `tendsto_ofFun_heavisideDiffQuot_delta_apply`
* `openUnitSquare`, `frechetUpperKernel`,
  `frechetLowerKernel`, `continuous_frechetUpperKernel`,
  `continuous_frechetLowerKernel`,
  `locallyIntegrableOn_frechetUpperKernel`,
  `locallyIntegrableOn_frechetLowerKernel`,
  `frechetUpperKernel_eq_integral`, `frechetLowerKernel_eq_integral`,
  `frechetUpperDist`, `frechetLowerDist`,
  `lineDerivOp_zero_one_frechetUpperDist`,
  `lineDerivOp_one_zero_frechetUpperDist`,
  `lineDerivOp_one_zero_frechetLowerDist`,
  `mixedDeriv_frechetUpperDist`, `mixedDeriv_frechetUpperDist_comm`,
  `mixedDeriv_frechetLowerDist`, `mixedDeriv_frechetLowerDist_comm`,
  `frechetNonnegBump`, `mixedDeriv_frechetUpperDist_bump_pos`,
  `mixedDeriv_frechetLowerDist_bump_pos`

## Source correspondence

* `On_conditional_expectations.tex` (`arXiv:2606.06346`),
  Section `\label{Distributional derivatives}` (L141–428):
  * Preliminaries (L146–212): `locallyIntegrable_iteratedDeriv`,
    `iterate_lineDerivOp_ofFun_apply`,
    `ofFun_iteratedDeriv_eq_iterate_lineDerivOp_of_differentiable`,
    `ofFun_iteratedDeriv_eq_iterate_lineDerivOp`.
  * Example 1 (`\label{ex-1}`, L213–234): `heavisideStepFun`,
    `not_differentiableAt_heavisideStepFun`, `heavisideDist`,
    `lineDerivOp_heavisideDist_apply`,
    `lineDerivOp_heavisideDist_apply_eq`, `lineDerivOp_heavisideDist`.
  * Proposition 1 (`\label{pro-main}`, L237–340): `heavisideDiffQuot`,
    `heavisideDiffQuot_eq_indicator`, `integral_heavisideDiffQuot_mul`,
    `tendsto_integral_heavisideDiffQuot_mul`,
    `tendsto_ofFun_heavisideDiffQuot_apply`.
  * Proposition 2 (`\label{prop-cop}`, L343–428): `openUnitSquare`,
    `frechetUpperKernel`, `frechetLowerKernel`,
    `frechetUpperKernel_eq_integral`, `frechetLowerKernel_eq_integral`,
    `frechetUpperDist`, `frechetLowerDist`,
    `lineDerivOp_one_zero_frechetLowerDist`,
    `mixedDeriv_frechetUpperDist`, `mixedDeriv_frechetLowerDist`.
-/

@[expose] public section

noncomputable section

open Distribution Filter LineDeriv MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Topology

namespace Papers.arxiv_2606_06346

/-! ### Section 1: Classical and Distributional Derivatives on `ℝ` -/

section Preliminaries

/-- For a `C^n` function `g : ℝ → ℝ`, its `n`-th classical derivative `iteratedDeriv n g` is
continuous and hence locally integrable with respect to Lebesgue measure. -/
theorem locallyIntegrable_iteratedDeriv {g : ℝ → ℝ} {n : ℕ} (hg : ContDiff ℝ n g) :
    LocallyIntegrable (iteratedDeriv n g) volume :=
  (hg.continuous_iteratedDeriv' n).locallyIntegrable

/-- The `n`-th distributional derivative of a locally integrable function `g : ℝ → ℝ` acts on test
functions `φ : 𝓓((⊤ : Opens ℝ), ℝ)` by `(-1)^n * ∫ x, g x * iteratedDeriv n φ x`. -/
theorem iterate_lineDerivOp_ofFun_apply {g : ℝ → ℝ}
    (hg : LocallyIntegrableOn g (⊤ : Opens ℝ) volume) (n : ℕ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ((LineDeriv.lineDerivOp (1 : ℝ))^[n] (ofFun (⊤ : Opens ℝ) g volume ⊤)) φ =
      (-1 : ℝ) ^ n * ∫ x, g x * iteratedDeriv n (φ : ℝ → ℝ) x := by
  rw [iterate_lineDerivOp_apply_apply, ofFun_apply hg, TestFunction.coe_iterate_lineDerivOp_one,
    ← iteratedDeriv_eq_iterate, smul_eq_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [smul_eq_mul, mul_comm]

/-- If `iteratedDeriv k g` is differentiable on `ℝ` for every `k < n` and `iteratedDeriv n g` is
locally integrable, then the regular distribution of `iteratedDeriv n g` equals the `n`-th
distributional derivative of `ofFun (⊤ : Opens ℝ) g volume ⊤`. -/
theorem ofFun_iteratedDeriv_eq_iterate_lineDerivOp_of_differentiable {g : ℝ → ℝ} {n : ℕ}
    (hdiff : ∀ k < n, Differentiable ℝ (iteratedDeriv k g))
    (hloc : LocallyIntegrable (iteratedDeriv n g) volume) :
    ofFun (⊤ : Opens ℝ) (iteratedDeriv n g) volume ⊤ =
      (LineDeriv.lineDerivOp (1 : ℝ))^[n] (ofFun (⊤ : Opens ℝ) g volume ⊤) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hdiff_lt : ∀ k < n, Differentiable ℝ (iteratedDeriv k g) :=
      fun k hk ↦ hdiff k (Nat.lt_succ_of_lt hk)
    have hdiff_n : Differentiable ℝ (iteratedDeriv n g) := hdiff n (Nat.lt_succ_self n)
    have hloc_n : LocallyIntegrable (iteratedDeriv n g) volume :=
      hdiff_n.continuous.locallyIntegrable
    rw [Function.iterate_succ_apply', ← ih hdiff_lt hloc_n]
    ext φ
    rw [ofFun_apply (hloc.locallyIntegrableOn _), lineDerivOp_apply_apply, map_neg,
      ofFun_apply (hloc_n.locallyIntegrableOn _)]
    have hderiv_phi : ∀ x : ℝ, fderiv ℝ (φ : ℝ → ℝ) x 1 = (∂_{(1 : ℝ)} φ) x := fun x ↦ by
      rw [TestFunction.lineDerivOp_apply_eq_fderiv]
    have hderiv_g : ∀ x : ℝ,
        fderiv ℝ (iteratedDeriv n g) x 1 = iteratedDeriv (n + 1) g x := fun x ↦ by
      rw [fderiv_apply_one_eq_deriv, ← iteratedDeriv_succ]
    have hint1 : Integrable (fun x : ℝ ↦ fderiv ℝ (φ : ℝ → ℝ) x 1 * iteratedDeriv n g x) volume :=
      ((∂_{(1 : ℝ)} φ).integrable_smul (hloc_n.locallyIntegrableOn _)).congr
        (Eventually.of_forall fun x ↦ by dsimp only; rw [hderiv_phi, smul_eq_mul])
    have hint2 : Integrable (fun x : ℝ ↦ φ x * fderiv ℝ (iteratedDeriv n g) x 1) volume :=
      (φ.integrable_smul (hloc.locallyIntegrableOn _)).congr
        (Eventually.of_forall fun x ↦ by dsimp only; rw [hderiv_g, smul_eq_mul])
    have hint3 : Integrable (fun x : ℝ ↦ φ x * iteratedDeriv n g x) volume :=
      (φ.integrable_smul (hloc_n.locallyIntegrableOn _)).congr
        (Eventually.of_forall fun x ↦ smul_eq_mul _ _)
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      hint1 hint2 hint3 (fun x _ ↦ φ.contDiff.differentiable (by simp) x) (fun x _ ↦ hdiff_n x)
    simp_rw [hderiv_phi, hderiv_g] at hibp
    simp_rw [smul_eq_mul]
    exact hibp

/-- For a `C^n` function `g : ℝ → ℝ`, the regular distribution induced by its classical `n`-th
derivative `iteratedDeriv n g` equals its `n`-th distributional derivative. -/
theorem ofFun_iteratedDeriv_eq_iterate_lineDerivOp {g : ℝ → ℝ} (n : ℕ) (hg : ContDiff ℝ n g) :
    ofFun (⊤ : Opens ℝ) (iteratedDeriv n g) volume ⊤ =
      (LineDeriv.lineDerivOp (1 : ℝ))^[n] (ofFun (⊤ : Opens ℝ) g volume ⊤) :=
  ofFun_iteratedDeriv_eq_iterate_lineDerivOp_of_differentiable
    (fun k hk ↦ hg.differentiable_iteratedDeriv k (by exact_mod_cast hk))
    (locallyIntegrable_iteratedDeriv hg)

end Preliminaries

/-! ### Section 2: Example 1 — Heaviside Step Function -/

section Heaviside

/-- The Heaviside step function `H_{x₀}(x) = 1` if `x₀ ≤ x` and `0` otherwise. -/
def heavisideStepFun (x₀ x : ℝ) : ℝ :=
  if x₀ ≤ x then 1 else 0

/-- Definitional unfolding of `Distribution.heavisideStepFun`. -/
theorem heavisideStepFun_def (x₀ x : ℝ) :
    heavisideStepFun x₀ x = if x₀ ≤ x then 1 else 0 := rfl

@[simp, grind =]
theorem heavisideStepFun_of_le {x₀ x : ℝ} (h : x₀ ≤ x) : heavisideStepFun x₀ x = 1 :=
  ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot h)

@[simp, grind =]
theorem heavisideStepFun_of_lt {x₀ x : ℝ} (h : x < x₀) : heavisideStepFun x₀ x = 0 :=
  ite_eq_right_iff.mpr fun hle ↦ False.elim (h.not_ge hle)

/-- `heavisideStepFun x₀` coincides with the indicator of `Set.Ici x₀`. -/
theorem heavisideStepFun_eq_indicator (x₀ : ℝ) :
    heavisideStepFun x₀ = (Set.Ici x₀).indicator (fun _ ↦ (1 : ℝ)) := by
  ext x
  simp [heavisideStepFun_def, Set.indicator_apply]

/-- `heavisideStepFun x₀` is measurable. -/
@[fun_prop]
theorem measurable_heavisideStepFun (x₀ : ℝ) : Measurable (heavisideStepFun x₀) := by
  rw [heavisideStepFun_eq_indicator]
  exact measurable_const.indicator measurableSet_Ici

/-- `heavisideStepFun x₀` is locally integrable on `ℝ` with respect to Lebesgue measure. -/
theorem locallyIntegrable_heavisideStepFun (x₀ : ℝ) :
    LocallyIntegrable (heavisideStepFun x₀) volume := by
  rw [heavisideStepFun_eq_indicator]
  exact (locallyIntegrable_const (1 : ℝ)).indicator measurableSet_Ici

/-- `heavisideStepFun x₀` is locally integrable on any subset `s ⊆ ℝ`. -/
theorem locallyIntegrableOn_heavisideStepFun (x₀ : ℝ) {s : Set ℝ} :
    LocallyIntegrableOn (heavisideStepFun x₀) s volume :=
  (locallyIntegrable_heavisideStepFun x₀).locallyIntegrableOn s

/-- `heavisideStepFun x₀` is not differentiable at `x₀` in the classical sense. -/
theorem not_differentiableAt_heavisideStepFun (x₀ : ℝ) :
    ¬ DifferentiableAt ℝ (heavisideStepFun x₀) x₀ := by
  intro hd
  have hcont : Tendsto (heavisideStepFun x₀) (𝓝[<] x₀) (𝓝 (heavisideStepFun x₀ x₀)) :=
    hd.continuousAt.continuousWithinAt
  have hzero : Tendsto (heavisideStepFun x₀) (𝓝[<] x₀) (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (heavisideStepFun_of_lt hx).symm
  rw [heavisideStepFun_of_le le_rfl] at hcont
  exact zero_ne_one (tendsto_nhds_unique hzero hcont)

/-- The Heaviside step function centered at `x₀` as a classical distribution on `ℝ`. -/
def heavisideDist (x₀ : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ) :=
  ofFun (⊤ : Opens ℝ) (heavisideStepFun x₀) volume ⊤

/-- Definitional unfolding of `Distribution.heavisideDist`. -/
theorem heavisideDist_def (x₀ : ℝ) :
    heavisideDist x₀ = ofFun (⊤ : Opens ℝ) (heavisideStepFun x₀) volume ⊤ := rfl

@[simp, grind =]
theorem heavisideDist_apply (x₀ : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    heavisideDist x₀ φ = ∫ x in Set.Ici x₀, φ x := by
  rw [heavisideDist_def, ofFun_apply (locallyIntegrableOn_heavisideStepFun x₀)]
  have hfun : (fun x ↦ φ x • heavisideStepFun x₀ x) = (Set.Ici x₀).indicator (φ : ℝ → ℝ) := by
    ext x
    rw [heavisideStepFun_eq_indicator, smul_eq_mul, Set.indicator_apply, Set.indicator_apply]
    by_cases hx : x ∈ Set.Ici x₀ <;> simp [hx]
  rw [hfun, integral_indicator measurableSet_Ici]

/-- Pairing `∂_{(1 : ℝ)} (heavisideDist x₀)` against a test function `φ` equals
`- ∫ x in Set.Ici x₀, (∂_{(1 : ℝ)} φ) x`. -/
theorem lineDerivOp_heavisideDist_apply (x₀ : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (∂_{(1 : ℝ)} (heavisideDist x₀)) φ = - ∫ x in Set.Ici x₀, (∂_{(1 : ℝ)} φ) x := by
  rw [lineDerivOp_apply_apply, map_neg, heavisideDist_apply]

/-- Pairing `∂_{(1 : ℝ)} (heavisideDist x₀)` against a test function `φ` evaluates `φ x₀`. -/
theorem lineDerivOp_heavisideDist_apply_eq (x₀ : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (∂_{(1 : ℝ)} (heavisideDist x₀)) φ = φ x₀ := by
  rw [lineDerivOp_heavisideDist_apply, integral_Ici_eq_integral_Ioi]
  have hderiv : ∀ x ∈ Set.Ici x₀, HasDerivAt (φ : ℝ → ℝ) ((∂_{(1 : ℝ)} φ) x) x := fun x _ ↦ by
    rw [TestFunction.lineDerivOp_one_apply_eq_deriv]
    exact (φ.contDiff.differentiable (by simp) x).hasDerivAt
  have hint : IntegrableOn (fun x ↦ (∂_{(1 : ℝ)} φ) x) (Set.Ioi x₀) volume :=
    ((∂_{(1 : ℝ)} φ).continuous.integrable_of_hasCompactSupport
      (∂_{(1 : ℝ)} φ).hasCompactSupport).integrableOn
  have hlim : Tendsto (φ : ℝ → ℝ) atTop (𝓝 0) := by
    obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop R] with x hx
    refine (image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_).symm
    have hle : |x| ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
    linarith [(le_abs_self x).trans hle]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  ring

/-- The distributional derivative of the Heaviside distribution `heavisideDist x₀` is the
Dirac delta distribution `delta x₀`. -/
@[simp]
theorem lineDerivOp_heavisideDist (x₀ : ℝ) :
    ∂_{(1 : ℝ)} (heavisideDist x₀) = delta x₀ := by
  ext φ
  exact lineDerivOp_heavisideDist_apply_eq x₀ φ

/-- Complexifying `heavisideDist 0` agrees with the tempered Heaviside distribution
`TemperedDistribution.heavisideReal` embedded into `𝓓'((⊤ : Opens ℝ), ℂ)`. -/
theorem mapCLM_ofReal_heavisideDist_zero :
    mapCLM Complex.ofRealCLM (heavisideDist 0) =
      TemperedDistribution.toDistributionLM TemperedDistribution.heavisideReal := by
  ext φ
  rw [mapCLM_apply, heavisideDist_apply, integral_Ici_eq_integral_Ioi,
    TemperedDistribution.toDistributionLM_apply, TemperedDistribution.heavisideReal_apply]
  have hint : IntegrableOn (φ : ℝ → ℝ) (Set.Ioi 0) volume :=
    (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).integrableOn
  simpa [Complex.ofRealCLM_apply, TestFunction.toSchwartzCLM_apply] using
    (Complex.ofRealCLM.integral_comp_comm hint).symm

end Heaviside

/-! ### Section 3: Proposition 1 — Distributional Difference Quotient of the Heaviside Step -/

section DiffQuot

/-- The forward difference quotient `(H_{x₀}(x) - H_{x₀}(x - ε)) / ε` of the Heaviside step
function. -/
def heavisideDiffQuot (x₀ ε x : ℝ) : ℝ :=
  (heavisideStepFun x₀ x - heavisideStepFun x₀ (x - ε)) / ε

/-- Definitional unfolding of `Distribution.heavisideDiffQuot`. -/
theorem heavisideDiffQuot_def (x₀ ε x : ℝ) :
    heavisideDiffQuot x₀ ε x = (heavisideStepFun x₀ x - heavisideStepFun x₀ (x - ε)) / ε := rfl

/-- For `0 < ε`, the difference `H_{x₀}(x) - H_{x₀}(x - ε)` equals the indicator of
`Set.Ico x₀ (x₀ + ε)`. -/
theorem heavisideStepFun_sub_eq_indicator (x₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    heavisideStepFun x₀ x - heavisideStepFun x₀ (x - ε) =
      (Set.Ico x₀ (x₀ + ε)).indicator (fun _ ↦ (1 : ℝ)) x := by
  rw [heavisideStepFun_def, heavisideStepFun_def, Set.indicator_apply]
  by_cases hx1 : x₀ ≤ x
  · by_cases hx2 : x < x₀ + ε
    · have hxmem : x ∈ Set.Ico x₀ (x₀ + ε) := ⟨hx1, hx2⟩
      have hnot : ¬ x₀ ≤ x - ε := by linarith
      simp [hx1, hnot, hxmem]
    · have hle : x₀ ≤ x - ε := by linarith
      have hnot : x ∉ Set.Ico x₀ (x₀ + ε) := fun h ↦ hx2 h.2
      simp [hx1, hle, hnot]
  · have hnot1 : ¬ x₀ ≤ x - ε := by linarith
    have hnot2 : x ∉ Set.Ico x₀ (x₀ + ε) := fun h ↦ hx1 h.1
    simp [hx1, hnot1, hnot2]

/-- For `0 < ε`, the Heaviside difference quotient `heavisideDiffQuot x₀ ε` equals the indicator
`(Set.Ico x₀ (x₀ + ε)).indicator (fun _ ↦ ε⁻¹)`. -/
theorem heavisideDiffQuot_eq_indicator (x₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    heavisideDiffQuot x₀ ε = (Set.Ico x₀ (x₀ + ε)).indicator (fun _ ↦ ε⁻¹) := by
  ext x
  rw [heavisideDiffQuot_def, heavisideStepFun_sub_eq_indicator x₀ hε x, Set.indicator_apply,
    Set.indicator_apply]
  by_cases hx : x ∈ Set.Ico x₀ (x₀ + ε) <;> simp [hx, div_eq_inv_mul]

/-- For every `ε : ℝ`, `heavisideDiffQuot x₀ ε` is locally integrable on any subset `s ⊆ ℝ`. -/
theorem locallyIntegrableOn_heavisideDiffQuot (x₀ ε : ℝ) {s : Set ℝ} :
    LocallyIntegrableOn (heavisideDiffQuot x₀ ε) s volume := by
  have hshift : ∀ x : ℝ, heavisideStepFun x₀ (x - ε) = heavisideStepFun (x₀ + ε) x := fun x ↦ by
    have hiff : x₀ ≤ x - ε ↔ x₀ + ε ≤ x := by constructor <;> intro h <;> linarith
    simp [heavisideStepFun_def, hiff]
  have hfun : heavisideDiffQuot x₀ ε =
      ε⁻¹ • (heavisideStepFun x₀ - heavisideStepFun (x₀ + ε)) := by
    ext x
    simp [heavisideDiffQuot_def, hshift x, div_eq_inv_mul]
  rw [hfun]
  exact (((locallyIntegrable_heavisideStepFun x₀).sub
    (locallyIntegrable_heavisideStepFun (x₀ + ε))).smul ε⁻¹).locallyIntegrableOn s

/-- For `0 < ε` and `φ : 𝓓((⊤ : Opens ℝ), ℝ)`, pairing `heavisideDiffQuot x₀ ε` against `φ`
equals the interval average `ε⁻¹ * ∫ x in x₀..(x₀ + ε), φ x`. -/
theorem integral_heavisideDiffQuot_mul (x₀ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∫ x, heavisideDiffQuot x₀ ε x * φ x = ε⁻¹ * ∫ x in x₀..(x₀ + ε), φ x := by
  have hfun : (fun x ↦ heavisideDiffQuot x₀ ε x * φ x) =
      (Set.Ico x₀ (x₀ + ε)).indicator (fun x ↦ ε⁻¹ * φ x) := by
    ext x
    rw [heavisideDiffQuot_eq_indicator x₀ hε, Set.indicator_apply, Set.indicator_apply]
    split_ifs <;> simp
  rw [hfun, integral_indicator measurableSet_Ico, integral_const_mul,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]

/-- For every `x₀ : ℝ` and test function `φ : 𝓓((⊤ : Opens ℝ), ℝ)`,
`∫ x, heavisideDiffQuot x₀ ε x * φ x → φ x₀` as `ε → 0⁺`. -/
theorem tendsto_integral_heavisideDiffQuot_mul (x₀ : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    Tendsto (fun ε : ℝ ↦ ∫ x, heavisideDiffQuot x₀ ε x * φ x) (𝓝[>] 0) (𝓝 (φ x₀)) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (φ : ℝ → ℝ) volume a b :=
    fun a b ↦ φ.continuous.intervalIntegrable a b
  have hR : HasDerivAt (fun t : ℝ ↦ ∫ x in x₀..t, φ x) (φ x₀) (x₀ + 0) := by
    simpa using intervalIntegral.integral_hasDerivAt_right (hint x₀ x₀)
      (φ.continuous.stronglyMeasurableAtFilter volume (𝓝 x₀)) φ.continuous.continuousAt
  have hslope := (hR.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add x₀)).tendsto_slope_zero_right
  simp only [Function.comp_apply, add_zero, zero_add, intervalIntegral.integral_same, sub_zero,
    smul_eq_mul, mul_one] at hslope
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (integral_heavisideDiffQuot_mul x₀ hε φ).symm

/-- For every `x₀ : ℝ` and `φ : 𝓓((⊤ : Opens ℝ), ℝ)`, the regular distribution
`ofFun (⊤ : Opens ℝ) (heavisideDiffQuot x₀ ε) volume ⊤` paired with `φ` converges to
`(∂_{(1 : ℝ)} (heavisideDist x₀)) φ` as `ε → 0⁺`. -/
theorem tendsto_ofFun_heavisideDiffQuot_apply (x₀ : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    Tendsto (fun ε : ℝ ↦ ofFun (⊤ : Opens ℝ) (heavisideDiffQuot x₀ ε) volume ⊤ φ)
      (𝓝[>] 0) (𝓝 ((∂_{(1 : ℝ)} (heavisideDist x₀)) φ)) := by
  rw [lineDerivOp_heavisideDist_apply_eq]
  refine (tendsto_integral_heavisideDiffQuot_mul x₀ φ).congr fun ε ↦ ?_
  rw [ofFun_apply (locallyIntegrableOn_heavisideDiffQuot x₀ ε)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [smul_eq_mul, mul_comm]

/-- For every `x₀ : ℝ` and `φ : 𝓓((⊤ : Opens ℝ), ℝ)`,
`ofFun (⊤ : Opens ℝ) (heavisideDiffQuot x₀ ε) volume ⊤ φ → delta x₀ φ` as `ε → 0⁺`. -/
theorem tendsto_ofFun_heavisideDiffQuot_delta_apply (x₀ : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    Tendsto (fun ε : ℝ ↦ ofFun (⊤ : Opens ℝ) (heavisideDiffQuot x₀ ε) volume ⊤ φ)
      (𝓝[>] 0) (𝓝 (delta x₀ φ)) := by
  simpa only [lineDerivOp_heavisideDist] using tendsto_ofFun_heavisideDiffQuot_apply x₀ φ

end DiffQuot

/-! ### Section 4: Proposition 2 — Mixed Distributional Derivatives of Fréchet–Hoeffding Kernels -/

section FrechetHoeffding

/-- The open unit square `(0, 1)²` in `ℝ × ℝ`. -/
def openUnitSquare : Opens (ℝ × ℝ) :=
  ⟨Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, isOpen_Ioo.prod isOpen_Ioo⟩

@[simp, grind =]
theorem mem_openUnitSquare {p : ℝ × ℝ} :
    p ∈ openUnitSquare ↔ p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 := Iff.rfl

/-- The upper Fréchet–Hoeffding copula kernel `M₂(u, v) = min u v`. -/
def frechetUpperKernel (p : ℝ × ℝ) : ℝ :=
  min p.1 p.2

/-- Definitional unfolding of `Distribution.frechetUpperKernel`. -/
theorem frechetUpperKernel_def (p : ℝ × ℝ) : frechetUpperKernel p = min p.1 p.2 := rfl

/-- The lower Fréchet–Hoeffding copula kernel `W₂(u, v) = max 0 (u + v - 1)`. -/
def frechetLowerKernel (p : ℝ × ℝ) : ℝ :=
  max 0 (p.1 + p.2 - 1)

/-- Definitional unfolding of `Distribution.frechetLowerKernel`. -/
theorem frechetLowerKernel_def (p : ℝ × ℝ) :
    frechetLowerKernel p = max 0 (p.1 + p.2 - 1) := rfl

/-- `frechetUpperKernel` is continuous on `ℝ × ℝ`. -/
@[fun_prop]
theorem continuous_frechetUpperKernel : Continuous frechetUpperKernel :=
  continuous_fst.min continuous_snd

/-- `frechetLowerKernel` is continuous on `ℝ × ℝ`. -/
@[fun_prop]
theorem continuous_frechetLowerKernel : Continuous frechetLowerKernel :=
  continuous_const.max ((continuous_fst.add continuous_snd).sub continuous_const)

/-- `frechetUpperKernel` is locally integrable on `openUnitSquare` (and any set in `ℝ × ℝ`). -/
theorem locallyIntegrableOn_frechetUpperKernel {s : Set (ℝ × ℝ)} :
    LocallyIntegrableOn frechetUpperKernel s volume :=
  continuous_frechetUpperKernel.locallyIntegrable.locallyIntegrableOn s

/-- `frechetLowerKernel` is locally integrable on `openUnitSquare` (and any set in `ℝ × ℝ`). -/
theorem locallyIntegrableOn_frechetLowerKernel {s : Set (ℝ × ℝ)} :
    LocallyIntegrableOn frechetLowerKernel s volume :=
  continuous_frechetLowerKernel.locallyIntegrable.locallyIntegrableOn s

/-- Heaviside integral representation of `frechetUpperKernel` on `openUnitSquare`:
`min u v = ∫ x, H₀(x) H_x(u) H_x(v)` for `(u, v) ∈ (0, 1)²`. -/
theorem frechetUpperKernel_eq_integral {p : ℝ × ℝ} (hp : p ∈ openUnitSquare) :
    frechetUpperKernel p =
      ∫ x : ℝ, heavisideStepFun 0 x * heavisideStepFun x p.1 * heavisideStepFun x p.2 := by
  have hp0 : 0 ≤ min p.1 p.2 := le_min hp.1.1.le hp.2.1.le
  have hint :
      (fun x : ℝ ↦ heavisideStepFun 0 x * heavisideStepFun x p.1 * heavisideStepFun x p.2) =
        (Set.Icc 0 (min p.1 p.2)).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x
    rw [heavisideStepFun_def, heavisideStepFun_def, heavisideStepFun_def, Set.indicator_apply]
    by_cases hx0 : 0 ≤ x <;> by_cases hx1 : x ≤ p.1 <;> by_cases hx2 : x ≤ p.2 <;>
      simp [hx0, hx1, hx2]
  rw [hint, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hp0, frechetUpperKernel_def]

/-- Half-line Heaviside integral representation of `frechetUpperKernel` on `openUnitSquare`:
`min u v = ∫ x in Set.Ici 0, H_x(u) H_x(v)`. -/
theorem frechetUpperKernel_eq_setIntegral {p : ℝ × ℝ} (hp : p ∈ openUnitSquare) :
    frechetUpperKernel p =
      ∫ x in Set.Ici (0 : ℝ), heavisideStepFun x p.1 * heavisideStepFun x p.2 := by
  rw [frechetUpperKernel_eq_integral hp, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [heavisideStepFun_def, Set.indicator_apply]
  split_ifs <;> ring

/-- Heaviside integral representation of `frechetLowerKernel`:
`max 0 (u + v - 1) = ∫ x, H₀(x) H_{x - v + 1}(u)` for all `(u, v) ∈ ℝ × ℝ`. -/
theorem frechetLowerKernel_eq_integral (p : ℝ × ℝ) :
    frechetLowerKernel p =
      ∫ x : ℝ, heavisideStepFun 0 x * heavisideStepFun (x - p.2 + 1) p.1 := by
  have hint :
      (fun x : ℝ ↦ heavisideStepFun 0 x * heavisideStepFun (x - p.2 + 1) p.1) =
        (Set.Icc 0 (p.1 + p.2 - 1)).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x
    rw [heavisideStepFun_def, heavisideStepFun_def, Set.indicator_apply]
    have hiff : x - p.2 + 1 ≤ p.1 ↔ x ≤ p.1 + p.2 - 1 := by constructor <;> intro h <;> linarith
    by_cases hx0 : 0 ≤ x <;> by_cases hx1 : x ≤ p.1 + p.2 - 1 <;>
      simp [hx0, hx1, hiff]
  rw [hint, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal', max_comm,
    frechetLowerKernel_def]

/-- Half-line Heaviside integral representation of `frechetLowerKernel`:
`max 0 (u + v - 1) = ∫ x in Set.Ici 0, H_{x - v + 1}(u)`. -/
theorem frechetLowerKernel_eq_setIntegral (p : ℝ × ℝ) :
    frechetLowerKernel p =
      ∫ x in Set.Ici (0 : ℝ), heavisideStepFun (x - p.2 + 1) p.1 := by
  rw [frechetLowerKernel_eq_integral p, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [heavisideStepFun_def, Set.indicator_apply]
  split_ifs <;> ring

/-- The upper Fréchet–Hoeffding distribution on `(0, 1)²`, induced by `min u v`. -/
def frechetUpperDist : 𝓓'(openUnitSquare, ℝ) :=
  ofFun openUnitSquare frechetUpperKernel volume ⊤

/-- Definitional unfolding of `Distribution.frechetUpperDist`. -/
theorem frechetUpperDist_def :
    frechetUpperDist = ofFun openUnitSquare frechetUpperKernel volume ⊤ := rfl

@[simp, grind =]
theorem frechetUpperDist_apply (φ : 𝓓(openUnitSquare, ℝ)) :
    frechetUpperDist φ = ∫ p, φ p * frechetUpperKernel p := by
  rw [frechetUpperDist_def, ofFun_apply locallyIntegrableOn_frechetUpperKernel]
  simp [smul_eq_mul]

/-- The lower Fréchet–Hoeffding distribution on `(0, 1)²`, induced by `max 0 (u + v - 1)`. -/
def frechetLowerDist : 𝓓'(openUnitSquare, ℝ) :=
  ofFun openUnitSquare frechetLowerKernel volume ⊤

/-- Definitional unfolding of `Distribution.frechetLowerDist`. -/
theorem frechetLowerDist_def :
    frechetLowerDist = ofFun openUnitSquare frechetLowerKernel volume ⊤ := rfl

@[simp, grind =]
theorem frechetLowerDist_apply (φ : 𝓓(openUnitSquare, ℝ)) :
    frechetLowerDist φ = ∫ p, φ p * frechetLowerKernel p := by
  rw [frechetLowerDist_def, ofFun_apply locallyIntegrableOn_frechetLowerKernel]
  simp [smul_eq_mul]

private lemma sliceRight_zero_on_compl {φ : 𝓓(openUnitSquare, ℝ)} {u v : ℝ}
    (hv : v ∉ Set.Ioo (0 : ℝ) 1) : φ (u, v) = 0 :=
  φ.zero_on_compl fun h ↦ hv h.2

private lemma sliceLeft_zero_on_compl {φ : 𝓓(openUnitSquare, ℝ)} {u v : ℝ}
    (hu : u ∉ Set.Ioo (0 : ℝ) 1) : φ (u, v) = 0 :=
  φ.zero_on_compl fun h ↦ hu h.1

private lemma hasDerivAt_sliceRight (φ : 𝓓(openUnitSquare, ℝ)) (u v : ℝ) :
    HasDerivAt (fun t : ℝ ↦ φ (u, t)) ((∂_{((0 : ℝ), (1 : ℝ))} φ) (u, v)) v := by
  have hg : HasDerivAt (fun t : ℝ ↦ (u, t)) ((0 : ℝ), (1 : ℝ)) v :=
    (hasDerivAt_const v u).prodMk (hasDerivAt_id v)
  have hf : HasFDerivAt (φ : ℝ × ℝ → ℝ) (fderiv ℝ (φ : ℝ × ℝ → ℝ) (u, v))
      ((fun t : ℝ ↦ (u, t)) v) :=
    (φ.contDiff.differentiable (by simp) (u, v)).hasFDerivAt
  rw [TestFunction.lineDerivOp_apply_eq_fderiv]
  exact hf.comp_hasDerivAt v hg

private lemma hasDerivAt_sliceLeft (φ : 𝓓(openUnitSquare, ℝ)) (u v : ℝ) :
    HasDerivAt (fun s : ℝ ↦ φ (s, v)) ((∂_{((1 : ℝ), (0 : ℝ))} φ) (u, v)) u := by
  have hg : HasDerivAt (fun s : ℝ ↦ (s, v)) ((1 : ℝ), (0 : ℝ)) u :=
    (hasDerivAt_id u).prodMk (hasDerivAt_const u v)
  have hf : HasFDerivAt (φ : ℝ × ℝ → ℝ) (fderiv ℝ (φ : ℝ × ℝ → ℝ) (u, v))
      ((fun s : ℝ ↦ (s, v)) u) :=
    (φ.contDiff.differentiable (by simp) (u, v)).hasFDerivAt
  rw [TestFunction.lineDerivOp_apply_eq_fderiv]
  exact hf.comp_hasDerivAt u hg

private lemma neg_integral_deriv_mul_min {ψ ψ' : ℝ → ℝ}
    (hψ'_cont : Continuous ψ')
    (hderiv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t)
    (hψ_supp : ∀ t : ℝ, t ∉ Set.Ioo (0 : ℝ) 1 → ψ t = 0)
    (hψ'_supp : ∀ t : ℝ, t ∉ Set.Ioo (0 : ℝ) 1 → ψ' t = 0)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    - ∫ t : ℝ, ψ' t * min a t = ∫ t : ℝ, ψ t * heavisideStepFun t a := by
  have hL : ∫ t : ℝ, ψ' t * min a t = ∫ t in (0 : ℝ)..1, ψ' t * min a t := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro t ht
    have ht' : t ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ ht (Ioo_subset_Ioc_self h)
    rw [hψ'_supp t ht', zero_mul]
  have hint_0a : IntervalIntegrable (fun t ↦ ψ' t * min a t) volume 0 a :=
    (hψ'_cont.mul (continuous_const.min continuous_id)).intervalIntegrable 0 a
  have hint_a1 : IntervalIntegrable (fun t ↦ ψ' t * min a t) volume a 1 :=
    (hψ'_cont.mul (continuous_const.min continuous_id)).intervalIntegrable a 1
  rw [hL, ← intervalIntegral.integral_add_adjacent_intervals hint_0a hint_a1]
  have hpart1 : ∫ t in (0 : ℝ)..a, ψ' t * min a t = a * ψ a - ∫ t in (0 : ℝ)..a, ψ t := by
    have hcongr1 : ∫ t in (0 : ℝ)..a, ψ' t * min a t = ∫ t in (0 : ℝ)..a, t * ψ' t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le ha.1.le] at ht
      rw [min_eq_right ht.2]
      ring
    rw [hcongr1]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := a)
      (u := id) (u' := fun _ ↦ (1 : ℝ)) (v := ψ) (v' := ψ')
      (fun t _ ↦ hasDerivAt_id t) (fun t _ ↦ hderiv t)
      (continuous_const.intervalIntegrable 0 a) (hψ'_cont.intervalIntegrable 0 a)
    simpa using hibp
  have hpart2 : ∫ t in a..1, ψ' t * min a t = -(a * ψ a) := by
    have hcongr2 : ∫ t in a..1, ψ' t * min a t = a * ∫ t in a..1, ψ' t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le ha.2.le] at ht
      rw [min_eq_left ht.1, mul_comm]
    rw [hcongr2, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (hψ'_cont.intervalIntegrable a 1), hψ_supp 1 (by simp)]
    ring
  rw [hpart1, hpart2]
  have hR : ∫ t : ℝ, ψ t * heavisideStepFun t a = ∫ t in (0 : ℝ)..a, ψ t := by
    rw [intervalIntegral.integral_of_le ha.1.le,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc 0 a)]
    · refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [heavisideStepFun_of_le ht.2, mul_one]
    · intro t ht
      simp only [Set.mem_Ioc, not_and, not_le] at ht
      by_cases ht0 : 0 < t
      · rw [heavisideStepFun_of_lt (ht ht0), mul_zero]
      · rw [hψ_supp t (fun h ↦ ht0 h.1), zero_mul]
  rw [hR]
  ring

private lemma neg_integral_deriv_mul_max_sub {ψ ψ' : ℝ → ℝ}
    (hψ'_cont : Continuous ψ')
    (hderiv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t)
    (hψ_supp : ∀ t : ℝ, t ∉ Set.Ioo (0 : ℝ) 1 → ψ t = 0)
    (hψ'_supp : ∀ t : ℝ, t ∉ Set.Ioo (0 : ℝ) 1 → ψ' t = 0)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    - ∫ t : ℝ, ψ' t * max 0 (t + a - 1) = ∫ t : ℝ, ψ t * heavisideStepFun (1 - t) a := by
  have ha' : 1 - a ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hL : ∫ t : ℝ, ψ' t * max 0 (t + a - 1) = ∫ t in (0 : ℝ)..1, ψ' t * max 0 (t + a - 1) := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro t ht
    have ht' : t ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ ht (Ioo_subset_Ioc_self h)
    rw [hψ'_supp t ht', zero_mul]
  have hmax_cont : Continuous (fun t : ℝ ↦ max 0 (t + a - 1)) :=
    continuous_const.max ((continuous_id.add continuous_const).sub continuous_const)
  have hint_0 : IntervalIntegrable (fun t ↦ ψ' t * max 0 (t + a - 1)) volume 0 (1 - a) :=
    (hψ'_cont.mul hmax_cont).intervalIntegrable 0 (1 - a)
  have hint_1 : IntervalIntegrable (fun t ↦ ψ' t * max 0 (t + a - 1)) volume (1 - a) 1 :=
    (hψ'_cont.mul hmax_cont).intervalIntegrable (1 - a) 1
  rw [hL, ← intervalIntegral.integral_add_adjacent_intervals hint_0 hint_1]
  have hpart1 : ∫ t in (0 : ℝ)..(1 - a), ψ' t * max 0 (t + a - 1) = 0 := by
    have hzero : ∫ t in (0 : ℝ)..(1 - a), ψ' t * max 0 (t + a - 1) =
        ∫ _ in (0 : ℝ)..(1 - a), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le ha'.1.le] at ht
      have hle : t + a - 1 ≤ 0 := by linarith [ht.2]
      simp [max_eq_left hle]
    rw [hzero, intervalIntegral.integral_zero]
  have hpart2 : ∫ t in (1 - a)..1, ψ' t * max 0 (t + a - 1) =
      - ∫ t in (1 - a)..1, ψ t := by
    have hcongr2 : ∫ t in (1 - a)..1, ψ' t * max 0 (t + a - 1) =
        ∫ t in (1 - a)..1, (t + a - 1) * ψ' t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le ha'.2.le] at ht
      have hge : 0 ≤ t + a - 1 := by linarith [ht.1]
      rw [max_eq_right hge]
      ring
    rw [hcongr2]
    have hlin : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s + a - 1) 1 t := fun t ↦
      ((hasDerivAt_id t).add_const a).sub_const 1
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 1 - a) (b := 1)
      (u := fun s ↦ s + a - 1) (u' := fun _ ↦ (1 : ℝ)) (v := ψ) (v' := ψ')
      (fun t _ ↦ hlin t) (fun t _ ↦ hderiv t)
      (continuous_const.intervalIntegrable (1 - a) 1) (hψ'_cont.intervalIntegrable (1 - a) 1)
    rw [hibp, hψ_supp 1 (by simp)]
    simp
  rw [hpart1, zero_add, hpart2, neg_neg]
  have hR : ∫ t : ℝ, ψ t * heavisideStepFun (1 - t) a = ∫ t in (1 - a)..1, ψ t := by
    rw [intervalIntegral.integral_of_le ha'.2.le, ← integral_Icc_eq_integral_Ioc,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (1 - a) 1)]
    · refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
      rw [heavisideStepFun_of_le (by linarith [ht.1]), mul_one]
    · intro t ht
      simp only [Set.mem_Icc, not_and, not_le] at ht
      by_cases h1 : 1 - a ≤ t
      · have ht1 : 1 < t := ht h1
        rw [hψ_supp t (fun h ↦ ht1.not_ge h.2.le), zero_mul]
      · rw [heavisideStepFun_of_lt (by linarith), mul_zero]
  exact hR.symm

private lemma neg_integral_deriv_mul_heavisideStepFun {ψ : ℝ → ℝ}
    (hψ_diff : ContDiff ℝ ∞ ψ) (hψ_supp : ∀ t : ℝ, t ∉ Set.Ioo (0 : ℝ) 1 → ψ t = 0)
    {a : ℝ} :
    - ∫ t : ℝ, deriv ψ t * heavisideStepFun a t = ψ a := by
  have hcomp : HasCompactSupport ψ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) <|
      closure_minimal (fun t ht ↦ Ioo_subset_Icc_self (by
        by_contra hnot
        exact ht (hψ_supp t hnot))) isClosed_Icc
  let ψtf : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨ψ, hψ_diff, hcomp, fun _ _ ↦ trivial⟩
  have h1 := lineDerivOp_heavisideDist_apply a ψtf
  have h2 := lineDerivOp_heavisideDist_apply_eq a ψtf
  have hderiv_eq : (∂_{(1 : ℝ)} ψtf : 𝓓((⊤ : Opens ℝ), ℝ)) = deriv ψ :=
    funext fun t ↦ TestFunction.lineDerivOp_one_apply_eq_deriv ψtf t
  have hind : - ∫ t in Set.Ici a, (∂_{(1 : ℝ)} ψtf) t =
      - ∫ t : ℝ, deriv ψ t * heavisideStepFun a t := by
    congr 1
    rw [← integral_indicator measurableSet_Ici]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    by_cases ht : a ≤ t
    · rw [Set.indicator_of_mem ht, congrFun hderiv_eq t, heavisideStepFun_of_le ht, mul_one]
    · rw [Set.indicator_of_notMem ht, heavisideStepFun_of_lt (not_le.mp ht), mul_zero]
  rw [← hind, ← h1, h2]
  rfl

private lemma locallyIntegrable_heaviside_comp {f g : ℝ × ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    LocallyIntegrable (fun p : ℝ × ℝ ↦ heavisideStepFun (f p) (g p)) volume := by
  have hfun : (fun p : ℝ × ℝ ↦ heavisideStepFun (f p) (g p)) =
      {p : ℝ × ℝ | f p ≤ g p}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext p; simp [heavisideStepFun_def, Set.indicator_apply]
  rw [hfun]
  exact (locallyIntegrable_const (1 : ℝ)).indicator (measurableSet_le hf hg)

/-- First-order directional derivative of `frechetUpperDist` along `(0, 1)` equals the regular
distribution of `(u, v) ↦ H_v(u)`. -/
theorem lineDerivOp_zero_one_frechetUpperDist :
    ∂_{((0 : ℝ), (1 : ℝ))} frechetUpperDist =
      ofFun openUnitSquare (fun p : ℝ × ℝ ↦ heavisideStepFun p.2 p.1) volume ⊤ := by
  have hloc := locallyIntegrable_heaviside_comp measurable_snd measurable_fst
  ext φ
  rw [lineDerivOp_apply_apply, map_neg, frechetUpperDist_apply,
    ofFun_apply (hloc.locallyIntegrableOn _)]
  simp_rw [smul_eq_mul]
  have hintL : Integrable (fun p : ℝ × ℝ ↦ (∂_{((0 : ℝ), (1 : ℝ))} φ) p * frechetUpperKernel p)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    simpa only [smul_eq_mul] using
      (∂_{((0 : ℝ), (1 : ℝ))} φ).integrable_smul locallyIntegrableOn_frechetUpperKernel
  have hintR : Integrable (fun p : ℝ × ℝ ↦ φ p * heavisideStepFun p.2 p.1)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    simpa only [smul_eq_mul] using φ.integrable_smul (hloc.locallyIntegrableOn _)
  rw [Measure.volume_eq_prod, integral_prod _ hintL, integral_prod _ hintR, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
  · exact neg_integral_deriv_mul_min
      ((∂_{((0 : ℝ), (1 : ℝ))} φ).continuous.comp (continuous_const.prodMk continuous_id))
      (fun v ↦ hasDerivAt_sliceRight φ u v)
      (fun v hv ↦ sliceRight_zero_on_compl hv)
      (fun v hv ↦ sliceRight_zero_on_compl hv) hu
  · have hL0 : (∫ v : ℝ, (∂_{((0 : ℝ), (1 : ℝ))} φ) (u, v) * frechetUpperKernel (u, v)) = 0 :=
      integral_eq_zero_of_ae (Eventually.of_forall fun v ↦ by
        simp [sliceLeft_zero_on_compl hu])
    have hR0 : (∫ v : ℝ, φ (u, v) * heavisideStepFun v u) = 0 :=
      integral_eq_zero_of_ae (Eventually.of_forall fun v ↦ by
        simp [sliceLeft_zero_on_compl hu])
    rw [hL0, neg_zero, hR0]

/-- First-order directional derivative of `frechetUpperDist` along `(1, 0)` equals the regular
distribution of `(u, v) ↦ H_u(v)`. -/
theorem lineDerivOp_one_zero_frechetUpperDist :
    ∂_{((1 : ℝ), (0 : ℝ))} frechetUpperDist =
      ofFun openUnitSquare (fun p : ℝ × ℝ ↦ heavisideStepFun p.1 p.2) volume ⊤ := by
  have hloc := locallyIntegrable_heaviside_comp measurable_fst measurable_snd
  ext φ
  rw [lineDerivOp_apply_apply, map_neg, frechetUpperDist_apply,
    ofFun_apply (hloc.locallyIntegrableOn _)]
  simp_rw [smul_eq_mul]
  have hintL : Integrable (fun p : ℝ × ℝ ↦ (∂_{((1 : ℝ), (0 : ℝ))} φ) p * frechetUpperKernel p)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    simpa only [smul_eq_mul] using
      (∂_{((1 : ℝ), (0 : ℝ))} φ).integrable_smul locallyIntegrableOn_frechetUpperKernel
  have hintR : Integrable (fun p : ℝ × ℝ ↦ φ p * heavisideStepFun p.1 p.2)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    simpa only [smul_eq_mul] using φ.integrable_smul (hloc.locallyIntegrableOn _)
  rw [Measure.volume_eq_prod, integral_prod_symm _ hintL, integral_prod_symm _ hintR,
    ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  by_cases hv : v ∈ Set.Ioo (0 : ℝ) 1
  · have hswap : (fun u : ℝ ↦ (∂_{((1 : ℝ), (0 : ℝ))} φ) (u, v) * frechetUpperKernel (u, v)) =
        fun u : ℝ ↦ (∂_{((1 : ℝ), (0 : ℝ))} φ) (u, v) * min v u := by
      ext u; simp [frechetUpperKernel_def, min_comm]
    rw [hswap]
    exact neg_integral_deriv_mul_min
      ((∂_{((1 : ℝ), (0 : ℝ))} φ).continuous.comp (continuous_id.prodMk continuous_const))
      (fun u ↦ hasDerivAt_sliceLeft φ u v)
      (fun u hu ↦ sliceLeft_zero_on_compl hu)
      (fun u hu ↦ sliceLeft_zero_on_compl hu) hv
  · have hL0 : (∫ u : ℝ, (∂_{((1 : ℝ), (0 : ℝ))} φ) (u, v) * frechetUpperKernel (u, v)) = 0 :=
      integral_eq_zero_of_ae (Eventually.of_forall fun u ↦ by
        simp [sliceRight_zero_on_compl hv])
    have hR0 : (∫ u : ℝ, φ (u, v) * heavisideStepFun u v) = 0 :=
      integral_eq_zero_of_ae (Eventually.of_forall fun u ↦ by
        simp [sliceRight_zero_on_compl hv])
    rw [hL0, neg_zero, hR0]

/-- First-order directional derivative of `frechetLowerDist` along `(1, 0)` equals the regular
distribution of `(u, v) ↦ H_{1 - u}(v)`. -/
theorem lineDerivOp_one_zero_frechetLowerDist :
    ∂_{((1 : ℝ), (0 : ℝ))} frechetLowerDist =
      ofFun openUnitSquare (fun p : ℝ × ℝ ↦ heavisideStepFun (1 - p.1) p.2) volume ⊤ := by
  have hloc := locallyIntegrable_heaviside_comp (f := fun p : ℝ × ℝ ↦ 1 - p.1)
    (measurable_const.sub measurable_fst) measurable_snd
  ext φ
  rw [lineDerivOp_apply_apply, map_neg, frechetLowerDist_apply,
    ofFun_apply (hloc.locallyIntegrableOn _)]
  simp_rw [smul_eq_mul]
  have hintL : Integrable (fun p : ℝ × ℝ ↦ (∂_{((1 : ℝ), (0 : ℝ))} φ) p * frechetLowerKernel p)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    simpa only [smul_eq_mul] using
      (∂_{((1 : ℝ), (0 : ℝ))} φ).integrable_smul locallyIntegrableOn_frechetLowerKernel
  have hintR : Integrable (fun p : ℝ × ℝ ↦ φ p * heavisideStepFun (1 - p.1) p.2)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    simpa only [smul_eq_mul] using φ.integrable_smul (hloc.locallyIntegrableOn _)
  rw [Measure.volume_eq_prod, integral_prod_symm _ hintL, integral_prod_symm _ hintR,
    ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  by_cases hv : v ∈ Set.Ioo (0 : ℝ) 1
  · exact neg_integral_deriv_mul_max_sub
      ((∂_{((1 : ℝ), (0 : ℝ))} φ).continuous.comp (continuous_id.prodMk continuous_const))
      (fun u ↦ hasDerivAt_sliceLeft φ u v)
      (fun u hu ↦ sliceLeft_zero_on_compl hu)
      (fun u hu ↦ sliceLeft_zero_on_compl hu) hv
  · have hL0 : (∫ u : ℝ, (∂_{((1 : ℝ), (0 : ℝ))} φ) (u, v) * frechetLowerKernel (u, v)) = 0 :=
      integral_eq_zero_of_ae (Eventually.of_forall fun u ↦ by
        simp [sliceRight_zero_on_compl hv])
    have hR0 : (∫ u : ℝ, φ (u, v) * heavisideStepFun (1 - u) v) = 0 :=
      integral_eq_zero_of_ae (Eventually.of_forall fun u ↦ by
        simp [sliceRight_zero_on_compl hv])
    rw [hL0, neg_zero, hR0]

/-- For every test function `φ : 𝓓(openUnitSquare, ℝ)`, the mixed distributional derivative
`(∂_{(1, 0)} (∂_{(0, 1)} frechetUpperDist)) φ` equals `∫ u in 0..1, φ (u, u)`. -/
theorem mixedDeriv_frechetUpperDist (φ : 𝓓(openUnitSquare, ℝ)) :
    (∂_{((1 : ℝ), (0 : ℝ))} (∂_{((0 : ℝ), (1 : ℝ))} frechetUpperDist)) φ =
      ∫ u in (0 : ℝ)..1, φ (u, u) := by
  have hloc := locallyIntegrable_heaviside_comp measurable_snd measurable_fst
  rw [lineDerivOp_zero_one_frechetUpperDist, lineDerivOp_apply_apply, map_neg,
    ofFun_apply (hloc.locallyIntegrableOn _)]
  simp_rw [smul_eq_mul]
  have hint : Integrable (fun p : ℝ × ℝ ↦ (∂_{((1 : ℝ), (0 : ℝ))} φ) p * heavisideStepFun p.2 p.1)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    simpa only [smul_eq_mul] using
      (∂_{((1 : ℝ), (0 : ℝ))} φ).integrable_smul (hloc.locallyIntegrableOn _)
  rw [Measure.volume_eq_prod, integral_prod_symm _ hint, ← integral_neg]
  have hdiag : (fun v : ℝ ↦ - ∫ u : ℝ, (∂_{((1 : ℝ), (0 : ℝ))} φ) (u, v) * heavisideStepFun v u) =
      fun v : ℝ ↦ φ (v, v) := by
    ext v
    by_cases hv : v ∈ Set.Ioo (0 : ℝ) 1
    · have hderiv_eq : ∀ u : ℝ, (∂_{((1 : ℝ), (0 : ℝ))} φ) (u, v) =
          deriv (fun s : ℝ ↦ φ (s, v)) u :=
        fun u ↦ (hasDerivAt_sliceLeft φ u v).deriv.symm
      simp_rw [hderiv_eq]
      exact neg_integral_deriv_mul_heavisideStepFun
        (φ.contDiff.comp (contDiff_id.prodMk contDiff_const))
        (fun u hu ↦ sliceLeft_zero_on_compl hu)
    · have hL0 : (∫ u : ℝ, (∂_{((1 : ℝ), (0 : ℝ))} φ) (u, v) * heavisideStepFun v u) = 0 :=
        integral_eq_zero_of_ae (Eventually.of_forall fun u ↦ by
          simp [sliceRight_zero_on_compl hv])
      rw [hL0, neg_zero, sliceRight_zero_on_compl hv]
  rw [hdiag, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro u hu
  exact sliceRight_zero_on_compl fun h ↦ hu (Ioo_subset_Ioc_self h)

/-- Commuted-order mixed distributional derivative of the upper Fréchet–Hoeffding distribution:
`(∂_{(0, 1)} (∂_{(1, 0)} frechetUpperDist)) φ = ∫ u in 0..1, φ (u, u)`. -/
theorem mixedDeriv_frechetUpperDist_comm (φ : 𝓓(openUnitSquare, ℝ)) :
    (∂_{((0 : ℝ), (1 : ℝ))} (∂_{((1 : ℝ), (0 : ℝ))} frechetUpperDist)) φ =
      ∫ u in (0 : ℝ)..1, φ (u, u) := by
  rw [Distribution.lineDerivOp_comm frechetUpperDist (0, 1) (1, 0),
    mixedDeriv_frechetUpperDist]

/-- For every test function `φ : 𝓓(openUnitSquare, ℝ)`, the mixed distributional derivative
`(∂_{(0, 1)} (∂_{(1, 0)} frechetLowerDist)) φ` equals `∫ u in 0..1, φ (u, 1 - u)`. -/
theorem mixedDeriv_frechetLowerDist_comm (φ : 𝓓(openUnitSquare, ℝ)) :
    (∂_{((0 : ℝ), (1 : ℝ))} (∂_{((1 : ℝ), (0 : ℝ))} frechetLowerDist)) φ =
      ∫ u in (0 : ℝ)..1, φ (u, 1 - u) := by
  have hloc := locallyIntegrable_heaviside_comp (f := fun p : ℝ × ℝ ↦ 1 - p.1)
    (measurable_const.sub measurable_fst) measurable_snd
  rw [lineDerivOp_one_zero_frechetLowerDist, lineDerivOp_apply_apply, map_neg,
    ofFun_apply (hloc.locallyIntegrableOn _)]
  simp_rw [smul_eq_mul]
  have hint : Integrable
      (fun p : ℝ × ℝ ↦ (∂_{((0 : ℝ), (1 : ℝ))} φ) p * heavisideStepFun (1 - p.1) p.2)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    simpa only [smul_eq_mul] using
      (∂_{((0 : ℝ), (1 : ℝ))} φ).integrable_smul (hloc.locallyIntegrableOn _)
  rw [Measure.volume_eq_prod, integral_prod _ hint, ← integral_neg]
  have hanti :
      (fun u : ℝ ↦ - ∫ v : ℝ, (∂_{((0 : ℝ), (1 : ℝ))} φ) (u, v) * heavisideStepFun (1 - u) v) =
        fun u : ℝ ↦ φ (u, 1 - u) := by
    ext u
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
    · have hderiv_eq : ∀ v : ℝ, (∂_{((0 : ℝ), (1 : ℝ))} φ) (u, v) =
          deriv (fun t : ℝ ↦ φ (u, t)) v :=
        fun v ↦ (hasDerivAt_sliceRight φ u v).deriv.symm
      simp_rw [hderiv_eq]
      exact neg_integral_deriv_mul_heavisideStepFun
        (φ.contDiff.comp (contDiff_const.prodMk contDiff_id))
        (fun v hv ↦ sliceRight_zero_on_compl hv)
    · have hL0 : (∫ v : ℝ, (∂_{((0 : ℝ), (1 : ℝ))} φ) (u, v) * heavisideStepFun (1 - u) v) =
          0 :=
        integral_eq_zero_of_ae (Eventually.of_forall fun v ↦ by
          simp [sliceLeft_zero_on_compl hu])
      rw [hL0, neg_zero, sliceLeft_zero_on_compl hu]
  rw [hanti, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro u hu
  exact sliceLeft_zero_on_compl fun h ↦ hu (Ioo_subset_Ioc_self h)

/-- For every test function `φ : 𝓓(openUnitSquare, ℝ)`, the mixed distributional derivative
`(∂_{(1, 0)} (∂_{(0, 1)} frechetLowerDist)) φ` equals `∫ u in 0..1, φ (u, 1 - u)`. -/
theorem mixedDeriv_frechetLowerDist (φ : 𝓓(openUnitSquare, ℝ)) :
    (∂_{((1 : ℝ), (0 : ℝ))} (∂_{((0 : ℝ), (1 : ℝ))} frechetLowerDist)) φ =
      ∫ u in (0 : ℝ)..1, φ (u, 1 - u) := by
  rw [Distribution.lineDerivOp_comm frechetLowerDist (1, 0) (0, 1),
    mixedDeriv_frechetLowerDist_comm]

/-! ### Non-Vacuity Witnesses -/

/-- Explicit smooth nonnegative bump test function in `𝓓(openUnitSquare, ℝ)` centered at
`(1/2, 1/2)` with outer radius `1/4`. -/
def frechetNonnegBump : 𝓓(openUnitSquare, ℝ) :=
  let ρ : ContDiffBump ((1 / 2 : ℝ), (1 / 2 : ℝ)) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  ⟨ρ, ρ.contDiff, ρ.hasCompactSupport, by
    rw [ρ.tsupport_eq]
    intro p hp
    rw [Metric.mem_closedBall, dist_eq_norm] at hp
    have h1 : ‖p.1 - 1 / 2‖ ≤ 1 / 4 := (norm_fst_le (p - (1 / 2, 1 / 2))).trans hp
    have h2 : ‖p.2 - 1 / 2‖ ≤ 1 / 4 := (norm_snd_le (p - (1 / 2, 1 / 2))).trans hp
    rw [Real.norm_eq_abs, abs_le] at h1 h2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

/-- `frechetNonnegBump` is pointwise nonnegative. -/
theorem frechetNonnegBump_nonneg (p : ℝ × ℝ) : 0 ≤ frechetNonnegBump p := by
  let ρ : ContDiffBump ((1 / 2 : ℝ), (1 / 2 : ℝ)) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  change 0 ≤ ρ p
  exact ρ.nonneg

/-- `frechetNonnegBump` evaluates to `1` at the center `(1/2, 1/2)`. -/
theorem frechetNonnegBump_center : frechetNonnegBump (1 / 2, 1 / 2) = 1 := by
  let ρ : ContDiffBump ((1 / 2 : ℝ), (1 / 2 : ℝ)) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  change ρ (1 / 2, 1 / 2) = 1
  exact ρ.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))

/-- Non-vacuity witness: `∂_{(1, 0)} (∂_{(0, 1)} frechetUpperDist)` is strictly positive on
`frechetNonnegBump`. -/
theorem mixedDeriv_frechetUpperDist_bump_pos :
    0 < (∂_{((1 : ℝ), (0 : ℝ))} (∂_{((0 : ℝ), (1 : ℝ))} frechetUpperDist)) frechetNonnegBump := by
  rw [mixedDeriv_frechetUpperDist]
  have hcont : ContinuousOn (fun u : ℝ ↦ frechetNonnegBump (u, u)) (Set.Icc 0 1) :=
    (frechetNonnegBump.continuous.comp (continuous_id.prodMk continuous_id)).continuousOn
  have hpos : (0 : ℝ) < frechetNonnegBump (1 / 2, 1 / 2) := by
    rw [frechetNonnegBump_center]
    norm_num
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    continuousOn_const hcont (fun u _ ↦ frechetNonnegBump_nonneg (u, u))
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hpos⟩
  simpa using hlt

/-- Non-vacuity witness: `∂_{(1, 0)} (∂_{(0, 1)} frechetLowerDist)` is strictly positive on
`frechetNonnegBump`. -/
theorem mixedDeriv_frechetLowerDist_bump_pos :
    0 < (∂_{((1 : ℝ), (0 : ℝ))} (∂_{((0 : ℝ), (1 : ℝ))} frechetLowerDist)) frechetNonnegBump := by
  rw [mixedDeriv_frechetLowerDist]
  have hcont : ContinuousOn (fun u : ℝ ↦ frechetNonnegBump (u, 1 - u)) (Set.Icc 0 1) :=
    (frechetNonnegBump.continuous.comp
      (continuous_id.prodMk (continuous_const.sub continuous_id))).continuousOn
  have hpos : (0 : ℝ) < frechetNonnegBump (1 / 2, 1 - 1 / 2) := by
    have heq : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [heq, frechetNonnegBump_center]
    norm_num
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    continuousOn_const hcont (fun u _ ↦ frechetNonnegBump_nonneg (u, 1 - u))
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hpos⟩
  simpa using hlt

end FrechetHoeffding

end Papers.arxiv_2606_06346
