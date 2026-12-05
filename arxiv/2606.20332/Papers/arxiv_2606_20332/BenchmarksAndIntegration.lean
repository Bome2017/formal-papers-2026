module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Kuruc, Juan Ruiz-Álvarez, Bo Wang,
   Dionisio-Félix Yáñez, "Data dependent Shepard approximation through and adaptive modification
   of the shape parameter", arXiv:2606.20332, https://arxiv.org/abs/2606.20332. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20332.SmearingBeltAnalysis
public import Papers.arxiv_2606_20332.SmoothnessIndicators

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Discrete-Delta Limits, Section 5 Benchmarks, and End-to-End Integration

Formalization of the discrete-delta nodal concentration limits (Sections 1–2), Section 5 test
functions and baseline parameter choices (`lines 551–837`), and end-to-end integration chaining
the smoothness indicators of Section 4 with the adaptive smearing analysis of Section 3 for José
Kuruc, Juan Ruiz-Álvarez, Bo Wang, and Dionisio F. Yáñez, *Data dependent Shepard approximation
through an adaptive modification of the shape parameter* (`arXiv:2606.20332`,
`main_arxiv.tex`):

1. **Discrete-delta kernel and nodal concentration limits (`ε → ∞`)**: normalized convergence
   `φ (ε * r) / φ 0 → if r = 0 then 1 else 0` across all six kernels (`gaussianRBF`,
   `maternC2RBF`, `maternC4RBF`, `wendlandC2RBF`, `wendlandC4RBF`, `imqRBF`), smooth-region kernel
   stabilization as `h → 0⁺`, and pointwise nodal concentration of `classicalShepardInterp` and
   `adaptiveShepardInterp` at distinct interpolation nodes as `ε → ∞`.
2. **Section 5 benchmark functions and shape-parameter choices**: univariate smooth benchmark
   `smoothSin1D` (`\eqref{funcion_f}`), piecewise-smooth jump benchmark `jumpSin1D`
   (`\eqref{funciong}`), bivariate Franke benchmark `franke2D` (`\eqref{frankesfunction}`) and its
   circular-interface variant `frankeJump2D` (`\eqref{frankesdisc}`) on `EuclideanSpace ℝ (Fin 2)`,
   pointwise absolute error `pointwiseError` (`\eqref{error}`), baseline shape parameters
   (`\eqref{vareps}`), regularity properties, and exact jump magnitudes.
3. **End-to-end pipeline**:
   `AdaptiveShepard.adaptiveShepard_error_le_of_stencil_indicators` chains Section 4
   `scatteredIndicator` + `scatteredIndicator_ge_of_partition` -> Section 2
   `mul_le_adaptiveShape_of_log_le` -> Appendix A `ExpDecayBound` -> Section 3
   `adaptiveShepard_error_le_of_continuous_sep`.

## Main declarations

* `AdaptiveShepard.tendsto_kernel_div_zero_delta_atTop`,
  `AdaptiveShepard.tendsto_classicalShepardInterp_node_of_tendsto_zero`,
  `AdaptiveShepard.tendsto_adaptiveShepardInterp_node_of_antitone`,
  `AdaptiveShepard.tendsto_kernel_adaptiveShape_smooth`
* `AdaptiveShepard.smoothSin1D`, `AdaptiveShepard.jumpSin1D`, `AdaptiveShepard.franke2D`,
  `AdaptiveShepard.frankeJump2D`, `AdaptiveShepard.pointwiseError`
* `AdaptiveShepard.baselineShapeGaussian`, `AdaptiveShepard.baselineShapeWendland`,
  `AdaptiveShepard.baselineShapeMaternC2`, `AdaptiveShepard.baselineShapeMaternC4`,
  `AdaptiveShepard.sec5AdaptiveShape`
* `AdaptiveShepard.adaptiveShepard_error_le_of_stencil_indicators`

## Source correspondence

`main_arxiv.tex` (`arXiv:2606.20332`):
* Sections 1–2 (`lines 136, 151, 206–217`, Table 1): discrete-delta kernel limits, smooth-region
  weight limit, and `ε → ∞` nodal concentration of `classicalShepardInterp` and
  `adaptiveShepardInterp`.
* Section 5 (`\eqref{funcion_f}`, `\eqref{error}`, `\eqref{vareps}`, `\eqref{funciong}`,
  `\eqref{frankesfunction}`, `\eqref{frankesdisc}`): `smoothSin1D`, `pointwiseError`, baseline
  shape-parameter rules, `jumpSin1D`, `franke2D`, `frankeJump2D`, and `sec5AdaptiveShape`.
* Sections 2–5 & Appendix A end-to-end chaining:
  `AdaptiveShepard.adaptiveShepard_error_le_of_stencil_indicators`.

-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2606_20332

namespace AdaptiveShepard

/-! ### 1. Discrete-Delta Limits, Smooth-Region Weight Limit, and Nodal Concentration -/

/-- Normalized discrete-delta limit: if `φ 0 ≠ 0` and `φ (ε * r) → 0` as `ε → ∞` for every
`r > 0`, then for `r ≥ 0`, `φ (ε * r) / φ 0 → if r = 0 then 1 else 0` as `ε → ∞`. -/
theorem tendsto_kernel_div_zero_delta_atTop {φ : ℝ → ℝ} (hφ0 : φ 0 ≠ 0)
    (hlim : ∀ r : ℝ, 0 < r → Tendsto (fun ε : ℝ ↦ φ (ε * r)) atTop (𝓝 0))
    {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun ε : ℝ ↦ φ (ε * r) / φ 0) atTop (𝓝 (if r = 0 then 1 else 0)) := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp [div_self hφ0]
  · simp only [hpos.ne', ↓reduceIte]
    simpa [zero_div] using (hlim r hpos).div_const (φ 0)

/-- Normalized discrete-delta limit for `gaussianRBF` (`r ≥ 0`). -/
theorem tendsto_gaussianRBF_delta_atTop {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun ε : ℝ ↦ gaussianRBF (ε * r) / gaussianRBF 0) atTop
      (𝓝 (if r = 0 then 1 else 0)) :=
  tendsto_kernel_div_zero_delta_atTop (by simp)
    (fun _ hr' ↦ tendsto_gaussianRBF_mul_atTop hr') hr

/-- Normalized discrete-delta limit for `maternC2RBF` (`r ≥ 0`). -/
theorem tendsto_maternC2RBF_delta_atTop {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun ε : ℝ ↦ maternC2RBF (ε * r) / maternC2RBF 0) atTop
      (𝓝 (if r = 0 then 1 else 0)) :=
  tendsto_kernel_div_zero_delta_atTop (by simp)
    (fun _ hr' ↦ tendsto_maternC2RBF_mul_atTop hr') hr

/-- Normalized discrete-delta limit for `maternC4RBF` (`φ 0 = 3`, `r ≥ 0`). -/
theorem tendsto_maternC4RBF_delta_atTop {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun ε : ℝ ↦ maternC4RBF (ε * r) / maternC4RBF 0) atTop
      (𝓝 (if r = 0 then 1 else 0)) :=
  tendsto_kernel_div_zero_delta_atTop (by simp)
    (fun _ hr' ↦ tendsto_maternC4RBF_mul_atTop hr') hr

/-- Normalized discrete-delta limit for `wendlandC2RBF` (`r ≥ 0`). -/
theorem tendsto_wendlandC2RBF_delta_atTop {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun ε : ℝ ↦ wendlandC2RBF (ε * r) / wendlandC2RBF 0) atTop
      (𝓝 (if r = 0 then 1 else 0)) :=
  tendsto_kernel_div_zero_delta_atTop (by simp)
    (fun _ hr' ↦ tendsto_wendlandC2RBF_mul_atTop hr') hr

/-- Normalized discrete-delta limit for `wendlandC4RBF` (`φ 0 = 3`, `r ≥ 0`). -/
theorem tendsto_wendlandC4RBF_delta_atTop {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun ε : ℝ ↦ wendlandC4RBF (ε * r) / wendlandC4RBF 0) atTop
      (𝓝 (if r = 0 then 1 else 0)) :=
  tendsto_kernel_div_zero_delta_atTop (by simp)
    (fun _ hr' ↦ tendsto_wendlandC4RBF_mul_atTop hr') hr

/-- Normalized discrete-delta limit for `imqRBF` (`r ≥ 0`). -/
theorem tendsto_imqRBF_delta_atTop {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun ε : ℝ ↦ imqRBF (ε * r) / imqRBF 0) atTop
      (𝓝 (if r = 0 then 1 else 0)) :=
  tendsto_kernel_div_zero_delta_atTop (by simp)
    (fun _ hr' ↦ tendsto_imqRBF_mul_atTop hr') hr

/-- Smooth-region kernel convergence: when `φ` is continuous, `c > 0`, `C ≥ 0`, `t > 0`, and
`I h → 0` with `I h ≥ 0` on `𝓝[>] 0`, the adaptive kernel `φ (adaptiveShape ε c C t (I h) * r)`
converges to `φ ((ε / (1 + c)) * r)` as `h → 0⁺`. -/
theorem tendsto_kernel_adaptiveShape_smooth {φ : ℝ → ℝ} (hφ : Continuous φ)
    {I : ℝ → ℝ} {ε c C t m r : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (ht : 0 < t) (hm : 0 < m)
    (hI_nonneg : ∀ᶠ h in 𝓝[>] 0, 0 ≤ I h)
    (hI_bigO : I =O[𝓝[>] 0] fun h : ℝ ↦ h ^ m) :
    Tendsto (fun h : ℝ ↦ φ (adaptiveShape ε c C t (I h) * r)) (𝓝[>] 0)
      (𝓝 (φ ((ε / (1 + c)) * r))) := by
  have hmt : 0 < m * t := mul_pos hm ht
  have hadap_diff : (fun h ↦ adaptiveShape ε c C t (I h) - ε / (1 + c)) =O[𝓝[>] 0]
      fun h : ℝ ↦ h ^ (m * t) :=
    adaptiveShape_sub_smooth_limit_isBigO hc hC ht.le hI_nonneg hI_bigO
  have hpow0 : Tendsto (fun h : ℝ ↦ h ^ (m * t)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousWithinAt (fun h : ℝ ↦ h ^ (m * t)) (Set.Ioi 0) 0 :=
      (continuousAt_id.rpow_const (Or.inr hmt.le)).continuousWithinAt
    simpa [Real.zero_rpow hmt.ne'] using hcont.tendsto
  have hdiff0 : Tendsto (fun h ↦ adaptiveShape ε c C t (I h) - ε / (1 + c)) (𝓝[>] 0) (𝓝 0) :=
    hadap_diff.trans_tendsto hpow0
  have heps : Tendsto (fun h ↦ adaptiveShape ε c C t (I h)) (𝓝[>] 0) (𝓝 (ε / (1 + c))) := by
    have hadd := hdiff0.add (tendsto_const_nhds (x := ε / (1 + c)))
    simpa [sub_add_cancel, zero_add] using hadd
  exact (hφ.continuousAt (x := (ε / (1 + c)) * r)).tendsto.comp (heps.mul tendsto_const_nhds)

/-- Nodal concentration of `classicalShepardInterp` as `ε → ∞`: if `j ∈ s`, all other nodes
`i ∈ s` are distinct from `node j`, `φ 0 ≠ 0`, and `φ (ε * r) → 0` for every `r > 0`, then
`classicalShepardInterp s node y φ ε (node j) → y j` as `ε → ∞`. -/
theorem tendsto_classicalShepardInterp_node_of_tendsto_zero {ι E : Type*} [NormedAddCommGroup E]
    {s : Finset ι} {node : ι → E} {y : ι → ℝ} {φ : ℝ → ℝ} {j : ι} (hj : j ∈ s)
    (hinj : ∀ i ∈ s, i ≠ j → node i ≠ node j) (hφ0 : φ 0 ≠ 0)
    (hlim : ∀ r : ℝ, 0 < r → Tendsto (fun ε : ℝ ↦ φ (ε * r)) atTop (𝓝 0)) :
    Tendsto (fun ε : ℝ ↦ classicalShepardInterp s node y φ ε (node j)) atTop (𝓝 (y j)) := by
  classical
  have hterm : ∀ i ∈ s,
      Tendsto (fun ε : ℝ ↦ φ (ε * ‖node j - node i‖)) atTop
        (𝓝 (if i = j then φ 0 else 0)) := by
    intro i hi
    by_cases hij : i = j
    · subst hij
      simp only [sub_self, norm_zero, mul_zero, ↓reduceIte]
      exact tendsto_const_nhds
    · simp only [hij, ↓reduceIte]
      have hnorm : 0 < ‖node j - node i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hinj i hi hij).symm)
      exact hlim _ hnorm
  have hnum_lim :
      Tendsto (fun ε : ℝ ↦ ∑ i ∈ s, φ (ε * ‖node j - node i‖) * y i) atTop
        (𝓝 (φ 0 * y j)) := by
    have hsum :
        Tendsto (fun ε : ℝ ↦ ∑ i ∈ s, φ (ε * ‖node j - node i‖) * y i) atTop
          (𝓝 (∑ i ∈ s, (if i = j then φ 0 else 0) * y i)) :=
      tendsto_finsetSum s fun i hi ↦ (hterm i hi).mul tendsto_const_nhds
    have heq : (∑ i ∈ s, (if i = j then φ 0 else 0) * y i) = φ 0 * y j := by
      simp [ite_mul, zero_mul, Finset.sum_ite_eq', hj]
    exact heq ▸ hsum
  have hden_lim :
      Tendsto (fun ε : ℝ ↦ ∑ i ∈ s, φ (ε * ‖node j - node i‖)) atTop (𝓝 (φ 0)) := by
    have hsum :
        Tendsto (fun ε : ℝ ↦ ∑ i ∈ s, φ (ε * ‖node j - node i‖)) atTop
          (𝓝 (∑ i ∈ s, if i = j then φ 0 else 0)) :=
      tendsto_finsetSum s hterm
    have heq : (∑ i ∈ s, if i = j then φ 0 else 0) = φ 0 := by simp [hj]
    exact heq ▸ hsum
  have hdiv := hnum_lim.div hden_lim hφ0
  rw [mul_div_cancel_left₀ _ hφ0] at hdiv
  simpa only [classicalShepardInterp_def, shepardInterp_def, Pi.div_def] using hdiv

/-- Nodal concentration of `adaptiveShepardInterp` as baseline `ε → ∞`: if `φ` is nonnegative and
antitone on `[0, ∞)` with `0 < φ 0` and `φ (η * r) → 0` for `r > 0`, and `0 < c`, `0 ≤ C`,
`∀ i ∈ s, 0 ≤ I_val i`, then `adaptiveShepardInterp s node y φ (fun i ↦ adaptiveShape ε c C t
(I_val i)) (node j) → y j` as `ε → ∞`. -/
theorem tendsto_adaptiveShepardInterp_node_of_antitone {ι E : Type*} [NormedAddCommGroup E]
    {s : Finset ι} {node : ι → E} {y : ι → ℝ} {φ : ℝ → ℝ} {I_val : ι → ℝ} {c C t : ℝ} {j : ι}
    (hj : j ∈ s) (hinj : ∀ i ∈ s, i ≠ j → node i ≠ node j)
    (hφ0 : 0 < φ 0) (hφ_nn : ∀ r : ℝ, 0 ≤ r → 0 ≤ φ r) (hanti : AntitoneOn φ (Set.Ici 0))
    (hlim : ∀ r : ℝ, 0 < r → Tendsto (fun η : ℝ ↦ φ (η * r)) atTop (𝓝 0))
    (hc : 0 < c) (hC : 0 ≤ C) (hI : ∀ i ∈ s, 0 ≤ I_val i) :
    Tendsto
      (fun ε : ℝ ↦
        adaptiveShepardInterp s node y φ (fun i ↦ adaptiveShape ε c C t (I_val i)) (node j))
      atTop (𝓝 (y j)) := by
  classical
  have hc1 : 0 < 1 + c := by linarith
  have hterm : ∀ i ∈ s,
      Tendsto (fun ε : ℝ ↦ φ (adaptiveShape ε c C t (I_val i) * ‖node j - node i‖)) atTop
        (𝓝 (if i = j then φ 0 else 0)) := by
    intro i hi
    by_cases hij : i = j
    · subst hij
      simp only [sub_self, norm_zero, mul_zero, ↓reduceIte]
      exact tendsto_const_nhds
    · simp only [hij, ↓reduceIte]
      have hnorm : 0 < ‖node j - node i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hinj i hi hij).symm)
      have htop_scaled : Tendsto (fun ε : ℝ ↦ (ε / (1 + c)) * ‖node j - node i‖) atTop atTop :=
        (tendsto_id.atTop_div_const hc1).atTop_mul_const hnorm
      have htop_lim : Tendsto (fun ε : ℝ ↦ φ ((ε / (1 + c)) * ‖node j - node i‖)) atTop (𝓝 0) :=
        (hlim _ hnorm).comp (tendsto_id.atTop_div_const hc1)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop_lim ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with ε hε
        have heps_nn : 0 ≤ adaptiveShape ε c C t (I_val i) := by
          rw [adaptiveShape_def]
          exact div_nonneg hε (add_pos hc (decayWeight_pos C t (I_val i))).le
        exact hφ_nn _ (mul_nonneg heps_nn hnorm.le)
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with ε hε
        have h1 : 0 ≤ (ε / (1 + c)) * ‖node j - node i‖ :=
          mul_nonneg (div_nonneg hε hc1.le) hnorm.le
        have h2 : (ε / (1 + c)) * ‖node j - node i‖ ≤
            adaptiveShape ε c C t (I_val i) * ‖node j - node i‖ :=
          mul_le_mul_of_nonneg_right (le_adaptiveShape hε hc hC (hI i hi)) hnorm.le
        exact hanti h1 (h1.trans h2) h2
  have hnum_lim :
      Tendsto
        (fun ε : ℝ ↦
          ∑ i ∈ s, φ (adaptiveShape ε c C t (I_val i) * ‖node j - node i‖) * y i)
        atTop (𝓝 (φ 0 * y j)) := by
    have hsum :
        Tendsto
          (fun ε : ℝ ↦
            ∑ i ∈ s, φ (adaptiveShape ε c C t (I_val i) * ‖node j - node i‖) * y i)
          atTop (𝓝 (∑ i ∈ s, (if i = j then φ 0 else 0) * y i)) :=
      tendsto_finsetSum s fun i hi ↦ (hterm i hi).mul tendsto_const_nhds
    have heq : (∑ i ∈ s, (if i = j then φ 0 else 0) * y i) = φ 0 * y j := by
      simp [ite_mul, zero_mul, Finset.sum_ite_eq', hj]
    exact heq ▸ hsum
  have hden_lim :
      Tendsto
        (fun ε : ℝ ↦ ∑ i ∈ s, φ (adaptiveShape ε c C t (I_val i) * ‖node j - node i‖))
        atTop (𝓝 (φ 0)) := by
    have hsum :
        Tendsto
          (fun ε : ℝ ↦ ∑ i ∈ s, φ (adaptiveShape ε c C t (I_val i) * ‖node j - node i‖))
          atTop (𝓝 (∑ i ∈ s, if i = j then φ 0 else 0)) :=
      tendsto_finsetSum s hterm
    have heq : (∑ i ∈ s, if i = j then φ 0 else 0) = φ 0 := by simp [hj]
    exact heq ▸ hsum
  have hdiv := hnum_lim.div hden_lim hφ0.ne'
  rw [mul_div_cancel_left₀ _ hφ0.ne'] at hdiv
  simpa only [adaptiveShepardInterp_def, shepardInterp_def, Pi.div_def] using hdiv

/-! ### 2. Section 5 Benchmark Functions, Shape Parameters, and Regularity -/

/-- Smooth univariate test function `f(x) = 1 + sin (π * x)`. -/
noncomputable def smoothSin1D (x : ℝ) : ℝ :=
  1 + Real.sin (Real.pi * x)

/-- Definitional unfolding of `AdaptiveShepard.smoothSin1D`. -/
theorem smoothSin1D_def (x : ℝ) : smoothSin1D x = 1 + Real.sin (Real.pi * x) :=
  rfl

/-- `smoothSin1D` is `C^∞` on `ℝ`. -/
theorem contDiff_smoothSin1D : ContDiff ℝ ⊤ smoothSin1D :=
  contDiff_const.add (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

/-- Pointwise absolute interpolation error `e(z) = |f z - approx z|`. -/
def pointwiseError {E : Type*} (f approx : E → ℝ) (z : E) : ℝ :=
  |f z - approx z|

/-- Definitional unfolding of `AdaptiveShepard.pointwiseError`. -/
theorem pointwiseError_def {E : Type*} (f approx : E → ℝ) (z : E) :
    pointwiseError f approx z = |f z - approx z| :=
  rfl

/-- `pointwiseError` is always nonnegative. -/
@[simp]
theorem pointwiseError_nonneg {E : Type*} (f approx : E → ℝ) (z : E) :
    0 ≤ pointwiseError f approx z :=
  abs_nonneg _

/-- Baseline shape parameter `1 / h` for the Gaussian kernel. -/
noncomputable def baselineShapeGaussian (h : ℝ) : ℝ :=
  1 / h

/-- Definitional unfolding of `AdaptiveShepard.baselineShapeGaussian`. -/
theorem baselineShapeGaussian_def (h : ℝ) : baselineShapeGaussian h = 1 / h :=
  rfl

/-- Baseline shape parameter `0.3 / h` for the Wendland `C^2` and `C^4` kernels. -/
noncomputable def baselineShapeWendland (h : ℝ) : ℝ :=
  (3 / 10 : ℝ) / h

/-- Definitional unfolding of `AdaptiveShepard.baselineShapeWendland`. -/
theorem baselineShapeWendland_def (h : ℝ) : baselineShapeWendland h = (3 / 10 : ℝ) / h :=
  rfl

/-- Baseline shape parameter `2 / h` for the Matérn `C^2` kernel. -/
noncomputable def baselineShapeMaternC2 (h : ℝ) : ℝ :=
  2 / h

/-- Definitional unfolding of `AdaptiveShepard.baselineShapeMaternC2`. -/
theorem baselineShapeMaternC2_def (h : ℝ) : baselineShapeMaternC2 h = 2 / h :=
  rfl

/-- Baseline shape parameter `3 / h` for the Matérn `C^4` kernel. -/
noncomputable def baselineShapeMaternC4 (h : ℝ) : ℝ :=
  3 / h

/-- Definitional unfolding of `AdaptiveShepard.baselineShapeMaternC4`. -/
theorem baselineShapeMaternC4_def (h : ℝ) : baselineShapeMaternC4 h = 3 / h :=
  rfl

/-- Adaptive shape parameter specialized to `c = 10 ^ (-16 : ℝ)`, `C = 1`, `t = 1`. -/
noncomputable def sec5AdaptiveShape (ε I_val : ℝ) : ℝ :=
  adaptiveShape ε (10 ^ (-16 : ℝ)) 1 1 I_val

/-- Definitional unfolding of `AdaptiveShepard.sec5AdaptiveShape`. -/
theorem sec5AdaptiveShape_def (ε I_val : ℝ) :
    sec5AdaptiveShape ε I_val = adaptiveShape ε (10 ^ (-16 : ℝ)) 1 1 I_val :=
  rfl

/-- Piecewise-smooth univariate test function: `sin (π * x)` on `x ≤ 2 / 3`, and
`1 - sin (π * x)` on `x > 2 / 3`. -/
noncomputable def jumpSin1D (x : ℝ) : ℝ :=
  if x ≤ 2 / 3 then Real.sin (Real.pi * x) else 1 - Real.sin (Real.pi * x)

/-- Definitional unfolding of `AdaptiveShepard.jumpSin1D`. -/
theorem jumpSin1D_def (x : ℝ) :
    jumpSin1D x = if x ≤ 2 / 3 then Real.sin (Real.pi * x) else 1 - Real.sin (Real.pi * x) :=
  rfl

/-- On `(-∞, 2 / 3)`, `jumpSin1D` is `C^∞`. -/
theorem contDiffOn_jumpSin1D_left : ContDiffOn ℝ ⊤ jumpSin1D (Set.Iio (2 / 3)) := by
  have h1 : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ Real.sin (Real.pi * x)) (Set.Iio (2 / 3)) :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contDiffOn
  exact h1.congr fun x hx ↦ by simp [jumpSin1D_def, (Set.mem_Iio.mp hx).le]

/-- On `(2 / 3, ∞)`, `jumpSin1D` is `C^∞`. -/
theorem contDiffOn_jumpSin1D_right : ContDiffOn ℝ ⊤ jumpSin1D (Set.Ioi (2 / 3)) := by
  have h1 : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ 1 - Real.sin (Real.pi * x)) (Set.Ioi (2 / 3)) :=
    (contDiff_const.sub (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).contDiffOn
  exact h1.congr fun x hx ↦ by simp [jumpSin1D_def, (Set.mem_Ioi.mp hx).not_ge]

/-- Exact jump magnitude of `jumpSin1D` across `x = 2 / 3`:
`|jumpSin1D (2 / 3) - (1 - Real.sin (Real.pi * (2 / 3)))| = Real.sqrt 3 - 1`. -/
theorem jumpSin1D_jump_at_two_thirds :
    |jumpSin1D (2 / 3) - (1 - Real.sin (Real.pi * (2 / 3)))| = Real.sqrt 3 - 1 := by
  have hsin : Real.sin (Real.pi * (2 / 3)) = Real.sqrt 3 / 2 := by
    rw [show Real.pi * (2 / 3) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [jumpSin1D_def]
  simp only [le_refl, ↓reduceIte, hsin]
  have hpos : (0 : ℝ) ≤ Real.sqrt 3 - 1 := by
    have h1 : (1 : ℝ) < Real.sqrt 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    linarith
  calc
    |Real.sqrt 3 / 2 - (1 - Real.sqrt 3 / 2)| = |Real.sqrt 3 - 1| := by ring_nf
    _ = Real.sqrt 3 - 1 := abs_of_nonneg hpos

/-- Bivariate Franke benchmark function on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def franke2D (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (3 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ) * ((9 * p 0 - 2) ^ 2 + (9 * p 1 - 2) ^ 2)) +
    (3 / 4 : ℝ) * Real.exp (-(1 / 49 : ℝ) * (9 * p 0 + 1) ^ 2 - (1 / 10 : ℝ) * (9 * p 1 + 1)) +
    (1 / 2 : ℝ) * Real.exp (-(1 / 4 : ℝ) * ((9 * p 0 - 7) ^ 2 + (9 * p 1 - 3) ^ 2)) -
    (1 / 5 : ℝ) * Real.exp (-((9 * p 0 - 4) ^ 2) - (9 * p 1 - 7) ^ 2)

/-- Definitional unfolding of `AdaptiveShepard.franke2D`. -/
theorem franke2D_def (p : EuclideanSpace ℝ (Fin 2)) :
    franke2D p =
      (3 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ) * ((9 * p 0 - 2) ^ 2 + (9 * p 1 - 2) ^ 2)) +
        (3 / 4 : ℝ) * Real.exp (-(1 / 49 : ℝ) * (9 * p 0 + 1) ^ 2 - (1 / 10 : ℝ) * (9 * p 1 + 1)) +
        (1 / 2 : ℝ) * Real.exp (-(1 / 4 : ℝ) * ((9 * p 0 - 7) ^ 2 + (9 * p 1 - 3) ^ 2)) -
        (1 / 5 : ℝ) * Real.exp (-((9 * p 0 - 4) ^ 2) - (9 * p 1 - 7) ^ 2) :=
  rfl

/-- `franke2D` is `C^∞` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_franke2D : ContDiff ℝ ⊤ franke2D := by
  have hx0 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hx1 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  unfold franke2D
  refine (((ContDiff.mul contDiff_const (ContDiff.exp ?_)).add
    (ContDiff.mul contDiff_const (ContDiff.exp ?_))).add
    (ContDiff.mul contDiff_const (ContDiff.exp ?_))).sub
    (ContDiff.mul contDiff_const (ContDiff.exp ?_))
  · exact contDiff_const.mul
      (((contDiff_const.mul hx0).sub contDiff_const).pow 2 |>.add
        (((contDiff_const.mul hx1).sub contDiff_const).pow 2))
  · exact (contDiff_const.mul (((contDiff_const.mul hx0).add contDiff_const).pow 2)).sub
      (contDiff_const.mul ((contDiff_const.mul hx1).add contDiff_const))
  · exact contDiff_const.mul
      (((contDiff_const.mul hx0).sub contDiff_const).pow 2 |>.add
        (((contDiff_const.mul hx1).sub contDiff_const).pow 2))
  · exact ((((contDiff_const.mul hx0).sub contDiff_const).pow 2).neg).sub
      (((contDiff_const.mul hx1).sub contDiff_const).pow 2)

/-- Piecewise-smooth bivariate test function on `EuclideanSpace ℝ (Fin 2)`:
`2 + franke2D p` outside the open disk `x² + y² < 0.3²`, and `-1 + franke2D p` inside. -/
noncomputable def frankeJump2D (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 ≤ p 0 ^ 2 + p 1 ^ 2 - (3 / 10 : ℝ) ^ 2 then 2 + franke2D p else -1 + franke2D p

/-- Definitional unfolding of `AdaptiveShepard.frankeJump2D`. -/
theorem frankeJump2D_def (p : EuclideanSpace ℝ (Fin 2)) :
    frankeJump2D p =
      if 0 ≤ p 0 ^ 2 + p 1 ^ 2 - (3 / 10 : ℝ) ^ 2 then 2 + franke2D p else -1 + franke2D p :=
  rfl

/-- Outside the closed disk `{p | p 0 ^ 2 + p 1 ^ 2 ≤ (3 / 10) ^ 2}`, `frankeJump2D` is `C^∞`. -/
theorem contDiffOn_frankeJump2D_outer :
    ContDiffOn ℝ ⊤ frankeJump2D
      {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0 ^ 2 + p 1 ^ 2 - (3 / 10 : ℝ) ^ 2} :=
  ((contDiff_const (c := (2 : ℝ))).add contDiff_franke2D).contDiffOn.congr fun _ hp ↦ by
    simp [frankeJump2D_def, (Set.mem_ofPred_eq.mp hp).le]

/-- Inside the open disk `{p | p 0 ^ 2 + p 1 ^ 2 < (3 / 10) ^ 2}`, `frankeJump2D` is `C^∞`. -/
theorem contDiffOn_frankeJump2D_inner :
    ContDiffOn ℝ ⊤ frankeJump2D
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ^ 2 + p 1 ^ 2 - (3 / 10) ^ 2 < 0} :=
  ((contDiff_const (c := (-1 : ℝ))).add contDiff_franke2D).contDiffOn.congr fun _ hp ↦ by
    simp [frankeJump2D_def, (Set.mem_ofPred_eq.mp hp).not_ge]

/-- Exact jump magnitude of `frankeJump2D` across the circle `x² + y² = 0.3²`. -/
theorem frankeJump2D_jump_eq (p : EuclideanSpace ℝ (Fin 2)) :
    |(2 + franke2D p) - (-1 + franke2D p)| = 3 := by
  norm_num

/-! ### 3. End-to-End Integration and Joint Intended-Domain Witnesses -/

/-- End-to-end adaptive Shepard error theorem chaining `scatteredIndicator` and stencil-partition
lower bounds (`scatteredIndicator_ge_of_partition`) with `adaptiveShape`, `ExpDecayBound`, and
`adaptiveShepard_error_le_of_continuous_sep`. -/
theorem adaptiveShepard_error_le_of_stencil_indicators {ι E : Type*} {k : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq ι]
    {Iplus Iminus : Finset ι} (hdisj : Disjoint Iplus Iminus)
    {node : ι → E} {u : E → ℝ} {φ : ℝ → ℝ}
    {stencil : ι → Fin (k + 2) → E} {w : ι → Fin (k + 2) → ℝ}
    {x : E} {fPlusVal : ℝ} {F : E → ℝ} (hF : Continuous F)
    {R C₁ C₂ p ε c C t κ M_jump δ δ_smooth : ℝ}
    {j_star : ι} (hj_star : j_star ∈ Iplus)
    (hj_dist : ‖x - node j_star‖ = localPlusDist Iplus node x)
    (hφ : ExpDecayBound φ C₁ C₂ p) (hφ_nonneg : ∀ r, 0 ≤ r → 0 ≤ φ r)
    (hc : 0 < c) (hcκ : c < κ⁻¹) (hε : 0 < ε) (hC : 0 ≤ C) (ht : 0 ≤ t) (hR : 0 ≤ R)
    (hFx : 0 ≤ F x) (hFminus : ∀ i ∈ Iminus, F (node i) < 0)
    (A_part : ι → Finset (Fin (k + 2))) {cPos cNeg η_osc : ι → ℝ}
    (hw0 : ∀ i ∈ nearWrongNodes Iminus node {z | F z = 0} R, ∑ j : Fin (k + 2), w i j = 0)
    (hpart_pos : ∀ i ∈ nearWrongNodes Iminus node {z | F z = 0} R,
      ∀ j ∈ A_part i, |u (stencil i j) - cPos i| ≤ η_osc i)
    (hpart_neg : ∀ i ∈ nearWrongNodes Iminus node {z | F z = 0} R,
      ∀ j ∉ A_part i, |u (stencil i j) - cNeg i| ≤ η_osc i)
    (hpart_gap : ∀ i ∈ nearWrongNodes Iminus node {z | F z = 0} R,
      (∑ j : Fin (k + 2), |w i j|) * η_osc i ≤ |∑ j ∈ A_part i, w i j| * |cPos i - cNeg i|)
    (hpart_trig : ∀ i ∈ nearWrongNodes Iminus node {z | F z = 0} R,
      Real.log (1 / (κ⁻¹ - c)) ≤
        (C * ((localFillScale (stencil i) ^ 2 *
          (|∑ j ∈ A_part i, w i j| * |cPos i - cNeg i| -
            (∑ j : Fin (k + 2), |w i j|) * η_osc i)) ^ 2)) ^ t)
    (hM : 0 ≤ M_jump) (hjump : ∀ i ∈ Iminus, |u (node i) - fPlusVal| ≤ M_jump)
    (hφ_den_pos :
      0 < φ (adaptiveShape ε c C t (scatteredIndicator (stencil j_star) (w j_star) u) *
        localPlusDist Iplus node x))
    (hRδ :
      farErrorFloor M_jump
          (farFloorWeight (farWrongNodes Iminus node {z | F z = 0} R) C₁ C₂ p ε c R)
          (φ (adaptiveShape ε c C t (scatteredIndicator (stencil j_star) (w j_star) u) *
            localPlusDist Iplus node x)) + δ_smooth < δ)
    (hsmooth :
      |∑ i ∈ Iplus,
            φ (adaptiveShape ε c C t (scatteredIndicator (stencil i) (w i) u) * ‖x - node i‖) *
              (u (node i) - fPlusVal)| /
          (sideWeightSum Iplus node φ
              (fun i ↦ adaptiveShape ε c C t (scatteredIndicator (stencil i) (w i) u)) x +
            sideWeightSum Iminus node φ
              (fun i ↦ adaptiveShape ε c C t (scatteredIndicator (stencil i) (w i) u)) x) ≤
        δ_smooth)
    (hdist_ge :
      smearingThreshold (nearBoundCoeff (nearWrongNodes Iminus node {z | F z = 0} R) C₁)
          M_jump (δ - δ_smooth)
          (φ (adaptiveShape ε c C t (scatteredIndicator (stencil j_star) (w j_star) u) *
            localPlusDist Iplus node x))
          (farFloorWeight (farWrongNodes Iminus node {z | F z = 0} R) C₁ C₂ p ε c R)
          C₂ p (κ * ε) ≤
        interfaceDist {z | F z = 0} x) :
    pointwiseError
      (fun _ ↦ fPlusVal)
      (adaptiveShepardInterp (Iplus ∪ Iminus) node (u ∘ node) φ
        (fun i ↦ adaptiveShape ε c C t (scatteredIndicator (stencil i) (w i) u))) x ≤ δ := by
  let I_val : ι → ℝ := fun i ↦ scatteredIndicator (stencil i) (w i) u
  have hI_nn : ∀ i ∈ Iminus, 0 ≤ I_val i := fun i _ ↦ scatteredIndicator_nonneg _ _ _
  have htrig : ∀ i ∈ nearWrongNodes Iminus node {z | F z = 0} R,
      Real.log (1 / (κ⁻¹ - c)) ≤ (C * I_val i) ^ t := by
    intro i hi
    have hlb := scatteredIndicator_ge_of_partition (A_part i) (hw0 i hi) (hpart_pos i hi)
      (hpart_neg i hi) (hpart_gap i hi)
    have hnonneg : 0 ≤ C * ((localFillScale (stencil i) ^ 2 *
        (|∑ j ∈ A_part i, w i j| * |cPos i - cNeg i| -
          (∑ j : Fin (k + 2), |w i j|) * η_osc i)) ^ 2) :=
      mul_nonneg hC (sq_nonneg _)
    exact (hpart_trig i hi).trans
      (Real.rpow_le_rpow hnonneg (mul_le_mul_of_nonneg_left hlb hC) ht)
  rw [pointwiseError_def, abs_sub_comm]
  exact adaptiveShepard_error_le_of_continuous_sep hdisj hF hj_star hj_dist hφ hφ_nonneg hc hcκ
    hε hC hR hFx hFminus hI_nn htrig hM hjump hφ_den_pos hRδ hsmooth hdist_ge

end AdaptiveShepard

end Papers.arxiv_2606_20332

end
