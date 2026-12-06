module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nihan Aliyev, Shahin Mamedov, "Solution of
   the boundary problem for the axial-vector field in the hard-wall AdS/QCD model",
   arXiv:2605.03070 (v1), https://arxiv.org/abs/2605.03070v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03070.ConjugateAndRelations
public import Papers.arxiv_2605_03070.VolterraIteration

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Axial-Vector Bulk-to-Boundary Propagator: Existence, Uniqueness, and Fredholm Alternative

Formalization of Section 10 of Nihan Aliyev and Shahin Mamedov, "Solution of the boundary problem
for the axial-vector field in the hard-wall AdS/QCD model" (`arXiv:2605.03070v1`), establishing the
boundary values and first and second derivatives of the Fredholm kernel `fredholmKernelK`, the
ordinary differential equation satisfied by `fredholmKernelK` on `(0, z₀)`, the repaired Fredholm
constant `fredholmConstantC` and axial-vector propagator `axialPropagatorSolution`, and the main
existence, uniqueness, and Fredholm-alternative characterization for both `IsAxialRescaledBVP`
and `IsAxialOriginalBVP` under standard Lean axioms.

## Main declarations

- Boundary values, regularity, and differential equation for `fredholmKernelK`:
  - `Papers.arxiv_2605_03070.fredholmKernelK_at_zero`
  - `Papers.arxiv_2605_03070.hasDerivAt_fredholmKernelK`
  - `Papers.arxiv_2605_03070.hasDerivAt_fredholmKernelK_at_z₀`
  - `Papers.arxiv_2605_03070.deriv_fredholmKernelK_at_z₀`
  - `Papers.arxiv_2605_03070.derivWithin_fredholmKernelK_at_z₀`
  - `Papers.arxiv_2605_03070.hasDerivWithinAt_fredholmKernelK_zero`
  - `Papers.arxiv_2605_03070.derivWithin_fredholmKernelK_zero`
  - `Papers.arxiv_2605_03070.continuousOn_derivWithin_fredholmKernelK`
  - `Papers.arxiv_2605_03070.ode_fredholmKernelK`
- Fredholm denominator, constant `C`, and axial-vector propagator solution:
  - `Papers.arxiv_2605_03070.fredholmDenominator`,
    `Papers.arxiv_2605_03070.fredholmDenominator_def`,
    `Papers.arxiv_2605_03070.fredholmDenominator_apply`,
    `Papers.arxiv_2605_03070.fredholmDenominator_eq_two_mul_K_zero`,
    `Papers.arxiv_2605_03070.fredholmDenominator_ne_zero_iff`
  - `Papers.arxiv_2605_03070.fredholmConstantC`,
    `Papers.arxiv_2605_03070.fredholmConstantC_def`,
    `Papers.arxiv_2605_03070.fredholmConstantC_apply`
  - `Papers.arxiv_2605_03070.axialPropagatorSolution`,
    `Papers.arxiv_2605_03070.axialPropagatorSolution_def`,
    `Papers.arxiv_2605_03070.axialPropagatorSolution_apply`,
    `Papers.arxiv_2605_03070.axialPropagatorSolution_zero`,
    `Papers.arxiv_2605_03070.integral_axialPotential_mul_axialPropagatorSolution`
- Main existence, uniqueness, and Fredholm-alternative theorems:
  - `Papers.arxiv_2605_03070.isAxialRescaledBVP_axialPropagatorSolution`
  - `Papers.arxiv_2605_03070.eqOn_axialPropagatorSolution_of_isAxialRescaledBVP`
  - `Papers.arxiv_2605_03070.existsUnique_isAxialRescaledBVP_of_fredholmNonzero`
  - `Papers.arxiv_2605_03070.existsUnique_isAxialRescaledBVP_unconditional`
  - `Papers.arxiv_2605_03070.exists_isAxialRescaledBVP_iff`
  - `Papers.arxiv_2605_03070.isAxialOriginalBVP_axialPropagatorSolution`
  - `Papers.arxiv_2605_03070.eqOn_axialPropagatorSolution_of_isAxialOriginalBVP`
  - `Papers.arxiv_2605_03070.existsUnique_isAxialOriginalBVP_of_fredholmNonzero`
  - `Papers.arxiv_2605_03070.exists_isAxialOriginalBVP_iff`

## Source correspondence

In `main.tex` (`arXiv:2605.03070v1`):
- Section 10 (Eqs. (59)–(66)): `fredholmKernelK_at_zero`, `fredholmDenominator`,
  `fredholmConstantC`, `axialPropagatorSolution`, `axialPropagatorSolution_zero`,
  `integral_axialPotential_mul_axialPropagatorSolution`.
- Section 10 (Theorem, line 517): `isAxialRescaledBVP_axialPropagatorSolution`,
  `eqOn_axialPropagatorSolution_of_isAxialRescaledBVP`,
  `existsUnique_isAxialRescaledBVP_of_fredholmNonzero`,
  `existsUnique_isAxialRescaledBVP_unconditional`, `exists_isAxialRescaledBVP_iff`,
  `isAxialOriginalBVP_axialPropagatorSolution`,
  `eqOn_axialPropagatorSolution_of_isAxialOriginalBVP`,
  `existsUnique_isAxialOriginalBVP_of_fredholmNonzero`, `exists_isAxialOriginalBVP_iff`.

## Formalization Notes

- In `arXiv:2605.03070v1`, omitting the lower-endpoint contribution `2 A(0) B(0, 0) = 1` in the
  first main relation drops a factor of `2` in the constant term of the Volterra–Fredholm equation,
  leading to `C = (∫_0^{z₀} f(ξ) K(ξ) dξ) / (2 + ∫_0^{z₀} f(ξ) K(ξ) dξ)` in Eq. (65) and
  `A(t) = K(t) / (2 + ∫_0^{z₀} f(ξ) K(ξ) dξ)` in Eq. (66) (which evaluates to `1 / 2` at `t = 0`).
  Restoring the factor of `2` gives
  `fredholmConstantC = (2 * ∫_0^{z₀} f(ξ) K(ξ) dξ) / (2 + ∫_0^{z₀} f(ξ) K(ξ) dξ)` and
  `axialPropagatorSolution t = 2 * K(t) / (2 + ∫_0^{z₀} f(ξ) K(ξ) dξ)`, which satisfies `A(0) = 1`
  and solves the boundary-value problem uniquely whenever `1 + (1 / 2) ∫_0^{z₀} f(ξ) K(ξ) dξ ≠ 0`.
-/

public section

namespace Papers.arxiv_2605_03070

open Filter MeasureTheory Set
open scoped Nat Topology

/-! ### 1. Derivatives and Boundary Values of `fredholmKernelK` -/

/-- Exact evaluation of `fredholmKernelK` at `t = 0`:
$K(0) = 1 + \frac{1}{2} \int_0^{z_0} f(\xi) K(\xi)\,d\xi$. -/
theorem fredholmKernelK_at_zero {q g₅ m_q σ a z₀ : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀) :
    fredholmKernelK q g₅ m_q σ a z₀ 0 =
      1 + (1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..z₀,
        axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a z₀ ξ := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (2 * z₀) := ⟨le_rfl, by linarith⟩
  rw [fredholmKernelK_integral_eq hq ha hz₀ h0]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun z _ ↦ ?_
  by_cases hz : z = 0
  · subst hz
    simp
  · field_simp
    ring

private lemma integral_hasDerivAt_left_of_continuousOn {g : ℝ → ℝ} {a b t z₀ : ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) (ht : t ∈ Set.Ioo a b) (hz₀ : z₀ ∈ Set.Icc a b) :
    HasDerivAt (fun τ ↦ ∫ z in τ..z₀, g z) (-g t) t :=
  intervalIntegral.integral_hasDerivAt_left
    ((hg.mono (Set.uIcc_subset_Icc (Set.Ioo_subset_Icc_self ht) hz₀)).intervalIntegrable)
    ((hg.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
    ((hg.mono Set.Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds ht))

/-- First derivative of `fredholmKernelK q g₅ m_q σ a z₀` on `(0, 2 * z₀)`:
$K'(t) = -t \int_t^{z_0} \frac{R(z) K(z)}{z}\,dz$, where $R(z)$ is `axialReducedFactor`. -/
theorem hasDerivAt_fredholmKernelK {q g₅ m_q σ a z₀ : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀) {t : ℝ} (ht : t ∈ Set.Ioo 0 (2 * z₀)) :
    HasDerivAt (fredholmKernelK q g₅ m_q σ a z₀)
      (-t * ∫ z in t..z₀,
        axialReducedFactor q g₅ m_q σ a z * fredholmKernelK q g₅ m_q σ a z₀ z / z) t := by
  let K : ℝ → ℝ := fredholmKernelK q g₅ m_q σ a z₀
  let a_lo : ℝ := min t z₀ / 2
  let b_hi : ℝ := (t + 2 * z₀) / 2
  have ha_pos : 0 < a_lo := div_pos (lt_min ht.1 hz₀) two_pos
  have ha_lt_t : a_lo < t := (half_lt_self (lt_min ht.1 hz₀)).trans_le (min_le_left t z₀)
  have ha_lt_z₀ : a_lo < z₀ := (half_lt_self (lt_min ht.1 hz₀)).trans_le (min_le_right t z₀)
  have ht_lt_b : t < b_hi := by
    dsimp [b_hi]
    linarith [ht.2]
  have hz₀_lt_b : z₀ < b_hi := by
    dsimp [b_hi]
    linarith [ht.1]
  have hb_lt_2z₀ : b_hi < 2 * z₀ := by
    dsimp [b_hi]
    linarith [ht.2]
  have hSub : Set.Icc a_lo b_hi ⊆ Set.Icc 0 (2 * z₀) :=
    fun z hz ↦ ⟨ha_pos.le.trans hz.1, hz.2.trans hb_lt_2z₀.le⟩
  have hz₀_mem : z₀ ∈ Set.Icc a_lo b_hi := ⟨ha_lt_z₀.le, hz₀_lt_b.le⟩
  have hK_cont : ContinuousOn K (Set.Icc a_lo b_hi) :=
    (continuousOn_fredholmKernelK hq ha hz₀).mono hSub
  let g₁ : ℝ → ℝ := fun z ↦ axialPotential q g₅ m_q σ a z * K z
  let g₂ : ℝ → ℝ := fun z ↦ axialReducedFactor q g₅ m_q σ a z * K z / z
  have hg₁_cont : ContinuousOn g₁ (Set.Icc a_lo b_hi) :=
    (continuous_axialPotential q g₅ m_q σ a).continuousOn.mul hK_cont
  have hg₂_cont : ContinuousOn g₂ (Set.Icc a_lo b_hi) :=
    ((continuous_axialReducedFactor q g₅ m_q σ a).continuousOn.mul hK_cont).div
      continuousOn_id fun z hz ↦ (ha_pos.trans_le hz.1).ne'
  have hFormula : ∀ τ ∈ Set.Icc a_lo b_hi,
      K τ = 1 + (1 / 2 : ℝ) * (∫ z in τ..z₀, g₁ z) - (τ ^ 2 / 2) * (∫ z in τ..z₀, g₂ z) := by
    intro τ hτ
    have hτ_sub : Set.uIcc τ z₀ ⊆ Set.Icc a_lo b_hi := Set.uIcc_subset_Icc hτ hz₀_mem
    have hi₁ : IntervalIntegrable g₁ volume τ z₀ := (hg₁_cont.mono hτ_sub).intervalIntegrable
    have hi₂ : IntervalIntegrable g₂ volume τ z₀ := (hg₂_cont.mono hτ_sub).intervalIntegrable
    have hK_eq :=
      fredholmKernelK_integral_eq (g₅ := g₅) (m_q := m_q) (σ := σ) hq ha hz₀ (hSub hτ)
    change K τ = _ at hK_eq
    rw [hK_eq]
    have hcongr :
        (∫ z in τ..z₀, axialPotential q g₅ m_q σ a z * ((z ^ 2 - τ ^ 2) / (2 * z ^ 2)) * K z) =
          ∫ z in τ..z₀, ((1 / 2 : ℝ) * g₁ z - (τ ^ 2 / 2) * g₂ z) := by
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      have hz_ne : z ≠ 0 := (ha_pos.trans_le (hτ_sub hz).1).ne'
      simp only [g₁, g₂, axialPotential_apply]
      field_simp
    rw [hcongr, intervalIntegral.integral_sub (hi₁.const_mul _) (hi₂.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  have hd₁ : HasDerivAt (fun τ ↦ ∫ z in τ..z₀, g₁ z) (-g₁ t) t :=
    integral_hasDerivAt_left_of_continuousOn hg₁_cont ⟨ha_lt_t, ht_lt_b⟩ hz₀_mem
  have hd₂ : HasDerivAt (fun τ ↦ ∫ z in τ..z₀, g₂ z) (-g₂ t) t :=
    integral_hasDerivAt_left_of_continuousOn hg₂_cont ⟨ha_lt_t, ht_lt_b⟩ hz₀_mem
  have hsq : HasDerivAt (fun τ : ℝ ↦ τ ^ 2 / 2) t t := by
    simpa using (hasDerivAt_pow 2 t).div_const 2
  have hRHS :
      HasDerivAt
        (fun τ ↦ 1 + (1 / 2 : ℝ) * (∫ z in τ..z₀, g₁ z) - (τ ^ 2 / 2) * (∫ z in τ..z₀, g₂ z))
        (-t * ∫ z in t..z₀, g₂ z) t := by
    refine (((hd₁.const_mul (1 / 2 : ℝ)).const_add 1).sub (hsq.mul hd₂)).congr_deriv ?_
    have ht_ne : t ≠ 0 := ht.1.ne'
    simp only [g₁, g₂, axialPotential_apply]
    field_simp
    ring
  exact hRHS.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Icc_mem_nhds ha_lt_t ht_lt_b) hFormula)

/-- Differentiability of `fredholmKernelK` at the infrared boundary `t = z₀` with derivative `0`. -/
theorem hasDerivAt_fredholmKernelK_at_z₀ {q g₅ m_q σ a z₀ : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀) :
    HasDerivAt (fredholmKernelK q g₅ m_q σ a z₀) 0 z₀ := by
  have hz₀_mem : z₀ ∈ Set.Ioo 0 (2 * z₀) := ⟨hz₀, by linarith⟩
  simpa using hasDerivAt_fredholmKernelK (g₅ := g₅) (m_q := m_q) (σ := σ) hq ha hz₀ hz₀_mem

/-- Vanishing of `deriv (fredholmKernelK q g₅ m_q σ a z₀)` at `t = z₀`. -/
theorem deriv_fredholmKernelK_at_z₀ {q g₅ m_q σ a z₀ : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀) :
    deriv (fredholmKernelK q g₅ m_q σ a z₀) z₀ = 0 :=
  (hasDerivAt_fredholmKernelK_at_z₀ hq ha hz₀).deriv

/-- Vanishing of `derivWithin (fredholmKernelK q g₅ m_q σ a z₀) (Set.Icc 0 z₀)` at `t = z₀`. -/
theorem derivWithin_fredholmKernelK_at_z₀ {q g₅ m_q σ a z₀ : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀) :
    derivWithin (fredholmKernelK q g₅ m_q σ a z₀) (Set.Icc 0 z₀) z₀ = 0 :=
  (hasDerivAt_fredholmKernelK_at_z₀ hq ha hz₀).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hz₀ z₀ ⟨hz₀.le, le_rfl⟩)

private noncomputable def kernelDerivFormula (q g₅ m_q σ a z₀ t : ℝ) : ℝ :=
  -t * ∫ z in t..z₀,
    axialReducedFactor q g₅ m_q σ a z * fredholmKernelK q g₅ m_q σ a z₀ z / z

private lemma tendsto_kernelDerivFormula_zero {q g₅ m_q σ a z₀ : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀) :
    Tendsto (kernelDerivFormula q g₅ m_q σ a z₀) (𝓝[>] 0) (𝓝 0) := by
  let K : ℝ → ℝ := fredholmKernelK q g₅ m_q σ a z₀
  have hK_cont : ContinuousOn K (Set.Icc 0 z₀) :=
    (continuousOn_fredholmKernelK hq ha hz₀).mono (Set.Icc_subset_Icc_right (by linarith))
  have hh_cont : ContinuousOn (fun z ↦ axialReducedFactor q g₅ m_q σ a z * K z) (Set.Icc 0 z₀) :=
    (continuous_axialReducedFactor q g₅ m_q σ a).continuousOn.mul hK_cont
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hh_cont
  set M : ℝ := max M₀ 0
  have hM : ∀ z ∈ Set.Icc 0 z₀, ‖axialReducedFactor q g₅ m_q σ a z * K z‖ ≤ M :=
    fun z hz ↦ (hM₀ z hz).trans (le_max_left _ _)
  let U : ℝ → ℝ := fun t ↦ (M * Real.log z₀) * t - M * (t * Real.log t)
  have hBound_Ioo : ∀ t ∈ Set.Ioo 0 z₀, ‖kernelDerivFormula q g₅ m_q σ a z₀ t‖ ≤ U t := by
    intro t ht
    have hSub : Set.Icc t z₀ ⊆ Set.Icc 0 z₀ := Set.Icc_subset_Icc ht.1.le le_rfl
    have hf_cont :
        ContinuousOn (fun z ↦ axialReducedFactor q g₅ m_q σ a z * K z / z) (Set.Icc t z₀) :=
      (hh_cont.mono hSub).div continuousOn_id fun z hz ↦ (ht.1.trans_le hz.1).ne'
    have hg_cont : ContinuousOn (fun z : ℝ ↦ M * z⁻¹) (Set.Icc t z₀) :=
      continuousOn_const.mul (continuousOn_id.inv₀ fun z hz ↦ (ht.1.trans_le hz.1).ne')
    have hMono :
        (∫ z in t..z₀, ‖axialReducedFactor q g₅ m_q σ a z * K z / z‖) ≤ ∫ z in t..z₀, M * z⁻¹ := by
      refine intervalIntegral.integral_mono_on ht.2.le
        (hf_cont.norm.intervalIntegrable_of_Icc (μ := volume) ht.2.le)
        (hg_cont.intervalIntegrable_of_Icc (μ := volume) ht.2.le) fun z hz ↦ ?_
      have hz_pos : 0 < z := ht.1.trans_le hz.1
      rw [div_eq_mul_inv, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le)]
      exact mul_le_mul_of_nonneg_right (hM z (hSub hz)) (inv_nonneg.mpr hz_pos.le)
    have hInt_inv : ∫ z in t..z₀, M * z⁻¹ = M * Real.log (z₀ / t) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ht.1 hz₀]
    have hInt_norm :
        ‖∫ z in t..z₀, axialReducedFactor q g₅ m_q σ a z * K z / z‖ ≤ M * Real.log (z₀ / t) :=
      (intervalIntegral.norm_integral_le_integral_norm ht.2.le).trans (hMono.trans_eq hInt_inv)
    have hlog_eq : t * (M * Real.log (z₀ / t)) = U t := by
      simp only [U]
      rw [Real.log_div hz₀.ne' ht.1.ne']
      ring
    rw [kernelDerivFormula, norm_mul, norm_neg, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_mul_of_nonneg_left hInt_norm ht.1.le).trans_eq hlog_eq
  have hU_cont : Continuous U :=
    (continuous_const.mul continuous_id).sub (continuous_const.mul Real.continuous_mul_log)
  have hU_zero : U 0 = 0 := by simp [U]
  have hU_tendsto : Tendsto U (𝓝[>] 0) (𝓝 0) := by
    simpa [hU_zero] using (hU_cont.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  have hEv : ∀ᶠ t in 𝓝[>] 0, ‖kernelDerivFormula q g₅ m_q σ a z₀ t‖ ≤ U t :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT hz₀) hBound_Ioo
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hEv hU_tendsto)

/-- One-sided differentiability of `fredholmKernelK` within `[0, z₀]` at `t = 0` with derivative
`0`. -/
theorem hasDerivWithinAt_fredholmKernelK_zero {q g₅ m_q σ a z₀ : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀) :
    HasDerivWithinAt (fredholmKernelK q g₅ m_q σ a z₀) 0 (Set.Icc 0 z₀) 0 := by
  let K : ℝ → ℝ := fredholmKernelK q g₅ m_q σ a z₀
  have hK_cont : ContinuousOn K (Set.Icc 0 z₀) :=
    (continuousOn_fredholmKernelK hq ha hz₀).mono (Set.Icc_subset_Icc_right (by linarith))
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hSdiff : Set.Icc (0 : ℝ) z₀ \ {0} = Set.Ioc 0 z₀ := by
    ext x
    simp [lt_iff_le_and_ne]
  rw [hSdiff, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hLim⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp
      (tendsto_kernelDerivFormula_zero (g₅ := g₅) (m_q := m_q) (σ := σ) hq ha hz₀) ε hε
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
  have hK_sub : ContinuousOn K (Set.Icc 0 t) :=
    hK_cont.mono (Set.Icc_subset_Icc_right ht.2)
  have hK_deriv :
      ∀ ξ : ℝ, ξ ∈ Set.Ioo 0 t → HasDerivAt K (kernelDerivFormula q g₅ m_q σ a z₀ ξ) ξ :=
    fun ξ ⟨hξ0, hξt⟩ ↦ hasDerivAt_fredholmKernelK hq ha hz₀
      ⟨hξ0, lt_of_lt_of_le hξt (le_trans ht.2 (by linarith))⟩
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope K (kernelDerivFormula q g₅ m_q σ a z₀)
    ht.1 hK_sub hK_deriv
  have hξ_dist : dist ξ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]
    have ht_abs : t < δ := by simpa [Real.dist_eq, abs_of_pos ht.1] using hdist
    exact hξ.2.trans ht_abs
  have hSlope_eq : slope K 0 t = kernelDerivFormula q g₅ m_q σ a z₀ ξ := by
    rw [slope_def_field, hslope]
  rw [hSlope_eq]
  exact hLim hξ.1 hξ_dist

/-- Vanishing of `derivWithin (fredholmKernelK q g₅ m_q σ a z₀) (Set.Icc 0 z₀)` at `t = 0`. -/
theorem derivWithin_fredholmKernelK_zero {q g₅ m_q σ a z₀ : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀) :
    derivWithin (fredholmKernelK q g₅ m_q σ a z₀) (Set.Icc 0 z₀) 0 = 0 :=
  (hasDerivWithinAt_fredholmKernelK_zero hq ha hz₀).derivWithin
    (uniqueDiffOn_Icc hz₀ 0 ⟨le_rfl, hz₀.le⟩)

private lemma derivWithin_fredholmKernelK_eq_on_Ioc {q g₅ m_q σ a z₀ : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀) :
    Set.EqOn (derivWithin (fredholmKernelK q g₅ m_q σ a z₀) (Set.Icc 0 z₀))
      (kernelDerivFormula q g₅ m_q σ a z₀) (Set.Ioc 0 z₀) := by
  intro t ht
  have ht_Ioo : t ∈ Set.Ioo 0 (2 * z₀) := ⟨ht.1, ht.2.trans_lt (by linarith)⟩
  exact (hasDerivAt_fredholmKernelK hq ha hz₀ ht_Ioo).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hz₀ t (Set.Ioc_subset_Icc_self ht))

/-- Continuity of `derivWithin (fredholmKernelK q g₅ m_q σ a z₀) (Set.Icc 0 z₀)` on `[0, z₀]`. -/
theorem continuousOn_derivWithin_fredholmKernelK {q g₅ m_q σ a z₀ : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀) :
    ContinuousOn (derivWithin (fredholmKernelK q g₅ m_q σ a z₀) (Set.Icc 0 z₀)) (Set.Icc 0 z₀) := by
  let K : ℝ → ℝ := fredholmKernelK q g₅ m_q σ a z₀
  let D : ℝ → ℝ := derivWithin K (Set.Icc 0 z₀)
  have hD_Ioc : Set.EqOn D (kernelDerivFormula q g₅ m_q σ a z₀) (Set.Ioc 0 z₀) :=
    derivWithin_fredholmKernelK_eq_on_Ioc hq ha hz₀
  intro t₀ ht₀
  by_cases ht₀_zero : t₀ = 0
  · subst ht₀_zero
    have hD0 : D 0 = 0 := derivWithin_fredholmKernelK_zero hq ha hz₀
    change ContinuousWithinAt D (Set.Icc 0 z₀) 0
    rw [Metric.continuousWithinAt_iff, hD0]
    intro ε hε
    obtain ⟨δ, hδ, hLim⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (tendsto_kernelDerivFormula_zero hq ha hz₀) ε hε
    refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
    by_cases ht_zero : t = 0
    · subst ht_zero
      simpa [hD0] using hε
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht_zero)
      have ht_Ioc : t ∈ Set.Ioc 0 z₀ := ⟨ht_pos, ht.2⟩
      rw [hD_Ioc ht_Ioc]
      exact hLim ht_pos hdist
  · have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1 (Ne.symm ht₀_zero)
    let a_lo : ℝ := t₀ / 2
    have ha_pos : 0 < a_lo := half_pos ht₀_pos
    have ha_lt_t₀ : a_lo < t₀ := half_lt_self ht₀_pos
    have ha_le_z₀ : a_lo ≤ z₀ := ha_lt_t₀.le.trans ht₀.2
    have hSub : Set.Icc a_lo z₀ ⊆ Set.Icc 0 (2 * z₀) :=
      fun z hz ↦ ⟨ha_pos.le.trans hz.1, hz.2.trans (by linarith)⟩
    have hK_cont : ContinuousOn K (Set.Icc a_lo z₀) :=
      (continuousOn_fredholmKernelK hq ha hz₀).mono hSub
    let g₂ : ℝ → ℝ := fun z ↦ axialReducedFactor q g₅ m_q σ a z * K z / z
    have hg₂_cont : ContinuousOn g₂ (Set.Icc a_lo z₀) :=
      ((continuous_axialReducedFactor q g₅ m_q σ a).continuousOn.mul hK_cont).div
        continuousOn_id fun z hz ↦ (ha_pos.trans_le hz.1).ne'
    let g₂_ext : ℝ → ℝ := fun z ↦ g₂ (Set.projIcc a_lo z₀ ha_le_z₀ z)
    have hg₂_ext_cont : Continuous g₂_ext :=
      (continuousOn_iff_continuous_domRestrict.mp hg₂_cont).comp continuous_projIcc
    have hPrim_cont : Continuous (fun t ↦ -t * (- ∫ z in z₀..t, g₂_ext z)) :=
      continuous_id.neg.mul
        (intervalIntegral.continuous_primitive
          (fun x y ↦ hg₂_ext_cont.intervalIntegrable x y) z₀).neg
    have hEv : D =ᶠ[𝓝[Set.Icc 0 z₀] t₀] fun t ↦ -t * (- ∫ z in z₀..t, g₂_ext z) := by
      have hMem : Set.Icc a_lo z₀ ∈ 𝓝[Set.Icc 0 z₀] t₀ := by
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        refine ⟨Set.Ici a_lo, Ici_mem_nhds ha_lt_t₀, fun z hz ↦ ⟨hz.1, hz.2.2⟩⟩
      refine Filter.eventually_of_mem hMem fun t ht ↦ ?_
      have ht_Ioc : t ∈ Set.Ioc 0 z₀ := ⟨ha_pos.trans_le ht.1, ht.2⟩
      rw [hD_Ioc ht_Ioc, kernelDerivFormula, intervalIntegral.integral_symm z₀ t]
      congr 1
      refine congrArg Neg.neg (intervalIntegral.integral_congr fun z hz ↦ ?_)
      have hz_mem : z ∈ Set.Icc a_lo z₀ := Set.uIcc_subset_Icc ⟨ha_le_z₀, le_rfl⟩ ht hz
      simp only [g₂_ext, Set.projIcc_of_mem ha_le_z₀ hz_mem, g₂]
      rfl
    exact hPrim_cont.continuousWithinAt.congr_of_eventuallyEq hEv (hEv.self_of_nhdsWithin ht₀)

/-- Second-order ordinary differential equation satisfied by `fredholmKernelK` on `(0, z₀)`:
$t K''(t) - K'(t) = f(t) K(t)$. -/
theorem ode_fredholmKernelK {q g₅ m_q σ a z₀ : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀) {t : ℝ} (ht : t ∈ Set.Ioo 0 z₀) :
    HasDerivAt (derivWithin (fredholmKernelK q g₅ m_q σ a z₀) (Set.Icc 0 z₀))
      (deriv (derivWithin (fredholmKernelK q g₅ m_q σ a z₀) (Set.Icc 0 z₀)) t) t ∧
    t * deriv (derivWithin (fredholmKernelK q g₅ m_q σ a z₀) (Set.Icc 0 z₀)) t -
      derivWithin (fredholmKernelK q g₅ m_q σ a z₀) (Set.Icc 0 z₀) t =
      axialPotential q g₅ m_q σ a t * fredholmKernelK q g₅ m_q σ a z₀ t := by
  let K : ℝ → ℝ := fredholmKernelK q g₅ m_q σ a z₀
  let D : ℝ → ℝ := derivWithin K (Set.Icc 0 z₀)
  let g₂ : ℝ → ℝ := fun z ↦ axialReducedFactor q g₅ m_q σ a z * K z / z
  let a_lo : ℝ := t / 2
  let b_hi : ℝ := (t + z₀) / 2
  have ha_pos : 0 < a_lo := half_pos ht.1
  have ha_lt_t : a_lo < t := half_lt_self ht.1
  have ht_lt_b : t < b_hi := by
    dsimp [b_hi]
    linarith [ht.2]
  have hb_lt_z₀ : b_hi < z₀ := by
    dsimp [b_hi]
    linarith [ht.2]
  have hSub : Set.Icc a_lo z₀ ⊆ Set.Icc 0 (2 * z₀) :=
    fun z hz ↦ ⟨ha_pos.le.trans hz.1, hz.2.trans (by linarith)⟩
  have hK_cont : ContinuousOn K (Set.Icc a_lo z₀) :=
    (continuousOn_fredholmKernelK hq ha hz₀).mono hSub
  have hg₂_cont : ContinuousOn g₂ (Set.Icc a_lo z₀) :=
    ((continuous_axialReducedFactor q g₅ m_q σ a).continuousOn.mul hK_cont).div
      continuousOn_id fun z hz ↦ (ha_pos.trans_le hz.1).ne'
  have hd₂ : HasDerivAt (fun τ ↦ ∫ z in τ..z₀, g₂ z) (-g₂ t) t :=
    integral_hasDerivAt_left_of_continuousOn hg₂_cont
      ⟨ha_lt_t, ht_lt_b.trans hb_lt_z₀⟩ ⟨ha_lt_t.le.trans ht.2.le, le_rfl⟩
  have hProd :
      HasDerivAt (fun τ ↦ -τ * ∫ z in τ..z₀, g₂ z)
        ((-1) * (∫ z in t..z₀, g₂ z) + (-t) * (-g₂ t)) t :=
    (hasDerivAt_id t).neg.mul hd₂
  have hEv : D =ᶠ[𝓝 t] fun τ ↦ -τ * ∫ z in τ..z₀, g₂ z :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)
      fun τ hτ ↦ derivWithin_fredholmKernelK_eq_on_Ioc hq ha hz₀ (Set.Ioo_subset_Ioc_self hτ)
  have hD_deriv :
      HasDerivAt D ((-1) * (∫ z in t..z₀, g₂ z) + (-t) * (-g₂ t)) t :=
    hProd.congr_of_eventuallyEq hEv
  have hD_eq : D t = -t * ∫ z in t..z₀, g₂ z :=
    derivWithin_fredholmKernelK_eq_on_Ioc hq ha hz₀ (Set.Ioo_subset_Ioc_self ht)
  refine ⟨by rw [hD_deriv.deriv]; exact hD_deriv, ?_⟩
  change t * deriv D t - D t = axialPotential q g₅ m_q σ a t * K t
  rw [hD_deriv.deriv, hD_eq]
  have ht_ne : t ≠ 0 := ht.1.ne'
  simp only [g₂, axialPotential_apply]
  field_simp
  ring

/-! ### 2. Fredholm Denominator, Constant `C`, and Axial Propagator Solution -/

/-- Fredholm denominator $2 + \int_0^{z_0} f(\xi) K(\xi)\,d\xi$ associated with the
degenerate-kernel Fredholm equation. -/
@[nolint defsWithUnderscore]
noncomputable def fredholmDenominator (q g₅ m_q σ a z₀ : ℝ) : ℝ :=
  2 + ∫ ξ in (0 : ℝ)..z₀,
    axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a z₀ ξ

/-- Definitional equation for `fredholmDenominator`. -/
theorem fredholmDenominator_def :
    fredholmDenominator = fun q g₅ m_q σ a z₀ : ℝ ↦
      2 + ∫ ξ in (0 : ℝ)..z₀,
        axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a z₀ ξ := by rfl

/-- Evaluation lemma for `fredholmDenominator`. -/
@[simp, grind =]
theorem fredholmDenominator_apply (q g₅ m_q σ a z₀ : ℝ) :
    fredholmDenominator q g₅ m_q σ a z₀ =
      2 + ∫ ξ in (0 : ℝ)..z₀,
        axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a z₀ ξ := by rfl

/-- Relation `fredholmDenominator q g₅ m_q σ a z₀ = 2 * fredholmKernelK q g₅ m_q σ a z₀ 0`
expressing the Fredholm denominator as twice the ultraviolet boundary value of `fredholmKernelK`. -/
theorem fredholmDenominator_eq_two_mul_K_zero {q g₅ m_q σ a z₀ : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀) :
    fredholmDenominator q g₅ m_q σ a z₀ = 2 * fredholmKernelK q g₅ m_q σ a z₀ 0 := by
  rw [fredholmDenominator_apply, fredholmKernelK_at_zero hq ha hz₀]
  ring

/-- Equivalence between `fredholmDenominator q g₅ m_q σ a z₀ ≠ 0` and the Fredholm solvability
condition $1 + \frac{1}{2} \int_0^{z_0} f(\xi) K(\xi)\,d\xi \neq 0$. -/
theorem fredholmDenominator_ne_zero_iff (q g₅ m_q σ a z₀ : ℝ) :
    fredholmDenominator q g₅ m_q σ a z₀ ≠ 0 ↔
      1 + (1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..z₀,
        axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a z₀ ξ ≠ 0 := by
  rw [fredholmDenominator_apply]
  have hmul :
      2 + ∫ ξ in (0 : ℝ)..z₀,
          axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a z₀ ξ =
        2 * (1 + (1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..z₀,
          axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a z₀ ξ) := by
    ring
  rw [hmul, mul_ne_zero_iff]
  simp

/-- Repaired Fredholm coupling constant
$C = \frac{2 \int_0^{z_0} f(\xi) K(\xi)\,d\xi}{2 + \int_0^{z_0} f(\xi) K(\xi)\,d\xi}$. -/
@[nolint defsWithUnderscore]
noncomputable def fredholmConstantC (q g₅ m_q σ a z₀ : ℝ) : ℝ :=
  (2 * ∫ ξ in (0 : ℝ)..z₀,
    axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a z₀ ξ) /
    fredholmDenominator q g₅ m_q σ a z₀

/-- Definitional equation for `fredholmConstantC`. -/
theorem fredholmConstantC_def :
    fredholmConstantC = fun q g₅ m_q σ a z₀ : ℝ ↦
      (2 * ∫ ξ in (0 : ℝ)..z₀,
        axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a z₀ ξ) /
        fredholmDenominator q g₅ m_q σ a z₀ := by rfl

/-- Evaluation lemma for `fredholmConstantC`. -/
@[simp, grind =]
theorem fredholmConstantC_apply (q g₅ m_q σ a z₀ : ℝ) :
    fredholmConstantC q g₅ m_q σ a z₀ =
      (2 * ∫ ξ in (0 : ℝ)..z₀,
        axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a z₀ ξ) /
        fredholmDenominator q g₅ m_q σ a z₀ := by rfl

/-- Repaired axial-vector bulk-to-boundary propagator solution
$A(t) = \frac{2 K(t)}{2 + \int_0^{z_0} f(\xi) K(\xi)\,d\xi}$. -/
@[nolint defsWithUnderscore]
noncomputable def axialPropagatorSolution (q g₅ m_q σ a z₀ t : ℝ) : ℝ :=
  2 * fredholmKernelK q g₅ m_q σ a z₀ t / fredholmDenominator q g₅ m_q σ a z₀

/-- Definitional equation for `axialPropagatorSolution`. -/
theorem axialPropagatorSolution_def :
    axialPropagatorSolution = fun q g₅ m_q σ a z₀ t : ℝ ↦
      2 * fredholmKernelK q g₅ m_q σ a z₀ t / fredholmDenominator q g₅ m_q σ a z₀ := by rfl

/-- Evaluation lemma for `axialPropagatorSolution`. -/
@[simp, grind =]
theorem axialPropagatorSolution_apply (q g₅ m_q σ a z₀ t : ℝ) :
    axialPropagatorSolution q g₅ m_q σ a z₀ t =
      2 * fredholmKernelK q g₅ m_q σ a z₀ t / fredholmDenominator q g₅ m_q σ a z₀ := by rfl

/-- Verification of the ultraviolet boundary condition `A(0) = 1` for `axialPropagatorSolution`
whenever `q ≠ 0`, `a ≠ 0`, `0 < z₀`, and the Fredholm denominator is nonzero. -/
theorem axialPropagatorSolution_zero {q g₅ m_q σ a z₀ : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀)
    (hFred : 1 + (1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..z₀,
      axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a z₀ ξ ≠ 0) :
    axialPropagatorSolution q g₅ m_q σ a z₀ 0 = 1 := by
  have hden : fredholmDenominator q g₅ m_q σ a z₀ ≠ 0 :=
    (fredholmDenominator_ne_zero_iff q g₅ m_q σ a z₀).mpr hFred
  rw [axialPropagatorSolution_apply, fredholmDenominator_eq_two_mul_K_zero hq ha hz₀]
  rw [fredholmDenominator_eq_two_mul_K_zero hq ha hz₀] at hden
  exact div_self hden

/-- Self-consistency identity $\int_0^{z_0} f(\xi) A(\xi)\,d\xi = C$ for
`axialPropagatorSolution` when `q ≠ 0`, `a ≠ 0`, `0 < z₀`, and the Fredholm denominator is
nonzero. -/
theorem integral_axialPotential_mul_axialPropagatorSolution {q g₅ m_q σ a z₀ : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀)
    (hFred : 1 + (1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..z₀,
      axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a z₀ ξ ≠ 0) :
    ∫ ξ in (0 : ℝ)..z₀,
      axialPotential q g₅ m_q σ a ξ * axialPropagatorSolution q g₅ m_q σ a z₀ ξ =
      fredholmConstantC q g₅ m_q σ a z₀ := by
  have hden : fredholmDenominator q g₅ m_q σ a z₀ ≠ 0 :=
    (fredholmDenominator_ne_zero_iff q g₅ m_q σ a z₀).mpr hFred
  have hK_cont : ContinuousOn (fredholmKernelK q g₅ m_q σ a z₀) (Set.Icc 0 z₀) :=
    (continuousOn_fredholmKernelK hq ha hz₀).mono (Set.Icc_subset_Icc_right (by linarith))
  have hint :
      IntervalIntegrable
        (fun ξ ↦ axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a z₀ ξ)
        volume 0 z₀ :=
    ((continuous_axialPotential q g₅ m_q σ a).continuousOn.mul hK_cont).intervalIntegrable_of_Icc
      hz₀.le
  have hcongr :
      (∫ ξ in (0 : ℝ)..z₀,
        axialPotential q g₅ m_q σ a ξ * axialPropagatorSolution q g₅ m_q σ a z₀ ξ) =
        ∫ ξ in (0 : ℝ)..z₀,
          (2 / fredholmDenominator q g₅ m_q σ a z₀) *
            (axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a z₀ ξ) := by
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    rw [axialPropagatorSolution_apply]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul, fredholmConstantC_apply]
  field_simp

/-! ### 3. Main Existence, Uniqueness, and Fredholm-Alternative Theorems -/

private lemma isAxialRescaledBVP_const_mul_fredholmKernelK {q g₅ m_q σ a z₀ c : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀)
    (hc : c * fredholmKernelK q g₅ m_q σ a z₀ 0 = 1) :
    IsAxialRescaledBVP q g₅ m_q σ a z₀ (fun t ↦ c * fredholmKernelK q g₅ m_q σ a z₀ t) := by
  let K : ℝ → ℝ := fredholmKernelK q g₅ m_q σ a z₀
  let A : ℝ → ℝ := fun t ↦ c * K t
  have hK_cont : ContinuousOn K (Set.Icc 0 z₀) :=
    (continuousOn_fredholmKernelK hq ha hz₀).mono (Set.Icc_subset_Icc_right (by linarith))
  have hA_cont : ContinuousOn A (Set.Icc 0 z₀) := continuousOn_const.mul hK_cont
  have hK_deriv : ∀ t ∈ Set.Icc 0 z₀,
      HasDerivWithinAt K (derivWithin K (Set.Icc 0 z₀) t) (Set.Icc 0 z₀) t := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      rw [derivWithin_fredholmKernelK_zero hq ha hz₀]
      exact hasDerivWithinAt_fredholmKernelK_zero hq ha hz₀
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hd := (hasDerivAt_fredholmKernelK (g₅ := g₅) (m_q := m_q) (σ := σ)
        hq ha hz₀ ⟨ht_pos, ht.2.trans_lt (by linarith)⟩).hasDerivWithinAt (s := Set.Icc 0 z₀)
      exact (hd.derivWithin (uniqueDiffOn_Icc hz₀ t ht)).symm ▸ hd
  have hA_deriv_eq : ∀ t ∈ Set.Icc 0 z₀,
      derivWithin A (Set.Icc 0 z₀) t = c * derivWithin K (Set.Icc 0 z₀) t :=
    fun t ht ↦ ((hK_deriv t ht).const_mul c).derivWithin (uniqueDiffOn_Icc hz₀ t ht)
  have hA'_cont : ContinuousOn (derivWithin A (Set.Icc 0 z₀)) (Set.Icc 0 z₀) :=
    (continuousOn_const.mul (continuousOn_derivWithin_fredholmKernelK hq ha hz₀)).congr hA_deriv_eq
  have hA_hasDeriv : ∀ t ∈ Set.Icc 0 z₀,
      HasDerivWithinAt A (derivWithin A (Set.Icc 0 z₀) t) (Set.Icc 0 z₀) t :=
    fun t ht ↦ (hA_deriv_eq t ht).symm ▸ (hK_deriv t ht).const_mul c
  have hAz₀ : derivWithin A (Set.Icc 0 z₀) z₀ = 0 := by
    rw [hA_deriv_eq z₀ ⟨hz₀.le, le_rfl⟩, derivWithin_fredholmKernelK_at_z₀ hq ha hz₀, mul_zero]
  rw [isAxialRescaledBVP_iff]
  refine ⟨hA_cont, hA'_cont, hA_hasDeriv, hc, hAz₀, fun t ht ↦ ?_⟩
  have hEv : derivWithin A (Set.Icc 0 z₀) =ᶠ[𝓝 t] fun y ↦ c * derivWithin K (Set.Icc 0 z₀) y :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)
      fun y hy ↦ hA_deriv_eq y (Set.Ioo_subset_Icc_self hy)
  obtain ⟨hK'', hK_ode⟩ := ode_fredholmKernelK hq ha hz₀ ht
  have hA'' : HasDerivAt (derivWithin A (Set.Icc 0 z₀))
      (c * deriv (derivWithin K (Set.Icc 0 z₀)) t) t :=
    (hK''.const_mul c).congr_of_eventuallyEq hEv
  refine ⟨by rw [hA''.deriv]; exact hA'', ?_⟩
  rw [hA''.deriv, hA_deriv_eq t (Set.Ioo_subset_Icc_self ht)]
  calc
    t * (c * deriv (derivWithin K (Set.Icc 0 z₀)) t) - c * derivWithin K (Set.Icc 0 z₀) t
        = c * (t * deriv (derivWithin K (Set.Icc 0 z₀)) t - derivWithin K (Set.Icc 0 z₀) t) := by
      ring
    _ = c * (axialPotential q g₅ m_q σ a t * K t) := by rw [hK_ode]
    _ = axialPotential q g₅ m_q σ a t * A t := by
      simp only [A]
      ring

/-- Existence theorem: when `q ≠ 0`, `a ≠ 0`, `0 < z₀`, and the Fredholm solvability condition
$1 + \frac{1}{2} \int_0^{z_0} f(\xi) K(\xi)\,d\xi \neq 0$ holds, `axialPropagatorSolution` is a
solution of `IsAxialRescaledBVP` on `[0, z₀]`. -/
theorem isAxialRescaledBVP_axialPropagatorSolution {q g₅ m_q σ a z₀ : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀)
    (hFred : 1 + (1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..z₀,
      axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a z₀ ξ ≠ 0) :
    IsAxialRescaledBVP q g₅ m_q σ a z₀ (axialPropagatorSolution q g₅ m_q σ a z₀) := by
  have hEq :
      axialPropagatorSolution q g₅ m_q σ a z₀ =
        fun t ↦ (2 / fredholmDenominator q g₅ m_q σ a z₀) * fredholmKernelK q g₅ m_q σ a z₀ t := by
    ext t
    rw [axialPropagatorSolution_apply]
    ring
  rw [hEq]
  have hc :
      (2 / fredholmDenominator q g₅ m_q σ a z₀) * fredholmKernelK q g₅ m_q σ a z₀ 0 = 1 := by
    have h0 := axialPropagatorSolution_zero hq ha hz₀ hFred
    rw [axialPropagatorSolution_apply] at h0
    calc
      (2 / fredholmDenominator q g₅ m_q σ a z₀) * fredholmKernelK q g₅ m_q σ a z₀ 0
          = 2 * fredholmKernelK q g₅ m_q σ a z₀ 0 / fredholmDenominator q g₅ m_q σ a z₀ := by
        ring
      _ = 1 := h0
  exact isAxialRescaledBVP_const_mul_fredholmKernelK hq ha hz₀ hc

private lemma eqOn_axialPropagatorSolution_of_const_mul {q g₅ m_q σ a z₀ c : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀) {A : ℝ → ℝ}
    (hA0 : A 0 = 1)
    (hProp : ∀ t ∈ Set.Icc 0 z₀, A t = c * fredholmKernelK q g₅ m_q σ a z₀ t) :
    (1 + (1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..z₀,
      axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a z₀ ξ ≠ 0) ∧
    Set.EqOn A (axialPropagatorSolution q g₅ m_q σ a z₀) (Set.Icc 0 z₀) := by
  have h0_eq : c * fredholmKernelK q g₅ m_q σ a z₀ 0 = 1 := by
    rw [← hProp 0 ⟨le_rfl, hz₀.le⟩, hA0]
  have hK0_ne : fredholmKernelK q g₅ m_q σ a z₀ 0 ≠ 0 :=
    right_ne_zero_of_mul_eq_one h0_eq
  have hFred :
      1 + (1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..z₀,
        axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a z₀ ξ ≠ 0 := by
    rwa [← fredholmKernelK_at_zero hq ha hz₀]
  refine ⟨hFred, fun t ht ↦ ?_⟩
  rw [hProp t ht, axialPropagatorSolution_apply, fredholmDenominator_eq_two_mul_K_zero hq ha hz₀]
  have hc_eq : c = (fredholmKernelK q g₅ m_q σ a z₀ 0)⁻¹ := eq_inv_of_mul_eq_one_left h0_eq
  rw [hc_eq]
  field_simp

/-- Uniqueness and necessity of the Fredholm condition: any solution `A` of
`IsAxialRescaledBVP` on `[0, z₀]` forces the Fredholm denominator to be nonzero and agrees with
`axialPropagatorSolution` throughout `[0, z₀]`. -/
theorem eqOn_axialPropagatorSolution_of_isAxialRescaledBVP {q g₅ m_q σ a z₀ : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀) {A : ℝ → ℝ}
    (hBVP : IsAxialRescaledBVP q g₅ m_q σ a z₀ A) :
    (1 + (1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..z₀,
      axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a z₀ ξ ≠ 0) ∧
    Set.EqOn A (axialPropagatorSolution q g₅ m_q σ a z₀) (Set.Icc 0 z₀) := by
  have hBVP' := hBVP
  rw [isAxialRescaledBVP_iff] at hBVP'
  set c : ℝ := 1 - (1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..z₀, axialPotential q g₅ m_q σ a ξ * A ξ
  have hVolterra : ∀ t ∈ Set.Icc 0 z₀,
      A t = c + ∫ z in t..z₀,
        axialPotential q g₅ m_q σ a z * ((z ^ 2 - t ^ 2) / (2 * z ^ 2)) * A z := by
    intro t ht
    rw [volterraFredholmEquation_of_isAxialRescaledBVP hz₀ hBVP ht]
    simp only [c]
    ring
  have hProp : ∀ t ∈ Set.Icc 0 z₀, A t = c * fredholmKernelK q g₅ m_q σ a z₀ t :=
    fun t ht ↦ eq_const_mul_fredholmKernelK_of_volterraEq hq ha hz₀ hBVP'.1 hVolterra ht
  exact eqOn_axialPropagatorSolution_of_const_mul hq ha hz₀ hBVP'.2.2.2.1 hProp

private lemma continuousOn_volterraKernelF_min {q g₅ m_q σ a z₀ : ℝ} :
    ContinuousOn (fun p : ℝ × ℝ ↦ volterraKernelF q g₅ m_q σ a (min p.1 p.2) p.2)
      (Set.Icc 0 z₀ ×ˢ Set.Icc 0 z₀) := by
  rintro ⟨t₀, z₀'⟩ hp₀
  have ht₀ : 0 ≤ t₀ := hp₀.1.1
  have hz₀' : 0 ≤ z₀' := hp₀.2.1
  by_cases hpos : 0 < z₀'
  · have hnum :
        ContinuousWithinAt (fun p : ℝ × ℝ ↦ min p.1 p.2 ^ 2 - p.2 ^ 2)
          (Set.Icc 0 z₀ ×ˢ Set.Icc 0 z₀) (t₀, z₀') :=
      (((continuous_fst.min continuous_snd).pow 2).sub
        (continuous_snd.pow 2)).continuousWithinAt
    have hden_c :
        ContinuousWithinAt (fun p : ℝ × ℝ ↦ 2 * p.2 ^ 2)
          (Set.Icc 0 z₀ ×ˢ Set.Icc 0 z₀) (t₀, z₀') :=
      (continuous_const.mul (continuous_snd.pow 2)).continuousWithinAt
    have hden : (2 * z₀' ^ 2 : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hpos.ne')
    have hpot :
        ContinuousWithinAt (fun p : ℝ × ℝ ↦ axialPotential q g₅ m_q σ a p.2)
          (Set.Icc 0 z₀ ×ˢ Set.Icc 0 z₀) (t₀, z₀') :=
      ((continuous_axialPotential q g₅ m_q σ a).comp continuous_snd).continuousWithinAt
    simp only [volterraKernelF_apply]
    exact (hnum.div hden_c hden).mul hpot
  · have hz0 : z₀' = 0 := le_antisymm (not_lt.mp hpos) hz₀'
    subst hz0
    have hmin0 : min t₀ (0 : ℝ) = 0 := min_eq_right ht₀
    rw [ContinuousWithinAt, hmin0, volterraKernelF_zero_right, tendsto_zero_iff_norm_tendsto_zero]
    have hbound :
        ∀ᶠ p in 𝓝[Set.Icc 0 z₀ ×ˢ Set.Icc 0 z₀] (t₀, (0 : ℝ)),
          ‖volterraKernelF q g₅ m_q σ a (min p.1 p.2) p.2‖ ≤
            (1 / 2 : ℝ) * |axialPotential q g₅ m_q σ a p.2| := by
      refine eventually_nhdsWithin_of_forall fun p hp ↦ ?_
      rw [Real.norm_eq_abs, volterraKernelF_apply, abs_mul]
      by_cases hp2 : p.2 = 0
      · simp [hp2]
      · have hp2_pos : 0 < p.2 := lt_of_le_of_ne hp.2.1 (Ne.symm hp2)
        have hmin_le : min p.1 p.2 ≤ p.2 := min_le_right p.1 p.2
        have hmin_nonneg : 0 ≤ min p.1 p.2 := le_min hp.1.1 hp.2.1
        have hnum_nonneg : 0 ≤ p.2 ^ 2 - min p.1 p.2 ^ 2 := by nlinarith
        have hfac : |(min p.1 p.2 ^ 2 - p.2 ^ 2) / (2 * p.2 ^ 2)| ≤ 1 / 2 := by
          rw [show (min p.1 p.2 ^ 2 - p.2 ^ 2) / (2 * p.2 ^ 2) =
                -((p.2 ^ 2 - min p.1 p.2 ^ 2) / (2 * p.2 ^ 2)) by ring,
            abs_neg, abs_of_nonneg (div_nonneg hnum_nonneg (by positivity)),
            div_le_div_iff₀ (by positivity) two_pos]
          nlinarith [sq_nonneg (min p.1 p.2)]
        exact mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
    have hlim :
        Tendsto (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * |axialPotential q g₅ m_q σ a p.2|)
          (𝓝[Set.Icc 0 z₀ ×ˢ Set.Icc 0 z₀] (t₀, (0 : ℝ))) (𝓝 0) := by
      have hcont :
          Continuous (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * |axialPotential q g₅ m_q σ a p.2|) :=
        continuous_const.mul ((continuous_axialPotential q g₅ m_q σ a).comp continuous_snd).abs
      have hcomp :=
        hcont.continuousWithinAt (s := Set.Icc 0 z₀ ×ˢ Set.Icc 0 z₀) (x := (t₀, (0 : ℝ)))
      simpa [ContinuousWithinAt] using hcomp
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim

private lemma continuousOn_intervalIntegral_prod {z₀ : ℝ} (hz₀ : 0 ≤ z₀)
    (g : ℝ → ℝ → ℝ → ℝ)
    (hg : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2)
      ((Set.Icc 0 z₀ ×ˢ Set.Icc 0 z₀) ×ˢ Set.Icc 0 z₀)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ τ in p.2..p.1, g p.1 p.2 τ)
      (Set.Icc 0 z₀ ×ˢ Set.Icc 0 z₀) := by
  let proj := Set.projIcc 0 z₀ hz₀
  let G : (ℝ × ℝ) → ℝ → ℝ := fun p τ ↦ g (proj p.1) (proj p.2) (proj τ)
  have hmap : Continuous (fun p : (ℝ × ℝ) × ℝ ↦
      (((proj p.1.1 : ℝ), (proj p.1.2 : ℝ)), (proj p.2 : ℝ))) := by fun_prop
  have hG : Continuous G.uncurry :=
    hg.comp_continuous hmap fun p ↦ ⟨⟨(proj p.1.1).2, (proj p.1.2).2⟩, (proj p.2).2⟩
  have hprim : Continuous fun p : ℝ × ℝ ↦ ∫ τ in p.2..p.1, G p τ := by
    have h1 : Continuous fun p : ℝ × ℝ ↦ ∫ τ in (0 : ℝ)..p.1, G p τ :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hG continuous_fst
    have h2 : Continuous fun p : ℝ × ℝ ↦ ∫ τ in (0 : ℝ)..p.2, G p τ :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hG continuous_snd
    have heq : (fun p : ℝ × ℝ ↦ ∫ τ in p.2..p.1, G p τ) =
        fun p : ℝ × ℝ ↦ (∫ τ in (0 : ℝ)..p.1, G p τ) - (∫ τ in (0 : ℝ)..p.2, G p τ) := by
      ext p
      have hint1 : IntervalIntegrable (G p) volume 0 p.2 :=
        (hG.comp (Continuous.prodMk_right p)).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (G p) volume p.2 p.1 :=
        (hG.comp (Continuous.prodMk_right p)).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, add_sub_cancel_left]
    exact heq ▸ h1.sub h2
  refine hprim.continuousOn.congr fun p hp ↦ intervalIntegral.integral_congr fun τ hτ ↦ ?_
  simp [G, proj, Set.projIcc_of_mem hz₀ hp.1, Set.projIcc_of_mem hz₀ hp.2,
    Set.projIcc_of_mem hz₀ (Set.uIcc_subset_Icc hp.2 hp.1 hτ)]

private lemma continuousOn_iteratedKernelF_upper_Icc {q g₅ m_q σ a z₀ : ℝ}
    (hz₀ : 0 < z₀) (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ iteratedKernelF q g₅ m_q σ a n (min p.1 p.2) p.2)
      (Set.Icc 0 z₀ ×ˢ Set.Icc 0 z₀) := by
  induction n with
  | zero =>
    rw [iteratedKernelF_zero]
    exact continuousOn_volterraKernelF_min
  | succ n ih =>
    let G : ℝ → ℝ → ℝ → ℝ := fun t z ξ ↦
      iteratedKernelF q g₅ m_q σ a n (min t (max t ξ)) (max t ξ) *
        volterraKernelF q g₅ m_q σ a (min ξ z) z
    have hG_cont : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ G p.1.1 p.1.2 p.2)
        ((Set.Icc 0 z₀ ×ˢ Set.Icc 0 z₀) ×ˢ Set.Icc 0 z₀) := by
      have h1_map : ContinuousOn
          (fun p : (ℝ × ℝ) × ℝ ↦ (min p.1.1 (max p.1.1 p.2), max p.1.1 p.2))
          ((Set.Icc 0 z₀ ×ˢ Set.Icc 0 z₀) ×ˢ Set.Icc 0 z₀) := by fun_prop
      have h1 : ContinuousOn
          (fun p : (ℝ × ℝ) × ℝ ↦
            iteratedKernelF q g₅ m_q σ a n
              (min (min p.1.1 (max p.1.1 p.2)) (max p.1.1 p.2)) (max p.1.1 p.2))
          ((Set.Icc 0 z₀ ×ˢ Set.Icc 0 z₀) ×ˢ Set.Icc 0 z₀) :=
        ih.comp h1_map fun p hp ↦
          ⟨⟨le_min hp.1.1.1 (le_trans hp.1.1.1 (le_max_left _ _)),
              min_le_of_left_le hp.1.1.2⟩,
            ⟨le_trans hp.1.1.1 (le_max_left _ _), max_le hp.1.1.2 hp.2.2⟩⟩
      have h1' : ContinuousOn
          (fun p : (ℝ × ℝ) × ℝ ↦
            iteratedKernelF q g₅ m_q σ a n (min p.1.1 (max p.1.1 p.2)) (max p.1.1 p.2))
          ((Set.Icc 0 z₀ ×ˢ Set.Icc 0 z₀) ×ˢ Set.Icc 0 z₀) :=
        h1.congr fun p _ ↦ by
          dsimp only
          rw [min_eq_left (min_le_right p.1.1 (max p.1.1 p.2))]
      have h2 : ContinuousOn
          (fun p : (ℝ × ℝ) × ℝ ↦ volterraKernelF q g₅ m_q σ a (min p.2 p.1.2) p.1.2)
          ((Set.Icc 0 z₀ ×ˢ Set.Icc 0 z₀) ×ˢ Set.Icc 0 z₀) :=
        continuousOn_volterraKernelF_min.comp
          (continuous_snd.prodMk (continuous_snd.comp continuous_fst)).continuousOn
          fun p hp ↦ ⟨hp.2, hp.1.2⟩
      exact h1'.mul h2
    have hint_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ ξ in p.2..p.1, G p.1 p.2 ξ)
        (Set.Icc 0 z₀ ×ˢ Set.Icc 0 z₀) :=
      continuousOn_intervalIntegral_prod hz₀.le G hG_cont
    have hcomp_map : ContinuousOn (fun p : ℝ × ℝ ↦ (min p.1 p.2, p.2))
        (Set.Icc 0 z₀ ×ˢ Set.Icc 0 z₀) := by fun_prop
    have hcomp : ContinuousOn
        (fun p : ℝ × ℝ ↦ ∫ ξ in p.2..(min p.1 p.2), G (min p.1 p.2) p.2 ξ)
        (Set.Icc 0 z₀ ×ˢ Set.Icc 0 z₀) :=
      hint_cont.comp hcomp_map fun p hp ↦
        ⟨⟨le_min hp.1.1 hp.2.1, le_trans (min_le_right _ _) hp.2.2⟩, hp.2⟩
    refine hcomp.congr fun p _ ↦ ?_
    dsimp only
    rw [iteratedKernelF_succ]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [Set.uIcc_comm p.2 (min p.1 p.2), Set.uIcc_of_le (min_le_right p.1 p.2)] at hξ
    simp only [G]
    rw [max_eq_right hξ.1, min_eq_left hξ.1, min_eq_left hξ.2]

private lemma continuousOn_iteratedKernelF_slice {q g₅ m_q σ a z₀ : ℝ}
    (hz₀ : 0 < z₀) (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 z₀) :
    ContinuousOn (fun z ↦ iteratedKernelF q g₅ m_q σ a n t z) (Set.Icc t z₀) := by
  have hcomp := (continuousOn_iteratedKernelF_upper_Icc (q := q) (g₅ := g₅)
    (m_q := m_q) (σ := σ) (a := a) hz₀ n).comp
    (continuousOn_const.prodMk (continuousOn_id : ContinuousOn id (Set.Icc t z₀)))
    fun z hz ↦ ⟨ht, ⟨ht.1.trans hz.1, hz.2⟩⟩
  exact hcomp.congr fun z hz ↦
    (congrArg (fun x ↦ iteratedKernelF q g₅ m_q σ a n x z) (min_eq_left hz.1)).symm

private lemma eq_const_mul_fredholmKernelK_of_iterBound {q g₅ m_q σ a z₀ 𝓕 : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀)
    (h𝓕 : ∀ t z, 0 ≤ t → t ≤ z → z ≤ z₀ → |volterraKernelF q g₅ m_q σ a t z| ≤ 𝓕)
    {A : ℝ → ℝ} (hBVP : IsAxialRescaledBVP q g₅ m_q σ a z₀ A)
    {t : ℝ} (ht : t ∈ Set.Icc 0 z₀) :
    A t = (1 - (1 / 2 : ℝ) * ∫ η in (0 : ℝ)..z₀, axialPotential q g₅ m_q σ a η * A η) *
      fredholmKernelK q g₅ m_q σ a z₀ t := by
  have hBVP' := hBVP
  rw [isAxialRescaledBVP_iff] at hBVP'
  have h𝓕0 : 0 ≤ 𝓕 := (abs_nonneg _).trans (h𝓕 0 0 le_rfl le_rfl hz₀.le)
  let c : ℝ := 1 - (1 / 2 : ℝ) * ∫ η in (0 : ℝ)..z₀, axialPotential q g₅ m_q σ a η * A η
  let g : ℕ → ℝ → ℝ := fun k z ↦ iteratedKernelF q g₅ m_q σ a k t z
  have hVolterra : ∀ x ∈ Set.Icc 0 z₀,
      A x = (∫ z in z₀..x, volterraKernelF q g₅ m_q σ a x z * A z) -
        (1 / 2 : ℝ) * (∫ ξ in (0 : ℝ)..z₀, axialPotential q g₅ m_q σ a ξ * A ξ) + 1 := by
    intro x hx
    rw [volterraFredholmEquation_of_isAxialRescaledBVP hz₀ hBVP hx,
      intervalIntegral.integral_symm z₀ x, ← intervalIntegral.integral_neg]
    have hcongr :
        (∫ z in z₀..x,
          -(axialPotential q g₅ m_q σ a z * ((z ^ 2 - x ^ 2) / (2 * z ^ 2)) * A z)) =
          ∫ z in z₀..x, volterraKernelF q g₅ m_q σ a x z * A z := by
      refine intervalIntegral.integral_congr fun z _ ↦ ?_
      rw [volterraKernelF_apply]
      ring
    rw [hcongr]
  have hIter : ∀ n : ℕ,
      A t = (∫ z in z₀..t, g n z * A z) + c * (1 + ∑ k ∈ Finset.range n, ∫ z in z₀..t, g k z) :=
    fun n ↦ volterraFredholm_iter_eq hq ha hz₀ hBVP'.1 hVolterra n ht
  have hg_cont : ∀ k : ℕ, ContinuousOn (g k) (Set.uIcc z₀ t) := by
    intro k
    rw [Set.uIcc_comm z₀ t, Set.uIcc_of_le ht.2]
    exact continuousOn_iteratedKernelF_slice hz₀ k ht
  have hg_bound : ∀ (k : ℕ) z, z ∈ Set.uIcc z₀ t →
      ‖g k z‖ ≤ 𝓕 * ((𝓕 * z₀) ^ k / (k ! : ℝ)) := by
    intro k z hz
    rw [Set.uIcc_comm z₀ t, Set.uIcc_of_le ht.2] at hz
    rw [Real.norm_eq_abs]
    have hk := abs_iteratedKernelF_le h𝓕0 h𝓕 k ht.1 hz.1 hz.2
    have hpow : (z - t) ^ k ≤ z₀ ^ k :=
      pow_le_pow_left₀ (sub_nonneg.mpr hz.1) (by linarith [ht.1, hz.2]) k
    have hmul : 𝓕 ^ (k + 1) * (z - t) ^ k / k ! ≤ 𝓕 ^ (k + 1) * z₀ ^ k / k ! := by
      gcongr
    have heq : 𝓕 ^ (k + 1) * z₀ ^ k / (k ! : ℝ) = 𝓕 * ((𝓕 * z₀) ^ k / (k ! : ℝ)) := by
      rw [pow_succ', mul_pow]
      ring
    exact hk.trans (hmul.trans_eq heq)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hBVP'.1
  set M_A : ℝ := max M₀ 0
  have hMA_nonneg : 0 ≤ M_A := le_max_right _ _
  have hRem_bound : ∀ n : ℕ,
      ‖∫ z in z₀..t, g n z * A z‖ ≤ (z₀ * M_A * 𝓕) * ((𝓕 * z₀) ^ n / (n ! : ℝ)) := by
    intro n
    have hNorm :
        ‖∫ z in z₀..t, g n z * A z‖ ≤
          ((M_A * 𝓕) * ((𝓕 * z₀) ^ n / (n ! : ℝ))) * |t - z₀| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun z hz ↦ ?_
      have hz_uIcc : z ∈ Set.uIcc z₀ t := Set.uIoc_subset_uIcc hz
      have hz_Icc : z ∈ Set.Icc 0 z₀ := by
        rw [Set.uIcc_comm z₀ t, Set.uIcc_of_le ht.2] at hz_uIcc
        exact ⟨ht.1.trans hz_uIcc.1, hz_uIcc.2⟩
      rw [norm_mul]
      calc
        ‖g n z‖ * ‖A z‖
            ≤ (𝓕 * ((𝓕 * z₀) ^ n / (n ! : ℝ))) * M_A :=
          mul_le_mul (hg_bound n z hz_uIcc) ((hM₀ z hz_Icc).trans (le_max_left _ _))
            (norm_nonneg _) (by positivity)
        _ = (M_A * 𝓕) * ((𝓕 * z₀) ^ n / (n ! : ℝ)) := by ring
    have hdist : |t - z₀| ≤ z₀ := by
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
      linarith [ht.1]
    calc
      ‖∫ z in z₀..t, g n z * A z‖
          ≤ ((M_A * 𝓕) * ((𝓕 * z₀) ^ n / (n ! : ℝ))) * |t - z₀| := hNorm
      _ ≤ ((M_A * 𝓕) * ((𝓕 * z₀) ^ n / (n ! : ℝ))) * z₀ :=
        mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = (z₀ * M_A * 𝓕) * ((𝓕 * z₀) ^ n / (n ! : ℝ)) := by ring
  have hRem_tendsto : Tendsto (fun n : ℕ ↦ ∫ z in z₀..t, g n z * A z) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hRem_bound ?_)
    simpa using (tendsto_const_nhds (x := z₀ * M_A * 𝓕)).mul
      (Real.summable_pow_div_factorial (𝓕 * z₀)).tendsto_atTop_zero
  have hu : Summable (fun k : ℕ ↦ 𝓕 * ((𝓕 * z₀) ^ k / (k ! : ℝ))) :=
    (Real.summable_pow_div_factorial (𝓕 * z₀)).mul_left 𝓕
  have hHasSum :
      HasSum (fun k : ℕ ↦ ∫ z in z₀..t, g k z) (∫ z in z₀..t, ∑' k : ℕ, g k z) :=
    intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ ↦ 𝓕 * ((𝓕 * z₀) ^ k / (k ! : ℝ)))
      (fun k ↦ ((hg_cont k).aestronglyMeasurable measurableSet_Icc).mono_set
        Set.uIoc_subset_uIcc)
      (fun k ↦ ae_of_all _ fun z hz ↦ hg_bound k z (Set.uIoc_subset_uIcc hz))
      (ae_of_all _ fun _ _ ↦ hu)
      intervalIntegrable_const
      (ae_of_all _ fun z hz ↦
        (Summable.of_norm_bounded hu fun k ↦ hg_bound k z (Set.uIoc_subset_uIcc hz)).hasSum)
  have hSum_tendsto :
      Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, ∫ z in z₀..t, g k z)
        atTop (𝓝 (∫ z in z₀..t, ∑' k : ℕ, g k z)) :=
    hHasSum.tendsto_sum_nat
  have hRHS_tendsto :
      Tendsto
        (fun n : ℕ ↦
          (∫ z in z₀..t, g n z * A z) + c * (1 + ∑ k ∈ Finset.range n, ∫ z in z₀..t, g k z))
        atTop (𝓝 (0 + c * (1 + ∫ z in z₀..t, ∑' k : ℕ, g k z))) :=
    hRem_tendsto.add (tendsto_const_nhds.mul (tendsto_const_nhds.add hSum_tendsto))
  have hConst_tendsto :
      Tendsto
        (fun n : ℕ ↦
          (∫ z in z₀..t, g n z * A z) + c * (1 + ∑ k ∈ Finset.range n, ∫ z in z₀..t, g k z))
        atTop (𝓝 (A t)) := by
    simp_rw [← hIter]
    exact tendsto_const_nhds
  have hLim_eq := tendsto_nhds_unique hConst_tendsto hRHS_tendsto
  rw [zero_add] at hLim_eq
  change A t = c * fredholmKernelK q g₅ m_q σ a z₀ t
  rw [fredholmKernelK_apply]
  exact hLim_eq

/-- Main existence and uniqueness theorem matching the source theorem statement with explicit
Volterra kernel bound `𝓕` and Fredholm non-vanishing condition: when `q ≠ 0`, `a ≠ 0`, `0 < z₀`,
`|F(t, z)| ≤ 𝓕` on `0 ≤ t ≤ z ≤ z₀`, and
$1 + \frac{1}{2} \int_0^{z_0} f(\xi) K(\xi)\,d\xi \neq 0$, `axialPropagatorSolution` solves
`IsAxialRescaledBVP` and is the unique solution on `[0, z₀]`. -/
theorem existsUnique_isAxialRescaledBVP_of_fredholmNonzero {q g₅ m_q σ a z₀ 𝓕 : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀)
    (h𝓕 : ∀ t z, 0 ≤ t → t ≤ z → z ≤ z₀ → |volterraKernelF q g₅ m_q σ a t z| ≤ 𝓕)
    (hFred : 1 + (1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..z₀,
      axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a z₀ ξ ≠ 0) :
    IsAxialRescaledBVP q g₅ m_q σ a z₀ (axialPropagatorSolution q g₅ m_q σ a z₀) ∧
    ∀ A : ℝ → ℝ, IsAxialRescaledBVP q g₅ m_q σ a z₀ A →
      Set.EqOn A (axialPropagatorSolution q g₅ m_q σ a z₀) (Set.Icc 0 z₀) := by
  refine ⟨isAxialRescaledBVP_axialPropagatorSolution hq ha hz₀ hFred, fun A hBVP ↦ ?_⟩
  have hBVP' := hBVP
  rw [isAxialRescaledBVP_iff] at hBVP'
  have hProp :
      ∀ t ∈ Set.Icc 0 z₀,
        A t = (1 - (1 / 2 : ℝ) * ∫ η in (0 : ℝ)..z₀, axialPotential q g₅ m_q σ a η * A η) *
          fredholmKernelK q g₅ m_q σ a z₀ t :=
    fun t ht ↦ eq_const_mul_fredholmKernelK_of_iterBound hq ha hz₀ h𝓕 hBVP ht
  exact (eqOn_axialPropagatorSolution_of_const_mul hq ha hz₀ hBVP'.2.2.2.1 hProp).2

/-- Unconditional existence and uniqueness theorem for `IsAxialRescaledBVP`: eliminating the
auxiliary bound `𝓕` via `explicitKernelBound`, when `q ≠ 0`, `a ≠ 0`, `0 < z₀`, and
$1 + \frac{1}{2} \int_0^{z_0} f(\xi) K(\xi)\,d\xi \neq 0$, `axialPropagatorSolution` solves
`IsAxialRescaledBVP` and is the unique solution on `[0, z₀]`. -/
theorem existsUnique_isAxialRescaledBVP_unconditional {q g₅ m_q σ a z₀ : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀)
    (hFred : 1 + (1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..z₀,
      axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a z₀ ξ ≠ 0) :
    IsAxialRescaledBVP q g₅ m_q σ a z₀ (axialPropagatorSolution q g₅ m_q σ a z₀) ∧
    ∀ A : ℝ → ℝ, IsAxialRescaledBVP q g₅ m_q σ a z₀ A →
      Set.EqOn A (axialPropagatorSolution q g₅ m_q σ a z₀) (Set.Icc 0 z₀) :=
  existsUnique_isAxialRescaledBVP_of_fredholmNonzero hq ha hz₀
    (fun t z ht htz hz ↦
      abs_volterraKernelF_le_explicitKernelBound (t := t) (z := z) hq ha hz₀ ht htz hz)
    hFred

/-- Fredholm-alternative solvability characterization for `IsAxialRescaledBVP`: for `q ≠ 0`,
`a ≠ 0`, and `0 < z₀`, a solution exists on `[0, z₀]` if and only if
$1 + \frac{1}{2} \int_0^{z_0} f(\xi) K(\xi)\,d\xi \neq 0$. -/
theorem exists_isAxialRescaledBVP_iff {q g₅ m_q σ a z₀ : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀) :
    (∃ A : ℝ → ℝ, IsAxialRescaledBVP q g₅ m_q σ a z₀ A) ↔
      1 + (1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..z₀,
        axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a z₀ ξ ≠ 0 :=
  ⟨fun ⟨A, hBVP⟩ ↦
      (eqOn_axialPropagatorSolution_of_isAxialRescaledBVP (A := A) hq ha hz₀ hBVP).1,
   fun hFred ↦
     ⟨axialPropagatorSolution q g₅ m_q σ a z₀,
       isAxialRescaledBVP_axialPropagatorSolution hq ha hz₀ hFred⟩⟩

/-- Physical-coordinate existence theorem: for `0 < q`, `a ≠ 0`, `0 < z_m`, and
$1 + \frac{1}{2} \int_0^{q z_m} f(\xi) K(\xi)\,d\xi \neq 0$,
`axialPropagatorSolution q g₅ m_q σ a (q * z_m)` solves `IsAxialOriginalBVP` on `[0, z_m]`. -/
theorem isAxialOriginalBVP_axialPropagatorSolution {q g₅ m_q σ a z_m : ℝ}
    (hq : 0 < q) (ha : a ≠ 0) (hzm : 0 < z_m)
    (hFred : 1 + (1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..(q * z_m),
      axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a (q * z_m) ξ ≠ 0) :
    IsAxialOriginalBVP q g₅ m_q σ a z_m (axialPropagatorSolution q g₅ m_q σ a (q * z_m)) :=
  (isAxialRescaledBVP_iff_isAxialOriginalBVP hq ha hzm _).mp
    (isAxialRescaledBVP_axialPropagatorSolution hq.ne' ha (mul_pos hq hzm) hFred)

/-- Physical-coordinate uniqueness and necessity of the Fredholm condition: any solution `A` of
`IsAxialOriginalBVP` on `[0, z_m]` forces the Fredholm denominator at `z₀ = q * z_m` to be
nonzero and agrees with `axialPropagatorSolution q g₅ m_q σ a (q * z_m)` in the physical
coordinate `z ↦ A (q * z)` throughout `[0, z_m]`. -/
theorem eqOn_axialPropagatorSolution_of_isAxialOriginalBVP {q g₅ m_q σ a z_m : ℝ}
    (hq : 0 < q) (ha : a ≠ 0) (hzm : 0 < z_m) {A : ℝ → ℝ}
    (hBVP : IsAxialOriginalBVP q g₅ m_q σ a z_m A) :
    (1 + (1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..(q * z_m),
      axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a (q * z_m) ξ ≠ 0) ∧
    Set.EqOn (fun z ↦ A (q * z))
      (fun z ↦ axialPropagatorSolution q g₅ m_q σ a (q * z_m) (q * z)) (Set.Icc 0 z_m) := by
  have hRes : IsAxialRescaledBVP q g₅ m_q σ a (q * z_m) A :=
    (isAxialRescaledBVP_iff_isAxialOriginalBVP hq ha hzm A).mpr hBVP
  obtain ⟨hFred, hEqOn⟩ :=
    eqOn_axialPropagatorSolution_of_isAxialRescaledBVP hq.ne' ha (mul_pos hq hzm) hRes
  refine ⟨hFred, fun z hz ↦ hEqOn ⟨mul_nonneg hq.le hz.1, mul_le_mul_of_nonneg_left hz.2 hq.le⟩⟩

/-- Physical-coordinate existence and uniqueness theorem on `[0, z_m]` for `0 < q`, `a ≠ 0`,
`0 < z_m`, and $1 + \frac{1}{2} \int_0^{q z_m} f(\xi) K(\xi)\,d\xi \neq 0$. -/
theorem existsUnique_isAxialOriginalBVP_of_fredholmNonzero {q g₅ m_q σ a z_m : ℝ}
    (hq : 0 < q) (ha : a ≠ 0) (hzm : 0 < z_m)
    (hFred : 1 + (1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..(q * z_m),
      axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a (q * z_m) ξ ≠ 0) :
    IsAxialOriginalBVP q g₅ m_q σ a z_m (axialPropagatorSolution q g₅ m_q σ a (q * z_m)) ∧
    ∀ A : ℝ → ℝ, IsAxialOriginalBVP q g₅ m_q σ a z_m A →
      Set.EqOn (fun z ↦ A (q * z))
        (fun z ↦ axialPropagatorSolution q g₅ m_q σ a (q * z_m) (q * z)) (Set.Icc 0 z_m) :=
  ⟨isAxialOriginalBVP_axialPropagatorSolution hq ha hzm hFred,
   fun A hBVP ↦ (eqOn_axialPropagatorSolution_of_isAxialOriginalBVP (A := A) hq ha hzm hBVP).2⟩

/-- Fredholm-alternative solvability characterization for `IsAxialOriginalBVP`: for `0 < q`,
`a ≠ 0`, and `0 < z_m`, a solution exists on `[0, z_m]` if and only if
$1 + \frac{1}{2} \int_0^{q z_m} f(\xi) K(\xi)\,d\xi \neq 0$. -/
theorem exists_isAxialOriginalBVP_iff {q g₅ m_q σ a z_m : ℝ}
    (hq : 0 < q) (ha : a ≠ 0) (hzm : 0 < z_m) :
    (∃ A : ℝ → ℝ, IsAxialOriginalBVP q g₅ m_q σ a z_m A) ↔
      1 + (1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..(q * z_m),
        axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a (q * z_m) ξ ≠ 0 := by
  simp_rw [← isAxialRescaledBVP_iff_isAxialOriginalBVP hq ha hzm]
  exact exists_isAxialRescaledBVP_iff hq.ne' ha (mul_pos hq hzm)

end Papers.arxiv_2605_03070
