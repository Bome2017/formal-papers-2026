module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Alexandrov, Albrecht Klemm, Boris
   Pioline, "Large Order Enumerative Geometry, Black Holes and Black Rings", arXiv:2605.19552
   (v3), https://arxiv.org/abs/2605.19552, DOI: https://doi.org/10.21468/SciPostPhys.21.5.118.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LogCosine
public import PaperLib.Analysis.SpecialFunctions.StirlingExpansion
public import PaperLib.Analysis.SpecialFunctions.TrigBernoulliReciprocal
public import PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2605_19552.Defs
public import Papers.arxiv_2605_19552.PeriodsAndMulticovering

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conifold Branch Asymptotics, Laplace Resummation, and Fixed-Genus GV Asymptotics

Formalization of Section 2 (§2.3) of `arXiv:2605.19552v3`:
1. Conifold asymptotics: `δ(x) ~ -Ax/log(Ax)` (`\eqref{eq:deltax}`), `κ_{ttt}`, `κ_{t_c t_c t_c}`,
   and genus-`1` derivative `∂_t ℱ₁ / (2π i) ~ 1 / (12 x)` (`\eqref{eqf1}`–`\eqref{eq:asymg1}`).
2. Laplace resummation `\eqref{eq:resum}`, multicover dominance `GW_d^{(g)} ~ GV_d^{(g)}`
   (`\eqref{asympGVg}`), Erratum 1 (`\eqref{aggrowth}`), and `\eqref{ag-largeg}`.

## Main declarations
- `conifoldPeriodLead`, `conifoldIntegralLead`, `conifoldDelta`, `kappaTTT_conifold_asymp_x`,
  `conifold_genus1_deriv_asymp_x`, `laplaceLogPow_isEquivalent`,
  `multicoverGWFromGV_isEquivalent_gv`, `erratum_gvAsympCoeffUnrepaired_zero_lt_zero`,
  `gvAsympCoeff_isEquivalent_atTop`.

## Source correspondence

- `DTgrowthpap_v3.tex` (`arXiv:2605.19552v3`), `\eqref{asympGVg}`,
  `\eqref{Transitionmatrix}`–`\eqref{ag-largeg}`.

## Formalization notes
- `\eqref{aggrowth}` / `\eqref{allgenusleading}` (`DTgrowthpap_v3.tex`, §2.3): omitting `|·|`
  around `(2g - 1)` yields `gvAsympCoeffUnrepaired V 0 = -(2π / V)² < 0`.
-/

public section

namespace Papers.arxiv_2605_19552

open Asymptotics Filter MeasureTheory
open scoped Topology

/-! ### 4. Conifold Branch Asymptotics, Inversion `δ(x)`, `κ_{ttt}`, and `κ_{t_c t_c t_c}` -/

section ConifoldAsymptotics

/-- Leading conifold Frobenius period vector `ϖ^{(c)}_{lead}(δ) = (1, δ, δ², δ log δ)`. -/
@[expose] noncomputable def conifoldPeriodLead (δ : ℝ) : Fin 4 → ℂ :=
  ![1, (δ : ℂ), (δ : ℂ) ^ 2, ((δ * Real.log δ : ℝ) : ℂ)]

/-- Definitional unfolding of `conifoldPeriodLead`. -/
theorem conifoldPeriodLead_def (δ : ℝ) :
    conifoldPeriodLead δ = ![1, (δ : ℂ), (δ : ℂ) ^ 2, ((δ * Real.log δ : ℝ) : ℂ)] := rfl

/-- Leading integral periods `Π^{(c)}_{lead}(δ) = T^{(c)} ϖ^{(c)}_{lead}(δ)`
(`\eqref{Transitionmatrix}`). -/
@[expose] noncomputable def conifoldIntegralLead (M : HypergeometricCYModel)
    (aPlus aMinus b c d ePlus eMinus wPlus wMinus : ℝ) (δ : ℝ) : Fin 4 → ℂ :=
  Matrix.mulVec (conifoldTransMatrix M aPlus aMinus b c d ePlus eMinus wPlus wMinus)
    (conifoldPeriodLead δ)

/-- Definitional unfolding of `conifoldIntegralLead`. -/
theorem conifoldIntegralLead_def (M : HypergeometricCYModel)
    (aPlus aMinus b c d ePlus eMinus wPlus wMinus δ : ℝ) :
    conifoldIntegralLead M aPlus aMinus b c d ePlus eMinus wPlus wMinus δ =
      Matrix.mulVec (conifoldTransMatrix M aPlus aMinus b c d ePlus eMinus wPlus wMinus)
        (conifoldPeriodLead δ) := rfl

/-- At `δ = 0`, `F₀ = 0` and `t(μ) = X¹ / X⁰ = i w⁺ / b` (`\eqref{tmu}`). -/
theorem conifold_flatCoord_at_zero (M : HypergeometricCYModel)
    (aPlus aMinus b c d ePlus eMinus wPlus wMinus : ℝ) (hb : b ≠ 0) :
    let P0 := conifoldIntegralLead M aPlus aMinus b c d ePlus eMinus wPlus wMinus 0
    P0 0 = 0 ∧ P0 3 / P0 2 = Complex.I * ((wPlus / b : ℝ) : ℂ) := by
  intro P0; have hpi : P0 0 = 0 ∧ P0 2 = -Complex.I * (b : ℂ) ∧ P0 3 = (wPlus : ℂ) := by
    dsimp only [P0]; refine ⟨?_, ?_, ?_⟩ <;> simp [conifoldIntegralLead_def,
      conifoldTransMatrix_def, conifoldPeriodLead_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  refine ⟨hpi.1, ?_⟩; rw [hpi.2.1, hpi.2.2, Complex.ofReal_div]
  field_simp [Complex.ofReal_ne_zero.mpr hb, Complex.I_ne_zero]; rw [Complex.I_sq]; ring

/-- Leading expansion `\eqref{1162}`: `t(δ) - i V ~ -(2π i / b) V √κ δ log δ` as `δ → 0⁺`. -/
theorem conifold_flatCoord_sub_asymp (M : HypergeometricCYModel)
    (aPlus aMinus b c d ePlus eMinus wPlus wMinus : ℝ) (hb : b ≠ 0) (hw : wPlus ≠ 0) :
    let piVec := conifoldIntegralLead M aPlus aMinus b c d ePlus eMinus wPlus wMinus
    let V : ℝ := wPlus / b
    (fun δ : ℝ ↦ piVec δ 3 / piVec δ 2 - Complex.I * (V : ℂ)) ~[𝓝[>] (0 : ℝ)]
      fun δ ↦ -((2 * (Real.pi : ℂ) * Complex.I / (b : ℂ)) * (V : ℂ) *
        (Real.sqrt (M.kappa : ℝ) : ℂ)) * ((δ * Real.log δ : ℝ) : ℂ) := by
  intro piVec V
  have hsk : (Real.sqrt (M.kappa : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Int.cast_pos.mpr M.kappa_pos)).ne'
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hwC : (wPlus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  have hX0 (δ : ℝ) : piVec δ 2 = -Complex.I * (b : ℂ) + Complex.I * (c : ℂ) * (δ : ℂ) -
      Complex.I * (d : ℂ) * (δ : ℂ) ^ 2 -
      2 * (Real.pi : ℂ) * Complex.I * (Real.sqrt (M.kappa : ℝ) : ℂ) *
        ((δ * Real.log δ : ℝ) : ℂ) := by
    dsimp only [piVec]
    simp [conifoldIntegralLead_def, conifoldTransMatrix_def, conifoldPeriodLead_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  have hX1 (δ : ℝ) : piVec δ 3 =
      (wPlus : ℂ) + (aPlus : ℂ) * (δ : ℂ) - (ePlus : ℂ) * (δ : ℂ) ^ 2 := by
    dsimp only [piVec]
    simp [conifoldIntegralLead_def, conifoldTransMatrix_def, conifoldPeriodLead_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  have hid : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) :=
    Filter.tendsto_id.mono_left nhdsWithin_le_nhds
  have hml0 : Tendsto (fun δ : ℝ ↦ δ * Real.log δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_mul_log.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  have hX0_lim : Tendsto (fun δ : ℝ ↦ piVec δ 2) (𝓝[>] 0) (𝓝 (-Complex.I * (b : ℂ))) := by
    simp_rw [hX0]
    have hc0 := Complex.continuous_ofReal.continuousAt.tendsto.comp hid
    have hml := Complex.continuous_ofReal.continuousAt.tendsto.comp hml0
    simpa using (((tendsto_const_nhds.add (tendsto_const_nhds.mul hc0)).sub
      (tendsto_const_nhds.mul (hc0.pow 2))).sub (tendsto_const_nhds.mul hml))
  have hX0_ne := hX0_lim.eventually_ne (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hbC)
  have hinv_log := Real.tendsto_log_nhdsGT_zero.inv_tendsto_atBot
  have hden_ne : ∀ᶠ δ : ℝ in 𝓝[>] 0, (δ * Real.log δ : ℝ) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin, Real.tendsto_log_nhdsGT_zero.eventually_ne_atBot 0]
      with δ hδ hl using mul_ne_zero (Set.mem_Ioi.mp hδ).ne' hl
  let K : ℂ := -((2 * (Real.pi : ℂ) * Complex.I / (b : ℂ)) * (V : ℂ) *
    (Real.sqrt (M.kappa : ℝ) : ℂ))
  have hK : K ≠ 0 := by
    dsimp [K, V]; rw [Complex.ofReal_div]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero
      (div_ne_zero (mul_ne_zero h2pi Complex.I_ne_zero) hbC) (div_ne_zero hwC hbC)) hsk)
  rw [Asymptotics.isEquivalent_iff_exists_eq_mul]
  refine ⟨fun δ ↦ (piVec δ 3 / piVec δ 2 - Complex.I * (V : ℂ)) / (K * ((δ * Real.log δ : ℝ) : ℂ)),
    ?_, ?_⟩
  · have hratio : (fun δ : ℝ ↦ (piVec δ 3 / piVec δ 2 - Complex.I * (V : ℂ)) /
        (K * ((δ * Real.log δ : ℝ) : ℂ))) =ᶠ[𝓝[>] 0]
        fun δ ↦ (((b : ℂ) * (aPlus : ℂ) + (wPlus : ℂ) * (c : ℂ)) * ((Real.log δ)⁻¹ : ℂ) -
            ((b : ℂ) * (ePlus : ℂ) + (wPlus : ℂ) * (d : ℂ)) * ((δ * (Real.log δ)⁻¹ : ℝ) : ℂ) -
            2 * (Real.pi : ℂ) * (wPlus : ℂ) * (Real.sqrt (M.kappa : ℝ) : ℂ)) /
          ((b : ℂ) * piVec δ 2 * K) := by
      filter_upwards [hX0_ne, hden_ne] with δ h2 hdl
      have hml_ne : ((δ * Real.log δ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdl
      have hl_ne : (Real.log δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (right_ne_zero_of_mul hdl)
      have hδ_ne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (left_ne_zero_of_mul hdl)
      rw [div_eq_div_iff (mul_ne_zero hK hml_ne) (mul_ne_zero (mul_ne_zero hbC h2) hK)]
      have hleft : (piVec δ 3 / piVec δ 2 - Complex.I * (V : ℂ)) * ((b : ℂ) * piVec δ 2 * K) =
          (piVec δ 3 * (b : ℂ) - Complex.I * (wPlus : ℂ) * piVec δ 2) * K := by
        dsimp [V]; rw [Complex.ofReal_div]; field_simp [hbC, h2]
      rw [hleft, hX1 δ, hX0 δ]; dsimp [K, V]; rw [Complex.ofReal_div]
      push_cast; field_simp [hbC, hl_ne, hδ_ne]; ring_nf; simp [Complex.I_sq]
    have hinvC := Complex.continuous_ofReal.continuousAt.tendsto.comp hinv_log
    have hd_inv : Tendsto (fun δ : ℝ ↦ ((δ * (Real.log δ)⁻¹ : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (by simpa using hid.mul hinv_log)
    have hnum_lim : Tendsto (fun δ ↦
        ((b : ℂ) * (aPlus : ℂ) + (wPlus : ℂ) * (c : ℂ)) * ((Real.log δ)⁻¹ : ℂ) -
          ((b : ℂ) * (ePlus : ℂ) + (wPlus : ℂ) * (d : ℂ)) * ((δ * (Real.log δ)⁻¹ : ℝ) : ℂ) -
          2 * (Real.pi : ℂ) * (wPlus : ℂ) * (Real.sqrt (M.kappa : ℝ) : ℂ)) (𝓝[>] 0)
        (𝓝 (-(2 * (Real.pi : ℂ) * (wPlus : ℂ) * (Real.sqrt (M.kappa : ℝ) : ℂ)))) := by
      simpa using ((tendsto_const_nhds.mul hinvC).sub (tendsto_const_nhds.mul hd_inv)).sub
        tendsto_const_nhds
    have hden_val : (b : ℂ) * (-Complex.I * (b : ℂ)) * K =
        -(2 * (Real.pi : ℂ) * (wPlus : ℂ) * (Real.sqrt (M.kappa : ℝ) : ℂ)) := by
      dsimp [K, V]; rw [Complex.ofReal_div]; field_simp [hbC]; simp [Complex.I_sq]
    have hden_ne' : (b : ℂ) * (-Complex.I * (b : ℂ)) * K ≠ 0 := by
      rw [hden_val]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h2pi hwC) hsk)
    have hden_lim : Tendsto (fun δ ↦ (b : ℂ) * piVec δ 2 * K) (𝓝[>] 0)
        (𝓝 ((b : ℂ) * (-Complex.I * (b : ℂ)) * K)) :=
      (tendsto_const_nhds.mul hX0_lim).mul tendsto_const_nhds
    have hdiv := hnum_lim.div hden_lim hden_ne'
    rw [hden_val] at hdiv
    rw [div_self (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h2pi hwC) hsk))] at hdiv
    exact (tendsto_congr' hratio).mpr hdiv
  · filter_upwards [hden_ne] with δ hdl
    simp only [Pi.mul_apply]
    exact (div_mul_cancel₀ _ (mul_ne_zero hK (Complex.ofReal_ne_zero.mpr hdl))).symm

/-- Leading coordinate `x(δ) = 2π Im(t(δ) - i V) ~ -((2π)² / b) V √κ δ log δ`
(`\eqref{eq:leadingconifold}`). -/
theorem conifold_x_asymp (M : HypergeometricCYModel)
    (aPlus aMinus b c d ePlus eMinus wPlus wMinus : ℝ) (hb : b ≠ 0) (hw : wPlus ≠ 0) :
    let piVec := conifoldIntegralLead M aPlus aMinus b c d ePlus eMinus wPlus wMinus
    let V : ℝ := wPlus / b
    (fun δ : ℝ ↦ 2 * Real.pi * (piVec δ 3 / piVec δ 2 - Complex.I * (V : ℂ)).im) ~[𝓝[>] (0 : ℝ)]
      fun δ ↦ -((2 * Real.pi) ^ 2 / b) * V * Real.sqrt (M.kappa : ℝ) * (δ * Real.log δ) := by
  intro piVec V
  obtain ⟨φ, hφ_lim, hφ_eq⟩ := Asymptotics.isEquivalent_iff_exists_eq_mul.mp
    (conifold_flatCoord_sub_asymp M aPlus aMinus b c d ePlus eMinus wPlus wMinus hb hw)
  rw [Asymptotics.isEquivalent_iff_exists_eq_mul]
  refine ⟨fun δ ↦ (φ δ).re,
    (Complex.continuous_re.continuousAt.tendsto.comp hφ_lim).trans (by simp), ?_⟩
  filter_upwards [hφ_eq] with δ hδ
  have him : (-((2 * (Real.pi : ℂ) * Complex.I / (b : ℂ)) * (V : ℂ) *
      (Real.sqrt (M.kappa : ℝ) : ℂ)) * ((δ * Real.log δ : ℝ) : ℂ)) = Complex.I *
      ((-((2 * Real.pi / b) * V * Real.sqrt (M.kappa : ℝ) * (δ * Real.log δ)) : ℝ) : ℂ) := by
    push_cast; ring
  simp only [Pi.mul_apply] at hδ ⊢; rw [hδ, him, Complex.mul_im]; simp; ring

private lemma strictMonoOn_neg_mul_log :
    StrictMonoOn (fun δ : ℝ ↦ -δ * Real.log δ) (Set.Ioc 0 (Real.exp (-1))) := by
  intro x hx y hy hxy
  have h := Real.mul_log_strictAntiOn ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩ hxy
  linarith

/-- Unique branch existence for `\eqref{eq:deltax}` on `(0, e⁻¹]`. -/
theorem existsUnique_delta_mul_log_eq {A x : ℝ} (hA : 0 < A)
    (hx0 : 0 < x) (hx1 : x ≤ Real.exp (-1) / A) :
    ∃! δ ∈ Set.Ioc 0 (Real.exp (-1)), δ * Real.log δ = -A * x := by
  have hax : 0 < A * x := mul_pos hA hx0
  have hax_le : A * x ≤ Real.exp (-1) := (le_div_iff₀' hA).mp hx1
  let f : ℝ → ℝ := fun δ ↦ -(δ * Real.log δ)
  have hf_mem : A * x ∈ Set.Icc (f 0) (f (Real.exp (-1))) := by
    dsimp only [f]
    simp only [zero_mul, neg_zero, Real.log_exp, mul_neg, mul_one, neg_neg, Set.mem_Icc]
    exact ⟨hax.le, hax_le⟩
  obtain ⟨δ, hδ_mem, hδ_eq⟩ := intermediate_value_Icc (Real.exp_pos (-1)).le
    Real.continuous_mul_log.neg.continuousOn hf_mem
  have hδ0 : δ ≠ 0 := by
    intro h; subst h; simp only [Pi.neg_apply, zero_mul, neg_zero] at hδ_eq; linarith
  refine ⟨δ, ⟨⟨lt_of_le_of_ne hδ_mem.1 hδ0.symm, hδ_mem.2⟩,
      by linarith [show f δ = A * x from hδ_eq]⟩,
    fun y hy ↦ strictMonoOn_neg_mul_log.injOn hy.1 ⟨lt_of_le_of_ne hδ_mem.1 hδ0.symm, hδ_mem.2⟩ ?_⟩
  simp only [neg_mul]; linarith [hy.2, show f δ = A * x from hδ_eq]

/-- Conifold branch inversion `δ(A, x) ∈ (0, e⁻¹]` solving `δ log δ = -A x`
(`\eqref{eq:deltax}`). -/
noncomputable def conifoldDelta (A x : ℝ) : ℝ := by
  classical
  exact if h : 0 < A ∧ 0 < x ∧ x ≤ Real.exp (-1) / A then
    (existsUnique_delta_mul_log_eq h.1 h.2.1 h.2.2).choose else 0

/-- Interval membership and equation `conifoldDelta A x * log (conifoldDelta A x) = -A x`. -/
theorem conifoldDelta_mem_and_eq {A x : ℝ} (hA : 0 < A) (hx0 : 0 < x)
    (hx1 : x ≤ Real.exp (-1) / A) :
    conifoldDelta A x ∈ Set.Ioc 0 (Real.exp (-1)) ∧
      conifoldDelta A x * Real.log (conifoldDelta A x) = -A * x := by
  classical
  have h : 0 < A ∧ 0 < x ∧ x ≤ Real.exp (-1) / A := ⟨hA, hx0, hx1⟩
  dsimp [conifoldDelta]; split_ifs; exact (existsUnique_delta_mul_log_eq hA hx0 hx1).choose_spec.1

/-- Positivity of `conifoldDelta A x` on `0 < x ≤ e⁻¹ / A`. -/
theorem conifoldDelta_pos {A x : ℝ} (hA : 0 < A) (hx0 : 0 < x) (hx1 : x ≤ Real.exp (-1) / A) :
    0 < conifoldDelta A x := (conifoldDelta_mem_and_eq hA hx0 hx1).1.1

/-- `conifoldDelta A x → 0` as `x → 0⁺` for any `A > 0`. -/
theorem tendsto_conifoldDelta {A : ℝ} (hA : 0 < A) : Tendsto (conifoldDelta A) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let δ₀ : ℝ := min (ε / 2) (Real.exp (-1))
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hε) (Real.exp_pos (-1))
  have hδ₀_le : δ₀ ≤ Real.exp (-1) := min_le_right _ _
  have hlog_neg : Real.log δ₀ ≤ -1 := by
    rw [← Real.log_exp (-1)]; exact Real.log_le_log hδ₀_pos hδ₀_le
  let x₀ : ℝ := (-δ₀ * Real.log δ₀) / A
  have hx₀ : 0 < x₀ := div_pos (by nlinarith) hA
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (lt_min hx₀ (div_pos (Real.exp_pos (-1)) hA))]
    with x _ hx
  obtain ⟨hmem, heq⟩ := conifoldDelta_mem_and_eq hA hx.1 (hx.2.trans_le (min_le_right _ _)).le
  have hlt : -conifoldDelta A x * Real.log (conifoldDelta A x) < -δ₀ * Real.log δ₀ := by
    calc -conifoldDelta A x * Real.log (conifoldDelta A x) = A * x := by linarith
      _ < A * x₀ := mul_lt_mul_of_pos_left (hx.2.trans_le (min_le_left _ _)) hA
      _ = -δ₀ * Real.log δ₀ := by dsimp [x₀]; field_simp [hA.ne']
  have hδ_lt := (strictMonoOn_neg_mul_log.lt_iff_lt hmem ⟨hδ₀_pos, hδ₀_le⟩).mp hlt
  rw [Real.dist_eq, sub_zero, abs_of_pos hmem.1]
  exact hδ_lt.trans_le ((min_le_left _ _).trans (half_lt_self hε).le)

/-- General asymptotic branch inversion (`\eqref{eq:deltax}`): `δ log δ ~ -A x` implies
`log δ ~ log(Ax) ~ log x` and `δ ~ -A x / log(Ax)`. -/
theorem isEquivalent_of_mul_log_asymp {A : ℝ} (hA : 0 < A) {δ : ℝ → ℝ}
    (hδ_lim : Tendsto δ (𝓝[>] 0) (𝓝 0)) (hδ_pos : ∀ᶠ x in 𝓝[>] 0, 0 < δ x)
    (hmul : (fun x ↦ δ x * Real.log (δ x)) ~[𝓝[>] 0] fun x ↦ -A * x) :
    ((fun x ↦ Real.log (δ x)) ~[𝓝[>] 0] fun x ↦ Real.log (A * x)) ∧
    ((fun x ↦ Real.log (δ x)) ~[𝓝[>] 0] fun x ↦ Real.log x) ∧
    (δ ~[𝓝[>] 0] fun x ↦ -A * x / Real.log (A * x)) := by
  obtain ⟨φ, hφ_lim, hφ_eq⟩ := Asymptotics.isEquivalent_iff_exists_eq_mul.mp hmul
  have hlog_atBot : Tendsto (fun x ↦ Real.log (δ x)) (𝓝[>] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hδ_lim, hδ_pos⟩)
  have hlog_div : Tendsto (fun x ↦ Real.log (-Real.log (δ x)) / Real.log (δ x)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def, div_neg, neg_neg] using
      ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
        (tendsto_neg_atBot_atTop.comp hlog_atBot)).neg
  have hlog_φ : Tendsto (fun x ↦ Real.log (φ x) / Real.log (δ x)) (𝓝[>] 0) (𝓝 0) := by
    have hφ1 : Tendsto (fun x ↦ Real.log (φ x)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hφ_lim
    simpa [div_eq_mul_inv] using hφ1.mul hlog_atBot.inv_tendsto_atBot
  have hratio_eq : (fun x ↦ Real.log (A * x) / Real.log (δ x)) =ᶠ[𝓝[>] 0] fun x ↦
      1 + Real.log (-Real.log (δ x)) / Real.log (δ x) - Real.log (φ x) / Real.log (δ x) := by
    filter_upwards [self_mem_nhdsWithin, hδ_pos, hδ_lim.eventually (Iio_mem_nhds one_pos),
      hφ_lim.eventually (Ioi_mem_nhds one_pos), hφ_eq] with x hx hdp hdl1 hφp hfeq
    have hln : Real.log (δ x) < 0 := Real.log_neg hdp hdl1
    have hprod : δ x * (-Real.log (δ x)) = φ x * (A * x) := by
      simp only [Pi.mul_apply] at hfeq; linarith
    have hlog_eq : Real.log (δ x) + Real.log (-Real.log (δ x)) =
        Real.log (φ x) + Real.log (A * x) := by
      rw [← Real.log_mul hdp.ne' (neg_pos.mpr hln).ne', hprod,
        Real.log_mul hφp.ne' (mul_pos hA hx).ne']
    field_simp [hln.ne]; linarith
  have hlog_ratio : Tendsto (fun x ↦ Real.log (δ x) / Real.log (A * x)) (𝓝[>] 0) (𝓝 1) := by
    have hlim1 : Tendsto (fun x ↦ Real.log (A * x) / Real.log (δ x)) (𝓝[>] 0) (𝓝 1) :=
      (tendsto_congr' hratio_eq).mpr (by simpa using (tendsto_const_nhds.add hlog_div).sub hlog_φ)
    simpa using (hlim1.inv₀ one_ne_zero).congr fun x ↦ inv_div _ _
  have hlogA_x : (fun x ↦ Real.log (A * x)) ~[𝓝[>] 0] Real.log := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one
      (Real.tendsto_log_nhdsGT_zero.eventually_ne_atBot 0)]
    have h1 : (fun x ↦ Real.log (A * x) / Real.log x) =ᶠ[𝓝[>] 0]
        fun x ↦ Real.log A * (Real.log x)⁻¹ + 1 := by
      filter_upwards [self_mem_nhdsWithin, Real.tendsto_log_nhdsGT_zero.eventually_ne_atBot 0]
        with x hx hl0
      rw [Real.log_mul hA.ne' (Set.mem_Ioi.mp hx).ne', add_div, div_self hl0, div_eq_mul_inv]
    exact (tendsto_congr' h1).mpr (by
      simpa using (tendsto_const_nhds.mul Real.tendsto_log_nhdsGT_zero.inv_tendsto_atBot).add
        (tendsto_const_nhds (x := (1 : ℝ))))
  have hAx_lim : Tendsto (fun x ↦ A * x) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(by
      have h0 : Tendsto (fun x : ℝ ↦ A * x) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := A)).mul
          (Filter.tendsto_id (α := ℝ).mono_left
            (nhdsWithin_le_nhds : 𝓝[Set.Ioi (0 : ℝ)] 0 ≤ 𝓝 0))
      exact h0),
      by filter_upwards [self_mem_nhdsWithin] with x hx; exact mul_pos hA hx⟩
  have hlog_eqv : (fun x ↦ Real.log (δ x)) ~[𝓝[>] 0] fun x ↦ Real.log (A * x) :=
    (Asymptotics.isEquivalent_iff_tendsto_one
      ((Real.tendsto_log_nhdsGT_zero.comp hAx_lim).eventually_ne_atBot 0)).mpr hlog_ratio
  refine ⟨hlog_eqv, hlog_eqv.trans hlogA_x, (hmul.div hlog_eqv).congr_left ?_⟩
  filter_upwards [hlog_atBot.eventually_ne_atBot 0] with x hl
  simp only [Pi.div_apply, mul_div_cancel_right₀ _ hl]

/-- Conifold branch inversion `\eqref{eq:deltax}` for `conifoldDelta A`. -/
theorem conifoldDelta_isEquivalent {A : ℝ} (hA : 0 < A) :
    ((fun x ↦ Real.log (conifoldDelta A x)) ~[𝓝[>] 0] Real.log) ∧
    (conifoldDelta A ~[𝓝[>] 0] fun x ↦ -A * x / Real.log (A * x)) := by
  have hsmall : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ≤ Real.exp (-1) / A := by
    filter_upwards [Ioc_mem_nhdsGT (div_pos (Real.exp_pos (-1)) hA)] with x hx; exact hx.2
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < conifoldDelta A x := by
    filter_upwards [self_mem_nhdsWithin, hsmall] with x hx0 hx1; exact conifoldDelta_pos hA hx0 hx1
  have hmul : (fun x ↦ conifoldDelta A x * Real.log (conifoldDelta A x)) ~[𝓝[>] 0]
      fun x ↦ -A * x := Filter.EventuallyEq.isEquivalent (by
    filter_upwards [self_mem_nhdsWithin, hsmall] with x hx0 hx1
    exact (conifoldDelta_mem_and_eq hA hx0 hx1).2)
  obtain ⟨_, hl, hd⟩ := isEquivalent_of_mul_log_asymp hA (tendsto_conifoldDelta hA) hpos hmul
  exact ⟨hl, hd⟩

/-- Conifold-point leading Yukawa coupling `\eqref{eq:A0t}` in `δ → 0⁺`. -/
theorem kappaTTT_conifold_asymp_delta (M : HypergeometricCYModel)
    {b wPlus : ℝ} (hb : b ≠ 0) (hw : wPlus ≠ 0)
    {X0 dtdz : ℝ → ℂ} (hX0 : X0 ~[𝓝[>] (0 : ℝ)] fun _ ↦ -Complex.I * (b : ℂ))
    (hdtdz : dtdz ~[𝓝[>] (0 : ℝ)] fun δ ↦
      (2 * (Real.pi : ℂ) * Complex.I * (M.muInv : ℂ) / (b : ℂ)) *
        ((wPlus / b : ℝ) : ℂ) * (Real.sqrt (M.kappa : ℝ) : ℂ) * (Real.log δ : ℂ)) :
    (fun δ : ℝ ↦ (1 / X0 δ) ^ 2 * (dtdz δ)⁻¹ ^ 3 *
        kappaZZZClassical M ((M.muInv : ℂ)⁻¹ * (1 - (δ : ℂ)))) ~[𝓝[>] (0 : ℝ)]
      fun δ ↦ ((-(b / ((wPlus / b) ^ 3 * Real.sqrt (M.kappa : ℝ) *
        (δ * Real.log δ ^ 3))) : ℝ) : ℂ) := by
  have hk_pos : (0 : ℝ) < M.kappa := Int.cast_pos.mpr M.kappa_pos
  have hsk : (Real.sqrt (M.kappa : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hk_pos).ne'
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hwC : (wPlus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
  have hmu : (M.muInv : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr M.muInv_pos.ne'
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hkzzz : (fun δ : ℝ ↦ kappaZZZClassical M ((M.muInv : ℂ)⁻¹ * (1 - (δ : ℂ)))) ~[𝓝[>] (0 : ℝ)]
      fun δ ↦ (2 * (Real.pi : ℂ) * Complex.I) ^ 3 * (M.kappa : ℂ) /
        (((M.muInv : ℂ)⁻¹) ^ 3 * (δ : ℂ)) := by
    rw [Asymptotics.isEquivalent_iff_exists_eq_mul]
    refine ⟨fun δ ↦ ((1 - (δ : ℂ)) ^ 3)⁻¹, ?_, ?_⟩
    · have hid : Tendsto (fun δ : ℝ ↦ (δ : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp
          (Filter.tendsto_id.mono_left nhdsWithin_le_nhds)
      simpa using ((tendsto_const_nhds.sub hid).pow 3).inv₀ (by norm_num : ((1 : ℂ) - 0) ^ 3 ≠ 0)
    · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos] with δ hδ0 hδ1
      have h1d : (1 - (δ : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hδ1.2.ne')
      have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hδ0).ne'
      simp only [Pi.mul_apply, kappaZZZClassical_def]
      rw [show 1 - (M.muInv : ℂ) * ((M.muInv : ℂ)⁻¹ * (1 - (δ : ℂ))) = (δ : ℂ) by
        field_simp [hmu]; ring, mul_pow]
      field_simp [hmu, h1d, hδC]
  refine ((((Asymptotics.IsEquivalent.refl.div hX0).pow 2).mul (hdtdz.inv.pow 3)).mul
    hkzzz).trans (Filter.EventuallyEq.isEquivalent ?_)
  filter_upwards [self_mem_nhdsWithin, Real.tendsto_log_nhdsGT_zero.eventually_ne_atBot 0]
    with δ hδ0 hl0
  have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hδ0).ne'
  have hlC : (Real.log δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl0
  have hV : ((wPlus / b : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_div]; exact div_ne_zero hwC hbC
  have hksq : (Real.sqrt (M.kappa : ℝ) : ℂ) ^ 2 = (M.kappa : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hk_pos.le]; push_cast; rfl
  dsimp only [Pi.mul_apply, Pi.pow_apply, Pi.div_apply, Pi.inv_apply]
  simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul]
  field_simp [hbC, hV, hsk, hmu, h2pi, hδC, hlC, Complex.I_ne_zero]
  ring_nf; simp [Complex.I_sq, hksq]

/-- Conifold-point leading Yukawa coupling `\eqref{eq:A0t}` as `x → 0⁺`:
`κ_{ttt}(δ(x)) ~ (2π / V)² / (x (log x)²)`. -/
theorem kappaTTT_conifold_asymp_x (M : HypergeometricCYModel) {b wPlus : ℝ}
    (hb : 0 < b) (hw : 0 < wPlus)
    {X0 dtdz : ℝ → ℂ} (hX0 : X0 ~[𝓝[>] (0 : ℝ)] fun _ ↦ -Complex.I * (b : ℂ))
    (hdtdz : dtdz ~[𝓝[>] (0 : ℝ)] fun δ ↦
      (2 * (Real.pi : ℂ) * Complex.I * (M.muInv : ℂ) / (b : ℂ)) *
        ((wPlus / b : ℝ) : ℂ) * (Real.sqrt (M.kappa : ℝ) : ℂ) * (Real.log δ : ℂ)) :
    let V : ℝ := wPlus / b
    let A : ℝ := b / ((2 * Real.pi) ^ 2 * V * Real.sqrt (M.kappa : ℝ))
    let δ : ℝ → ℝ := conifoldDelta A
    (fun x : ℝ ↦ (1 / X0 (δ x)) ^ 2 * (dtdz (δ x))⁻¹ ^ 3 *
        kappaZZZClassical M ((M.muInv : ℂ)⁻¹ * (1 - (δ x : ℂ)))) ~[𝓝[>] (0 : ℝ)]
      fun x ↦ (((2 * Real.pi / V) ^ 2 / (x * Real.log x ^ 2) : ℝ) : ℂ) := by
  intro V A δ
  have hk_pos : (0 : ℝ) < M.kappa := Int.cast_pos.mpr M.kappa_pos
  have hV : 0 < V := div_pos hw hb
  have hA : 0 < A := div_pos hb (mul_pos (mul_pos (by positivity [Real.pi_pos]) hV)
    (Real.sqrt_pos.mpr hk_pos))
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < δ x := by
    filter_upwards [Ioc_mem_nhdsGT (div_pos (Real.exp_pos (-1)) hA)] with x hx
    exact conifoldDelta_pos hA hx.1 hx.2
  have hstep1 := (kappaTTT_conifold_asymp_delta M hb.ne' hw.ne' hX0 hdtdz).comp_tendsto
    (tendsto_nhdsWithin_iff.mpr ⟨tendsto_conifoldDelta hA, hpos⟩)
  have hmul : (fun x ↦ δ x * Real.log (δ x)) ~[𝓝[>] 0] fun x ↦ -A * x := by
    refine Filter.EventuallyEq.isEquivalent ?_
    filter_upwards [Ioc_mem_nhdsGT (div_pos (Real.exp_pos (-1)) hA)] with x hx
    exact (conifoldDelta_mem_and_eq hA hx.1 hx.2).2
  obtain ⟨hlog_A, hlog_x, hδ_eqv⟩ :=
    isEquivalent_of_mul_log_asymp hA (tendsto_conifoldDelta hA) hpos hmul
  have h2 : (fun x ↦ (-A * x / Real.log (A * x)) * Real.log x ^ 3) ~[𝓝[>] 0]
      fun x ↦ -A * x * Real.log x ^ 2 := by
    have hdiv := ((Asymptotics.IsEquivalent.refl (u := fun x ↦ -A * x)).div
      (hlog_A.symm.trans hlog_x)).mul (Asymptotics.IsEquivalent.refl (u := fun x ↦ Real.log x ^ 3))
    refine hdiv.trans (Filter.EventuallyEq.isEquivalent ?_)
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_ne_atBot 0] with x hl0
    dsimp only [Pi.div_apply, Pi.mul_apply]; field_simp [hl0]
  have hreal : (fun x ↦ -(b / (V ^ 3 * Real.sqrt (M.kappa : ℝ) * (δ x * Real.log (δ x) ^ 3))))
      ~[𝓝[>] 0] fun x ↦ (2 * Real.pi / V) ^ 2 / (x * Real.log x ^ 2) := by
    refine ((Asymptotics.IsEquivalent.refl.div
      (Asymptotics.IsEquivalent.refl.mul ((hδ_eqv.mul (hlog_x.pow 3)).trans h2))).neg).trans
      (Filter.EventuallyEq.isEquivalent ?_)
    filter_upwards [self_mem_nhdsWithin] with x _
    dsimp [A]; field_simp [hV.ne', Real.pi_ne_zero, (Real.sqrt_pos.mpr hk_pos).ne', hb.ne']
  obtain ⟨φ, hφ_lim, hφ_eq⟩ := Asymptotics.isEquivalent_iff_exists_eq_mul.mp hreal
  refine hstep1.trans (Asymptotics.isEquivalent_iff_exists_eq_mul.mpr ⟨fun x ↦ (φ x : ℂ),
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hφ_lim).trans (by simp), ?_⟩)
  filter_upwards [hφ_eq] with x hx
  dsimp only [V] at hx ⊢
  simpa [Function.comp_def, Pi.mul_apply, δ] using congrArg Complex.ofReal hx

/-- Conifold-frame Yukawa coupling `\eqref{1196}`: `κ_{t_c t_c t_c} ~ -1 / (2πi t_c)`. -/
theorem kappaTc_conifold_eq (M : HypergeometricCYModel) {b wPlus : ℝ} (hb : b ≠ 0) (hw : wPlus ≠ 0)
    {X0 varpi0 dtdDelta dtcdDelta kttt : ℝ → ℂ}
    (hX0 : X0 ~[𝓝[>] (0 : ℝ)] fun _ ↦ -Complex.I * (b : ℂ))
    (hvarpi0 : varpi0 ~[𝓝[>] (0 : ℝ)] fun _ ↦ (1 : ℂ))
    (hdtd : dtdDelta ~[𝓝[>] (0 : ℝ)] fun δ ↦
      -((2 * (Real.pi : ℂ) * Complex.I / (b : ℂ)) * ((wPlus / b : ℝ) : ℂ) *
        (Real.sqrt (M.kappa : ℝ) : ℂ) * (Real.log δ : ℂ)))
    (hdtcd : dtcdDelta ~[𝓝[>] (0 : ℝ)] fun _ ↦
      (2 * (Real.pi : ℂ) * Complex.I) ^ 2 * (Real.sqrt (M.kappa : ℝ) : ℂ))
    (hkttt : kttt ~[𝓝[>] (0 : ℝ)] fun δ ↦
      ((-(b / ((wPlus / b) ^ 3 * Real.sqrt (M.kappa : ℝ) * (δ * Real.log δ ^ 3))) : ℝ) : ℂ)) :
    (fun δ : ℝ ↦ (X0 δ / varpi0 δ) ^ 2 * (dtdDelta δ / dtcdDelta δ) ^ 3 * kttt δ) ~[𝓝[>] (0 : ℝ)]
      fun δ ↦ -1 / (2 * (Real.pi : ℂ) * Complex.I *
        ((2 * (Real.pi : ℂ) * Complex.I) ^ 2 * (Real.sqrt (M.kappa : ℝ) : ℂ) * (δ : ℂ))) := by
  have hk_pos : (0 : ℝ) < M.kappa := Int.cast_pos.mpr M.kappa_pos
  have hsk : (Real.sqrt (M.kappa : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hk_pos).ne'
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hwC : (wPlus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
  have hV : ((wPlus / b : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_div]; exact div_ne_zero hwC hbC
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine ((((hX0.div hvarpi0).pow 2).mul ((hdtd.div hdtcd).pow 3)).mul hkttt).trans
    (Filter.EventuallyEq.isEquivalent ?_)
  filter_upwards [self_mem_nhdsWithin, Real.tendsto_log_nhdsGT_zero.eventually_ne_atBot 0]
    with δ hδ0 hl0
  have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hδ0).ne'
  have hlC : (Real.log δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl0
  dsimp only [Pi.mul_apply, Pi.pow_apply, Pi.div_apply]
  simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul]
  field_simp [hbC, hV, hsk, h2pi, hδC, hlC]; ring_nf; simp [Complex.I_sq]

/-- Genus-`1` conifold-point free-energy derivative asymptotic (`\eqref{eqf1}`–`\eqref{1243}`,
`DTgrowthpap_v1.tex:1231–1244`): `(2π i)⁻¹ ∂_t log(δ^{-1/12}) = -(24π i δ (∂t/∂δ))⁻¹ ~ 1 / (12 x)`
as `x → 0⁺`, where all `V, b, κ, log x` factors cancel identically. -/
theorem conifold_genus1_deriv_asymp_x (M : HypergeometricCYModel) {b wPlus : ℝ}
    (hb : 0 < b) (hw : 0 < wPlus) {dtdDelta : ℝ → ℂ}
    (hdtd : dtdDelta ~[𝓝[>] (0 : ℝ)] fun δ ↦
      -((2 * (Real.pi : ℂ) * Complex.I / (b : ℂ)) * ((wPlus / b : ℝ) : ℂ) *
        (Real.sqrt (M.kappa : ℝ) : ℂ) * (Real.log δ : ℂ))) :
    let V : ℝ := wPlus / b
    let A : ℝ := b / ((2 * Real.pi) ^ 2 * V * Real.sqrt (M.kappa : ℝ))
    let δ : ℝ → ℝ := conifoldDelta A
    (fun x : ℝ ↦ -(1 : ℂ) / (24 * (Real.pi : ℂ) * Complex.I * (δ x : ℂ) * dtdDelta (δ x)))
      ~[𝓝[>] (0 : ℝ)] fun x ↦ ((1 / (12 * x) : ℝ) : ℂ) := by
  intro V A δ
  have hk_pos : (0 : ℝ) < M.kappa := Int.cast_pos.mpr M.kappa_pos
  have hV : 0 < V := div_pos hw hb
  have hA : 0 < A := div_pos hb (mul_pos (mul_pos (by positivity [Real.pi_pos]) hV)
    (Real.sqrt_pos.mpr hk_pos))
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < δ x := by
    filter_upwards [Ioc_mem_nhdsGT (div_pos (Real.exp_pos (-1)) hA)] with x hx
    exact conifoldDelta_pos hA hx.1 hx.2
  have hcomp := hdtd.comp_tendsto (tendsto_nhdsWithin_iff.mpr ⟨tendsto_conifoldDelta hA, hpos⟩)
  have hden := (Asymptotics.IsEquivalent.refl (u := fun x : ℝ ↦
    24 * (Real.pi : ℂ) * Complex.I * (δ x : ℂ))).mul hcomp
  refine ((Asymptotics.IsEquivalent.refl (u := fun _ : ℝ ↦ -(1 : ℂ))).div hden).trans
    (Filter.EventuallyEq.isEquivalent ?_)
  filter_upwards [Ioc_mem_nhdsGT (div_pos (Real.exp_pos (-1)) hA)] with x hx
  have hmem := conifoldDelta_mem_and_eq hA hx.1 hx.2
  have hdl : δ x * Real.log (δ x) = -A * x := hmem.2
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hVC : (V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV.ne'
  have hskC : (Real.sqrt (M.kappa : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hk_pos).ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  dsimp only [Pi.div_apply, Pi.mul_apply, Function.comp_def]
  have hdlC : (δ x : ℂ) * (Real.log (δ x) : ℂ) = -(A : ℂ) * (x : ℂ) := by
    exact_mod_cast hdl
  rw [show 24 * (Real.pi : ℂ) * Complex.I * (δ x : ℂ) *
        (-((2 * (Real.pi : ℂ) * Complex.I / (b : ℂ)) * (V : ℂ) *
          (Real.sqrt (M.kappa : ℝ) : ℂ) * (Real.log (δ x) : ℂ))) =
      -(24 * (Real.pi : ℂ) * Complex.I * ((2 * (Real.pi : ℂ) * Complex.I / (b : ℂ)) * (V : ℂ) *
        (Real.sqrt (M.kappa : ℝ) : ℂ))) * ((δ x : ℂ) * (Real.log (δ x) : ℂ)) by ring,
    hdlC]
  dsimp [A]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  field_simp [hx0, hbC, hVC, hskC, hpiC, Complex.I_ne_zero]
  ring_nf; simp [Complex.I_sq]

end ConifoldAsymptotics

/-! ### 5. Laplace Resummation, Erratum 1 Counterexample & Repair, and Large-`g` Growth -/

section LaplaceResummationAndAsymptotics

private lemma abs_log_le_mul_rpow_of_pos {ε u : ℝ} (hε : 0 < ε) (hu : 0 < u) :
    |Real.log u| ≤ if u ≤ 1 then ε⁻¹ * u ^ (-ε) else u := by
  split_ifs with hu1
  · rw [abs_of_nonpos (Real.log_nonpos hu.le hu1)]
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu (-ε))
    rw [Real.log_rpow hu (-ε)] at h1; rw [← div_eq_inv_mul]
    exact (le_div_iff₀' hε).mpr (by linarith)
  · rw [abs_of_nonneg (Real.log_nonneg (lt_of_not_ge hu1).le)]
    exact (Real.log_le_sub_one_of_pos hu).trans (by linarith)

/-- Integrability of `u^ρ (log u)^k e^{-u}` on `(0, ∞)` for `ρ > -1` and `k : ℕ`. -/
theorem laplaceLogPow_unit_integrable {ρ : ℝ} (hρ : -1 < ρ) (k : ℕ) :
    IntegrableOn (fun u : ℝ ↦ u ^ ρ * Real.log u ^ k * Real.exp (-u)) (Set.Ioi 0) := by
  let ε : ℝ := (ρ + 1) / (2 * (k + 1 : ℝ))
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  have hG1 := (Real.GammaIntegral_convergent (by linarith : 0 < (ρ + 1) / 2)).const_mul (ε⁻¹ ^ k)
  have hG2 := Real.GammaIntegral_convergent (by linarith : 0 < ρ + (k : ℝ) + 1)
  refine (hG1.add hG2).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact ((continuousOn_id.rpow_const fun x hx ↦ Or.inl (Set.mem_Ioi.mp hx).ne').mul
      ((Real.continuousOn_log.mono fun x hx ↦ (Set.mem_Ioi.mp hx).ne').pow k)).mul
      continuousOn_id.neg.rexp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := Set.mem_Ioi.mp hu
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu0.le ρ),
      abs_pow, abs_of_pos (Real.exp_pos (-u))]
    by_cases hu1 : u ≤ 1
    · have hbd := abs_log_le_mul_rpow_of_pos hε hu0; rw [ite_eq_left hu1] at hbd
      have hk_le : -((ρ + 1) / 2) ≤ -((k : ℝ) * ε) := by
        dsimp [ε]; rw [neg_le_neg_iff, ← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith [show (0 : ℝ) < ρ + 1 by linarith]
      have hpow : |Real.log u| ^ k ≤ ε⁻¹ ^ k * u ^ (-(ρ + 1) / 2) := by
        calc |Real.log u| ^ k ≤ (ε⁻¹ * u ^ (-ε)) ^ k := pow_le_pow_left₀ (abs_nonneg _) hbd k
          _ = ε⁻¹ ^ k * u ^ (-((k : ℝ) * ε)) := by
              rw [mul_pow, ← Real.rpow_natCast (u ^ (-ε)), ← Real.rpow_mul hu0.le]; ring_nf
          _ ≤ ε⁻¹ ^ k * u ^ (-(ρ + 1) / 2) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith)) (by positivity)
      have hsum : u ^ ρ * u ^ (-(ρ + 1) / 2) = u ^ ((ρ + 1) / 2 - 1) := by
        rw [← Real.rpow_add hu0, show ρ + -(ρ + 1) / 2 = (ρ + 1) / 2 - 1 by ring]
      calc u ^ ρ * |Real.log u| ^ k * Real.exp (-u)
          ≤ u ^ ρ * (ε⁻¹ ^ k * u ^ (-(ρ + 1) / 2)) * Real.exp (-u) := by gcongr
        _ = ε⁻¹ ^ k * (Real.exp (-u) * (u ^ ρ * u ^ (-(ρ + 1) / 2))) := by ring
        _ = ε⁻¹ ^ k * (Real.exp (-u) * u ^ ((ρ + 1) / 2 - 1)) := by rw [hsum]
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · have hbd := abs_log_le_mul_rpow_of_pos hε hu0; rw [ite_eq_right hu1] at hbd
      have hpow : |Real.log u| ^ k ≤ u ^ (k : ℝ) := by
        rw [Real.rpow_natCast]; exact pow_le_pow_left₀ (abs_nonneg _) hbd k
      have hexp : u ^ ρ * u ^ (k : ℝ) * Real.exp (-u) =
          Real.exp (-u) * u ^ (ρ + (k : ℝ) + 1 - 1) := by
        rw [← Real.rpow_add hu0, add_sub_cancel_right, mul_comm]
      calc u ^ ρ * |Real.log u| ^ k * Real.exp (-u)
          ≤ u ^ ρ * u ^ (k : ℝ) * Real.exp (-u) := by gcongr
        _ = Real.exp (-u) * u ^ (ρ + (k : ℝ) + 1 - 1) := hexp
        _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- Exact change-of-variables expansion for `\eqref{eq:resum}` at `x > 0`, `ρ > -1`, `k : ℕ`. -/
theorem laplaceLogPow_eq_sum {ρ x : ℝ} (hρ : -1 < ρ) (hx : 0 < x) (k : ℕ) :
    (∫ y in Set.Ioi (0 : ℝ), y ^ ρ * Real.log y ^ k * Real.exp (-y * x)) =
      x ^ (-(ρ + 1)) * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (-Real.log x) ^ (k - j) *
        ∫ u in Set.Ioi (0 : ℝ), u ^ ρ * Real.log u ^ j * Real.exp (-u) := by
  let g : ℝ → ℝ := fun u ↦ u ^ ρ * (Real.log u - Real.log x) ^ k * Real.exp (-u)
  have hsum_fn (u : ℝ) : g u = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
      (-Real.log x) ^ (k - j) * (u ^ ρ * Real.log u ^ j * Real.exp (-u)) := by
    dsimp [g]; rw [sub_eq_add_neg, add_pow, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_term : ∀ j ∈ Finset.range (k + 1), IntegrableOn (fun u ↦ (k.choose j : ℝ) *
      (-Real.log x) ^ (k - j) * (u ^ ρ * Real.log u ^ j * Real.exp (-u))) (Set.Ioi 0) :=
    fun j _ ↦ (laplaceLogPow_unit_integrable hρ j).const_mul _
  have hchg : (∫ y in Set.Ioi (0 : ℝ), y ^ ρ * Real.log y ^ k * Real.exp (-y * x)) =
      x ^ (-ρ) * ∫ y in Set.Ioi (0 : ℝ), g (x * y) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy0 : 0 < y := Set.mem_Ioi.mp hy
    dsimp [g]; rw [Real.mul_rpow hx.le hy0.le, Real.log_mul hx.ne' hy0.ne', add_sub_cancel_left]
    have hxp : x ^ (-ρ) * x ^ ρ = 1 := by rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
    rw [show -y * x = -(x * y) by ring]
    calc y ^ ρ * Real.log y ^ k * Real.exp (-(x * y))
        = (x ^ (-ρ) * x ^ ρ) * (y ^ ρ * Real.log y ^ k * Real.exp (-(x * y))) := by
          rw [hxp, one_mul]
      _ = x ^ (-ρ) * (x ^ ρ * y ^ ρ * Real.log y ^ k * Real.exp (-(x * y))) := by ring
  rw [hchg, integral_comp_mul_left_Ioi g 0 hx, mul_zero, smul_eq_mul, ← mul_assoc,
    show x ^ (-ρ) * x⁻¹ = x ^ (-(ρ + 1)) by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hx, show -ρ + -1 = -(ρ + 1) by ring],
    setIntegral_congr_fun measurableSet_Ioi (fun u _ ↦ hsum_fn u), integral_finsetSum _ hint_term]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul]

/-- Rigorous Laplace integral asymptotics `\eqref{eq:resum}` as `x → 0⁺`: for `-1 < ρ`, `k : ℕ`,
`∫₀^∞ y^ρ (log y)^k e^{-yx} dy ~ (-log x)^k / x^{ρ + 1} * Γ(ρ + 1)`. -/
theorem laplaceLogPow_isEquivalent {ρ : ℝ} (hρ : -1 < ρ) (k : ℕ) :
    (fun x : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ), y ^ ρ * Real.log y ^ k * Real.exp (-y * x)) ~[𝓝[>] 0]
      fun x : ℝ ↦ (-Real.log x) ^ k / x ^ (ρ + 1) * Real.Gamma (ρ + 1) := by
  have hG : 0 < Real.Gamma (ρ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hG_eq : Real.Gamma (ρ + 1) = ∫ u in Set.Ioi (0 : ℝ), u ^ ρ * Real.exp (-u) := by
    rw [Real.Gamma_eq_integral (by linarith)]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [add_sub_cancel_right, mul_comm]
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hratio : (fun x : ℝ ↦ (∫ y in Set.Ioi (0 : ℝ),
          y ^ ρ * Real.log y ^ k * Real.exp (-y * x)) /
        ((-Real.log x) ^ k / x ^ (ρ + 1) * Real.Gamma (ρ + 1))) =ᶠ[𝓝[>] 0]
        fun x : ℝ ↦ 1 + ∑ j ∈ Finset.Icc 1 k, (k.choose j : ℝ) * (-Real.log x)⁻¹ ^ j *
          (∫ u in Set.Ioi (0 : ℝ), u ^ ρ * Real.log u ^ j * Real.exp (-u)) /
          Real.Gamma (ρ + 1) := by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx1
      have hln : -Real.log x ≠ 0 := neg_ne_zero.mpr (Real.log_neg hx1.1 hx1.2).ne
      have hxne : x ^ (ρ + 1) ≠ 0 := (Real.rpow_pos_of_pos hx1.1 (ρ + 1)).ne'
      have hxneg : x ^ (-(ρ + 1)) = (x ^ (ρ + 1))⁻¹ := Real.rpow_neg hx1.1.le (ρ + 1)
      have hIco : Finset.Ico 1 (k + 1) = Finset.Icc 1 k := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [laplaceLogPow_eq_sum hρ hx1.1 k, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos k),
        Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
        show (fun u : ℝ ↦ u ^ ρ * Real.log u ^ 0 * Real.exp (-u)) =
          fun u ↦ u ^ ρ * Real.exp (-u) by ext; simp, ← hG_eq, hIco, mul_add, add_div]
      have h1 : x ^ (-(ρ + 1)) * ((-Real.log x) ^ k * Real.Gamma (ρ + 1)) /
          ((-Real.log x) ^ k / x ^ (ρ + 1) * Real.Gamma (ρ + 1)) = 1 := by
        rw [hxneg]; field_simp [hxne, hln, hG.ne']
      rw [h1, Finset.mul_sum, Finset.sum_div]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hpow_j : (-Real.log x) ^ (k - j) / (-Real.log x) ^ k = (-Real.log x)⁻¹ ^ j := by
        rw [inv_pow, ← one_div, div_eq_div_iff (pow_ne_zero k hln) (pow_ne_zero j hln), one_mul,
          ← pow_add, Nat.sub_add_cancel (Finset.mem_Icc.mp hj).2]
      rw [show x ^ (-(ρ + 1)) * ((k.choose j : ℝ) * (-Real.log x) ^ (k - j) *
            ∫ u in Set.Ioi 0, u ^ ρ * Real.log u ^ j * Real.exp (-u)) /
          ((-Real.log x) ^ k / x ^ (ρ + 1) * Real.Gamma (ρ + 1)) =
          (k.choose j : ℝ) * ((-Real.log x) ^ (k - j) / (-Real.log x) ^ k) *
            (∫ u in Set.Ioi 0, u ^ ρ * Real.log u ^ j * Real.exp (-u)) /
            Real.Gamma (ρ + 1) by rw [hxneg]; field_simp [hln, hG.ne', hxne], hpow_j]
    have hinv_lim : Tendsto (fun x : ℝ ↦ (-Real.log x)⁻¹) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).inv_tendsto_atTop
    have hsum_lim : Tendsto (fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 k, (k.choose j : ℝ) *
          (-Real.log x)⁻¹ ^ j * (∫ u in Set.Ioi (0 : ℝ), u ^ ρ * Real.log u ^ j * Real.exp (-u)) /
          Real.Gamma (ρ + 1)) (𝓝[>] 0) (𝓝 (∑ _ ∈ Finset.Icc 1 k, (0 : ℝ))) :=
      tendsto_finsetSum _ fun j hj ↦ by
        have hj0 : j ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hj).1
        simpa [zero_pow hj0] using
          ((((tendsto_const_nhds (x := (k.choose j : ℝ))).mul (hinv_lim.pow j)).mul
            (tendsto_const_nhds (x := ∫ u in Set.Ioi (0 : ℝ),
              u ^ ρ * Real.log u ^ j * Real.exp (-u)))).div_const (Real.Gamma (ρ + 1)))
    exact (tendsto_congr' hratio).mpr (by simpa using tendsto_const_nhds.add hsum_lim)
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
    exact mul_ne_zero (div_ne_zero (pow_ne_zero k (neg_ne_zero.mpr (Real.log_neg hx.1 hx.2).ne))
      (Real.rpow_pos_of_pos hx.1 (ρ + 1)).ne') hG.ne'

/-- Higher-genus (`2 ≤ g`) specialization of `laplaceLogPow_isEquivalent` at
`ρ = 2g - 3, k = 2g - 2`. -/
theorem laplaceLogPow_higherGenus_isEquivalent {g : ℕ} (hg : 2 ≤ g) :
    (fun x : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ),
        y ^ ((2 * (g : ℤ) - 3 : ℤ) : ℝ) * Real.log y ^ (2 * g - 2) * Real.exp (-y * x)) ~[𝓝[>] 0]
      fun x : ℝ ↦ ((2 * g - 3).factorial : ℝ) * (-Real.log x / x) ^ (2 * g - 2) := by
  have hρ : (-1 : ℝ) < ((2 * (g : ℤ) - 3 : ℤ) : ℝ) := by
    have : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    push_cast; linarith
  refine (laplaceLogPow_isEquivalent hρ (2 * g - 2)).trans (Filter.EventuallyEq.isEquivalent ?_)
  filter_upwards [self_mem_nhdsWithin] with x _
  have h2g3 : (2 * (g : ℤ) - 3 : ℤ) = ((2 * g - 3 : ℕ) : ℤ) := by
    zify [show 3 ≤ 2 * g by omega]
  have h2g2 : (2 * (g : ℤ) - 3 + 1 : ℤ) = ((2 * g - 2 : ℕ) : ℤ) := by
    zify [show 2 ≤ 2 * g by omega]; ring
  have hG : Real.Gamma (((2 * (g : ℤ) - 3 : ℤ) : ℝ) + 1) = ((2 * g - 3).factorial : ℝ) := by
    rw [show ((2 * (g : ℤ) - 3 : ℤ) : ℝ) + 1 = ((2 * g - 3 : ℕ) : ℝ) + 1 by
      exact_mod_cast congrArg (· + 1) h2g3, Real.Gamma_nat_eq_factorial]
  have hxp : x ^ (((2 * (g : ℤ) - 3 : ℤ) : ℝ) + 1) = x ^ (2 * g - 2) := by
    rw [show ((2 * (g : ℤ) - 3 : ℤ) : ℝ) + 1 = ((2 * g - 2 : ℕ) : ℝ) by exact_mod_cast h2g2,
      Real.rpow_natCast]
  rw [hG, hxp, div_pow]; ring

private lemma laplaceNegTwo_bd1 {x u : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (1 / 4)) (hu : 2 * x < u) :
    (1 - Real.log u / Real.log x)⁻¹ ^ 2 * Real.exp (-u) ≤ (Real.log x / Real.log 2) ^ 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hln : Real.log x < 0 := Real.log_neg hx.1 (by linarith [hx.2])
  have hlu : Real.log (2 * x) < Real.log u := Real.log_lt_log (by linarith [hx.1]) hu
  rw [Real.log_mul two_ne_zero hx.1.ne'] at hlu
  have hge : Real.log 2 / (-Real.log x) ≤ 1 - Real.log u / Real.log x := by
    rw [show 1 - Real.log u / Real.log x = (Real.log u - Real.log x) / (-Real.log x) by
      field_simp [hln.ne]; ring]
    exact div_le_div_of_nonneg_right (by linarith) (neg_pos.mpr hln).le
  have hpos_d : 0 < 1 - Real.log u / Real.log x :=
    lt_of_lt_of_le (div_pos hlog2 (neg_pos.mpr hln)) hge
  have hinv := inv_anti₀ (div_pos hlog2 (neg_pos.mpr hln)) hge
  rw [inv_div] at hinv
  have hexp1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1])
  calc (1 - Real.log u / Real.log x)⁻¹ ^ 2 * Real.exp (-u)
      ≤ (1 - Real.log u / Real.log x)⁻¹ ^ 2 * 1 := by gcongr
    _ ≤ ((-Real.log x) / Real.log 2) ^ 2 := by
        rw [mul_one]; exact pow_le_pow_left₀ (inv_nonneg.mpr hpos_d.le) hinv 2
    _ = (Real.log x / Real.log 2) ^ 2 := by ring

private lemma laplaceNegTwo_bd2 {x u : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (1 / 4))
    (hu : Real.sqrt x < u) :
    (1 - Real.log u / Real.log x)⁻¹ ^ 2 * Real.exp (-u) ≤ 4 * Real.exp (-u) := by
  have hln : Real.log x < 0 := Real.log_neg hx.1 (by linarith [hx.2])
  have hhalf : 1 / 2 ≤ 1 - Real.log u / Real.log x := by
    by_cases hu1 : u ≤ 1
    · have hlu := Real.log_le_log (Real.sqrt_pos.mpr hx.1) hu.le
      rw [Real.sqrt_eq_rpow, Real.log_rpow hx.1] at hlu
      have hdiv : Real.log u / Real.log x ≤ 1 / 2 := (div_le_iff_of_neg hln).mpr (by linarith)
      linarith
    · linarith [div_nonpos_of_nonneg_of_nonpos (Real.log_nonneg (lt_of_not_ge hu1).le) hln.le]
  have hinv : (1 - Real.log u / Real.log x)⁻¹ ≤ 2 :=
    (inv_le_comm₀ (by linarith) two_pos).mpr (by linarith)
  have hsq : (1 - Real.log u / Real.log x)⁻¹ ^ 2 ≤ 4 := by
    calc _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) hinv 2
      _ = 4 := by norm_num
  exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-u)).le

/-- Genus-`0` (`ρ = 0, σ = -2`) Laplace integral asymptotics `\eqref{eq:resum}` on `Ioi (2 : ℝ)`:
`∫_{Ioi 2} (log y)⁻² e^{-yx} dy ~ (x (log x)²)⁻¹` as `x → 0⁺`. -/
theorem laplaceNegTwo_Ioi_two_isEquivalent :
    (fun x : ℝ ↦ ∫ y in Set.Ioi (2 : ℝ), (Real.log y)⁻¹ ^ 2 * Real.exp (-y * x)) ~[𝓝[>] 0]
      fun x : ℝ ↦ (x * Real.log x ^ 2)⁻¹ := by
  have hexp_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Set.Ioi 0) := by
    simpa using Real.GammaIntegral_convergent zero_lt_one
  have hexp_val : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) = 1 := by
    simpa [Real.Gamma_one] using (Real.Gamma_eq_integral zero_lt_one).symm
  let F : ℝ → ℝ → ℝ := fun x u ↦ (1 - Real.log u / Real.log x)⁻¹ ^ 2 * Real.exp (-u)
  have hF_meas (x : ℝ) : AEStronglyMeasurable (F x) volume :=
    (((measurable_const (a := (1 : ℝ))).sub
      (Real.measurable_log.div_const (Real.log x))).inv.pow_const 2).mul
      measurable_id.neg.exp |>.aestronglyMeasurable
  have hint1 {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
      IntegrableOn (F x) (Set.Ioc (2 * x) (Real.sqrt x)) :=
    IntegrableOn.of_bound measure_Ioc_lt_top (hF_meas x).restrict ((Real.log x / Real.log 2) ^ 2)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ by
        rw [Real.norm_of_nonneg (by dsimp [F]; positivity)]; exact laplaceNegTwo_bd1 hx hu.1)
  have hint2 {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
      IntegrableOn (F x) (Set.Ioi (Real.sqrt x)) :=
    (hexp_int.mono_set (Set.Ioi_subset_Ioi (Real.sqrt_nonneg x)) |>.const_mul 4).mono'
      (hF_meas x).restrict (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ by
        rw [Real.norm_of_nonneg (by dsimp [F]; positivity)]; exact laplaceNegTwo_bd2 hx hu)
  have hpiece1 : Tendsto (fun x : ℝ ↦ ∫ u in Set.Ioc (2 * x) (Real.sqrt x), F x u)
      (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ ↦ Real.sqrt x * (Real.log x / Real.log 2) ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
      have h := (tendsto_log_mul_rpow_nhdsGT_zero (by positivity : (0 : ℝ) < 1 / 4)).div_const
        (Real.log 2)
      have h2 : Tendsto (fun x : ℝ ↦ (Real.log x * x ^ (1 / 4 : ℝ) / Real.log 2) ^ 2)
          (𝓝[>] 0) (𝓝 0) := by simpa using h.pow 2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hrt : (x ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Set.mem_Ioi.mp hx).le, Real.sqrt_eq_rpow]
        norm_num
      simp only [div_pow, mul_pow, hrt]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (by filter_upwards [self_mem_nhdsWithin] with x _;
          exact setIntegral_nonneg measurableSet_Ioc fun u _ ↦ by dsimp [F]; positivity) ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
    have h2x_lt : 2 * x < Real.sqrt x := by
      rw [Real.lt_sqrt (by linarith [hx.1])]; nlinarith [hx.1, hx.2]
    have hle := setIntegral_mono_on (hint1 hx) (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc fun u hu ↦ laplaceNegTwo_bd1 hx hu.1
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le h2x_lt.le] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (by linarith [hx.1]) (sq_nonneg _))
  have hpiece2 : Tendsto (fun x : ℝ ↦ ∫ u in Set.Ioi (Real.sqrt x), F x u) (𝓝[>] 0) (𝓝 1) := by
    have h_ind (x : ℝ) : (∫ u in Set.Ioi (Real.sqrt x), F x u) =
        ∫ u in Set.Ioi (0 : ℝ), (Set.Ioi (Real.sqrt x)).indicator (F x) u := by
      symm; rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi,
        max_eq_right (Real.sqrt_nonneg x)]
    have hlim_dct : Tendsto (fun x : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ),
          (Set.Ioi (Real.sqrt x)).indicator (F x) u)
        (𝓝[>] 0) (𝓝 (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ 4 * Real.exp (-u))
        (Eventually.of_forall fun x ↦ (hF_meas x).indicator measurableSet_Ioi |>.restrict)
        ?_ (hexp_int.const_mul 4) ?_
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ ?_
        by_cases hu : Real.sqrt x < u
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hu),
            Real.norm_of_nonneg (by dsimp [F]; positivity)]
          exact laplaceNegTwo_bd2 hx hu
        · rw [Set.indicator_of_notMem hu, norm_zero]; positivity
      · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_
        have hu0 : 0 < u := Set.mem_Ioi.mp hu
        have hev : (fun x : ℝ ↦ (Set.Ioi (Real.sqrt x)).indicator (F x) u) =ᶠ[𝓝[>] 0]
            fun x ↦ F x u := by
          filter_upwards [Ioo_mem_nhdsGT (pow_pos hu0 2)] with x hx
          exact Set.indicator_of_mem (Set.mem_Ioi.mpr ((Real.sqrt_lt' hu0).mpr hx.2)) _
        refine (tendsto_congr' hev).mpr ?_
        have hdiv0 : Tendsto (fun x : ℝ ↦ Real.log u / Real.log x) (𝓝[>] 0) (𝓝 0) := by
          simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := Real.log u)).mul
            Real.tendsto_log_nhdsGT_zero.inv_tendsto_atBot
        simpa [F] using (((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv0).inv₀
          (by norm_num)).pow 2 |>.mul (tendsto_const_nhds (x := Real.exp (-u)))
    rw [hexp_val] at hlim_dct; exact hlim_dct.congr fun x ↦ (h_ind x).symm
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hratio : (fun x : ℝ ↦ (∫ y in Set.Ioi (2 : ℝ), (Real.log y)⁻¹ ^ 2 * Real.exp (-y * x)) /
        (x * Real.log x ^ 2)⁻¹) =ᶠ[𝓝[>] 0] fun x ↦
        (∫ u in Set.Ioc (2 * x) (Real.sqrt x), F x u) + ∫ u in Set.Ioi (Real.sqrt x), F x u := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
      have hln0 : Real.log x ≠ 0 := (Real.log_neg hx.1 (by linarith [hx.2])).ne
      have h2x_le : 2 * x ≤ Real.sqrt x := by
        rw [Real.le_sqrt (by linarith [hx.1]) hx.1.le]; nlinarith [hx.1, hx.2]
      have hchg : (∫ y in Set.Ioi (2 : ℝ), (Real.log y)⁻¹ ^ 2 * Real.exp (-y * x)) =
          (Real.log x ^ 2)⁻¹ * ∫ y in Set.Ioi (2 : ℝ), F x (x * y) := by
        rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
        have hy2 : 2 < y := Set.mem_Ioi.mp hy
        have hly : Real.log y ≠ 0 := (Real.log_pos (by linarith)).ne'
        dsimp [F]
        rw [Real.log_mul hx.1.ne' (by linarith), show -(x * y) = -y * x by ring, ← mul_assoc]
        congr 1; rw [show 1 - (Real.log x + Real.log y) / Real.log x = -Real.log y / Real.log x by
          field_simp [hln0]; ring]
        field_simp [hln0, hly]
      rw [hchg, integral_comp_mul_left_Ioi (F x) 2 hx.1, mul_comm x 2, smul_eq_mul,
        show ((Real.log x ^ 2)⁻¹ * (x⁻¹ * ∫ u in Set.Ioi (2 * x), F x u)) / (x * Real.log x ^ 2)⁻¹ =
          ∫ u in Set.Ioi (2 * x), F x u by field_simp [hx.1.ne', hln0]]
      have hunion : Set.Ioi (2 * x) = Set.Ioc (2 * x) (Real.sqrt x) ∪ Set.Ioi (Real.sqrt x) := by
        ext u; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
        exact ⟨fun h ↦ if hu : u ≤ Real.sqrt x then Or.inl ⟨h, hu⟩ else Or.inr (lt_of_not_ge hu),
          fun h ↦ h.elim And.left (lt_of_le_of_lt h2x_le)⟩
      rw [hunion, setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦
        not_lt_of_ge (Set.mem_Ioc.mp h1).2 (Set.mem_Ioi.mp h2)) measurableSet_Ioi
        (hint1 hx) (hint2 hx)]
    exact (tendsto_congr' hratio).mpr (by simpa using hpiece1.add hpiece2)
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
    exact inv_ne_zero (mul_ne_zero hx.1.ne' (pow_ne_zero 2 (Real.log_neg hx.1 hx.2).ne))

/-- At `g = 0`, `gvAsympCoeff V 0 = (2π / V)²` matching `\eqref{eq:asymg0}`. -/
@[simp] theorem gvAsympCoeff_zero (V : ℝ) : gvAsympCoeff V 0 = (2 * Real.pi / V) ^ 2 := by
  simp only [gvAsympCoeff_def, Nat.cast_zero, mul_zero, zero_sub, Int.cast_neg, Int.cast_one,
    bernoulli_zero, Rat.cast_one, mul_one, abs_neg, abs_one, Nat.factorial_zero, Nat.cast_one,
    div_one, one_mul]
  rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, _root_.zpow_neg, zpow_natCast, ← inv_pow, inv_div]

/-- At `g = 1`, `gvAsympCoeff V 1 = 1 / 12` matching `\eqref{eq:asymg1}`. -/
@[simp] theorem gvAsympCoeff_one (V : ℝ) : gvAsympCoeff V 1 = 1 / 12 := by
  norm_num [gvAsympCoeff_def, bernoulli_two, Nat.factorial]

/-- Genus-`1` leading asymptotic `\eqref{eq:asymg1}` (`DTgrowthpap_v1.tex:1250`). -/
theorem gvLeadingAsymp_one_eq (V : ℝ) {d : ℕ} (hd : 2 ≤ d) :
    gvLeadingAsymp V 1 d = (1 / 12 : ℝ) * Real.exp (2 * Real.pi * V * (d : ℝ)) / (d : ℝ) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [gvLeadingAsymp_def, gvAsympCoeff_one]; simp only [Nat.cast_one, mul_one,
    show (2 : ℤ) - 3 = -1 by decide, sub_self, zpow_zero, mul_one, zpow_neg_one]; field_simp [hd0]

/-- For `g ≥ 1`, `gvAsympCoeff V g = Real.trigBernoulliReciprocalCoeff g * (V / (2π))^{2g - 2}`. -/
theorem gvAsympCoeff_eq_trigBernoulli (V : ℝ) {g : ℕ} (hg : 1 ≤ g) :
    gvAsympCoeff V g = Real.trigBernoulliReciprocalCoeff g * (V / (2 * Real.pi)) ^ (2 * g - 2) := by
  have h2g1 : (0 : ℝ) < 2 * (g : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ g by exact_mod_cast hg]
  have hfac : ((2 * g).factorial : ℝ) =
      (2 * (g : ℝ)) * (2 * (g : ℝ) - 1) * ((2 * g - 2).factorial : ℝ) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g ≠ 0)
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    simp only [show 2 * k + 1 + 1 - 2 = 2 * k by omega]; push_cast; ring
  have hexp : (2 * (g : ℤ) - 2) = ((2 * g - 2 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * g)]; norm_num
  rw [gvAsympCoeff_def, Real.trigBernoulliReciprocalCoeff_def, ite_eq_right (by omega : g ≠ 0),
    hexp, zpow_natCast, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_one,
    abs_mul, abs_of_pos h2g1, Real.abs_bernoulli_two_mul g hg, hfac]
  field_simp [h2g1.ne', (by positivity : (2 * (g : ℝ)) ≠ 0),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * g - 2))]

/-- Strict positivity `0 < gvAsympCoeff V g` for all `g : ℕ` when `0 < V`. -/
theorem gvAsympCoeff_pos {V : ℝ} (hV : 0 < V) (g : ℕ) : 0 < gvAsympCoeff V g := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · rw [gvAsympCoeff_zero]; positivity [Real.pi_pos]
  · rw [gvAsympCoeff_eq_trigBernoulli V hg]
    exact mul_pos (Real.trigBernoulliReciprocalCoeff_pos hg)
      (pow_pos (div_pos hV (by positivity [Real.pi_pos])) _)

private lemma factorial_two_mul_sub_two_complex {g : ℕ} (hg : 2 ≤ g) :
    ((2 * g - 2).factorial : ℂ) = (2 * (g : ℂ) - 2) * ((2 * g - 3).factorial : ℂ) := by
  rw [show 2 * g - 2 = (2 * g - 3) + 1 by omega, Nat.factorial_succ]; push_cast
  rw [show ((2 * g - 3 : ℕ) : ℂ) + 1 = 2 * (g : ℂ) - 2 by
    rw [Nat.cast_sub (by omega : 3 ≤ 2 * g)]; norm_num; ring]

/-- Higher-genus (`2 ≤ g`) gap-resummation match between `\eqref{1282}` and `gvAsympCoeff V g`. -/
theorem gvAsympCoeff_higherGenus_gap_match (V : ℝ) {g : ℕ} (hg : 2 ≤ g) :
    (2 * (Real.pi : ℂ) * Complex.I) ^ (-(3 * (g : ℤ) - 3)) *
        ((2 * (Real.pi : ℂ) * Complex.I) ^ (g - 1) * (bernoulli (2 * g) : ℂ) /
          (2 * (g : ℂ) * (2 * (g : ℂ) - 2)) * (V : ℂ) ^ (2 * g - 2)) =
      ((gvAsympCoeff V g * ((2 * g - 3).factorial : ℝ) : ℝ) : ℂ) := by
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero, Complex.I_ne_zero]
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hpiC
  have hcpow : c ^ (-(3 * (g : ℤ) - 3)) * c ^ (g - 1) =
      ((-1 : ℂ) ^ (g + 1)) / (2 * (Real.pi : ℂ)) ^ (2 * g - 2) := by
    rw [← zpow_natCast c (g - 1), ← zpow_add₀ hc,
      show -(3 * (g : ℤ) - 3) + ((g - 1 : ℕ) : ℤ) = -((2 * g - 2 : ℕ) : ℤ) by
        rw [Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_sub (by omega : 2 ≤ 2 * g)]; push_cast; ring,
      _root_.zpow_neg, zpow_natCast]
    have hci : c ^ (2 * g - 2) = (-1 : ℂ) ^ (g - 1) * (2 * (Real.pi : ℂ)) ^ (2 * g - 2) := by
      rw [show c = (2 * (Real.pi : ℂ)) * Complex.I from rfl, mul_pow,
        show 2 * g - 2 = 2 * (g - 1) by omega, pow_mul Complex.I 2 (g - 1), Complex.I_sq, mul_comm]
    rw [hci, show g + 1 = (g - 1) + 2 by omega, pow_add (-1 : ℂ),
      show (-1 : ℂ) ^ 2 = 1 by norm_num, mul_one]
    field_simp [pow_ne_zero (2 * g - 2) h2pi]
    rw [← pow_mul, mul_comm (g - 1) 2, Even.neg_pow (even_two_mul _), one_pow]
  rw [gvAsympCoeff_eq_trigBernoulli V (by omega : 1 ≤ g), Real.trigBernoulliReciprocalCoeff_def,
    ite_eq_right (by omega : g ≠ 0)]
  push_cast; rw [factorial_two_mul_sub_two_complex hg]
  change c ^ (-(3 * (g : ℤ) - 3)) * (c ^ (g - 1) * (bernoulli (2 * g) : ℂ) /
      (2 * (g : ℂ) * (2 * (g : ℂ) - 2)) * (V : ℂ) ^ (2 * g - 2)) = _
  rw [show c ^ (-(3 * (g : ℤ) - 3)) * (c ^ (g - 1) * (bernoulli (2 * g) : ℂ) /
        (2 * (g : ℂ) * (2 * (g : ℂ) - 2)) * (V : ℂ) ^ (2 * g - 2)) =
      (c ^ (-(3 * (g : ℤ) - 3)) * c ^ (g - 1)) * (bernoulli (2 * g) : ℂ) *
        (V : ℂ) ^ (2 * g - 2) / (2 * (g : ℂ) * (2 * (g : ℂ) - 2)) by ring, hcpow]
  simp only [div_pow, mul_pow]
  field_simp [mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega) : (g : ℂ) ≠ 0),
    sub_ne_zero.mpr (by exact_mod_cast (by omega : 2 * g ≠ 2) : 2 * (g : ℂ) ≠ 2),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * g - 3)) : ((2 * g - 3).factorial : ℂ) ≠ 0),
    h2pi, hpiC, (two_ne_zero : (2 : ℂ) ≠ 0)]

/-- **Erratum 1 (`\eqref{aggrowth}`, `\eqref{allgenusleading}`)**: literal formula without `|·|`
around `(2g - 1)` evaluates to `-(2π / V)²` at `g = 0`. -/
theorem erratum_gvAsympCoeffUnrepaired_zero_eq (V : ℝ) :
    gvAsympCoeffUnrepaired V 0 = -(2 * Real.pi / V) ^ 2 := by
  simp only [gvAsympCoeffUnrepaired_def, Nat.cast_zero, mul_zero, zero_sub, Int.cast_neg,
    Int.cast_one, bernoulli_zero, Rat.cast_one, abs_one, mul_one, Nat.factorial_zero,
    Nat.cast_one, div_one]
  rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, _root_.zpow_neg, zpow_natCast, ← inv_pow, inv_div]; ring

/-- At `g = 0`, `gvAsympCoeffUnrepaired V 0 < 0` for all `V > 0`, contradicting
`a₀ = (2π / V)² > 0`. -/
theorem erratum_gvAsympCoeffUnrepaired_zero_lt_zero {V : ℝ} (hV : 0 < V) :
    gvAsympCoeffUnrepaired V 0 < 0 := by
  rw [erratum_gvAsympCoeffUnrepaired_zero_eq]
  have : 0 < (2 * Real.pi / V) ^ 2 := by positivity [Real.pi_pos]
  linarith

/-- Concrete quintic `X5` numerical domain witness for Erratum 1 (`V ≈ 320.8713 / 265.5937`). -/
theorem erratum_gvAsympCoeffUnrepaired_X5_witness :
    gvAsympCoeffUnrepaired (320.8713 / 265.5937) 0 < 0 ∧
    0 < gvAsympCoeff (320.8713 / 265.5937) 0 :=
  ⟨erratum_gvAsympCoeffUnrepaired_zero_lt_zero (by norm_num),
    by rw [gvAsympCoeff_zero]; positivity [Real.pi_pos]⟩

/-- Unrepaired `\eqref{allgenusleading}` gives negative leading growth at `g = 0, d ≥ 2`, while
repaired `gvLeadingAsymp V 0 d > 0`. -/
theorem erratum_gvLeadingAsymp_zero_neg {V : ℝ} (hV : 0 < V) {d : ℕ} (hd : 2 ≤ d) :
    gvAsympCoeffUnrepaired V 0 * (d : ℝ) ^ (-3 : ℤ) * (Real.log d) ^ (-2 : ℤ) *
        Real.exp (2 * Real.pi * V * d) < 0 ∧
    0 < gvLeadingAsymp V 0 d := by
  have hlog : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  refine ⟨mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (erratum_gvAsympCoeffUnrepaired_zero_lt_zero hV) (by positivity)) (by positivity))
    (Real.exp_pos _), by rw [gvLeadingAsymp_def, gvAsympCoeff_zero]; positivity [Real.pi_pos]⟩

/-- For `g ≥ 1`, `gvAsympCoeffUnrepaired` and repaired `gvAsympCoeff` coincide. -/
theorem gvAsympCoeffUnrepaired_eq_gvAsympCoeff_of_one_le (V : ℝ) {g : ℕ} (hg : 1 ≤ g) :
    gvAsympCoeffUnrepaired V g = gvAsympCoeff V g := by
  have hpos : (0 : ℝ) ≤ (2 * (g : ℤ) - 1 : ℤ) := by
    have : (1 : ℤ) ≤ g := by exact_mod_cast hg
    exact_mod_cast (by omega : (0 : ℤ) ≤ 2 * g - 1)
  rw [gvAsympCoeffUnrepaired_def, gvAsympCoeff_def, abs_mul, abs_of_nonneg hpos]

private lemma gvLeadingAsymp_pos_of_three_le {V : ℝ} (hV : 0 < V) (g : ℕ) {d : ℕ} (hd : 3 ≤ d) :
    0 < gvLeadingAsymp V g d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlog : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  rw [gvLeadingAsymp_def]
  exact mul_pos (mul_pos (mul_pos (gvAsympCoeff_pos hV g) (zpow_pos hd_pos _)) (zpow_pos hlog _))
    (Real.exp_pos _)

private lemma uniform_bound_of_isEquivalent_gvLeadingAsymp {V : ℝ} (hV : 0 < V) (g : ℕ)
    {gv : ℕ → ℚ} (hgv : (fun d : ℕ ↦ (gv d : ℝ)) ~[atTop] gvLeadingAsymp V g) :
    ∃ M > (0 : ℝ), ∀ n : ℕ,
      |(gv n : ℝ)| ≤ M * ((n : ℝ) + 2) ^ (4 * g) * Real.exp (2 * Real.pi * V * (n : ℝ)) := by
  obtain ⟨c, hc_pos, hc⟩ := hgv.isBigO.exists_pos
  obtain ⟨N, hN⟩ := eventually_atTop.mp hc.bound
  let N' := max N 3
  let M₀ : ℝ := 1 + c * gvAsympCoeff V g + ∑ m ∈ Finset.range N', |(gv m : ℝ)|
  have hsum_nn : 0 ≤ ∑ m ∈ Finset.range N', |(gv m : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hM₀ : 0 < M₀ := by dsimp [M₀]; have := mul_pos hc_pos (gvAsympCoeff_pos hV g); linarith
  refine ⟨M₀, hM₀, fun n ↦ ?_⟩
  by_cases hn : N' ≤ n
  · have hn3 : 3 ≤ n := le_trans (le_max_right N 3) hn
    have hbd := hN n (le_trans (le_max_left N 3) hn)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (gvLeadingAsymp_pos_of_three_le hV g hn3).le] at hbd
    have hlog1 : 1 < Real.log (n : ℝ) := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1)
        (lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) (by exact_mod_cast hn3 : (3 : ℝ) ≤ n))
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := zero_le_one.trans hlog1.le
    have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) + 2 :=
      (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
    have hp1 : (n : ℝ) ^ (2 * (g : ℤ) - 3) ≤ ((n : ℝ) + 2) ^ (2 * g) :=
      (zpow_le_zpow_right₀ hn1 (by omega : 2 * (g : ℤ) - 3 ≤ ((2 * g : ℕ) : ℤ))).trans
        (by rw [zpow_natCast]; exact pow_le_pow_left₀ hn_pos.le (by linarith) _)
    have hp2 : (Real.log (n : ℝ)) ^ (2 * (g : ℤ) - 2) ≤ ((n : ℝ) + 2) ^ (2 * g) :=
      (zpow_le_zpow_right₀ hlog1.le (by omega : 2 * (g : ℤ) - 2 ≤ ((2 * g : ℕ) : ℤ))).trans
        (by rw [zpow_natCast]; exact pow_le_pow_left₀ hlog_nn hlog_le _)
    have hp12 : (n : ℝ) ^ (2 * (g : ℤ) - 3) * (Real.log (n : ℝ)) ^ (2 * (g : ℤ) - 2) ≤
        ((n : ℝ) + 2) ^ (4 * g) :=
      (mul_le_mul hp1 hp2 (zpow_nonneg hlog_nn _) (by positivity)).trans_eq
        (by rw [← pow_add, show 2 * g + 2 * g = 4 * g by omega])
    calc |(gv n : ℝ)| ≤ c * gvLeadingAsymp V g n := hbd
      _ = (c * gvAsympCoeff V g) * ((n : ℝ) ^ (2 * (g : ℤ) - 3) *
            (Real.log (n : ℝ)) ^ (2 * (g : ℤ) - 2)) * Real.exp (2 * Real.pi * V * (n : ℝ)) := by
          rw [gvLeadingAsymp_def]; ring
      _ ≤ M₀ * ((n : ℝ) + 2) ^ (4 * g) * Real.exp (2 * Real.pi * V * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by dsimp [M₀]; linarith) hp12 (by positivity)
            hM₀.le) (Real.exp_pos _).le
  · have hs := Finset.single_le_sum (fun m _ ↦ abs_nonneg (gv m : ℝ))
      (Finset.mem_range.mpr (lt_of_not_ge hn))
    have hle_sum : |(gv n : ℝ)| ≤ M₀ := by
      have := mul_pos hc_pos (gvAsympCoeff_pos hV g); dsimp [M₀]; linarith
    calc |(gv n : ℝ)| ≤ M₀ * 1 * 1 := by linarith
      _ ≤ M₀ * ((n : ℝ) + 2) ^ (4 * g) * Real.exp (2 * Real.pi * V * (n : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])) hM₀.le)
            (Real.one_le_exp (by positivity)) zero_le_one (by positivity)

private lemma multicover_divisor_tail_tendsto_zero {V : ℝ} (hV : 0 < V) {g h : ℕ} (hhg : h ≤ g)
    {gv : ℕ → ℚ} (hgv : (fun d : ℕ ↦ (gv d : ℝ)) ~[atTop] gvLeadingAsymp V h) :
    Tendsto (fun d : ℕ ↦
      (∑ k ∈ d.divisors.erase 1, (k : ℝ) ^ (2 * (g : ℤ) - 3) * |(gv (d / k) : ℝ)|) /
        gvLeadingAsymp V g d) atTop (𝓝 0) := by
  obtain ⟨M, hM, hbd⟩ := uniform_bound_of_isEquivalent_gvLeadingAsymp hV h hgv
  have hpiV : 0 < Real.pi * V := mul_pos Real.pi_pos hV
  have hexp0 : Tendsto (fun d : ℕ ↦ (M / gvAsympCoeff V g * Real.exp (2 * Real.pi * V)) *
      ((((d + 2 : ℕ) : ℝ) ^ (6 * g + 6)) * Real.exp (-(Real.pi * V) * ((d + 2 : ℕ) : ℝ))))
      atTop (𝓝 0) := by
    have hm := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (6 * g + 6)).comp
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)).const_mul_atTop hpiV)).const_mul
        ((Real.pi * V)⁻¹ ^ (6 * g + 6))
    rw [mul_zero] at hm
    have h1 : Tendsto (fun d : ℕ ↦
        (((d + 2 : ℕ) : ℝ) ^ (6 * g + 6)) * Real.exp (-(Real.pi * V) * ((d + 2 : ℕ) : ℝ)))
        atTop (𝓝 0) := hm.congr' (Eventually.of_forall fun d ↦ by
      dsimp only [Function.comp_def]
      rw [inv_pow, mul_pow (Real.pi * V), neg_mul]; field_simp [hpiV.ne'])
    simpa using h1.const_mul (M / gvAsympCoeff V g * Real.exp (2 * Real.pi * V))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
    (eventually_ge_atTop 3 |>.mono fun d hd ↦ div_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg
      (zpow_nonneg (Nat.cast_nonneg k) _) (abs_nonneg _))
      (gvLeadingAsymp_pos_of_three_le hV g hd).le) ?_
  filter_upwards [eventually_ge_atTop 3] with d hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hlog1 : 1 < Real.log (d : ℝ) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1)
      (lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) (by exact_mod_cast hd : (3 : ℝ) ≤ d))
  have hlog_le : Real.log (d : ℝ) ≤ (d : ℝ) + 2 :=
    (Real.log_le_sub_one_of_pos hd_pos).trans (by linarith)
  have hcard : ((d.divisors.erase 1).card : ℝ) ≤ (d : ℝ) + 2 := by
    have hsub : d.divisors.erase 1 ⊆ Finset.Icc 1 d := fun k hk ↦
      Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (Finset.mem_erase.mp hk).2,
        Nat.divisor_le (Finset.mem_erase.mp hk).2⟩
    have hcr : ((d.divisors.erase 1).card : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    linarith
  have hsum_le : (∑ k ∈ d.divisors.erase 1, (k : ℝ) ^ (2 * (g : ℤ) - 3) * |(gv (d / k) : ℝ)|) ≤
      M * ((d : ℝ) + 2) ^ (6 * g + 1) * Real.exp (Real.pi * V * (d : ℝ)) := by
    calc ∑ k ∈ d.divisors.erase 1, (k : ℝ) ^ (2 * (g : ℤ) - 3) * |(gv (d / k) : ℝ)|
        ≤ ∑ _k ∈ d.divisors.erase 1,
            M * ((d : ℝ) + 2) ^ (6 * g) * Real.exp (Real.pi * V * (d : ℝ)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          obtain ⟨hk1, hkd⟩ := Finset.mem_erase.mp hk
          have hk_pos : 0 < k := Nat.pos_of_mem_divisors hkd
          have hler : ((d / k : ℕ) : ℝ) * 2 ≤ (d : ℝ) := by
            exact_mod_cast (Nat.mul_le_mul_left (d / k) (by omega : 2 ≤ k)).trans
              (Nat.div_mul_le_self d k)
          have hkle : (k : ℝ) ≤ (d : ℝ) + 2 := by
            linarith [show (k : ℝ) ≤ d by exact_mod_cast Nat.divisor_le hkd]
          have hk_pow : (k : ℝ) ^ (2 * (g : ℤ) - 3) ≤ ((d : ℝ) + 2) ^ (2 * g) :=
            (zpow_le_zpow_right₀ (by exact_mod_cast hk_pos : (1 : ℝ) ≤ k)
              (by omega : 2 * (g : ℤ) - 3 ≤ ((2 * g : ℕ) : ℤ))).trans
              (by rw [zpow_natCast]; exact pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) k) hkle _)
          have hd_pow : (((d / k : ℕ) : ℝ) + 2) ^ (4 * h) ≤ ((d : ℝ) + 2) ^ (4 * g) :=
            (pow_le_pow_left₀ (by positivity) (by linarith) (4 * h)).trans
              (pow_le_pow_right₀ (by linarith) (by omega))
          calc (k : ℝ) ^ (2 * (g : ℤ) - 3) * |(gv (d / k) : ℝ)|
              ≤ ((d : ℝ) + 2) ^ (2 * g) * (M * (((d / k : ℕ) : ℝ) + 2) ^ (4 * h) *
                  Real.exp (2 * Real.pi * V * ((d / k : ℕ) : ℝ))) :=
                mul_le_mul hk_pow (hbd (d / k)) (abs_nonneg _) (by positivity)
            _ ≤ ((d : ℝ) + 2) ^ (2 * g) *
                  (M * ((d : ℝ) + 2) ^ (4 * g) * Real.exp (Real.pi * V * (d : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hd_pow hM.le)
                  (Real.exp_le_exp.mpr (by nlinarith)) (by positivity) (by positivity))
                  (by positivity)
            _ = M * ((d : ℝ) + 2) ^ (6 * g) * Real.exp (Real.pi * V * (d : ℝ)) := by
                rw [show 6 * g = 2 * g + 4 * g by omega, pow_add]; ring
      _ ≤ ((d : ℝ) + 2) * (M * ((d : ℝ) + 2) ^ (6 * g) * Real.exp (Real.pi * V * (d : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = M * ((d : ℝ) + 2) ^ (6 * g + 1) * Real.exp (Real.pi * V * (d : ℝ)) := by
          rw [pow_succ]; ring
  have hlead_ge : gvAsympCoeff V g * (((d : ℝ) + 2) ^ 5)⁻¹ * Real.exp (2 * Real.pi * V * (d : ℝ)) ≤
      gvLeadingAsymp V g d := by
    have hd_ge : (((d : ℝ) + 2) ^ 3)⁻¹ ≤ (d : ℝ) ^ (2 * (g : ℤ) - 3) :=
      (inv_anti₀ (pow_pos hd_pos 3) (pow_le_pow_left₀ hd_pos.le (by linarith) 3)).trans
        (by rw [← zpow_natCast, ← zpow_neg]; exact zpow_le_zpow_right₀ hd1 (by omega))
    have hlog_ge : (((d : ℝ) + 2) ^ 2)⁻¹ ≤ (Real.log (d : ℝ)) ^ (2 * (g : ℤ) - 2) :=
      (inv_anti₀ (pow_pos (lt_trans zero_lt_one hlog1) 2)
        (pow_le_pow_left₀ (lt_trans zero_lt_one hlog1).le hlog_le 2)).trans
        (by rw [← zpow_natCast, ← zpow_neg]; exact zpow_le_zpow_right₀ hlog1.le (by omega))
    rw [gvLeadingAsymp_def, mul_assoc (gvAsympCoeff V g) ((d : ℝ) ^ (2 * (g : ℤ) - 3)),
      show (((d : ℝ) + 2) ^ 5)⁻¹ =
        (((d : ℝ) + 2) ^ 3)⁻¹ * (((d : ℝ) + 2) ^ 2)⁻¹ by rw [← mul_inv, ← pow_add]]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul hd_ge hlog_ge (by positivity) (by positivity))
      (gvAsympCoeff_pos hV g).le) (Real.exp_pos _).le
  calc (∑ k ∈ d.divisors.erase 1, (k : ℝ) ^ (2 * (g : ℤ) - 3) * |(gv (d / k) : ℝ)|) /
        gvLeadingAsymp V g d
      ≤ (M * ((d : ℝ) + 2) ^ (6 * g + 1) * Real.exp (Real.pi * V * (d : ℝ))) /
          (gvAsympCoeff V g * (((d : ℝ) + 2) ^ 5)⁻¹ * Real.exp (2 * Real.pi * V * (d : ℝ))) :=
        div_le_div₀ (by positivity) hsum_le
          (mul_pos (mul_pos (gvAsympCoeff_pos hV g) (by positivity)) (Real.exp_pos _)) hlead_ge
    _ = (M / gvAsympCoeff V g * Real.exp (2 * Real.pi * V)) *
          ((((d + 2 : ℕ) : ℝ) ^ (6 * g + 6)) *
            Real.exp (-(Real.pi * V) * ((d + 2 : ℕ) : ℝ))) := by
        rw [show ((d + 2 : ℕ) : ℝ) = (d : ℝ) + 2 by push_cast; rfl,
          show 6 * g + 6 = (6 * g + 1) + 5 by omega, pow_add,
          show -(Real.pi * V) * ((d : ℝ) + 2) =
            Real.pi * V * (d : ℝ) - 2 * Real.pi * V * (d : ℝ) - 2 * Real.pi * V by ring,
          sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
        field_simp [(gvAsympCoeff_pos hV g).ne', (Real.exp_pos _).ne',
          (by positivity : ((d : ℝ) + 2) ^ 5 ≠ 0)]
        rw [← pow_add, show 6 + 6 * g = 6 * g + 1 + 5 by omega]
/-- **Fixed-genus multicover asymptotic equivalence (`\eqref{asympGVg}` & Footnote 4,
`DTgrowthpap_v1.tex:1048–1053`)**: if `0 < V` and `(gv h d : ℝ) ~ gvLeadingAsymp V h d` as
`d → ∞` for every `h ≤ g`, then the Gromov–Witten invariants `multicoverGWFromGV gv g d` satisfy
`GW_d^{(g)} ~ GV_d^{(g)} ~ gvLeadingAsymp V g d` as `d → ∞`. -/
theorem multicoverGWFromGV_isEquivalent_gv {V : ℝ} (hV : 0 < V) {g : ℕ} {gv : ℕ → ℕ → ℚ}
    (hgv : ∀ h ≤ g, (fun d : ℕ ↦ (gv h d : ℝ)) ~[atTop] gvLeadingAsymp V h) :
    ((fun d : ℕ ↦ (multicoverGWFromGV gv g d : ℝ)) ~[atTop] gvLeadingAsymp V g) ∧
      ((fun d : ℕ ↦ (multicoverGWFromGV gv g d : ℝ)) ~[atTop] fun d ↦ (gv g d : ℝ)) := by
  have hmain : (fun d : ℕ ↦ (multicoverGWFromGV gv g d : ℝ)) ~[atTop] gvLeadingAsymp V g := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one (eventually_ge_atTop 3 |>.mono fun d hd ↦
      (gvLeadingAsymp_pos_of_three_le hV g hd).ne')]
    have hg_lim : Tendsto (fun d : ℕ ↦ (gv g d : ℝ) / gvLeadingAsymp V g d) atTop (𝓝 1) :=
      (Asymptotics.isEquivalent_iff_tendsto_one (eventually_ge_atTop 3 |>.mono fun d hd ↦
        (gvLeadingAsymp_pos_of_three_le hV g hd).ne')).mp (hgv g le_rfl)
    rcases Nat.eq_zero_or_pos g with rfl | hg_pos
    · have htail := multicover_divisor_tail_tendsto_zero hV (g := 0) (h := 0) le_rfl (hgv 0 le_rfl)
      let tail0 (d : ℕ) : ℝ :=
        (∑ k ∈ d.divisors.erase 1, (k : ℝ) ^ (2 * (0 : ℤ) - 3) * |(gv 0 (d / k) : ℝ)|) /
          gvLeadingAsymp V 0 d
      let diff0 (d : ℕ) : ℝ :=
        ((multicoverGWFromGV gv 0 d : ℝ) - (gv 0 d : ℝ)) / gvLeadingAsymp V 0 d
      have hbounds : ∀ᶠ d in atTop, -tail0 d ≤ diff0 d ∧ diff0 d ≤ tail0 d := by
        filter_upwards [eventually_ge_atTop 3] with d hd
        have hlead_pos := gvLeadingAsymp_pos_of_three_le hV 0 hd
        have heq : (multicoverGWFromGV gv 0 d : ℝ) - (gv 0 d : ℝ) =
            ∑ k ∈ d.divisors.erase 1, (k : ℝ) ^ (-3 : ℤ) * (gv 0 (d / k) : ℝ) := by
          rw [multicoverGWFromGV_zero, AlgebraicGeometry.gopakumarVafaToGW_def,
            ← Finset.add_sum_erase _ _ (Nat.one_mem_divisors.mpr (by omega))]
          simp only [Algebra.algebraMap_self, RingHom.id_apply, Nat.cast_one, one_pow, div_one,
            one_mul, Nat.div_one]
          push_cast; rw [add_sub_cancel_left]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, one_div]
        have habs : |(multicoverGWFromGV gv 0 d : ℝ) - (gv 0 d : ℝ)| ≤
            ∑ k ∈ d.divisors.erase 1, (k : ℝ) ^ (2 * (0 : ℤ) - 3) * |(gv 0 (d / k) : ℝ)| := by
          rw [heq]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (zpow_nonneg (Nat.cast_nonneg k) _)]; simp
        dsimp [tail0, diff0]; rw [← neg_div]
        exact ⟨div_le_div_of_nonneg_right (abs_le.mp habs).1 hlead_pos.le,
          div_le_div_of_nonneg_right (abs_le.mp habs).2 hlead_pos.le⟩
      have htail_neg : Tendsto (fun d ↦ -tail0 d) atTop (𝓝 0) := by
        rw [← neg_zero]; exact htail.neg
      have hdiff := tendsto_of_tendsto_of_tendsto_of_le_of_le' htail_neg htail
        (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)
      have hcomb := hg_lim.add hdiff; rw [add_zero] at hcomb
      exact hcomb.congr' (Eventually.of_forall fun d ↦ by dsimp [Pi.div_apply, diff0]; ring)
    · have hlow_h : ∀ h < g, Tendsto (fun d : ℕ ↦ (gv h d : ℝ) / gvLeadingAsymp V g d)
          atTop (𝓝 0) := by
        intro h hlt
        have hh_lim : Tendsto (fun d : ℕ ↦ (gv h d : ℝ) / gvLeadingAsymp V h d) atTop (𝓝 1) :=
          (Asymptotics.isEquivalent_iff_tendsto_one (eventually_ge_atTop 3 |>.mono fun d hd ↦
            (gvLeadingAsymp_pos_of_three_le hV h hd).ne')).mp (hgv h hlt.le)
        have hdl_inf : Tendsto (fun d : ℕ ↦ ((d : ℝ) * Real.log (d : ℝ)) ^ (2 * g - 2 * h))
            atTop atTop :=
          (tendsto_pow_atTop (by omega : 2 * g - 2 * h ≠ 0)).comp
            (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
              (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
        have hrat0 : Tendsto (fun d : ℕ ↦ gvLeadingAsymp V h d / gvLeadingAsymp V g d)
            atTop (𝓝 0) := by
          have hc0 := (tendsto_inv_atTop_zero.comp hdl_inf).const_mul
            (gvAsympCoeff V h / gvAsympCoeff V g)
          rw [mul_zero] at hc0
          refine hc0.congr' (eventually_ge_atTop 3 |>.mono fun d hd ↦ ?_)
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
          have hlog_pos : 0 < Real.log (d : ℝ) :=
            Real.log_pos (by exact_mod_cast (by omega : 1 < d))
          dsimp only [Function.comp_def]; rw [gvLeadingAsymp_def, gvLeadingAsymp_def]
          rw [show (d : ℝ) ^ (2 * (g : ℤ) - 3) =
                (d : ℝ) ^ (2 * (h : ℤ) - 3) * (d : ℝ) ^ (2 * g - 2 * h) by
              rw [← zpow_natCast, ← zpow_add₀ hd_pos.ne']; congr 1; omega,
            show (Real.log (d : ℝ)) ^ (2 * (g : ℤ) - 2) =
                (Real.log (d : ℝ)) ^ (2 * (h : ℤ) - 2) * (Real.log (d : ℝ)) ^ (2 * g - 2 * h) by
              rw [← zpow_natCast, ← zpow_add₀ hlog_pos.ne']; congr 1; omega, mul_pow]
          field_simp [hd_pos.ne', hlog_pos.ne', (Real.exp_pos _).ne',
            (gvAsympCoeff_pos hV g).ne', (zpow_pos hd_pos _).ne', (zpow_pos hlog_pos _).ne']
        have hmul := hh_lim.mul hrat0; rw [mul_zero] at hmul
        exact hmul.congr' (eventually_ge_atTop 3 |>.mono fun d hd ↦ by
          field_simp [(gvLeadingAsymp_pos_of_three_le hV h hd).ne'])
      have hk1_0 : Tendsto (fun d : ℕ ↦
          ((gv 0 d * recipSinSqRegSeries.coeff (2 * g) +
            ∑ h ∈ Finset.Ico 1 g, gv h d * (sincRatioSeries ^ (2 * h - 2)).coeff (2 * g - 2 * h) :
              ℚ) : ℝ) / gvLeadingAsymp V g d) atTop (𝓝 0) := by
        have h0_term := (hlow_h 0 hg_pos).mul_const (recipSinSqRegSeries.coeff (2 * g) : ℝ)
        rw [zero_mul] at h0_term
        have hsum_term : Tendsto (fun d : ℕ ↦
            ∑ h ∈ Finset.Ico 1 g, ((gv h d : ℝ) / gvLeadingAsymp V g d) *
              ((sincRatioSeries ^ (2 * h - 2)).coeff (2 * g - 2 * h) : ℝ)) atTop (𝓝 0) := by
          have hs := tendsto_finsetSum (Finset.Ico 1 g) fun h hh ↦ by
            have ht := (hlow_h h (Finset.mem_Ico.mp hh).2).mul_const
              ((sincRatioSeries ^ (2 * h - 2)).coeff (2 * g - 2 * h) : ℝ)
            rwa [zero_mul] at ht
          rwa [Finset.sum_const_zero] at hs
        have hadd := h0_term.add hsum_term; rw [add_zero] at hadd
        refine hadd.congr' (Eventually.of_forall fun d ↦ ?_)
        push_cast; rw [add_div, mul_div_right_comm, Finset.sum_div]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ (mul_div_right_comm _ _ _).symm
      let num_fn (d : ℕ) : ℝ :=
        ((∑ k ∈ d.divisors.erase 1, (k : ℚ) ^ (2 * (g : ℤ) - 3) *
          (gv 0 (d / k) * recipSinSqRegSeries.coeff (2 * g) +
            ∑ h ∈ Finset.Icc 1 g,
              gv h (d / k) * (sincRatioSeries ^ (2 * h - 2)).coeff (2 * g - 2 * h)) : ℚ) : ℝ) /
          gvLeadingAsymp V g d
      have hk2_0 : Tendsto num_fn atTop (𝓝 0) := by
        let C_coeff : ℝ := |(recipSinSqRegSeries.coeff (2 * g) : ℝ)| +
          ∑ h ∈ Finset.Icc 1 g, |((sincRatioSeries ^ (2 * h - 2)).coeff (2 * g - 2 * h) : ℝ)|
        let maj_fn (d : ℕ) : ℝ := C_coeff * ∑ h ∈ Finset.range (g + 1),
          (∑ k ∈ d.divisors.erase 1, (k : ℝ) ^ (2 * (g : ℤ) - 3) * |(gv h (d / k) : ℝ)|) /
            gvLeadingAsymp V g d
        have hmaj : Tendsto maj_fn atTop (𝓝 0) := by
          have hs : Tendsto (fun d : ℕ ↦ ∑ h ∈ Finset.range (g + 1),
              (∑ k ∈ d.divisors.erase 1, (k : ℝ) ^ (2 * (g : ℤ) - 3) * |(gv h (d / k) : ℝ)|) /
                gvLeadingAsymp V g d) atTop (𝓝 0) := by
            simpa using tendsto_finsetSum (Finset.range (g + 1)) fun h hh ↦
              multicover_divisor_tail_tendsto_zero hV (Nat.lt_succ_iff.mp (Finset.mem_range.mp hh))
                (hgv h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)))
          simpa [maj_fn] using hs.const_mul C_coeff
        have hbounds2 : ∀ᶠ d in atTop, -maj_fn d ≤ num_fn d ∧ num_fn d ≤ maj_fn d := by
          filter_upwards [eventually_ge_atTop 3] with d hd
          have hlead_pos := gvLeadingAsymp_pos_of_three_le hV g hd
          have habs_le : |((∑ k ∈ d.divisors.erase 1, (k : ℚ) ^ (2 * (g : ℤ) - 3) *
              (gv 0 (d / k) * recipSinSqRegSeries.coeff (2 * g) +
                ∑ h ∈ Finset.Icc 1 g,
                  gv h (d / k) * (sincRatioSeries ^ (2 * h - 2)).coeff (2 * g - 2 * h)) : ℚ) : ℝ)| ≤
              C_coeff * ∑ h ∈ Finset.range (g + 1),
                ∑ k ∈ d.divisors.erase 1, (k : ℝ) ^ (2 * (g : ℤ) - 3) * |(gv h (d / k) : ℝ)| := by
            push_cast; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (zpow_nonneg (Nat.cast_nonneg k) _)]
            let S := ∑ h ∈ Finset.range (g + 1), |(gv h (d / k) : ℝ)|
            have hle_S : ∀ h ≤ g, |(gv h (d / k) : ℝ)| ≤ S := fun h hh ↦
              Finset.single_le_sum (fun m _ ↦ abs_nonneg (gv m (d / k) : ℝ))
                (Finset.mem_range.mpr (Nat.lt_succ_of_le hh))
            have hinner : |(gv 0 (d / k) : ℝ) * (recipSinSqRegSeries.coeff (2 * g) : ℝ) +
                ∑ h ∈ Finset.Icc 1 g, (gv h (d / k) : ℝ) *
                  ((sincRatioSeries ^ (2 * h - 2)).coeff (2 * g - 2 * h) : ℝ)| ≤ C_coeff * S := by
              calc _ ≤ |(gv 0 (d / k) : ℝ)| * |(recipSinSqRegSeries.coeff (2 * g) : ℝ)| +
                    ∑ h ∈ Finset.Icc 1 g, |(gv h (d / k) : ℝ)| *
                      |((sincRatioSeries ^ (2 * h - 2)).coeff (2 * g - 2 * h) : ℝ)| :=
                  (abs_add_le _ _).trans (add_le_add (by rw [abs_mul])
                    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
                      rw [abs_mul])))
                _ ≤ S * |(recipSinSqRegSeries.coeff (2 * g) : ℝ)| + ∑ h ∈ Finset.Icc 1 g,
                      S * |((sincRatioSeries ^ (2 * h - 2)).coeff (2 * g - 2 * h) : ℝ)| :=
                  add_le_add (mul_le_mul_of_nonneg_right (hle_S 0 (Nat.zero_le g)) (abs_nonneg _))
                    (Finset.sum_le_sum fun h hh ↦ mul_le_mul_of_nonneg_right
                      (hle_S h (Finset.mem_Icc.mp hh).2) (abs_nonneg _))
                _ = C_coeff * S := by rw [← Finset.mul_sum]; dsimp [C_coeff]; ring
            calc (k : ℝ) ^ (2 * (g : ℤ) - 3) * _
                ≤ (k : ℝ) ^ (2 * (g : ℤ) - 3) * (C_coeff * S) :=
                  mul_le_mul_of_nonneg_left hinner (zpow_nonneg (Nat.cast_nonneg k) _)
              _ = C_coeff * ∑ h ∈ Finset.range (g + 1),
                    (k : ℝ) ^ (2 * (g : ℤ) - 3) * |(gv h (d / k) : ℝ)| := by
                  dsimp [S]; rw [← mul_assoc, mul_comm _ C_coeff, mul_assoc, Finset.mul_sum]
          dsimp [maj_fn, num_fn]; rw [← Finset.sum_div, ← mul_div_assoc, ← neg_div]
          exact ⟨div_le_div_of_nonneg_right (abs_le.mp habs_le).1 hlead_pos.le,
            div_le_div_of_nonneg_right (abs_le.mp habs_le).2 hlead_pos.le⟩
        have hmaj_neg : Tendsto (fun d ↦ -maj_fn d) atTop (𝓝 0) := by
          rw [← neg_zero]; exact hmaj.neg
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hmaj_neg hmaj
          (hbounds2.mono fun _ h ↦ h.1) (hbounds2.mono fun _ h ↦ h.2)
      have hcomb := (hg_lim.add hk1_0).add hk2_0
      rw [add_zero, add_zero] at hcomb
      refine hcomb.congr' (eventually_ge_atTop 1 |>.mono fun d hd ↦ ?_)
      dsimp [Pi.div_apply, num_fn]; rw [multicoverGWFromGV_eq_gv_add_lower gv hg_pos hd]
      push_cast; ring
  exact ⟨hmain, hmain.trans (hgv g le_rfl).symm⟩

/-- Stirling asymptotic `(2g)! ~ 2 √(πg) (2g / e)^{2g}` via Robbins's bounds
(`StirlingExpansion`). -/
theorem two_mul_factorial_isEquivalent_stirling :
    (fun g : ℕ ↦ ((2 * g).factorial : ℝ)) ~[atTop]
      fun g : ℕ ↦ 2 * Real.sqrt (Real.pi * g) * ((2 * (g : ℝ) / Real.exp 1) ^ (2 * g)) := by
  have hlim : Tendsto (fun m : ℕ ↦
      (m.factorial : ℝ) / (Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m))
      atTop (𝓝 1) := by
    have h0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹ * 72⁻¹ + (m : ℝ)⁻¹ * 12⁻¹)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹ * 72⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp
          ((tendsto_pow_atTop two_ne_zero).comp
            (tendsto_natCast_atTop_atTop (R := ℝ)))).mul_const (72 : ℝ)⁻¹
      have h2 : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * 12⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (12 : ℝ)⁻¹
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using tendsto_const_nhds.sub h0)
      (by simpa only [add_zero] using tendsto_const_nhds.add h0) ?_ ?_ <;>
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hbd := Real.exp_robbinsRem_sub_abs_le hm
      rw [Real.factorial_eq_stirling_mul_exp_robbinsRem hm,
        mul_div_cancel_left₀ _ (by positivity [Real.pi_pos])]
      simp only [one_div, mul_inv] at hbd
      obtain ⟨hlow, hhigh⟩ := abs_le.mp hbd
      have hpos12 : 0 ≤ (m : ℝ)⁻¹ * 12⁻¹ := by positivity
      linarith
  have htwo : Tendsto (fun g : ℕ ↦ 2 * g) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun g hg ↦ by omega⟩
  have hlim2 := ((Asymptotics.isEquivalent_iff_tendsto_one (eventually_atTop.mpr ⟨1, fun m hm ↦ by
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    positivity [Real.pi_pos]⟩)).mpr hlim).comp_tendsto htwo
  refine hlim2.trans (Filter.EventuallyEq.isEquivalent (eventually_atTop.mpr ⟨1, fun g _ ↦ ?_⟩))
  have hrt : Real.sqrt (2 * Real.pi * ((2 * g : ℕ) : ℝ)) = 2 * Real.sqrt (Real.pi * g) := by
    rw [Nat.cast_mul, Nat.cast_ofNat,
      show 2 * Real.pi * (2 * (g : ℝ)) = 2 ^ 2 * (Real.pi * g) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  dsimp only [Function.comp_apply]; rw [hrt, Nat.cast_mul, Nat.cast_ofNat]

private lemma riemannZeta_two_mul_re_eq {g : ℕ} (hg : 1 ≤ g) :
    (riemannZeta ((2 * g : ℕ) : ℝ)).re = (-1 : ℝ) ^ (g + 1) * (2 : ℝ) ^ (2 * g - 1) *
      Real.pi ^ (2 * g) * (bernoulli (2 * g) : ℝ) / ((2 * g).factorial : ℝ) := by
  have hzC := riemannZeta_two_mul_nat (by omega : g ≠ 0)
  rw [show (2 * (g : ℂ)) = (((2 * g : ℕ) : ℝ) : ℂ) by push_cast; rfl] at hzC
  rw [hzC, show (-1 : ℂ) ^ (g + 1) * (2 : ℂ) ^ (2 * g - 1) * (Real.pi : ℂ) ^ (2 * g) *
      (bernoulli (2 * g) : ℂ) / ((2 * g).factorial : ℂ) = (((-1 : ℝ) ^ (g + 1) *
      (2 : ℝ) ^ (2 * g - 1) * Real.pi ^ (2 * g) * (bernoulli (2 * g) : ℝ) /
      ((2 * g).factorial : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]

/-- `Re ζ(2g) → 1` as `g → ∞`. -/
theorem tendsto_riemannZeta_two_mul_re_atTop :
    Tendsto (fun g : ℕ ↦ (riemannZeta ((2 * g : ℕ) : ℝ)).re) atTop (𝓝 1) := by
  have hpow : Tendsto (fun g : ℕ ↦ (1 / (2 : ℝ) ^ (2 * g - 2)) * (Real.pi ^ 2 / 6)) atTop (𝓝 0) :=
    by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
          (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun g hg ↦ by omega⟩))).mul_const _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add hpow)
    (eventually_atTop.mpr ⟨1, fun g hg ↦ ?_⟩) (eventually_atTop.mpr ⟨1, fun g hg ↦ ?_⟩)
  · have hz := hasSum_zeta_nat (by omega : g ≠ 0)
    rw [riemannZeta_two_mul_re_eq hg, ← hz.tsum_eq]
    simpa using hz.summable.le_tsum 1 (fun _ _ ↦ by positivity)
  · have hz := hasSum_zeta_nat (by omega : g ≠ 0)
    have hs_tail : HasSum (fun n : ℕ ↦ 1 / ((n + 2 : ℕ) : ℝ) ^ (2 * g))
        ((riemannZeta ((2 * g : ℕ) : ℝ)).re - 1) := by
      have hsh := (hasSum_nat_add_iff' 2).mpr hz
      rw [show ∑ n ∈ Finset.range 2, (1 : ℝ) / (n : ℝ) ^ (2 * g) = 1 by
        simp [Finset.sum_range_succ, zero_pow (by omega : 2 * g ≠ 0)]] at hsh
      rwa [← riemannZeta_two_mul_re_eq hg] at hsh
    have hz2 := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
    have hz2_le : ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 := by
      rw [hz2.tsum_eq]; simp [Finset.sum_range_succ]
    have hbound (n : ℕ) : 1 / ((n + 2 : ℕ) : ℝ) ^ (2 * g) ≤
        (1 / (2 : ℝ) ^ (2 * g - 2)) * (1 / ((n + 2 : ℕ) : ℝ) ^ 2) := by
      nth_rw 1 [show 2 * g = 2 + (2 * g - 2) by omega]
      rw [pow_add, mul_comm (((n + 2 : ℕ) : ℝ) ^ 2), one_div_mul_one_div]
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ zero_le_two (by exact_mod_cast (by omega : 2 ≤ n + 2)) _) (by positivity))
    have htsum_le := hs_tail.summable.tsum_le_tsum hbound (hz2.summable.mul_left _)
    rw [hs_tail.tsum_eq, tsum_mul_left] at htsum_le; simp only [one_div] at htsum_le hz2_le ⊢
    linarith [mul_le_mul_of_nonneg_left hz2_le (by positivity : 0 ≤ ((2 : ℝ) ^ (2 * g - 2))⁻¹)]

/-- Exact identity `|B_{2g}| = 2 (2g)! / (2π)^{2g} * Re ζ(2g)` for `1 ≤ g`. -/
theorem abs_bernoulli_two_mul_eq_zeta {g : ℕ} (hg : 1 ≤ g) :
    |(bernoulli (2 * g) : ℝ)| =
      2 * ((2 * g).factorial : ℝ) / (2 * Real.pi) ^ (2 * g) *
        (riemannZeta ((2 * g : ℕ) : ℝ)).re := by
  have h2pow : (2 : ℝ) ^ (2 * g) = 2 * (2 : ℝ) ^ (2 * g - 1) := by
    nth_rw 1 [show 2 * g = 1 + (2 * g - 1) by omega]; rw [pow_add, pow_one]
  rw [riemannZeta_two_mul_re_eq hg, Real.abs_bernoulli_two_mul g hg, mul_pow, h2pow]
  field_simp [Real.pi_ne_zero, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * g))]

/-- Asymptotic growth of even Bernoulli numbers (`L1310`): `|B_{2g}| ~ 4 √(πg) (g / (πe))^{2g}`. -/
theorem abs_bernoulli_two_mul_isEquivalent :
    (fun g : ℕ ↦ |(bernoulli (2 * g) : ℝ)|) ~[atTop]
      fun g : ℕ ↦ 4 * Real.sqrt (Real.pi * g) * ((g : ℝ) / (Real.pi * Real.exp 1)) ^ (2 * g) := by
  have hne : ∀ᶠ g : ℕ in atTop, 4 * Real.sqrt (Real.pi * g) *
      ((g : ℝ) / (Real.pi * Real.exp 1)) ^ (2 * g) ≠ 0 := eventually_atTop.mpr ⟨1, fun g hg ↦ by
    have hg0 : (0 : ℝ) < g := Nat.cast_pos.mpr hg; positivity [Real.pi_pos, Real.exp_pos 1]⟩
  rw [Asymptotics.isEquivalent_iff_tendsto_one hne]
  have hst := (Asymptotics.isEquivalent_iff_tendsto_one (eventually_atTop.mpr ⟨1, fun g hg ↦ by
    have hg0 : (0 : ℝ) < g := Nat.cast_pos.mpr hg
    positivity [Real.pi_pos, Real.exp_pos 1]⟩)).mp two_mul_factorial_isEquivalent_stirling
  have hratio : (fun g : ℕ ↦ |(bernoulli (2 * g) : ℝ)| /
        (4 * Real.sqrt (Real.pi * g) * ((g : ℝ) / (Real.pi * Real.exp 1)) ^ (2 * g))) =ᶠ[atTop]
      fun g : ℕ ↦ ((2 * g).factorial : ℝ) /
        (2 * Real.sqrt (Real.pi * g) * ((2 * (g : ℝ) / Real.exp 1) ^ (2 * g))) *
        (riemannZeta ((2 * g : ℕ) : ℝ)).re := by
    filter_upwards [eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩] with g hg
    have hg0 : (0 : ℝ) < g := Nat.cast_pos.mpr hg
    rw [abs_bernoulli_two_mul_eq_zeta hg]; simp only [div_pow, mul_pow]
    rw [show (4 : ℝ) = 2 * 2 by norm_num]
    field_simp [Real.pi_ne_zero, hg0.ne', (Real.exp_pos 1).ne']
  exact (tendsto_congr' hratio).mpr (by simpa using hst.mul tendsto_riemannZeta_two_mul_re_atTop)

/-- Large-`g` asymptotics `\eqref{ag-largeg}`:
`a_g ~ (g / π²) (V / (4π²))^{2g - 2}` as `g → ∞`. -/
theorem gvAsympCoeff_isEquivalent_atTop {V : ℝ} (hV : 0 < V) :
    gvAsympCoeff V ~[atTop]
      fun g : ℕ ↦ (g : ℝ) / Real.pi ^ 2 * (V / (4 * Real.pi ^ 2)) ^ (2 * (g : ℤ) - 2) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one (eventually_atTop.mpr ⟨1, fun g hg ↦
    mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero 2 Real.pi_ne_zero))
      (zpow_ne_zero _ (div_ne_zero hV.ne' (by positivity [Real.pi_pos])))⟩)]
  have hratio : (fun g : ℕ ↦ gvAsympCoeff V g /
        ((g : ℝ) / Real.pi ^ 2 * (V / (4 * Real.pi ^ 2)) ^ (2 * (g : ℤ) - 2))) =ᶠ[atTop]
      fun g : ℕ ↦ ((2 * (g : ℝ) - 1) / (2 * (g : ℝ))) * (riemannZeta ((2 * g : ℕ) : ℝ)).re := by
    filter_upwards [eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩] with g hg
    rw [gvAsympCoeff_eq_trigBernoulli V hg, Real.trigBernoulliReciprocalCoeff_eq_zeta hg,
      show 2 * (g : ℤ) - 2 = ((2 * g - 2 : ℕ) : ℤ) by rw [Nat.cast_sub (by omega)]; norm_num,
      zpow_natCast]
    simp only [div_pow, mul_pow]
    rw [show (2 : ℝ) ^ (2 * g - 1) = 2 * (2 : ℝ) ^ (2 * g - 2) by
        nth_rw 1 [show 2 * g - 1 = 1 + (2 * g - 2) by omega]; rw [pow_add, pow_one],
      show Real.pi ^ (2 * g) = Real.pi ^ 2 * Real.pi ^ (2 * g - 2) by
        nth_rw 1 [show 2 * g = 2 + (2 * g - 2) by omega]; rw [pow_add],
      show (4 : ℝ) ^ (2 * g - 2) = (2 : ℝ) ^ (2 * g - 2) * (2 : ℝ) ^ (2 * g - 2) by
        rw [← mul_pow]; norm_num,
      show (Real.pi ^ 2) ^ (2 * g - 2) = Real.pi ^ (2 * g - 2) * Real.pi ^ (2 * g - 2) by
        rw [← mul_pow, sq]]
    field_simp [hV.ne', Real.pi_ne_zero, (Nat.cast_ne_zero.mpr (by omega) : (g : ℝ) ≠ 0)]
  have h2g1 : Tendsto (fun g : ℕ ↦ (2 * (g : ℝ) - 1) / (2 * (g : ℝ))) atTop (𝓝 1) := by
    have h1 : (fun g : ℕ ↦ (2 * (g : ℝ) - 1) / (2 * (g : ℝ))) =ᶠ[atTop]
        fun g : ℕ ↦ 1 - (2 : ℝ)⁻¹ * (g : ℝ)⁻¹ := by
      filter_upwards [eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩] with g hg
      field_simp [(Nat.cast_ne_zero.mpr (by omega) : (g : ℝ) ≠ 0)]
    exact (tendsto_congr' h1).mpr (by
      simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := (2 : ℝ)⁻¹)).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)))
  exact (tendsto_congr' hratio).mpr (by simpa using h2g1.mul tendsto_riemannZeta_two_mul_re_atTop)

end LaplaceResummationAndAsymptotics

end Papers.arxiv_2605_19552
