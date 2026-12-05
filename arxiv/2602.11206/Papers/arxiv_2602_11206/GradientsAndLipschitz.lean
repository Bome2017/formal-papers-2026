module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Marie Antonio Miñoza, "UltraLIF: Fully
   Differentiable Spiking Neural Networks via Ultradiscretization and Max-Plus Algebra",
   arXiv:2602.11206 (v1), https://arxiv.org/abs/2602.11206v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2602_11206.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Gradient Bounds, Temperature Scaling, Smoothness, and Lipschitz Continuity for UltraLIF

Formalizes the gradient, smoothness, and Lipschitz continuity properties of ultradiscretized
spiking neural networks from Sections 5.2, 5.3, and Appendix C.2 of the paper:

1. **Bounded non-vanishing gradients**: exact derivative formula for the temperature-scaled
   logistic spike activation `v ↦ sigmoidTemp ε (v - θ)`, strict positivity and uniform upper bound
   `0 < deriv ≤ 1 / (4 * ε)` with equality at threshold `v = θ`, and the single-layer single-weight
   gradient bound `|∂s_ε / ∂W_{ij}| ≤ ‖x‖ / (4 * ε)`.
2. **Gradient scaling**: strict anti-monotonicity of the peak gradient bound `1 / (4 * ε)` in `ε`,
   vanishing off-threshold gradients and divergence at threshold as `ε → 0⁺`, and flattening to
   constant `1 / 2` with vanishing gradients as `ε → +∞`.
3. **Forward-backward consistency**: `ContDiff ℝ ω` (real-analytic smoothness) and global
   differentiability of `lseTemp`, `sigmoidTemp`, `ultralifNextVoltage`, `ultradlifNextVoltage`,
   and `feedforwardLayerStep` for `ε > 0`, together with exact chain-rule compositions via
   `HasFDerivAt.comp`.
4. **Lipschitz continuity**: `1`-Lipschitz continuity of `lseTemp s ε` in the supremum norm on
   `ι → ℝ` and `(4 * ε)⁻¹`-Lipschitz continuity of `sigmoidTemp ε` on `ℝ` for `ε > 0`.

## Main declarations

- `Papers.arxiv_2602_11206.hasDerivAt_sigmoidTemp_sub`,
  `Papers.arxiv_2602_11206.deriv_sigmoidTemp_sub`,
  `Papers.arxiv_2602_11206.deriv_sigmoidTemp_sub_pos`,
  `Papers.arxiv_2602_11206.deriv_sigmoidTemp_sub_le`,
  `Papers.arxiv_2602_11206.deriv_sigmoidTemp_sub_self`,
  `Papers.arxiv_2602_11206.singleNeuronWeightMap`,
  `Papers.arxiv_2602_11206.hasDerivAt_singleNeuronWeightMap`,
  `Papers.arxiv_2602_11206.abs_deriv_singleNeuronWeightMap_le`,
  `Papers.arxiv_2602_11206.abs_deriv_singleNeuronWeightMap_self_le`: bounded non-vanishing
  spike and synaptic-weight gradients.
- `Papers.arxiv_2602_11206.inv_four_mul_strictAnti`,
  `Papers.arxiv_2602_11206.tendsto_deriv_sigmoidTemp_sub_nhdsGT_zero`,
  `Papers.arxiv_2602_11206.tendsto_deriv_sigmoidTemp_sub_self_nhdsGT_zero`,
  `Papers.arxiv_2602_11206.tendsto_sigmoidTemp_sub_atTop`,
  `Papers.arxiv_2602_11206.tendsto_deriv_sigmoidTemp_sub_atTop`: temperature scaling and
  asymptotic gradient behavior as `ε → 0⁺` and `ε → +∞`.
- `Papers.arxiv_2602_11206.contDiff_lseTemp`,
  `Papers.arxiv_2602_11206.contDiff_sigmoidTemp`,
  `Papers.arxiv_2602_11206.contDiff_ultralifNextVoltage`,
  `Papers.arxiv_2602_11206.contDiff_ultradlifNextVoltage`,
  `Papers.arxiv_2602_11206.contDiff_feedforwardLayerStep`,
  `Papers.arxiv_2602_11206.contDiff_feedforwardLayerStep_weights`,
  `Papers.arxiv_2602_11206.hasFDerivAt_feedforwardLayerStep_comp`,
  `Papers.arxiv_2602_11206.hasFDerivAt_feedforwardLayerStep_comp_weights`: smoothness and exact
  chain-rule forward-backward gradient consistency.
- `Papers.arxiv_2602_11206.lipschitzWith_lseTemp`,
  `Papers.arxiv_2602_11206.lipschitzWith_lseFin`,
  `Papers.arxiv_2602_11206.lipschitzWith_sigmoidTemp`,
  `Papers.arxiv_2602_11206.lipschitzWith_ultralifSpike`: `1`-Lipschitz log-sum-exp and
  `(4 * ε)⁻¹`-Lipschitz scaled sigmoid bounds.

## Source correspondence

Compiled source: `main_arxiv.tex` (`arXiv:2602.11206v1`):
- Section 5.2: `hasDerivAt_sigmoidTemp_sub`, `deriv_sigmoidTemp_sub`,
  `deriv_sigmoidTemp_sub_pos`, `deriv_sigmoidTemp_sub_le`, `deriv_sigmoidTemp_sub_self`,
  `singleNeuronWeightMap`, `hasDerivAt_singleNeuronWeightMap`,
  `abs_deriv_singleNeuronWeightMap_le`, `abs_deriv_singleNeuronWeightMap_self_le`.
- Section 5.2: `inv_four_mul_strictAnti`,
  `deriv_sigmoidTemp_sub_le_of_lt`, `tendsto_deriv_sigmoidTemp_sub_nhdsGT_zero`,
  `tendsto_deriv_sigmoidTemp_sub_self_nhdsGT_zero`, `tendsto_sigmoidTemp_sub_atTop`,
  `tendsto_deriv_sigmoidTemp_sub_atTop`.
- Section 5.3: `contDiff_lseTemp`, `differentiable_lseTemp`,
  `contDiff_sigmoidTemp`, `differentiable_sigmoidTemp`, `contDiff_ultralifNextVoltage`,
  `contDiff_ultradlifNextVoltage`, `contDiff_feedforwardLayerStep`,
  `contDiff_feedforwardLayerStep_weights`, `hasFDerivAt_feedforwardLayerStep_comp`,
  `hasFDerivAt_feedforwardLayerStep_comp_weights`.
- Appendix C.2: `lipschitzWith_lseTemp`, `lipschitzWith_lseFin`,
  `lipschitzWith_sigmoidTemp`, `lipschitzWith_ultralifSpike`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2602_11206

open scoped ContDiff Topology Matrix.Norms.Elementwise

/-! ### Section 5.2: Bounded Non-Vanishing Gradients -/

/-- The temperature-scaled sigmoid `sigmoidTemp ε x` is strictly positive for all `ε, x : ℝ`. -/
theorem sigmoidTemp_pos (ε x : ℝ) : 0 < sigmoidTemp ε x := by
  rw [sigmoidTemp_def]
  exact Real.sigmoid_pos (x / ε)

/-- The temperature-scaled sigmoid `sigmoidTemp ε x` is strictly less than `1` for all `ε, x : ℝ`.
-/
theorem sigmoidTemp_lt_one (ε x : ℝ) : sigmoidTemp ε x < 1 := by
  rw [sigmoidTemp_def]
  exact Real.sigmoid_lt_one (x / ε)

private lemma mul_one_sub_le_quarter (p : ℝ) : p * (1 - p) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (p - 1 / 2)]

/-- Derivative of the shifted temperature-scaled sigmoid `v ↦ sigmoidTemp ε (v - θ)` for `ε ≠ 0`. -/
theorem hasDerivAt_sigmoidTemp_sub {ε : ℝ} (hε : ε ≠ 0) (θ v : ℝ) :
    HasDerivAt (fun u ↦ sigmoidTemp ε (u - θ))
      (sigmoidTemp ε (v - θ) * (1 - sigmoidTemp ε (v - θ)) / ε) v := by
  have hlin : HasDerivAt (fun u ↦ (u - θ) / ε) (1 / ε) v :=
    ((hasDerivAt_id v).sub_const θ).div_const ε
  have hcomp := (Real.hasDerivAt_sigmoid ((v - θ) / ε)).comp v hlin
  have hfun : (Real.sigmoid ∘ fun u ↦ (u - θ) / ε) = fun u ↦ sigmoidTemp ε (u - θ) := by
    funext u
    simp [sigmoidTemp_def]
  rw [hfun] at hcomp
  convert hcomp using 1
  simp only [sigmoidTemp_def]
  field_simp [hε]

/-- Pointwise `deriv` formula for `v ↦ sigmoidTemp ε (v - θ)` when `ε ≠ 0`. -/
theorem deriv_sigmoidTemp_sub {ε : ℝ} (hε : ε ≠ 0) (θ v : ℝ) :
    deriv (fun u ↦ sigmoidTemp ε (u - θ)) v =
      sigmoidTemp ε (v - θ) * (1 - sigmoidTemp ε (v - θ)) / ε :=
  (hasDerivAt_sigmoidTemp_sub hε θ v).deriv

/-- For `ε > 0`, the spike activation derivative `∂s_ε / ∂v` is strictly positive everywhere. -/
theorem deriv_sigmoidTemp_sub_pos {ε : ℝ} (hε : 0 < ε) (θ v : ℝ) :
    0 < deriv (fun u ↦ sigmoidTemp ε (u - θ)) v := by
  rw [deriv_sigmoidTemp_sub hε.ne' θ v]
  exact div_pos (mul_pos (sigmoidTemp_pos ε _) (sub_pos.mpr (sigmoidTemp_lt_one ε _))) hε

/-- For `ε > 0`, the spike activation derivative `∂s_ε / ∂v` is uniformly bounded above by
`1 / (4 * ε)`. -/
theorem deriv_sigmoidTemp_sub_le {ε : ℝ} (hε : 0 < ε) (θ v : ℝ) :
    deriv (fun u ↦ sigmoidTemp ε (u - θ)) v ≤ 1 / (4 * ε) := by
  rw [deriv_sigmoidTemp_sub hε.ne' θ v]
  calc
    sigmoidTemp ε (v - θ) * (1 - sigmoidTemp ε (v - θ)) / ε
      ≤ (1 / 4) / ε := div_le_div_of_nonneg_right (mul_one_sub_le_quarter _) hε.le
    _ = 1 / (4 * ε) := by ring

/-- At threshold `v = θ`, the spike activation derivative attains the exact peak value
`1 / (4 * ε)`. -/
theorem deriv_sigmoidTemp_sub_self {ε : ℝ} (hε : ε ≠ 0) (θ : ℝ) :
    deriv (fun u ↦ sigmoidTemp ε (u - θ)) θ = 1 / (4 * ε) := by
  rw [deriv_sigmoidTemp_sub hε θ θ]
  simp only [sub_self, sigmoidTemp_def, zero_div, Real.sigmoid_zero]
  norm_num
  ring

/-- Derivative of the temporal UltraLIF spike activation `ultralifSpike ε θ` for `ε ≠ 0`. -/
theorem hasDerivAt_ultralifSpike {ε : ℝ} (hε : ε ≠ 0) (θ v : ℝ) :
    HasDerivAt (ultralifSpike ε θ)
      (ultralifSpike ε θ v * (1 - ultralifSpike ε θ v) / ε) v := by
  have hfun : ultralifSpike ε θ = fun u ↦ sigmoidTemp ε (u - θ) := by
    funext u
    exact ultralifSpike_def ε θ u
  rw [hfun]
  simpa only [ultralifSpike_def] using hasDerivAt_sigmoidTemp_sub hε θ v

/-- Single-layer single-weight map `w_ij ↦ s_{i,ε}(W[i, j := w_ij])` for a feedforward UltraLIF
neuron `i` with respect to synaptic weight `(i, j)`. -/
@[expose] noncomputable def singleNeuronWeightMap {m d : ℕ} (ε τ₀ θ vPrev : ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) (x : Fin d → ℝ)
    (i : Fin m) (j : Fin d) (w_ij : ℝ) : ℝ :=
  ultralifSpike ε θ (ultralifPreVoltage ε τ₀ vPrev
    (affineLayerCurrent (Function.update W i (Function.update (W i) j w_ij)) b x i))

/-- Definitional expansion of `singleNeuronWeightMap`. -/
lemma singleNeuronWeightMap_def {m d : ℕ} (ε τ₀ θ vPrev : ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) (x : Fin d → ℝ)
    (i : Fin m) (j : Fin d) (w_ij : ℝ) :
    singleNeuronWeightMap ε τ₀ θ vPrev W b x i j w_ij =
      ultralifSpike ε θ (ultralifPreVoltage ε τ₀ vPrev
        (affineLayerCurrent (Function.update W i (Function.update (W i) j w_ij)) b x i)) :=
  rfl

/-- Evaluating `singleNeuronWeightMap` at the unperturbed weight `W i j` recovers the unperturbed
spike output of neuron `i`. -/
@[simp]
lemma singleNeuronWeightMap_self {m d : ℕ} (ε τ₀ θ vPrev : ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) (x : Fin d → ℝ)
    (i : Fin m) (j : Fin d) :
    singleNeuronWeightMap ε τ₀ θ vPrev W b x i j (W i j) =
      ultralifSpike ε θ (ultralifPreVoltage ε τ₀ vPrev (affineLayerCurrent W b x i)) := by
  have hW :
      (Function.update (W : Fin m → Fin d → ℝ) i (Function.update (W i) j (W i j)) :
        Matrix (Fin m) (Fin d) ℝ) = W := by
    ext r c
    rw [Function.update_eq_self]
    by_cases hr : r = i
    · subst hr
      rw [Function.update_self r (W r) (W : Fin m → Fin d → ℝ)]
    · rw [Function.update_of_ne hr (W i) (W : Fin m → Fin d → ℝ)]
  rw [singleNeuronWeightMap_def, hW]

private lemma hasDerivAt_affineLayerCurrent_weight {m d : ℕ}
    (W : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) (x : Fin d → ℝ)
    (i : Fin m) (j : Fin d) (w_ij : ℝ) :
    HasDerivAt
      (fun w ↦ affineLayerCurrent (Function.update W i (Function.update (W i) j w)) b x i)
      (x j) w_ij := by
  have hrew :
      (fun w ↦ affineLayerCurrent (Function.update W i (Function.update (W i) j w)) b x i) =
        fun w ↦ w * x j + ((∑ k ∈ Finset.univ.erase j, W i k * x k) + b i) := by
    funext w
    have hrow :
        (Function.update (W : Fin m → Fin d → ℝ) i (Function.update (W i) j w)) i =
          Function.update (W i) j w :=
      Function.update_self i (Function.update (W i) j w) (W : Fin m → Fin d → ℝ)
    rw [affineLayerCurrent_def
      (Function.update (W : Fin m → Fin d → ℝ) i (Function.update (W i) j w)) b x i, hrow]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    have herase :
        ∑ k ∈ Finset.univ.erase j, Function.update (W i) j w k * x k =
          ∑ k ∈ Finset.univ.erase j, W i k * x k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [herase]
    ring
  rw [hrew]
  simpa using ((hasDerivAt_id w_ij).mul_const (x j)).add_const
    ((∑ k ∈ Finset.univ.erase j, W i k * x k) + b i)

private lemma hasDerivAt_ultralifPreVoltage_input {ε : ℝ} (hε : ε ≠ 0)
    (τ₀ vPrev input : ℝ) :
    HasDerivAt (ultralifPreVoltage ε τ₀ vPrev)
      (Real.exp (input / ε) /
        (Real.exp ((vPrev + Real.log τ₀) / ε) + Real.exp (input / ε))) input := by
  set a : ℝ := vPrev + Real.log τ₀
  have hrew :
      ultralifPreVoltage ε τ₀ vPrev =
        fun u ↦ ε * Real.log (Real.exp (a / ε) + Real.exp (u / ε)) := by
    funext u
    rw [ultralifPreVoltage_def, lseFin_def, lseTemp_def, Finset.logSumExp_def, Fin.sum_univ_two]
    rfl
  rw [hrew]
  have hdiv : HasDerivAt (fun u ↦ u / ε) (1 / ε) input := (hasDerivAt_id input).div_const ε
  have hexp : HasDerivAt (fun u ↦ Real.exp (u / ε)) (Real.exp (input / ε) * (1 / ε)) input :=
    hdiv.exp
  have hsum :
      HasDerivAt (fun u ↦ Real.exp (a / ε) + Real.exp (u / ε))
        (Real.exp (input / ε) * (1 / ε)) input :=
    hexp.const_add (Real.exp (a / ε))
  have hpos : Real.exp (a / ε) + Real.exp (input / ε) ≠ 0 := by positivity
  have hlog :
      HasDerivAt (fun u ↦ Real.log (Real.exp (a / ε) + Real.exp (u / ε)))
        ((Real.exp (input / ε) * (1 / ε)) /
          (Real.exp (a / ε) + Real.exp (input / ε))) input :=
    hsum.log hpos
  convert hlog.const_mul ε using 1
  field_simp

/-- Exact chain-rule derivative of `singleNeuronWeightMap` with respect to synaptic weight
`w_ij`. -/
theorem hasDerivAt_singleNeuronWeightMap {m d : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    (τ₀ θ vPrev : ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) (x : Fin d → ℝ)
    (i : Fin m) (j : Fin d) (w_ij : ℝ) :
    HasDerivAt (singleNeuronWeightMap ε τ₀ θ vPrev W b x i j)
      ((ultralifSpike ε θ (ultralifPreVoltage ε τ₀ vPrev
          (affineLayerCurrent (Function.update W i (Function.update (W i) j w_ij)) b x i)) *
        (1 - ultralifSpike ε θ (ultralifPreVoltage ε τ₀ vPrev
          (affineLayerCurrent (Function.update W i (Function.update (W i) j w_ij)) b x i))) / ε) *
       (Real.exp (affineLayerCurrent
          (Function.update W i (Function.update (W i) j w_ij)) b x i / ε) /
        (Real.exp ((vPrev + Real.log τ₀) / ε) +
          Real.exp (affineLayerCurrent
            (Function.update W i (Function.update (W i) j w_ij)) b x i / ε))) *
       x j) w_ij := by
  have h1 := hasDerivAt_affineLayerCurrent_weight W b x i j w_ij
  have h2 := hasDerivAt_ultralifPreVoltage_input hε τ₀ vPrev
    (affineLayerCurrent (Function.update W i (Function.update (W i) j w_ij)) b x i)
  have h3 := hasDerivAt_ultralifSpike hε θ (ultralifPreVoltage ε τ₀ vPrev
    (affineLayerCurrent (Function.update W i (Function.update (W i) j w_ij)) b x i))
  have hcomp := h3.comp w_ij (h2.comp w_ij h1)
  have hfun :
      (ultralifSpike ε θ ∘ ultralifPreVoltage ε τ₀ vPrev ∘
        fun w ↦ affineLayerCurrent (Function.update W i (Function.update (W i) j w)) b x i) =
      singleNeuronWeightMap ε τ₀ θ vPrev W b x i j := by
    funext w
    rfl
  rw [hfun] at hcomp
  convert hcomp using 1
  ring

/-- For `ε > 0`, the synaptic-weight gradient of a single UltraLIF neuron satisfies
`|∂s_{i,ε} / ∂w_ij| ≤ ‖x‖ / (4 * ε)` at every weight value `w_ij`. -/
theorem abs_deriv_singleNeuronWeightMap_le {m d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (τ₀ θ vPrev : ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) (x : Fin d → ℝ)
    (i : Fin m) (j : Fin d) (w_ij : ℝ) :
    |deriv (singleNeuronWeightMap ε τ₀ θ vPrev W b x i j) w_ij| ≤ ‖x‖ / (4 * ε) := by
  rw [(hasDerivAt_singleNeuronWeightMap hε.ne' τ₀ θ vPrev W b x i j w_ij).deriv]
  set I₀ := affineLayerCurrent (Function.update W i (Function.update (W i) j w_ij)) b x i
  set vTilde := ultralifPreVoltage ε τ₀ vPrev I₀
  set s := ultralifSpike ε θ vTilde
  set p := Real.exp (I₀ / ε) / (Real.exp ((vPrev + Real.log τ₀) / ε) + Real.exp (I₀ / ε))
  have hs_pos : 0 < s := by
    rw [show s = sigmoidTemp ε (vTilde - θ) from ultralifSpike_def ε θ vTilde]
    exact sigmoidTemp_pos ε _
  have hs_lt : s < 1 := by
    rw [show s = sigmoidTemp ε (vTilde - θ) from ultralifSpike_def ε θ vTilde]
    exact sigmoidTemp_lt_one ε _
  have hds_nonneg : 0 ≤ s * (1 - s) / ε :=
    div_nonneg (mul_nonneg hs_pos.le (sub_nonneg.mpr hs_lt.le)) hε.le
  have hds_le : s * (1 - s) / ε ≤ 1 / (4 * ε) := by
    calc
      s * (1 - s) / ε ≤ (1 / 4) / ε :=
        div_le_div_of_nonneg_right (mul_one_sub_le_quarter s) hε.le
      _ = 1 / (4 * ε) := by ring
  have hp_nonneg : 0 ≤ p := by positivity
  have hp_le : p ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Real.exp_pos ((vPrev + Real.log τ₀) / ε)]
  have hxj : |x j| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
  rw [abs_mul, abs_mul, abs_of_nonneg hds_nonneg, abs_of_nonneg hp_nonneg]
  calc
    (s * (1 - s) / ε) * p * |x j|
      ≤ (1 / (4 * ε)) * 1 * ‖x‖ := by gcongr
    _ = ‖x‖ / (4 * ε) := by ring

/-- At the unperturbed weight matrix `W`, `|∂s_{i,ε} / ∂W_{ij}| ≤ ‖x‖ / (4 * ε)`. -/
theorem abs_deriv_singleNeuronWeightMap_self_le {m d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (τ₀ θ vPrev : ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) (x : Fin d → ℝ)
    (i : Fin m) (j : Fin d) :
    |deriv (singleNeuronWeightMap ε τ₀ θ vPrev W b x i j) (W i j)| ≤ ‖x‖ / (4 * ε) :=
  abs_deriv_singleNeuronWeightMap_le hε τ₀ θ vPrev W b x i j (W i j)

/-! ### Section 5.2: Gradient Scaling -/

/-- Strict anti-monotonicity of the peak spike gradient bound `1 / (4 * ε)` in temperature `ε > 0`.
-/
theorem inv_four_mul_strictAnti {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hlt : ε₁ < ε₂) :
    1 / (4 * ε₂) < 1 / (4 * ε₁) :=
  one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- Any spike derivative at higher temperature `ε₂ > ε₁ > 0` is strictly smaller than the
at-threshold peak derivative at `ε₁`. -/
theorem deriv_sigmoidTemp_sub_le_of_lt {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hlt : ε₁ < ε₂) (θ v : ℝ) :
    deriv (fun u ↦ sigmoidTemp ε₂ (u - θ)) v < deriv (fun u ↦ sigmoidTemp ε₁ (u - θ)) θ := by
  have hε₂ : 0 < ε₂ := hε₁.trans hlt
  calc
    deriv (fun u ↦ sigmoidTemp ε₂ (u - θ)) v ≤ 1 / (4 * ε₂) :=
      deriv_sigmoidTemp_sub_le hε₂ θ v
    _ < 1 / (4 * ε₁) := inv_four_mul_strictAnti hε₁ hlt
    _ = deriv (fun u ↦ sigmoidTemp ε₁ (u - θ)) θ :=
      (deriv_sigmoidTemp_sub_self hε₁.ne' θ).symm

private lemma sigmoid_mul_one_sub_le_exp_neg_abs (z : ℝ) :
    Real.sigmoid z * (1 - Real.sigmoid z) ≤ Real.exp (-|z|) := by
  have hsym :
      Real.sigmoid (-z) * (1 - Real.sigmoid (-z)) = Real.sigmoid z * (1 - Real.sigmoid z) := by
    rw [Real.sigmoid_neg]
    ring
  have hnonneg (w : ℝ) : Real.sigmoid w * (1 - Real.sigmoid w) ≤ Real.exp (-w) := by
    have h1 : 1 - Real.sigmoid w = Real.sigmoid w * Real.exp (-w) := by
      rw [Real.sigmoid_mul_rexp_neg, Real.sigmoid_neg]
    rw [h1, ← mul_assoc]
    have hsq : Real.sigmoid w * Real.sigmoid w ≤ 1 := by
      nlinarith [Real.sigmoid_nonneg w, Real.sigmoid_le_one w]
    exact mul_le_of_le_one_left (Real.exp_nonneg _) hsq
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]
    exact hnonneg z
  · rw [abs_of_nonpos hz, ← hsym]
    exact hnonneg (-z)

private lemma tendsto_mul_exp_neg_atTop :
    Filter.Tendsto (fun y : ℝ ↦ y * Real.exp (-y)) Filter.atTop (nhds 0) := by
  have hhalf : Filter.Tendsto (fun y : ℝ ↦ 2 * Real.exp (-(y / 2))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun y : ℝ ↦ -(y / 2)) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_id.atTop_div_const (by norm_num))
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp h1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhalf ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with y hy
    exact mul_nonneg hy (Real.exp_nonneg _)
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with y hy
    have hexp_half : y ≤ 2 * Real.exp (y / 2) := by
      linarith [Real.add_one_le_exp (y / 2)]
    calc
      y * Real.exp (-y) ≤ (2 * Real.exp (y / 2)) * Real.exp (-y) :=
        mul_le_mul_of_nonneg_right hexp_half (Real.exp_nonneg _)
      _ = 2 * Real.exp (-(y / 2)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- Away from threshold (`v ≠ θ`), the spike gradient vanishes as `ε → 0⁺`. -/
theorem tendsto_deriv_sigmoidTemp_sub_nhdsGT_zero {θ v : ℝ} (hv : v ≠ θ) :
    Filter.Tendsto (fun ε ↦ deriv (fun u ↦ sigmoidTemp ε (u - θ)) v)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  set c : ℝ := |v - θ|
  have hc : 0 < c := abs_pos.mpr (sub_ne_zero.mpr hv)
  have hinv : Filter.Tendsto (fun ε : ℝ ↦ ε⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero
  have hy : Filter.Tendsto (fun ε : ℝ ↦ c / ε) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    simpa only [div_eq_mul_inv] using hinv.const_mul_atTop hc
  have hupper :
      Filter.Tendsto (fun ε : ℝ ↦ c⁻¹ * ((c / ε) * Real.exp (-(c / ε))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_mul_exp_neg_atTop.comp hy)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (deriv_sigmoidTemp_sub_pos hε θ v).le
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [deriv_sigmoidTemp_sub hε.ne' θ v, sigmoidTemp_def]
    have hbound := sigmoid_mul_one_sub_le_exp_neg_abs ((v - θ) / ε)
    rw [abs_div, abs_of_pos hε] at hbound
    calc
      Real.sigmoid ((v - θ) / ε) * (1 - Real.sigmoid ((v - θ) / ε)) / ε
        ≤ Real.exp (-(c / ε)) / ε := div_le_div_of_nonneg_right hbound hε.le
      _ = c⁻¹ * ((c / ε) * Real.exp (-(c / ε))) := by
        field_simp [hc.ne', hε.ne']

/-- At threshold (`v = θ`), the spike gradient diverges to `+∞` as `ε → 0⁺`. -/
theorem tendsto_deriv_sigmoidTemp_sub_self_nhdsGT_zero (θ : ℝ) :
    Filter.Tendsto (fun ε ↦ deriv (fun u ↦ sigmoidTemp ε (u - θ)) θ)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have h4 : Filter.Tendsto (fun ε : ℝ ↦ 4 * ε) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero 4)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact mul_pos (by norm_num) hε
  have hinv := tendsto_inv_nhdsGT_zero.comp h4
  refine Filter.Tendsto.congr' ?_ hinv
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp only [Function.comp_apply, deriv_sigmoidTemp_sub_self hε.ne' θ, one_div]

/-- In the high-temperature limit `ε → +∞`, the scaled spike activation converges to `1 / 2`. -/
theorem tendsto_sigmoidTemp_sub_atTop (θ v : ℝ) :
    Filter.Tendsto (fun ε ↦ sigmoidTemp ε (v - θ)) Filter.atTop (nhds (1 / 2)) := by
  have hdiv : Filter.Tendsto (fun ε : ℝ ↦ (v - θ) / ε) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have hcomp := (continuous_sigmoid.tendsto 0).comp hdiv
  have hrew : (Real.sigmoid ∘ fun ε : ℝ ↦ (v - θ) / ε) = fun ε ↦ sigmoidTemp ε (v - θ) := by
    funext ε
    exact (sigmoidTemp_def ε (v - θ)).symm
  rw [hrew, Real.sigmoid_zero] at hcomp
  simpa only [one_div] using hcomp

/-- In the high-temperature limit `ε → +∞`, the spike gradient vanishes everywhere. -/
theorem tendsto_deriv_sigmoidTemp_sub_atTop (θ v : ℝ) :
    Filter.Tendsto (fun ε ↦ deriv (fun u ↦ sigmoidTemp ε (u - θ)) v) Filter.atTop (nhds 0) := by
  have h4 : Filter.Tendsto (fun ε : ℝ ↦ 4 * ε) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
  have hupper : Filter.Tendsto (fun ε : ℝ ↦ 1 / (4 * ε)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ε hε
    exact (deriv_sigmoidTemp_sub_pos hε θ v).le
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ε hε
    exact deriv_sigmoidTemp_sub_le hε θ v

/-! ### Section 5.3: Forward-Backward Consistency -/

/-- For `ε > 0`, the temperature-scaled log-sum-exp `lseTemp s ε` is `ContDiff ℝ ω` (real-analytic)
on `ι → ℝ`. -/
theorem contDiff_lseTemp {ι : Type*} [Fintype ι] (s : Finset ι) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ω (lseTemp s ε) := by
  by_cases hε0 : ε = 0
  · exact absurd hε0 hε.ne'
  · rcases s.eq_empty_or_nonempty with rfl | hs
    · have hzero : lseTemp (∅ : Finset ι) ε = fun _ ↦ (0 : ℝ) := by
        funext x
        simp [lseTemp_def, Finset.logSumExp_empty]
      rw [hzero]
      exact contDiff_const
    · have hrew :
          lseTemp s ε = fun x ↦ ε * Real.log (∑ i ∈ s, Real.exp (x i / ε)) := by
        funext x
        rw [lseTemp_def, Finset.logSumExp_def]
      rw [hrew]
      refine contDiff_const.mul (ContDiff.log ?_ fun x ↦ (Finset.sum_exp_pos hs _).ne')
      refine ContDiff.sum fun i _ ↦ ?_
      exact ((contDiff_pi.mp contDiff_id i).div_const ε).exp

/-- Global differentiability of `lseTemp s ε` for `ε > 0`. -/
theorem differentiable_lseTemp {ι : Type*} [Finite ι] (s : Finset ι) {ε : ℝ} (hε : 0 < ε) :
    Differentiable ℝ (lseTemp s ε) := by
  cases nonempty_fintype ι
  exact (contDiff_lseTemp s hε).differentiable (by simp)

/-- For `ε > 0`, `lseFin ε` is `ContDiff ℝ ω` on `Fin n → ℝ`. -/
theorem contDiff_lseFin (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ω (lseFin ε : (Fin n → ℝ) → ℝ) := by
  have hfun : (lseFin ε : (Fin n → ℝ) → ℝ) = lseTemp Finset.univ ε := by
    funext x
    exact lseFin_def ε x
  rw [hfun]
  exact contDiff_lseTemp Finset.univ hε

/-- For `ε > 0`, the temperature-scaled logistic sigmoid `sigmoidTemp ε` is `ContDiff ℝ ω` on `ℝ`.
-/
theorem contDiff_sigmoidTemp {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ω (sigmoidTemp ε) := by
  by_cases hε0 : ε = 0
  · exact absurd hε0 hε.ne'
  · have hfun : sigmoidTemp ε = fun x ↦ Real.sigmoid (x / ε) := by
      funext x
      exact sigmoidTemp_def ε x
    rw [hfun]
    exact contDiff_sigmoid.comp (contDiff_id.div_const ε)

/-- Global differentiability of `sigmoidTemp ε` for `ε > 0`. -/
theorem differentiable_sigmoidTemp {ε : ℝ} (hε : 0 < ε) :
    Differentiable ℝ (sigmoidTemp ε) :=
  (contDiff_sigmoidTemp hε).differentiable (by simp)

private lemma contDiff_ultralifPreVoltage_uncurry {ε : ℝ} (hε : 0 < ε) (τ₀ : ℝ) :
    ContDiff ℝ ω (fun p : ℝ × ℝ ↦ ultralifPreVoltage ε τ₀ p.1 p.2) := by
  have hfun :
      (fun p : ℝ × ℝ ↦ ultralifPreVoltage ε τ₀ p.1 p.2) =
        fun p ↦ lseFin ε ![p.1 + Real.log τ₀, p.2] := by
    funext p
    exact ultralifPreVoltage_def ε τ₀ p.1 p.2
  rw [hfun]
  refine (contDiff_lseFin 2 hε).comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact contDiff_fst.add contDiff_const
  · exact contDiff_snd

/-- For `ε > 0`, the single-step UltraLIF voltage update `ultralifNextVoltage ε τ₀ θ vReset vPrev`
is `ContDiff ℝ ω` in the input current. -/
theorem contDiff_ultralifNextVoltage {ε : ℝ} (hε : 0 < ε) (τ₀ θ vReset vPrev : ℝ) :
    ContDiff ℝ ω (ultralifNextVoltage ε τ₀ θ vReset vPrev) := by
  have hfun :
      ultralifNextVoltage ε τ₀ θ vReset vPrev =
        fun input ↦
          ultralifPreVoltage ε τ₀ vPrev input *
            (1 - sigmoidTemp ε (ultralifPreVoltage ε τ₀ vPrev input - θ)) +
          vReset * sigmoidTemp ε (ultralifPreVoltage ε τ₀ vPrev input - θ) := by
    funext input
    rw [ultralifNextVoltage_def, ultralifSpike_def]
  rw [hfun]
  have hv : ContDiff ℝ ω (ultralifPreVoltage ε τ₀ vPrev) :=
    (contDiff_ultralifPreVoltage_uncurry hε τ₀).comp (contDiff_const.prodMk contDiff_id)
  have hs : ContDiff ℝ ω (fun input ↦ sigmoidTemp ε (ultralifPreVoltage ε τ₀ vPrev input - θ)) :=
    (contDiff_sigmoidTemp hε).comp (hv.sub contDiff_const)
  exact (hv.mul (contDiff_const.sub hs)).add (contDiff_const.mul hs)

/-- Global differentiability of `ultralifNextVoltage ε τ₀ θ vReset vPrev` for `ε > 0`. -/
theorem differentiable_ultralifNextVoltage {ε : ℝ} (hε : 0 < ε) (τ₀ θ vReset vPrev : ℝ) :
    Differentiable ℝ (ultralifNextVoltage ε τ₀ θ vReset vPrev) :=
  (contDiff_ultralifNextVoltage hε τ₀ θ vReset vPrev).differentiable (by simp)

/-- For `ε > 0`, the spatial UltraDLIF voltage update `ultradlifNextVoltage ε θ vReset` is jointly
`ContDiff ℝ ω` in `(vPrev, input) : (Fin N → ℝ) × (Fin N → ℝ)`. -/
theorem contDiff_ultradlifNextVoltage {N : ℕ} [NeZero N] {ε : ℝ} (hε : 0 < ε)
    (θ vReset : ℝ) :
    ContDiff ℝ ω (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ ultradlifNextVoltage ε θ vReset p.1 p.2) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  have hcoord :
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ ultradlifNextVoltage ε θ vReset p.1 p.2 i) =
        fun p ↦
          ultradlifPreVoltage ε p.1 p.2 i *
            (1 - sigmoidTemp ε (ultradlifPreVoltage ε p.1 p.2 i - θ)) +
          vReset * sigmoidTemp ε (ultradlifPreVoltage ε p.1 p.2 i - θ) := by
    funext p
    rw [ultradlifNextVoltage_def, ultradlifSpike_def]
  rw [hcoord]
  have hv : ContDiff ℝ ω (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ ultradlifPreVoltage ε p.1 p.2 i) := by
    have hvfun :
        (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ ultradlifPreVoltage ε p.1 p.2 i) =
          fun p ↦ lseFin ε ![p.1 (circLeft i), p.1 i, p.1 (circRight i)] + p.2 i := by
      funext p
      rw [ultradlifPreVoltage_def, spatialTriple_def]
    rw [hvfun]
    refine ((contDiff_lseFin 3 hε).comp (contDiff_pi.mpr fun k ↦ ?_)).add
      (contDiff_pi.mp contDiff_snd i)
    fin_cases k
    · exact contDiff_pi.mp contDiff_fst (circLeft i)
    · exact contDiff_pi.mp contDiff_fst i
    · exact contDiff_pi.mp contDiff_fst (circRight i)
  have hs :
      ContDiff ℝ ω (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
        sigmoidTemp ε (ultradlifPreVoltage ε p.1 p.2 i - θ)) :=
    (contDiff_sigmoidTemp hε).comp (hv.sub contDiff_const)
  exact (hv.mul (contDiff_const.sub hs)).add (contDiff_const.mul hs)

/-- Global differentiability of `ultradlifNextVoltage ε θ vReset` in `(vPrev, input)` for `ε > 0`.
-/
theorem differentiable_ultradlifNextVoltage {N : ℕ} [NeZero N] {ε : ℝ} (hε : 0 < ε)
    (θ vReset : ℝ) :
    Differentiable ℝ
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ ultradlifNextVoltage ε θ vReset p.1 p.2) :=
  (contDiff_ultradlifNextVoltage hε θ vReset).differentiable (by simp)

private def matrixEntryCLM {m d : ℕ} (i : Fin m) (j : Fin d) :
    Matrix (Fin m) (Fin d) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun W : Matrix (Fin m) (Fin d) ℝ ↦ W i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun W ↦ by
      rw [one_mul]
      exact Matrix.norm_apply_le_norm W)

private lemma contDiff_affineLayerCurrent_weights {m d : ℕ}
    (b : Fin m → ℝ) (sPrev : Fin d → ℝ) (i : Fin m) :
    ContDiff ℝ ω (fun W : Matrix (Fin m) (Fin d) ℝ ↦ affineLayerCurrent W b sPrev i) := by
  have hfun :
      (fun W : Matrix (Fin m) (Fin d) ℝ ↦ affineLayerCurrent W b sPrev i) =
        fun W ↦ (∑ j : Fin d, W i j * sPrev j) + b i := by
    funext W
    exact affineLayerCurrent_def W b sPrev i
  rw [hfun]
  refine (ContDiff.sum fun j _ ↦ ?_).add contDiff_const
  exact (matrixEntryCLM i j).contDiff.mul contDiff_const

/-- For `ε > 0`, the feedforward UltraLIF layer step `feedforwardLayerStep ε τ₀ θ vReset W b sPrev`
is `ContDiff ℝ ω` on the state space `(Fin m → ℝ) × (Fin m → ℝ)`. -/
theorem contDiff_feedforwardLayerStep {m d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (τ₀ θ vReset : ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) (sPrev : Fin d → ℝ) :
    ContDiff ℝ ω (feedforwardLayerStep ε τ₀ θ vReset W b sPrev) := by
  have hfun :
      feedforwardLayerStep ε τ₀ θ vReset W b sPrev =
        fun state : (Fin m → ℝ) × (Fin m → ℝ) ↦
          (fun i ↦ lseFin ε ![state.1 i + Real.log τ₀, affineLayerCurrent W b sPrev i] *
              (1 - state.2 i) + vReset * state.2 i,
           fun i ↦ sigmoidTemp ε
              ((lseFin ε ![state.1 i + Real.log τ₀, affineLayerCurrent W b sPrev i] *
                (1 - state.2 i) + vReset * state.2 i) - θ)) := by
    funext state
    exact feedforwardLayerStep_def ε τ₀ θ vReset W b sPrev state
  rw [hfun]
  have hvNext :
      ContDiff ℝ ω (fun state : (Fin m → ℝ) × (Fin m → ℝ) ↦
        fun i : Fin m ↦ lseFin ε ![state.1 i + Real.log τ₀, affineLayerCurrent W b sPrev i] *
          (1 - state.2 i) + vReset * state.2 i) := by
    refine contDiff_pi.mpr fun i ↦ ?_
    have hlse :
        ContDiff ℝ ω (fun state : (Fin m → ℝ) × (Fin m → ℝ) ↦
          lseFin ε ![state.1 i + Real.log τ₀, affineLayerCurrent W b sPrev i]) := by
      refine (contDiff_lseFin 2 hε).comp (contDiff_pi.mpr fun k ↦ ?_)
      fin_cases k
      · exact (contDiff_pi.mp contDiff_fst i).add contDiff_const
      · exact contDiff_const
    have hs2 : ContDiff ℝ ω (fun state : (Fin m → ℝ) × (Fin m → ℝ) ↦ state.2 i) :=
      contDiff_pi.mp contDiff_snd i
    exact (hlse.mul (contDiff_const.sub hs2)).add (contDiff_const.mul hs2)
  refine hvNext.prodMk (contDiff_pi.mpr fun i ↦ ?_)
  exact (contDiff_sigmoidTemp hε).comp ((contDiff_pi.mp hvNext i).sub contDiff_const)

/-- Global differentiability of `feedforwardLayerStep ε τ₀ θ vReset W b sPrev` on the state space
for `ε > 0`. -/
theorem differentiable_feedforwardLayerStep {m d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (τ₀ θ vReset : ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) (sPrev : Fin d → ℝ) :
    Differentiable ℝ (feedforwardLayerStep ε τ₀ θ vReset W b sPrev) :=
  (contDiff_feedforwardLayerStep hε τ₀ θ vReset W b sPrev).differentiable (by simp)

/-- For `ε > 0`, the feedforward UltraLIF layer step is `ContDiff ℝ ω` with respect to the
weight matrix `W : Matrix (Fin m) (Fin d) ℝ`. -/
theorem contDiff_feedforwardLayerStep_weights {m d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (τ₀ θ vReset : ℝ) (b : Fin m → ℝ) (sPrev : Fin d → ℝ)
    (state : (Fin m → ℝ) × (Fin m → ℝ)) :
    ContDiff ℝ ω (fun W : Matrix (Fin m) (Fin d) ℝ ↦
      feedforwardLayerStep ε τ₀ θ vReset W b sPrev state) := by
  have hfun :
      (fun W : Matrix (Fin m) (Fin d) ℝ ↦
        feedforwardLayerStep ε τ₀ θ vReset W b sPrev state) =
      fun W ↦
        (fun i ↦ lseFin ε ![state.1 i + Real.log τ₀, affineLayerCurrent W b sPrev i] *
            (1 - state.2 i) + vReset * state.2 i,
         fun i ↦ sigmoidTemp ε
            ((lseFin ε ![state.1 i + Real.log τ₀, affineLayerCurrent W b sPrev i] *
              (1 - state.2 i) + vReset * state.2 i) - θ)) := by
    funext W
    exact feedforwardLayerStep_def ε τ₀ θ vReset W b sPrev state
  rw [hfun]
  have hvNext :
      ContDiff ℝ ω (fun W : Matrix (Fin m) (Fin d) ℝ ↦
        fun i : Fin m ↦ lseFin ε ![state.1 i + Real.log τ₀, affineLayerCurrent W b sPrev i] *
          (1 - state.2 i) + vReset * state.2 i) := by
    refine contDiff_pi.mpr fun i ↦ ?_
    have hlse :
        ContDiff ℝ ω (fun W : Matrix (Fin m) (Fin d) ℝ ↦
          lseFin ε ![state.1 i + Real.log τ₀, affineLayerCurrent W b sPrev i]) := by
      refine (contDiff_lseFin 2 hε).comp (contDiff_pi.mpr fun k ↦ ?_)
      fin_cases k
      · exact contDiff_const
      · exact contDiff_affineLayerCurrent_weights b sPrev i
    exact (hlse.mul contDiff_const).add contDiff_const
  refine hvNext.prodMk (contDiff_pi.mpr fun i ↦ ?_)
  exact (contDiff_sigmoidTemp hε).comp ((contDiff_pi.mp hvNext i).sub contDiff_const)

/-- Exact forward-backward chain-rule consistency on the state space: for `ε > 0`, differentiating
any differentiable loss composed with `feedforwardLayerStep` yields the exact composition of their
Fréchet derivatives. -/
theorem hasFDerivAt_feedforwardLayerStep_comp {m d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (τ₀ θ vReset : ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) (sPrev : Fin d → ℝ)
    {loss : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {loss' : ((Fin m → ℝ) × (Fin m → ℝ)) →L[ℝ] ℝ}
    (state : (Fin m → ℝ) × (Fin m → ℝ))
    (hloss : HasFDerivAt loss loss' (feedforwardLayerStep ε τ₀ θ vReset W b sPrev state)) :
    HasFDerivAt (loss ∘ feedforwardLayerStep ε τ₀ θ vReset W b sPrev)
      (loss'.comp (fderiv ℝ (feedforwardLayerStep ε τ₀ θ vReset W b sPrev) state)) state :=
  hloss.comp state
    (differentiable_feedforwardLayerStep hε τ₀ θ vReset W b sPrev state).hasFDerivAt

/-- Exact forward-backward chain-rule consistency with respect to synaptic weights `W`: for
`ε > 0`, `loss ∘ (W ↦ feedforwardLayerStep ε τ₀ θ vReset W b sPrev state)` differentiates by the
exact chain rule with zero surrogate mismatch. -/
theorem hasFDerivAt_feedforwardLayerStep_comp_weights {m d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (τ₀ θ vReset : ℝ) (b : Fin m → ℝ) (sPrev : Fin d → ℝ)
    (state : (Fin m → ℝ) × (Fin m → ℝ))
    {loss : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {loss' : ((Fin m → ℝ) × (Fin m → ℝ)) →L[ℝ] ℝ}
    (W : Matrix (Fin m) (Fin d) ℝ)
    (hloss : HasFDerivAt loss loss' (feedforwardLayerStep ε τ₀ θ vReset W b sPrev state)) :
    HasFDerivAt
      (loss ∘ fun W' : Matrix (Fin m) (Fin d) ℝ ↦
        feedforwardLayerStep ε τ₀ θ vReset W' b sPrev state)
      (loss'.comp (fderiv ℝ (fun W' : Matrix (Fin m) (Fin d) ℝ ↦
        feedforwardLayerStep ε τ₀ θ vReset W' b sPrev state) W)) W :=
  hloss.comp W
    ((contDiff_feedforwardLayerStep_weights hε τ₀ θ vReset b sPrev state).differentiable
      (by simp) W).hasFDerivAt

/-! ### Appendix C.2: Lipschitz Properties -/

private lemma lseTemp_le_add_dist {ι : Type*} [Fintype ι] {s : Finset ι} (hs : s.Nonempty)
    {ε : ℝ} (hε : 0 < ε) (x y : ι → ℝ) :
    lseTemp s ε x ≤ lseTemp s ε y + dist x y := by
  have hmono :
      s.logSumExp (fun i ↦ x i / ε) ≤ s.logSumExp (fun i ↦ y i / ε + dist x y / ε) := by
    refine Finset.logSumExp_mono hs fun i _ ↦ ?_
    have hi : x i - y i ≤ dist x y := by
      calc
        x i - y i ≤ |x i - y i| := le_abs_self _
        _ = dist (x i) (y i) := (Real.dist_eq (x i) (y i)).symm
        _ ≤ dist x y := dist_le_pi_dist x y i
    have hdiv : x i / ε ≤ (y i + dist x y) / ε :=
      div_le_div_of_nonneg_right (by linarith) hε.le
    simpa only [add_div] using hdiv
  rw [lseTemp_def, lseTemp_def]
  calc
    ε * s.logSumExp (fun i ↦ x i / ε)
      ≤ ε * s.logSumExp (fun i ↦ y i / ε + dist x y / ε) :=
        mul_le_mul_of_nonneg_left hmono hε.le
    _ = ε * (s.logSumExp (fun i ↦ y i / ε) + dist x y / ε) := by
        rw [Finset.logSumExp_add_const hs (fun i ↦ y i / ε) (dist x y / ε)]
    _ = ε * s.logSumExp (fun i ↦ y i / ε) + dist x y := by
        rw [mul_add, mul_div_cancel₀ _ hε.ne']

/-- For fixed `ε > 0`, `lseTemp s ε : (ι → ℝ) → ℝ` is `1`-Lipschitz in the supremum norm. -/
theorem lipschitzWith_lseTemp {ι : Type*} [Fintype ι] (s : Finset ι) {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith 1 (lseTemp s ε) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul]
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [lseTemp_def, Finset.logSumExp_empty, dist_nonneg]
  · rw [Real.dist_eq, abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · linarith [lseTemp_le_add_dist hs hε x y]
    · have hswap := lseTemp_le_add_dist hs hε y x
      rw [dist_comm] at hswap
      linarith

/-- For fixed `ε > 0`, `lseFin ε : (Fin n → ℝ) → ℝ` is `1`-Lipschitz in the supremum norm. -/
theorem lipschitzWith_lseFin (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith 1 (lseFin ε : (Fin n → ℝ) → ℝ) := by
  have hfun : (lseFin ε : (Fin n → ℝ) → ℝ) = lseTemp Finset.univ ε := by
    funext x
    exact lseFin_def ε x
  rw [hfun]
  exact lipschitzWith_lseTemp Finset.univ hε

/-- For fixed `ε > 0`, the temperature-scaled logistic sigmoid `sigmoidTemp ε : ℝ → ℝ` is
`(4 * ε)⁻¹`-Lipschitz. -/
theorem lipschitzWith_sigmoidTemp {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith ⟨(4 * ε)⁻¹, by positivity⟩ (sigmoidTemp ε) := by
  refine lipschitzWith_of_nnNorm_deriv_le (differentiable_sigmoidTemp hε) fun x ↦ ?_
  change ‖deriv (sigmoidTemp ε) x‖ ≤ (4 * ε)⁻¹
  have hderiv : deriv (sigmoidTemp ε) x = deriv (fun u ↦ sigmoidTemp ε (u - 0)) x := by
    simp only [sub_zero]
  have hpos : 0 < deriv (sigmoidTemp ε) x := by
    rw [hderiv]
    exact deriv_sigmoidTemp_sub_pos hε 0 x
  have hle : deriv (sigmoidTemp ε) x ≤ (4 * ε)⁻¹ := by
    rw [hderiv, ← one_div]
    exact deriv_sigmoidTemp_sub_le hε 0 x
  rw [Real.norm_eq_abs, abs_of_pos hpos]
  exact hle

/-- For fixed `ε > 0`, the temporal UltraLIF spike activation `ultralifSpike ε θ : ℝ → ℝ` is
`(4 * ε)⁻¹`-Lipschitz. -/
theorem lipschitzWith_ultralifSpike {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    LipschitzWith ⟨(4 * ε)⁻¹, by positivity⟩ (ultralifSpike ε θ) := by
  refine LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_
  have h1 : ultralifSpike ε θ v₁ = sigmoidTemp ε (v₁ - θ) := ultralifSpike_def ε θ v₁
  have h2 : ultralifSpike ε θ v₂ = sigmoidTemp ε (v₂ - θ) := ultralifSpike_def ε θ v₂
  rw [h1, h2]
  calc
    dist (sigmoidTemp ε (v₁ - θ)) (sigmoidTemp ε (v₂ - θ))
      ≤ (4 * ε)⁻¹ * dist (v₁ - θ) (v₂ - θ) :=
        (lipschitzWith_sigmoidTemp hε).dist_le_mul (v₁ - θ) (v₂ - θ)
    _ = (4 * ε)⁻¹ * dist v₁ v₂ := by rw [dist_sub_right]

end Papers.arxiv_2602_11206
