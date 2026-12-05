module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Unique Subedi and Ambuj Tewari, "Is Zero-Shot Super-Resolution Possible in Operator Learning?",
arXiv:2606.00296 (v1), https://arxiv.org/abs/2606.00296. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2606_00296.NeuralOperators

import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Hölder Regularity of Linear Integral Operators, Neural Operators, and FNOs

This module formalizes the Hölder regularity results from Section 6 and Appendices F–G of
Unique Subedi and Ambuj Tewari, *"Is Zero-Shot Super-Resolution Possible in Operator Learning?"*
(`arXiv:2606.00296v1`):

1. **Boundedness and `L²` membership of Hölder functions on bounded domains** (Section 6.2.2):
   `Papers.arxiv_2606_00296.bounded_of_holderOnWith`,
   `Papers.arxiv_2606_00296.memLp_of_holderOnWith`,
   `Papers.arxiv_2606_00296.memLp_of_holderOnWith_of_pos`, and
   `Papers.arxiv_2606_00296.memLp_kernel_of_point`.
2. **Linear integral and Green's operators** (Section 6.1, Section 6.2.1, and Appendix F):
   `Papers.arxiv_2606_00296.linearIntegralOperator_holderOnWith` and
   `Papers.arxiv_2606_00296.greenOperator_holderOnWith`.
3. **Neural operators and skip-connection architectures** (Section 6.2.2 and Appendix G):
   `Papers.arxiv_2606_00296.neuralOperatorLayer_holderOnWith`,
   `Papers.arxiv_2606_00296.NeuralOperatorLayer.eval_holderOnWith`,
   `Papers.arxiv_2606_00296.NeuralOperatorLayer.evalLp`,
   `Papers.arxiv_2606_00296.multilayerNeuralOperator`,
   `Papers.arxiv_2606_00296.multilayerNeuralOperator_holderOnWith`,
   `Papers.arxiv_2606_00296.skipNeuralOperatorLayer_holderOnWith`,
   `Papers.arxiv_2606_00296.SkipNeuralOperatorLayer.eval_holderOnWith`, and
   `Papers.arxiv_2606_00296.multilayerSkipNeuralOperator_holderOnWith`.
4. **Fourier Neural Operator (FNO) kernels and layers** (Section 6.2.2):
   `Papers.arxiv_2606_00296.fnoKernel_lipschitzWith`,
   `Papers.arxiv_2606_00296.fnoKernelReal_lipschitzWith`,
   `Papers.arxiv_2606_00296.fnoKernelReal_holderOnWith`,
   `Papers.arxiv_2606_00296.fnoKernelReal_memLp`, `Papers.arxiv_2606_00296.fnoLayer`,
   `Papers.arxiv_2606_00296.fnoLayer_holderOnWith`,
   `Papers.arxiv_2606_00296.fnoSkipLayer`, and
   `Papers.arxiv_2606_00296.fnoSkipLayer_holderOnWith`.

## Main declarations

* `Papers.arxiv_2606_00296.bounded_of_holderOnWith`,
  `Papers.arxiv_2606_00296.memLp_of_holderOnWith`,
  `Papers.arxiv_2606_00296.memLp_kernel_of_point`
* `Papers.arxiv_2606_00296.linearIntegralOperator_holderOnWith`,
  `Papers.arxiv_2606_00296.greenOperator_holderOnWith`
* `Papers.arxiv_2606_00296.neuralOperatorLayer_holderOnWith`,
  `Papers.arxiv_2606_00296.multilayerNeuralOperator`,
  `Papers.arxiv_2606_00296.multilayerNeuralOperator_holderOnWith`,
  `Papers.arxiv_2606_00296.skipNeuralOperatorLayer_holderOnWith`,
  `Papers.arxiv_2606_00296.multilayerSkipNeuralOperator_holderOnWith`
* `Papers.arxiv_2606_00296.fnoKernel_lipschitzWith`,
  `Papers.arxiv_2606_00296.fnoKernelReal_lipschitzWith`,
  `Papers.arxiv_2606_00296.fnoKernelReal_holderOnWith`, `Papers.arxiv_2606_00296.fnoLayer`,
  `Papers.arxiv_2606_00296.fnoLayer_holderOnWith`, `Papers.arxiv_2606_00296.fnoSkipLayer`,
  `Papers.arxiv_2606_00296.fnoSkipLayer_holderOnWith`

## Source correspondence

* Section 6.1, and Appendix F, `\label{appdx:proof_green}`:
  `greenOperator_holderOnWith`.
* Section 6.2.1, and Appendix F:
  `linearIntegralOperator_holderOnWith`.
* Section 6.2.2, and Appendix G, `\label{appdx:proof_prop_NO}`:
  `neuralOperatorLayer_holderOnWith`, `multilayerNeuralOperator`,
  `multilayerNeuralOperator_holderOnWith`, `skipNeuralOperatorLayer_holderOnWith`,
  `multilayerSkipNeuralOperator_holderOnWith`, `fnoKernel_lipschitzWith`,
  `fnoKernelReal_holderOnWith`, `fnoLayer`, `fnoLayer_holderOnWith`, `fnoSkipLayer`,
  `fnoSkipLayer_holderOnWith`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_00296

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

private lemma memLp_two_of_bound_of_measure_lt_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (hμ : μ Set.univ < ⊤) {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (C : ℝ) (hfC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    MemLp f 2 μ := by
  have hconst : MemLp (fun _ : α ↦ C) 2 μ := by
    rw [MemLp, eLpNorm_const' C two_ne_zero ENNReal.coe_ne_top]
    exact ENNReal.mul_lt_top eNorm_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hμ.ne)
  exact hconst.of_le hf (hfC.mono fun _ hx ↦ hx.trans (le_abs_self _))

private lemma eLpNorm_mul_le_eLpNorm_two {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f g : α → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x ↦ f x * g x) 1 μ ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 2) (q := 2) (r := 1) (· * ·) 1
    continuous_mul hf hg (Eventually.of_forall fun x ↦ by simp [norm_mul])
    (hpqr := ⟨by simpa using ENNReal.inv_two_add_inv_two⟩)
  simpa using h

private lemma holderOnWith_add {E : Type*} [PseudoMetricSpace E] {C₁ C₂ α : ℝ≥0}
    {f g : E → ℝ} {s : Set E} (hf : HolderOnWith C₁ α f s) (hg : HolderOnWith C₂ α g s) :
    HolderOnWith (C₁ + C₂) α (fun y ↦ f y + g y) s := by
  intro y₁ hy₁ y₂ hy₂
  rw [ENNReal.coe_add, add_mul]
  exact (edist_add_add_le (f y₁) (g y₁) (f y₂) (g y₂)).trans
    (add_le_add (hf.edist_le hy₁ hy₂) (hg.edist_le hy₁ hy₂))

private lemma holderOnWith_const_mul {E : Type*} [PseudoMetricSpace E] {C α : ℝ≥0}
    (a : ℝ) {f : E → ℝ} {s : Set E} (hf : HolderOnWith C α f s) :
    HolderOnWith (‖a‖₊ * C) α (fun y ↦ a * f y) s := by
  intro y₁ hy₁ y₂ hy₂
  rw [ENNReal.coe_mul, mul_assoc]
  calc
    edist (a * f y₁) (a * f y₂) = (‖a‖₊ : ℝ≥0∞) * edist (f y₁) (f y₂) := by
      simpa [smul_eq_mul, ENNReal.smul_def] using edist_smul₀ a (f y₁) (f y₂)
    _ ≤ (‖a‖₊ : ℝ≥0∞) * ((C : ℝ≥0∞) * edist y₁ y₂ ^ (α : ℝ)) := by
      gcongr
      exact hf.edist_le hy₁ hy₂

private lemma holderOnWith_relu {E : Type*} [PseudoMetricSpace E] {C α : ℝ≥0}
    {f : E → ℝ} {s : Set E} (hf : HolderOnWith C α f s) :
    HolderOnWith C α (fun y ↦ Real.relu (f y)) s := by
  simpa [Function.comp_def] using Real.lipschitzWith_relu.holderWith.comp_holderOnWith hf

/-! ### 1. Boundedness and `L²` Membership of Hölder Functions on Bounded Domains -/

/-- A Hölder-continuous real-valued function on a bounded set is bounded on that set. -/
theorem bounded_of_holderOnWith {E : Type*} [PseudoMetricSpace E] {c α : ℝ≥0}
    {f : E → ℝ} {s : Set E} (hs : Bornology.IsBounded s) (hf : HolderOnWith c α f s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ s, |f y| ≤ M := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨0, le_rfl, fun _ h ↦ False.elim h⟩
  · refine ⟨(c : ℝ) * (Metric.diam s) ^ (α : ℝ) + |f y₀|, by positivity, fun y hy ↦ ?_⟩
    have hdist : dist (f y) (f y₀) ≤ (c : ℝ) * dist y y₀ ^ (α : ℝ) := hf.dist_le hy hy₀
    have hdiam : dist y y₀ ^ (α : ℝ) ≤ (Metric.diam s) ^ (α : ℝ) :=
      Real.rpow_le_rpow dist_nonneg (Metric.dist_le_diam_of_mem hs hy hy₀) α.coe_nonneg
    rw [Real.dist_eq] at hdist
    calc
      |f y| = |(f y - f y₀) + f y₀| := by ring_nf
      _ ≤ |f y - f y₀| + |f y₀| := abs_add_le _ _
      _ ≤ (c : ℝ) * dist y y₀ ^ (α : ℝ) + |f y₀| := by gcongr
      _ ≤ (c : ℝ) * (Metric.diam s) ^ (α : ℝ) + |f y₀| := by gcongr

/-- An almost-everywhere strongly measurable, Hölder-continuous real-valued function on a bounded
subset of `EuclideanSpace ℝ (Fin d)` belongs to `L²` on that subset. -/
theorem memLp_of_holderOnWith {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : Bornology.IsBounded Y) {c α : ℝ≥0} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict Y)) (hf : HolderOnWith c α f Y) :
    MemLp f 2 (volume.restrict Y) := by
  obtain ⟨M, hM0, hM⟩ := bounded_of_holderOnWith hY hf
  set g : EuclideanSpace ℝ (Fin d) → ℝ := hf_meas.mk f
  have hg_meas : StronglyMeasurable g := hf_meas.stronglyMeasurable_mk
  have hfg : f =ᵐ[volume.restrict Y] g := hf_meas.ae_eq_mk
  set S : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖g x‖ ≤ M}
  have hS_meas : MeasurableSet S := measurableSet_le hg_meas.norm.measurable measurable_const
  set g₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ if x ∈ S then g x else 0
  have hg₀_meas : StronglyMeasurable g₀ :=
    StronglyMeasurable.ite hS_meas hg_meas stronglyMeasurable_const
  have hg₀_bound : ∀ x, ‖g₀ x‖ ≤ M := fun x ↦ by
    by_cases hx : x ∈ S
    · simp only [g₀, hx, ↓reduceIte]
      exact hx
    · simp only [g₀, hx, ↓reduceIte, norm_zero]
      exact hM0
  have hclosure_lt : (volume.restrict (closure Y)) Set.univ < ⊤ := by
    simpa [Measure.restrict_apply_univ] using hY.closure.measure_lt_top
  have hg₀_Lp_closure : MemLp g₀ 2 (volume.restrict (closure Y)) :=
    memLp_two_of_bound_of_measure_lt_top hclosure_lt hg₀_meas.aestronglyMeasurable M
      (Eventually.of_forall hg₀_bound)
  have hg₀_Lp : MemLp g₀ 2 (volume.restrict Y) :=
    hg₀_Lp_closure.mono_measure (Measure.restrict_mono_set volume subset_closure)
  have hSc_null : (volume.restrict Y) Sᶜ = 0 := by
    rw [Measure.restrict_apply hS_meas.compl]
    have hsub : Sᶜ ∩ Y ⊆ {x | f x ≠ g x} ∩ Y := by
      rintro x ⟨hxS, hxY⟩
      refine ⟨fun hxeq ↦ hxS ?_, hxY⟩
      change ‖g x‖ ≤ M
      rw [← hxeq, Real.norm_eq_abs]
      exact hM x hxY
    exact le_antisymm
      ((measure_mono hsub).trans ((Measure.le_restrict_apply _ _).trans (ae_iff.mp hfg).le))
      (by positivity)
  have hgg₀ : g =ᵐ[volume.restrict Y] g₀ := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {x | ¬g x = g₀ x} ⊆ Sᶜ := by
      intro x hx hxS
      apply hx
      simp [g₀, hxS]
    exact measure_mono_null hsub hSc_null
  exact hg₀_Lp.congr_norm hf_meas ((hfg.trans hgg₀).mono fun _ hx ↦ congrArg norm hx.symm)

/-- On a bounded measurable subset `Y` of `EuclideanSpace ℝ (Fin d)`, any Hölder-continuous
function with positive exponent `0 < α` belongs to `L²` on `Y`. -/
theorem memLp_of_holderOnWith_of_pos {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : Bornology.IsBounded Y) (hY_meas : MeasurableSet Y) {c α : ℝ≥0} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HolderOnWith c α f Y) :
    MemLp f 2 (volume.restrict Y) :=
  memLp_of_holderOnWith hY ((hf.continuousOn hα).aestronglyMeasurable hY_meas) hf

/-- If `k(y, ·)` is almost-everywhere strongly measurable on a bounded set `X` for every `y ∈ Y`,
square-integrable at some `y₀ ∈ Y`, and `y ↦ k(y, x)` is uniformly Hölder continuous on `Y` for
almost every `x ∈ X`, then `k(y, ·)` belongs to `L²` on `X` for every `y ∈ Y`. -/
theorem memLp_kernel_of_point {p : ℕ} {E₂ : Type*} [PseudoMetricSpace E₂]
    {X : Set (EuclideanSpace ℝ (Fin p))} (hX : Bornology.IsBounded X) {Y : Set E₂}
    (k : E₂ → EuclideanSpace ℝ (Fin p) → ℝ) {c α : ℝ≥0}
    (hk_meas : ∀ y ∈ Y, AEStronglyMeasurable (k y) (volume.restrict X))
    {y₀ : E₂} (hy₀ : y₀ ∈ Y) (hk₀ : MemLp (k y₀) 2 (volume.restrict X))
    (hk_holder : ∀ᵐ x ∂(volume.restrict X), HolderOnWith c α (fun y ↦ k y x) Y) :
    ∀ y ∈ Y, MemLp (k y) 2 (volume.restrict X) := by
  have hX_lt : (volume.restrict X) Set.univ < ⊤ := by
    simpa [Measure.restrict_apply_univ] using hX.measure_lt_top
  intro y hy
  have hdiff_meas : AEStronglyMeasurable (fun x ↦ k y x - k y₀ x) (volume.restrict X) :=
    (hk_meas y hy).sub (hk_meas y₀ hy₀)
  have hdiff_bound : ∀ᵐ x ∂(volume.restrict X),
      ‖k y x - k y₀ x‖ ≤ (c : ℝ) * dist y y₀ ^ (α : ℝ) :=
    hk_holder.mono fun x hx ↦ hx.dist_le hy hy₀
  have hdiff_Lp : MemLp (fun x ↦ k y x - k y₀ x) 2 (volume.restrict X) :=
    memLp_two_of_bound_of_measure_lt_top hX_lt hdiff_meas _ hdiff_bound
  have heq : (fun x ↦ k y x - k y₀ x) + k y₀ = k y := by
    ext x
    simp
  exact heq ▸ hdiff_Lp.add hk₀

/-! ### 2. Linear Integral Operators and Green's Operators -/

/-- A linear integral operator with a kernel `k(y, x)` that is square-integrable in `x` on a
bounded domain `X` and uniformly `α`-Hölder continuous in `y` maps `L²(X)` into `C^{0,α}(Y)`. -/
theorem linearIntegralOperator_holderOnWith {p d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin p))} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hX : Bornology.IsBounded X)
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p) → ℝ)
    {c α : ℝ≥0}
    (hk_L2 : ∀ y ∈ Y, MemLp (k y) 2 (volume.restrict X))
    (hk_holder : ∀ᵐ x ∂(volume.restrict X), HolderOnWith c α (fun y ↦ k y x) Y)
    (v : MeasureTheory.Lp ℝ 2 (volume.restrict X)) :
    HolderOnWith (c * NNReal.sqrt (volume.real X).toNNReal * ‖v‖₊) α
      (fun y ↦ ∫ x in X, k y x * v x) Y := by
  intro y₁ hy₁ y₂ hy₂
  have hint₁ : Integrable (fun x ↦ k y₁ x * v x) (volume.restrict X) :=
    (hk_L2 y₁ hy₁).integrable_mul (Lp.memLp v)
  have hint₂ : Integrable (fun x ↦ k y₂ x * v x) (volume.restrict X) :=
    (hk_L2 y₂ hy₂).integrable_mul (Lp.memLp v)
  have hsub : (∫ x in X, k y₁ x * v x) - (∫ x in X, k y₂ x * v x) =
      ∫ x in X, (k y₁ x - k y₂ x) * v x := by
    rw [← integral_sub hint₁ hint₂]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    ring
  dsimp only
  rw [eDist_eq_eNorm_sub, hsub]
  have hdiff_meas : AEStronglyMeasurable (fun x ↦ k y₁ x - k y₂ x) (volume.restrict X) :=
    (hk_L2 y₁ hy₁).aestronglyMeasurable.sub (hk_L2 y₂ hy₂).aestronglyMeasurable
  have h_enorm : ‖∫ x in X, (k y₁ x - k y₂ x) * v x‖ₑ ≤
      eLpNorm (fun x ↦ (k y₁ x - k y₂ x) * v x) 1 (volume.restrict X) := by
    rw [eLpNorm_one_eq_lintegral_eNorm
      (f := fun x ↦ (k y₁ x - k y₂ x) * v x) (hdiff_meas.mul (Lp.aestronglyMeasurable v))]
    exact eNorm_integral_le_lintegral_eNorm _
  have h_holder_Lp : eLpNorm (fun x ↦ (k y₁ x - k y₂ x) * v x) 1 (volume.restrict X) ≤
      eLpNorm (fun x ↦ k y₁ x - k y₂ x) 2 (volume.restrict X) *
        eLpNorm v 2 (volume.restrict X) :=
    eLpNorm_mul_le_eLpNorm_two (volume.restrict X) hdiff_meas (Lp.aestronglyMeasurable v)
  have h_diff_bound : eLpNorm (fun x ↦ k y₁ x - k y₂ x) 2 (volume.restrict X) ≤
      (c : ℝ≥0∞) * edist y₁ y₂ ^ (α : ℝ) * (NNReal.sqrt (volume.real X).toNNReal : ℝ≥0∞) := by
    set C : ℝ≥0 := c * nndist y₁ y₂ ^ (α : ℝ)
    have hae : ∀ᵐ x ∂(volume.restrict X), ‖k y₁ x - k y₂ x‖ ≤ ‖(C : ℝ)‖ := by
      refine hk_holder.mono fun x hx ↦ ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg C.coe_nonneg, ← Real.dist_eq]
      simp only [C, NNReal.coe_mul, NNReal.coe_rpow, coe_nndist]
      exact hx.dist_le hy₁ hy₂
    calc
      eLpNorm (fun x ↦ k y₁ x - k y₂ x) 2 (volume.restrict X)
          ≤ eLpNorm (fun _ ↦ (C : ℝ)) 2 (volume.restrict X) :=
        eLpNorm_mono_ae hdiff_meas hae
      _ = ‖(C : ℝ)‖ₑ * (volume.restrict X) Set.univ ^ (1 / (2 : ℝ)) :=
        eLpNorm_const' (C : ℝ) two_ne_zero ENNReal.coe_ne_top
      _ = (c : ℝ≥0∞) * edist y₁ y₂ ^ (α : ℝ) * (NNReal.sqrt (volume.real X).toNNReal : ℝ≥0∞) := by
        have hvol_ne_top : volume X ≠ ⊤ := hX.measure_lt_top.ne
        have hvol_eq : (volume.restrict X) Set.univ = ((volume.real X).toNNReal : ℝ≥0∞) := by
          rw [Measure.restrict_apply_univ, ← ENNReal.ofReal_coe_nnreal,
            Real.coe_toNNReal _ measureReal_nonneg, Measure.real_def,
            ENNReal.ofReal_toReal hvol_ne_top]
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
          hvol_eq, ← ENNReal.coe_rpow_of_nonneg _ (by positivity), ← NNReal.sqrt_eq_rpow]
        simp only [C, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg, edist_nndist]
  calc
    ‖∫ x in X, (k y₁ x - k y₂ x) * v x‖ₑ
        ≤ eLpNorm (fun x ↦ k y₁ x - k y₂ x) 2 (volume.restrict X) *
            eLpNorm v 2 (volume.restrict X) := h_enorm.trans h_holder_Lp
    _ ≤ ((c : ℝ≥0∞) * edist y₁ y₂ ^ (α : ℝ) * (NNReal.sqrt (volume.real X).toNNReal : ℝ≥0∞)) *
          (‖v‖₊ : ℝ≥0∞) := by
      rw [← Lp.eNorm_def, eNorm_eq_nnNorm]
      gcongr
    _ = ((c * NNReal.sqrt (volume.real X).toNNReal * ‖v‖₊ : ℝ≥0) : ℝ≥0∞) *
          edist y₁ y₂ ^ (α : ℝ) := by
      push_cast
      ring

/-- If a Green's function `g(y, x)` on a bounded domain `Ω ⊆ ℝ^d` is square-integrable in `x`
for each `y ∈ Ω` and uniformly `α`-Hölder continuous in `y` for almost every `x ∈ Ω`, then the
integral operator `v ↦ (y ↦ ∫ x in Ω, g y x * v x)` maps `L²(Ω)` into `C^{0,α}(Ω)`. -/
theorem greenOperator_holderOnWith {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded Ω)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {c α : ℝ≥0}
    (hg_L2 : ∀ y ∈ Ω, MemLp (g y) 2 (volume.restrict Ω))
    (hg_holder : ∀ᵐ x ∂(volume.restrict Ω), HolderOnWith c α (fun y ↦ g y x) Ω)
    (v : MeasureTheory.Lp ℝ 2 (volume.restrict Ω)) :
    HolderOnWith (c * NNReal.sqrt (volume.real Ω).toNNReal * ‖v‖₊) α
      (fun y ↦ ∫ x in Ω, g y x * v x) Ω :=
  linearIntegralOperator_holderOnWith hΩ g hg_L2 hg_holder v

/-! ### 3. Neural Operators and Skip-Connection Architectures -/

/-- A single neural operator layer `y ↦ Real.relu ((∫ x in Y, k y x * v x) + b y)` maps `L²(Y)`
into `C^{0,α}(Y)` on a bounded domain `Y` whenever `y ↦ k(y, x)` is uniformly `α`-Hölder and `b`
is `α`-Hölder on `Y`. -/
theorem neuralOperatorLayer_holderOnWith {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : Bornology.IsBounded Y)
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (b : EuclideanSpace ℝ (Fin d) → ℝ)
    {ck cb α : ℝ≥0}
    (hk_L2 : ∀ y ∈ Y, MemLp (k y) 2 (volume.restrict Y))
    (hk_holder : ∀ᵐ x ∂(volume.restrict Y), HolderOnWith ck α (fun y ↦ k y x) Y)
    (hb_holder : HolderOnWith cb α b Y)
    (v : MeasureTheory.Lp ℝ 2 (volume.restrict Y)) :
    HolderOnWith (ck * NNReal.sqrt (volume.real Y).toNNReal * ‖v‖₊ + cb) α
      (fun y ↦ Real.relu ((∫ x in Y, k y x * v x) + b y)) Y :=
  holderOnWith_relu
    (holderOnWith_add (linearIntegralOperator_holderOnWith hY k hk_L2 hk_holder v) hb_holder)

/-- Output of `NeuralOperatorLayer.eval` is `α`-Hölder continuous on bounded `Y`. -/
theorem NeuralOperatorLayer.eval_holderOnWith {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : Bornology.IsBounded Y) {α : ℝ≥0}
    (layer : NeuralOperatorLayer d Y α)
    (v : MeasureTheory.Lp ℝ 2 (volume.restrict Y)) :
    HolderOnWith (layer.ck * NNReal.sqrt (volume.real Y).toNNReal * ‖v‖₊ + layer.cb) α
      (layer.eval v) Y :=
  neuralOperatorLayer_holderOnWith hY layer.k layer.b layer.hk_L2 layer.hk_holder
    layer.hb_holder v

/-- Output of `NeuralOperatorLayer.eval` belongs to `L²(Y)` when `Y` is bounded and measurable
and `0 < α`. -/
theorem NeuralOperatorLayer.eval_memLp {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : Bornology.IsBounded Y)
    (hY_meas : MeasurableSet Y) {α : ℝ≥0} (hα : 0 < α)
    (layer : NeuralOperatorLayer d Y α)
    (v : MeasureTheory.Lp ℝ 2 (volume.restrict Y)) :
    MemLp (layer.eval v) 2 (volume.restrict Y) :=
  memLp_of_holderOnWith_of_pos hY hY_meas hα (layer.eval_holderOnWith hY v)

/-- `L²(Y)`-valued evaluation of a `NeuralOperatorLayer` on a bounded measurable domain `Y`
for `0 < α`. -/
noncomputable def NeuralOperatorLayer.evalLp {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : Bornology.IsBounded Y)
    (hY_meas : MeasurableSet Y) {α : ℝ≥0} (hα : 0 < α)
    (layer : NeuralOperatorLayer d Y α)
    (v : MeasureTheory.Lp ℝ 2 (volume.restrict Y)) :
    MeasureTheory.Lp ℝ 2 (volume.restrict Y) :=
  (layer.eval_memLp hY hY_meas hα v).toLp (layer.eval v)

/-- Definitional equation for `NeuralOperatorLayer.evalLp`. -/
theorem NeuralOperatorLayer.evalLp_eq {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : Bornology.IsBounded Y)
    (hY_meas : MeasurableSet Y) {α : ℝ≥0} (hα : 0 < α)
    (layer : NeuralOperatorLayer d Y α)
    (v : MeasureTheory.Lp ℝ 2 (volume.restrict Y)) :
    layer.evalLp hY hY_meas hα v = (layer.eval_memLp hY hY_meas hα v).toLp (layer.eval v) :=
  rfl

/-- Almost-everywhere agreement between `NeuralOperatorLayer.evalLp` and
`NeuralOperatorLayer.eval`. -/
theorem NeuralOperatorLayer.coeFn_evalLp {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : Bornology.IsBounded Y)
    (hY_meas : MeasurableSet Y) {α : ℝ≥0} (hα : 0 < α)
    (layer : NeuralOperatorLayer d Y α)
    (v : MeasureTheory.Lp ℝ 2 (volume.restrict Y)) :
    (layer.evalLp hY hY_meas hα v : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Y]
      layer.eval v :=
  (layer.eval_memLp hY hY_meas hα v).coeFn_toLp

/-- Sequential composition of a nonempty list of neural operator layers evaluated pointwise at the
final layer on an input `v ∈ L²(Y)`. -/
noncomputable def multilayerNeuralOperator {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : Bornology.IsBounded Y)
    (hY_meas : MeasurableSet Y) {α : ℝ≥0} (hα : 0 < α) :
    (layers : List (NeuralOperatorLayer d Y α)) → layers ≠ [] →
    MeasureTheory.Lp ℝ 2 (volume.restrict Y) → EuclideanSpace ℝ (Fin d) → ℝ
  | [], hne, _ => False.elim (hne rfl)
  | [layer], _, v => layer.eval v
  | layer₁ :: layer₂ :: rest, _, v =>
    multilayerNeuralOperator hY hY_meas hα (layer₂ :: rest) (List.cons_ne_nil _ _)
      (layer₁.evalLp hY hY_meas hα v)

/-- Single-layer equation for `multilayerNeuralOperator`. -/
@[simp]
theorem multilayerNeuralOperator_singleton {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : Bornology.IsBounded Y)
    (hY_meas : MeasurableSet Y) {α : ℝ≥0} (hα : 0 < α)
    (layer : NeuralOperatorLayer d Y α) (hne : [layer] ≠ [])
    (v : MeasureTheory.Lp ℝ 2 (volume.restrict Y)) :
    multilayerNeuralOperator hY hY_meas hα [layer] hne v = layer.eval v :=
  rfl

/-- Multi-layer recursive equation for `multilayerNeuralOperator`. -/
@[simp]
theorem multilayerNeuralOperator_cons_cons {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : Bornology.IsBounded Y)
    (hY_meas : MeasurableSet Y) {α : ℝ≥0} (hα : 0 < α)
    (layer₁ layer₂ : NeuralOperatorLayer d Y α) (rest : List (NeuralOperatorLayer d Y α))
    (hne : layer₁ :: layer₂ :: rest ≠ [])
    (v : MeasureTheory.Lp ℝ 2 (volume.restrict Y)) :
    multilayerNeuralOperator hY hY_meas hα (layer₁ :: layer₂ :: rest) hne v =
      multilayerNeuralOperator hY hY_meas hα (layer₂ :: rest) (List.cons_ne_nil _ _)
        (layer₁.evalLp hY hY_meas hα v) :=
  rfl

/-- A multilayer neural operator with at least one layer maps every `v ∈ L²(Y)` to an
`α`-Hölder continuous function on `Y`. -/
theorem multilayerNeuralOperator_holderOnWith {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : Bornology.IsBounded Y)
    (hY_meas : MeasurableSet Y) {α : ℝ≥0} (hα : 0 < α) :
    ∀ (layers : List (NeuralOperatorLayer d Y α)) (hne : layers ≠ [])
      (v : MeasureTheory.Lp ℝ 2 (volume.restrict Y)),
      ∃ C : ℝ≥0, HolderOnWith C α (multilayerNeuralOperator hY hY_meas hα layers hne v) Y
  | [], hne, _ => False.elim (hne rfl)
  | [layer], _, v => ⟨_, layer.eval_holderOnWith hY v⟩
  | layer₁ :: layer₂ :: rest, _, v =>
    multilayerNeuralOperator_holderOnWith hY hY_meas hα (layer₂ :: rest)
      (List.cons_ne_nil _ _) (layer₁.evalLp hY hY_meas hα v)

/-- A neural operator layer with a scalar skip connection
`y ↦ Real.relu (A * v y + (∫ x in Y, k y x * v x) + b y)` maps `C^{0,α}(Y)` into `C^{0,α}(Y)`
on a bounded domain `Y`. -/
theorem skipNeuralOperatorLayer_holderOnWith {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : Bornology.IsBounded Y)
    (A : ℝ) (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (b : EuclideanSpace ℝ (Fin d) → ℝ)
    {ck cb cv α : ℝ≥0}
    (hk_L2 : ∀ y ∈ Y, MemLp (k y) 2 (volume.restrict Y))
    (hk_holder : ∀ᵐ x ∂(volume.restrict Y), HolderOnWith ck α (fun y ↦ k y x) Y)
    (hb_holder : HolderOnWith cb α b Y)
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_mem : MemLp v 2 (volume.restrict Y))
    (hv_holder : HolderOnWith cv α v Y) :
    HolderOnWith
      (‖A‖₊ * cv + ck * NNReal.sqrt (volume.real Y).toNNReal * ‖hv_mem.toLp v‖₊ + cb) α
      (fun y ↦ Real.relu (A * v y + (∫ x in Y, k y x * v x) + b y)) Y := by
  set vLp : MeasureTheory.Lp ℝ 2 (volume.restrict Y) := hv_mem.toLp v
  have hint_eq : ∀ y, ∫ x in Y, k y x * v x = ∫ x in Y, k y x * vLp x := by
    intro y
    refine integral_congr_ae ?_
    filter_upwards [hv_mem.coeFn_toLp] with x hx
    rw [hx]
  simp_rw [hint_eq]
  have h_int := linearIntegralOperator_holderOnWith hY k hk_L2 hk_holder vLp
  have h_skip := holderOnWith_const_mul A hv_holder
  exact holderOnWith_relu (holderOnWith_add (holderOnWith_add h_skip h_int) hb_holder)

/-- Output of `SkipNeuralOperatorLayer.eval` is `α`-Hölder continuous on bounded `Y`. -/
theorem SkipNeuralOperatorLayer.eval_holderOnWith {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : Bornology.IsBounded Y) {α : ℝ≥0}
    (layer : SkipNeuralOperatorLayer d Y α)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {cv : ℝ≥0}
    (hv_mem : MemLp v 2 (volume.restrict Y))
    (hv_holder : HolderOnWith cv α v Y) :
    HolderOnWith
      (‖layer.skipWeight‖₊ * cv +
        layer.ck * NNReal.sqrt (volume.real Y).toNNReal * ‖hv_mem.toLp v‖₊ + layer.cb)
      α (layer.eval v) Y :=
  skipNeuralOperatorLayer_holderOnWith hY layer.skipWeight layer.k layer.b
    layer.hk_L2 layer.hk_holder layer.hb_holder hv_mem hv_holder

/-- A multilayer skip-connection neural operator maps `C^{0,α}(Y)` into `C^{0,α}(Y)` on a
bounded measurable domain `Y` for `0 < α`. -/
theorem multilayerSkipNeuralOperator_holderOnWith {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : Bornology.IsBounded Y)
    (hY_meas : MeasurableSet Y) {α : ℝ≥0} (hα : 0 < α)
    (layers : List (SkipNeuralOperatorLayer d Y α))
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {cv : ℝ≥0}
    (hv_holder : HolderOnWith cv α v Y) :
    ∃ C : ℝ≥0, HolderOnWith C α (multilayerSkipNeuralOperator layers v) Y := by
  induction layers generalizing v cv with
  | nil => exact ⟨cv, hv_holder⟩
  | cons layer rest ih =>
    have hv_mem : MemLp v 2 (volume.restrict Y) :=
      memLp_of_holderOnWith_of_pos hY hY_meas hα hv_holder
    exact ih (layer.eval_holderOnWith hY hv_mem hv_holder)

/-! ### 4. Fourier Neural Operator (FNO) Kernel and Layer Regularity -/

/-- For every fixed `x`, the complex FNO kernel `y ↦ fnoKernel modes weights y x` is globally
Lipschitz with constant `fnoLipschitzConst modes weights`. -/
theorem fnoKernel_lipschitzWith {d : ℕ} (modes : Finset (Fin d → ℤ))
    (weights : (Fin d → ℤ) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    LipschitzWith (fnoLipschitzConst modes weights) (fun y ↦ fnoKernel modes weights y x) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, fnoLipschitzConst_eq]
  have hsub : fnoKernel modes weights y₁ x - fnoKernel modes weights y₂ x =
      ∑ m ∈ modes, weights m *
        (Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (m j : ℝ) * (y₁ j - x j)) -
         Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (m j : ℝ) * (y₂ j - x j))) := by
    simp only [fnoKernel_eq, ← Finset.sum_sub_distrib, ← mul_sub]
  rw [hsub]
  calc
    ‖∑ m ∈ modes, weights m *
        (Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (m j : ℝ) * (y₁ j - x j)) -
         Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (m j : ℝ) * (y₂ j - x j)))‖
        ≤ ∑ m ∈ modes, ‖weights m *
            (Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (m j : ℝ) * (y₁ j - x j)) -
             Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (m j : ℝ) * (y₂ j - x j)))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ m ∈ modes, ‖weights m‖ *
          (2 * Real.pi * ‖(WithLp.equiv 2 (Fin d → ℝ)).symm (fun j ↦ (m j : ℝ))‖ *
            ‖y₁ - y₂‖) := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [norm_mul]
      gcongr
      set mVec : EuclideanSpace ℝ (Fin d) :=
        (WithLp.equiv 2 (Fin d → ℝ)).symm (fun j ↦ (m j : ℝ))
      set θ₁ : ℝ := 2 * Real.pi * ∑ j : Fin d, (m j : ℝ) * (y₁ j - x j)
      set θ₂ : ℝ := 2 * Real.pi * ∑ j : Fin d, (m j : ℝ) * (y₂ j - x j)
      have hexp₁ : (2 * Real.pi * Complex.I *
          (((∑ j : Fin d, (m j : ℝ) * (y₁ j - x j)) : ℝ) : ℂ)) =
          Complex.I * (θ₁ : ℂ) := by
        simp only [θ₁]
        push_cast
        ring
      have hexp₂ : (2 * Real.pi * Complex.I *
          (((∑ j : Fin d, (m j : ℝ) * (y₂ j - x j)) : ℝ) : ℂ)) =
          Complex.I * (θ₂ : ℂ) := by
        simp only [θ₂]
        push_cast
        ring
      have hfactor : Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ)) =
          Complex.exp (Complex.I * (θ₂ : ℂ)) *
            (Complex.exp (Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      have hθ : θ₁ - θ₂ = 2 * Real.pi * inner ℝ mVec (y₁ - y₂) := by
        simp only [θ₁, θ₂, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [mVec, WithLp.equiv_symm_apply]
        ring
      rw [hexp₁, hexp₂, hfactor, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
      calc
        ‖Complex.exp (Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ)) - 1‖
            ≤ ‖θ₁ - θ₂‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
        _ = 2 * Real.pi * |inner ℝ mVec (y₁ - y₂)| := by
          rw [hθ, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ 2 * Real.pi * (‖mVec‖ * ‖y₁ - y₂‖) := by
          gcongr
          exact abs_real_inner_le_norm mVec (y₁ - y₂)
        _ = 2 * Real.pi * ‖mVec‖ * ‖y₁ - y₂‖ := by ring
    _ = 2 * Real.pi *
          (∑ m ∈ modes, ‖weights m‖ * ‖(WithLp.equiv 2 (Fin d → ℝ)).symm (fun j ↦ (m j : ℝ))‖) *
          ‖y₁ - y₂‖ := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring

/-- For every fixed `x`, the real FNO kernel `y ↦ fnoKernelReal modes weights y x` is globally
Lipschitz with constant `fnoLipschitzConst modes weights`. -/
theorem fnoKernelReal_lipschitzWith {d : ℕ} (modes : Finset (Fin d → ℤ))
    (weights : (Fin d → ℤ) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    LipschitzWith (fnoLipschitzConst modes weights)
      (fun y ↦ fnoKernelReal modes weights y x) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [Real.dist_eq, fnoKernelReal_eq, fnoKernelReal_eq, ← Complex.sub_re]
  calc
    |(fnoKernel modes weights y₁ x - fnoKernel modes weights y₂ x).re|
        ≤ ‖fnoKernel modes weights y₁ x - fnoKernel modes weights y₂ x‖ :=
      Complex.abs_re_le_norm _
    _ = dist (fnoKernel modes weights y₁ x) (fnoKernel modes weights y₂ x) :=
      (dist_eq_norm _ _).symm
    _ ≤ (fnoLipschitzConst modes weights : ℝ) * dist y₁ y₂ :=
      (fnoKernel_lipschitzWith modes weights x).dist_le_mul y₁ y₂

/-- On any bounded set `Y` and for any exponent `α ≤ 1`, the real FNO kernel
`y ↦ fnoKernelReal modes weights y x` is `α`-Hölder continuous on `Y` with constant
`fnoLipschitzConst modes weights * (Metric.diam Y).toNNReal ^ (1 - (α : ℝ))`. -/
theorem fnoKernelReal_holderOnWith {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : Bornology.IsBounded Y) (modes : Finset (Fin d → ℤ))
    (weights : (Fin d → ℤ) → ℂ) {α : ℝ≥0} (hα : α ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    HolderOnWith
      (fnoLipschitzConst modes weights * (Metric.diam Y).toNNReal ^ (1 - (α : ℝ))) α
      (fun y ↦ fnoKernelReal modes weights y x) Y := by
  have h1 : HolderOnWith (fnoLipschitzConst modes weights) 1
      (fun y ↦ fnoKernelReal modes weights y x) Y :=
    (fnoKernelReal_lipschitzWith modes weights x).holderWith.holderOnWith Y
  have hdiam : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, edist y₁ y₂ ≤ ((Metric.diam Y).toNNReal : ℝ≥0∞) := by
    intro y₁ hy₁ y₂ hy₂
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ Metric.diam_nonneg]
    exact ENNReal.ofReal_le_ofReal (Metric.dist_le_diam_of_mem hY hy₁ hy₂)
  simpa only [NNReal.coe_one] using h1.of_le hdiam hα

/-- Real FNO kernel `fnoKernelReal modes weights y` belongs to `L²(Y)` for any bounded domain `Y`
and any `y`. -/
theorem fnoKernelReal_memLp {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : Bornology.IsBounded Y) (modes : Finset (Fin d → ℤ))
    (weights : (Fin d → ℤ) → ℂ) (y : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun x ↦ fnoKernelReal modes weights y x) 2 (volume.restrict Y) := by
  have hY_lt : (volume.restrict Y) Set.univ < ⊤ := by
    simpa [Measure.restrict_apply_univ] using hY.measure_lt_top
  have hcont : Continuous (fun x ↦ fnoKernelReal modes weights y x) := by
    simp only [fnoKernelReal_eq, fnoKernel_eq]
    fun_prop
  refine memLp_two_of_bound_of_measure_lt_top hY_lt hcont.aestronglyMeasurable
    (∑ m ∈ modes, ‖weights m‖) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, fnoKernelReal_eq]
  calc
    |(fnoKernel modes weights y x).re|
        ≤ ‖fnoKernel modes weights y x‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ m ∈ modes, ‖weights m *
          Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (m j : ℝ) * (y j - x j))‖ :=
      norm_sum_le _ _
    _ = ∑ m ∈ modes, ‖weights m‖ := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hexp : (2 * Real.pi * Complex.I *
          (((∑ j : Fin d, (m j : ℝ) * (y j - x j)) : ℝ) : ℂ)) =
          Complex.I * ((2 * Real.pi * ∑ j : Fin d, (m j : ℝ) * (y j - x j) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [norm_mul, hexp, Complex.norm_exp_I_mul_ofReal, mul_one]

/-- Construct a `NeuralOperatorLayer` from an FNO kernel `(modes, weights)` and bias `b` on a
bounded domain `Y` for any Hölder exponent `α ≤ 1`. -/
noncomputable def fnoLayer {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : Bornology.IsBounded Y) (modes : Finset (Fin d → ℤ))
    (weights : (Fin d → ℤ) → ℂ) (b : EuclideanSpace ℝ (Fin d) → ℝ)
    {cb α : ℝ≥0} (hα : α ≤ 1)
    (hb_meas : AEStronglyMeasurable b (volume.restrict Y))
    (hb_holder : HolderOnWith cb α b Y) :
    NeuralOperatorLayer d Y α where
  k := fnoKernelReal modes weights
  b := b
  ck := fnoLipschitzConst modes weights * (Metric.diam Y).toNNReal ^ (1 - (α : ℝ))
  cb := cb
  hk_L2 := fun y _ ↦ fnoKernelReal_memLp hY modes weights y
  hk_holder := Eventually.of_forall (fnoKernelReal_holderOnWith hY modes weights hα)
  hb_meas := hb_meas
  hb_holder := hb_holder

/-- Kernel projection of `fnoLayer`. -/
@[simp]
theorem fnoLayer_k {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : Bornology.IsBounded Y) (modes : Finset (Fin d → ℤ))
    (weights : (Fin d → ℤ) → ℂ) (b : EuclideanSpace ℝ (Fin d) → ℝ)
    {cb α : ℝ≥0} (hα : α ≤ 1)
    (hb_meas : AEStronglyMeasurable b (volume.restrict Y))
    (hb_holder : HolderOnWith cb α b Y) :
    (fnoLayer hY modes weights b hα hb_meas hb_holder).k = fnoKernelReal modes weights :=
  rfl

/-- Bias projection of `fnoLayer`. -/
@[simp]
theorem fnoLayer_b {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : Bornology.IsBounded Y) (modes : Finset (Fin d → ℤ))
    (weights : (Fin d → ℤ) → ℂ) (b : EuclideanSpace ℝ (Fin d) → ℝ)
    {cb α : ℝ≥0} (hα : α ≤ 1)
    (hb_meas : AEStronglyMeasurable b (volume.restrict Y))
    (hb_holder : HolderOnWith cb α b Y) :
    (fnoLayer hY modes weights b hα hb_meas hb_holder).b = b :=
  rfl

/-- Kernel Hölder-constant projection of `fnoLayer`. -/
@[simp]
theorem fnoLayer_ck {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : Bornology.IsBounded Y) (modes : Finset (Fin d → ℤ))
    (weights : (Fin d → ℤ) → ℂ) (b : EuclideanSpace ℝ (Fin d) → ℝ)
    {cb α : ℝ≥0} (hα : α ≤ 1)
    (hb_meas : AEStronglyMeasurable b (volume.restrict Y))
    (hb_holder : HolderOnWith cb α b Y) :
    (fnoLayer hY modes weights b hα hb_meas hb_holder).ck =
      fnoLipschitzConst modes weights * (Metric.diam Y).toNNReal ^ (1 - (α : ℝ)) :=
  rfl

/-- Bias Hölder-constant projection of `fnoLayer`. -/
@[simp]
theorem fnoLayer_cb {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : Bornology.IsBounded Y) (modes : Finset (Fin d → ℤ))
    (weights : (Fin d → ℤ) → ℂ) (b : EuclideanSpace ℝ (Fin d) → ℝ)
    {cb α : ℝ≥0} (hα : α ≤ 1)
    (hb_meas : AEStronglyMeasurable b (volume.restrict Y))
    (hb_holder : HolderOnWith cb α b Y) :
    (fnoLayer hY modes weights b hα hb_meas hb_holder).cb = cb :=
  rfl

/-- A Fourier Neural Operator (FNO) layer maps `L²(Y)` into `C^{0,α}(Y)` on any bounded domain
`Y` for any Hölder exponent `α ≤ 1`. -/
theorem fnoLayer_holderOnWith {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : Bornology.IsBounded Y) (modes : Finset (Fin d → ℤ))
    (weights : (Fin d → ℤ) → ℂ) (b : EuclideanSpace ℝ (Fin d) → ℝ)
    {cb α : ℝ≥0} (hα : α ≤ 1)
    (hb_holder : HolderOnWith cb α b Y)
    (v : MeasureTheory.Lp ℝ 2 (volume.restrict Y)) :
    HolderOnWith
      (fnoLipschitzConst modes weights * (Metric.diam Y).toNNReal ^ (1 - (α : ℝ)) *
        NNReal.sqrt (volume.real Y).toNNReal * ‖v‖₊ + cb)
      α
      (fun y ↦ Real.relu ((∫ x in Y, fnoKernelReal modes weights y x * v x) + b y))
      Y :=
  neuralOperatorLayer_holderOnWith hY (fnoKernelReal modes weights) b
    (fun y _ ↦ fnoKernelReal_memLp hY modes weights y)
    (Eventually.of_forall (fnoKernelReal_holderOnWith hY modes weights hα))
    hb_holder v

/-- Pointwise evaluation of `fnoLayer` maps `L²(Y)` into `C^{0,α}(Y)` on any bounded domain `Y`
for any Hölder exponent `α ≤ 1`. -/
theorem fnoLayer_eval_holderOnWith {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : Bornology.IsBounded Y) (modes : Finset (Fin d → ℤ))
    (weights : (Fin d → ℤ) → ℂ) (b : EuclideanSpace ℝ (Fin d) → ℝ)
    {cb α : ℝ≥0} (hα : α ≤ 1)
    (hb_meas : AEStronglyMeasurable b (volume.restrict Y))
    (hb_holder : HolderOnWith cb α b Y)
    (v : MeasureTheory.Lp ℝ 2 (volume.restrict Y)) :
    HolderOnWith
      (fnoLipschitzConst modes weights * (Metric.diam Y).toNNReal ^ (1 - (α : ℝ)) *
        NNReal.sqrt (volume.real Y).toNNReal * ‖v‖₊ + cb)
      α
      ((fnoLayer hY modes weights b hα hb_meas hb_holder).eval v)
      Y :=
  (fnoLayer hY modes weights b hα hb_meas hb_holder).eval_holderOnWith hY v

/-- Construct a `SkipNeuralOperatorLayer` from a scalar skip weight `A`, an FNO kernel
`(modes, weights)`, and bias `b` on a bounded domain `Y` for any Hölder exponent `α ≤ 1`. -/
noncomputable def fnoSkipLayer {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : Bornology.IsBounded Y) (A : ℝ) (modes : Finset (Fin d → ℤ))
    (weights : (Fin d → ℤ) → ℂ) (b : EuclideanSpace ℝ (Fin d) → ℝ)
    {cb α : ℝ≥0} (hα : α ≤ 1)
    (hb_meas : AEStronglyMeasurable b (volume.restrict Y))
    (hb_holder : HolderOnWith cb α b Y) :
    SkipNeuralOperatorLayer d Y α where
  toNeuralOperatorLayer := fnoLayer hY modes weights b hα hb_meas hb_holder
  skipWeight := A

/-- Skip-weight projection of `fnoSkipLayer`. -/
@[simp]
theorem fnoSkipLayer_skipWeight {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : Bornology.IsBounded Y) (A : ℝ) (modes : Finset (Fin d → ℤ))
    (weights : (Fin d → ℤ) → ℂ) (b : EuclideanSpace ℝ (Fin d) → ℝ)
    {cb α : ℝ≥0} (hα : α ≤ 1)
    (hb_meas : AEStronglyMeasurable b (volume.restrict Y))
    (hb_holder : HolderOnWith cb α b Y) :
    (fnoSkipLayer hY A modes weights b hα hb_meas hb_holder).skipWeight = A :=
  rfl

/-- Kernel projection of `fnoSkipLayer`. -/
@[simp]
theorem fnoSkipLayer_k {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : Bornology.IsBounded Y) (A : ℝ) (modes : Finset (Fin d → ℤ))
    (weights : (Fin d → ℤ) → ℂ) (b : EuclideanSpace ℝ (Fin d) → ℝ)
    {cb α : ℝ≥0} (hα : α ≤ 1)
    (hb_meas : AEStronglyMeasurable b (volume.restrict Y))
    (hb_holder : HolderOnWith cb α b Y) :
    (fnoSkipLayer hY A modes weights b hα hb_meas hb_holder).k =
      fnoKernelReal modes weights :=
  rfl

/-- Bias projection of `fnoSkipLayer`. -/
@[simp]
theorem fnoSkipLayer_b {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : Bornology.IsBounded Y) (A : ℝ) (modes : Finset (Fin d → ℤ))
    (weights : (Fin d → ℤ) → ℂ) (b : EuclideanSpace ℝ (Fin d) → ℝ)
    {cb α : ℝ≥0} (hα : α ≤ 1)
    (hb_meas : AEStronglyMeasurable b (volume.restrict Y))
    (hb_holder : HolderOnWith cb α b Y) :
    (fnoSkipLayer hY A modes weights b hα hb_meas hb_holder).b = b :=
  rfl

/-- Kernel Hölder-constant projection of `fnoSkipLayer`. -/
@[simp]
theorem fnoSkipLayer_ck {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : Bornology.IsBounded Y) (A : ℝ) (modes : Finset (Fin d → ℤ))
    (weights : (Fin d → ℤ) → ℂ) (b : EuclideanSpace ℝ (Fin d) → ℝ)
    {cb α : ℝ≥0} (hα : α ≤ 1)
    (hb_meas : AEStronglyMeasurable b (volume.restrict Y))
    (hb_holder : HolderOnWith cb α b Y) :
    (fnoSkipLayer hY A modes weights b hα hb_meas hb_holder).ck =
      fnoLipschitzConst modes weights * (Metric.diam Y).toNNReal ^ (1 - (α : ℝ)) :=
  rfl

/-- Bias Hölder-constant projection of `fnoSkipLayer`. -/
@[simp]
theorem fnoSkipLayer_cb {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : Bornology.IsBounded Y) (A : ℝ) (modes : Finset (Fin d → ℤ))
    (weights : (Fin d → ℤ) → ℂ) (b : EuclideanSpace ℝ (Fin d) → ℝ)
    {cb α : ℝ≥0} (hα : α ≤ 1)
    (hb_meas : AEStronglyMeasurable b (volume.restrict Y))
    (hb_holder : HolderOnWith cb α b Y) :
    (fnoSkipLayer hY A modes weights b hα hb_meas hb_holder).cb = cb :=
  rfl

/-- A skip-connection FNO layer maps `C^{0,α}(Y)` into `C^{0,α}(Y)` on any bounded domain `Y`
for any Hölder exponent `α ≤ 1`. -/
theorem fnoSkipLayer_holderOnWith {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : Bornology.IsBounded Y) (A : ℝ) (modes : Finset (Fin d → ℤ))
    (weights : (Fin d → ℤ) → ℂ) (b : EuclideanSpace ℝ (Fin d) → ℝ)
    {cb cv α : ℝ≥0} (hα : α ≤ 1)
    (hb_holder : HolderOnWith cb α b Y)
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_mem : MemLp v 2 (volume.restrict Y))
    (hv_holder : HolderOnWith cv α v Y) :
    HolderOnWith
      (‖A‖₊ * cv +
        fnoLipschitzConst modes weights * (Metric.diam Y).toNNReal ^ (1 - (α : ℝ)) *
          NNReal.sqrt (volume.real Y).toNNReal * ‖hv_mem.toLp v‖₊ + cb)
      α
      (fun y ↦ Real.relu (A * v y + (∫ x in Y, fnoKernelReal modes weights y x * v x) + b y))
      Y :=
  skipNeuralOperatorLayer_holderOnWith hY A (fnoKernelReal modes weights) b
    (fun y _ ↦ fnoKernelReal_memLp hY modes weights y)
    (Eventually.of_forall (fnoKernelReal_holderOnWith hY modes weights hα))
    hb_holder hv_mem hv_holder

/-- Pointwise evaluation of `fnoSkipLayer` maps `C^{0,α}(Y)` into `C^{0,α}(Y)` on any bounded
domain `Y` for any Hölder exponent `α ≤ 1`. -/
theorem fnoSkipLayer_eval_holderOnWith {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : Bornology.IsBounded Y) (A : ℝ) (modes : Finset (Fin d → ℤ))
    (weights : (Fin d → ℤ) → ℂ) (b : EuclideanSpace ℝ (Fin d) → ℝ)
    {cb cv α : ℝ≥0} (hα : α ≤ 1)
    (hb_meas : AEStronglyMeasurable b (volume.restrict Y))
    (hb_holder : HolderOnWith cb α b Y)
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_mem : MemLp v 2 (volume.restrict Y))
    (hv_holder : HolderOnWith cv α v Y) :
    HolderOnWith
      (‖A‖₊ * cv +
        fnoLipschitzConst modes weights * (Metric.diam Y).toNNReal ^ (1 - (α : ℝ)) *
          NNReal.sqrt (volume.real Y).toNNReal * ‖hv_mem.toLp v‖₊ + cb)
      α
      ((fnoSkipLayer hY A modes weights b hα hb_meas hb_holder).eval v)
      Y :=
  (fnoSkipLayer hY A modes weights b hα hb_meas hb_holder).eval_holderOnWith hY hv_mem hv_holder

end Papers.arxiv_2606_00296

end
