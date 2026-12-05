module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Forré, "A Direct Route to Markov
   Chain Convergence via Asymptotic Equivalence with the Target", arXiv:2608.03353 (v2),
   https://arxiv.org/abs/2608.03353v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2608_03353.GibbsKernels

/-!
# Sharpness of Everywhere Full Conditionals for the Gibbs Sampler

This module formalizes the planar Lebesgue counterexample showing that everywhere existence of full
conditional distributions (`HasFullConditionals`) in the random-scan Gibbs convergence theorem is
sharp and cannot be weakened to reference-almost-everywhere existence, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_03353.gibbsCompletedRandScanKernel`,
  `Papers.arxiv_2608_03353.instIsMarkovKernelGibbsCompletedRandScanKernel`, and
  `Papers.arxiv_2608_03353.gibbsCompletedRandScanKernel_invariant`: uniform random-scan Gibbs
  kernel built from the stay-put completed coordinate kernels `gibbsCompletedCoordKernel`.
* `Papers.arxiv_2608_03353.gibbsSharpH₁`, `Papers.arxiv_2608_03353.gibbsSharpH₂`, and
  `Papers.arxiv_2608_03353.gibbsSharpDensity`: planar probability density
  `p(x, y) = (1 / 9) (φ(x) φ(y) + h(x, y) + h'(x, y))` on `Fin 2 → ℝ`, strictly positive and
  integrating to `1` against planar Lebesgue measure.
* `Papers.arxiv_2608_03353.setOf_gibbsNorm_gibbsSharpDensity_zero_eq_top`,
  `Papers.arxiv_2608_03353.setOf_gibbsNorm_gibbsSharpDensity_one_eq_top`,
  `Papers.arxiv_2608_03353.ae_gibbsNorm_gibbsSharpDensity_lt_top`, and
  `Papers.arxiv_2608_03353.not_hasFullConditionals_gibbsSharpDensity`: exact blow-up lines
  `{z | z 1 = 0}` and `{z | z 0 = 3}`, almost-everywhere existence of full conditionals, and
  simultaneous blow-up at `![3, 0]`.
* `Papers.arxiv_2608_03353.gibbsSharp_second_invariant_and_not_tendsto`: invariance of both `π`
  and `Measure.dirac ![3, 0]` under the completed random-scan Gibbs kernel and persistent total
  variation distance `1` from `π` starting at `![3, 0]`.

## Source correspondence

* `\label{rem:gibbssharp}` — `gibbsCompletedRandScanKernel`,
  `gibbsCompletedRandScanKernel_invariant`, `gibbsSharpH₁`, `gibbsSharpH₂`, `gibbsSharpDensity`,
  `measurable_gibbsSharpDensity`, `gibbsSharpDensity_pos`, `lintegral_gibbsSharpDensity_eq_one`,
  `setOf_gibbsNorm_gibbsSharpDensity_zero_eq_top`, `setOf_gibbsNorm_gibbsSharpDensity_one_eq_top`,
  `ae_gibbsNorm_gibbsSharpDensity_lt_top`, `gibbsNorm_gibbsSharpDensity_badPoint_eq_top`,
  `not_hasFullConditionals_gibbsSharpDensity`, and `gibbsSharp_second_invariant_and_not_tendsto`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_03353

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

section SharpnessCounterexample

/-- Uniform random-scan kernel built from `gibbsCompletedCoordKernel`. -/
noncomputable def gibbsCompletedRandScanKernel {d : ℕ} [NeZero d] {𝓨 : Fin d → Type*}
    [∀ i, MeasurableSpace (𝓨 i)] (lam : ∀ i : Fin d, Measure (𝓨 i)) [∀ i, SigmaFinite (lam i)]
    (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (hp : Measurable p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂(Measure.pi lam) = 1) :
    Kernel (∀ j : Fin d, 𝓨 j) (∀ j : Fin d, 𝓨 j) :=
  gibbsCompletedWeightedKernel lam p hp hp_pos hp_int (fun _ ↦ (d : ℝ≥0)⁻¹) sum_uniformWeight_eq_one

@[simp]
theorem gibbsCompletedRandScanKernel_apply {d : ℕ} [NeZero d] {𝓨 : Fin d → Type*}
    [∀ i, MeasurableSpace (𝓨 i)] (lam : ∀ i : Fin d, Measure (𝓨 i)) [∀ i, SigmaFinite (lam i)]
    (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (hp : Measurable p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂(Measure.pi lam) = 1) (x : ∀ j : Fin d, 𝓨 j) :
    gibbsCompletedRandScanKernel lam p hp hp_pos hp_int x =
      ∑ i : Fin d, (d : ℝ≥0∞)⁻¹ • gibbsCompletedCoordKernel lam p hp hp_pos hp_int i x := by
  simp [gibbsCompletedRandScanKernel]

instance instIsMarkovKernelGibbsCompletedRandScanKernel {d : ℕ} [NeZero d] {𝓨 : Fin d → Type*}
    [∀ i, MeasurableSpace (𝓨 i)] (lam : ∀ i : Fin d, Measure (𝓨 i)) [∀ i, SigmaFinite (lam i)]
    (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (hp : Measurable p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂(Measure.pi lam) = 1) :
    IsMarkovKernel (gibbsCompletedRandScanKernel lam p hp hp_pos hp_int) := by
  rw [gibbsCompletedRandScanKernel]; infer_instance

theorem gibbsCompletedRandScanKernel_invariant {d : ℕ} [NeZero d] {𝓨 : Fin d → Type*}
    [∀ i, MeasurableSpace (𝓨 i)] (lam : ∀ i : Fin d, Measure (𝓨 i)) [∀ i, SigmaFinite (lam i)]
    (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (hp : Measurable p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂(Measure.pi lam) = 1) :
    (gibbsCompletedRandScanKernel lam p hp hp_pos hp_int).Invariant (gibbsTarget lam p) :=
  gibbsCompletedWeightedKernel_invariant lam p hp hp_pos hp_int _ _

/-- First singular-cusp summand `h(x, y) = |x|⁻¹ 1_{0 < |x| < 1} 1_{|y| < |x|}` on `Fin 2 → ℝ`. -/
noncomputable def gibbsSharpH₁ (z : Fin 2 → ℝ) : ℝ≥0 :=
  if 0 < |z 0| ∧ |z 0| < 1 ∧ |z 1| < |z 0| then Real.toNNReal |z 0|⁻¹ else 0

/-- Second singular-cusp summand `h'(x, y) = |y - 3|⁻¹ 1_{0 < |y - 3| < 1} 1_{|x - 3| < |y - 3|}`
on `Fin 2 → ℝ`. -/
noncomputable def gibbsSharpH₂ (z : Fin 2 → ℝ) : ℝ≥0 :=
  if 0 < |z 1 - 3| ∧ |z 1 - 3| < 1 ∧ |z 0 - 3| < |z 1 - 3| then
    Real.toNNReal |z 1 - 3|⁻¹
  else 0

private theorem gibbsSharpH₂_eq_gibbsSharpH₁ (z : Fin 2 → ℝ) :
    gibbsSharpH₂ z = gibbsSharpH₁ ![z 1 - 3, z 0 - 3] := by simp [gibbsSharpH₂, gibbsSharpH₁]

/-- Planar probability density `p(x, y) = (1 / 9) (φ(x) φ(y) + h(x, y) + h'(x, y))` whose full
conditionals exist Lebesgue-almost everywhere on `ℝ²` yet both blow up at `![3, 0]`. -/
noncomputable def gibbsSharpDensity (z : Fin 2 → ℝ) : ℝ≥0 :=
  (1 / 9 : ℝ≥0) *
    (Real.toNNReal (gaussianPDFReal 0 1 (z 0)) * Real.toNNReal (gaussianPDFReal 0 1 (z 1)) +
      gibbsSharpH₁ z + gibbsSharpH₂ z)

theorem gibbsSharpDensity_def (z : Fin 2 → ℝ) :
    gibbsSharpDensity z =
      (1 / 9 : ℝ≥0) *
        (Real.toNNReal (gaussianPDFReal 0 1 (z 0)) * Real.toNNReal (gaussianPDFReal 0 1 (z 1)) +
          gibbsSharpH₁ z + gibbsSharpH₂ z) := rfl

private theorem measurable_pair_left (y : ℝ) : Measurable fun w : ℝ ↦ (![w, y] : Fin 2 → ℝ) :=
  measurable_pi_iff.mpr fun i ↦ by
    fin_cases i
    · dsimp; exact measurable_id
    · dsimp; exact measurable_const

private theorem measurable_pair_right (x : ℝ) : Measurable fun w : ℝ ↦ (![x, w] : Fin 2 → ℝ) :=
  measurable_pi_iff.mpr fun i ↦ by
    fin_cases i
    · dsimp; exact measurable_const
    · dsimp; exact measurable_id

private theorem measurable_gibbsSharpH₁ : Measurable gibbsSharpH₁ := by
  have h0 : Measurable fun z : Fin 2 → ℝ ↦ |z 0| :=
    continuous_abs.measurable.comp (measurable_pi_apply 0)
  have h1 : Measurable fun z : Fin 2 → ℝ ↦ |z 1| :=
    continuous_abs.measurable.comp (measurable_pi_apply 1)
  have hs : MeasurableSet {z : Fin 2 → ℝ | 0 < |z 0| ∧ |z 0| < 1 ∧ |z 1| < |z 0|} :=
    (measurableSet_lt measurable_const h0).inter
      ((measurableSet_lt h0 measurable_const).inter (measurableSet_lt h1 h0))
  exact Measurable.ite hs h0.inv.real_toNNReal measurable_const

private theorem measurable_gibbsSharpH₂ : Measurable gibbsSharpH₂ := by
  have hmap : Measurable fun z : Fin 2 → ℝ ↦ (![z 1 - 3, z 0 - 3] : Fin 2 → ℝ) :=
    measurable_pi_iff.mpr fun i ↦ by
      fin_cases i
      · dsimp; exact (measurable_pi_apply 1).sub measurable_const
      · dsimp; exact (measurable_pi_apply 0).sub measurable_const
  exact (funext gibbsSharpH₂_eq_gibbsSharpH₁ : gibbsSharpH₂ = _) ▸ measurable_gibbsSharpH₁.comp hmap

theorem measurable_gibbsSharpDensity : Measurable gibbsSharpDensity := by
  have hg0 : Measurable fun z : Fin 2 → ℝ ↦ Real.toNNReal (gaussianPDFReal 0 1 (z 0)) :=
    ((measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply 0)).real_toNNReal
  have hg1 : Measurable fun z : Fin 2 → ℝ ↦ Real.toNNReal (gaussianPDFReal 0 1 (z 1)) :=
    ((measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply 1)).real_toNNReal
  exact measurable_const.mul (((hg0.mul hg1).add measurable_gibbsSharpH₁).add
    measurable_gibbsSharpH₂)

theorem gibbsSharpDensity_pos (z : Fin 2 → ℝ) : 0 < gibbsSharpDensity z := by
  rw [gibbsSharpDensity_def]; refine mul_pos (by norm_num) ?_
  have hp0 := Real.toNNReal_pos.mpr (gaussianPDFReal_pos 0 1 (z 0) one_ne_zero)
  have hp1 := Real.toNNReal_pos.mpr (gaussianPDFReal_pos 0 1 (z 1) one_ne_zero)
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos hp0 hp1) zero_le) zero_le

private noncomputable def cuspPairFun (q : ℝ × ℝ) : ℝ≥0∞ :=
  if 0 < |q.1| ∧ |q.1| < 1 ∧ |q.2| < |q.1| then ENNReal.ofReal |q.1|⁻¹ else 0

private theorem measurable_cuspPairFun : Measurable cuspPairFun := by
  have h1 : Measurable fun q : ℝ × ℝ ↦ |q.1| := continuous_abs.measurable.comp measurable_fst
  have h2 : Measurable fun q : ℝ × ℝ ↦ |q.2| := continuous_abs.measurable.comp measurable_snd
  have hs : MeasurableSet {q : ℝ × ℝ | 0 < |q.1| ∧ |q.1| < 1 ∧ |q.2| < |q.1|} :=
    (measurableSet_lt measurable_const h1).inter
      ((measurableSet_lt h1 measurable_const).inter (measurableSet_lt h2 h1))
  exact Measurable.ite hs h1.inv.ennreal_ofReal measurable_const

private theorem lintegral_cuspPairFun_eq_four :
    ∫⁻ q : ℝ × ℝ, cuspPairFun q ∂(volume.prod volume) = 4 := by
  rw [lintegral_prod cuspPairFun measurable_cuspPairFun.aemeasurable]
  have hinner : ∀ x : ℝ, (∫⁻ y : ℝ, cuspPairFun (x, y) ∂volume) =
      ({u : ℝ | 0 < |u| ∧ |u| < 1}).indicator (fun _ ↦ (2 : ℝ≥0∞)) x := fun x ↦ by
    by_cases hx : 0 < |x| ∧ |x| < 1
    · have hcongr : (fun y : ℝ ↦ cuspPairFun (x, y)) =
          (Set.Ioo (-|x|) |x|).indicator (fun _ ↦ ENNReal.ofReal |x|⁻¹) := by
        ext y; by_cases hy : |y| < |x|
        · simp [cuspPairFun, hx, hy, abs_lt.mp hy]
        · simp [cuspPairFun, hx, hy, show y ∉ Set.Ioo (-|x|) |x| from fun h ↦ hy (abs_lt.mpr h)]
      rw [hcongr, lintegral_indicator measurableSet_Ioo, lintegral_const,
        Measure.restrict_apply_univ, Real.volume_Ioo, indicator_of_mem hx,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg x))]
      have hmul : |x|⁻¹ * (|x| - -|x|) = 2 := by have hne := hx.1.ne'; field_simp [hne]; ring
      rw [hmul, ENNReal.ofReal_ofNat]
    · have hzero : ∀ y : ℝ, cuspPairFun (x, y) = 0 := fun y ↦ by
        dsimp [cuspPairFun]; split_ifs with h
        · exact absurd ⟨h.1, h.2.1⟩ hx
        · rfl
      simp_rw [hzero]; rw [lintegral_zero, indicator_of_notMem hx]
  simp_rw [hinner]
  have hset_eq : {u : ℝ | 0 < |u| ∧ |u| < 1} = Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo 0 1 := by
    ext u; simp only [Set.mem_ofPred_eq, mem_union, mem_Ioo, abs_pos, abs_lt]
    exact ⟨fun ⟨hu0, h1, h2⟩ ↦ (lt_or_gt_of_ne hu0).imp (fun h ↦ ⟨h1, h⟩) (fun h ↦ ⟨h, h2⟩),
      by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> refine ⟨by linarith, by linarith, by linarith⟩⟩
  have hmeas_set : MeasurableSet {u : ℝ | 0 < |u| ∧ |u| < 1} :=
    hset_eq ▸ measurableSet_Ioo.union measurableSet_Ioo
  have hdisj : Disjoint (Set.Ioo (-1 : ℝ) 0) (Set.Ioo (0 : ℝ) 1) :=
    Set.disjoint_left.mpr fun _ hu₁ hu₂ ↦ by linarith [hu₁.2, hu₂.1]
  rw [lintegral_indicator hmeas_set, lintegral_const, Measure.restrict_apply_univ, hset_eq,
    measure_union hdisj measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo]
  norm_num

private theorem lintegral_gibbsSharpH₁_eq_four :
    ∫⁻ z : Fin 2 → ℝ, (gibbsSharpH₁ z : ℝ≥0∞) ∂(Measure.pi fun _ ↦ volume) = 4 := by
  have hcomp : ∀ z : Fin 2 → ℝ,
      (gibbsSharpH₁ z : ℝ≥0∞) = cuspPairFun (MeasurableEquiv.finTwoArrow z) := fun z ↦ by
    change (gibbsSharpH₁ z : ℝ≥0∞) = cuspPairFun (z 0, z 1)
    simp only [gibbsSharpH₁, cuspPairFun, apply_ite ((↑) : ℝ≥0 → ℝ≥0∞), ENNReal.coe_zero]; rfl
  simp_rw [hcomp]
  rw [(measurePreserving_finTwoArrow (volume : Measure ℝ)).lintegral_comp measurable_cuspPairFun]
  exact lintegral_cuspPairFun_eq_four

private theorem lintegral_gibbsSharpH₂_eq_four :
    ∫⁻ z : Fin 2 → ℝ, (gibbsSharpH₂ z : ℝ≥0∞) ∂(Measure.pi fun _ ↦ volume) = 4 := by
  let shiftSwap : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.2 - 3, q.1 - 3)
  have hmp_sub : MeasurePreserving (fun u : ℝ ↦ u - 3) volume volume := by
    simpa [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-3)
  have hmp_ss : MeasurePreserving shiftSwap (volume.prod volume) (volume.prod volume) :=
    (hmp_sub.prod hmp_sub).comp Measure.measurePreserving_swap
  have hcomp : ∀ z : Fin 2 → ℝ, (gibbsSharpH₂ z : ℝ≥0∞) =
      (cuspPairFun ∘ shiftSwap) (MeasurableEquiv.finTwoArrow z) := fun z ↦ by
    change (gibbsSharpH₂ z : ℝ≥0∞) = cuspPairFun (z 1 - 3, z 0 - 3)
    simp only [gibbsSharpH₂, cuspPairFun, apply_ite ((↑) : ℝ≥0 → ℝ≥0∞), ENNReal.coe_zero]; rfl
  simp_rw [hcomp]
  rw [(measurePreserving_finTwoArrow (volume : Measure ℝ)).lintegral_comp
    (measurable_cuspPairFun.comp hmp_ss.measurable)]
  exact (hmp_ss.lintegral_comp measurable_cuspPairFun).trans lintegral_cuspPairFun_eq_four

/-- The planar sharpness density `gibbsSharpDensity` integrates to `1`. -/
theorem lintegral_gibbsSharpDensity_eq_one :
    ∫⁻ z : Fin 2 → ℝ, (gibbsSharpDensity z : ℝ≥0∞) ∂(Measure.pi fun _ ↦ volume) = 1 := by
  have hg_pair : ∫⁻ z : Fin 2 → ℝ,
      ((Real.toNNReal (gaussianPDFReal 0 1 (z 0)) *
        Real.toNNReal (gaussianPDFReal 0 1 (z 1)) : ℝ≥0) : ℝ≥0∞)
        ∂(Measure.pi fun _ ↦ volume) = 1 := by
    set G : ℝ × ℝ → ℝ≥0∞ := fun q ↦ gaussianPDF 0 1 q.1 * gaussianPDF 0 1 q.2
    have hG_meas : Measurable G :=
      ((measurable_gaussianPDF 0 1).comp measurable_fst).mul
        ((measurable_gaussianPDF 0 1).comp measurable_snd)
    have hcomp : ∀ z : Fin 2 → ℝ,
        ((Real.toNNReal (gaussianPDFReal 0 1 (z 0)) *
          Real.toNNReal (gaussianPDFReal 0 1 (z 1)) : ℝ≥0) : ℝ≥0∞) =
          G (MeasurableEquiv.finTwoArrow z) := fun z ↦ by
      change _ = gaussianPDF 0 1 (z 0) * gaussianPDF 0 1 (z 1); rw [ENNReal.coe_mul]; rfl
    simp_rw [hcomp]
    rw [(measurePreserving_finTwoArrow (volume : Measure ℝ)).lintegral_comp hG_meas,
      lintegral_prod G hG_meas.aemeasurable]
    simp_rw [G, lintegral_const_mul _ (measurable_gaussianPDF 0 1),
      lintegral_gaussianPDF_eq_one 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0), mul_one,
      lintegral_gaussianPDF_eq_one 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
  have hcongr : ∀ z : Fin 2 → ℝ, (gibbsSharpDensity z : ℝ≥0∞) =
      ((1 / 9 : ℝ≥0) : ℝ≥0∞) *
        (((Real.toNNReal (gaussianPDFReal 0 1 (z 0)) *
            Real.toNNReal (gaussianPDFReal 0 1 (z 1)) : ℝ≥0) : ℝ≥0∞) +
          (gibbsSharpH₁ z : ℝ≥0∞) + (gibbsSharpH₂ z : ℝ≥0∞)) := fun z ↦ by
    simp [gibbsSharpDensity_def]
  simp_rw [hcongr]
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    lintegral_add_right _ measurable_gibbsSharpH₂.coe_nnreal_ennreal,
    lintegral_add_right _ measurable_gibbsSharpH₁.coe_nnreal_ennreal,
    hg_pair, lintegral_gibbsSharpH₁_eq_four, lintegral_gibbsSharpH₂_eq_four]
  have h9 : ((1 / 9 : ℝ≥0) : ℝ≥0∞) = (9 : ℝ≥0∞)⁻¹ := by norm_num
  have hsum9 : (1 : ℝ≥0∞) + 4 + 4 = 9 := by norm_num
  rw [h9, hsum9]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private theorem setLIntegral_inv_Ioo_zero_one_eq_top :
    ∫⁻ w in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal w⁻¹ ∂volume = ⊤ := by
  set J : ℕ → Set ℝ := fun k ↦ Set.Ioo ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)
  have hJ_meas : ∀ k : ℕ, MeasurableSet (J k) := fun _ ↦ measurableSet_Ioo
  have hJ_sub : (⋃ k : ℕ, J k) ⊆ Set.Ioo (0 : ℝ) 1 :=
    Set.iUnion_subset fun _ _ hw ↦ ⟨lt_trans (by positivity) hw.1,
      lt_of_lt_of_le hw.2 (pow_le_one₀ (by norm_num) (by norm_num))⟩
  have hJ_disj : Pairwise (Disjoint on J) := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact Set.disjoint_left.mpr fun w hwi hwj ↦ by
        have hp := pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
          (Nat.succ_le_of_lt hlt)
        exact lt_irrefl w (lt_trans (lt_of_lt_of_le hwj.2 hp) hwi.1)
    · exact absurd rfl hij
    · exact Set.disjoint_left.mpr fun w hwi hwj ↦ by
        have hp := pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
          (Nat.succ_le_of_lt hgt)
        exact lt_irrefl w (lt_trans (lt_of_lt_of_le hwi.2 hp) hwj.1)
  have hterm : ∀ k : ℕ, (1 / 2 : ℝ≥0∞) ≤ ∫⁻ w in J k, ENNReal.ofReal w⁻¹ ∂volume := fun k ↦ by
    have hbd : ∀ w ∈ J k, ENNReal.ofReal ((2 : ℝ) ^ k) ≤ ENNReal.ofReal w⁻¹ := fun w hw ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have hw_le : w ≤ ((2 : ℝ) ^ k)⁻¹ := by simpa [one_div, inv_pow] using hw.2.le
      simpa using inv_anti₀ (lt_trans (by positivity) hw.1) hw_le
    have hval : (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + 1)) = 1 / 2 := by
      calc (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + 1))
          = (2 * (1 / 2)) ^ k - (2 * (1 / 2)) ^ k * (1 / 2) := by
            rw [pow_succ, mul_sub, ← mul_assoc, ← mul_pow]
        _ = 1 / 2 := by norm_num
    calc
      (1 / 2 : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ k) * volume (J k) := by
        rw [Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity), hval,
          ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      _ = ∫⁻ _ in J k, ENNReal.ofReal ((2 : ℝ) ^ k) ∂volume := by
        rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ w in J k, ENNReal.ofReal w⁻¹ ∂volume := setLIntegral_mono' (hJ_meas k) hbd
  refine top_unique ?_
  calc
    (⊤ : ℝ≥0∞) = ∑' _k : ℕ, (1 / 2 : ℝ≥0∞) :=
      (ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)).symm
    _ ≤ ∑' k : ℕ, ∫⁻ w in J k, ENNReal.ofReal w⁻¹ ∂volume := tsum_le_tsum hterm
    _ = ∫⁻ w in ⋃ k : ℕ, J k, ENNReal.ofReal w⁻¹ ∂volume :=
      (lintegral_iUnion hJ_meas hJ_disj _).symm
    _ ≤ ∫⁻ w in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal w⁻¹ ∂volume := lintegral_mono_set hJ_sub

private theorem lintegral_gibbsSharpH₁_fst_eq_top_iff (y : ℝ) :
    (∫⁻ w : ℝ, (gibbsSharpH₁ ![w, y] : ℝ≥0∞) ∂volume = ⊤) ↔ y = 0 := by
  constructor
  · intro htop; by_contra hy0
    have hle : ∀ w : ℝ, (gibbsSharpH₁ ![w, y] : ℝ≥0∞) ≤
        (Set.Ioo (-1 : ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal |y|⁻¹) w := fun w ↦ by
      simp only [gibbsSharpH₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        apply_ite ((↑) : ℝ≥0 → ℝ≥0∞), ENNReal.coe_zero]
      split_ifs with hw
      · rw [indicator_of_mem (abs_lt.mp hw.2.1)]
        exact ENNReal.ofReal_le_ofReal (inv_anti₀ (abs_pos.mpr hy0) hw.2.2.le)
      · exact zero_le
    have hlt : ∫⁻ w : ℝ, (gibbsSharpH₁ ![w, y] : ℝ≥0∞) ∂volume < ⊤ := by
      refine lt_of_le_of_lt (lintegral_mono hle) ?_
      rw [lintegral_indicator measurableSet_Ioo, lintegral_const, Measure.restrict_apply_univ,
        Real.volume_Ioo]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    exact hlt.ne htop
  · rintro rfl
    have hlow : ∀ w : ℝ, (Set.Ioo (0 : ℝ) 1).indicator (fun u ↦ ENNReal.ofReal u⁻¹) w ≤
        (gibbsSharpH₁ ![w, 0] : ℝ≥0∞) := fun w ↦ by
      by_cases hw : w ∈ Set.Ioo (0 : ℝ) 1
      · have hc : 0 < |w| ∧ |w| < 1 ∧ |(0 : ℝ)| < |w| := by
          rw [abs_of_pos hw.1, abs_zero]; exact ⟨hw.1, hw.2, hw.1⟩
        rw [indicator_of_mem hw]
        simp only [gibbsSharpH₁, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, apply_ite ((↑) : ℝ≥0 → ℝ≥0∞), ENNReal.coe_zero]
        split_ifs
        · change ENNReal.ofReal w⁻¹ ≤ ENNReal.ofReal |w|⁻¹; rw [abs_of_pos hw.1]
      · simp [hw]
    refine top_unique ?_
    calc
      (⊤ : ℝ≥0∞) =
          ∫⁻ w : ℝ, (Set.Ioo (0 : ℝ) 1).indicator (fun u ↦ ENNReal.ofReal u⁻¹) w ∂volume :=
        by rw [lintegral_indicator measurableSet_Ioo, setLIntegral_inv_Ioo_zero_one_eq_top]
      _ ≤ ∫⁻ w : ℝ, (gibbsSharpH₁ ![w, 0] : ℝ≥0∞) ∂volume := lintegral_mono hlow

private theorem lintegral_gibbsSharpH₁_snd_lt_top (x : ℝ) :
    ∫⁻ w : ℝ, (gibbsSharpH₁ ![x, w] : ℝ≥0∞) ∂volume < ⊤ := by
  have hle : ∀ w : ℝ, (gibbsSharpH₁ ![x, w] : ℝ≥0∞) ≤
       (Set.Ioo (-1 : ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal |x|⁻¹) w := fun w ↦ by
    simp only [gibbsSharpH₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      apply_ite ((↑) : ℝ≥0 → ℝ≥0∞), ENNReal.coe_zero]
    split_ifs with hw
    · rw [indicator_of_mem (abs_lt.mp (lt_trans hw.2.2 hw.2.1))]; exact le_rfl
    · exact zero_le
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  rw [lintegral_indicator measurableSet_Ioo, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private theorem mul_add3_eq_top_left {c a b d : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (ha : a < ⊤) (hd : d < ⊤) : c * (a + b + d) = ⊤ ↔ b = ⊤ := by
  rw [ENNReal.mul_eq_top, ENNReal.add_eq_top, ENNReal.add_eq_top]; simp [hc0, hct, ha.ne, hd.ne]

private theorem mul_add3_eq_top_right {c a b d : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (ha : a < ⊤) (hb : b < ⊤) : c * (a + b + d) = ⊤ ↔ d = ⊤ := by
  rw [ENNReal.mul_eq_top, ENNReal.add_eq_top, ENNReal.add_eq_top]; simp [hc0, hct, ha.ne, hb.ne]

/-- Exact blow-up locus of the first normalising map:
`gibbsNorm (fun _ ↦ volume) gibbsSharpDensity 0 z = ⊤` iff `z 1 = 0`. -/
theorem setOf_gibbsNorm_gibbsSharpDensity_zero_eq_top :
    {z : Fin 2 → ℝ | gibbsNorm (fun _ ↦ volume) gibbsSharpDensity 0 z = ⊤} =
      {z : Fin 2 → ℝ | z 1 = 0} := by
  ext z; simp only [Set.mem_ofPred_eq, gibbsNorm_def]
  have hup : ∀ w : ℝ, Function.update z 0 w = ![w, z 1] := fun w ↦ by ext i; fin_cases i <;> simp
  have hg_lt : ∫⁻ w : ℝ,
      ((Real.toNNReal (gaussianPDFReal 0 1 w) *
        Real.toNNReal (gaussianPDFReal 0 1 (z 1)) : ℝ≥0) : ℝ≥0∞) ∂volume < ⊤ := by
    have heq : ∀ w : ℝ, ((Real.toNNReal (gaussianPDFReal 0 1 w) *
          Real.toNNReal (gaussianPDFReal 0 1 (z 1)) : ℝ≥0) : ℝ≥0∞) =
        gaussianPDF 0 1 w * ENNReal.ofReal (gaussianPDFReal 0 1 (z 1)) := fun _ ↦ by
      rw [ENNReal.coe_mul]; rfl
    simp_rw [heq, lintegral_mul_const _ (measurable_gaussianPDF 0 1),
      lintegral_gaussianPDF_eq_one 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0), one_mul]
    exact ENNReal.ofReal_lt_top
  have hh2_lt : ∫⁻ w : ℝ, (gibbsSharpH₂ ![w, z 1] : ℝ≥0∞) ∂volume < ⊤ := by
    have hmp : MeasurePreserving (fun w : ℝ ↦ w - 3) volume volume := by
      simpa [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-3)
    have hf_m : Measurable fun u : ℝ ↦ (gibbsSharpH₁ ![z 1 - 3, u] : ℝ≥0∞) :=
      measurable_gibbsSharpH₁.coe_nnreal_ennreal.comp (measurable_pair_right (z 1 - 3))
    have h2 : ∀ w : ℝ, (gibbsSharpH₂ ![w, z 1] : ℝ≥0∞) =
        (fun u : ℝ ↦ (gibbsSharpH₁ ![z 1 - 3, u] : ℝ≥0∞)) (w - 3) := fun w ↦ by
      rw [gibbsSharpH₂_eq_gibbsSharpH₁]; simp
    simp_rw [h2]; rw [hmp.lintegral_comp hf_m]; exact lintegral_gibbsSharpH₁_snd_lt_top (z 1 - 3)
  have hh1_m : Measurable fun w : ℝ ↦ (gibbsSharpH₁ ![w, z 1] : ℝ≥0∞) :=
    measurable_gibbsSharpH₁.coe_nnreal_ennreal.comp (measurable_pair_left (z 1))
  have hh2_m : Measurable fun w : ℝ ↦ (gibbsSharpH₂ ![w, z 1] : ℝ≥0∞) :=
    measurable_gibbsSharpH₂.coe_nnreal_ennreal.comp (measurable_pair_left (z 1))
  simp_rw [hup]
  have hcongr : ∀ w : ℝ, (gibbsSharpDensity ![w, z 1] : ℝ≥0∞) =
      ((1 / 9 : ℝ≥0) : ℝ≥0∞) *
        (((Real.toNNReal (gaussianPDFReal 0 1 w) *
            Real.toNNReal (gaussianPDFReal 0 1 (z 1)) : ℝ≥0) : ℝ≥0∞) +
          (gibbsSharpH₁ ![w, z 1] : ℝ≥0∞) + (gibbsSharpH₂ ![w, z 1] : ℝ≥0∞)) := fun w ↦ by
    simp [gibbsSharpDensity_def]
  simp_rw [hcongr]
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_right _ hh2_m,
    lintegral_add_right _ hh1_m,
    mul_add3_eq_top_left (by norm_num) ENNReal.coe_ne_top hg_lt hh2_lt,
    lintegral_gibbsSharpH₁_fst_eq_top_iff]

/-- Exact blow-up locus of the second normalising map:
`gibbsNorm (fun _ ↦ volume) gibbsSharpDensity 1 z = ⊤` iff `z 0 = 3`. -/
theorem setOf_gibbsNorm_gibbsSharpDensity_one_eq_top :
    {z : Fin 2 → ℝ | gibbsNorm (fun _ ↦ volume) gibbsSharpDensity 1 z = ⊤} =
      {z : Fin 2 → ℝ | z 0 = 3} := by
  ext z; simp only [Set.mem_ofPred_eq, gibbsNorm_def]
  have hup : ∀ w : ℝ, Function.update z 1 w = ![z 0, w] := fun w ↦ by ext i; fin_cases i <;> simp
  have hg_lt : ∫⁻ w : ℝ,
      ((Real.toNNReal (gaussianPDFReal 0 1 (z 0)) *
        Real.toNNReal (gaussianPDFReal 0 1 w) : ℝ≥0) : ℝ≥0∞) ∂volume < ⊤ := by
    have heq : ∀ w : ℝ, ((Real.toNNReal (gaussianPDFReal 0 1 (z 0)) *
          Real.toNNReal (gaussianPDFReal 0 1 w) : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofReal (gaussianPDFReal 0 1 (z 0)) * gaussianPDF 0 1 w := fun _ ↦ by
      rw [ENNReal.coe_mul]; rfl
    simp_rw [heq, lintegral_const_mul _ (measurable_gaussianPDF 0 1),
      lintegral_gaussianPDF_eq_one 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0), mul_one]
    exact ENNReal.ofReal_lt_top
  have hh1_m : Measurable fun w : ℝ ↦ (gibbsSharpH₁ ![z 0, w] : ℝ≥0∞) :=
    measurable_gibbsSharpH₁.coe_nnreal_ennreal.comp (measurable_pair_right (z 0))
  have hh2_m : Measurable fun w : ℝ ↦ (gibbsSharpH₂ ![z 0, w] : ℝ≥0∞) :=
    measurable_gibbsSharpH₂.coe_nnreal_ennreal.comp (measurable_pair_right (z 0))
  simp_rw [hup]
  have hcongr : ∀ w : ℝ, (gibbsSharpDensity ![z 0, w] : ℝ≥0∞) =
      ((1 / 9 : ℝ≥0) : ℝ≥0∞) *
        (((Real.toNNReal (gaussianPDFReal 0 1 (z 0)) *
            Real.toNNReal (gaussianPDFReal 0 1 w) : ℝ≥0) : ℝ≥0∞) +
          (gibbsSharpH₁ ![z 0, w] : ℝ≥0∞) + (gibbsSharpH₂ ![z 0, w] : ℝ≥0∞)) := fun w ↦ by
    simp [gibbsSharpDensity_def]
  simp_rw [hcongr]
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_right _ hh2_m,
    lintegral_add_right _ hh1_m,
    mul_add3_eq_top_right (by norm_num) ENNReal.coe_ne_top hg_lt
      (lintegral_gibbsSharpH₁_snd_lt_top (z 0))]
  have hmp : MeasurePreserving (fun w : ℝ ↦ w - 3) volume volume := by
    simpa [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-3)
  have hf_m : Measurable fun u : ℝ ↦ (gibbsSharpH₁ ![u, z 0 - 3] : ℝ≥0∞) :=
    measurable_gibbsSharpH₁.coe_nnreal_ennreal.comp (measurable_pair_left (z 0 - 3))
  have h2 : ∀ w : ℝ, (gibbsSharpH₂ ![z 0, w] : ℝ≥0∞) =
      (fun u : ℝ ↦ (gibbsSharpH₁ ![u, z 0 - 3] : ℝ≥0∞)) (w - 3) := fun w ↦ by
    rw [gibbsSharpH₂_eq_gibbsSharpH₁]; simp
  simp_rw [h2]; rw [hmp.lintegral_comp hf_m, lintegral_gibbsSharpH₁_fst_eq_top_iff, sub_eq_zero]

/-- Full conditionals for `gibbsSharpDensity` exist planar-Lebesgue-almost everywhere. -/
theorem ae_gibbsNorm_gibbsSharpDensity_lt_top :
    ∀ᵐ z ∂(Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)),
      ∀ i : Fin 2, gibbsNorm (fun _ ↦ volume) gibbsSharpDensity i z < ⊤ := by
  have h0_null : (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) {z | z 1 = 0} = 0 := by
    have heq : {z : Fin 2 → ℝ | z 1 = 0} = Set.univ.pi ![Set.univ, {(0 : ℝ)}] := by
      ext z; simp [Fin.forall_fin_two]
    rw [heq, Measure.pi_pi, Fin.prod_univ_two]; simp
  have h1_null : (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) {z | z 0 = 3} = 0 := by
    have heq : {z : Fin 2 → ℝ | z 0 = 3} = Set.univ.pi ![{(3 : ℝ)}, Set.univ] := by
      ext z; simp [Fin.forall_fin_two]
    rw [heq, Measure.pi_pi, Fin.prod_univ_two]; simp
  have hae0 : ∀ᵐ z ∂(Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)), z 1 ≠ 0 := by
    rw [ae_iff]; simpa only [Classical.not_not] using h0_null
  have hae1 : ∀ᵐ z ∂(Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)), z 0 ≠ 3 := by
    rw [ae_iff]; simpa only [Classical.not_not] using h1_null
  filter_upwards [hae0, hae1] with z hz0 hz1 i
  fin_cases i
  · by_contra hnot
    have hz : z ∈ {u : Fin 2 → ℝ | gibbsNorm (fun _ ↦ volume) gibbsSharpDensity 0 u = ⊤} :=
      top_unique (not_lt.mp hnot)
    rw [setOf_gibbsNorm_gibbsSharpDensity_zero_eq_top] at hz; exact hz0 hz
  · by_contra hnot
    have hz : z ∈ {u : Fin 2 → ℝ | gibbsNorm (fun _ ↦ volume) gibbsSharpDensity 1 u = ⊤} :=
      top_unique (not_lt.mp hnot)
    rw [setOf_gibbsNorm_gibbsSharpDensity_one_eq_top] at hz; exact hz1 hz

theorem gibbsNorm_gibbsSharpDensity_badPoint_eq_top (i : Fin 2) :
    gibbsNorm (fun _ ↦ volume) gibbsSharpDensity i ![3, 0] = ⊤ := by
  fin_cases i
  · change (![3, 0] : Fin 2 → ℝ) ∈
      {z : Fin 2 → ℝ | gibbsNorm (fun _ ↦ volume) gibbsSharpDensity 0 z = ⊤}
    rw [setOf_gibbsNorm_gibbsSharpDensity_zero_eq_top]; simp
  · change (![3, 0] : Fin 2 → ℝ) ∈
      {z : Fin 2 → ℝ | gibbsNorm (fun _ ↦ volume) gibbsSharpDensity 1 z = ⊤}
    rw [setOf_gibbsNorm_gibbsSharpDensity_one_eq_top]; simp

theorem not_hasFullConditionals_gibbsSharpDensity :
    ¬ HasFullConditionals (fun _ : Fin 2 ↦ (volume : Measure ℝ)) gibbsSharpDensity := fun h ↦
  (h 0 ![3, 0]).ne (gibbsNorm_gibbsSharpDensity_badPoint_eq_top 0)

/-- **Sharpness of everywhere full conditionals**: completing the coordinate kernels by
`Measure.dirac x` where `gibbsNorm = ⊤` yields a Markov random-scan kernel leaving `π` invariant,
admitting `Measure.dirac ![3, 0]` as a second invariant probability measure, and staying at total
variation distance `1` from `π` for all steps from `![3, 0]`. -/
theorem gibbsSharp_second_invariant_and_not_tendsto :
    let T := gibbsCompletedRandScanKernel (fun _ : Fin 2 ↦ (volume : Measure ℝ))
      gibbsSharpDensity measurable_gibbsSharpDensity gibbsSharpDensity_pos
      lintegral_gibbsSharpDensity_eq_one
    let π := gibbsTarget (fun _ : Fin 2 ↦ (volume : Measure ℝ)) gibbsSharpDensity
    T.Invariant π ∧
      T.Invariant (Measure.dirac ![3, 0]) ∧
      Measure.dirac (![3, 0] : Fin 2 → ℝ) ≠ π ∧
      (∀ n : ℕ, supTVDist ((T ^ n : Kernel (Fin 2 → ℝ) (Fin 2 → ℝ)) ∘ₘ Measure.dirac ![3, 0])
        π = 1) ∧
      ¬ Tendsto (fun n : ℕ ↦
        supTVDist ((T ^ n : Kernel (Fin 2 → ℝ) (Fin 2 → ℝ)) ∘ₘ Measure.dirac ![3, 0]) π)
        atTop (𝓝 0) := by
  set T := gibbsCompletedRandScanKernel (fun _ : Fin 2 ↦ (volume : Measure ℝ))
    gibbsSharpDensity measurable_gibbsSharpDensity gibbsSharpDensity_pos
    lintegral_gibbsSharpDensity_eq_one
  set π := gibbsTarget (fun _ : Fin 2 ↦ (volume : Measure ℝ)) gibbsSharpDensity
  let _ : IsProbabilityMeasure π :=
    isProbabilityMeasure_gibbsTarget lintegral_gibbsSharpDensity_eq_one
  have hπ_inv : T.Invariant π := gibbsCompletedRandScanKernel_invariant _ _ _ _ _
  have hT_bad : T ![3, 0] = Measure.dirac ![3, 0] := by
    ext A hA
    rw [gibbsCompletedRandScanKernel_apply, sum_apply, Fin.sum_univ_two]
    simp only [smul_apply, smul_eq_mul,
      gibbsCompletedCoordKernel_apply_of_eq_top _ _ _ _ _ 0
        (gibbsNorm_gibbsSharpDensity_badPoint_eq_top 0),
      gibbsCompletedCoordKernel_apply_of_eq_top _ _ _ _ _ 1
        (gibbsNorm_gibbsSharpDensity_badPoint_eq_top 1),
      Measure.dirac_apply' _ hA]
    rw [← add_mul, show ((2 : ℕ) : ℝ≥0∞) = 2 from rfl, ENNReal.inv_two_add_inv_two, one_mul]
  have hdirac_inv : T.Invariant (Measure.dirac ![3, 0]) := by
    change T ∘ₘ Measure.dirac ![3, 0] = Measure.dirac ![3, 0]
    rw [Measure.dirac_bind T.measurable, hT_bad]
  have hπ_sing : π {![3, 0]} = 0 := by
    have hlam_sing : (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) {![3, 0]} = 0 := by
      have heq : ({![3, 0]} : Set (Fin 2 → ℝ)) = Set.univ.pi ![{(3 : ℝ)}, {(0 : ℝ)}] := by
        ext z; simp [Fin.forall_fin_two, funext_iff]
      rw [heq, Measure.pi_pi, Fin.prod_univ_two]; simp
    exact withDensity_absolutelyContinuous _ _ hlam_sing
  have hne : Measure.dirac (![3, 0] : Fin 2 → ℝ) ≠ π := fun heq ↦ by
    have h1 : (Measure.dirac (![3, 0] : Fin 2 → ℝ)) {![3, 0]} = 1 := by simp
    rw [heq, hπ_sing] at h1; exact one_ne_zero h1.symm
  have hdist_one : supTVDist (Measure.dirac (![3, 0] : Fin 2 → ℝ)) π = 1 := by
    refine le_antisymm (supTVDist_le_one _ _) ?_
    have hlow := abs_measureReal_sub_le_supTVDist (Measure.dirac (![3, 0] : Fin 2 → ℝ)) π
      (measurableSet_singleton (![3, 0] : Fin 2 → ℝ))
    simpa [Measure.real, hπ_sing] using hlow
  have hpow_dist : ∀ n : ℕ,
      supTVDist ((T ^ n : Kernel (Fin 2 → ℝ) (Fin 2 → ℝ)) ∘ₘ Measure.dirac ![3, 0]) π = 1 :=
    fun n ↦ by rw [hdirac_inv.pow_comp n, hdist_one]
  have hnot_tendsto : ¬ Tendsto (fun n : ℕ ↦
      supTVDist ((T ^ n : Kernel (Fin 2 → ℝ) (Fin 2 → ℝ)) ∘ₘ Measure.dirac ![3, 0]) π)
      atTop (𝓝 0) := by
    simp_rw [hpow_dist]; exact fun ht ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)
  exact ⟨hπ_inv, hdirac_inv, hne, hpow_dist, hnot_tendsto⟩

end SharpnessCounterexample

end Papers.arxiv_2608_03353
