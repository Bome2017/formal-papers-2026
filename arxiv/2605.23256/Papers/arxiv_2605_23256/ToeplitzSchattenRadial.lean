module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladan Jaguzović, Đorđije Vujadinović,
   "Toeplitz operators on pluriharmonic Fock spaces", arXiv:2605.23256,
   https://arxiv.org/abs/2605.23256. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23256.ToeplitzBlockDecomp

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Schatten Necessity and Radial Sufficiency on $\mathcal{PH}_\alpha^2(\mathbb{C}^n)$

Formalization of Schatten necessity and radial Schatten sufficiency in Subsection 3.3
(`L584–618`) of `Pluriharmonic-Fock-spaces.tex` (`arXiv:2605.23256`):

1. **Schatten necessity (`L584–597`, `1 ≤ p`)**:
   - If `T_μ ∈ S_p`, then `holoToeplitzMeasureOp ∈ S_p`, its Berezin transform belongs to
     `L^p(ℂⁿ, dA)`, and hence `a ↦ μ.real (ball a r) ∈ L^p(ℂⁿ, dA)`
     (`memLp_measureReal_ball_of_memSchatten`) and `∫⁻ a, μ (ball a r)^p dA < ∞`
     (`lintegral_measure_ball_rpow_lt_top_of_memSchatten`).
2. **Radial Schatten sufficiency (`L598–618`, `1 ≤ p`)**:
   - Any locally finite measure with `a ↦ μ.real (ball a r) ∈ L^p(dA)` (or
     `∫⁻ a, μ (ball a r)^p < ∞`) is `2`-Carleson.
   - If `μ` is orthogonal-invariant (`IsOrthogonalInvariantMeasure μ`), the off-diagonal block
     `T_{M,μ} P_N` vanishes identically
     (`toeplitzHoloBlock_comp_antiHoloProj_eq_zero_of_isOrthogonalInvariantMeasure`) via
     `HarmonicOnNhd.integral_radial_smul_eq_of_isOrthogonalInvariantMeasure`, and the holomorphic
     compression `holoToeplitzMeasureOp` is diagonal in `fockMonomialBasis α n` with `p`-summable
     eigenvalues, yielding `T_μ ∈ S_p` and the full equivalence
     `memSchatten_toeplitzMeasureOp_iff_of_isOrthogonalInvariantMeasure`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal NNReal ComplexConjugate InnerProduct

namespace Papers.arxiv_2605_23256

/-! ### 1. Schatten Necessity (`L584–597`, `1 ≤ p`) -/

section SchattenNecessity

theorem memSchatten_holoToeplitzMeasureOp_of_memSchatten {α p : ℝ} [Fact (0 < α)] {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ)
    (hT : (toeplitzMeasureOp α n μ hμ).MemSchatten p) :
    (holoToeplitzMeasureOp α n μ hμ).MemSchatten p :=
  hT.comp_comp _ _

/-- The Berezin transform of `holoToeplitzMeasureOp` equals `∫ exp (-‖w - a‖^2 / α) ∂μ`. -/
theorem re_holoBerezinTransform_holoToeplitzMeasureOp {α : ℝ} [hα : Fact (0 < α)] {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ)
    (a : EuclideanSpace ℂ (Fin n)) :
    holoBerezinTransform α n (holoToeplitzMeasureOp α n μ hμ) a =
      ((∫ w, Real.exp (-‖w - a‖ ^ 2 / α) ∂μ : ℝ) : ℂ) := by
  rw [holoBerezinTransform_def, inner_holoToeplitzMeasureOp, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  have hnorm_k : ‖fockKernel α n a‖ ^ 2 = Real.exp (‖a‖ ^ 2 / α) := norm_fockKernel_sq a
  have hk_app : normFockKernel α n a w =
      ((Real.exp (-‖a‖ ^ 2 / (2 * α)) : ℝ) : ℂ) * Complex.exp (⟪a, w⟫_ℂ / (α : ℂ)) := by
    have hsq_rt : ‖fockKernel α n a‖⁻¹ = Real.exp (-‖a‖ ^ 2 / (2 * α)) := by
      have h1 : ‖fockKernel α n a‖ = Real.exp (‖a‖ ^ 2 / (2 * α)) := by
        refine (sq_eq_sq₀ (norm_nonneg _) (Real.exp_nonneg _)).mp ?_
        rw [hnorm_k, ← Real.exp_nat_mul]; congr 1; ring
      rw [h1, ← Real.exp_neg]; ring_nf
    rw [normFockKernel_def, ← Complex.coe_smul, HolomorphicFock.smul_apply, fockKernel_apply,
      hsq_rt]
  rw [hk_app]
  have hexp_re : Complex.exp (⟪a, w⟫_ℂ / (α : ℂ)) * conj (Complex.exp (⟪a, w⟫_ℂ / (α : ℂ))) =
      ((Real.exp (2 * (⟪a, w⟫_ℂ).re / α) : ℝ) : ℂ) := by
    rw [Complex.mul_conj', Complex.norm_exp, Complex.div_ofReal_re, ← Complex.ofReal_pow,
      ← Real.exp_nat_mul]
    congr 2; ring
  have hwa : ‖w - a‖ ^ 2 = ‖w‖ ^ 2 - 2 * (⟪a, w⟫_ℂ).re + ‖a‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ) w a, inner_re_symm w a]; rfl
  have hexp_all : Real.exp (-‖a‖ ^ 2 / (2 * α)) * Real.exp (-‖a‖ ^ 2 / (2 * α)) *
      Real.exp (2 * (⟪a, w⟫_ℂ).re / α) * Real.exp (-‖w‖ ^ 2 / α) =
      Real.exp (-‖w - a‖ ^ 2 / α) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hwa]
    congr 1; field_simp [hα.out.ne']; ring
  calc conj (((Real.exp (-‖a‖ ^ 2 / (2 * α)) : ℝ) : ℂ) * Complex.exp (⟪a, w⟫_ℂ / (α : ℂ))) *
          (((Real.exp (-‖a‖ ^ 2 / (2 * α)) : ℝ) : ℂ) * Complex.exp (⟪a, w⟫_ℂ / (α : ℂ))) *
          ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ)
      = ((Real.exp (-‖a‖ ^ 2 / (2 * α)) : ℝ) : ℂ) *
          ((Real.exp (-‖a‖ ^ 2 / (2 * α)) : ℝ) : ℂ) *
          (Complex.exp (⟪a, w⟫_ℂ / (α : ℂ)) * conj (Complex.exp (⟪a, w⟫_ℂ / (α : ℂ)))) *
          ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ) := by
          simp only [map_mul, Complex.conj_ofReal]; ring
    _ = ((Real.exp (-‖w - a‖ ^ 2 / α) : ℝ) : ℂ) := by
          rw [hexp_re]; norm_cast

theorem measurable_measure_ball {n : ℕ} (r : ℝ) (μ : Measure (EuclideanSpace ℂ (Fin n)))
    [SigmaFinite μ] :
    Measurable fun a : EuclideanSpace ℂ (Fin n) ↦ μ (ball a r) := by
  let S : Set (EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n)) := {p | dist p.2 p.1 < r}
  have hS : MeasurableSet S :=
    (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  have heq : (fun a : EuclideanSpace ℂ (Fin n) ↦ μ (ball a r)) =
      fun a ↦ ∫⁻ w, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, w) ∂μ := funext fun a ↦ by
    have hsect : (fun w ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, w)) =
        (ball a r).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext w; by_cases hw : dist w a < r <;> simp [S, mem_ball, hw]
    rw [hsect, lintegral_indicator measurableSet_ball, lintegral_one, Measure.restrict_apply_univ]
  rw [heq]
  exact (measurable_const (a := (1 : ℝ≥0∞)).indicator hS).lintegral_prod_right' (ν := μ)

theorem measurable_measureReal_ball {n : ℕ} (r : ℝ) (μ : Measure (EuclideanSpace ℂ (Fin n)))
    [SigmaFinite μ] :
    Measurable fun a : EuclideanSpace ℂ (Fin n) ↦ μ.real (ball a r) :=
  (measurable_measure_ball r μ).ennreal_toReal

/-- **Schatten necessity (`L584–597`, `1 ≤ p`)**: if `T_μ ∈ S_p`, then `a ↦ μ.real (ball a r)`
belongs to `L^p(ℂⁿ, dA)` for every `r > 0`. -/
theorem memLp_measureReal_ball_of_memSchatten {α p r : ℝ} [hα : Fact (0 < α)] {n : ℕ}
    (hp : 1 ≤ p) (hr : 0 < r) {μ : Measure (EuclideanSpace ℂ (Fin n))}
    (hμ : IsCarlesonMeasure α 2 n μ) (hT : (toeplitzMeasureOp α n μ hμ).MemSchatten p) :
    MemLp (fun a : EuclideanSpace ℂ (Fin n) ↦ μ.real (ball a r)) (ENNReal.ofReal p) volume := by
  have hαpos : 0 < α := hα.out
  have : IsFiniteMeasureOnCompacts μ := hμ.isFiniteMeasureOnCompacts hαpos two_pos
  have : IsLocallyFiniteMeasure μ := inferInstance
  have hS := memSchatten_holoToeplitzMeasureOp_of_memSchatten μ hμ hT
  have hB := memLp_holoBerezinTransform_volume hp hS
  have hmeas : AEStronglyMeasurable (fun a : EuclideanSpace ℂ (Fin n) ↦ μ.real (ball a r))
      volume := (measurable_measureReal_ball r μ).aestronglyMeasurable
  refine (hB.const_mul (Real.exp (r ^ 2 / α))).of_le hmeas (ae_of_all _ fun a ↦ ?_)
  have hhint_exp : Integrable (fun w ↦ Real.exp (-‖w - a‖ ^ 2 / α)) μ := by
    have hnorm : Integrable (fun w ↦ ‖fockKernel α n a w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α)) μ := by
      have hm : MemLp (holoToPH α n (fockKernel α n a) : EuclideanSpace ℂ (Fin n) → ℂ)
          (ENNReal.ofReal 2) (gaussianMeasure α 2 n) := by
        simpa using (holoToPH α n (fockKernel α n a)).memLp
      exact (integrable_weighted_rpow_of_isCarlesonMeasure two_pos hμ
        (holoToPH α n (fockKernel α n a)).isPluriharmonic hm).congr (ae_of_all _ fun w ↦ by
          dsimp only; rw [holoToPH_apply, Real.rpow_two, mul_pow, ← Real.exp_nat_mul]
          congr 2; ring)
    refine (hnorm.const_mul (Real.exp (-‖a‖ ^ 2 / α))).congr (ae_of_all _ fun w ↦ ?_)
    have hwa : ‖w - a‖ ^ 2 = ‖w‖ ^ 2 - 2 * (⟪a, w⟫_ℂ).re + ‖a‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ) w a, inner_re_symm w a]; rfl
    dsimp only
    rw [fockKernel_apply, Complex.norm_exp, Complex.div_ofReal_re, ← Real.exp_nat_mul, ← mul_assoc,
      ← Real.exp_add, ← Real.exp_add, hwa]
    push_cast; congr 1; field_simp [hαpos.ne']; ring
  have hlow_ball : Real.exp (-r ^ 2 / α) * μ.real (ball a r) ≤
      ∫ w, Real.exp (-‖w - a‖ ^ 2 / α) ∂μ := by
    have hfin_ball : μ (ball a r) ≠ ⊤ :=
      ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall a r).measure_lt_top).ne
    have h1 : Real.exp (-r ^ 2 / α) * μ.real (ball a r) =
        ∫ _ in ball a r, Real.exp (-r ^ 2 / α) ∂μ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    have h2 : ∫ _ in ball a r, Real.exp (-r ^ 2 / α) ∂μ ≤
        ∫ w in ball a r, Real.exp (-‖w - a‖ ^ 2 / α) ∂μ := by
      refine setIntegral_mono_on (integrableOn_const hfin_ball) hhint_exp.integrableOn
        measurableSet_ball fun w hw ↦ ?_
      have hdist : ‖w - a‖ ^ 2 ≤ r ^ 2 := by
        have hw' : ‖w - a‖ < r := by simpa [mem_ball, dist_eq_norm] using hw
        exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hr]; exact hw'.le)
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hdist) hαpos.le)
    have h3 : ∫ w in ball a r, Real.exp (-‖w - a‖ ^ 2 / α) ∂μ ≤
        ∫ w, Real.exp (-‖w - a‖ ^ 2 / α) ∂μ :=
      setIntegral_le_integral hhint_exp (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
    exact h1.trans_le (h2.trans h3)
  have hB_eq : ‖holoBerezinTransform α n (holoToeplitzMeasureOp α n μ hμ) a‖ =
      ∫ w, Real.exp (-‖w - a‖ ^ 2 / α) ∂μ := by
    rw [re_holoBerezinTransform_holoToeplitzMeasureOp, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ Real.exp_nonneg _)]
  rw [Real.norm_of_nonneg measureReal_nonneg]
  change μ.real (ball a r) ≤
    ‖(Real.exp (r ^ 2 / α) : ℂ) * holoBerezinTransform α n (holoToeplitzMeasureOp α n μ hμ) a‖
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hB_eq]
  calc μ.real (ball a r)
      = Real.exp (r ^ 2 / α) * (Real.exp (-r ^ 2 / α) * μ.real (ball a r)) := by
          rw [← mul_assoc, ← Real.exp_add, show r ^ 2 / α + -r ^ 2 / α = 0 by ring, Real.exp_zero,
            one_mul]
    _ ≤ Real.exp (r ^ 2 / α) * ∫ w, Real.exp (-‖w - a‖ ^ 2 / α) ∂μ :=
          mul_le_mul_of_nonneg_left hlow_ball (Real.exp_nonneg _)

/-- `ENNReal` integral formulation of Schatten necessity (`L584–597`, `1 ≤ p`):
`∫⁻ a, μ (ball a r) ^ p < ⊤` for every `r > 0`. -/
theorem lintegral_measure_ball_rpow_lt_top_of_memSchatten {α p r : ℝ} [hα : Fact (0 < α)]
    {n : ℕ} (hp : 1 ≤ p) (hr : 0 < r) {μ : Measure (EuclideanSpace ℂ (Fin n))}
    (hμ : IsCarlesonMeasure α 2 n μ) (hT : (toeplitzMeasureOp α n μ hμ).MemSchatten p) :
    ∫⁻ a : EuclideanSpace ℂ (Fin n), μ (ball a r) ^ p < ⊤ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have : IsFiniteMeasureOnCompacts μ := hμ.isFiniteMeasureOnCompacts hα.out two_pos
  have : IsLocallyFiniteMeasure μ := inferInstance
  have hm := memLp_measureReal_ball_of_memSchatten hp hr hμ hT
  have heq : (fun a : EuclideanSpace ℂ (Fin n) ↦ μ (ball a r) ^ p) =
      fun a ↦ ‖μ.real (ball a r)‖ₑ ^ (ENNReal.ofReal p).toReal := funext fun a ↦ by
    have hfin : μ (ball a r) ≠ ⊤ :=
      ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall a r).measure_lt_top).ne
    rw [ENNReal.toReal_ofReal hp0.le, ← ofReal_norm, Real.norm_of_nonneg measureReal_nonneg,
      ofReal_measureReal hfin]
  rw [heq]
  exact ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by simpa using hp0)
    ENNReal.ofReal_ne_top hm.aestronglyMeasurable).mp hm.eLpNorm_lt_top)

end SchattenNecessity

/-! ### 2. Radial Schatten Sufficiency (`L598–618`, `1 ≤ p`) -/

section RadialSufficiency

/-- Every locally finite Borel measure with `a ↦ μ.real (ball a r) ∈ L^p(dA)` (`1 ≤ p`, `r > 0`)
is a `2`-Carleson measure (`L598`). -/
theorem isCarlesonMeasure_of_memLp_ball {α p r : ℝ} (hα : 0 < α) (hp : 1 ≤ p) (hr : 0 < r)
    {n : ℕ} {μ : Measure (EuclideanSpace ℂ (Fin n))} [IsLocallyFiniteMeasure μ]
    (hm : MemLp (fun a : EuclideanSpace ℂ (Fin n) ↦ μ.real (ball a r)) (ENNReal.ofReal p) volume) :
    IsCarlesonMeasure α 2 n μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hint : Integrable (fun a : EuclideanSpace ℂ (Fin n) ↦ μ.real (ball a r) ^ p) volume := by
    have h := hm.integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at h
    exact h.congr (ae_of_all _ fun a ↦ by
      dsimp only; rw [Real.norm_of_nonneg measureReal_nonneg])
  have hvol_fin : (volume : Measure (EuclideanSpace ℂ (Fin n))) (ball 0 (r / 2)) ≠ ⊤ :=
    ((measure_mono ball_subset_closedBall).trans_lt
      (isCompact_closedBall 0 (r / 2)).measure_lt_top).ne
  have hvol_pos : 0 < (volume : Measure (EuclideanSpace ℂ (Fin n))).real (ball 0 (r / 2)) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (half_pos hr)).ne' hvol_fin
  let B : ℝ := ((volume.real (ball (0 : EuclideanSpace ℂ (Fin n)) (r / 2)))⁻¹ *
    ∫ a, μ.real (ball a r) ^ p) ^ (1 / p)
  refine (isCarlesonMeasure_iff_bddAbove_measureReal_ball hα (by norm_num) (half_pos hr)).mpr
    ⟨B, ?_⟩
  rintro _ ⟨w, rfl⟩
  have hvol_eq : (volume : Measure (EuclideanSpace ℂ (Fin n))) (ball w (r / 2)) =
      volume (ball (0 : EuclideanSpace ℂ (Fin n)) (r / 2)) := by
    have hpre : (fun z : EuclideanSpace ℂ (Fin n) ↦ w + z) ⁻¹' ball w (r / 2) = ball 0 (r / 2) := by
      ext z; simp [mem_ball]
    rw [← hpre, ((measurePreserving_add_left volume w).measure_preimage_emb
      (MeasurableEquiv.addLeft w).measurableEmbedding (ball w (r / 2))).symm]
  have hvol_w : volume.real (ball w (r / 2)) =
      volume.real (ball (0 : EuclideanSpace ℂ (Fin n)) (r / 2)) := by
    rw [measureReal_def, measureReal_def, hvol_eq]
  have hvol_w_fin : (volume : Measure (EuclideanSpace ℂ (Fin n))) (ball w (r / 2)) ≠ ⊤ := by
    rw [hvol_eq]; exact hvol_fin
  have hpow_le : μ.real (ball w (r / 2)) ^ p ≤
      (volume.real (ball (0 : EuclideanSpace ℂ (Fin n)) (r / 2)))⁻¹ *
        ∫ a, μ.real (ball a r) ^ p := by
    have hsub : ∀ z ∈ ball w (r / 2), μ.real (ball w (r / 2)) ^ p ≤ μ.real (ball z r) ^ p := by
      intro z hz
      have hball_sub : ball w (r / 2) ⊆ ball z r := fun x hx ↦ by
        rw [mem_ball] at hx hz ⊢
        calc dist x z ≤ dist x w + dist z w := dist_triangle_right x z w
          _ < r / 2 + r / 2 := add_lt_add hx hz
          _ = r := add_halves r
      have hfin_z : μ (ball z r) ≠ ⊤ :=
        ((measure_mono ball_subset_closedBall).trans_lt
          (isCompact_closedBall z r).measure_lt_top).ne
      exact Real.rpow_le_rpow measureReal_nonneg (measureReal_mono hball_sub hfin_z) hp0.le
    have hset_le : volume.real (ball w (r / 2)) * μ.real (ball w (r / 2)) ^ p ≤
        ∫ z in ball w (r / 2), μ.real (ball z r) ^ p := by
      rw [← smul_eq_mul, ← setIntegral_const]
      exact setIntegral_mono_on (integrableOn_const hvol_w_fin) hint.integrableOn
        measurableSet_ball hsub
    have htot_le : volume.real (ball (0 : EuclideanSpace ℂ (Fin n)) (r / 2)) *
        μ.real (ball w (r / 2)) ^ p ≤ ∫ a, μ.real (ball a r) ^ p := by
      rw [← hvol_w]
      exact hset_le.trans (setIntegral_le_integral hint
        (ae_of_all _ fun a ↦ Real.rpow_nonneg measureReal_nonneg p))
    exact (le_inv_mul_iff₀ hvol_pos).mpr htot_le
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg measureReal_nonneg p) hpow_le
    (one_div_nonneg.mpr hp0.le)
  rwa [← Real.rpow_mul measureReal_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one] at hrpow

theorem isLocallyFiniteMeasure_of_lintegral_ball_rpow_lt_top {p r : ℝ} (hp : 0 < p) (hr : 0 < r)
    {n : ℕ} {μ : Measure (EuclideanSpace ℂ (Fin n))}
    (hfin : ∫⁻ a : EuclideanSpace ℂ (Fin n), μ (ball a r) ^ p < ⊤) :
    IsLocallyFiniteMeasure μ := by
  refine ⟨fun x ↦ ⟨ball x (r / 2), ball_mem_nhds x (half_pos hr), ?_⟩⟩
  by_contra htop
  rw [not_lt_top_iff] at htop
  have hle : ∀ z ∈ ball x (r / 2), μ (ball z r) = ⊤ := fun z hz ↦ by
    have hsub : ball x (r / 2) ⊆ ball z r := fun w hw ↦ by
      rw [mem_ball] at hw hz ⊢
      calc dist w z ≤ dist w x + dist z x := dist_triangle_right w z x
        _ < r / 2 + r / 2 := add_lt_add hw hz
        _ = r := add_halves r
    exact top_unique (htop ▸ measure_mono hsub)
  have hpos_vol : volume (ball x (r / 2)) ≠ 0 :=
    (Metric.measure_ball_pos volume x (half_pos hr)).ne'
  have hint_top : ∫⁻ a, μ (ball a r) ^ p = ⊤ := by
    refine top_unique ?_
    calc (⊤ : ℝ≥0∞)
        = ∫⁻ _ in ball x (r / 2), (⊤ : ℝ≥0∞) := by
            rw [setLIntegral_const, ENNReal.top_mul hpos_vol]
      _ ≤ ∫⁻ a in ball x (r / 2), μ (ball a r) ^ p :=
            setLIntegral_mono' measurableSet_ball fun z hz ↦ by
              rw [hle z hz, ENNReal.top_rpow_of_pos hp]
      _ ≤ ∫⁻ a, μ (ball a r) ^ p := setLIntegral_le_lintegral _ _
  exact hfin.ne hint_top

theorem isCarlesonMeasure_of_lintegral_ball_rpow_lt_top {α p r : ℝ} (hα : 0 < α) (hp : 1 ≤ p)
    (hr : 0 < r) {n : ℕ} {μ : Measure (EuclideanSpace ℂ (Fin n))}
    (hfin : ∫⁻ a : EuclideanSpace ℂ (Fin n), μ (ball a r) ^ p < ⊤) :
    IsCarlesonMeasure α 2 n μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have : IsLocallyFiniteMeasure μ :=
    isLocallyFiniteMeasure_of_lintegral_ball_rpow_lt_top hp0 hr hfin
  refine isCarlesonMeasure_of_memLp_ball hα hp hr ?_
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by simpa using hp0)
    ENNReal.ofReal_ne_top (measurable_measureReal_ball r μ).aestronglyMeasurable]
  have heq : (fun a : EuclideanSpace ℂ (Fin n) ↦ ‖μ.real (ball a r)‖ₑ ^ (ENNReal.ofReal p).toReal) =
      fun a ↦ μ (ball a r) ^ p := funext fun a ↦ by
    have hball_fin : μ (ball a r) ≠ ⊤ :=
      ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall a r).measure_lt_top).ne
    rw [ENNReal.toReal_ofReal hp0.le, ← ofReal_norm, Real.norm_of_nonneg measureReal_nonneg,
      ofReal_measureReal hball_fin]
  rwa [heq]

/-- Vanishing of the off-diagonal block `T_{M,μ} P_N = 0` for radial `2`-Carleson measures
(`L606–618`). -/
theorem toeplitzHoloBlock_comp_antiHoloProj_eq_zero_of_isOrthogonalInvariantMeasure
    {α : ℝ} [Fact (0 < α)] {n : ℕ} {μ : Measure (EuclideanSpace ℂ (Fin n))}
    (hμ : IsCarlesonMeasure α 2 n μ) (hμ_orth : IsOrthogonalInvariantMeasure μ) :
    toeplitzHoloBlock α n μ hμ ∘L antiHoloProj α n = 0 := by
  ext f z
  rw [ContinuousLinearMap.comp_apply, toeplitzHoloBlock_apply, zero_apply,
    PluriharmonicFock.zero_apply]
  let u : EuclideanSpace ℂ (Fin n) → ℂ := fun w ↦
    antiHoloProj α n f w * Complex.exp (⟪w, z⟫_ℂ / (α : ℂ))
  have hu_eq_conj : u = fun w ↦ conj (antiHoloPart f w * Complex.exp (⟪z, w⟫_ℂ / (α : ℂ))) := by
    ext w
    simp only [u, antiHoloProj_apply_eq, antiHoloToPH_apply, map_mul, ← Complex.exp_conj,
      map_div₀, Complex.conj_ofReal, inner_conj_symm]
  have hanti_exp :
      Differentiable ℂ fun w ↦ antiHoloPart f w * Complex.exp (⟪z, w⟫_ℂ / (α : ℂ)) := by
    have hlin : Differentiable ℂ fun w : EuclideanSpace ℂ (Fin n) ↦ ⟪z, w⟫_ℂ :=
      (innerSL ℂ z).differentiable
    simp_rw [div_eq_mul_inv]
    exact (antiHoloPart f).differentiable.mul (hlin.mul_const (α : ℂ)⁻¹).cexp
  have hu_harm : HarmonicOnNhd u univ := by
    rw [hu_eq_conj]
    exact (isPluriharmonic_conj_of_differentiable hanti_exp).harmonicOnNhd
  have hu_zero : u 0 = 0 := by simp [u, antiHoloProj_apply_eq]
  have hw_int : Integrable (fun w : EuclideanSpace ℂ (Fin n) ↦ Real.exp (-‖w‖ ^ 2 / α)) μ :=
    hμ.isAdmissibleToeplitzMeasure.integrable_exp
  have hprod_int : Integrable
      (fun w : EuclideanSpace ℂ (Fin n) ↦ Real.exp (-‖w‖ ^ 2 / α) • u w) μ := by
    have hc := integrable_conj_mul_exp_of_isCarleson hμ
      (holoToPH α n (fockKernel α n z)) (antiHoloProj α n f)
    refine hc.congr (ae_of_all _ fun w ↦ ?_)
    dsimp only
    rw [holoToPH_apply, fockKernel_apply, ← Complex.exp_conj, map_div₀, Complex.conj_ofReal,
      inner_conj_symm, Complex.real_smul]
    dsimp [u]
    ring
  have hrad := hu_harm.integral_radial_smul_eq_of_isOrthogonalInvariantMeasure hμ_orth
    (w := fun r : ℝ ↦ Real.exp (-r ^ 2 / α)) (fun _ _ ↦ Real.exp_nonneg _) (by fun_prop)
    hw_int hprod_int
  rw [hu_zero, smul_zero] at hrad
  refine (integral_congr_ae (ae_of_all _ fun w ↦ ?_)).trans hrad
  dsimp only [u]
  rw [Complex.real_smul]
  ring

private def coordPhaseEquiv (n : ℕ) (k : Fin n) (u : ℂ) (hu : ‖u‖ = 1) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) where
  toFun z := WithLp.toLp 2 fun j ↦ if j = k then u * z j else z j
  invFun z := WithLp.toLp 2 fun j ↦ if j = k then u⁻¹ * z j else z j
  map_add' x y := by
    ext j; dsimp only; simp only [PiLp.add_apply]; split_ifs <;> simp [mul_add]
  map_smul' r x := by
    ext j; dsimp only; simp only [PiLp.smul_apply, Complex.real_smul, RingHom.id_apply]
    split_ifs <;> ring
  left_inv z := by
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)
    ext j; dsimp only; split_ifs with h <;> simp [hu0]
  right_inv z := by
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)
    ext j; dsimp only; split_ifs with h <;> simp [hu0]
  norm_map' z := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ‖if j = k then u * z j else z j‖ ^ 2 = ‖z j‖ ^ 2
    split_ifs with h
    · rw [norm_mul, hu, one_mul]
    · rfl

private lemma fockMonomialBasis_coordPhase {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (β : Fin n → ℕ) (k : Fin n) (u : ℂ) (hu : ‖u‖ = 1) (w : EuclideanSpace ℂ (Fin n)) :
    fockMonomialBasis α n β (coordPhaseEquiv n k u hu w) = u ^ β k * fockMonomialBasis α n β w := by
  simp only [fockMonomialBasis_apply]
  have hprod : (∏ j : Fin n, (coordPhaseEquiv n k u hu w j) ^ β j) =
      u ^ β k * ∏ j : Fin n, w j ^ β j := by
    have hsplit : ∀ f : Fin n → ℂ, (∏ j : Fin n, f j) =
        f k * ∏ j ∈ Finset.univ.erase k, f j := fun f ↦
      (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ k)).symm
    rw [hsplit (fun j ↦ (coordPhaseEquiv n k u hu w j) ^ β j), hsplit (fun j ↦ w j ^ β j)]
    have hk_eq : (coordPhaseEquiv n k u hu w k) ^ β k = u ^ β k * w k ^ β k := by
      simp [coordPhaseEquiv, mul_pow]
    have hrest : (∏ j ∈ Finset.univ.erase k, (coordPhaseEquiv n k u hu w j) ^ β j) =
        ∏ j ∈ Finset.univ.erase k, w j ^ β j := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ k := Finset.ne_of_mem_erase hj
      simp [coordPhaseEquiv, hne]
    rw [hk_eq, hrest]; ring
  rw [hprod]; ring

/-- Radial holomorphic Schatten sufficiency (`L598–618`, `1 ≤ p`): if `μ` is orthogonal-invariant
and `2`-Carleson with `a ↦ μ.real (ball a r) ∈ L^p(dA)` for some `r > 0`, then
`holoToeplitzMeasureOp α n μ hμ ∈ S_p`. -/
theorem memSchatten_holoToeplitzMeasureOp_of_isOrthogonalInvariantMeasure
    {α p r : ℝ} [hα : Fact (0 < α)] {n : ℕ} (hp : 1 ≤ p) (hr : 0 < r)
    {μ : Measure (EuclideanSpace ℂ (Fin n))} (hμ : IsCarlesonMeasure α 2 n μ)
    (hμ_orth : IsOrthogonalInvariantMeasure μ)
    (hm : MemLp (fun a : EuclideanSpace ℂ (Fin n) ↦ μ.real (ball a r)) (ENNReal.ofReal p) volume) :
    (holoToeplitzMeasureOp α n μ hμ).MemSchatten p := by
  have hαpos : 0 < α := hα.out
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have : IsFiniteMeasureOnCompacts μ := hμ.isFiniteMeasureOnCompacts hαpos two_pos
  have : IsLocallyFiniteMeasure μ := inferInstance
  let S := holoToeplitzMeasureOp α n μ hμ
  let b := fockMonomialBasis α n
  have horth_inner : ∀ {β γ : Fin n → ℕ}, β ≠ γ → ⟪b β, S (b γ)⟫_ℂ = 0 := by
    intro β γ hne
    obtain ⟨k, hk⟩ : ∃ k : Fin n, β k ≠ γ k := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    let θ : ℝ := Real.pi / ((β k : ℝ) - (γ k : ℝ))
    let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    let U := coordPhaseEquiv n k u hu_norm
    have hU_mp : MeasurePreserving U μ μ := hμ_orth.measurePreserving U
    have hphase : conj (u ^ β k) * u ^ γ k = -1 := by
      have hsub_ne : (β k : ℝ) - (γ k : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hk)
      have hconj : conj u = Complex.exp (-((θ : ℂ) * Complex.I)) := by
        dsimp [u]; rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring_nf
      rw [map_pow, hconj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      have harg : (β k : ℂ) * -((θ : ℂ) * Complex.I) + (γ k : ℂ) * ((θ : ℂ) * Complex.I) =
          -(Real.pi * Complex.I) := by
        have hdiff_c : ((β k : ℂ) - (γ k : ℂ)) = (((β k : ℝ) - (γ k : ℝ) : ℝ) : ℂ) := by
          push_cast; rfl
        calc (β k : ℂ) * -((θ : ℂ) * Complex.I) + (γ k : ℂ) * ((θ : ℂ) * Complex.I)
            = -(((β k : ℂ) - (γ k : ℂ)) * (θ : ℂ)) * Complex.I := by ring
          _ = -((((((β k : ℝ) - (γ k : ℝ)) * θ : ℝ) : ℂ))) * Complex.I := by
              rw [hdiff_c, ← Complex.ofReal_mul]
          _ = -(Real.pi * Complex.I) := by
              dsimp [θ]; rw [mul_div_cancel₀ _ hsub_ne]; ring
      rw [harg, Complex.exp_neg_pi_mul_I]
    have hint_eq : ⟪b β, S (b γ)⟫_ℂ = -⟪b β, S (b γ)⟫_ℂ := by
      let f_int : EuclideanSpace ℂ (Fin n) → ℂ := fun w ↦
        conj (b β w) * b γ w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ)
      have hf_cont : Continuous f_int :=
        (((Complex.continuous_conj.comp (b β).continuous).mul (b γ).continuous).mul
          (Complex.continuous_ofReal.comp (by fun_prop)))
      nth_rw 1 [inner_holoToeplitzMeasureOp]
      calc ∫ w, f_int w ∂μ
          = ∫ w, f_int w ∂(μ.map U) := by rw [hU_mp.map_eq]
        _ = ∫ w, f_int (U w) ∂μ :=
            integral_map U.continuous.measurable.aemeasurable hf_cont.aestronglyMeasurable
        _ = ∫ w, (-1 : ℂ) * f_int w ∂μ := by
            refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
            dsimp only [f_int, U]
            rw [fockMonomialBasis_coordPhase β k u hu_norm w,
              fockMonomialBasis_coordPhase γ k u hu_norm w, U.norm_map, map_mul]
            calc conj (u ^ β k) * conj (b β w) * (u ^ γ k * b γ w) *
                  ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ)
                = (conj (u ^ β k) * u ^ γ k) * f_int w := by dsimp [f_int]; ring
              _ = (-1 : ℂ) * f_int w := by rw [hphase]
        _ = -⟪b β, S (b γ)⟫_ℂ := by
            dsimp only [f_int]
            rw [integral_const_mul, neg_one_mul, ← inner_holoToeplitzMeasureOp μ hμ (b β) (b γ)]
    rw [eq_neg_iff_add_eq_zero, ← two_smul ℂ] at hint_eq
    exact (smul_eq_zero.mp hint_eq).resolve_left two_ne_zero
  let eig : (Fin n → ℕ) → ℝ := fun β ↦ ∫ w, ‖b β w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) ∂μ
  have heig_nn : ∀ β, 0 ≤ eig β := fun β ↦ integral_nonneg fun _ ↦ by positivity
  have hS_diag : ∀ γ : Fin n → ℕ, S (b γ) = (eig γ : ℂ) • b γ := fun γ ↦ by
    have hcoeff : ∀ β : Fin n → ℕ, ⟪b β, S (b γ)⟫_ℂ =
        if β = γ then (eig γ : ℂ) else 0 := fun β ↦ by
      split_ifs with hβγ
      · subst hβγ
        rw [inner_holoToeplitzMeasureOp, ← integral_complex_ofReal]
        exact integral_congr_ae (ae_of_all _ fun w ↦ by
          dsimp only; rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul])
      · exact horth_inner hβγ
    have hsum : HasSum (fun β ↦ ⟪b β, S (b γ)⟫_ℂ • b β) (S (b γ)) := by
      simpa only [b.repr_apply_apply] using b.hasSum_repr (S (b γ))
    have hsum_single : HasSum (fun β ↦ ⟪b β, S (b γ)⟫_ℂ • b β) ((eig γ : ℂ) • b γ) := by
      rw [show (fun β ↦ ⟪b β, S (b γ)⟫_ℂ • b β) =
          fun β ↦ if β = γ then (eig γ : ℂ) • b γ else 0 from funext fun β ↦ by
        rw [hcoeff β]; split_ifs with h <;> simp [h]]
      exact hasSum_ite_eq γ _
    exact hsum.unique hsum_single
  have hS_orth : Pairwise fun β γ ↦ ⟪S (b β), S (b γ)⟫_ℂ = 0 := fun β γ hne ↦ by
    dsimp only
    rw [hS_diag β, hS_diag γ, inner_smul_left, inner_smul_right, b.orthonormal.2 hne, mul_zero,
      mul_zero]
  have hS_norm : ∀ β, ‖S (b β)‖ = eig β := fun β ↦ by
    rw [hS_diag β, norm_smul, b.orthonormal.1 β, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (heig_nn β)]
  let C_pe : ℝ := pointEvalEntireConst n 2 α r / r ^ (2 * n)
  let cα : ℝ := (α * Real.pi) ^ n
  have hC_pe_pos : 0 < C_pe := div_pos (pointEvalEntireConst_pos n 2 α r) (pow_pos hr _)
  have hcα_pos : 0 < cα := pow_pos (mul_pos hαpos Real.pi_pos) n
  let C_tot : ℝ := (C_pe * cα) ^ p * cα⁻¹
  let K : (Fin n → ℕ) → EuclideanSpace ℂ (Fin n) → ℝ := fun β w ↦
    ‖b β w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α)
  have hK_cont : ∀ β, Continuous (K β) := fun β ↦
    (((b β).continuous.norm).pow 2).mul (by fun_prop)
  have hK_nn : ∀ β w, 0 ≤ K β w := fun β w ↦ by dsimp [K]; positivity
  have heig_rpow_le : ∀ β : Fin n → ℕ, ENNReal.ofReal (eig β ^ p) ≤ ENNReal.ofReal C_tot *
      ∫⁻ z, ENNReal.ofReal (μ.real (ball z r) ^ p * K β z) := fun β ↦ by
    let ν : Measure (EuclideanSpace ℂ (Fin n)) :=
      (gaussianMeasure α 2 n).withDensity fun z ↦ ENNReal.ofReal (‖b β z‖ ^ 2)
    have hb_cont : Continuous fun z ↦ ‖b β z‖ ^ 2 := ((b β).continuous.norm).pow 2
    have hb_meas : Measurable fun z ↦ ENNReal.ofReal (‖b β z‖ ^ 2) :=
      hb_cont.measurable.ennreal_ofReal
    have hν_eq_vol : ∀ {F : EuclideanSpace ℂ (Fin n) → ℝ≥0∞}, Measurable F →
        ∫⁻ z, F z ∂ν = ENNReal.ofReal cα⁻¹ *
          ∫⁻ z, F z * ENNReal.ofReal (K β z) := fun {F} hF ↦ by
      rw [lintegral_withDensity_eq_lintegral_mul _ hb_meas hF, gaussianMeasure_def,
        lintegral_withDensity_eq_lintegral_mul₀ (measurable_gaussianDensity α 2 n).aemeasurable
          (hb_meas.mul hF).aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun z ↦ ?_
      have hgd : gaussianDensity α 2 n z =
          ENNReal.ofReal (cα⁻¹ * Real.exp (-‖z‖ ^ 2 / α)) := by
        rw [← ENNReal.ofReal_toReal (gaussianDensity_lt_top α 2 n z).ne,
          toReal_gaussianDensity_two hαpos.le]
        dsimp [cα]; rw [one_div, inv_pow, mul_comm α Real.pi]
      simp only [Pi.mul_apply, hgd]
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hcα_pos.le)]
      calc (ENNReal.ofReal cα⁻¹ * ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / α))) *
            (ENNReal.ofReal (‖b β z‖ ^ 2) * F z)
          = ENNReal.ofReal cα⁻¹ * (F z * (ENNReal.ofReal (‖b β z‖ ^ 2) *
              ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / α)))) := by ac_rfl
        _ = ENNReal.ofReal cα⁻¹ * (F z * ENNReal.ofReal (K β z)) := by
            rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    have hb_int : Integrable (fun z ↦ ‖b β z‖ ^ 2) (gaussianMeasure α 2 n) := by
      have hm_b : MemLp (b β : EuclideanSpace ℂ (Fin n) → ℂ) 2 (gaussianMeasure α 2 n) :=
        (b β).memLp
      simpa [Real.rpow_two] using hm_b.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have hν_prob : IsProbabilityMeasure ν := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hb_int (ae_of_all _ fun _ ↦ sq_nonneg _),
        ← (b β).norm_sq_eq_integral, b.orthonormal.1 β, one_pow, ENNReal.ofReal_one]⟩
    have hK_μint : Integrable (K β) μ := by
      have hm_b : MemLp (holoToPH α n (b β) : EuclideanSpace ℂ (Fin n) → ℂ)
          (ENNReal.ofReal 2) (gaussianMeasure α 2 n) := by
        simpa using (holoToPH α n (b β)).memLp
      exact (integrable_weighted_rpow_of_isCarlesonMeasure two_pos hμ
        (holoToPH α n (b β)).isPluriharmonic hm_b).congr (ae_of_all _ fun w ↦ by
          dsimp only [K]; rw [holoToPH_apply, Real.rpow_two, mul_pow, ← Real.exp_nat_mul]
          congr 2; ring)
    have heig_pt : ∀ w : EuclideanSpace ℂ (Fin n),
        K β w ≤ C_pe * ∫ z in ball w r, K β z := fun w ↦ by
      have hpe := pointEval_entire_ball_le two_pos hαpos hr hr le_rfl w (b β).differentiable
      have hl : (‖b β w‖ * Real.exp (-‖w‖ ^ 2 / (2 * α))) ^ (2 : ℝ) = K β w := by
        dsimp [K]; rw [Real.rpow_two, mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      have hr_int : (fun z : EuclideanSpace ℂ (Fin n) ↦
          ‖b β z‖ ^ (2 : ℝ) * Real.exp (-(2 : ℝ) * ‖z‖ ^ 2 / (2 * α))) = K β := funext fun z ↦ by
        dsimp [K]; rw [Real.rpow_two]; congr 2; ring
      rwa [hl, hr_int] at hpe
    have heig_enn : ENNReal.ofReal (eig β) ≤
        ENNReal.ofReal (C_pe * cα) * ∫⁻ z, ENNReal.ofReal (μ.real (ball z r)) ∂ν := by
      let S_prod : Set (EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n)) :=
        {q | dist q.2 q.1 < r}
      have hS_prod : MeasurableSet S_prod :=
        (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
      let F_prod : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) → ℝ≥0∞ :=
        S_prod.indicator fun q ↦ ENNReal.ofReal (K β q.2)
      have hF_meas : Measurable F_prod :=
        ((hK_cont β).comp continuous_snd).measurable.ennreal_ofReal.indicator hS_prod
      have hrow : ∀ w : EuclideanSpace ℂ (Fin n),
          ENNReal.ofReal (K β w) ≤ ENNReal.ofReal C_pe * ∫⁻ z, F_prod (w, z) := fun w ↦ by
        have hK_int_ball : IntegrableOn (K β) (ball w r) volume :=
          ((hK_cont β).continuousOn.integrableOn_compact
            (isCompact_closedBall w r)).mono_set ball_subset_closedBall
        have h1 := ENNReal.ofReal_le_ofReal (heig_pt w)
        rw [ENNReal.ofReal_mul hC_pe_pos.le,
          ofReal_integral_eq_lintegral_ofReal hK_int_ball
            (ae_of_all _ fun z ↦ hK_nn β z),
          ← lintegral_indicator measurableSet_ball] at h1
        exact h1.trans_eq (by congr 1)
      calc ENNReal.ofReal (eig β)
          = ∫⁻ w, ENNReal.ofReal (K β w) ∂μ :=
            ofReal_integral_eq_lintegral_ofReal hK_μint (ae_of_all _ (hK_nn β))
        _ ≤ ∫⁻ w, ENNReal.ofReal C_pe * (∫⁻ z, F_prod (w, z)) ∂μ :=
            lintegral_mono hrow
        _ = ENNReal.ofReal C_pe * ∫⁻ w, (∫⁻ z, F_prod (w, z)) ∂μ :=
            lintegral_const_mul _ (Measurable.lintegral_prod_right' hF_meas)
        _ = ENNReal.ofReal C_pe * ∫⁻ z, (∫⁻ w, F_prod (w, z) ∂μ) := by
            rw [lintegral_lintegral_swap (f := fun w z ↦ F_prod (w, z)) hF_meas.aemeasurable]
        _ = ENNReal.ofReal C_pe * ∫⁻ z, ENNReal.ofReal (μ.real (ball z r)) *
              ENNReal.ofReal (K β z) := by
            congr 1; refine lintegral_congr fun z ↦ ?_
            have hcol : (fun w ↦ F_prod (w, z)) =
                fun w ↦ ENNReal.ofReal (K β z) *
                  (ball z r).indicator (fun _ ↦ (1 : ℝ≥0∞)) w := funext fun w ↦ by
              dsimp only [F_prod]
              by_cases hwz : dist w z < r
              · have hwz' : dist z w < r := by rwa [dist_comm]
                simp [S_prod, mem_ball, hwz, hwz']
              · have hwz' : ¬ dist z w < r := by rwa [dist_comm]
                simp [S_prod, mem_ball, hwz, hwz']
            have hfin_ball : μ (ball z r) ≠ ⊤ :=
              ((measure_mono ball_subset_closedBall).trans_lt
                (isCompact_closedBall z r).measure_lt_top).ne
            rw [hcol, lintegral_const_mul _ (measurable_const.indicator measurableSet_ball),
              lintegral_indicator measurableSet_ball, lintegral_one, Measure.restrict_apply_univ,
              ← ofReal_measureReal hfin_ball, mul_comm]
        _ = ENNReal.ofReal (C_pe * cα) * ∫⁻ z, ENNReal.ofReal (μ.real (ball z r)) ∂ν := by
            rw [hν_eq_vol (measurable_measureReal_ball r μ).ennreal_ofReal, ← mul_assoc,
              ← ENNReal.ofReal_mul (mul_nonneg hC_pe_pos.le hcα_pos.le),
              show C_pe * cα * cα⁻¹ = C_pe by field_simp [hcα_pos.ne']]
    let M_pt : ℝ := cα⁻¹ * pointEvalEntireGlobalConst n 2 α
    have hK_le_pt : ∀ z, K β z ≤ pointEvalEntireGlobalConst n 2 α := fun z ↦ by
      have hpe := pointEval_entire_global_rpow_le two_pos hαpos z (b β).differentiable
        (by simpa using (b β).memLp)
      have heLp : (eLpNorm (b β : EuclideanSpace ℂ (Fin n) → ℂ) (ENNReal.ofReal 2)
          (gaussianMeasure α 2 n)).toReal = 1 := by
        rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num,
          eLpNorm_congr_ae (b β).coeFn_ae_eq.symm, ← Lp.norm_def, (b β).norm_toLp,
          b.orthonormal.1 β]
      have hl : (‖b β z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ (2 : ℝ) = K β z := by
        dsimp [K]; rw [Real.rpow_two, mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      rwa [hl, heLp, Real.one_rpow, mul_one] at hpe
    have hν_le : ν ≤ ENNReal.ofReal M_pt • volume := Measure.le_iff.mpr fun s hs ↦ by
      calc ν s = ∫⁻ z, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂ν := by
            rw [lintegral_indicator hs, lintegral_one, Measure.restrict_apply_univ]
        _ = ENNReal.ofReal cα⁻¹ *
              ∫⁻ z, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) z * ENNReal.ofReal (K β z) :=
            hν_eq_vol (measurable_const.indicator hs)
        _ ≤ ENNReal.ofReal cα⁻¹ *
              ∫⁻ z, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) z *
                ENNReal.ofReal (pointEvalEntireGlobalConst n 2 α) := by
            gcongr with z; exact hK_le_pt z
        _ = ENNReal.ofReal M_pt * volume s := by
            rw [lintegral_mul_const _ (measurable_const.indicator hs),
              lintegral_indicator hs, lintegral_one, Measure.restrict_apply_univ,
              mul_comm (volume s), ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hcα_pos.le)]
        _ = (ENNReal.ofReal M_pt • volume) s := by simp [smul_eq_mul]
    have hm_ν : MemLp (fun a : EuclideanSpace ℂ (Fin n) ↦ μ.real (ball a r))
        (ENNReal.ofReal p) ν :=
      (hm.smul_measure ENNReal.ofReal_ne_top).mono_measure hν_le
    have hf_int_ν : Integrable (fun z : EuclideanSpace ℂ (Fin n) ↦ μ.real (ball z r)) ν :=
      hm_ν.integrable (by simpa using hp)
    have hfp_int_ν : Integrable
        (fun z : EuclideanSpace ℂ (Fin n) ↦ μ.real (ball z r) ^ p) ν := by
      have h := hm_ν.integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hp0.le] at h
      exact h.congr (ae_of_all _ fun z ↦ by
        dsimp only; rw [Real.norm_of_nonneg measureReal_nonneg])
    have heig_real : eig β ≤ (C_pe * cα) * ∫ z, μ.real (ball z r) ∂ν := by
      rw [← ofReal_integral_eq_lintegral_ofReal hf_int_ν (ae_of_all _ fun _ ↦ measureReal_nonneg),
        ← ENNReal.ofReal_mul (mul_nonneg hC_pe_pos.le hcα_pos.le)] at heig_enn
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC_pe_pos.le hcα_pos.le)
        (integral_nonneg fun _ ↦ measureReal_nonneg))).mp heig_enn
    have hjensen : (∫ z, μ.real (ball z r) ∂ν) ^ p ≤ ∫ z, μ.real (ball z r) ^ p ∂ν :=
      (convexOn_rpow hp).map_integral_le (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp0.le)
        isClosed_Ici (ae_of_all _ fun _ ↦ measureReal_nonneg) hf_int_ν hfp_int_ν
    have hp_real : eig β ^ p ≤ (C_pe * cα) ^ p * ∫ z, μ.real (ball z r) ^ p ∂ν := by
      calc eig β ^ p ≤ ((C_pe * cα) * ∫ z, μ.real (ball z r) ∂ν) ^ p :=
            Real.rpow_le_rpow (heig_nn β) heig_real hp0.le
        _ = (C_pe * cα) ^ p * (∫ z, μ.real (ball z r) ∂ν) ^ p :=
            Real.mul_rpow (mul_nonneg hC_pe_pos.le hcα_pos.le)
              (integral_nonneg fun _ ↦ measureReal_nonneg)
        _ ≤ (C_pe * cα) ^ p * ∫ z, μ.real (ball z r) ^ p ∂ν :=
            mul_le_mul_of_nonneg_left hjensen (by positivity)
    have hfp_meas : Measurable fun z : EuclideanSpace ℂ (Fin n) ↦
        ENNReal.ofReal (μ.real (ball z r) ^ p) :=
      ((measurable_measureReal_ball r μ).pow_const p).ennreal_ofReal
    calc ENNReal.ofReal (eig β ^ p)
        ≤ ENNReal.ofReal ((C_pe * cα) ^ p * ∫ z, μ.real (ball z r) ^ p ∂ν) :=
          ENNReal.ofReal_le_ofReal hp_real
      _ = ENNReal.ofReal ((C_pe * cα) ^ p) *
            ∫⁻ z, ENNReal.ofReal (μ.real (ball z r) ^ p) ∂ν := by
          rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hfp_int_ν
            (ae_of_all _ fun _ ↦ Real.rpow_nonneg measureReal_nonneg p)]
      _ = ENNReal.ofReal C_tot *
            ∫⁻ z, ENNReal.ofReal (μ.real (ball z r) ^ p * K β z) := by
          rw [hν_eq_vol hfp_meas, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          refine lintegral_congr fun z ↦ ?_
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg measureReal_nonneg p)]
  have hparseval : ∀ z : EuclideanSpace ℂ (Fin n),
      (∑' β : Fin n → ℕ, ENNReal.ofReal (K β z)) = 1 := fun z ↦ by
    have hsum_c : HasSum (fun β : Fin n → ℕ ↦
        ⟪fockKernel α n z, b β⟫_ℂ * ⟪b β, fockKernel α n z⟫_ℂ)
        ⟪fockKernel α n z, fockKernel α n z⟫_ℂ :=
      b.hasSum_inner_mul_inner (fockKernel α n z) (fockKernel α n z)
    have hsum_r : HasSum (fun β : Fin n → ℕ ↦ ‖b β z‖ ^ 2) (Real.exp (‖z‖ ^ 2 / α)) := by
      have hre := hsum_c.mapL Complex.reCLM
      have hlhs : (fun β : Fin n → ℕ ↦ Complex.reCLM
          (⟪fockKernel α n z, b β⟫_ℂ * ⟪b β, fockKernel α n z⟫_ℂ)) =
          fun β ↦ ‖b β z‖ ^ 2 := funext fun β ↦ by
        rw [← inner_conj_symm (b β) (fockKernel α n z), inner_fockKernel_left,
          Complex.reCLM_apply, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hrhs : Complex.reCLM ⟪fockKernel α n z, fockKernel α n z⟫_ℂ =
          Real.exp (‖z‖ ^ 2 / α) := by
        rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
        norm_cast; exact norm_fockKernel_sq z
      rwa [hlhs, hrhs] at hre
    have htsum_b : (∑' β : Fin n → ℕ, ENNReal.ofReal (‖b β z‖ ^ 2)) =
        ENNReal.ofReal (Real.exp (‖z‖ ^ 2 / α)) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_r.summable, hsum_r.tsum_eq]
    calc ∑' β : Fin n → ℕ, ENNReal.ofReal (K β z)
        = ∑' β : Fin n → ℕ, ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / α)) *
            ENNReal.ofReal (‖b β z‖ ^ 2) := tsum_congr fun β ↦ by
          dsimp [K]; rw [mul_comm, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      _ = ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / α)) *
            ∑' β : Fin n → ℕ, ENNReal.ofReal (‖b β z‖ ^ 2) := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / α)) * ENNReal.ofReal (Real.exp (‖z‖ ^ 2 / α)) := by
          rw [htsum_b]
      _ = 1 := by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
            show -‖z‖ ^ 2 / α + ‖z‖ ^ 2 / α = 0 by ring, Real.exp_zero, ENNReal.ofReal_one]
  have htsum_le : ∑' β : Fin n → ℕ, ENNReal.ofReal (eig β ^ p) ≤
      ENNReal.ofReal C_tot * ∫⁻ z, ENNReal.ofReal (μ.real (ball z r) ^ p) := by
    calc ∑' β : Fin n → ℕ, ENNReal.ofReal (eig β ^ p)
        ≤ ∑' β : Fin n → ℕ, ENNReal.ofReal C_tot *
            ∫⁻ z, ENNReal.ofReal (μ.real (ball z r) ^ p * K β z) :=
          tsum_le_tsum heig_rpow_le
      _ = ENNReal.ofReal C_tot *
            ∑' β : Fin n → ℕ, ∫⁻ z, ENNReal.ofReal (μ.real (ball z r) ^ p * K β z) :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal C_tot *
            ∫⁻ z, ∑' β : Fin n → ℕ, ENNReal.ofReal (μ.real (ball z r) ^ p * K β z) := by
          congr 1
          refine (lintegral_tsum fun β ↦ ?_).symm
          exact (((measurable_measureReal_ball r μ).pow_const p).mul
            (hK_cont β).measurable).ennreal_ofReal.aemeasurable
      _ = ENNReal.ofReal C_tot * ∫⁻ z, ENNReal.ofReal (μ.real (ball z r) ^ p) := by
          congr 1; refine lintegral_congr fun z ↦ ?_
          have hfac : (fun β : Fin n → ℕ ↦ ENNReal.ofReal (μ.real (ball z r) ^ p * K β z)) =
              fun β ↦ ENNReal.ofReal (μ.real (ball z r) ^ p) * ENNReal.ofReal (K β z) :=
            funext fun β ↦ ENNReal.ofReal_mul (Real.rpow_nonneg measureReal_nonneg p)
          rw [hfac, ENNReal.tsum_mul_left, hparseval z, mul_one]
  have hvol_int : Integrable (fun z : EuclideanSpace ℂ (Fin n) ↦ μ.real (ball z r) ^ p) volume := by
    have h := hm.integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at h
    exact h.congr (ae_of_all _ fun z ↦ by
      dsimp only; rw [Real.norm_of_nonneg measureReal_nonneg])
  have htsum_ne_top : (∑' β : Fin n → ℕ, ENNReal.ofReal (eig β ^ p)) ≠ ⊤ := by
    have hfin : ∫⁻ z, ENNReal.ofReal (μ.real (ball z r) ^ p) < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hvol_int
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg measureReal_nonneg p)]
      exact ENNReal.ofReal_lt_top
    exact (htsum_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)).ne
  have heig_summable : Summable fun β : Fin n → ℕ ↦ eig β ^ p := by
    have hnn : Summable fun β : Fin n → ℕ ↦ (eig β ^ p).toNNReal :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp htsum_ne_top
    exact (NNReal.summable_coe.mpr hnn).congr fun β ↦
      Real.coe_toNNReal _ (Real.rpow_nonneg (heig_nn β) p)
  have heig_tend : Tendsto eig cofinite (𝓝 0) := by
    have ht := ((Real.continuous_rpow_const (one_div_nonneg.mpr hp0.le)).tendsto 0).comp
      heig_summable.tendsto_cofinite_zero
    rw [Real.zero_rpow (one_div_pos.mpr hp0).ne'] at ht
    exact ht.congr fun β ↦ by
      dsimp only [Function.comp_apply]
      rw [← Real.rpow_mul (heig_nn β), mul_one_div_cancel hp0.ne', Real.rpow_one]
  rw [ContinuousLinearMap.memSchatten_iff_tsum_ne_top]
  refine ⟨hp0, ?_⟩
  have hsv : (fun m : ℕ ↦ (S.singularValue m : ℝ≥0∞) ^ p) =
      fun m ↦ ENNReal.ofReal (TauCeti.decreasingRearrangement eig m) ^ p := funext fun m ↦ by
    have h1 : (S.singularValue m : ℝ) = TauCeti.decreasingRearrangement eig m := by
      rw [b.singularValue_eq_decreasingRearrangement hS_orth m]
      simp_rw [hS_norm]
    rw [← ENNReal.ofReal_coe_nnreal, h1]
  rw [hsv, TauCeti.tsum_ofReal_decreasingRearrangement_rpow heig_nn heig_tend hp0]
  have heq_p : (fun β : Fin n → ℕ ↦ ENNReal.ofReal (eig β) ^ p) =
      fun β ↦ ENNReal.ofReal (eig β ^ p) := funext fun β ↦
    ENNReal.ofReal_rpow_of_nonneg (heig_nn β) hp0.le
  rwa [heq_p]

/-- **Radial Schatten sufficiency (`L598–618`, `1 ≤ p`)**: if `μ` is an orthogonal-invariant
locally finite Borel measure on `ℂⁿ` and `a ↦ μ.real (ball a r) ∈ L^p(ℂⁿ, dA)` for some `r > 0`,
then `μ` is `2`-Carleson and `T_μ ∈ S_p`. -/
theorem memSchatten_toeplitzMeasureOp_of_isOrthogonalInvariantMeasure
    {α p r : ℝ} [hα : Fact (0 < α)] {n : ℕ} (hp : 1 ≤ p) (hr : 0 < r)
    {μ : Measure (EuclideanSpace ℂ (Fin n))} (hμ : IsCarlesonMeasure α 2 n μ)
    (hμ_orth : IsOrthogonalInvariantMeasure μ)
    (hm : MemLp (fun a : EuclideanSpace ℂ (Fin n) ↦ μ.real (ball a r)) (ENNReal.ofReal p) volume) :
    (toeplitzMeasureOp α n μ hμ).MemSchatten p := by
  refine memSchatten_toeplitzMeasureOp_of_holo_and_cross μ hμ
    (memSchatten_holoToeplitzMeasureOp_of_isOrthogonalInvariantMeasure hp hr hμ hμ_orth hm) ?_
  rw [toeplitzHoloBlock_comp_antiHoloProj_eq_zero_of_isOrthogonalInvariantMeasure hμ hμ_orth]
  exact ContinuousLinearMap.memSchatten_zero (zero_lt_one.trans_le hp)

/-- **Full Schatten characterization for radial measures (`L584–618`, `1 ≤ p`)**: for an
orthogonal-invariant `2`-Carleson measure `μ` and any fixed `r > 0`, `T_μ ∈ S_p` if and only if
`a ↦ μ.real (ball a r) ∈ L^p(ℂⁿ, dA)`. -/
theorem memSchatten_toeplitzMeasureOp_iff_of_isOrthogonalInvariantMeasure
    {α p r : ℝ} [Fact (0 < α)] {n : ℕ} (hp : 1 ≤ p) (hr : 0 < r)
    {μ : Measure (EuclideanSpace ℂ (Fin n))} (hμ : IsCarlesonMeasure α 2 n μ)
    (hμ_orth : IsOrthogonalInvariantMeasure μ) :
    (toeplitzMeasureOp α n μ hμ).MemSchatten p ↔
      MemLp (fun a : EuclideanSpace ℂ (Fin n) ↦ μ.real (ball a r)) (ENNReal.ofReal p) volume :=
  ⟨fun hT ↦ memLp_measureReal_ball_of_memSchatten hp hr hμ hT,
    fun hm ↦ memSchatten_toeplitzMeasureOp_of_isOrthogonalInvariantMeasure hp hr hμ hμ_orth hm⟩

/-- **Radial Schatten sufficiency without prior Carleson assumption (`L598–618`, `1 ≤ p`)**:
for an orthogonal-invariant locally finite positive Borel measure `μ` with
`a ↦ μ.real (ball a r) ∈ L^p(dA)`, `μ` is `2`-Carleson and `T_μ ∈ S_p`. -/
theorem exists_carleson_memSchatten_toeplitzMeasureOp_of_isOrthogonalInvariantMeasure
    {α p r : ℝ} [hα : Fact (0 < α)] {n : ℕ} (hp : 1 ≤ p) (hr : 0 < r)
    {μ : Measure (EuclideanSpace ℂ (Fin n))} [IsLocallyFiniteMeasure μ]
    (hμ_orth : IsOrthogonalInvariantMeasure μ)
    (hm : MemLp (fun a : EuclideanSpace ℂ (Fin n) ↦ μ.real (ball a r)) (ENNReal.ofReal p) volume) :
    ∃ hμ : IsCarlesonMeasure α 2 n μ, (toeplitzMeasureOp α n μ hμ).MemSchatten p :=
  let hμ := isCarlesonMeasure_of_memLp_ball hα.out hp hr hm
  ⟨hμ, memSchatten_toeplitzMeasureOp_of_isOrthogonalInvariantMeasure hp hr hμ hμ_orth hm⟩

end RadialSufficiency

end Papers.arxiv_2605_23256
