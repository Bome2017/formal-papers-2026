module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Haruto Nakashima, Siddhartha Ganguly, and
Kenji Kashima, "Unbalanced Optimal Transport and Density Control for Discrete-Time Linear
Systems", arXiv:2605.06391, https://arxiv.org/abs/2605.06391. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2605_06391/README.md.
-/
public import PaperLib.Optimization.Control.CovarianceSteering.BuresConvexity
public import PaperLib.Optimization.Control.CovarianceSteering.FeedbackLMI
public import Papers.arxiv_2605_06391.UOTGaussian

import PaperLib.MeasureTheory.OptimalTransport.GaussianBures

/-!
# Statement Discrepancies and Non-Vacuity Benchmark for Unbalanced Transport and Density Control

This module formalizes four statement discrepancies identified during the formalization of Haruto
Nakashima, Siddhartha Ganguly, and Kenji Kashima, *Unbalanced Optimal Transport and Density Control
for Discrete-Time Linear Systems* (`arXiv:2605.06391`), together with a two-dimensional
non-commuting multi-step benchmark verifying simultaneous satisfiability of all standing
assumptions:

1. **Printed mass-correction sign in Section 2 (KL display)**:
   `printedSectionTwoKL` formalizes the Section 2 display and proves negativity on mutually
   absolutely continuous Gaussian laws $\alpha = \frac12\,\mathcal{N}(0, I_d)$ and
   $\beta = \mathcal{N}(0, I_d)$ (`printedSectionTwoKL_scaledGaussian_half_one`), contrasting with
   `InformationTheory.klDiv α β > 0`.
2. **Jointly Lebesgue-AC coupling restriction in Section 3.1 (Eq. (1)) versus
   deterministic affine Gaussian transport (Proposition 1, Theorem 3, Theorem 4)**:
   `not_absolutelyContinuous_volume_uotAffineCoupling` proves that `uotAffineCoupling` is never
   jointly Lebesgue absolutely continuous for $d \ge 1$ and $c > 0$, and
   `uotObjective_nonattainment_ac_volume_fin_one` proves non-attainment of zero optimal value over
   jointly Lebesgue-AC plans.
3. **Duplicated $\gamma$ factor on $\psi(c)$ in Section 5.2 (Eq. (17))**:
   `printedDuplicatedGammaUdcOneStep_eq_add` and `printedDuplicatedGammaUdcOneStep_neg_fin_one`
   compare the true one-step Gaussian UDC cost against the display containing $+\,\gamma\psi(c)$.
4. **Omitted Schur-complement LMI in Section 5.2 (Eq. (21))**:
   `one_le_printedUnconstrainedSdpOneStep_of_fromBlocks_fin_one` and
   `exists_printedUnconstrainedSdpOneStep_lt_fin_one` contrast boundedness under the block LMI
   against unboundedness below when the LMI is omitted from the display.
5. **Two-dimensional non-commuting multi-step benchmark**:
   `nonvacuity_benchmark_fin_two` constructs an unbalanced, non-commuting `Fin 2` Gaussian instance
   with shear dynamics and a positive-definite two-step LMI trajectory from `Sα` to `Sβ`.

## Main declarations

* `Papers.arxiv_2605_06391.printedSectionTwoKL`,
  `Papers.arxiv_2605_06391.printedSectionTwoKL_eq_toReal_klDiv_add`,
  `Papers.arxiv_2605_06391.printedSectionTwoKL_scaledGaussian_half_one`.
* `Papers.arxiv_2605_06391.not_absolutelyContinuous_volume_uotAffineCoupling`,
  `Papers.arxiv_2605_06391.uotObjective_uotAffineCoupling_self`,
  `Papers.arxiv_2605_06391.uotObjective_pos_of_absolutelyContinuous_volume`,
  `Papers.arxiv_2605_06391.uotObjective_nonattainment_ac_volume_fin_one`.
* `Papers.arxiv_2605_06391.gaussianUdcOneStepCost`,
  `Papers.arxiv_2605_06391.printedDuplicatedGammaUdcOneStep`,
  `Papers.arxiv_2605_06391.printedDuplicatedGammaUdcOneStep_eq_add`,
  `Papers.arxiv_2605_06391.printedDuplicatedGammaUdcOneStep_neg_fin_one`.
* `Papers.arxiv_2605_06391.printedUnconstrainedSdpOneStep`,
  `Papers.arxiv_2605_06391.one_le_printedUnconstrainedSdpOneStep_of_fromBlocks_fin_one`,
  `Papers.arxiv_2605_06391.printedUnconstrainedSdpOneStep_nonneg_of_fromBlocks_fin_one`,
  `Papers.arxiv_2605_06391.exists_printedUnconstrainedSdpOneStep_lt_fin_one`.
* `Papers.arxiv_2605_06391.nonvacuity_benchmark_fin_two`.

## Source correspondence

* Section 2 (KL display) in `arXiv:2605.06391`:
  `printedSectionTwoKL`, `printedSectionTwoKL_eq_toReal_klDiv_add`,
  `printedSectionTwoKL_scaledGaussian_half_one`.
* Sections 3.1, 4.1, and 4.2 (Eq. (1), Proposition 1, Theorem 3, Theorem 4) in
  `arXiv:2605.06391`: `not_absolutelyContinuous_volume_uotAffineCoupling`,
  `uotObjective_uotAffineCoupling_self`, `uotObjective_pos_of_absolutelyContinuous_volume`,
  `uotObjective_nonattainment_ac_volume_fin_one`.
* Sections 3.2 and 5.2 (Eq. (3), Eq. (9), Eq. (17), Eq. (18), Eq. (19)) in `arXiv:2605.06391`:
  `gaussianUdcOneStepCost`, `printedDuplicatedGammaUdcOneStep`,
  `printedDuplicatedGammaUdcOneStep_eq_add`, `printedDuplicatedGammaUdcOneStep_neg_fin_one`.
* Section 5.2 (Eq. (21)) in `arXiv:2605.06391`:
  `printedUnconstrainedSdpOneStep`,
  `one_le_printedUnconstrainedSdpOneStep_of_fromBlocks_fin_one`,
  `printedUnconstrainedSdpOneStep_nonneg_of_fromBlocks_fin_one`,
  `exists_printedUnconstrainedSdpOneStep_lt_fin_one`.
* Sections 3.1, 3.2, and 5.2 standing assumptions in `arXiv:2605.06391`:
  `nonvacuity_benchmark_fin_two`.
-/

public section

namespace Papers.arxiv_2605_06391

open MeasureTheory ProbabilityTheory InformationTheory Matrix PaperLib
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

/-! ### 1. Printed mass-correction sign convention in Section 2 -/

section PrintedSectionTwoKL

variable {d : ℕ}

/-- Literal KL-like expression
$\int_{\mathbb{R}^d} \log(\frac{\mathrm{d}\alpha}{\mathrm{d}\beta})\,\mathrm{d}\alpha
- \int_{\mathbb{R}^d} \mathrm{d}\beta + \int_{\mathbb{R}^d} \mathrm{d}\alpha$
with reversed mass-correction signs relative to Csiszár's generalized relative entropy. -/
noncomputable def printedSectionTwoKL (α β : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (∫ x, llr α β x ∂α) - measureMass β + measureMass α

theorem printedSectionTwoKL_def (α β : Measure (EuclideanSpace ℝ (Fin d))) :
    printedSectionTwoKL α β = (∫ x, llr α β x ∂α) - measureMass β + measureMass α := by
  rfl

@[simp, grind =]
theorem printedSectionTwoKL_zero_left (β : Measure (EuclideanSpace ℝ (Fin d))) :
    printedSectionTwoKL (0 : Measure (EuclideanSpace ℝ (Fin d))) β = -measureMass β := by
  simp [printedSectionTwoKL_def]

/-- For finite measures `α ≪ β` with `α`-integrable log-likelihood ratio `llr α β`,
`printedSectionTwoKL α β` equals `(klDiv α β).toReal + 2 * (measureMass α - measureMass β)`. -/
theorem printedSectionTwoKL_eq_toReal_klDiv_add {α β : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure α] [IsFiniteMeasure β] (hac : α ≪ β) (hint : Integrable (llr α β) α) :
    printedSectionTwoKL α β = (klDiv α β).toReal + 2 * (measureMass α - measureMass β) := by
  rw [printedSectionTwoKL_def, toReal_klDiv hac hint, measureMass_def, measureMass_def]
  ring

/-- For mutually absolutely continuous positive-mass Gaussian laws
`α = scaledGaussian (1 / 2) 0 1` and `β = scaledGaussian 1 0 1` on `EuclideanSpace ℝ (Fin d)`,
`printedSectionTwoKL α β` evaluates to `-(1 / 2) * Real.log 2 - 1 / 2 < 0`, whereas
`klDiv α β = ENNReal.ofReal (massScalarDiv (1 / 2) 1)` is strictly positive. -/
theorem printedSectionTwoKL_scaledGaussian_half_one :
    let α : Measure (EuclideanSpace ℝ (Fin d)) :=
      scaledGaussian (1 / 2) 0 (1 : Matrix (Fin d) (Fin d) ℝ)
    let β : Measure (EuclideanSpace ℝ (Fin d)) :=
      scaledGaussian 1 0 (1 : Matrix (Fin d) (Fin d) ℝ)
    (1 : Matrix (Fin d) (Fin d) ℝ).PosDef ∧
      MemFiniteMomentPlus 2 α ∧ MemFiniteMomentPlus 2 β ∧
      α ≪ β ∧ β ≪ α ∧
      printedSectionTwoKL α β = -(1 / 2 : ℝ) * Real.log 2 - 1 / 2 ∧
      printedSectionTwoKL α β < 0 ∧
      klDiv α β = ENNReal.ofReal (massScalarDiv (1 / 2) 1) ∧
      0 < klDiv α β := by
  intro α β
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hpd : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef := Matrix.PosDef.one
  have hαβ : α ≪ β := (scaledGaussian_absolutelyContinuous_volume (1 / 2) 0 hpd).trans
    (volume_absolutelyContinuous_scaledGaussian zero_lt_one 0 hpd)
  have hβα : β ≪ α := (scaledGaussian_absolutelyContinuous_volume 1 0 hpd).trans
    (volume_absolutelyContinuous_scaledGaussian hhalf 0 hpd)
  let r : ℝ≥0 := 1 / 2
  have hr_ne : r ≠ 0 := by norm_num [r]
  have hrc : (r : ℝ) = 2⁻¹ := by norm_num [r]
  have hα_eq : α = r • β := by
    rw [show β = multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ) from
      scaledGaussian_one_left 0 1, show α = scaledGaussian (1 / 2) 0 1 from rfl,
      scaledGaussian_def]
    change ENNReal.ofReal (1 / 2) • multivariateGaussian 0 1 =
      (r : ℝ≥0∞) • multivariateGaussian 0 1
    rw [← ENNReal.ofReal_coe_nnreal, hrc, one_div]
  have hllr_β : llr α β =ᵐ[β] fun _ ↦ -Real.log 2 := by
    rw [hα_eq]
    filter_upwards [llr_smul_nnreal_left (Measure.AbsolutelyContinuous.rfl (μ := β)) r hr_ne,
      llr_self β] with x hx h0
    change llr β β x = 0 at h0
    rw [hx, h0, zero_add, hrc, Real.log_inv]
  have hint_int : ∫ x, llr α β x ∂α = -(1 / 2 : ℝ) * Real.log 2 := by
    rw [integral_congr_ae (hαβ.ae_le hllr_β), integral_const, smul_eq_mul, ← measureMass_def,
      measureMass_scaledGaussian hhalf.le]
    ring
  have hp_val : printedSectionTwoKL α β = -(1 / 2 : ℝ) * Real.log 2 - 1 / 2 := by
    rw [printedSectionTwoKL_def, hint_int, measureMass_scaledGaussian zero_le_one,
      measureMass_scaledGaussian hhalf.le]
    ring
  have hp_neg : printedSectionTwoKL α β < 0 := by
    rw [hp_val]
    linarith [Real.log_pos one_lt_two]
  have hkl_eq : klDiv α β = ENNReal.ofReal (massScalarDiv (1 / 2) 1) := by
    rw [show α = scaledGaussian (1 / 2) 0 1 from rfl, show β = scaledGaussian 1 0 1 from rfl,
      klDiv_scaledGaussian hhalf zero_lt_one 0 0 hpd hpd]
    congr 1
    simp [Matrix.det_one, Matrix.trace_one]
  have hkl_pos : 0 < klDiv α β := by
    rw [hkl_eq, ENNReal.ofReal_pos]
    have hnn : 0 ≤ massScalarDiv (1 / 2) 1 := massScalarDiv_nonneg hhalf zero_lt_one
    have hne : massScalarDiv (1 / 2) 1 ≠ 0 := by
      rw [ne_eq, massScalarDiv_eq_zero_iff hhalf.le zero_lt_one]
      norm_num
    exact lt_of_le_of_ne hnn hne.symm
  exact ⟨hpd, memFiniteMomentPlus_two_scaledGaussian (1 / 2) 0 1,
    memFiniteMomentPlus_two_scaledGaussian 1 0 1, hαβ, hβα, hp_val, hp_neg, hkl_eq, hkl_pos⟩

end PrintedSectionTwoKL

/-! ### 2. Jointly Lebesgue-AC plan restriction vs deterministic affine Gaussian plan -/

section AffineGraphSingularity

private lemma volume_graph_measurable_eq_zero {d : ℕ} [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) :
    (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      {z | z.2 = f z.1} = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  have : Nontrivial E := by
    refine ⟨0, EuclideanSpace.single 0 1, fun h ↦ ?_⟩
    have h0 : (0 : E).ofLp 0 = (EuclideanSpace.single (0 : Fin d) (1 : ℝ)).ofLp 0 :=
      congrArg (fun v ↦ v.ofLp 0) h
    simp at h0
  let S_graph : Set (E × E) := {z | z.2 = f z.1}
  have hmeas : MeasurableSet S_graph :=
    measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)
  change ((volume : Measure E).prod (volume : Measure E)) S_graph = 0
  rw [Measure.prod_apply hmeas]
  have hfib : ∀ x : E, (volume : Measure E) (Prod.mk x ⁻¹' S_graph) = 0 := fun x ↦ by
    have hpre : Prod.mk x ⁻¹' S_graph = {f x} := by ext y; simp [S_graph]
    rw [hpre, measure_singleton]
  simp [hfib]

/-- For every positive dimension `d ≥ 1` (`[NeZero d]`), positive mass `0 < c`, means `m₁, m₂`,
and matrices `S₁, S₂`, the deterministic affine Gaussian coupling `uotAffineCoupling c m₁ m₂ S₁ S₂`
is not absolutely continuous with respect to joint Lebesgue measure on
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`. -/
theorem not_absolutelyContinuous_volume_uotAffineCoupling {d : ℕ} [NeZero d] {c : ℝ} (hc : 0 < c)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) :
    ¬ (uotAffineCoupling c m₁ m₂ S₁ S₂ ≪
      (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))) := by
  intro hac
  let S_graph : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    {z | z.2 = uotOptimalAffineMap m₁ m₂ S₁ S₂ z.1}
  have hmeas_graph : MeasurableSet S_graph :=
    measurableSet_eq_fun measurable_snd
      ((measurable_uotOptimalAffineMap m₁ m₂ S₁ S₂).comp measurable_fst)
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) S_graph =
      0 := volume_graph_measurable_eq_zero (measurable_uotOptimalAffineMap m₁ m₂ S₁ S₂)
  have hpre : (fun x : EuclideanSpace ℝ (Fin d) ↦ (x, uotOptimalAffineMap m₁ m₂ S₁ S₂ x)) ⁻¹'
      S_graph = Set.univ := by ext x; simp [S_graph]
  have hpos : uotAffineCoupling c m₁ m₂ S₁ S₂ S_graph = ENNReal.ofReal c := by
    rw [uotAffineCoupling_def, smul_apply, smul_eq_mul, TauCeti.graphPlan_def,
      Measure.map_apply (by fun_prop) hmeas_graph, hpre, measure_univ, mul_one]
  exact (ENNReal.ofReal_pos.mpr hc).ne' (hpos.symm.trans (hac hvol))

/-- For identical positive-definite Gaussian references `α = scaledGaussian c m S` (`0 ≤ γ`,
`0 ≤ c`, `S.PosDef`), the deterministic affine coupling `uotAffineCoupling c m m S S` achieves
`uotObjective γ α α = 0`. -/
theorem uotObjective_uotAffineCoupling_self {d : ℕ} {γ c : ℝ} (hγ : 0 ≤ γ) (hc : 0 ≤ c)
    (m : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    uotObjective γ (scaledGaussian c m S) (scaledGaussian c m S)
      (uotAffineCoupling c m m S S) = 0 := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp [uotObjective_zero hγ]
  · have hcpl := isScaledCoupling_uotAffineCoupling c m m hS hS.posSemidef
    rw [uotObjective_def, hcpl.fst_eq, hcpl.snd_eq, klDiv_self, mul_zero, add_zero, add_zero,
      lintegral_norm_sub_sq_uotAffineCoupling hc_pos.le m m hS hS.posSemidef,
      gaussianWassersteinSq_self hS.posSemidef m, mul_zero, ENNReal.ofReal_zero]

/-- **Strict positivity of `uotObjective` on all jointly Lebesgue-AC couplings**: for `d ≥ 1`
(`[NeZero d]`), `0 < γ`, `0 < c`, and `α = scaledGaussian c m S`, every finite-second-moment plan
`π` on `EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)` satisfying `π ≪ volume` has
`0 < uotObjective γ α α π`. -/
theorem uotObjective_pos_of_absolutelyContinuous_volume {d : ℕ} [NeZero d] {γ c : ℝ}
    (hγ : 0 < γ) (hc : 0 < c) (m : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ)
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : MemFiniteMomentPlus 2 π)
    (hac : π ≪ (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))) :
    0 < uotObjective γ (scaledGaussian c m S) (scaledGaussian c m S) π := by
  have := hπ.isFiniteMeasure
  by_contra hnot_pos
  have hzero : uotObjective γ (scaledGaussian c m S) (scaledGaussian c m S) π = 0 :=
    nonpos_iff_eq_zero.mp (not_lt.mp hnot_pos)
  rcases eq_or_ne π 0 with rfl | hπ_ne
  · rw [uotObjective_zero hγ.le, measureMass_scaledGaussian hc.le] at hzero
    exact (ENNReal.ofReal_pos.mpr (by positivity : 0 < γ * (c + c))).ne' hzero
  · have huniv_ne : π Set.univ ≠ 0 := mt Measure.measure_univ_eq_zero.mp hπ_ne
    rw [uotObjective_def, add_eq_zero, add_eq_zero] at hzero
    have hmeas_fn : Measurable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (‖z.2 - z.1‖ ^ 2)) := by fun_prop
    have hae_eq : ∀ᵐ z ∂π, z.2 = z.1 := by
      filter_upwards [(lintegral_eq_zero_iff hmeas_fn).mp hzero.1.1] with z hz
      have hsq_zero : ‖z.2 - z.1‖ ^ 2 = 0 :=
        le_antisymm (ENNReal.ofReal_eq_zero.mp hz) (sq_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero))
    let D : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := {z | z.2 = z.1}
    have hD_compl : π Dᶜ = 0 := mem_ae_iff.mp hae_eq
    have hD_π : π D = 0 := hac (volume_graph_measurable_eq_zero measurable_id)
    have huniv_le : π Set.univ ≤ 0 := by
      calc π Set.univ = π (D ∪ Dᶜ) := by rw [Set.union_compl_self]
        _ ≤ π D + π Dᶜ := measure_union_le D Dᶜ
        _ = 0 := by rw [hD_π, hD_compl, add_zero]
    exact huniv_ne (nonpos_iff_eq_zero.mp huniv_le)

/-- Concrete `Fin 1` non-attainment benchmark for identical unit Gaussian marginals: the
deterministic affine plan `uotAffineCoupling 1 0 0 1 1` achieves `uotObjective 1 α α = 0`, while
every jointly Lebesgue-absolutely-continuous `MemFiniteMomentPlus 2` plan has strictly positive
objective. -/
theorem uotObjective_nonattainment_ac_volume_fin_one :
    let α : Measure (EuclideanSpace ℝ (Fin 1)) :=
      scaledGaussian 1 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
      MemFiniteMomentPlus 2 (uotAffineCoupling 1 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) 1) ∧
      uotObjective 1 α α (uotAffineCoupling 1 0 0 1 1) = 0 ∧
      ∀ π : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
        MemFiniteMomentPlus 2 π → π ≪ volume → 0 < uotObjective 1 α α π := by
  intro α
  exact ⟨Matrix.PosDef.one, memFiniteMomentPlus_two_uotAffineCoupling 1 0 0 1 1,
    uotObjective_uotAffineCoupling_self zero_le_one zero_le_one 0 Matrix.PosDef.one,
    fun _ hπ hac ↦
      uotObjective_pos_of_absolutelyContinuous_volume zero_lt_one zero_lt_one 0 1 hπ hac⟩

end AffineGraphSingularity

/-! ### 3. Duplicated `γ` factor on `ψ(c)` in the reduced UDC objective -/

section DuplicatedGammaUDC

variable {d : ℕ}

/-- Real-valued one-step Gaussian unbalanced density control cost
`c * covSteeringFeedbackCost v₁ K₁ C₁ Cu₁ + γ * (klDiv (scaledGaussian c m₁ C₁) α).toReal +
γ * (klDiv (scaledGaussian c m₂ C₂) β).toReal` for Gaussian references
`α = scaledGaussian cα mα Sα` and `β = scaledGaussian cβ mβ Sβ`. -/
noncomputable def gaussianUdcOneStepCost (γ c cα cβ : ℝ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) (Sα Sβ : Matrix (Fin d) (Fin d) ℝ)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) (C₁ C₂ : Matrix (Fin d) (Fin d) ℝ)
    (v₁ : EuclideanSpace ℝ (Fin d)) (K₁ Cu₁ : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  c * Matrix.covSteeringFeedbackCost v₁ K₁ C₁ Cu₁ +
    γ * (klDiv (scaledGaussian c m₁ C₁) (scaledGaussian cα mα Sα)).toReal +
    γ * (klDiv (scaledGaussian c m₂ C₂) (scaledGaussian cβ mβ Sβ)).toReal

theorem gaussianUdcOneStepCost_def (γ c cα cβ : ℝ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) (Sα Sβ : Matrix (Fin d) (Fin d) ℝ)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) (C₁ C₂ : Matrix (Fin d) (Fin d) ℝ)
    (v₁ : EuclideanSpace ℝ (Fin d)) (K₁ Cu₁ : Matrix (Fin d) (Fin d) ℝ) :
    gaussianUdcOneStepCost γ c cα cβ mα mβ Sα Sβ m₁ m₂ C₁ C₂ v₁ K₁ Cu₁ =
      c * Matrix.covSteeringFeedbackCost v₁ K₁ C₁ Cu₁ +
        γ * (klDiv (scaledGaussian c m₁ C₁) (scaledGaussian cα mα Sα)).toReal +
        γ * (klDiv (scaledGaussian c m₂ C₂) (scaledGaussian cβ mβ Sβ)).toReal := by
  rfl

@[simp, grind =]
theorem gaussianUdcOneStepCost_zero_gamma (c cα cβ : ℝ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) (Sα Sβ : Matrix (Fin d) (Fin d) ℝ)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) (C₁ C₂ : Matrix (Fin d) (Fin d) ℝ)
    (v₁ : EuclideanSpace ℝ (Fin d)) (K₁ Cu₁ : Matrix (Fin d) (Fin d) ℝ) :
    gaussianUdcOneStepCost 0 c cα cβ mα mβ Sα Sβ m₁ m₂ C₁ C₂ v₁ K₁ Cu₁ =
      c * Matrix.covSteeringFeedbackCost v₁ K₁ C₁ Cu₁ := by
  simp [gaussianUdcOneStepCost_def]

/-- Literal one-step reduced UDC expression printed with an extra outer factor `γ` multiplying
`ψ(c) = (c * γ / 2) * (log(det Sα) + log(det Sβ) - 2 * d) + γ * massScalarDiv c cα +
γ * massScalarDiv c cβ`. -/
noncomputable def printedDuplicatedGammaUdcOneStep (γ c cα cβ : ℝ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) (Sα Sβ : Matrix (Fin d) (Fin d) ℝ)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) (C₁ C₂ : Matrix (Fin d) (Fin d) ℝ)
    (v₁ : EuclideanSpace ℝ (Fin d)) (K₁ Cu₁ : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  c * (Matrix.covSteeringFeedbackCost v₁ K₁ C₁ Cu₁ +
      γ * (2⁻¹ * ⟪m₁ - mα, Sα⁻¹.toEuclideanLin (m₁ - mα)⟫ +
        2⁻¹ * ⟪m₂ - mβ, Sβ⁻¹.toEuclideanLin (m₂ - mβ)⟫) +
      γ * (2⁻¹ * ((Sα⁻¹ * C₁).trace + (Sβ⁻¹ * C₂).trace -
        Real.log C₁.det - Real.log C₂.det))) +
    γ * ((c * γ / 2) * (Real.log Sα.det + Real.log Sβ.det - 2 * (d : ℝ)) +
      γ * massScalarDiv c cα + γ * massScalarDiv c cβ)

theorem printedDuplicatedGammaUdcOneStep_def (γ c cα cβ : ℝ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) (Sα Sβ : Matrix (Fin d) (Fin d) ℝ)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) (C₁ C₂ : Matrix (Fin d) (Fin d) ℝ)
    (v₁ : EuclideanSpace ℝ (Fin d)) (K₁ Cu₁ : Matrix (Fin d) (Fin d) ℝ) :
    printedDuplicatedGammaUdcOneStep γ c cα cβ mα mβ Sα Sβ m₁ m₂ C₁ C₂ v₁ K₁ Cu₁ =
      c * (Matrix.covSteeringFeedbackCost v₁ K₁ C₁ Cu₁ +
          γ * (2⁻¹ * ⟪m₁ - mα, Sα⁻¹.toEuclideanLin (m₁ - mα)⟫ +
            2⁻¹ * ⟪m₂ - mβ, Sβ⁻¹.toEuclideanLin (m₂ - mβ)⟫) +
          γ * (2⁻¹ * ((Sα⁻¹ * C₁).trace + (Sβ⁻¹ * C₂).trace -
            Real.log C₁.det - Real.log C₂.det))) +
        γ * ((c * γ / 2) * (Real.log Sα.det + Real.log Sβ.det - 2 * (d : ℝ)) +
          γ * massScalarDiv c cα + γ * massScalarDiv c cβ) := by
  rfl

@[simp, grind =]
theorem printedDuplicatedGammaUdcOneStep_zero_gamma (c cα cβ : ℝ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) (Sα Sβ : Matrix (Fin d) (Fin d) ℝ)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) (C₁ C₂ : Matrix (Fin d) (Fin d) ℝ)
    (v₁ : EuclideanSpace ℝ (Fin d)) (K₁ Cu₁ : Matrix (Fin d) (Fin d) ℝ) :
    printedDuplicatedGammaUdcOneStep 0 c cα cβ mα mβ Sα Sβ m₁ m₂ C₁ C₂ v₁ K₁ Cu₁ =
      c * Matrix.covSteeringFeedbackCost v₁ K₁ C₁ Cu₁ := by
  simp [printedDuplicatedGammaUdcOneStep_def]

/-- Exact discrepancy identity between `printedDuplicatedGammaUdcOneStep` and
`gaussianUdcOneStepCost` for positive masses `0 < c, cα, cβ` and positive-definite covariances
`Sα, Sβ, C₁, C₂`: the printed expression equals `gaussianUdcOneStepCost` plus `(γ - 1)` times
`ψ(c)`. -/
theorem printedDuplicatedGammaUdcOneStep_eq_add (γ : ℝ) {c cα cβ : ℝ}
    (hc : 0 < c) (hcα : 0 < cα) (hcβ : 0 < cβ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) {Sα Sβ : Matrix (Fin d) (Fin d) ℝ}
    (hSα : Sα.PosDef) (hSβ : Sβ.PosDef)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) {C₁ C₂ : Matrix (Fin d) (Fin d) ℝ}
    (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef)
    (v₁ : EuclideanSpace ℝ (Fin d)) (K₁ Cu₁ : Matrix (Fin d) (Fin d) ℝ) :
    printedDuplicatedGammaUdcOneStep γ c cα cβ mα mβ Sα Sβ m₁ m₂ C₁ C₂ v₁ K₁ Cu₁ =
      gaussianUdcOneStepCost γ c cα cβ mα mβ Sα Sβ m₁ m₂ C₁ C₂ v₁ K₁ Cu₁ +
        (γ - 1) * ((c * γ / 2) * (Real.log Sα.det + Real.log Sβ.det - 2 * (d : ℝ)) +
          γ * massScalarDiv c cα + γ * massScalarDiv c cβ) := by
  have hsym₁ : ⟪mα - m₁, Sα⁻¹.toEuclideanLin (mα - m₁)⟫ =
      ⟪m₁ - mα, Sα⁻¹.toEuclideanLin (m₁ - mα)⟫ := by
    have hneg : mα - m₁ = -(m₁ - mα) := by abel
    rw [hneg, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hsym₂ : ⟪mβ - m₂, Sβ⁻¹.toEuclideanLin (mβ - m₂)⟫ =
      ⟪m₂ - mβ, Sβ⁻¹.toEuclideanLin (m₂ - mβ)⟫ := by
    have hneg : mβ - m₂ = -(m₂ - mβ) := by abel
    rw [hneg, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  rw [printedDuplicatedGammaUdcOneStep_def, gaussianUdcOneStepCost_def,
    toReal_klDiv_scaledGaussian hc hcα m₁ mα hC₁ hSα,
    toReal_klDiv_scaledGaussian hc hcβ m₂ mβ hC₂ hSβ,
    Real.log_div hSα.det_pos.ne' hC₁.det_pos.ne',
    Real.log_div hSβ.det_pos.ne' hC₂.det_pos.ne',
    Fintype.card_fin, hsym₁, hsym₂]
  ring

/-- Concrete `Fin 1` one-step Gaussian UDC discrepancy witness (`γ = 2`, `cα = 1`, `cβ = 2`,
`c = 1`, `A = B = 1`, zero means and control, unit covariances): all standing assumptions and
one-step dynamics hold, the true cost `gaussianUdcOneStepCost` equals `2 * (1 - Real.log 2) > 0`,
and `printedDuplicatedGammaUdcOneStep` evaluates to `2 - 4 * Real.log 2 < 0`. -/
theorem printedDuplicatedGammaUdcOneStep_neg_fin_one :
    let γ : ℝ := 2; let c : ℝ := 1; let cα : ℝ := 1; let cβ : ℝ := 2
    let m₀ : EuclideanSpace ℝ (Fin 1) := 0; let S₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1; let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let K₁ : Matrix (Fin 1) (Fin 1) ℝ := 0; let Cu₁ : Matrix (Fin 1) (Fin 1) ℝ := 0
    0 < γ ∧ 0 < c ∧ 0 < cα ∧ 0 < cβ ∧ S₀.PosDef ∧ Cu₁.PosSemidef ∧
      m₀ = A.toEuclideanLin m₀ + B.toEuclideanLin m₀ ∧
      S₀ = Matrix.covSteeringStep A B K₁ S₀ Cu₁ ∧
      gaussianUdcOneStepCost γ c cα cβ m₀ m₀ S₀ S₀ m₀ m₀ S₀ S₀ m₀ K₁ Cu₁ =
        2 * (1 - Real.log 2) ∧
      0 < gaussianUdcOneStepCost γ c cα cβ m₀ m₀ S₀ S₀ m₀ m₀ S₀ S₀ m₀ K₁ Cu₁ ∧
      printedDuplicatedGammaUdcOneStep γ c cα cβ m₀ m₀ S₀ S₀ m₀ m₀ S₀ S₀ m₀ K₁ Cu₁ =
        2 - 4 * Real.log 2 ∧
      printedDuplicatedGammaUdcOneStep γ c cα cβ m₀ m₀ S₀ S₀ m₀ m₀ S₀ S₀ m₀ K₁ Cu₁ < 0 ∧
      printedDuplicatedGammaUdcOneStep γ c cα cβ m₀ m₀ S₀ S₀ m₀ m₀ S₀ S₀ m₀ K₁ Cu₁ ≠
        gaussianUdcOneStepCost γ c cα cβ m₀ m₀ S₀ S₀ m₀ m₀ S₀ S₀ m₀ K₁ Cu₁ := by
  intro γ c cα cβ m₀ S₀ A B K₁ Cu₁
  have hS₀ : S₀.PosDef := Matrix.PosDef.one
  have hCu₁ : Cu₁.PosSemidef := Matrix.PosSemidef.zero
  have hm_step : m₀ = A.toEuclideanLin m₀ + B.toEuclideanLin m₀ := by simp [m₀]
  have hC_step : S₀ = Matrix.covSteeringStep A B K₁ S₀ Cu₁ := by simp [S₀, A, B, K₁, Cu₁]
  have hmass12 : massScalarDiv 1 2 = 1 - Real.log 2 := by
    rw [massScalarDiv_def, one_div, Real.log_inv]
    ring
  have htrue : gaussianUdcOneStepCost γ c cα cβ m₀ m₀ S₀ S₀ m₀ m₀ S₀ S₀ m₀ K₁ Cu₁ =
      2 * (1 - Real.log 2) := by
    rw [gaussianUdcOneStepCost_def,
      toReal_klDiv_scaledGaussian zero_lt_one zero_lt_one m₀ m₀ hS₀ hS₀,
      toReal_klDiv_scaledGaussian zero_lt_one zero_lt_two m₀ m₀ hS₀ hS₀]
    simp only [γ, c, m₀, S₀, K₁, Cu₁, Matrix.covSteeringFeedbackCost_def, norm_zero,
      Matrix.zero_mul, Matrix.trace_zero, Matrix.det_one, div_self one_ne_zero, Real.log_one,
      Fintype.card_fin, Nat.cast_one, inv_one, one_mul, Matrix.trace_one, sub_self, map_zero,
      inner_zero_right, massScalarDiv_self, hmass12]
    ring
  have hprint : printedDuplicatedGammaUdcOneStep γ c cα cβ m₀ m₀ S₀ S₀ m₀ m₀ S₀ S₀ m₀ K₁ Cu₁ =
      2 - 4 * Real.log 2 := by
    rw [printedDuplicatedGammaUdcOneStep_eq_add γ zero_lt_one zero_lt_one zero_lt_two m₀ m₀
      hS₀ hS₀ m₀ m₀ hS₀ hS₀ m₀ K₁ Cu₁, htrue]
    simp only [γ, S₀, Matrix.det_one, Real.log_one, Nat.cast_one, massScalarDiv_self, hmass12]
    ring
  have hlog2_lt : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2) (by norm_num)]
  have hlog2_gt : 1 / 2 < Real.log 2 := by
    have hlt := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
    rw [Real.log_inv] at hlt
    linarith
  have htrue_pos : 0 < gaussianUdcOneStepCost γ c cα cβ m₀ m₀ S₀ S₀ m₀ m₀ S₀ S₀ m₀ K₁ Cu₁ := by
    rw [htrue]; linarith
  have hprint_neg :
      printedDuplicatedGammaUdcOneStep γ c cα cβ m₀ m₀ S₀ S₀ m₀ m₀ S₀ S₀ m₀ K₁ Cu₁ < 0 := by
    rw [hprint]; linarith
  exact ⟨zero_lt_two, zero_lt_one, zero_lt_one, zero_lt_two, hS₀, hCu₁, hm_step, hC_step,
    htrue, htrue_pos, hprint, hprint_neg, (hprint_neg.trans htrue_pos).ne⟩

end DuplicatedGammaUDC

/-! ### 4. Omitted Schur-complement LMI constraint in the SDP subproblem display -/

section OmittedSchurLMI

variable {d : ℕ}

/-- Literal one-step SDP subproblem objective
`(‖v₁‖ ^ 2 + Y₁.trace) + γ * M(m₁, m₂) + γ * S(C₁, C₂)` in the reparametrized variables
`(m₁, m₂, C₁, C₂, v₁, Y₁)`. -/
noncomputable def printedUnconstrainedSdpOneStep (γ : ℝ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) (Sα Sβ : Matrix (Fin d) (Fin d) ℝ)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) (C₁ C₂ : Matrix (Fin d) (Fin d) ℝ)
    (v₁ : EuclideanSpace ℝ (Fin d)) (Y₁ : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Matrix.covSteeringSdpStageCost v₁ Y₁ +
    γ * (2⁻¹ * ⟪m₁ - mα, Sα⁻¹.toEuclideanLin (m₁ - mα)⟫ +
      2⁻¹ * ⟪m₂ - mβ, Sβ⁻¹.toEuclideanLin (m₂ - mβ)⟫) +
    γ * (2⁻¹ * ((Sα⁻¹ * C₁).trace + (Sβ⁻¹ * C₂).trace - Real.log C₁.det - Real.log C₂.det))

theorem printedUnconstrainedSdpOneStep_def (γ : ℝ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) (Sα Sβ : Matrix (Fin d) (Fin d) ℝ)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) (C₁ C₂ : Matrix (Fin d) (Fin d) ℝ)
    (v₁ : EuclideanSpace ℝ (Fin d)) (Y₁ : Matrix (Fin d) (Fin d) ℝ) :
    printedUnconstrainedSdpOneStep γ mα mβ Sα Sβ m₁ m₂ C₁ C₂ v₁ Y₁ =
      Matrix.covSteeringSdpStageCost v₁ Y₁ +
        γ * (2⁻¹ * ⟪m₁ - mα, Sα⁻¹.toEuclideanLin (m₁ - mα)⟫ +
          2⁻¹ * ⟪m₂ - mβ, Sβ⁻¹.toEuclideanLin (m₂ - mβ)⟫) +
        γ * (2⁻¹ * ((Sα⁻¹ * C₁).trace + (Sβ⁻¹ * C₂).trace -
          Real.log C₁.det - Real.log C₂.det)) := by
  rfl

@[simp, grind =]
theorem printedUnconstrainedSdpOneStep_zero_gamma
    (mα mβ : EuclideanSpace ℝ (Fin d)) (Sα Sβ : Matrix (Fin d) (Fin d) ℝ)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) (C₁ C₂ : Matrix (Fin d) (Fin d) ℝ)
    (v₁ : EuclideanSpace ℝ (Fin d)) (Y₁ : Matrix (Fin d) (Fin d) ℝ) :
    printedUnconstrainedSdpOneStep 0 mα mβ Sα Sβ m₁ m₂ C₁ C₂ v₁ Y₁ =
      Matrix.covSteeringSdpStageCost v₁ Y₁ := by
  simp [printedUnconstrainedSdpOneStep_def]

/-- With the Schur-complement LMI `(fromBlocks Y₁ S₁ S₁ᵀ C₁).PosSemidef` and positive-definite
covariances `C₁, C₂`, every `Fin 1` unit-reference evaluation of `printedUnconstrainedSdpOneStep`
is bounded below by `1`. -/
theorem one_le_printedUnconstrainedSdpOneStep_of_fromBlocks_fin_one
    (m₁ m₂ v₁ : EuclideanSpace ℝ (Fin 1))
    {C₁ C₂ S₁ Y₁ : Matrix (Fin 1) (Fin 1) ℝ}
    (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef)
    (hLMI : (fromBlocks Y₁ S₁ S₁ᵀ C₁).PosSemidef) :
    1 ≤ printedUnconstrainedSdpOneStep 1 0 0 1 1 m₁ m₂ C₁ C₂ v₁ Y₁ := by
  have h1m (v : EuclideanSpace ℝ (Fin 1)) :
      (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin v = v := by ext i; simp
  have hstage : 0 ≤ Matrix.covSteeringSdpStageCost v₁ Y₁ :=
    Matrix.covSteeringSdpStageCost_nonneg_of_posSemidef_fromBlocks v₁ hLMI
  have hm₁ : 0 ≤ ⟪m₁ - 0, (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.toEuclideanLin (m₁ - 0)⟫ := by
    rw [sub_zero, inv_one, h1m]; exact real_inner_self_nonneg
  have hm₂ : 0 ≤ ⟪m₂ - 0, (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.toEuclideanLin (m₂ - 0)⟫ := by
    rw [sub_zero, inv_one, h1m]; exact real_inner_self_nonneg
  have hreg₁ : (1 : ℝ) ≤ Matrix.klCovReg 1 C₁ := by
    simpa [Matrix.det_one] using
      Matrix.card_add_log_det_le_klCovReg (W := (1 : Matrix (Fin 1) (Fin 1) ℝ))
        Matrix.PosDef.one hC₁
  have hreg₂ : (1 : ℝ) ≤ Matrix.klCovReg 1 C₂ := by
    simpa [Matrix.det_one] using
      Matrix.card_add_log_det_le_klCovReg (W := (1 : Matrix (Fin 1) (Fin 1) ℝ))
        Matrix.PosDef.one hC₂
  rw [printedUnconstrainedSdpOneStep_def]
  rw [Matrix.klCovReg_def] at hreg₁ hreg₂
  simp only [inv_one] at hm₁ hm₂ ⊢
  linarith

/-- Nonnegativity corollary of `one_le_printedUnconstrainedSdpOneStep_of_fromBlocks_fin_one` under
the Schur-complement block LMI `(fromBlocks Y₁ S₁ S₁ᵀ C₁).PosSemidef`. -/
theorem printedUnconstrainedSdpOneStep_nonneg_of_fromBlocks_fin_one
    (m₁ m₂ v₁ : EuclideanSpace ℝ (Fin 1))
    {C₁ C₂ S₁ Y₁ : Matrix (Fin 1) (Fin 1) ℝ}
    (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef)
    (hLMI : (fromBlocks Y₁ S₁ S₁ᵀ C₁).PosSemidef) :
    0 ≤ printedUnconstrainedSdpOneStep 1 0 0 1 1 m₁ m₂ C₁ C₂ v₁ Y₁ :=
  zero_le_one.trans (one_le_printedUnconstrainedSdpOneStep_of_fromBlocks_fin_one m₁ m₂ v₁ hC₁ hC₂
    hLMI)

/-- **Unboundedness below when the Schur-complement LMI is omitted**: on `Fin 1` with `γ = 1`,
unit Gaussian references (`Sα = Sβ = 1`, `mα = mβ = 0`), `A = B = 1`, `m₁ = m₂ = 0`, `v₁ = 0`,
and positive-definite endpoint covariances `C₁ = C₂ = 1`, for every real threshold `B₀` there exist
`S₁, Y₁ : Matrix (Fin 1) (Fin 1) ℝ` satisfying all displayed affine equations
`m₂ = A m₁ + B v₁` and `covSteeringAffineStep A B C₁ S₁ Y₁ = C₂` with
`printedUnconstrainedSdpOneStep < B₀`. -/
theorem exists_printedUnconstrainedSdpOneStep_lt_fin_one (B₀ : ℝ) :
    let m₀ : EuclideanSpace ℝ (Fin 1) := 0; let C₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1; let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    C₀.PosDef ∧ m₀ = A.toEuclideanLin m₀ + B.toEuclideanLin m₀ ∧
      ∃ S₁ Y₁ : Matrix (Fin 1) (Fin 1) ℝ,
        Matrix.covSteeringAffineStep A B C₀ S₁ Y₁ = C₀ ∧
        printedUnconstrainedSdpOneStep 1 m₀ m₀ C₀ C₀ m₀ m₀ C₀ C₀ m₀ Y₁ < B₀ := by
  intro m₀ C₀ A B
  obtain ⟨S₁, Y₁, hstep, hlt⟩ := Matrix.exists_covSteeringAffineStep_stageCost_lt_fin_one (B₀ - 1)
  refine ⟨Matrix.PosDef.one, by simp [m₀], S₁, Y₁, hstep, ?_⟩
  have hval : printedUnconstrainedSdpOneStep 1 m₀ m₀ C₀ C₀ m₀ m₀ C₀ C₀ m₀ Y₁ =
      Matrix.covSteeringSdpStageCost 0 Y₁ + 1 := by
    rw [printedUnconstrainedSdpOneStep_def]
    simp only [m₀, C₀, sub_self, map_zero, inner_zero_right, inv_one, one_mul, trace_one,
      Fintype.card_fin, Nat.cast_one, det_one, Real.log_one]
    ring
  rw [hval]
  linarith

end OmittedSchurLMI

/-! ### 5. Two-dimensional non-commuting multi-step non-vacuity benchmark -/

section NonVacuityBenchmark

/-- **Intended-domain `Fin 2` non-vacuity benchmark**: a concrete two-dimensional, unbalanced
(`cα = 1`, `cβ = 2`, `cα ≠ cβ`), non-commuting Gaussian problem instance with non-diagonal shear
state matrix `A = [[1, 1], [0, 1]]` and `B = 1` satisfying every standing assumption of both
Gaussian UOT and multi-step Gaussian UDC, together with an explicit positive-definite two-step
LMI-feasible covariance trajectory `(C₀, C₁, C₂, S₀, S₁, Y₀, Y₁)` steering `C₀ = Sα` to
`C₂ = Sβ`. -/
theorem nonvacuity_benchmark_fin_two :
    let γ : ℝ := 1; let cα : ℝ := 1; let cβ : ℝ := 2
    let mα : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let mβ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let Sα : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let Sβ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    0 < γ ∧ 0 < cα ∧ 0 < cβ ∧ cα ≠ cβ ∧ mα ≠ mβ ∧
      Sα.PosDef ∧ Sβ.PosDef ∧ ¬ Commute Sα Sβ ∧ IsUnit A ∧ ¬ Commute A Sα ∧
      (A * Aᵀ + B * Bᵀ).PosDef ∧
      ∃ (C₀ C₁ C₂ S₀ S₁ Y₀ Y₁ : Matrix (Fin 2) (Fin 2) ℝ),
        C₀ = Sα ∧ C₂ = Sβ ∧ C₀.PosDef ∧ C₁.PosDef ∧ C₂.PosDef ∧
        (fromBlocks Y₀ S₀ S₀ᵀ C₀).PosSemidef ∧ (fromBlocks Y₁ S₁ S₁ᵀ C₁).PosSemidef ∧
        Matrix.covSteeringAffineStep A B C₀ S₀ Y₀ = C₁ ∧
        Matrix.covSteeringAffineStep A B C₁ S₁ Y₁ = C₂ := by
  intro γ cα cβ mα mβ Sα Sβ A B
  obtain ⟨hSα, hSβ, hnc_S, _⟩ := Matrix.strictConvex_klCovReg_noncomm_finTwo
  have hm_ne : mα ≠ mβ := by
    intro hm
    have h0 : mα.ofLp 0 = mβ.ofLp 0 := congrArg (fun v ↦ v.ofLp 0) hm
    norm_num [mα, mβ] at h0
  have hunitA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdetA : A.det = 1 := by simp [A, Matrix.det_fin_two]
    exact hdetA ▸ isUnit_one
  have hnc_A : ¬ Commute A Sα := by
    intro hc
    have h01 := congrFun (congrFun hc.eq 0) 1
    simp [A, Sα, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hgram_pd : (A * Aᵀ + B * Bᵀ).PosDef := by
    have hAA_psd : (A * Aᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose A
    have hBB_eq : B * Bᵀ = 1 := by simp [B]
    rw [hBB_eq]
    refine PosDef.of_dotProduct_mulVec_pos (hAA_psd.isHermitian.add PosDef.one.isHermitian)
      fun x hx ↦ ?_
    rw [Matrix.add_mulVec, dotProduct_add]
    exact add_pos_of_nonneg_of_pos (hAA_psd.dotProduct_mulVec_nonneg x)
      (PosDef.one.dotProduct_mulVec_pos hx)
  let K : Matrix (Fin 2) (Fin 2) ℝ := -A
  have hLMI₀ : (fromBlocks (K * Sα * Kᵀ + 1) (K * Sα) (K * Sα)ᵀ Sα).PosSemidef :=
    Matrix.posSemidef_fromBlocks_covSteering K hSα.posSemidef PosDef.one.posSemidef
  have hLMI₁ : (fromBlocks (K * 1 * Kᵀ + Sβ) (K * 1) (K * 1)ᵀ 1).PosSemidef :=
    Matrix.posSemidef_fromBlocks_covSteering K PosDef.one.posSemidef hSβ.posSemidef
  have hstep₀ : Matrix.covSteeringAffineStep A B Sα (K * Sα) (K * Sα * Kᵀ + 1) = 1 := by
    rw [Matrix.covSteeringAffineStep_mul_eq A B K hSα.posSemidef 1, Matrix.covSteeringStep_def]
    simp [B, K]
  have hstep₁ : Matrix.covSteeringAffineStep A B 1 (K * 1) (K * 1 * Kᵀ + Sβ) = Sβ := by
    rw [Matrix.covSteeringAffineStep_mul_eq A B K PosDef.one.posSemidef Sβ,
      Matrix.covSteeringStep_def]
    simp [B, K]
  exact ⟨zero_lt_one, zero_lt_one, zero_lt_two, by norm_num, hm_ne, hSα, hSβ, hnc_S, hunitA,
    hnc_A, hgram_pd, Sα, 1, Sβ, K * Sα, K * 1, K * Sα * Kᵀ + 1, K * 1 * Kᵀ + Sβ, rfl, rfl,
    hSα, PosDef.one, hSβ, hLMI₀, hLMI₁, hstep₀, hstep₁⟩

end NonVacuityBenchmark

end Papers.arxiv_2605_06391

end
