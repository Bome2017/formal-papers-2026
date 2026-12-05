module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lazarev, "A Structural
   Characterization of Entropy Functionals", arXiv:2608.13917 (v1),
   https://arxiv.org/abs/2608.13917v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QuasiArithmeticMean.Measure
public import PaperLib.InformationTheory.FDivergence.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Papers.arxiv_2608_13917.Definitions
public import Papers.arxiv_2608_13917.Postulates

import PaperLib.Analysis.QuasiArithmeticMean.Comparison
import PaperLib.Analysis.QuasiArithmeticMean.Interval
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.RadonNikodym

/-!
# f-Divergence Representations, Data Processing, and Minimum-Divergence Estimating Equations

This module formalizes Section 3.2 of Daniel Lazarev, *"A Structural Characterization of Entropy
Functionals"* (`arXiv:2608.13917v1`):

* `prop:f-divergence-representation` (`ineq:f-div-admit`): `fDivEntropyGen`,
  `strictMonoOn_t_mul_deriv_sub_of_strictConvexOn`, `prop_f_divergence_representation`,
  `divGenOfEntropyGen_fDivEntropyGen_eq`, `exists_fDivEntropyGen_iff`.
* `prop:data-processing`: `AdmissibleGen`, `fDiv_divGenOfEntropyGen_lt_top`,
  `fDiv_divGenOfEntropyGen_toReal_eq`, `genGEntropy_eq_neg_log_fDiv`,
  `admissibleGen_iff_strictConvexOn_divGen`, `dataProcessing_of_strictConvexOn_divGen`,
  `strictConvexOn_divGen_of_dataProcessing`, `prop_data_processing_tfae`, `prop_data_processing`.
* `prop:min-div-estimating`: `entropyWeight`, `fisherScore`, `generatorSign_mul_deriv_eq_abs`,
  `min_div_estimating_eq`, `min_div_estimating_eq_of_dominated`, `min_div_estimating_eq_fDiv`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_13917

universe u

/-! ### 1. Admissible Representations of f-Divergences -/

/-- Candidate entropy generators `g_{ε, c}(t) = (ε * F t + c) / t` for an $f$-divergence
generator `F` (`prop:f-divergence-representation`). -/
noncomputable def fDivEntropyGen (F : ℝ → ℝ) (ε c t : ℝ) : ℝ :=
  (ε * F t + c) / t

/-- Definitional expansion of `fDivEntropyGen`. -/
theorem fDivEntropyGen_def (F : ℝ → ℝ) (ε c t : ℝ) :
    fDivEntropyGen F ε c t = (ε * F t + c) / t := by rfl

/-- If `F` is strictly convex and differentiable on `(0, ∞)`, then `t ↦ t * deriv F t - F t`
is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_t_mul_deriv_sub_of_strictConvexOn {F : ℝ → ℝ}
    (hF_cvx : StrictConvexOn ℝ (Set.Ioi 0) F)
    (hF_diff : ∀ t > 0, DifferentiableAt ℝ F t) :
    StrictMonoOn (fun t ↦ t * deriv F t - F t) (Set.Ioi 0) := by
  intro s hs t ht hst
  have hsl := hF_cvx.slope_lt_deriv hs ht hst (hF_diff t ht)
  rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hst)] at hsl
  have hderiv := hF_cvx.strictMonoOn_deriv hF_diff hs ht hst
  have h1 : 0 < s * (deriv F t - deriv F s) := mul_pos hs (sub_pos.mpr hderiv)
  linarith

private lemma strictConvexOn_add_linear {I : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ I f) (a b : ℝ) :
    StrictConvexOn ℝ I (fun t ↦ f t + (a * t + b)) := by
  refine ⟨hf.1, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
  have hlt := hf.2 hx hy hxy hu hv huv
  simp only [smul_eq_mul] at hlt ⊢
  have hlin : a * (u * x + v * y) + b = u * (a * x + b) + v * (a * y + b) := by
    linear_combination -b * huv
  linarith

private lemma deriv_mul_fDivEntropyGen {F : ℝ → ℝ} {ε c t : ℝ}
    (hε : ε = 1 ∨ ε = -1) (ht : 0 < t) (hFt : DifferentiableAt ℝ F t) :
    HasDerivAt (fun s ↦ ε * fDivEntropyGen F ε c s)
      ((t * deriv F t - F t - ε * c) / t ^ 2) t := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h_div := (hFt.hasDerivAt.add_const (ε * c)).div (hasDerivAt_id' t) ht.ne'
  have h_eq : (fun s ↦ ε * fDivEntropyGen F ε c s) = fun s ↦ (F s + ε * c) / s := by
    ext s; rw [fDivEntropyGen_def, mul_div_assoc', mul_add, ← mul_assoc, hε2, one_mul]
  rw [h_eq]
  convert h_div using 1
  ring

/-- **Proposition `prop:f-divergence-representation`**: for strictly convex `F` differentiable on
`(0, ∞)` with `F 1 = 0`, `ε ∈ {1, -1}`, and `c : ℝ`, `k := fun t ↦ ε * fDivEntropyGen F ε c t`
is strictly increasing on `(0, ∞)` with `t ↦ k t⁻¹` strictly convex on `(0, ∞)` iff
`∀ t > 0, ε * c < t * deriv F t - F t`, and `∀ t > 0, ε * (t * g_{ε,c}(t) - g_{ε,c}(1)) = F t`.
-/
theorem prop_f_divergence_representation {F : ℝ → ℝ}
    (hF_diff : DifferentiableOn ℝ F (Set.Ioi 0))
    (hF_cvx : StrictConvexOn ℝ (Set.Ioi 0) F) (hF1 : F 1 = 0)
    (c ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    let k := fun t ↦ ε * fDivEntropyGen F ε c t
    ((StrictMonoOn k (Set.Ioi 0) ∧
        StrictConvexOn ℝ (Set.Ioi 0) (fun t ↦ k t⁻¹)) ↔
      ∀ t > 0, ε * c < t * deriv F t - F t) ∧
    (∀ t > 0, ε * (t * fDivEntropyGen F ε c t - fDivEntropyGen F ε c 1) = F t) := by
  intro k
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hF_da : ∀ t > 0, DifferentiableAt ℝ F t := fun t ht ↦
    hF_diff.differentiableAt (Ioi_mem_nhds ht)
  have hk_cvx : StrictConvexOn ℝ (Set.Ioi 0) (fun t ↦ k t⁻¹) := by
    have hsum := strictConvexOn_add_linear ((strictConvexOn_perspective_iff F).mp hF_cvx) (ε * c) 0
    refine hsum.congr fun t _ ↦ ?_
    dsimp only [k]
    rw [fDivEntropyGen_def, div_inv_eq_mul]
    linear_combination -t * F t⁻¹ * hε2
  have hk_cont : ContinuousOn k (Set.Ioi 0) :=
    continuousOn_const.mul <| ((continuousOn_const.mul hF_diff.continuousOn).add
      continuousOn_const).div continuousOn_id fun _ ht ↦ ne_of_gt ht
  have hk_mono_iff : StrictMonoOn k (Set.Ioi 0) ↔ ∀ t > 0, ε * c < t * deriv F t - F t := by
    constructor
    · intro hk_mono t ht
      have hs : 0 < t / 2 := half_pos ht
      have hnn : 0 ≤ deriv k (t / 2) := by
        rw [← derivWithin_of_isOpen isOpen_Ioi hs]
        exact hk_mono.monotoneOn.derivWithin_nonneg
      rw [(deriv_mul_fDivEntropyGen hε hs (hF_da (t / 2) hs)).deriv] at hnn
      have hnum : 0 ≤ (t / 2) * deriv F (t / 2) - F (t / 2) - ε * c := by
        have hpos : 0 < (t / 2) ^ 2 := sq_pos_of_pos hs
        exact (div_nonneg_iff.mp hnn).resolve_right (fun h ↦ by linarith) |>.1
      exact (show ε * c ≤ (t / 2) * deriv F (t / 2) - F (t / 2) by linarith).trans_lt
        (strictMonoOn_t_mul_deriv_sub_of_strictConvexOn hF_cvx hF_da hs ht (half_lt_self ht))
    · intro hcond
      refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hk_cont fun t ht ↦ ?_
      rw [interior_Ioi] at ht
      rw [(deriv_mul_fDivEntropyGen hε ht (hF_da t ht)).deriv]
      exact div_pos (sub_pos.mpr (hcond t ht)) (sq_pos_of_pos ht)
  refine ⟨⟨fun h ↦ hk_mono_iff.mp h.1, fun h ↦ ⟨hk_mono_iff.mpr h, hk_cvx⟩⟩, fun t ht ↦ ?_⟩
  rw [fDivEntropyGen_def, fDivEntropyGen_def, hF1, mul_zero, zero_add, div_one,
    mul_div_cancel₀ _ ht.ne']
  rcases hε with rfl | rfl <;> ring

/-- When `k := fun t ↦ ε * fDivEntropyGen F ε c t` is strictly increasing on `(0, ∞)` and
`F 1 = 0`, the induced divergence generator `divGenOfEntropyGen k` recovers `F` on `(0, ∞)`. -/
theorem divGenOfEntropyGen_fDivEntropyGen_eq {F : ℝ → ℝ} (hF1 : F 1 = 0) (c ε : ℝ)
    (hε : ε = 1 ∨ ε = -1)
    (hk : StrictMonoOn (fun t ↦ ε * fDivEntropyGen F ε c t) (Set.Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    divGenOfEntropyGen (fun s ↦ ε * fDivEntropyGen F ε c s) t = F t := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [divGenOfEntropyGen_def, generatorSign_of_strictMonoOn hk, one_mul, fDivEntropyGen_def,
    fDivEntropyGen_def, hF1, mul_zero, zero_add, div_one, mul_left_comm, mul_div_cancel₀ _ ht.ne',
    mul_add, ← mul_assoc, hε2, one_mul, add_sub_cancel_right]

/-- Existence of an increasing admissible entropy-generator representation `k = ε * g_{ε,c}`
for `F` is equivalent to `t ↦ t * deriv F t - F t` being bounded below on `(0, ∞)`
(`ineq:f-div-admit`). -/
theorem exists_fDivEntropyGen_iff {F : ℝ → ℝ}
    (hF_diff : DifferentiableOn ℝ F (Set.Ioi 0))
    (hF_cvx : StrictConvexOn ℝ (Set.Ioi 0) F) (hF1 : F 1 = 0) :
    (∃ ε ∈ ({1, -1} : Set ℝ), ∃ c : ℝ,
      let k := fun t ↦ ε * fDivEntropyGen F ε c t
      StrictMonoOn k (Set.Ioi 0) ∧
        StrictConvexOn ℝ (Set.Ioi 0) (fun t ↦ k t⁻¹)) ↔
      BddBelow ((fun t ↦ t * deriv F t - F t) '' Set.Ioi 0) := by
  constructor
  · rintro ⟨ε, hε, c, hk⟩
    have hcond :=
      (prop_f_divergence_representation hF_diff hF_cvx hF1 c ε (by simpa using hε)).1.mp hk
    exact ⟨ε * c, by rintro y ⟨t, ht, rfl⟩; exact (hcond t ht).le⟩
  · rintro ⟨M, hM⟩
    refine ⟨1, by simp, M - 1, ?_⟩
    exact (prop_f_divergence_representation hF_diff hF_cvx hF1 (M - 1) 1 (Or.inl rfl)).1.mpr
      fun t ht ↦ by have := hM ⟨t, ht, rfl⟩; linarith

/-! ### 2. f-Divergence Bridge and Data-Processing Equivalence (`prop:data-processing`) -/

/-- Generator admissibility predicate (`thm:ent-admit`, `prop:data-processing`): `g` is either
strictly increasing on `(0, ∞)` with `t ↦ g t⁻¹` strictly convex, or strictly decreasing on
`(0, ∞)` with `t ↦ g t⁻¹` strictly concave. -/
def AdmissibleGen (g : ℝ → ℝ) : Prop :=
  (StrictMonoOn g (Set.Ioi 0) ∧ StrictConvexOn ℝ (Set.Ioi 0) (fun t ↦ g t⁻¹)) ∨
    (StrictAntiOn g (Set.Ioi 0) ∧ StrictConcaveOn ℝ (Set.Ioi 0) (fun t ↦ g t⁻¹))

/-- Definitional expansion of `AdmissibleGen`. -/
theorem admissibleGen_def (g : ℝ → ℝ) :
    AdmissibleGen g =
      ((StrictMonoOn g (Set.Ioi 0) ∧ StrictConvexOn ℝ (Set.Ioi 0) (fun t ↦ g t⁻¹)) ∨
        (StrictAntiOn g (Set.Ioi 0) ∧ StrictConcaveOn ℝ (Set.Ioi 0) (fun t ↦ g t⁻¹))) := by rfl

/-- `AdmissibleGen g` for a strictly increasing generator `g`. -/
theorem admissibleGen_of_strictMonoOn {g : ℝ → ℝ} (hg : StrictMonoOn g (Set.Ioi 0)) :
    AdmissibleGen g ↔ StrictConvexOn ℝ (Set.Ioi 0) (fun t ↦ g t⁻¹) := by
  rw [admissibleGen_def]
  constructor
  · rintro (⟨_, hcvx⟩ | ⟨hdec, _⟩)
    · exact hcvx
    · exact absurd (hdec zero_lt_one zero_lt_two one_lt_two)
        (not_lt.mpr (hg zero_lt_one zero_lt_two one_lt_two).le)
  · intro hcvx
    exact Or.inl ⟨hg, hcvx⟩

/-- `AdmissibleGen g` for a strictly decreasing generator `g`. -/
theorem admissibleGen_of_strictAntiOn {g : ℝ → ℝ} (hg : StrictAntiOn g (Set.Ioi 0)) :
    AdmissibleGen g ↔ StrictConcaveOn ℝ (Set.Ioi 0) (fun t ↦ g t⁻¹) := by
  rw [admissibleGen_def]
  constructor
  · rintro (⟨hinc, _⟩ | ⟨_, hccv⟩)
    · exact absurd (hg zero_lt_one zero_lt_two one_lt_two)
        (not_lt.mpr (hinc zero_lt_one zero_lt_two one_lt_two).le)
    · exact hccv
  · intro hccv
    exact Or.inr ⟨hg, hccv⟩

/-- Any admissible generator is strictly monotone on `(0, ∞)`. -/
theorem admissibleGen_strictMonoOn_or_strictAntiOn {g : ℝ → ℝ} (hg : AdmissibleGen g) :
    StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0) := by
  rw [admissibleGen_def] at hg
  exact hg.imp And.left And.left

/-- On strictly monotone generators, `AdmissibleGen g` agrees with the branch-by-monotonicity
strict convexity/concavity condition. -/
theorem admissibleGen_iff_ite {g : ℝ → ℝ}
    (hg : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0)) :
    AdmissibleGen g ↔
      @ite Prop (StrictMonoOn g (Set.Ioi 0)) (Classical.propDecidable _)
        (StrictConvexOn ℝ (Set.Ioi 0) (fun t ↦ g t⁻¹))
        (StrictConcaveOn ℝ (Set.Ioi 0) (fun t ↦ g t⁻¹)) := by
  rcases hg with hinc | hdec
  · rw [admissibleGen_of_strictMonoOn hinc]
    exact (eq_iff_iff.mp ((@ite_eq_left_iff Prop (StrictMonoOn g (Set.Ioi 0))
      (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hinc h)).symm
  · have hnot : ¬ StrictMonoOn g (Set.Ioi 0) := fun hm ↦
      absurd (hdec zero_lt_one zero_lt_two one_lt_two)
        (not_lt.mpr (hm zero_lt_one zero_lt_two one_lt_two).le)
    rw [admissibleGen_of_strictAntiOn hdec]
    exact (eq_iff_iff.mp ((@ite_eq_right_iff Prop (StrictMonoOn g (Set.Ioi 0))
      (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hnot)).symm

/-- The non-monotone generator `g(t) = -(t⁻¹ - 1)^2` is not admissible even though `t ↦ g t⁻¹` is
strictly concave on `(0, ∞)`. -/
theorem not_admissibleGen_neg_inv_sub_one_sq :
    ¬ AdmissibleGen (fun t : ℝ ↦ -(t⁻¹ - 1) ^ 2) := by
  intro hadm
  rcases admissibleGen_strictMonoOn_or_strictAntiOn hadm with hinc | hdec
  · have hlt := hinc zero_lt_one zero_lt_two one_lt_two
    dsimp only at hlt
    norm_num at hlt
  · have hlt := hdec (show (0 : ℝ) < 1 / 2 by norm_num) zero_lt_one
      (show (1 / 2 : ℝ) < 1 by norm_num)
    dsimp only at hlt
    norm_num at hlt

section FormulaHelpers

private lemma divGenOfEntropyGen_one (g : ℝ → ℝ) : divGenOfEntropyGen g 1 = 0 := by
  rw [divGenOfEntropyGen_def, one_mul, sub_self, mul_zero]

private lemma generatorSign_sq (g : ℝ → ℝ) : generatorSign g * generatorSign g = 1 := by
  rw [generatorSign_def]; split_ifs <;> norm_num

private lemma generatorSign_ne_zero (g : ℝ → ℝ) : generatorSign g ≠ 0 := by
  rw [generatorSign_def]; split_ifs <;> norm_num

private lemma ae_pos_toReal_rnDeriv {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) :
    ∀ᵐ x ∂Q, 0 < (P.rnDeriv Q x).toReal := by
  filter_upwards [hQP (Measure.rnDeriv_pos hPQ), Measure.rnDeriv_lt_top P Q] with x hx0 hxtop
  exact ENNReal.toReal_pos hx0.ne' hxtop.ne

private lemma measurable_piecewise_Ioi {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ioi 0)) :
    Measurable (fun t : ℝ ↦ if 0 < t then g t else 0) :=
  hg.measurable_piecewise continuousOn_const measurableSet_Ioi

private lemma integrable_divGen_of_integrable_g {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) {g : ℝ → ℝ} (hg_int : Integrable (fun x ↦ g (P.rnDeriv Q x).toReal) P) :
    Integrable (fun x ↦ divGenOfEntropyGen g (P.rnDeriv Q x).toReal) Q := by
  have hsub : Integrable (fun x ↦ (P.rnDeriv Q x).toReal * g (P.rnDeriv Q x).toReal - g 1) Q :=
    ((integrable_toReal_rnDeriv_mul_iff hPQ).mpr hg_int).sub (integrable_const (g 1))
  simpa only [divGenOfEntropyGen_def] using hsub.const_mul (generatorSign g)

private lemma fDiv_divGen_eq_ofReal_and_integral {X : Type*} [MeasurableSpace X]
    {g : ℝ → ℝ} {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) (hF_cvx : ConvexOn ℝ (Set.Ioi 0) (divGenOfEntropyGen g))
    (hg_int : Integrable (fun x ↦ g (P.rnDeriv Q x).toReal) P) :
    let val := generatorSign g * (∫ x, g (P.rnDeriv Q x).toReal ∂P - g 1)
    fDiv (divGenOfEntropyGen g) P Q = ENNReal.ofReal val ∧
      0 ≤ val ∧ ∫ x, divGenOfEntropyGen g (P.rnDeriv Q x).toReal ∂Q = val := by
  intro val
  set F := divGenOfEntropyGen g
  have hF1 : F 1 = 0 := divGenOfEntropyGen_one g
  set a := fDivSubgrad F
  have hF_int : Integrable (fun x ↦ F (P.rnDeriv Q x).toReal) Q :=
    integrable_divGen_of_integrable_g hPQ hg_int
  have ha_int : Integrable (fun x ↦ a * ((P.rnDeriv Q x).toReal - 1)) Q :=
    (Measure.integrable_toReal_rnDeriv.sub (integrable_const 1)).const_mul a
  have hdiff_int : Integrable (fun x ↦ F (P.rnDeriv Q x).toReal -
      a * ((P.rnDeriv Q x).toReal - 1)) Q := hF_int.sub ha_int
  have h_nn : 0 ≤ᵐ[Q] fun x ↦ F (P.rnDeriv Q x).toReal - a * ((P.rnDeriv Q x).toReal - 1) := by
    filter_upwards [ae_pos_toReal_rnDeriv hPQ hQP] with x hx
    exact sub_nonneg.mpr (fDivSubgrad_spec hF_cvx hF1 hx)
  have ha_zero : ∫ x, a * ((P.rnDeriv Q x).toReal - 1) ∂Q = 0 := by
    rw [integral_const_mul, integral_sub Measure.integrable_toReal_rnDeriv (integrable_const 1),
      Measure.integral_toReal_rnDeriv hPQ, integral_const, smul_eq_mul, mul_one, probReal_univ,
      probReal_univ, sub_self, mul_zero]
  have hF_eq : ∫ x, F (P.rnDeriv Q x).toReal ∂Q = val := by
    simp_rw [F, divGenOfEntropyGen_def, val]
    rw [integral_const_mul, integral_sub ((integrable_toReal_rnDeriv_mul_iff hPQ).mpr hg_int)
      (integrable_const (g 1)), integral_toReal_rnDeriv_mul hPQ, integral_const, smul_eq_mul,
      probReal_univ, one_mul]
  have h_int_eq : ∫ x, (F (P.rnDeriv Q x).toReal - a * ((P.rnDeriv Q x).toReal - 1)) ∂Q = val := by
    rw [integral_sub hF_int ha_int, ha_zero, sub_zero, hF_eq]
  have hae : (fun x ↦ fDivIntegrand F (P.rnDeriv Q x).toReal) =ᵐ[Q]
      fun x ↦ ENNReal.ofReal (F (P.rnDeriv Q x).toReal - a * ((P.rnDeriv Q x).toReal - 1)) := by
    filter_upwards [ae_pos_toReal_rnDeriv hPQ hQP] with x hx
    rw [fDivIntegrand_def, fDivShifted_of_pos F a hx]
  refine ⟨?_, h_int_eq ▸ integral_nonneg_of_ae h_nn, hF_eq⟩
  rw [fDiv_of_ac F hPQ, lintegral_congr_ae hae,
    ← ofReal_integral_eq_lintegral_ofReal hdiff_int h_nn, h_int_eq]

end FormulaHelpers

/-- Finiteness of `fDiv (divGenOfEntropyGen g) P Q` when `g ∘ (dP/dQ)` is `P`-integrable. -/
theorem fDiv_divGenOfEntropyGen_lt_top {X : Type*} [MeasurableSpace X]
    {g : ℝ → ℝ} {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) (hF_cvx : ConvexOn ℝ (Set.Ioi 0) (divGenOfEntropyGen g))
    (hg_int : Integrable (fun x ↦ g (P.rnDeriv Q x).toReal) P) :
    fDiv (divGenOfEntropyGen g) P Q < ⊤ := by
  rw [(fDiv_divGen_eq_ofReal_and_integral hPQ hQP hF_cvx hg_int).1]
  exact ENNReal.ofReal_lt_top

/-- Formula for `(fDiv (divGenOfEntropyGen g) P Q).toReal` (`prop:data-processing`, L1003-1011). -/
theorem fDiv_divGenOfEntropyGen_toReal_eq {X : Type*} [MeasurableSpace X]
    {g : ℝ → ℝ} {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) (hF_cvx : ConvexOn ℝ (Set.Ioi 0) (divGenOfEntropyGen g))
    (hg_int : Integrable (fun x ↦ g (P.rnDeriv Q x).toReal) P) :
    (fDiv (divGenOfEntropyGen g) P Q).toReal =
      generatorSign g * (∫ x, g (P.rnDeriv Q x).toReal ∂P - g 1) := by
  obtain ⟨hfdiv, hnn, _⟩ := fDiv_divGen_eq_ofReal_and_integral hPQ hQP hF_cvx hg_int
  rw [hfdiv, ENNReal.toReal_ofReal hnn]

/-- Exact representation of `genGEntropy g P Q` in terms of `fDiv (divGenOfEntropyGen g) P Q`
(`prop:data-processing`, L1003-1011). -/
theorem genGEntropy_eq_neg_log_fDiv {X : Type*} [MeasurableSpace X]
    {g : ℝ → ℝ} {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) (hF_cvx : ConvexOn ℝ (Set.Ioi 0) (divGenOfEntropyGen g))
    (hg_int : Integrable (fun x ↦ g (P.rnDeriv Q x).toReal) P) :
    genGEntropy g P Q =
      -Real.log (Real.invOnSet g (Set.Ioi 0)
        (g 1 + generatorSign g * (fDiv (divGenOfEntropyGen g) P Q).toReal)) := by
  have hnorm : (fun x ↦ g (normRnDeriv P Q x)) = fun x ↦ g (P.rnDeriv Q x).toReal := by
    ext x; rw [normRnDeriv_def, probReal_univ, inv_one, one_mul]
  rw [genGEntropy_def, quasiArithmeticMean_def, probReal_univ, inv_one, one_mul, hnorm,
    fDiv_divGenOfEntropyGen_toReal_eq hPQ hQP hF_cvx hg_int, ← mul_assoc, generatorSign_sq,
    one_mul, add_sub_cancel]

/-- Equivalence `(1) ↔ (2)` in `prop:data-processing`: a strictly monotone generator `g` is
admissible iff `divGenOfEntropyGen g` is strictly convex on `(0, ∞)`. -/
theorem admissibleGen_iff_strictConvexOn_divGen {g : ℝ → ℝ}
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0)) :
    AdmissibleGen g ↔ StrictConvexOn ℝ (Set.Ioi 0) (divGenOfEntropyGen g) := by
  have hcongr : Set.EqOn (fun t ↦ t * g t⁻¹⁻¹) (fun t ↦ t * g t) (Set.Ioi 0) :=
    fun t _ ↦ by simp only [inv_inv]
  by_cases hinc : StrictMonoOn g (Set.Ioi 0)
  · rw [admissibleGen_of_strictMonoOn hinc, strictConvexOn_perspective_iff (fun t ↦ g t⁻¹)]
    constructor
    · intro h
      refine (strictConvexOn_add_linear (h.congr fun t ht ↦ hcongr ht) 0 (-g 1)).congr fun t _ ↦ ?_
      rw [divGenOfEntropyGen_def, generatorSign_of_strictMonoOn hinc]; ring
    · intro h
      refine ((strictConvexOn_add_linear h 0 (g 1)).congr fun t _ ↦ ?_).congr fun t ht ↦
        (hcongr ht).symm
      rw [divGenOfEntropyGen_def, generatorSign_of_strictMonoOn hinc]; ring
  · have hdec : StrictAntiOn g (Set.Ioi 0) := hg_mono.resolve_left hinc
    rw [admissibleGen_of_strictAntiOn hdec, strictConcaveOn_perspective_iff (fun t ↦ g t⁻¹)]
    constructor
    · intro h
      refine (strictConvexOn_add_linear (h.congr fun t ht ↦ hcongr ht).neg 0 (g 1)).congr
        fun t _ ↦ ?_
      simp only [Pi.neg_apply, divGenOfEntropyGen_def, generatorSign_of_strictAntiOn hdec]; ring
    · intro h
      have hneg : StrictConvexOn ℝ (Set.Ioi 0) (fun t ↦ -(t * g t)) := by
        refine (strictConvexOn_add_linear h 0 (-g 1)).congr fun t _ ↦ ?_
        dsimp only
        rw [divGenOfEntropyGen_def, generatorSign_of_strictAntiOn hdec]; ring
      exact hneg.neg.congr fun t ht ↦ by simp only [Pi.neg_apply, neg_neg, hcongr ht]

section DataProcessingHelpers

private lemma strictConvexOn_Ioi_rightDeriv_support {F : ℝ → ℝ}
    (hF : StrictConvexOn ℝ (Set.Ioi 0) F) :
    let ϕ : ℝ → ℝ := fun s ↦ derivWithin F (Set.Ioi s) s
    MonotoneOn ϕ (Set.Ioi 0) ∧
      (∀ {s r : ℝ}, 0 < s → 0 < r → F s + ϕ s * (r - s) ≤ F r) ∧
      (∀ {s r : ℝ}, 0 < s → 0 < r → r ≠ s → F s + ϕ s * (r - s) < F r) := by
  intro ϕ
  have hmono : MonotoneOn ϕ (Set.Ioi 0) := by
    simpa only [interior_Ioi] using hF.convexOn.monotoneOn_rightDeriv
  have hstrict : ∀ {s r : ℝ}, 0 < s → 0 < r → r ≠ s → F s + ϕ s * (r - s) < F r := by
    intro s r hs hr hrs
    have hs_int : s ∈ interior (Set.Ioi (0 : ℝ)) := by simpa using hs
    rcases lt_or_gt_of_ne hrs with hlt | hgt
    · let z := (r + s) / 2
      have hz : z ∈ Set.Ioi (0 : ℝ) := show 0 < (r + s) / 2 by positivity
      have hrz : r < z := by dsimp only [z]; linarith
      have hzs_lt : z < s := by dsimp only [z]; linarith
      have h1 := hF.secant_strict_mono hs hr hz hlt.ne hzs_lt.ne hrz
      have h2 := hF.convexOn.slope_le_leftDeriv_of_mem_interior hz hs_int hzs_lt
      have hzs : (F z - F s) / (z - s) = slope F z s := by
        rw [slope_def_field, ← neg_div_neg_eq, neg_sub, neg_sub]
      have hsl := h1.trans_le ((hzs ▸ h2).trans
        (hF.convexOn.leftDeriv_le_rightDeriv_of_mem_interior hs_int))
      rw [div_lt_iff_of_neg (sub_neg.mpr hlt)] at hsl
      linarith
    · let z := (s + r) / 2
      have hz : z ∈ Set.Ioi (0 : ℝ) := show 0 < (s + r) / 2 by positivity
      have hsz : s < z := by dsimp only [z]; linarith
      have hzr : z < r := by dsimp only [z]; linarith
      have h1 := hF.convexOn.rightDeriv_le_slope_of_mem_interior hs_int hz hsz
      rw [slope_def_field] at h1
      have h2 := hF.secant_strict_mono hs hz hr hsz.ne' hgt.ne' hzr
      have hsl := h1.trans_lt h2
      rw [lt_div_iff₀ (sub_pos.mpr hgt)] at hsl
      linarith
  refine ⟨hmono, fun {s r} hs hr ↦ ?_, hstrict⟩
  rcases eq_or_ne r s with rfl | hrs
  · simp
  · exact (hstrict hs hr hrs).le

private lemma integrable_g_comp_kernel_of_fDiv_lt_top {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ioi 0)) {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (hF_cvx : ConvexOn ℝ (Set.Ioi 0) (divGenOfEntropyGen g))
    (hg_int : Integrable (fun x ↦ g (P.rnDeriv Q x).toReal) P)
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    Integrable (fun y ↦ g ((κ ∘ₘ P).rnDeriv (κ ∘ₘ Q) y).toReal) (κ ∘ₘ P) := by
  set P' := κ ∘ₘ P
  set Q' := κ ∘ₘ Q
  have hP'Q' : P' ≪ Q' := hPQ.comp_right κ
  have hQ'P' : Q' ≪ P' := hQP.comp_right κ
  set F := divGenOfEntropyGen g
  have hF1 : F 1 = 0 := divGenOfEntropyGen_one g
  set a := fDivSubgrad F
  have hfdiv_lt : fDiv F P' Q' < ⊤ :=
    (fDiv_comp_right_le hF_cvx hF1 P Q κ).trans_lt
      (fDiv_divGenOfEntropyGen_lt_top hPQ hQP hF_cvx hg_int)
  rw [fDiv_of_ac F hP'Q'] at hfdiv_lt
  let g₀ : ℝ → ℝ := fun t ↦ if 0 < t then g t else 0
  let R' : Y → ℝ := fun y ↦ (P'.rnDeriv Q' y).toReal
  have hR'_meas : Measurable R' := (P'.measurable_rnDeriv Q').ennreal_toReal
  let h : Y → ℝ := fun y ↦ generatorSign g * (R' y * g₀ (R' y) - g 1) - a * (R' y - 1)
  have hh_meas : Measurable h :=
    (measurable_const.mul ((hR'_meas.mul ((measurable_piecewise_Ioi hg_cont).comp hR'_meas)).sub
      measurable_const)).sub (measurable_const.mul (hR'_meas.sub measurable_const))
  have hpos : ∀ᵐ y ∂Q', 0 < R' y := ae_pos_toReal_rnDeriv hP'Q' hQ'P'
  have hh_nn : ∀ᵐ y ∂Q', 0 ≤ h y := by
    filter_upwards [hpos] with y hy
    have hspec := fDivSubgrad_spec hF_cvx hF1 hy
    dsimp only [F] at hspec; rw [divGenOfEntropyGen_def] at hspec
    dsimp only [h, g₀]; rw [ite_eq_left_iff.mpr fun hn ↦ absurd hy hn]; linarith
  have hh_ofReal : (fun y ↦ ENNReal.ofReal (h y)) =ᵐ[Q'] fun y ↦ fDivIntegrand F (R' y) := by
    filter_upwards [hpos] with y hy
    rw [fDivIntegrand_def, fDivShifted_of_pos F a hy]
    dsimp only [h, F, g₀]
    rw [divGenOfEntropyGen_def, ite_eq_left_iff.mpr fun hn ↦ absurd hy hn]
  have h_fin : HasFiniteIntegral h Q' := by
    rw [HasFiniteIntegral]
    have heq : (fun y ↦ (‖h y‖ₑ : ℝ≥0∞)) =ᵐ[Q'] fun y ↦ fDivIntegrand F (R' y) := by
      filter_upwards [hh_nn, hh_ofReal] with y hy_nn hy_eq
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hy_nn, hy_eq]
    rwa [lintegral_congr_ae heq]
  have hh_int : Integrable h Q' := ⟨hh_meas.aestronglyMeasurable, h_fin⟩
  have ha_int : Integrable (fun y ↦ a * (R' y - 1)) Q' :=
    (Measure.integrable_toReal_rnDeriv.sub (integrable_const 1)).const_mul a
  have hF0_int : Integrable (fun y ↦ generatorSign g * (R' y * g₀ (R' y) - g 1)) Q' :=
    (hh_int.add ha_int).congr (Eventually.of_forall fun y ↦ by dsimp only [Pi.add_apply, h]; ring)
  have h1 : Integrable (fun y ↦ R' y * g₀ (R' y) - g 1) Q' :=
    (hF0_int.const_mul (generatorSign g)).congr (Eventually.of_forall fun y ↦ by
      dsimp only; rw [← mul_assoc, generatorSign_sq, one_mul])
  have hmul0_int : Integrable (fun y ↦ R' y * g₀ (R' y)) Q' :=
    (h1.add (integrable_const (g 1))).congr (Eventually.of_forall fun y ↦ by simp)
  exact (integrable_toReal_rnDeriv_mul_iff hP'Q').mp
    (hmul0_int.congr (hpos.mono fun y hy ↦ by
      dsimp only [g₀]; rw [ite_eq_left_iff.mpr fun hn ↦ absurd hy hn]))

private lemma ae_eq_condExp_of_strictConvexOn_integral_eq
    {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    (M : @Measure Ω m₀) [IsProbabilityMeasure M]
    {F : ℝ → ℝ} (hF : StrictConvexOn ℝ (Set.Ioi 0) F)
    {R S : Ω → ℝ} (hR_int : Integrable R M) (hS_eq : S = M[R | m])
    (hR_pos : ∀ᵐ z ∂M, 0 < R z) (hS_pos : ∀ᵐ z ∂M, 0 < S z)
    (hFR_int : Integrable (fun z ↦ F (R z)) M)
    (hFS_int : Integrable (fun z ↦ F (S z)) M)
    (hint_eq : ∫ z, F (S z) ∂M = ∫ z, F (R z) ∂M) :
    R =ᵐ[M] S := by
  have hS_sm : StronglyMeasurable[m] S := hS_eq ▸ stronglyMeasurable_condExp
  have hS_int : Integrable S M := hS_eq ▸ integrable_condExp
  have hD_int : Integrable (fun z ↦ F (R z) - F (S z)) M := hFR_int.sub hFS_int
  set ϕ : ℝ → ℝ := fun s ↦ derivWithin F (Set.Ioi s) s
  obtain ⟨hϕ_mono, hϕ_le, hϕ_lt⟩ := strictConvexOn_Ioi_rightDeriv_support hF
  let clamp : ℕ → ℝ → ℝ := fun n t ↦ ϕ (max (n + 1 : ℝ)⁻¹ (min t (n + 1 : ℝ)))
  have h_ab (n : ℕ) : (0 : ℝ) < (n + 1 : ℝ)⁻¹ ∧ (n + 1 : ℝ)⁻¹ ≤ (n + 1 : ℝ) := by
    have hn1 : (1 : ℝ) ≤ n + 1 := by linarith
    exact ⟨inv_pos.mpr (by positivity), (inv_le_one_of_one_le₀ hn1).trans hn1⟩
  have hclamp_mono (n : ℕ) : Monotone (clamp n) := fun x y hxy ↦
    hϕ_mono ((h_ab n).1.trans_le (le_max_left _ _)) ((h_ab n).1.trans_le (le_max_left _ _))
      (max_le_max_left _ (min_le_min_right _ hxy))
  have hclamp_bd (n : ℕ) (t : ℝ) : ‖clamp n t‖ ≤ max |ϕ (n + 1 : ℝ)⁻¹| |ϕ (n + 1 : ℝ)| := by
    rw [Real.norm_eq_abs]
    exact abs_le_max_abs_abs
      (hϕ_mono (h_ab n).1 ((h_ab n).1.trans_le (le_max_left _ _)) (le_max_left _ _))
      (hϕ_mono ((h_ab n).1.trans_le (le_max_left _ _)) ((h_ab n).1.trans_le (h_ab n).2)
        (max_le (h_ab n).2 (min_le_right _ _)))
  let A : ℕ → Set Ω := fun n ↦ {z | (n + 1 : ℝ)⁻¹ ≤ S z ∧ S z ≤ (n + 1 : ℝ)}
  have hA_meas (n : ℕ) : MeasurableSet[m] (A n) :=
    (measurableSet_le measurable_const hS_sm.measurable).inter
      (measurableSet_le hS_sm.measurable measurable_const)
  have hA_ev (z : Ω) (hzS : 0 < S z) : ∃ N : ℕ, ∀ n ≥ N, z ∈ A n := by
    obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hzS
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt (S z)
    refine ⟨max n₁ n₂, fun n hn ↦ ⟨?_, ?_⟩⟩
    · have hle : (n₁ + 1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ (le_of_max_le_left hn)
      exact (inv_anti₀ (by positivity) hle).trans (by simpa [one_div] using hn₁.le)
    · have hle : (n₂ : ℝ) ≤ n + 1 := by
        exact_mod_cast (le_of_max_le_right hn).trans (Nat.le_succ n)
      exact hn₂.le.trans hle
  have h_sub : ∀ (n : ℕ) (B : Set Ω), MeasurableSet[m] B → B ⊆ A n →
      (0 ≤ ∫ z in B, (F (R z) - F (S z)) ∂M) ∧
        (∫ z in B, (F (R z) - F (S z)) ∂M = 0 → ∀ᵐ z ∂M, z ∈ B → R z = S z) := by
    intro n B hB hBA
    have hB0 : MeasurableSet B := hm _ hB
    let ψ : Ω → ℝ := B.indicator (fun z ↦ clamp n (S z))
    let err : Ω → ℝ := fun z ↦ B.indicator (fun z ↦ F (R z) - F (S z)) z - ψ z * (R z - S z)
    have hψ_sm : StronglyMeasurable[m] ψ :=
      ((hclamp_mono n).measurable.comp hS_sm.measurable).stronglyMeasurable.indicator hB
    have hψ_bd : ∀ z, ‖ψ z‖ ≤ max |ϕ (n + 1 : ℝ)⁻¹| |ϕ (n + 1 : ℝ)| := fun z ↦ by
      dsimp only [ψ]; by_cases hz : z ∈ B
      · rw [Set.indicator_of_mem hz]; exact hclamp_bd n (S z)
      · rw [Set.indicator_of_notMem hz, norm_zero]; positivity
    have hψ_int : Integrable (fun z ↦ ψ z * (R z - S z)) M :=
      (hR_int.sub hS_int).bdd_mul (hψ_sm.mono hm).aestronglyMeasurable (Eventually.of_forall hψ_bd)
    have hint_ψ : ∫ z, ψ z * (R z - S z) ∂M = 0 := by
      have hpull := condExp_stronglyMeasurable_mul_of_bound hm hψ_sm (hR_int.sub hS_int)
        (max |ϕ (n + 1 : ℝ)⁻¹| |ϕ (n + 1 : ℝ)|) (Eventually.of_forall hψ_bd)
      have hdiff : M[R - S | m] =ᵐ[M] 0 := by
        refine (condExp_sub hR_int hS_int m).trans ?_
        rw [← hS_eq, condExp_of_stronglyMeasurable hm hS_sm hS_int]
        exact Eventually.of_forall fun z ↦ by simp
      rw [← integral_condExp hm]
      refine (integral_congr_ae ?_).trans (integral_zero (α := Ω) (G := ℝ) (μ := M))
      filter_upwards [hpull, hdiff] with z hz1 hz2
      change M[ψ * (R - S) | m] z = 0
      rw [hz1]; change ψ z * M[R - S | m] z = 0; rw [hz2, Pi.zero_apply, mul_zero]
    have herr_int : Integrable err M := (hD_int.indicator hB0).sub hψ_int
    have herr_eq : ∫ z, err z ∂M = ∫ z in B, (F (R z) - F (S z)) ∂M := by
      rw [integral_sub (hD_int.indicator hB0) hψ_int, hint_ψ, sub_zero, integral_indicator hB0]
    have herr_nn : ∀ᵐ z ∂M, 0 ≤ err z := by
      filter_upwards [hR_pos] with z hzR
      by_cases hz : z ∈ B
      · have hzA := hBA hz
        have hSz : 0 < S z := (h_ab n).1.trans_le hzA.1
        have hce : clamp n (S z) = ϕ (S z) := by
          dsimp only [clamp]; rw [min_eq_left hzA.2, max_eq_right hzA.1]
        dsimp only [err, ψ]; rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, hce]
        linarith [hϕ_le hSz hzR]
      · dsimp only [err, ψ]; rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]; simp
    refine ⟨herr_eq ▸ integral_nonneg_of_ae herr_nn, fun h0 ↦ ?_⟩
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae herr_nn herr_int).mp (herr_eq.trans h0)
    filter_upwards [hae0, hR_pos] with z hz0 hzR hzB
    have hzA := hBA hzB
    have hSz : 0 < S z := (h_ab n).1.trans_le hzA.1
    have hce : clamp n (S z) = ϕ (S z) := by
      dsimp only [clamp]; rw [min_eq_left hzA.2, max_eq_right hzA.1]
    dsimp only [err, ψ] at hz0
    simp only [Pi.zero_apply] at hz0
    rw [Set.indicator_of_mem hzB, Set.indicator_of_mem hzB, hce] at hz0
    by_contra hne
    linarith [hϕ_lt hSz hzR hne]
  have h_set_nn (E : Set Ω) (hE : MeasurableSet[m] E) :
      0 ≤ ∫ z in E, (F (R z) - F (S z)) ∂M := by
    have h_tend : Tendsto (fun n ↦ ∫ z, (E ∩ A n).indicator (fun z ↦ F (R z) - F (S z)) z ∂M)
        atTop (𝓝 (∫ z, E.indicator (fun z ↦ F (R z) - F (S z)) z ∂M)) := by
      refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖F (R z) - F (S z)‖)
        (fun n ↦ (hD_int.indicator (hm _ (hE.inter (hA_meas n)))).aestronglyMeasurable)
        hD_int.norm (fun n ↦ Eventually.of_forall fun z ↦ by
          by_cases hz : z ∈ E ∩ A n
          · rw [Set.indicator_of_mem hz]
          · rw [Set.indicator_of_notMem hz, norm_zero]; exact norm_nonneg _) ?_
      filter_upwards [hS_pos] with z hzS
      by_cases hzE : z ∈ E
      · obtain ⟨N, hN⟩ := hA_ev z hzS
        rw [Set.indicator_of_mem hzE]
        exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ by
          dsimp only; rw [Set.indicator_of_mem (show z ∈ E ∩ A n from ⟨hzE, hN n hn⟩)]⟩)
      · have hnot : ∀ n, z ∉ E ∩ A n := fun n hn ↦ hzE hn.1
        simp [Set.indicator_of_notMem hzE, Set.indicator_of_notMem (hnot _)]
    rw [← integral_indicator (hm _ hE)]
    exact ge_of_tendsto h_tend (Eventually.of_forall fun n ↦ by
      rw [integral_indicator (hm _ (hE.inter (hA_meas n)))]
      exact (h_sub n (E ∩ A n) (hE.inter (hA_meas n)) Set.inter_subset_right).1)
  have h_ae_n (n : ℕ) : ∀ᵐ z ∂M, z ∈ A n → R z = S z := by
    have h1 := h_set_nn (A n) (hA_meas n)
    have h2 := h_set_nn (A n)ᶜ (hA_meas n).compl
    have hsum := integral_add_compl (hm _ (hA_meas n)) hD_int
    have htot : ∫ z, (F (R z) - F (S z)) ∂M = 0 := by
      rw [integral_sub hFR_int hFS_int, hint_eq, sub_self]
    exact (h_sub n (A n) (hA_meas n) Subset.rfl).2 (by linarith)
  filter_upwards [ae_all_iff.mpr h_ae_n, hS_pos] with z hz_all hzS
  obtain ⟨N, hN⟩ := hA_ev z hzS
  exact hz_all N (hN N le_rfl)

end DataProcessingHelpers

/-- Forward implication `(2) → (3)` of `prop:data-processing`: strict convexity of
`divGenOfEntropyGen g` implies the Markov-kernel data-processing inequality for `genGEntropy g`
along with its conditional-expectation equality characterization. -/
theorem dataProcessing_of_strictConvexOn_divGen {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0))
    (hF_scvx : StrictConvexOn ℝ (Set.Ioi 0) (divGenOfEntropyGen g)) :
    ∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
      (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
      P ≪ Q → Q ≪ P → Integrable (fun x ↦ g (P.rnDeriv Q x).toReal) P →
      ∀ (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ],
        genGEntropy g P Q ≤ genGEntropy g (κ ∘ₘ P) (κ ∘ₘ Q) ∧
          (genGEntropy g (κ ∘ₘ P) (κ ∘ₘ Q) = genGEntropy g P Q ↔
            (fun z : X × Y ↦ (P.rnDeriv Q z.1).toReal) =ᵐ[Q ⊗ₘ κ]
              fun z ↦ (Q ⊗ₘ κ)[fun w ↦ (P.rnDeriv Q w.1).toReal |
                MeasurableSpace.comap Prod.snd inferInstance] z) := by
  intro X Y _ _ P Q _ _ hPQ hQP hg_int κ _
  set F := divGenOfEntropyGen g
  have hF_cvx : ConvexOn ℝ (Set.Ioi 0) F := hF_scvx.convexOn
  set P' := κ ∘ₘ P
  set Q' := κ ∘ₘ Q
  have hP'Q' : P' ≪ Q' := hPQ.comp_right κ
  have hQ'P' : Q' ≪ P' := hQP.comp_right κ
  have hg'_int : Integrable (fun y ↦ g (P'.rnDeriv Q' y).toReal) P' :=
    integrable_g_comp_kernel_of_fDiv_lt_top hg_cont hPQ hQP hF_cvx hg_int κ
  have hfdiv_le : fDiv F P' Q' ≤ fDiv F P Q :=
    fDiv_comp_right_le hF_cvx (divGenOfEntropyGen_one g) P Q κ
  have hfdiv_lt : fDiv F P Q < ⊤ := fDiv_divGenOfEntropyGen_lt_top hPQ hQP hF_cvx hg_int
  have hfdiv'_lt : fDiv F P' Q' < ⊤ := hfdiv_le.trans_lt hfdiv_lt
  have htoReal_le : (fDiv F P' Q').toReal ≤ (fDiv F P Q).toReal :=
    ENNReal.toReal_mono hfdiv_lt.ne hfdiv_le
  have hH := genGEntropy_eq_neg_log_fDiv hPQ hQP hF_cvx hg_int
  have hH' := genGEntropy_eq_neg_log_fDiv hP'Q' hQ'P' hF_cvx hg'_int
  have hpos_P : ∀ᵐ x ∂P, 0 < (P.rnDeriv Q x).toReal := by
    filter_upwards [Measure.rnDeriv_pos hPQ, hPQ (Measure.rnDeriv_lt_top P Q)] with x hx0 hxt
    exact ENNReal.toReal_pos hx0.ne' hxt.ne
  have hpos_P' : ∀ᵐ y ∂P', 0 < (P'.rnDeriv Q' y).toReal := by
    filter_upwards [Measure.rnDeriv_pos hP'Q', hP'Q' (Measure.rnDeriv_lt_top P' Q')]
      with y hy0 hyt
    exact ENNReal.toReal_pos hy0.ne' hyt.ne
  have hy_mem : g 1 + generatorSign g * (fDiv F P Q).toReal ∈ g '' Set.Ioi 0 := by
    rw [fDiv_divGenOfEntropyGen_toReal_eq hPQ hQP hF_cvx hg_int, ← mul_assoc, generatorSign_sq,
      one_mul, add_sub_cancel]
    simpa only [probReal_univ, inv_one, one_mul] using
      integral_div_measure_mem_image (convex_Ioi 0) hg_cont hpos_P hg_int
  have hy'_mem : g 1 + generatorSign g * (fDiv F P' Q').toReal ∈ g '' Set.Ioi 0 := by
    rw [fDiv_divGenOfEntropyGen_toReal_eq hP'Q' hQ'P' hF_cvx hg'_int, ← mul_assoc,
      generatorSign_sq, one_mul, add_sub_cancel]
    simpa only [probReal_univ, inv_one, one_mul] using
      integral_div_measure_mem_image (convex_Ioi 0) hg_cont hpos_P' hg'_int
  have hm_pos := Real.invOnSet_mem_of_mem_image hy_mem
  have hm'_pos := Real.invOnSet_mem_of_mem_image hy'_mem
  have hm_le : Real.invOnSet g (Set.Ioi 0) (g 1 + generatorSign g * (fDiv F P' Q').toReal) ≤
      Real.invOnSet g (Set.Ioi 0) (g 1 + generatorSign g * (fDiv F P Q).toReal) := by
    by_cases hinc : StrictMonoOn g (Set.Ioi 0)
    · have hsign := generatorSign_of_strictMonoOn hinc
      rw [hsign] at hy_mem hy'_mem ⊢
      exact (Real.strictMonoOn_invOnSet hinc).monotoneOn hy'_mem hy_mem (by linarith)
    · have hdec : StrictAntiOn g (Set.Ioi 0) := hg_mono.resolve_left hinc
      have hsign := generatorSign_of_strictAntiOn hdec
      rw [hsign] at hy_mem hy'_mem ⊢
      exact (Real.strictAntiOn_invOnSet hdec).antitoneOn hy_mem hy'_mem (by linarith)
  have h_le : genGEntropy g P Q ≤ genGEntropy g P' Q' := by
    rw [hH, hH']; exact neg_le_neg (Real.log_le_log hm'_pos hm_le)
  have h_eq_fdiv_iff : genGEntropy g P' Q' = genGEntropy g P Q ↔ fDiv F P' Q' = fDiv F P Q := by
    rw [hH, hH', neg_inj, Real.log_injOn_pos.eq_iff hm'_pos hm_pos]
    have h_y_eq : Real.invOnSet g (Set.Ioi 0) (g 1 + generatorSign g * (fDiv F P' Q').toReal) =
        Real.invOnSet g (Set.Ioi 0) (g 1 + generatorSign g * (fDiv F P Q).toReal) ↔
        g 1 + generatorSign g * (fDiv F P' Q').toReal =
          g 1 + generatorSign g * (fDiv F P Q).toReal := by
      by_cases hinc : StrictMonoOn g (Set.Ioi 0)
      · exact (Real.strictMonoOn_invOnSet hinc).injOn.eq_iff hy'_mem hy_mem
      · exact (Real.strictAntiOn_invOnSet (hg_mono.resolve_left hinc)).injOn.eq_iff hy'_mem hy_mem
    rw [h_y_eq]
    refine ⟨fun heq ↦ (ENNReal.toReal_eq_toReal_iff' hfdiv'_lt.ne hfdiv_lt.ne).mp
      (mul_left_cancel₀ (generatorSign_ne_zero g) (add_left_cancel heq)), fun heq ↦ by rw [heq]⟩
  refine ⟨h_le, ?_⟩
  rw [h_eq_fdiv_iff]
  set M := Q ⊗ₘ κ
  let R_X : X × Y → ℝ := fun z ↦ (P.rnDeriv Q z.1).toReal
  set S : X × Y → ℝ := M[R_X | MeasurableSpace.comap Prod.snd inferInstance]
  have h_M_fst : M.map Prod.fst = Q := Measure.fst_compProd Q κ
  have h_M_snd : M.map Prod.snd = Q' := Measure.snd_compProd Q κ
  have h_MP_snd : (P ⊗ₘ κ).map Prod.snd = P' := Measure.snd_compProd P κ
  have hS_ae : (fun z : X × Y ↦ (P'.rnDeriv Q' z.2).toReal) =ᵐ[M] S := by
    have h1 := toReal_rnDeriv_map (hPQ.compProd_left κ) measurable_snd
    rw [h_MP_snd, h_M_snd] at h1
    refine h1.trans (condExp_congr_ae ?_)
    filter_upwards [rnDeriv_measure_compProd_left P Q κ] with w hw
    dsimp only [R_X]; rw [hw]
  have hR_X_pos : ∀ᵐ z ∂M, 0 < R_X z := ae_of_ae_map measurable_fst.aemeasurable
    (by rw [h_M_fst]; exact ae_pos_toReal_rnDeriv hPQ hQP)
  have hS_pos : ∀ᵐ z ∂M, 0 < S z := by
    have h2 := ae_of_ae_map measurable_snd.aemeasurable
      (by rw [h_M_snd]; exact ae_pos_toReal_rnDeriv hP'Q' hQ'P')
    filter_upwards [h2, hS_ae] with z hz hz_eq; rwa [← hz_eq]
  have hR_X_int : Integrable R_X M :=
    (by rw [h_M_fst]; exact Measure.integrable_toReal_rnDeriv :
      Integrable (fun x ↦ (P.rnDeriv Q x).toReal) (M.map Prod.fst)).comp_measurable measurable_fst
  have hFR_Q_int := integrable_divGen_of_integrable_g hPQ hg_int
  have hFR_int : Integrable (fun z ↦ F (R_X z)) M :=
    (by rw [h_M_fst]; exact hFR_Q_int :
      Integrable (fun x ↦ F (P.rnDeriv Q x).toReal) (M.map Prod.fst)).comp_measurable
      measurable_fst
  have hFS_Q'_int := integrable_divGen_of_integrable_g hP'Q' hg'_int
  have hFS_int : Integrable (fun z ↦ F (S z)) M :=
    ((by rw [h_M_snd]; exact hFS_Q'_int :
      Integrable (fun y ↦ F (P'.rnDeriv Q' y).toReal) (M.map Prod.snd)).comp_measurable
      measurable_snd).congr (hS_ae.mono fun z hz ↦ congrArg F hz)
  have hint_FR : ∫ z, F (R_X z) ∂M = (fDiv F P Q).toReal := by
    have hmap : ∫ z, F (R_X z) ∂M = ∫ x, F (P.rnDeriv Q x).toReal ∂Q :=
      (integral_map measurable_fst.aemeasurable
        (by rw [h_M_fst]; exact hFR_Q_int.aestronglyMeasurable)).symm.trans
        (congrArg (fun μ ↦ ∫ x, F (P.rnDeriv Q x).toReal ∂μ) h_M_fst)
    rw [hmap, (fDiv_divGen_eq_ofReal_and_integral hPQ hQP hF_cvx hg_int).2.2,
      fDiv_divGenOfEntropyGen_toReal_eq hPQ hQP hF_cvx hg_int]
  have hint_FS : ∫ z, F (S z) ∂M = (fDiv F P' Q').toReal := by
    have hmap : ∫ z, F (S z) ∂M = ∫ y, F (P'.rnDeriv Q' y).toReal ∂Q' :=
      (integral_congr_ae (hS_ae.mono fun z hz ↦ congrArg F hz.symm)).trans <|
      (integral_map measurable_snd.aemeasurable
        (by rw [h_M_snd]; exact hFS_Q'_int.aestronglyMeasurable)).symm.trans
        (congrArg (fun μ ↦ ∫ y, F (P'.rnDeriv Q' y).toReal ∂μ) h_M_snd)
    rw [hmap, (fDiv_divGen_eq_ofReal_and_integral hP'Q' hQ'P' hF_cvx hg'_int).2.2,
      fDiv_divGenOfEntropyGen_toReal_eq hP'Q' hQ'P' hF_cvx hg'_int]
  constructor
  · intro hf_eq
    exact ae_eq_condExp_of_strictConvexOn_integral_eq measurable_snd.comap_le M hF_scvx
      hR_X_int rfl hR_X_pos hS_pos hFR_int hFS_int (by rw [hint_FS, hint_FR, hf_eq])
  · intro hae
    have hint_eq : (fDiv F P' Q').toReal = (fDiv F P Q).toReal := by
      rw [← hint_FS, ← hint_FR]; exact integral_congr_ae (hae.symm.mono fun z hz ↦ congrArg F hz)
    exact (ENNReal.toReal_eq_toReal_iff' hfdiv'_lt.ne hfdiv_lt.ne).mp hint_eq

section ConverseHelpers

private noncomputable def fin3Measure (w : Fin 3 → ℝ) : Measure (ULift.{u} (Fin 3)) :=
  ENNReal.ofReal (w 0) • Measure.dirac ⟨0⟩ +
    ENNReal.ofReal (w 1) • Measure.dirac ⟨1⟩ +
    ENNReal.ofReal (w 2) • Measure.dirac ⟨2⟩

private lemma fin3Measure_singleton (w : Fin 3 → ℝ) (i : Fin 3) :
    fin3Measure.{u} w {⟨i⟩} = ENNReal.ofReal (w i) := by
  fin_cases i <;> simp [fin3Measure, Measure.dirac_apply' _ (MeasurableSet.singleton _)]

private lemma fin3Measure_isProbability (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : w 0 + w 1 + w 2 = 1) : IsProbabilityMeasure (fin3Measure.{u} w) := by
  refine ⟨?_⟩
  rw [fin3Measure, add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _),
    Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
    mul_one, mul_one, mul_one, ← ENNReal.ofReal_add (hw 0) (hw 1),
    ← ENNReal.ofReal_add (add_nonneg (hw 0) (hw 1)) (hw 2), hsum, ENNReal.ofReal_one]

private lemma fin3Measure_ac {p q : Fin 3 → ℝ} (hq : ∀ i, 0 < q i) :
    fin3Measure.{u} p ≪ fin3Measure.{u} q := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hqs ↦ ?_
  have hs_empty : s = ∅ := by
    ext ⟨i⟩
    refine ⟨fun hi ↦ ?_, fun hi ↦ hi.elim⟩
    have hle := measure_mono (Set.singleton_subset_iff.mpr hi) (μ := fin3Measure.{u} q)
    rw [hqs, nonpos_iff_eq_zero, fin3Measure_singleton, ENNReal.ofReal_eq_zero] at hle
    exact absurd (hq i) (not_lt.mpr hle)
  rw [hs_empty, measure_empty]

private lemma fin3Measure_integral (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (f : ULift.{u} (Fin 3) → ℝ) :
    ∫ x, f x ∂(fin3Measure.{u} w) = w 0 * f ⟨0⟩ + w 1 * f ⟨1⟩ + w 2 * f ⟨2⟩ := by
  have (j : Fin 3) : IsFiniteMeasure
      (ENNReal.ofReal (w j) • (Measure.dirac ⟨j⟩ : Measure (ULift.{u} (Fin 3)))) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  rw [fin3Measure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (hw 0), ENNReal.toReal_ofReal (hw 1), ENNReal.toReal_ofReal (hw 2)]

private lemma discrete_rnDeriv_eq_div {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {P Q : Measure α} [IsFiniteMeasure P] [IsFiniteMeasure Q] (hPQ : P ≪ Q) {x : α}
    (hx0 : Q {x} ≠ 0) :
    (P.rnDeriv Q x).toReal = (P {x}).toReal / (Q {x}).toReal := by
  have h1 : P.rnDeriv Q x * Q {x} = P {x} :=
    (lintegral_singleton (P.rnDeriv Q) x).symm.trans (Measure.setLIntegral_rnDeriv hPQ {x})
  have h2 : (P.rnDeriv Q x).toReal * (Q {x}).toReal = (P {x}).toReal := by
    rw [← ENNReal.toReal_mul, h1]
  exact eq_div_of_mul_eq (ENNReal.toReal_pos hx0 (measure_ne_top Q {x})).ne' h2

end ConverseHelpers

/-- Backward implication `(3) → (2)` of `prop:data-processing`: universal Markov-kernel
data processing with the conditional-expectation equality criterion forces `divGenOfEntropyGen g`
to be strictly convex on `(0, ∞)`. -/
theorem strictConvexOn_divGen_of_dataProcessing {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0))
    (h_dp : ∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
      (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
      P ≪ Q → Q ≪ P → Integrable (fun x ↦ g (P.rnDeriv Q x).toReal) P →
      ∀ (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ],
        genGEntropy g P Q ≤ genGEntropy g (κ ∘ₘ P) (κ ∘ₘ Q) ∧
          (genGEntropy g (κ ∘ₘ P) (κ ∘ₘ Q) = genGEntropy g P Q ↔
            (fun z : X × Y ↦ (P.rnDeriv Q z.1).toReal) =ᵐ[Q ⊗ₘ κ]
              fun z ↦ (Q ⊗ₘ κ)[fun w ↦ (P.rnDeriv Q w.1).toReal |
                MeasurableSpace.comap Prod.snd inferInstance] z)) :
    StrictConvexOn ℝ (Set.Ioi 0) (divGenOfEntropyGen g) := by
  refine ⟨convex_Ioi 0, fun a ha b hb hab u v hu hv huv ↦ ?_⟩
  set m := u * a + v * b
  have hm_pos : 0 < m := add_pos (mul_pos hu ha) (mul_pos hv hb)
  set δ := (2 * max 1 m)⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr (by positivity)
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt
    ((inv_le_inv₀ (by positivity) two_pos).mpr (by linarith [le_max_left 1 m])) (by norm_num)
  have h1m_pos : 0 < 1 - δ * m := by
    have hle : δ * m ≤ 1 / 2 := calc
      δ * m ≤ (2 * max 1 m)⁻¹ * max 1 m := mul_le_mul_of_nonneg_left (le_max_right 1 m) hδ_pos.le
      _ = 1 / 2 := by field_simp
    linarith
  have h1d_pos : 0 < 1 - δ := sub_pos.mpr hδ_lt_one
  set c := (1 - δ * m) / (1 - δ)
  have hc_pos : 0 < c := div_pos h1m_pos h1d_pos
  let qw : Fin 3 → ℝ := ![δ * u, δ * v, 1 - δ]
  let pw : Fin 3 → ℝ := ![δ * u * a, δ * v * b, (1 - δ) * c]
  have hqw_pos : ∀ i, 0 < qw i := fun i ↦ by
    fin_cases i <;> simp only [qw] <;>
      first | exact mul_pos hδ_pos hu | exact mul_pos hδ_pos hv | exact h1d_pos
  have hpw_pos : ∀ i, 0 < pw i := fun i ↦ by
    fin_cases i <;> simp only [pw] <;>
      first | exact mul_pos (mul_pos hδ_pos hu) ha | exact mul_pos (mul_pos hδ_pos hv) hb |
        exact mul_pos h1d_pos hc_pos
  have hqw_sum : qw 0 + qw 1 + qw 2 = 1 := by dsimp [qw]; linear_combination δ * huv
  have hpw_sum : pw 0 + pw 1 + pw 2 = 1 := by
    dsimp [pw, c]
    have hmul : (1 - δ) * ((1 - δ * m) / (1 - δ)) = 1 - δ * m := mul_div_cancel₀ _ h1d_pos.ne'
    dsimp [m]; linear_combination hmul
  let Q : Measure (ULift.{u} (Fin 3)) := fin3Measure.{u} qw
  let P : Measure (ULift.{u} (Fin 3)) := fin3Measure.{u} pw
  have : IsProbabilityMeasure Q := fin3Measure_isProbability.{u} qw (fun i ↦ (hqw_pos i).le) hqw_sum
  have : IsProbabilityMeasure P := fin3Measure_isProbability.{u} pw (fun i ↦ (hpw_pos i).le) hpw_sum
  have hPQ : P ≪ Q := fin3Measure_ac hqw_pos
  have hQP : Q ≪ P := fin3Measure_ac hpw_pos
  let T : ULift.{u} (Fin 3) → ULift.{u} Bool := fun ⟨i⟩ ↦ if i = 2 then ⟨false⟩ else ⟨true⟩
  have hT : Measurable T := fun _ _ ↦ trivial
  let κ : Kernel (ULift.{u} (Fin 3)) (ULift.{u} Bool) := Kernel.deterministic T hT
  obtain ⟨h_le, h_eq_iff⟩ := h_dp P Q hPQ hQP Integrable.of_finite κ
  have h_rn (i : Fin 3) : (P.rnDeriv Q ⟨i⟩).toReal = pw i / qw i := by
    rw [discrete_rnDeriv_eq_div hPQ (by rw [fin3Measure_singleton]; exact (ENNReal.ofReal_pos.mpr
        (hqw_pos i)).ne'), fin3Measure_singleton, fin3Measure_singleton,
      ENNReal.toReal_ofReal (hpw_pos i).le, ENNReal.toReal_ofReal (hqw_pos i).le]
  have h_rn0 : (P.rnDeriv Q ⟨0⟩).toReal = a := by
    rw [h_rn 0]; dsimp [pw, qw]; field_simp [hδ_pos.ne', hu.ne']
  have h_rn1 : (P.rnDeriv Q ⟨1⟩).toReal = b := by
    rw [h_rn 1]; dsimp [pw, qw]; field_simp [hδ_pos.ne', hv.ne']
  have h_rn2 : (P.rnDeriv Q ⟨2⟩).toReal = c := by
    rw [h_rn 2]; dsimp [pw, qw]; field_simp [h1d_pos.ne']
  have h_ne : genGEntropy g (κ ∘ₘ P) (κ ∘ₘ Q) ≠ genGEntropy g P Q := by
    intro heq
    have hae := h_eq_iff.mp heq
    set S := (Q ⊗ₘ κ)[fun w ↦ (P.rnDeriv Q w.1).toReal |
      MeasurableSpace.comap Prod.snd inferInstance]
    have h_meas_z (i : Fin 3) (hTi : T ⟨i⟩ = ⟨true⟩) : 0 < (Q ⊗ₘ κ) {(⟨i⟩, ⟨true⟩)} := by
      rw [Measure.compProd_deterministic hT,
        Measure.map_apply (measurable_id'.prodMk hT) (MeasurableSet.singleton _)]
      have hpre : (fun x ↦ (x, T x)) ⁻¹' {(⟨i⟩, (⟨true⟩ : ULift.{u} Bool))} = {⟨i⟩} := by
        ext x; refine ⟨fun h ↦ (Prod.mk.inj h).1, fun (h : x = ⟨i⟩) ↦ ?_⟩
        change (x, T x) = (⟨i⟩, ⟨true⟩); rw [h, hTi]
      rw [hpre, fin3Measure_singleton]; exact ENNReal.ofReal_pos.mpr (hqw_pos i)
    have hz_eq (i : Fin 3) (hTi : T ⟨i⟩ = ⟨true⟩) :
        (P.rnDeriv Q ⟨i⟩).toReal = S (⟨i⟩, ⟨true⟩) := by
      by_contra hne
      have hle : (Q ⊗ₘ κ) {(⟨i⟩, ⟨true⟩)} ≤
          (Q ⊗ₘ κ) {z : ULift.{u} (Fin 3) × ULift.{u} Bool | (P.rnDeriv Q z.1).toReal ≠ S z} :=
        measure_mono (Set.singleton_subset_iff.mpr hne)
      rw [ae_iff.mp hae, nonpos_iff_eq_zero] at hle
      exact (h_meas_z i hTi).ne' hle
    have hpre : MeasurableSet[MeasurableSpace.comap Prod.snd inferInstance]
        (S ⁻¹' {S (⟨0⟩, ⟨true⟩)}) :=
      stronglyMeasurable_condExp.measurable (MeasurableSet.singleton _)
    rcases hpre with ⟨A, _, hA⟩
    have h0_mem : (⟨true⟩ : ULift.{u} Bool) ∈ A := by
      change ((⟨0⟩ : ULift.{u} (Fin 3)), (⟨true⟩ : ULift.{u} Bool)) ∈ Prod.snd ⁻¹' A
      rw [hA]; exact Set.mem_singleton _
    have hS_eq : S (⟨1⟩, ⟨true⟩) = S (⟨0⟩, ⟨true⟩) := by
      have h1_mem : ((⟨1⟩ : ULift.{u} (Fin 3)), (⟨true⟩ : ULift.{u} Bool)) ∈
          S ⁻¹' {S (⟨0⟩, ⟨true⟩)} := by rw [← hA]; exact h0_mem
      exact h1_mem
    exact hab (by rw [← h_rn0, ← h_rn1, hz_eq 0 rfl, hz_eq 1 rfl, hS_eq])
  have h_lt := lt_of_le_of_ne h_le h_ne.symm
  have hQ'_map : κ ∘ₘ Q = Q.map T := Measure.deterministic_comp_eq_map hT
  have hP'_map : κ ∘ₘ P = P.map T := Measure.deterministic_comp_eq_map hT
  have hpre_t : T ⁻¹' {⟨true⟩} = {⟨0⟩, ⟨1⟩} := by ext ⟨i⟩; fin_cases i <;> simp [T]
  have hpre_f : T ⁻¹' {⟨false⟩} = {⟨2⟩} := by ext ⟨i⟩; fin_cases i <;> simp [T]
  have h_rn_true : ((κ ∘ₘ P).rnDeriv (κ ∘ₘ Q) ⟨true⟩).toReal = m := by
    have hQt : (κ ∘ₘ Q) {⟨true⟩} = ENNReal.ofReal δ := by
      rw [hQ'_map, Measure.map_apply hT (MeasurableSet.singleton _), hpre_t,
        show ({⟨0⟩, ⟨1⟩} : Set (ULift.{u} (Fin 3))) = {⟨0⟩} ∪ {⟨1⟩} from rfl,
        measure_union (by simp) (MeasurableSet.singleton _), fin3Measure_singleton,
        fin3Measure_singleton, ← ENNReal.ofReal_add (hqw_pos 0).le (hqw_pos 1).le]
      dsimp [qw]; rw [show δ * u + δ * v = δ by linear_combination δ * huv]
    have hPt : (κ ∘ₘ P) {⟨true⟩} = ENNReal.ofReal (δ * m) := by
      rw [hP'_map, Measure.map_apply hT (MeasurableSet.singleton _), hpre_t,
        show ({⟨0⟩, ⟨1⟩} : Set (ULift.{u} (Fin 3))) = {⟨0⟩} ∪ {⟨1⟩} from rfl,
        measure_union (by simp) (MeasurableSet.singleton _), fin3Measure_singleton,
        fin3Measure_singleton, ← ENNReal.ofReal_add (hpw_pos 0).le (hpw_pos 1).le]
      dsimp [pw, m]; ring_nf
    rw [discrete_rnDeriv_eq_div (hPQ.comp_right κ)
        (by rw [hQt]; exact (ENNReal.ofReal_pos.mpr hδ_pos).ne'),
      hPt, hQt, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hδ_pos.le,
      mul_div_cancel_left₀ _ hδ_pos.ne']
  have h_rn_false : ((κ ∘ₘ P).rnDeriv (κ ∘ₘ Q) ⟨false⟩).toReal = c := by
    have hQf : (κ ∘ₘ Q) {⟨false⟩} = ENNReal.ofReal (1 - δ) := by
      rw [hQ'_map, Measure.map_apply hT (MeasurableSet.singleton _), hpre_f, fin3Measure_singleton]
      simp [qw]
    have hPf : (κ ∘ₘ P) {⟨false⟩} = ENNReal.ofReal ((1 - δ) * c) := by
      rw [hP'_map, Measure.map_apply hT (MeasurableSet.singleton _), hpre_f, fin3Measure_singleton]
      simp [pw]
    rw [discrete_rnDeriv_eq_div (hPQ.comp_right κ)
        (by rw [hQf]; exact (ENNReal.ofReal_pos.mpr h1d_pos).ne'),
      hPf, hQf, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal h1d_pos.le,
      mul_div_cancel_left₀ _ h1d_pos.ne']
  set I_P := ∫ x, g (P.rnDeriv Q x).toReal ∂P
  set I_PK := ∫ y, g ((κ ∘ₘ P).rnDeriv (κ ∘ₘ Q) y).toReal ∂(κ ∘ₘ P)
  have hI_P_eq : I_P = δ * (u * (a * g a) + v * (b * g b)) + (1 - δ) * c * g c := by
    dsimp [I_P]; rw [fin3Measure_integral pw (fun i ↦ (hpw_pos i).le), h_rn0, h_rn1, h_rn2]
    dsimp [pw]; ring
  have hI_PK_eq : I_PK = δ * (m * g m) + (1 - δ) * c * g c := by
    have hmap : I_PK = ∫ y, g ((κ ∘ₘ P).rnDeriv (κ ∘ₘ Q) y).toReal ∂(P.map T) :=
      congrArg (fun μ ↦ ∫ y, g ((κ ∘ₘ P).rnDeriv (κ ∘ₘ Q) y).toReal ∂μ) hP'_map
    rw [hmap, integral_map hT.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
      fin3Measure_integral pw (fun i ↦ (hpw_pos i).le)]
    change pw 0 * g ((κ ∘ₘ P).rnDeriv (κ ∘ₘ Q) ⟨true⟩).toReal +
      pw 1 * g ((κ ∘ₘ P).rnDeriv (κ ∘ₘ Q) ⟨true⟩).toReal +
      pw 2 * g ((κ ∘ₘ P).rnDeriv (κ ∘ₘ Q) ⟨false⟩).toReal = _
    rw [h_rn_true, h_rn_false]; dsimp [pw, m]; ring
  have hI_P_mem : I_P ∈ g '' Set.Ioi 0 := by
    have hmem := integral_div_measure_mem_image (convex_Ioi 0) hg_cont
      (by filter_upwards [Measure.rnDeriv_pos hPQ, hPQ (Measure.rnDeriv_lt_top P Q)] with x h0 ht
          exact ENNReal.toReal_pos h0.ne' ht.ne) Integrable.of_finite
    rwa [probReal_univ, inv_one, one_mul] at hmem
  have hI_PK_mem : I_PK ∈ g '' Set.Ioi 0 := by
    have hmem := integral_div_measure_mem_image (convex_Ioi 0) hg_cont
      (by filter_upwards [Measure.rnDeriv_pos (hPQ.comp_right κ),
            (hPQ.comp_right κ) (Measure.rnDeriv_lt_top (κ ∘ₘ P) (κ ∘ₘ Q))] with y h0 ht
          exact ENNReal.toReal_pos h0.ne' ht.ne) Integrable.of_finite
    rwa [probReal_univ, inv_one, one_mul] at hmem
  have hm_lt : Real.invOnSet g (Set.Ioi 0) I_PK < Real.invOnSet g (Set.Ioi 0) I_P := by
    have hnormP : (fun x ↦ g (normRnDeriv P Q x)) = fun x ↦ g (P.rnDeriv Q x).toReal := by
      ext x; rw [normRnDeriv_def, probReal_univ, inv_one, one_mul]
    have hnormPK : (fun y ↦ g (normRnDeriv (κ ∘ₘ P) (κ ∘ₘ Q) y)) =
        fun y ↦ g ((κ ∘ₘ P).rnDeriv (κ ∘ₘ Q) y).toReal := by
      ext y; rw [normRnDeriv_def, probReal_univ, inv_one, one_mul]
    rw [genGEntropy_def, genGEntropy_def, quasiArithmeticMean_def, quasiArithmeticMean_def,
      probReal_univ, probReal_univ, inv_one, one_mul, one_mul, hnormP, hnormPK] at h_lt
    exact (Real.log_lt_log_iff (Real.invOnSet_mem_of_mem_image hI_PK_mem)
      (Real.invOnSet_mem_of_mem_image hI_P_mem)).mp (by linarith)
  simp only [smul_eq_mul, divGenOfEntropyGen_def]
  have h_g1_sum : u * g 1 + v * g 1 = g 1 := by linear_combination g 1 * huv
  by_cases hinc : StrictMonoOn g (Set.Ioi 0)
  · rw [generatorSign_of_strictMonoOn hinc]
    have hI_lt : I_PK < I_P :=
      ((Real.strictMonoOn_invOnSet hinc).lt_iff_lt hI_PK_mem hI_P_mem).mp hm_lt
    rw [hI_PK_eq, hI_P_eq] at hI_lt
    have hmul_lt : m * g m < u * (a * g a) + v * (b * g b) := by nlinarith [hδ_pos]
    dsimp only [m] at hmul_lt; linarith
  · have hdec : StrictAntiOn g (Set.Ioi 0) := hg_mono.resolve_left hinc
    rw [generatorSign_of_strictAntiOn hdec]
    have hI_lt : I_P < I_PK :=
      ((Real.strictAntiOn_invOnSet hdec).lt_iff_gt hI_PK_mem hI_P_mem).mp hm_lt
    rw [hI_PK_eq, hI_P_eq] at hI_lt
    have hmul_lt : u * (a * g a) + v * (b * g b) < m * g m := by nlinarith [hδ_pos]
    dsimp only [m] at hmul_lt; linarith

/-- **Proposition `prop:data-processing` (`List.TFAE` form)**: equivalence of admissibility of `g`,
strict convexity of `divGenOfEntropyGen g`, and Markov-kernel data processing with equality
characterization. -/
theorem prop_data_processing_tfae {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0)) :
    List.TFAE
      [AdmissibleGen g,
       StrictConvexOn ℝ (Set.Ioi 0) (divGenOfEntropyGen g),
       ∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
         (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
         P ≪ Q → Q ≪ P → Integrable (fun x ↦ g (P.rnDeriv Q x).toReal) P →
         ∀ (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ],
           genGEntropy g P Q ≤ genGEntropy g (κ ∘ₘ P) (κ ∘ₘ Q) ∧
             (genGEntropy g (κ ∘ₘ P) (κ ∘ₘ Q) = genGEntropy g P Q ↔
               (fun z : X × Y ↦ (P.rnDeriv Q z.1).toReal) =ᵐ[Q ⊗ₘ κ]
                 fun z ↦ (Q ⊗ₘ κ)[fun w ↦ (P.rnDeriv Q w.1).toReal |
                   MeasurableSpace.comap Prod.snd inferInstance] z)] := by
  tfae_have 1 ↔ 2 := admissibleGen_iff_strictConvexOn_divGen hg_mono
  tfae_have 2 → 3 := fun h ↦ dataProcessing_of_strictConvexOn_divGen hg_cont hg_mono h
  tfae_have 3 → 2 := fun h ↦ strictConvexOn_divGen_of_dataProcessing hg_cont hg_mono h
  tfae_finish

/-- **Proposition `prop:data-processing` (conjunctive equivalence)**. -/
theorem prop_data_processing {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0)) :
    (AdmissibleGen g ↔ StrictConvexOn ℝ (Set.Ioi 0) (divGenOfEntropyGen g)) ∧
      (StrictConvexOn ℝ (Set.Ioi 0) (divGenOfEntropyGen g) ↔
        ∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
          (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
          P ≪ Q → Q ≪ P → Integrable (fun x ↦ g (P.rnDeriv Q x).toReal) P →
          ∀ (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ],
            genGEntropy g P Q ≤ genGEntropy g (κ ∘ₘ P) (κ ∘ₘ Q) ∧
              (genGEntropy g (κ ∘ₘ P) (κ ∘ₘ Q) = genGEntropy g P Q ↔
                (fun z : X × Y ↦ (P.rnDeriv Q z.1).toReal) =ᵐ[Q ⊗ₘ κ]
                  fun z ↦ (Q ⊗ₘ κ)[fun w ↦ (P.rnDeriv Q w.1).toReal |
                    MeasurableSpace.comap Prod.snd inferInstance] z)) ∧
      (AdmissibleGen g ↔
        ∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
          (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
          P ≪ Q → Q ≪ P → Integrable (fun x ↦ g (P.rnDeriv Q x).toReal) P →
          ∀ (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ],
            genGEntropy g P Q ≤ genGEntropy g (κ ∘ₘ P) (κ ∘ₘ Q) ∧
              (genGEntropy g (κ ∘ₘ P) (κ ∘ₘ Q) = genGEntropy g P Q ↔
                (fun z : X × Y ↦ (P.rnDeriv Q z.1).toReal) =ᵐ[Q ⊗ₘ κ]
                  fun z ↦ (Q ⊗ₘ κ)[fun w ↦ (P.rnDeriv Q w.1).toReal |
                    MeasurableSpace.comap Prod.snd inferInstance] z)) :=
  let ht := prop_data_processing_tfae.{u} hg_cont hg_mono
  ⟨ht.out 1 2, ht.out 2 3, ht.out 1 3⟩

/-! ### 3. Minimum-Divergence Estimating Equation (`prop:min-div-estimating`) -/

/-- Density-ratio weight `w_g(t) := t * |deriv g t|` (`prop:min-div-estimating`). -/
noncomputable def entropyWeight (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  t * |deriv g t|

/-- Definitional expansion of `entropyWeight`. -/
theorem entropyWeight_def (g : ℝ → ℝ) (t : ℝ) :
    entropyWeight g t = t * |deriv g t| := by rfl

/-- Fisher score `s_θ(x) := fderiv ℝ (fun θ' ↦ Real.log (q θ' x)) θ` (`prop:min-div-estimating`). -/
noncomputable def fisherScore {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : E → X → ℝ) (θ : E) (x : X) : E →L[ℝ] ℝ :=
  fderiv ℝ (fun θ' ↦ Real.log (q θ' x)) θ

/-- Definitional expansion of `fisherScore`. -/
theorem fisherScore_def {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : E → X → ℝ) (θ : E) (x : X) :
    fisherScore q θ x = fderiv ℝ (fun θ' ↦ Real.log (q θ' x)) θ := by rfl

/-- Sign identity `ε_g * g'(t) = |g'(t)|` for monotone generators on `(0, ∞)`. -/
theorem generatorSign_mul_deriv_eq_abs {g : ℝ → ℝ}
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0)) {t : ℝ} (ht : 0 < t) :
    generatorSign g * deriv g t = |deriv g t| := by
  rcases hg_mono with hinc | hdec
  · have hnn : 0 ≤ deriv g t := by
      rw [← derivWithin_of_isOpen isOpen_Ioi ht]; exact hinc.monotoneOn.derivWithin_nonneg
    rw [generatorSign_of_strictMonoOn hinc, one_mul, abs_of_nonneg hnn]
  · have hnp : deriv g t ≤ 0 := by
      rw [← derivWithin_of_isOpen isOpen_Ioi ht]; exact hdec.antitoneOn.derivWithin_nonpos
    rw [generatorSign_of_strictAntiOn hdec, neg_one_mul, abs_of_nonpos hnp]

section EstimatingHelpers

private lemma hasFDerivAt_divGen_integrand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ} (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0))
    (hg_diff : DifferentiableOn ℝ g (Set.Ioi 0))
    {p : ℝ} (hp : 0 < p) (q : E → ℝ) {θ : E} (hq : 0 < q θ)
    (hq_diff : DifferentiableAt ℝ q θ) :
    let r := p / q θ
    HasFDerivAt (fun θ' ↦ q θ' * divGenOfEntropyGen g (p / q θ'))
      (-((entropyWeight g r * p) • fderiv ℝ (fun θ' ↦ Real.log (q θ')) θ +
        (generatorSign g * g 1) • fderiv ℝ q θ)) θ := by
  intro r
  have hr : 0 < r := div_pos hp hq
  have hg_r := (hg_diff.differentiableAt (Ioi_mem_nhds hr)).hasDerivAt
  have hF_r : HasDerivAt (divGenOfEntropyGen g) (generatorSign g * (r * deriv g r + g r)) r := by
    have h1 := (((hasDerivAt_id' r).mul hg_r).sub_const (g 1)).const_mul (generatorSign g)
    convert h1 using 1
    · ext t; simp [divGenOfEntropyGen_def]
    · ring
  have hinv_q : HasDerivAt (fun u ↦ p / u) (-p / (q θ) ^ 2) (q θ) := by
    convert ((hasDerivAt_inv hq.ne').const_mul p) using 1
    · ext u; rw [div_eq_mul_inv]
    · ring
  have hderiv_val : (1 * (divGenOfEntropyGen g ∘ fun u ↦ p / u) (q θ) +
      q θ * (generatorSign g * (r * deriv g r + g r) * (-p / (q θ) ^ 2))) =
      -(entropyWeight g r * r + generatorSign g * g 1) := by
    have hsign := generatorSign_mul_deriv_eq_abs hg_mono hr
    have hqp : q θ * (-p / (q θ) ^ 2) = -r := by dsimp [r]; field_simp [hq.ne']
    dsimp only [Function.comp_def]
    rw [divGenOfEntropyGen_def, entropyWeight_def]
    linear_combination -r ^ 2 * hsign + generatorSign g * (r * deriv g r + g r) * hqp
  have hmul_u := ((hasDerivAt_id' (q θ)).mul (hF_r.comp (q θ) hinv_q)).congr_deriv hderiv_val
  have hlog_eq : fderiv ℝ (fun θ' ↦ Real.log (q θ')) θ = (q θ)⁻¹ • fderiv ℝ q θ :=
    (hq_diff.hasFDerivAt.log hq.ne').fderiv
  have hsmul_eq : (-(entropyWeight g r * r + generatorSign g * g 1)) • fderiv ℝ q θ =
      -((entropyWeight g r * p) • fderiv ℝ (fun θ' ↦ Real.log (q θ')) θ +
        (generatorSign g * g 1) • fderiv ℝ q θ) := by
    rw [hlog_eq, smul_smul, mul_assoc (entropyWeight g r), show p * (q θ)⁻¹ = r by rfl,
      neg_smul, add_smul]
  have hcomp := hmul_u.comp_hasFDerivAt θ hq_diff.hasFDerivAt
  rw [hsmul_eq] at hcomp
  exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun θ' ↦ by simp [Function.comp_def])

private lemma integrable_of_integral_eq_one {X : Type*} [MeasurableSpace X] {lam : Measure X}
    {f : X → ℝ} (hf : ∫ x, f x ∂lam = 1) : Integrable f lam := by
  by_contra hnot
  have h0 := integral_undef hnot
  rw [hf] at h0; exact one_ne_zero h0

private lemma withDensity_isProb_of_integral {X : Type*} [MeasurableSpace X] {lam : Measure X}
    {f : X → ℝ} (hf_pos : ∀ x, 0 < f x) (hf_int : Integrable f lam)
    (hf_one : ∫ x, f x ∂lam = 1) :
    IsProbabilityMeasure (lam.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall fun x ↦ (hf_pos x).le),
    hf_one, ENNReal.ofReal_one]

private lemma lam_ac_withDensity_of_pos {X : Type*} [MeasurableSpace X] {lam : Measure X}
    {f : X → ℝ} (hf_pos : ∀ x, 0 < f x) (hf_meas : AEMeasurable f lam) :
    lam ≪ lam.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
  refine Measure.AbsolutelyContinuous.mk fun t ht ht0 ↦ ?_
  have hf' : AEMeasurable (fun x ↦ ENNReal.ofReal (f x)) (lam.restrict t) :=
    (show AEMeasurable (fun x ↦ ENNReal.ofReal (f x)) lam from
      ENNReal.measurable_ofReal.comp_aemeasurable hf_meas).restrict
  rw [withDensity_apply _ ht, setLIntegral_eq_zero_iff' ht hf'] at ht0
  have hnot : ∀ᵐ x ∂lam, x ∉ t := by
    filter_upwards [ht0] with x hx hxt
    exact (ENNReal.ofReal_pos.mpr (hf_pos x)).ne' (hx hxt)
  simpa [ae_iff] using hnot

end EstimatingHelpers

/-- **Proposition `prop:min-div-estimating` (`HasFDerivAt` form)**: at an interior local
minimizer `θ₀` of `θ ↦ ∫ x, q θ x * divGenOfEntropyGen g (p x / q θ x) ∂lam`, the weighted
score estimating equation vanishes against `lam` (weighted by `p`) and against
`P := lam.withDensity (fun x ↦ ENNReal.ofReal (p x))`. -/
theorem min_div_estimating_eq {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace X] {lam : Measure X} {g : ℝ → ℝ}
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0))
    (hg_diff : DifferentiableOn ℝ g (Set.Ioi 0))
    {p : X → ℝ} (hp_pos : ∀ x, 0 < p x) (hp_meas : AEMeasurable p lam)
    {q : E → X → ℝ} {θ₀ : E} {s : Set E} (hs : s ∈ 𝓝 θ₀)
    (hq_pos : ∀ x, 0 < q θ₀ x) (hq_norm : ∀ θ ∈ s, ∫ x, q θ x ∂lam = 1)
    (hq_diff : ∀ᵐ x ∂lam, DifferentiableAt ℝ (fun θ ↦ q θ x) θ₀)
    (hDq_int : Integrable (fun x ↦ fderiv ℝ (fun θ ↦ q θ x) θ₀) lam)
    (hDdiv_int : Integrable (fun x ↦
      fderiv ℝ (fun θ ↦ q θ x * divGenOfEntropyGen g (p x / q θ x)) θ₀) lam)
    (hq_deriv : HasFDerivAt (fun θ ↦ ∫ x, q θ x ∂lam)
      (∫ x, fderiv ℝ (fun θ ↦ q θ x) θ₀ ∂lam) θ₀)
    (hdiv_deriv : HasFDerivAt (fun θ ↦ ∫ x, q θ x * divGenOfEntropyGen g (p x / q θ x) ∂lam)
      (∫ x, fderiv ℝ (fun θ ↦ q θ x * divGenOfEntropyGen g (p x / q θ x)) θ₀ ∂lam) θ₀)
    (hmin : IsLocalMin (fun θ ↦ ∫ x, q θ x * divGenOfEntropyGen g (p x / q θ x) ∂lam) θ₀) :
    let P := lam.withDensity (fun x ↦ ENNReal.ofReal (p x))
    (∫ x, (entropyWeight g (p x / q θ₀ x) * p x) •
        fderiv ℝ (fun θ ↦ Real.log (q θ x)) θ₀ ∂lam = 0) ∧
      (∫ x, entropyWeight g (p x / q θ₀ x) • fderiv ℝ (fun θ ↦ Real.log (q θ x)) θ₀ ∂P = 0) := by
  intro P
  have hDq_sum0 : ∫ x, fderiv ℝ (fun θ ↦ q θ x) θ₀ ∂lam = 0 :=
    hq_deriv.unique ((hasFDerivAt_const (1 : ℝ) θ₀).congr_of_eventuallyEq
      (Filter.eventually_of_mem hs hq_norm))
  have hDdiv_sum0 := hmin.hasFDerivAt_eq_zero hdiv_deriv
  have hae_score : (fun x ↦ (entropyWeight g (p x / q θ₀ x) * p x) •
        fderiv ℝ (fun θ ↦ Real.log (q θ x)) θ₀) =ᵐ[lam]
      fun x ↦ -(fderiv ℝ (fun θ ↦ q θ x * divGenOfEntropyGen g (p x / q θ x)) θ₀ +
        (generatorSign g * g 1) • fderiv ℝ (fun θ ↦ q θ x) θ₀) := by
    filter_upwards [hq_diff] with x hx
    rw [(hasFDerivAt_divGen_integrand hg_mono hg_diff (hp_pos x)
      (fun θ' ↦ q θ' x) (hq_pos x) hx).fderiv]
    abel
  have h_smul_int : Integrable (fun x ↦ (generatorSign g * g 1) •
      fderiv ℝ (fun θ ↦ q θ x) θ₀) lam := hDq_int.smul (generatorSign g * g 1)
  have h_lam : ∫ x, (entropyWeight g (p x / q θ₀ x) * p x) •
      fderiv ℝ (fun θ ↦ Real.log (q θ x)) θ₀ ∂lam = 0 := by
    rw [integral_congr_ae hae_score, integral_neg, integral_add hDdiv_int h_smul_int,
      integral_smul, hDdiv_sum0, hDq_sum0, smul_zero, add_zero, neg_zero]
  have hp_wd : AEMeasurable (fun x ↦ ENNReal.ofReal (p x)) lam :=
    ENNReal.measurable_ofReal.comp_aemeasurable hp_meas
  have h_P : ∫ x, entropyWeight g (p x / q θ₀ x) •
      fderiv ℝ (fun θ ↦ Real.log (q θ x)) θ₀ ∂P = 0 := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hp_wd
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      show (fun x ↦ (ENNReal.ofReal (p x)).toReal • (entropyWeight g (p x / q θ₀ x) •
        fderiv ℝ (fun θ ↦ Real.log (q θ x)) θ₀)) =
        fun x ↦ (entropyWeight g (p x / q θ₀ x) * p x) •
          fderiv ℝ (fun θ ↦ Real.log (q θ x)) θ₀ from funext fun x ↦ by
            rw [ENNReal.toReal_ofReal (hp_pos x).le, smul_smul, mul_comm], h_lam]
  exact ⟨h_lam, h_P⟩

/-- **Proposition `prop:min-div-estimating` (dominated differentiation form)**: derives parametric
differentiation under the integral via `hasFDerivAt_integral_of_dominated_of_fderiv_le`. -/
theorem min_div_estimating_eq_of_dominated {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace X] {lam : Measure X} {g : ℝ → ℝ}
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0))
    (hg_diff : DifferentiableOn ℝ g (Set.Ioi 0))
    {p : X → ℝ} (hp_pos : ∀ x, 0 < p x) (hp_meas : AEMeasurable p lam)
    {q : E → X → ℝ} {θ₀ : E} {s : Set E} (hs : s ∈ 𝓝 θ₀)
    (hq_pos : ∀ θ ∈ s, ∀ x, 0 < q θ x)
    (hq_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (q θ) lam)
    (hq_norm : ∀ θ ∈ s, ∫ x, q θ x ∂lam = 1)
    (hq_diff : ∀ᵐ x ∂lam, ∀ θ ∈ s, DifferentiableAt ℝ (fun θ' ↦ q θ' x) θ)
    (hq'_meas : AEStronglyMeasurable (fun x ↦ fderiv ℝ (fun θ' ↦ q θ' x) θ₀) lam)
    {bound₁ bound₂ : X → ℝ} (hbound₁_int : Integrable bound₁ lam)
    (hbound₂_int : Integrable bound₂ lam)
    (hq'_bound : ∀ᵐ x ∂lam, ∀ θ ∈ s, ‖fderiv ℝ (fun θ' ↦ q θ' x) θ‖ ≤ bound₁ x)
    (hF_int : Integrable (fun x ↦ q θ₀ x * divGenOfEntropyGen g (p x / q θ₀ x)) lam)
    (hF'_bound : ∀ᵐ x ∂lam, ∀ θ ∈ s,
      ‖fderiv ℝ (fun θ' ↦ q θ' x * divGenOfEntropyGen g (p x / q θ' x)) θ‖ ≤ bound₂ x)
    (hmin : IsLocalMin (fun θ ↦ ∫ x, q θ x * divGenOfEntropyGen g (p x / q θ x) ∂lam) θ₀) :
    let P := lam.withDensity (fun x ↦ ENNReal.ofReal (p x))
    (∫ x, (entropyWeight g (p x / q θ₀ x) * p x) •
        fderiv ℝ (fun θ ↦ Real.log (q θ x)) θ₀ ∂lam = 0) ∧
      (∫ x, entropyWeight g (p x / q θ₀ x) • fderiv ℝ (fun θ ↦ Real.log (q θ x)) θ₀ ∂P = 0) := by
  have hθ₀ : θ₀ ∈ s := mem_of_mem_nhds hs
  have hq₀_int := integrable_of_integral_eq_one (hq_norm θ₀ hθ₀)
  have hDq_int := hbound₁_int.mono' hq'_meas (hq'_bound.mono fun x hx ↦ hx θ₀ hθ₀)
  have hq_deriv := hasFDerivAt_integral_of_dominated_of_fderiv_le hs hq_meas hq₀_int hq'_meas
    hq'_bound hbound₁_int (hq_diff.mono fun x hx θ hθ ↦ (hx θ hθ).hasFDerivAt)
  let F := divGenOfEntropyGen g
  let F₀ : ℝ → ℝ := fun t ↦ if 0 < t then F t else 0
  have hF_cont : ContinuousOn F (Set.Ioi 0) := by
    have hcont : ContinuousOn (fun t ↦ generatorSign g * (t * g t - g 1)) (Set.Ioi 0) :=
      continuousOn_const.mul ((continuousOn_id.mul hg_diff.continuousOn).sub continuousOn_const)
    exact hcont.congr fun t _ ↦ divGenOfEntropyGen_def g t
  have hF₀_meas : Measurable F₀ := measurable_piecewise_Ioi hF_cont
  have hF_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun x ↦ q θ x * F (p x / q θ x)) lam := by
    filter_upwards [hq_meas, eventually_mem_nhds_iff.mpr hs] with θ hθm hθs
    have hθ_in := mem_of_mem_nhds hθs
    have hae : (fun x ↦ q θ x * F (p x / q θ x)) = fun x ↦ q θ x * F₀ (p x / q θ x) := by
      ext x; dsimp only [F₀]
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd (div_pos (hp_pos x) (hq_pos θ hθ_in x)) hn]
    rw [hae]
    exact hθm.mul (hF₀_meas.comp_aemeasurable (hp_meas.div hθm.aemeasurable)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable
      (fun x ↦ fderiv ℝ (fun θ' ↦ q θ' x * F (p x / q θ' x)) θ₀) lam := by
    let c : X → ℝ := fun x ↦
      -(entropyWeight g (p x / q θ₀ x) * (p x / q θ₀ x) + generatorSign g * g 1)
    have hc_meas : AEMeasurable c lam := by
      have hratio := hp_meas.div hq₀_int.aemeasurable
      have hw : AEMeasurable (fun x ↦ entropyWeight g (p x / q θ₀ x)) lam :=
        (measurable_id.mul (continuous_abs.measurable.comp (measurable_deriv g))).comp_aemeasurable
          hratio
      exact ((hw.mul hratio).add_const (generatorSign g * g 1)).neg
    have hae : (fun x ↦ fderiv ℝ (fun θ' ↦ q θ' x * F (p x / q θ' x)) θ₀) =ᵐ[lam]
        fun x ↦ c x • fderiv ℝ (fun θ' ↦ q θ' x) θ₀ := by
      filter_upwards [hq_diff] with x hx
      have hf := hasFDerivAt_divGen_integrand hg_mono hg_diff (hp_pos x)
        (fun θ' ↦ q θ' x) (hq_pos θ₀ hθ₀ x) (hx θ₀ hθ₀)
      have hlog := ((hx θ₀ hθ₀).hasFDerivAt.log (hq_pos θ₀ hθ₀ x).ne').fderiv
      rw [hf.fderiv, hlog, smul_smul, mul_assoc (entropyWeight g _), ← div_eq_mul_inv,
        ← add_smul, ← neg_smul]
    exact (hc_meas.aestronglyMeasurable.smul hq'_meas).congr hae.symm
  have hDdiv_int := hbound₂_int.mono' hF'_meas (hF'_bound.mono fun x hx ↦ hx θ₀ hθ₀)
  have hdiv_diff : ∀ᵐ x ∂lam, ∀ θ ∈ s, HasFDerivAt (fun θ' ↦ q θ' x * F (p x / q θ' x))
      (fderiv ℝ (fun θ' ↦ q θ' x * F (p x / q θ' x)) θ) θ := by
    filter_upwards [hq_diff] with x hx θ hθ
    exact (hasFDerivAt_divGen_integrand hg_mono hg_diff (hp_pos x)
      (fun θ' ↦ q θ' x) (hq_pos θ hθ x) (hx θ hθ)).differentiableAt.hasFDerivAt
  have hdiv_deriv := hasFDerivAt_integral_of_dominated_of_fderiv_le hs hF_meas hF_int hF'_meas
    hF'_bound hbound₂_int hdiv_diff
  exact min_div_estimating_eq hg_mono hg_diff hp_pos hp_meas hs (hq_pos θ₀ hθ₀) hq_norm
    (hq_diff.mono fun x hx ↦ hx θ₀ hθ₀) hDq_int hDdiv_int hq_deriv hdiv_deriv hmin

/-- **Proposition `prop:min-div-estimating` (`fDiv` form)**: when `g` is admissible and
differentiable on `(0, ∞)` and `θ₀` is an interior local minimizer of
`θ ↦ (fDiv (divGenOfEntropyGen g) P (lam.withDensity (ofReal ∘ q θ))).toReal`, the weighted
score estimating equation holds in terms of `fisherScore`. -/
theorem min_div_estimating_eq_fDiv {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace X] {lam : Measure X} {g : ℝ → ℝ}
    (hg_adm : AdmissibleGen g)
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0))
    (hg_diff : DifferentiableOn ℝ g (Set.Ioi 0))
    {p : X → ℝ} (hp_pos : ∀ x, 0 < p x) (hp_meas : AEMeasurable p lam)
    (hp_int : ∫ x, p x ∂lam = 1)
    {q : E → X → ℝ} {θ₀ : E} {s : Set E} (hs : s ∈ 𝓝 θ₀)
    (hq_pos : ∀ θ ∈ s, ∀ x, 0 < q θ x)
    (hq_meas : ∀ θ ∈ s, AEMeasurable (q θ) lam)
    (hq_norm : ∀ θ ∈ s, ∫ x, q θ x ∂lam = 1)
    (hq_diff : ∀ᵐ x ∂lam, DifferentiableAt ℝ (fun θ ↦ q θ x) θ₀)
    (hDq_int : Integrable (fun x ↦ fderiv ℝ (fun θ ↦ q θ x) θ₀) lam)
    (hDdiv_int : Integrable (fun x ↦
      fderiv ℝ (fun θ ↦ q θ x * divGenOfEntropyGen g (p x / q θ x)) θ₀) lam)
    (hq_deriv : HasFDerivAt (fun θ ↦ ∫ x, q θ x ∂lam)
      (∫ x, fderiv ℝ (fun θ ↦ q θ x) θ₀ ∂lam) θ₀)
    (hdiv_deriv : HasFDerivAt (fun θ ↦ ∫ x, q θ x * divGenOfEntropyGen g (p x / q θ x) ∂lam)
      (∫ x, fderiv ℝ (fun θ ↦ q θ x * divGenOfEntropyGen g (p x / q θ x)) θ₀ ∂lam) θ₀)
    (hdiv_int : ∀ θ ∈ s, Integrable (fun x ↦ q θ x * divGenOfEntropyGen g (p x / q θ x)) lam)
    (hmin : IsLocalMin (fun θ ↦
      (fDiv (divGenOfEntropyGen g)
        (lam.withDensity (fun x ↦ ENNReal.ofReal (p x)))
        (lam.withDensity (fun x ↦ ENNReal.ofReal (q θ x)))).toReal) θ₀) :
    let P := lam.withDensity (fun x ↦ ENNReal.ofReal (p x))
    (∫ x, (entropyWeight g (p x / q θ₀ x) * p x) • fisherScore q θ₀ x ∂lam = 0) ∧
      (∫ x, entropyWeight g (p x / q θ₀ x) • fisherScore q θ₀ x ∂P = 0) := by
  set F := divGenOfEntropyGen g
  have hF_cvx := ((admissibleGen_iff_strictConvexOn_divGen hg_mono).mp hg_adm).convexOn
  set P := lam.withDensity (fun x ↦ ENNReal.ofReal (p x))
  have : IsProbabilityMeasure P :=
    withDensity_isProb_of_integral hp_pos (integrable_of_integral_eq_one hp_int) hp_int
  have hfdiv_eq : ∀ θ ∈ s,
      (fDiv F P (lam.withDensity (fun x ↦ ENNReal.ofReal (q θ x)))).toReal =
        ∫ x, q θ x * F (p x / q θ x) ∂lam := by
    intro θ hθ
    set Q := lam.withDensity (fun x ↦ ENNReal.ofReal (q θ x))
    have : IsProbabilityMeasure Q := withDensity_isProb_of_integral (hq_pos θ hθ)
      (integrable_of_integral_eq_one (hq_norm θ hθ)) (hq_norm θ hθ)
    have hPQ : P ≪ Q := (withDensity_absolutelyContinuous lam _).trans
      (lam_ac_withDensity_of_pos (hq_pos θ hθ) (hq_meas θ hθ))
    have hQP : Q ≪ P := (withDensity_absolutelyContinuous lam _).trans
      (lam_ac_withDensity_of_pos hp_pos hp_meas)
    have hq_wd : AEMeasurable (fun x ↦ ENNReal.ofReal (q θ x)) lam :=
      ENNReal.measurable_ofReal.comp_aemeasurable (hq_meas θ hθ)
    have hr_lam : AEMeasurable (fun x ↦ ENNReal.ofReal (p x / q θ x)) lam :=
      ENNReal.measurable_ofReal.comp_aemeasurable (hp_meas.div (hq_meas θ hθ))
    have hP_wd : Q.withDensity (fun x ↦ ENNReal.ofReal (p x / q θ x)) = P := by
      dsimp only [P, Q]
      rw [← withDensity_mul₀ hq_wd hr_lam]
      exact withDensity_congr_ae (Eventually.of_forall fun x ↦ by
        rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hq_pos θ hθ x).le,
          mul_div_cancel₀ _ (hq_pos θ hθ x).ne'])
    have hrn_ae : (fun x ↦ (P.rnDeriv Q x).toReal) =ᵐ[Q] fun x ↦ p x / q θ x := by
      have h1 : P.rnDeriv Q =ᵐ[Q] fun x ↦ ENNReal.ofReal (p x / q θ x) := by
        rw [← hP_wd]; exact Measure.rnDeriv_withDensity₀ Q
          (hr_lam.mono_ac (withDensity_absolutelyContinuous lam _))
      filter_upwards [h1] with x hx
      rw [hx, ENNReal.toReal_ofReal (div_pos (hp_pos x) (hq_pos θ hθ x)).le]
    have hQ_F : Integrable (fun x ↦ F (p x / q θ x)) Q := by
      have hqnn_meas : AEMeasurable (fun x ↦ (q θ x).toNNReal) lam :=
        continuous_real_toNNReal.measurable.comp_aemeasurable (hq_meas θ hθ)
      refine (integrable_withDensity_iff_integrable_smul₀ hqnn_meas).mpr ?_
      exact (hdiv_int θ hθ).congr (Eventually.of_forall fun x ↦ by
        dsimp only; rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hq_pos θ hθ x).le])
    have hP_int_g : Integrable (fun x ↦ g (P.rnDeriv Q x).toReal) P := by
      have hQ_F' := hQ_F.congr (hrn_ae.symm.mono fun x hx ↦ congrArg F hx)
      have h1 : Integrable (fun x ↦ (P.rnDeriv Q x).toReal * g (P.rnDeriv Q x).toReal - g 1) Q :=
        (hQ_F'.const_mul (generatorSign g)).congr (Eventually.of_forall fun x ↦ by
          dsimp only [F]; rw [divGenOfEntropyGen_def, ← mul_assoc, generatorSign_sq, one_mul])
      exact (integrable_toReal_rnDeriv_mul_iff hPQ).mp
        ((h1.add (integrable_const (g 1))).congr (Eventually.of_forall fun x ↦ by
          dsimp only [Pi.add_apply]; ring))
    have h_int_F : ∫ x, F (p x / q θ x) ∂Q = ∫ x, q θ x * F (p x / q θ x) ∂lam := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hq_wd
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (hq_pos θ hθ x).le, smul_eq_mul])
    rw [fDiv_divGenOfEntropyGen_toReal_eq hPQ hQP hF_cvx hP_int_g,
      ← (fDiv_divGen_eq_ofReal_and_integral hPQ hQP hF_cvx hP_int_g).2.2,
      integral_congr_ae (hrn_ae.mono fun x hx ↦ congrArg F hx), h_int_F]
  simp_rw [fisherScore_def]
  exact min_div_estimating_eq hg_mono hg_diff hp_pos hp_meas hs
    (hq_pos θ₀ (mem_of_mem_nhds hs)) hq_norm hq_diff hDq_int hDdiv_int hq_deriv hdiv_deriv
    (hmin.congr (Filter.eventually_of_mem hs hfdiv_eq))

end Papers.arxiv_2608_13917
