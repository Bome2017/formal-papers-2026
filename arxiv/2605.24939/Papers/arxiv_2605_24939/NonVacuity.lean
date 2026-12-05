module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyue Chen, David Šiška, Lukasz Szpruch,
   "Global linear convergence of entropy-regularized softmax policy gradient beyond tabular
   MDPs", arXiv:2605.24939 (v1), https://arxiv.org/abs/2605.24939v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24939.ConvergenceAffine
public import Papers.arxiv_2605_24939.ConvergenceSimplex
public import Papers.arxiv_2605_24939.ErrataCounterexamples
public import Papers.arxiv_2605_24939.Examples
public import Papers.arxiv_2605_24939.TrigFeatures

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.VectorMeasure.Operations

/-!
# Joint Non-Vacuity Witnesses for Affine and Simplex Linear Convergence

Concrete non-degenerate intended-domain instantiations jointly satisfying every hypothesis of
`lin_cov_affine` / `lin_cov_affine_appendix` (`γ = 0`, `τ = 1`, normalized 1D trigonometric
features on `[0, 1] ⊂ ℝ¹`) and `lin_cov_simplex` / `lin_cov_simplex_appendix` (`γ = 1 / 2`, `τ = 1`,
degree-1 Bernstein polynomial features with a non-constant linear-MDP transition kernel on
`[0, 1] ⊂ ℝ¹`), together with proofs of strictly positive initial optimality gap and explicit
`M`-concentrability.

## Main declarations

- `Papers.arxiv_2605_24939.unitBox1Set`, `Papers.arxiv_2605_24939.UnitBox1`,
  `Papers.arxiv_2605_24939.unitBox1EquivIcc`, `Papers.arxiv_2605_24939.muBox1`:
  compact 1D unit cube `[0, 1] ⊂ ℝ¹` with uniform Lebesgue probability measure.
- `Papers.arxiv_2605_24939.gAffNonVac`, `Papers.arxiv_2605_24939.cAffNonVac`,
  `Papers.arxiv_2605_24939.nonvacuous_lin_cov_affine`,
  `Papers.arxiv_2605_24939.nonvacuous_lin_cov_affine_appendix`: joint non-vacuity and
  non-degeneracy witnesses for `exist_sol_gf_affine`, `lin_cov_affine`, and
  `lin_cov_affine_appendix`.
- `Papers.arxiv_2605_24939.gSimNonVac`, `Papers.arxiv_2605_24939.cSimNonVac`,
  `Papers.arxiv_2605_24939.kernelSimNonVac`,
  `Papers.arxiv_2605_24939.nonvacuous_lin_cov_simplex`,
  `Papers.arxiv_2605_24939.nonvacuous_lin_cov_simplex_appendix`: joint non-vacuity and
  non-degeneracy witnesses for `exist_sol_gf_simplex`, `lin_cov_simplex`, and
  `lin_cov_simplex_appendix`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2605_24939

/-! ### Unit Cube `[0, 1] ⊂ ℝ¹` and Open-Positive Uniform Probability Measure -/

section UnitBox

/-- Unit cube `[0, 1]` embedded in `Fin 1 → ℝ`. -/
@[expose] def unitBox1Set : Set (Fin 1 → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1

theorem unitBox1Set_def : unitBox1Set = Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := by rfl

theorem isCompact_unitBox1Set : IsCompact unitBox1Set :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Type of points in the unit cube `unitBox1Set ⊂ Fin 1 → ℝ`. -/
abbrev UnitBox1 : Type := unitBox1Set

instance instCompactSpaceUnitBox1 : CompactSpace UnitBox1 :=
  isCompact_iff_compactSpace.mp isCompact_unitBox1Set

instance instNonemptyUnitBox1 : Nonempty UnitBox1 :=
  ⟨⟨fun _ ↦ 0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩⟩

/-- Canonical homeomorphism between `UnitBox1` and `Set.Icc (0 : ℝ) 1`. -/
def unitBox1EquivIcc : UnitBox1 ≃ₜ Set.Icc (0 : ℝ) 1 where
  toFun x := ⟨x.1 0, x.2 0 (Set.mem_univ 0)⟩
  invFun t := ⟨fun _ ↦ t.1, fun _ _ ↦ t.2⟩
  left_inv x := Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
  right_inv _ := Subtype.ext rfl
  continuous_toFun :=
    Continuous.subtype_mk ((continuous_apply 0).comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun _ ↦ continuous_subtype_val) _

/-- Uniform Lebesgue probability measure on `UnitBox1`. -/
def muBox1 : Measure UnitBox1 :=
  muHat3.map unitBox1EquivIcc.symm

theorem muBox1_def : muBox1 = muHat3.map unitBox1EquivIcc.symm := by rfl

instance instIsProbabilityMeasureMuBox1 : IsProbabilityMeasure muBox1 :=
  (Measure.isProbabilityMeasure_map_iff
    unitBox1EquivIcc.symm.continuous.measurable.aemeasurable).mpr inferInstance

instance instIsOpenPosMeasureMuBox1 : muBox1.IsOpenPosMeasure :=
  unitBox1EquivIcc.symm.continuous.isOpenPosMeasure_map unitBox1EquivIcc.symm.surjective

theorem integral_muBox1 (F : ℝ → ℝ) :
    (∫ x : UnitBox1, F (x.1 0) ∂muBox1) = ∫ t in (0 : ℝ)..1, F t := by
  let e : Set.Icc (0 : ℝ) 1 ≃ᵐ UnitBox1 := unitBox1EquivIcc.symm.toMeasurableEquiv
  have hmap : muBox1 = muHat3.map e := by
    rw [muBox1_def]
    congr 1
  rw [hmap, MeasureTheory.integral_map_equiv e (fun x : UnitBox1 ↦ F (x.1 0))]
  have hcoord : (fun t : Set.Icc (0 : ℝ) 1 ↦ F ((e t).1 0)) = fun t ↦ F t.1 := by
    ext t
    rfl
  rw [hcoord, integral_muHat3]

theorem muBox1_map_val_ac : muBox1.map (Subtype.val : UnitBox1 → Fin 1 → ℝ) ≪ volume := by
  have hhat_ac : muHat3.map (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ≪ volume := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
    rw [Measure.map_apply measurable_subtype_coe hs, muHat3_apply]
    refine measure_mono_null ?_ hs0
    rintro x ⟨t, ht, rfl⟩
    exact ht
  let φ : ℝ ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have hvol : volume.map φ = volume := (volume_preserving_funUnique (Fin 1) ℝ).symm.map_eq
  have hcomp : (Subtype.val : UnitBox1 → Fin 1 → ℝ) ∘ unitBox1EquivIcc.symm =
      φ ∘ (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) := by
    ext t i
    rfl
  rw [muBox1_def, Measure.map_map measurable_subtype_coe
      unitBox1EquivIcc.symm.continuous.measurable,
    hcomp, ← Measure.map_map φ.measurable measurable_subtype_coe]
  refine Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
  rw [Measure.map_apply φ.measurable hs]
  refine hhat_ac ?_
  rw [← Measure.map_apply φ.measurable hs, hvol]
  exact hs0

end UnitBox

/-! ### Shared Non-Vacuity Helpers -/

section WitnessHelpers

private lemma continuous_featureScore {S A : Type*} {p : ℕ}
    [MeasurableSpace S] [MeasurableSpace A] [TopologicalSpace A]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g) (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ : EuclideanSpace ℝ (Fin p)) (s : S) (hgs : Continuous fun a ↦ g (s, a)) :
    Continuous fun a ↦ featureScore g hg hg_bdd θ (s, a) := by
  rw [show (fun a ↦ featureScore g hg hg_bdd θ (s, a)) = fun a ↦ ⟪θ, g (s, a)⟫_ℝ from
    funext fun a ↦ featureScore_apply g hg hg_bdd θ s a]
  exact continuous_const.inner hgs

private lemma softmaxPolicy_ne_of_continuous_sub_not_const {S A : Type*}
    [TopologicalSpace A] [MeasurableSpace A] [MeasurableSpace S]
    (μ : Measure A) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (f₁ f₂ : BoundedBorelMap (S × A) ℝ) (s : S)
    (hf₁ : Continuous fun a ↦ f₁ (s, a)) (hf₂ : Continuous fun a ↦ f₂ (s, a))
    (h_not_const : ¬ ∃ c : ℝ, ∀ a : A, f₁ (s, a) - f₂ (s, a) = c) :
    softmaxPolicy μ f₁ s ≠ softmaxPolicy μ f₂ s := by
  intro heq
  have hrn : (fun a ↦ ENNReal.ofReal (softmaxDensity μ f₁ s a)) =ᵐ[μ]
      fun a ↦ ENNReal.ofReal (softmaxDensity μ f₂ s a) :=
    (rnDeriv_softmaxPolicy_mu μ f₁ s).symm.trans
      ((by rw [heq] : (softmaxPolicy μ f₁ s).rnDeriv μ = (softmaxPolicy μ f₂ s).rnDeriv μ) ▸
        rnDeriv_softmaxPolicy_mu μ f₂ s)
  have hrn_real : (fun a ↦ softmaxDensity μ f₁ s a) =ᵐ[μ] fun a ↦ softmaxDensity μ f₂ s a := by
    filter_upwards [hrn] with a ha
    have htr := congrArg ENNReal.toReal ha
    rwa [ENNReal.toReal_ofReal (softmaxDensity_pos μ f₁ s a).le,
      ENNReal.toReal_ofReal (softmaxDensity_pos μ f₂ s a).le] at htr
  have hc₁ : Continuous fun a ↦ softmaxDensity μ f₁ s a := by
    rw [show (fun a ↦ softmaxDensity μ f₁ s a) =
        fun a ↦ (softmaxPartition μ f₁ s)⁻¹ * Real.exp (f₁ (s, a)) from
      funext fun a ↦ softmaxDensity_def μ f₁ s a]
    exact continuous_const.mul (Real.continuous_exp.comp hf₁)
  have hc₂ : Continuous fun a ↦ softmaxDensity μ f₂ s a := by
    rw [show (fun a ↦ softmaxDensity μ f₂ s a) =
        fun a ↦ (softmaxPartition μ f₂ s)⁻¹ * Real.exp (f₂ (s, a)) from
      funext fun a ↦ softmaxDensity_def μ f₂ s a]
    exact continuous_const.mul (Real.continuous_exp.comp hf₂)
  have hpt : ∀ a : A, softmaxDensity μ f₁ s a = softmaxDensity μ f₂ s a :=
    congrFun (Measure.eq_of_ae_eq hrn_real hc₁ hc₂)
  refine h_not_const ⟨Real.log (softmaxPartition μ f₁ s) - Real.log (softmaxPartition μ f₂ s),
    fun a ↦ ?_⟩
  have hlog := congrArg Real.log (hpt a)
  rw [log_softmaxDensity_eq, log_softmaxDensity_eq, logSoftmaxDensity_apply,
    logSoftmaxDensity_apply] at hlog
  linarith

private lemma valueGap_pos_of_forall_policy_ne {S A : Type*}
    [MeasurableSpace S] [MeasurableSpace A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (f : BoundedBorelMap (S × A) ℝ)
    (hne : ∀ s : S, softmaxPolicy μ f s ≠ optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ s) :
    0 < valueRho P c γ τ hγ₀ hγ₁ μ ρ f - optimalValueRho P c γ τ hγ₀ hγ₁ hτ μ ρ := by
  let π := softmaxPolicy μ f
  let πStar := optimalPolicy P c γ τ hγ₀ hγ₁ hτ μ
  let d₀ := occupancyMeasure P γ ρ π
  have : IsProbabilityMeasure d₀ := isProbabilityMeasure_occupancyMeasure P hγ₀ hγ₁ ρ π
  let fStar := -(τ⁻¹) • optimalQFun P c γ τ hγ₀ hγ₁ hτ μ
  let kfn : S → ℝ := fun s ↦ (klDiv (π s) (πStar s)).toReal
  have hkl_pos : ∀ s : S, 0 < kfn s := fun s ↦ by
    have hne_top : klDiv (π s) (πStar s) ≠ ∞ := by
      simpa only [π, πStar, optimalPolicy_def] using
        klDiv_softmaxPolicy_softmaxPolicy_ne_top μ f fStar s
    have hne0 : klDiv (π s) (πStar s) ≠ 0 := by
      intro h0
      exact hne s (klDiv_eq_zero_iff.mp h0)
    have hpos_e : 0 < klDiv (π s) (πStar s) := bot_lt_iff_ne_bot.mpr hne0
    exact ENNReal.toReal_pos hpos_e.ne' hne_top
  have hk_meas : Measurable kfn := by
    have h_eq : kfn = fun s ↦ ∫ a, softmaxDensity μ f s a *
        (logSoftmaxDensity μ f (s, a) - logSoftmaxDensity μ fStar (s, a)) ∂μ :=
      funext fun s ↦ by
        dsimp only [kfn, π, πStar]
        rw [optimalPolicy_def, toReal_klDiv_softmaxPolicy_softmaxPolicy, integral_softmaxPolicy]
        rfl
    rw [h_eq]
    have hsm : StronglyMeasurable (Function.uncurry fun s a ↦
        softmaxDensity μ f s a *
          (logSoftmaxDensity μ f (s, a) - logSoftmaxDensity μ fStar (s, a))) :=
      ((measurable_softmaxDensity μ f).mul
        ((logSoftmaxDensity μ f).measurable.sub
          (logSoftmaxDensity μ fStar).measurable)).stronglyMeasurable
    exact (MeasureTheory.StronglyMeasurable.integral_prod_right hsm).measurable
  have hk_int : Integrable kfn d₀ := by
    refine Integrable.of_bound hk_meas.aestronglyMeasurable
      ‖logSoftmaxDensity μ f - logSoftmaxDensity μ fStar‖ (.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (hkl_pos s).le]
    dsimp only [kfn, π, πStar]
    rw [optimalPolicy_def, toReal_klDiv_softmaxPolicy_softmaxPolicy]
    have hint : Integrable
        (fun a ↦ logSoftmaxDensity μ f (s, a) - logSoftmaxDensity μ fStar (s, a)) (π s) :=
      ((BoundedBorelMap.compL (fun a ↦ (s, a)) (measurable_const.prodMk measurable_id)
        (logSoftmaxDensity μ f - logSoftmaxDensity μ fStar)).integrable _).congr
        (.of_forall fun a ↦ by simp)
    exact (integral_mono hint (integrable_const _) fun a ↦ by
      have hle := (logSoftmaxDensity μ f - logSoftmaxDensity μ fStar).norm_coe_le_norm (s, a)
      rw [BoundedBorelMap.sub_apply, Real.norm_eq_abs] at hle
      exact (le_abs_self _).trans hle).trans_eq (by simp)
  have hint_pos : 0 < ∫ s, kfn s ∂d₀ := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun s ↦ (hkl_pos s).le) hk_int]
    have hsupp : Function.support kfn = Set.univ := by
      ext s
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact (hkl_pos s).ne'
    rw [hsupp, measure_univ]
    exact zero_lt_one
  rw [valueGap_eq_klDiv_optimal P c γ τ hγ₀ hγ₁ μ hτ ρ f]
  exact mul_pos (mul_pos hτ (inv_pos.mpr (sub_pos.mpr hγ₁))) hint_pos

end WitnessHelpers

/-! ### Joint Non-Vacuity Witness for Affine Linear Convergence (`lin_cov_affine`) -/

section AffineNonVacuity

/-- Normalized 1D trigonometric feature vector on `UnitBox1 × UnitBox1`. -/
@[expose] def gAffNonVac : UnitBox1 × UnitBox1 → EuclideanSpace ℝ (Fin 2) :=
  fun sa ↦ trigFeatureNormalized (m := 1) (fun _ _ ↦ (1 : ℤ)) (fun _ _ ↦ (1 : ℝ))
    (sa.1.1, sa.2.1)

theorem measurable_gAffNonVac : Measurable gAffNonVac :=
  (measurable_trigFeatureNormalized (m := 1) (fun _ _ ↦ (1 : ℤ)) (fun _ _ ↦ (1 : ℝ))).comp
    (measurable_subtype_coe.prodMap measurable_subtype_coe)

theorem norm_gAffNonVac_le_one (s a : UnitBox1) : ‖gAffNonVac (s, a)‖ ≤ 1 :=
  norm_trigFeatureNormalized_le_one (m := 1) _ _ _

theorem aspAffineMaxSet_gAffNonVac : AspAffineMaxSet muBox1 gAffNonVac :=
  aspAffineMaxSet_trigFeature isCompact_unitBox1Set (fun _ _ ↦ (1 : ℤ)) (fun _ _ ↦ (1 : ℝ))
    (fun j h ↦ by have := congrFun h 0; norm_num at this)
    (fun i j _ ↦ Subsingleton.elim i j)
    (fun i j h ↦ by have := congrFun h 0; norm_num at this)
    muBox1 muBox1_map_val_ac

/-- Bounded cost `c(s, a) = -(1/2) * g_0(s, a)` for the affine non-vacuity witness. -/
def cAffNonVac : BoundedBorelMap (UnitBox1 × UnitBox1) ℝ :=
  BoundedBorelMap.ofFunction (fun sa : UnitBox1 × UnitBox1 ↦ -(1 / 2 : ℝ) * gAffNonVac sa 0)
    (measurable_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.comp
      measurable_gAffNonVac))
    ⟨1, zero_le_one, fun sa ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h0 : |gAffNonVac sa 0| ≤ 1 := by
        simpa only [Real.norm_eq_abs] using
          (PiLp.norm_apply_le (gAffNonVac sa) 0).trans (norm_gAffNonVac_le_one sa.1 sa.2)
      nlinarith⟩

theorem norm_cAffNonVac_le_one : ‖cAffNonVac‖ ≤ 1 :=
  (BoundedBorelMap.norm_le zero_le_one).mpr fun sa ↦ by
    rw [cAffNonVac, BoundedBorelMap.ofFunction_apply, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h0 : |gAffNonVac sa 0| ≤ 1 := by
      simpa only [Real.norm_eq_abs] using
        (PiLp.norm_apply_le (gAffNonVac sa) 0).trans (norm_gAffNonVac_le_one sa.1 sa.2)
    nlinarith

private lemma qRealizability_affNonVac :
    QRealizability (Kernel.const (UnitBox1 × UnitBox1) muBox1) cAffNonVac 0 1 le_rfl zero_lt_one
      muBox1 gAffNonVac := by
  rw [qRealizability_def]
  intro f
  let θStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  refine ⟨θStar, fun s a ↦ ?_, fun θ' hθ' ↦ ?_⟩
  · rw [qValueFun_apply, cAffNonVac, BoundedBorelMap.ofFunction_apply, PiLp.inner_apply,
      Fin.sum_univ_two]
    simp [θStar]
    ring
  · by_contra hne
    have hdiff_ne : θ' - θStar ≠ 0 := sub_ne_zero.mpr hne
    have hpos : 0 < ‖θ' - θStar‖ := norm_pos_iff.mpr hdiff_ne
    let u : EuclideanSpace ℝ (Fin 2) := ‖θ' - θStar‖⁻¹ • (θ' - θStar)
    have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
    obtain ⟨s₀⟩ := instNonemptyUnitBox1
    refine (aspAffineMaxSet_gAffNonVac.fullAffineSpan s₀).1 u hu ⟨0, fun a ↦ ?_⟩
    have h1 := hθ' s₀ a
    have h2 : ⟪θStar, gAffNonVac (s₀, a)⟫_ℝ =
        -(1 : ℝ)⁻¹ * qValueFun (Kernel.const (UnitBox1 × UnitBox1) muBox1) cAffNonVac
          0 1 le_rfl zero_lt_one muBox1 f (s₀, a) := by
      rw [qValueFun_apply, cAffNonVac, BoundedBorelMap.ofFunction_apply, PiLp.inner_apply,
        Fin.sum_univ_two]
      simp [θStar]
      ring
    rw [show u = ‖θ' - θStar‖⁻¹ • (θ' - θStar) from rfl, real_inner_smul_left,
      inner_sub_left, h1, h2, sub_self, mul_zero]

private lemma concOne_affNonVac (E : Set UnitBox1) (hE : MeasurableSet E) :
    occupancyMeasure (Kernel.const (UnitBox1 × UnitBox1) muBox1) 0 muBox1
        (optimalPolicy (Kernel.const (UnitBox1 × UnitBox1) muBox1) cAffNonVac
          0 1 le_rfl zero_lt_one zero_lt_one muBox1) E ≤
      ENNReal.ofReal 1 * muBox1 E := by
  let P : Kernel (UnitBox1 × UnitBox1) UnitBox1 := Kernel.const _ muBox1
  let πStar := optimalPolicy P cAffNonVac 0 1 le_rfl zero_lt_one zero_lt_one muBox1
  have hkern : ∀ s₀ : UnitBox1, occupancyKernel P 0 πStar s₀ E = Measure.dirac s₀ E := by
    intro s₀
    rw [occupancyKernel_apply' P 0 πStar s₀ hE, tsum_eq_single 0]
    · have h0 : (policyTransition P πStar ^ 0 : Kernel UnitBox1 UnitBox1) = Kernel.id :=
        _root_.pow_zero _
      rw [h0, Kernel.id_apply]
      simp
    · intro t ht
      have hpow0 : (0 : ℝ) ^ t = 0 := zero_pow ht
      simp [hpow0]
  rw [occupancyMeasure_def, Measure.bind_apply hE (occupancyKernel P 0 πStar).aemeasurable]
  simp_rw [hkern]
  have hdir : (fun s₀ : UnitBox1 ↦ Measure.dirac s₀ E) = E.indicator (fun _ ↦ 1) := by
    ext s₀
    exact Measure.dirac_apply' _ hE
  rw [hdir, lintegral_indicator hE, setLIntegral_one, ENNReal.ofReal_one, one_mul]

private lemma initialGap_pos_affNonVac :
    let P : Kernel (UnitBox1 × UnitBox1) UnitBox1 := Kernel.const _ muBox1
    let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    0 < valueRho P cAffNonVac 0 1 le_rfl zero_lt_one muBox1 muBox1
          (featureScore gAffNonVac measurable_gAffNonVac norm_gAffNonVac_le_one θ₀) -
        optimalValueRho P cAffNonVac 0 1 le_rfl zero_lt_one zero_lt_one muBox1 muBox1 := by
  intro P θ₀
  refine valueGap_pos_of_forall_policy_ne P cAffNonVac le_rfl zero_lt_one zero_lt_one muBox1 muBox1
    (featureScore gAffNonVac measurable_gAffNonVac norm_gAffNonVac_le_one θ₀) fun s ↦ ?_
  obtain ⟨θStar, hθStar, huniq⟩ := exists_optimalParam_of_qRealizability P cAffNonVac 0 1
    le_rfl zero_lt_one zero_lt_one muBox1 gAffNonVac measurable_gAffNonVac norm_gAffNonVac_le_one
    qRealizability_affNonVac
  rw [hθStar.2, piTheta_def]
  refine softmaxPolicy_ne_of_continuous_sub_not_const muBox1 _ _ s
    (continuous_featureScore gAffNonVac measurable_gAffNonVac norm_gAffNonVac_le_one θ₀ s
      (aspAffineMaxSet_gAffNonVac.continuous s))
    (continuous_featureScore gAffNonVac measurable_gAffNonVac norm_gAffNonVac_le_one θStar s
      (aspAffineMaxSet_gAffNonVac.continuous s)) ?_
  rintro ⟨c₀, hc₀⟩
  let θTarget : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  have htarget_eq : θTarget = θStar := by
    refine huniq θTarget ⟨fun s' a' ↦ ?_, ?_⟩
    · rw [optimalQFun_eq_qValueFun_optimalPolicy, qValueFun_apply, cAffNonVac,
        BoundedBorelMap.ofFunction_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp [θTarget]
      ring
    · rw [optimalPolicy_def, piTheta_def]
      congr 1
      ext ⟨s', a'⟩
      rw [featureScore_apply, BoundedBorelMap.smul_apply, smul_eq_mul,
        optimalQFun_apply, cAffNonVac, BoundedBorelMap.ofFunction_apply, PiLp.inner_apply,
        Fin.sum_univ_two]
      simp [θTarget]
      ring
  have hθ_ne : θ₀ - θStar ≠ 0 := by
    intro h0
    have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    rw [PiLp.sub_apply, ← htarget_eq] at hc0
    norm_num [θ₀, θTarget] at hc0
  have hpos : 0 < ‖θ₀ - θStar‖ := norm_pos_iff.mpr hθ_ne
  let u : EuclideanSpace ℝ (Fin 2) := ‖θ₀ - θStar‖⁻¹ • (θ₀ - θStar)
  have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  refine (aspAffineMaxSet_gAffNonVac.fullAffineSpan s).1 u hu ⟨‖θ₀ - θStar‖⁻¹ * c₀, fun a ↦ ?_⟩
  have ha := hc₀ a
  rw [featureScore_apply, featureScore_apply, ← inner_sub_left] at ha
  rw [show u = ‖θ₀ - θStar‖⁻¹ • (θ₀ - θStar) from rfl, real_inner_smul_left, ha]

/-- **Joint non-vacuity and non-degeneracy witness for affine convergence**: instantiates
`exist_sol_gf_affine` and `lin_cov_affine` on `UnitBox1` with `μ = ρ = muBox1`, `γ = 0`, `τ = 1`,
`gAffNonVac`, `cAffNonVac`, and `θ₀ = (0, 1)`, with strictly positive initial optimality gap. -/
theorem nonvacuous_lin_cov_affine :
    let P : Kernel (UnitBox1 × UnitBox1) UnitBox1 := Kernel.const _ muBox1
    let γ : ℝ := 0
    let τ : ℝ := 1
    let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have hγ₀ : 0 ≤ γ := le_rfl
    have hγ₁ : γ < 1 := zero_lt_one
    have hτ : 0 < τ := zero_lt_one
    QRealizability P cAffNonVac γ τ hγ₀ hγ₁ muBox1 gAffNonVac ∧
      AspAffineMaxSet muBox1 gAffNonVac ∧
      AspInitAffine gAffNonVac muBox1 measurable_gAffNonVac norm_gAffNonVac_le_one θ₀ ∧
      0 < valueRho P cAffNonVac γ τ hγ₀ hγ₁ muBox1 muBox1
            (featureScore gAffNonVac measurable_gAffNonVac norm_gAffNonVac_le_one θ₀) -
          optimalValueRho P cAffNonVac γ τ hγ₀ hγ₁ hτ muBox1 muBox1 ∧
      ∃ θ_traj : ℝ → EuclideanSpace ℝ (Fin 2),
        ODE.IsGlobalForwardODESol
          (fun θ ↦ -objGrad P cAffNonVac γ τ hγ₀ hγ₁ muBox1 muBox1
            gAffNonVac measurable_gAffNonVac norm_gAffNonVac_le_one θ) Set.univ θ₀ θ_traj ∧
        ∃ C > 0,
          (∀ t ≥ 0,
            valueRho P cAffNonVac γ τ hγ₀ hγ₁ muBox1 muBox1
                (featureScore gAffNonVac measurable_gAffNonVac norm_gAffNonVac_le_one
                  (θ_traj t)) -
              optimalValueRho P cAffNonVac γ τ hγ₀ hγ₁ hτ muBox1 muBox1 ≤
              C * ‖objGrad P cAffNonVac γ τ hγ₀ hγ₁ muBox1 muBox1
                gAffNonVac measurable_gAffNonVac norm_gAffNonVac_le_one (θ_traj t)‖ ^ 2) ∧
          ∀ t ≥ 0,
            0 ≤ valueRho P cAffNonVac γ τ hγ₀ hγ₁ muBox1 muBox1
                  (featureScore gAffNonVac measurable_gAffNonVac norm_gAffNonVac_le_one
                    (θ_traj t)) -
                optimalValueRho P cAffNonVac γ τ hγ₀ hγ₁ hτ muBox1 muBox1 ∧
              valueRho P cAffNonVac γ τ hγ₀ hγ₁ muBox1 muBox1
                  (featureScore gAffNonVac measurable_gAffNonVac norm_gAffNonVac_le_one
                    (θ_traj t)) -
                optimalValueRho P cAffNonVac γ τ hγ₀ hγ₁ hτ muBox1 muBox1 ≤
                Real.exp (-t * C⁻¹) *
                  (valueRho P cAffNonVac γ τ hγ₀ hγ₁ muBox1 muBox1
                      (featureScore gAffNonVac measurable_gAffNonVac norm_gAffNonVac_le_one θ₀) -
                    optimalValueRho P cAffNonVac γ τ hγ₀ hγ₁ hτ muBox1 muBox1) := by
  intro P γ τ θ₀ hγ₀ hγ₁ hτ
  have h_init :
      AspInitAffine gAffNonVac muBox1 measurable_gAffNonVac norm_gAffNonVac_le_one θ₀ := by
    rw [aspInitAffine_iff]
    exact posDef_fimAt_of_aspAffineMaxSet muBox1 gAffNonVac measurable_gAffNonVac
      norm_gAffNonVac_le_one aspAffineMaxSet_gAffNonVac θ₀
  obtain ⟨θ_traj, h_sol, _⟩ := exist_sol_gf_affine P norm_cAffNonVac_le_one hγ₀ hγ₁ hτ muBox1
    muBox1 gAffNonVac measurable_gAffNonVac norm_gAffNonVac_le_one aspAffineMaxSet_gAffNonVac θ₀
  obtain ⟨C, hC_pos, hpl, hdec⟩ := lin_cov_affine P norm_cAffNonVac_le_one hγ₀ hγ₁ hτ muBox1
    muBox1 gAffNonVac measurable_gAffNonVac norm_gAffNonVac_le_one qRealizability_affNonVac
    aspAffineMaxSet_gAffNonVac h_init h_sol
  exact ⟨qRealizability_affNonVac, aspAffineMaxSet_gAffNonVac, h_init, initialGap_pos_affNonVac,
    θ_traj, h_sol, C, hC_pos, hpl, hdec⟩

/-- Explicit-rate appendix non-vacuity witness exercising `lin_cov_affine_appendix` with `M = 1`
concentrability on the affine model. -/
theorem nonvacuous_lin_cov_affine_appendix :
    let P : Kernel (UnitBox1 × UnitBox1) UnitBox1 := Kernel.const _ muBox1
    let γ : ℝ := 0
    let τ : ℝ := 1
    let M : ℝ := 1
    let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have hγ₀ : 0 ≤ γ := le_rfl
    have hγ₁ : γ < 1 := zero_lt_one
    have hτ : 0 < τ := zero_lt_one
    (∀ E, MeasurableSet E →
      occupancyMeasure P γ muBox1 (optimalPolicy P cAffNonVac γ τ hγ₀ hγ₁ hτ muBox1) E ≤
        ENNReal.ofReal M * muBox1 E) ∧
    ∃ θ_traj : ℝ → EuclideanSpace ℝ (Fin 2),
      ODE.IsGlobalForwardODESol
        (fun θ ↦ -objGrad P cAffNonVac γ τ hγ₀ hγ₁ muBox1 muBox1
          gAffNonVac measurable_gAffNonVac norm_gAffNonVac_le_one θ) Set.univ θ₀ θ_traj ∧
      ∃ R > 0,
        ‖logSoftmaxDensity muBox1 (-(τ⁻¹) • optimalQFun P cAffNonVac γ τ hγ₀ hγ₁ hτ muBox1)‖ ≤ R ∧
        (∀ t ≥ 0, θ_traj t ∈ paramBall muBox1 gAffNonVac measurable_gAffNonVac
          norm_gAffNonVac_le_one R) ∧
        let dStar := occupancyMeasure P γ muBox1
          (optimalPolicy P cAffNonVac γ τ hγ₀ hγ₁ hτ muBox1)
        let lam := Real.exp (-R - 2 * ‖θ₀‖) *
          ∫ s, (isHermitian_fimAt gAffNonVac
            (piTheta muBox1 gAffNonVac measurable_gAffNonVac norm_gAffNonVac_le_one θ₀) s
            ).minEigenvalue ∂dStar
        let C_θ₀ := (2 * (1 - γ) * τ * Real.exp (-plLogRadius γ τ R))⁻¹ * M ^ 2 * lam⁻¹ ^ 2
        0 < lam ∧ 0 < C_θ₀ ∧
          ∀ t ≥ 0,
            0 ≤ valueRho P cAffNonVac γ τ hγ₀ hγ₁ muBox1 muBox1
                  (featureScore gAffNonVac measurable_gAffNonVac norm_gAffNonVac_le_one
                    (θ_traj t)) -
                optimalValueRho P cAffNonVac γ τ hγ₀ hγ₁ hτ muBox1 muBox1 ∧
              valueRho P cAffNonVac γ τ hγ₀ hγ₁ muBox1 muBox1
                  (featureScore gAffNonVac measurable_gAffNonVac norm_gAffNonVac_le_one
                    (θ_traj t)) -
                optimalValueRho P cAffNonVac γ τ hγ₀ hγ₁ hτ muBox1 muBox1 ≤
                Real.exp (-t * C_θ₀⁻¹) *
                  (valueRho P cAffNonVac γ τ hγ₀ hγ₁ muBox1 muBox1
                      (featureScore gAffNonVac measurable_gAffNonVac norm_gAffNonVac_le_one θ₀) -
                    optimalValueRho P cAffNonVac γ τ hγ₀ hγ₁ hτ muBox1 muBox1) := by
  intro P γ τ M θ₀ hγ₀ hγ₁ hτ
  have h_init :
      AspInitAffine gAffNonVac muBox1 measurable_gAffNonVac norm_gAffNonVac_le_one θ₀ := by
    rw [aspInitAffine_iff]
    exact posDef_fimAt_of_aspAffineMaxSet muBox1 gAffNonVac measurable_gAffNonVac
      norm_gAffNonVac_le_one aspAffineMaxSet_gAffNonVac θ₀
  obtain ⟨θ_traj, h_sol, _⟩ := exist_sol_gf_affine P norm_cAffNonVac_le_one hγ₀ hγ₁ hτ muBox1
    muBox1 gAffNonVac measurable_gAffNonVac norm_gAffNonVac_le_one aspAffineMaxSet_gAffNonVac θ₀
  obtain ⟨R, hR_pos, hR_star, h_ball, hlam_pos, hC_pos, _, _, hdec⟩ :=
    lin_cov_affine_appendix P norm_cAffNonVac_le_one hγ₀ hγ₁ hτ muBox1 muBox1 gAffNonVac
      measurable_gAffNonVac norm_gAffNonVac_le_one qRealizability_affNonVac
      aspAffineMaxSet_gAffNonVac h_init concOne_affNonVac h_sol
  exact ⟨concOne_affNonVac, θ_traj, h_sol, R, hR_pos, hR_star, h_ball, hlam_pos, hC_pos, hdec⟩

end AffineNonVacuity

/-! ### Joint Non-Vacuity Witness for Simplex Linear Convergence (`lin_cov_simplex`) -/

section SimplexNonVacuity

/-- Degree-1 Bernstein simplex feature vector on `UnitBox1 × UnitBox1`. -/
@[expose] def gSimNonVac : UnitBox1 × UnitBox1 → EuclideanSpace ℝ (Fin 2) :=
  fun sa ↦ bernsteinMDPFeatures 1 (fun _ ↦ 0) ![1] 0 1 (sa.1.1, sa.2.1)

private lemma gSimNonVac_coords (s a : UnitBox1) :
    gSimNonVac (s, a) 0 = 1 - a.1 0 ∧ gSimNonVac (s, a) 1 = a.1 0 := by
  have hb : bernsteinNormH (fun _ : Fin 1 → ℝ ↦ (0 : ℝ)) (![1] : Fin 1 → ℝ) 0 1 (s.1, a.1) =
      a.1 0 := by
    rw [bernsteinNormH_def, bernsteinTildeH_apply, Fin.sum_univ_one]
    simp
  rw [gSimNonVac, bernsteinMDPFeatures_apply, bernsteinMDPFeatures_apply, hb]
  constructor <;> simp [bernsteinPolynomial]

theorem measurable_gSimNonVac : Measurable gSimNonVac :=
  (continuous_bernsteinMDPFeatures_subtype 1 continuousOn_const (![1] : Fin 1 → ℝ) 0 1).measurable

theorem norm_gSimNonVac_le_one (s a : UnitBox1) : ‖gSimNonVac (s, a)‖ ≤ 1 := by
  refine norm_bernsteinMDPFeatures_le_one 1 zero_lt_one ?_ ?_
  · rw [bernsteinTildeH_apply, Fin.sum_univ_one]; simp [(a.2 0 (Set.mem_univ 0)).1]
  · rw [bernsteinTildeH_apply, Fin.sum_univ_one]; simp [(a.2 0 (Set.mem_univ 0)).2]

theorem aspSimplexMaxSet_gSimNonVac : AspSimplexMaxSet muBox1 gSimNonVac :=
  aspSimplexMaxSet_bernsteinMDPFeatures isCompact_unitBox1Set 1 (fun _ ↦ 0)
    (fun h ↦ by have := congrFun h 0; norm_num at this) zero_lt_one
    (fun s _ a ha ↦ by
      rw [bernsteinTildeH_apply, Fin.sum_univ_one]
      have ha0 := ha 0 (Set.mem_univ 0)
      simpa using ha0)
    muBox1 muBox1_map_val_ac

private lemma linearIndependent_gSimNonVac :
    LinearIndependent ℝ (fun i : Fin 2 ↦ fun sa : UnitBox1 × UnitBox1 ↦ gSimNonVac sa i) := by
  rw [linearIndependent_featureCoords_iff]
  intro v hv
  obtain ⟨s₀⟩ := instNonemptyUnitBox1
  let a₀ : UnitBox1 := ⟨fun _ ↦ 0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  let a₁ : UnitBox1 := ⟨fun _ ↦ 1, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩⟩
  have h0 := hv s₀ a₀
  have h1 := hv s₀ a₁
  rw [PiLp.inner_apply, Fin.sum_univ_two, (gSimNonVac_coords s₀ a₀).1,
    (gSimNonVac_coords s₀ a₀).2] at h0
  rw [PiLp.inner_apply, Fin.sum_univ_two, (gSimNonVac_coords s₀ a₁).1,
    (gSimNonVac_coords s₀ a₁).2] at h1
  ext i
  fin_cases i
  · simpa [a₀] using h0
  · simpa [a₁] using h1

/-- Cost weight vector `(1/2, -1/2)` for the simplex linear-MDP witness. -/
def wSimNonVac : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, -(1 / 2 : ℝ)]

/-- Bounded linear-MDP cost `c(s, a) = ⟨wSimNonVac, gSimNonVac(s, a)⟩ = 1/2 - a_0`. -/
def cSimNonVac : BoundedBorelMap (UnitBox1 × UnitBox1) ℝ :=
  BoundedBorelMap.ofFunction (fun sa : UnitBox1 × UnitBox1 ↦ ⟪wSimNonVac, gSimNonVac sa⟫_ℝ)
    ((continuous_const.inner continuous_id).measurable.comp measurable_gSimNonVac)
    ⟨1, zero_le_one, fun sa ↦ by
      rw [Real.norm_eq_abs]
      have hw : ‖wSimNonVac‖ ≤ 1 := by
        have hsq : ‖wSimNonVac‖ ^ 2 ≤ 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          norm_num [wSimNonVac]
        nlinarith [norm_nonneg wSimNonVac]
      calc |⟪wSimNonVac, gSimNonVac sa⟫_ℝ|
          ≤ ‖wSimNonVac‖ * ‖gSimNonVac sa‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * 1 := mul_le_mul hw (norm_gSimNonVac_le_one sa.1 sa.2) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1⟩

private lemma cSimNonVac_apply (s a : UnitBox1) :
    cSimNonVac (s, a) = ⟪wSimNonVac, gSimNonVac (s, a)⟫_ℝ :=
  BoundedBorelMap.ofFunction_apply _ _ _ (s, a)

theorem norm_cSimNonVac_le_one : ‖cSimNonVac‖ ≤ 1 :=
  (BoundedBorelMap.norm_le zero_le_one).mpr fun sa ↦ by
    rw [cSimNonVac_apply, Real.norm_eq_abs]
    have hw : ‖wSimNonVac‖ ≤ 1 := by
      have hsq : ‖wSimNonVac‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        norm_num [wSimNonVac]
      nlinarith [norm_nonneg wSimNonVac]
    calc |⟪wSimNonVac, gSimNonVac sa⟫_ℝ|
        ≤ ‖wSimNonVac‖ * ‖gSimNonVac sa‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * 1 := mul_le_mul hw (norm_gSimNonVac_le_one sa.1 sa.2) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

private def transDensSimNonVac (sa : UnitBox1 × UnitBox1) (s' : UnitBox1) : ℝ :=
  (1 - sa.2.1 0) + sa.2.1 0 * (2 * s'.1 0)

private lemma transDensSimNonVac_nonneg (sa : UnitBox1 × UnitBox1) (s' : UnitBox1) :
    0 ≤ transDensSimNonVac sa s' := by
  have ha := sa.2.2 0 (Set.mem_univ 0)
  have hs' := s'.2 0 (Set.mem_univ 0)
  dsimp only [transDensSimNonVac]
  nlinarith [ha.1, ha.2, hs'.1, hs'.2]

private lemma transDensSimNonVac_le_two (sa : UnitBox1 × UnitBox1) (s' : UnitBox1) :
    transDensSimNonVac sa s' ≤ 2 := by
  have ha := sa.2.2 0 (Set.mem_univ 0)
  have hs' := s'.2 0 (Set.mem_univ 0)
  dsimp only [transDensSimNonVac]
  nlinarith [ha.1, ha.2, hs'.1, hs'.2]

private lemma measurable_transDensSimNonVac :
    Measurable (Function.uncurry fun sa (s' : UnitBox1) ↦
      ENNReal.ofReal (transDensSimNonVac sa s')) := by
  refine ENNReal.measurable_ofReal.comp ?_
  have ha : Measurable fun p : (UnitBox1 × UnitBox1) × UnitBox1 ↦ p.1.2.1 0 :=
    (measurable_pi_apply 0).comp (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst))
  have hs' : Measurable fun p : (UnitBox1 × UnitBox1) × UnitBox1 ↦ p.2.1 0 :=
    (measurable_pi_apply 0).comp (measurable_subtype_coe.comp measurable_snd)
  exact (measurable_const.sub ha).add (ha.mul (measurable_const.mul hs'))

/-- Non-constant linear-MDP transition kernel `(1 - a_0) μ + a_0 (2 s'_0 μ)` on `UnitBox1`. -/
def kernelSimNonVac : Kernel (UnitBox1 × UnitBox1) UnitBox1 :=
  Kernel.withDensity (Kernel.const (UnitBox1 × UnitBox1) muBox1)
    (fun sa s' ↦ ENNReal.ofReal (transDensSimNonVac sa s'))

private lemma integral_transDensSimNonVac (sa : UnitBox1 × UnitBox1) :
    ∫ s', transDensSimNonVac sa s' ∂muBox1 = 1 := by
  have h_eq : (fun s' : UnitBox1 ↦ transDensSimNonVac sa s') =
      fun s' ↦ (1 - sa.2.1 0) + (2 * sa.2.1 0) * s'.1 0 := funext fun s' ↦ by
    dsimp only [transDensSimNonVac]; ring
  rw [h_eq, integral_muBox1 (fun t : ℝ ↦ (1 - sa.2.1 0) + (2 * sa.2.1 0) * t)]
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (1 - sa.2.1 0) * x + sa.2.1 0 * x ^ 2)
        ((1 - sa.2.1 0) + (2 * sa.2.1 0) * t) t := fun t _ ↦
    (((hasDerivAt_id t).const_mul _).add
      ((hasDerivAt_pow 2 t).const_mul _)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
  norm_num

instance instIsMarkovKernelSimNonVac : IsMarkovKernel kernelSimNonVac where
  isProbabilityMeasure sa := by
    constructor
    rw [kernelSimNonVac, Kernel.withDensity_apply _ measurable_transDensSimNonVac,
      Kernel.const_apply, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hcont : Measurable (fun s' ↦ transDensSimNonVac sa s') := by
      have ha : Measurable (fun _ : UnitBox1 ↦ sa.2.1 0) := measurable_const
      have hs' : Measurable (fun s' : UnitBox1 ↦ s'.1 0) :=
        (measurable_pi_apply 0).comp measurable_subtype_coe
      exact (measurable_const.sub ha).add (ha.mul (measurable_const.mul hs'))
    have hint' : Integrable (fun s' ↦ transDensSimNonVac sa s') muBox1 :=
      Integrable.of_bound hcont.aestronglyMeasurable 2 (.of_forall fun s' ↦ by
        rw [Real.norm_of_nonneg (transDensSimNonVac_nonneg sa s')]
        exact transDensSimNonVac_le_two sa s')
    rw [← ofReal_integral_eq_lintegral_ofReal hint' (.of_forall (transDensSimNonVac_nonneg sa)),
      integral_transDensSimNonVac, ENNReal.ofReal_one]

private lemma kernelSimNonVac_apply (sa : UnitBox1 × UnitBox1) :
    kernelSimNonVac sa =
      muBox1.withDensity (fun s' ↦ ENNReal.ofReal (transDensSimNonVac sa s')) := by
  rw [kernelSimNonVac, Kernel.withDensity_apply _ measurable_transDensSimNonVac, Kernel.const_apply]

private def ν₁SimNonVac : Measure UnitBox1 :=
  muBox1.withDensity (fun s' ↦ ENNReal.ofReal (2 * s'.1 0))

private lemma measurable_densNu1SimNonVac :
    Measurable (fun s' : UnitBox1 ↦ ENNReal.ofReal (2 * s'.1 0)) :=
  ENNReal.measurable_ofReal.comp
    (measurable_const.mul ((measurable_pi_apply 0).comp measurable_subtype_coe))

private instance instIsProbabilityMeasureNu1SimNonVac : IsProbabilityMeasure ν₁SimNonVac := by
  constructor
  rw [ν₁SimNonVac, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hm : Measurable (fun s' : UnitBox1 ↦ 2 * s'.1 0) :=
    measurable_const.mul ((measurable_pi_apply 0).comp measurable_subtype_coe)
  have hint : Integrable (fun s' : UnitBox1 ↦ 2 * s'.1 0) muBox1 :=
    Integrable.of_bound hm.aestronglyMeasurable 2 (.of_forall fun s' ↦ by
      have hs' := s'.2 0 (Set.mem_univ 0)
      rw [Real.norm_of_nonneg (by linarith [hs'.1])]
      linarith [hs'.2])
  have hint_eq : ∫ s' : UnitBox1, 2 * s'.1 0 ∂muBox1 = 1 := by
    rw [integral_muBox1 (fun t : ℝ ↦ 2 * t)]
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := fun t _ ↦ by
      simpa using (hasDerivAt_pow 2 t)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1)]
    norm_num
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun s' ↦ mul_nonneg zero_le_two (s'.2 0 (Set.mem_univ 0)).1),
    hint_eq, ENNReal.ofReal_one]

private lemma isLinearMDP_simNonVac :
    let ψ : Fin 2 → SignedMeasure UnitBox1 := ![muBox1.toSignedMeasure, ν₁SimNonVac.toSignedMeasure]
    IsLinearMDP kernelSimNonVac cSimNonVac gSimNonVac wSimNonVac ψ := by
  intro ψ
  rw [isLinearMDP_def]
  refine ⟨fun s a ↦ cSimNonVac_apply s a, fun s a ↦ ?_⟩
  have ha0 : 0 ≤ gSimNonVac (s, a) 0 := by
    rw [(gSimNonVac_coords s a).1]
    linarith [(a.2 0 (Set.mem_univ 0)).2]
  have ha1 : 0 ≤ gSimNonVac (s, a) 1 := by
    rw [(gSimNonVac_coords s a).2]
    exact (a.2 0 (Set.mem_univ 0)).1
  have hmeas_eq : kernelSimNonVac (s, a) =
      ENNReal.ofReal (gSimNonVac (s, a) 0) • muBox1 +
        ENNReal.ofReal (gSimNonVac (s, a) 1) • ν₁SimNonVac := by
    rw [kernelSimNonVac_apply]
    have hfun : (fun s' : UnitBox1 ↦ ENNReal.ofReal (transDensSimNonVac (s, a) s')) =
        (ENNReal.ofReal (gSimNonVac (s, a) 0) • fun _ : UnitBox1 ↦ (1 : ℝ≥0∞)) +
          (ENNReal.ofReal (gSimNonVac (s, a) 1) •
            fun s' : UnitBox1 ↦ ENNReal.ofReal (2 * s'.1 0)) := by
      ext s'
      have hs'_nn : 0 ≤ 2 * s'.1 0 := by linarith [(s'.2 0 (Set.mem_univ 0)).1]
      dsimp only [transDensSimNonVac, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← (gSimNonVac_coords s a).1, ← (gSimNonVac_coords s a).2,
        ENNReal.ofReal_add ha0 (mul_nonneg ha1 hs'_nn), ENNReal.ofReal_mul ha1, mul_one]
    have hm_left :
        Measurable (ENNReal.ofReal (gSimNonVac (s, a) 0) • fun _ : UnitBox1 ↦ (1 : ℝ≥0∞)) :=
      (measurable_const : Measurable fun _ : UnitBox1 ↦ (1 : ℝ≥0∞)).const_smul _
    rw [hfun, withDensity_add_left hm_left, withDensity_smul _ measurable_const,
      withDensity_smul _ measurable_densNu1SimNonVac,
      show (fun _ : UnitBox1 ↦ (1 : ℝ≥0∞)) = (1 : UnitBox1 → ℝ≥0∞) from rfl, withDensity_one]
    rfl
  ext E hE
  rw [Measure.toSignedMeasure_apply_measurable hE, Measure.real_def, hmeas_eq, add_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top muBox1 E))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν₁SimNonVac E)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha0, ENNReal.toReal_ofReal ha1,
    Fin.sum_univ_two]
  simp only [add_apply, smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ψ,
    Measure.toSignedMeasure_apply_measurable hE, Measure.real_def, smul_eq_mul]

private lemma featureCovAt_gSimNonVac_zero (s : UnitBox1) :
    featureCovAt gSimNonVac
        (piTheta muBox1 gSimNonVac measurable_gSimNonVac norm_gSimNonVac_le_one 0) s =
      !![(1 / 3 : ℝ), 1 / 6; 1 / 6, 1 / 3] := by
  have hpi :
      piTheta muBox1 gSimNonVac measurable_gSimNonVac norm_gSimNonVac_le_one 0 s = muBox1 := by
    have hpart : softmaxPartition muBox1
        (featureScore gSimNonVac measurable_gSimNonVac norm_gSimNonVac_le_one 0) s = 1 := by
      rw [softmaxPartition_def]; simp [featureScore_apply]
    have hdens : (fun a ↦ ENNReal.ofReal (softmaxDensity muBox1
        (featureScore gSimNonVac measurable_gSimNonVac norm_gSimNonVac_le_one 0) s a)) = 1 := by
      ext a; simp [softmaxDensity_def, hpart, featureScore_apply]
    rw [piTheta_def, softmaxPolicy_apply, hdens, withDensity_one]
  have h00 : ∫ t in (0 : ℝ)..1, (1 - t) * (1 - t) = 1 / 3 := by
    have h := Polynomial.integral_eval_bernsteinPolynomial_mul (n := 1) (m := 1) (k := 0) (j := 0)
      (by norm_num) (by norm_num)
    simp only [bernsteinPolynomial, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, pow_one, one_mul] at h
    norm_num at h
    exact h
  have h01 : ∫ t in (0 : ℝ)..1, (1 - t) * t = 1 / 6 := by
    have h := Polynomial.integral_eval_bernsteinPolynomial_one_zero_mul_one_one
    simp only [bernsteinPolynomial, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, Nat.sub_zero, Nat.sub_self,
      pow_one, one_mul, mul_one] at h
    exact h
  have h11 : ∫ t in (0 : ℝ)..1, t * t = 1 / 3 := by
    have h := Polynomial.integral_eval_bernsteinPolynomial_mul (n := 1) (m := 1) (k := 1) (j := 1)
      (by norm_num) (by norm_num)
    simp only [bernsteinPolynomial, Polynomial.eval_X, Nat.choose_self, Nat.cast_one, Nat.sub_self,
      pow_zero, pow_one, one_mul, mul_one] at h
    norm_num at h
    exact h
  have h00_entry : featureCovAt gSimNonVac
      (piTheta muBox1 gSimNonVac measurable_gSimNonVac norm_gSimNonVac_le_one 0) s 0 0 = 1 / 3 := by
    rw [featureCovAt_apply, hpi]
    simp_rw [(gSimNonVac_coords s _).1]
    rw [integral_muBox1 (fun t : ℝ ↦ (1 - t) * (1 - t)), h00]
  have h01_entry : featureCovAt gSimNonVac
      (piTheta muBox1 gSimNonVac measurable_gSimNonVac norm_gSimNonVac_le_one 0) s 0 1 = 1 / 6 := by
    rw [featureCovAt_apply, hpi]
    simp_rw [(gSimNonVac_coords s _).1, (gSimNonVac_coords s _).2]
    rw [integral_muBox1 (fun t : ℝ ↦ (1 - t) * t), h01]
  have h10_entry : featureCovAt gSimNonVac
      (piTheta muBox1 gSimNonVac measurable_gSimNonVac norm_gSimNonVac_le_one 0) s 1 0 = 1 / 6 := by
    rw [featureCovAt_apply, hpi]
    simp_rw [(gSimNonVac_coords s _).2, (gSimNonVac_coords s _).1]
    rw [integral_muBox1 (fun t : ℝ ↦ t * (1 - t)),
      show (fun t : ℝ ↦ t * (1 - t)) = fun t ↦ (1 - t) * t from funext fun _ ↦ mul_comm _ _, h01]
  have h11_entry : featureCovAt gSimNonVac
      (piTheta muBox1 gSimNonVac measurable_gSimNonVac norm_gSimNonVac_le_one 0) s 1 1 = 1 / 3 := by
    rw [featureCovAt_apply, hpi]
    simp_rw [(gSimNonVac_coords s _).2]
    rw [integral_muBox1 (fun t : ℝ ↦ t * t), h11]
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using h00_entry
  · simpa using h01_entry
  · simpa using h10_entry
  · simpa using h11_entry

private lemma concTwo_simNonVac (E : Set UnitBox1) (hE : MeasurableSet E) :
    occupancyMeasure kernelSimNonVac (1 / 2) muBox1
        (optimalPolicy kernelSimNonVac cSimNonVac (1 / 2) 1 (by norm_num) (by norm_num) zero_lt_one
          muBox1) E ≤
      ENNReal.ofReal 2 * muBox1 E := by
  let γ : ℝ := 1 / 2
  have hγ₀ : 0 ≤ γ := by norm_num
  have hγ₁ : γ < 1 := by norm_num
  let πStar := optimalPolicy kernelSimNonVac cSimNonVac γ 1 hγ₀ hγ₁ zero_lt_one muBox1
  let κ := policyTransition kernelSimNonVac πStar
  have hP_le : ∀ sa : UnitBox1 × UnitBox1,
      kernelSimNonVac sa E ≤ ENNReal.ofReal 2 * muBox1 E := fun sa ↦ by
    rw [kernelSimNonVac_apply, withDensity_apply _ hE]
    calc ∫⁻ s' in E, ENNReal.ofReal (transDensSimNonVac sa s') ∂muBox1
        ≤ ∫⁻ _s' in E, ENNReal.ofReal 2 ∂muBox1 :=
          setLIntegral_mono' hE fun s' _ ↦
            ENNReal.ofReal_le_ofReal (transDensSimNonVac_le_two sa s')
      _ = ENNReal.ofReal 2 * muBox1 E := setLIntegral_const E (ENNReal.ofReal 2)
  have hκ_le : ∀ s₁ : UnitBox1, κ s₁ E ≤ ENNReal.ofReal 2 * muBox1 E := fun s₁ ↦ by
    dsimp only [κ]
    rw [policyTransition_def, Kernel.comp_apply' _ _ s₁ hE]
    calc ∫⁻ sa, kernelSimNonVac sa E ∂((Kernel.id ×ₖ πStar) s₁)
        ≤ ∫⁻ _sa, ENNReal.ofReal 2 * muBox1 E ∂((Kernel.id ×ₖ πStar) s₁) :=
          lintegral_mono hP_le
      _ = ENNReal.ofReal 2 * muBox1 E := by simp
  have hpow_le : ∀ t : ℕ, ∫⁻ s, (κ ^ t) s E ∂muBox1 ≤ ENNReal.ofReal 2 * muBox1 E := by
    intro t
    cases t with
    | zero =>
      have hpow0 : (κ ^ 0 : Kernel UnitBox1 UnitBox1) = Kernel.id := _root_.pow_zero κ
      have hdir : (fun s : UnitBox1 ↦ Measure.dirac s E) = E.indicator (fun _ ↦ 1) := by
        ext s; exact Measure.dirac_apply' _ hE
      simp_rw [hpow0, Kernel.id_apply]
      rw [hdir, lintegral_indicator hE, setLIntegral_one]
      exact le_mul_of_one_le_left (bot_le)
        (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))
    | succ n =>
      have hpow_succ : κ ^ (n + 1) = κ ∘ₖ (κ ^ n) := _root_.pow_succ' κ n
      have : IsMarkovKernel (κ ^ n) := isMarkovKernel_policyTransition_pow kernelSimNonVac πStar n
      refine (lintegral_mono fun s ↦ ?_).trans_eq (by
        rw [lintegral_const, measure_univ, mul_one])
      rw [hpow_succ, Kernel.comp_apply' _ _ s hE]
      calc ∫⁻ s₁, κ s₁ E ∂((κ ^ n) s)
          ≤ ∫⁻ _s₁, ENNReal.ofReal 2 * muBox1 E ∂((κ ^ n) s) := lintegral_mono hκ_le
        _ = ENNReal.ofReal 2 * muBox1 E := by simp
  rw [occupancyMeasure_def,
    Measure.bind_apply hE (occupancyKernel kernelSimNonVac γ πStar).aemeasurable]
  simp_rw [occupancyKernel_apply' kernelSimNonVac γ πStar _ hE]
  have hmeas : ∀ t : ℕ, AEMeasurable
      (fun s ↦ ENNReal.ofReal ((1 - γ) * γ ^ t) * (κ ^ t) s E) muBox1 := fun t ↦
    have : IsMarkovKernel (κ ^ t) := isMarkovKernel_policyTransition_pow kernelSimNonVac πStar t
    (AEMeasurable.const_mul ((κ ^ t).measurable_coe hE).aemeasurable _)
  rw [lintegral_tsum hmeas]
  calc ∑' t : ℕ, ∫⁻ s, ENNReal.ofReal ((1 - γ) * γ ^ t) * (κ ^ t) s E ∂muBox1
      = ∑' t : ℕ, ENNReal.ofReal ((1 - γ) * γ ^ t) * ∫⁻ s, (κ ^ t) s E ∂muBox1 := by
        refine tsum_congr fun t ↦ lintegral_const_mul _ ?_
        have : IsMarkovKernel (κ ^ t) :=
          isMarkovKernel_policyTransition_pow kernelSimNonVac πStar t
        exact (κ ^ t).measurable_coe hE
    _ ≤ ∑' t : ℕ, ENNReal.ofReal ((1 - γ) * γ ^ t) * (ENNReal.ofReal 2 * muBox1 E) :=
        tsum_le_tsum (fun t ↦ mul_le_mul_right (hpow_le t) _)
    _ = (∑' t : ℕ, ENNReal.ofReal ((1 - γ) * γ ^ t)) * (ENNReal.ofReal 2 * muBox1 E) :=
        ENNReal.tsum_mul_right
    _ = ENNReal.ofReal 2 * muBox1 E := by
        have hsum : Summable (fun t : ℕ ↦ (1 - γ) * γ ^ t) :=
          (summable_geometric_of_lt_one hγ₀ hγ₁).mul_left (1 - γ)
        have hnn : ∀ t : ℕ, 0 ≤ (1 - γ) * γ ^ t := fun t ↦
          mul_nonneg (sub_pos.mpr hγ₁).le (pow_nonneg hγ₀ t)
        rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum, tsum_mul_left,
          tsum_geometric_of_lt_one hγ₀ hγ₁, mul_inv_cancel₀ (sub_pos.mpr hγ₁).ne',
          ENNReal.ofReal_one, one_mul]

private lemma initialGap_pos_simNonVac :
    0 < valueRho kernelSimNonVac cSimNonVac (1 / 2) 1 (by norm_num) (by norm_num) muBox1 muBox1
          (featureScore gSimNonVac measurable_gSimNonVac norm_gSimNonVac_le_one 0) -
        optimalValueRho kernelSimNonVac cSimNonVac (1 / 2) 1 (by norm_num) (by norm_num)
          zero_lt_one muBox1 muBox1 := by
  let γ : ℝ := 1 / 2
  let τ : ℝ := 1
  have hγ₀ : 0 ≤ γ := by norm_num
  have hγ₁ : γ < 1 := by norm_num
  have hτ : 0 < τ := zero_lt_one
  let a₀ : UnitBox1 := ⟨fun _ ↦ 0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  let a₁ : UnitBox1 := ⟨fun _ ↦ 1, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩⟩
  obtain ⟨s₀⟩ := instNonemptyUnitBox1
  refine valueGap_pos_of_forall_policy_ne kernelSimNonVac cSimNonVac hγ₀ hγ₁ hτ muBox1 muBox1
    (featureScore gSimNonVac measurable_gSimNonVac norm_gSimNonVac_le_one 0) fun s ↦ ?_
  rw [optimalPolicy_def]
  have hV_const : ∀ s₁ s₂ : UnitBox1,
      optimalValueFun kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ hτ muBox1 s₁ =
        optimalValueFun kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ hτ muBox1 s₂ := by
    intro s₁ s₂
    rw [← bellmanOptOp_optimalValueFun kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ hτ muBox1,
      bellmanOptOp_apply, bellmanOptOp_apply]
    have h_eq : ∀ a : UnitBox1,
        cSimNonVac (s₁, a) +
          γ * ∫ s', optimalValueFun kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ hτ muBox1 s'
            ∂kernelSimNonVac (s₁, a) =
        cSimNonVac (s₂, a) +
          γ * ∫ s', optimalValueFun kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ hτ muBox1 s'
            ∂kernelSimNonVac (s₂, a) := fun a ↦ by
      have hc : cSimNonVac (s₁, a) = cSimNonVac (s₂, a) := by
        rw [cSimNonVac_apply, cSimNonVac_apply, PiLp.inner_apply, PiLp.inner_apply,
          Fin.sum_univ_two, Fin.sum_univ_two, (gSimNonVac_coords s₁ a).1,
          (gSimNonVac_coords s₁ a).2, (gSimNonVac_coords s₂ a).1, (gSimNonVac_coords s₂ a).2]
      have hp : kernelSimNonVac (s₁, a) = kernelSimNonVac (s₂, a) := by
        rw [kernelSimNonVac_apply, kernelSimNonVac_apply]; rfl
      rw [hc, hp]
    congr 2
    exact integral_congr_ae (.of_forall fun a ↦
      congrArg (fun x ↦ Real.exp (-x / τ)) (h_eq a))
  have hQ_cont : Continuous fun a : UnitBox1 ↦
      (-(τ⁻¹) • optimalQFun kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ hτ muBox1) (s, a) := by
    let vStar : ℝ := optimalValueFun kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ hτ muBox1 s₀
    have hq : (fun a : UnitBox1 ↦
        (-(τ⁻¹) • optimalQFun kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ hτ muBox1) (s, a)) =
        fun a ↦ -(τ⁻¹) * (1 / 2 - a.1 0 + γ * vStar) := by
      ext a
      rw [BoundedBorelMap.smul_apply, smul_eq_mul, optimalQFun_apply, cSimNonVac_apply,
        PiLp.inner_apply, Fin.sum_univ_two, (gSimNonVac_coords s a).1, (gSimNonVac_coords s a).2]
      have hint : ∫ s', optimalValueFun kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ hτ muBox1 s'
          ∂kernelSimNonVac (s, a) = vStar := by
        have : (fun s' ↦ optimalValueFun kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ hτ muBox1 s') =
            fun _ ↦ vStar := funext fun s' ↦ hV_const s' s₀
        rw [this, integral_const, probReal_univ, one_smul]
      rw [hint]
      simp only [wSimNonVac, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
        Matrix.cons_val_one, WithLp.ofLp_toLp]
      ring
    rw [hq]
    exact continuous_const.mul ((continuous_const.sub
      ((continuous_apply 0).comp continuous_subtype_val)).add continuous_const)
  refine softmaxPolicy_ne_of_continuous_sub_not_const muBox1 _ _ s
    (continuous_featureScore gSimNonVac measurable_gSimNonVac norm_gSimNonVac_le_one 0 s
      (aspSimplexMaxSet_gSimNonVac.continuous s))
    hQ_cont ?_
  rintro ⟨c₀, hc₀⟩
  have ha_diff :
      (featureScore gSimNonVac measurable_gSimNonVac norm_gSimNonVac_le_one 0 (s, a₀) -
        (-(τ⁻¹) • optimalQFun kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ hτ muBox1) (s, a₀)) -
      (featureScore gSimNonVac measurable_gSimNonVac norm_gSimNonVac_le_one 0 (s, a₁) -
        (-(τ⁻¹) • optimalQFun kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ hτ muBox1) (s, a₁)) = 0 := by
    rw [hc₀ a₀, hc₀ a₁, sub_self]
  have hscore0 :
      featureScore gSimNonVac measurable_gSimNonVac norm_gSimNonVac_le_one 0 (s, a₀) = 0 := by
    simp
  have hscore1 :
      featureScore gSimNonVac measurable_gSimNonVac norm_gSimNonVac_le_one 0 (s, a₁) = 0 := by
    simp
  have hint_eq :
      ∫ s', optimalValueFun kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ hτ muBox1 s'
        ∂kernelSimNonVac (s, a₀) =
      ∫ s', optimalValueFun kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ hτ muBox1 s'
        ∂kernelSimNonVac (s, a₁) := by
    have hv0 : (fun s' ↦ optimalValueFun kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ hτ muBox1 s') =
        fun _ ↦ optimalValueFun kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ hτ muBox1 s₀ :=
      funext fun s' ↦ hV_const s' s₀
    rw [hv0, integral_const, integral_const, probReal_univ, probReal_univ]
  rw [hscore0, hscore1, zero_sub, zero_sub, BoundedBorelMap.smul_apply, BoundedBorelMap.smul_apply,
    smul_eq_mul, smul_eq_mul, optimalQFun_apply, optimalQFun_apply, hint_eq, cSimNonVac_apply,
    cSimNonVac_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    (gSimNonVac_coords s a₀).1, (gSimNonVac_coords s a₀).2,
    (gSimNonVac_coords s a₁).1, (gSimNonVac_coords s a₁).2] at ha_diff
  simp only [wSimNonVac, τ, a₀, a₁, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one, WithLp.ofLp_toLp] at ha_diff
  norm_num at ha_diff

/-- **Joint non-vacuity and non-degeneracy witness for simplex convergence**: instantiates
`exist_sol_gf_simplex` and `lin_cov_simplex` on `UnitBox1` with `μ = ρ = muBox1`, `γ = 1 / 2`,
`τ = 1`, degree-1 Bernstein features `gSimNonVac`, non-constant linear-MDP kernel `kernelSimNonVac`,
cost `cSimNonVac`, and `θ₀ = 0`, establishing strictly positive initial optimality gap and distinct
transition laws. -/
theorem nonvacuous_lin_cov_simplex :
    let γ : ℝ := 1 / 2
    let τ : ℝ := 1
    let θ₀ : EuclideanSpace ℝ (Fin 2) := 0
    let a₀ : UnitBox1 := ⟨fun _ ↦ 0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩
    let a₁ : UnitBox1 := ⟨fun _ ↦ 1, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩⟩
    let s₀ : UnitBox1 := ⟨fun _ ↦ 0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩
    have hγ₀ : 0 ≤ γ := by norm_num
    have hγ₁ : γ < 1 := by norm_num
    have hτ : 0 < τ := zero_lt_one
    kernelSimNonVac (s₀, a₀) ≠ kernelSimNonVac (s₀, a₁) ∧
      QRealizability kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ muBox1 gSimNonVac ∧
      AspSimplexMaxSet muBox1 gSimNonVac ∧
      AspInitSimplex gSimNonVac muBox1 measurable_gSimNonVac norm_gSimNonVac_le_one θ₀ ∧
      0 < valueRho kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ muBox1 muBox1
            (featureScore gSimNonVac measurable_gSimNonVac norm_gSimNonVac_le_one θ₀) -
          optimalValueRho kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ hτ muBox1 muBox1 ∧
      ∃ θ_traj : ℝ → EuclideanSpace ℝ (Fin 2),
        ODE.IsGlobalForwardODESol
          (fun θ ↦ -objGrad kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ muBox1 muBox1
            gSimNonVac measurable_gSimNonVac norm_gSimNonVac_le_one θ) Set.univ θ₀ θ_traj ∧
        ∃ C > 0,
          (∀ t ≥ 0,
            valueRho kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ muBox1 muBox1
                (featureScore gSimNonVac measurable_gSimNonVac norm_gSimNonVac_le_one
                  (θ_traj t)) -
              optimalValueRho kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ hτ muBox1 muBox1 ≤
              C * ‖objGrad kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ muBox1 muBox1
                gSimNonVac measurable_gSimNonVac norm_gSimNonVac_le_one (θ_traj t)‖ ^ 2) ∧
          ∀ t ≥ 0,
            0 ≤ valueRho kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ muBox1 muBox1
                  (featureScore gSimNonVac measurable_gSimNonVac norm_gSimNonVac_le_one
                    (θ_traj t)) -
                optimalValueRho kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ hτ muBox1 muBox1 ∧
              valueRho kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ muBox1 muBox1
                  (featureScore gSimNonVac measurable_gSimNonVac norm_gSimNonVac_le_one
                    (θ_traj t)) -
                optimalValueRho kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ hτ muBox1 muBox1 ≤
                Real.exp (-t * C⁻¹) *
                  (valueRho kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ muBox1 muBox1
                      (featureScore gSimNonVac measurable_gSimNonVac norm_gSimNonVac_le_one θ₀) -
                    optimalValueRho kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ hτ muBox1 muBox1) := by
  intro γ τ θ₀ a₀ a₁ s₀ hγ₀ hγ₁ hτ
  have hP_ne : kernelSimNonVac (s₀, a₀) ≠ kernelSimNonVac (s₀, a₁) := by
    intro heq
    have hint := congrArg (fun m : Measure UnitBox1 ↦ ∫ s' : UnitBox1, s'.1 0 ∂m) heq
    have h0 : ∫ s' : UnitBox1, s'.1 0 ∂(kernelSimNonVac (s₀, a₀)) = 1 / 2 := by
      have hdens : kernelSimNonVac (s₀, a₀) = muBox1 := by
        rw [kernelSimNonVac_apply]
        have hf : (fun s' : UnitBox1 ↦ ENNReal.ofReal (transDensSimNonVac (s₀, a₀) s')) = 1 := by
          ext s'; simp [transDensSimNonVac, a₀]
        rw [hf, withDensity_one]
      rw [hdens, integral_muBox1 (fun t : ℝ ↦ t)]
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := fun t _ ↦
        ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 1)]
      norm_num
    have h1 : ∫ s' : UnitBox1, s'.1 0 ∂(kernelSimNonVac (s₀, a₁)) = 2 / 3 := by
      rw [kernelSimNonVac_apply, integral_withDensity_eq_integral_toReal_smul]
      · have hfun : (fun s' : UnitBox1 ↦
            (ENNReal.ofReal (transDensSimNonVac (s₀, a₁) s')).toReal • s'.1 0) =
            fun s' ↦ 2 * s'.1 0 ^ 2 := by
          ext s'
          have hnn : 0 ≤ 2 * s'.1 0 := by linarith [(s'.2 0 (Set.mem_univ 0)).1]
          dsimp only [transDensSimNonVac]
          rw [show a₁.1 0 = 1 from rfl, sub_self, zero_add, one_mul, ENNReal.toReal_ofReal hnn,
            smul_eq_mul]
          ring
        rw [hfun, integral_muBox1 (fun t : ℝ ↦ 2 * t ^ 2)]
        have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ 2 / 3 * x ^ 3) (2 * t ^ 2) t :=
          fun t _ ↦ ((hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)).congr_deriv (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1)]
        norm_num
      · exact ENNReal.measurable_ofReal.comp (measurable_const.add
          (measurable_const.mul (measurable_const.mul
            ((measurable_pi_apply 0).comp measurable_subtype_coe))))
      · exact .of_forall fun _ ↦ ENNReal.ofReal_lt_top
    linarith
  have hQ : QRealizability kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ muBox1 gSimNonVac :=
    qRealizability_of_isLinearMDP kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ muBox1 gSimNonVac
      wSimNonVac _ isLinearMDP_simNonVac linearIndependent_gSimNonVac
  have h_init :
      AspInitSimplex gSimNonVac muBox1 measurable_gSimNonVac norm_gSimNonVac_le_one θ₀ := by
    rw [aspInitSimplex_iff]
    intro s
    rw [featureCovAt_gSimNonVac_zero s]
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
    · refine Matrix.isHermitian_iff_isSymm.mpr ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp
    · rw [star_trivial]
      have hquad : x ⬝ᵥ (!![(1 / 3 : ℝ), 1 / 6; 1 / 6, 1 / 3] *ᵥ x) =
          (1 / 6 : ℝ) * (x 0 + x 1) ^ 2 + (1 / 6 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      have hxsq : 0 < x 0 ^ 2 + x 1 ^ 2 := by
        by_contra hle
        apply hx
        ext i; fin_cases i
        · have : x 0 ^ 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
          exact sq_eq_zero_iff.mp this
        · have : x 1 ^ 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
          exact sq_eq_zero_iff.mp this
      rw [hquad]
      linarith [sq_nonneg (x 0 + x 1)]
  obtain ⟨θ_traj, h_sol, _⟩ := exist_sol_gf_simplex kernelSimNonVac norm_cSimNonVac_le_one hγ₀ hγ₁
    hτ muBox1 muBox1 gSimNonVac measurable_gSimNonVac norm_gSimNonVac_le_one
    aspSimplexMaxSet_gSimNonVac θ₀
  obtain ⟨C, hC_pos, hpl, hdec⟩ := lin_cov_simplex kernelSimNonVac norm_cSimNonVac_le_one hγ₀ hγ₁
    hτ muBox1 muBox1 gSimNonVac measurable_gSimNonVac norm_gSimNonVac_le_one hQ
    aspSimplexMaxSet_gSimNonVac h_init h_sol
  exact ⟨hP_ne, hQ, aspSimplexMaxSet_gSimNonVac, h_init, initialGap_pos_simNonVac, θ_traj, h_sol,
    C, hC_pos, hpl, hdec⟩

/-- Explicit-rate appendix non-vacuity witness exercising `lin_cov_simplex_appendix` with `M = 2`
concentrability on the non-constant linear-MDP simplex model. -/
theorem nonvacuous_lin_cov_simplex_appendix :
    let γ : ℝ := 1 / 2
    let τ : ℝ := 1
    let M : ℝ := 2
    let θ₀ : EuclideanSpace ℝ (Fin 2) := 0
    have hγ₀ : 0 ≤ γ := by norm_num
    have hγ₁ : γ < 1 := by norm_num
    have hτ : 0 < τ := zero_lt_one
    (∀ E, MeasurableSet E →
      occupancyMeasure kernelSimNonVac γ muBox1
          (optimalPolicy kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ hτ muBox1) E ≤
        ENNReal.ofReal M * muBox1 E) ∧
    ∃ θ_traj : ℝ → EuclideanSpace ℝ (Fin 2),
      ODE.IsGlobalForwardODESol
        (fun θ ↦ -objGrad kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ muBox1 muBox1
          gSimNonVac measurable_gSimNonVac norm_gSimNonVac_le_one θ) Set.univ θ₀ θ_traj ∧
      ∃ R : ℝ, 0 < R ∧
        (∀ t ≥ 0, θ_traj t ∈ paramBall muBox1 gSimNonVac measurable_gSimNonVac
          norm_gSimNonVac_le_one R) ∧
        let πStar := optimalPolicy kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ hτ muBox1
        let lam := Real.exp (-R - 2 * ‖θ₀‖) *
          ∫ s, (isHermitian_featureCovAt gSimNonVac
            (piTheta muBox1 gSimNonVac measurable_gSimNonVac norm_gSimNonVac_le_one θ₀) s
            ).minEigenvalue ∂(occupancyMeasure kernelSimNonVac γ muBox1 πStar)
        let C := (2 * τ * lam ^ 2 * (1 - γ) * Real.exp (-plLogRadius γ τ R))⁻¹ * M ^ 2
        0 < lam ∧ 0 < C ∧
          ∀ t ≥ 0,
            0 ≤ valueRho kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ muBox1 muBox1
                  (featureScore gSimNonVac measurable_gSimNonVac norm_gSimNonVac_le_one
                    (θ_traj t)) -
                optimalValueRho kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ hτ muBox1 muBox1 ∧
              valueRho kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ muBox1 muBox1
                  (featureScore gSimNonVac measurable_gSimNonVac norm_gSimNonVac_le_one
                    (θ_traj t)) -
                optimalValueRho kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ hτ muBox1 muBox1 ≤
                Real.exp (-t * C⁻¹) *
                  (valueRho kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ muBox1 muBox1
                      (featureScore gSimNonVac measurable_gSimNonVac norm_gSimNonVac_le_one θ₀) -
                    optimalValueRho kernelSimNonVac cSimNonVac γ τ hγ₀ hγ₁ hτ muBox1 muBox1) := by
  intro γ τ M θ₀ hγ₀ hγ₁ hτ
  obtain ⟨_, hQ, h_asp, h_init, _, θ_traj, h_sol, _⟩ := nonvacuous_lin_cov_simplex
  obtain ⟨R, hR_pos, h_ball, hlam_pos, hC_pos, _, hdec⟩ :=
    lin_cov_simplex_appendix kernelSimNonVac norm_cSimNonVac_le_one hγ₀ hγ₁ hτ muBox1 muBox1
      gSimNonVac measurable_gSimNonVac norm_gSimNonVac_le_one hQ h_asp h_init concTwo_simNonVac
      h_sol
  exact ⟨concTwo_simNonVac, θ_traj, h_sol, R, hR_pos, h_ball, hlam_pos, hC_pos, hdec⟩

end SimplexNonVacuity

end Papers.arxiv_2605_24939

end
