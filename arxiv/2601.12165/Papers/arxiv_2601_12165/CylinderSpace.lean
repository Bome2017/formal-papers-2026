module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Severin Schraven, Simone Warzel,
   "Fractional Quantum Hall States: Infinite Matrix Product Representation and its
   Implications", arXiv:2601.12165 (v3), https://arxiv.org/abs/2601.12165. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Complex.HolomorphicFunctions.Lp.Convergence

/-!
# Cylinder Bargmann Hilbert Space, Orbitals, and Half-Cylinder Subspace

Formalization of Section 1.2.2 (`Cylinder geometry`) of Schraven and Warzel,
*"Fractional Quantum Hall States: Infinite Matrix Product Representation and its Implications"*
(`arXiv:2601.12165v3`): cylinder measure `cylMeasure γ`, Hilbert space `CylinderBargmannSpace γ`,
orthonormal orbitals `cylOrbital γ` (`k : ℤ`), completeness, and half-cylinder `cylHalfSpace γ`.

## Main declarations

- `cylMeasure`, `instIsFiniteMeasureCylMeasure`, `instSigmaFiniteCylMeasure`,
  `cylMeasure_pos_of_isOpen`, `integral_cylMeasure_eq`, `integral_cylMeasure_mul`
- `cylBargmannSubmodule`, `isClosed_cylBargmannSubmodule`, `CylinderBargmannSpace`,
  `CylinderBargmannSpace.ofEntire`, `CylinderBargmannSpace.norm_sq_eq_integral`,
  `CylinderBargmannSpace.inner_eq_integral`, `CylinderBargmannSpace.eq_of_ae_eq`
- `memLp_cylOrbital`, `cylOrbital`, `inner_cylOrbital`, `orthonormal_cylOrbital`,
  `orthogonal_span_cylOrbital_eq_bot`, `cylOrbitalBasis`
- `cylHalfSpace`, `isClosed_cylHalfSpace`, `completeSpace_cylHalfSpace`, `cylHalfOrbital`,
  `orthonormal_cylHalfOrbital`, `orthogonal_span_cylHalfOrbital_eq_bot`, `cylHalfBasis`

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2601_12165

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal ComplexConjugate Interval

/-! ### 1. Cylinder Measure and Product Integration -/

private def cylGaussMeasure : Measure ℝ :=
  (volume : Measure ℝ).withDensity fun x ↦ ENNReal.ofReal (Real.exp (-x ^ 2))

private lemma measurable_cylDensity :
    Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-x ^ 2)) := by fun_prop

private lemma isFiniteMeasure_cylGaussMeasure : IsFiniteMeasure cylGaussMeasure := ⟨by
  rw [cylGaussMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2)) volume := by
    simpa using integrable_exp_neg_mul_sq one_pos
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  exact ENNReal.ofReal_lt_top⟩

/-- Cylinder measure `exp(-x^2) dx dy` on `ℝ × [0, 2π/γ)`, realized as a product measure on
`ℝ × ℝ`. -/
@[expose] def cylMeasure (γ : ℝ) : Measure (ℝ × ℝ) :=
  ((volume : Measure ℝ).withDensity fun x ↦ ENNReal.ofReal (Real.exp (-x ^ 2))).prod
    ((volume : Measure ℝ).restrict (Set.Ico 0 (2 * Real.pi / γ)))

/-- Definitional equation for `cylMeasure`. -/
theorem cylMeasure_def (γ : ℝ) : cylMeasure γ =
    ((volume : Measure ℝ).withDensity fun x ↦ ENNReal.ofReal (Real.exp (-x ^ 2))).prod
      ((volume : Measure ℝ).restrict (Set.Ico 0 (2 * Real.pi / γ))) := rfl

/-- `cylMeasure γ` is a finite measure on `ℝ × ℝ`. -/
instance instIsFiniteMeasureCylMeasure (γ : ℝ) : IsFiniteMeasure (cylMeasure γ) := by
  have : IsFiniteMeasure cylGaussMeasure := isFiniteMeasure_cylGaussMeasure
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ico 0 (2 * Real.pi / γ))) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ico]
        exact ENNReal.ofReal_lt_top⟩
  rw [cylMeasure_def]; change IsFiniteMeasure (cylGaussMeasure.prod _); infer_instance

/-- `cylMeasure γ` is `σ`-finite on `ℝ × ℝ`. -/
instance instSigmaFiniteCylMeasure (γ : ℝ) : SigmaFinite (cylMeasure γ) := inferInstance

/-- `cylMeasure γ` assigns strictly positive measure to any open set meeting `ℝ × (0, 2π/γ)`. -/
theorem cylMeasure_pos_of_isOpen {γ : ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hne : (U ∩ (Set.univ ×ˢ Set.Ioo 0 (2 * Real.pi / γ))).Nonempty) : 0 < cylMeasure γ U := by
  obtain ⟨⟨x₀, y₀⟩, hpU, -, hy₀⟩ := hne
  obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ :=
    isOpen_prod_iff.mp (hU.inter (isOpen_univ.prod isOpen_Ioo)) x₀ y₀ ⟨hpU, trivial, hy₀⟩
  have : cylGaussMeasure.IsOpenPosMeasure :=
    (withDensity_absolutelyContinuous' measurable_cylDensity.aemeasurable
      (ae_of_all _ fun x ↦ by
        simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact Real.exp_pos _)).isOpenPosMeasure
  have hposA : 0 < cylGaussMeasure A := hA.measure_pos cylGaussMeasure ⟨x₀, hxA⟩
  have hposB : 0 < ((volume : Measure ℝ).restrict (Set.Ico 0 (2 * Real.pi / γ))) B := by
    rw [Measure.restrict_apply hB.measurableSet,
      inter_eq_left.mpr fun y hy ↦ Ioo_subset_Ico_self (hAB (mk_mem_prod hxA hy)).2.2]
    exact hB.measure_pos volume ⟨y₀, hyB⟩
  calc 0 < cylGaussMeasure A * ((volume : Measure ℝ).restrict (Set.Ico 0 (2 * Real.pi / γ))) B :=
        ENNReal.mul_pos hposA.ne' hposB.ne'
    _ = cylMeasure γ (A ×ˢ B) := by rw [cylMeasure_def]; exact (Measure.prod_prod A B).symm
    _ ≤ cylMeasure γ U := measure_mono (hAB.trans inter_subset_left)

/-- Iterated integral formula for integrable functions against `cylMeasure γ` (`0 ≤ γ`). -/
theorem integral_cylMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ} (hγ : 0 ≤ γ) {f : ℝ × ℝ → E} (hf : Integrable f (cylMeasure γ)) :
    (∫ p : ℝ × ℝ, f p ∂cylMeasure γ) =
      ∫ x : ℝ, Real.exp (-x ^ 2) • ∫ y in (0 : ℝ)..2 * Real.pi / γ, f (x, y) := by
  rw [cylMeasure_def] at hf ⊢
  rw [integral_prod _ hf, integral_withDensity_eq_integral_toReal_smul measurable_cylDensity
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,
    Measure.restrict_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (div_nonneg (by positivity) hγ)]

/-- Separation of variables for product integrands `f x * g y` against `cylMeasure γ`
(`0 ≤ γ`). -/
theorem integral_cylMeasure_mul {γ : ℝ} (hγ : 0 ≤ γ) (f g : ℝ → ℂ) :
    (∫ p : ℝ × ℝ, f p.1 * g p.2 ∂cylMeasure γ) =
      (∫ x : ℝ, (Real.exp (-x ^ 2) : ℂ) * f x) * (∫ y in (0 : ℝ)..2 * Real.pi / γ, g y) := by
  rw [cylMeasure_def, integral_prod_mul, integral_withDensity_eq_integral_toReal_smul
    measurable_cylDensity (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1
  · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul]
  · rw [Measure.restrict_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (div_nonneg (by positivity) hγ)]

/-! ### 2. Cylinder Bargmann Submodule and Closedness -/

/-- The complex linear submodule of `Lp ℂ 2 (cylMeasure γ)` consisting of equivalence classes
admitting a `(2πi/γ)`-periodic entire representative `f : ℂ → ℂ`. -/
@[expose] def cylBargmannSubmodule (γ : ℝ) : Submodule ℂ (Lp ℂ 2 (cylMeasure γ)) where
  carrier := {u | ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
    (∀ z : ℂ, f (z + ((2 * Real.pi / γ : ℝ) : ℂ) * Complex.I) = f z) ∧
    u =ᵐ[cylMeasure γ] fun p : ℝ × ℝ ↦ f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)}
  zero_mem' := ⟨0, differentiable_const 0, fun _ ↦ rfl,
    (Lp.coeFn_zero ℂ 2 (cylMeasure γ)).trans (ae_of_all _ fun _ ↦ rfl)⟩
  add_mem' := fun {u v} ⟨f, hf, hpf, hu⟩ ⟨g, hg, hpg, hv⟩ ↦
    ⟨f + g, hf.add hg, fun z ↦ show f _ + g _ = f _ + g _ by rw [hpf z, hpg z],
      (Lp.coeFn_add u v).trans (hu.add hv)⟩
  smul_mem' := fun c {u} ⟨f, hf, hpf, hu⟩ ↦
    ⟨c • f, hf.const_smul c, fun z ↦ show c * f _ = c * f _ by rw [hpf z],
      (Lp.coeFn_smul c u).trans (hu.const_smul c)⟩

/-- Membership characterization for `cylBargmannSubmodule`. -/
@[simp, grind =] theorem mem_cylBargmannSubmodule_iff {γ : ℝ} {u : Lp ℂ 2 (cylMeasure γ)} :
    u ∈ cylBargmannSubmodule γ ↔ ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ z : ℂ, f (z + ((2 * Real.pi / γ : ℝ) : ℂ) * Complex.I) = f z) ∧
      u =ᵐ[cylMeasure γ] fun p : ℝ × ℝ ↦ f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := Iff.rfl

private lemma setLIntegral_Ico_periodic_le {g : ℝ → ℝ≥0∞} {τ : ℝ} (hτ : 0 < τ)
    (hper : Function.Periodic g τ) (K : ℕ) :
    (∫⁻ y in Set.Ico (-(K : ℝ) * τ) ((K : ℝ) * τ), g y) ≤
      (2 * K : ℝ≥0∞) * ∫⁻ y in Set.Ico 0 τ, g y := by
  let s : Finset ℤ := Finset.Ico (-(K : ℤ)) (K : ℤ)
  let I : ℤ → Set ℝ := fun j ↦ Set.Ico ((j : ℝ) * τ) (((j + 1 : ℤ) : ℝ) * τ)
  have hcov : Set.Ico (-(K : ℝ) * τ) ((K : ℝ) * τ) ⊆ ⋃ j ∈ s, I j := fun y ⟨hy1, hy2⟩ ↦
    mem_iUnion₂.mpr ⟨⌊y / τ⌋, Finset.mem_Ico.mpr
      ⟨Int.le_floor.mpr (by push_cast; exact (le_div_iff₀ hτ).mpr hy1),
        Int.floor_lt.mpr (by push_cast; exact (div_lt_iff₀ hτ).mpr hy2)⟩,
      (le_div_iff₀ hτ).mp (Int.floor_le (y / τ)),
      by push_cast; exact (div_lt_iff₀ hτ).mp (Int.lt_floor_add_one (y / τ))⟩
  have hd : (s : Set ℤ).PairwiseDisjoint I := fun i _ j _ hij ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro y ⟨_, hi2⟩ ⟨hj1, _⟩
    rcases lt_or_gt_of_ne hij with h | h
    · have : ((i + 1 : ℤ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr h
      nlinarith
    · have : ((j + 1 : ℤ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr h
      nlinarith
  have hpiece : ∀ j : ℤ, (∫⁻ y in I j, g y) = ∫⁻ y in Set.Ico 0 τ, g y := fun j ↦ by
    have hpre : (fun y : ℝ ↦ y + (j : ℝ) * τ) ⁻¹' I j = Set.Ico 0 τ := by
      ext y; simp only [I, mem_preimage, mem_Ico]; push_cast; rw [add_mul, one_mul]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [← hpre, ← (measurePreserving_add_right (volume : Measure ℝ)
      ((j : ℝ) * τ)).setLIntegral_comp_preimage_emb (measurableEmbedding_addRight _)]
    exact setLIntegral_congr_fun (by rw [hpre]; exact measurableSet_Ico) fun y _ ↦ hper.int_mul j y
  calc (∫⁻ y in Set.Ico (-(K : ℝ) * τ) ((K : ℝ) * τ), g y)
      ≤ ∫⁻ y in ⋃ j ∈ s, I j, g y := lintegral_mono_set hcov
    _ = ∑ j ∈ s, ∫⁻ y in I j, g y := lintegral_biUnion_finset hd (fun _ _ ↦ measurableSet_Ico) g
    _ = (2 * K : ℝ≥0∞) * ∫⁻ y in Set.Ico 0 τ, g y := by
        simp_rw [hpiece, Finset.sum_const, nsmul_eq_mul]
        have hcard : s.card = 2 * K := by simp [s]; omega
        rw [hcard]; push_cast; rfl

private lemma exists_eLpNorm_restrict_ball_le_cylMeasure {γ R : ℝ} (hγ : 0 < γ) (hR : 0 < R) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {f : ℂ → ℂ}, Continuous f →
      (∀ z : ℂ, f (z + ((2 * Real.pi / γ : ℝ) : ℂ) * Complex.I) = f z) →
      eLpNorm f 2 (volume.restrict (ball (0 : ℂ) R)) ≤
        C * eLpNorm (fun p : ℝ × ℝ ↦ f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) 2 (cylMeasure γ) := by
  let τ : ℝ := 2 * Real.pi / γ
  have hτ : 0 < τ := div_pos (by positivity) hγ
  obtain ⟨K, hK⟩ := exists_nat_gt (R / τ)
  have hRK : R < (K : ℝ) * τ := (div_lt_iff₀ hτ).mp hK
  let D : ℝ≥0∞ := (2 * (K : ℝ≥0∞)) * ENNReal.ofReal (Real.exp (R ^ 2))
  refine ⟨D ^ (1 / (2 : ℝ)), ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top K))
      ENNReal.ofReal_ne_top), fun {f} hf hper ↦ ?_⟩
  let g : ℝ × ℝ → ℂ := fun p ↦ f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
  let H : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ‖g p‖ₑ ^ (2 : ℝ)
  have hg_cont : Continuous g := by fun_prop
  have hH_meas : Measurable H := hg_cont.eNorm.measurable.pow_const (2 : ℝ)
  have hsub : ball (0 : ℂ) R ⊆ Complex.measurableEquivRealProd ⁻¹'
      (Set.Icc (-R) R ×ˢ Set.Ico (-(K : ℝ) * τ) ((K : ℝ) * τ)) := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw
    simp only [mem_preimage, Complex.measurableEquivRealProd_apply, mem_prod, mem_Icc, mem_Ico]
    exact ⟨abs_le.mp ((Complex.abs_re_le_norm w).trans hw.le),
      by linarith [(abs_lt.mp ((Complex.abs_im_le_norm w).trans_lt hw)).1],
      by linarith [(abs_lt.mp ((Complex.abs_im_le_norm w).trans_lt hw)).2]⟩
  have h1 : (∫⁻ w in ball (0 : ℂ) R, ‖f w‖ₑ ^ (2 : ℝ) ∂(volume : Measure ℂ)) ≤
      ∫⁻ p in Set.Icc (-R) R ×ˢ Set.Ico (-(K : ℝ) * τ) ((K : ℝ) * τ),
        H p ∂(volume.prod volume) := by
    refine (lintegral_mono_set hsub).trans_eq ?_
    rw [← Measure.volume_eq_prod,
      ← Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
        Complex.measurableEquivRealProd.measurableEmbedding H _]
    exact setLIntegral_congr_fun ((measurableSet_Icc.prod measurableSet_Ico).preimage
      Complex.measurableEquivRealProd.measurable) fun w _ ↦ by
        simp only [H, g, Complex.measurableEquivRealProd_apply, Complex.re_add_im]
  have hm_prod : Measurable fun x : ℝ ↦ ∫⁻ y in Set.Ico 0 τ, H (x, y) :=
    hH_meas.lintegral_prod_right
  have hm_prod' : Measurable fun x : ℝ ↦ ∫⁻ y in Set.Ico 0 (2 * Real.pi / γ), H (x, y) := hm_prod
  have h2 : (∫⁻ p in Set.Icc (-R) R ×ˢ Set.Ico (-(K : ℝ) * τ) ((K : ℝ) * τ),
        H p ∂(volume.prod volume)) ≤
      (2 * (K : ℝ≥0∞)) * ∫⁻ x in Set.Icc (-R) R, ∫⁻ y in Set.Ico 0 τ, H (x, y) := by
    rw [setLIntegral_prod H hH_meas.aemeasurable, ← lintegral_const_mul _ hm_prod]
    refine setLIntegral_mono (hm_prod.const_mul _) fun x _ ↦
      setLIntegral_Ico_periodic_le hτ (fun y ↦ ?_) K
    dsimp only [Function.comp_apply, H, g]
    rw [show (x : ℂ) + ((y + τ : ℝ) : ℂ) * Complex.I =
        ((x : ℂ) + (y : ℂ) * Complex.I) + (τ : ℂ) * Complex.I by push_cast; ring, hper]
  have h3 : (∫⁻ x in Set.Icc (-R) R, ∫⁻ y in Set.Ico 0 τ, H (x, y)) ≤
      ENNReal.ofReal (Real.exp (R ^ 2)) * ∫⁻ p : ℝ × ℝ, H p ∂cylMeasure γ := by
    rw [cylMeasure_def, lintegral_prod H hH_meas.aemeasurable,
      lintegral_withDensity_eq_lintegral_mul (volume : Measure ℝ) measurable_cylDensity hm_prod',
      ← lintegral_const_mul _ (measurable_cylDensity.mul hm_prod')]
    refine le_trans (setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_)
      (setLIntegral_le_lintegral _ _)
    have hxsq : x ^ 2 ≤ R ^ 2 := by
      simpa using sq_le_sq.mpr (by rw [abs_of_pos hR]; exact abs_le.mpr hx)
    have hone : (1 : ℝ≥0∞) ≤
        ENNReal.ofReal (Real.exp (R ^ 2)) * ENNReal.ofReal (Real.exp (-x ^ 2)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith))
    dsimp only [τ]
    simpa [one_mul, mul_assoc] using mul_le_mul_of_nonneg_right hone
      (zero_le (a := ∫⁻ y in Set.Ico 0 (2 * Real.pi / γ), H (x, y)))
  have hball_le : (∫⁻ w in ball (0 : ℂ) R, ‖f w‖ₑ ^ (2 : ℝ) ∂(volume : Measure ℂ)) ≤
      D * ∫⁻ p : ℝ × ℝ, H p ∂cylMeasure γ :=
    (h1.trans h2).trans ((mul_le_mul_of_nonneg_left h3 zero_le).trans_eq (mul_assoc _ _ _).symm)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hg_cont.aestronglyMeasurable, ENNReal.toReal_ofNat]
  exact (ENNReal.rpow_le_rpow hball_le (by positivity)).trans_eq
    (ENNReal.mul_rpow_of_nonneg _ _ (by positivity))

/-- For `γ > 0`, `cylBargmannSubmodule γ` is closed in `Lp ℂ 2 (cylMeasure γ)`. -/
theorem isClosed_cylBargmannSubmodule {γ : ℝ} (hγ : 0 < γ) :
    IsClosed (cylBargmannSubmodule γ : Set (Lp ℂ 2 (cylMeasure γ))) := by
  refine IsSeqClosed.isClosed fun v u hv hlim ↦ ?_
  choose f hf hpf hu using fun n ↦ (mem_cylBargmannSubmodule_iff.mp (hv n))
  have hunif : ∀ R > (0 : ℝ), ∃ gR : ℂ → ℂ, DifferentiableOn ℂ gR (ball 0 R) ∧
      TendstoLocallyUniformlyOn f gR atTop (ball 0 R) := fun R hR ↦ by
    let U : Opens ℂ := ⟨ball 0 R, isOpen_ball⟩
    have hmem : ∀ n, MemLp (f n) 2 (volume.restrict (U : Set ℂ)) := fun n ↦ by
      rw [memLp_two_iff_integrable_sq_norm (hf n).continuous.aestronglyMeasurable]
      exact (((hf n).continuous.norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    let w : ℕ → Lp ℂ 2 (volume.restrict (U : Set ℂ)) := fun n ↦ (hmem n).toLp (f n)
    obtain ⟨C, hC_ne, hbound⟩ := exists_eLpNorm_restrict_ball_le_cylMeasure hγ hR
    have hcauchy : CauchySeq w := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      let K : ℝ := C.toReal
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε / (K + 1)) (by positivity)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hw_sub : w m - w n = ((hmem m).sub (hmem n)).toLp (f m - f n) := by
        ext1; filter_upwards [Lp.coeFn_sub (w m) (w n), (hmem m).coeFn_toLp,
          (hmem n).coeFn_toLp, ((hmem m).sub (hmem n)).coeFn_toLp] with z h1 h2 h3 h4
        rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply]
      have hae : (fun p : ℝ × ℝ ↦ (f m - f n) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) =ᵐ[
          cylMeasure γ] ((v m - v n : Lp ℂ 2 (cylMeasure γ)) : ℝ × ℝ → ℂ) := by
        filter_upwards [hu m, hu n, Lp.coeFn_sub (v m) (v n)] with p hmp hnp hsub
        simp only [Pi.sub_apply] at *; rw [hsub, hmp, hnp]
      have heLp : eLpNorm (f m - f n) 2 (volume.restrict (U : Set ℂ)) ≤
          C * eLpNorm (v m - v n) 2 (cylMeasure γ) := by
        rw [← eLpNorm_congr_ae hae]
        exact hbound ((hf m).continuous.sub (hf n).continuous) fun z ↦ by
          simp only [Pi.sub_apply, hpf m z, hpf n z]
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top hC_ne (Lp.eLpNorm_ne_top _)) heLp
      rw [ENNReal.toReal_mul, ← Lp.norm_def] at htr
      rw [dist_eq_norm, hw_sub, Lp.norm_toLp]
      calc (eLpNorm (f m - f n) 2 (volume.restrict (U : Set ℂ))).toReal ≤ K * ‖v m - v n‖ := htr
        _ ≤ (K + 1) * dist (v m) (v n) := by
            rw [dist_eq_norm]
            exact mul_le_mul_of_nonneg_right (by linarith [ENNReal.toReal_nonneg (a := C)])
              (norm_nonneg _)
        _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left (hN m hm n hn) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    exact TauCeti.HolomorphicFunctions.exists_tendstoLocallyUniformlyOn_of_cauchySeq
      (fun n ↦ (hf n).differentiableOn) (fun n ↦ (hmem n).coeFn_toLp) hcauchy
  let g : ℂ → ℂ := fun z ↦ limUnder atTop (fun n ↦ f n z)
  have hloc : TendstoLocallyUniformlyOn f g atTop univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK; obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
    obtain ⟨gR, _, hgR⟩ := hunif (max R 1) (by positivity)
    have hgR_K : TendstoUniformlyOn f gR atTop K :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hgR K
        (hR.trans (ball_subset_ball (le_max_left R 1))) hK
    exact hgR_K.congr_right fun z hz ↦ (hgR_K.tendsto_at hz).limUnder_eq.symm
  refine ⟨g, differentiableOn_univ.mp (hloc.differentiableOn
      (Eventually.of_forall fun n ↦ (hf n).differentiableOn) isOpen_univ), fun z ↦
    tendsto_nhds_unique (hloc.tendsto_at (mem_univ _))
      ((hloc.tendsto_at (mem_univ _)).congr fun n ↦ (hpf n z).symm), ?_⟩
  obtain ⟨ns, hns, hns_lim⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [hns_lim, ae_all_iff.2 hu] with p hp hpu
  exact tendsto_nhds_unique hp
    (((hloc.tendsto_at (mem_univ _)).comp hns.tendsto_atTop).congr fun n ↦ (hpu (ns n)).symm)

/-! ### 3. Cylinder Bargmann Hilbert Space and `FunLike` API -/

/-- The cylinder Bargmann Hilbert space of `(2πi/γ)`-periodic entire functions square-integrable
against `cylMeasure γ`. -/
@[expose] def CylinderBargmannSpace (γ : ℝ) : Type := ↥(cylBargmannSubmodule γ)

namespace CylinderBargmannSpace

/-- Normed additive group structure on `CylinderBargmannSpace γ`. -/
instance instNormedAddCommGroup (γ : ℝ) : NormedAddCommGroup (CylinderBargmannSpace γ) :=
  inferInstanceAs (NormedAddCommGroup ↥(cylBargmannSubmodule γ))
/-- Complex inner product space structure on `CylinderBargmannSpace γ`. -/
instance instInnerProductSpace (γ : ℝ) : InnerProductSpace ℂ (CylinderBargmannSpace γ) :=
  inferInstanceAs (InnerProductSpace ℂ ↥(cylBargmannSubmodule γ))
/-- Completeness of `CylinderBargmannSpace γ` as a Hilbert space for `γ > 0`. -/
instance instCompleteSpace (γ : ℝ) [hγ : Fact (0 < γ)] : CompleteSpace (CylinderBargmannSpace γ) :=
  (isClosed_cylBargmannSubmodule hγ.out).completeSpace_coe

/-- Embedding of `CylinderBargmannSpace γ` into `Lp ℂ 2 (cylMeasure γ)`. -/
@[expose] def toLp {γ : ℝ} (f : CylinderBargmannSpace γ) : Lp ℂ 2 (cylMeasure γ) :=
  (f : ↥(cylBargmannSubmodule γ)).1

/-- Injectivity of `CylinderBargmannSpace.toLp`. -/
theorem toLp_injective {γ : ℝ} : Function.Injective (toLp (γ := γ)) := fun _ _ h ↦ Subtype.ext h

@[simp] theorem toLp_zero (γ : ℝ) : (0 : CylinderBargmannSpace γ).toLp = 0 := rfl
@[simp] theorem toLp_neg {γ : ℝ} (f : CylinderBargmannSpace γ) : (-f).toLp = -f.toLp := rfl
@[simp] theorem norm_toLp {γ : ℝ} (f : CylinderBargmannSpace γ) : ‖f.toLp‖ = ‖f‖ := rfl
@[simp] theorem toLp_add {γ : ℝ} (f g : CylinderBargmannSpace γ) :
    (f + g).toLp = f.toLp + g.toLp := rfl
@[simp] theorem toLp_sub {γ : ℝ} (f g : CylinderBargmannSpace γ) :
    (f - g).toLp = f.toLp - g.toLp := rfl
@[simp] theorem toLp_smul {γ : ℝ} (c : ℂ) (f : CylinderBargmannSpace γ) :
    (c • f).toLp = c • f.toLp := rfl
@[simp] theorem inner_toLp {γ : ℝ} (f g : CylinderBargmannSpace γ) :
    ⟪f.toLp, g.toLp⟫_ℂ = ⟪f, g⟫_ℂ := rfl

/-- Construct an element of `CylinderBargmannSpace γ` from a periodic entire `L²` function. -/
@[expose] def ofEntire {γ : ℝ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hper : ∀ z : ℂ, f (z + ((2 * Real.pi / γ : ℝ) : ℂ) * Complex.I) = f z)
    (hm : MemLp (fun p : ℝ × ℝ ↦ f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) 2 (cylMeasure γ)) :
    CylinderBargmannSpace γ :=
  ⟨hm.toLp _, ⟨f, hf, hper, hm.coeFn_toLp⟩⟩

theorem ofEntire_def {γ : ℝ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hper : ∀ z : ℂ, f (z + ((2 * Real.pi / γ : ℝ) : ℂ) * Complex.I) = f z)
    (hm : MemLp (fun p : ℝ × ℝ ↦ f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) 2 (cylMeasure γ)) :
    ofEntire hf hper hm = ⟨hm.toLp _, ⟨f, hf, hper, hm.coeFn_toLp⟩⟩ := rfl

/-- `FunLike` coercion of `CylinderBargmannSpace γ` to an entire `(2πi/γ)`-periodic
representative on `ℂ` (unique when `γ > 0`). -/
instance instFunLike (γ : ℝ) : FunLike (CylinderBargmannSpace γ) ℂ ℂ where
  coe f := (f : ↥(cylBargmannSubmodule γ)).2.choose
  coe_injective f g hfg := toLp_injective <| Lp.ext <| by
    filter_upwards [(f : ↥(cylBargmannSubmodule γ)).2.choose_spec.2.2,
      (g : ↥(cylBargmannSubmodule γ)).2.choose_spec.2.2] with p hf hg
    have hz : (f : ↥(cylBargmannSubmodule γ)).2.choose ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) =
        (g : ↥(cylBargmannSubmodule γ)).2.choose ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :=
      congrFun hfg _
    dsimp only [toLp] at hf hg ⊢; rw [hf, hg, hz]

section FunLikeAPI

variable {γ : ℝ}

/-- Extensionality for `CylinderBargmannSpace γ` via pointwise evaluation. -/
@[ext] theorem ext {f g : CylinderBargmannSpace γ} (h : ∀ z, f z = g z) : f = g :=
  DFunLike.ext f g h
/-- Every element of `CylinderBargmannSpace γ` coerces to an entire function on `ℂ`. -/
@[fun_prop] theorem differentiable (f : CylinderBargmannSpace γ) : Differentiable ℂ (f : ℂ → ℂ) :=
  (f : ↥(cylBargmannSubmodule γ)).2.choose_spec.1
/-- Every element of `CylinderBargmannSpace γ` coerces to a continuous function on `ℂ`. -/
@[fun_prop] theorem continuous (f : CylinderBargmannSpace γ) : Continuous (f : ℂ → ℂ) :=
  (differentiable f).continuous
/-- Every element of `CylinderBargmannSpace γ` is `(2πi/γ)`-periodic on `ℂ`. -/
theorem periodic (f : CylinderBargmannSpace γ) (z : ℂ) :
    f (z + ((2 * Real.pi / γ : ℝ) : ℂ) * Complex.I) = f z :=
  (f : ↥(cylBargmannSubmodule γ)).2.choose_spec.2.1 z
/-- `(p ↦ f (p.1 + p.2 * I))` agrees `cylMeasure γ`-almost everywhere with `f.toLp`. -/
theorem coeFn_ae_eq (f : CylinderBargmannSpace γ) :
    f.toLp =ᵐ[cylMeasure γ] fun p : ℝ × ℝ ↦ f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :=
  (f : ↥(cylBargmannSubmodule γ)).2.choose_spec.2.2
/-- Every `f : CylinderBargmannSpace γ` satisfies `MemLp` with respect to `cylMeasure γ`. -/
theorem memLp (f : CylinderBargmannSpace γ) :
    MemLp (fun p : ℝ × ℝ ↦ f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) 2 (cylMeasure γ) :=
  (Lp.memLp f.toLp).ae_eq (coeFn_ae_eq f)

/-- Squared norm of `f : CylinderBargmannSpace γ` as an integral against `cylMeasure γ`. -/
theorem norm_sq_eq_integral (f : CylinderBargmannSpace γ) :
    ‖f‖ ^ 2 = ∫ p : ℝ × ℝ, ‖f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖ ^ 2 ∂cylMeasure γ := by
  rw [← norm_toLp, norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← RCLike.reCLM_apply,
    ← RCLike.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) f.toLp f.toLp)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ae_eq f] with p hp
  change RCLike.re ⟪(f.toLp : ℝ × ℝ → ℂ) p, (f.toLp : ℝ × ℝ → ℂ) p⟫_ℂ = _
  rw [hp, inner_self_eq_norm_sq_to_K]; norm_cast

/-- Integrability of `p ↦ ‖f (p.1 + p.2 * I)‖ ^ 2` against `cylMeasure γ`. -/
theorem integrable_norm_sq (f : CylinderBargmannSpace γ) :
    Integrable (fun p : ℝ × ℝ ↦ ‖f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖ ^ 2) (cylMeasure γ) :=
  (memLp_two_iff_integrable_sq_norm (by have := f.continuous; fun_prop)).mp (memLp f)

private lemma inner_coeFn_ae_eq (f g : CylinderBargmannSpace γ) :
    (fun p : ℝ × ℝ ↦ ⟪(f.toLp : ℝ × ℝ → ℂ) p, (g.toLp : ℝ × ℝ → ℂ) p⟫_ℂ) =ᵐ[cylMeasure γ]
      fun p : ℝ × ℝ ↦ conj (f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) *
        g ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
  filter_upwards [coeFn_ae_eq f, coeFn_ae_eq g] with p hf hg
  rw [RCLike.inner_apply, hf, hg, mul_comm]

/-- Integrability of `p ↦ conj (f (p.1 + p.2 * I)) * g (p.1 + p.2 * I)` against
`cylMeasure γ`. -/
theorem integrable_conj_mul (f g : CylinderBargmannSpace γ) :
    Integrable (fun p : ℝ × ℝ ↦ conj (f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) *
      g ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) (cylMeasure γ) :=
  (L2.integrable_inner (𝕜 := ℂ) f.toLp g.toLp).congr (inner_coeFn_ae_eq f g)

/-- Inner product on `CylinderBargmannSpace γ` as an integral against `cylMeasure γ`. -/
theorem inner_eq_integral (f g : CylinderBargmannSpace γ) :
    ⟪f, g⟫_ℂ = ∫ p : ℝ × ℝ, conj (f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) *
      g ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∂cylMeasure γ :=
  (L2.inner_def f.toLp g.toLp).trans (integral_congr_ae (inner_coeFn_ae_eq f g))

/-- For `γ > 0`, any entire function agreeing almost everywhere with `f.toLp` on
`ℝ × [0, 2π/γ)` equals `(f : ℂ → ℂ)` everywhere on `ℂ`. -/
theorem eq_of_ae_eq (hγ : 0 < γ) (f : CylinderBargmannSpace γ) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g)
    (hu : f.toLp =ᵐ[cylMeasure γ] fun p : ℝ × ℝ ↦ g ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) :
    (f : ℂ → ℂ) = g := by
  have hae := (coeFn_ae_eq f).symm.trans hu
  have hstrip : ∀ p ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi / γ),
      f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) = g ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
    intro p hp; by_contra hne
    have hU : IsOpen (((Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi / γ)) ∩ {q : ℝ × ℝ |
        f ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) ≠ g ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)}) :=
      (isOpen_univ.prod isOpen_Ioo).inter (isOpen_ne_fun (by have := f.continuous; fun_prop)
        (by have := hg.continuous; fun_prop))
    exact (cylMeasure_pos_of_isOpen hU ⟨p, ⟨hp, hne⟩, hp⟩).ne'
      (measure_mono_null (fun _ hq ↦ hq.2) (ae_iff.mp hae))
  let z₀ : ℂ := ((Real.pi / γ : ℝ) : ℂ) * Complex.I
  have hz₀ : 0 < z₀.im ∧ z₀.im < 2 * Real.pi / γ := by
    simp only [z₀, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    exact ⟨div_pos Real.pi_pos hγ, div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hγ⟩
  have hev : (f : ℂ → ℂ) =ᶠ[𝓝 z₀] g := by
    filter_upwards [((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)).mem_nhds hz₀] with z hz
    simpa [Complex.re_add_im z] using hstrip (z.re, z.im) ⟨trivial, hz⟩
  exact (f.differentiable.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    (hg.differentiableOn.analyticOnNhd isOpen_univ) hev

section PosGamma

variable [hγ : Fact (0 < γ)]

@[simp, grind =] theorem ofEntire_apply {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hper : ∀ z : ℂ, f (z + ((2 * Real.pi / γ : ℝ) : ℂ) * Complex.I) = f z)
    (hm : MemLp (fun p : ℝ × ℝ ↦ f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) 2 (cylMeasure γ))
    (z : ℂ) : ofEntire hf hper hm z = f z :=
  congrFun (eq_of_ae_eq hγ.out (ofEntire hf hper hm) hf hm.coeFn_toLp) z
/-- Function coercion of `CylinderBargmannSpace.ofEntire hf hper hm` equals `f`. -/
theorem coe_ofEntire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hper : ∀ z : ℂ, f (z + ((2 * Real.pi / γ : ℝ) : ℂ) * Complex.I) = f z)
    (hm : MemLp (fun p : ℝ × ℝ ↦ f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) 2 (cylMeasure γ)) :
    ((ofEntire hf hper hm : CylinderBargmannSpace γ) : ℂ → ℂ) = f :=
  funext (ofEntire_apply hf hper hm)
@[simp] theorem zero_apply (z : ℂ) : (0 : CylinderBargmannSpace γ) z = 0 := congrFun
  (eq_of_ae_eq hγ.out 0 (differentiable_const 0)
    ((Lp.coeFn_zero ℂ 2 (cylMeasure γ)).trans (ae_of_all _ fun _ ↦ rfl))) z
@[simp] theorem neg_apply (f : CylinderBargmannSpace γ) (z : ℂ) : (-f) z = -f z := congrFun
  (eq_of_ae_eq hγ.out (-f) f.differentiable.neg
    ((Lp.coeFn_neg f.toLp).trans f.coeFn_ae_eq.neg)) z
@[simp] theorem add_apply (f g : CylinderBargmannSpace γ) (z : ℂ) : (f + g) z = f z + g z :=
  congrFun (eq_of_ae_eq hγ.out (f + g) (f.differentiable.add g.differentiable)
    ((Lp.coeFn_add f.toLp g.toLp).trans (f.coeFn_ae_eq.add g.coeFn_ae_eq))) z
@[simp] theorem sub_apply (f g : CylinderBargmannSpace γ) (z : ℂ) : (f - g) z = f z - g z :=
  congrFun (eq_of_ae_eq hγ.out (f - g) (f.differentiable.sub g.differentiable)
    ((Lp.coeFn_sub f.toLp g.toLp).trans (f.coeFn_ae_eq.sub g.coeFn_ae_eq))) z
@[simp] theorem smul_apply (c : ℂ) (f : CylinderBargmannSpace γ) (z : ℂ) : (c • f) z = c * f z :=
  congrFun (eq_of_ae_eq hγ.out (c • f) (f.differentiable.const_smul c)
    ((Lp.coeFn_smul c f.toLp).trans (f.coeFn_ae_eq.const_smul c))) z

/-- `CylinderBargmannSpace γ` is nontrivial when `γ > 0`. -/
instance instNontrivial : Nontrivial (CylinderBargmannSpace γ) :=
  ⟨ofEntire (differentiable_const 1) (fun _ ↦ rfl) (memLp_const 1), 0, fun h ↦ by
    simpa using congrArg (fun g : CylinderBargmannSpace γ ↦ g 0) h⟩

end PosGamma

end FunLikeAPI

end CylinderBargmannSpace

/-! ### 4. Cylinder Orbitals, Orthonormality, Completeness, and Hilbert Basis -/

private lemma integral_exp_neg_sq_mul_exp (a : ℝ) :
    (∫ x : ℝ, (Real.exp (-x ^ 2) : ℂ) * Complex.exp ((a : ℂ) * (x : ℂ))) =
      ((Real.exp (a ^ 2 / 4) * Real.sqrt Real.pi : ℝ) : ℂ) := by
  have heq : (fun x : ℝ ↦ (Real.exp (-x ^ 2) : ℂ) * Complex.exp ((a : ℂ) * (x : ℂ))) =
      fun x : ℝ ↦ ((Real.exp (a ^ 2 / 4) * Real.exp (-1 * (x - a / 2) ^ 2) : ℝ) : ℂ) := by
    ext x; simp only [Complex.ofReal_mul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [heq, integral_complex_ofReal, integral_const_mul,
    integral_sub_right_eq_self (fun t : ℝ ↦ Real.exp (-1 * t ^ 2)) (a / 2),
    integral_gaussian 1, div_one]

/-- Square-integrability of the cylinder orbital `φ_k(z) = √(γ/(2π^{3/2})) exp(-γ²k²/2 + γzk)`
against `cylMeasure γ`. -/
theorem memLp_cylOrbital {γ : ℝ} (k : ℤ) :
    MemLp (fun p : ℝ × ℝ ↦
      ((Real.sqrt (γ / (2 * Real.pi * Real.sqrt Real.pi)) : ℝ) : ℂ) *
        ((Real.exp (-(γ ^ 2 * (k : ℝ) ^ 2) / 2) : ℝ) : ℂ) *
        Complex.exp ((γ : ℂ) * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) * (k : ℂ)))
      2 (cylMeasure γ) := by
  rw [memLp_two_iff_integrable_sq_norm (Continuous.aestronglyMeasurable (by fun_prop))]
  let c : ℝ := Real.sqrt (γ / (2 * Real.pi * Real.sqrt Real.pi)) *
    Real.exp (-(γ ^ 2 * (k : ℝ) ^ 2) / 2)
  suffices h : Integrable (fun p : ℝ × ℝ ↦
      (c ^ 2 * Real.exp (2 * γ * (k : ℝ) * p.1)) * (1 : ℝ)) (cylMeasure γ) by
    convert h using 1; ext ⟨x, y⟩
    have hre : ((γ : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) * (k : ℂ)).re = γ * (k : ℝ) * x := by
      simp [Complex.mul_re, Complex.add_re, Complex.mul_im]; ring
    rw [mul_one, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_exp, hre, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    push_cast; ring_nf
  rw [cylMeasure_def]
  refine Integrable.mul_prod (f := fun x : ℝ ↦ c ^ 2 * Real.exp (2 * γ * (k : ℝ) * x))
    (g := fun _ : ℝ ↦ (1 : ℝ)) ?_ (integrable_const (1 : ℝ))
  rw [integrable_withDensity_iff measurable_cylDensity (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hint_eq : (fun x : ℝ ↦ (c ^ 2 * Real.exp (2 * γ * (k : ℝ) * x)) *
      (ENNReal.ofReal (Real.exp (-x ^ 2))).toReal) = fun x : ℝ ↦
      c ^ 2 * Real.exp (γ ^ 2 * (k : ℝ) ^ 2) * Real.exp (-1 * (x - γ * (k : ℝ)) ^ 2) :=
    funext fun x ↦ by
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_assoc, ← Real.exp_add, mul_assoc (c ^ 2),
        ← Real.exp_add]; congr 2; ring
  rw [hint_eq]; exact ((integrable_exp_neg_mul_sq one_pos).comp_sub_right (γ * (k : ℝ))).const_mul _

/-- The `k`-th cylinder Bargmann orbital
`φ_k(z) = √(γ / (2 π^{3/2})) exp(-γ² k² / 2) exp(γ z k)` (`k : ℤ`). -/
def cylOrbital (γ : ℝ) [hγ : Fact (0 < γ)] (k : ℤ) : CylinderBargmannSpace γ :=
  CylinderBargmannSpace.ofEntire
    (f := fun z : ℂ ↦ ((Real.sqrt (γ / (2 * Real.pi * Real.sqrt Real.pi)) : ℝ) : ℂ) *
      ((Real.exp (-(γ ^ 2 * (k : ℝ) ^ 2) / 2) : ℝ) : ℂ) *
      Complex.exp ((γ : ℂ) * z * (k : ℂ)))
    (by fun_prop)
    (fun z ↦ by
      rw [show (γ : ℂ) * (z + ((2 * Real.pi / γ : ℝ) : ℂ) * Complex.I) * (k : ℂ) =
          (γ : ℂ) * z * (k : ℂ) + ((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hγ.out.ne'] ]
      rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one])
    (memLp_cylOrbital k)

@[simp, grind =] theorem cylOrbital_apply {γ : ℝ} [Fact (0 < γ)] (k : ℤ) (z : ℂ) :
    cylOrbital γ k z = ((Real.sqrt (γ / (2 * Real.pi * Real.sqrt Real.pi)) : ℝ) : ℂ) *
      ((Real.exp (-(γ ^ 2 * (k : ℝ) ^ 2) / 2) : ℝ) : ℂ) *
      Complex.exp ((γ : ℂ) * z * (k : ℂ)) := by
  rw [cylOrbital, CylinderBargmannSpace.ofEntire_apply]

/-- Inner product between two cylinder orbitals `cylOrbital γ k` and `cylOrbital γ m`. -/
theorem inner_cylOrbital {γ : ℝ} [hγ : Fact (0 < γ)] (k m : ℤ) :
    ⟪cylOrbital γ k, cylOrbital γ m⟫_ℂ = if k = m then 1 else 0 := by
  have hpos : 0 < γ := hγ.out
  rw [CylinderBargmannSpace.inner_eq_integral]
  let A : ℝ := Real.sqrt (γ / (2 * Real.pi * Real.sqrt Real.pi))
  let C : ℝ := A * A * Real.exp (-(γ ^ 2 * (k : ℝ) ^ 2) / 2) *
    Real.exp (-(γ ^ 2 * (m : ℝ) ^ 2) / 2)
  have heq : (fun p : ℝ × ℝ ↦
      conj (cylOrbital γ k ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) *
        cylOrbital γ m ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) =
      fun p : ℝ × ℝ ↦ (C : ℂ) *
        (Complex.exp ((γ * ((k : ℝ) + (m : ℝ)) : ℝ) * (p.1 : ℂ)) *
          Complex.exp (Complex.I * (γ : ℂ) * ((m - k : ℤ) : ℂ) * (p.2 : ℂ))) := by
    ext ⟨x, y⟩
    simp only [cylOrbital_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_add,
      Complex.conj_I, map_intCast]
    have hexp : Complex.exp ((γ : ℂ) * ((x : ℂ) + (y : ℂ) * -Complex.I) * (k : ℂ)) *
          Complex.exp ((γ : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) * (m : ℂ)) =
        Complex.exp ((γ * ((k : ℝ) + (m : ℝ)) : ℝ) * (x : ℂ)) *
          Complex.exp (Complex.I * (γ : ℂ) * ((m - k : ℤ) : ℂ) * (y : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [← hexp]; dsimp only [C, A]; push_cast; ring
  rw [heq, integral_const_mul, integral_cylMeasure_mul hpos.le
    (fun x : ℝ ↦ Complex.exp (((γ * ((k : ℝ) + (m : ℝ)) : ℝ) : ℂ) * (x : ℂ)))
    (fun y : ℝ ↦ Complex.exp (Complex.I * (γ : ℂ) * ((m - k : ℤ) : ℂ) * (y : ℂ))),
    integral_exp_neg_sq_mul_exp]
  by_cases hkm : k = m
  · subst hkm
    simp only [↓reduceIte, sub_self, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    suffices h : C * ((Real.exp ((γ * ((k : ℝ) + (k : ℝ))) ^ 2 / 4) * Real.sqrt Real.pi) *
        (2 * Real.pi / γ)) = 1 by exact_mod_cast h
    have hexp1 : Real.exp ((γ * ((k : ℝ) + (k : ℝ))) ^ 2 / 4) *
        Real.exp (-(γ ^ 2 * (k : ℝ) ^ 2) / 2) * Real.exp (-(γ ^ 2 * (k : ℝ) ^ 2) / 2) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; convert Real.exp_zero; ring
    calc _ = (A * A) * (Real.exp ((γ * ((k : ℝ) + (k : ℝ))) ^ 2 / 4) *
          Real.exp (-(γ ^ 2 * (k : ℝ) ^ 2) / 2) * Real.exp (-(γ ^ 2 * (k : ℝ) ^ 2) / 2)) *
          Real.sqrt Real.pi * (2 * Real.pi / γ) := by dsimp only [C]; ring
      _ = (γ / (2 * Real.pi * Real.sqrt Real.pi)) * 1 * Real.sqrt Real.pi * (2 * Real.pi / γ) := by
          rw [Real.mul_self_sqrt (by positivity), hexp1]
      _ = 1 := by field_simp [hpos.ne', Real.pi_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  · simp only [hkm, ↓reduceIte]
    have hne0 : Complex.I * (γ : ℂ) * ((m - k : ℤ) : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'))
        (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hkm)))
    rw [integral_exp_mul_complex hne0, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      show Complex.exp ((Complex.I * (γ : ℂ) * ((m - k : ℤ) : ℂ)) *
          ((2 * Real.pi / γ : ℝ) : ℂ)) = 1 by
        rw [show (Complex.I * (γ : ℂ) * ((m - k : ℤ) : ℂ)) * ((2 * Real.pi / γ : ℝ) : ℂ) =
            ((m - k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; field_simp [Complex.ofReal_ne_zero.mpr hpos.ne'] ]
        exact Complex.exp_int_mul_two_pi_mul_I (m - k),
      sub_self, zero_div, mul_zero, mul_zero]

/-- The cylinder orbitals `cylOrbital γ` form an orthonormal family in
`CylinderBargmannSpace γ`. -/
theorem orthonormal_cylOrbital {γ : ℝ} [Fact (0 < γ)] : Orthonormal ℂ (cylOrbital γ) :=
  orthonormal_iff_ite.mpr inner_cylOrbital

private lemma slice_fourier_eq_const {γ : ℝ} (hγ : 0 < γ) {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hper : ∀ z : ℂ, F (z + ((2 * Real.pi / γ : ℝ) : ℂ) * Complex.I) = F z) (k : ℤ) (x : ℝ) :
    (∫ y in (0 : ℝ)..2 * Real.pi / γ,
      F ((x : ℂ) + (y : ℂ) * Complex.I) * Complex.exp (-Complex.I * (γ : ℂ) * (k : ℂ) * y)) =
      (∫ y in (0 : ℝ)..2 * Real.pi / γ,
        F ((y : ℂ) * Complex.I) * Complex.exp (-Complex.I * (γ : ℂ) * (k : ℂ) * y)) *
        Complex.exp ((γ : ℂ) * (k : ℂ) * (x : ℂ)) := by
  let τ : ℝ := 2 * Real.pi / γ
  have hτ : 0 ≤ τ := div_nonneg (by positivity) hγ.le
  let G : ℂ → ℂ := fun z ↦ F z * Complex.exp (-(γ : ℂ) * (k : ℂ) * z)
  have hG : Differentiable ℂ G := by fun_prop
  have hG_per : ∀ z : ℂ, G (z + (τ : ℂ) * Complex.I) = G z := fun z ↦ by
    dsimp only [G, τ]; rw [hper z,
      show -(γ : ℂ) * (k : ℂ) * (z + ((2 * Real.pi / γ : ℝ) : ℂ) * Complex.I) =
          -(γ : ℂ) * (k : ℂ) * z + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hγ.ne']; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let h : ℝ → ℂ := fun t ↦ ∫ y in (0 : ℝ)..τ, G ((t : ℂ) + (y : ℂ) * Complex.I)
  have hh_deriv : ∀ t₀ : ℝ, HasDerivAt h 0 t₀ := fun t₀ ↦ by
    let K : Set (ℝ × ℝ) := closedBall t₀ 1 ×ˢ Set.Icc 0 τ
    obtain ⟨p₀, -, hp₀⟩ := ((isCompact_closedBall t₀ 1).prod isCompact_Icc).exists_isMaxOn
      ⟨(t₀, 0), mem_closedBall_self zero_le_one, left_mem_Icc.mpr hτ⟩
      ((by have := hG.deriv.continuous; fun_prop :
        Continuous fun p : ℝ × ℝ ↦ ‖deriv G ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖).continuousOn)
    have hG_cont : ∀ s : ℝ, Continuous fun y : ℝ ↦ G ((s : ℂ) + (y : ℂ) * Complex.I) := fun s ↦
      hG.continuous.comp (by fun_prop)
    have hdG_cont : Continuous fun y : ℝ ↦ deriv G ((t₀ : ℂ) + (y : ℂ) * Complex.I) :=
      hG.deriv.continuous.comp (by fun_prop)
    have hparam := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (𝕜 := ℝ) (μ := volume) (F := fun t y ↦ G ((t : ℂ) + (y : ℂ) * Complex.I))
      (F' := fun t y ↦ deriv G ((t : ℂ) + (y : ℂ) * Complex.I)) (ball_mem_nhds t₀ one_pos)
      (Eventually.of_forall fun s ↦ (hG_cont s).aestronglyMeasurable)
      ((hG_cont t₀).intervalIntegrable 0 τ) hdG_cont.aestronglyMeasurable
      (ae_of_all _ fun y hy t ht ↦ hp₀ (⟨ball_subset_closedBall ht,
        uIcc_of_le hτ ▸ Ioc_subset_Icc_self hy⟩ : (t, y) ∈ K)) intervalIntegrable_const
      (ae_of_all _ fun y _ t _ ↦ by
        have hd1 : HasDerivAt (fun z : ℂ ↦ z + (y : ℂ) * Complex.I) 1 (t : ℂ) :=
          (hasDerivAt_id (t : ℂ)).add_const _
        have hd2 := ((hG ((t : ℂ) + (y : ℂ) * Complex.I)).hasDerivAt.comp (t : ℂ) hd1).comp_ofReal
        simpa only [Function.comp_def, mul_one] using hd2)
    have hftc : (∫ y in (0 : ℝ)..τ, deriv G ((t₀ : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
      have hderiv_y : ∀ y ∈ Set.uIcc 0 τ,
          HasDerivAt (fun s : ℝ ↦ -Complex.I * G ((t₀ : ℂ) + (s : ℂ) * Complex.I))
            (deriv G ((t₀ : ℂ) + (y : ℂ) * Complex.I)) y := fun y _ ↦ by
        have hd1 : HasDerivAt (fun z : ℂ ↦ (t₀ : ℂ) + z * Complex.I) Complex.I (y : ℂ) := by
          simpa using ((hasDerivAt_id (y : ℂ)).mul_const Complex.I).const_add (t₀ : ℂ)
        have hd2 := ((hG ((t₀ : ℂ) + (y : ℂ) * Complex.I)).hasDerivAt.comp (y : ℂ) hd1).comp_ofReal
        dsimp only [Function.comp_def] at hd2
        convert hd2.const_mul (-Complex.I) using 1; ring_nf; rw [Complex.I_sq]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_y (hdG_cont.intervalIntegrable 0 τ)]
      simp [hG_per]
    simpa only [hftc] using hparam.2
  have hconst : h x = h 0 := is_const_of_deriv_eq_zero
    (fun t ↦ (hh_deriv t).differentiableAt) (fun t ↦ (hh_deriv t).deriv) x 0
  rw [show (∫ y in (0 : ℝ)..τ, F ((x : ℂ) + (y : ℂ) * Complex.I) *
        Complex.exp (-Complex.I * (γ : ℂ) * (k : ℂ) * y)) =
      h x * Complex.exp ((γ : ℂ) * (k : ℂ) * (x : ℂ)) by
    dsimp only [h, G]; rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [mul_assoc (F _), ← Complex.exp_add]; congr 2; ring,
    show (∫ y in (0 : ℝ)..τ, F ((y : ℂ) * Complex.I) *
        Complex.exp (-Complex.I * (γ : ℂ) * (k : ℂ) * y)) = h 0 by
      dsimp only [h, G]; refine intervalIntegral.integral_congr fun y _ ↦ ?_
      simp only [Complex.ofReal_zero, zero_add]; congr 2; ring,
    hconst]

/-- Completeness of the cylinder orbitals `cylOrbital γ`: their orthogonal complement in
`CylinderBargmannSpace γ` is trivial. -/
theorem orthogonal_span_cylOrbital_eq_bot {γ : ℝ} [hγ : Fact (0 < γ)] :
    (Submodule.span ℂ (Set.range (cylOrbital γ)))ᗮ = ⊥ := by
  have hpos : 0 < γ := hγ.out
  rw [Submodule.eq_bot_iff]; intro f hf
  let τ : ℝ := 2 * Real.pi / γ
  have hτ : 0 < τ := div_pos (by positivity) hpos
  have hc_zero : ∀ k : ℤ, (∫ y in (0 : ℝ)..τ,
      f ((y : ℂ) * Complex.I) * Complex.exp (-Complex.I * (γ : ℂ) * (k : ℂ) * y)) = 0 := fun k ↦ by
    have horth : ⟪cylOrbital γ k, f⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨k, rfl⟩)
    rw [CylinderBargmannSpace.inner_eq_integral,
      integral_cylMeasure_eq hpos.le ((cylOrbital γ k).integrable_conj_mul f)] at horth
    dsimp only at horth
    let c₀ : ℂ := ∫ y in (0 : ℝ)..τ,
      f ((y : ℂ) * Complex.I) * Complex.exp (-Complex.I * (γ : ℂ) * (k : ℂ) * y)
    let A : ℝ := Real.sqrt (γ / (2 * Real.pi * Real.sqrt Real.pi)) *
      Real.exp (-(γ ^ 2 * (k : ℝ) ^ 2) / 2)
    have hslice : ∀ x : ℝ, (∫ y in (0 : ℝ)..2 * Real.pi / γ,
        conj (cylOrbital γ k ((x : ℂ) + (y : ℂ) * Complex.I)) *
          f ((x : ℂ) + (y : ℂ) * Complex.I)) =
        (A : ℂ) * c₀ * Complex.exp (((2 * γ * (k : ℝ) : ℝ) : ℂ) * (x : ℂ)) := fun x ↦ by
      have hrew : (fun y : ℝ ↦
          conj (cylOrbital γ k ((x : ℂ) + (y : ℂ) * Complex.I)) *
            f ((x : ℂ) + (y : ℂ) * Complex.I)) =
          fun y : ℝ ↦ ((A : ℂ) * Complex.exp ((γ : ℂ) * (k : ℂ) * (x : ℂ))) *
            (f ((x : ℂ) + (y : ℂ) * Complex.I) *
              Complex.exp (-Complex.I * (γ : ℂ) * (k : ℂ) * y)) := by
        ext y
        simp only [cylOrbital_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_add,
          Complex.conj_I, map_intCast]
        rw [show Complex.exp ((γ : ℂ) * ((x : ℂ) + (y : ℂ) * -Complex.I) * (k : ℂ)) =
            Complex.exp ((γ : ℂ) * (k : ℂ) * (x : ℂ)) *
              Complex.exp (-Complex.I * (γ : ℂ) * (k : ℂ) * (y : ℂ)) by
          rw [← Complex.exp_add]; congr 1; ring]
        dsimp only [A]; push_cast; ring
      rw [hrew, intervalIntegral.integral_const_mul,
        slice_fourier_eq_const hpos f.differentiable f.periodic k x,
        show (A : ℂ) * Complex.exp ((γ : ℂ) * (k : ℂ) * (x : ℂ)) *
            (c₀ * Complex.exp ((γ : ℂ) * (k : ℂ) * (x : ℂ))) =
          (A : ℂ) * c₀ * (Complex.exp ((γ : ℂ) * (k : ℂ) * (x : ℂ)) *
            Complex.exp ((γ : ℂ) * (k : ℂ) * (x : ℂ))) by ring, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hslice, Complex.real_smul] at horth
    rw [show (fun x : ℝ ↦ (Real.exp (-x ^ 2) : ℂ) *
        ((A : ℂ) * c₀ * Complex.exp (((2 * γ * (k : ℝ) : ℝ) : ℂ) * (x : ℂ)))) =
        fun x : ℝ ↦ ((A : ℂ) * c₀) * ((Real.exp (-x ^ 2) : ℂ) *
          Complex.exp (((2 * γ * (k : ℝ) : ℝ) : ℂ) * (x : ℂ))) by ext x; ring,
      integral_const_mul, integral_exp_neg_sq_mul_exp] at horth
    have hA_ne : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _)).ne'
    have hpi_ne : ((Real.exp ((2 * γ * (k : ℝ)) ^ 2 / 4) * Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr Real.pi_pos)).ne'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp horth).resolve_right hpi_ne)).resolve_left hA_ne
  have hy_norm : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..2 * Real.pi / γ, ‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) = 0 := fun x ↦ by
    let gx : ℝ → ℂ := fun y ↦ f ((x : ℂ) + (y : ℂ) * Complex.I)
    have hgx_cont : Continuous gx := by have := f.continuous; fun_prop
    have hgx_mem : MemLp gx 2 (volume.restrict (Set.Ioc 0 τ)) := by
      rw [memLp_two_iff_integrable_sq_norm hgx_cont.aestronglyMeasurable]
      exact ((hgx_cont.norm.pow 2).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hfc : ∀ k : ℤ, fourierCoeffOn hτ gx k = 0 := fun k ↦ by
      rw [fourierCoeffOn_eq_integral, sub_zero]
      have hterm : ∀ y : ℝ, fourier (-k) (y : AddCircle τ) • gx y =
          f ((x : ℂ) + (y : ℂ) * Complex.I) * Complex.exp (-Complex.I * (γ : ℂ) * (k : ℂ) * y) :=
        fun y ↦ by
          rw [smul_eq_mul, fourier_coe_apply,
            show 2 * (Real.pi : ℂ) * Complex.I * ((-k : ℤ) : ℂ) * (y : ℂ) / (τ : ℂ) =
                -Complex.I * (γ : ℂ) * (k : ℂ) * (y : ℂ) by
              dsimp only [τ]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hpos.ne'] ]
          exact mul_comm _ _
      simp_rw [hterm]
      rw [slice_fourier_eq_const hpos f.differentiable f.periodic k x, hc_zero k,
        zero_mul, smul_zero]
    have hparseval := tsum_sq_fourierCoeffOn hτ hgx_mem
    simp_rw [hfc, norm_zero, zero_pow two_ne_zero, tsum_zero, sub_zero, smul_eq_mul] at hparseval
    exact (mul_eq_zero.mp hparseval.symm).resolve_left (inv_ne_zero hτ.ne')
  have hnorm_zero : ‖f‖ ^ 2 = 0 := by
    rw [f.norm_sq_eq_integral, integral_cylMeasure_eq hpos.le f.integrable_norm_sq]
    simp_rw [hy_norm, smul_zero, integral_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_zero)

/-- Orthonormal Hilbert basis of `CylinderBargmannSpace γ` (`γ > 0`) given by `cylOrbital γ`. -/
def cylOrbitalBasis (γ : ℝ) [Fact (0 < γ)] : HilbertBasis ℤ ℂ (CylinderBargmannSpace γ) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_cylOrbital orthogonal_span_cylOrbital_eq_bot

@[simp] theorem coe_cylOrbitalBasis (γ : ℝ) [Fact (0 < γ)] :
    ⇑(cylOrbitalBasis γ) = cylOrbital γ :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-! ### 5. Half-Cylinder Subspace `ℬ` -/

/-- The closed half-cylinder Bargmann subspace `ℬ = closedSpan {φ_k | k ∈ ℕ}` inside
`CylinderBargmannSpace γ`. -/
@[expose] def cylHalfSpace (γ : ℝ) [Fact (0 < γ)] : Submodule ℂ (CylinderBargmannSpace γ) :=
  (Submodule.span ℂ (Set.range fun k : ℕ ↦ cylOrbital γ (k : ℤ))).topologicalClosure

/-- `cylHalfSpace γ` is closed in `CylinderBargmannSpace γ`. -/
theorem isClosed_cylHalfSpace (γ : ℝ) [Fact (0 < γ)] :
    IsClosed (cylHalfSpace γ : Set (CylinderBargmannSpace γ)) :=
  Submodule.isClosed_topologicalClosure _

/-- Completeness of `cylHalfSpace γ` as a Hilbert space for `γ > 0`. -/
instance completeSpace_cylHalfSpace (γ : ℝ) [Fact (0 < γ)] : CompleteSpace (cylHalfSpace γ) :=
  (isClosed_cylHalfSpace γ).completeSpace_coe

/-- The `k`-th orbital `φ_k` (`k : ℕ`) viewed inside `cylHalfSpace γ`. -/
@[expose] def cylHalfOrbital (γ : ℝ) [Fact (0 < γ)] (k : ℕ) : cylHalfSpace γ :=
  ⟨cylOrbital γ (k : ℤ), Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)⟩

@[simp] theorem coe_cylHalfOrbital {γ : ℝ} [Fact (0 < γ)] (k : ℕ) :
    ((cylHalfOrbital γ k : cylHalfSpace γ) : CylinderBargmannSpace γ) = cylOrbital γ (k : ℤ) := rfl

/-- The nonnegative-mode orbitals `cylHalfOrbital γ` form an orthonormal family in
`cylHalfSpace γ`. -/
theorem orthonormal_cylHalfOrbital {γ : ℝ} [Fact (0 < γ)] : Orthonormal ℂ (cylHalfOrbital γ) := by
  refine orthonormal_iff_ite.mpr fun m n ↦ ?_
  change ⟪(cylHalfOrbital γ m : CylinderBargmannSpace γ),
      (cylHalfOrbital γ n : CylinderBargmannSpace γ)⟫_ℂ = if m = n then 1 else 0
  rw [coe_cylHalfOrbital, coe_cylHalfOrbital, inner_cylOrbital]; simp only [Int.natCast_inj]

/-- The span of `cylHalfOrbital γ` has trivial orthogonal complement in `cylHalfSpace γ`. -/
theorem orthogonal_span_cylHalfOrbital_eq_bot {γ : ℝ} [Fact (0 < γ)] :
    (Submodule.span ℂ (Set.range (cylHalfOrbital γ)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro v hv
  have hv_orth : (v : CylinderBargmannSpace γ) ∈
      (Submodule.span ℂ (Set.range fun k : ℕ ↦ cylOrbital γ (k : ℤ)))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro x hx
    refine Submodule.span_induction (fun _ ⟨k, hk⟩ ↦ ?_) (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hx
    rw [← hk]
    exact (Submodule.mem_orthogonal _ _).mp hv _ (Submodule.subset_span ⟨k, rfl⟩)
  rw [← Submodule.orthogonal_closure] at hv_orth
  exact Subtype.ext (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hv_orth _ v.2))

/-- Orthonormal Hilbert basis of `cylHalfSpace γ` (`γ > 0`) given by `cylHalfOrbital γ`. -/
def cylHalfBasis (γ : ℝ) [Fact (0 < γ)] : HilbertBasis ℕ ℂ (cylHalfSpace γ) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_cylHalfOrbital orthogonal_span_cylHalfOrbital_eq_bot

@[simp] theorem coe_cylHalfBasis (γ : ℝ) [Fact (0 < γ)] : ⇑(cylHalfBasis γ) = cylHalfOrbital γ :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

end Papers.arxiv_2601_12165

end
