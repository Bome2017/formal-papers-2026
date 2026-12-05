module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, James Halverson, Aaron
   Mutchler, "Universality of Neural Network Field Theory", arXiv:2601.14453 (v1),
   https://arxiv.org/abs/2601.14453. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_14453.SphereHarmonics
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Liouville Free Field, Girsanov Shift, GMC Mass, and Zero-Mode Conditioning

This module formalizes the mode-truncated Gaussian free field on $S^2 \subset \mathbb{R}^3$,
the finite-cutoff Cameron–Martin/Girsanov vertex-operator shift, the continuum and pixelized
Gaussian multiplicative chaos (GMC) mass, zero-mode exponential conditioning, importance sampling,
and the parameter-space DOZZ path-integral formula for `arXiv:2601.14453v1` (*Universality of
Neural Network Field Theory* by Christian Ferko, James Halverson, and Aaron Mutchler), using
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms.

## Main declarations

- Truncated free field and UV divergence: `ModeIndex`, `modeVariance`, `freeFieldMeasure`,
  `truncatedFreeField`, `liouvilleField`, `pairedFreeField`, Gaussian laws `hasLaw_pairedFreeField`
  and `hasLaw_truncatedFreeField_eval`, and `tendsto_pointwiseVar_atTop`.
- Free propagator and Girsanov shift: `freePropagator`, `freePropagator_symm`,
  `freePropagator_self_eq_pointwiseVar`, `truncatedFreeField_shift`, and
  `integral_mul_prod_normalOrderExp_eq_shift`.
- GMC mass, zero-mode conditioning, and numerics: `gmcMass`, `gmcMass_eq_regularizedChaosMass`,
  `gmcMass_ge`, `gmcMass_pos`, `measurable_gmcMass`, `discreteGmcMass`, `discreteGmcMass_pos`,
  `measurable_discreteGmcMass`, `importance_sampling_expectation`,
  `integral_zeroMode_exp_eq_Ioi`, `integral_zeroMode_exp_eq_expMeasure`,
  `integral_zeroMode_exp_eq_rpow_gamma`, `dozz_parameter_space_integral`, and
  `nonVacuity_liouvilleField_parameterSpace`.

## Source correspondence

Source file: `letter.tex` (`arXiv:2601.14453v1`).

- Section : `liouvilleField`, `freeFieldMeasure`,
  `modeVariance`.
- Appendix  (, ,
  , , sphere pixelation Riemann sum, and
  importance sampling): `truncatedFreeField`, `hasLaw_pairedFreeField`,
  `hasLaw_truncatedFreeField_eval`, `tendsto_pointwiseVar_atTop`,
  `integral_mul_prod_normalOrderExp_eq_shift`, `gmcMass`, `discreteGmcMass`,
  `discreteGmcMass_pos`, `importance_sampling_expectation`, `dozz_parameter_space_integral`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_14453

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

section TruncatedFreeField

/-- Index set of non-zero spherical harmonic modes $(\ell, m)$ with $1 \le \ell \le L$ and
$|m| \le \ell$. -/
abbrev ModeIndex (L : ℕ) : Type :=
  Σ ℓ : Finset.Icc 1 L, Set.Icc (-(ℓ.1 : ℤ)) (ℓ.1 : ℤ)

/-- Variance $\sigma_\ell^2 = \frac{4\pi}{\ell(\ell+1)}$ of each spherical harmonic mode of
degree $\ell$. -/
noncomputable def modeVariance (ℓ : ℕ) : ℝ :=
  4 * Real.pi / ((ℓ : ℝ) * (ℓ + 1))

/-- Definitional expansion of `modeVariance`. -/
theorem modeVariance_def :
    modeVariance = fun (ℓ : ℕ) ↦ 4 * Real.pi / ((ℓ : ℝ) * (ℓ + 1)) := by
  ext ℓ
  rw [modeVariance]

@[simp, grind =]
theorem modeVariance_apply (ℓ : ℕ) :
    modeVariance ℓ = 4 * Real.pi / ((ℓ : ℝ) * (ℓ + 1)) := by
  rw [modeVariance]

/-- `modeVariance ℓ` is nonnegative for all `ℓ`. -/
theorem modeVariance_nonneg (ℓ : ℕ) : 0 ≤ modeVariance ℓ := by
  rw [modeVariance_apply]
  positivity

/-- `modeVariance ℓ` is strictly positive for `1 ≤ ℓ`. -/
theorem modeVariance_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 0 < modeVariance ℓ := by
  rw [modeVariance_apply]
  have hℓpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  positivity

/-- Product Gaussian measure on the finite-dimensional mode coefficients `ModeIndex L → ℝ`. -/
noncomputable def freeFieldMeasure (L : ℕ) : Measure (ModeIndex L → ℝ) :=
  Measure.pi fun idx ↦ gaussianReal 0 (modeVariance idx.1.1).toNNReal

/-- Definitional expansion of `freeFieldMeasure`. -/
theorem freeFieldMeasure_def (L : ℕ) :
    freeFieldMeasure L = Measure.pi fun idx : ModeIndex L ↦
      gaussianReal 0 (modeVariance idx.1.1).toNNReal := by
  rw [freeFieldMeasure]

/-- `freeFieldMeasure L` is a probability measure for every cutoff `L`. -/
instance instIsProbabilityMeasureFreeFieldMeasure (L : ℕ) :
    IsProbabilityMeasure (freeFieldMeasure L) := by
  rw [freeFieldMeasure_def]
  infer_instance

/-- Truncated free scalar field $X_a(x) = \sum_{\ell=1}^L \sum_{m=-\ell}^\ell a_{\ell,m}
Y_{\ell,m}(x)$ on $S^2$. -/
noncomputable def truncatedFreeField (L : ℕ) (a : ModeIndex L → ℝ) (x : Sphere2) : ℝ :=
  ∑ idx : ModeIndex L, a idx * sphereHarmonic idx.1.1 idx.2 x

/-- Definitional expansion of `truncatedFreeField`. -/
theorem truncatedFreeField_def (L : ℕ) :
    truncatedFreeField L =
      fun a x ↦ ∑ idx : ModeIndex L, a idx * sphereHarmonic idx.1.1 idx.2 x := by
  ext a x
  rw [truncatedFreeField]

@[simp, grind =]
theorem truncatedFreeField_apply (L : ℕ) (a : ModeIndex L → ℝ) (x : Sphere2) :
    truncatedFreeField L a x = ∑ idx : ModeIndex L, a idx * sphereHarmonic idx.1.1 idx.2 x := by
  rw [truncatedFreeField]

/-- Continuity of `truncatedFreeField L a` on $S^2$. -/
theorem continuous_truncatedFreeField (L : ℕ) (a : ModeIndex L → ℝ) :
    Continuous (truncatedFreeField L a) := by
  simp_rw [truncatedFreeField_def]
  fun_prop

/-- Joint continuity of `(a, x) ↦ truncatedFreeField L a x`. -/
theorem continuous_truncatedFreeField_uncurry (L : ℕ) :
    Continuous (Function.uncurry (truncatedFreeField L)) := by
  change Continuous fun p : (ModeIndex L → ℝ) × Sphere2 ↦ truncatedFreeField L p.1 p.2
  simp_rw [truncatedFreeField_apply]
  fun_prop

/-- Joint measurability of `(a, x) ↦ truncatedFreeField L a x`. -/
theorem measurable_truncatedFreeField_uncurry (L : ℕ) :
    Measurable (Function.uncurry (truncatedFreeField L)) :=
  (continuous_truncatedFreeField_uncurry L).measurable

/-- Measurability of `a ↦ truncatedFreeField L a x` at each point `x ∈ S^2`. -/
theorem measurable_truncatedFreeField_eval (L : ℕ) (x : Sphere2) :
    Measurable (fun a ↦ truncatedFreeField L a x) :=
  (measurable_truncatedFreeField_uncurry L).comp (measurable_id.prodMk measurable_const)

/-- Zero-mode plus non-zero-mode decomposition $\phi_\theta = c + X_a$ on $S^2$. -/
noncomputable def liouvilleField (L : ℕ) (c : ℝ) (a : ModeIndex L → ℝ) (x : Sphere2) : ℝ :=
  c + truncatedFreeField L a x

/-- Definitional expansion of `liouvilleField`. -/
theorem liouvilleField_def (L : ℕ) :
    liouvilleField L = fun c a x ↦ c + truncatedFreeField L a x := by
  ext c a x
  rw [liouvilleField]

@[simp, grind =]
theorem liouvilleField_apply (L : ℕ) (c : ℝ) (a : ModeIndex L → ℝ) (x : Sphere2) :
    liouvilleField L c a x = c + truncatedFreeField L a x := by
  rw [liouvilleField]

/-- Spatial pairing $X_a(f) = \int_{S^2} X_a(x) f(x)\,dA(x)$ of the truncated free field against
a test function $f : S^2 \to \mathbb{R}$. -/
noncomputable def pairedFreeField (L : ℕ) (f : Sphere2 → ℝ) (a : ModeIndex L → ℝ) : ℝ :=
  ∫ x, truncatedFreeField L a x * f x ∂sphereAreaMeasure

/-- Definitional expansion of `pairedFreeField`. -/
theorem pairedFreeField_def (L : ℕ) (f : Sphere2 → ℝ) :
    pairedFreeField L f = fun a ↦ ∫ x, truncatedFreeField L a x * f x ∂sphereAreaMeasure := by
  ext a
  rw [pairedFreeField]

@[simp, grind =]
theorem pairedFreeField_apply (L : ℕ) (f : Sphere2 → ℝ) (a : ModeIndex L → ℝ) :
    pairedFreeField L f a = ∫ x, truncatedFreeField L a x * f x ∂sphereAreaMeasure := by
  rw [pairedFreeField]

/-- Identification of `pairedFreeField L` with `smearedField (truncatedFreeField L)`. -/
theorem pairedFreeField_eq_smearedField (L : ℕ) (f : Sphere2 → ℝ) :
    pairedFreeField L f = smearedField (truncatedFreeField L) f := by
  ext a
  rw [pairedFreeField_apply, smearedField_apply]

/-- Linear expansion $X_a(f) = \sum_{\ell=1}^L \sum_{m=-\ell}^\ell a_{\ell,m} \langle Y_{\ell,m},
f \rangle$ for any integrable test function $f$. -/
theorem pairedFreeField_eq_sum (L : ℕ) {f : Sphere2 → ℝ} (hf : Integrable f sphereAreaMeasure)
    (a : ModeIndex L → ℝ) :
    pairedFreeField L f a =
      ∑ idx : ModeIndex L,
        a idx * ∫ x, sphereHarmonic idx.1.1 idx.2 x * f x ∂sphereAreaMeasure := by
  rw [pairedFreeField_apply]
  have hcongr : (fun x : Sphere2 ↦ truncatedFreeField L a x * f x) =
      fun x ↦ ∑ idx : ModeIndex L, a idx * (sphereHarmonic idx.1.1 idx.2 x * f x) := by
    ext x
    simp_rw [truncatedFreeField_apply, Finset.sum_mul, mul_assoc]
  have hint : ∀ idx ∈ (Finset.univ : Finset (ModeIndex L)),
      Integrable (fun x ↦ a idx * (sphereHarmonic idx.1.1 idx.2 x * f x)) sphereAreaMeasure := by
    intro idx _
    refine Integrable.const_mul ?_ (a idx)
    exact Integrable.bdd_mul hf (sphereHarmonic idx.1.1 idx.2).continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ (ContinuousMap.norm_coe_le_norm (sphereHarmonic idx.1.1 idx.2) x))
  rw [hcongr, integral_finsetSum Finset.univ hint]
  refine Finset.sum_congr rfl fun idx _ ↦ integral_const_mul _ _

/-- Pointwise variance `Var(X_a(x)) = ∑_{ℓ=1}^L (2ℓ + 1) / (ℓ (ℓ + 1))` on $S^2$. -/
noncomputable def pointwiseVar (L : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc 1 L, (2 * (ℓ : ℝ) + 1) / ((ℓ : ℝ) * (ℓ + 1))

/-- Definitional expansion of `pointwiseVar`. -/
theorem pointwiseVar_def (L : ℕ) :
    pointwiseVar L = ∑ ℓ ∈ Finset.Icc 1 L, (2 * (ℓ : ℝ) + 1) / ((ℓ : ℝ) * (ℓ + 1)) := by
  rw [pointwiseVar]

/-- Nonnegativity of `pointwiseVar L`. -/
theorem pointwiseVar_nonneg (L : ℕ) : 0 ≤ pointwiseVar L := by
  rw [pointwiseVar_def]
  exact Finset.sum_nonneg fun ℓ _ ↦ by positivity

/-- Variance of the paired free field `pairedFreeField L f`. -/
noncomputable def pairedFreeFieldVar (L : ℕ) (f : Sphere2 → ℝ) : ℝ :=
  ∑ idx : ModeIndex L,
    (∫ x, sphereHarmonic idx.1.1 idx.2 x * f x ∂sphereAreaMeasure) ^ 2 * modeVariance idx.1.1

private lemma hasLaw_linearComb_pi_gaussianReal {ι : Type*} [Fintype ι]
    (v : ι → ℝ≥0) (c : ι → ℝ) :
    HasLaw (fun a : ι → ℝ ↦ ∑ i : ι, c i * a i)
      (gaussianReal 0 (∑ i : ι, NNReal.mk (c i ^ 2) (sq_nonneg _) * v i))
      (Measure.pi fun i ↦ gaussianReal 0 (v i)) := by
  classical
  let P : Measure (ι → ℝ) := Measure.pi fun i ↦ gaussianReal 0 (v i)
  let Y : ι → (ι → ℝ) → ℝ := fun i a ↦ c i * a i
  have hindep : iIndepFun Y P :=
    iIndepFun_pi (μ := fun i ↦ gaussianReal 0 (v i)) (X := fun i x ↦ c i * x)
      fun i ↦ (measurable_const_mul (c i)).aemeasurable
  have hY : ∀ i, HasLaw (Y i) (gaussianReal 0 (NNReal.mk (c i ^ 2) (sq_nonneg _) * v i)) P := by
    intro i
    have heval : HasLaw (fun a : ι → ℝ ↦ a i) (gaussianReal 0 (v i)) P :=
      (measurePreserving_eval (fun i ↦ gaussianReal 0 (v i)) i).hasLaw
    have hcm := gaussianReal_const_mul heval (c i)
    rw [mul_zero] at hcm
    exact hcm
  have hfin : ∀ s : Finset ι,
      HasLaw (∑ i ∈ s, Y i)
        (gaussianReal 0 (∑ i ∈ s, NNReal.mk (c i ^ 2) (sq_nonneg _) * v i)) P := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, gaussianReal_zero_var]
      exact hasLaw_dirac_of_ae_eq (Eventually.of_forall fun _ ↦ rfl)
    | @insert i s hi ih =>
      have hind : IndepFun (∑ j ∈ s, Y j) (Y i) P :=
        hindep.indepFun_finsetSum_of_notMem₀ (fun j ↦ (hY j).aemeasurable) hi
      have hadd := gaussianReal_add_gaussianReal_of_indepFun hind ih (hY i)
      rw [zero_add] at hadd
      have hmeas : Measurable (∑ j ∈ insert i s, Y j) := by
        have hfun : (∑ j ∈ insert i s, Y j) = fun a ↦ ∑ j ∈ insert i s, c j * a j := by
          ext a
          simp [Y]
        rw [hfun]
        exact Finset.measurable_sum _ fun j _ ↦
          (measurable_const_mul (c j)).comp (measurable_pi_apply j)
      refine ⟨hmeas.aemeasurable, ?_⟩
      have hsum_fn : (∑ j ∈ insert i s, Y j) = (∑ j ∈ s, Y j) + Y i := by
        ext a
        simp [Finset.sum_insert hi, add_comm]
      have hsum_v : (∑ j ∈ insert i s, NNReal.mk (c j ^ 2) (sq_nonneg _) * v j) =
          (∑ j ∈ s, NNReal.mk (c j ^ 2) (sq_nonneg _) * v j) +
            NNReal.mk (c i ^ 2) (sq_nonneg _) * v i := by
        rw [Finset.sum_insert hi, add_comm]
      rw [hsum_fn, hsum_v]
      exact hadd
  simpa [Y, Finset.sum_fn] using hfin Finset.univ

private lemma toNNReal_sum_mode {L : ℕ} (c : ModeIndex L → ℝ) :
    (∑ idx : ModeIndex L, c idx ^ 2 * modeVariance idx.1.1).toNNReal =
      ∑ idx : ModeIndex L, NNReal.mk (c idx ^ 2) (sq_nonneg _) *
        (modeVariance idx.1.1).toNNReal := by
  ext
  rw [NNReal.coe_sum]
  rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun idx _ ↦
    mul_nonneg (sq_nonneg _) (modeVariance_nonneg _))]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (modeVariance_nonneg _)]

/-- For every integrable test function `f`, the pairing `pairedFreeField L f` has an exact centered
Gaussian law under `freeFieldMeasure L`. -/
theorem hasLaw_pairedFreeField (L : ℕ) {f : Sphere2 → ℝ} (hf : Integrable f sphereAreaMeasure) :
    HasLaw (pairedFreeField L f) (gaussianReal 0 (pairedFreeFieldVar L f).toNNReal)
      (freeFieldMeasure L) := by
  let c : ModeIndex L → ℝ := fun idx ↦ ∫ x, sphereHarmonic idx.1.1 idx.2 x * f x ∂sphereAreaMeasure
  have hlaw := hasLaw_linearComb_pi_gaussianReal (fun idx : ModeIndex L ↦
    (modeVariance idx.1.1).toNNReal) c
  rw [← freeFieldMeasure_def, ← toNNReal_sum_mode c] at hlaw
  refine hlaw.congr (ae_of_all _ fun a ↦ ?_)
  dsimp only [c]
  rw [pairedFreeField_eq_sum L hf a]
  refine Finset.sum_congr rfl fun idx _ ↦ mul_comm _ _

/-- At every point `x ∈ S^2`, the truncated free field evaluation `a ↦ X_a(x)` has exact
centered Gaussian law `gaussianReal 0 (pointwiseVar L).toNNReal` independent of `x`. -/
theorem hasLaw_truncatedFreeField_eval (L : ℕ) (x : Sphere2) :
    HasLaw (fun a ↦ truncatedFreeField L a x) (gaussianReal 0 (pointwiseVar L).toNNReal)
      (freeFieldMeasure L) := by
  let c : ModeIndex L → ℝ := fun idx ↦ sphereHarmonic idx.1.1 idx.2 x
  have hvar : (∑ idx : ModeIndex L, c idx ^ 2 * modeVariance idx.1.1) = pointwiseVar L := by
    rw [Fintype.sum_sigma, pointwiseVar_def, ← Finset.sum_attach (Finset.Icc 1 L)]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hpi : (4 * Real.pi) ≠ 0 := by positivity
    have heq : (∑ m : Set.Icc (-(ℓ.1 : ℤ)) (ℓ.1 : ℤ),
        c ⟨ℓ, m⟩ ^ 2 * modeVariance (⟨ℓ, m⟩ : ModeIndex L).1.1) =
        (∑ m : Set.Icc (-(ℓ.1 : ℤ)) (ℓ.1 : ℤ), sphereHarmonic ℓ.1 m x ^ 2) *
          modeVariance ℓ.1 := by
      rw [Finset.sum_mul]
    rw [heq, sum_sq_sphereHarmonic, modeVariance_apply]
    field_simp [hpi]
  have hlaw := hasLaw_linearComb_pi_gaussianReal (fun idx : ModeIndex L ↦
    (modeVariance idx.1.1).toNNReal) c
  rw [← freeFieldMeasure_def, ← toNNReal_sum_mode c, hvar] at hlaw
  refine hlaw.congr (ae_of_all _ fun a ↦ ?_)
  dsimp only [c]
  rw [truncatedFreeField_apply]
  refine Finset.sum_congr rfl fun idx _ ↦ mul_comm _ _

/-- UV divergence of the pointwise variance `pointwiseVar L → +∞` as the mode cutoff `L → ∞`. -/
theorem tendsto_pointwiseVar_atTop :
    Filter.Tendsto pointwiseVar Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun L ↦ ?_) Real.tendsto_sum_range_one_div_nat_succ_atTop
  rw [pointwiseVar_def]
  have hle : ∀ ℓ ∈ Finset.Icc 1 L,
      (1 : ℝ) / (ℓ : ℝ) ≤ (2 * (ℓ : ℝ) + 1) / ((ℓ : ℝ) * (ℓ + 1)) := by
    intro ℓ hℓ
    have h1 : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (Finset.mem_Icc.mp hℓ).1
    rw [div_le_div_iff₀ h1 (by positivity)]
    nlinarith
  have hsum_eq : ∑ k ∈ Finset.range L, (1 : ℝ) / ((k : ℝ) + 1) =
      ∑ ℓ ∈ Finset.Icc 1 L, (1 : ℝ) / (ℓ : ℝ) := by
    symm
    refine Finset.sum_bij (fun ℓ _ ↦ ℓ - 1) ?_ ?_ ?_ ?_
    · intro ℓ hℓ
      rw [Finset.mem_Icc] at hℓ
      rw [Finset.mem_range]
      omega
    · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
      rw [Finset.mem_Icc] at hℓ₁ hℓ₂
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro ℓ hℓ
      rw [Finset.mem_Icc] at hℓ
      have hcast : ((ℓ - 1 : ℕ) : ℝ) + 1 = (ℓ : ℝ) := by exact_mod_cast Nat.sub_add_cancel hℓ.1
      rw [hcast]
  rw [hsum_eq]
  exact Finset.sum_le_sum hle

end TruncatedFreeField

section GirsanovShift

/-- Regularized free scalar propagator $G_L^{(2)}(x, y) = \sum_{\ell=1}^L \sum_{m=-\ell}^\ell
\sigma_\ell^2 Y_{\ell,m}(x) Y_{\ell,m}(y)$ on $S^2$. -/
noncomputable def freePropagator (L : ℕ) (x y : Sphere2) : ℝ :=
  ∑ idx : ModeIndex L,
    modeVariance idx.1.1 * sphereHarmonic idx.1.1 idx.2 x * sphereHarmonic idx.1.1 idx.2 y

/-- Definitional expansion of `freePropagator`. -/
theorem freePropagator_def (L : ℕ) :
    freePropagator L = fun x y ↦ ∑ idx : ModeIndex L,
      modeVariance idx.1.1 * sphereHarmonic idx.1.1 idx.2 x * sphereHarmonic idx.1.1 idx.2 y := by
  ext x y
  rw [freePropagator]

@[simp, grind =]
theorem freePropagator_apply (L : ℕ) (x y : Sphere2) :
    freePropagator L x y = ∑ idx : ModeIndex L,
      modeVariance idx.1.1 * sphereHarmonic idx.1.1 idx.2 x * sphereHarmonic idx.1.1 idx.2 y := by
  rw [freePropagator]

/-- Symmetry of the free propagator `freePropagator L x y = freePropagator L y x`. -/
theorem freePropagator_symm (L : ℕ) (x y : Sphere2) :
    freePropagator L x y = freePropagator L y x := by
  simp only [freePropagator_apply]
  refine Finset.sum_congr rfl fun idx _ ↦ by ring

/-- On the diagonal $x = y$, the regularized free propagator equals `pointwiseVar L`. -/
theorem freePropagator_self_eq_pointwiseVar (L : ℕ) (x : Sphere2) :
    freePropagator L x x = pointwiseVar L := by
  rw [freePropagator_apply, Fintype.sum_sigma, pointwiseVar_def,
    ← Finset.sum_attach (Finset.Icc 1 L)]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  have heq : (∑ m : Set.Icc (-(ℓ.1 : ℤ)) (ℓ.1 : ℤ),
      modeVariance ℓ.1 * sphereHarmonic ℓ.1 m x * sphereHarmonic ℓ.1 m x) =
      modeVariance ℓ.1 * ∑ m, sphereHarmonic ℓ.1 m x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [heq, sum_sq_sphereHarmonic, modeVariance_apply]
  field_simp [hpi]

/-- Mode-shift formula for the Cameron–Martin / Girsanov translation
$X_a(y) \mapsto X_a(y) + 2 \sum_{i=1}^3 \alpha_i G_L^{(2)}(y, x_i)$. -/
theorem truncatedFreeField_shift (L : ℕ) (a : ModeIndex L → ℝ) (α : Fin 3 → ℝ)
    (x : Fin 3 → Sphere2) (y : Sphere2) :
    truncatedFreeField L
        (fun idx ↦ a idx + 2 * modeVariance idx.1.1 *
          ∑ i : Fin 3, α i * sphereHarmonic idx.1.1 idx.2 (x i)) y =
      truncatedFreeField L a y + 2 * ∑ i : Fin 3, α i * freePropagator L y (x i) := by
  simp only [truncatedFreeField_apply, freePropagator_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma gaussianReal_withDensity_wick (t : ℝ) (v : ℝ≥0) :
    (gaussianReal 0 v).withDensity (fun y ↦ ENNReal.ofReal (Real.exp (t * y - t ^ 2 / 2 * v))) =
      (gaussianReal 0 v).map (· + t * v) := by
  classical
  rw [gaussianReal_map_add_const, zero_add]
  by_cases hv : v = 0
  · subst hv
    ext s hs
    simp only [gaussianReal_zero_var, NNReal.coe_zero, mul_zero, sub_zero, withDensity_apply' _ s]
    rw [setLIntegral_dirac]
    by_cases h0 : (0 : ℝ) ∈ s
    · simp [h0]
    · simp [h0]
  · ext s hs
    have hm1 : Measurable (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (t * y - t ^ 2 / 2 * v))) :=
      Measurable.ennreal_ofReal (Real.measurable_exp.comp
        ((measurable_const.mul measurable_id).sub_const _))
    rw [withDensity_apply' _ s, gaussianReal_of_var_ne_zero _ hv,
      setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_gaussianPDF 0 v) hm1 hs]
    rw [gaussianReal_of_var_ne_zero _ hv, withDensity_apply' _ s]
    refine setLIntegral_congr_fun hs fun y _ ↦ ?_
    rw [Pi.mul_apply, gaussianPDF_def, gaussianPDF_def,
      ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    congr 1
    simp only [gaussianPDFReal, sub_zero]
    rw [mul_comm _ (Real.exp (t * y - t ^ 2 / 2 * v)), ← mul_assoc,
      mul_comm (Real.exp (t * y - t ^ 2 / 2 * v)), mul_assoc, ← Real.exp_add]
    congr 2
    have hvpos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    field_simp [hvpos.ne']
    ring

private lemma pi_withDensity_prod {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : (i : ι) → Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (ρ : (i : ι) → X i → ℝ≥0∞)
    (hρ : ∀ i, Measurable (ρ i))
    (hfin : ∀ i, IsFiniteMeasure ((μ i).withDensity (ρ i))) :
    (Measure.pi μ).withDensity (fun a ↦ ∏ i : ι, ρ i (a i)) =
      Measure.pi fun i ↦ (μ i).withDensity (ρ i) := by
  classical
  have : ∀ i, SigmaFinite ((μ i).withDensity (ρ i)) := fun i ↦ inferInstance
  have hind : iIndepFun (fun i (a : ∀ j, X j) ↦ a i) (Measure.pi μ) :=
    iIndepFun_pi (μ := μ) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hfunc : (Set.univ.pi s).indicator (fun a ↦ ∏ i : ι, ρ i (a i)) =
      fun a ↦ ∏ i : ι, (s i).indicator (ρ i) (a i) := by
    ext a
    by_cases ha : a ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem ha]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact (Set.indicator_of_mem (ha i (Set.mem_univ i)) (ρ i)).symm
    · rw [Set.indicator_of_notMem ha]
      simp only [Set.mem_univ_pi, not_forall] at ha
      rcases ha with ⟨i, hi⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi (ρ i))
  have hind_f : iIndepFun (fun i (a : ∀ j, X j) ↦ (s i).indicator (ρ i) (a i)) (Measure.pi μ) :=
    hind.comp (fun i ↦ (s i).indicator (ρ i)) fun i ↦ (hρ i).indicator (hs i)
  rw [hfunc, lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind_f
    fun i ↦ ((hρ i).indicator (hs i)).comp (measurable_pi_apply i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [(measurePreserving_eval μ i).lintegral_comp ((hρ i).indicator (hs i)),
    lintegral_indicator (hs i), ← withDensity_apply _ (hs i)]

/-- Finite-cutoff Cameron–Martin / Girsanov shift identity under `freeFieldMeasure L`: multiplying
by three normal-ordered vertex operators shifts each Gaussian mode coefficient `a idx` by
`2 * modeVariance idx.1.1 * ∑ i, α i * Y_{idx}(x i)`, producing the cross-propagator exponential
prefactor. -/
theorem integral_mul_prod_normalOrderExp_eq_shift (L : ℕ) (α : Fin 3 → ℝ) (x : Fin 3 → Sphere2)
    {F : (ModeIndex L → ℝ) → ℝ} (hF : Measurable F) :
    ∫ a, (∏ i : Fin 3, normalOrderExp (2 * α i) (pointwiseVar L)
        (fun a' ↦ truncatedFreeField L a' (x i)) a) * F a ∂freeFieldMeasure L =
      Real.exp (∑ i : Fin 3, ∑ j : Fin 3,
          if i < j then 4 * α i * α j * freePropagator L (x i) (x j) else 0) *
        ∫ a, F (fun idx ↦ a idx + 2 * modeVariance idx.1.1 *
          ∑ i : Fin 3, α i * sphereHarmonic idx.1.1 idx.2 (x i)) ∂freeFieldMeasure L := by
  let t : ModeIndex L → ℝ := fun idx ↦ 2 * ∑ i : Fin 3, α i * sphereHarmonic idx.1.1 idx.2 (x i)
  let cross : ℝ := ∑ i : Fin 3, ∑ j : Fin 3,
    if i < j then 4 * α i * α j * freePropagator L (x i) (x j) else 0
  let ρ : ModeIndex L → ℝ → ℝ≥0∞ := fun idx y ↦
    ENNReal.ofReal (Real.exp (t idx * y - t idx ^ 2 / 2 * modeVariance idx.1.1))
  let shift : (ModeIndex L → ℝ) → (ModeIndex L → ℝ) := fun a idx ↦
    a idx + 2 * modeVariance idx.1.1 * ∑ i : Fin 3, α i * sphereHarmonic idx.1.1 idx.2 (x i)
  have hweight (a : ModeIndex L → ℝ) :
      (∏ i : Fin 3, normalOrderExp (2 * α i) (pointwiseVar L)
        (fun a' ↦ truncatedFreeField L a' (x i)) a) =
      Real.exp cross * ∏ idx : ModeIndex L,
        Real.exp (t idx * a idx - t idx ^ 2 / 2 * modeVariance idx.1.1) := by
    simp_rw [normalOrderExp_apply, ← Real.exp_sum, ← Real.exp_add]
    congr 1
    have hlin : (∑ i : Fin 3, 2 * α i * truncatedFreeField L a (x i)) =
        ∑ idx : ModeIndex L, t idx * a idx := by
      simp_rw [truncatedFreeField_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      dsimp only [t]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hsq : (∑ idx : ModeIndex L, t idx ^ 2 / 2 * modeVariance idx.1.1) =
        ∑ i : Fin 3, ∑ j : Fin 3, 2 * α i * α j * freePropagator L (x i) (x j) := by
      have hterm (idx : ModeIndex L) : t idx ^ 2 / 2 * modeVariance idx.1.1 =
          ∑ i : Fin 3, ∑ j : Fin 3,
            2 * α i * α j * (modeVariance idx.1.1 * sphereHarmonic idx.1.1 idx.2 (x i) *
              sphereHarmonic idx.1.1 idx.2 (x j)) := by
        let f : Fin 3 → ℝ := fun i ↦ α i * sphereHarmonic idx.1.1 idx.2 (x i)
        have hsqf : (∑ i : Fin 3, f i) * (∑ j : Fin 3, f j) =
            ∑ i : Fin 3, ∑ j : Fin 3, f i * f j := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum Finset.univ f (f i)
        calc t idx ^ 2 / 2 * modeVariance idx.1.1
            = 2 * ((∑ i : Fin 3, f i) * (∑ j : Fin 3, f j)) * modeVariance idx.1.1 := by
              dsimp only [t, f]; ring
          _ = 2 * (∑ i : Fin 3, ∑ j : Fin 3, f i * f j) * modeVariance idx.1.1 := by
              rw [hsqf]
          _ = ∑ i : Fin 3, ∑ j : Fin 3,
              2 * α i * α j * (modeVariance idx.1.1 * sphereHarmonic idx.1.1 idx.2 (x i) *
                sphereHarmonic idx.1.1 idx.2 (x j)) := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [f]; ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [freePropagator_apply, Finset.mul_sum]
    have hdiag : (∑ i : Fin 3, (2 * α i) ^ 2 / 2 * pointwiseVar L) =
        (∑ i : Fin 3, 2 * α i ^ 2 * freePropagator L (x i) (x i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [freePropagator_self_eq_pointwiseVar]
      ring
    have hsymm : (∑ i : Fin 3, ∑ j : Fin 3, 2 * α i * α j * freePropagator L (x i) (x j)) =
        (∑ i : Fin 3, 2 * α i ^ 2 * freePropagator L (x i) (x i)) + cross := by
      dsimp only [cross]
      simp only [Fin.sum_univ_three, Fin.isValue]
      rw [freePropagator_symm L (x 1) (x 0), freePropagator_symm L (x 2) (x 0),
        freePropagator_symm L (x 2) (x 1)]
      norm_num [Fin.lt_def]
      ring
    simp_rw [Finset.sum_sub_distrib]
    linarith [hlin, hsq, hdiag, hsymm]
  have hrhs_fn (a : ModeIndex L → ℝ) :
      (∏ idx : ModeIndex L, ρ idx (a idx)).toReal =
        ∏ idx : ModeIndex L, Real.exp (t idx * a idx - t idx ^ 2 / 2 * modeVariance idx.1.1) := by
    rw [ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun idx _ ↦ ?_
    exact ENNReal.toReal_ofReal (Real.exp_pos _).le
  have hdens_meas : Measurable (fun a : ModeIndex L → ℝ ↦ ∏ idx : ModeIndex L, ρ idx (a idx)) :=
    Finset.measurable_prod Finset.univ fun idx _ ↦
      Measurable.ennreal_ofReal (by fun_prop)
  have hdens_lt : ∀ᵐ a ∂freeFieldMeasure L,
      (∏ idx : ModeIndex L, ρ idx (a idx)) < ∞ :=
    Eventually.of_forall fun a ↦ ENNReal.prod_lt_top fun idx _ ↦ ENNReal.ofReal_lt_top
  have hcomp : (fun idx : ModeIndex L ↦
      (gaussianReal 0 (modeVariance idx.1.1).toNNReal).withDensity (ρ idx)) =
      fun idx ↦ (gaussianReal 0 (modeVariance idx.1.1).toNNReal).map
        (· + 2 * modeVariance idx.1.1 *
          ∑ i : Fin 3, α i * sphereHarmonic idx.1.1 idx.2 (x i)) := by
    funext idx
    have hv_eq : ((modeVariance idx.1.1).toNNReal : ℝ) = modeVariance idx.1.1 :=
      Real.coe_toNNReal _ (modeVariance_nonneg _)
    have hwick := gaussianReal_withDensity_wick (t idx) (modeVariance idx.1.1).toNNReal
    simp_rw [hv_eq] at hwick
    have hshift_fn : (fun a' : ℝ ↦
        a' + 2 * modeVariance idx.1.1 * ∑ i : Fin 3, α i * sphereHarmonic idx.1.1 idx.2 (x i)) =
        fun a' : ℝ ↦ a' + t idx * modeVariance idx.1.1 := by
      funext a'
      dsimp only [t]
      ring
    rw [hshift_fn]
    exact hwick
  have hfin : ∀ idx : ModeIndex L,
      IsFiniteMeasure ((gaussianReal 0 (modeVariance idx.1.1).toNNReal).withDensity (ρ idx)) := by
    intro idx
    have heq := congrFun hcomp idx
    rw [heq]
    infer_instance
  have hmeas_eq : (freeFieldMeasure L).withDensity (fun a ↦ ∏ idx : ModeIndex L, ρ idx (a idx)) =
      (freeFieldMeasure L).map shift := by
    rw [freeFieldMeasure_def, pi_withDensity_prod _ ρ (fun idx ↦
      Measurable.ennreal_ofReal (by fun_prop)) hfin, hcomp]
    exact (Measure.pi_map_pi fun idx ↦ (measurable_id.add_const _).aemeasurable).symm
  have hshift_meas : Measurable shift :=
    measurable_pi_iff.mpr fun idx ↦ (measurable_pi_apply idx).add_const _
  calc ∫ a, (∏ i : Fin 3, normalOrderExp (2 * α i) (pointwiseVar L)
        (fun a' ↦ truncatedFreeField L a' (x i)) a) * F a ∂freeFieldMeasure L
    _ = Real.exp cross * ∫ a, (∏ idx : ModeIndex L,
          Real.exp (t idx * a idx - t idx ^ 2 / 2 * modeVariance idx.1.1)) * F a
          ∂freeFieldMeasure L := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
        dsimp only
        rw [hweight a, mul_assoc]
    _ = Real.exp cross * ∫ a, F a ∂((freeFieldMeasure L).withDensity
          (fun a ↦ ∏ idx : ModeIndex L, ρ idx (a idx))) := by
        congr 1
        rw [integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt]
        refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
        dsimp only
        rw [smul_eq_mul, hrhs_fn a]
    _ = Real.exp cross * ∫ a, F a ∂((freeFieldMeasure L).map shift) := by
        rw [hmeas_eq]
    _ = Real.exp cross * ∫ a, F (shift a) ∂freeFieldMeasure L := by
        rw [integral_map hshift_meas.aemeasurable hF.aestronglyMeasurable]

end GirsanovShift

section GMCMassAndZeroMode

/-- Regularized Gaussian multiplicative chaos (GMC) mass
$M_X = \mu \int_{S^2} :e^{2b X_a(x)}: \, dA(x)$ on $S^2$. -/
noncomputable def gmcMass (L : ℕ) (μ b : ℝ) (a : ModeIndex L → ℝ) : ℝ :=
  μ * ∫ x : Sphere2, normalOrderExp (2 * b) (pointwiseVar L)
    (fun a' ↦ truncatedFreeField L a' x) a ∂sphereAreaMeasure

/-- Definitional expansion of `gmcMass`. -/
theorem gmcMass_def (L : ℕ) (μ b : ℝ) :
    gmcMass L μ b = fun a ↦ μ * ∫ x : Sphere2, normalOrderExp (2 * b) (pointwiseVar L)
      (fun a' ↦ truncatedFreeField L a' x) a ∂sphereAreaMeasure := by
  ext a
  rw [gmcMass]

@[simp, grind =]
theorem gmcMass_apply (L : ℕ) (μ b : ℝ) (a : ModeIndex L → ℝ) :
    gmcMass L μ b a = μ * ∫ x : Sphere2, normalOrderExp (2 * b) (pointwiseVar L)
      (fun a' ↦ truncatedFreeField L a' x) a ∂sphereAreaMeasure := by
  rw [gmcMass]

/-- Bridge identifying `gmcMass` with `ProbabilityTheory.regularizedChaosMass`. -/
theorem gmcMass_eq_regularizedChaosMass (L : ℕ) (μ b : ℝ) (a : ModeIndex L → ℝ) :
    gmcMass L μ b a = μ * ProbabilityTheory.regularizedChaosMass sphereAreaMeasure (2 * b)
      (truncatedFreeField L) (fun _ ↦ pointwiseVar L) a Set.univ := by
  rw [gmcMass_apply, ProbabilityTheory.regularizedChaosMass_def, Measure.restrict_univ]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact normalOrderExp_eq_wickGaussianWeight _ _ _ _

/-- The spatial average of the truncated free field $X_a$ over $S^2$ vanishes identically. -/
theorem integral_truncatedFreeField_eq_zero (L : ℕ) (a : ModeIndex L → ℝ) :
    ∫ x : Sphere2, truncatedFreeField L a x ∂sphereAreaMeasure = 0 := by
  have hcongr : (fun x : Sphere2 ↦ truncatedFreeField L a x) =
      fun x ↦ ∑ idx : ModeIndex L, a idx * sphereHarmonic idx.1.1 idx.2 x := by
    ext x
    rw [truncatedFreeField_apply]
  have hint : ∀ idx ∈ (Finset.univ : Finset (ModeIndex L)),
      Integrable (fun x : Sphere2 ↦ a idx * sphereHarmonic idx.1.1 idx.2 x) sphereAreaMeasure :=
    fun idx _ ↦
      ((continuous_const.mul
        (sphereHarmonic idx.1.1 idx.2).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _))
  rw [hcongr, integral_finsetSum Finset.univ hint]
  refine Finset.sum_eq_zero fun idx _ ↦ ?_
  rw [integral_const_mul, integral_sphereHarmonic_eq_zero (Finset.mem_Icc.mp idx.1.2).1 idx.2,
    mul_zero]

/-- Uniform strictly positive lower bound on the GMC mass `gmcMass L μ b a` via Jensen's
inequality on $S^2$. -/
theorem gmcMass_ge {L : ℕ} {μ : ℝ} (hμ : 0 < μ) (b : ℝ) (a : ModeIndex L → ℝ) :
    4 * Real.pi * μ * Real.exp (-2 * b ^ 2 * pointwiseVar L) ≤ gmcMass L μ b a := by
  let ν : Measure Sphere2 := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
  have hprob : IsProbabilityMeasure ν := inferInstance
  let f : Sphere2 → ℝ := fun x ↦ 2 * b * truncatedFreeField L a x
  have hf_cont : Continuous f := continuous_const.mul (continuous_truncatedFreeField L a)
  have hf_int : Integrable f ν := hf_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hexp_int : Integrable (Real.exp ∘ f) ν :=
    (Real.continuous_exp.comp hf_cont).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hf_mean : ∫ x, f x ∂ν = 0 := by
    dsimp only [ν, f]
    rw [uniformSphereMeasure_fin_three_eq_smul, integral_smul_measure, integral_const_mul,
      integral_truncatedFreeField_eq_zero, mul_zero, smul_zero]
  have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ ↦ Set.mem_univ _) hf_int hexp_int
  rw [hf_mean, Real.exp_zero] at hjensen
  have hjensen' : 4 * Real.pi ≤ ∫ x : Sphere2, Real.exp (f x) ∂sphereAreaMeasure := by
    have heq : ∫ x, Real.exp (f x) ∂ν =
        (4 * Real.pi)⁻¹ * ∫ x : Sphere2, Real.exp (f x) ∂sphereAreaMeasure := by
      dsimp only [ν]
      rw [uniformSphereMeasure_fin_three_eq_smul, integral_smul_measure,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    rw [heq] at hjensen
    calc (4 * Real.pi) = (4 * Real.pi) * 1 := (mul_one _).symm
      _ ≤ (4 * Real.pi) * ((4 * Real.pi)⁻¹ *
          ∫ x : Sphere2, Real.exp (f x) ∂sphereAreaMeasure) :=
          mul_le_mul_of_nonneg_left hjensen (by positivity)
      _ = ∫ x : Sphere2, Real.exp (f x) ∂sphereAreaMeasure := by
          rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hrewrite : gmcMass L μ b a =
      μ * Real.exp (-2 * b ^ 2 * pointwiseVar L) *
        ∫ x : Sphere2, Real.exp (f x) ∂sphereAreaMeasure := by
    rw [gmcMass_apply, mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [f]
    rw [normalOrderExp_apply, ← Real.exp_add]
    congr 1
    ring
  rw [hrewrite]
  calc 4 * Real.pi * μ * Real.exp (-2 * b ^ 2 * pointwiseVar L)
      = (μ * Real.exp (-2 * b ^ 2 * pointwiseVar L)) * (4 * Real.pi) := by ring
    _ ≤ (μ * Real.exp (-2 * b ^ 2 * pointwiseVar L)) *
        ∫ x : Sphere2, Real.exp (f x) ∂sphereAreaMeasure :=
        mul_le_mul_of_nonneg_left hjensen' (by positivity)

/-- Strict positivity `0 < gmcMass L μ b a` for `0 < μ`. -/
theorem gmcMass_pos {L : ℕ} {μ : ℝ} (hμ : 0 < μ) (b : ℝ) (a : ModeIndex L → ℝ) :
    0 < gmcMass L μ b a :=
  lt_of_lt_of_le (by positivity) (gmcMass_ge hμ b a)

/-- Measurability of the GMC mass functional `a ↦ gmcMass L μ b a`. -/
theorem measurable_gmcMass (L : ℕ) (μ b : ℝ) : Measurable (gmcMass L μ b) := by
  let g : (ModeIndex L → ℝ) → Sphere2 → ℝ := fun a x ↦
    Real.exp (2 * b * truncatedFreeField L a x - (2 * b) ^ 2 / 2 * pointwiseVar L)
  have hg_cont : Continuous (Function.uncurry g) := by
    have hunc : Continuous (Function.uncurry (truncatedFreeField L)) :=
      continuous_truncatedFreeField_uncurry L
    have hfun : Function.uncurry g = fun p : (ModeIndex L → ℝ) × Sphere2 ↦
        Real.exp (2 * b * Function.uncurry (truncatedFreeField L) p -
          (2 * b) ^ 2 / 2 * pointwiseVar L) := rfl
    rw [hfun]
    fun_prop
  have hint_meas : StronglyMeasurable fun a : ModeIndex L → ℝ ↦
      ∫ x : Sphere2, g a x ∂sphereAreaMeasure :=
    hg_cont.stronglyMeasurable.integral_prod_right
  have heq : gmcMass L μ b = fun a : ModeIndex L → ℝ ↦
      μ * ∫ x : Sphere2, g a x ∂sphereAreaMeasure := by
    ext a
    rw [gmcMass_apply]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    exact normalOrderExp_apply _ _ _ _
  rw [heq]
  exact hint_meas.measurable.const_mul μ

/-- Pixelated Riemann-sum discretization of the GMC mass on a finite sphere pixelation
`x : ι → Sphere2` with quadrature weights `w : ι → ℝ`. -/
noncomputable def discreteGmcMass {ι : Type*} [Fintype ι] (L : ℕ) (μ b : ℝ) (w : ι → ℝ)
    (x : ι → Sphere2) (a : ModeIndex L → ℝ) : ℝ :=
  μ * ∑ p : ι, w p * normalOrderExp (2 * b) (pointwiseVar L)
    (fun a' ↦ truncatedFreeField L a' (x p)) a

/-- Definitional expansion of `discreteGmcMass`. -/
theorem discreteGmcMass_def {ι : Type*} [Fintype ι] (L : ℕ) (μ b : ℝ) (w : ι → ℝ)
    (x : ι → Sphere2) :
    discreteGmcMass L μ b w x = fun a ↦
      μ * ∑ p : ι, w p * normalOrderExp (2 * b) (pointwiseVar L)
        (fun a' ↦ truncatedFreeField L a' (x p)) a := by
  ext a
  rw [discreteGmcMass]

@[simp, grind =]
theorem discreteGmcMass_apply {ι : Type*} [Fintype ι] (L : ℕ) (μ b : ℝ) (w : ι → ℝ)
    (x : ι → Sphere2) (a : ModeIndex L → ℝ) :
    discreteGmcMass L μ b w x a =
      μ * ∑ p : ι, w p * normalOrderExp (2 * b) (pointwiseVar L)
        (fun a' ↦ truncatedFreeField L a' (x p)) a := by
  rw [discreteGmcMass]

/-- Measurability of the pixelized GMC mass functional `a ↦ discreteGmcMass L μ b w x a`. -/
theorem measurable_discreteGmcMass {ι : Type*} [Fintype ι] (L : ℕ) (μ b : ℝ) (w : ι → ℝ)
    (x : ι → Sphere2) :
    Measurable (discreteGmcMass L μ b w x) := by
  rw [discreteGmcMass_def]
  refine Measurable.const_mul ?_ μ
  refine Finset.measurable_sum Finset.univ fun p _ ↦ ?_
  refine Measurable.const_mul ?_ (w p)
  have heq : normalOrderExp (2 * b) (pointwiseVar L) (fun a' ↦ truncatedFreeField L a' (x p)) =
      fun a ↦ Real.exp (2 * b * truncatedFreeField L a (x p) -
        (2 * b) ^ 2 / 2 * pointwiseVar L) := by
    ext a
    exact normalOrderExp_apply _ _ _ _
  rw [heq]
  exact Real.measurable_exp.comp
    (((measurable_truncatedFreeField_eval L (x p)).const_mul _).sub_const _)

/-- Strict positivity of the pixelized GMC mass for `0 < μ` and positive quadrature weights
on any nonempty finite pixelation `{x_p}_{p ∈ ι} ⊂ S^2`. -/
theorem discreteGmcMass_pos {ι : Type*} [Fintype ι] [Nonempty ι] (L : ℕ) {μ : ℝ} (hμ : 0 < μ)
    (b : ℝ) {w : ι → ℝ} (hw : ∀ p, 0 < w p) (x : ι → Sphere2) (a : ModeIndex L → ℝ) :
    0 < discreteGmcMass L μ b w x a := by
  rw [discreteGmcMass_apply]
  refine mul_pos hμ (Finset.sum_pos (fun p _ ↦ mul_pos (hw p) (normalOrderExp_pos _ _ _ _)) ?_)
  exact Finset.univ_nonempty

/-- Unbiasedness of importance-weighted Monte Carlo estimation: for `P = Q.withDensity w`
with finite expectation, integrating `(w θ).toReal * F θ` under the proposal distribution `Q`
equals the target expectation `∫ θ, F θ ∂P`. -/
theorem importance_sampling_expectation {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] {w : Ω → ℝ≥0∞} (hw : Measurable w) (hPQ : P = Q.withDensity w)
    (F : Ω → ℝ) :
    ∫ θ, (w θ).toReal * F θ ∂Q = ∫ θ, F θ ∂P := by
  have hw_lt : ∀ᵐ θ ∂Q, w θ < ⊤ := by
    refine ae_lt_top hw ?_
    have hP_univ : Q.withDensity w Set.univ = 1 := by
      rw [← hPQ]
      exact measure_univ
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hP_univ
    rw [hP_univ]
    exact ENNReal.one_ne_top
  rw [hPQ, integral_withDensity_eq_integral_toReal_smul hw hw_lt]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  change (w θ).toReal * F θ = (w θ).toReal • F θ
  rw [smul_eq_mul]

/-- Zero-mode extraction for the GMC interaction term on `liouvilleField L c a`. -/
theorem zeroMode_gmc_factor (L : ℕ) (μ b c : ℝ) (a : ModeIndex L → ℝ) :
    μ * ∫ x : Sphere2, normalOrderExp (2 * b) (pointwiseVar L)
        (fun a' ↦ liouvilleField L c a' x) a ∂sphereAreaMeasure =
      Real.exp (2 * b * c) * gmcMass L μ b a := by
  have hcongr : (fun x : Sphere2 ↦ normalOrderExp (2 * b) (pointwiseVar L)
      (fun a' ↦ liouvilleField L c a' x) a) =
      fun x ↦ Real.exp (2 * b * c) * normalOrderExp (2 * b) (pointwiseVar L)
        (fun a' ↦ truncatedFreeField L a' x) a := by
    ext x
    exact normalOrderExp_two_mul_add_const b (pointwiseVar L) c
      (fun a' ↦ truncatedFreeField L a' x) a
  rw [hcongr, integral_const_mul, gmcMass_apply]
  ring

/-- Zero-mode extraction for the product of three normal-ordered vertex operators. -/
theorem zeroMode_vertex_factor (L : ℕ) (α : Fin 3 → ℝ) (x : Fin 3 → Sphere2) (c : ℝ)
    (a : ModeIndex L → ℝ) :
    (∏ i : Fin 3, normalOrderExp (2 * α i) (pointwiseVar L)
        (fun a' ↦ liouvilleField L c a' (x i)) a) =
      Real.exp (2 * (∑ i : Fin 3, α i) * c) *
        ∏ i : Fin 3, normalOrderExp (2 * α i) (pointwiseVar L)
          (fun a' ↦ truncatedFreeField L a' (x i)) a := by
  have hterm (i : Fin 3) :
      normalOrderExp (2 * α i) (pointwiseVar L) (fun a' ↦ liouvilleField L c a' (x i)) a =
      Real.exp (2 * α i * c) * normalOrderExp (2 * α i) (pointwiseVar L)
        (fun a' ↦ truncatedFreeField L a' (x i)) a :=
    normalOrderExp_two_mul_add_const (α i) (pointwiseVar L) c
      (fun a' ↦ truncatedFreeField L a' (x i)) a
  simp_rw [hterm, Finset.prod_mul_distrib, ← Real.exp_sum]
  congr 2
  rw [Finset.mul_sum, Finset.sum_mul]

/-- Exact change-of-variables `t = exp(2 b c)` transforming the zero-mode path integral into the
Euler gamma integral over `(0, ∞)`. -/
theorem integral_zeroMode_exp_eq_Ioi {b M α₁ α₂ α₃ : ℝ} (hb : 0 < b) :
    ∫ c : ℝ, Real.exp (-2 * Real.doubleGammaQ b * c + 2 * (α₁ + α₂ + α₃) * c -
        Real.exp (2 * b * c) * M) =
      (2 * b)⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
        t ^ ((α₁ + α₂ + α₃ - Real.doubleGammaQ b) / b - 1) * Real.exp (-M * t) := by
  let s : ℝ := (α₁ + α₂ + α₃ - Real.doubleGammaQ b) / b
  let g : ℝ → ℝ := fun u ↦ Real.exp (s * u - M * Real.exp u)
  have hcomp : (fun c : ℝ ↦ Real.exp (-2 * Real.doubleGammaQ b * c + 2 * (α₁ + α₂ + α₃) * c -
      Real.exp (2 * b * c) * M)) = fun c ↦ g (2 * b * c) := by
    ext c
    dsimp only [g, s]
    congr 1
    field_simp [hb.ne']
    ring
  have hlin : ∫ c : ℝ, g (2 * b * c) = (2 * b)⁻¹ * ∫ u : ℝ, g u := by
    rw [Measure.integral_comp_mul_left g (2 * b), abs_of_pos (inv_pos.mpr (by positivity)),
      smul_eq_mul]
  let h : ℝ → ℝ := fun t ↦ t ^ (s - 1) * Real.exp (-M * t)
  have hexp_eq : g = fun u : ℝ ↦ Real.exp u • h (Real.exp u) := by
    ext u
    dsimp only [g, h]
    rw [smul_eq_mul, ← mul_assoc, Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hcomp, hlin, hexp_eq]
  change (2 * b)⁻¹ * ∫ u : ℝ, Real.exp u • h (Real.exp u) = (2 * b)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), h t
  rw [integral_comp_exp]

/-- Rewrite the `(0, ∞)` zero-mode integral as an expectation against the normalized exponential
distribution `expMeasure M`. -/
theorem integral_zeroMode_exp_eq_expMeasure {M s : ℝ} (hM : 0 < M) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-M * t) =
      ∫ t : ℝ, t ^ (s - 1) / M ∂expMeasure M := by
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hM]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [smul_eq_mul]
  field_simp [hM.ne']

/-- Closed-form Gamma evaluation of the `expMeasure M` zero-mode expectation for `0 < s`. -/
theorem integral_zeroMode_exp_eq_rpow_gamma {M s : ℝ} (hM : 0 < M) (hs : 0 < s) :
    ∫ t : ℝ, t ^ (s - 1) / M ∂expMeasure M = M ^ (-s) * Real.Gamma s := by
  have hq : -1 < s - 1 := by linarith
  have hdiv : (fun t : ℝ ↦ t ^ (s - 1) / M) = fun t ↦ M⁻¹ * t ^ (s - 1) := by
    ext t; ring
  rw [hdiv, integral_const_mul, TauCeti.Probability.integral_rpow_expMeasure hM hq]
  have h1 : 1 + (s - 1) = s := by ring
  rw [h1]
  calc M⁻¹ * (Real.Gamma s / M ^ (s - 1))
      = (M * M ^ (s - 1))⁻¹ * Real.Gamma s := by
          rw [div_eq_mul_inv, mul_inv]
          ring
    _ = M ^ (-s) * Real.Gamma s := by
          rw [← Real.rpow_one_add' hM.le (by rw [h1]; exact hs.ne'), h1, Real.rpow_neg hM.le]

/-- Full NN-FT conditional exponential parameter-space theorem for the Liouville three-point
path integral: integrating over the zero mode `c ∈ ℝ` equals `(2b)⁻¹` times the free-field
expectation paired with the conditional exponential distribution `expMeasure (gmcMass L μ b a)`,
and evaluates to `(2b)⁻¹ * Γ(s)` times the expected vertex-operator weight times `M_X^{-s}`. -/
theorem dozz_parameter_space_integral (L : ℕ) {μ b : ℝ} (hμ : 0 < μ) (hb : 0 < b)
    (α : Fin 3 → ℝ) (x : Fin 3 → Sphere2)
    (hs : Real.doubleGammaQ b < ∑ i : Fin 3, α i) :
    let s : ℝ := (∑ i : Fin 3, α i - Real.doubleGammaQ b) / b
    Integrable (fun a ↦ (∏ i : Fin 3, normalOrderExp (2 * α i) (pointwiseVar L)
        (fun a' ↦ truncatedFreeField L a' (x i)) a) * (gmcMass L μ b a) ^ (-s))
      (freeFieldMeasure L) ∧
    (∫ a, (∫ c : ℝ,
      Real.exp (-2 * Real.doubleGammaQ b * c) *
      Real.exp (-(Real.exp (2 * b * c) * gmcMass L μ b a)) *
      (∏ i : Fin 3, normalOrderExp (2 * α i) (pointwiseVar L)
        (fun a' ↦ liouvilleField L c a' (x i)) a)) ∂freeFieldMeasure L =
      (2 * b)⁻¹ * ∫ a, (∏ i : Fin 3, normalOrderExp (2 * α i) (pointwiseVar L)
          (fun a' ↦ truncatedFreeField L a' (x i)) a) *
        (∫ t : ℝ, t ^ (s - 1) / gmcMass L μ b a ∂expMeasure (gmcMass L μ b a))
          ∂freeFieldMeasure L) ∧
    ((2 * b)⁻¹ * ∫ a, (∏ i : Fin 3, normalOrderExp (2 * α i) (pointwiseVar L)
          (fun a' ↦ truncatedFreeField L a' (x i)) a) *
        (∫ t : ℝ, t ^ (s - 1) / gmcMass L μ b a ∂expMeasure (gmcMass L μ b a))
          ∂freeFieldMeasure L =
      (2 * b)⁻¹ * Real.Gamma s * ∫ a, (∏ i : Fin 3, normalOrderExp (2 * α i) (pointwiseVar L)
          (fun a' ↦ truncatedFreeField L a' (x i)) a) * (gmcMass L μ b a) ^ (-s)
        ∂freeFieldMeasure L) := by
  intro s
  have hs_pos : 0 < s := div_pos (sub_pos.mpr hs) hb
  let m₀ : ℝ := 4 * Real.pi * μ * Real.exp (-2 * b ^ 2 * pointwiseVar L)
  have hm₀_pos : 0 < m₀ := by dsimp only [m₀]; positivity
  let c₀ : ModeIndex L → ℝ := fun idx ↦
    2 * ∑ i : Fin 3, α i * sphereHarmonic idx.1.1 idx.2 (x i)
  let v_tot : ℝ≥0 := ∑ idx : ModeIndex L,
    NNReal.mk (c₀ idx ^ 2) (sq_nonneg _) * (modeVariance idx.1.1).toNNReal
  have hlin_law : HasLaw (fun a : ModeIndex L → ℝ ↦ ∑ idx : ModeIndex L, c₀ idx * a idx)
      (gaussianReal 0 v_tot) (freeFieldMeasure L) :=
    hasLaw_linearComb_pi_gaussianReal (fun idx : ModeIndex L ↦ (modeVariance idx.1.1).toNNReal) c₀
  have hexp_int : Integrable (fun a : ModeIndex L → ℝ ↦
      Real.exp (∑ idx : ModeIndex L, c₀ idx * a idx)) (freeFieldMeasure L) := by
    simpa [Function.comp_def, one_mul] using
      hlin_law.integrable_comp (integrable_exp_mul_gaussianReal 1)
  have hV_int : Integrable (fun a : ModeIndex L → ℝ ↦
      ∏ i : Fin 3, normalOrderExp (2 * α i) (pointwiseVar L)
        (fun a' ↦ truncatedFreeField L a' (x i)) a) (freeFieldMeasure L) := by
    have hV_eq : (fun a : ModeIndex L → ℝ ↦ ∏ i : Fin 3, normalOrderExp (2 * α i) (pointwiseVar L)
          (fun a' ↦ truncatedFreeField L a' (x i)) a) =
        fun a ↦ Real.exp (-(∑ i : Fin 3, (2 * α i) ^ 2 / 2 * pointwiseVar L)) *
          Real.exp (∑ idx : ModeIndex L, c₀ idx * a idx) := by
      ext a
      simp_rw [normalOrderExp_apply, ← Real.exp_sum, ← Real.exp_add]
      congr 1
      have hsum : (∑ i : Fin 3, 2 * α i * truncatedFreeField L a (x i)) =
          ∑ idx : ModeIndex L, c₀ idx * a idx := by
        simp_rw [truncatedFreeField_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        dsimp only [c₀]
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      simp_rw [Finset.sum_sub_distrib]
      linarith [hsum]
    rw [hV_eq]
    exact hexp_int.const_mul _
  have hprod_meas : Measurable (fun a : ModeIndex L → ℝ ↦
      (∏ i : Fin 3, normalOrderExp (2 * α i) (pointwiseVar L)
        (fun a' ↦ truncatedFreeField L a' (x i)) a) * (gmcMass L μ b a) ^ (-s)) := by
    have hm1 : Measurable (fun a : ModeIndex L → ℝ ↦
        ∏ i : Fin 3, normalOrderExp (2 * α i) (pointwiseVar L)
          (fun a' ↦ truncatedFreeField L a' (x i)) a) := by
      refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
      have heq : normalOrderExp (2 * α i) (pointwiseVar L)
          (fun a' ↦ truncatedFreeField L a' (x i)) =
          fun a ↦ Real.exp (2 * α i * truncatedFreeField L a (x i) -
            (2 * α i) ^ 2 / 2 * pointwiseVar L) := by
        ext a
        exact normalOrderExp_apply _ _ _ _
      rw [heq]
      exact Real.measurable_exp.comp
        (((measurable_truncatedFreeField_eval L (x i)).const_mul _).sub_const _)
    exact hm1.mul ((measurable_gmcMass L μ b).pow_const (-s))
  have hint_main : Integrable (fun a ↦ (∏ i : Fin 3, normalOrderExp (2 * α i) (pointwiseVar L)
        (fun a' ↦ truncatedFreeField L a' (x i)) a) * (gmcMass L μ b a) ^ (-s))
      (freeFieldMeasure L) := by
    refine (hV_int.const_mul (m₀ ^ (-s))).mono' hprod_meas.aestronglyMeasurable
      (ae_of_all _ fun a ↦ ?_)
    have hV_pos : 0 ≤ ∏ i : Fin 3, normalOrderExp (2 * α i) (pointwiseVar L)
        (fun a' ↦ truncatedFreeField L a' (x i)) a :=
      Finset.prod_nonneg fun i _ ↦ normalOrderExp_nonneg _ _ _ _
    have hM_ge : m₀ ≤ gmcMass L μ b a := gmcMass_ge hμ b a
    have hrpow_le : (gmcMass L μ b a) ^ (-s) ≤ m₀ ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos hm₀_pos hM_ge (by linarith : -s ≤ 0)
    rw [Real.norm_of_nonneg (mul_nonneg hV_pos (Real.rpow_nonneg (gmcMass_pos hμ b a).le _))]
    calc (∏ i : Fin 3, normalOrderExp (2 * α i) (pointwiseVar L)
          (fun a' ↦ truncatedFreeField L a' (x i)) a) * (gmcMass L μ b a) ^ (-s)
        ≤ (∏ i : Fin 3, normalOrderExp (2 * α i) (pointwiseVar L)
            (fun a' ↦ truncatedFreeField L a' (x i)) a) * m₀ ^ (-s) :=
          mul_le_mul_of_nonneg_left hrpow_le hV_pos
      _ = m₀ ^ (-s) * ∏ i : Fin 3, normalOrderExp (2 * α i) (pointwiseVar L)
            (fun a' ↦ truncatedFreeField L a' (x i)) a := mul_comm _ _
  have hinner_eq (a : ModeIndex L → ℝ) :
      (∫ c : ℝ, Real.exp (-2 * Real.doubleGammaQ b * c) *
          Real.exp (-(Real.exp (2 * b * c) * gmcMass L μ b a)) *
          (∏ i : Fin 3, normalOrderExp (2 * α i) (pointwiseVar L)
            (fun a' ↦ liouvilleField L c a' (x i)) a)) =
        (2 * b)⁻¹ * ((∏ i : Fin 3, normalOrderExp (2 * α i) (pointwiseVar L)
            (fun a' ↦ truncatedFreeField L a' (x i)) a) *
          ∫ t : ℝ, t ^ (s - 1) / gmcMass L μ b a ∂expMeasure (gmcMass L μ b a)) := by
    have hcongr : (fun c : ℝ ↦ Real.exp (-2 * Real.doubleGammaQ b * c) *
          Real.exp (-(Real.exp (2 * b * c) * gmcMass L μ b a)) *
          (∏ i : Fin 3, normalOrderExp (2 * α i) (pointwiseVar L)
            (fun a' ↦ liouvilleField L c a' (x i)) a)) =
        fun c ↦ (∏ i : Fin 3, normalOrderExp (2 * α i) (pointwiseVar L)
            (fun a' ↦ truncatedFreeField L a' (x i)) a) *
          Real.exp (-2 * Real.doubleGammaQ b * c + 2 * (α 0 + α 1 + α 2) * c -
            Real.exp (2 * b * c) * gmcMass L μ b a) := by
      ext c
      rw [zeroMode_vertex_factor]
      have hsum : ∑ i : Fin 3, α i = α 0 + α 1 + α 2 := Fin.sum_univ_three α
      rw [hsum]
      calc Real.exp (-2 * Real.doubleGammaQ b * c) *
            Real.exp (-(Real.exp (2 * b * c) * gmcMass L μ b a)) *
            (Real.exp (2 * (α 0 + α 1 + α 2) * c) *
              ∏ i : Fin 3, normalOrderExp (2 * α i) (pointwiseVar L)
                (fun a' ↦ truncatedFreeField L a' (x i)) a)
          = (∏ i : Fin 3, normalOrderExp (2 * α i) (pointwiseVar L)
              (fun a' ↦ truncatedFreeField L a' (x i)) a) *
            (Real.exp (-2 * Real.doubleGammaQ b * c) *
              Real.exp (2 * (α 0 + α 1 + α 2) * c) *
              Real.exp (-(Real.exp (2 * b * c) * gmcMass L μ b a))) := by ring
        _ = (∏ i : Fin 3, normalOrderExp (2 * α i) (pointwiseVar L)
              (fun a' ↦ truncatedFreeField L a' (x i)) a) *
            Real.exp (-2 * Real.doubleGammaQ b * c + 2 * (α 0 + α 1 + α 2) * c -
              Real.exp (2 * b * c) * gmcMass L μ b a) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 2
    have hs_eq : s = (α 0 + α 1 + α 2 - Real.doubleGammaQ b) / b := by
      dsimp only [s]
      rw [Fin.sum_univ_three α]
    rw [hcongr, integral_const_mul, integral_zeroMode_exp_eq_Ioi hb, ← hs_eq,
      integral_zeroMode_exp_eq_expMeasure (gmcMass_pos hμ b a)]
    ring
  have hmid_eq (a : ModeIndex L → ℝ) :
      (∏ i : Fin 3, normalOrderExp (2 * α i) (pointwiseVar L)
          (fun a' ↦ truncatedFreeField L a' (x i)) a) *
        (∫ t : ℝ, t ^ (s - 1) / gmcMass L μ b a ∂expMeasure (gmcMass L μ b a)) =
      Real.Gamma s * ((∏ i : Fin 3, normalOrderExp (2 * α i) (pointwiseVar L)
          (fun a' ↦ truncatedFreeField L a' (x i)) a) * (gmcMass L μ b a) ^ (-s)) := by
    rw [integral_zeroMode_exp_eq_rpow_gamma (gmcMass_pos hμ b a) hs_pos]
    ring
  refine ⟨hint_main, ?_, ?_⟩
  · simp_rw [hinner_eq, integral_const_mul]
  · simp_rw [hmid_eq, integral_const_mul]
    ring

/-- Non-vacuity witness at `L = 1`, `μ = 1`, `b = 1 / 2`, `α = ![1, 1, 1]` on three distinct
points of $S^2$, exhibiting positive variance, positive GMC mass, strict Seiberg/convergence
inequality, and a strictly positive parameter-space integral. -/
theorem nonVacuity_liouvilleField_parameterSpace :
    let north : Sphere2 := ⟨EuclideanSpace.single 2 1, by simp⟩
    let south : Sphere2 := ⟨-EuclideanSpace.single 2 1, by simp⟩
    let equator : Sphere2 := ⟨EuclideanSpace.single 0 1, by simp⟩
    let x : Fin 3 → Sphere2 := ![north, south, equator]
    let α : Fin 3 → ℝ := ![1, 1, 1]
    IsProbabilityMeasure (freeFieldMeasure 1) ∧
    pointwiseVar 1 = 3 / 2 ∧
    Real.doubleGammaQ (1 / 2) < ∑ i : Fin 3, α i ∧
    (∀ a, 0 < gmcMass 1 1 (1 / 2) a) ∧
    0 < ∫ a, (∏ i : Fin 3, normalOrderExp (2 * α i) (pointwiseVar 1)
        (fun a' ↦ truncatedFreeField 1 a' (x i)) a) *
      (gmcMass 1 1 (1 / 2) a) ^ (-((∑ i : Fin 3, α i - Real.doubleGammaQ (1 / 2)) / (1 / 2)))
      ∂freeFieldMeasure 1 := by
  intro north south equator x α
  have hvar1 : pointwiseVar 1 = 3 / 2 := by
    rw [pointwiseVar_def]
    simp only [Finset.Icc_self, Finset.sum_singleton]
    norm_num
  have hQ : Real.doubleGammaQ (1 / 2) = 5 / 2 := by
    rw [Real.doubleGammaQ_def]
    norm_num
  have hsumα : ∑ i : Fin 3, α i = 3 := by
    simp [α, Fin.sum_univ_three]
    norm_num
  have hs : Real.doubleGammaQ (1 / 2) < ∑ i : Fin 3, α i := by linarith
  have hth := dozz_parameter_space_integral 1 zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2) α x hs
  have hint := hth.1
  have hpos_int : 0 < ∫ a, (∏ i : Fin 3, normalOrderExp (2 * α i) (pointwiseVar 1)
      (fun a' ↦ truncatedFreeField 1 a' (x i)) a) *
      (gmcMass 1 1 (1 / 2) a) ^ (-((∑ i : Fin 3, α i - Real.doubleGammaQ (1 / 2)) / (1 / 2)))
      ∂freeFieldMeasure 1 := by
    refine (integral_pos_iff_support_of_nonneg_ae ?_ hint).mpr ?_
    · exact ae_of_all _ fun a ↦ mul_nonneg
        (Finset.prod_nonneg fun i _ ↦ normalOrderExp_nonneg _ _ _ _)
        (Real.rpow_nonneg (gmcMass_pos zero_lt_one (1 / 2) a).le _)
    · have hsupp : Function.support (fun a ↦
          (∏ i : Fin 3, normalOrderExp (2 * α i) (pointwiseVar 1)
            (fun a' ↦ truncatedFreeField 1 a' (x i)) a) *
          (gmcMass 1 1 (1 / 2) a) ^
            (-((∑ i : Fin 3, α i - Real.doubleGammaQ (1 / 2)) / (1 / 2)))) = Set.univ := by
        ext a
        simp only [Function.mem_support, Set.mem_univ, iff_true]
        refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦
          (normalOrderExp_pos _ _ _ _).ne') ?_
        exact (Real.rpow_pos_of_pos (gmcMass_pos zero_lt_one (1 / 2) a) _).ne'
      rw [hsupp, measure_univ]
      exact zero_lt_one
  exact ⟨inferInstance, hvar1, hs, fun a ↦ gmcMass_pos zero_lt_one (1 / 2) a, hpos_int⟩

end GMCMassAndZeroMode

end Papers.arxiv_2601_14453
