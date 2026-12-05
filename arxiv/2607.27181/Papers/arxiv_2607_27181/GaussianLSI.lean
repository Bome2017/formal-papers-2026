module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Mazzoncini, Hugo Defienne, Romain
   Alléaume, Sylvain Gigan, "Reconfigurable Optical Platform for One-way Quantum Communication
   Complexity", arXiv:2607.27181, https://arxiv.org/abs/2607.27181. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Gaussian Logarithmic Sobolev Inequality and Herbst Argument (`arXiv:2607.27181`)

This module proves the exact Gaussian logarithmic Sobolev inequality on `(Fin m → ℝ, N(0, 1)^{⊗ m})`
and the resulting Herbst sub-Gaussian MGF bound, used as the analytic engine for Supplementary
Lemma 1 (Borell–TIS inequality) in `Papers/arxiv_2607_27181/BorellTIS.lean`.

## Main results

* `gaussian_log_sobolev_of_bounded`: for strictly positive smooth bounded `f : (Fin m → ℝ) → ℝ`,
  `∫ f log f ∂γ - (∫ f ∂γ) log (∫ f ∂γ) ≤ (1 / 2) ∫ (∑ i, (∂_i f)²) / f ∂γ`.
* `herbst_mgf_le`: for smooth bounded `g : (Fin m → ℝ) → ℝ` with `∑ i, (∂_i g)² ≤ 1`,
  `∫ exp (t (g - ∫ g ∂γ)) ∂γ ≤ exp (t² / 2)` for all `t : ℝ`.
-/

public section

namespace Papers.arxiv_2607_27181

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal Real

/-! ### Standard product Gaussian measure and basic integrability -/

/-- Standard product Gaussian measure `N(0, 1)^{⊗ m}` on `Fin m → ℝ`. -/
@[expose]
noncomputable def stdPi (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ : Fin m ↦ gaussianReal 0 1

/-- `stdPi m` is a probability measure. -/
instance isProbabilityMeasure_stdPi (m : ℕ) : IsProbabilityMeasure (stdPi m) := by
  unfold stdPi
  infer_instance

/-- Measure of a product rectangle under `stdPi m`. -/
theorem stdPi_apply_pi (m : ℕ) (s : Fin m → Set ℝ) :
    stdPi m (Set.univ.pi s) = ∏ i : Fin m, gaussianReal 0 1 (s i) := by
  unfold stdPi
  exact Measure.pi_pi _ s

/-- One-dimensional marginal of `stdPi m` is `N(0, 1)`. -/
theorem stdPi_map_eval (m : ℕ) (i : Fin m) :
    (stdPi m).map (fun x : Fin m → ℝ ↦ x i) = gaussianReal 0 1 := by
  unfold stdPi
  simpa [measure_univ] using Measure.pi_map_eval (fun _ : Fin m ↦ gaussianReal 0 1) i

/-- Coordinatewise pushforward of `stdPi m`. -/
theorem stdPi_map_pi {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hf : ∀ i, AEMeasurable (f i) (gaussianReal 0 1)) :
    (stdPi m).map (fun (x : Fin m → ℝ) (i : Fin m) ↦ f i (x i)) =
      Measure.pi fun i : Fin m ↦ (gaussianReal 0 1).map (f i) := by
  unfold stdPi
  exact Measure.pi_map_pi hf

private lemma stdPi_eq_map_stdGaussian (m : ℕ) :
    stdPi m =
      (stdGaussian (EuclideanSpace ℝ (Fin m))).map
        (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearEquiv := by
  have hpi := ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin m)
  rw [← hpi, Measure.map_map (by fun_prop) (by fun_prop)]
  have hid : ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearEquiv ∘
      (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m))) = id := by
    ext x i; rfl
  rw [hid, Measure.map_id]
  rfl

/-- `stdPi m` is a Gaussian measure. -/
instance isGaussian_stdPi (m : ℕ) : IsGaussian (stdPi m) := by
  rw [stdPi_eq_map_stdGaussian m]
  exact (isGaussian_map_equiv_iff
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearEquiv).mpr inferInstance

private lemma integral_id_stdPi (m : ℕ) : (stdPi m)[id] = 0 := by
  rw [stdPi_eq_map_stdGaussian m]
  let L := (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  change ∫ x, x ∂((stdGaussian (EuclideanSpace ℝ (Fin m))).map L) = 0
  rw [integral_map (by fun_prop) (by fun_prop)]
  rw [L.integral_comp_id_comm IsGaussian.integrable_id, integral_id_stdGaussian, map_zero]

private lemma stdPi_map_rotation (m : ℕ) (θ : ℝ) :
    ((stdPi m).prod (stdPi m)).map (ContinuousLinearMap.rotation θ) = (stdPi m).prod (stdPi m) :=
  IsGaussian.map_rotation_eq_self (integral_id_stdPi m) θ

/-- Exponential moments of the sup norm under `stdPi m` are finite. -/
theorem integrable_exp_mul_norm_stdPi (m : ℕ) (t : ℝ) :
    Integrable (fun x : Fin m → ℝ ↦ Real.exp (t * ‖x‖)) (stdPi m) := by
  obtain ⟨C, hC_pos, hC⟩ := IsGaussian.exists_integrable_exp_sq (stdPi m)
  refine (hC.const_mul (Real.exp (t ^ 2 / (4 * C)))).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : 0 ≤ (2 * C * ‖x‖ - t) ^ 2 / (4 * C) := by positivity
  have hid : t ^ 2 / (4 * C) + C * ‖x‖ ^ 2 - t * ‖x‖ = (2 * C * ‖x‖ - t) ^ 2 / (4 * C) := by
    field_simp; ring
  linarith

/-- The sup norm is integrable under `stdPi m`. -/
theorem integrable_norm_stdPi (m : ℕ) :
    Integrable (fun x : Fin m → ℝ ↦ ‖x‖) (stdPi m) :=
  (IsGaussian.integrable_id (μ := stdPi m)).norm

private lemma integrable_norm_add_prod_stdPi (m : ℕ) :
    Integrable (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ ‖p.1‖ + ‖p.2‖)
      ((stdPi m).prod (stdPi m)) :=
  ((integrable_norm_stdPi m).comp_fst (stdPi m)).add
    ((integrable_norm_stdPi m).comp_snd (stdPi m))

private lemma integrable_of_cont_const_bound {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {h : α → ℝ} {K : ℝ} (hh : Continuous h) (hK : ∀ x, |h x| ≤ K) :
    Integrable h μ :=
  (integrable_const K).mono' hh.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hK x)

private lemma abs_le_max_abs_of_bounds {x c C : ℝ} (hc : c ≤ x) (hC : x ≤ C) :
    |x| ≤ max |c| |C| := by
  rw [abs_le]
  exact ⟨le_trans (neg_le.mp (le_trans (neg_le_abs c) (le_max_left _ _))) hc,
    le_trans hC (le_trans (le_abs_self C) (le_max_right _ _))⟩

private lemma continuous_sum_univ {α : Type*} [TopologicalSpace α] {m : ℕ} {g : Fin m → α → ℝ}
    (hg : ∀ i, Continuous (g i)) : Continuous fun x ↦ ∑ i : Fin m, g i x := by
  have haux : ∀ s : Finset (Fin m), Continuous fun x ↦ ∑ i ∈ s, g i x := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a t ha ih =>
      have h : (fun x ↦ ∑ i ∈ Finset.cons a t ha, g i x) = fun x ↦ g a x + ∑ i ∈ t, g i x := by
        ext x; exact Finset.sum_cons ha
      rw [h]; exact (hg a).add ih
  exact haux Finset.univ

private lemma sq_le_sq_of_abs_le {a M : ℝ} (h : |a| ≤ M) : a ^ 2 ≤ M ^ 2 := by
  rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg a]) h

private lemma sum_sq_le_card_mul_sq {m : ℕ} {a : Fin m → ℝ} {M : ℝ} (h : ∀ i, |a i| ≤ M) :
    ∑ i : Fin m, (a i) ^ 2 ≤ (m : ℝ) * M ^ 2 := by
  calc ∑ i : Fin m, (a i) ^ 2 ≤ ∑ _i : Fin m, M ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ sq_le_sq_of_abs_le (h i)
       _ = (m : ℝ) * M ^ 2 := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-! ### Coordinate partial derivatives and Ornstein–Uhlenbeck semigroup -/

/-- Directional derivative of `f : (Fin m → ℝ) → ℝ` along standard basis vector `e_i`. -/
@[expose]
noncomputable def partDeriv {m : ℕ} (f : (Fin m → ℝ) → ℝ) (i : Fin m)
    (x : Fin m → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- Chain rule for `partDeriv` under composition with a differentiable scalar function. -/
theorem partDeriv_comp_hasDerivAt {m : ℕ} {φ : ℝ → ℝ} {f : (Fin m → ℝ) → ℝ} {c : ℝ}
    {x : Fin m → ℝ} (hφ : HasDerivAt φ c (f x)) (hf : DifferentiableAt ℝ f x) (i : Fin m) :
    partDeriv (fun y ↦ φ (f y)) i x = c * partDeriv f i x := by
  have hc : HasFDerivAt (fun y ↦ φ (f y)) (c • fderiv ℝ f x) x :=
    hφ.comp_hasFDerivAt x hf.hasFDerivAt
  dsimp only [partDeriv]
  rw [hc.fderiv]
  simp

private lemma pi_eq_sum_single {m : ℕ} (v : Fin m → ℝ) :
    v = ∑ i : Fin m, v i • Pi.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma fderiv_eq_sum_partDeriv {m : ℕ} {f : (Fin m → ℝ) → ℝ} (x v : Fin m → ℝ) :
    fderiv ℝ f x v = ∑ i : Fin m, v i * partDeriv f i x := by
  conv_lhs => rw [pi_eq_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, partDeriv]

/-- Derivative of the single-coordinate update map `s ↦ Function.update x i s`. -/
theorem hasDerivAt_update {m : ℕ} (x : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Function.update x i s) (Pi.single i (1 : ℝ)) t := by
  have hfn : (fun s : ℝ ↦ Function.update x i s) =
      fun s : ℝ ↦ Function.update x i 0 + s • (Pi.single i (1 : ℝ) : Fin m → ℝ) := by
    ext s j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  rw [hfn]
  have h1 : HasDerivAt (fun s : ℝ ↦ s • (Pi.single i (1 : ℝ) : Fin m → ℝ))
      ((1 : ℝ) • (Pi.single i (1 : ℝ) : Fin m → ℝ)) t :=
    (hasDerivAt_id' t).smul_const (Pi.single i (1 : ℝ) : Fin m → ℝ)
  simpa using h1.const_add (Function.update x i 0)

private lemma continuous_partDeriv {m : ℕ} {f : (Fin m → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (i : Fin m) : Continuous (partDeriv f i) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma abs_fderiv_le_of_partDeriv_le {m : ℕ} {f : (Fin m → ℝ) → ℝ} {M : ℝ}
    (hD : ∀ i x, |partDeriv f i x| ≤ M) (x v : Fin m → ℝ) :
    |fderiv ℝ f x v| ≤ (m : ℝ) * M * ‖v‖ := by
  rw [fderiv_eq_sum_partDeriv]
  calc
    |∑ i : Fin m, v i * partDeriv f i x|
        ≤ ∑ i : Fin m, |v i * partDeriv f i x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin m, |v i| * |partDeriv f i x| := by simp_rw [abs_mul]
    _ ≤ ∑ _i : Fin m, ‖v‖ * M := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hvi : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
        exact mul_le_mul hvi (hD i x) (abs_nonneg _) (norm_nonneg v)
    _ = (m : ℝ) * M * ‖v‖ := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

private lemma norm_rot_deriv_le {m : ℕ} (θ : ℝ) (x z : Fin m → ℝ) :
    ‖(-Real.sin θ) • x + Real.cos θ • z‖ ≤ ‖x‖ + ‖z‖ := by
  calc
    ‖(-Real.sin θ) • x + Real.cos θ • z‖
        ≤ ‖(-Real.sin θ) • x‖ + ‖Real.cos θ • z‖ := norm_add_le _ _
    _ = |Real.sin θ| * ‖x‖ + |Real.cos θ| * ‖z‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_neg, Real.norm_eq_abs]
    _ ≤ 1 * ‖x‖ + 1 * ‖z‖ := add_le_add
        (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (norm_nonneg x))
        (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (norm_nonneg z))
    _ = ‖x‖ + ‖z‖ := by ring

/-- Ornstein–Uhlenbeck semigroup along the rotation angle `θ`. -/
private noncomputable def ouSemigroup {m : ℕ} (f : (Fin m → ℝ) → ℝ) (θ : ℝ)
    (x : Fin m → ℝ) : ℝ :=
  ∫ z, f (Real.cos θ • x + Real.sin θ • z) ∂(stdPi m)

/-- Coordinate partial integral `ouPartDeriv f θ i x = ∫ z, ∂_i f (cos θ • x + sin θ • z) ∂γ`. -/
private noncomputable def ouPartDeriv {m : ℕ} (f : (Fin m → ℝ) → ℝ) (θ : ℝ) (i : Fin m)
    (x : Fin m → ℝ) : ℝ :=
  ∫ z, partDeriv f i (Real.cos θ • x + Real.sin θ • z) ∂(stdPi m)

/-- Derivative in `θ` of `ouSemigroup f θ x`. -/
private noncomputable def ouDerivTheta {m : ℕ} (f : (Fin m → ℝ) → ℝ) (θ : ℝ)
    (x : Fin m → ℝ) : ℝ :=
  ∫ z, fderiv ℝ f (Real.cos θ • x + Real.sin θ • z)
    ((-Real.sin θ) • x + Real.cos θ • z) ∂(stdPi m)

private lemma ouSemigroup_bounds {m : ℕ} {f : (Fin m → ℝ) → ℝ} {c C : ℝ}
    (hf : ContDiff ℝ 1 f) (hc : ∀ x, c ≤ f x) (hC : ∀ x, f x ≤ C) (θ : ℝ) (x : Fin m → ℝ) :
    c ≤ ouSemigroup f θ x ∧ ouSemigroup f θ x ≤ C := by
  have hf_cont : Continuous f := hf.continuous
  have hint : Integrable (fun z : Fin m → ℝ ↦ f (Real.cos θ • x + Real.sin θ • z)) (stdPi m) :=
    integrable_of_cont_const_bound (by fun_prop) (fun z ↦ abs_le_max_abs_of_bounds (hc _) (hC _))
  exact ⟨by calc c = ∫ _z : Fin m → ℝ, c ∂(stdPi m) := by simp
                 _ ≤ ouSemigroup f θ x :=
                   integral_mono_ae (integrable_const c) hint (ae_of_all _ fun z ↦ hc _),
         by calc ouSemigroup f θ x ≤ ∫ _z : Fin m → ℝ, C ∂(stdPi m) :=
                   integral_mono_ae hint (integrable_const C) (ae_of_all _ fun z ↦ hC _)
                 _ = C := by simp⟩

private lemma continuous_ouSemigroup {m : ℕ} {f : (Fin m → ℝ) → ℝ} {c C : ℝ}
    (hf : ContDiff ℝ 1 f) (hc : ∀ x, c ≤ f x) (hC : ∀ x, f x ≤ C) (θ : ℝ) :
    Continuous (ouSemigroup f θ) := by
  have hf_cont : Continuous f := hf.continuous
  refine continuous_of_dominated (bound := fun _ ↦ max |c| |C|)
    (fun x ↦ by fun_prop)
    (fun x ↦ ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs]; exact abs_le_max_abs_of_bounds (hc _) (hC _))
    (integrable_const _) (ae_of_all _ fun z ↦ by fun_prop)

private lemma continuous_ouPartDeriv {m : ℕ} {f : (Fin m → ℝ) → ℝ} {M : ℝ}
    (hf : ContDiff ℝ 1 f) (hD : ∀ i x, |partDeriv f i x| ≤ M) (θ : ℝ) (i : Fin m) :
    Continuous (ouPartDeriv f θ i) := by
  have hpd_cont : Continuous (partDeriv f i) := continuous_partDeriv hf i
  refine continuous_of_dominated (bound := fun _ ↦ M)
    (fun x ↦ by fun_prop)
    (fun x ↦ ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hD i _)
    (integrable_const _) (ae_of_all _ fun z ↦ by fun_prop)

private lemma abs_ouPartDeriv_le {m : ℕ} {f : (Fin m → ℝ) → ℝ} {M : ℝ}
    (hD : ∀ i x, |partDeriv f i x| ≤ M) (θ : ℝ) (i : Fin m) (x : Fin m → ℝ) :
    |ouPartDeriv f θ i x| ≤ M := by
  calc
    |ouPartDeriv f θ i x|
        ≤ ∫ z, |partDeriv f i (Real.cos θ • x + Real.sin θ • z)| ∂(stdPi m) :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _z : Fin m → ℝ, M ∂(stdPi m) :=
      integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const M)
        (ae_of_all _ fun z ↦ hD i _)
    _ = M := by simp

private lemma hasDerivAt_ouSemigroup_theta {m : ℕ} {f : (Fin m → ℝ) → ℝ} {c C M : ℝ}
    (hf : ContDiff ℝ 1 f) (hc : ∀ x, c ≤ f x) (hC : ∀ x, f x ≤ C) (hM : 0 ≤ M)
    (hD : ∀ i x, |partDeriv f i x| ≤ M) (x : Fin m → ℝ) (θ : ℝ) :
    HasDerivAt (fun t ↦ ouSemigroup f t x) (ouDerivTheta f θ x) θ := by
  have hf_cont : Continuous f := hf.continuous
  have hfd_cont : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hbound_int : Integrable (fun z : Fin m → ℝ ↦ (m : ℝ) * M * (‖x‖ + ‖z‖)) (stdPi m) :=
    ((integrable_const ‖x‖).add (integrable_norm_stdPi m)).const_mul ((m : ℝ) * M)
  have hF'_meas : AEStronglyMeasurable (fun z : Fin m → ℝ ↦
      fderiv ℝ f (Real.cos θ • x + Real.sin θ • z) ((-Real.sin θ) • x + Real.cos θ • z))
      (stdPi m) :=
    (hfd_cont.comp (by fun_prop)).clm_apply (by fun_prop) |>.aestronglyMeasurable
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := stdPi m)
    (F := fun t z ↦ f (Real.cos t • x + Real.sin t • z))
    (F' := fun t z ↦ fderiv ℝ f (Real.cos t • x + Real.sin t • z)
      ((-Real.sin t) • x + Real.cos t • z))
    (bound := fun z ↦ (m : ℝ) * M * (‖x‖ + ‖z‖))
    (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun t ↦ by fun_prop)
    (integrable_of_cont_const_bound (by fun_prop)
      (fun z ↦ abs_le_max_abs_of_bounds (hc _) (hC _)))
    hF'_meas
    (ae_of_all _ fun z t _ ↦ by
      rw [Real.norm_eq_abs]
      exact le_trans (abs_fderiv_le_of_partDeriv_le hD _ _)
        (mul_le_mul_of_nonneg_left (norm_rot_deriv_le t x z) (by positivity)))
    hbound_int
    (ae_of_all _ fun z t _ ↦ by
      have hsum : HasDerivAt (fun s ↦ Real.cos s • x + Real.sin s • z)
          ((-Real.sin t) • x + Real.cos t • z) t :=
        ((Real.hasDerivAt_cos t).smul_const x).add ((Real.hasDerivAt_sin t).smul_const z)
      exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hsum)
  exact hmain.2

private lemma abs_ouDerivTheta_le {m : ℕ} {f : (Fin m → ℝ) → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hD : ∀ i x, |partDeriv f i x| ≤ M) (θ : ℝ) (x : Fin m → ℝ) :
    |ouDerivTheta f θ x| ≤ (m : ℝ) * M * (‖x‖ + ∫ z, ‖z‖ ∂(stdPi m)) := by
  have hint_b : Integrable (fun z : Fin m → ℝ ↦ (m : ℝ) * M * (‖x‖ + ‖z‖)) (stdPi m) :=
    ((integrable_const ‖x‖).add (integrable_norm_stdPi m)).const_mul ((m : ℝ) * M)
  calc
    |ouDerivTheta f θ x|
        ≤ ∫ z, |fderiv ℝ f (Real.cos θ • x + Real.sin θ • z)
          ((-Real.sin θ) • x + Real.cos θ • z)| ∂(stdPi m) :=
      abs_integral_le_integral_abs
    _ ≤ ∫ z, (m : ℝ) * M * (‖x‖ + ‖z‖) ∂(stdPi m) :=
      integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) hint_b
        (ae_of_all _ fun z ↦ le_trans (abs_fderiv_le_of_partDeriv_le hD _ _)
          (mul_le_mul_of_nonneg_left (norm_rot_deriv_le θ x z) (by positivity)))
    _ = (m : ℝ) * M * (‖x‖ + ∫ z, ‖z‖ ∂(stdPi m)) := by
      rw [integral_const_mul, integral_add (integrable_const _) (integrable_norm_stdPi m)]
      simp

private lemma hasDerivAt_ouSemigroup_update {m : ℕ} {f : (Fin m → ℝ) → ℝ} {c C M : ℝ}
    (hf : ContDiff ℝ 1 f) (hc : ∀ x, c ≤ f x) (hC : ∀ x, f x ≤ C)
    (hD : ∀ i x, |partDeriv f i x| ≤ M) (θ : ℝ) (x : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ouSemigroup f θ (Function.update x i s))
      (Real.cos θ * ouPartDeriv f θ i (Function.update x i t)) t := by
  have hf_cont : Continuous f := hf.continuous
  have hpd_cont : Continuous (partDeriv f i) := continuous_partDeriv hf i
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := stdPi m) (x₀ := t)
    (F := fun s z ↦ f (Real.cos θ • Function.update x i s + Real.sin θ • z))
    (F' := fun s z ↦
      Real.cos θ * partDeriv f i (Real.cos θ • Function.update x i s + Real.sin θ • z))
    (bound := fun _ ↦ M)
    (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun s ↦ by fun_prop)
    (integrable_of_cont_const_bound (by fun_prop)
      (fun z ↦ abs_le_max_abs_of_bounds (hc _) (hC _)))
    (by fun_prop)
    (ae_of_all _ fun z s _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      calc
        |Real.cos θ| * |partDeriv f i (Real.cos θ • Function.update x i s + Real.sin θ • z)|
            ≤ 1 * M := mul_le_mul (Real.abs_cos_le_one θ) (hD i _) (abs_nonneg _) zero_le_one
        _ = M := one_mul M)
    (integrable_const M)
    (ae_of_all _ fun z s _ ↦ by
      have harg : HasDerivAt (fun u : ℝ ↦ Real.cos θ • Function.update x i u + Real.sin θ • z)
          (Real.cos θ • Pi.single i (1 : ℝ)) s :=
        ((hasDerivAt_update x i s).const_smul (Real.cos θ)).add_const (Real.sin θ • z)
      have hcomp := (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s harg
      simpa only [Function.comp_def, map_smul, smul_eq_mul, partDeriv] using hcomp)
  dsimp only [ouPartDeriv]
  rw [← integral_const_mul]
  exact hmain.2

/-! ### Exact Gaussian logarithmic Sobolev inequality on `stdPi m` -/

/-- Weighted Cauchy–Schwarz inequality for bounded continuous functions against a strictly
positive bounded weight `f`. -/
private lemma sq_integral_le_integral_div_mul_integral {m : ℕ}
    {a f : (Fin m → ℝ) → ℝ} {c C M : ℝ}
    (hc0 : 0 < c) (hc : ∀ x, c ≤ f x) (hC : ∀ x, f x ≤ C)
    (ha_cont : Continuous a) (hf_cont : Continuous f) (ha_bdd : ∀ x, |a x| ≤ M) :
    (∫ z, a z ∂(stdPi m)) ^ 2 ≤
      (∫ z, (a z) ^ 2 / f z ∂(stdPi m)) * (∫ z, f z ∂(stdPi m)) := by
  have hf_pos : ∀ z, 0 < f z := fun z ↦ lt_of_lt_of_le hc0 (hc z)
  have hint_a : Integrable a (stdPi m) := integrable_of_cont_const_bound ha_cont ha_bdd
  have hint_f : Integrable f (stdPi m) :=
    integrable_of_cont_const_bound hf_cont (fun z ↦ abs_le_max_abs_of_bounds (hc z) (hC z))
  have hint_q : Integrable (fun z ↦ (a z) ^ 2 / f z) (stdPi m) :=
    integrable_of_cont_const_bound
      ((ha_cont.pow 2).div hf_cont fun z ↦ (hf_pos z).ne')
      (fun z ↦ by
        rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (hf_pos z).le)]
        have hsq : (a z) ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (a z), ha_bdd z]) (ha_bdd z)
        exact div_le_div₀ (sq_nonneg M) hsq hc0 (hc z))
  set S := ∫ z, a z ∂(stdPi m)
  set I := ∫ z, (a z) ^ 2 / f z ∂(stdPi m)
  set J := ∫ z, f z ∂(stdPi m)
  have hJ_pos : 0 < J := lt_of_lt_of_le hc0 (by
    calc c = ∫ _z : Fin m → ℝ, c ∂(stdPi m) := by simp
         _ ≤ J := integral_mono_ae (integrable_const c) hint_f (ae_of_all _ hc))
  set lam := S / J
  have hquad_nonneg : 0 ≤ ∫ z, ((a z) ^ 2 / f z - 2 * lam * a z + lam ^ 2 * f z) ∂(stdPi m) := by
    refine integral_nonneg fun z ↦ ?_
    have hid : (a z) ^ 2 / f z - 2 * lam * a z + lam ^ 2 * f z =
        (a z - lam * f z) ^ 2 / f z := by
      field_simp [(hf_pos z).ne']; ring
    rw [hid]
    exact div_nonneg (sq_nonneg _) (hf_pos z).le
  have h1 : Integrable (fun z ↦ (a z) ^ 2 / f z - 2 * lam * a z) (stdPi m) :=
    hint_q.sub (hint_a.const_mul (2 * lam))
  have hquad_eq : ∫ z, ((a z) ^ 2 / f z - 2 * lam * a z + lam ^ 2 * f z) ∂(stdPi m) =
      I - 2 * lam * S + lam ^ 2 * J := by
    rw [integral_add h1 (hint_f.const_mul (lam ^ 2)),
      integral_sub hint_q (hint_a.const_mul (2 * lam)),
      integral_const_mul, integral_const_mul]
  rw [hquad_eq] at hquad_nonneg
  have hsub : I - 2 * lam * S + lam ^ 2 * J = I - S ^ 2 / J := by
    dsimp only [lam]; field_simp [hJ_pos.ne']; ring
  rw [hsub] at hquad_nonneg
  exact (div_le_iff₀ hJ_pos).mp (by linarith)

/-- Rotation-angle entropy functional `φ(θ) = ∫ Q_θ f · log (Q_θ f) ∂γ`. -/
private noncomputable def ouEntropy {m : ℕ} (f : (Fin m → ℝ) → ℝ) (θ : ℝ) : ℝ :=
  ∫ x, ouSemigroup f θ x * Real.log (ouSemigroup f θ x) ∂(stdPi m)

/-- Step 1 of `hasDerivAt_ouEntropy`: differentiate `ouEntropy f` under the integral sign. -/
private lemma hasDerivAt_ouEntropy_raw {m : ℕ} {f : (Fin m → ℝ) → ℝ} {c C M : ℝ}
    (hf : ContDiff ℝ 1 f) (hc0 : 0 < c) (hc : ∀ x, c ≤ f x) (hC : ∀ x, f x ≤ C) (hM : 0 ≤ M)
    (hD : ∀ i x, |partDeriv f i x| ≤ M) (θ : ℝ) :
    HasDerivAt (ouEntropy f)
      (∫ x, (Real.log (ouSemigroup f θ x) + 1) * ouDerivTheta f θ x ∂(stdPi m)) θ := by
  have hfd_cont : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  set B_log := max |Real.log c| |Real.log C|
  have hB_log_nn : 0 ≤ B_log := le_trans (abs_nonneg _) (le_max_left _ _)
  have hQ_pos : ∀ t x, 0 < ouSemigroup f t x := fun t x ↦
    lt_of_lt_of_le hc0 (ouSemigroup_bounds hf hc hC t x).1
  have hlog_bdd : ∀ t x, |Real.log (ouSemigroup f t x)| ≤ B_log := fun t x ↦ by
    have hb := ouSemigroup_bounds hf hc hC t x
    exact abs_le_max_abs_of_bounds (Real.log_le_log hc0 hb.1)
      (Real.log_le_log (lt_of_lt_of_le hc0 hb.1) hb.2)
  set C_z := ∫ z : Fin m → ℝ, ‖z‖ ∂(stdPi m)
  have hCz_nn : 0 ≤ C_z := integral_nonneg fun _ ↦ norm_nonneg _
  have hbound_int : Integrable (fun x : Fin m → ℝ ↦
      (B_log + 1) * ((m : ℝ) * M * (‖x‖ + C_z))) (stdPi m) :=
    (((integrable_norm_stdPi m).add (integrable_const C_z)).const_mul ((m : ℝ) * M)).const_mul
      (B_log + 1)
  have hQ'_meas : AEStronglyMeasurable (ouDerivTheta f θ) (stdPi m) := by
    have hprod_cont : Continuous (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
        fderiv ℝ f (Real.cos θ • p.1 + Real.sin θ • p.2)
          ((-Real.sin θ) • p.1 + Real.cos θ • p.2)) :=
      (hfd_cont.comp (by fun_prop)).clm_apply (by fun_prop)
    exact hprod_cont.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := stdPi m)
    (F := fun t x ↦ ouSemigroup f t x * Real.log (ouSemigroup f t x))
    (F' := fun t x ↦ (Real.log (ouSemigroup f t x) + 1) * ouDerivTheta f t x)
    (bound := fun x ↦ (B_log + 1) * ((m : ℝ) * M * (‖x‖ + C_z)))
    (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun t ↦
      ((continuous_ouSemigroup hf hc hC t).mul
        ((continuous_ouSemigroup hf hc hC t).log fun x ↦ (hQ_pos t x).ne')).aestronglyMeasurable)
    (integrable_of_cont_const_bound
      ((continuous_ouSemigroup hf hc hC θ).mul
        ((continuous_ouSemigroup hf hc hC θ).log fun x ↦ (hQ_pos θ x).ne'))
      (fun x ↦ by
        rw [abs_mul]
        exact mul_le_mul (abs_le_max_abs_of_bounds (ouSemigroup_bounds hf hc hC θ x).1
            (ouSemigroup_bounds hf hc hC θ x).2)
          (hlog_bdd θ x) (abs_nonneg _) (le_trans (abs_nonneg _) (le_max_left _ _))))
    ((((continuous_ouSemigroup hf hc hC θ).log fun x ↦ (hQ_pos θ x).ne').add
      continuous_const).aestronglyMeasurable.mul hQ'_meas)
    (ae_of_all _ fun x t _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |Real.log (ouSemigroup f t x) + 1| ≤ B_log + 1 :=
        le_trans (abs_add_le _ _) (by rw [abs_one]; linarith [hlog_bdd t x])
      exact mul_le_mul h1 (abs_ouDerivTheta_le hM hD t x) (abs_nonneg _) (by positivity))
    hbound_int
    (ae_of_all _ fun x t _ ↦ by
      have hQ_d := hasDerivAt_ouSemigroup_theta hf hc hC hM hD x t
      have hmul := hQ_d.mul (hQ_d.log (hQ_pos t x).ne')
      convert hmul using 1
      have hne := (hQ_pos t x).ne'
      field_simp [hne])
  exact hmain.2

/-- Step 2 of `hasDerivAt_ouEntropy`: coordinatewise 1D Gaussian integration by parts on `w i`. -/
private lemma ouEntropy_ibp_coord {m : ℕ} {f : (Fin m → ℝ) → ℝ} {c C M : ℝ}
    (hf : ContDiff ℝ 1 f) (hc0 : 0 < c) (hc : ∀ x, c ≤ f x) (hC : ∀ x, f x ≤ C) (hM : 0 ≤ M)
    (hD : ∀ i x, |partDeriv f i x| ≤ M) (θ : ℝ) (i : Fin m) (y : Fin m → ℝ) :
    (∫ w, w i * (Real.log (ouSemigroup f θ (Real.cos θ • y - Real.sin θ • w)) + 1) ∂(stdPi m)) =
      -(Real.sin θ * Real.cos θ) *
        ∫ w, ouPartDeriv f θ i (Real.cos θ • y - Real.sin θ • w) /
          ouSemigroup f θ (Real.cos θ • y - Real.sin θ • w) ∂(stdPi m) := by
  set B_log := max |Real.log c| |Real.log C|
  have hB_log_nn : 0 ≤ B_log := le_trans (abs_nonneg _) (le_max_left _ _)
  have hQ_pos : ∀ x, 0 < ouSemigroup f θ x := fun x ↦
    lt_of_lt_of_le hc0 (ouSemigroup_bounds hf hc hC θ x).1
  have hQ_cont : Continuous (ouSemigroup f θ) := continuous_ouSemigroup hf hc hC θ
  have hP_cont : Continuous (ouPartDeriv f θ i) := continuous_ouPartDeriv hf hD θ i
  let G : (Fin m → ℝ) → ℝ := fun x ↦ Real.log (ouSemigroup f θ x) + 1
  have hG_cont : Continuous G := (hQ_cont.log fun x ↦ (hQ_pos x).ne').add continuous_const
  have hG_bdd : ∀ x, |G x| ≤ B_log + 1 := fun x ↦ by
    have hb := ouSemigroup_bounds hf hc hC θ x
    have hl := abs_le_max_abs_of_bounds (Real.log_le_log hc0 hb.1)
      (Real.log_le_log (lt_of_lt_of_le hc0 hb.1) hb.2)
    exact le_trans (abs_add_le _ _) (by rw [abs_one]; linarith)
  have hint_w : Integrable (fun w : Fin m → ℝ ↦ w i * G (Real.cos θ • y - Real.sin θ • w))
      (stdPi m) := by
    refine ((integrable_norm_stdPi m).const_mul (B_log + 1)).mono' (by fun_prop)
      (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hwi : |w i| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm w i
    calc
      |w i| * |G _| ≤ ‖w‖ * (B_log + 1) := mul_le_mul hwi (hG_bdd _) (abs_nonneg _) (norm_nonneg w)
      _ = (B_log + 1) * ‖w‖ := mul_comm _ _
  have hint_rhs : Integrable (fun w : Fin m → ℝ ↦
      ouPartDeriv f θ i (Real.cos θ • y - Real.sin θ • w) /
        ouSemigroup f θ (Real.cos θ • y - Real.sin θ • w)) (stdPi m) :=
    integrable_of_cont_const_bound
      ((hP_cont.comp (by fun_prop)).div (hQ_cont.comp (by fun_prop)) fun w ↦ (hQ_pos _).ne')
      (fun w ↦ by
        rw [abs_div, abs_of_pos (hQ_pos _)]
        exact div_le_div₀ hM (abs_ouPartDeriv_le hD θ i _) hc0
          (ouSemigroup_bounds hf hc hC θ _).1)
  change (∫ w, w i * G (Real.cos θ • y - Real.sin θ • w) ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) =
    -(Real.sin θ * Real.cos θ) *
      ∫ w, ouPartDeriv f θ i (Real.cos θ • y - Real.sin θ • w) /
        ouSemigroup f θ (Real.cos θ • y - Real.sin θ • w) ∂(Measure.pi fun _ ↦ gaussianReal 0 1)
  rw [← TauCeti.integral_integral_update_pi (fun _ : Fin m ↦ gaussianReal 0 1) i hint_w,
    ← TauCeti.integral_integral_update_pi (fun _ : Fin m ↦ gaussianReal 0 1) i hint_rhs,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  let h1d : ℝ → ℝ := fun v ↦ G (Real.cos θ • y - Real.sin θ • Function.update w i v)
  have hupd_eq : ∀ v : ℝ,
      Real.cos θ • y - Real.sin θ • Function.update w i v =
        Function.update (Real.cos θ • y - Real.sin θ • w) i
          (Real.cos θ * y i - Real.sin θ * v) := fun v ↦ by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have hh1d_deriv : ∀ v : ℝ, HasDerivAt h1d
      (-(Real.sin θ * Real.cos θ) *
        (ouPartDeriv f θ i (Real.cos θ • y - Real.sin θ • Function.update w i v) /
          ouSemigroup f θ (Real.cos θ • y - Real.sin θ • Function.update w i v))) v := by
    intro v
    have hlin : HasDerivAt (fun u : ℝ ↦ Real.cos θ * y i - Real.sin θ * u) (-Real.sin θ) v := by
      convert (hasDerivAt_const v (Real.cos θ * y i)).sub
        ((hasDerivAt_id' v).const_mul (Real.sin θ)) using 1
      ring
    have hQ_d := hasDerivAt_ouSemigroup_update hf hc hC hD θ
      (Real.cos θ • y - Real.sin θ • w) i (Real.cos θ * y i - Real.sin θ * v)
    have hQ_comp : HasDerivAt
        (fun u ↦ ouSemigroup f θ (Real.cos θ • y - Real.sin θ • Function.update w i u))
        ((Real.cos θ * ouPartDeriv f θ i (Real.cos θ • y - Real.sin θ • Function.update w i v)) *
          (-Real.sin θ)) v := by
      have hc' := hQ_d.comp v hlin
      have hfun : (fun u ↦ ouSemigroup f θ (Real.cos θ • y - Real.sin θ • Function.update w i u)) =
          (fun u ↦ ouSemigroup f θ (Function.update (Real.cos θ • y - Real.sin θ • w) i
            (Real.cos θ * y i - Real.sin θ * u))) := by ext u; rw [hupd_eq u]
      rw [hfun, hupd_eq v]
      exact hc'
    convert (hQ_comp.log (hQ_pos _).ne').add_const (1 : ℝ) using 1
    ring
  have hderiv_eq : deriv h1d = fun v ↦ -(Real.sin θ * Real.cos θ) *
      (ouPartDeriv f θ i (Real.cos θ • y - Real.sin θ • Function.update w i v) /
        ouSemigroup f θ (Real.cos θ • y - Real.sin θ • Function.update w i v)) :=
    funext fun v ↦ (hh1d_deriv v).deriv
  have hcont_upd : Continuous fun v : ℝ ↦
      Real.cos θ • y - Real.sin θ • Function.update w i v := by
    have heq : (fun v : ℝ ↦ Real.cos θ • y - Real.sin θ • Function.update w i v) =
        fun v ↦ Function.update (Real.cos θ • y - Real.sin θ • w) i
          (Real.cos θ * y i - Real.sin θ * v) := funext hupd_eq
    rw [heq]
    exact continuous_const.update i (by fun_prop)
  have h1d_ibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal h1d
    (fun v ↦ (hh1d_deriv v).differentiableAt)
    (by
      refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul (B_log + 1)).mono'
        (continuous_id.mul (hG_cont.comp hcont_upd)).aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |v| * |h1d v| ≤ |v| * (B_log + 1) := mul_le_mul_of_nonneg_left (hG_bdd _) (abs_nonneg v)
           _ = (B_log + 1) * |v| := mul_comm _ _)
    (by
      rw [hderiv_eq]
      refine integrable_of_cont_const_bound (K := M / c)
        (continuous_const.mul ((hP_cont.comp hcont_upd).div (hQ_cont.comp hcont_upd)
          fun v ↦ (hQ_pos _).ne'))
        (fun v ↦ by
          set z := Real.cos θ • y - Real.sin θ • Function.update w i v
          rw [abs_mul, abs_neg, abs_mul, abs_div, abs_of_pos (hQ_pos z)]
          have hsc : |Real.sin θ| * |Real.cos θ| ≤ 1 := by
            calc |Real.sin θ| * |Real.cos θ| ≤ 1 * 1 :=
                  mul_le_mul (Real.abs_sin_le_one θ) (Real.abs_cos_le_one θ)
                    (abs_nonneg _) zero_le_one
                 _ = 1 := one_mul 1
          have hq : |ouPartDeriv f θ i z| / ouSemigroup f θ z ≤ M / c :=
            div_le_div₀ hM (abs_ouPartDeriv_le hD θ i z) hc0 (ouSemigroup_bounds hf hc hC θ z).1
          calc |Real.sin θ| * |Real.cos θ| * (|ouPartDeriv f θ i z| / ouSemigroup f θ z)
                ≤ 1 * (M / c) := mul_le_mul hsc hq (div_nonneg (abs_nonneg _) (hQ_pos z).le)
                  zero_le_one
               _ = M / c := one_mul _))
  have hsimp_lhs : (∫ v, Function.update w i v i *
      G (Real.cos θ • y - Real.sin θ • Function.update w i v) ∂gaussianReal 0 1) =
      ∫ v, v * h1d v ∂gaussianReal 0 1 :=
    integral_congr_ae (ae_of_all _ fun v ↦ by simp [h1d])
  dsimp only
  rw [hsimp_lhs, h1d_ibp, hderiv_eq, integral_const_mul]

/-- Exact derivative formula for `ouEntropy f θ` via rotation invariance and Gaussian IBP. -/
private lemma hasDerivAt_ouEntropy {m : ℕ} {f : (Fin m → ℝ) → ℝ} {c C M : ℝ}
    (hf : ContDiff ℝ 1 f) (hc0 : 0 < c) (hc : ∀ x, c ≤ f x) (hC : ∀ x, f x ≤ C) (hM : 0 ≤ M)
    (hD : ∀ i x, |partDeriv f i x| ≤ M) (θ : ℝ) :
    HasDerivAt (ouEntropy f)
      (-(Real.sin θ * Real.cos θ) *
        ∫ x, (∑ i : Fin m, (ouPartDeriv f θ i x) ^ 2) / ouSemigroup f θ x ∂(stdPi m)) θ := by
  have hderiv1 := hasDerivAt_ouEntropy_raw hf hc0 hc hC hM hD θ
  suffices hEq :
      (∫ x, (Real.log (ouSemigroup f θ x) + 1) * ouDerivTheta f θ x ∂(stdPi m)) =
        -(Real.sin θ * Real.cos θ) *
          ∫ x, (∑ i : Fin m, (ouPartDeriv f θ i x) ^ 2) / ouSemigroup f θ x ∂(stdPi m) by
    rwa [hEq] at hderiv1
  have hfd_cont : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hQ_cont : Continuous (ouSemigroup f θ) := continuous_ouSemigroup hf hc hC θ
  have hP_cont : ∀ i, Continuous (ouPartDeriv f θ i) := fun i ↦ continuous_ouPartDeriv hf hD θ i
  have hpd_cont : ∀ i, Continuous (partDeriv f i) := fun i ↦ continuous_partDeriv hf i
  have hQ_pos : ∀ x, 0 < ouSemigroup f θ x := fun x ↦
    lt_of_lt_of_le hc0 (ouSemigroup_bounds hf hc hC θ x).1
  set B_log := max |Real.log c| |Real.log C|
  have hB_log_nn : 0 ≤ B_log := le_trans (abs_nonneg _) (le_max_left _ _)
  let G : (Fin m → ℝ) → ℝ := fun x ↦ Real.log (ouSemigroup f θ x) + 1
  have hG_cont : Continuous G := (hQ_cont.log fun x ↦ (hQ_pos x).ne').add continuous_const
  have hG_bdd : ∀ x, |G x| ≤ B_log + 1 := fun x ↦ by
    have hb := ouSemigroup_bounds hf hc hC θ x
    have hl := abs_le_max_abs_of_bounds (Real.log_le_log hc0 hb.1)
      (Real.log_le_log (lt_of_lt_of_le hc0 hb.1) hb.2)
    exact le_trans (abs_add_le _ _) (by rw [abs_one]; linarith)
  have hcs : Real.sin θ * Real.sin θ + Real.cos θ * Real.cos θ = 1 := by
    simpa [sq] using Real.sin_sq_add_cos_sq θ
  let F1 : (Fin m → ℝ) × (Fin m → ℝ) → ℝ := fun p ↦
    G p.1 * fderiv ℝ f (Real.cos θ • p.1 + Real.sin θ • p.2)
      ((-Real.sin θ) • p.1 + Real.cos θ • p.2)
  have hF1_cont : Continuous F1 :=
    (hG_cont.comp continuous_fst).mul ((hfd_cont.comp (by fun_prop)).clm_apply (by fun_prop))
  have hF1_int : Integrable F1 ((stdPi m).prod (stdPi m)) := by
    refine ((integrable_norm_add_prod_stdPi m).const_mul ((B_log + 1) * ((m : ℝ) * M))).mono'
      hF1_cont.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h2 : |fderiv ℝ f (Real.cos θ • p.1 + Real.sin θ • p.2)
        ((-Real.sin θ) • p.1 + Real.cos θ • p.2)| ≤ (m : ℝ) * M * (‖p.1‖ + ‖p.2‖) :=
      le_trans (abs_fderiv_le_of_partDeriv_le hD _ _)
        (mul_le_mul_of_nonneg_left (norm_rot_deriv_le θ p.1 p.2) (by positivity))
    calc |G p.1| * |fderiv ℝ f _ _| ≤ (B_log + 1) * ((m : ℝ) * M * (‖p.1‖ + ‖p.2‖)) :=
          mul_le_mul (hG_bdd p.1) h2 (abs_nonneg _) (by positivity)
         _ = (B_log + 1) * ((m : ℝ) * M) * (‖p.1‖ + ‖p.2‖) := by ring
  have hLHS_prod : (∫ x, G x * ouDerivTheta f θ x ∂(stdPi m)) =
      ∫ p, F1 p ∂((stdPi m).prod (stdPi m)) := by
    rw [integral_prod _ hF1_int]
    exact integral_congr_ae (ae_of_all _ fun x ↦ (integral_const_mul _ _).symm)
  have hrot1 : ∫ p, F1 p ∂((stdPi m).prod (stdPi m)) =
      ∫ p, G (Real.cos θ • p.1 - Real.sin θ • p.2) * fderiv ℝ f p.1 p.2
        ∂((stdPi m).prod (stdPi m)) := by
    conv_lhs => rw [← stdPi_map_rotation m (-θ)]
    rw [integral_map (by fun_prop) hF1_cont.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only [F1]
    rw [ContinuousLinearMap.rotation_apply, Real.cos_neg, Real.sin_neg, neg_neg, neg_smul]
    have h1 : Real.cos θ • (Real.cos θ • p.1 + -(Real.sin θ • p.2)) +
        Real.sin θ • (Real.sin θ • p.1 + Real.cos θ • p.2) = p.1 := by
      ext j; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      linear_combination p.1 j * hcs
    have h2 : (-Real.sin θ) • (Real.cos θ • p.1 + -(Real.sin θ • p.2)) +
        Real.cos θ • (Real.sin θ • p.1 + Real.cos θ • p.2) = p.2 := by
      ext j; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      linear_combination p.2 j * hcs
    rw [h1, h2, ← sub_eq_add_neg]
  have hterm1_int : ∀ i : Fin m, Integrable (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
      partDeriv f i p.1 * (p.2 i * G (Real.cos θ • p.1 - Real.sin θ • p.2)))
      ((stdPi m).prod (stdPi m)) := fun i ↦ by
    refine (((integrable_norm_stdPi m).comp_snd (stdPi m)).const_mul (M * (B_log + 1))).mono'
      (by fun_prop) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hp2i : |p.2 i| ≤ ‖p.2‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm p.2 i
    calc |partDeriv f i p.1| * (|p.2 i| * |G _|) ≤ M * (‖p.2‖ * (B_log + 1)) :=
          mul_le_mul (hD i p.1) (mul_le_mul hp2i (hG_bdd _) (abs_nonneg _) (norm_nonneg _))
            (by positivity) hM
         _ = M * (B_log + 1) * ‖p.2‖ := by ring
  have hF2_term_int : ∀ i : Fin m, Integrable (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
      partDeriv f i p.1 * (ouPartDeriv f θ i (Real.cos θ • p.1 - Real.sin θ • p.2) /
        ouSemigroup f θ (Real.cos θ • p.1 - Real.sin θ • p.2)))
      ((stdPi m).prod (stdPi m)) := fun i ↦
    integrable_of_cont_const_bound
      (((hpd_cont i).comp continuous_fst).mul
        (((hP_cont i).comp (by fun_prop)).div (hQ_cont.comp (by fun_prop)) fun p ↦ (hQ_pos _).ne'))
      (fun p ↦ by
        rw [abs_mul, abs_div, abs_of_pos (hQ_pos _)]
        exact mul_le_mul (hD i p.1)
          (div_le_div₀ hM (abs_ouPartDeriv_le hD θ i _) hc0 (ouSemigroup_bounds hf hc hC θ _).1)
          (div_nonneg (abs_nonneg _) (hQ_pos _).le) hM)
  let F2 : (Fin m → ℝ) × (Fin m → ℝ) → ℝ := fun p ↦
    ∑ i : Fin m, partDeriv f i p.1 *
      (ouPartDeriv f θ i (Real.cos θ • p.1 - Real.sin θ • p.2) /
        ouSemigroup f θ (Real.cos θ • p.1 - Real.sin θ • p.2))
  have hF2_cont : Continuous F2 :=
    continuous_sum_univ fun i ↦ ((hpd_cont i).comp continuous_fst).mul
      (((hP_cont i).comp (by fun_prop)).div (hQ_cont.comp (by fun_prop)) fun p ↦ (hQ_pos _).ne')
  have hstep_ibp :
      (∫ p, G (Real.cos θ • p.1 - Real.sin θ • p.2) * fderiv ℝ f p.1 p.2
        ∂((stdPi m).prod (stdPi m))) =
        -(Real.sin θ * Real.cos θ) * ∫ p, F2 p ∂((stdPi m).prod (stdPi m)) := by
    have heq_sum : (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
        G (Real.cos θ • p.1 - Real.sin θ • p.2) * fderiv ℝ f p.1 p.2) =
        fun p ↦ ∑ i : Fin m,
          partDeriv f i p.1 * (p.2 i * G (Real.cos θ • p.1 - Real.sin θ • p.2)) := by
      ext p; rw [fderiv_eq_sum_partDeriv, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq_sum, integral_finsetSum _ fun i _ ↦ hterm1_int i]
    have hpiece : ∀ i : Fin m,
        (∫ p, partDeriv f i p.1 * (p.2 i * G (Real.cos θ • p.1 - Real.sin θ • p.2))
          ∂((stdPi m).prod (stdPi m))) =
          -(Real.sin θ * Real.cos θ) * ∫ p, partDeriv f i p.1 *
            (ouPartDeriv f θ i (Real.cos θ • p.1 - Real.sin θ • p.2) /
              ouSemigroup f θ (Real.cos θ • p.1 - Real.sin θ • p.2))
            ∂((stdPi m).prod (stdPi m)) := fun i ↦ by
      rw [integral_prod _ (hterm1_int i), integral_prod _ (hF2_term_int i), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [integral_const_mul, ouEntropy_ibp_coord hf hc0 hc hC hM hD θ i y, integral_const_mul]
      ring
    simp_rw [hpiece, ← Finset.mul_sum, ← integral_finsetSum _ fun i _ ↦ hF2_term_int i]
    rfl
  have hrot2 : ∫ p, F2 p ∂((stdPi m).prod (stdPi m)) =
      ∫ x, (∑ i : Fin m, (ouPartDeriv f θ i x) ^ 2) / ouSemigroup f θ x ∂(stdPi m) := by
    conv_lhs => rw [← stdPi_map_rotation m θ]
    rw [integral_map (by fun_prop) hF2_cont.aestronglyMeasurable]
    have hF2rot_int : ∀ i : Fin m, Integrable (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦
        partDeriv f i (Real.cos θ • q.1 + Real.sin θ • q.2) *
          (ouPartDeriv f θ i q.1 / ouSemigroup f θ q.1))
        ((stdPi m).prod (stdPi m)) := fun i ↦
      integrable_of_cont_const_bound
        (((hpd_cont i).comp (by fun_prop)).mul
          (((hP_cont i).comp continuous_fst).div (hQ_cont.comp continuous_fst)
            fun q ↦ (hQ_pos q.1).ne'))
        (fun q ↦ by
          rw [abs_mul, abs_div, abs_of_pos (hQ_pos q.1)]
          exact mul_le_mul (hD i _)
            (div_le_div₀ hM (abs_ouPartDeriv_le hD θ i _) hc0 (ouSemigroup_bounds hf hc hC θ _).1)
            (div_nonneg (abs_nonneg _) (hQ_pos q.1).le) hM)
    have hsimpl : (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦ F2 (ContinuousLinearMap.rotation θ q)) =
        fun q ↦ ∑ i : Fin m, partDeriv f i (Real.cos θ • q.1 + Real.sin θ • q.2) *
          (ouPartDeriv f θ i q.1 / ouSemigroup f θ q.1) := by
      ext q; dsimp only [F2]; rw [ContinuousLinearMap.rotation_apply]
      have hq1 : Real.cos θ • (Real.cos θ • q.1 + Real.sin θ • q.2) -
          Real.sin θ • ((-Real.sin θ) • q.1 + Real.cos θ • q.2) = q.1 := by
        ext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination q.1 j * hcs
      simp_rw [hq1]
    rw [hsimpl, integral_finsetSum _ fun i _ ↦ hF2rot_int i]
    have hpiece : ∀ i : Fin m,
        (∫ q, partDeriv f i (Real.cos θ • q.1 + Real.sin θ • q.2) *
          (ouPartDeriv f θ i q.1 / ouSemigroup f θ q.1) ∂((stdPi m).prod (stdPi m))) =
          ∫ x, (ouPartDeriv f θ i x) ^ 2 / ouSemigroup f θ x ∂(stdPi m) := fun i ↦ by
      rw [integral_prod _ (hF2rot_int i)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [integral_mul_const]; dsimp only [ouPartDeriv]; ring
    simp_rw [hpiece]
    have hq_int : ∀ i : Fin m, Integrable (fun x ↦ (ouPartDeriv f θ i x) ^ 2 / ouSemigroup f θ x)
        (stdPi m) := fun i ↦
      integrable_of_cont_const_bound
        (((hP_cont i).pow 2).div hQ_cont fun x ↦ (hQ_pos x).ne')
        (fun x ↦ by
          rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (hQ_pos x).le)]
          exact div_le_div₀ (sq_nonneg M) (sq_le_sq_of_abs_le (abs_ouPartDeriv_le hD θ i x))
            hc0 (ouSemigroup_bounds hf hc hC θ x).1)
    rw [← integral_finsetSum _ fun i _ ↦ hq_int i]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [Finset.sum_div])
  rw [hLHS_prod, hrot1, hstep_ibp, hrot2]

/-- **Gaussian logarithmic Sobolev inequality** for strictly positive smooth bounded functions
on `(Fin m → ℝ, stdPi m)`. -/
theorem gaussian_log_sobolev_of_bounded {m : ℕ} {f : (Fin m → ℝ) → ℝ} {c C M : ℝ}
    (hf : ContDiff ℝ 1 f) (hc0 : 0 < c) (hc : ∀ x, c ≤ f x) (hC : ∀ x, f x ≤ C) (hM : 0 ≤ M)
    (hD : ∀ i x, |partDeriv f i x| ≤ M) :
    (∫ x, f x * Real.log (f x) ∂(stdPi m)) -
        (∫ x, f x ∂(stdPi m)) * Real.log (∫ x, f x ∂(stdPi m)) ≤
      (1 / 2 : ℝ) * ∫ x, (∑ i : Fin m, (partDeriv f i x) ^ 2) / f x ∂(stdPi m) := by
  have hf_cont : Continuous f := hf.continuous
  have hpd_cont : ∀ i, Continuous (partDeriv f i) := fun i ↦ continuous_partDeriv hf i
  have hf_pos : ∀ x, 0 < f x := fun x ↦ lt_of_lt_of_le hc0 (hc x)
  set I := ∫ x, (∑ i : Fin m, (partDeriv f i x) ^ 2) / f x ∂(stdPi m)
  let H : (Fin m → ℝ) → ℝ := fun y ↦ (∑ i : Fin m, (partDeriv f i y) ^ 2) / f y
  have hH_cont : Continuous H :=
    (continuous_sum_univ fun i ↦ (hpd_cont i).pow 2).div hf_cont fun y ↦ (hf_pos y).ne'
  have hH_bdd : ∀ y, |H y| ≤ (m : ℝ) * M ^ 2 / c := fun y ↦ by
    rw [abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hf_pos y).le)]
    exact div_le_div₀ (by positivity) (sum_sq_le_card_mul_sq fun i ↦ hD i y) hc0 (hc y)
  have hfisher : ∀ θ : ℝ,
      (∫ x, (∑ i : Fin m, (ouPartDeriv f θ i x) ^ 2) / ouSemigroup f θ x ∂(stdPi m)) ≤ I := by
    intro θ
    have hQ_pos : ∀ x, 0 < ouSemigroup f θ x := fun x ↦
      lt_of_lt_of_le hc0 (ouSemigroup_bounds hf hc hC θ x).1
    have hLHS_int : Integrable (fun x ↦
        (∑ i : Fin m, (ouPartDeriv f θ i x) ^ 2) / ouSemigroup f θ x) (stdPi m) :=
      integrable_of_cont_const_bound
        ((continuous_sum_univ fun i ↦ (continuous_ouPartDeriv hf hD θ i).pow 2).div
          (continuous_ouSemigroup hf hc hC θ) fun x ↦ (hQ_pos x).ne')
        (fun x ↦ by
          rw [abs_of_nonneg (div_nonneg
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hQ_pos x).le)]
          exact div_le_div₀ (by positivity)
            (sum_sq_le_card_mul_sq fun i ↦ abs_ouPartDeriv_le hD θ i x) hc0
            (ouSemigroup_bounds hf hc hC θ x).1)
    have hH_prod_int : Integrable (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
        H (Real.cos θ • p.1 + Real.sin θ • p.2)) ((stdPi m).prod (stdPi m)) :=
      integrable_of_cont_const_bound (hH_cont.comp (by fun_prop)) (fun p ↦ hH_bdd _)
    have hpt : ∀ x,
        (∑ i : Fin m, (ouPartDeriv f θ i x) ^ 2) / ouSemigroup f θ x ≤
          ∫ z, H (Real.cos θ • x + Real.sin θ • z) ∂(stdPi m) := by
      intro x
      have hint_i : ∀ i : Fin m, Integrable (fun z ↦
          (partDeriv f i (Real.cos θ • x + Real.sin θ • z)) ^ 2 /
            f (Real.cos θ • x + Real.sin θ • z)) (stdPi m) := fun i ↦
        integrable_of_cont_const_bound
          ((((hpd_cont i).comp (by fun_prop)).pow 2).div
            (hf_cont.comp (by fun_prop)) fun z ↦ (hf_pos _).ne')
          (fun z ↦ by
            rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (hf_pos _).le)]
            exact div_le_div₀ (sq_nonneg M) (sq_le_sq_of_abs_le (hD i _)) hc0 (hc _))
      rw [Finset.sum_div]
      calc
        ∑ i : Fin m, (ouPartDeriv f θ i x) ^ 2 / ouSemigroup f θ x
            ≤ ∑ i : Fin m, ∫ z, (partDeriv f i (Real.cos θ • x + Real.sin θ • z)) ^ 2 /
                f (Real.cos θ • x + Real.sin θ • z) ∂(stdPi m) :=
          Finset.sum_le_sum fun i _ ↦ (div_le_iff₀ (hQ_pos x)).mpr <|
            sq_integral_le_integral_div_mul_integral hc0 (fun z ↦ hc _) (fun z ↦ hC _)
              ((hpd_cont i).comp (by fun_prop)) (hf_cont.comp (by fun_prop)) (fun z ↦ hD i _)
        _ = ∫ z, H (Real.cos θ • x + Real.sin θ • z) ∂(stdPi m) := by
          rw [← integral_finsetSum _ fun i _ ↦ hint_i i]
          exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [H]; rw [Finset.sum_div])
    calc
      (∫ x, (∑ i : Fin m, (ouPartDeriv f θ i x) ^ 2) / ouSemigroup f θ x ∂(stdPi m))
          ≤ ∫ x, ∫ z, H (Real.cos θ • x + Real.sin θ • z) ∂(stdPi m) ∂(stdPi m) :=
        integral_mono_ae hLHS_int hH_prod_int.integral_prod_left (ae_of_all _ hpt)
      _ = ∫ p, H (Real.cos θ • p.1 + Real.sin θ • p.2) ∂((stdPi m).prod (stdPi m)) :=
        (integral_prod _ hH_prod_int).symm
      _ = ∫ p, H p.1 ∂(((stdPi m).prod (stdPi m)).map (ContinuousLinearMap.rotation θ)) := by
        rw [integral_map (by fun_prop) (by fun_prop)]; rfl
      _ = ∫ p, H p.1 ∂((stdPi m).prod (stdPi m)) := by rw [stdPi_map_rotation m θ]
      _ = I := by
        have hint_fst : Integrable (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ H p.1)
            ((stdPi m).prod (stdPi m)) :=
          integrable_of_cont_const_bound (by fun_prop) (fun p ↦ hH_bdd p.1)
        rw [integral_prod _ hint_fst]
        simp [I, H]
  let ψ : ℝ → ℝ := fun θ ↦ ouEntropy f θ - (1 / 2 : ℝ) * Real.cos θ ^ 2 * I
  have hψ_deriv : ∀ θ : ℝ, HasDerivAt ψ
      (-(Real.sin θ * Real.cos θ) *
          (∫ x, (∑ i : Fin m, (ouPartDeriv f θ i x) ^ 2) / ouSemigroup f θ x ∂(stdPi m)) +
        Real.sin θ * Real.cos θ * I) θ := fun θ ↦ by
    have h1 := hasDerivAt_ouEntropy hf hc0 hc hC hM hD θ
    have hcos2 : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * Real.cos t ^ 2 * I)
        (-(Real.sin θ * Real.cos θ * I)) θ := by
      have hsq : HasDerivAt (fun t ↦ Real.cos t ^ 2) (2 * Real.cos θ * (-Real.sin θ)) θ := by
        convert (Real.hasDerivAt_cos θ).pow 2 using 1; ring
      convert (hsq.const_mul (1 / 2 : ℝ)).mul_const I using 1; ring
    convert h1.sub hcos2 using 1; ring
  have hmono : MonotoneOn ψ (Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      (fun θ _ ↦ (hψ_deriv θ).continuousAt.continuousWithinAt)
      (fun θ _ ↦ (hψ_deriv θ).differentiableAt.differentiableWithinAt) ?_
    intro θ hθ
    rw [interior_Icc] at hθ
    rw [(hψ_deriv θ).deriv]
    have hsc_nn : 0 ≤ Real.sin θ * Real.cos θ :=
      mul_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩)
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩)
    nlinarith [hfisher θ]
  have hineq := hmono (left_mem_Icc.mpr (by positivity)) (right_mem_Icc.mpr (by positivity))
    (by positivity : (0 : ℝ) ≤ Real.pi / 2)
  have hφ0 : ouEntropy f 0 = ∫ x, f x * Real.log (f x) ∂(stdPi m) := by
    simp [ouEntropy, ouSemigroup]
  have hφpi2 : ouEntropy f (Real.pi / 2) =
      (∫ x, f x ∂(stdPi m)) * Real.log (∫ x, f x ∂(stdPi m)) := by
    simp [ouEntropy, ouSemigroup]
  dsimp only [ψ] at hineq
  rw [hφ0, hφpi2, Real.cos_zero, Real.cos_pi_div_two] at hineq
  nlinarith

/-! ### Herbst argument: sharp sub-Gaussian MGF for smooth bounded 1-Lipschitz functions -/

/-- **Herbst argument**: any centered smooth bounded function `g : (Fin m → ℝ) → ℝ` with
`∑ i, (∂_i g x)² ≤ 1` satisfies `∫ exp (t * g) ∂γ ≤ exp (t² / 2)` for all `t ≥ 0`. -/
private lemma herbst_mgf_le_of_nonneg {m : ℕ} {g : (Fin m → ℝ) → ℝ} {B : ℝ}
    (hg : ContDiff ℝ 1 g) (hB : 0 ≤ B) (hgb : ∀ x, |g x| ≤ B)
    (hgrad : ∀ x, ∑ i : Fin m, (partDeriv g i x) ^ 2 ≤ 1)
    (hmean : ∫ x, g x ∂(stdPi m) = 0) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, Real.exp (t * g x) ∂(stdPi m)) ≤ Real.exp (t ^ 2 / 2) := by
  have hg_cont : Continuous g := hg.continuous
  let Z : ℝ → ℝ := fun s ↦ ∫ x, Real.exp (s * g x) ∂(stdPi m)
  let Z' : ℝ → ℝ := fun s ↦ ∫ x, g x * Real.exp (s * g x) ∂(stdPi m)
  have hexp_int : ∀ s : ℝ, Integrable (fun x ↦ Real.exp (s * g x)) (stdPi m) := fun s ↦
    integrable_of_cont_const_bound (by fun_prop) (fun x ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hgb x) (abs_nonneg s))))
  have hZ_pos : ∀ s : ℝ, 0 < Z s := fun s ↦ by
    refine lt_of_lt_of_le (Real.exp_pos (-(|s| * B))) ?_
    calc Real.exp (-(|s| * B)) = ∫ _x : Fin m → ℝ, Real.exp (-(|s| * B)) ∂(stdPi m) := by simp
         _ ≤ Z s := integral_mono_ae (integrable_const _) (hexp_int s) (ae_of_all _ fun x ↦ by
           apply Real.exp_le_exp.mpr
           have h1 : |s * g x| ≤ |s| * B := by
             rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hgb x) (abs_nonneg s)
           linarith [neg_le_of_abs_le h1])
  have hZ_deriv : ∀ s : ℝ, HasDerivAt Z (Z' s) s := fun s ↦ by
    have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := stdPi m)
      (F := fun u x ↦ Real.exp (u * g x))
      (F' := fun u x ↦ g x * Real.exp (u * g x))
      (bound := fun _ ↦ B * Real.exp ((|s| + 1) * B))
      (s := Ioo (s - 1) (s + 1)) (Ioo_mem_nhds (by linarith) (by linarith))
      (Filter.Eventually.of_forall fun u ↦ (by fun_prop : Continuous fun x ↦
        Real.exp (u * g x)).aestronglyMeasurable)
      (hexp_int s)
      ((by fun_prop : Continuous fun x ↦ g x * Real.exp (s * g x)).aestronglyMeasurable)
      (ae_of_all _ fun x u hu ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hu_abs : |u| ≤ |s| + 1 := by
          rw [abs_le]
          constructor
          · linarith [hu.1, neg_abs_le s]
          · linarith [hu.2, le_abs_self s]
        have hexp : Real.exp (u * g x) ≤ Real.exp ((|s| + 1) * B) := by
          apply Real.exp_le_exp.mpr
          calc u * g x ≤ |u * g x| := le_abs_self _
               _ = |u| * |g x| := abs_mul _ _
               _ ≤ (|s| + 1) * B := mul_le_mul hu_abs (hgb x) (abs_nonneg _) (by positivity)
        exact mul_le_mul (hgb x) hexp (Real.exp_pos _).le hB)
      (integrable_const _)
      (ae_of_all _ fun x u _ ↦ by
        have h1 : HasDerivAt (fun r : ℝ ↦ r * g x) (1 * g x) u := (hasDerivAt_id' u).mul_const (g x)
        convert h1.exp using 1; ring)
    exact hmain.2
  let H : ℝ → ℝ := fun s ↦ Real.log (Z s)
  have hH0 : H 0 = 0 := by simp [H, Z]
  have hH_deriv : ∀ s : ℝ, HasDerivAt H (Z' s / Z s) s := fun s ↦
    (hZ_deriv s).log (hZ_pos s).ne'
  have hH'0 : Z' 0 / Z 0 = 0 := by simp [Z', Z, hmean]
  have hLSI_H : ∀ s : ℝ, s * (Z' s / Z s) - H s ≤ s ^ 2 / 2 := by
    intro s
    let f : (Fin m → ℝ) → ℝ := fun x ↦ Real.exp (s * g x)
    have hf : ContDiff ℝ 1 f := Real.contDiff_exp.comp (contDiff_const.mul hg)
    have hpd_f : ∀ i x, partDeriv f i x = s * partDeriv g i x * f x := fun i x ↦ by
      have h1 : HasFDerivAt (fun y ↦ s * g y) (s • fderiv ℝ g x) x :=
        (hg.differentiable one_ne_zero x).hasFDerivAt.const_mul s
      have h2 := h1.exp
      dsimp only [partDeriv]
      rw [h2.fderiv]
      simp only [smul_apply, smul_eq_mul, f]
      ring
    have hpd_g_le : ∀ i x, |partDeriv g i x| ≤ 1 := fun i x ↦ by
      have hsq : (partDeriv g i x) ^ 2 ≤ 1 :=
        le_trans (Finset.single_le_sum (fun j _ ↦ sq_nonneg (partDeriv g j x)) (Finset.mem_univ i))
          (hgrad x)
      nlinarith [sq_abs (partDeriv g i x), abs_nonneg (partDeriv g i x)]
    have hlsi := gaussian_log_sobolev_of_bounded (f := f)
      (c := Real.exp (-(|s| * B))) (C := Real.exp (|s| * B))
      (M := |s| * Real.exp (|s| * B)) hf (Real.exp_pos _)
      (fun x ↦ Real.exp_le_exp.mpr (by
        have h1 : |s * g x| ≤ |s| * B := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hgb x) (abs_nonneg s)
        linarith [neg_le_of_abs_le h1]))
      (fun x ↦ Real.exp_le_exp.mpr (le_trans (le_abs_self _) (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hgb x) (abs_nonneg s))))
      (by positivity)
      (fun i x ↦ by
        rw [hpd_f i x, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hf_le : f x ≤ Real.exp (|s| * B) := Real.exp_le_exp.mpr (le_trans (le_abs_self _) (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hgb x) (abs_nonneg s)))
        calc |s| * |partDeriv g i x| * f x ≤ |s| * 1 * Real.exp (|s| * B) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hpd_g_le i x) (abs_nonneg s)) hf_le
                (Real.exp_pos _).le (by positivity)
             _ = |s| * Real.exp (|s| * B) := by ring)
    have hLHS_eq : (∫ x, f x * Real.log (f x) ∂(stdPi m)) = s * Z' s := by
      have hfn : (fun x ↦ f x * Real.log (f x)) = fun x ↦ s * (g x * Real.exp (s * g x)) := by
        ext x; simp only [f, Real.log_exp]; ring
      rw [hfn, integral_const_mul]
    have hsimp_q : ∀ x, (∑ i : Fin m, (partDeriv f i x) ^ 2) / f x =
        s ^ 2 * (∑ i : Fin m, (partDeriv g i x) ^ 2) * f x := fun x ↦ by
      simp_rw [hpd_f]
      have hne : f x ≠ 0 := (Real.exp_pos _).ne'
      have hterm : ∀ i : Fin m, (s * partDeriv g i x * f x) ^ 2 =
          (s ^ 2 * (partDeriv g i x) ^ 2 * f x) * f x := fun i ↦ by ring
      simp_rw [hterm, ← Finset.sum_mul, mul_div_cancel_right₀ _ hne, ← Finset.mul_sum]
    have hRHS_le : (∫ x, (∑ i : Fin m, (partDeriv f i x) ^ 2) / f x ∂(stdPi m)) ≤ s ^ 2 * Z s := by
      have hpt_le : ∀ x, (∑ i : Fin m, (partDeriv f i x) ^ 2) / f x ≤ s ^ 2 * f x := fun x ↦ by
        rw [hsimp_q x]
        have h1 := hgrad x
        have h2 := Real.exp_pos (s * g x)
        have h3 : 0 ≤ s ^ 2 := sq_nonneg s
        nlinarith [mul_nonneg h3 h2.le]
      have hint_q : Integrable (fun x ↦ (∑ i : Fin m, (partDeriv f i x) ^ 2) / f x) (stdPi m) := by
        refine ((hexp_int s).const_mul (s ^ 2)).mono'
          ((continuous_sum_univ fun i ↦ (continuous_partDeriv hf i).pow 2).div hf.continuous
            fun x ↦ (Real.exp_pos _).ne').aestronglyMeasurable
          (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Real.exp_pos _).le)]
        exact hpt_le x
      rw [← integral_const_mul]
      exact integral_mono_ae hint_q ((hexp_int s).const_mul (s ^ 2)) (ae_of_all _ hpt_le)
    rw [hLHS_eq] at hlsi
    have hZ_comb : s * Z' s - Z s * H s ≤ (1 / 2 : ℝ) * (s ^ 2 * Z s) := by
      dsimp only [H, Z, f] at hlsi hRHS_le ⊢; linarith
    have hZp := hZ_pos s
    have hdiv := div_le_div_of_nonneg_right hZ_comb hZp.le
    have hL : (s * Z' s - Z s * H s) / Z s = s * (Z' s / Z s) - H s := by field_simp [hZp.ne']
    have hR : (1 / 2 : ℝ) * (s ^ 2 * Z s) / Z s = s ^ 2 / 2 := by field_simp [hZp.ne']
    linarith
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  let ψ : ℝ → ℝ := fun s ↦ if s = 0 then 0 else H s / s - s / 2
  have hψ_cont : ContinuousOn ψ (Ici 0) := by
    intro s hs
    rcases eq_or_lt_of_le (show 0 ≤ s from hs) with rfl | hs_pos
    · rw [ContinuousWithinAt]
      have hψ0 : ψ 0 = 0 := by simp [ψ]
      rw [hψ0]
      have hslope := hasDerivAt_iff_tendsto_slope_zero.mp (hH_deriv 0)
      rw [hH0, hH'0] at hslope
      have htend_div : Tendsto (fun u : ℝ ↦ H u / u) (𝓝[>] 0) (𝓝 0) := by
        have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun u hu ↦ ne_of_gt hu
        have h1 := hslope.mono_left (nhdsWithin_mono (0 : ℝ) hsub)
        refine h1.congr' (Eventually.of_forall fun u ↦ ?_)
        simp [div_eq_inv_mul]
      have htend_sub : Tendsto (fun u : ℝ ↦ H u / u - u / 2) (𝓝[>] 0) (𝓝 0) := by
        have h2 : Tendsto (fun u : ℝ ↦ u / 2) (𝓝[>] 0) (𝓝 (0 / 2)) :=
          (continuous_id.div_const 2).continuousWithinAt
        simpa using htend_div.sub h2
      have hIci : 𝓝[Ici (0 : ℝ)] 0 = 𝓝[>] 0 ⊔ pure 0 := by
        have : Ici (0 : ℝ) = Ioi 0 ∪ {0} := by ext u; simp [le_iff_lt_or_eq, eq_comm]
        rw [this, nhdsWithin_union, nhdsWithin_singleton]
      rw [hIci, tendsto_sup]
      exact ⟨htend_sub.congr' (by
        filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u); simp [ψ, hu.ne']),
        by rw [tendsto_pure_left]; intro s hs; simpa [ψ] using mem_of_mem_nhds hs⟩
    · have hev : ψ =ᶠ[𝓝 s] fun u ↦ H u / u - u / 2 := by
        filter_upwards [eventually_ne_nhds hs_pos.ne'] with u hu; simp [ψ, hu]
      have hcont_at : ContinuousAt (fun u ↦ H u / u - u / 2) s :=
        ((hH_deriv s).continuousAt.div continuousAt_id hs_pos.ne').sub (continuousAt_id.div_const 2)
      exact (hcont_at.congr hev.symm).continuousWithinAt
  have hψ_deriv : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivAt ψ ((s * (Z' s / Z s) - H s) / s ^ 2 - 1 / 2) s := fun s hs ↦ by
    have hs_ne : s ≠ 0 := ne_of_gt hs
    have hev : ψ =ᶠ[𝓝 s] fun u ↦ H u / u - u / 2 := by
      filter_upwards [eventually_ne_nhds hs_ne] with u hu; simp [ψ, hu]
    have hd1 : HasDerivAt (fun u ↦ H u / u) (((Z' s / Z s) * s - H s * 1) / s ^ 2) s :=
      (hH_deriv s).div (hasDerivAt_id' s) hs_ne
    have hsub := hd1.sub ((hasDerivAt_id' s).div_const 2)
    exact (hsub.congr_of_eventuallyEq hev).congr_deriv (by ring)
  have hanti : AntitoneOn ψ (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hψ_cont ?_ ?_
    · intro s hs; rw [interior_Ici] at hs
      exact (hψ_deriv s hs).differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Ici] at hs; rw [(hψ_deriv s hs).deriv]
      have hs_ne : s ≠ 0 := ne_of_gt hs
      have hdiv := div_le_div_of_nonneg_right (hLSI_H s) (sq_nonneg s)
      have hsimp : s ^ 2 / 2 / s ^ 2 = 1 / 2 := by field_simp [hs_ne]
      linarith
  have hle0 : ψ t ≤ ψ 0 := hanti (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  simp only [ψ, ite_eq_left rfl, ite_eq_right ht_pos.ne'] at hle0
  have hHt : H t ≤ t ^ 2 / 2 := by
    have h2 := (div_le_iff₀ ht_pos).mp (by linarith : H t / t ≤ t / 2)
    linarith
  have := Real.exp_le_exp.mpr hHt
  rwa [Real.exp_log (hZ_pos t)] at this

/-- Two-sided Herbst MGF bound for smooth bounded `1`-Lipschitz functions on
`(Fin m → ℝ, stdPi m)`. -/
theorem herbst_mgf_le {m : ℕ} {g : (Fin m → ℝ) → ℝ} {B : ℝ}
    (hg : ContDiff ℝ 1 g) (hB : 0 ≤ B) (hgb : ∀ x, |g x| ≤ B)
    (hgrad : ∀ x, ∑ i : Fin m, (partDeriv g i x) ^ 2 ≤ 1) (t : ℝ) :
    (∫ x, Real.exp (t * (g x - ∫ y, g y ∂(stdPi m))) ∂(stdPi m)) ≤ Real.exp (t ^ 2 / 2) := by
  set μg := ∫ y, g y ∂(stdPi m)
  have hμ_abs : |μg| ≤ B := by
    calc |μg| ≤ ∫ y, |g y| ∂(stdPi m) := abs_integral_le_integral_abs
         _ ≤ ∫ _y : Fin m → ℝ, B ∂(stdPi m) :=
           integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const B)
             (ae_of_all _ hgb)
         _ = B := by simp
  let g0 : (Fin m → ℝ) → ℝ := fun x ↦ g x - μg
  have hg0 : ContDiff ℝ 1 g0 := hg.sub contDiff_const
  have hg0_b : ∀ x, |g0 x| ≤ 2 * B := fun x ↦
    le_trans (abs_sub _ _) (by linarith [hgb x, hμ_abs])
  have hg0_pd : ∀ i x, partDeriv g0 i x = partDeriv g i x := fun i x ↦ by
    dsimp only [partDeriv, g0]; rw [fderiv_sub_const]
  have hg0_grad : ∀ x, ∑ i : Fin m, (partDeriv g0 i x) ^ 2 ≤ 1 := fun x ↦ by
    simp_rw [hg0_pd]; exact hgrad x
  have hg0_mean : ∫ x, g0 x ∂(stdPi m) = 0 := by
    have hint : Integrable g (stdPi m) := integrable_of_cont_const_bound hg.continuous hgb
    dsimp only [g0]
    rw [integral_sub hint (integrable_const μg)]
    simp [μg]
  rcases le_total 0 t with ht | ht
  · exact herbst_mgf_le_of_nonneg hg0 (by linarith) hg0_b hg0_grad hg0_mean ht
  · have hneg_pd : ∀ i x, partDeriv (-g0) i x = -partDeriv g0 i x := fun i x ↦ by
      have hfd := (hg0.differentiable one_ne_zero x).hasFDerivAt.neg
      dsimp only [partDeriv]
      rw [hfd.fderiv]
      rfl
    have h := herbst_mgf_le_of_nonneg (g := -g0) (B := 2 * B) hg0.neg (by linarith)
      (fun x ↦ by change |-g0 x| ≤ 2 * B; rw [abs_neg]; exact hg0_b x)
      (fun x ↦ by simp_rw [hneg_pd, neg_sq]; exact hg0_grad x)
      (by change ∫ x, -g0 x ∂(stdPi m) = 0; rw [integral_neg, hg0_mean, neg_zero])
      (neg_nonneg.mpr ht)
    convert h using 1
    · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      change Real.exp (t * (g x - μg)) = Real.exp (-t * -(g x - μg)); ring_nf
    · ring_nf

end Papers.arxiv_2607_27181
