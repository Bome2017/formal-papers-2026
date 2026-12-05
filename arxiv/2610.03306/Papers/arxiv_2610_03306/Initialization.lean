module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amartya Roy and Souvik Chakraborty, "Training-Loss Guarantees for Muon with Finite-Step
Newton--Schulz Orthogonalization", arXiv:2610.03306 (v1), https://arxiv.org/abs/2610.03306.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2610_03306.Defs

import PaperLib.Probability.Distributions.GaussianSign
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.SubGaussian

/-!
# Random Initialization and High-Probability Initial Event

Formalization of the random initialization distributions, the infinite-width limiting neural
tangent kernel derivation, and the high-probability good initialization event for full-batch Muon
training of an overparameterized two-layer ReLU network.

## Main declarations

* `Papers.arxiv_2610_03306.unifSign`: symmetric Rademacher-scaled distribution `Unif{±α}` on `ℝ`,
  together with its probability measure instance, first and second moments, and almost-sure square
  identity.
* `Papers.arxiv_2610_03306.CanonicalInitSpace`, `Papers.arxiv_2610_03306.canonicalInitMeasure`,
  `Papers.arxiv_2610_03306.canonicalA`, `Papers.arxiv_2610_03306.canonicalW₀`: canonical product
  probability space `(Fin m → ℝ) × (Fin m → EuclideanSpace ℝ (Fin d))` carrying independent
  `Unif{±α}` output weights and `𝒩(0, I_d)` first-layer weight columns.
* `Papers.arxiv_2610_03306.integral_reluDeriv_inner_mul_reluDeriv_inner_stdGaussian`,
  `Papers.arxiv_2610_03306.prob_nonneg_inner_and_nonneg_inner_stdGaussian`,
  `Papers.arxiv_2610_03306.expected_ntkMatrix_eq_sq_smul_hInfMatrix`,
  `Papers.arxiv_2610_03306.expected_ntkMatrix_canonicalInitMeasure`: bivariate Gaussian orthant
  probability and exact expectation `𝔼[H(W_0)] = α² H^∞` of the empirical neural tangent kernel.
* `Papers.arxiv_2610_03306.integral_relu_sq_stdGaussian`,
  `Papers.arxiv_2610_03306.integral_sq_norm_residual_init`: second-moment identities for ReLU under
  `𝒩(0, 1)` and for the initial residual norm `‖e(W_0)‖_2²`.
* `Papers.arxiv_2610_03306.prob_not_goodEvent1_le`,
  `Papers.arxiv_2610_03306.prob_not_goodEvent2_le`,
  `Papers.arxiv_2610_03306.prob_not_goodEvent3_le`, `Papers.arxiv_2610_03306.prob_goodEvent_ge`,
  `Papers.arxiv_2610_03306.prob_goodEvent_canonicalInitMeasure_ge`: high-probability bounds
  `Pr(ℰ_k^c) ≤ δ/3` and `Pr(ℰ) ≥ 1 - δ` under the width condition.

## Source correspondence

* `\label{sec:model}` (`\eqref{eq:muon_hinf}`): random initialization specification and
  `𝔼[H(W_0)] = α² H^∞`.
* `\label{lem:muon_initialization}` (`\eqref{eq:muon_good_events}`,
  `\eqref{eq:appendix_initial_moments}`--`\eqref{eq:appendix_E3_probability}`):
  `Papers.arxiv_2610_03306.prob_goodEvent_ge` and
  `Papers.arxiv_2610_03306.prob_goodEvent_canonicalInitMeasure_ge`.
* `\label{app:kernel_derivation}` (`\eqref{eq:appendix_orthant_probability}`):
  `Papers.arxiv_2610_03306.prob_nonneg_inner_and_nonneg_inner_stdGaussian` and
  `Papers.arxiv_2610_03306.expected_ntkMatrix_eq_sq_smul_hInfMatrix`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace Matrix ProbabilityTheory

namespace Papers.arxiv_2610_03306

section InitDistributions

/-- Symmetric two-point distribution `Unif{±α}` on `ℝ`. -/
def unifSign (α : ℝ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac α + (1 / 2 : ℝ≥0∞) • Measure.dirac (-α)

theorem unifSign_def (α : ℝ) :
    unifSign α = (1 / 2 : ℝ≥0∞) • Measure.dirac α + (1 / 2 : ℝ≥0∞) • Measure.dirac (-α) :=
  rfl

/-- `unifSign α` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_unifSign (α : ℝ) : IsProbabilityMeasure (unifSign α) := by
  constructor
  simp only [unifSign, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.add_halves 1

/-- Every real-valued function is Bochner integrable under `unifSign α`. -/
theorem integrable_unifSign (α : ℝ) (f : ℝ → ℝ) : Integrable f (unifSign α) := by
  have h1 : Integrable f (Measure.dirac α) := integrable_dirac (by simp)
  have h2 : Integrable f (Measure.dirac (-α)) := integrable_dirac (by simp)
  exact (h1.smul_measure (by simp)).add_measure (h2.smul_measure (by simp))

/-- Integration formula against `unifSign α`. -/
theorem integral_unifSign (α : ℝ) (f : ℝ → ℝ) :
    ∫ z, f z ∂unifSign α = (f α + f (-α)) / 2 := by
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac α) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (-α)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [unifSign, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  ring

/-- `unifSign α` has mean `0`. -/
theorem integral_id_unifSign (α : ℝ) : ∫ z, z ∂unifSign α = 0 := by
  rw [integral_unifSign α (fun z ↦ z)]; ring

/-- `unifSign α` has second moment `α ^ 2`. -/
theorem integral_sq_unifSign (α : ℝ) : ∫ z, z ^ 2 ∂unifSign α = α ^ 2 := by
  rw [integral_unifSign α (fun z ↦ z ^ 2)]; ring

/-- Under `unifSign α`, `z ^ 2 = α ^ 2` holds almost surely. -/
theorem ae_sq_eq_unifSign (α : ℝ) : ∀ᵐ z ∂unifSign α, z ^ 2 = α ^ 2 := by
  rw [ae_iff, unifSign]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply, Set.indicator_apply, Set.mem_ofPred_eq, not_true_eq_false,
    neg_sq, ↓reduceIte, mul_zero, add_zero]

/-- Canonical product sample space `(Fin m → ℝ) × (Fin m → EuclideanSpace ℝ (Fin d))` for
random initialization of output weights `a` and first-layer weight columns `w_1, ..., w_m`. -/
abbrev CanonicalInitSpace (d m : ℕ) : Type :=
  (Fin m → ℝ) × (Fin m → EuclideanSpace ℝ (Fin d))

/-- Canonical product initialization measure with independent `Unif{±α}` output weights and
`𝒩(0, I_d)` hidden weight columns. -/
def canonicalInitMeasure (d m : ℕ) (α : ℝ) : Measure (CanonicalInitSpace d m) :=
  (Measure.pi fun _ : Fin m ↦ unifSign α).prod
    (Measure.pi fun _ : Fin m ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)))

theorem canonicalInitMeasure_def (d m : ℕ) (α : ℝ) :
    canonicalInitMeasure d m α =
      (Measure.pi fun _ : Fin m ↦ unifSign α).prod
        (Measure.pi fun _ : Fin m ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  rfl

/-- Canonical output-weight vector `a ∈ ℝ^m` on `CanonicalInitSpace d m`. -/
def canonicalA (d m : ℕ) (ω : CanonicalInitSpace d m) : Fin m → ℝ := ω.1

/-- Canonical initial hidden-layer weight matrix `W_0 ∈ ℝ^{d × m}` on `CanonicalInitSpace d m`. -/
def canonicalW₀ (d m : ℕ) (ω : CanonicalInitSpace d m) : Matrix (Fin d) (Fin m) ℝ :=
  Matrix.of fun k r ↦ (ω.2 r).ofLp k

@[simp]
theorem canonicalA_apply (d m : ℕ) (ω : CanonicalInitSpace d m) (r : Fin m) :
    canonicalA d m ω r = ω.1 r := rfl

@[simp]
theorem colVec_canonicalW₀ (d m : ℕ) (ω : CanonicalInitSpace d m) (r : Fin m) :
    colVec (canonicalW₀ d m ω) r = ω.2 r := by ext k; rfl

/-- `canonicalA d m` is measurable. -/
theorem measurable_canonicalA (d m : ℕ) : Measurable (canonicalA d m) := measurable_fst

/-- `canonicalW₀ d m` is measurable. -/
theorem measurable_canonicalW₀ (d m : ℕ) : Measurable (canonicalW₀ d m) := by
  refine Matrix.measurable_iff.mpr fun k r ↦ ?_
  have h1 : Measurable (fun v : Fin m → EuclideanSpace ℝ (Fin d) ↦ (v r).ofLp k) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable.comp (measurable_pi_apply r)
  exact h1.comp measurable_snd

/-- `canonicalInitMeasure d m α` is a probability measure. -/
instance isProbabilityMeasure_canonicalInitMeasure (d m : ℕ) (α : ℝ) :
    IsProbabilityMeasure (canonicalInitMeasure d m α) := by
  dsimp only [canonicalInitMeasure]; infer_instance

/-- Under `canonicalInitMeasure d m α`, `canonicalA d m` and `canonicalW₀ d m` are independent. -/
theorem indepFun_canonicalA_canonicalW₀ (d m : ℕ) (α : ℝ) :
    ProbabilityTheory.IndepFun (canonicalA d m) (canonicalW₀ d m) (canonicalInitMeasure d m α) := by
  let g : (Fin m → EuclideanSpace ℝ (Fin d)) → Matrix (Fin d) (Fin m) ℝ :=
    fun v ↦ Matrix.of fun k r ↦ (v r).ofLp k
  have hg : Measurable g := Matrix.measurable_iff.mpr fun k r ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable.comp (measurable_pi_apply r)
  exact ProbabilityTheory.indepFun_prod measurable_id hg

/-- Each coordinate `canonicalA d m ω r` has law `unifSign α` under `canonicalInitMeasure d m α`. -/
theorem hasLaw_canonicalA_coord (d m : ℕ) (α : ℝ) (r : Fin m) :
    ProbabilityTheory.HasLaw (fun ω ↦ canonicalA d m ω r) (unifSign α)
      (canonicalInitMeasure d m α) :=
  ((measurePreserving_eval (fun _ : Fin m ↦ unifSign α) r).comp measurePreserving_fst).hasLaw

/-- Each column `colVec (canonicalW₀ d m ω) r` has standard Gaussian law under
`canonicalInitMeasure d m α`. -/
theorem hasLaw_colVec_canonicalW₀ (d m : ℕ) (α : ℝ) (r : Fin m) :
    ProbabilityTheory.HasLaw (fun ω ↦ colVec (canonicalW₀ d m ω) r)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)))
      (canonicalInitMeasure d m α) := by
  have heq : (fun ω : CanonicalInitSpace d m ↦ colVec (canonicalW₀ d m ω) r) =
      (fun v : Fin m → EuclideanSpace ℝ (Fin d) ↦ v r) ∘ Prod.snd := by
    funext ω; exact colVec_canonicalW₀ d m ω r
  rw [heq]
  exact ((measurePreserving_eval
    (fun _ : Fin m ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) r).comp
    measurePreserving_snd).hasLaw

/-- The coordinates `r ↦ canonicalA d m ω r` are mutually independent under
`canonicalInitMeasure d m α`. -/
theorem iIndepFun_canonicalA_coord (d m : ℕ) (α : ℝ) :
    ProbabilityTheory.iIndepFun (fun r ω ↦ canonicalA d m ω r) (canonicalInitMeasure d m α) := by
  have hmeas : ∀ r : Fin m,
      AEMeasurable (fun ω ↦ canonicalA d m ω r) (canonicalInitMeasure d m α) :=
    fun r ↦ (hasLaw_canonicalA_coord d m α r).aemeasurable
  rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map hmeas]
  have hfst : (fun ω : CanonicalInitSpace d m ↦ fun r ↦ canonicalA d m ω r) = Prod.fst := rfl
  rw [hfst, canonicalInitMeasure, Measure.map_fst_prod, measure_univ, one_smul]
  congr 1; ext r : 1
  exact (hasLaw_canonicalA_coord d m α r).map_eq.symm

/-- The columns `r ↦ colVec (canonicalW₀ d m ω) r` are mutually independent under
`canonicalInitMeasure d m α`. -/
theorem iIndepFun_colVec_canonicalW₀ (d m : ℕ) (α : ℝ) :
    ProbabilityTheory.iIndepFun (fun r ω ↦ colVec (canonicalW₀ d m ω) r)
      (canonicalInitMeasure d m α) := by
  have hmeas : ∀ r : Fin m,
      AEMeasurable (fun ω ↦ colVec (canonicalW₀ d m ω) r) (canonicalInitMeasure d m α) :=
    fun r ↦ (hasLaw_colVec_canonicalW₀ d m α r).aemeasurable
  rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map hmeas]
  have hsnd :
      (fun ω : CanonicalInitSpace d m ↦ fun r ↦ colVec (canonicalW₀ d m ω) r) = Prod.snd := by
    funext ω r; exact colVec_canonicalW₀ d m ω r
  rw [hsnd, canonicalInitMeasure, Measure.map_snd_prod, measure_univ, one_smul]
  congr 1; ext r : 1
  exact (hasLaw_colVec_canonicalW₀ d m α r).map_eq.symm

end InitDistributions

section KernelDerivation

/-- Away from zero, the selected ReLU derivative satisfies `σ'(z) = (1 + sign(z)) / 2`. -/
theorem reluDeriv_eq_one_add_sign_div_two {z : ℝ} (hz : z ≠ 0) :
    reluDeriv z = (1 + Real.sign z) / 2 := by
  rw [reluDeriv_def]
  rcases lt_trichotomy z 0 with hneg | rfl | hpos
  · simp [not_le.mpr hneg, Real.sign_of_neg hneg]
  · exact absurd rfl hz
  · simp [hpos.le, Real.sign_of_pos hpos]

private lemma measurable_reluDeriv : Measurable reluDeriv := by
  have heq : reluDeriv = fun z : ℝ ↦ if 0 ≤ z then (1 : ℝ) else 0 := funext reluDeriv_def
  rw [heq]
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const

private lemma measurable_inner_const {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦ ⟪w, u⟫_ℝ) :=
  (continuous_id.inner (continuous_const (y := u))).measurable

private lemma measurable_colVec_matrix {d m : ℕ} (r : Fin m) :
    Measurable (fun M : Matrix (Fin d) (Fin m) ℝ ↦ colVec M r) := by
  have heq : (fun M : Matrix (Fin d) (Fin m) ℝ ↦ colVec M r) =
      WithLp.toLp 2 ∘ (fun M : Matrix (Fin d) (Fin m) ℝ ↦ fun k : Fin d ↦ M k r) := rfl
  rw [heq]
  exact (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp
    (measurable_pi_iff.mpr fun k ↦ Matrix.measurable_apply)

private lemma reluDeriv_mul_reluDeriv_eq_indicator {d : ℕ}
    (u v w : EuclideanSpace ℝ (Fin d)) :
    reluDeriv ⟪w, u⟫_ℝ * reluDeriv ⟪w, v⟫_ℝ =
      ({z : EuclideanSpace ℝ (Fin d) | 0 ≤ ⟪z, u⟫_ℝ ∧ 0 ≤ ⟪z, v⟫_ℝ}.indicator
        (fun _ ↦ (1 : ℝ))) w := by
  rw [reluDeriv_def, reluDeriv_def, Set.indicator_apply]
  by_cases hu : 0 ≤ ⟪w, u⟫_ℝ <;> by_cases hv : 0 ≤ ⟪w, v⟫_ℝ <;> simp [hu, hv]

/-- **Appendix C** (`\label{app:kernel_derivation}`): for unit vectors `u, v ∈ ℝ^d` and
`w ~ 𝒩(0, I_d)`, `𝔼[σ'(wᵀ u) σ'(wᵀ v)] = (π - arccos(uᵀ v)) / (2π)`. -/
theorem integral_reluDeriv_inner_mul_reluDeriv_inner_stdGaussian {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∫ w, reluDeriv ⟪w, u⟫_ℝ * reluDeriv ⟪w, v⟫_ℝ
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) =
      (Real.pi - Real.arccos ⟪u, v⟫_ℝ) / (2 * Real.pi) := by
  let μ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  have hae : (fun w : EuclideanSpace ℝ (Fin d) ↦ reluDeriv ⟪w, u⟫_ℝ * reluDeriv ⟪w, v⟫_ℝ) =ᵐ[μ]
      fun w ↦ (1 / 4 : ℝ) * (1 + Real.sign ⟪u, w⟫_ℝ + Real.sign ⟪v, w⟫_ℝ +
        Real.sign ⟪u, w⟫_ℝ * Real.sign ⟪v, w⟫_ℝ) := by
    filter_upwards [ProbabilityTheory.ae_inner_ne_zero_stdGaussian hu_ne,
      ProbabilityTheory.ae_inner_ne_zero_stdGaussian hv_ne] with w hwu hwv
    rw [← real_inner_comm w u, ← real_inner_comm w v,
      reluDeriv_eq_one_add_sign_div_two hwu, reluDeriv_eq_one_add_sign_div_two hwv]
    ring
  have h1 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) μ := integrable_const 1
  have h2 := ProbabilityTheory.integrable_sign_inner_stdGaussian (E := EuclideanSpace ℝ (Fin d)) u
  have h3 := ProbabilityTheory.integrable_sign_inner_stdGaussian (E := EuclideanSpace ℝ (Fin d)) v
  have h4 := ProbabilityTheory.integrable_sign_inner_mul_sign_inner_stdGaussian
    (E := EuclideanSpace ℝ (Fin d)) u v
  rw [integral_congr_ae hae, integral_const_mul,
    integral_add (f := fun w ↦ 1 + Real.sign ⟪u, w⟫_ℝ + Real.sign ⟪v, w⟫_ℝ)
      (g := fun w ↦ Real.sign ⟪u, w⟫_ℝ * Real.sign ⟪v, w⟫_ℝ) ((h1.add h2).add h3) h4,
    integral_add (f := fun w ↦ 1 + Real.sign ⟪u, w⟫_ℝ)
      (g := fun w ↦ Real.sign ⟪v, w⟫_ℝ) (h1.add h2) h3,
    integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun w ↦ Real.sign ⟪u, w⟫_ℝ) h1 h2,
    integral_const, probReal_univ, smul_eq_mul, mul_one,
    ProbabilityTheory.integral_sign_inner_stdGaussian u,
    ProbabilityTheory.integral_sign_inner_stdGaussian v,
    ProbabilityTheory.integral_sign_inner_mul_sign_inner_stdGaussian_of_norm_eq_one hu hv,
    Real.arcsin_eq_pi_div_two_sub_arccos ⟪u, v⟫_ℝ]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

/-- **Bivariate Gaussian orthant probability** (`\eqref{eq:appendix_orthant_probability}`):
for unit vectors `u, v ∈ ℝ^d` and `w ~ 𝒩(0, I_d)`,
`Pr(wᵀ u ≥ 0, wᵀ v ≥ 0) = (π - arccos(uᵀ v)) / (2π)`. -/
theorem prob_nonneg_inner_and_nonneg_inner_stdGaussian {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).real
        {w | 0 ≤ ⟪w, u⟫_ℝ ∧ 0 ≤ ⟪w, v⟫_ℝ} =
      (Real.pi - Real.arccos ⟪u, v⟫_ℝ) / (2 * Real.pi) := by
  have hs : MeasurableSet {w : EuclideanSpace ℝ (Fin d) | 0 ≤ ⟪w, u⟫_ℝ ∧ 0 ≤ ⟪w, v⟫_ℝ} :=
    (measurableSet_le measurable_const (measurable_inner_const u)).inter
      (measurableSet_le measurable_const (measurable_inner_const v))
  have heq : {w : EuclideanSpace ℝ (Fin d) | 0 ≤ ⟪w, u⟫_ℝ ∧ 0 ≤ ⟪w, v⟫_ℝ}.indicator
      (1 : EuclideanSpace ℝ (Fin d) → ℝ) =
      fun w ↦ reluDeriv ⟪w, u⟫_ℝ * reluDeriv ⟪w, v⟫_ℝ :=
    funext fun w ↦ (reluDeriv_mul_reluDeriv_eq_indicator u v w).symm
  rw [← integral_indicator_one hs, heq]
  exact integral_reluDeriv_inner_mul_reluDeriv_inner_stdGaussian hu hv

private lemma integrable_reluDeriv_prod_inner {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (w : Ω → EuclideanSpace ℝ (Fin d))
    (hw : AEMeasurable w P) (u v : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    Integrable (fun ω ↦ reluDeriv ⟪w ω, u⟫_ℝ * reluDeriv ⟪w ω, v⟫_ℝ * c) P := by
  refine Integrable.of_bound ?_ |c| (Filter.Eventually.of_forall fun ω ↦ ?_)
  · exact (((measurable_reluDeriv.comp (measurable_inner_const u)).mul
      (measurable_reluDeriv.comp (measurable_inner_const v))).mul_const
      c).comp_aemeasurable hw |>.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (reluDeriv_nonneg _),
      abs_of_nonneg (reluDeriv_nonneg _)]
    have hprod : reluDeriv ⟪w ω, u⟫_ℝ * reluDeriv ⟪w ω, v⟫_ℝ ≤ 1 := by
      nlinarith [reluDeriv_nonneg ⟪w ω, u⟫_ℝ, reluDeriv_nonneg ⟪w ω, v⟫_ℝ,
        reluDeriv_le_one ⟪w ω, u⟫_ℝ, reluDeriv_le_one ⟪w ω, v⟫_ℝ]
    exact mul_le_of_le_one_left (abs_nonneg c) hprod

/-- **Expected initial NTK** (`\eqref{eq:muon_hinf}`): under the random initialization of
Section 2, `𝔼[H(W_0)] = α² H^∞`. -/
theorem expected_ntkMatrix_eq_sq_smul_hInfMatrix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d m n : ℕ} (hm : 0 < m)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin n, ‖x i‖ = 1) {α : ℝ}
    {a : Ω → Fin m → ℝ} {W₀ : Ω → Matrix (Fin d) (Fin m) ℝ}
    (haW₀_indep : ProbabilityTheory.IndepFun a W₀ P)
    (ha_law : ∀ r : Fin m, ProbabilityTheory.HasLaw (fun ω ↦ a ω r) (unifSign α) P)
    (hW₀_law : ∀ r : Fin m,
      ProbabilityTheory.HasLaw (fun ω ↦ colVec (W₀ ω) r)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (i j : Fin n) :
    ∫ ω, ntkMatrix m n (a ω) x (W₀ ω) i j ∂P = α ^ 2 * hInfMatrix x i j := by
  let g : Fin m → Ω → ℝ := fun r ω ↦
    reluDeriv ⟪colVec (W₀ ω) r, x i⟫_ℝ * reluDeriv ⟪colVec (W₀ ω) r, x j⟫_ℝ * ⟪x i, x j⟫_ℝ
  have hg_meas : ∀ r : Fin m, Measurable (fun M : Matrix (Fin d) (Fin m) ℝ ↦
      reluDeriv ⟪colVec M r, x i⟫_ℝ * reluDeriv ⟪colVec M r, x j⟫_ℝ * ⟪x i, x j⟫_ℝ) := fun r ↦
    ((measurable_reluDeriv.comp ((measurable_inner_const (x i)).comp
      (measurable_colVec_matrix r))).mul
      (measurable_reluDeriv.comp ((measurable_inner_const (x j)).comp
        (measurable_colVec_matrix r)))).mul_const _
  have hindep : ∀ r : Fin m, (fun ω ↦ a ω r ^ 2) ⟂ᵢ[P] g r := fun r ↦
    haW₀_indep.comp ((measurable_pi_apply r).pow_const 2) (hg_meas r)
  have hf_int : ∀ r : Fin m, Integrable (fun ω ↦ a ω r ^ 2) P := fun r ↦
    (ha_law r).integrable_fun_comp (integrable_unifSign α (fun z ↦ z ^ 2))
  have hg_int : ∀ r : Fin m, Integrable (g r) P := fun r ↦
    integrable_reluDeriv_prod_inner P (fun ω ↦ colVec (W₀ ω) r) (hW₀_law r).aemeasurable
      (x i) (x j) ⟪x i, x j⟫_ℝ
  have hterm : ∀ r : Fin m, ∫ ω, a ω r ^ 2 * g r ω ∂P = α ^ 2 * hInfMatrix x i j := fun r ↦ by
    rw [(hindep r).integral_fun_mul_eq_mul_integral (hf_int r).aestronglyMeasurable
      (hg_int r).aestronglyMeasurable]
    have ha_exp : ∫ ω, a ω r ^ 2 ∂P = α ^ 2 :=
      ((ha_law r).integral_comp (f := fun z : ℝ ↦ z ^ 2) (by fun_prop)).trans
        (integral_sq_unifSign α)
    have hw_exp : ∫ ω, g r ω ∂P = hInfMatrix x i j := by
      dsimp only [g]
      rw [integral_mul_const]
      have hc := (hW₀_law r).integral_comp
        (f := fun w : EuclideanSpace ℝ (Fin d) ↦ reluDeriv ⟪w, x i⟫_ℝ * reluDeriv ⟪w, x j⟫_ℝ)
        ((measurable_reluDeriv.comp (measurable_inner_const (x i))).mul
          (measurable_reluDeriv.comp (measurable_inner_const (x j)))).aestronglyMeasurable
      have hc' : ∫ ω, reluDeriv ⟪colVec (W₀ ω) r, x i⟫_ℝ * reluDeriv ⟪colVec (W₀ ω) r, x j⟫_ℝ ∂P =
          (Real.pi - Real.arccos ⟪x i, x j⟫_ℝ) / (2 * Real.pi) :=
        hc.trans (integral_reluDeriv_inner_mul_reluDeriv_inner_stdGaussian (hx i) (hx j))
      rw [hc', hInfMatrix_apply, mul_comm]
    rw [ha_exp, hw_exp]
  have hsum_eq : ∀ ω : Ω, ntkMatrix m n (a ω) x (W₀ ω) i j =
      (1 / (m : ℝ)) * ∑ r : Fin m, a ω r ^ 2 * g r ω := fun ω ↦ by
    rw [ntkMatrix_apply]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [g]; ring
  simp_rw [hsum_eq]
  rw [integral_const_mul,
    integral_finsetSum Finset.univ (f := fun r ω ↦ a ω r ^ 2 * g r ω)
      fun r _ ↦ (hindep r).integrable_mul (hf_int r) (hg_int r)]
  have houter :
      (∑ r : Fin m, ∫ ω, a ω r ^ 2 * g r ω ∂P) = (m : ℝ) * (α ^ 2 * hInfMatrix x i j) := by
    calc
      (∑ r : Fin m, ∫ ω, a ω r ^ 2 * g r ω ∂P)
        = ∑ _r : Fin m, (α ^ 2 * hInfMatrix x i j) := Finset.sum_congr rfl fun r _ ↦ hterm r
      _ = (m : ℝ) * (α ^ 2 * hInfMatrix x i j) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [houter]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp

/-- Expected initial NTK on the canonical product space
`(CanonicalInitSpace d m, canonicalInitMeasure d m α)`. -/
theorem expected_ntkMatrix_canonicalInitMeasure {d m n : ℕ} (hm : 0 < m)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin n, ‖x i‖ = 1) (α : ℝ) (i j : Fin n) :
    ∫ ω, ntkMatrix m n (canonicalA d m ω) x (canonicalW₀ d m ω) i j
      ∂canonicalInitMeasure d m α = α ^ 2 * hInfMatrix x i j :=
  expected_ntkMatrix_eq_sq_smul_hInfMatrix (canonicalInitMeasure d m α) hm hx
    (indepFun_canonicalA_canonicalW₀ d m α) (hasLaw_canonicalA_coord d m α)
    (hasLaw_colVec_canonicalW₀ d m α) i j

end KernelDerivation

section InitializationEvent

private lemma stdGaussian_real_eq_gaussianReal :
    ProbabilityTheory.stdGaussian ℝ = ProbabilityTheory.gaussianReal 0 1 := by
  apply Measure.ext_of_charFun
  ext t
  rw [ProbabilityTheory.charFun_stdGaussian, ProbabilityTheory.charFun_gaussianReal,
    Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
  simp [neg_div]

private lemma continuous_relu : Continuous relu := by
  have heq : relu = fun x : ℝ ↦ max 0 x := funext relu_def
  rw [heq]
  exact continuous_const.max continuous_id

private lemma integrable_relu_sq_gaussianReal :
    Integrable (fun z : ℝ ↦ relu z ^ 2) (ProbabilityTheory.gaussianReal 0 1) := by
  have hsq : Integrable (fun z : ℝ ↦ z ^ 2) (ProbabilityTheory.gaussianReal 0 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
  refine hsq.mono' (continuous_relu.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), relu_def]
  rcases le_total 0 z with hz | hz
  · rw [max_eq_right hz]
  · rw [max_eq_left hz]; nlinarith

private lemma integral_relu_sq_gaussianReal :
    ∫ z, relu z ^ 2 ∂ProbabilityTheory.gaussianReal 0 1 = 1 / 2 := by
  have hneg_map :
      (ProbabilityTheory.gaussianReal 0 1).map (fun x : ℝ ↦ -x) =
        ProbabilityTheory.gaussianReal 0 1 := by
    simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)
  have hneg_int :
      ∫ z, relu (-z) ^ 2 ∂ProbabilityTheory.gaussianReal 0 1 =
        ∫ z, relu z ^ 2 ∂ProbabilityTheory.gaussianReal 0 1 := by
    have hm := integral_map (μ := ProbabilityTheory.gaussianReal 0 1) (φ := fun x : ℝ ↦ -x)
      (f := fun z : ℝ ↦ relu z ^ 2) measurable_neg.aemeasurable
      (continuous_relu.pow 2).aestronglyMeasurable
    rw [hneg_map] at hm
    exact hm.symm
  have hid_sq : ∫ z : ℝ, z ^ 2 ∂ProbabilityTheory.gaussianReal 0 1 = 1 := by
    have hvar := ProbabilityTheory.variance_of_integral_eq_zero
      (μ := ProbabilityTheory.gaussianReal 0 1) (X := id) aemeasurable_id
      ProbabilityTheory.integral_id_gaussianReal
    simpa using hvar.symm
  have hsum :
      ∫ z, (relu (-z) ^ 2 + relu z ^ 2) ∂ProbabilityTheory.gaussianReal 0 1 = 1 := by
    rw [← hid_sq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [relu_def, relu_def]
    rcases le_total 0 z with hz | hz
    · rw [max_eq_right hz, max_eq_left (by linarith)]; ring
    · rw [max_eq_left hz, max_eq_right (by linarith)]; ring
  have hneg_ble :
      Integrable (fun z : ℝ ↦ relu (-z) ^ 2) (ProbabilityTheory.gaussianReal 0 1) := by
    have h := integrable_relu_sq_gaussianReal
    rw [← hneg_map] at h
    exact h.comp_measurable measurable_neg
  rw [integral_add (f := fun z ↦ relu (-z) ^ 2) (g := fun z ↦ relu z ^ 2)
    hneg_ble integrable_relu_sq_gaussianReal, hneg_int] at hsum
  linarith

/-- Second moment of ReLU under the standard one-dimensional Gaussian: `𝔼[σ(Z)²] = 1/2`. -/
theorem integral_relu_sq_stdGaussian :
    ∫ z, relu z ^ 2 ∂ProbabilityTheory.stdGaussian ℝ = 1 / 2 := by
  rw [stdGaussian_real_eq_gaussianReal]
  exact integral_relu_sq_gaussianReal

private lemma hasLaw_inner_stdGaussian {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    ProbabilityTheory.HasLaw (fun w : EuclideanSpace ℝ (Fin d) ↦ ⟪w, u⟫_ℝ)
      (ProbabilityTheory.gaussianReal 0 1)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) where
  aemeasurable := (measurable_inner_const u).aemeasurable
  map_eq := by
    have heq : (fun w : EuclideanSpace ℝ (Fin d) ↦ ⟪w, u⟫_ℝ) = innerSL ℝ u := by
      funext w; rw [innerSL_apply_apply, real_inner_comm]
    rw [heq, ProbabilityTheory.IsGaussian.map_eq_gaussianReal (innerSL ℝ u),
      ProbabilityTheory.integral_strongDual_stdGaussian,
      ProbabilityTheory.variance_dual_stdGaussian, innerSL_apply_norm, hu]
    simp

private lemma indepFun_coord_prod_of_indepFun {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d m : ℕ} {a : Ω → Fin m → ℝ}
    {W₀ : Ω → Matrix (Fin d) (Fin m) ℝ} (ha_meas : Measurable a) (hW₀_meas : Measurable W₀)
    (ha_indep : ProbabilityTheory.iIndepFun (fun r ω ↦ a ω r) P)
    (haW₀_indep : ProbabilityTheory.IndepFun a W₀ P) {r s : Fin m} (hrs : r ≠ s) :
    (fun ω ↦ a ω r) ⟂ᵢ[P] (fun ω ↦ (a ω s, W₀ ω)) := by
  have har_meas : Measurable (fun ω ↦ a ω r) := (measurable_pi_apply r).comp ha_meas
  have has_meas : Measurable (fun ω ↦ a ω s) := (measurable_pi_apply s).comp ha_meas
  have hsW₀_indep : (fun ω ↦ a ω s) ⟂ᵢ[P] W₀ :=
    haW₀_indep.comp (measurable_pi_apply s) measurable_id
  have hrs_indep : (fun ω ↦ a ω r) ⟂ᵢ[P] (fun ω ↦ a ω s) := ha_indep.indepFun hrs
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map har_meas.aemeasurable
    (has_meas.prodMk hW₀_meas).aemeasurable,
    hsW₀_indep.map_prod_eq_prod_map_map has_meas.aemeasurable hW₀_meas.aemeasurable]
  apply Measure.ext_prod₃
  intro A B C hA hB hC
  rw [Measure.map_apply (har_meas.prodMk (has_meas.prodMk hW₀_meas)) (hA.prod (hB.prod hC)),
    Measure.prod_prod, Measure.prod_prod,
    Measure.map_apply har_meas hA, Measure.map_apply has_meas hB, Measure.map_apply hW₀_meas hC]
  have hpre : (fun ω ↦ (a ω r, (a ω s, W₀ ω))) ⁻¹' (A ×ˢ (B ×ˢ C)) =
      (a ⁻¹' ((fun v : Fin m → ℝ ↦ v r) ⁻¹' A ∩ (fun v : Fin m → ℝ ↦ v s) ⁻¹' B)) ∩
        (W₀ ⁻¹' C) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_inter_iff]
    exact and_assoc.symm
  have hAB : MeasurableSet
      ((fun v : Fin m → ℝ ↦ v r) ⁻¹' A ∩ (fun v : Fin m → ℝ ↦ v s) ⁻¹' B) :=
    ((measurable_pi_apply r) hA).inter ((measurable_pi_apply s) hB)
  rw [hpre, haW₀_indep.measure_inter_preimage_eq_mul _ _ hAB hC]
  have hpre_a : a ⁻¹' ((fun v : Fin m → ℝ ↦ v r) ⁻¹' A ∩ (fun v : Fin m → ℝ ↦ v s) ⁻¹' B) =
      (fun ω ↦ a ω r) ⁻¹' A ∩ (fun ω ↦ a ω s) ⁻¹' B := rfl
  rw [hpre_a, hrs_indep.measure_inter_preimage_eq_mul A B hA hB, mul_assoc]

private lemma integrable_netOutput_coord_and_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d m n : ℕ} (hm : 0 < m)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin n, ‖x i‖ = 1) (α : ℝ)
    {a : Ω → Fin m → ℝ} {W₀ : Ω → Matrix (Fin d) (Fin m) ℝ}
    (ha_meas : Measurable a) (hW₀_meas : Measurable W₀)
    (ha_indep : ProbabilityTheory.iIndepFun (fun r ω ↦ a ω r) P)
    (haW₀_indep : ProbabilityTheory.IndepFun a W₀ P)
    (ha_law : ∀ r : Fin m, ProbabilityTheory.HasLaw (fun ω ↦ a ω r) (unifSign α) P)
    (hW₀_law : ∀ r : Fin m,
      ProbabilityTheory.HasLaw (fun ω ↦ colVec (W₀ ω) r)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (i : Fin n) :
    Integrable (fun ω ↦ (netOutput m n (a ω) x (W₀ ω)).ofLp i) P ∧
      (∫ ω, (netOutput m n (a ω) x (W₀ ω)).ofLp i ∂P = 0) ∧
      Integrable (fun ω ↦ ((netOutput m n (a ω) x (W₀ ω)).ofLp i) ^ 2) P ∧
      (∫ ω, ((netOutput m n (a ω) x (W₀ ω)).ofLp i) ^ 2 ∂P = α ^ 2 / 2) := by
  let f : Fin m → Ω → ℝ := fun r ω ↦ a ω r
  let g : Fin m → Ω → ℝ := fun r ω ↦ relu ⟪colVec (W₀ ω) r, x i⟫_ℝ
  have hinner_law : ∀ r : Fin m,
      ProbabilityTheory.HasLaw (fun ω ↦ ⟪colVec (W₀ ω) r, x i⟫_ℝ)
        (ProbabilityTheory.gaussianReal 0 1) P := fun r ↦
    (hasLaw_inner_stdGaussian (hx i)).fun_comp (hW₀_law r)
  have hf_meas : ∀ r : Fin m, Measurable (f r) := fun r ↦ (measurable_pi_apply r).comp ha_meas
  have hg_meas : ∀ r : Fin m, Measurable (g r) := fun r ↦
    continuous_relu.measurable.comp ((measurable_inner_const (x i)).comp
      ((measurable_colVec_matrix r).comp hW₀_meas))
  have hf_int : ∀ r : Fin m, Integrable (f r) P := fun r ↦
    (ha_law r).integrable_fun_comp (integrable_unifSign α id)
  have hf_sq_int : ∀ r : Fin m, Integrable (fun ω ↦ f r ω ^ 2) P := fun r ↦
    (ha_law r).integrable_fun_comp (integrable_unifSign α (fun z ↦ z ^ 2))
  have hrelu_int : Integrable relu (ProbabilityTheory.gaussianReal 0 1) := by
    refine ((ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl).norm.mono'
      continuous_relu.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (relu_nonneg z), Real.norm_eq_abs, relu_def]
    rcases le_total 0 z with hz | hz
    · rw [max_eq_right hz]; simp only [id_eq]; exact le_abs_self z
    · rw [max_eq_left hz]; exact abs_nonneg _
  have hg_int : ∀ r : Fin m, Integrable (g r) P := fun r ↦
    (hinner_law r).integrable_fun_comp hrelu_int
  have hg_sq_int : ∀ r : Fin m, Integrable (fun ω ↦ g r ω ^ 2) P := fun r ↦
    (hinner_law r).integrable_fun_comp integrable_relu_sq_gaussianReal
  have hfg_indep : ∀ r : Fin m, f r ⟂ᵢ[P] g r := fun r ↦
    haW₀_indep.comp (measurable_pi_apply r) (continuous_relu.measurable.comp
      ((measurable_inner_const (x i)).comp (measurable_colVec_matrix r)))
  have hfg_sq_indep : ∀ r : Fin m, (fun ω ↦ f r ω ^ 2) ⟂ᵢ[P] (fun ω ↦ g r ω ^ 2) := fun r ↦
    (hfg_indep r).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hfr0 : ∀ r : Fin m, ∫ ω, f r ω ∂P = 0 := fun r ↦
    ((ha_law r).integral_comp (f := id) aestronglyMeasurable_id).trans (integral_id_unifSign α)
  have h_lin_int : Integrable (fun ω ↦ (netOutput m n (a ω) x (W₀ ω)).ofLp i) P := by
    simp_rw [netOutput_apply, netEval_def]
    exact (integrable_finsetSum _ fun r _ ↦
      (hfg_indep r).integrable_mul (hf_int r) (hg_int r)).const_mul _
  have h_lin_exp : ∫ ω, (netOutput m n (a ω) x (W₀ ω)).ofLp i ∂P = 0 := by
    simp_rw [netOutput_apply, netEval_def]
    rw [integral_const_mul, integral_finsetSum Finset.univ (f := fun r ω ↦ f r ω * g r ω)
      fun r _ ↦ (hfg_indep r).integrable_mul (hf_int r) (hg_int r)]
    have h0 : ∀ r : Fin m, ∫ ω, f r ω * g r ω ∂P = 0 := fun r ↦ by
      rw [(hfg_indep r).integral_fun_mul_eq_mul_integral
        (hf_int r).aestronglyMeasurable (hg_int r).aestronglyMeasurable, hfr0 r, zero_mul]
    simp [h0]
  have hsq_expand : ∀ ω : Ω, ((netOutput m n (a ω) x (W₀ ω)).ofLp i) ^ 2 =
      (1 / (m : ℝ)) * ∑ r : Fin m, ∑ s : Fin m, (f r ω * g r ω) * (f s ω * g s ω) := fun ω ↦ by
    rw [netOutput_apply, netEval_def, mul_pow, div_pow, one_pow,
      Real.sq_sqrt (Nat.cast_nonneg m), sq, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _
  have hhead_indep : ∀ {r s : Fin m}, r ≠ s →
      f r ⟂ᵢ[P] (fun ω ↦ f s ω * (g r ω * g s ω)) := fun {r s} hrs ↦ by
    have hbase := indepFun_coord_prod_of_indepFun P ha_meas hW₀_meas ha_indep haW₀_indep hrs
    have hm2 : Measurable (fun p : ℝ × Matrix (Fin d) (Fin m) ℝ ↦
        p.1 * (relu ⟪colVec p.2 r, x i⟫_ℝ * relu ⟪colVec p.2 s, x i⟫_ℝ)) :=
      measurable_fst.mul
        (((continuous_relu.measurable.comp ((measurable_inner_const (x i)).comp
          (measurable_colVec_matrix r))).mul
          (continuous_relu.measurable.comp ((measurable_inner_const (x i)).comp
            (measurable_colVec_matrix s)))).comp measurable_snd)
    exact hbase.comp measurable_id hm2
  have hpair_int : ∀ r s : Fin m, Integrable (fun ω ↦ (f r ω * g r ω) * (f s ω * g s ω)) P := by
    intro r s
    rcases eq_or_ne r s with rfl | hrs
    · have heq : (fun ω ↦ (f r ω * g r ω) * (f r ω * g r ω)) =
          fun ω ↦ f r ω ^ 2 * g r ω ^ 2 := by funext ω; ring
      rw [heq]; exact (hfg_sq_indep r).integrable_mul (hf_sq_int r) (hg_sq_int r)
    · have hgrgs_int : Integrable (fun ω ↦ g r ω * g s ω) P := by
        refine ((hg_sq_int r |>.add (hg_sq_int s)).div_const 2).mono'
          ((hg_meas r).mul (hg_meas s)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        simp only [Real.norm_eq_abs, Pi.add_apply]
        rw [abs_mul]
        nlinarith [sq_abs (g r ω), sq_abs (g s ω), sq_nonneg (|g r ω| - |g s ω|)]
      have hfs_grgs_indep : f s ⟂ᵢ[P] (fun ω ↦ g r ω * g s ω) :=
        haW₀_indep.comp (measurable_pi_apply s) ((continuous_relu.measurable.comp
          ((measurable_inner_const (x i)).comp (measurable_colVec_matrix r))).mul
          (continuous_relu.measurable.comp
            ((measurable_inner_const (x i)).comp (measurable_colVec_matrix s))))
      have heq : (fun ω ↦ (f r ω * g r ω) * (f s ω * g s ω)) =
          fun ω ↦ f r ω * (f s ω * (g r ω * g s ω)) := by funext ω; ring
      rw [heq]
      exact (hhead_indep hrs).integrable_mul (hf_int r)
        (hfs_grgs_indep.integrable_mul (hf_int s) hgrgs_int)
  have hdiag_exp : ∀ r : Fin m, ∫ ω, (f r ω * g r ω) * (f r ω * g r ω) ∂P = α ^ 2 / 2 := fun r ↦ by
    have heq : (fun ω ↦ (f r ω * g r ω) * (f r ω * g r ω)) =
        fun ω ↦ f r ω ^ 2 * g r ω ^ 2 := by funext ω; ring
    rw [heq, (hfg_sq_indep r).integral_fun_mul_eq_mul_integral
      (hf_sq_int r).aestronglyMeasurable (hg_sq_int r).aestronglyMeasurable]
    have ha2 : ∫ ω, f r ω ^ 2 ∂P = α ^ 2 :=
      ((ha_law r).integral_comp (f := fun z : ℝ ↦ z ^ 2) (by fun_prop)).trans
        (integral_sq_unifSign α)
    have hg2 : ∫ ω, g r ω ^ 2 ∂P = 1 / 2 :=
      ((hinner_law r).integral_comp (f := fun z : ℝ ↦ relu z ^ 2)
        (continuous_relu.pow 2).aestronglyMeasurable).trans integral_relu_sq_gaussianReal
    rw [ha2, hg2]; ring
  have hoff_exp : ∀ r s : Fin m, r ≠ s →
      ∫ ω, (f r ω * g r ω) * (f s ω * g s ω) ∂P = 0 := fun r s hrs ↦ by
    have heq : (fun ω ↦ (f r ω * g r ω) * (f s ω * g s ω)) =
        fun ω ↦ f r ω * (f s ω * (g r ω * g s ω)) := by funext ω; ring
    rw [heq, (hhead_indep hrs).integral_fun_mul_eq_mul_integral (hf_int r).aestronglyMeasurable
      ((hf_meas s).mul ((hg_meas r).mul (hg_meas s))).aestronglyMeasurable, hfr0 r, zero_mul]
  have h_sq_int : Integrable (fun ω ↦ ((netOutput m n (a ω) x (W₀ ω)).ofLp i) ^ 2) P := by
    simp_rw [hsq_expand]
    exact (integrable_finsetSum _ fun r _ ↦
      integrable_finsetSum _ fun s _ ↦ hpair_int r s).const_mul _
  have h_sq_exp : ∫ ω, ((netOutput m n (a ω) x (W₀ ω)).ofLp i) ^ 2 ∂P = α ^ 2 / 2 := by
    simp_rw [hsq_expand]
    rw [integral_const_mul, integral_finsetSum _ fun r _ ↦
      integrable_finsetSum _ fun s _ ↦ hpair_int r s]
    have hinner_sum : ∀ r : Fin m,
        (∑ s : Fin m, ∫ ω, (f r ω * g r ω) * (f s ω * g s ω) ∂P) = α ^ 2 / 2 := fun r ↦ by
      rw [Finset.sum_eq_single r]
      · exact hdiag_exp r
      · intro s _ hsr; exact hoff_exp r s hsr.symm
      · simp
    have houter :
        (∑ r : Fin m, ∫ ω, ∑ s : Fin m, (f r ω * g r ω) * (f s ω * g s ω) ∂P) =
          (m : ℝ) * (α ^ 2 / 2) := by
      calc
        (∑ r : Fin m, ∫ ω, ∑ s : Fin m, (f r ω * g r ω) * (f s ω * g s ω) ∂P)
          = ∑ r : Fin m, ∑ s : Fin m, ∫ ω, (f r ω * g r ω) * (f s ω * g s ω) ∂P :=
            Finset.sum_congr rfl fun r _ ↦ integral_finsetSum _ fun s _ ↦ hpair_int r s
        _ = ∑ _r : Fin m, (α ^ 2 / 2) := Finset.sum_congr rfl fun r _ ↦ hinner_sum r
        _ = (m : ℝ) * (α ^ 2 / 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [houter]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp
  exact ⟨h_lin_int, h_lin_exp, h_sq_int, h_sq_exp⟩

/-- **Expected initial squared residual norm** (`\eqref{eq:appendix_E1_probability}`):
`𝔼[‖e(W_0)‖_2²] = ‖y‖_2² + n α² / 2`. -/
theorem integral_sq_norm_residual_init {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d m n : ℕ} (hm : 0 < m)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin n, ‖x i‖ = 1)
    (y : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    {a : Ω → Fin m → ℝ} {W₀ : Ω → Matrix (Fin d) (Fin m) ℝ}
    (ha_meas : Measurable a) (hW₀_meas : Measurable W₀)
    (ha_indep : ProbabilityTheory.iIndepFun (fun r ω ↦ a ω r) P)
    (haW₀_indep : ProbabilityTheory.IndepFun a W₀ P)
    (ha_law : ∀ r : Fin m, ProbabilityTheory.HasLaw (fun ω ↦ a ω r) (unifSign α) P)
    (hW₀_law : ∀ r : Fin m,
      ProbabilityTheory.HasLaw (fun ω ↦ colVec (W₀ ω) r)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    ∫ ω, ‖residual y (netOutput m n (a ω) x (W₀ ω))‖ ^ 2 ∂P =
      ‖y‖ ^ 2 + (n : ℝ) * α ^ 2 / 2 := by
  have hcoord : ∀ i : Fin n,
      Integrable (fun ω ↦ (y.ofLp i - (netOutput m n (a ω) x (W₀ ω)).ofLp i) ^ 2) P ∧
        (∫ ω, (y.ofLp i - (netOutput m n (a ω) x (W₀ ω)).ofLp i) ^ 2 ∂P =
          y.ofLp i ^ 2 + α ^ 2 / 2) := fun i ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := integrable_netOutput_coord_and_sq P hm hx α ha_meas hW₀_meas
      ha_indep haW₀_indep ha_law hW₀_law i
    have hexp : ∀ ω : Ω, (y.ofLp i - (netOutput m n (a ω) x (W₀ ω)).ofLp i) ^ 2 =
        y.ofLp i ^ 2 - (2 * y.ofLp i) * (netOutput m n (a ω) x (W₀ ω)).ofLp i +
          ((netOutput m n (a ω) x (W₀ ω)).ofLp i) ^ 2 := fun _ ↦ by ring
    simp_rw [hexp]
    refine ⟨((integrable_const _).sub (h1.const_mul _)).add h3, ?_⟩
    rw [integral_add
        (f := fun ω ↦ y.ofLp i ^ 2 - (2 * y.ofLp i) * (netOutput m n (a ω) x (W₀ ω)).ofLp i)
        (g := fun ω ↦ ((netOutput m n (a ω) x (W₀ ω)).ofLp i) ^ 2)
        ((integrable_const _).sub (h1.const_mul _)) h3,
      integral_sub (f := fun _ ↦ y.ofLp i ^ 2)
        (g := fun ω ↦ (2 * y.ofLp i) * (netOutput m n (a ω) x (W₀ ω)).ofLp i)
        (integrable_const _) (h1.const_mul _),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, h2, mul_zero, sub_zero, h4]
  have hnorm_eq : ∀ ω : Ω, ‖residual y (netOutput m n (a ω) x (W₀ ω))‖ ^ 2 =
      ∑ i : Fin n, (y.ofLp i - (netOutput m n (a ω) x (W₀ ω)).ofLp i) ^ 2 := fun ω ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, residual_apply]
  simp_rw [hnorm_eq]
  rw [integral_finsetSum _ fun i _ ↦ (hcoord i).1]
  simp_rw [fun i ↦ (hcoord i).2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hy_norm : ‖y‖ ^ 2 = ∑ i : Fin n, y.ofLp i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [← hy_norm]; ring

/-- **Lemma B.1, Part 1**: the initial residual event `ℰ_1 = {‖e_0‖_2 ≤ R_0}` fails with
probability at most `δ / 3`. -/
theorem prob_not_goodEvent1_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d m n : ℕ} (hn : 0 < n) (hm : 0 < m)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin n, ‖x i‖ = 1)
    (y : EuclideanSpace ℝ (Fin n)) {R₀ α δ : ℝ} (hα : 0 < α) (hδ_pos : 0 < δ)
    (hR₀ : R₀ = initResidualBound n (‖y‖ ^ 2) α δ)
    {a : Ω → Fin m → ℝ} {W₀ : Ω → Matrix (Fin d) (Fin m) ℝ}
    (ha_meas : Measurable a) (hW₀_meas : Measurable W₀)
    (ha_indep : ProbabilityTheory.iIndepFun (fun r ω ↦ a ω r) P)
    (haW₀_indep : ProbabilityTheory.IndepFun a W₀ P)
    (ha_law : ∀ r : Fin m, ProbabilityTheory.HasLaw (fun ω ↦ a ω r) (unifSign α) P)
    (hW₀_law : ∀ r : Fin m,
      ProbabilityTheory.HasLaw (fun ω ↦ colVec (W₀ ω) r)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    P.real {ω | ¬ goodEvent1 m n (a ω) x y R₀ (W₀ ω)} ≤ δ / 3 := by
  have hR₀_pos : 0 < R₀ := by rw [hR₀]; exact initResidualBound_pos hn (sq_nonneg ‖y‖) hα hδ_pos
  have hR₀_sq : R₀ ^ 2 = 3 * (‖y‖ ^ 2 + (n : ℝ) * α ^ 2 / 2) / δ := by
    rw [hR₀]; exact initResidualBound_sq n (sq_nonneg ‖y‖) hδ_pos
  have hsub : {ω | ¬ goodEvent1 m n (a ω) x y R₀ (W₀ ω)} ⊆
      {ω | R₀ ^ 2 ≤ ‖residual y (netOutput m n (a ω) x (W₀ ω))‖ ^ 2} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, goodEvent1_def, not_le] at hω
    exact ((sq_lt_sq₀ hR₀_pos.le (norm_nonneg _)).mpr hω).le
  have hint : Integrable (fun ω ↦ ‖residual y (netOutput m n (a ω) x (W₀ ω))‖ ^ 2) P := by
    have hnorm_eq : ∀ ω : Ω, ‖residual y (netOutput m n (a ω) x (W₀ ω))‖ ^ 2 =
        ∑ i : Fin n, (y.ofLp i - (netOutput m n (a ω) x (W₀ ω)).ofLp i) ^ 2 := fun ω ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, residual_apply]
    simp_rw [hnorm_eq]
    refine integrable_finsetSum _ fun i _ ↦ ?_
    obtain ⟨h1, _, h3, _⟩ := integrable_netOutput_coord_and_sq P hm hx α ha_meas hW₀_meas
      ha_indep haW₀_indep ha_law hW₀_law i
    have hexp : ∀ ω : Ω, (y.ofLp i - (netOutput m n (a ω) x (W₀ ω)).ofLp i) ^ 2 =
        y.ofLp i ^ 2 - (2 * y.ofLp i) * (netOutput m n (a ω) x (W₀ ω)).ofLp i +
          ((netOutput m n (a ω) x (W₀ ω)).ofLp i) ^ 2 := fun _ ↦ by ring
    simp_rw [hexp]
    exact ((integrable_const _).sub (h1.const_mul _)).add h3
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω ↦ sq_nonneg ‖residual y (netOutput m n (a ω) x (W₀ ω))‖)
    hint (R₀ ^ 2)
  rw [integral_sq_norm_residual_init P hm hx y α ha_meas hW₀_meas ha_indep haW₀_indep
    ha_law hW₀_law] at hmarkov
  have hR₀_sq_pos : 0 < R₀ ^ 2 := sq_pos_of_pos hR₀_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnum_pos : 0 < ‖y‖ ^ 2 + (n : ℝ) * α ^ 2 / 2 := by positivity
  calc
    P.real {ω | ¬ goodEvent1 m n (a ω) x y R₀ (W₀ ω)}
      ≤ P.real {ω | R₀ ^ 2 ≤ ‖residual y (netOutput m n (a ω) x (W₀ ω))‖ ^ 2} :=
        measureReal_mono hsub
    _ ≤ (‖y‖ ^ 2 + (n : ℝ) * α ^ 2 / 2) / R₀ ^ 2 := (le_div_iff₀' hR₀_sq_pos).mpr hmarkov
    _ = δ / 3 := by
        rw [hR₀_sq]
        have hnum_ne : ‖y‖ ^ 2 + (n : ℝ) * α ^ 2 / 2 ≠ 0 := hnum_pos.ne'
        have hδ_ne : δ ≠ 0 := hδ_pos.ne'
        field_simp

/-- Entrywise Hoeffding deviation bound (`\eqref{eq:appendix_hoeffding}`) for the normalized
empirical NTK `H(W_0)_{ij} / α²`. -/
theorem prob_ntkMatrix_entry_dev_gt_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d m n : ℕ} (hn : 0 < n) (hm : 0 < m)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin n, ‖x i‖ = 1)
    {α lam0 : ℝ} (hα : 0 < α) (hlam0_pos : 0 < lam0)
    {a : Ω → Fin m → ℝ} {W₀ : Ω → Matrix (Fin d) (Fin m) ℝ}
    (hW₀_meas : Measurable W₀)
    (hW₀_indep : ProbabilityTheory.iIndepFun (fun r ω ↦ colVec (W₀ ω) r) P)
    (ha_law : ∀ r : Fin m, ProbabilityTheory.HasLaw (fun ω ↦ a ω r) (unifSign α) P)
    (hW₀_law : ∀ r : Fin m,
      ProbabilityTheory.HasLaw (fun ω ↦ colVec (W₀ ω) r)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (i j : Fin n) :
    P.real {ω | lam0 / (4 * (n : ℝ)) <
        |ntkMatrix m n (a ω) x (W₀ ω) i j / α ^ 2 - hInfMatrix x i j|} ≤
      2 * Real.exp (-(m : ℝ) * lam0 ^ 2 / (8 * (n : ℝ) ^ 2)) := by
  let Z : Fin m → Ω → ℝ := fun r ω ↦
    ⟪x i, x j⟫_ℝ * reluDeriv ⟪colVec (W₀ ω) r, x i⟫_ℝ * reluDeriv ⟪colVec (W₀ ω) r, x j⟫_ℝ
  have ha_sq : ∀ᵐ ω ∂P, ∀ r : Fin m, a ω r ^ 2 = α ^ 2 := by
    rw [ae_all_iff]
    intro r
    have hset : MeasurableSet {z : ℝ | z ^ 2 = α ^ 2} :=
      measurableSet_eq_fun (measurable_id.pow_const 2) measurable_const
    have hpre : {ω | ¬ a ω r ^ 2 = α ^ 2} = (fun ω ↦ a ω r) ⁻¹' {z : ℝ | z ^ 2 = α ^ 2}ᶜ := rfl
    rw [ae_iff, hpre, ← Measure.map_apply_of_aemeasurable (ha_law r).aemeasurable hset.compl,
      (ha_law r).map_eq]
    exact ae_iff.mp (ae_sq_eq_unifSign α)
  have hcongr_set :
      {ω | lam0 / (4 * (n : ℝ)) <
          |ntkMatrix m n (a ω) x (W₀ ω) i j / α ^ 2 - hInfMatrix x i j|} =ᵐ[P]
        {ω | lam0 / (4 * (n : ℝ)) < |(1 / (m : ℝ)) * ∑ r : Fin m, Z r ω - hInfMatrix x i j|} := by
    filter_upwards [ha_sq] with ω hω
    simp only [ntkMatrix_apply]
    have hsum : (∑ r : Fin m, a ω r ^ 2 * reluDeriv ⟪colVec (W₀ ω) r, x i⟫_ℝ *
        reluDeriv ⟪colVec (W₀ ω) r, x j⟫_ℝ * ⟪x i, x j⟫_ℝ) =
        α ^ 2 * ∑ r : Fin m, Z r ω := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [Z]; rw [hω r]; ring
    have hα_ne : α ^ 2 ≠ 0 := (sq_pos_of_pos hα).ne'
    have hdiv : ((1 / (m : ℝ)) * (α ^ 2 * ∑ r : Fin m, Z r ω)) / α ^ 2 =
        (1 / (m : ℝ)) * ∑ r : Fin m, Z r ω := by field_simp
    rw [hsum, hdiv]
  rw [measureReal_congr hcongr_set]
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
    ⟪x i, x j⟫_ℝ * reluDeriv ⟪w, x i⟫_ℝ * reluDeriv ⟪w, x j⟫_ℝ
  have hφ_meas : Measurable φ :=
    ((measurable_const.mul (measurable_reluDeriv.comp (measurable_inner_const (x i)))).mul
      (measurable_reluDeriv.comp (measurable_inner_const (x j))))
  have hZ_meas : ∀ r : Fin m, Measurable (Z r) := fun r ↦
    hφ_meas.comp ((measurable_colVec_matrix r).comp hW₀_meas)
  have hZ_exp : ∀ r : Fin m, P[Z r] = hInfMatrix x i j := fun r ↦ by
    have hc : ∫ ω, φ (colVec (W₀ ω) r) ∂P =
        ∫ w, φ w ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) := by
      simpa only [Function.comp_def] using
        (hW₀_law r).integral_comp hφ_meas.aestronglyMeasurable
    change ∫ ω, φ (colVec (W₀ ω) r) ∂P = hInfMatrix x i j
    rw [hc]
    dsimp only [φ]
    simp_rw [mul_assoc]
    rw [integral_const_mul,
      integral_reluDeriv_inner_mul_reluDeriv_inner_stdGaussian (hx i) (hx j), hInfMatrix_apply]
  have hcs : |⟪x i, x j⟫_ℝ| ≤ 1 := by
    simpa only [hx i, hx j, mul_one] using abs_real_inner_le_norm (x i) (x j)
  let lo : ℝ := min 0 ⟪x i, x j⟫_ℝ
  have hZ_subG : ∀ r : Fin m,
      ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ Z r ω - hInfMatrix x i j)
        ((1 / 2 : ℝ≥0) ^ 2) P := fun r ↦ by
    have hmem : ∀ᵐ ω ∂P, Z r ω ∈ Set.Icc lo (lo + 1) := by
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      have ht0 : 0 ≤ reluDeriv ⟪colVec (W₀ ω) r, x i⟫_ℝ * reluDeriv ⟪colVec (W₀ ω) r, x j⟫_ℝ :=
        mul_nonneg (reluDeriv_nonneg _) (reluDeriv_nonneg _)
      have ht1 : reluDeriv ⟪colVec (W₀ ω) r, x i⟫_ℝ * reluDeriv ⟪colVec (W₀ ω) r, x j⟫_ℝ ≤ 1 := by
        nlinarith [reluDeriv_le_one ⟪colVec (W₀ ω) r, x i⟫_ℝ,
          reluDeriv_le_one ⟪colVec (W₀ ω) r, x j⟫_ℝ,
          reluDeriv_nonneg ⟪colVec (W₀ ω) r, x i⟫_ℝ,
          reluDeriv_nonneg ⟪colVec (W₀ ω) r, x j⟫_ℝ]
      have hmul_eq : Z r ω = ⟪x i, x j⟫_ℝ *
          (reluDeriv ⟪colVec (W₀ ω) r, x i⟫_ℝ * reluDeriv ⟪colVec (W₀ ω) r, x j⟫_ℝ) := by
        dsimp only [Z]; ring
      rw [hmul_eq, Set.mem_Icc]
      dsimp only [lo]
      rcases le_total 0 ⟪x i, x j⟫_ℝ with hpos | hneg
      · rw [min_eq_left hpos, zero_add]
        exact ⟨mul_nonneg hpos ht0, by nlinarith [(abs_le.mp hcs).2]⟩
      · rw [min_eq_right hneg]
        have hnonpos : ⟪x i, x j⟫_ℝ *
            (reluDeriv ⟪colVec (W₀ ω) r, x i⟫_ℝ * reluDeriv ⟪colVec (W₀ ω) r, x j⟫_ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg ht0
        exact ⟨by nlinarith, by linarith [(abs_le.mp hcs).1]⟩
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (hZ_meas r).aemeasurable hmem
    have hnn : (‖(lo + 1) - lo‖₊ / 2 : ℝ≥0) ^ 2 = (1 / 2 : ℝ≥0) ^ 2 := by
      rw [add_sub_cancel_left, nnNorm_one]
    rw [hnn, hZ_exp r] at hsg
    exact hsg
  have hindep_cent : ProbabilityTheory.iIndepFun (fun r ω ↦ Z r ω - hInfMatrix x i j) P := by
    have heq : (fun r ω ↦ Z r ω - hInfMatrix x i j) =
        fun r ↦ (fun w ↦ φ w - hInfMatrix x i j) ∘ (fun ω ↦ colVec (W₀ ω) r) := rfl
    rw [heq]; exact hW₀_indep.comp _ fun _ ↦ hφ_meas.sub measurable_const
  have hindep_neg : ProbabilityTheory.iIndepFun (fun r ω ↦ -(Z r ω - hInfMatrix x i j)) P := by
    have heq : (fun r ω ↦ -(Z r ω - hInfMatrix x i j)) =
        fun r ↦ Neg.neg ∘ (fun ω ↦ Z r ω - hInfMatrix x i j) := rfl
    rw [heq]; exact hindep_cent.comp _ fun _ ↦ measurable_neg
  let ε₀ : ℝ := (m : ℝ) * (lam0 / (4 * (n : ℝ)))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsub_union :
      {ω | lam0 / (4 * (n : ℝ)) < |(1 / (m : ℝ)) * ∑ r : Fin m, Z r ω - hInfMatrix x i j|} ⊆
        {ω | ε₀ ≤ ∑ r : Fin m, (Z r ω - hInfMatrix x i j)} ∪
          {ω | ε₀ ≤ ∑ r : Fin m, -(Z r ω - hInfMatrix x i j)} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    have hmul : ε₀ < |(∑ r : Fin m, Z r ω) - (m : ℝ) * hInfMatrix x i j| := by
      have h1 := mul_lt_mul_of_pos_left hω hm_pos
      have heq_abs : (m : ℝ) * |(1 / (m : ℝ)) * ∑ r : Fin m, Z r ω - hInfMatrix x i j| =
          |(∑ r : Fin m, Z r ω) - (m : ℝ) * hInfMatrix x i j| := by
        calc
          (m : ℝ) * |(1 / (m : ℝ)) * ∑ r : Fin m, Z r ω - hInfMatrix x i j|
            = |(m : ℝ)| * |(1 / (m : ℝ)) * ∑ r : Fin m, Z r ω - hInfMatrix x i j| := by
                rw [abs_of_pos hm_pos]
          _ = |(m : ℝ) * ((1 / (m : ℝ)) * ∑ r : Fin m, Z r ω - hInfMatrix x i j)| :=
                (abs_mul _ _).symm
          _ = |(∑ r : Fin m, Z r ω) - (m : ℝ) * hInfMatrix x i j| := by
                congr 1; have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'; field_simp
      rwa [heq_abs] at h1
    have hsum_eq : (∑ r : Fin m, Z r ω) - (m : ℝ) * hInfMatrix x i j =
        ∑ r : Fin m, (Z r ω - hInfMatrix x i j) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_eq, lt_abs] at hmul
    rcases hmul with hpos | hneg
    · exact Or.inl hpos.le
    · refine Or.inr ?_; rw [Set.mem_ofPred_eq, Finset.sum_neg_distrib]; exact hneg.le
  have hexp_eq :
      -ε₀ ^ 2 / (2 * ↑(∑ _r ∈ (Finset.univ : Finset (Fin m)), ((1 / 2 : ℝ≥0) ^ 2))) =
        -(m : ℝ) * lam0 ^ 2 / (8 * (n : ℝ) ^ 2) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat]
    dsimp only [ε₀]
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp; ring
  have htail1 := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    hindep_cent (s := Finset.univ) (fun r _ ↦ hZ_subG r) (ε := ε₀) (by positivity)
  have htail2 := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    hindep_neg (s := Finset.univ) (fun r _ ↦ (hZ_subG r).neg) (ε := ε₀) (by positivity)
  rw [hexp_eq] at htail1 htail2
  calc
    P.real {ω | lam0 / (4 * (n : ℝ)) < |(1 / (m : ℝ)) * ∑ r : Fin m, Z r ω - hInfMatrix x i j|}
      ≤ P.real ({ω | ε₀ ≤ ∑ r : Fin m, (Z r ω - hInfMatrix x i j)} ∪
          {ω | ε₀ ≤ ∑ r : Fin m, -(Z r ω - hInfMatrix x i j)}) := measureReal_mono hsub_union
    _ ≤ P.real {ω | ε₀ ≤ ∑ r : Fin m, (Z r ω - hInfMatrix x i j)} +
          P.real {ω | ε₀ ≤ ∑ r : Fin m, -(Z r ω - hInfMatrix x i j)} := measureReal_union_le _ _
    _ ≤ Real.exp (-(m : ℝ) * lam0 ^ 2 / (8 * (n : ℝ) ^ 2)) +
          Real.exp (-(m : ℝ) * lam0 ^ 2 / (8 * (n : ℝ) ^ 2)) := add_le_add htail1 htail2
    _ = 2 * Real.exp (-(m : ℝ) * lam0 ^ 2 / (8 * (n : ℝ) ^ 2)) := by ring

private lemma widthThreshold_ge_fortyEight_mul {d n : ℕ} (hn : 0 < n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin n, ‖x i‖ = 1)
    {yNormSq α δ lam0 κ M : ℝ} (hy : 0 ≤ yNormSq) (hα : 0 < α)
    (hlam0_pos : 0 < lam0) (hlam0_eq : lam0 = minEigenvalue (hInfMatrix_isHermitian x) hn)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1) (hκ : 0 < κ) (hκM : κ ≤ M) :
    48 * (n : ℝ) ^ 4 / (lam0 ^ 2 * δ) ≤ widthThreshold n yNormSq α δ lam0 κ M := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hlam0_le : lam0 ≤ 1 / 2 := hlam0_eq ▸ minEigenvalue_hInfMatrix_le_half hx hn
  have hMK : 1 ≤ (M / κ) ^ 8 := one_le_pow₀ ((one_le_div hκ).mpr hκM)
  have hy_ge : (n : ℝ) ≤ (n : ℝ) + yNormSq / α ^ 2 := le_add_of_nonneg_right (by positivity)
  have hlam_pow : lam0 ^ 4 ≤ (1 / 4) * lam0 ^ 2 := by
    have hsq : lam0 ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [sq_nonneg lam0]
  have hδ_pow : δ ^ 3 ≤ δ := by
    have hsq : δ ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg δ]
  have hfrac_le : (n : ℝ) ^ 4 / ((1 / 4) * lam0 ^ 2 * δ) ≤
      (n : ℝ) ^ 4 / (lam0 ^ 4 * δ ^ 3) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul hlam_pow hδ_pow (by positivity) (by positivity))
  have hn4_le_n5 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 * (n : ℝ) := by
    nlinarith [pow_nonneg hn_pos.le 4]
  rw [widthThreshold_def]
  calc
    48 * (n : ℝ) ^ 4 / (lam0 ^ 2 * δ)
      ≤ 20 * (10 : ℝ) ^ 12 * ((n : ℝ) ^ 4 * (n : ℝ)) / (lam0 ^ 2 * δ) :=
        div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hn_pos.le 4]) (by positivity)
    _ = 5 * (10 : ℝ) ^ 12 * 1 * ((n : ℝ) ^ 4 / ((1 / 4) * lam0 ^ 2 * δ)) * (n : ℝ) := by ring
    _ ≤ 5 * (10 : ℝ) ^ 12 * (M / κ) ^ 8 * ((n : ℝ) ^ 4 / (lam0 ^ 4 * δ ^ 3)) *
          ((n : ℝ) + yNormSq / α ^ 2) := by
        have hstep1 : 5 * (10 : ℝ) ^ 12 * 1 * ((n : ℝ) ^ 4 / ((1 / 4) * lam0 ^ 2 * δ)) ≤
            5 * (10 : ℝ) ^ 12 * (M / κ) ^ 8 * ((n : ℝ) ^ 4 / (lam0 ^ 4 * δ ^ 3)) := by gcongr
        exact mul_le_mul hstep1 hy_ge hn_pos.le (by positivity)

private lemma widthThreshold_pos {n : ℕ} (hn : 0 < n) {yNormSq α δ lam0 κ M : ℝ}
    (hy : 0 ≤ yNormSq) (hα : 0 < α) (hδ_pos : 0 < δ) (hlam0_pos : 0 < lam0)
    (hκ : 0 < κ) (hM : 0 < M) :
    0 < widthThreshold n yNormSq α δ lam0 κ M := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [widthThreshold_def]; positivity

/-- **Lemma B.1, Part 2**: the initial NTK spectral concentration event
`ℰ_2 = {‖H(W_0) - α² H^∞‖_2 ≤ α² λ_0 / 4}` fails with probability at most `δ / 3`. -/
theorem prob_not_goodEvent2_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d m n : ℕ} (hn : 0 < n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin n, ‖x i‖ = 1)
    {yNormSq α δ lam0 κ M : ℝ} (hy : 0 ≤ yNormSq) (hα : 0 < α)
    (hlam0_pos : 0 < lam0) (hlam0_eq : lam0 = minEigenvalue (hInfMatrix_isHermitian x) hn)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1) (hκ : 0 < κ) (hM : 0 < M) (hκM : κ ≤ M)
    (hm : widthThreshold n yNormSq α δ lam0 κ M ≤ (m : ℝ))
    {a : Ω → Fin m → ℝ} {W₀ : Ω → Matrix (Fin d) (Fin m) ℝ}
    (hW₀_meas : Measurable W₀)
    (hW₀_indep : ProbabilityTheory.iIndepFun (fun r ω ↦ colVec (W₀ ω) r) P)
    (ha_law : ∀ r : Fin m, ProbabilityTheory.HasLaw (fun ω ↦ a ω r) (unifSign α) P)
    (hW₀_law : ∀ r : Fin m,
      ProbabilityTheory.HasLaw (fun ω ↦ colVec (W₀ ω) r)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    P.real {ω | ¬ goodEvent2 m n (a ω) x α lam0 (W₀ ω)} ≤ δ / 3 := by
  have hm_pos : 0 < m := Nat.cast_pos.mp
    (lt_of_lt_of_le (widthThreshold_pos hn hy hα hδ_pos hlam0_pos hκ hM) hm)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsub : {ω | ¬ goodEvent2 m n (a ω) x α lam0 (W₀ ω)} ⊆
      ⋃ p ∈ (Finset.univ : Finset (Fin n × Fin n)),
        {ω | lam0 / (4 * (n : ℝ)) <
          |ntkMatrix m n (a ω) x (W₀ ω) p.1 p.2 / α ^ 2 - hInfMatrix x p.1 p.2|} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, goodEvent2_def, not_le] at hω
    by_contra hnot
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_ofPred_eq,
      not_exists, not_lt] at hnot
    have hD : ∀ i j : Fin n,
        |(ntkMatrix m n (a ω) x (W₀ ω) - α ^ 2 • hInfMatrix x) i j| ≤
          α ^ 2 * (lam0 / (4 * (n : ℝ))) := fun i j ↦ by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have hα_pos : 0 < α ^ 2 := sq_pos_of_pos hα
      have hident : ntkMatrix m n (a ω) x (W₀ ω) i j - α ^ 2 * hInfMatrix x i j =
          α ^ 2 * (ntkMatrix m n (a ω) x (W₀ ω) i j / α ^ 2 - hInfMatrix x i j) := by
        have hα_ne : α ^ 2 ≠ 0 := hα_pos.ne'; field_simp
      rw [hident, abs_mul, abs_of_pos hα_pos]
      exact mul_le_mul_of_nonneg_left (hnot (i, j)) hα_pos.le
    have hop := opNorm_le_nat_mul_of_abs_le (by positivity) hD
    have hbound : (n : ℝ) * (α ^ 2 * (lam0 / (4 * (n : ℝ)))) = α ^ 2 * lam0 / 4 := by
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp
    linarith [hop]
  have hm48 : 48 * (n : ℝ) ^ 4 / (lam0 ^ 2 * δ) ≤ (m : ℝ) :=
    (widthThreshold_ge_fortyEight_mul hn hx hy hα hlam0_pos hlam0_eq hδ_pos hδ_lt hκ hκM).trans hm
  let u : ℝ := (m : ℝ) * lam0 ^ 2 / (8 * (n : ℝ) ^ 2)
  have hu_pos : 0 < u := by positivity
  have hu_ge : 6 * (n : ℝ) ^ 2 / δ ≤ u := by
    dsimp only [u]; rw [div_le_div_iff₀ hδ_pos (by positivity)]
    have hm48' : 48 * (n : ℝ) ^ 4 ≤ (m : ℝ) * (lam0 ^ 2 * δ) :=
      (div_le_iff₀ (by positivity)).mp hm48
    nlinarith [sq_nonneg (n : ℝ)]
  have hexp_le : Real.exp (-u) ≤ 1 / u := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le hu_pos (by linarith [Real.add_one_le_exp u])
  have hu_neg : -u = -(m : ℝ) * lam0 ^ 2 / (8 * (n : ℝ) ^ 2) := by dsimp only [u]; ring
  calc
    P.real {ω | ¬ goodEvent2 m n (a ω) x α lam0 (W₀ ω)}
      ≤ P.real (⋃ p ∈ (Finset.univ : Finset (Fin n × Fin n)),
          {ω | lam0 / (4 * (n : ℝ)) <
            |ntkMatrix m n (a ω) x (W₀ ω) p.1 p.2 / α ^ 2 - hInfMatrix x p.1 p.2|}) :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)),
          P.real {ω | lam0 / (4 * (n : ℝ)) <
            |ntkMatrix m n (a ω) x (W₀ ω) p.1 p.2 / α ^ 2 - hInfMatrix x p.1 p.2|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin n × Fin n)), (2 * Real.exp (-u)) :=
        Finset.sum_le_sum fun p _ ↦ by
          rw [hu_neg]
          exact prob_ntkMatrix_entry_dev_gt_le P hn hm_pos hx hα hlam0_pos hW₀_meas hW₀_indep
            ha_law hW₀_law p.1 p.2
    _ = 2 * (n : ℝ) ^ 2 * Real.exp (-u) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]; ring
    _ ≤ 2 * (n : ℝ) ^ 2 * (1 / u) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ ≤ 2 * (n : ℝ) ^ 2 * (δ / (6 * (n : ℝ) ^ 2)) := by
        have h1u : 1 / u ≤ δ / (6 * (n : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ hu_pos (by positivity)]
          have hu' : 6 * (n : ℝ) ^ 2 ≤ u * δ := (div_le_iff₀ hδ_pos).mp hu_ge
          linarith
        exact mul_le_mul_of_nonneg_left h1u (by positivity)
    _ = δ / 3 := by
        have hn_ne : (n : ℝ) ^ 2 ≠ 0 := (sq_pos_of_pos hn_pos).ne'; field_simp; ring

private lemma gaussianReal_real_abs_le_le (τ : ℝ) (hτ : 0 ≤ τ) :
    (ProbabilityTheory.gaussianReal 0 1).real {z : ℝ | |z| ≤ τ} ≤ (5 / 6) * τ := by
  have hset : {z : ℝ | |z| ≤ τ} = Set.Icc (-τ) τ := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_Icc]; exact abs_le
  rw [hset, measureReal_def,
    ProbabilityTheory.gaussianReal_apply_eq_integral 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
      (Set.Icc (-τ) τ),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun z _ ↦
      ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z)]
  have hpdf_le : ∀ z : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 z ≤ (√(2 * Real.pi))⁻¹ :=
    fun z ↦ by
      rw [ProbabilityTheory.gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      have hexp : Real.exp (-z ^ 2 / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z])
      have hsqrt_nonneg : 0 ≤ (√(2 * Real.pi))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
      nlinarith
  have hint_mono :
      ∫ z in Set.Icc (-τ) τ, ProbabilityTheory.gaussianPDFReal 0 1 z ≤
        ∫ _z in Set.Icc (-τ) τ, (√(2 * Real.pi))⁻¹ :=
    setIntegral_mono_on (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
      (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc
      fun z _ ↦ hpdf_le z
  have hconst_int :
      ∫ _z in Set.Icc (-τ) τ, (√(2 * Real.pi))⁻¹ = 2 * τ * (√(2 * Real.pi))⁻¹ := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]; ring
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hsqrt_pos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have h12 : 12 ≤ 5 * √(2 * Real.pi) := by
    have hsq : 12 ^ 2 ≤ (5 * √(2 * Real.pi)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]; linarith
    nlinarith [Real.sqrt_nonneg (2 * Real.pi)]
  have hinv_le : 2 * (√(2 * Real.pi))⁻¹ ≤ 5 / 6 := by
    rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ hsqrt_pos (by norm_num)]; linarith
  calc
    ∫ z in Set.Icc (-τ) τ, ProbabilityTheory.gaussianPDFReal 0 1 z
      ≤ 2 * τ * (√(2 * Real.pi))⁻¹ := hint_mono.trans_eq hconst_int
    _ = τ * (2 * (√(2 * Real.pi))⁻¹) := by ring
    _ ≤ τ * (5 / 6) := mul_le_mul_of_nonneg_left hinv_le hτ
    _ = (5 / 6) * τ := by ring

/-- Under `𝒩(0, I_d)` hidden weight columns, the near-boundary neuron fraction event `ℰ_3` fails
with probability at most `δ / 3`. -/
theorem prob_not_goodEvent3_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d m n : ℕ} (hn : 0 < n) (hm : 0 < m)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin n, ‖x i‖ = 1)
    {δ lam0 κ M : ℝ} (hδ_pos : 0 < δ) (hlam0_pos : 0 < lam0) (hκ : 0 < κ) (hM : 0 < M)
    {W₀ : Ω → Matrix (Fin d) (Fin m) ℝ} (hW₀_meas : Measurable W₀)
    (hW₀_law : ∀ r : Fin m,
      ProbabilityTheory.HasLaw (fun ω ↦ colVec (W₀ ω) r)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    P.real {ω | ¬ goodEvent3 m n x δ lam0 κ M (W₀ ω)} ≤ δ / 3 := by
  let τ : ℝ := δ * κ ^ 2 * lam0 / (1620 * M ^ 2 * (n : ℝ))
  let θ : ℝ := κ ^ 2 * lam0 / (648 * M ^ 2)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hτ_nonneg : 0 ≤ τ := by positivity
  have hθ_pos : 0 < θ := by positivity
  let ind : Fin n → Fin m → Ω → ℝ := fun i r ω ↦
    if |⟪colVec (W₀ ω) r, x i⟫_ℝ| ≤ τ then 1 else 0
  have hind_set_meas : ∀ (i : Fin n) (r : Fin m),
      MeasurableSet {ω | |⟪colVec (W₀ ω) r, x i⟫_ℝ| ≤ τ} := fun i r ↦
    measurableSet_le (continuous_norm.measurable.comp
      ((measurable_inner_const (x i)).comp ((measurable_colVec_matrix r).comp hW₀_meas)))
      measurable_const
  have hind_eq : ∀ (i : Fin n) (r : Fin m),
      ind i r = ({ω | |⟪colVec (W₀ ω) r, x i⟫_ℝ| ≤ τ}).indicator (fun _ ↦ (1 : ℝ)) := fun i r ↦ by
    funext ω; simp [ind, Set.indicator_apply]
  have hind_int : ∀ (i : Fin n) (r : Fin m), Integrable (ind i r) P := fun i r ↦ by
    rw [hind_eq i r]; exact (integrable_const (1 : ℝ)).indicator (hind_set_meas i r)
  have hind_exp : ∀ (i : Fin n) (r : Fin m), ∫ ω, ind i r ω ∂P ≤ (5 / 6) * τ := fun i r ↦ by
    rw [hind_eq i r, integral_indicator (hind_set_meas i r),
      setIntegral_const, smul_eq_mul, mul_one]
    have hlaw_inner : ProbabilityTheory.HasLaw (fun ω ↦ ⟪colVec (W₀ ω) r, x i⟫_ℝ)
        (ProbabilityTheory.gaussianReal 0 1) P :=
      (hasLaw_inner_stdGaussian (hx i)).fun_comp (hW₀_law r)
    have hset_meas : MeasurableSet {z : ℝ | |z| ≤ τ} := by
      have heq : {z : ℝ | |z| ≤ τ} = Set.Icc (-τ) τ := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_Icc]; exact abs_le
      rw [heq]; exact measurableSet_Icc
    rw [hlaw_inner.measureReal_eq hset_meas]
    exact gaussianReal_real_abs_le_le τ hτ_nonneg
  let S : Ω → ℝ := fun ω ↦ (1 / (m : ℝ)) * ∑ i : Fin n, ∑ r : Fin m, ind i r ω
  have hS_int : Integrable S P :=
    (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun r _ ↦ hind_int i r).const_mul _
  have hS_nonneg : 0 ≤ᵐ[P] S := Filter.Eventually.of_forall fun ω ↦ by
    dsimp only [S]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun r _ ↦ ?_)
    dsimp only [ind]; split_ifs <;> norm_num
  have hS_exp : ∫ ω, S ω ∂P ≤ (δ / 3) * θ := by
    dsimp only [S]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun r _ ↦ hind_int i r]
    have hsum_le : (∑ i : Fin n, ∫ ω, ∑ r : Fin m, ind i r ω ∂P) ≤
        (n : ℝ) * ((m : ℝ) * ((5 / 6) * τ)) := by
      calc
        (∑ i : Fin n, ∫ ω, ∑ r : Fin m, ind i r ω ∂P)
          = ∑ i : Fin n, ∑ r : Fin m, ∫ ω, ind i r ω ∂P :=
            Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun r _ ↦ hind_int i r
        _ ≤ ∑ _i : Fin n, ∑ _r : Fin m, ((5 / 6) * τ) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun r _ ↦ hind_exp i r
        _ = (n : ℝ) * ((m : ℝ) * ((5 / 6) * τ)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      (1 / (m : ℝ)) * ∑ i : Fin n, ∫ ω, ∑ r : Fin m, ind i r ω ∂P
        ≤ (1 / (m : ℝ)) * ((n : ℝ) * ((m : ℝ) * ((5 / 6) * τ))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (δ / 3) * θ := by
          dsimp only [τ, θ]
          have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
          have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
          have hM_ne : M ≠ 0 := hM.ne'
          field_simp; ring
  have hsub : {ω | ¬ goodEvent3 m n x δ lam0 κ M (W₀ ω)} ⊆ {ω | θ ≤ S ω} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, goodEvent3_def, not_le] at hω
    exact hω.le
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hS_nonneg hS_int θ
  calc
    P.real {ω | ¬ goodEvent3 m n x δ lam0 κ M (W₀ ω)}
      ≤ P.real {ω | θ ≤ S ω} := measureReal_mono hsub
    _ ≤ (∫ ω, S ω ∂P) / θ := (le_div_iff₀' hθ_pos).mpr hmarkov
    _ ≤ ((δ / 3) * θ) / θ := div_le_div_of_nonneg_right hS_exp hθ_pos.le
    _ = δ / 3 := mul_div_cancel_right₀ (δ / 3) hθ_pos.ne'

private lemma continuous_opNorm {n : ℕ} :
    Continuous (opNorm : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
  have heq : (opNorm : Matrix (Fin n) (Fin n) ℝ → ℝ) =
      fun A : Matrix (Fin n) (Fin n) ℝ ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := by
    funext A; rfl
  rw [heq]
  exact (continuous_norm (E := EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))).comp
    Matrix.continuous_toEuclideanCLM

private lemma measurableSet_goodEvent {Ω : Type*} [MeasurableSpace Ω] {d m n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin n)}
    {R₀ α δ lam0 κ M : ℝ} {a : Ω → Fin m → ℝ} {W₀ : Ω → Matrix (Fin d) (Fin m) ℝ}
    (ha_meas : Measurable a) (hW₀_meas : Measurable W₀) :
    MeasurableSet {ω | goodEvent m n (a ω) x y R₀ α δ lam0 κ M (W₀ ω)} := by
  have hnet_meas : Measurable (fun ω ↦ netOutput m n (a ω) x (W₀ ω)) := by
    refine (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
    simp_rw [netEval_def]
    refine measurable_const.mul (Finset.measurable_sum _ fun r _ ↦ ?_)
    exact ((measurable_pi_apply r).comp ha_meas).mul
      (continuous_relu.measurable.comp
        ((measurable_inner_const (x i)).comp ((measurable_colVec_matrix r).comp hW₀_meas)))
  have h1 : MeasurableSet {ω | goodEvent1 m n (a ω) x y R₀ (W₀ ω)} := by
    simp_rw [goodEvent1_def, residual_def]
    exact measurableSet_le
      (continuous_norm.measurable.comp (measurable_const.sub hnet_meas)) measurable_const
  have hntk_entry_meas : ∀ i j : Fin n,
      Measurable (fun ω ↦ ntkMatrix m n (a ω) x (W₀ ω) i j) := fun i j ↦ by
    simp_rw [ntkMatrix_apply]
    refine measurable_const.mul (Finset.measurable_sum _ fun r _ ↦ ?_)
    exact (((((measurable_pi_apply r).comp ha_meas).pow_const 2).mul
      (measurable_reluDeriv.comp
        ((measurable_inner_const (x i)).comp ((measurable_colVec_matrix r).comp hW₀_meas)))).mul
      (measurable_reluDeriv.comp
        ((measurable_inner_const (x j)).comp
          ((measurable_colVec_matrix r).comp hW₀_meas)))).mul_const _
  have hntk_sub_meas :
      Measurable (fun ω ↦ ntkMatrix m n (a ω) x (W₀ ω) - α ^ 2 • hInfMatrix x) := by
    refine Matrix.measurable_iff.mpr fun i j ↦ ?_
    simp only [Matrix.sub_apply]
    exact (hntk_entry_meas i j).sub measurable_const
  have h2 : MeasurableSet {ω | goodEvent2 m n (a ω) x α lam0 (W₀ ω)} := by
    simp_rw [goodEvent2_def]
    exact measurableSet_le (continuous_opNorm.measurable.comp hntk_sub_meas) measurable_const
  have h3 : MeasurableSet {ω | goodEvent3 m n x δ lam0 κ M (W₀ ω)} := by
    simp_rw [goodEvent3_def]
    refine measurableSet_le (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      Finset.measurable_sum _ fun r _ ↦ ?_)) measurable_const
    have hcond : MeasurableSet
        {ω | |⟪colVec (W₀ ω) r, x i⟫_ℝ| ≤ δ * κ ^ 2 * lam0 / (1620 * M ^ 2 * (n : ℝ))} :=
      measurableSet_le (continuous_norm.measurable.comp
        ((measurable_inner_const (x i)).comp ((measurable_colVec_matrix r).comp hW₀_meas)))
        measurable_const
    exact Measurable.ite hcond measurable_const measurable_const
  have heq : {ω | goodEvent m n (a ω) x y R₀ α δ lam0 κ M (W₀ ω)} =
      {ω | goodEvent1 m n (a ω) x y R₀ (W₀ ω)} ∩
        ({ω | goodEvent2 m n (a ω) x α lam0 (W₀ ω)} ∩
          {ω | goodEvent3 m n x δ lam0 κ M (W₀ ω)}) := by
    ext ω; simp [goodEvent_def]
  rw [heq]
  exact h1.inter (h2.inter h3)

/-- **Lemma B.1** (`\label{lem:muon_initialization}`): under the width condition
`\eqref{eq:muon_width}`, the combined good initialization event `ℰ = ℰ_1 ∩ ℰ_2 ∩ ℰ_3` holds
with probability at least `1 - δ`. -/
theorem prob_goodEvent_ge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d m n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin n)}
    {R₀ α δ lam0 κ M : ℝ}
    (hn : 0 < n) (hx : ∀ i : Fin n, ‖x i‖ = 1) (hα : 0 < α)
    (hlam0_pos : 0 < lam0) (hlam0_eq : lam0 = minEigenvalue (hInfMatrix_isHermitian x) hn)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hκ : 0 < κ) (hM : 0 < M) (hκM : κ ≤ M)
    (hR₀ : R₀ = initResidualBound n (‖y‖ ^ 2) α δ)
    (hm : widthThreshold n (‖y‖ ^ 2) α δ lam0 κ M ≤ (m : ℝ))
    {a : Ω → Fin m → ℝ} {W₀ : Ω → Matrix (Fin d) (Fin m) ℝ}
    (ha_meas : Measurable a) (hW₀_meas : Measurable W₀)
    (ha_indep : ProbabilityTheory.iIndepFun (fun r ω ↦ a ω r) P)
    (hW₀_indep : ProbabilityTheory.iIndepFun (fun r ω ↦ colVec (W₀ ω) r) P)
    (haW₀_indep : ProbabilityTheory.IndepFun a W₀ P)
    (ha_law : ∀ r : Fin m, ProbabilityTheory.HasLaw (fun ω ↦ a ω r) (unifSign α) P)
    (hW₀_law : ∀ r : Fin m,
      ProbabilityTheory.HasLaw (fun ω ↦ colVec (W₀ ω) r)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    1 - δ ≤ P.real {ω | goodEvent m n (a ω) x y R₀ α δ lam0 κ M (W₀ ω)} := by
  have hm_pos : 0 < m := Nat.cast_pos.mp
    (lt_of_lt_of_le (widthThreshold_pos hn (sq_nonneg ‖y‖) hα hδ_pos hlam0_pos hκ hM) hm)
  have h1 := prob_not_goodEvent1_le P hn hm_pos hx y hα hδ_pos hR₀ ha_meas hW₀_meas
    ha_indep haW₀_indep ha_law hW₀_law
  have h2 := prob_not_goodEvent2_le P hn hx (sq_nonneg ‖y‖) hα hlam0_pos hlam0_eq hδ_pos
    hδ_lt hκ hM hκM hm hW₀_meas hW₀_indep ha_law hW₀_law
  have h3 := prob_not_goodEvent3_le P hn hm_pos hx hδ_pos hlam0_pos hκ hM hW₀_meas hW₀_law
  let E := {ω | goodEvent m n (a ω) x y R₀ α δ lam0 κ M (W₀ ω)}
  have hcompl_sub : Eᶜ ⊆
      {ω | ¬ goodEvent1 m n (a ω) x y R₀ (W₀ ω)} ∪
        ({ω | ¬ goodEvent2 m n (a ω) x α lam0 (W₀ ω)} ∪
          {ω | ¬ goodEvent3 m n x δ lam0 κ M (W₀ ω)}) := by
    intro ω hω
    simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, goodEvent_def, not_and_or,
      Set.mem_union] at hω ⊢
    rcases hω with hω1 | hω2 | hω3
    · exact Or.inl hω1
    · exact Or.inr (Or.inl hω2)
    · exact Or.inr (Or.inr hω3)
  have hcompl_le : P.real Eᶜ ≤ δ := by
    calc
      P.real Eᶜ
        ≤ P.real ({ω | ¬ goodEvent1 m n (a ω) x y R₀ (W₀ ω)} ∪
            ({ω | ¬ goodEvent2 m n (a ω) x α lam0 (W₀ ω)} ∪
              {ω | ¬ goodEvent3 m n x δ lam0 κ M (W₀ ω)})) := measureReal_mono hcompl_sub
      _ ≤ P.real {ω | ¬ goodEvent1 m n (a ω) x y R₀ (W₀ ω)} +
            P.real ({ω | ¬ goodEvent2 m n (a ω) x α lam0 (W₀ ω)} ∪
              {ω | ¬ goodEvent3 m n x δ lam0 κ M (W₀ ω)}) := measureReal_union_le _ _
      _ ≤ P.real {ω | ¬ goodEvent1 m n (a ω) x y R₀ (W₀ ω)} +
            (P.real {ω | ¬ goodEvent2 m n (a ω) x α lam0 (W₀ ω)} +
              P.real {ω | ¬ goodEvent3 m n x δ lam0 κ M (W₀ ω)}) :=
          add_le_add_right (measureReal_union_le _ _) _
      _ ≤ δ / 3 + (δ / 3 + δ / 3) := add_le_add h1 (add_le_add h2 h3)
      _ = δ := by ring
  have hmeas_E : MeasurableSet E := measurableSet_goodEvent ha_meas hW₀_meas
  have hcompl_eq : P.real Eᶜ = 1 - P.real E := probReal_compl_eq_one_sub hmeas_E
  linarith

/-- High-probability lower bound `1 - δ` for the combined good initialization event on the
canonical product initialization space `(CanonicalInitSpace d m, canonicalInitMeasure d m α)`. -/
theorem prob_goodEvent_canonicalInitMeasure_ge {d m n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin n)}
    {R₀ α δ lam0 κ M : ℝ}
    (hn : 0 < n) (hx : ∀ i : Fin n, ‖x i‖ = 1) (hα : 0 < α)
    (hlam0_pos : 0 < lam0) (hlam0_eq : lam0 = minEigenvalue (hInfMatrix_isHermitian x) hn)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hκ : 0 < κ) (hM : 0 < M) (hκM : κ ≤ M)
    (hR₀ : R₀ = initResidualBound n (‖y‖ ^ 2) α δ)
    (hm : widthThreshold n (‖y‖ ^ 2) α δ lam0 κ M ≤ (m : ℝ)) :
    1 - δ ≤ (canonicalInitMeasure d m α).real
      {ω | goodEvent m n (canonicalA d m ω) x y R₀ α δ lam0 κ M (canonicalW₀ d m ω)} :=
  prob_goodEvent_ge (canonicalInitMeasure d m α) hn hx hα hlam0_pos hlam0_eq hδ_pos hδ_lt
    hκ hM hκM hR₀ hm (measurable_canonicalA d m) (measurable_canonicalW₀ d m)
    (iIndepFun_canonicalA_coord d m α) (iIndepFun_colVec_canonicalW₀ d m α)
    (indepFun_canonicalA_canonicalW₀ d m α) (hasLaw_canonicalA_coord d m α)
    (hasLaw_colVec_canonicalW₀ d m α)

end InitializationEvent

end Papers.arxiv_2610_03306
