module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Valerio Lucarini,
   "Ruelle--Pollicott Theory for Metastable Systems: A Unified Framework for Tipping
   Transitions", arXiv:2609.02614 (v1), https://arxiv.org/abs/2609.02614. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02614.NonNormalCounterexample
public import TauCeti.Probability.Distributions.Gaussian.Density
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Genuine 2D Gaussian OU Measure, Kolmogorov Generator `K_κ`, and Hermite-1 Index Bridge

Formalizes the genuine `L²(𝒩(0, Σ_κ))` realization of the 2D non-normal Ornstein--Uhlenbeck
model (Section 4.1 & Section 4.4, `eq:index_linear_observables` / Eq. 58 / Eq. 62) of Chekroun
and Lucarini (`arXiv:2609.02614v1`):

1. **Stationary Gaussian law `gaussianOUMeasure`**: `𝒩(0, Σ_κ)` with positive smooth density
   `gaussianOUDensity`, `IsOpenPosMeasure`, and exact Fokker--Planck stationarity `ℒ_κ ρ_κ = 0`.
2. **Compactly supported Euclidean IBP & `L²(𝒩(0, Σ_κ))` OU generator `ouGenerator`**: constructs
   `ouGenerator δ κ α hδ hκ hα : Lp ℂ 2 (gaussianOUMeasure δ κ α) →ₗ.[ℂ] Lp ℂ 2 ...` via
   `complexDiffusionGen` on `ContDiff ℝ 2` observables, proves `∫ (K_κ φ) dμ_κ = 0` and
   `dirichletForm ... (ouGenerator ...) φ = δ ∫ ‖∇φ‖² dμ_κ` for `C²_c`, and shows constants lie in
   the kernel.
3. **Unbounded Hermite-1 linear observables & `rpNonNormalityIndex` bridge**: proves that
   `ouLinearObs δ κ α c` (`x ↦ ⟨c, x⟩`) belongs to `(ouGenerator ...).domain` with action
   `K_κ ⟨c, ·⟩ = ⟨A_κᵀ c, ·⟩`, derives the Hermite-1 eigenmodes `K_κ ψ_± = λ_± ψ_±`, proves the
   Gaussian Dirichlet identity `ℰ(⟨c, ·⟩, ⟨c, ·⟩) = δ |c|²` by Lyapunov symmetry, and equates
   `rpNonNormalityIndex (gaussianOUMeasure δ κ α) (ouGenerator ...) (rpGapOU α) (ouLinearObs ...)`
   to `nonNormalityIndexOU δ κ α c` without external generator or Dirichlet hypotheses.

All statements and proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory Real
open scoped Real InnerProductSpace

namespace Papers.arxiv_2609_02614

section GaussianMeasureAndFokkerPlanck

/-- **Genuine 2D stationary Gaussian measure** `μ_κ = 𝒩(0, Σ_κ)` on `EuclideanSpace ℝ (Fin 2)`
for the non-normal OU process (Sec. 4.1). -/
def gaussianOUMeasure (δ κ α : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ProbabilityTheory.multivariateGaussian 0 (stationaryCov δ κ α)

theorem gaussianOUMeasure_def (δ κ α : ℝ) :
    gaussianOUMeasure δ κ α = ProbabilityTheory.multivariateGaussian 0 (stationaryCov δ κ α) := by
  rw [gaussianOUMeasure]

instance instIsProbabilityMeasureGaussianOUMeasure (δ κ α : ℝ) :
    IsProbabilityMeasure (gaussianOUMeasure δ κ α) := by
  rw [gaussianOUMeasure_def]; infer_instance

/-- **Explicit Gaussian stationary density** `ρ_κ` on `ℝ²` (`multivariateGaussianPDFReal`). -/
def gaussianOUDensity (δ κ α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal 0 (stationaryCov δ κ α) x

theorem gaussianOUDensity_def (δ κ α : ℝ) :
    gaussianOUDensity δ κ α =
      TauCeti.Probability.multivariateGaussianPDFReal 0 (stationaryCov δ κ α) := by
  funext x; rw [gaussianOUDensity]

theorem gaussianOUDensity_pos {δ κ α : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0) (hα : 1 < α)
    (x : EuclideanSpace ℝ (Fin 2)) : 0 < gaussianOUDensity δ κ α x := by
  rw [gaussianOUDensity_def]
  exact TauCeti.Probability.multivariateGaussianPDFReal_pos
    (stationaryCov_posDef hδ hκ hα).det_pos 0 x

/-- `gaussianOUMeasure` has Lebesgue density `gaussianOUDensity` for `δ > 0, κ ≠ 0, α > 1`. -/
theorem gaussianOUMeasure_eq_withDensity {δ κ α : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0) (hα : 1 < α) :
    gaussianOUMeasure δ κ α =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianOUDensity δ κ α x)) := by
  rw [gaussianOUMeasure_def, gaussianOUDensity_def,
    TauCeti.Probability.multivariateGaussian_eq_withDensity (stationaryCov_posDef hδ hκ hα) 0,
    TauCeti.Probability.multivariateGaussianPDF_def]

/-- `gaussianOUMeasure δ κ α` gives positive mass to every nonempty open subset of `ℝ²`. -/
theorem isOpenPosMeasure_gaussianOUMeasure {δ κ α : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0) (hα : 1 < α) :
    (gaussianOUMeasure δ κ α).IsOpenPosMeasure := by
  rw [gaussianOUMeasure_eq_withDensity hδ hκ hα]
  have hm : Measurable (gaussianOUDensity δ κ α) := by
    rw [gaussianOUDensity_def]
    exact TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 (stationaryCov δ κ α)
  exact (MeasureTheory.absolutelyContinuous_withDensity_ofReal hm.aemeasurable
    (ae_of_all _ fun x ↦ gaussianOUDensity_pos hδ hκ hα x)).isOpenPosMeasure

private lemma contDiff_gaussianOUDensity (δ κ α : ℝ) :
    ContDiff ℝ 2 (gaussianOUDensity δ κ α) := by
  rw [gaussianOUDensity_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
  let q : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ -⟪x - 0, Matrix.toEuclideanCLM (𝕜 := ℝ) (stationaryCov δ κ α)⁻¹ (x - 0)⟫_ℝ / 2
  have hT : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) (stationaryCov δ κ α)⁻¹ (x - 0)) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (stationaryCov δ κ α)⁻¹).contDiff.comp
      (contDiff_id.sub contDiff_const)
  have hq : ContDiff ℝ 2 q :=
    (((contDiff_id.sub contDiff_const).inner ℝ hT).neg).div_const 2
  have hq_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      -⟪x - 0, (stationaryCov δ κ α)⁻¹.toEuclideanLin (x - 0)⟫_ℝ / 2) = q := funext fun x ↦ by
    have hl : (stationaryCov δ κ α)⁻¹.toEuclideanLin (x - 0) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (stationaryCov δ κ α)⁻¹ (x - 0) :=
      (LinearMap.congr_fun
        (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (stationaryCov δ κ α)⁻¹) (x - 0)).symm
    dsimp only [q]; rw [hl]
  simp_rw [fun x ↦ congrFun hq_eq x]
  exact contDiff_const.mul hq.exp

private lemma isSymm_stationaryCov_inv (δ κ α : ℝ) : (stationaryCov δ κ α)⁻¹.IsSymm := by
  have hS := stationaryCov_isSymm δ κ α
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hS.eq]

private lemma inv_mul_trace_lyapunov {δ κ α : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0) (hα : 1 < α) :
    let A := nonNormalDrift κ α
    let M := (stationaryCov δ κ α)⁻¹
    (A 0 0 + A 1 1) + δ * (M 0 0 + M 1 1) = 0 := by
  intro A M
  set S := stationaryCov δ κ α
  have hunit : IsUnit S.det := (stationaryCov_posDef hδ hκ hα).det_pos.ne'.isUnit
  have hMS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hunit
  have hSM : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hunit
  have hlyap := congrArg (fun X ↦ (S⁻¹ * X).trace) (stationaryCov_lyapunov δ hκ hα)
  simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_add, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul] at hlyap
  have htr1 : (S⁻¹ * (nonNormalDrift κ α * S)).trace = (nonNormalDrift κ α).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hSM, Matrix.one_mul]
  have htr2 : (S⁻¹ * (S * (nonNormalDrift κ α)ᵀ)).trace = (nonNormalDrift κ α).trace := by
    rw [← Matrix.mul_assoc, hMS, Matrix.one_mul, Matrix.trace_transpose]
  rw [htr1, htr2, ← two_mul] at hlyap
  have htr_eq : (nonNormalDrift κ α).trace + δ * S⁻¹.trace = 0 := by linarith
  simpa [A, M, Matrix.trace, Fin.sum_univ_two] using htr_eq

private lemma inv_quad_lyapunov {δ κ α : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0) (hα : 1 < α)
    (v : Fin 2 → ℝ) :
    let A := nonNormalDrift κ α
    let M := (stationaryCov δ κ α)⁻¹
    (M *ᵥ v) ⬝ᵥ (A *ᵥ v) + δ * ((M *ᵥ v) ⬝ᵥ (M *ᵥ v)) = 0 := by
  intro A M
  set S := stationaryCov δ κ α
  have hunit : IsUnit S.det := (stationaryCov_posDef hδ hκ hα).det_pos.ne'.isUnit
  let w : Fin 2 → ℝ := S⁻¹ *ᵥ v
  have hSw : S *ᵥ w = v := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hunit, Matrix.one_mulVec]
  have hsym : w ⬝ᵥ ((S * (nonNormalDrift κ α)ᵀ) *ᵥ w) =
      w ⬝ᵥ ((nonNormalDrift κ α * S) *ᵥ w) := by
    have htr : (nonNormalDrift κ α * S)ᵀ = S * (nonNormalDrift κ α)ᵀ := by
      rw [Matrix.transpose_mul, (stationaryCov_isSymm δ κ α).eq]
    rw [← htr, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hly := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ w ⬝ᵥ (X *ᵥ w))
    (stationaryCov_lyapunov δ hκ hα)
  rw [Matrix.add_mulVec, dotProduct_add, hsym, ← two_mul, Matrix.neg_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_neg, dotProduct_smul, smul_eq_mul] at hly
  have hvA : nonNormalDrift κ α *ᵥ v = (nonNormalDrift κ α * S) *ᵥ w := by
    conv_lhs => rw [← hSw]
    rw [Matrix.mulVec_mulVec]
  have hlhs : (M *ᵥ v) ⬝ᵥ (A *ᵥ v) = w ⬝ᵥ ((nonNormalDrift κ α * S) *ᵥ w) := by
    change w ⬝ᵥ (nonNormalDrift κ α *ᵥ v) = _
    rw [hvA]
  have hnorm : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = w ⬝ᵥ w := rfl
  rw [hlhs, hnorm]
  linarith

private lemma eucPartial_inv_quad (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.IsSymm)
    (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    eucPartial k (fun y : EuclideanSpace ℝ (Fin 2) ↦
      -(⟪y - 0, M.toEuclideanLin (y - 0)⟫_ℝ) / 2) x = -(M *ᵥ x.ofLp) k := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  have hfderiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪y, T y⟫_ℝ)
      ((2 : ℝ) • (innerSL ℝ (T x))) x := by
    have hid := hasFDerivAt_id (𝕜 := ℝ) x
    have hT := T.hasFDerivAt (x := x)
    have hprod := hid.inner ℝ hT
    refine hprod.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, id_eq, fderivInnerCLM_apply,
      smul_apply, smul_eq_mul, innerSL_apply_apply]
    have hsym_v : ⟪x, T v⟫_ℝ = ⟪T x, v⟫_ℝ := by
      dsimp only [T]
      rw [Matrix.inner_toEuclideanCLM, Matrix.dotProduct_mulVec,
        show x.ofLp ᵥ* M = M *ᵥ x.ofLp from by rw [← Matrix.vecMul_transpose, hM.eq],
        dotProduct_comm, real_inner_comm, Matrix.inner_toEuclideanCLM]
    rw [hsym_v, real_inner_comm v (T x), two_mul]
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      -(⟪y - 0, M.toEuclideanLin (y - 0)⟫_ℝ) / 2) =
      fun y ↦ -(1 / 2 : ℝ) * ⟪y, T y⟫_ℝ := funext fun y ↦ by
    have hl : M.toEuclideanLin y = T y :=
      (LinearMap.congr_fun (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin M) y).symm
    rw [sub_zero, hl]; ring
  rw [hfun, eucPartial_apply, (hfderiv.const_mul (-(1 / 2 : ℝ))).fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  dsimp only [T]
  rw [real_inner_comm, Matrix.inner_toEuclideanCLM, dotProduct, Fin.sum_univ_two]
  fin_cases k <;> simp [EuclideanSpace.single]

/-- **2D non-normal OU drift field** `x ↦ A_κ x` on `EuclideanSpace ℝ (Fin 2)`. -/
def ouDrift (κ α : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm (nonNormalDrift κ α *ᵥ y.ofLp)

theorem ouDrift_def (κ α : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    ouDrift κ α y = (EuclideanSpace.equiv (Fin 2) ℝ).symm (nonNormalDrift κ α *ᵥ y.ofLp) := by
  rw [ouDrift]

private lemma contDiff_ouDrift (κ α : ℝ) : ContDiff ℝ 1 (ouDrift κ α) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (nonNormalDrift κ α)
  have hL : ouDrift κ α = L := funext fun y ↦ rfl
  rw [hL]; exact L.contDiff

/-- **Stationarity of `𝒩(0, Σ_κ)` under the 2D non-normal Fokker--Planck operator**
(Eqs. 51, 64): `ℒ_κ ρ_κ = 0` pointwise on `ℝ²`. -/
theorem fokkerPlanckOp_ou_gaussian {δ κ α : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0) (hα : 1 < α)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fokkerPlanckOp (ouDrift κ α) (Real.sqrt (2 * δ)) (fun _ ↦ 1) (gaussianOUDensity δ κ α) x =
      0 := by
  set F := ouDrift κ α
  set ρ := gaussianOUDensity δ κ α
  set S := stationaryCov δ κ α
  set M := S⁻¹
  set A := nonNormalDrift κ α
  have hM : M.IsSymm := isSymm_stationaryCov_inv δ κ α
  let C₀ : ℝ := (2 * π) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  let q : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ -(⟪y - 0, M.toEuclideanLin (y - 0)⟫_ℝ) / 2
  have hρ_eq : ρ = fun y ↦ C₀ * Real.exp (q y) := funext fun y ↦ by
    dsimp only [ρ, C₀, q, M, S]
    rw [gaussianOUDensity_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hq_diff : Differentiable ℝ q := by
    have hT : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) M (y - 0)) :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M).contDiff.comp (contDiff_id.sub contDiff_const)
    have h2 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦
        -(⟪y - 0, Matrix.toEuclideanCLM (𝕜 := ℝ) M (y - 0)⟫_ℝ) / 2) :=
      (((contDiff_id.sub contDiff_const).inner ℝ hT).neg).div_const 2
    have hq_eq : q = fun y : EuclideanSpace ℝ (Fin 2) ↦
        -(⟪y - 0, Matrix.toEuclideanCLM (𝕜 := ℝ) M (y - 0)⟫_ℝ) / 2 := funext fun y ↦ by
      have hl : M.toEuclideanLin (y - 0) = Matrix.toEuclideanCLM (𝕜 := ℝ) M (y - 0) :=
        (LinearMap.congr_fun (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin M) (y - 0)).symm
      dsimp only [q]; rw [hl]
    rw [hq_eq]
    exact h2.differentiable two_ne_zero
  have hρ_part : ∀ k : Fin 2, ∀ y, eucPartial k ρ y = -(M *ᵥ y.ofLp) k * ρ y := fun k y ↦ by
    have hc : ρ = fun z ↦ C₀ * Real.exp (q z) := hρ_eq
    have hdiff_e : DifferentiableAt ℝ (fun t ↦ C₀ * Real.exp t) (q y) :=
      Real.differentiableAt_exp.const_mul C₀
    have hderiv_e : deriv (fun t : ℝ ↦ C₀ * Real.exp t) (q y) = C₀ * Real.exp (q y) :=
      ((Real.hasDerivAt_exp (q y)).const_mul C₀).deriv
    rw [hc, eucPartial_comp_scalar k hdiff_e (hq_diff y), hderiv_e,
      eucPartial_inv_quad M hM k y]
    dsimp only; ring
  let mkMLin : ∀ k : Fin 2, EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun k ↦
    { toFun := fun z ↦ -(M *ᵥ z.ofLp) k
      map_add' := fun u v ↦ by simp [Matrix.mulVec_add]; ring
      map_smul' := fun r u ↦ by simp [Matrix.mulVec_smul]
      cont := by
        change Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ -(∑ j : Fin 2, M k j * z j)
        fun_prop }
  have hM_part : ∀ k : Fin 2, ∀ y,
      eucPartial k (fun z : EuclideanSpace ℝ (Fin 2) ↦ -(M *ᵥ z.ofLp) k) y = -M k k := by
    intro k y
    change eucPartial k (mkMLin k) y = -M k k
    rw [eucPartial_apply, (mkMLin k).hasFDerivAt.fderiv]
    change -(M *ᵥ (EuclideanSpace.single k (1 : ℝ)).ofLp) k = -M k k
    simp [Matrix.mulVec, dotProduct]
  have hρ_hess : ∀ k : Fin 2, eucHessian k k ρ x = (-M k k + (M *ᵥ x.ofLp) k ^ 2) * ρ x := by
    intro k
    rw [eucHessian_apply, show eucPartial k ρ = fun y ↦ -(M *ᵥ y.ofLp) k * ρ y from
      funext (hρ_part k)]
    have h1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(M *ᵥ y.ofLp) k) x :=
      (mkMLin k).differentiableAt
    have h2 : DifferentiableAt ℝ ρ x := (contDiff_gaussianOUDensity δ κ α).differentiable
      two_ne_zero x
    rw [eucPartial_mul k h1 h2, hM_part k x, hρ_part k x]; ring
  have hhess_off : ∀ i j : Fin 2, i ≠ j →
      eucHessian i j (fun y ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j * ρ y) x = 0 := by
    intro i j hij
    have h0 : (1 : Matrix (Fin 2) (Fin 2) ℝ) i j = 0 := Matrix.one_apply_ne hij
    have hz : (eucPartial j fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) = fun _ ↦ 0 :=
      funext fun y ↦ by rw [eucPartial_apply, (hasFDerivAt_const (0 : ℝ) y).fderiv]; simp
    rw [eucHessian_apply,
      show (fun y ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j * ρ y) = fun _ ↦ 0 from
        funext fun y ↦ by rw [h0, zero_mul],
      hz, eucPartial_apply, (hasFDerivAt_const (0 : ℝ) x).fderiv]
    simp
  have hdiv_eq : eucDiv (fun y ↦ ρ y • F y) x =
      ((A 0 0 + A 1 1) - (M *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ x.ofLp)) * ρ x := by
    let mkFLin : ∀ k : Fin 2, EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun k ↦
      { toFun := fun z ↦ F z k
        map_add' := fun u v ↦ by
          change (A *ᵥ (u + v).ofLp) k = (A *ᵥ u.ofLp) k + (A *ᵥ v.ofLp) k
          simp [Matrix.mulVec_add]
        map_smul' := fun r u ↦ by
          change (A *ᵥ (r • u).ofLp) k = r * (A *ᵥ u.ofLp) k
          simp [Matrix.mulVec_smul]
        cont := by
          change Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ ∑ j : Fin 2, A k j * z j
          fun_prop }
    have hF_part : ∀ k : Fin 2,
        eucPartial k (fun z : EuclideanSpace ℝ (Fin 2) ↦ F z k) x = A k k := by
      intro k
      change eucPartial k (mkFLin k) x = A k k
      rw [eucPartial_apply, (mkFLin k).hasFDerivAt.fderiv]
      change (A *ᵥ (EuclideanSpace.single k (1 : ℝ)).ofLp) k = A k k
      simp [Matrix.mulVec, dotProduct]
    rw [eucDiv_apply, Fin.sum_univ_two]
    have ht : ∀ k : Fin 2, eucPartial k (fun y ↦ ρ y * F y k) x =
        (-(M *ᵥ x.ofLp) k * (A *ᵥ x.ofLp) k + A k k) * ρ x := fun k ↦ by
      have h1 : DifferentiableAt ℝ ρ x := (contDiff_gaussianOUDensity δ κ α).differentiable
        two_ne_zero x
      have h2 : DifferentiableAt ℝ (fun y ↦ F y k) x := (mkFLin k).differentiableAt
      rw [eucPartial_mul k h1 h2, hρ_part k x, hF_part k]
      change (-(M *ᵥ x.ofLp) k * ρ x) * (A *ᵥ x.ofLp) k + ρ x * A k k = _
      ring
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [ht 0, ht 1, dotProduct, Fin.sum_univ_two]; ring
  have hsum_hess : (∑ i : Fin 2, ∑ j : Fin 2,
      eucHessian i j (fun y ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j * ρ y) x) =
      (-(M 0 0 + M 1 1) + (M *ᵥ x.ofLp) ⬝ᵥ (M *ᵥ x.ofLp)) * ρ x := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      hhess_off 0 1 (by decide), hhess_off 1 0 (by decide)]
    simp only [Matrix.one_apply_eq, one_mul, add_zero, zero_add]
    rw [hρ_hess 0, hρ_hess 1, dotProduct, Fin.sum_univ_two]; ring
  rw [fokkerPlanckOp_def]
  dsimp only
  rw [hdiv_eq, hsum_hess, Real.sq_sqrt (by linarith : 0 ≤ 2 * δ),
    show (2 * δ) / 2 = δ by ring]
  have h1 := inv_mul_trace_lyapunov hδ hκ hα
  have h2 := inv_quad_lyapunov hδ hκ hα x.ofLp
  linear_combination -(ρ x * h1) + ρ x * h2

/-- **Gaussian OU Euclidean IBP Dirichlet identity (Eq. 57 on `𝒩(0, Σ_κ)`)**:
for any compactly supported `C²` observable `φ : ℝ² → ℝ`,
`-∫ φ (K_κ φ) dμ_κ = δ ∫ ‖∇φ‖² dμ_κ`. -/
theorem integral_neg_mul_ou_diffusionGen_eq_grad {δ κ α : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0)
    (hα : 1 < α) {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hsupp : HasCompactSupport φ) :
    (-∫ x, φ x * diffusionGen (ouDrift κ α) (Real.sqrt (2 * δ)) (fun _ ↦ 1) φ x *
        gaussianOUDensity δ κ α x) =
      δ * ∫ x, ‖eucGrad φ x‖ ^ 2 * gaussianOUDensity δ κ α x := by
  have hF : ContDiff ℝ 1 (ouDrift κ α) := contDiff_ouDrift κ α
  have ha : ∀ i j : Fin 2, ContDiff ℝ 2 (fun _ : EuclideanSpace ℝ (Fin 2) ↦
      (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) := fun _ _ ↦ contDiff_const
  have hibp := integral_neg_mul_diffusionGen_eq_grad hF ha (contDiff_gaussianOUDensity δ κ α) hφ
    (fun _ ↦ by ext i j; simp [Matrix.one_apply, eq_comm])
    (fokkerPlanckOp_ou_gaussian hδ hκ hα) hsupp
  rw [Real.sq_sqrt (by linarith : 0 ≤ 2 * δ), show 2 * δ / 2 = δ by ring] at hibp
  refine hibp.trans ?_
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (eucGrad φ x) = eucGrad φ x := by
    rw [← LinearMap.congr_fun (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin
      (1 : Matrix (Fin 2) (Fin 2) ℝ)) (eucGrad φ x)]
    apply WithLp.ofLp_injective 2
    change (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (eucGrad φ x).ofLp = (eucGrad φ x).ofLp
    rw [Matrix.one_mulVec]
  dsimp only
  rw [h1, real_inner_self_eq_norm_sq]

end GaussianMeasureAndFokkerPlanck

section ComplexOUGenerator

private lemma eucPartial_const_smul {d : ℕ} (c : ℝ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 1 u) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    eucPartial i (fun y ↦ c * u y) x = c * eucPartial i u x := by
  rw [eucPartial_apply, eucPartial_apply, fderiv_const_mul (hu.differentiable one_ne_zero x),
    _root_.smul_apply, smul_eq_mul]

private lemma eucGrad_add {d : ℕ} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (x : EuclideanSpace ℝ (Fin d)) :
    eucGrad (fun y ↦ u y + v y) x = eucGrad u x + eucGrad v x := by
  apply ext_inner_right ℝ; intro w
  rw [inner_add_left, inner_eucGrad_eq_sum, inner_eucGrad_eq_sum, inner_eucGrad_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eucPartial_add i (hu.differentiable one_ne_zero x) (hv.differentiable one_ne_zero x),
    add_mul]

private lemma eucGrad_const_smul {d : ℕ} (c : ℝ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 1 u) (x : EuclideanSpace ℝ (Fin d)) :
    eucGrad (fun y ↦ c * u y) x = c • eucGrad u x := by
  apply ext_inner_right ℝ; intro w
  rw [real_inner_smul_left, inner_eucGrad_eq_sum, inner_eucGrad_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eucPartial_const_smul c hu i x, mul_assoc]

private lemma eucHessian_const' {d : ℕ} (c : ℝ) (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    eucHessian i j (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x = 0 := by
  have h0 : eucPartial j (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = 0 := funext fun y ↦ by
    rw [eucPartial_apply]; simp
  rw [eucHessian_apply, h0, eucPartial_apply]; simp

private lemma eucHessian_add' {d : ℕ} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucHessian i j (fun y ↦ u y + v y) x = eucHessian i j u x + eucHessian i j v x := by
  have heq : eucPartial j (fun y ↦ u y + v y) = fun y ↦ eucPartial j u y + eucPartial j v y :=
    funext fun y ↦
      eucPartial_add j (hu.differentiable two_ne_zero y) (hv.differentiable two_ne_zero y)
  simp only [eucHessian_apply, heq]
  exact eucPartial_add i ((contDiff_one_eucPartial hu j).differentiable one_ne_zero x)
    ((contDiff_one_eucPartial hv j).differentiable one_ne_zero x)

private lemma eucHessian_const_smul' {d : ℕ} (c : ℝ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    eucHessian i j (fun y ↦ c * u y) x = c * eucHessian i j u x := by
  have heq : eucPartial j (fun y ↦ c * u y) = fun y ↦ c * eucPartial j u y :=
    funext fun y ↦ eucPartial_const_smul c (hu.of_le one_le_two) j y
  simp only [eucHessian_apply, heq]
  exact eucPartial_const_smul c (contDiff_one_eucPartial hu j) i x

private lemma diffusionGen_add {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (x : EuclideanSpace ℝ (Fin d)) :
    diffusionGen F σ a (fun y ↦ u y + v y) x =
      diffusionGen F σ a u x + diffusionGen F σ a v x := by
  rw [diffusionGen_def, diffusionGen_def, diffusionGen_def]
  dsimp only
  rw [eucGrad_add (hu.of_le one_le_two) (hv.of_le one_le_two) x, inner_add_right]
  have hsum : ∑ i : Fin d, ∑ j : Fin d, a x i j * eucHessian i j (fun y ↦ u y + v y) x =
      (∑ i : Fin d, ∑ j : Fin d, a x i j * eucHessian i j u x) +
      (∑ i : Fin d, ∑ j : Fin d, a x i j * eucHessian i j v x) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eucHessian_add' hu hv i j x, mul_add]
  rw [hsum]; ring

private lemma diffusionGen_const_smul {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (c : ℝ) {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    (x : EuclideanSpace ℝ (Fin d)) :
    diffusionGen F σ a (fun y ↦ c * u y) x = c * diffusionGen F σ a u x := by
  rw [diffusionGen_def, diffusionGen_def]
  dsimp only
  rw [eucGrad_const_smul c (hu.of_le one_le_two) x, real_inner_smul_right]
  have hsum : ∑ i : Fin d, ∑ j : Fin d, a x i j * eucHessian i j (fun y ↦ c * u y) x =
      c * ∑ i : Fin d, ∑ j : Fin d, a x i j * eucHessian i j u x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [eucHessian_const_smul' c hu i j x]; ring
  rw [hsum]; ring

/-- Complex-valued Kolmogorov diffusion generator `K φ = K(Re φ) + i K(Im φ)` on `ℝ^d`. -/
def complexDiffusionGen {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (diffusionGen F σ a (fun y ↦ (φ y).re) x : ℂ) +
    Complex.I * (diffusionGen F σ a (fun y ↦ (φ y).im) x : ℂ)

theorem complexDiffusionGen_def {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    complexDiffusionGen F σ a φ x = (diffusionGen F σ a (fun y ↦ (φ y).re) x : ℂ) +
      Complex.I * (diffusionGen F σ a (fun y ↦ (φ y).im) x : ℂ) := by
  rw [complexDiffusionGen]

@[simp] theorem complexDiffusionGen_ofReal {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    complexDiffusionGen F σ a (fun y ↦ (ψ y : ℂ)) x = (diffusionGen F σ a ψ x : ℂ) := by
  have hz : diffusionGen F σ a (fun _ ↦ (0 : ℝ)) x = 0 := by
    rw [diffusionGen_def]; dsimp only
    rw [eucGrad_const]
    simp only [eucHessian_const', mul_zero, Finset.sum_const_zero, inner_zero_right, add_zero]
  simp only [complexDiffusionGen_def, Complex.ofReal_re, Complex.ofReal_im, hz,
    Complex.ofReal_zero, mul_zero, add_zero]

theorem complexDiffusionGen_add {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ} (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ)
    (x : EuclideanSpace ℝ (Fin d)) :
    complexDiffusionGen F σ a (fun y ↦ φ y + ψ y) x =
      complexDiffusionGen F σ a φ x + complexDiffusionGen F σ a ψ x := by
  have hre1 : ContDiff ℝ 2 (fun y ↦ (φ y).re) := Complex.reCLM.contDiff.comp hφ
  have him1 : ContDiff ℝ 2 (fun y ↦ (φ y).im) := Complex.imCLM.contDiff.comp hφ
  have hre2 : ContDiff ℝ 2 (fun y ↦ (ψ y).re) := Complex.reCLM.contDiff.comp hψ
  have him2 : ContDiff ℝ 2 (fun y ↦ (ψ y).im) := Complex.imCLM.contDiff.comp hψ
  simp only [complexDiffusionGen_def, Complex.add_re, Complex.add_im]
  rw [diffusionGen_add F σ a hre1 hre2 x, diffusionGen_add F σ a him1 him2 x]
  push_cast; ring

theorem complexDiffusionGen_smul {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (c : ℂ) {φ : EuclideanSpace ℝ (Fin d) → ℂ} (hφ : ContDiff ℝ 2 φ)
    (x : EuclideanSpace ℝ (Fin d)) :
    complexDiffusionGen F σ a (fun y ↦ c * φ y) x = c * complexDiffusionGen F σ a φ x := by
  have hre : ContDiff ℝ 2 (fun y ↦ (φ y).re) := Complex.reCLM.contDiff.comp hφ
  have him : ContDiff ℝ 2 (fun y ↦ (φ y).im) := Complex.imCLM.contDiff.comp hφ
  have hre_eq : (fun y ↦ (c * φ y).re) = fun y ↦ c.re * (φ y).re + (-c.im) * (φ y).im := by
    ext y; simp [Complex.mul_re]; ring
  have him_eq : (fun y ↦ (c * φ y).im) = fun y ↦ c.re * (φ y).im + c.im * (φ y).re := by
    ext y; simp [Complex.mul_im]
  rw [complexDiffusionGen_def, hre_eq, him_eq,
    diffusionGen_add F σ a (contDiff_const.mul hre) (contDiff_const.mul him) x,
    diffusionGen_add F σ a (contDiff_const.mul him) (contDiff_const.mul hre) x,
    diffusionGen_const_smul F σ a c.re hre x,
    diffusionGen_const_smul F σ a (-c.im) him x,
    diffusionGen_const_smul F σ a c.re him x,
    diffusionGen_const_smul F σ a c.im hre x,
    complexDiffusionGen_def]
  conv_rhs => rw [← Complex.re_add_im c]
  push_cast; ring_nf; simp [Complex.I_sq]; ring

/-- Domain of the 2D non-normal OU Kolmogorov generator `K_κ` in `Lp ℂ 2 (gaussianOUMeasure δ κ α)`.
-/
def ouGeneratorDomain (δ κ α : ℝ) : Submodule ℂ (Lp ℂ 2 (gaussianOUMeasure δ κ α)) where
  carrier := {g | ∃ φ : EuclideanSpace ℝ (Fin 2) → ℂ, ContDiff ℝ 2 φ ∧
    (g : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[gaussianOUMeasure δ κ α] φ ∧
    MemLp (complexDiffusionGen (ouDrift κ α) (Real.sqrt (2 * δ)) (fun _ ↦ 1) φ) 2
      (gaussianOUMeasure δ κ α)}
  zero_mem' := ⟨0, contDiff_const, Lp.coeFn_zero ℂ 2 _, by
    have hz : complexDiffusionGen (ouDrift κ α) (Real.sqrt (2 * δ)) (fun _ ↦ 1) 0 = 0 := by
      ext x
      have h0 : (0 : EuclideanSpace ℝ (Fin 2) → ℂ) = fun _ ↦ ((0 : ℝ) : ℂ) := rfl
      rw [h0, complexDiffusionGen_ofReal, diffusionGen_def]; dsimp only
      rw [eucGrad_const]
      simp only [eucHessian_const', mul_zero, Finset.sum_const_zero, inner_zero_right, add_zero,
        Complex.ofReal_zero]
    rw [hz]; exact MemLp.zero⟩
  add_mem' := by
    rintro g₁ g₂ ⟨φ₁, h1, hae1, hm1⟩ ⟨φ₂, h2, hae2, hm2⟩
    refine ⟨φ₁ + φ₂, h1.add h2, (Lp.coeFn_add g₁ g₂).trans (hae1.add hae2), ?_⟩
    have heq : complexDiffusionGen (ouDrift κ α) (Real.sqrt (2 * δ)) (fun _ ↦ 1) (φ₁ + φ₂) =
        complexDiffusionGen (ouDrift κ α) (Real.sqrt (2 * δ)) (fun _ ↦ 1) φ₁ +
        complexDiffusionGen (ouDrift κ α) (Real.sqrt (2 * δ)) (fun _ ↦ 1) φ₂ := by
      ext x
      exact complexDiffusionGen_add (ouDrift κ α) (Real.sqrt (2 * δ)) (fun _ ↦ 1) h1 h2 x
    exact heq ▸ hm1.add hm2
  smul_mem' := by
    rintro c g ⟨φ, hφ, hae, hm⟩
    refine ⟨fun x ↦ c * φ x, contDiff_const.mul hφ,
      (Lp.coeFn_smul c g).trans (hae.mono fun x hx ↦ by simp [hx]), ?_⟩
    have heq : complexDiffusionGen (ouDrift κ α) (Real.sqrt (2 * δ)) (fun _ ↦ 1)
        (fun y ↦ c * φ y) =
        c • complexDiffusionGen (ouDrift κ α) (Real.sqrt (2 * δ)) (fun _ ↦ 1) φ := by
      ext x
      exact complexDiffusionGen_smul (ouDrift κ α) (Real.sqrt (2 * δ)) (fun _ ↦ 1) c hφ x
    exact heq ▸ hm.const_smul c

@[simp] theorem mem_ouGeneratorDomain_iff (δ κ α : ℝ)
    {g : Lp ℂ 2 (gaussianOUMeasure δ κ α)} :
    g ∈ ouGeneratorDomain δ κ α ↔
      ∃ φ : EuclideanSpace ℝ (Fin 2) → ℂ, ContDiff ℝ 2 φ ∧
        (g : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[gaussianOUMeasure δ κ α] φ ∧
        MemLp (complexDiffusionGen (ouDrift κ α) (Real.sqrt (2 * δ)) (fun _ ↦ 1) φ) 2
          (gaussianOUMeasure δ κ α) := by
  rw [ouGeneratorDomain]; rfl

private lemma eq_of_ouGen_rep {δ κ α : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0) (hα : 1 < α)
    {g : Lp ℂ 2 (gaussianOUMeasure δ κ α)} {φ₁ φ₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (h1 : ContDiff ℝ 2 φ₁) (h2 : ContDiff ℝ 2 φ₂)
    (hae1 : (g : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[gaussianOUMeasure δ κ α] φ₁)
    (hae2 : (g : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[gaussianOUMeasure δ κ α] φ₂) : φ₁ = φ₂ := by
  have := isOpenPosMeasure_gaussianOUMeasure hδ hκ hα
  exact (h1.continuous.ae_eq_iff_eq (gaussianOUMeasure δ κ α) h2.continuous).mp
    (hae1.symm.trans hae2)

private lemma mem_ouGeneratorDomain_witness {δ κ α : ℝ}
    {g : Lp ℂ 2 (gaussianOUMeasure δ κ α)} (hg : g ∈ ouGeneratorDomain δ κ α) :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → ℂ, ContDiff ℝ 2 φ ∧
      (g : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[gaussianOUMeasure δ κ α] φ ∧
      MemLp (complexDiffusionGen (ouDrift κ α) (Real.sqrt (2 * δ)) (fun _ ↦ 1) φ) 2
        (gaussianOUMeasure δ κ α) :=
  (mem_ouGeneratorDomain_iff δ κ α).mp hg

/-- **2D non-normal OU Kolmogorov generator `K_κ` on `L²(𝒩(0, Σ_κ))`** (`C²` observables
with `K_κ φ ∈ L²(𝒩(0, Σ_κ))`). -/
def ouGenerator (δ κ α : ℝ) (hδ : 0 < δ) (hκ : κ ≠ 0) (hα : 1 < α) :
    Lp ℂ 2 (gaussianOUMeasure δ κ α) →ₗ.[ℂ] Lp ℂ 2 (gaussianOUMeasure δ κ α) where
  domain := ouGeneratorDomain δ κ α
  toFun :=
    { toFun := fun g ↦ (mem_ouGeneratorDomain_witness g.2).choose_spec.2.2.toLp _
      map_add' := fun g₁ g₂ ↦ by
        obtain ⟨h1, hae1, hm1⟩ := (mem_ouGeneratorDomain_witness g₁.2).choose_spec
        obtain ⟨h2, hae2, hm2⟩ := (mem_ouGeneratorDomain_witness g₂.2).choose_spec
        obtain ⟨hs, haes, hms⟩ := (mem_ouGeneratorDomain_witness (g₁ + g₂).2).choose_spec
        have hrep : (mem_ouGeneratorDomain_witness (g₁ + g₂).2).choose =
            (mem_ouGeneratorDomain_witness g₁.2).choose +
              (mem_ouGeneratorDomain_witness g₂.2).choose :=
          eq_of_ouGen_rep hδ hκ hα hs (h1.add h2) haes
            ((Lp.coeFn_add g₁.1 g₂.1).trans (hae1.add hae2))
        apply Lp.ext
        filter_upwards [hms.coeFn_toLp, Lp.coeFn_add (hm1.toLp _) (hm2.toLp _),
          hm1.coeFn_toLp, hm2.coeFn_toLp] with x hxs hadd hx1 hx2
        rw [hxs, hadd, Pi.add_apply, hx1, hx2, hrep]
        change complexDiffusionGen _ _ _ (fun y ↦
          (mem_ouGeneratorDomain_witness g₁.2).choose y +
          (mem_ouGeneratorDomain_witness g₂.2).choose y) x = _
        exact complexDiffusionGen_add (ouDrift κ α) (Real.sqrt (2 * δ)) (fun _ ↦ 1) h1 h2 x
      map_smul' := fun c g ↦ by
        obtain ⟨hφ, hae, hm⟩ := (mem_ouGeneratorDomain_witness g.2).choose_spec
        obtain ⟨hs, haes, hms⟩ := (mem_ouGeneratorDomain_witness (c • g).2).choose_spec
        have hrep : (mem_ouGeneratorDomain_witness (c • g).2).choose =
            fun x ↦ c * (mem_ouGeneratorDomain_witness g.2).choose x :=
          eq_of_ouGen_rep hδ hκ hα hs (contDiff_const.mul hφ) haes
            ((Lp.coeFn_smul c g.1).trans (hae.mono fun x hx ↦ by simp [hx]))
        apply Lp.ext
        filter_upwards [hms.coeFn_toLp, Lp.coeFn_smul c (hm.toLp _), hm.coeFn_toLp] with
          x hxs hsm hx
        rw [hxs, RingHom.id_apply, hsm, Pi.smul_apply, smul_eq_mul, hx, hrep]
        exact complexDiffusionGen_smul (ouDrift κ α) (Real.sqrt (2 * δ)) (fun _ ↦ 1) c hφ x }

@[simp] theorem ouGenerator_domain (δ κ α : ℝ) (hδ : 0 < δ) (hκ : κ ≠ 0) (hα : 1 < α) :
    (ouGenerator δ κ α hδ hκ hα).domain = ouGeneratorDomain δ κ α := by
  rw [ouGenerator]

theorem ouGenerator_apply {δ κ α : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0) (hα : 1 < α)
    {g : Lp ℂ 2 (gaussianOUMeasure δ κ α)}
    (hg : g ∈ (ouGenerator δ κ α hδ hκ hα).domain) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : ContDiff ℝ 2 φ) (hae : (g : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[gaussianOUMeasure δ κ α] φ)
    (hm : MemLp (complexDiffusionGen (ouDrift κ α) (Real.sqrt (2 * δ)) (fun _ ↦ 1) φ) 2
      (gaussianOUMeasure δ κ α)) :
    ouGenerator δ κ α hδ hκ hα ⟨g, hg⟩ = hm.toLp _ := by
  have hg' : g ∈ ouGeneratorDomain δ κ α := ouGenerator_domain δ κ α hδ hκ hα ▸ hg
  let w := mem_ouGeneratorDomain_witness hg'
  have hrep : w.choose = φ := eq_of_ouGen_rep hδ hκ hα w.choose_spec.1 hφ w.choose_spec.2.1 hae
  have hsub : (⟨g, hg⟩ : (ouGenerator δ κ α hδ hκ hα).domain) =
      ouGenerator_domain δ κ α hδ hκ hα ▸ (⟨g, hg'⟩ : ouGeneratorDomain δ κ α) := by
    cases ouGenerator_domain δ κ α hδ hκ hα; rfl
  rw [hsub]; change w.choose_spec.2.2.toLp _ = hm.toLp _; apply Lp.ext
  filter_upwards [w.choose_spec.2.2.coeFn_toLp, hm.coeFn_toLp] with x h1 h2; rw [h1, h2, hrep]

theorem const_mem_ouGeneratorDomain {δ κ α : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0) (hα : 1 < α)
    (k : ℂ) :
    Lp.const 2 (gaussianOUMeasure δ κ α) k ∈ (ouGenerator δ κ α hδ hκ hα).domain := by
  rw [ouGenerator_domain, mem_ouGeneratorDomain_iff]
  refine ⟨fun _ ↦ k, contDiff_const, Lp.coeFn_const 2 _ k, ?_⟩
  have hz : complexDiffusionGen (ouDrift κ α) (Real.sqrt (2 * δ)) (fun _ ↦ 1) (fun _ ↦ k) =
      0 := by
    ext x
    simp only [complexDiffusionGen_def, diffusionGen_def, eucGrad_const, eucHessian_const',
      mul_zero, Finset.sum_const_zero, inner_zero_right, add_zero, Complex.ofReal_zero,
      Pi.zero_apply]
  rw [hz]; exact MemLp.zero

theorem ouGenerator_const {δ κ α : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0) (hα : 1 < α) (k : ℂ) :
    ouGenerator δ κ α hδ hκ hα
        ⟨Lp.const 2 (gaussianOUMeasure δ κ α) k, const_mem_ouGeneratorDomain hδ hκ hα k⟩ =
      0 := by
  have hz : complexDiffusionGen (ouDrift κ α) (Real.sqrt (2 * δ)) (fun _ ↦ 1) (fun _ ↦ k) =
      0 := by
    ext x
    simp only [complexDiffusionGen_def, diffusionGen_def, eucGrad_const, eucHessian_const',
      mul_zero, Finset.sum_const_zero, inner_zero_right, add_zero, Complex.ofReal_zero,
      Pi.zero_apply]
  have hm : MemLp (complexDiffusionGen (ouDrift κ α) (Real.sqrt (2 * δ)) (fun _ ↦ 1)
      (fun _ ↦ k)) 2 (gaussianOUMeasure δ κ α) := by
    rw [hz]; exact MemLp.zero
  rw [ouGenerator_apply hδ hκ hα _ contDiff_const (Lp.coeFn_const 2 _ k) hm]
  apply Lp.ext
  filter_upwards [hm.coeFn_toLp, Lp.coeFn_zero ℂ 2 (gaussianOUMeasure δ κ α)] with x hx h0
  rw [hx, h0, hz]

end ComplexOUGenerator

section HermiteOneAndUnboundedIndexBridge

private lemma memLp_ouLinearObs (δ κ α : ℝ) (c : Fin 2 → ℝ) :
    MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ (⟪WithLp.toLp 2 c, x⟫_ℝ : ℂ)) 2
      (gaussianOUMeasure δ κ α) := by
  rw [gaussianOUMeasure_def]
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (innerSL ℝ (WithLp.toLp 2 c))
  have hL : (L : EuclideanSpace ℝ (Fin 2) → ℂ) = fun x ↦ (⟪WithLp.toLp 2 c, x⟫_ℝ : ℂ) := by
    ext x; simp [L, innerSL_apply_apply]
  rw [← hL]
  exact L.comp_memLp' ProbabilityTheory.IsGaussian.memLp_two_id

/-- Linear observable `x ↦ (⟨c, x⟩ : ℂ)` inside `Lp ℂ 2 (gaussianOUMeasure δ κ α)`. -/
def ouLinearObs (δ κ α : ℝ) (c : Fin 2 → ℝ) : Lp ℂ 2 (gaussianOUMeasure δ κ α) :=
  MemLp.toLp (fun x ↦ (⟪WithLp.toLp 2 c, x⟫_ℝ : ℂ)) (memLp_ouLinearObs δ κ α c)

theorem ouLinearObs_coeFn (δ κ α : ℝ) (c : Fin 2 → ℝ) :
    (ouLinearObs δ κ α c : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[gaussianOUMeasure δ κ α]
      fun x ↦ (⟪WithLp.toLp 2 c, x⟫_ℝ : ℂ) :=
  MemLp.coeFn_toLp (memLp_ouLinearObs δ κ α c)

theorem ouLinearObs_add (δ κ α : ℝ) (u v : Fin 2 → ℝ) :
    ouLinearObs δ κ α (u + v) = ouLinearObs δ κ α u + ouLinearObs δ κ α v := by
  apply Lp.ext
  filter_upwards [ouLinearObs_coeFn δ κ α (u + v),
    Lp.coeFn_add (ouLinearObs δ κ α u) (ouLinearObs δ κ α v),
    ouLinearObs_coeFn δ κ α u, ouLinearObs_coeFn δ κ α v] with x huv hadd hu hv
  rw [huv, hadd, Pi.add_apply, hu, hv]
  rw [show WithLp.toLp 2 (u + v) = WithLp.toLp 2 u + WithLp.toLp 2 v from rfl,
    inner_add_left, Complex.ofReal_add]

theorem ouLinearObs_smul (δ κ α r : ℝ) (c : Fin 2 → ℝ) :
    ouLinearObs δ κ α (r • c) = (r : ℂ) • ouLinearObs δ κ α c := by
  apply Lp.ext
  filter_upwards [ouLinearObs_coeFn δ κ α (r • c),
    Lp.coeFn_smul (r : ℂ) (ouLinearObs δ κ α c), ouLinearObs_coeFn δ κ α c] with x hrc hsm hc
  rw [hrc, hsm, Pi.smul_apply, smul_eq_mul, hc]
  rw [show WithLp.toLp 2 (r • c) = r • WithLp.toLp 2 c from rfl,
    real_inner_smul_left, Complex.ofReal_mul]

/-- Linear observables have mean `0` under `𝒩(0, Σ_κ)`, so `centeredObs = id`. -/
theorem l2Mean_ouLinearObs_eq_zero {δ κ α : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0) (hα : 1 < α)
    (c : Fin 2 → ℝ) :
    l2Mean (gaussianOUMeasure δ κ α) (ouLinearObs δ κ α c) = 0 := by
  let cE : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 c
  have hmap := TauCeti.Probability.map_inner_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
    cE (stationaryCov_posDef hδ hκ hα).posSemidef
  have hm : (∫ x, ⟪cE, x⟫_ℝ ∂(gaussianOUMeasure δ κ α)) = 0 := by
    rw [← gaussianOUMeasure_def] at hmap
    have hmean : ∫ t : ℝ, t ∂((gaussianOUMeasure δ κ α).map (fun x ↦ ⟪cE, x⟫_ℝ)) = 0 := by
      rw [hmap, integral_id_gaussianReal, inner_zero_right]
    have hlhs : ∫ t : ℝ, t ∂((gaussianOUMeasure δ κ α).map (fun x ↦ ⟪cE, x⟫_ℝ)) =
        ∫ x, ⟪cE, x⟫_ℝ ∂(gaussianOUMeasure δ κ α) :=
      integral_map (by fun_prop) (by fun_prop)
    exact hlhs.symm.trans hmean
  rw [l2Mean_apply, integral_congr_ae (ouLinearObs_coeFn δ κ α c)]
  have hreal : (∫ x, (⟪cE, x⟫_ℝ : ℂ) ∂(gaussianOUMeasure δ κ α)) =
      ((∫ x, ⟪cE, x⟫_ℝ ∂(gaussianOUMeasure δ κ α) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hreal, hm, Complex.ofReal_zero]

theorem centeredObs_ouLinearObs {δ κ α : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0) (hα : 1 < α)
    (c : Fin 2 → ℝ) :
    centeredObs (gaussianOUMeasure δ κ α) (ouLinearObs δ κ α c) = ouLinearObs δ κ α c := by
  rw [centeredObs_def, centeringProj_apply, l2Mean_ouLinearObs_eq_zero hδ hκ hα]; simp

/-- The genuine `L²(𝒩(0, Σ_κ))` variance of `ouLinearObs δ κ α c` equals
`varCov (stationaryCov δ κ α) c`. -/
theorem norm_sq_ouLinearObs_eq_varCov {δ κ α : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0) (hα : 1 < α)
    (c : Fin 2 → ℝ) :
    ‖ouLinearObs δ κ α c‖ ^ 2 = varCov (stationaryCov δ κ α) c := by
  let cE : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 c
  have hS := stationaryCov_posDef hδ hκ hα
  have hmap := TauCeti.Probability.map_inner_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
    cE hS.posSemidef
  rw [← gaussianOUMeasure_def] at hmap
  have hinner : ‖ouLinearObs δ κ α c‖ ^ 2 =
      ∫ x, ⟪cE, x⟫_ℝ ^ 2 ∂(gaussianOUMeasure δ κ α) := by
    have hc : (fun x ↦ inner ℂ ((ouLinearObs δ κ α c : EuclideanSpace ℝ (Fin 2) → ℂ) x)
        ((ouLinearObs δ κ α c : EuclideanSpace ℝ (Fin 2) → ℂ) x)) =ᵐ[gaussianOUMeasure δ κ α]
        fun x ↦ ((⟪cE, x⟫_ℝ ^ 2 : ℝ) : ℂ) := by
      filter_upwards [ouLinearObs_coeFn δ κ α c] with x hx
      dsimp only [cE]
      rw [hx, RCLike.inner_apply, Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow]
    have h1 : ‖ouLinearObs δ κ α c‖ ^ 2 =
        (⟪ouLinearObs δ κ α c, ouLinearObs δ κ α c⟫_ℂ).re := by
      simpa only [RCLike.re_to_complex] using
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (ouLinearObs δ κ α c)
    have hreal2 : (∫ x, ((⟪cE, x⟫_ℝ ^ 2 : ℝ) : ℂ) ∂(gaussianOUMeasure δ κ α)) =
        ((∫ x, ⟪cE, x⟫_ℝ ^ 2 ∂(gaussianOUMeasure δ κ α) : ℝ) : ℂ) :=
      integral_ofReal
    rw [h1, L2.inner_def, integral_congr_ae hc, hreal2, Complex.ofReal_re]
  have hlhs : ∫ t : ℝ, t ^ 2 ∂((gaussianOUMeasure δ κ α).map (fun x ↦ ⟪cE, x⟫_ℝ)) =
      ∫ x, ⟪cE, x⟫_ℝ ^ 2 ∂(gaussianOUMeasure δ κ α) :=
    integral_map (by fun_prop) (by fun_prop)
  have hl_clm : (stationaryCov δ κ α).toEuclideanLin cE =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (stationaryCov δ κ α) cE :=
    (LinearMap.congr_fun
      (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (stationaryCov δ κ α)) cE).symm
  have hvar_nn : 0 ≤ ⟪cE, (stationaryCov δ κ α).toEuclideanLin cE⟫_ℝ := by
    rw [hl_clm, Matrix.inner_toEuclideanCLM]
    exact hS.posSemidef.dotProduct_mulVec_nonneg cE.ofLp
  rw [hinner, ← hlhs, hmap, TauCeti.Probability.integral_sq_gaussianReal, inner_zero_right,
    zero_pow two_ne_zero, add_zero, Real.coe_toNNReal _ hvar_nn, hl_clm,
    Matrix.inner_toEuclideanCLM, varCov_def]

/-- `L²(𝒩(0, Σ_κ))` covariance polarization for linear observables:
`Re ⟨⟨u, ·⟩, ⟨v, ·⟩⟩ = uᵀ Σ_κ v`. -/
theorem re_inner_ouLinearObs {δ κ α : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0) (hα : 1 < α)
    (u v : Fin 2 → ℝ) :
    (⟪ouLinearObs δ κ α u, ouLinearObs δ κ α v⟫_ℂ).re = u ⬝ᵥ (stationaryCov δ κ α *ᵥ v) := by
  have hnorm_sum : ‖ouLinearObs δ κ α (u + v)‖ ^ 2 =
      ‖ouLinearObs δ κ α u‖ ^ 2 + ‖ouLinearObs δ κ α v‖ ^ 2 +
        2 * (⟪ouLinearObs δ κ α u, ouLinearObs δ κ α v⟫_ℂ).re := by
    rw [ouLinearObs_add]
    have hre : ∀ x : Lp ℂ 2 (gaussianOUMeasure δ κ α), ‖x‖ ^ 2 = (⟪x, x⟫_ℂ).re := fun x ↦ by
      simpa only [RCLike.re_to_complex] using
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x
    rw [hre, hre, hre, inner_add_left, inner_add_right, inner_add_right, Complex.add_re,
      Complex.add_re, Complex.add_re,
      show (⟪ouLinearObs δ κ α v, ouLinearObs δ κ α u⟫_ℂ).re =
        (⟪ouLinearObs δ κ α u, ouLinearObs δ κ α v⟫_ℂ).re by
        rw [← inner_conj_symm, Complex.conj_re]]
    ring
  have hsym_uv : v ⬝ᵥ (stationaryCov δ κ α *ᵥ u) = u ⬝ᵥ (stationaryCov δ κ α *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, (stationaryCov_isSymm δ κ α).eq,
      dotProduct_comm]
  have hvar_sum : varCov (stationaryCov δ κ α) (u + v) =
      varCov (stationaryCov δ κ α) u + varCov (stationaryCov δ κ α) v +
        2 * (u ⬝ᵥ (stationaryCov δ κ α *ᵥ v)) := by
    rw [varCov_def, varCov_def, varCov_def, add_dotProduct, Matrix.mulVec_add, dotProduct_add,
      dotProduct_add, hsym_uv]
    ring
  rw [norm_sq_ouLinearObs_eq_varCov hδ hκ hα (u + v),
    norm_sq_ouLinearObs_eq_varCov hδ hκ hα u,
    norm_sq_ouLinearObs_eq_varCov hδ hκ hα v, hvar_sum] at hnorm_sum
  linarith

private lemma ou_diffusionGen_linear (δ κ α : ℝ) (c : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    diffusionGen (ouDrift κ α) (Real.sqrt (2 * δ)) (fun _ ↦ 1)
        (fun y ↦ ⟪WithLp.toLp 2 c, y⟫_ℝ) x =
      ⟪WithLp.toLp 2 ((nonNormalDrift κ α)ᵀ *ᵥ c), x⟫_ℝ := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 c)
  have hgrad : eucGrad (fun y ↦ ⟪WithLp.toLp 2 c, y⟫_ℝ) x = WithLp.toLp 2 c := by
    apply ext_inner_right ℝ; intro v
    rw [inner_eucGrad]
    change fderiv ℝ L x v = _
    rw [L.hasFDerivAt.fderiv]
    simp [L, innerSL_apply_apply]
  have hhess : ∀ i j : Fin 2, eucHessian i j (fun y ↦ ⟪WithLp.toLp 2 c, y⟫_ℝ) x = 0 :=
    fun i j ↦ by
      have hp : eucPartial j (fun y ↦ ⟪WithLp.toLp 2 c, y⟫_ℝ) = fun _ ↦ c j := funext fun y ↦ by
        change fderiv ℝ L y (EuclideanSpace.single j 1) = _
        rw [L.hasFDerivAt.fderiv]
        simp [L, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
          EuclideanSpace.single, dotProduct]
      rw [eucHessian_apply, hp, eucPartial_apply, (hasFDerivAt_const (c j) x).fderiv]; simp
  rw [diffusionGen_def]; dsimp only; rw [hgrad]
  simp only [hhess, mul_zero, Finset.sum_const_zero, add_zero]
  rw [ouDrift_def, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  change (nonNormalDrift κ α *ᵥ x.ofLp) ⬝ᵥ c = x.ofLp ⬝ᵥ ((nonNormalDrift κ α)ᵀ *ᵥ c)
  rw [dotProduct_comm _ c, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

/-- Every Hermite-1 linear observable `⟨c, ·⟩` belongs to `(ouGenerator δ κ α).domain`. -/
theorem ouLinearObs_mem_ouGeneratorDomain {δ κ α : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0) (hα : 1 < α)
    (c : Fin 2 → ℝ) :
    ouLinearObs δ κ α c ∈ (ouGenerator δ κ α hδ hκ hα).domain := by
  rw [ouGenerator_domain, mem_ouGeneratorDomain_iff]
  refine ⟨fun x ↦ (⟪WithLp.toLp 2 c, x⟫_ℝ : ℂ), ?_, ouLinearObs_coeFn δ κ α c, ?_⟩
  · let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (innerSL ℝ (WithLp.toLp 2 c))
    have hL : (L : EuclideanSpace ℝ (Fin 2) → ℂ) = fun x ↦ (⟪WithLp.toLp 2 c, x⟫_ℝ : ℂ) := by
      ext x; simp [L, innerSL_apply_apply]
    rw [← hL]; exact L.contDiff
  · have hfun : complexDiffusionGen (ouDrift κ α) (Real.sqrt (2 * δ)) (fun _ ↦ 1)
        (fun x ↦ (⟪WithLp.toLp 2 c, x⟫_ℝ : ℂ)) =
        fun x ↦ (⟪WithLp.toLp 2 ((nonNormalDrift κ α)ᵀ *ᵥ c), x⟫_ℝ : ℂ) := funext fun x ↦ by
      rw [complexDiffusionGen_ofReal, ou_diffusionGen_linear]
    rw [hfun]
    exact memLp_ouLinearObs δ κ α ((nonNormalDrift κ α)ᵀ *ᵥ c)

theorem ouLinearObs_mem_ouGeneratorDomain_centered {δ κ α : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0)
    (hα : 1 < α) (c : Fin 2 → ℝ) :
    centeredObs (gaussianOUMeasure δ κ α) (ouLinearObs δ κ α c) ∈
      (ouGenerator δ κ α hδ hκ hα).domain := by
  rw [centeredObs_ouLinearObs hδ hκ hα c]
  exact ouLinearObs_mem_ouGeneratorDomain hδ hκ hα c

/-- Exact backward Kolmogorov action on Hermite-1 linear observables:
`K_κ ⟨c, ·⟩ = ⟨A_κᵀ c, ·⟩` in `L²(𝒩(0, Σ_κ))`. -/
theorem ouGenerator_ouLinearObs {δ κ α : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0) (hα : 1 < α)
    (c : Fin 2 → ℝ) :
    ouGenerator δ κ α hδ hκ hα
        ⟨ouLinearObs δ κ α c, ouLinearObs_mem_ouGeneratorDomain hδ hκ hα c⟩ =
      ouLinearObs δ κ α ((nonNormalDrift κ α)ᵀ *ᵥ c) := by
  have hφ : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (⟪WithLp.toLp 2 c, x⟫_ℝ : ℂ)) := by
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (innerSL ℝ (WithLp.toLp 2 c))
    have hL : (L : EuclideanSpace ℝ (Fin 2) → ℂ) = fun x ↦ (⟪WithLp.toLp 2 c, x⟫_ℝ : ℂ) := by
      ext x; simp [L, innerSL_apply_apply]
    rw [← hL]; exact L.contDiff
  have hfun : complexDiffusionGen (ouDrift κ α) (Real.sqrt (2 * δ)) (fun _ ↦ 1)
      (fun x ↦ (⟪WithLp.toLp 2 c, x⟫_ℝ : ℂ)) =
      fun x ↦ (⟪WithLp.toLp 2 ((nonNormalDrift κ α)ᵀ *ᵥ c), x⟫_ℝ : ℂ) := funext fun x ↦ by
    rw [complexDiffusionGen_ofReal, ou_diffusionGen_linear]
  have hm : MemLp (complexDiffusionGen (ouDrift κ α) (Real.sqrt (2 * δ)) (fun _ ↦ 1)
      (fun x ↦ (⟪WithLp.toLp 2 c, x⟫_ℝ : ℂ))) 2 (gaussianOUMeasure δ κ α) := by
    rw [hfun]; exact memLp_ouLinearObs δ κ α ((nonNormalDrift κ α)ᵀ *ᵥ c)
  rw [ouGenerator_apply hδ hκ hα _ hφ (ouLinearObs_coeFn δ κ α c) hm]
  apply Lp.ext
  filter_upwards [hm.coeFn_toLp, ouLinearObs_coeFn δ κ α ((nonNormalDrift κ α)ᵀ *ᵥ c)] with x hx h1
  rw [hx, h1, hfun]

/-- **Hermite-1 eigenmodes of `ouGenerator` on `L²(𝒩(0, Σ_κ))`** (`eq:nonnormal_resonances`,
`eq:nonnormal_blind_observable`): `ψ_± = ⟨ℓ_±, ·⟩` satisfy `K_κ ψ_± = λ_± ψ_±`. -/
theorem hermiteOne_ouGenerator_eigenmodes {δ κ α : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0) (hα : 1 < α) :
    ouGenerator δ κ α hδ hκ hα ⟨ouLinearObs δ κ α (leftEigPlus κ),
        ouLinearObs_mem_ouGeneratorDomain hδ hκ hα (leftEigPlus κ)⟩ =
      (lamPlus α : ℂ) • ouLinearObs δ κ α (leftEigPlus κ) ∧
    ouGenerator δ κ α hδ hκ hα ⟨ouLinearObs δ κ α (leftEigMinus κ),
        ouLinearObs_mem_ouGeneratorDomain hδ hκ hα (leftEigMinus κ)⟩ =
      (lamMinus α : ℂ) • ouLinearObs δ κ α (leftEigMinus κ) := by
  obtain ⟨_, _, hp, hm⟩ := nonNormalDrift_eigenvectors hκ α
  constructor
  · rw [ouGenerator_ouLinearObs hδ hκ hα (leftEigPlus κ),
      show (nonNormalDrift κ α)ᵀ *ᵥ leftEigPlus κ = lamPlus α • leftEigPlus κ by
        rw [Matrix.mulVec_transpose]; exact hp,
      ouLinearObs_smul]
  · rw [ouGenerator_ouLinearObs hδ hκ hα (leftEigMinus κ),
      show (nonNormalDrift κ α)ᵀ *ᵥ leftEigMinus κ = lamMinus α • leftEigMinus κ by
        rw [Matrix.mulVec_transpose]; exact hm,
      ouLinearObs_smul]

/-- **Dirichlet form of `ouGenerator` on Hermite-1 linear observables**
(`eq:index_linear_observables`): `ℰ(⟨c, ·⟩, ⟨c, ·⟩) = δ |c|²` proved from `K_κ`, Gaussian
covariance inner product, and Lyapunov symmetry without smuggled `hdir`. -/
theorem dirichletForm_ouGenerator_ouLinearObs {δ κ α : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0) (hα : 1 < α)
    (c : Fin 2 → ℝ) :
    dirichletForm (gaussianOUMeasure δ κ α) (ouGenerator δ κ α hδ hκ hα)
        (ouLinearObs δ κ α c) (ouLinearObs_mem_ouGeneratorDomain_centered hδ hκ hα c) =
      dirichletOU δ c := by
  rw [dirichletForm_def]
  have hc : centeredObs (gaussianOUMeasure δ κ α) (ouLinearObs δ κ α c) = ouLinearObs δ κ α c :=
    centeredObs_ouLinearObs hδ hκ hα c
  have hsub : (⟨centeredObs (gaussianOUMeasure δ κ α) (ouLinearObs δ κ α c),
      ouLinearObs_mem_ouGeneratorDomain_centered hδ hκ hα c⟩ :
      (ouGenerator δ κ α hδ hκ hα).domain) =
      ⟨ouLinearObs δ κ α c, ouLinearObs_mem_ouGeneratorDomain hδ hκ hα c⟩ := Subtype.ext hc
  rw [hsub, hc, ouGenerator_ouLinearObs hδ hκ hα c,
    re_inner_ouLinearObs hδ hκ hα c ((nonNormalDrift κ α)ᵀ *ᵥ c),
    Matrix.mulVec_mulVec]
  have hsym_eq : c ⬝ᵥ ((stationaryCov δ κ α * (nonNormalDrift κ α)ᵀ) *ᵥ c) =
      c ⬝ᵥ ((nonNormalDrift κ α * stationaryCov δ κ α) *ᵥ c) := by
    have htr : (nonNormalDrift κ α * stationaryCov δ κ α)ᵀ =
        stationaryCov δ κ α * (nonNormalDrift κ α)ᵀ := by
      rw [Matrix.transpose_mul, (stationaryCov_isSymm δ κ α).eq]
    rw [← htr, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [hsym_eq]
  exact (dirichletOU_eq_neg_half_lyapunov δ hκ hα c).2

/-- **Unconditional `L²(𝒩(0, Σ_κ))` specialization of `rpNonNormalityIndex`**
(`eq:index_linear_observables`): evaluating `rpNonNormalityIndex` on `ouGenerator δ κ α` and
`ouLinearObs δ κ α c` equals `nonNormalityIndexOU δ κ α c = (α - 1) (cᵀ Σ_κ c) / (δ |c|²)`
identically. -/
theorem rpNonNormalityIndex_ouLinearObs_eq {δ κ α : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0) (hα : 1 < α)
    (c : Fin 2 → ℝ) :
    rpNonNormalityIndex (gaussianOUMeasure δ κ α) (ouGenerator δ κ α hδ hκ hα) (rpGapOU α)
        (ouLinearObs δ κ α c) (ouLinearObs_mem_ouGeneratorDomain_centered hδ hκ hα c) =
      nonNormalityIndexOU δ κ α c := by
  rw [rpNonNormalityIndex_def, centeredObs_ouLinearObs hδ hκ hα c,
    norm_sq_ouLinearObs_eq_varCov hδ hκ hα c,
    dirichletForm_ouGenerator_ouLinearObs hδ hκ hα c,
    nonNormalityIndexOU_def, nonNormalityIndex_def]

end HermiteOneAndUnboundedIndexBridge

end Papers.arxiv_2609_02614

end
