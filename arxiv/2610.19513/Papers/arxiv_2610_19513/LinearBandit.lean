module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuheng Li, Qingyue Zhao, Quanquan Gu,
   "High-Probability Regret Bounds for Feel-Good Thompson Sampling", arXiv:2610.19513 (v1),
   https://arxiv.org/abs/2610.19513v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2610_19513.Defs

import PaperLib.Analysis.Matrix.HadamardProduct
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Linear Contextual Bandit Decoupling, Prior Coverage, and Regret Bounds

This module formalizes the linear contextual bandit instantiation and results from
Sections 3.1, 4.1, 4.2, and 4.3 of Li, Zhao, and Gu (2026), `arXiv:2610.19513v1`:

* The linear reward class `ℱ_lin` on `EuclideanSpace ℝ (Fin d)` with parameter domain
  `Θ ⊆ B(0, 1)` and bounded feature mapping `φ : 𝒳 → 𝒜 → B(0, 1)` (Section 3.1).
* Type-A (cumulative) linear decoupling coefficient bound `dc ≤ d` via regularized covariance
  geometry `Σ_ε = Σ + ε I` as `ε → 0⁺` (Section 4.1).
* Type-B (current-step) linear decoupling coefficient bound `dc_T ≤ 64 d log(2T)` via the
  elliptical-potential argument on `V_t = T⁻¹ I + ∑_{s < t} φ(z_s) φ(z_s)ᵀ` (Section 4.1).
* Uniform Euclidean unit-ball prior coverage `p_0(ℱ_h) ≥ (h / 2)^d` for `0 < h ≤ 1` and
  `log p_0⁻¹(ℱ_{1/T}) ≤ d log(2T)` (Section 4.1).
* Hyperparameter tuning and explicit regret upper bounds for Type-A and Type-B FGTS in the
  linear bandit setting (Sections 4.2 and 4.3).

## Main declarations

* `Papers.arxiv_2610_19513.linearEval`
* `Papers.arxiv_2610_19513.unitBall`
* `Papers.arxiv_2610_19513.uniformBallPrior`
* `Papers.arxiv_2610_19513.isDecouplingCoeffA_linear`
* `Papers.arxiv_2610_19513.decouplingCoeffA_linear_le`
* `Papers.arxiv_2610_19513.isDecouplingCoeffB_linear`
* `Papers.arxiv_2610_19513.decouplingCoeffB_linear_le`
* `Papers.arxiv_2610_19513.closedBall_subset_unitBall_inter`
* `Papers.arxiv_2610_19513.uniformBallPrior_priorBall_ge`
* `Papers.arxiv_2610_19513.log_inv_uniformBallPrior_le`
* `Papers.arxiv_2610_19513.linearRegretBoundA_le`
* `Papers.arxiv_2610_19513.linearRegretBoundB_le`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Matrix
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2610_19513

/-! ### Linear reward function class (Section 3.1) -/

section LinearModel

/-- Linear reward evaluation `f_θ(x, a) = ⟨θ, φ(x, a)⟩` for parameter
`θ ∈ EuclideanSpace ℝ (Fin d)` and feature mapping `φ : 𝒳 → 𝒜 → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def linearEval {𝒳 𝒜 : Type*} {d : ℕ}
    (φ : 𝒳 → 𝒜 → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (x : 𝒳) (a : 𝒜) : ℝ :=
  inner ℝ θ (φ x a)

/-- The closed Euclidean unit ball `B(0, 1) = {v ∈ ℝ^d : ‖v‖₂ ≤ 1}`. -/
noncomputable def unitBall (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall 0 1

/-- Membership in `unitBall d` characterizes vectors of Euclidean norm at most `1`. -/
@[simp]
lemma mem_unitBall_iff {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)} : θ ∈ unitBall d ↔ ‖θ‖ ≤ 1 := by
  simp [unitBall]

/-- `0 ∈ unitBall d`. -/
lemma zero_mem_unitBall (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ unitBall d := by simp [unitBall]

/-- `unitBall d` is a measurable subset of `EuclideanSpace ℝ (Fin d)`. -/
lemma measurableSet_unitBall (d : ℕ) : MeasurableSet (unitBall d) := measurableSet_closedBall

/-- Pointwise measurability of `θ ↦ linearEval φ θ x a`. -/
lemma measurable_linearEval {𝒳 𝒜 : Type*} {d : ℕ}
    (φ : 𝒳 → 𝒜 → EuclideanSpace ℝ (Fin d)) (x : 𝒳) (a : 𝒜) :
    Measurable fun θ : EuclideanSpace ℝ (Fin d) ↦ linearEval φ θ x a :=
  (continuous_id.inner continuous_const).measurable

/-- Lipschitz bound `|f_θ(x, a) - f_{θ'}(x, a)| ≤ ‖θ - θ'‖` when `‖φ(x, a)‖ ≤ 1`. -/
lemma abs_linearEval_sub_le {𝒳 𝒜 : Type*} {d : ℕ}
    {φ : 𝒳 → 𝒜 → EuclideanSpace ℝ (Fin d)} {x : 𝒳} {a : 𝒜} (hφ : ‖φ x a‖ ≤ 1)
    (θ θ' : EuclideanSpace ℝ (Fin d)) :
    |linearEval φ θ x a - linearEval φ θ' x a| ≤ ‖θ - θ'‖ := by
  unfold linearEval
  rw [← inner_sub_left]
  exact (abs_real_inner_le_norm (θ - θ') (φ x a)).trans
    ((mul_le_mul_of_nonneg_left hφ (norm_nonneg _)).trans_eq (mul_one _))

/-- Boundedness `f_θ(x, a) ∈ [-1, 1]` for `θ ∈ B(0, 1)` and `‖φ(x, a)‖ ≤ 1`. -/
lemma linearEval_mem_Icc {𝒳 𝒜 : Type*} {d : ℕ}
    {φ : 𝒳 → 𝒜 → EuclideanSpace ℝ (Fin d)} {x : 𝒳} {a : 𝒜} (hφ : ‖φ x a‖ ≤ 1)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ unitBall d) :
    linearEval φ θ x a ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [Set.mem_Icc, ← abs_le]
  have h := abs_linearEval_sub_le hφ θ 0
  simp only [linearEval, inner_zero_left, sub_zero] at h
  exact h.trans (by simpa using mem_unitBall_iff.mp hθ)

/-- Difference bound `|f_θ(x, a) - f_{θ'}(x, a)| ≤ 2` for `θ, θ' ∈ B(0, 1)` and `‖φ(x, a)‖ ≤ 1`. -/
lemma abs_linearEval_sub_le_two {𝒳 𝒜 : Type*} {d : ℕ}
    {φ : 𝒳 → 𝒜 → EuclideanSpace ℝ (Fin d)} {x : 𝒳} {a : 𝒜} (hφ : ‖φ x a‖ ≤ 1)
    {θ θ' : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ unitBall d) (hθ' : θ' ∈ unitBall d) :
    |linearEval φ θ x a - linearEval φ θ' x a| ≤ 2 := by
  have h1 := linearEval_mem_Icc hφ hθ
  have h2 := linearEval_mem_Icc hφ hθ'
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end LinearModel

/-! ### Private Euclidean, integral, and matrix quadratic helpers -/

section MatrixHelpers

private lemma inner_eq_dotProduct {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ u v = u.ofLp ⬝ᵥ v.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

private lemma norm_sq_eq_dotProduct {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dotProduct]

private lemma integrable_finset_sum {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum μ s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
    congr 1
    exact ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)

private lemma dotProduct_mulVec_comm_of_isSymm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (x y : Fin d → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]

private lemma dotProduct_mulVec_posDef_bound {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) {γ : ℝ} (hγ : 0 < γ) (v u : Fin d → ℝ) :
    v ⬝ᵥ u ≤ γ * (v ⬝ᵥ (M *ᵥ v)) + (1 / (4 * γ)) * (u ⬝ᵥ (M⁻¹ *ᵥ u)) := by
  have hM_det_unit : IsUnit M.det := IsUnit.mk0 M.det hM.det_pos.ne'
  have hM_mul_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM_det_unit
  have hSymm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  let α : ℝ := 2 * γ
  have hα : 0 < α := by positivity
  let w : Fin d → ℝ := α • v - M⁻¹ *ᵥ u
  have hw_nonneg : 0 ≤ w ⬝ᵥ (M *ᵥ w) := by
    simpa using hM.posSemidef.dotProduct_mulVec_nonneg w
  have hMinv_u : M *ᵥ (M⁻¹ *ᵥ u) = u := by
    rw [mulVec_mulVec, hM_mul_inv, one_mulVec]
  have hcross : (M⁻¹ *ᵥ u) ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ u := by
    rw [dotProduct_mulVec_comm_of_isSymm hSymm (M⁻¹ *ᵥ u) v, hMinv_u]
  have hexp : w ⬝ᵥ (M *ᵥ w) =
      α ^ 2 * (v ⬝ᵥ (M *ᵥ v)) - 2 * α * (v ⬝ᵥ u) + u ⬝ᵥ (M⁻¹ *ᵥ u) := by
    dsimp only [w]
    rw [mulVec_sub, mulVec_smul, sub_dotProduct, smul_dotProduct, dotProduct_sub,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, hMinv_u, hcross,
      dotProduct_comm (M⁻¹ *ᵥ u) u]
    simp only [smul_eq_mul]
    ring
  rw [hexp] at hw_nonneg
  have hlin : (v ⬝ᵥ u) * (2 * α) ≤ α ^ 2 * (v ⬝ᵥ (M *ᵥ v)) + u ⬝ᵥ (M⁻¹ *ᵥ u) := by linarith
  rw [← le_div_iff₀ (show 0 < 2 * α by positivity)] at hlin
  calc v ⬝ᵥ u
      ≤ (α ^ 2 * (v ⬝ᵥ (M *ᵥ v)) + u ⬝ᵥ (M⁻¹ *ᵥ u)) / (2 * α) := hlin
    _ = γ * (v ⬝ᵥ (M *ᵥ v)) + (1 / (4 * γ)) * (u ⬝ᵥ (M⁻¹ *ᵥ u)) := by
        dsimp only [α]
        field_simp [hγ.ne']
        ring

private lemma measurable_quadForm {α : Type*} [MeasurableSpace α] {d : ℕ}
    {g : α → Fin d → ℝ} (hg : ∀ i : Fin d, Measurable fun a ↦ g a i)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    Measurable fun a ↦ g a ⬝ᵥ (M *ᵥ g a) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    (hg i).mul (measurable_const.mul (hg j))

private lemma prod_nonneg_le_sum_div_pow {d : ℕ} (hd : 1 ≤ d) {a : Fin d → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    ∏ i : Fin d, a i ≤ ((∑ i : Fin d, a i) / (d : ℝ)) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hw_sum : ∑ _i : Fin d, (d : ℝ)⁻¹ = 1 := by simp [mul_inv_cancel₀ hd_pos.ne']
  have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin d ↦ (d : ℝ)⁻¹) a (fun _ _ ↦ inv_nonneg.mpr hd_pos.le) hw_sum
    (fun i _ ↦ ha i)
  have hgm_nonneg : 0 ≤ ∏ i ∈ Finset.univ, a i ^ ((d : ℝ)⁻¹) :=
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (ha i) _
  have hpow := pow_le_pow_left₀ hgm_nonneg hgm d
  have hlhs : (∏ i ∈ Finset.univ, a i ^ ((d : ℝ)⁻¹)) ^ d = ∏ i : Fin d, a i := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦ Real.rpow_inv_natCast_pow (ha i) (by omega)
  have hrhs : ∑ i ∈ Finset.univ, (d : ℝ)⁻¹ * a i = (∑ i : Fin d, a i) / (d : ℝ) := by
    rw [← Finset.mul_sum, inv_mul_eq_div]
  rwa [hlhs, hrhs] at hpow

end MatrixHelpers

/-! ### Type-A linear decoupling bound (`dc ≤ d`, Section 4.1) -/

section TypeALinearDecoupling

private lemma measurable_coord_of_measurable {α : Type*} [MeasurableSpace α] {d : ℕ}
    {g : α → EuclideanSpace ℝ (Fin d)} (hg : Measurable g) (i : Fin d) :
    Measurable fun a ↦ (g a).ofLp i :=
  ((continuous_apply i).comp (PiLp.continuous_ofLp 2 fun _ : Fin d ↦ ℝ)).measurable.comp hg

private lemma coord_abs_le_one_of_norm_le_one {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ ≤ 1) (i : Fin d) :
    |v.ofLp i| ≤ 1 :=
  (PiLp.norm_apply_le v i).trans hv

private lemma integrable_coord_mul {α : Type*} [MeasurableSpace α] {d : ℕ}
    {g : α → EuclideanSpace ℝ (Fin d)} (hg : ∀ a, ‖g a‖ ≤ 1) (hg_meas : Measurable g)
    (μ : Measure α) [IsProbabilityMeasure μ] (i j : Fin d) :
    Integrable (fun a ↦ (g a).ofLp i * (g a).ofLp j) μ := by
  have hm : Measurable fun a ↦ (g a).ofLp i * (g a).ofLp j :=
    (measurable_coord_of_measurable hg_meas i).mul (measurable_coord_of_measurable hg_meas j)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun a ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hi := coord_abs_le_one_of_norm_le_one (hg a) i
  have hj := coord_abs_le_one_of_norm_le_one (hg a) j
  nlinarith [abs_nonneg ((g a).ofLp i), abs_nonneg ((g a).ofLp j)]

private noncomputable def featureCov {𝒳 𝒜 : Type*} [MeasurableSpace 𝒜] {d : ℕ}
    (φ : 𝒳 → 𝒜 → EuclideanSpace ℝ (Fin d)) (x : 𝒳)
    (P : Measure (EuclideanSpace ℝ (Fin d) × 𝒜)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j : Fin d ↦ ∫ p : EuclideanSpace ℝ (Fin d) × 𝒜,
    (φ x p.2).ofLp i * (φ x p.2).ofLp j ∂P

private lemma isSymm_featureCov {𝒳 𝒜 : Type*} [MeasurableSpace 𝒜] {d : ℕ}
    (φ : 𝒳 → 𝒜 → EuclideanSpace ℝ (Fin d)) (x : 𝒳)
    (P : Measure (EuclideanSpace ℝ (Fin d) × 𝒜)) :
    (featureCov φ x P).IsSymm := by
  ext i j
  simp only [featureCov, Matrix.transpose_apply, Matrix.of_apply]
  exact integral_congr_ae (ae_of_all _ fun p ↦ mul_comm _ _)

private lemma posSemidef_featureCov {𝒳 𝒜 : Type*} [MeasurableSpace 𝒜] {d : ℕ}
    {φ : 𝒳 → 𝒜 → EuclideanSpace ℝ (Fin d)} (hφ : ∀ x a, ‖φ x a‖ ≤ 1)
    (hφ_meas : ∀ x, Measurable (φ x)) (x : 𝒳)
    (P : Measure (EuclideanSpace ℝ (Fin d) × 𝒜)) [IsProbabilityMeasure P] :
    (featureCov φ x P).PosSemidef := by
  have hint : ∀ i j : Fin d, Integrable (fun p : EuclideanSpace ℝ (Fin d) × 𝒜 ↦
      (φ x p.2).ofLp i * (φ x p.2).ofLp j) P :=
    integrable_coord_mul (g := fun p : EuclideanSpace ℝ (Fin d) × 𝒜 ↦ φ x p.2)
      (fun p ↦ hφ x p.2) ((hφ_meas x).comp measurable_snd) P
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_featureCov φ x P)) fun v ↦ ?_
  have hsum_eq : star v ⬝ᵥ (featureCov φ x P *ᵥ v) =
      ∫ p : EuclideanSpace ℝ (Fin d) × 𝒜, (∑ i : Fin d, v i * (φ x p.2).ofLp i) ^ 2 ∂P := by
    simp only [star_trivial, dotProduct, mulVec, featureCov, Matrix.of_apply, Finset.mul_sum]
    have hswap1 : ∑ i : Fin d, ∑ j : Fin d,
        v i * ((∫ p, (φ x p.2).ofLp i * (φ x p.2).ofLp j ∂P) * v j) =
        ∑ i : Fin d, ∫ p, ∑ j : Fin d,
          v i * v j * ((φ x p.2).ofLp i * (φ x p.2).ofLp j) ∂P := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrow : ∑ j : Fin d, v i * ((∫ p, (φ x p.2).ofLp i * (φ x p.2).ofLp j ∂P) * v j) =
          ∑ j : Fin d, ∫ p, v i * v j * ((φ x p.2).ofLp i * (φ x p.2).ofLp j) ∂P := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcomm : v i * ((∫ p, (φ x p.2).ofLp i * (φ x p.2).ofLp j ∂P) * v j) =
            (v i * v j) * ∫ p, (φ x p.2).ofLp i * (φ x p.2).ofLp j ∂P := by ring
        rw [hcomm, ← integral_const_mul]
      rw [hrow, ← integral_sum_finset P Finset.univ
        fun j _ ↦ (hint i j).const_mul (v i * v j)]
    have hswap2 : (∑ i : Fin d, ∫ p, ∑ j : Fin d,
        v i * v j * ((φ x p.2).ofLp i * (φ x p.2).ofLp j) ∂P) =
        ∫ p, ∑ i : Fin d, ∑ j : Fin d,
          v i * v j * ((φ x p.2).ofLp i * (φ x p.2).ofLp j) ∂P :=
      (integral_sum_finset P Finset.univ fun i _ ↦
        integrable_finset_sum P Finset.univ fun j _ ↦ (hint i j).const_mul (v i * v j)).symm
    rw [hswap1, hswap2]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum_eq]
  exact integral_nonneg fun _ ↦ sq_nonneg _

private lemma integral_quad_featureCov {𝒳 𝒜 : Type*} [MeasurableSpace 𝒜] {d : ℕ}
    {φ : 𝒳 → 𝒜 → EuclideanSpace ℝ (Fin d)} (hφ : ∀ x a, ‖φ x a‖ ≤ 1)
    (hφ_meas : ∀ x, Measurable (φ x)) (x : 𝒳)
    (P : Measure (EuclideanSpace ℝ (Fin d) × 𝒜)) [IsProbabilityMeasure P]
    (A : Matrix (Fin d) (Fin d) ℝ) :
    (∫ p : EuclideanSpace ℝ (Fin d) × 𝒜,
      (φ x p.2).ofLp ⬝ᵥ (A *ᵥ (φ x p.2).ofLp) ∂P) = (A * featureCov φ x P).trace := by
  have hint : ∀ i j : Fin d, Integrable (fun p : EuclideanSpace ℝ (Fin d) × 𝒜 ↦
      (φ x p.2).ofLp i * (φ x p.2).ofLp j) P :=
    integrable_coord_mul (g := fun p : EuclideanSpace ℝ (Fin d) × 𝒜 ↦ φ x p.2)
      (fun p ↦ hφ x p.2) ((hφ_meas x).comp measurable_snd) P
  have hpt : ∀ p : EuclideanSpace ℝ (Fin d) × 𝒜,
      (φ x p.2).ofLp ⬝ᵥ (A *ᵥ (φ x p.2).ofLp) =
        ∑ i : Fin d, ∑ j : Fin d, A i j * ((φ x p.2).ofLp j * (φ x p.2).ofLp i) := by
    intro p
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hpt]
  have h1 : (∫ p, ∑ i : Fin d, ∑ j : Fin d,
      A i j * ((φ x p.2).ofLp j * (φ x p.2).ofLp i) ∂P) =
      ∑ i : Fin d, ∫ p, ∑ j : Fin d, A i j * ((φ x p.2).ofLp j * (φ x p.2).ofLp i) ∂P :=
    integral_sum_finset P Finset.univ fun i _ ↦
      integrable_finset_sum P Finset.univ fun j _ ↦ (hint j i).const_mul (A i j)
  rw [h1]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, featureCov, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_sum_finset P Finset.univ fun j _ ↦ (hint j i).const_mul (A i j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul]

/-- **Type-A linear decoupling bound** (Section 4.1 of `arXiv:2610.19513v1`):
for the linear reward class `f_θ(x, a) = ⟨θ, φ(x, a)⟩` with `Θ ⊆ B(0, 1)`, `θ_* ∈ Θ`, and
`‖φ(x, a)‖ ≤ 1`, the Type-A decoupling inequality holds with constant `dc = d`. -/
theorem isDecouplingCoeffA_linear {𝒳 𝒜 : Type*} [MeasurableSpace 𝒜] {d : ℕ}
    {φ : 𝒳 → 𝒜 → EuclideanSpace ℝ (Fin d)} (hφ : ∀ x a, ‖φ x a‖ ≤ 1)
    (hφ_meas : ∀ x, Measurable (φ x))
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ : Θ ⊆ unitBall d)
    {θStar : EuclideanSpace ℝ (Fin d)} (hθStar : θStar ∈ Θ) :
    IsDecouplingCoeffA (linearEval φ) Θ θStar (d : ℝ) := by
  refine ⟨Nat.cast_nonneg d, fun γ hγ x P hP hsupp ↦ ?_⟩
  have hθStar_ball : θStar ∈ unitBall d := hΘ hθStar
  have hθStar_norm : ‖θStar‖ ≤ 1 := mem_unitBall_iff.mp hθStar_ball
  have hP_unitBall : P (unitBall d ×ˢ Set.univ)ᶜ = 0 := by
    refine measure_mono_null ?_ hsupp
    intro p hp
    simp only [Set.mem_compl_iff, Set.mem_prod, Set.mem_univ, and_true] at hp ⊢
    exact fun hmem ↦ hp (hΘ hmem)
  have hae_P : ∀ᵐ p ∂P, p.1 ∈ unitBall d := by
    rw [ae_iff]
    convert hP_unitBall using 2
    ext p; simp
  have hae_fst : ∀ᵐ f ∂P.fst, f ∈ unitBall d := by
    rw [ae_iff]
    change P.fst (unitBall d)ᶜ = 0
    rw [Measure.fst_apply (measurableSet_unitBall d).compl]
    convert hP_unitBall using 2
    ext p; simp
  let covMat := featureCov φ x P
  have hcov_psd : covMat.PosSemidef := posSemidef_featureCov hφ hφ_meas x P
  have hint_snd_cov : ∀ i j : Fin d, Integrable (fun a : 𝒜 ↦
      (φ x a).ofLp i * (φ x a).ofLp j) P.snd :=
    integrable_coord_mul (g := φ x) (hφ x) (hφ_meas x) P.snd
  have hcov_snd : ∀ i j : Fin d,
      covMat i j = ∫ a : 𝒜, (φ x a).ofLp i * (φ x a).ofLp j ∂P.snd := by
    intro i j
    simp only [covMat, featureCov, Matrix.of_apply]
    rw [Measure.snd, integral_map measurable_snd.aemeasurable
      (hint_snd_cov i j).aestronglyMeasurable]
  have hint_lhs : Integrable (fun p : EuclideanSpace ℝ (Fin d) × 𝒜 ↦
      linearEval φ p.1 x p.2 - linearEval φ θStar x p.2) P := by
    have hm : Measurable fun p : EuclideanSpace ℝ (Fin d) × 𝒜 ↦
        linearEval φ p.1 x p.2 - linearEval φ θStar x p.2 := by
      have h1 : Measurable fun p : EuclideanSpace ℝ (Fin d) × 𝒜 ↦
          inner ℝ (p.1 - θStar) (φ x p.2) :=
        continuous_inner.measurable.comp
          ((measurable_fst.sub measurable_const).prodMk ((hφ_meas x).comp measurable_snd))
      simpa [linearEval, inner_sub_left] using h1
    refine Integrable.of_bound hm.aestronglyMeasurable 2 ?_
    filter_upwards [hae_P] with p hp
    rw [Real.norm_eq_abs]
    exact abs_linearEval_sub_le_two (hφ x p.2) hp hθStar_ball
  have hint_sq_prod : Integrable (fun q : EuclideanSpace ℝ (Fin d) × 𝒜 ↦
      (linearEval φ q.1 x q.2 - linearEval φ θStar x q.2) ^ 2) (P.fst.prod P.snd) := by
    have hm : Measurable fun q : EuclideanSpace ℝ (Fin d) × 𝒜 ↦
        (linearEval φ q.1 x q.2 - linearEval φ θStar x q.2) ^ 2 := by
      have h1 : Measurable fun q : EuclideanSpace ℝ (Fin d) × 𝒜 ↦
          inner ℝ (q.1 - θStar) (φ x q.2) :=
        continuous_inner.measurable.comp
          ((measurable_fst.sub measurable_const).prodMk ((hφ_meas x).comp measurable_snd))
      simpa [linearEval, inner_sub_left] using h1.pow_const 2
    have hae_prod : ∀ᵐ q ∂(P.fst.prod P.snd), q.1 ∈ unitBall d := by
      rw [ae_iff]
      have hset : {q : EuclideanSpace ℝ (Fin d) × 𝒜 | ¬q.1 ∈ unitBall d} =
          (unitBall d)ᶜ ×ˢ Set.univ := by ext q; simp
      rw [hset, Measure.prod_prod]
      have hfst0 : P.fst (unitBall d)ᶜ = 0 := ae_iff.mp hae_fst
      simp [hfst0]
    refine Integrable.of_bound hm.aestronglyMeasurable 4 ?_
    filter_upwards [hae_prod] with q hq
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have habs := abs_linearEval_sub_le_two (hφ x q.2) hq hθStar_ball
    have hsq : |linearEval φ q.1 x q.2 - linearEval φ θStar x q.2| ^ 2 ≤ (2 : ℝ) ^ 2 := by gcongr
    rw [sq_abs] at hsq
    linarith
  have hswap_sq : (∫ a : 𝒜, ∫ f : EuclideanSpace ℝ (Fin d),
      (linearEval φ f x a - linearEval φ θStar x a) ^ 2 ∂P.fst ∂P.snd) =
      ∫ f : EuclideanSpace ℝ (Fin d), ∫ a : 𝒜,
        (linearEval φ f x a - linearEval φ θStar x a) ^ 2 ∂P.snd ∂P.fst :=
    (MeasureTheory.integral_integral_swap hint_sq_prod).symm
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  let ε : ℝ := δ / (8 * γ)
  have hε : 0 < ε := by positivity
  let covMatEps : Matrix (Fin d) (Fin d) ℝ := covMat + ε • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hcovEps : covMatEps.PosDef := (Matrix.PosDef.one.smul hε).posSemidef_add hcov_psd
  let v : EuclideanSpace ℝ (Fin d) × 𝒜 → Fin d → ℝ := fun p ↦ (p.1 - θStar).ofLp
  let u : EuclideanSpace ℝ (Fin d) × 𝒜 → Fin d → ℝ := fun p ↦ (φ x p.2).ofLp
  have hpt : ∀ p : EuclideanSpace ℝ (Fin d) × 𝒜,
      linearEval φ p.1 x p.2 - linearEval φ θStar x p.2 ≤
        γ * (v p ⬝ᵥ (covMatEps *ᵥ v p)) + (1 / (4 * γ)) * (u p ⬝ᵥ (covMatEps⁻¹ *ᵥ u p)) := by
    intro p
    have hlhs : linearEval φ p.1 x p.2 - linearEval φ θStar x p.2 = v p ⬝ᵥ u p := by
      simp only [linearEval, inner_eq_dotProduct, WithLp.ofLp_sub, sub_dotProduct, v, u]
    rw [hlhs]
    exact dotProduct_mulVec_posDef_bound hcovEps hγ (v p) (u p)
  have hint_quad_v : Integrable (fun p : EuclideanSpace ℝ (Fin d) × 𝒜 ↦
      v p ⬝ᵥ (covMatEps *ᵥ v p)) P := by
    have hm : Measurable fun p : EuclideanSpace ℝ (Fin d) × 𝒜 ↦ v p ⬝ᵥ (covMatEps *ᵥ v p) :=
      measurable_quadForm
        (fun i ↦ measurable_coord_of_measurable (measurable_fst.sub measurable_const) i) covMatEps
    let C : ℝ := ∑ i : Fin d, ∑ j : Fin d, |covMatEps i j| * 4
    refine Integrable.of_bound hm.aestronglyMeasurable C ?_
    filter_upwards [hae_P] with p hp
    have hnorm_v : ‖p.1 - θStar‖ ≤ 2 := by
      calc ‖p.1 - θStar‖ ≤ ‖p.1‖ + ‖θStar‖ := norm_sub_le p.1 θStar
        _ ≤ 1 + 1 := add_le_add (mem_unitBall_iff.mp hp) hθStar_norm
        _ = 2 := by norm_num
    rw [Real.norm_eq_abs]
    simp only [dotProduct, mulVec, Finset.mul_sum, C]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_mul]
    have hi : |v p i| ≤ 2 := (PiLp.norm_apply_le (p.1 - θStar) i).trans hnorm_v
    have hj : |v p j| ≤ 2 := (PiLp.norm_apply_le (p.1 - θStar) j).trans hnorm_v
    calc |v p i| * (|covMatEps i j| * |v p j|)
        = |covMatEps i j| * (|v p i| * |v p j|) := by ring
      _ ≤ |covMatEps i j| * (2 * 2) := by gcongr
      _ = |covMatEps i j| * 4 := by ring
  have hint_quad_u : Integrable (fun p : EuclideanSpace ℝ (Fin d) × 𝒜 ↦
      u p ⬝ᵥ (covMatEps⁻¹ *ᵥ u p)) P := by
    have hm : Measurable fun p : EuclideanSpace ℝ (Fin d) × 𝒜 ↦ u p ⬝ᵥ (covMatEps⁻¹ *ᵥ u p) :=
      measurable_quadForm
        (fun i ↦ measurable_coord_of_measurable ((hφ_meas x).comp measurable_snd) i) covMatEps⁻¹
    let C : ℝ := ∑ i : Fin d, ∑ j : Fin d, |covMatEps⁻¹ i j|
    refine Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    simp only [dotProduct, mulVec, Finset.mul_sum, C]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_mul]
    have hi : |u p i| ≤ 1 := coord_abs_le_one_of_norm_le_one (hφ x p.2) i
    have hj : |u p j| ≤ 1 := coord_abs_le_one_of_norm_le_one (hφ x p.2) j
    calc |u p i| * (|covMatEps⁻¹ i j| * |u p j|)
        = |covMatEps⁻¹ i j| * (|u p i| * |u p j|) := by ring
      _ ≤ |covMatEps⁻¹ i j| * (1 * 1) := by gcongr
      _ = |covMatEps⁻¹ i j| := by ring
  have h_int_u : ∫ p : EuclideanSpace ℝ (Fin d) × 𝒜,
      u p ⬝ᵥ (covMatEps⁻¹ *ᵥ u p) ∂P ≤ (d : ℝ) := by
    dsimp only [u]
    rw [integral_quad_featureCov (𝒳 := 𝒳) (𝒜 := 𝒜) hφ hφ_meas x P covMatEps⁻¹]
    have hmat_id : covMatEps⁻¹ * covMat = (1 : Matrix (Fin d) (Fin d) ℝ) - ε • covMatEps⁻¹ := by
      have hcov_eq : covMat = covMatEps - ε • (1 : Matrix (Fin d) (Fin d) ℝ) := by simp [covMatEps]
      rw [hcov_eq, Matrix.mul_sub,
        Matrix.nonsing_inv_mul _ (IsUnit.mk0 covMatEps.det hcovEps.det_pos.ne'),
        Matrix.mul_smul, Matrix.mul_one]
    change (covMatEps⁻¹ * covMat).trace ≤ (d : ℝ)
    rw [hmat_id, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Matrix.trace_smul,
      smul_eq_mul]
    have hinv_tr_nonneg : 0 ≤ covMatEps⁻¹.trace := hcovEps.inv.posSemidef.trace_nonneg
    nlinarith
  have h_int_v : ∫ p : EuclideanSpace ℝ (Fin d) × 𝒜, v p ⬝ᵥ (covMatEps *ᵥ v p) ∂P ≤
      (∫ a : 𝒜, ∫ f : EuclideanSpace ℝ (Fin d),
        (linearEval φ f x a - linearEval φ θStar x a) ^ 2 ∂P.fst ∂P.snd) + 4 * ε := by
    have hm_fst : Measurable fun f : EuclideanSpace ℝ (Fin d) ↦
        ((f - θStar).ofLp) ⬝ᵥ (covMatEps *ᵥ (f - θStar).ofLp) :=
      measurable_quadForm
        (fun i ↦ measurable_coord_of_measurable (measurable_id.sub measurable_const) i) covMatEps
    have hfst_eq : ∫ p : EuclideanSpace ℝ (Fin d) × 𝒜, v p ⬝ᵥ (covMatEps *ᵥ v p) ∂P =
        ∫ f : EuclideanSpace ℝ (Fin d),
          ((f - θStar).ofLp) ⬝ᵥ (covMatEps *ᵥ (f - θStar).ofLp) ∂P.fst := by
      rw [Measure.fst, integral_map measurable_fst.aemeasurable hm_fst.aestronglyMeasurable]
    rw [hfst_eq, hswap_sq]
    have hpt_f : ∀ f : EuclideanSpace ℝ (Fin d),
        ((f - θStar).ofLp) ⬝ᵥ (covMatEps *ᵥ (f - θStar).ofLp) =
          (∫ a : 𝒜, (linearEval φ f x a - linearEval φ θStar x a) ^ 2 ∂P.snd) +
            ε * ‖f - θStar‖ ^ 2 := by
      intro f
      have hsplit : ((f - θStar).ofLp) ⬝ᵥ (covMatEps *ᵥ (f - θStar).ofLp) =
          ((f - θStar).ofLp) ⬝ᵥ (covMat *ᵥ (f - θStar).ofLp) + ε * ‖f - θStar‖ ^ 2 := by
        simp only [covMatEps, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
          Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, norm_sq_eq_dotProduct]
      rw [hsplit]
      congr 1
      simp only [dotProduct, mulVec, hcov_snd, Finset.mul_sum]
      have hpull : ∑ i : Fin d, ∑ j : Fin d,
          (f - θStar).ofLp i * ((∫ a : 𝒜, (φ x a).ofLp i * (φ x a).ofLp j ∂P.snd) *
            (f - θStar).ofLp j) =
          ∫ a : 𝒜, ∑ i : Fin d, ∑ j : Fin d,
            (f - θStar).ofLp i * (f - θStar).ofLp j *
              ((φ x a).ofLp i * (φ x a).ofLp j) ∂P.snd := by
        have hstep1 : ∑ i : Fin d, ∑ j : Fin d,
            (f - θStar).ofLp i * ((∫ a : 𝒜, (φ x a).ofLp i * (φ x a).ofLp j ∂P.snd) *
              (f - θStar).ofLp j) =
            ∑ i : Fin d, ∫ a : 𝒜, ∑ j : Fin d,
              (f - θStar).ofLp i * (f - θStar).ofLp j *
                ((φ x a).ofLp i * (φ x a).ofLp j) ∂P.snd := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hrow : ∑ j : Fin d,
              (f - θStar).ofLp i * ((∫ a : 𝒜, (φ x a).ofLp i * (φ x a).ofLp j ∂P.snd) *
                (f - θStar).ofLp j) =
              ∑ j : Fin d, ∫ a : 𝒜,
                (f - θStar).ofLp i * (f - θStar).ofLp j *
                  ((φ x a).ofLp i * (φ x a).ofLp j) ∂P.snd := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hcomm : (f - θStar).ofLp i *
                ((∫ a : 𝒜, (φ x a).ofLp i * (φ x a).ofLp j ∂P.snd) * (f - θStar).ofLp j) =
                ((f - θStar).ofLp i * (f - θStar).ofLp j) *
                  ∫ a : 𝒜, (φ x a).ofLp i * (φ x a).ofLp j ∂P.snd := by ring
            rw [hcomm, ← integral_const_mul]
          rw [hrow, ← integral_sum_finset P.snd Finset.univ fun j _ ↦
            (hint_snd_cov i j).const_mul ((f - θStar).ofLp i * (f - θStar).ofLp j)]
        rw [hstep1, ← integral_sum_finset P.snd Finset.univ fun i _ ↦
          integrable_finset_sum P.snd Finset.univ fun j _ ↦
            (hint_snd_cov i j).const_mul ((f - θStar).ofLp i * (f - θStar).ofLp j)]
      rw [hpull]
      refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
      dsimp only
      have hlin : linearEval φ f x a - linearEval φ θStar x a =
          ∑ i : Fin d, (f - θStar).ofLp i * (φ x a).ofLp i := by
        simp only [linearEval, inner_eq_dotProduct, WithLp.ofLp_sub, dotProduct, Pi.sub_apply,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hlin, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    simp_rw [hpt_f]
    have hint_f1 : Integrable (fun f : EuclideanSpace ℝ (Fin d) ↦
        ∫ a : 𝒜, (linearEval φ f x a - linearEval φ θStar x a) ^ 2 ∂P.snd) P.fst :=
      hint_sq_prod.integral_prod_left
    have hint_f2 : Integrable (fun f : EuclideanSpace ℝ (Fin d) ↦ ε * ‖f - θStar‖ ^ 2) P.fst := by
      have hm : Measurable fun f : EuclideanSpace ℝ (Fin d) ↦ ε * ‖f - θStar‖ ^ 2 :=
        measurable_const.mul
          ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).measurable
      refine Integrable.of_bound hm.aestronglyMeasurable (ε * 4) ?_
      filter_upwards [hae_fst] with f hf
      rw [Real.norm_of_nonneg (by positivity)]
      have hn : ‖f - θStar‖ ≤ 2 := by
        calc ‖f - θStar‖ ≤ ‖f‖ + ‖θStar‖ := norm_sub_le f θStar
          _ ≤ 1 + 1 := add_le_add (mem_unitBall_iff.mp hf) hθStar_norm
          _ = 2 := by norm_num
      have hsq : ‖f - θStar‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (f - θStar)]
      exact mul_le_mul_of_nonneg_left hsq hε.le
    rw [integral_add hint_f1 hint_f2, integral_const_mul]
    have hint_norm : ∫ f : EuclideanSpace ℝ (Fin d), ‖f - θStar‖ ^ 2 ∂P.fst ≤ 4 := by
      calc ∫ f : EuclideanSpace ℝ (Fin d), ‖f - θStar‖ ^ 2 ∂P.fst
          ≤ ∫ _f : EuclideanSpace ℝ (Fin d), (4 : ℝ) ∂P.fst := by
            refine integral_mono_ae ((hint_f2.div_const ε).congr (ae_of_all _ fun f ↦ by
              simp [mul_div_cancel_left₀ _ hε.ne'])) (integrable_const 4) ?_
            filter_upwards [hae_fst] with f hf
            have hn : ‖f - θStar‖ ≤ 2 := by
              calc ‖f - θStar‖ ≤ ‖f‖ + ‖θStar‖ := norm_sub_le f θStar
                _ ≤ 1 + 1 := add_le_add (mem_unitBall_iff.mp hf) hθStar_norm
                _ = 2 := by norm_num
            nlinarith [norm_nonneg (f - θStar)]
        _ = 4 := by simp [probReal_univ]
    linarith [mul_le_mul_of_nonneg_left hint_norm hε.le]
  calc ∫ p : EuclideanSpace ℝ (Fin d) × 𝒜, (linearEval φ p.1 x p.2 - linearEval φ θStar x p.2) ∂P
      ≤ ∫ p : EuclideanSpace ℝ (Fin d) × 𝒜,
          (γ * (v p ⬝ᵥ (covMatEps *ᵥ v p)) +
            (1 / (4 * γ)) * (u p ⬝ᵥ (covMatEps⁻¹ *ᵥ u p))) ∂P :=
        integral_mono hint_lhs
          ((hint_quad_v.const_mul γ).add (hint_quad_u.const_mul (1 / (4 * γ)))) hpt
    _ = γ * (∫ p, v p ⬝ᵥ (covMatEps *ᵥ v p) ∂P) +
          (1 / (4 * γ)) * (∫ p, u p ⬝ᵥ (covMatEps⁻¹ *ᵥ u p) ∂P) := by
        rw [integral_add (hint_quad_v.const_mul γ) (hint_quad_u.const_mul (1 / (4 * γ))),
          integral_const_mul, integral_const_mul]
    _ ≤ γ * ((∫ a : 𝒜, ∫ f : EuclideanSpace ℝ (Fin d),
            (linearEval φ f x a - linearEval φ θStar x a) ^ 2 ∂P.fst ∂P.snd) + 4 * ε) +
          (1 / (4 * γ)) * (d : ℝ) := by
        gcongr
    _ = (d : ℝ) / (4 * γ) + γ * (∫ a : 𝒜, ∫ f : EuclideanSpace ℝ (Fin d),
          (linearEval φ f x a - linearEval φ θStar x a) ^ 2 ∂P.fst ∂P.snd) + 4 * γ * ε := by
        ring
    _ < (d : ℝ) / (4 * γ) + γ * (∫ a : 𝒜, ∫ f : EuclideanSpace ℝ (Fin d),
          (linearEval φ f x a - linearEval φ θStar x a) ^ 2 ∂P.fst ∂P.snd) + δ := by
        have hδ_eq : 4 * γ * ε = δ / 2 := by
          dsimp only [ε]
          field_simp [hγ.ne']
          norm_num
        linarith

/-- **Type-A linear decoupling upper bound** `decouplingCoeffA ≤ d` (Section 4.1). -/
theorem decouplingCoeffA_linear_le {𝒳 𝒜 : Type*} [MeasurableSpace 𝒜] {d : ℕ}
    {φ : 𝒳 → 𝒜 → EuclideanSpace ℝ (Fin d)} (hφ : ∀ x a, ‖φ x a‖ ≤ 1)
    (hφ_meas : ∀ x, Measurable (φ x))
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ : Θ ⊆ unitBall d)
    {θStar : EuclideanSpace ℝ (Fin d)} (hθStar : θStar ∈ Θ) :
    decouplingCoeffA (linearEval φ) Θ θStar ≤ (d : ℝ) :=
  decouplingCoeffA_le_of_isDecouplingCoeffA (isDecouplingCoeffA_linear hφ hφ_meas hΘ hθStar)

end TypeALinearDecoupling

/-! ### Type-B linear decoupling bound (`dc_T ≤ 48 d log(2T)`, Section 4.1) -/

section TypeBLinearDecoupling

private noncomputable def designMatrix {d T : ℕ} (xVec : Fin T → Fin d → ℝ) (n : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((T : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ) +
    ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < n),
      Matrix.vecMulVec (xVec s) (xVec s)

private lemma designMatrix_posDef {d T : ℕ} (hT : 1 ≤ T) (xVec : Fin T → Fin d → ℝ) (n : ℕ) :
    (designMatrix xVec n).PosDef := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hbase : (((T : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (inv_pos.mpr hT_pos)
  have hsum : (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < n),
      Matrix.vecMulVec (xVec s) (xVec s)).PosSemidef :=
    Matrix.posSemidef_sum _ fun s _ ↦ by
      simpa using Matrix.posSemidef_vecMulVec_self_star (xVec s)
  exact hbase.add_posSemidef hsum

private lemma designMatrix_succ {d T : ℕ} (xVec : Fin T → Fin d → ℝ) (k : Fin T) :
    designMatrix xVec (k.1 + 1) =
      designMatrix xVec k.1 + Matrix.vecMulVec (xVec k) (xVec k) := by
  unfold designMatrix
  have hfilt : Finset.univ.filter (fun s : Fin T ↦ s.1 < k.1 + 1) =
      insert k (Finset.univ.filter (fun s : Fin T ↦ s.1 < k.1)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilt, Finset.sum_insert (by simp), add_comm (Matrix.vecMulVec (xVec k) (xVec k)), add_assoc]

private lemma det_designMatrix_succ {d T : ℕ} (hT : 1 ≤ T) (xVec : Fin T → Fin d → ℝ)
    (k : Fin T) :
    (designMatrix xVec (k.1 + 1)).det =
      (designMatrix xVec k.1).det *
        (1 + xVec k ⬝ᵥ ((designMatrix xVec k.1)⁻¹ *ᵥ xVec k)) := by
  have hVk := designMatrix_posDef hT xVec k.1
  rw [designMatrix_succ, Matrix.vecMulVec_eq Unit,
    Matrix.det_add_replicateCol_mul_replicateRow
      (IsUnit.mk0 _ hVk.det_pos.ne') (xVec k) (xVec k)]
  congr 1
  rw [Matrix.det_unique, Matrix.add_apply, Matrix.one_apply_eq]
  congr 1
  simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply, dotProduct,
    mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma det_designMatrix_zero {d T : ℕ} (xVec : Fin T → Fin d → ℝ) :
    (designMatrix xVec 0).det = ((T : ℝ)⁻¹) ^ d := by
  simp [designMatrix, Fintype.card_fin]

private lemma det_designMatrix_T_le {d T : ℕ} (hd : 1 ≤ d) (hT : 1 ≤ T)
    {xVec : Fin T → Fin d → ℝ} (hx : ∀ k : Fin T, xVec k ⬝ᵥ xVec k ≤ 1) :
    (designMatrix xVec T).det ≤ (2 * (T : ℝ)) ^ d := by
  have hVT := designMatrix_posDef hT xVec T
  have hhad := hVT.posSemidef.det_le_prod_diag
  have hamgm := prod_nonneg_le_sum_div_pow hd (fun i : Fin d ↦ hVT.posSemidef.diag_nonneg (i := i))
  have htr_eq : (∑ i : Fin d, designMatrix xVec T i i) = (designMatrix xVec T).trace := rfl
  have htr_le : (designMatrix xVec T).trace ≤ (d : ℝ) + (T : ℝ) := by
    have hfilt : Finset.univ.filter (fun s : Fin T ↦ s.1 < T) = Finset.univ := by
      ext s
      simp
    simp only [designMatrix, hfilt, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul, Matrix.trace_sum]
    have h1 : (T : ℝ)⁻¹ * (d : ℝ) ≤ (d : ℝ) := by
      calc (T : ℝ)⁻¹ * (d : ℝ) ≤ 1 * (d : ℝ) := by
            gcongr
            exact inv_le_one_of_one_le₀ (by exact_mod_cast hT)
        _ = (d : ℝ) := one_mul _
    have h2 : ∑ s : Fin T, (Matrix.vecMulVec (xVec s) (xVec s)).trace ≤ (T : ℝ) := by
      calc ∑ s : Fin T, (Matrix.vecMulVec (xVec s) (xVec s)).trace
          = ∑ s : Fin T, xVec s ⬝ᵥ xVec s := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            simp [Matrix.trace, Matrix.vecMulVec, dotProduct]
        _ ≤ ∑ _s : Fin T, (1 : ℝ) := Finset.sum_le_sum fun s _ ↦ hx s
        _ = (T : ℝ) := by simp
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hT_ge_one : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdiv_le : (designMatrix xVec T).trace / (d : ℝ) ≤ 2 * (T : ℝ) := by
    rw [div_le_iff₀ hd_pos]
    nlinarith
  have hdiv_nonneg : 0 ≤ (designMatrix xVec T).trace / (d : ℝ) :=
    div_nonneg hVT.posSemidef.trace_nonneg hd_pos.le
  rw [htr_eq] at hamgm
  exact hhad.trans (hamgm.trans (pow_le_pow_left₀ hdiv_nonneg hdiv_le d))

private lemma sum_min_one_leverage_le {d T : ℕ} (hd : 1 ≤ d) (hT : 1 ≤ T)
    {xVec : Fin T → Fin d → ℝ} (hx : ∀ k : Fin T, xVec k ⬝ᵥ xVec k ≤ 1) :
    ∑ k : Fin T, min (1 : ℝ) (xVec k ⬝ᵥ ((designMatrix xVec k.1)⁻¹ *ᵥ xVec k)) ≤
      4 * (d : ℝ) * Real.log (2 * (T : ℝ)) := by
  let w : Fin T → ℝ := fun k ↦ xVec k ⬝ᵥ ((designMatrix xVec k.1)⁻¹ *ᵥ xVec k)
  have hw_nonneg : ∀ k : Fin T, 0 ≤ w k := fun k ↦ by
    have hpos := (designMatrix_posDef hT xVec k.1).inv.posSemidef.dotProduct_mulVec_nonneg (xVec k)
    simpa [w] using hpos
  have hstep : ∀ k : Fin T,
      min (1 : ℝ) (w k) ≤
        2 * (Real.log (designMatrix xVec (k.1 + 1)).det -
          Real.log (designMatrix xVec k.1).det) := by
    intro k
    have hmem : min (1 : ℝ) (w k) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_min zero_le_one (hw_nonneg k), min_le_left 1 (w k)⟩
    have hlog1 : min (1 : ℝ) (w k) ≤ 2 * Real.log (1 + min (1 : ℝ) (w k)) :=
      le_two_mul_log_one_add_of_mem_Icc hmem
    have hlog2 : Real.log (1 + min (1 : ℝ) (w k)) ≤ Real.log (1 + w k) :=
      Real.log_le_log (by linarith [hmem.1]) (by linarith [min_le_right (1 : ℝ) (w k)])
    have hdetk := (designMatrix_posDef hT xVec k.1).det_pos
    have hdet_succ : (designMatrix xVec (k.1 + 1)).det =
        (designMatrix xVec k.1).det * (1 + w k) := det_designMatrix_succ hT xVec k
    have hlog3 : Real.log (1 + w k) =
        Real.log (designMatrix xVec (k.1 + 1)).det - Real.log (designMatrix xVec k.1).det := by
      rw [hdet_succ, Real.log_mul hdetk.ne' (by linarith [hw_nonneg k])]; ring
    linarith
  have hsum_log : ∑ k : Fin T, min (1 : ℝ) (w k) ≤
      2 * (Real.log (designMatrix xVec T).det - Real.log (designMatrix xVec 0).det) := by
    calc ∑ k : Fin T, min (1 : ℝ) (w k)
        ≤ ∑ k : Fin T, 2 * (Real.log (designMatrix xVec (k.1 + 1)).det -
            Real.log (designMatrix xVec k.1).det) := Finset.sum_le_sum fun k _ ↦ hstep k
      _ = 2 * ∑ k : Fin T, (Real.log (designMatrix xVec (k.1 + 1)).det -
            Real.log (designMatrix xVec k.1).det) := by rw [← Finset.mul_sum]
      _ = 2 * ∑ i ∈ Finset.range T, (Real.log (designMatrix xVec (i + 1)).det -
            Real.log (designMatrix xVec i).det) := by
          congr 1
          exact Fin.sum_univ_eq_sum_range
            (fun i ↦ Real.log (designMatrix xVec (i + 1)).det -
              Real.log (designMatrix xVec i).det) T
      _ = 2 * (Real.log (designMatrix xVec T).det - Real.log (designMatrix xVec 0).det) := by
          rw [Finset.sum_range_sub (fun i ↦ Real.log (designMatrix xVec i).det) T]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT_ge_one : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hdet0_pos : 0 < (designMatrix xVec 0).det := (designMatrix_posDef hT xVec 0).det_pos
  have hdetT_pos : 0 < (designMatrix xVec T).det := (designMatrix_posDef hT xVec T).det_pos
  have hratio_le : (designMatrix xVec T).det / (designMatrix xVec 0).det ≤
      (2 * (T : ℝ)) ^ (2 * d) := by
    rw [det_designMatrix_zero, inv_pow, div_inv_eq_mul]
    calc (designMatrix xVec T).det * (T : ℝ) ^ d
        ≤ (2 * (T : ℝ)) ^ d * (T : ℝ) ^ d := by gcongr; exact det_designMatrix_T_le hd hT hx
      _ = (2 * (T : ℝ) * (T : ℝ)) ^ d := by rw [← mul_pow]
      _ ≤ ((2 * (T : ℝ)) * (2 * (T : ℝ))) ^ d := by gcongr; linarith
      _ = (2 * (T : ℝ)) ^ (2 * d) := by rw [← sq, ← pow_mul]
  have hlog_ratio : Real.log (designMatrix xVec T).det - Real.log (designMatrix xVec 0).det ≤
      (2 * (d : ℝ)) * Real.log (2 * (T : ℝ)) := by
    rw [← Real.log_div hdetT_pos.ne' hdet0_pos.ne']
    calc Real.log ((designMatrix xVec T).det / (designMatrix xVec 0).det)
        ≤ Real.log ((2 * (T : ℝ)) ^ (2 * d)) :=
          Real.log_le_log (div_pos hdetT_pos hdet0_pos) hratio_le
      _ = ((2 * d : ℕ) : ℝ) * Real.log (2 * (T : ℝ)) := Real.log_pow _ _
      _ = (2 * (d : ℝ)) * Real.log (2 * (T : ℝ)) := by push_cast; ring
  linarith

private lemma designMatrix_quad_expand {d T : ℕ} (xVec : Fin T → Fin d → ℝ)
    (Δ : Fin d → ℝ) (k : Fin T) :
    Δ ⬝ᵥ (designMatrix xVec k.1 *ᵥ Δ) =
      (T : ℝ)⁻¹ * (Δ ⬝ᵥ Δ) +
        ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < k.1), (Δ ⬝ᵥ xVec s) ^ 2 := by
  simp only [designMatrix, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Matrix.vecMulVec, dotProduct, mulVec, sq, Finset.mul_sum, Finset.sum_mul,
    Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma step_linear_decoupling_bound {d T : ℕ} (hT : 1 ≤ T) (xVec : Fin T → Fin d → ℝ)
    (Δ : Fin d → ℝ) (k : Fin T) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hΔ_bdd : |Δ ⬝ᵥ xVec k| ≤ 2) :
    Δ ⬝ᵥ xVec k ≤
      (8 * min (1 : ℝ) (xVec k ⬝ᵥ ((designMatrix xVec k.1)⁻¹ *ᵥ xVec k))) / (4 * γ) +
        γ * (Δ ⬝ᵥ (designMatrix xVec k.1 *ᵥ Δ)) := by
  have hVk := designMatrix_posDef hT xVec k.1
  have hA_nonneg : 0 ≤ Δ ⬝ᵥ (designMatrix xVec k.1 *ᵥ Δ) := by
    simpa using hVk.posSemidef.dotProduct_mulVec_nonneg Δ
  by_cases hw1 : xVec k ⬝ᵥ ((designMatrix xVec k.1)⁻¹ *ᵥ xVec k) ≤ 1
  · have hmin : min (1 : ℝ) (xVec k ⬝ᵥ ((designMatrix xVec k.1)⁻¹ *ᵥ xVec k)) =
        xVec k ⬝ᵥ ((designMatrix xVec k.1)⁻¹ *ᵥ xVec k) := min_eq_right hw1
    let y : Fin d → ℝ := (designMatrix xVec k.1)⁻¹ *ᵥ xVec k
    have hVy : designMatrix xVec k.1 *ᵥ y = xVec k := by
      dsimp only [y]
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ hVk.det_pos.ne'), one_mulVec]
    have hcs := hVk.star_dotProduct_mulVec_mul_le Δ y
    simp only [star_trivial, hVy] at hcs
    rw [dotProduct_comm y (xVec k), ← hmin] at hcs
    have hsq_le : |Δ ⬝ᵥ xVec k| ^ 2 ≤
        min (1 : ℝ) (xVec k ⬝ᵥ ((designMatrix xVec k.1)⁻¹ *ᵥ xVec k)) *
          (Δ ⬝ᵥ (designMatrix xVec k.1 *ᵥ Δ)) := by
      rw [sq_abs, sq]; exact hcs.trans_eq (mul_comm _ _)
    have habs_le : Δ ⬝ᵥ xVec k ≤
        Real.sqrt (min (1 : ℝ) (xVec k ⬝ᵥ ((designMatrix xVec k.1)⁻¹ *ᵥ xVec k)) *
          (Δ ⬝ᵥ (designMatrix xVec k.1 *ᵥ Δ))) := by
      calc Δ ⬝ᵥ xVec k ≤ |Δ ⬝ᵥ xVec k| := le_abs_self _
        _ = Real.sqrt (|Δ ⬝ᵥ xVec k| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
        _ ≤ _ := Real.sqrt_le_sqrt hsq_le
    have hmin_nonneg : 0 ≤ min (1 : ℝ) (xVec k ⬝ᵥ ((designMatrix xVec k.1)⁻¹ *ᵥ xVec k)) := by
      rw [hmin]; simpa using hVk.inv.posSemidef.dotProduct_mulVec_nonneg (xVec k)
    have hyoung := sqrt_mul_le_div_add_mul hmin_nonneg hA_nonneg hγ
    have h8 : min (1 : ℝ) (xVec k ⬝ᵥ ((designMatrix xVec k.1)⁻¹ *ᵥ xVec k)) / (4 * γ) ≤
        (8 * min (1 : ℝ) (xVec k ⬝ᵥ ((designMatrix xVec k.1)⁻¹ *ᵥ xVec k))) / (4 * γ) := by
      gcongr; linarith
    linarith
  · push Not at hw1
    rw [min_eq_left hw1.le, mul_one]
    have h2 : Δ ⬝ᵥ xVec k ≤ 2 := (le_abs_self _).trans hΔ_bdd
    have hdiv8 : (2 : ℝ) ≤ 8 / (4 * γ) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    have hγA : 0 ≤ γ * (Δ ⬝ᵥ (designMatrix xVec k.1 *ᵥ Δ)) := mul_nonneg hγ.le hA_nonneg
    linarith

/-- **Type-B linear decoupling bound** (Section 4.1 of `arXiv:2610.19513v1`):
for the linear reward class `f_θ(x, a) = ⟨θ, φ(x, a)⟩` with `Θ ⊆ B(0, 1)`, `θ_* ∈ Θ`,
`‖φ(x, a)‖ ≤ 1`, `d ≥ 1`, and `T ≥ 1`, the Type-B sequential decoupling inequality holds with
constant `64 d log(2T)`. -/
theorem isDecouplingCoeffB_linear {𝒳 𝒜 : Type*} {d : ℕ} (hd : 1 ≤ d)
    {φ : 𝒳 → 𝒜 → EuclideanSpace ℝ (Fin d)} (hφ : ∀ x a, ‖φ x a‖ ≤ 1)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ : Θ ⊆ unitBall d)
    {θStar : EuclideanSpace ℝ (Fin d)} (hθStar : θStar ∈ Θ)
    {T : ℕ} (hT : 1 ≤ T) :
    IsDecouplingCoeffB (linearEval φ) Θ θStar T (64 * (d : ℝ) * Real.log (2 * (T : ℝ))) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT_ge_one : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 * (T : ℝ)) :=
    half_lt_log_two.le.trans (Real.log_le_log (by norm_num) (by linarith))
  have hconst_nonneg : 0 ≤ 64 * (d : ℝ) * Real.log (2 * (T : ℝ)) := by positivity
  refine ⟨hconst_nonneg, fun Z ↦ ⟨hconst_nonneg, fun γ hγ hγ1 θSeq hθSeq ↦ ?_⟩⟩
  let xVec : Fin T → Fin d → ℝ := fun k ↦ (φ (Z k).1 (Z k).2).ofLp
  let Δ : Fin T → Fin d → ℝ := fun k ↦ (θSeq k - θStar).ofLp
  have hx_norm : ∀ k : Fin T, xVec k ⬝ᵥ xVec k ≤ 1 := fun k ↦ by
    rw [← norm_sq_eq_dotProduct]
    have hn := hφ (Z k).1 (Z k).2
    nlinarith [norm_nonneg (φ (Z k).1 (Z k).2)]
  have hΔ_norm : ∀ k : Fin T, Δ k ⬝ᵥ Δ k ≤ 4 := fun k ↦ by
    rw [← norm_sq_eq_dotProduct]
    have hn : ‖θSeq k - θStar‖ ≤ 2 := by
      calc ‖θSeq k - θStar‖ ≤ ‖θSeq k‖ + ‖θStar‖ := norm_sub_le (θSeq k) θStar
        _ ≤ 1 + 1 := add_le_add
            (mem_unitBall_iff.mp (hΘ (hθSeq k))) (mem_unitBall_iff.mp (hΘ hθStar))
        _ = 2 := by norm_num
    nlinarith [norm_nonneg (θSeq k - θStar)]
  have heval_eq : ∀ k s : Fin T,
      linearEval φ (θSeq k) (Z s).1 (Z s).2 - linearEval φ θStar (Z s).1 (Z s).2 =
        Δ k ⬝ᵥ xVec s := fun k s ↦ by
    simp only [linearEval, inner_eq_dotProduct, WithLp.ofLp_sub, sub_dotProduct, Δ, xVec]
  have hΔ_bdd : ∀ k : Fin T, |Δ k ⬝ᵥ xVec k| ≤ 2 := fun k ↦ by
    rw [← heval_eq k k]
    exact abs_linearEval_sub_le_two (hφ (Z k).1 (Z k).2) (hΘ (hθSeq k)) (hΘ hθStar)
  have hstep : ∀ k : Fin T,
      Δ k ⬝ᵥ xVec k ≤
        (8 * min (1 : ℝ) (xVec k ⬝ᵥ ((designMatrix xVec k.1)⁻¹ *ᵥ xVec k))) / (4 * γ) +
          γ * (Δ k ⬝ᵥ (designMatrix xVec k.1 *ᵥ Δ k)) := fun k ↦
    step_linear_decoupling_bound hT xVec (Δ k) k hγ hγ1 (hΔ_bdd k)
  have hA_le : ∀ k : Fin T,
      Δ k ⬝ᵥ (designMatrix xVec k.1 *ᵥ Δ k) ≤
        4 * (T : ℝ)⁻¹ +
          ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < k.1), (Δ k ⬝ᵥ xVec s) ^ 2 := fun k ↦ by
    rw [designMatrix_quad_expand]
    calc (T : ℝ)⁻¹ * (Δ k ⬝ᵥ Δ k) +
          ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < k.1), (Δ k ⬝ᵥ xVec s) ^ 2
        ≤ (T : ℝ)⁻¹ * 4 +
            ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < k.1), (Δ k ⬝ᵥ xVec s) ^ 2 := by
          gcongr; exact hΔ_norm k
      _ = 4 * (T : ℝ)⁻¹ +
            ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < k.1), (Δ k ⬝ᵥ xVec s) ^ 2 := by ring
  have hsum_w := sum_min_one_leverage_le hd hT hx_norm
  have hsum_A : ∑ k : Fin T, Δ k ⬝ᵥ (designMatrix xVec k.1 *ᵥ Δ k) ≤
      4 + ∑ k : Fin T, ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < k.1),
        (Δ k ⬝ᵥ xVec s) ^ 2 := by
    calc ∑ k : Fin T, Δ k ⬝ᵥ (designMatrix xVec k.1 *ᵥ Δ k)
        ≤ ∑ k : Fin T, (4 * (T : ℝ)⁻¹ +
            ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < k.1), (Δ k ⬝ᵥ xVec s) ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hA_le k
      _ = (∑ _k : Fin T, 4 * (T : ℝ)⁻¹) +
            ∑ k : Fin T, ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < k.1),
              (Δ k ⬝ᵥ xVec s) ^ 2 := Finset.sum_add_distrib
      _ = 4 + ∑ k : Fin T, ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < k.1),
            (Δ k ⬝ᵥ xVec s) ^ 2 := by
          congr 1
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hT_pos.ne']
  have h4γ_le : 4 * γ ≤ (32 * (d : ℝ) * Real.log (2 * (T : ℝ))) / (4 * γ) := by
    rw [le_div_iff₀ (by positivity)]
    have hγsq : γ ^ 2 ≤ 1 := by nlinarith
    have hdlog : 1 / 2 ≤ (d : ℝ) * Real.log (2 * (T : ℝ)) := by nlinarith
    have h16 : 16 ≤ 32 * (d : ℝ) * Real.log (2 * (T : ℝ)) := by linarith
    nlinarith
  simp_rw [heval_eq]
  calc ∑ k : Fin T, Δ k ⬝ᵥ xVec k
      ≤ ∑ k : Fin T,
          ((8 * min (1 : ℝ) (xVec k ⬝ᵥ ((designMatrix xVec k.1)⁻¹ *ᵥ xVec k))) / (4 * γ) +
            γ * (Δ k ⬝ᵥ (designMatrix xVec k.1 *ᵥ Δ k))) :=
        Finset.sum_le_sum fun k _ ↦ hstep k
    _ = (8 * ∑ k : Fin T,
            min (1 : ℝ) (xVec k ⬝ᵥ ((designMatrix xVec k.1)⁻¹ *ᵥ xVec k))) / (4 * γ) +
          γ * ∑ k : Fin T, Δ k ⬝ᵥ (designMatrix xVec k.1 *ᵥ Δ k) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (8 * (4 * (d : ℝ) * Real.log (2 * (T : ℝ)))) / (4 * γ) +
          γ * (4 + ∑ k : Fin T, ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < k.1),
            (Δ k ⬝ᵥ xVec s) ^ 2) := by
        gcongr
    _ = (32 * (d : ℝ) * Real.log (2 * (T : ℝ))) / (4 * γ) + 4 * γ +
          γ * ∑ k : Fin T, ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < k.1),
            (Δ k ⬝ᵥ xVec s) ^ 2 := by
        ring
    _ ≤ (32 * (d : ℝ) * Real.log (2 * (T : ℝ))) / (4 * γ) +
          (32 * (d : ℝ) * Real.log (2 * (T : ℝ))) / (4 * γ) +
          γ * ∑ k : Fin T, ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < k.1),
            (Δ k ⬝ᵥ xVec s) ^ 2 := by
        gcongr
    _ = γ * ∑ k : Fin T, ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < k.1),
          (Δ k ⬝ᵥ xVec s) ^ 2 +
          (64 * (d : ℝ) * Real.log (2 * (T : ℝ))) / (4 * γ) := by
        ring

/-- **Type-B linear decoupling upper bound** `decouplingCoeffB ≤ 64 d log(2T)` (Section 4.1). -/
theorem decouplingCoeffB_linear_le {𝒳 𝒜 : Type*} {d : ℕ} (hd : 1 ≤ d)
    {φ : 𝒳 → 𝒜 → EuclideanSpace ℝ (Fin d)} (hφ : ∀ x a, ‖φ x a‖ ≤ 1)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ : Θ ⊆ unitBall d)
    {θStar : EuclideanSpace ℝ (Fin d)} (hθStar : θStar ∈ Θ)
    {T : ℕ} (hT : 1 ≤ T) :
    decouplingCoeffB (linearEval φ) Θ θStar T ≤ 64 * (d : ℝ) * Real.log (2 * (T : ℝ)) :=
  decouplingCoeffB_le_of_isDecouplingCoeffB (isDecouplingCoeffB_linear hd hφ hΘ hθStar hT)

end TypeBLinearDecoupling

/-! ### Uniform ball prior and prior neighborhood coverage (Section 4.1) -/

section UniformBallPrior

/-- The uniform probability distribution `p_0` on the Euclidean unit ball `unitBall d`. -/
noncomputable def uniformBallPrior (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.cond volume (unitBall d)

/-- `0 < volume (unitBall d)` for every `d : ℕ`. -/
lemma volume_unitBall_pos (d : ℕ) : 0 < volume (unitBall d) :=
  (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).trans_le
    (measure_mono Metric.ball_subset_closedBall)

/-- `volume (unitBall d) ≠ ⊤` for every `d : ℕ`. -/
lemma volume_unitBall_ne_top (d : ℕ) : volume (unitBall d) ≠ ⊤ :=
  measure_closedBall_lt_top.ne

/-- `uniformBallPrior d` is a probability measure on `EuclideanSpace ℝ (Fin d)`. -/
lemma uniformBallPrior_isProbabilityMeasure (d : ℕ) :
    IsProbabilityMeasure (uniformBallPrior d) :=
  ⟨by rw [uniformBallPrior, ProbabilityTheory.cond_apply (measurableSet_unitBall d),
    Set.inter_univ, ENNReal.inv_mul_cancel (volume_unitBall_pos d).ne' (volume_unitBall_ne_top d)]⟩

/-- `uniformBallPrior d` is supported on `unitBall d`. -/
lemma uniformBallPrior_supp (d : ℕ) : uniformBallPrior d (unitBall d)ᶜ = 0 := by
  rw [uniformBallPrior, ProbabilityTheory.cond_apply (measurableSet_unitBall d),
    Set.inter_compl_self, measure_empty, mul_zero]

/-- Geometric ball containment (`Section 4.1` of `arXiv:2610.19513v1`):
for `θ_* ∈ B(0, 1)` and `0 < h ≤ 1`,
`B((1 - h/2) θ_*, h/2) ⊆ B(0, 1) ∩ B(θ_*, h)`. -/
theorem closedBall_subset_unitBall_inter {d : ℕ} {θStar : EuclideanSpace ℝ (Fin d)}
    (hθStar : θStar ∈ unitBall d) {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) :
    Metric.closedBall ((1 - h / 2) • θStar) (h / 2) ⊆
      unitBall d ∩ Metric.closedBall θStar h := by
  intro θ hθ
  rw [Metric.mem_closedBall, dist_eq_norm] at hθ
  have hθStar_norm : ‖θStar‖ ≤ 1 := mem_unitBall_iff.mp hθStar
  have h1 : 0 ≤ 1 - h / 2 := by linarith
  have h2 : 0 ≤ h / 2 := by linarith
  refine ⟨?_, ?_⟩
  · rw [mem_unitBall_iff]
    have hdecomp : θ = (θ - (1 - h / 2) • θStar) + (1 - h / 2) • θStar := by abel
    calc ‖θ‖
        ≤ ‖θ - (1 - h / 2) • θStar‖ + ‖(1 - h / 2) • θStar‖ := by
          conv_lhs => rw [hdecomp]
          exact norm_add_le _ _
      _ = ‖θ - (1 - h / 2) • θStar‖ + |1 - h / 2| * ‖θStar‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ h / 2 + (1 - h / 2) * 1 := by rw [abs_of_nonneg h1]; gcongr
      _ = 1 := by ring
  · rw [Metric.mem_closedBall, dist_eq_norm]
    have hdecomp : θ - θStar = (θ - (1 - h / 2) • θStar) - (h / 2) • θStar := by
      rw [sub_smul, one_smul]; abel
    calc ‖θ - θStar‖
        ≤ ‖θ - (1 - h / 2) • θStar‖ + ‖(h / 2) • θStar‖ := by
          rw [hdecomp]; exact norm_sub_le _ _
      _ = ‖θ - (1 - h / 2) • θStar‖ + |h / 2| * ‖θStar‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ h / 2 + (h / 2) * 1 := by rw [abs_of_nonneg h2]; gcongr
      _ = h := by ring

/-- Containment of the shrunken ball `B((1 - h/2) θ_*, h/2)` inside `priorBall` for
`Θ = B(0, 1)`. -/
theorem closedBall_subset_priorBall_linear {𝒳 𝒜 : Type*} {d : ℕ}
    {φ : 𝒳 → 𝒜 → EuclideanSpace ℝ (Fin d)} (hφ : ∀ x a, ‖φ x a‖ ≤ 1)
    {θStar : EuclideanSpace ℝ (Fin d)} (hθStar : θStar ∈ unitBall d)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) :
    Metric.closedBall ((1 - h / 2) • θStar) (h / 2) ⊆
      priorBall (linearEval φ) (unitBall d) θStar h := by
  intro θ hθ
  have hsub := closedBall_subset_unitBall_inter hθStar hh0 hh1 hθ
  refine ⟨hsub.1, fun x a ↦ ?_⟩
  have hdist : ‖θ - θStar‖ ≤ h := by simpa [Metric.mem_closedBall, dist_eq_norm] using hsub.2
  exact (abs_linearEval_sub_le (hφ x a) θ θStar).trans hdist

/-- **Prior coverage lower bound** `p_0(ℱ_h) ≥ (h / 2)^d` (Section 4.1 of `arXiv:2610.19513v1`)
for the uniform distribution `p_0` on `B(0, 1)` when `d ≥ 1`, `0 < h ≤ 1`, and `θ_* ∈ B(0, 1)`. -/
theorem uniformBallPrior_priorBall_ge {𝒳 𝒜 : Type*} {d : ℕ} (hd : 1 ≤ d)
    {φ : 𝒳 → 𝒜 → EuclideanSpace ℝ (Fin d)} (hφ : ∀ x a, ‖φ x a‖ ≤ 1)
    {θStar : EuclideanSpace ℝ (Fin d)} (hθStar : θStar ∈ unitBall d)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) :
    (h / 2) ^ d ≤
      (uniformBallPrior d (priorBall (linearEval φ) (unitBall d) θStar h)).toReal := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have : IsProbabilityMeasure (uniformBallPrior d) := uniformBallPrior_isProbabilityMeasure d
  let B_sub := Metric.closedBall ((1 - h / 2) • θStar) (h / 2)
  have hsub_inter : B_sub ⊆ unitBall d ∩ priorBall (linearEval φ) (unitBall d) θStar h :=
    fun θ hθ ↦ ⟨(closedBall_subset_unitBall_inter hθStar hh0 hh1 hθ).1,
      closedBall_subset_priorBall_linear hφ hθStar hh0 hh1 hθ⟩
  let C : ℝ≥0∞ := ENNReal.ofReal (√π ^ d / Real.Gamma ((d : ℝ) / 2 + 1))
  have hvol_B : volume B_sub = ENNReal.ofReal (h / 2) ^ d * C := by
    simpa [B_sub, C, Fintype.card_fin] using
      EuclideanSpace.volume_closedBall (Fin d) ((1 - h / 2) • θStar) (h / 2)
  have hvol_unit : volume (unitBall d) = C := by
    simpa [unitBall, C, Fintype.card_fin] using
      EuclideanSpace.volume_closedBall (Fin d) (0 : EuclideanSpace ℝ (Fin d)) 1
  have hC_pos : 0 < C := hvol_unit ▸ volume_unitBall_pos d
  have hcond_ge : ENNReal.ofReal ((h / 2) ^ d) ≤
      uniformBallPrior d (priorBall (linearEval φ) (unitBall d) θStar h) := by
    rw [uniformBallPrior, ProbabilityTheory.cond_apply (measurableSet_unitBall d)]
    calc ENNReal.ofReal ((h / 2) ^ d)
        = ENNReal.ofReal (h / 2) ^ d := ENNReal.ofReal_pow (by positivity) d
      _ = (ENNReal.ofReal (h / 2) ^ d * C) * C⁻¹ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hC_pos.ne' ENNReal.ofReal_ne_top, mul_one]
      _ = (volume (unitBall d))⁻¹ * volume B_sub := by rw [hvol_B, hvol_unit, mul_comm]
      _ ≤ (volume (unitBall d))⁻¹ *
            volume (unitBall d ∩ priorBall (linearEval φ) (unitBall d) θStar h) := by gcongr
  have htoReal := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top
    (measure_ne_top _ _)).mpr hcond_ge
  rwa [ENNReal.toReal_ofReal (by positivity)] at htoReal

/-- **Logarithmic inverse prior coverage bound** `log p_0⁻¹(ℱ_{1/T}) ≤ d log(2T)`
(Section 4.1 of `arXiv:2610.19513v1`) for `d ≥ 1`, `T ≥ 1`, and `θ_* ∈ B(0, 1)`. -/
theorem log_inv_uniformBallPrior_le {𝒳 𝒜 : Type*} {d : ℕ} (hd : 1 ≤ d)
    {φ : 𝒳 → 𝒜 → EuclideanSpace ℝ (Fin d)} (hφ : ∀ x a, ‖φ x a‖ ≤ 1)
    {θStar : EuclideanSpace ℝ (Fin d)} (hθStar : θStar ∈ unitBall d)
    {T : ℕ} (hT : 1 ≤ T) :
    Real.log (1 / (uniformBallPrior d
      (priorBall (linearEval φ) (unitBall d) θStar (1 / (T : ℝ)))).toReal) ≤
      (d : ℝ) * Real.log (2 * (T : ℝ)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT_ge_one : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hcov := uniformBallPrior_priorBall_ge hd hφ hθStar (by positivity)
    (div_le_one_of_le₀ hT_ge_one hT_pos.le)
  rw [show (1 / (T : ℝ)) / 2 = (2 * (T : ℝ))⁻¹ by ring] at hcov
  have hpow_pos : 0 < ((2 * (T : ℝ))⁻¹) ^ d := by positivity
  have hp_pos := hpow_pos.trans_le hcov
  have hinv_le : 1 / (uniformBallPrior d
      (priorBall (linearEval φ) (unitBall d) θStar (1 / (T : ℝ)))).toReal ≤
      (2 * (T : ℝ)) ^ d :=
    (one_div_le_one_div_of_le hpow_pos hcov).trans_eq (by rw [inv_pow, one_div, inv_inv])
  calc Real.log (1 / (uniformBallPrior d
        (priorBall (linearEval φ) (unitBall d) θStar (1 / (T : ℝ)))).toReal)
      ≤ Real.log ((2 * (T : ℝ)) ^ d) :=
        Real.log_le_log (one_div_pos.mpr hp_pos) hinv_le
    _ = (d : ℝ) * Real.log (2 * (T : ℝ)) := Real.log_pow (2 * (T : ℝ)) d

end UniformBallPrior

/-! ### Linear bandit regret bound specializations (Sections 4.2 and 4.3) -/

section LinearRegretBounds

/-- **Linear bandit specialization of the Type-A regret bound** (Section 4.2, "Implications for
linear bandits", of `arXiv:2610.19513v1`): substituting the linear upper bounds `dc ≤ d` and
`log p_0⁻¹(ℱ_{1/T}) ≤ D_T := d log(2T)` with `h = 1/T`, `η = 1/5`,
`λ = √(D_T / (5Td))`, `γ = (1/20)/λ`, and failure parameter `δ/3` (`0 < δ < 1`) yields
`O(d √(T log(2T)) + √(T log(3/δ)) + √(T / log(2T)) log(3/δ))`. -/
theorem linearRegretBoundA_le {d T : ℕ} (hd : 1 ≤ d) (hT : 1 ≤ T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let D_T : ℝ := (d : ℝ) * Real.log (2 * (T : ℝ))
    let h : ℝ := 1 / (T : ℝ)
    let η : ℝ := 1 / 5
    let lam : ℝ := Real.sqrt (D_T / (5 * (T : ℝ) * (d : ℝ)))
    let γ : ℝ := (1 / 20) / lam
    let δ' : ℝ := δ / 3
    (4 + η * h / lam) * Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ')) +
      (T : ℝ) * (d : ℝ) / (4 * γ) + 4 * (T : ℝ) * lam +
      η * (T : ℝ) * h ^ 2 / lam + (T : ℝ) * h +
      (D_T + Real.log (1 / δ')) / lam ≤
      (2 * Real.sqrt 5 + 4 / Real.sqrt 5) * (d : ℝ) *
        Real.sqrt ((T : ℝ) * Real.log (2 * (T : ℝ))) +
      (4 * Real.sqrt 2 + 2 / Real.sqrt 5) *
        Real.sqrt ((T : ℝ) * Real.log (3 / δ)) +
      Real.sqrt 5 * Real.sqrt ((T : ℝ) / Real.log (2 * (T : ℝ))) * Real.log (3 / δ) +
      Real.sqrt (2 / 5) + 1 := by
  intro D_T h η lam γ δ'
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT_ge_one : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hlog2T_gt : (1 / 2 : ℝ) < Real.log (2 * (T : ℝ)) :=
    half_lt_log_two.trans_le (Real.log_le_log (by norm_num) (by linarith))
  have hlog2T_pos : 0 < Real.log (2 * (T : ℝ)) := by linarith
  have hlog3δ_pos : 0 < Real.log (3 / δ) :=
    Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  have h1δ'_eq : 1 / δ' = 3 / δ := by dsimp only [δ']; field_simp [hδ0.ne']
  have hlam_eq : lam = Real.sqrt (Real.log (2 * (T : ℝ)) / (5 * (T : ℝ))) := by
    dsimp only [lam, D_T]; congr 1; field_simp [hd_pos.ne', hT_pos.ne']
  have hlam_pos : 0 < lam := by rw [hlam_eq]; positivity
  have hlam_sq : lam ^ 2 = Real.log (2 * (T : ℝ)) / (5 * (T : ℝ)) := by
    rw [hlam_eq, Real.sq_sqrt (by positivity)]
  have hterm_dc : (T : ℝ) * (d : ℝ) / (4 * γ) =
      Real.sqrt 5 * (d : ℝ) * Real.sqrt ((T : ℝ) * Real.log (2 * (T : ℝ))) := by
    have h1 : (T : ℝ) * (d : ℝ) / (4 * γ) = 5 * (T : ℝ) * (d : ℝ) * lam := by
      dsimp only [γ]; field_simp [hlam_pos.ne']; norm_num
    rw [h1]
    have hsq1 : (5 * (T : ℝ) * (d : ℝ) * lam) ^ 2 =
        (Real.sqrt 5 * (d : ℝ) * Real.sqrt ((T : ℝ) * Real.log (2 * (T : ℝ)))) ^ 2 := by
      simp only [mul_pow, hlam_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
        Real.sq_sqrt (mul_nonneg hT_pos.le hlog2T_pos.le)]
      field_simp [hT_pos.ne']
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq1
  have hterm_4T : 4 * (T : ℝ) * lam ≤
      (4 / Real.sqrt 5) * (d : ℝ) * Real.sqrt ((T : ℝ) * Real.log (2 * (T : ℝ))) := by
    have h4T_eq : 4 * (T : ℝ) * lam =
        (4 / Real.sqrt 5) * Real.sqrt ((T : ℝ) * Real.log (2 * (T : ℝ))) := by
      have hsq2 : (4 * (T : ℝ) * lam) ^ 2 =
          ((4 / Real.sqrt 5) * Real.sqrt ((T : ℝ) * Real.log (2 * (T : ℝ)))) ^ 2 := by
        simp only [mul_pow, div_pow, hlam_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
          Real.sq_sqrt (mul_nonneg hT_pos.le hlog2T_pos.le)]
        field_simp [hT_pos.ne']
      exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq2
    rw [h4T_eq]
    have h_le : (4 / Real.sqrt 5) * 1 * Real.sqrt ((T : ℝ) * Real.log (2 * (T : ℝ))) ≤
        (4 / Real.sqrt 5) * (d : ℝ) * Real.sqrt ((T : ℝ) * Real.log (2 * (T : ℝ))) := by gcongr
    simpa using h_le
  have hterm_DT : D_T / lam =
      Real.sqrt 5 * (d : ℝ) * Real.sqrt ((T : ℝ) * Real.log (2 * (T : ℝ))) := by
    rw [div_eq_iff hlam_pos.ne']
    have hsq3 : D_T ^ 2 =
        (Real.sqrt 5 * (d : ℝ) * Real.sqrt ((T : ℝ) * Real.log (2 * (T : ℝ))) * lam) ^ 2 := by
      dsimp only [D_T]
      simp only [mul_pow, hlam_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
        Real.sq_sqrt (mul_nonneg hT_pos.le hlog2T_pos.le)]
      field_simp [hT_pos.ne']
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq3
  have hterm_log : Real.log (1 / δ') / lam =
      Real.sqrt 5 * Real.sqrt ((T : ℝ) / Real.log (2 * (T : ℝ))) * Real.log (3 / δ) := by
    rw [h1δ'_eq, div_eq_iff hlam_pos.ne']
    have hcancel : (T : ℝ) / Real.log (2 * (T : ℝ)) *
        (Real.log (2 * (T : ℝ)) / (5 * (T : ℝ))) = 1 / 5 := by
      rw [div_mul_div_comm, mul_comm (T : ℝ), mul_div_mul_left _ _ hlog2T_pos.ne']
      field_simp [hT_pos.ne']
    have hsq4 : Real.log (3 / δ) ^ 2 =
        (Real.sqrt 5 * Real.sqrt ((T : ℝ) / Real.log (2 * (T : ℝ))) *
          Real.log (3 / δ) * lam) ^ 2 := by
      simp only [mul_pow, hlam_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
        Real.sq_sqrt (div_nonneg hT_pos.le hlog2T_pos.le)]
      calc Real.log (3 / δ) ^ 2
          = 5 * (1 / 5) * Real.log (3 / δ) ^ 2 := by ring
        _ = 5 * ((T : ℝ) / Real.log (2 * (T : ℝ)) *
              (Real.log (2 * (T : ℝ)) / (5 * (T : ℝ)))) * Real.log (3 / δ) ^ 2 := by rw [hcancel]
        _ = 5 * ((T : ℝ) / Real.log (2 * (T : ℝ))) * Real.log (3 / δ) ^ 2 *
              (Real.log (2 * (T : ℝ)) / (5 * (T : ℝ))) := by ring
    exact (sq_eq_sq₀ hlog3δ_pos.le (by positivity)).mp hsq4
  have hterm_azuma : (4 + η * h / lam) * Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ')) ≤
      (4 * Real.sqrt 2 + 2 / Real.sqrt 5) * Real.sqrt ((T : ℝ) * Real.log (3 / δ)) := by
    rw [h1δ'_eq]
    have hsplit : Real.sqrt (2 * (T : ℝ) * Real.log (3 / δ)) =
        Real.sqrt 2 * Real.sqrt ((T : ℝ) * Real.log (3 / δ)) := by
      rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have hsub : η * h / lam * Real.sqrt 2 ≤ 2 / Real.sqrt 5 := by
      have hsq5 : (η * h / lam * Real.sqrt 2) ^ 2 =
          2 / (5 * (T : ℝ) * Real.log (2 * (T : ℝ))) := by
        simp only [mul_pow, div_pow, hlam_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), η, h]
        rw [div_div_eq_mul_div]
        field_simp [hT_pos.ne']
      rw [← Real.sqrt_sq (by positivity : 0 ≤ η * h / lam * Real.sqrt 2), hsq5]
      have hle_inner : 2 / (5 * (T : ℝ) * Real.log (2 * (T : ℝ))) ≤ (2 / Real.sqrt 5) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
          div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      exact (Real.sqrt_le_sqrt hle_inner).trans_eq (Real.sqrt_sq (by positivity))
    linarith
  have hterm_rem : η * (T : ℝ) * h ^ 2 / lam + (T : ℝ) * h ≤ Real.sqrt (2 / 5) + 1 := by
    have hTh : (T : ℝ) * h = 1 := by dsimp only [h]; field_simp [hT_pos.ne']
    have hsq6 : (η * (T : ℝ) * h ^ 2 / lam) ^ 2 =
        1 / (5 * (T : ℝ) * Real.log (2 * (T : ℝ))) := by
      simp only [div_pow, hlam_sq, η, h]
      rw [div_div_eq_mul_div]
      field_simp [hT_pos.ne']
    have hrem1 : η * (T : ℝ) * h ^ 2 / lam ≤ Real.sqrt (2 / 5) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ η * (T : ℝ) * h ^ 2 / lam), hsq6]
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  rw [add_div]
  linarith

/-- **Linear bandit specialization of the Type-B regret bound** (Section 4.3, "Implications for
linear bandits", of `arXiv:2610.19513v1`): substituting the linear upper bounds
`dc_bar = 64 d log(2T)` and `D_T = d log(2T)` with `h = 1/T`, `η = 1/2`,
`λ = max {1/4, √(T D_T / dc_bar)}`, and `γ = 1/(4λ)` yields
`O(d √T log(2T) + √T log(T/δ))`. -/
theorem linearRegretBoundB_le {d T : ℕ} (hd : 1 ≤ d) (hT : 1 ≤ T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let dc_bar : ℝ := 64 * (d : ℝ) * Real.log (2 * (T : ℝ))
    let D_T : ℝ := (d : ℝ) * Real.log (2 * (T : ℝ))
    let lam : ℝ := max (1 / 4 : ℝ) (Real.sqrt ((T : ℝ) * D_T / dc_bar))
    dc_bar * lam + 3 + ((T : ℝ) / lam) * (D_T + Real.log ((T : ℝ) / δ)) ≤
      24 * (d : ℝ) * Real.sqrt (T : ℝ) * Real.log (2 * (T : ℝ)) +
        8 * Real.sqrt (T : ℝ) * Real.log ((T : ℝ) / δ) + 3 := by
  intro dc_bar D_T lam
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT_ge_one : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hsqrtT_ge_one : (1 : ℝ) ≤ Real.sqrt (T : ℝ) := by simpa using Real.sqrt_le_sqrt hT_ge_one
  have hlog2T_pos : 0 < Real.log (2 * (T : ℝ)) :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans
      (half_lt_log_two.trans_le (Real.log_le_log (by norm_num) (by linarith)))
  have hlogTδ_pos : 0 < Real.log ((T : ℝ) / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hratio_eq : (T : ℝ) * D_T / dc_bar = (T : ℝ) / 64 := by
    dsimp only [D_T, dc_bar]
    have hden : 64 * (d : ℝ) * Real.log (2 * (T : ℝ)) ≠ 0 := by positivity
    rw [div_eq_div_iff hden (by norm_num)]; ring
  have hlam_eq : lam = max (1 / 4 : ℝ) (Real.sqrt ((T : ℝ) / 64)) := by simp only [lam, hratio_eq]
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hlam_le : lam ≤ Real.sqrt (T : ℝ) / 4 := by
    rw [hlam_eq]
    refine max_le (by linarith) ?_
    have h1 : Real.sqrt ((T : ℝ) / 64) ≤ Real.sqrt ((T : ℝ) / 16) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hT_pos.le (by norm_num) (by norm_num))
    have h2 : Real.sqrt ((T : ℝ) / 16) = Real.sqrt (T : ℝ) / 4 := by
      rw [Real.sqrt_div hT_pos.le, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hT_div_lam_le : (T : ℝ) / lam ≤ 8 * Real.sqrt (T : ℝ) := by
    rw [div_le_iff₀ hlam_pos]
    rcases le_total (1 / 4 : ℝ) (Real.sqrt ((T : ℝ) / 64)) with hle | hge
    · rw [hlam_eq, max_eq_right hle]
      have hsq : (T : ℝ) ^ 2 ≤ (8 * Real.sqrt (T : ℝ) * Real.sqrt ((T : ℝ) / 64)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hT_pos.le, Real.sq_sqrt (by positivity)]
        nlinarith
      exact (sq_le_sq₀ hT_pos.le (by positivity)).mp hsq
    · rw [hlam_eq, max_eq_left hge]
      have hT_le_4 : (T : ℝ) ≤ 4 := by
        have hsq : Real.sqrt ((T : ℝ) / 64) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2
        rw [Real.sq_sqrt (by positivity)] at hsq
        linarith
      have hT_le_2sqrt : (T : ℝ) ≤ 2 * Real.sqrt (T : ℝ) := by
        have hsq : (T : ℝ) ^ 2 ≤ (2 * Real.sqrt (T : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hT_pos.le]; nlinarith
        exact (sq_le_sq₀ hT_pos.le (by positivity)).mp hsq
      linarith
  have h1 : dc_bar * lam ≤ 16 * (d : ℝ) * Real.sqrt (T : ℝ) * Real.log (2 * (T : ℝ)) := by
    calc dc_bar * lam
        ≤ (64 * (d : ℝ) * Real.log (2 * (T : ℝ))) * (Real.sqrt (T : ℝ) / 4) := by gcongr
      _ = 16 * (d : ℝ) * Real.sqrt (T : ℝ) * Real.log (2 * (T : ℝ)) := by ring
  have h2 : ((T : ℝ) / lam) * (D_T + Real.log ((T : ℝ) / δ)) ≤
      8 * (d : ℝ) * Real.sqrt (T : ℝ) * Real.log (2 * (T : ℝ)) +
        8 * Real.sqrt (T : ℝ) * Real.log ((T : ℝ) / δ) := by
    calc ((T : ℝ) / lam) * (D_T + Real.log ((T : ℝ) / δ))
        ≤ (8 * Real.sqrt (T : ℝ)) * (D_T + Real.log ((T : ℝ) / δ)) := by gcongr
      _ = 8 * (d : ℝ) * Real.sqrt (T : ℝ) * Real.log (2 * (T : ℝ)) +
            8 * Real.sqrt (T : ℝ) * Real.log ((T : ℝ) / δ) := by dsimp only [D_T]; ring
  linarith

end LinearRegretBounds

end Papers.arxiv_2610_19513
