module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Molodtsov, Alexander Miasnikov,
   Aleksandr Beznosikov, "Hierarchical Mixture-of-Experts with Two-Stage Optimization",
   arXiv:2605.08292 (v1), https://arxiv.org/abs/2605.08292v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2605_08292.Routing
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Group Load Coefficient of Variation and Inter-Group Concentration Bounds

Group-level load-balance metrics, `CV`--`ℓ₂` equivalence on the simplex, Cauchy--Schwarz
group-aggregation bounds, certified upper bounds on group `CV` via the inter-group regularizer,
and denominator-repaired softmax-then-mask bounds.

## Main declarations

* `Papers.arxiv_2605_08292.loadMean`, `Papers.arxiv_2605_08292.loadVar`,
  `Papers.arxiv_2605_08292.loadStd`, `Papers.arxiv_2605_08292.loadCV`,
  `Papers.arxiv_2605_08292.normalizedLoadVec`, `Papers.arxiv_2605_08292.normalizedLoad`:
  group-load mean, variance, standard deviation, `CV`, and normalized simplex distribution.
* `Papers.arxiv_2605_08292.loadVar_eq`, `Papers.arxiv_2605_08292.loadCV_sq_eq`,
  `Papers.arxiv_2605_08292.loadCV_sq_eq_of_normalizedLoad`,
  `Papers.arxiv_2605_08292.loadCV_le_loadCV_iff`,
  `Papers.arxiv_2605_08292.loadCV_lt_loadCV_iff`,
  `Papers.arxiv_2605_08292.loadCV_eq_zero_iff`: exact `CV`--`ℓ₂` identity and order equivalence.
* `Papers.arxiv_2605_08292.groupSum_norm_sq_le`,
  `Papers.arxiv_2605_08292.meanGroupLoadVec`, `Papers.arxiv_2605_08292.meanGroupLoadDist`,
  `Papers.arxiv_2605_08292.norm_sq_meanGroupLoadVec_le`,
  `Papers.arxiv_2605_08292.inter_controls_cv`: Cauchy--Schwarz group-sum bound, Jensen step, and
  certified group-`CV` bound for support-normalized Top-`K` routing weights.
* `Papers.arxiv_2605_08292.normalizedGroupAssignment`,
  `Papers.arxiv_2605_08292.norm_sq_normalizedGroupAssignment_le`,
  `Papers.arxiv_2605_08292.inter_controls_cv_ratio`,
  `Papers.arxiv_2605_08292.inv_maxGroupSize_le_sum_postTopKWeights`,
  `Papers.arxiv_2605_08292.counterexample_unnormalized_postTopK_cv_bound`: ratio-repaired
  softmax-then-mask bounds, `S_max⁻¹` mass lower bound, and genuine softmax-router counterexample.

## Source correspondence

* `arXiv:2605.08292v1` (`main_arxiv.tex` Section 4.1 and Appendix B): `\label{eq:load}`
  (`main_arxiv.tex:402-406`, `1129-1135`), `\label{thm:cv-l2}` (`main_arxiv.tex:1136-1161`),
  `\label{lem:group-sum-bound}` (`main_arxiv.tex:1183-1201`), `\label{thm:main:inter-controls-cv}`
  and `\label{thm:inter-controls-cv}` (`main_arxiv.tex:439-461`, `1174-1181`, `1203-1234`).

## Formalization Notes

* In `arXiv:2605.08292v1` (`main_arxiv.tex:427-430`, `446-450`, `1180-1181`), normalizing
  softmax-then-mask weights `π̃(x)` via `r_g(x) = (∑_{e ∈ 𝒢_g} π̃_e(x)) / (∑_e π̃_e(x))` divides
  `‖m(x)‖₂²` by `(∑_e π̃_e(x))² < 1`. The unscaled bound holds for support-normalized Top-`K`
  weights (`inter_controls_cv`), requires dividing by `(∑_e π̃_e(x))² ≥ S_max⁻²` for
  softmax-then-mask weights (`inter_controls_cv_ratio`, `inv_maxGroupSize_le_sum_postTopKWeights`),
  and fails without that factor on genuine softmax routers
  (`counterexample_unnormalized_postTopK_cv_bound`).
-/

public section

namespace Papers.arxiv_2605_08292

open MeasureTheory
open scoped BigOperators ENNReal

private theorem norm_toLp_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ ^ 2 = ∑ i : ι, v i ^ 2 := by
  simpa using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v)

/-! ### Group load mean, variance, standard deviation, and coefficient of variation -/

/-- Mean load `μ = M⁻¹ ∑_{g=1}^M L_g` across `M` expert groups. -/
noncomputable def loadMean {M : ℕ} (L : Fin M → ℝ) : ℝ := (∑ g : Fin M, L g) / M

theorem loadMean_def {M : ℕ} (L : Fin M → ℝ) : loadMean L = (∑ g : Fin M, L g) / M := by rfl

/-- Population variance `σ² = M⁻¹ ∑_{g=1}^M (L_g - μ)²` of a group load vector `L`. -/
noncomputable def loadVar {M : ℕ} (L : Fin M → ℝ) : ℝ := (∑ g : Fin M, (L g - loadMean L) ^ 2) / M

theorem loadVar_def {M : ℕ} (L : Fin M → ℝ) :
    loadVar L = (∑ g : Fin M, (L g - loadMean L) ^ 2) / M := by rfl

/-- Population standard deviation `σ = √(loadVar L)` of a group load vector `L`. -/
noncomputable def loadStd {M : ℕ} (L : Fin M → ℝ) : ℝ := Real.sqrt (loadVar L)

theorem loadStd_def {M : ℕ} (L : Fin M → ℝ) : loadStd L = Real.sqrt (loadVar L) := by rfl

/-- Coefficient of variation `CV(L) = σ / μ` of a group load vector `L`. -/
noncomputable def loadCV {M : ℕ} (L : Fin M → ℝ) : ℝ := loadStd L / loadMean L

theorem loadCV_def {M : ℕ} (L : Fin M → ℝ) : loadCV L = loadStd L / loadMean L := by rfl

/-- Coordinatewise normalized load vector `L̂_g = L_g / ∑_{h=1}^M L_h`. -/
noncomputable def normalizedLoadVec {M : ℕ} (L : Fin M → ℝ) : Fin M → ℝ :=
  fun g ↦ L g / ∑ h : Fin M, L h

theorem normalizedLoadVec_def {M : ℕ} (L : Fin M → ℝ) :
    normalizedLoadVec L = fun g ↦ L g / ∑ h : Fin M, L h := by rfl

@[simp]
theorem normalizedLoadVec_apply {M : ℕ} (L : Fin M → ℝ) (g : Fin M) :
    normalizedLoadVec L g = L g / ∑ h : Fin M, L h := by rfl

private theorem natCast_pos_of_sum_pos {M : ℕ} {L : Fin M → ℝ} (hS : 0 < ∑ g : Fin M, L g) :
    0 < (M : ℝ) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp at hS
  · exact Nat.cast_pos.mpr hM

/-- Coordinates of `normalizedLoadVec L` sum to `1` whenever the total load is nonzero. -/
theorem sum_normalizedLoadVec {M : ℕ} {L : Fin M → ℝ} (hS : ∑ g : Fin M, L g ≠ 0) :
    ∑ g : Fin M, normalizedLoadVec L g = 1 := by
  simp_rw [normalizedLoadVec_apply, div_eq_mul_inv]; rw [← Finset.sum_mul, mul_inv_cancel₀ hS]

/-- Normalized group load distribution `L̂ ∈ Δ^{M-1}` associated with a nonnegative load vector `L`
having strictly positive total mass. -/
noncomputable def normalizedLoad {M : ℕ} (L : Fin M → ℝ)
    (hL : ∀ g : Fin M, 0 ≤ L g) (hS : 0 < ∑ g : Fin M, L g) : Convexity.StdSimplex ℝ (Fin M) :=
  mkStdSimplex (normalizedLoadVec L)
    (fun g ↦ by rw [normalizedLoadVec_apply]; exact div_nonneg (hL g) hS.le)
    (sum_normalizedLoadVec hS.ne')

@[simp]
theorem weights_normalizedLoad_apply {M : ℕ} (L : Fin M → ℝ)
    (hL : ∀ g : Fin M, 0 ≤ L g) (hS : 0 < ∑ g : Fin M, L g) (g : Fin M) :
    (normalizedLoad L hL hS).weights g = L g / ∑ h : Fin M, L h := by
  unfold normalizedLoad; rw [weights_mkStdSimplex_apply, normalizedLoadVec_apply]

/-- Underlying coordinate function of `(normalizedLoad L hL hS).weights` equals
`normalizedLoadVec L`. -/
theorem coe_weights_normalizedLoad {M : ℕ} (L : Fin M → ℝ)
    (hL : ∀ g : Fin M, 0 ≤ L g) (hS : 0 < ∑ g : Fin M, L g) :
    (⇑(normalizedLoad L hL hS).weights : Fin M → ℝ) = normalizedLoadVec L := by
  ext g; rw [weights_normalizedLoad_apply, normalizedLoadVec_apply]

/-- Strictly positive total load implies strictly positive `loadMean L`. -/
theorem loadMean_pos {M : ℕ} {L : Fin M → ℝ} (hS : 0 < ∑ g : Fin M, L g) : 0 < loadMean L := by
  rw [loadMean_def]; exact div_pos hS (natCast_pos_of_sum_pos hS)

/-- Group load variance `loadVar L` is always nonnegative. -/
theorem loadVar_nonneg {M : ℕ} (L : Fin M → ℝ) : 0 ≤ loadVar L := by
  rw [loadVar_def]; exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg M)

/-- Group load standard deviation `loadStd L` is always nonnegative. -/
theorem loadStd_nonneg {M : ℕ} (L : Fin M → ℝ) : 0 ≤ loadStd L := by
  rw [loadStd_def]; exact Real.sqrt_nonneg _

/-- Group load coefficient of variation `loadCV L` is nonnegative when total load is positive. -/
theorem loadCV_nonneg {M : ℕ} {L : Fin M → ℝ} (hS : 0 < ∑ g : Fin M, L g) : 0 ≤ loadCV L := by
  rw [loadCV_def]; exact div_nonneg (loadStd_nonneg L) (loadMean_pos hS).le

/-- Positive rescaling of a group load vector leaves `loadCV` invariant. -/
theorem loadCV_smul_pos {M : ℕ} (L : Fin M → ℝ) {c : ℝ} (hc : 0 < c) :
    loadCV (fun g ↦ c * L g) = loadCV L := by
  have hmean : loadMean (fun g ↦ c * L g) = c * loadMean L := by
    rw [loadMean_def, loadMean_def, ← Finset.mul_sum, mul_div_assoc]
  have hvar : loadVar (fun g ↦ c * L g) = c ^ 2 * loadVar L := by
    rw [loadVar_def, loadVar_def, hmean]
    have hterm : ∀ g : Fin M, (c * L g - c * loadMean L) ^ 2 = c ^ 2 * (L g - loadMean L) ^ 2 :=
      fun _ ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum, mul_div_assoc]
  have hstd : loadStd (fun g ↦ c * L g) = c * loadStd L := by
    rw [loadStd_def, loadStd_def, hvar, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  rw [loadCV_def, loadCV_def, hstd, hmean, mul_div_mul_left _ _ hc.ne']

/-! ### Exact `CV`--`ℓ₂` equivalence -/

private theorem sum_normalizedLoadVec_sub_inv_sq {M : ℕ} {L : Fin M → ℝ}
    (hS : 0 < ∑ g : Fin M, L g) :
    ∑ g : Fin M, (normalizedLoadVec L g - (M : ℝ)⁻¹) ^ 2 =
      ‖(WithLp.toLp 2 (normalizedLoadVec L) : EuclideanSpace ℝ (Fin M))‖ ^ 2 - (M : ℝ)⁻¹ := by
  have hM : (M : ℝ) ≠ 0 := (natCast_pos_of_sum_pos hS).ne'
  rw [norm_toLp_sq]
  have hexp : ∀ g : Fin M, (normalizedLoadVec L g - (M : ℝ)⁻¹) ^ 2 =
      normalizedLoadVec L g ^ 2 - 2 * (M : ℝ)⁻¹ * normalizedLoadVec L g + ((M : ℝ)⁻¹) ^ 2 :=
    fun _ ↦ by ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_normalizedLoadVec hS.ne']
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hM]; ring

/-- Group load variance decomposes as `σ² = (S² / M) (‖L̂‖₂² - M⁻¹)` for `S = ∑_g L_g > 0`. -/
theorem loadVar_eq {M : ℕ} {L : Fin M → ℝ} (hS : 0 < ∑ g : Fin M, L g) :
    loadVar L = (∑ g : Fin M, L g) ^ 2 / M *
      (‖(WithLp.toLp 2 (normalizedLoadVec L) : EuclideanSpace ℝ (Fin M))‖ ^ 2 - (M : ℝ)⁻¹) := by
  have hS0 : ∑ h : Fin M, L h ≠ 0 := hS.ne'
  rw [loadVar_def, loadMean_def, ← sum_normalizedLoadVec_sub_inv_sq hS]
  have hterm : ∀ g : Fin M, (L g - (∑ h : Fin M, L h) / M) ^ 2 =
      (∑ h : Fin M, L h) ^ 2 * (normalizedLoadVec L g - (M : ℝ)⁻¹) ^ 2 := fun g ↦ by
    rw [normalizedLoadVec_apply]; field_simp [hS0]
  simp_rw [hterm]; rw [← Finset.mul_sum]; ring

/-- Squared coefficient of variation equals `M ‖L̂‖₂² - 1` whenever total load is positive. -/
theorem loadCV_sq_eq {M : ℕ} {L : Fin M → ℝ} (hS : 0 < ∑ g : Fin M, L g) :
    loadCV L ^ 2 =
      (M : ℝ) * ‖(WithLp.toLp 2 (normalizedLoadVec L) : EuclideanSpace ℝ (Fin M))‖ ^ 2 - 1 := by
  have hM : (M : ℝ) ≠ 0 := (natCast_pos_of_sum_pos hS).ne'
  have hS0 : ∑ g : Fin M, L g ≠ 0 := hS.ne'
  rw [loadCV_def, div_pow, loadStd_def, Real.sq_sqrt (loadVar_nonneg L), loadVar_eq hS,
    loadMean_def]
  field_simp [hM, hS0]

/-- Simplex-carrier formulation of `CV(L)² = M ‖L̂‖₂² - 1` on `normalizedLoad L hL hS`. -/
theorem loadCV_sq_eq_of_normalizedLoad {M : ℕ} {L : Fin M → ℝ}
    (hL : ∀ g : Fin M, 0 ≤ L g) (hS : 0 < ∑ g : Fin M, L g) :
    loadCV L ^ 2 = (M : ℝ) *
      ‖(WithLp.toLp 2 (⇑(normalizedLoad L hL hS).weights) : EuclideanSpace ℝ (Fin M))‖ ^ 2 - 1 := by
  rw [coe_weights_normalizedLoad, loadCV_sq_eq hS]

/-- Non-strict order equivalence between `loadCV` and squared Euclidean `ℓ₂` concentration. -/
theorem loadCV_le_loadCV_iff {M : ℕ} {L₁ L₂ : Fin M → ℝ}
    (hS₁ : 0 < ∑ g : Fin M, L₁ g) (hS₂ : 0 < ∑ g : Fin M, L₂ g) :
    loadCV L₁ ≤ loadCV L₂ ↔
      ‖(WithLp.toLp 2 (normalizedLoadVec L₁) : EuclideanSpace ℝ (Fin M))‖ ^ 2 ≤
        ‖(WithLp.toLp 2 (normalizedLoadVec L₂) : EuclideanSpace ℝ (Fin M))‖ ^ 2 := by
  have hM : 0 < (M : ℝ) := natCast_pos_of_sum_pos hS₁
  have hcv₁ := loadCV_nonneg hS₁
  have hcv₂ := loadCV_nonneg hS₂
  have hsq : loadCV L₁ ≤ loadCV L₂ ↔ loadCV L₁ ^ 2 ≤ loadCV L₂ ^ 2 :=
    ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩
  rw [hsq, loadCV_sq_eq hS₁, loadCV_sq_eq hS₂]
  refine ⟨fun h ↦ le_of_mul_le_mul_left (by linarith) hM, fun h ↦ ?_⟩
  linarith [mul_le_mul_of_nonneg_left h hM.le]

/-- Strict order equivalence between `loadCV` and squared Euclidean `ℓ₂` concentration. -/
theorem loadCV_lt_loadCV_iff {M : ℕ} {L₁ L₂ : Fin M → ℝ}
    (hS₁ : 0 < ∑ g : Fin M, L₁ g) (hS₂ : 0 < ∑ g : Fin M, L₂ g) :
    loadCV L₁ < loadCV L₂ ↔
      ‖(WithLp.toLp 2 (normalizedLoadVec L₁) : EuclideanSpace ℝ (Fin M))‖ ^ 2 <
        ‖(WithLp.toLp 2 (normalizedLoadVec L₂) : EuclideanSpace ℝ (Fin M))‖ ^ 2 := by
  rw [← not_le, loadCV_le_loadCV_iff hS₂ hS₁, not_le]

/-- Coefficient of variation vanishes if and only if the normalized load vector is uniform `M⁻¹`. -/
theorem loadCV_eq_zero_iff {M : ℕ} {L : Fin M → ℝ} (hS : 0 < ∑ g : Fin M, L g) :
    loadCV L = 0 ↔ ∀ g : Fin M, normalizedLoadVec L g = (M : ℝ)⁻¹ := by
  have hM0 : (M : ℝ) ≠ 0 := (natCast_pos_of_sum_pos hS).ne'
  have hident := sum_normalizedLoadVec_sub_inv_sq hS
  have hzero_iff : loadCV L = 0 ↔ ∑ g : Fin M, (normalizedLoadVec L g - (M : ℝ)⁻¹) ^ 2 = 0 := by
    rw [← sq_eq_zero_iff (a := loadCV L), loadCV_sq_eq hS, hident]
    exact ⟨fun h ↦ by field_simp [hM0] at h ⊢; linarith,
      fun h ↦ by field_simp [hM0] at h ⊢; linarith⟩
  rw [hzero_iff, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, sub_eq_zero]

/-! ### Group-sum Cauchy--Schwarz `ℓ₂` bound -/

/-- Cauchy--Schwarz bound on group-aggregated weights:
`‖inducedGroupMass P w‖₂² ≤ S_max · ‖w‖₂²` where `S_max = P.maxGroupSize`. -/
theorem groupSum_norm_sq_le {M N : ℕ} (P : ExpertGroupPartition M N) (w : Fin N → ℝ) :
    ‖(WithLp.toLp 2 (inducedGroupMass P w) : EuclideanSpace ℝ (Fin M))‖ ^ 2 ≤
      (P.maxGroupSize : ℝ) * ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin N))‖ ^ 2 := by
  rw [norm_toLp_sq, norm_toLp_sq, ← P.sum_groups (fun e ↦ w e ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ ↦ ?_
  rw [inducedGroupMass_apply]
  exact sq_sum_le_card_mul_sum_sq.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (P.card_le_maxGroupSize g))
      (Finset.sum_nonneg fun e _ ↦ sq_nonneg (w e)))

/-! ### Mean group-load distribution, Jensen step, and inter-group `CV` control -/

/-- Expected group-load coordinate vector `r̄_g = E[r_g(X)] = ∫ ω, r (tok ω) g ∂μ`. -/
noncomputable def meanGroupLoadVec {Ω X : Type*} [MeasurableSpace Ω] {M : ℕ}
    (μ : Measure Ω) (tok : Ω → X) (r : X → Fin M → ℝ) : Fin M → ℝ :=
  fun g ↦ ∫ ω, r (tok ω) g ∂μ

theorem meanGroupLoadVec_def {Ω X : Type*} [MeasurableSpace Ω] {M : ℕ}
    (μ : Measure Ω) (tok : Ω → X) (r : X → Fin M → ℝ) :
    meanGroupLoadVec μ tok r = fun g ↦ ∫ ω, r (tok ω) g ∂μ := by rfl

@[simp]
theorem meanGroupLoadVec_apply {Ω X : Type*} [MeasurableSpace Ω] {M : ℕ}
    (μ : Measure Ω) (tok : Ω → X) (r : X → Fin M → ℝ) (g : Fin M) :
    meanGroupLoadVec μ tok r g = ∫ ω, r (tok ω) g ∂μ := by rfl

private theorem integrable_of_unit_interval {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : AEMeasurable f μ) (h0 : ∀ ω, 0 ≤ f ω) (h1 : ∀ ω, f ω ≤ 1) : Integrable f μ :=
  Integrable.of_mem_Icc 0 1 hf (Filter.Eventually.of_forall fun ω ↦ ⟨h0 ω, h1 ω⟩)

private theorem integrable_sq_of_unit_interval {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : AEMeasurable f μ) (h0 : ∀ ω, 0 ≤ f ω) (h1 : ∀ ω, f ω ≤ 1) :
    Integrable (fun ω ↦ f ω ^ 2) μ :=
  Integrable.of_mem_Icc 0 1 (hf.pow_const 2)
    (Filter.Eventually.of_forall fun ω ↦ ⟨sq_nonneg (f ω), by nlinarith [h0 ω, h1 ω]⟩)

private theorem integrable_norm_sq_of_simplex {Ω X : Type*} [MeasurableSpace Ω] {k : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (tok : Ω → X)
    (q : X → Convexity.StdSimplex ℝ (Fin k))
    (hq : ∀ i : Fin k, AEMeasurable (fun ω ↦ (q (tok ω)).weights i) μ) :
    Integrable (fun ω ↦ ‖WithLp.toLp 2 (⇑(q (tok ω)).weights)‖ ^ 2) μ := by
  simp_rw [norm_toLp_sq]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_sq_of_unit_interval (hq i)
      (fun ω ↦ (q (tok ω)).weights_nonneg i) (fun ω ↦ (q (tok ω)).weights_apply_le_one i)

private theorem sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
  set m : ℝ := ∫ ω, f ω ∂μ
  have hnonneg : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg (f ω - m)
  have hexp : (fun ω ↦ (f ω - m) ^ 2) =
      ((fun ω ↦ f ω ^ 2) - (fun ω ↦ 2 * m * f ω)) + (fun _ ↦ m ^ 2) := by
    ext ω; simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [hexp, integral_add' (hf2.sub (hf.const_mul (2 * m))) (integrable_const (m ^ 2)),
    integral_sub' hf2 (hf.const_mul (2 * m)), integral_const_mul,
    integral_eq_const (Filter.Eventually.of_forall fun _ ↦ rfl)] at hnonneg
  linarith

/-- Coordinates of `meanGroupLoadVec` sum to `1` for measurable simplex-valued group loads on a
probability space. -/
theorem sum_meanGroupLoadVec_of_simplex {Ω X : Type*} [MeasurableSpace Ω] {M : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (tok : Ω → X)
    (r : X → Convexity.StdSimplex ℝ (Fin M))
    (hr : ∀ g : Fin M, AEMeasurable (fun ω ↦ (r (tok ω)).weights g) μ) :
    ∑ g : Fin M, meanGroupLoadVec μ tok (fun x ↦ ⇑(r x).weights) g = 1 := by
  simp_rw [meanGroupLoadVec_apply]
  rw [← integral_finsetSum Finset.univ fun g _ ↦ integrable_of_unit_interval (hr g)
    (fun ω ↦ (r (tok ω)).weights_nonneg g) (fun ω ↦ (r (tok ω)).weights_apply_le_one g)]
  exact integral_eq_const (Filter.Eventually.of_forall fun ω ↦ (r (tok ω)).total_of_fintype)

/-- Mean group-load simplex distribution `r̄ = E[r(X)] ∈ Δ^{M-1}` on a probability space. -/
noncomputable def meanGroupLoadDist {Ω X : Type*} [MeasurableSpace Ω] {M : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (tok : Ω → X)
    (r : X → Convexity.StdSimplex ℝ (Fin M))
    (hr : ∀ g : Fin M, AEMeasurable (fun ω ↦ (r (tok ω)).weights g) μ) :
    Convexity.StdSimplex ℝ (Fin M) :=
  mkStdSimplex (meanGroupLoadVec μ tok (fun x ↦ ⇑(r x).weights))
    (fun g ↦ by rw [meanGroupLoadVec_apply]; exact integral_nonneg fun ω ↦
      (r (tok ω)).weights_nonneg g)
    (sum_meanGroupLoadVec_of_simplex μ tok r hr)

@[simp]
theorem weights_meanGroupLoadDist_apply {Ω X : Type*} [MeasurableSpace Ω] {M : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (tok : Ω → X)
    (r : X → Convexity.StdSimplex ℝ (Fin M))
    (hr : ∀ g : Fin M, AEMeasurable (fun ω ↦ (r (tok ω)).weights g) μ) (g : Fin M) :
    (meanGroupLoadDist μ tok r hr).weights g = ∫ ω, (r (tok ω)).weights g ∂μ := by
  unfold meanGroupLoadDist; rw [weights_mkStdSimplex_apply, meanGroupLoadVec_apply]

/-- Jensen inequality for squared Euclidean `ℓ₂` norm of the mean group-load distribution:
`‖E[r(X)]‖₂² ≤ E[‖r(X)‖₂²]`. -/
theorem norm_sq_meanGroupLoadVec_le {Ω X : Type*} [MeasurableSpace Ω] {M : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (tok : Ω → X)
    (r : X → Convexity.StdSimplex ℝ (Fin M))
    (hr : ∀ g : Fin M, AEMeasurable (fun ω ↦ (r (tok ω)).weights g) μ) :
    ‖(WithLp.toLp 2 (meanGroupLoadVec μ tok (fun x ↦ ⇑(r x).weights)) :
        EuclideanSpace ℝ (Fin M))‖ ^ 2 ≤
      ∫ ω, ‖(WithLp.toLp 2 (⇑(r (tok ω)).weights) : EuclideanSpace ℝ (Fin M))‖ ^ 2 ∂μ := by
  rw [norm_toLp_sq]
  have hle : ∑ g : Fin M, meanGroupLoadVec μ tok (fun x ↦ ⇑(r x).weights) g ^ 2 ≤
      ∑ g : Fin M, ∫ ω, ((r (tok ω)).weights g) ^ 2 ∂μ := by
    refine Finset.sum_le_sum fun g _ ↦ ?_
    rw [meanGroupLoadVec_apply]
    exact sq_integral_le_integral_sq
      (integrable_of_unit_interval (hr g)
        (fun ω ↦ (r (tok ω)).weights_nonneg g) (fun ω ↦ (r (tok ω)).weights_apply_le_one g))
      (integrable_sq_of_unit_interval (hr g)
        (fun ω ↦ (r (tok ω)).weights_nonneg g) (fun ω ↦ (r (tok ω)).weights_apply_le_one g))
  refine hle.trans_eq ?_
  rw [← integral_finsetSum Finset.univ fun g _ ↦ integrable_sq_of_unit_interval (hr g)
    (fun ω ↦ (r (tok ω)).weights_nonneg g) (fun ω ↦ (r (tok ω)).weights_apply_le_one g)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
    (norm_toLp_sq (⇑(r (tok ω)).weights)).symm)

private theorem loadCV_sq_add_one_of_proportional_unit {M : ℕ}
    {rBar : Fin M → ℝ} (hsum : ∑ g : Fin M, rBar g = 1)
    {L : Fin M → ℝ} {c : ℝ} (hc : 0 < c) (hL : ∀ g : Fin M, L g = c * rBar g) :
    loadCV L ^ 2 + 1 = (M : ℝ) * ‖(WithLp.toLp 2 rBar : EuclideanSpace ℝ (Fin M))‖ ^ 2 := by
  have hpos : 0 < ∑ g : Fin M, rBar g := by linarith
  have hnorm_eq : normalizedLoadVec rBar = rBar := by
    ext g; rw [normalizedLoadVec_apply, hsum, div_one]
  rw [funext hL, loadCV_smul_pos rBar hc, loadCV_sq_eq hpos, hnorm_eq, sub_add_cancel]

/-- Certified inter-group concentration control of group `CV` for support-normalized Top-`K`
routing distributions `π̃(x) ∈ Δ^{N-1}`:
`‖r̄‖₂² ≤ E[‖r(X)‖₂²] ≤ S_max E[‖π̃(X)‖₂²]`, and for any batch load vector `L = c · r̄` (`c > 0`),
`CV(L)² + 1 = M ‖r̄‖₂² ≤ M S_max E[‖π̃(X)‖₂²]`. -/
theorem inter_controls_cv {Ω X : Type*} [MeasurableSpace Ω] {M N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : ExpertGroupPartition M N) (tok : Ω → X)
    (πTilde : X → Convexity.StdSimplex ℝ (Fin N))
    (hπ : ∀ e : Fin N, AEMeasurable (fun ω ↦ (πTilde (tok ω)).weights e) μ) :
    let r : X → Convexity.StdSimplex ℝ (Fin M) := fun x ↦ inducedGroupDist P (πTilde x)
    let rBar : Fin M → ℝ := meanGroupLoadVec μ tok (fun x ↦ ⇑(r x).weights)
    ‖(WithLp.toLp 2 rBar : EuclideanSpace ℝ (Fin M))‖ ^ 2 ≤
        ∫ ω, ‖(WithLp.toLp 2 (⇑(r (tok ω)).weights) : EuclideanSpace ℝ (Fin M))‖ ^ 2 ∂μ ∧
      ∫ ω, ‖(WithLp.toLp 2 (⇑(r (tok ω)).weights) : EuclideanSpace ℝ (Fin M))‖ ^ 2 ∂μ ≤
        (P.maxGroupSize : ℝ) *
          ∫ ω, ‖(WithLp.toLp 2 (⇑(πTilde (tok ω)).weights) : EuclideanSpace ℝ (Fin N))‖ ^ 2 ∂μ ∧
      ∀ (L : Fin M → ℝ) (c : ℝ), 0 < c → (∀ g : Fin M, L g = c * rBar g) →
        loadCV L ^ 2 + 1 = (M : ℝ) * ‖(WithLp.toLp 2 rBar : EuclideanSpace ℝ (Fin M))‖ ^ 2 ∧
          loadCV L ^ 2 + 1 ≤ (M : ℝ) * (P.maxGroupSize : ℝ) *
            ∫ ω, ‖(WithLp.toLp 2 (⇑(πTilde (tok ω)).weights) :
              EuclideanSpace ℝ (Fin N))‖ ^ 2 ∂μ := by
  intro r rBar
  have hr_meas : ∀ g : Fin M, AEMeasurable (fun ω ↦ (r (tok ω)).weights g) μ := fun g ↦ by
    have heq : (fun ω ↦ (r (tok ω)).weights g) =
        fun ω ↦ ∑ e ∈ P.groups g, (πTilde (tok ω)).weights e :=
      funext fun ω ↦ weights_inducedGroupDist_apply P (πTilde (tok ω)) g
    rw [heq]; exact Finset.aemeasurable_fun_sum (P.groups g) fun e _ ↦ hπ e
  have hjensen := norm_sq_meanGroupLoadVec_le μ tok r hr_meas
  have hcs_exp : ∫ ω, ‖WithLp.toLp 2 (⇑(r (tok ω)).weights)‖ ^ 2 ∂μ ≤
      (P.maxGroupSize : ℝ) * ∫ ω, ‖WithLp.toLp 2 (⇑(πTilde (tok ω)).weights)‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_norm_sq_of_simplex μ tok r hr_meas)
      ((integrable_norm_sq_of_simplex μ tok πTilde hπ).const_mul _) fun ω ↦ ?_
    have hcoe :
        (⇑(r (tok ω)).weights : Fin M → ℝ) = inducedGroupMass P ⇑(πTilde (tok ω)).weights := by
      ext g; rw [weights_inducedGroupDist_apply, inducedGroupMass_apply]
    rw [hcoe]; exact groupSum_norm_sq_le P ⇑(πTilde (tok ω)).weights
  refine ⟨hjensen, hcs_exp, fun L c hc hL ↦ ?_⟩
  have hcv_eq :=
    loadCV_sq_add_one_of_proportional_unit (sum_meanGroupLoadVec_of_simplex μ tok r hr_meas) hc hL
  exact ⟨hcv_eq, by
    rw [hcv_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hjensen.trans hcs_exp) (Nat.cast_nonneg M)⟩

/-! ### Sharp ratio-repaired softmax-then-mask bounds -/

/-- Normalized group assignment `r_g(x) = (∑_{e ∈ 𝒢_g} π̃_e(x)) / (∑_{e=1}^N π̃_e(x))` induced by
an unnormalized post-selection routing vector `π̃(x)`. -/
noncomputable def normalizedGroupAssignment {M N : ℕ}
    (P : ExpertGroupPartition M N) (πTilde : Fin N → ℝ) : Fin M → ℝ :=
  normalizedLoadVec (inducedGroupMass P πTilde)

theorem normalizedGroupAssignment_def {M N : ℕ}
    (P : ExpertGroupPartition M N) (πTilde : Fin N → ℝ) :
    normalizedGroupAssignment P πTilde = normalizedLoadVec (inducedGroupMass P πTilde) := by rfl

@[simp]
theorem normalizedGroupAssignment_apply {M N : ℕ}
    (P : ExpertGroupPartition M N) (πTilde : Fin N → ℝ) (g : Fin M) :
    normalizedGroupAssignment P πTilde g =
      (∑ e ∈ P.groups g, πTilde e) / ∑ e : Fin N, πTilde e := by
  rw [normalizedGroupAssignment_def, normalizedLoadVec_apply, inducedGroupMass_apply,
    sum_inducedGroupMass]

/-- Pointwise sharp Cauchy--Schwarz bound for normalized softmax-then-mask group assignments:
`‖normalizedGroupAssignment P π̃‖₂² ≤ S_max · (‖π̃‖₂² / (∑_e π̃_e)²)`. -/
theorem norm_sq_normalizedGroupAssignment_le {M N : ℕ}
    (P : ExpertGroupPartition M N) {πTilde : Fin N → ℝ} (hS : 0 < ∑ e : Fin N, πTilde e) :
    ‖(WithLp.toLp 2 (normalizedGroupAssignment P πTilde) : EuclideanSpace ℝ (Fin M))‖ ^ 2 ≤
      (P.maxGroupSize : ℝ) *
        (‖(WithLp.toLp 2 πTilde : EuclideanSpace ℝ (Fin N))‖ ^ 2 /
          (∑ e : Fin N, πTilde e) ^ 2) := by
  have hnorm : ‖WithLp.toLp 2 (normalizedGroupAssignment P πTilde)‖ ^ 2 =
      ‖WithLp.toLp 2 (inducedGroupMass P πTilde)‖ ^ 2 / (∑ e : Fin N, πTilde e) ^ 2 := by
    rw [norm_toLp_sq, norm_toLp_sq, Finset.sum_div]
    exact Finset.sum_congr rfl fun g _ ↦ by
      rw [normalizedGroupAssignment_apply, inducedGroupMass_apply, div_pow]
  rw [hnorm, ← mul_div_assoc, div_le_div_iff_of_pos_right (pow_pos hS 2)]
  exact groupSum_norm_sq_le P πTilde

/-- Denominator-repaired inter-group `CV` bound when post-selection mass satisfies
`zMin ≤ ∑_e π̃_e(x)` with `0 < zMin`:
`‖r̄‖₂² ≤ E[‖r(X)‖₂²] ≤ (S_max / zMin²) E[‖π̃(X)‖₂²]`, and
`CV(L)² + 1 ≤ M (S_max / zMin²) E[‖π̃(X)‖₂²]` for `L = c · r̄` (`c > 0`). -/
theorem inter_controls_cv_ratio {Ω X : Type*} [MeasurableSpace Ω] {M N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : ExpertGroupPartition M N)
    (tok : Ω → X) (πTilde : X → Fin N → ℝ) (hnonneg : ∀ x : X, ∀ e : Fin N, 0 ≤ πTilde x e)
    {zMin : ℝ} (hzMin_pos : 0 < zMin) (hzMin : ∀ x : X, zMin ≤ ∑ e : Fin N, πTilde x e)
    (hmeas : ∀ e : Fin N, AEMeasurable (fun ω ↦ πTilde (tok ω) e) μ)
    (hint : Integrable
      (fun ω ↦ ‖(WithLp.toLp 2 (πTilde (tok ω)) : EuclideanSpace ℝ (Fin N))‖ ^ 2) μ) :
    let r : X → Fin M → ℝ := fun x ↦ normalizedGroupAssignment P (πTilde x)
    let rBar : Fin M → ℝ := meanGroupLoadVec μ tok r
    ‖(WithLp.toLp 2 rBar : EuclideanSpace ℝ (Fin M))‖ ^ 2 ≤
        ∫ ω, ‖(WithLp.toLp 2 (r (tok ω)) : EuclideanSpace ℝ (Fin M))‖ ^ 2 ∂μ ∧
      ∫ ω, ‖(WithLp.toLp 2 (r (tok ω)) : EuclideanSpace ℝ (Fin M))‖ ^ 2 ∂μ ≤
        ((P.maxGroupSize : ℝ) / zMin ^ 2) *
          ∫ ω, ‖(WithLp.toLp 2 (πTilde (tok ω)) : EuclideanSpace ℝ (Fin N))‖ ^ 2 ∂μ ∧
      ∀ (L : Fin M → ℝ) (c : ℝ), 0 < c → (∀ g : Fin M, L g = c * rBar g) →
        loadCV L ^ 2 + 1 = (M : ℝ) * ‖(WithLp.toLp 2 rBar : EuclideanSpace ℝ (Fin M))‖ ^ 2 ∧
          loadCV L ^ 2 + 1 ≤ (M : ℝ) * ((P.maxGroupSize : ℝ) / zMin ^ 2) *
            ∫ ω, ‖(WithLp.toLp 2 (πTilde (tok ω)) : EuclideanSpace ℝ (Fin N))‖ ^ 2 ∂μ := by
  intro r rBar
  have hsum_pos : ∀ x : X, 0 < ∑ e : Fin N, πTilde x e := fun x ↦ hzMin_pos.trans_le (hzMin x)
  let rSimplex : X → Convexity.StdSimplex ℝ (Fin M) := fun x ↦
    normalizedLoad (inducedGroupMass P (πTilde x))
      (fun g ↦ by rw [inducedGroupMass_apply]; exact Finset.sum_nonneg fun e _ ↦ hnonneg x e)
      (by rw [sum_inducedGroupMass]; exact hsum_pos x)
  have hr_eq : ∀ x : X, (⇑(rSimplex x).weights : Fin M → ℝ) = r x := fun x ↦ by
    dsimp only [rSimplex, r]; rw [coe_weights_normalizedLoad, normalizedGroupAssignment_def]
  have hr_meas : ∀ g : Fin M, AEMeasurable (fun ω ↦ (rSimplex (tok ω)).weights g) μ := fun g ↦ by
    have heq : (fun ω ↦ (rSimplex (tok ω)).weights g) =
        fun ω ↦ (∑ e ∈ P.groups g, πTilde (tok ω) e) / ∑ e : Fin N, πTilde (tok ω) e := by
      ext ω; have h1 := congrFun (hr_eq (tok ω)) g
      dsimp only [r] at h1; rw [h1, normalizedGroupAssignment_apply]
    rw [heq]
    exact (Finset.aemeasurable_fun_sum (P.groups g) fun e _ ↦ hmeas e).div
      (Finset.aemeasurable_fun_sum Finset.univ fun e _ ↦ hmeas e)
  have hrBar_eq : meanGroupLoadVec μ tok (fun x ↦ ⇑(rSimplex x).weights) = rBar := by
    ext g; dsimp only [rBar]; simp_rw [meanGroupLoadVec_apply, hr_eq]
  have hjensen : ‖WithLp.toLp 2 rBar‖ ^ 2 ≤ ∫ ω, ‖WithLp.toLp 2 (r (tok ω))‖ ^ 2 ∂μ := by
    simpa only [hrBar_eq, hr_eq] using norm_sq_meanGroupLoadVec_le μ tok rSimplex hr_meas
  have hr_int : Integrable (fun ω ↦ ‖WithLp.toLp 2 (r (tok ω))‖ ^ 2) μ := by
    simpa only [hr_eq] using integrable_norm_sq_of_simplex μ tok rSimplex hr_meas
  have hratio_exp : ∫ ω, ‖WithLp.toLp 2 (r (tok ω))‖ ^ 2 ∂μ ≤
      ((P.maxGroupSize : ℝ) / zMin ^ 2) * ∫ ω, ‖WithLp.toLp 2 (πTilde (tok ω))‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono hr_int (hint.const_mul _) fun ω ↦ ?_
    have hdiv : ‖WithLp.toLp 2 (πTilde (tok ω))‖ ^ 2 / (∑ e : Fin N, πTilde (tok ω) e) ^ 2 ≤
        ‖WithLp.toLp 2 (πTilde (tok ω))‖ ^ 2 / zMin ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hzMin_pos 2)
        (pow_le_pow_left₀ hzMin_pos.le (hzMin (tok ω)) 2)
    calc
      ‖WithLp.toLp 2 (r (tok ω))‖ ^ 2
          ≤ (P.maxGroupSize : ℝ) *
              (‖WithLp.toLp 2 (πTilde (tok ω))‖ ^ 2 / (∑ e : Fin N, πTilde (tok ω) e) ^ 2) :=
          norm_sq_normalizedGroupAssignment_le P (hsum_pos (tok ω))
      _ ≤ (P.maxGroupSize : ℝ) * (‖WithLp.toLp 2 (πTilde (tok ω))‖ ^ 2 / zMin ^ 2) :=
          mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
      _ = ((P.maxGroupSize : ℝ) / zMin ^ 2) * ‖WithLp.toLp 2 (πTilde (tok ω))‖ ^ 2 := by ring
  refine ⟨hjensen, hratio_exp, fun L c hc hL ↦ ?_⟩
  have hsum_rBar : ∑ g : Fin M, rBar g = 1 := by
    rw [← hrBar_eq]; exact sum_meanGroupLoadVec_of_simplex μ tok rSimplex hr_meas
  have hcv_eq := loadCV_sq_add_one_of_proportional_unit hsum_rBar hc hL
  exact ⟨hcv_eq, by
    rw [hcv_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hjensen.trans hratio_exp) (Nat.cast_nonneg M)⟩

/-- Whenever `M ≥ 1` and each group selects at least one expert (`1 ≤ K g`), the retained
post-Top-`K` probability mass across all groups is at least `S_max⁻¹`. -/
theorem inv_maxGroupSize_le_sum_postTopKWeights {M N : ℕ} [NeZero M]
    (P : ExpertGroupPartition M N) (K : Fin M → ℕ) (hK : ∀ g : Fin M, 1 ≤ K g)
    (p : Convexity.StdSimplex ℝ (Fin N)) :
    (P.maxGroupSize : ℝ)⁻¹ ≤ ∑ e : Fin N, postTopKWeights P K (⇑p.weights) e := by
  classical
  have hSmax_pos : (0 : ℝ) < P.maxGroupSize := Nat.cast_pos.mpr P.maxGroupSize_pos
  refine (inv_le_iff_one_le_mul₀' hSmax_pos).mpr ?_
  rw [← p.total_of_fintype, ← P.sum_groups (⇑p.weights),
    ← P.sum_groups (postTopKWeights P K (⇑p.weights)), Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ ↦ ?_
  set S : Finset (Fin N) := groupTopKSet (⇑p.weights) (P.groups g) (K g)
  obtain ⟨hsub, hcard, htop⟩ := (isGroupTopKSet_iff (⇑p.weights) (P.groups g) (K g) S).mp
    (isGroupTopKSet_groupTopKSet (⇑p.weights) (P.groups g) (K g))
  have hG_pos : 0 < (P.groups g).card := (P.groups_nonempty g).card_pos
  have hK_pos : 1 ≤ K g := hK g
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  rcases Finset.mem_image.mp ((S.image ⇑p.weights).max'_mem (hS_ne.image ⇑p.weights)) with
    ⟨i₀, hi₀S, hi₀max⟩
  have hle_i₀ : ∀ j ∈ P.groups g, p.weights j ≤ p.weights i₀ := fun j hjG ↦ by
    by_cases hjS : j ∈ S
    · rw [hi₀max]
      exact Finset.le_max' (S.image ⇑p.weights) (p.weights j)
        (Finset.mem_image_of_mem (⇑p.weights) hjS)
    · exact htop i₀ hi₀S j (Finset.mem_sdiff.mpr ⟨hjG, hjS⟩)
  have hi₀_post : p.weights i₀ ≤ ∑ e ∈ P.groups g, postTopKWeights P K (⇑p.weights) e := by
    have hmemG : i₀ ∈ P.groups g := hsub hi₀S
    have hval : postTopKWeights P K (⇑p.weights) i₀ = p.weights i₀ := by
      rw [postTopKWeights_of_mem_group P K (⇑p.weights) hmemG]
      change (if i₀ ∈ S then p.weights i₀ else 0) = p.weights i₀
      simp only [hi₀S, ↓reduceIte]
    rw [← hval]
    exact Finset.single_le_sum (fun e _ ↦ postTopKWeights_nonneg P K p.weights_nonneg e) hmemG
  calc
    ∑ j ∈ P.groups g, p.weights j ≤ ∑ _j ∈ P.groups g, p.weights i₀ :=
      Finset.sum_le_sum fun j hj ↦ hle_i₀ j hj
    _ = ((P.groups g).card : ℝ) * p.weights i₀ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (P.maxGroupSize : ℝ) * p.weights i₀ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (P.card_le_maxGroupSize g)) (p.weights_nonneg i₀)
    _ ≤ (P.maxGroupSize : ℝ) * ∑ e ∈ P.groups g, postTopKWeights P K (⇑p.weights) e :=
      mul_le_mul_of_nonneg_left hi₀_post (Nat.cast_nonneg _)

/-! ### Genuine softmax-router counterexample to the unscaled softmax-then-mask bound -/

private def ceEven (g : Fin 4) : Fin 8 := ⟨2 * g.1, by omega⟩
private def ceOdd (g : Fin 4) : Fin 8 := ⟨2 * g.1 + 1, by omega⟩

private def cePartition : ExpertGroupPartition 4 8 where
  groups g := insert (ceEven g) {ceOdd g}
  pairwiseDisjoint := by
    intro g₁ _ g₂ _ hne
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ hne ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, ceEven, ceOdd, Fin.ext_iff] at he₁ he₂
    exact Fin.ext (by omega)
  biUnion_eq_univ := by
    ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    refine ⟨⟨e.1 / 2, by omega⟩, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, ceEven, ceOdd, Fin.ext_iff]; omega
  groups_nonempty g := ⟨ceEven g, Finset.mem_insert_self _ _⟩

private theorem cePartition_card (g : Fin 4) : (cePartition.groups g).card = 2 := by
  change (insert (ceEven g) ({ceOdd g} : Finset (Fin 8))).card = 2
  rw [Finset.card_pair]; exact fun h ↦ by have hv := Fin.mk.inj h; omega

private theorem cePartition_maxGroupSize : cePartition.maxGroupSize = 2 := by
  rw [ExpertGroupPartition.maxGroupSize_eq_sup']
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun g _ ↦ (cePartition_card g).le) ?_
  have hle := cePartition.card_le_maxGroupSize 0
  rw [cePartition_card 0, cePartition.maxGroupSize_eq_sup'] at hle; exact hle

private noncomputable def ceProbVec : Fin 8 → ℝ :=
  ![46 / 100, 44 / 100, 3 / 100, 1 / 100, 3 / 100, 1 / 100, 3 / 200, 1 / 200]

private noncomputable def ceMaskVec : Fin 8 → ℝ :=
  ![46 / 100, 0, 3 / 100, 0, 3 / 100, 0, 3 / 200, 0]

private theorem ceProbVec_pos (e : Fin 8) : 0 < ceProbVec e := by
  fin_cases e <;> norm_num [ceProbVec]

private noncomputable def ceTargetSimplex : Convexity.StdSimplex ℝ (Fin 8) :=
  mkStdSimplex ceProbVec (fun e ↦ (ceProbVec_pos e).le)
    (by rw [Fin.sum_univ_eight]; norm_num [ceProbVec])

private theorem ce_groupTopKSet_eq (g : Fin 4) :
    groupTopKSet ceProbVec (cePartition.groups g) 1 = {ceEven g} := by
  refine groupTopKSet_eq_of_strict ceProbVec (cePartition.groups g) 1 ?_ ?_ ?_
  · intro e he; rw [Finset.mem_singleton.mp he]; exact Finset.mem_insert_self _ _
  · rw [Finset.card_singleton, cePartition_card g]; rfl
  · intro i hi j hj
    have hi_eq : i = ceEven g := Finset.mem_singleton.mp hi
    have hj_eq : j = ceOdd g := by
      rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hj).1 with h1 | h2
      · exact absurd (Finset.mem_singleton.mpr h1) (Finset.mem_sdiff.mp hj).2
      · exact Finset.mem_singleton.mp h2
    subst hi_eq hj_eq; fin_cases g <;> norm_num [ceProbVec, ceEven, ceOdd]

private theorem ce_postTopKWeights_eq :
    postTopKWeights cePartition (fun _ ↦ 1) ceProbVec = ceMaskVec := by
  ext e
  have hmem : e ∈ cePartition.groups ⟨e.1 / 2, by omega⟩ := by
    simp only [cePartition, Finset.mem_insert, Finset.mem_singleton, ceEven, ceOdd, Fin.ext_iff]
    omega
  rw [postTopKWeights_of_mem_group cePartition (fun _ ↦ 1) ceProbVec hmem,
    ce_groupTopKSet_eq ⟨e.1 / 2, by omega⟩]
  fin_cases e <;> norm_num [ceEven, ceProbVec, ceMaskVec]

private noncomputable def ceRouterWeight (e : Fin 8) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(e.1 + 1 : ℝ), (e.1 + 1 : ℝ)]

private noncomputable def ceTokens : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, -1]
  | 1 => WithLp.toLp 2 ![2, -2]

private theorem weights_softmax_ceTokens (ω : Fin 2) :
    (⇑(softmax (fun e ↦ inner ℝ (ceRouterWeight e) (ceTokens ω) +
      Real.log (ceProbVec e))).weights : Fin 8 → ℝ) = ceProbVec := by
  have hlog : (fun e ↦ inner ℝ (ceRouterWeight e) (ceTokens ω) + Real.log (ceProbVec e)) =
      fun e ↦ Real.log (ceTargetSimplex.weights e) := by
    ext e
    have hinner : inner ℝ (ceRouterWeight e) (ceTokens ω) = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; fin_cases ω <;> simp [ceRouterWeight, ceTokens]
    rw [hinner, zero_add, ceTargetSimplex, weights_mkStdSimplex_apply]
  rw [hlog, softmax_log_eq ceTargetSimplex fun e ↦ by
    rw [ceTargetSimplex, weights_mkStdSimplex_apply]; exact ceProbVec_pos e]
  exact coe_weights_mkStdSimplex _ _ _

/-- Genuine-carrier counterexample showing that when `r(x)` is normalized from softmax-then-mask
weights `π̃(x) = postTopKWeights P K (softmax(s(x)))` via `normalizedGroupAssignment`, `r(X)` is a
valid probability distribution on `Δ^{M-1}` for every token, yet both unscaled bounds
`‖r̄‖₂² ≤ S_max E[‖π̃(X)‖₂²]` and `CV(r̄)² + 1 ≤ M S_max E[‖π̃(X)‖₂²]` fail strictly on an affine
softmax router over `ℝ²` (`M = 4`, `N = 8`, `S_max = 2`, `K_g = 1`). -/
theorem counterexample_unnormalized_postTopK_cv_bound :
    ∃ (P : ExpertGroupPartition 4 8) (K : Fin 4 → ℕ)
      (μ : Measure (Fin 2)) (_hprob : IsProbabilityMeasure μ)
      (tok : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (u : Fin 8 → EuclideanSpace ℝ (Fin 2)) (b : Fin 8 → ℝ),
      let s : EuclideanSpace ℝ (Fin 2) → Fin 8 → ℝ := fun x e ↦ inner ℝ (u e) x + b e
      let πTilde : EuclideanSpace ℝ (Fin 2) → Fin 8 → ℝ :=
        fun x ↦ postTopKWeights P K (⇑(softmax (s x)).weights)
      let r : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ := fun x ↦ normalizedGroupAssignment P (πTilde x)
      let rBar : Fin 4 → ℝ := meanGroupLoadVec μ tok r
      (P.maxGroupSize = 2 ∧ (∀ g : Fin 4, (P.groups g).card = 2) ∧ (∀ g : Fin 4, K g = 1)) ∧
        tok 0 ≠ tok 1 ∧
        (∀ ω : Fin 2, (∀ g : Fin 4, 0 ≤ r (tok ω) g) ∧ ∑ g : Fin 4, r (tok ω) g = 1) ∧
        ((∀ g : Fin 4, AEMeasurable (fun ω ↦ r (tok ω) g) μ) ∧
          (∀ e : Fin 8, AEMeasurable (fun ω ↦ πTilde (tok ω) e) μ) ∧
          Integrable (fun ω ↦
            ‖(WithLp.toLp 2 (πTilde (tok ω)) : EuclideanSpace ℝ (Fin 8))‖ ^ 2) μ) ∧
        (P.maxGroupSize : ℝ) *
            ∫ ω, ‖(WithLp.toLp 2 (πTilde (tok ω)) : EuclideanSpace ℝ (Fin 8))‖ ^ 2 ∂μ <
          ‖(WithLp.toLp 2 rBar : EuclideanSpace ℝ (Fin 4))‖ ^ 2 ∧
        (4 : ℝ) * (P.maxGroupSize : ℝ) *
            ∫ ω, ‖(WithLp.toLp 2 (πTilde (tok ω)) : EuclideanSpace ℝ (Fin 8))‖ ^ 2 ∂μ <
          loadCV rBar ^ 2 + 1 := by
  let μ : Measure (Fin 2) := (2⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
    exact ENNReal.inv_mul_cancel two_ne_zero (by norm_num)⟩
  refine ⟨cePartition, fun _ ↦ 1, μ, hprob, ceTokens, ceRouterWeight,
    fun e ↦ Real.log (ceProbVec e), ?_⟩
  dsimp only
  set πFn : EuclideanSpace ℝ (Fin 2) → Fin 8 → ℝ := fun x ↦ postTopKWeights cePartition
    (fun _ ↦ 1) (⇑(softmax (fun e ↦ inner ℝ (ceRouterWeight e) x + Real.log (ceProbVec e))).weights)
  set r₀ : Fin 4 → ℝ := normalizedGroupAssignment cePartition ceMaskVec
  have hπ_const (ω : Fin 2) : πFn (ceTokens ω) = ceMaskVec := by
    dsimp only [πFn]; rw [weights_softmax_ceTokens ω, ce_postTopKWeights_eq]
  have hr_const (ω : Fin 2) : normalizedGroupAssignment cePartition (πFn (ceTokens ω)) = r₀ := by
    rw [hπ_const ω]
  have hsum_π₀ : ∑ e : Fin 8, ceMaskVec e = 107 / 200 := by
    rw [Fin.sum_univ_eight]; norm_num [ceMaskVec]
  have hnorm_π₀ : ‖WithLp.toLp 2 ceMaskVec‖ ^ 2 = (8545 / 40000 : ℝ) := by
    rw [norm_toLp_sq, Fin.sum_univ_eight]; norm_num [ceMaskVec]
  have hr₀_eq : r₀ = ![92 / 107, 6 / 107, 6 / 107, 3 / 107] := by
    ext g
    have hpair : ∑ e ∈ cePartition.groups g, ceMaskVec e =
        ceMaskVec (ceEven g) + ceMaskVec (ceOdd g) :=
      Finset.sum_pair fun h ↦ by have hv := Fin.mk.inj h; omega
    rw [show r₀ g = (∑ e ∈ cePartition.groups g, ceMaskVec e) / ∑ e : Fin 8, ceMaskVec e from
      normalizedGroupAssignment_apply _ _ _, hpair, hsum_π₀]
    fin_cases g <;> norm_num [ceEven, ceOdd, ceMaskVec]
  have hr₀_sum : ∑ g : Fin 4, r₀ g = 1 := by rw [hr₀_eq, Fin.sum_univ_four]; norm_num
  have hr₀_norm : ‖WithLp.toLp 2 r₀‖ ^ 2 = (8545 / 11449 : ℝ) := by
    rw [hr₀_eq, norm_toLp_sq, Fin.sum_univ_four]; norm_num
  have hrBar_eq :
      meanGroupLoadVec μ ceTokens (fun x ↦ normalizedGroupAssignment cePartition (πFn x)) = r₀ := by
    ext g; rw [meanGroupLoadVec_apply]
    exact integral_eq_const (Filter.Eventually.of_forall fun ω ↦ by rw [hr_const ω])
  have hint_eq : ∫ ω, ‖WithLp.toLp 2 (πFn (ceTokens ω))‖ ^ 2 ∂μ = 8545 / 40000 :=
    integral_eq_const (Filter.Eventually.of_forall fun ω ↦ by rw [hπ_const ω, hnorm_π₀])
  refine ⟨⟨cePartition_maxGroupSize, cePartition_card, fun _ ↦ rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro htok; have h0 := congrArg (fun v ↦ v.ofLp 0) htok; norm_num [ceTokens] at h0
  · intro ω; rw [hr_const ω]; refine ⟨fun g ↦ ?_, hr₀_sum⟩; rw [hr₀_eq]; fin_cases g <;> norm_num
  · refine ⟨fun _ ↦ (measurable_of_finite _).aemeasurable,
      fun _ ↦ (measurable_of_finite _).aemeasurable, ?_⟩
    have hfn : (fun ω : Fin 2 ↦ ‖WithLp.toLp 2 (πFn (ceTokens ω))‖ ^ 2) =
        fun _ ↦ (8545 / 40000 : ℝ) := funext fun ω ↦ by rw [hπ_const ω, hnorm_π₀]
    rw [hfn]; exact integrable_const _
  · rw [cePartition_maxGroupSize, hint_eq, hrBar_eq, hr₀_norm]; norm_num
  · have hcv : loadCV r₀ ^ 2 + 1 = 4 * (8545 / 11449 : ℝ) := by
      have h1 := loadCV_sq_add_one_of_proportional_unit hr₀_sum (c := 1) zero_lt_one
        (L := r₀) (fun g ↦ (one_mul (r₀ g)).symm)
      rw [hr₀_norm] at h1; simpa using h1
    rw [cePartition_maxGroupSize, hint_eq, hrBar_eq, hcv]; norm_num

end Papers.arxiv_2605_08292
