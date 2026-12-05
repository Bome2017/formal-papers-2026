module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Del Grande, Christoph Brune,
   Marcello Carioni, "A Dual Certificate Approach to Sparsity in Infinite-Width Shallow Neural
   Networks", arXiv:2603.17785, https://arxiv.org/abs/2603.17785. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Papers.arxiv_2603_17785.MeasureOptimization

/-!
# Dual Problems, Optimality Conditions, and Minimal-Norm Dual Certificates

Formalizes the dual problems `D_0(y₀)` and `D_λ(y)`, Hilbert-projection characterization and
Lipschitz stability of the unique soft dual maximizer `p_{λ,ζ}`, strong primal-dual optimality
conditions (`oc_hard` and `oc_soft`), existence and uniqueness of the minimal-norm dual certificate
`p₀` (`def:min_norm_dc`), convergence `p_{λ,0} → p₀` as `λ → 0⁺`, and the support characterization
lemma (`lemma:support`) from Section 2.1 of *A Dual Certificate Approach to Sparsity in
Infinite-Width Shallow Neural Networks* (`arXiv:2603.17785`).

## Main declarations

- **Dual feasible set and problems**: `dualFeasibleSet`, `dualSoftObjective`,
  `IsDualSoftMaximizer`, `IsDualHardMaximizer`, `isDualSoftMaximizer_iff_eq_hilbertProjection`,
  `existsUnique_isDualSoftMaximizer`, `dualSoftMaximizer`, `norm_dualSoftMaximizer_sub_le`.
- **Strong duality and optimality conditions**: `IsHardDualCertificate`, `IsSoftDualCertificate`,
  `isSoftMinimizer_and_dual_iff_oc`, `isSoftDualCertificate_of_isSoftMinimizer`,
  `isHardMinimizer_and_dual_iff_oc`.
- **Minimal-norm dual certificate and support localization**: `IsMinimalNormDualSolution`,
  `existsUnique_isMinimalNormDualSolution`, `tendsto_dualSoftMaximizer_minimalNorm`,
  `radonSupport_subset_of_isHardDualCertificate`, `radonSupport_subset_of_isSoftDualCertificate`.

## Source correspondence

Source: `main.tex` (`arXiv:2603.17785`, Section 2.1).

- Dual problems `D_0(y₀)` and `D_λ(y)` — `IsDualHardMaximizer`, `IsDualSoftMaximizer`,
  `dualSoftMaximizer`.
- Optimality conditions `oc_hard` and `oc_soft` — `isHardMinimizer_and_dual_iff_oc`,
  `isSoftMinimizer_and_dual_iff_oc`.
- Definition `def:min_norm_dc` — `IsMinimalNormDualSolution`,
  `existsUnique_isMinimalNormDualSolution`, `tendsto_dualSoftMaximizer_minimalNorm`.
- Lemma `lemma:support` — `radonSupport_subset_of_isHardDualCertificate`,
  `radonSupport_subset_of_isSoftDualCertificate`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2603_17785

section DualFeasible

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Dual feasible set `{p ∈ Y | ‖K_* p‖_∞ ≤ 1}`. -/
def dualFeasibleSet (K_star : Y →ₗ[ℝ] C(K, ℝ)) : Set Y :=
  {p : Y | ‖K_star p‖ ≤ 1}

theorem dualFeasibleSet_def (K_star : Y →ₗ[ℝ] C(K, ℝ)) :
    dualFeasibleSet K_star = {p : Y | ‖K_star p‖ ≤ 1} := by
  rw [dualFeasibleSet]

@[simp]
theorem mem_dualFeasibleSet_iff {K_star : Y →ₗ[ℝ] C(K, ℝ)} {p : Y} :
    p ∈ dualFeasibleSet K_star ↔ ‖K_star p‖ ≤ 1 := by
  rw [dualFeasibleSet]; rfl

theorem zero_mem_dualFeasibleSet (K_star : Y →ₗ[ℝ] C(K, ℝ)) :
    (0 : Y) ∈ dualFeasibleSet K_star := by
  simp

theorem convex_dualFeasibleSet (K_star : Y →ₗ[ℝ] C(K, ℝ)) :
    Convex ℝ (dualFeasibleSet K_star) := by
  intro p hp q hq a b ha hb hab
  simp only [mem_dualFeasibleSet_iff] at hp hq ⊢
  rw [map_add, map_smul, map_smul]
  calc ‖a • K_star p + b • K_star q‖
    _ ≤ ‖a • K_star p‖ + ‖b • K_star q‖ := norm_add_le _ _
    _ = a * ‖K_star p‖ + b * ‖K_star q‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hp ha)
        (mul_le_mul_of_nonneg_left hq hb)
    _ = 1 := by linarith

/-- Dual objective `⟨y, p⟩ - (λ / 2) ‖p‖²` of problem `D_λ(y)`. -/
def dualSoftObjective (lam : ℝ) (y p : Y) : ℝ :=
  ⟪y, p⟫ - (lam / 2) * ‖p‖ ^ 2

theorem dualSoftObjective_def (lam : ℝ) (y p : Y) :
    dualSoftObjective lam y p = ⟪y, p⟫ - (lam / 2) * ‖p‖ ^ 2 := by
  rw [dualSoftObjective]

/-- `p` is a maximizer of the dual soft problem `D_λ(y)`. -/
def IsDualSoftMaximizer (K_star : Y →ₗ[ℝ] C(K, ℝ)) (lam : ℝ) (y p : Y) : Prop :=
  p ∈ dualFeasibleSet K_star ∧
    ∀ q ∈ dualFeasibleSet K_star, dualSoftObjective lam y q ≤ dualSoftObjective lam y p

theorem isDualSoftMaximizer_def (K_star : Y →ₗ[ℝ] C(K, ℝ)) (lam : ℝ) (y p : Y) :
    IsDualSoftMaximizer K_star lam y p =
      (p ∈ dualFeasibleSet K_star ∧
        ∀ q ∈ dualFeasibleSet K_star, dualSoftObjective lam y q ≤ dualSoftObjective lam y p) := by
  rw [IsDualSoftMaximizer]

/-- `p` is a maximizer of the dual hard problem `D_0(y₀)`. -/
def IsDualHardMaximizer (K_star : Y →ₗ[ℝ] C(K, ℝ)) (y₀ p : Y) : Prop :=
  p ∈ dualFeasibleSet K_star ∧ ∀ q ∈ dualFeasibleSet K_star, ⟪y₀, q⟫ ≤ ⟪y₀, p⟫

theorem isDualHardMaximizer_def (K_star : Y →ₗ[ℝ] C(K, ℝ)) (y₀ p : Y) :
    IsDualHardMaximizer K_star y₀ p =
      (p ∈ dualFeasibleSet K_star ∧ ∀ q ∈ dualFeasibleSet K_star, ⟪y₀, q⟫ ≤ ⟪y₀, p⟫) := by
  rw [IsDualHardMaximizer]

/-- `p₀` is the minimal-norm solution to the dual hard problem `D_0(y₀)` (Definition
`def:min_norm_dc`). -/
def IsMinimalNormDualSolution (K_star : Y →ₗ[ℝ] C(K, ℝ)) (y₀ p₀ : Y) : Prop :=
  IsDualHardMaximizer K_star y₀ p₀ ∧
    ∀ p, IsDualHardMaximizer K_star y₀ p → ‖p₀‖ ≤ ‖p‖

theorem isMinimalNormDualSolution_def (K_star : Y →ₗ[ℝ] C(K, ℝ)) (y₀ p₀ : Y) :
    IsMinimalNormDualSolution K_star y₀ p₀ =
      (IsDualHardMaximizer K_star y₀ p₀ ∧
        ∀ p, IsDualHardMaximizer K_star y₀ p → ‖p₀‖ ≤ ‖p‖) := by
  rw [IsMinimalNormDualSolution]

end DualFeasible

section DualCertDefs

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The dual feasible set `{p ∈ Y | ‖K_* p‖_∞ ≤ 1}` is closed in `Y` whenever `K_star` is the
pre-adjoint of `K_op`. -/
theorem isClosed_dualFeasibleSet {K_op : RadonSignedMeasure K →ₗ[ℝ] Y}
    {K_star : Y →ₗ[ℝ] C(K, ℝ)} (hAdj : IsPreAdjoint K_op K_star) :
    IsClosed (dualFeasibleSet K_star) := by
  have hEq : dualFeasibleSet K_star =
      ⋂ x : K, {p : Y | |⟪K_op (RadonSignedMeasure.dirac x), p⟫| ≤ 1} := by
    ext p
    simp only [mem_dualFeasibleSet_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [ContinuousMap.norm_le _ zero_le_one]
    refine forall_congr' fun x ↦ ?_
    rw [Real.norm_eq_abs, hAdj.apply_eq_inner_dirac p x]
  rw [hEq]
  refine isClosed_iInter fun x ↦ isClosed_le ?_ continuous_const
  exact continuous_abs.comp (continuous_const.inner continuous_id)

/-- `η = K_* p` is a dual certificate for `μ` with respect to the hard problem `P_0(y₀)`
(`oc_hard`). -/
def IsHardDualCertificate (K_op : RadonSignedMeasure K →ₗ[ℝ] Y) (K_star : Y →ₗ[ℝ] C(K, ℝ))
    (y₀ : Y) (μ : RadonSignedMeasure K) (p : Y) : Prop :=
  K_op μ = y₀ ∧ K_star p ∈ tvSubdiff μ

theorem isHardDualCertificate_def (K_op : RadonSignedMeasure K →ₗ[ℝ] Y)
    (K_star : Y →ₗ[ℝ] C(K, ℝ)) (y₀ : Y) (μ : RadonSignedMeasure K) (p : Y) :
    IsHardDualCertificate K_op K_star y₀ μ p = (K_op μ = y₀ ∧ K_star p ∈ tvSubdiff μ) := by
  rw [IsHardDualCertificate]

/-- `η = K_* p` is a dual certificate for `μ` with respect to the soft problem `P_λ(y)`
(`oc_soft`). -/
def IsSoftDualCertificate (K_op : RadonSignedMeasure K →ₗ[ℝ] Y) (K_star : Y →ₗ[ℝ] C(K, ℝ))
    (lam : ℝ) (y : Y) (μ : RadonSignedMeasure K) (p : Y) : Prop :=
  -p = lam⁻¹ • (K_op μ - y) ∧ K_star p ∈ tvSubdiff μ

theorem isSoftDualCertificate_def (K_op : RadonSignedMeasure K →ₗ[ℝ] Y)
    (K_star : Y →ₗ[ℝ] C(K, ℝ)) (lam : ℝ) (y : Y) (μ : RadonSignedMeasure K) (p : Y) :
    IsSoftDualCertificate K_op K_star lam y μ p =
      (-p = lam⁻¹ • (K_op μ - y) ∧ K_star p ∈ tvSubdiff μ) := by
  rw [IsSoftDualCertificate]

end DualCertDefs

section DualOptimality

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The dual soft problem `D_λ(y)` is equivalent to Hilbert projection of `(1 / λ) • y` onto the
closed convex set `dualFeasibleSet K_star`. -/
theorem isDualSoftMaximizer_iff_eq_hilbertProjection
    {K_op : RadonSignedMeasure K →ₗ[ℝ] Y} {K_star : Y →ₗ[ℝ] C(K, ℝ)}
    (hAdj : IsPreAdjoint K_op K_star) {lam : ℝ} (hlam : 0 < lam) (y p : Y) :
    IsDualSoftMaximizer K_star lam y p ↔
      p = GameTheory.hilbertProjection (dualFeasibleSet K_star)
        ⟨0, zero_mem_dualFeasibleSet K_star⟩
        (isClosed_dualFeasibleSet hAdj).isComplete
        (convex_dualFeasibleSet K_star) (lam⁻¹ • y) := by
  have hne : (dualFeasibleSet K_star).Nonempty := ⟨0, zero_mem_dualFeasibleSet K_star⟩
  have hcomp : IsComplete (dualFeasibleSet K_star) := (isClosed_dualFeasibleSet hAdj).isComplete
  have hconv : Convex ℝ (dualFeasibleSet K_star) := convex_dualFeasibleSet K_star
  have hsq : ∀ q : Y,
      dualSoftObjective lam y q =
        (1 / (2 * lam)) * ‖y‖ ^ 2 - (lam / 2) * ‖q - lam⁻¹ • y‖ ^ 2 := by
    intro q
    rw [dualSoftObjective_def, norm_sub_sq_real, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), inner_smul_right, real_inner_comm]
    field_simp [hlam.ne']
    ring
  rw [GameTheory.eq_hilbertProjection_iff hne hcomp hconv]
  constructor
  · rintro ⟨hp, hmax⟩
    refine ⟨hp, fun q hq ↦ ?_⟩
    have hline : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        0 ≤ (lam / 2) * (‖(p + t • (q - p)) - lam⁻¹ • y‖ ^ 2 - ‖p - lam⁻¹ • y‖ ^ 2) := by
      intro t ht
      have hmem : p + t • (q - p) ∈ dualFeasibleSet K_star := by
        have hEq : p + t • (q - p) = (1 - t) • p + t • q := by
          rw [smul_sub, sub_smul, one_smul]; abel
        rw [hEq]
        exact hconv hp hq (by linarith [ht.2]) ht.1.le (by ring)
      have h := hmax _ hmem
      rw [hsq, hsq] at h
      linarith
    have hexpand : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        2 * t * ⟪p - lam⁻¹ • y, q - p⟫ + t ^ 2 * ‖q - p‖ ^ 2 ≥ 0 := by
      intro t ht
      have h := hline t ht
      have hrew : (p + t • (q - p)) - lam⁻¹ • y = (p - lam⁻¹ • y) + t • (q - p) := by abel
      rw [hrew, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht.1.le, inner_smul_right] at h
      have hpos : 0 < lam / 2 := half_pos hlam
      have h1 : 0 ≤ 2 * (t * ⟪p - lam⁻¹ • y, q - p⟫) + (t * ‖q - p‖) ^ 2 := by nlinarith
      nlinarith
    have hnonneg : 0 ≤ ⟪p - lam⁻¹ • y, q - p⟫ := by
      by_contra hlt
      push Not at hlt
      set c := -⟪p - lam⁻¹ • y, q - p⟫
      have hc : 0 < c := by linarith
      set t := min (1 / 2) (c / (‖q - p‖ ^ 2 + 1))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hc (by positivity))
      have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have ht_le : t ≤ c / (‖q - p‖ ^ 2 + 1) := min_le_right _ _
      have h1 := hexpand t ⟨ht_pos, ht_lt⟩
      have h2 : t * (‖q - p‖ ^ 2 + 1) ≤ c := (le_div_iff₀ (by positivity)).mp ht_le
      nlinarith
    have hneg : ⟪lam⁻¹ • y - p, q - p⟫ = -⟪p - lam⁻¹ • y, q - p⟫ := by
      rw [← inner_neg_left, neg_sub]
    linarith
  · rintro ⟨hp, hvi⟩
    refine ⟨hp, fun q hq ↦ ?_⟩
    rw [hsq, hsq]
    have hnorm : ‖p - lam⁻¹ • y‖ ^ 2 ≤ ‖q - lam⁻¹ • y‖ ^ 2 := by
      have hrew : q - lam⁻¹ • y = (p - lam⁻¹ • y) + (q - p) := by abel
      rw [hrew, norm_add_sq_real]
      have h1 := hvi q hq
      have hneg : ⟪p - lam⁻¹ • y, q - p⟫ = -⟪lam⁻¹ • y - p, q - p⟫ := by
        rw [← inner_neg_left, neg_sub]
      nlinarith [sq_nonneg ‖q - p‖]
    nlinarith

/-- Existence and uniqueness of the maximizer `p_{λ,ζ}` of `D_λ(y)` for every `λ > 0`. -/
theorem existsUnique_isDualSoftMaximizer
    {K_op : RadonSignedMeasure K →ₗ[ℝ] Y} {K_star : Y →ₗ[ℝ] C(K, ℝ)}
    (hAdj : IsPreAdjoint K_op K_star) {lam : ℝ} (hlam : 0 < lam) (y : Y) :
    ∃! p : Y, IsDualSoftMaximizer K_star lam y p := by
  refine ⟨GameTheory.hilbertProjection (dualFeasibleSet K_star)
    ⟨0, zero_mem_dualFeasibleSet K_star⟩ (isClosed_dualFeasibleSet hAdj).isComplete
    (convex_dualFeasibleSet K_star) (lam⁻¹ • y), ?_, ?_⟩
  · exact (isDualSoftMaximizer_iff_eq_hilbertProjection hAdj hlam y _).mpr rfl
  · intro p hp
    exact (isDualSoftMaximizer_iff_eq_hilbertProjection hAdj hlam y p).mp hp

/-- The unique solution `p_{λ,ζ}` to `D_λ(y)`, given by Hilbert projection. -/
def dualSoftMaximizer {K_op : RadonSignedMeasure K →ₗ[ℝ] Y} {K_star : Y →ₗ[ℝ] C(K, ℝ)}
    (hAdj : IsPreAdjoint K_op K_star) (lam : ℝ) (y : Y) : Y :=
  GameTheory.hilbertProjection (dualFeasibleSet K_star)
    ⟨0, zero_mem_dualFeasibleSet K_star⟩
    (isClosed_dualFeasibleSet hAdj).isComplete
    (convex_dualFeasibleSet K_star) (lam⁻¹ • y)

theorem dualSoftMaximizer_spec {K_op : RadonSignedMeasure K →ₗ[ℝ] Y}
    {K_star : Y →ₗ[ℝ] C(K, ℝ)} (hAdj : IsPreAdjoint K_op K_star) {lam : ℝ} (hlam : 0 < lam)
    (y : Y) :
    IsDualSoftMaximizer K_star lam y (dualSoftMaximizer hAdj lam y) :=
  (isDualSoftMaximizer_iff_eq_hilbertProjection hAdj hlam y _).mpr rfl

theorem eq_dualSoftMaximizer {K_op : RadonSignedMeasure K →ₗ[ℝ] Y}
    {K_star : Y →ₗ[ℝ] C(K, ℝ)} (hAdj : IsPreAdjoint K_op K_star) {lam : ℝ} (hlam : 0 < lam)
    {y p : Y} (hp : IsDualSoftMaximizer K_star lam y p) :
    p = dualSoftMaximizer hAdj lam y :=
  (isDualSoftMaximizer_iff_eq_hilbertProjection hAdj hlam y p).mp hp

/-- Lipschitz stability of the dual soft maximizer with respect to the label perturbation `ζ`:
`‖p_{λ,y₁} - p_{λ,y₂}‖ ≤ ‖y₁ - y₂‖ / λ`. -/
theorem norm_dualSoftMaximizer_sub_le {K_op : RadonSignedMeasure K →ₗ[ℝ] Y}
    {K_star : Y →ₗ[ℝ] C(K, ℝ)} (hAdj : IsPreAdjoint K_op K_star) {lam : ℝ} (hlam : 0 < lam)
    (y₁ y₂ : Y) :
    ‖dualSoftMaximizer hAdj lam y₁ - dualSoftMaximizer hAdj lam y₂‖ ≤ ‖y₁ - y₂‖ / lam := by
  have hlip := GameTheory.lipschitzWith_one_hilbertProjection (dualFeasibleSet K_star)
    ⟨0, zero_mem_dualFeasibleSet K_star⟩ (isClosed_dualFeasibleSet hAdj).isComplete
    (convex_dualFeasibleSet K_star)
  have h := hlip.dist_le_mul (lam⁻¹ • y₁) (lam⁻¹ • y₂)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)] at h
  rw [div_eq_inv_mul]
  exact h

/-- **Strong duality and optimality conditions for `P_λ(y)` and `D_λ(y)` (`oc_soft`)**:
`(μ, p)` satisfies the primal-dual optimality conditions `oc_soft` if and only if `μ` minimizes
`P_λ(y)` and `p` maximizes `D_λ(y)`. -/
theorem isSoftMinimizer_and_dual_iff_oc {K_op : RadonSignedMeasure K →ₗ[ℝ] Y}
    {K_star : Y →ₗ[ℝ] C(K, ℝ)} (hAdj : IsPreAdjoint K_op K_star)
    {lam : ℝ} (hlam : 0 < lam) (y : Y) (μ : RadonSignedMeasure K) (p : Y) :
    (IsSoftMinimizer K_op lam y μ ∧ IsDualSoftMaximizer K_star lam y p) ↔
      IsSoftDualCertificate K_op K_star lam y μ p := by
  have hAdj' : ∀ (ν : RadonSignedMeasure K) (q : Y),
      ⟪K_op ν, q⟫ = ν.toContinuousMapDual (K_star q) := by
    rwa [isPreAdjoint_def] at hAdj
  have hweak : ∀ (ν : RadonSignedMeasure K) (q : Y), q ∈ dualFeasibleSet K_star →
      lam * dualSoftObjective lam y q ≤ softObjective K_op lam y ν := by
    intro ν q hq
    rw [softObjective_def, dualSoftObjective_def]
    have hinner : ⟪K_op ν, q⟫ ≤ ‖ν‖ := by
      rw [hAdj' ν q]
      calc ν.toContinuousMapDual (K_star q)
        _ ≤ ‖ν.toContinuousMapDual (K_star q)‖ := le_abs_self _
        _ ≤ ‖ν.toContinuousMapDual‖ * ‖K_star q‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖ν‖ * ‖K_star q‖ := by rw [LinearIsometry.norm_map]
        _ ≤ ‖ν‖ * 1 := mul_le_mul_of_nonneg_left (mem_dualFeasibleSet_iff.mp hq) (norm_nonneg ν)
        _ = ‖ν‖ := mul_one _
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖K_op ν - y + lam • q‖ ^ 2 := by positivity
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hlam.le, inner_smul_right,
      inner_sub_left] at hsq
    nlinarith
  constructor
  · rintro ⟨hμ, hp⟩
    rw [isSoftMinimizer_def] at hμ
    set p' : Y := -(lam⁻¹ • (K_op μ - y))
    have hp'_sub : K_star p' ∈ tvSubdiff μ := by
      have hdir : ∀ ν : RadonSignedMeasure K,
          ‖μ‖ + (ν - μ).toContinuousMapDual (K_star p') ≤ ‖ν‖ := by
        intro ν
        have hopt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
            softObjective K_op lam y μ ≤ softObjective K_op lam y (μ + t • (ν - μ)) :=
          fun t _ ↦ hμ _
        have hstep : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
            0 ≤ t * ⟪K_op μ - y, K_op (ν - μ)⟫ + (t ^ 2 / 2) * ‖K_op (ν - μ)‖ ^ 2 +
              lam * t * (‖ν‖ - ‖μ‖) := by
          intro t ht
          have h := hopt t ht
          rw [softObjective_def, softObjective_def, map_add, map_smul] at h
          have hconv_norm : ‖μ + t • (ν - μ)‖ ≤ (1 - t) * ‖μ‖ + t * ‖ν‖ := by
            have hEq : μ + t • (ν - μ) = (1 - t) • μ + t • ν := by
              rw [smul_sub, sub_smul, one_smul]; abel
            rw [hEq]
            calc ‖(1 - t) • μ + t • ν‖
              _ ≤ ‖(1 - t) • μ‖ + ‖t • ν‖ := norm_add_le _ _
              _ = (1 - t) * ‖μ‖ + t * ‖ν‖ := by
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
                    Real.norm_of_nonneg ht.1.le]
          have hrew : K_op μ + t • K_op (ν - μ) - y = (K_op μ - y) + t • K_op (ν - μ) := by abel
          rw [hrew, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht.1.le,
            inner_smul_right] at h
          nlinarith
        have hlim : 0 ≤ ⟪K_op μ - y, K_op (ν - μ)⟫ + lam * (‖ν‖ - ‖μ‖) := by
          by_contra hlt
          push Not at hlt
          set c := -(⟪K_op μ - y, K_op (ν - μ)⟫ + lam * (‖ν‖ - ‖μ‖))
          have hc : 0 < c := by linarith
          set t := min (1 / 2) (c / (‖K_op (ν - μ)‖ ^ 2 + 1))
          have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hc (by positivity))
          have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
          have ht_le : t ≤ c / (‖K_op (ν - μ)‖ ^ 2 + 1) := min_le_right _ _
          have h1 := hstep t ⟨ht_pos, ht_lt⟩
          have h2 : t * (‖K_op (ν - μ)‖ ^ 2 + 1) ≤ c := (le_div_iff₀ (by positivity)).mp ht_le
          nlinarith
        rw [← hAdj' (ν - μ) p']
        have hp'_inner : ⟪K_op (ν - μ), p'⟫ = -lam⁻¹ * ⟪K_op μ - y, K_op (ν - μ)⟫ := by
          simp only [p', inner_neg_right, inner_smul_right, real_inner_comm]
          ring
        rw [hp'_inner]
        have : -⟪K_op μ - y, K_op (ν - μ)⟫ ≤ lam * (‖ν‖ - ‖μ‖) := by linarith
        have hdiv := (div_le_iff₀' hlam).mpr this
        rw [div_eq_inv_mul] at hdiv
        linarith
      rw [tvSubdiff_eq_tauCeti_subdifferential μ, TauCeti.mem_subdifferential_coe_iff]
      exact hdir
    obtain ⟨hp'_norm, hp'_eq⟩ := mem_tvSubdiff_iff.mp hp'_sub
    have hp'_max : IsDualSoftMaximizer K_star lam y p' := by
      refine ⟨mem_dualFeasibleSet_iff.mpr hp'_norm, fun q hq ↦ ?_⟩
      have hle := hweak μ q hq
      have heq : softObjective K_op lam y μ = lam * dualSoftObjective lam y p' := by
        rw [softObjective_def, dualSoftObjective_def]
        have h1 : K_op μ - y = -(lam • p') := by
          simp [p', smul_smul, mul_inv_cancel₀ hlam.ne']
        have h2 : ⟪K_op μ, p'⟫ = ‖μ‖ := by rw [hAdj' μ p', hp'_eq]
        have h3 : ⟪y, p'⟫ = ‖μ‖ + lam * ‖p'‖ ^ 2 := by
          have : ⟪K_op μ - y, p'⟫ = -lam * ‖p'‖ ^ 2 := by
            rw [h1, inner_neg_left, inner_smul_left, real_inner_self_eq_norm_sq]
            simp
          rw [inner_sub_left, h2] at this
          linarith
        rw [h1, norm_neg, norm_smul, Real.norm_of_nonneg hlam.le, h3]
        ring
      have : lam * dualSoftObjective lam y q ≤ lam * dualSoftObjective lam y p' := by linarith
      exact le_of_mul_le_mul_left this hlam
    have hpeq : p = p' := by
      rw [eq_dualSoftMaximizer hAdj hlam hp, eq_dualSoftMaximizer hAdj hlam hp'_max]
    rw [hpeq]
    exact ⟨neg_neg _, hp'_sub⟩
  · rintro ⟨hres, hsub⟩
    obtain ⟨hsub_norm, hsub_eq⟩ := mem_tvSubdiff_iff.mp hsub
    have h1 : K_op μ - y = -(lam • p) := by
      have h := congrArg (fun v : Y ↦ lam • v) hres
      simp only [smul_neg, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul] at h
      exact h.symm
    have h2 : ⟪K_op μ, p⟫ = ‖μ‖ := by rw [hAdj' μ p, hsub_eq]
    have heq : softObjective K_op lam y μ = lam * dualSoftObjective lam y p := by
      rw [softObjective_def, dualSoftObjective_def]
      have h3 : ⟪y, p⟫ = ‖μ‖ + lam * ‖p‖ ^ 2 := by
        have : ⟪K_op μ - y, p⟫ = -lam * ‖p‖ ^ 2 := by
          rw [h1, inner_neg_left, inner_smul_left, real_inner_self_eq_norm_sq]
          simp
        rw [inner_sub_left, h2] at this
        linarith
      rw [h1, norm_neg, norm_smul, Real.norm_of_nonneg hlam.le, h3]
      ring
    rw [isSoftMinimizer_def, isDualSoftMaximizer_def]
    refine ⟨fun ν ↦ ?_, ⟨mem_dualFeasibleSet_iff.mpr hsub_norm, fun q hq ↦ ?_⟩⟩
    · rw [heq]; exact hweak ν p (mem_dualFeasibleSet_iff.mpr hsub_norm)
    · have : lam * dualSoftObjective lam y q ≤ lam * dualSoftObjective lam y p := by
        rw [← heq]; exact hweak μ q hq
      exact le_of_mul_le_mul_left this hlam

/-- Every minimizer `μ` of `P_λ(y)` satisfies the soft optimality conditions with the unique dual
solution `dualSoftMaximizer hAdj lam y`. -/
theorem isSoftDualCertificate_of_isSoftMinimizer {K_op : RadonSignedMeasure K →ₗ[ℝ] Y}
    {K_star : Y →ₗ[ℝ] C(K, ℝ)} (hAdj : IsPreAdjoint K_op K_star)
    {lam : ℝ} (hlam : 0 < lam) {y : Y} {μ : RadonSignedMeasure K}
    (hμ : IsSoftMinimizer K_op lam y μ) :
    IsSoftDualCertificate K_op K_star lam y μ (dualSoftMaximizer hAdj lam y) :=
  (isSoftMinimizer_and_dual_iff_oc hAdj hlam y μ _).mp ⟨hμ, dualSoftMaximizer_spec hAdj hlam y⟩

/-- **Strong duality and optimality conditions for `P_0(y₀)` and `D_0(y₀)` (`oc_hard`)**:
if `K_op` is weak*-to-strong continuous, then `(μ₀, p₀)` satisfies `oc_hard` if and only if `μ₀`
minimizes `P_0(y₀)` and `p₀` maximizes `D_0(y₀)`. -/
theorem isHardMinimizer_and_dual_iff_oc {K_op : RadonSignedMeasure K →ₗ[ℝ] Y}
    {K_star : Y →ₗ[ℝ] C(K, ℝ)} (hK : IsWeakStarToStrongContinuous K_op)
    (hAdj : IsPreAdjoint K_op K_star) (y₀ : Y) (μ₀ : RadonSignedMeasure K) (p₀ : Y) :
    (IsHardMinimizer K_op y₀ μ₀ ∧ IsDualHardMaximizer K_star y₀ p₀) ↔
      IsHardDualCertificate K_op K_star y₀ μ₀ p₀ := by
  have hAdj' : ∀ (ν : RadonSignedMeasure K) (q : Y),
      ⟪K_op ν, q⟫ = ν.toContinuousMapDual (K_star q) := by
    rwa [isPreAdjoint_def] at hAdj
  have hweak : ∀ (ν : RadonSignedMeasure K) (q : Y),
      K_op ν = y₀ → q ∈ dualFeasibleSet K_star → ⟪y₀, q⟫ ≤ ‖ν‖ := by
    intro ν q hKν hq
    rw [← hKν, hAdj' ν q]
    calc ν.toContinuousMapDual (K_star q)
      _ ≤ ‖ν.toContinuousMapDual (K_star q)‖ := le_abs_self _
      _ ≤ ‖ν.toContinuousMapDual‖ * ‖K_star q‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖ν‖ * ‖K_star q‖ := by rw [LinearIsometry.norm_map]
      _ ≤ ‖ν‖ * 1 := mul_le_mul_of_nonneg_left (mem_dualFeasibleSet_iff.mp hq) (norm_nonneg ν)
      _ = ‖ν‖ := mul_one _
  constructor
  · rintro ⟨hμ₀, hp₀⟩
    rw [isHardMinimizer_def] at hμ₀
    rw [isDualHardMaximizer_def] at hp₀
    rw [isHardDualCertificate_def, mem_tvSubdiff_iff]
    refine ⟨hμ₀.1, mem_dualFeasibleSet_iff.mp hp₀.1, ?_⟩
    apply le_antisymm
    · rw [← hAdj' μ₀ p₀, hμ₀.1]
      exact hweak μ₀ p₀ hμ₀.1 hp₀.1
    · rw [← hAdj' μ₀ p₀, hμ₀.1]
      let lam : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
      have hlam_pos : ∀ n, 0 < lam n := fun n ↦ by positivity
      have hex : ∀ n, ∃ μ_n, IsSoftMinimizer K_op (lam n) y₀ μ_n :=
        fun n ↦ exists_isSoftMinimizer hK (hlam_pos n) y₀
      choose μ_seq hμ_seq using hex
      have hlam_lim : Tendsto lam atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hhof := hofmann_subseq_converges hK ⟨μ₀, hμ₀.1⟩ (ζ := fun _ ↦ 0)
        hlam_pos (by simp) hlam_lim (by simp) (by simpa using hμ_seq)
      obtain ⟨μ_lim, φ, hφ_mono, hφ_lim⟩ := hhof.1
      have hlim_min : IsHardMinimizer K_op y₀ μ_lim := hhof.2 μ_lim φ hφ_mono hφ_lim
      rw [isHardMinimizer_def] at hlim_min
      have hnorm_eq : ‖μ₀‖ = ‖μ_lim‖ :=
        le_antisymm (hμ₀.2 μ_lim hlim_min.1) (hlim_min.2 μ₀ hμ₀.1)
      rw [hnorm_eq]
      refine norm_le_of_weakStarTendsto_of_eventually_le hφ_lim (Eventually.of_forall fun k ↦ ?_)
      dsimp only [Function.comp_apply]
      let p_k := dualSoftMaximizer hAdj (lam (φ k)) y₀
      have hoc_k := isSoftDualCertificate_of_isSoftMinimizer hAdj (hlam_pos (φ k)) (hμ_seq (φ k))
      rw [isSoftDualCertificate_def] at hoc_k
      obtain ⟨hpk_norm, hpk_eq⟩ := mem_tvSubdiff_iff.mp hoc_k.2
      have hdual_le : ‖μ_seq (φ k)‖ ≤ ⟪y₀, p_k⟫ := by
        have h1 : K_op (μ_seq (φ k)) - y₀ = -(lam (φ k) • p_k) := by
          have h := congrArg (fun v : Y ↦ lam (φ k) • v) hoc_k.1
          simp only [smul_neg, smul_smul, mul_inv_cancel₀ (hlam_pos (φ k)).ne', one_smul] at h
          exact h.symm
        have h2 : ⟪K_op (μ_seq (φ k)), p_k⟫ = ‖μ_seq (φ k)‖ := by
          rw [hAdj' _ p_k, hpk_eq]
        have h3 : ⟪K_op (μ_seq (φ k)) - y₀, p_k⟫ = -lam (φ k) * ‖p_k‖ ^ 2 := by
          rw [h1, inner_neg_left, inner_smul_left, real_inner_self_eq_norm_sq]
          simp
        rw [inner_sub_left, h2] at h3
        nlinarith [sq_nonneg ‖p_k‖, hlam_pos (φ k)]
      exact hdual_le.trans (hp₀.2 p_k (mem_dualFeasibleSet_iff.mpr hpk_norm))
  · intro hcert
    rw [isHardDualCertificate_def] at hcert
    obtain ⟨hKμ₀, hsub⟩ := hcert
    obtain ⟨hsub_norm, hsub_eq⟩ := mem_tvSubdiff_iff.mp hsub
    have heq : ⟪y₀, p₀⟫ = ‖μ₀‖ := by rw [← hKμ₀, hAdj' μ₀ p₀, hsub_eq]
    rw [isHardMinimizer_def, isDualHardMaximizer_def]
    refine ⟨⟨hKμ₀, fun ν hKν ↦ ?_⟩, ⟨mem_dualFeasibleSet_iff.mpr hsub_norm, fun q hq ↦ ?_⟩⟩
    · rw [← heq]; exact hweak ν p₀ hKν (mem_dualFeasibleSet_iff.mpr hsub_norm)
    · rw [heq]; exact hweak μ₀ q hKμ₀ hq

/-- Whenever `D_0(y₀)` admits a maximizer, it admits a unique minimal-norm maximizer (obtained as
the Hilbert projection of `0` onto the closed convex set of maximizers). -/
theorem existsUnique_isMinimalNormDualSolution {K_op : RadonSignedMeasure K →ₗ[ℝ] Y}
    {K_star : Y →ₗ[ℝ] C(K, ℝ)} (hAdj : IsPreAdjoint K_op K_star) {y₀ : Y}
    (hex : ∃ p, IsDualHardMaximizer K_star y₀ p) :
    ∃! p₀ : Y, IsMinimalNormDualSolution K_star y₀ p₀ := by
  let S := {p : Y | IsDualHardMaximizer K_star y₀ p}
  obtain ⟨p_init, hp_init⟩ := hex
  have hS_ne : S.Nonempty := ⟨p_init, hp_init⟩
  have hS_eq : S = dualFeasibleSet K_star ∩ {p : Y | ⟪y₀, p⟫ = ⟪y₀, p_init⟫} := by
    ext p
    simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, IsDualHardMaximizer]
    constructor
    · rintro ⟨hp, hmax⟩
      exact ⟨hp, le_antisymm (hp_init.2 p hp) (hmax p_init hp_init.1)⟩
    · rintro ⟨hp, heq⟩
      exact ⟨hp, fun q hq ↦ heq ▸ hp_init.2 q hq⟩
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact (isClosed_dualFeasibleSet hAdj).inter
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  have hS_conv : Convex ℝ S := by
    rw [hS_eq]
    refine (convex_dualFeasibleSet K_star).inter fun p hp q hq a b _ _ hab ↦ ?_
    simp only [Set.mem_ofPred_eq] at hp hq ⊢
    rw [inner_add_right, inner_smul_right, inner_smul_right, hp, hq, ← add_mul, hab, one_mul]
  let p₀ := GameTheory.hilbertProjection S hS_ne hS_closed.isComplete hS_conv 0
  refine ⟨p₀, ⟨GameTheory.hilbertProjection_mem S hS_ne hS_closed.isComplete hS_conv 0,
      fun p hp ↦ ?_⟩, fun p hp ↦ ?_⟩
  · have h := GameTheory.norm_sub_hilbertProjection_eq_iInf S hS_ne hS_closed.isComplete hS_conv 0
    have hle : ‖(0 : Y) - p₀‖ ≤ ‖(0 : Y) - p‖ := by
      rw [h]
      exact ciInf_le (f := fun w : S ↦ ‖(0 : Y) - w.1‖)
        ⟨0, fun _ ⟨w, hw⟩ ↦ hw ▸ norm_nonneg _⟩ ⟨p, hp⟩
    simpa using hle
  · rw [GameTheory.eq_hilbertProjection_iff hS_ne hS_closed.isComplete hS_conv]
    refine ⟨hp.1, fun q hq ↦ ?_⟩
    have hline : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖p‖ ^ 2 ≤ ‖p + t • (q - p)‖ ^ 2 := by
      intro t ht
      have hmem : p + t • (q - p) ∈ S := by
        have hEq : p + t • (q - p) = (1 - t) • p + t • q := by
          rw [smul_sub, sub_smul, one_smul]; abel
        rw [hEq]; exact hS_conv hp.1 hq (by linarith [ht.2]) ht.1.le (by ring)
      exact sq_le_sq' (by linarith [norm_nonneg p, norm_nonneg (p + t • (q - p))]) (hp.2 _ hmem)
    have hnonneg : 0 ≤ ⟪p, q - p⟫ := by
      by_contra hlt; push Not at hlt
      set c := -⟪p, q - p⟫
      have hc : 0 < c := by linarith
      set t := min (1 / 2) (c / (‖q - p‖ ^ 2 + 1))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hc (by positivity))
      have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have ht_le : t ≤ c / (‖q - p‖ ^ 2 + 1) := min_le_right _ _
      have h1 := hline t ⟨ht_pos, ht_lt⟩
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le, inner_smul_right] at h1
      have h2 : t * (‖q - p‖ ^ 2 + 1) ≤ c := (le_div_iff₀ (by positivity)).mp ht_le
      nlinarith
    rw [zero_sub, inner_neg_left]
    linarith

/-- Convergence of the noiseless dual soft maximizer `p_{λ,0}` to the minimal-norm dual solution
`p₀` as `λ → 0⁺` in any finite-dimensional Hilbert space `Y` (used for Proposition `prop:convdual`
and Lemma `le:local_support`). -/
theorem tendsto_dualSoftMaximizer_minimalNorm [FiniteDimensional ℝ Y]
    {K_op : RadonSignedMeasure K →ₗ[ℝ] Y} {K_star : Y →ₗ[ℝ] C(K, ℝ)}
    (hAdj : IsPreAdjoint K_op K_star) {y₀ p₀ : Y}
    (hp₀ : IsMinimalNormDualSolution K_star y₀ p₀) :
    Tendsto (fun lam ↦ dualSoftMaximizer hAdj lam y₀) (𝓝[>] 0) (𝓝 p₀) := by
  have hnorm_le : ∀ lam > 0, ‖dualSoftMaximizer hAdj lam y₀‖ ≤ ‖p₀‖ := by
    intro lam hlam
    have hmax := dualSoftMaximizer_spec hAdj hlam y₀
    have h1 := hmax.2 p₀ hp₀.1.1
    have h2 := hp₀.1.2 (dualSoftMaximizer hAdj lam y₀) hmax.1
    rw [dualSoftObjective_def, dualSoftObjective_def] at h1
    have hsq : ‖dualSoftMaximizer hAdj lam y₀‖ ^ 2 ≤ ‖p₀‖ ^ 2 := by nlinarith
    exact le_of_sq_le_sq hsq (norm_nonneg p₀)
  have hval_ge : ∀ lam > 0,
      ⟪y₀, p₀⟫ - (lam / 2) * ‖p₀‖ ^ 2 ≤ ⟪y₀, dualSoftMaximizer hAdj lam y₀⟫ := by
    intro lam hlam
    have h1 := (dualSoftMaximizer_spec hAdj hlam y₀).2 p₀ hp₀.1.1
    rw [dualSoftObjective_def, dualSoftObjective_def] at h1
    nlinarith [sq_nonneg ‖dualSoftMaximizer hAdj lam y₀‖]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ lam : ℝ, 0 < lam ∧ lam < 1 / ((n : ℝ) + 1) ∧
      ε ≤ dist (dualSoftMaximizer hAdj lam y₀) p₀ := by
    intro n
    obtain ⟨lam, hlam_pos, hlam_lt, hfar⟩ := hnot (1 / ((n : ℝ) + 1)) (by positivity)
    rw [Real.dist_eq, sub_zero, abs_of_pos hlam_pos] at hlam_lt
    exact ⟨lam, hlam_pos, hlam_lt, hfar⟩
  choose lam hlam_pos hlam_lt hfar using hex
  have hball : ∀ n, dualSoftMaximizer hAdj (lam n) y₀ ∈ Metric.closedBall (0 : Y) ‖p₀‖ := by
    intro n; rw [Metric.mem_closedBall, dist_zero_right]; exact hnorm_le (lam n) (hlam_pos n)
  obtain ⟨p_lim, hp_ball, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : Y) ‖p₀‖).isSeqCompact hball
  have hp_feas : p_lim ∈ dualFeasibleSet K_star :=
    (isClosed_dualFeasibleSet hAdj).mem_of_tendsto hφ_lim
      (Eventually.of_forall fun k ↦ (dualSoftMaximizer_spec hAdj (hlam_pos (φ k)) y₀).1)
  have hlam_zero : Tendsto (fun k ↦ lam (φ k)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ (hlam_pos (φ k)).le) (fun k ↦ (hlam_lt (φ k)).le) ?_
    have htop : Tendsto (fun k ↦ (φ k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
    exact tendsto_const_nhds.div_atTop (htop.atTop_add tendsto_const_nhds)
  have hinner_eq : ⟪y₀, p_lim⟫ = ⟪y₀, p₀⟫ := by
    apply le_antisymm (hp₀.1.2 p_lim hp_feas)
    have hlow : Tendsto (fun k ↦ ⟪y₀, p₀⟫ - (lam (φ k) / 2) * ‖p₀‖ ^ 2) atTop
        (𝓝 ⟪y₀, p₀⟫) := by
      simpa using tendsto_const_nhds.sub ((hlam_zero.div_const 2).mul_const (‖p₀‖ ^ 2))
    have hhi : Tendsto (fun k ↦ ⟪y₀, dualSoftMaximizer hAdj (lam (φ k)) y₀⟫) atTop
        (𝓝 ⟪y₀, p_lim⟫) :=
      (continuous_const.inner continuous_id).continuousAt.tendsto.comp hφ_lim
    exact le_of_tendsto_of_tendsto hlow hhi (Eventually.of_forall fun k ↦ hval_ge _ (hlam_pos _))
  have hp_max : IsDualHardMaximizer K_star y₀ p_lim :=
    ⟨hp_feas, fun q hq ↦ hinner_eq.symm ▸ hp₀.1.2 q hq⟩
  have hp_min : IsMinimalNormDualSolution K_star y₀ p_lim := by
    refine ⟨hp_max, fun q hq ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hp_ball
    exact hp_ball.trans (hp₀.2 q hq)
  obtain ⟨p_u, _, hu⟩ := existsUnique_isMinimalNormDualSolution hAdj ⟨p₀, hp₀.1⟩
  have heq : p_lim = p₀ := (hu p_lim hp_min).trans (hu p₀ hp₀).symm
  subst heq
  rw [Metric.tendsto_atTop] at hφ_lim
  obtain ⟨N, hN⟩ := hφ_lim ε hε
  have h1 := hN N le_rfl
  dsimp only [Function.comp_apply] at h1
  linarith [h1, hfar (φ N)]

/-- **Support characterization for hard-constrained minimizers** (Lemma `lemma:support`, part 1):
if `K_* p₀` is a dual certificate for `μ₀` with respect to `P_0(y₀)`, then `μ₀` is a solution to
`P_0(y₀)` and `Supp(μ₀) ⊆ {x ∈ K | |K_* p₀ x| = 1}`. -/
theorem radonSupport_subset_of_isHardDualCertificate
    {K_op : RadonSignedMeasure K →ₗ[ℝ] Y} {K_star : Y →ₗ[ℝ] C(K, ℝ)}
    (hK : IsWeakStarToStrongContinuous K_op) (hAdj : IsPreAdjoint K_op K_star)
    {y₀ : Y} {μ₀ : RadonSignedMeasure K} {p₀ : Y}
    (hcert : IsHardDualCertificate K_op K_star y₀ μ₀ p₀) :
    IsHardMinimizer K_op y₀ μ₀ ∧ radonSupport μ₀ ⊆ {x : K | |K_star p₀ x| = 1} :=
  ⟨((isHardMinimizer_and_dual_iff_oc hK hAdj y₀ μ₀ p₀).mpr hcert).1,
    radonSupport_subset_of_mem_tvSubdiff hcert.2⟩

/-- **Support characterization for TV-regularized minimizers** (Lemma `lemma:support`, part 2):
if `K_* p` is a dual certificate for `μ` with respect to `P_λ(y)`, then `μ` is a solution to
`P_λ(y)` and `Supp(μ) ⊆ {x ∈ K | |K_* p x| = 1}`. -/
theorem radonSupport_subset_of_isSoftDualCertificate
    {K_op : RadonSignedMeasure K →ₗ[ℝ] Y} {K_star : Y →ₗ[ℝ] C(K, ℝ)}
    (hAdj : IsPreAdjoint K_op K_star) {lam : ℝ} (hlam : 0 < lam)
    {y : Y} {μ : RadonSignedMeasure K} {p : Y}
    (hcert : IsSoftDualCertificate K_op K_star lam y μ p) :
    IsSoftMinimizer K_op lam y μ ∧ radonSupport μ ⊆ {x : K | |K_star p x| = 1} :=
  ⟨((isSoftMinimizer_and_dual_iff_oc hAdj hlam y μ p).mpr hcert).1,
    radonSupport_subset_of_mem_tvSubdiff hcert.2⟩

end DualOptimality

end Papers.arxiv_2603_17785
