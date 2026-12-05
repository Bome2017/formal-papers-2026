module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Linghu, Yangshuai Wang,
   "Residual-Christoffel Sampling for Random Feature Collocation of Linear PDEs",
   arXiv:2607.13382, https://arxiv.org/abs/2607.13382. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_13382/README.md.
-/

public import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
public import PaperLib.Analysis.OperatorIdeal.MultilinearHilbertSchmidt
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2607_13382.Formulation

import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pettis

/-!
# Finite-Feature Cospectrality and Residual-Kernel Operator

Formalizes the finite-feature synthesis operator, sample covariance operator, and Gram–covariance
cospectrality, together with the continuum residual kernel, Hilbert–Schmidt covariance expectation,
nuclear trace identity, and integral-operator identification from Section 4.2 of Linghu and Wang
(2026) under standard Lean axioms.

## Main declarations

- Finite-feature operator & cospectrality: `featureOp`, `sampleCovOpHS`, `sampleCovOp`,
  `l2FeatureGram`, `paddedEigenval0`, `featureOp_adjoint_comp_featureOp`,
  `featureOp_comp_featureOp_adjoint`, `l2FeatureGram_eq_residualGram`,
  `paddedEigenval0_l2FeatureGram_eq_singularValue_sampleCovOp`.
- Residual-kernel operator & trace: `residualKernel`, `residualKernelOp`, `residualCovOpHS`,
  `residualCovOp`, `featureNormSqSup`, `residualKernelOp_eq_residualCovOp`,
  `isPositive_residualCovOp`, `nuclearENorm_residualCovOp_lt_top`, `operatorTrace_residualCovOp`,
  `operatorTrace_residualCovOp_le`, `residualCovOp_apply_dirac_self`.

## Source correspondence

Section 4.2 (`\label{sec:effdim}`, lines 676–719) of Jiale Linghu and Yangshuai Wang,
"Residual-Christoffel Sampling for Random Feature Collocation of Linear PDEs",
arXiv:2607.13382 (2026-07-15, CC0 1.0), `body.tex`:
`\eqref{eq:residual-kernel-operator}` and the trace formula
`\mathrm{tr}(\mathcal{T}) = \mathbb{E}_\theta \|\zeta_\theta\|_H^2` (line 705).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_13382

open MeasureTheory Filter TauCeti
open scoped InnerProductSpace ENNReal NNReal Topology Matrix

/-! ### 1. Finite-Feature Operator, Sample Covariance, and Cospectrality -/

section FiniteFeatureCospectrality

variable {d M : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}

/-- Finite-feature synthesis operator `Φ_M : EuclideanSpace ℝ (Fin M) →L[ℝ] Lp ℝ 2 μ`
mapping `c` to `∑ m, c m • ζL2 m`. -/
noncomputable def featureOp (ζL2 : Fin M → Lp ℝ 2 μ) :
    EuclideanSpace ℝ (Fin M) →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ∑ m : Fin M, c m • ζL2 m
      map_add' := fun _ _ ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
    (∑ m : Fin M, ‖ζL2 m‖) fun c ↦ by
      calc ‖∑ m : Fin M, c m • ζL2 m‖ ≤ ∑ m : Fin M, ‖c m • ζL2 m‖ := norm_sum_le _ _
        _ = ∑ m : Fin M, ‖c m‖ * ‖ζL2 m‖ := Finset.sum_congr rfl fun _ _ ↦ norm_smul _ _
        _ ≤ ∑ m : Fin M, ‖c‖ * ‖ζL2 m‖ := Finset.sum_le_sum fun m _ ↦
            mul_le_mul_of_nonneg_right (PiLp.norm_apply_le c m) (norm_nonneg _)
        _ = (∑ m : Fin M, ‖ζL2 m‖) * ‖c‖ := by rw [← Finset.mul_sum, mul_comm]

@[simp, grind =]
theorem featureOp_apply (ζL2 : Fin M → Lp ℝ 2 μ) (c : EuclideanSpace ℝ (Fin M)) :
    featureOp ζL2 c = ∑ m : Fin M, c m • ζL2 m := by rfl

@[simp, grind =]
theorem featureOp_adjoint_apply (ζL2 : Fin M → Lp ℝ 2 μ) (u : Lp ℝ 2 μ) (m : Fin M) :
    (featureOp ζL2).adjoint u m = ⟪ζL2 m, u⟫_ℝ := by
  let em : EuclideanSpace ℝ (Fin M) := EuclideanSpace.single m 1
  have h1 : (featureOp ζL2).adjoint u m = ⟪em, (featureOp ζL2).adjoint u⟫_ℝ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single m (fun _ _ h ↦ by simp [em, h])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp [em]
  rw [h1, ContinuousLinearMap.adjoint_inner_right, featureOp_apply, Finset.sum_eq_single m
    (fun _ _ h ↦ by simp [em, h]) (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp [em]

/-- Sample covariance operator `S_M = ∑ m, ζL2 m ⊗ ζL2 m` in `HilbertSchmidtOp`. -/
noncomputable def sampleCovOpHS (ζL2 : Fin M → Lp ℝ 2 μ) :
    HilbertSchmidtOp ℝ (Lp ℝ 2 μ) (Lp ℝ 2 μ) :=
  ∑ m : Fin M, HilbertSchmidtOp.rankOne (𝕜 := ℝ) (ζL2 m) (ζL2 m)

theorem sampleCovOpHS_def (ζL2 : Fin M → Lp ℝ 2 μ) :
    sampleCovOpHS ζL2 = ∑ m : Fin M, HilbertSchmidtOp.rankOne (𝕜 := ℝ) (ζL2 m) (ζL2 m) := by rfl

/-- Sample covariance operator `S_M = ∑ m, (innerSL ℝ (ζL2 m)).smulRight (ζL2 m)`. -/
noncomputable def sampleCovOp (ζL2 : Fin M → Lp ℝ 2 μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  ∑ m : Fin M, (_root_.innerSL ℝ (ζL2 m)).smulRight (ζL2 m)

theorem sampleCovOp_def (ζL2 : Fin M → Lp ℝ 2 μ) :
    sampleCovOp ζL2 = ∑ m : Fin M, (_root_.innerSL ℝ (ζL2 m)).smulRight (ζL2 m) := by rfl

@[simp, grind =]
theorem sampleCovOp_apply (ζL2 : Fin M → Lp ℝ 2 μ) (u : Lp ℝ 2 μ) :
    sampleCovOp ζL2 u = ∑ m : Fin M, ⟪ζL2 m, u⟫_ℝ • ζL2 m := by simp [sampleCovOp_def]

@[simp, grind =]
theorem toContinuousLinearMap_sampleCovOpHS (ζL2 : Fin M → Lp ℝ 2 μ) :
    (sampleCovOpHS ζL2).toContinuousLinearMap = sampleCovOp ζL2 := by
  rw [sampleCovOpHS_def, sampleCovOp_def]
  induction (Finset.univ : Finset (Fin M)) using Finset.induction with
  | empty => simp
  | insert m s hm ih =>
    rw [Finset.sum_insert hm, Finset.sum_insert hm, OperatorGauge.Carrier.toContinuousLinearMap_add,
      HilbertSchmidtOp.toContinuousLinearMap_rankOne, ih]

/-- Feature-index Gram matrix `G_{m₁ m₂} = ⟪ζL2 m₁, ζL2 m₂⟫_ℝ` in `L²(μ)`. -/
noncomputable def l2FeatureGram (ζL2 : Fin M → Lp ℝ 2 μ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun m₁ m₂ ↦ ⟪ζL2 m₁, ζL2 m₂⟫_ℝ

theorem l2FeatureGram_def (ζL2 : Fin M → Lp ℝ 2 μ) :
    l2FeatureGram ζL2 = Matrix.of fun m₁ m₂ ↦ ⟪ζL2 m₁, ζL2 m₂⟫_ℝ := by rfl

@[simp, grind =]
theorem l2FeatureGram_apply (ζL2 : Fin M → Lp ℝ 2 μ) (m₁ m₂ : Fin M) :
    l2FeatureGram ζL2 m₁ m₂ = ⟪ζL2 m₁, ζL2 m₂⟫_ℝ := by rfl

/-- Identification of `l2FeatureGram` with `residualGram` for square-integrable features. -/
theorem l2FeatureGram_eq_residualGram {ζ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ : ∀ m : Fin M, MemLp (ζ m) 2 μ) :
    l2FeatureGram (fun m ↦ (hζ m).toLp (ζ m)) = residualGram (fun x m ↦ ζ m x) μ := by
  ext m₁ m₂; rw [l2FeatureGram_apply, residualGram_apply (ψ := fun x m ↦ ζ m x) (fun m ↦ hζ m),
    L2.inner_def ((hζ m₁).toLp (ζ m₁)) ((hζ m₂).toLp (ζ m₂))]
  refine integral_congr_ae ?_
  filter_upwards [(hζ m₁).coeFn_toLp, (hζ m₂).coeFn_toLp] with x h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply, conj_trivial, mul_comm]

/-- `l2FeatureGram ζL2` is symmetric. -/
theorem isSymm_l2FeatureGram (ζL2 : Fin M → Lp ℝ 2 μ) : (l2FeatureGram ζL2).IsSymm := by
  ext m₁ m₂; rw [Matrix.transpose_apply, l2FeatureGram_apply, l2FeatureGram_apply, real_inner_comm]

/-- `l2FeatureGram ζL2` is positive semidefinite. -/
theorem posSemidef_l2FeatureGram (ζL2 : Fin M → Lp ℝ 2 μ) : (l2FeatureGram ζL2).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_l2FeatureGram ζL2) fun c ↦ ?_
  rw [show star c ⬝ᵥ (l2FeatureGram ζL2) *ᵥ c = ‖∑ m : Fin M, c m • ζL2 m‖ ^ 2 from by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, conj_trivial,
      l2FeatureGram_apply, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact sq_nonneg _

/-- Operator factorization `Φ_M^* Φ_M = G` on `EuclideanSpace ℝ (Fin M)`. -/
theorem featureOp_adjoint_comp_featureOp (ζL2 : Fin M → Lp ℝ 2 μ) :
    (featureOp ζL2).adjoint ∘L featureOp ζL2 =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (l2FeatureGram ζL2) := by
  ext c m₁; rw [ContinuousLinearMap.comp_apply, featureOp_adjoint_apply, featureOp_apply,
    inner_sum, Matrix.toEuclideanCLM_apply_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_smul_right, l2FeatureGram_apply, mul_comm]

/-- Operator factorization `Φ_M Φ_M^* = S_M` on `Lp ℝ 2 μ`. -/
theorem featureOp_comp_featureOp_adjoint (ζL2 : Fin M → Lp ℝ 2 μ) :
    featureOp ζL2 ∘L (featureOp ζL2).adjoint = sampleCovOp ζL2 := by
  ext u : 1; rw [ContinuousLinearMap.comp_apply, featureOp_apply, sampleCovOp_apply]
  exact Finset.sum_congr rfl fun m _ ↦ by
    change ((featureOp ζL2).adjoint u m) • ζL2 m = ⟪ζL2 m, u⟫_ℝ • ζL2 m
    rw [featureOp_adjoint_apply]

/-- `sampleCovOp ζL2` is self-adjoint on `Lp ℝ 2 μ`. -/
theorem isSelfAdjoint_sampleCovOp (ζL2 : Fin M → Lp ℝ 2 μ) : IsSelfAdjoint (sampleCovOp ζL2) := by
  rw [← featureOp_comp_featureOp_adjoint]
  exact (ContinuousLinearMap.isPositive_self_comp_adjoint (featureOp ζL2)).isSelfAdjoint

/-- `sampleCovOp ζL2` is a positive operator on `Lp ℝ 2 μ`. -/
theorem isPositive_sampleCovOp (ζL2 : Fin M → Lp ℝ 2 μ) : (sampleCovOp ζL2).IsPositive := by
  rw [← featureOp_comp_featureOp_adjoint]
  exact ContinuousLinearMap.isPositive_self_comp_adjoint (featureOp ζL2)

/-- Zero-padded eigenvalue sequence of an `M × M` matrix, returning `eigenval0 hG ⟨j, hj⟩` when
`G.PosSemidef` and `j < M`, and `0` otherwise. -/
noncomputable def paddedEigenval0 (G : Matrix (Fin M) (Fin M) ℝ) (j : ℕ) : ℝ := by
  classical exact if h : G.PosSemidef ∧ j < M then eigenval0 h.1 ⟨j, h.2⟩ else 0

theorem paddedEigenval0_def (G : Matrix (Fin M) (Fin M) ℝ) (j : ℕ) :
    paddedEigenval0 G j = by
      classical exact if h : G.PosSemidef ∧ j < M then eigenval0 h.1 ⟨j, h.2⟩ else 0 := by rfl

@[simp, grind =]
theorem paddedEigenval0_of_lt {G : Matrix (Fin M) (Fin M) ℝ} (hG : G.PosSemidef) {j : ℕ}
    (hj : j < M) : paddedEigenval0 G j = eigenval0 hG ⟨j, hj⟩ := by
  classical simp [paddedEigenval0_def, hG, hj]

@[simp, grind =]
theorem paddedEigenval0_of_le (G : Matrix (Fin M) (Fin M) ℝ) {j : ℕ} (hj : M ≤ j) :
    paddedEigenval0 G j = 0 := by
  classical
  have hn : ¬(G.PosSemidef ∧ j < M) := fun h ↦ absurd h.2 (not_lt.mpr hj)
  simp [paddedEigenval0_def, hn]

/-- Every entry of `paddedEigenval0 G` is nonnegative. -/
theorem paddedEigenval0_nonneg (G : Matrix (Fin M) (Fin M) ℝ) (j : ℕ) :
    0 ≤ paddedEigenval0 G j := by
  classical
  by_cases h : G.PosSemidef ∧ j < M
  · rw [paddedEigenval0_of_lt h.1 h.2]; exact eigenval0_nonneg h.1 _
  · simp [paddedEigenval0_def, h]

/-- `paddedEigenval0 G` is antitone when `G.PosSemidef`. -/
theorem paddedEigenval0_antitone {G : Matrix (Fin M) (Fin M) ℝ} (hG : G.PosSemidef) :
    Antitone (paddedEigenval0 G) := fun i j hij ↦ by
  by_cases hj : j < M
  · rw [paddedEigenval0_of_lt hG (lt_of_le_of_lt hij hj), paddedEigenval0_of_lt hG hj]
    exact eigenval0_antitone hG hij
  · rw [paddedEigenval0_of_le G (not_lt.mp hj)]; exact paddedEigenval0_nonneg G i

private lemma orthonormal_sum_norm_sq {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] {w : ι → H} (hw : Orthonormal ℝ w) (a : ι → ℝ) :
    ‖∑ i : ι, a i • w i‖ ^ 2 = ∑ i : ι, a i ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]; simp_rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [Finset.sum_eq_single i (fun k _ hk ↦ by rw [orthonormal_iff_ite.mp hw i k]; simp [hk.symm])
    (fun hi ↦ False.elim (hi (Finset.mem_univ _))), orthonormal_iff_ite.mp hw i i]; simp; ring

/-- **Cospectrality of finite-feature Gram and sample covariance operator**: for every `j : ℕ`,
`paddedEigenval0 (l2FeatureGram ζL2) j` equals `((sampleCovOp ζL2).singularValue j : ℝ)`. -/
theorem paddedEigenval0_l2FeatureGram_eq_singularValue_sampleCovOp
    (ζL2 : Fin M → Lp ℝ 2 μ) (j : ℕ) :
    paddedEigenval0 (l2FeatureGram ζL2) j = ((sampleCovOp ζL2).singularValue j : ℝ) := by
  classical
  let G := l2FeatureGram ζL2; have hG := posSemidef_l2FeatureGram ζL2; let Φ := featureOp ζL2
  let v : Fin M → EuclideanSpace ℝ (Fin M) := fun k ↦ WithLp.toLp 2 (eigVec hG k)
  let lam := eigenval0 hG
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro k₁ k₂
    simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, v]
    have hdot := dotProduct_eigVec_eq_ite hG k₁ k₂; rw [dotProduct] at hdot; rw [← hdot]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hGv (k : Fin M) : Matrix.toEuclideanCLM (𝕜 := ℝ) G (v k) = lam k • v k := by
    apply WithLp.ofLp_injective 2
    simpa [v, lam, Matrix.toEuclideanCLM_apply] using mulVec_eigVec hG k
  have hΦ_inner (k₁ k₂ : Fin M) : ⟪Φ (v k₁), Φ (v k₂)⟫_ℝ = if k₁ = k₂ then lam k₁ else 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
      featureOp_adjoint_comp_featureOp, hGv, inner_smul_right, orthonormal_iff_ite.mp hv_orth k₁ k₂]
    by_cases h : k₁ = k₂ <;> simp [h]
  have hSM_Φv (k : Fin M) : sampleCovOp ζL2 (Φ (v k)) = lam k • Φ (v k) := by
    rw [← featureOp_comp_featureOp_adjoint, ContinuousLinearMap.comp_apply,
      show Φ.adjoint (Φ (v k)) = (Φ.adjoint ∘L Φ) (v k) from rfl,
      featureOp_adjoint_comp_featureOp, hGv, map_smul]
  let u : Fin M → Lp ℝ 2 μ := fun k ↦ (Real.sqrt (lam k))⁻¹ • Φ (v k)
  have hu_orth_pos {k₁ k₂ : Fin M} (hk₁ : 0 < lam k₁) :
      ⟪u k₁, u k₂⟫_ℝ = if k₁ = k₂ then 1 else 0 := by
    simp only [u, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hΦ_inner]
    by_cases h : k₁ = k₂
    · subst h; simp only [↓reduceIte]
      rw [← mul_assoc, ← mul_inv_rev, Real.mul_self_sqrt hk₁.le, inv_mul_cancel₀ hk₁.ne']
    · simp [h]
  refine le_antisymm ?_ ?_
  · by_cases hj : j < M
    · rw [paddedEigenval0_of_lt hG hj]
      by_cases hlamj : lam ⟨j, hj⟩ = 0
      · dsimp only [lam] at hlamj; rw [hlamj]; exact NNReal.coe_nonneg _
      · have hlamj_pos := lt_of_le_of_ne (eigenval0_nonneg hG ⟨j, hj⟩) (Ne.symm hlamj)
        let uS : Fin (j + 1) → Lp ℝ 2 μ := fun i ↦ u ⟨i.1, lt_of_lt_of_le i.isLt hj⟩
        have huS_orth : Orthonormal ℝ uS := by
          rw [orthonormal_iff_ite]; intro i₁ i₂
          rw [hu_orth_pos
            (lt_of_lt_of_le hlamj_pos (eigenval0_antitone hG (Nat.le_of_lt_succ i₁.isLt)))]
          by_cases h : i₁ = i₂
          · subst h; simp
          · simp [h, show (⟨i₁.1, lt_of_lt_of_le i₁.isLt hj⟩ : Fin M) ≠
              ⟨i₂.1, lt_of_lt_of_le i₂.isLt hj⟩ from fun heq ↦
                h (Fin.ext (congrArg (Fin.val : Fin M → ℕ) heq))]
        refine ContinuousLinearMap.le_singularValue_of_linearIndependent (sampleCovOp ζL2)
          huS_orth.linearIndependent fun x hx ↦ ?_
        rw [Submodule.mem_span_range_iff_exists_fun] at hx; obtain ⟨c, rfl⟩ := hx
        have hnorm_SM : ‖sampleCovOp ζL2 (∑ i : Fin (j + 1), c i • uS i)‖ ^ 2 =
            ∑ i : Fin (j + 1), (lam ⟨i.1, lt_of_lt_of_le i.isLt hj⟩ * c i) ^ 2 := by
          rw [map_sum, show ∑ i : Fin (j + 1), sampleCovOp ζL2 (c i • uS i) =
              ∑ i : Fin (j + 1), (lam ⟨i.1, lt_of_lt_of_le i.isLt hj⟩ * c i) • uS i from
            Finset.sum_congr rfl fun i _ ↦ by
              dsimp only [uS, u]; rw [map_smul, map_smul, hSM_Φv, smul_smul, smul_smul, smul_smul]
              congr 1; ring]
          exact orthonormal_sum_norm_sq huS_orth _
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [mul_pow, orthonormal_sum_norm_sq huS_orth, hnorm_SM, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_; rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (eigenval0_nonneg hG _)
          (eigenval0_antitone hG (show (⟨i.1, _⟩ : Fin M) ≤ ⟨j, hj⟩ from
            Nat.le_of_lt_succ i.isLt)) 2) (sq_nonneg _)
    · rw [paddedEigenval0_of_le G (not_lt.mp hj)]; exact NNReal.coe_nonneg _
  · by_cases hj : j < M
    · rw [paddedEigenval0_of_lt hG hj]
      let V : Submodule ℝ (Lp ℝ 2 μ) :=
        Submodule.span ℝ (Set.range fun k : {k : Fin M // (k : ℕ) < j} ↦ Φ (v k.1))
      have : Module.Finite ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
      have hV_rk : Module.rank ℝ V ≤ j := by
        rw [← Module.finrank_eq_rank]; exact_mod_cast (finrank_range_le_card _).trans
          (by rw [Fintype.card_subtype]; exact Fin.card_filter_val_lt.le.trans (min_le_right M j))
      refine (NNReal.coe_le_coe.mpr ((sampleCovOp ζL2).singularValue_le_nnnorm_comp_orthogonal
        hV_rk)).trans ?_
      rw [coe_nnNorm]
      refine ContinuousLinearMap.opNorm_le_bound _ (eigenval0_nonneg hG _) fun x ↦ ?_
      let Jpos := Finset.univ.filter fun k : Fin M ↦ 0 < lam k
      have huJ_orth : Orthonormal ℝ (fun k : Jpos ↦ u k.1) := by
        rw [orthonormal_iff_ite]; intro k₁ k₂
        rw [hu_orth_pos (Finset.mem_filter.mp k₁.2).2]
        by_cases h : k₁ = k₂
        · subst h; simp
        · simp [h, show k₁.1 ≠ k₂.1 from fun heq ↦ h (Subtype.ext heq)]
      have hSM_eq : sampleCovOp ζL2 (x : Lp ℝ 2 μ) =
          ∑ k : Fin M, ⟪Φ (v k), (x : Lp ℝ 2 μ)⟫_ℝ • Φ (v k) := by
        have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := (Submodule.eq_top_of_finrank_eq (by
          rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin,
            finrank_euclideanSpace_fin])).ge
        let hbasis := OrthonormalBasis.mk hv_orth hsp
        have hadj : Φ.adjoint (x : Lp ℝ 2 μ) = ∑ k : Fin M, ⟪v k, Φ.adjoint x⟫_ℝ • v k := by
          have hcoe : ∀ k, hbasis k = v k := fun k ↦ by simp [hbasis, OrthonormalBasis.coe_mk]
          simpa only [hcoe] using (hbasis.sum_repr' (Φ.adjoint (x : Lp ℝ 2 μ))).symm
        rw [← featureOp_comp_featureOp_adjoint, ContinuousLinearMap.comp_apply, hadj, map_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [map_smul, ContinuousLinearMap.adjoint_inner_right]
      have hΦ_eq_u : ∀ k : Fin M, ⟪Φ (v k), (x : Lp ℝ 2 μ)⟫_ℝ • Φ (v k) =
          if k ∈ Jpos then (lam k * ⟪u k, (x : Lp ℝ 2 μ)⟫_ℝ) • u k else 0 := fun k ↦ by
        by_cases hk : 0 < lam k
        · have hmem : k ∈ Jpos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
          simp only [hmem, ↓reduceIte]
          rw [show Φ (v k) = Real.sqrt (lam k) • u k from by
            simp only [u, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hk).ne', one_smul],
            inner_smul_left, RCLike.conj_to_real, smul_smul]
          congr 1; rw [mul_right_comm, Real.mul_self_sqrt hk.le]
        · have hnot : k ∉ Jpos := fun h ↦ hk (Finset.mem_filter.mp h).2
          have hΦ0 : Φ (v k) = 0 := by
            have hsq : ‖Φ (v k)‖ ^ 2 = lam k := by rw [← real_inner_self_eq_norm_sq, hΦ_inner]; simp
            rw [← norm_eq_zero, ← sq_eq_zero_iff, hsq]
            exact le_antisymm (not_lt.mp hk) (eigenval0_nonneg hG k)
          simp [hnot, hΦ0]
      have hSM_x : sampleCovOp ζL2 (x : Lp ℝ 2 μ) = ∑ k : Jpos,
          (if j ≤ (k.1 : ℕ) then lam k.1 * ⟪u k.1, (x : Lp ℝ 2 μ)⟫_ℝ else 0) • u k.1 := by
        rw [hSM_eq]; simp_rw [hΦ_eq_u, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.univ_inter, ← Finset.sum_coe_sort Jpos]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hjk : j ≤ (k.1 : ℕ)
        · simp [hjk]
        · simp only [hjk, ↓reduceIte, zero_smul]
          have hx0 := (Submodule.mem_orthogonal V (x : Lp ℝ 2 μ)).mp x.2 _
            (Submodule.subset_span ⟨⟨k.1, not_le.mp hjk⟩, rfl⟩)
          rw [show ⟪u k.1, (x : Lp ℝ 2 μ)⟫_ℝ = 0 from by
            simp only [u, inner_smul_left, RCLike.conj_to_real]; rw [hx0, mul_zero],
            mul_zero, zero_smul]
      have hsum_tail_le : ‖sampleCovOp ζL2 (x : Lp ℝ 2 μ)‖ ^ 2 ≤
          lam ⟨j, hj⟩ ^ 2 * ‖(x : Lp ℝ 2 μ)‖ ^ 2 := by
        rw [hSM_x, orthonormal_sum_norm_sq huJ_orth]
        calc ∑ k : Jpos, (if j ≤ (k.1 : ℕ) then lam k.1 * ⟪u k.1, (x : Lp ℝ 2 μ)⟫_ℝ else 0) ^ 2
            ≤ ∑ k : Jpos, lam ⟨j, hj⟩ ^ 2 * ⟪u k.1, (x : Lp ℝ 2 μ)⟫_ℝ ^ 2 :=
              Finset.sum_le_sum fun k _ ↦ by
                by_cases hjk : j ≤ (k.1 : ℕ)
                · simp only [hjk, ↓reduceIte, mul_pow]
                  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (eigenval0_nonneg hG _)
                    (eigenval0_antitone hG hjk) 2) (sq_nonneg _)
                · simp only [hjk, ↓reduceIte, zero_pow two_ne_zero]; positivity
          _ = lam ⟨j, hj⟩ ^ 2 * ∑ k : Jpos, ⟪u k.1, (x : Lp ℝ 2 μ)⟫_ℝ ^ 2 :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ lam ⟨j, hj⟩ ^ 2 * ‖(x : Lp ℝ 2 μ)‖ ^ 2 := mul_le_mul_of_nonneg_left
              (by simpa [Real.norm_eq_abs, sq_abs] using
                huJ_orth.sum_inner_products_le (x : Lp ℝ 2 μ)) (sq_nonneg _)
      exact le_of_sq_le_sq (by simpa [mul_pow] using hsum_tail_le)
        (mul_nonneg (eigenval0_nonneg hG _) (norm_nonneg _))
    · have hjM : M ≤ j := not_lt.mp hj; rw [paddedEigenval0_of_le G hjM]
      have hrank : ((sampleCovOp ζL2 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :
          Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ).rank ≤ j := by
        rw [← featureOp_comp_featureOp_adjoint]
        have hle : LinearMap.range (((Φ ∘L Φ.adjoint : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :
            Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ)) ≤
            LinearMap.range (Φ : EuclideanSpace ℝ (Fin M) →ₗ[ℝ] _) :=
          LinearMap.range_comp_le_range _ _
        refine (Submodule.rank_mono hle).trans ((rank_range_le _).trans ?_)
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast hjM
      rw [ContinuousLinearMap.singularValue_eq_zero_of_rank_le hrank, NNReal.coe_zero]

end FiniteFeatureCospectrality

/-! ### 2. Residual Kernel, Residual-Kernel Operator, and Trace Identity -/

section ResidualKernelOperator

variable {Θ : Type*} [MeasurableSpace Θ] {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}

/-- Residual kernel `k_L(x, x') = ∫ θ, ζ θ x * ζ θ x' ∂ρ`. -/
noncomputable def residualKernel (ζ : Θ → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : Measure Θ)
    (x x' : EuclideanSpace ℝ (Fin d)) : ℝ := ∫ θ, ζ θ x * ζ θ x' ∂ρ

theorem residualKernel_def (ζ : Θ → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : Measure Θ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    residualKernel ζ ρ x x' = ∫ θ, ζ θ x * ζ θ x' ∂ρ := by rfl

@[simp, grind =]
theorem residualKernel_apply (ζ : Θ → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : Measure Θ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    residualKernel ζ ρ x x' = ∫ θ, ζ θ x * ζ θ x' ∂ρ := by rfl

/-- Hilbert–Schmidt Bochner expectation `T_HS = ∫ θ, ζL2 θ ⊗ ζL2 θ ∂ρ`. -/
noncomputable def residualCovOpHS (ζL2 : Θ → Lp ℝ 2 μ) (ρ : Measure Θ) :
    HilbertSchmidtOp ℝ (Lp ℝ 2 μ) (Lp ℝ 2 μ) :=
  ∫ θ, HilbertSchmidtOp.rankOne (𝕜 := ℝ) (ζL2 θ) (ζL2 θ) ∂ρ

theorem residualCovOpHS_def (ζL2 : Θ → Lp ℝ 2 μ) (ρ : Measure Θ) :
    residualCovOpHS ζL2 ρ =
      ∫ θ, HilbertSchmidtOp.rankOne (𝕜 := ℝ) (ζL2 θ) (ζL2 θ) ∂ρ := by rfl

/-- Bounded covariance operator `T = (residualCovOpHS ζL2 ρ).toContinuousLinearMap`. -/
noncomputable def residualCovOp (ζL2 : Θ → Lp ℝ 2 μ) (ρ : Measure Θ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := (residualCovOpHS ζL2 ρ).toContinuousLinearMap

theorem residualCovOp_def (ζL2 : Θ → Lp ℝ 2 μ) (ρ : Measure Θ) :
    residualCovOp ζL2 ρ = (residualCovOpHS ζL2 ρ).toContinuousLinearMap := by rfl

/-- Residual-kernel integral operator `T_k : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ` associated with
`residualKernel ζ ρ`. -/
noncomputable def residualKernelOp (ζ : Θ → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : Measure Θ)
    [SFinite μ] (hk : MemLp (Function.uncurry (residualKernel ζ ρ)) 2 (μ.prod μ)) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  hilbertSchmidtIntegralCLM (hk.toLp (Function.uncurry (residualKernel ζ ρ)))

theorem residualKernelOp_def (ζ : Θ → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : Measure Θ) [SFinite μ]
    (hk : MemLp (Function.uncurry (residualKernel ζ ρ)) 2 (μ.prod μ)) : residualKernelOp ζ ρ hk =
      hilbertSchmidtIntegralCLM (hk.toLp (Function.uncurry (residualKernel ζ ρ))) := by rfl

/-- Uniform squared `L²(μ)` feature norm bound `R_ζ = sup_{θ ∈ supp(ρ)} ‖ζL2 θ‖²`. -/
noncomputable def featureNormSqSup [TopologicalSpace Θ] (ζL2 : Θ → Lp ℝ 2 μ) (ρ : Measure Θ) :
    ℝ := sSup ((fun θ ↦ ‖ζL2 θ‖ ^ 2) '' ρ.support)

theorem featureNormSqSup_def [TopologicalSpace Θ] (ζL2 : Θ → Lp ℝ 2 μ) (ρ : Measure Θ) :
    featureNormSqSup ζL2 ρ = sSup ((fun θ ↦ ‖ζL2 θ‖ ^ 2) '' ρ.support) := by rfl

/-- Pointwise bound `‖ζL2 θ‖ ^ 2 ≤ featureNormSqSup ζL2 ρ` on `ρ.support`. -/
theorem le_featureNormSqSup [TopologicalSpace Θ] {ζL2 : Θ → Lp ℝ 2 μ} {ρ : Measure Θ}
    (hbdd : BddAbove ((fun θ ↦ ‖ζL2 θ‖ ^ 2) '' ρ.support)) {θ : Θ} (hθ : θ ∈ ρ.support) :
    ‖ζL2 θ‖ ^ 2 ≤ featureNormSqSup ζL2 ρ := le_csSup hbdd ⟨θ, hθ, rfl⟩

/-- Least-upper-bound inequality `featureNormSqSup ζL2 ρ ≤ R` for nonzero `ρ`. -/
theorem featureNormSqSup_le [TopologicalSpace Θ] {ζL2 : Θ → Lp ℝ 2 μ} {ρ : Measure Θ}
    [SecondCountableTopology Θ] (hρ : ρ ≠ 0) {R : ℝ}
    (hR : ∀ θ ∈ ρ.support, ‖ζL2 θ‖ ^ 2 ≤ R) : featureNormSqSup ζL2 ρ ≤ R :=
  csSup_le ((Measure.nonempty_support hρ).image _) fun _ ⟨θ, hθ, h⟩ ↦ h ▸ hR θ hθ

/-- Nonnegativity `0 ≤ featureNormSqSup ζL2 ρ`. -/
theorem featureNormSqSup_nonneg [TopologicalSpace Θ] {ζL2 : Θ → Lp ℝ 2 μ} {ρ : Measure Θ} :
    0 ≤ featureNormSqSup ζL2 ρ := by
  by_cases hne : ((fun θ ↦ ‖ζL2 θ‖ ^ 2) '' ρ.support).Nonempty
  · by_cases hbdd : BddAbove ((fun θ ↦ ‖ζL2 θ‖ ^ 2) '' ρ.support)
    · obtain ⟨_, θ, _, rfl⟩ := hne; exact (sq_nonneg _).trans (le_csSup hbdd ⟨θ, ‹_›, rfl⟩)
    · rw [featureNormSqSup_def, Real.sSup_of_not_bddAbove hbdd]
  · rw [featureNormSqSup_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- Integrability of `θ ↦ ‖f θ‖ ^ 2` under an a.e. bound on a finite measure space. -/
theorem integrable_norm_sq_of_ae_le {H : Type*} [NormedAddCommGroup H]
    {f : Θ → H} {ρ : Measure Θ} [IsFiniteMeasure ρ] (hf_meas : AEStronglyMeasurable f ρ)
    {R : ℝ} (hR : ∀ᵐ θ ∂ρ, ‖f θ‖ ^ 2 ≤ R) : Integrable (fun θ ↦ ‖f θ‖ ^ 2) ρ :=
  (integrable_const (max R 0)).mono' (hf_meas.norm.pow 2)
    (hR.mono fun _ hθ ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hθ.trans (le_max_left _ _)))

/-- Joint `ρ.prod μ`-measurability of `Function.uncurry ζ` implies `ρ`-strong measurability of
`θ ↦ (hζ θ).toLp (ζ θ)` in `Lp ℝ 2 μ`. -/
theorem aestronglyMeasurable_toLp_of_aestronglyMeasurable_uncurry [SFinite μ] {ρ : Measure Θ}
    {ζ : Θ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_meas : AEStronglyMeasurable (Function.uncurry ζ) (ρ.prod μ))
    (hζ : ∀ θ, MemLp (ζ θ) 2 μ) : AEStronglyMeasurable (fun θ ↦ (hζ θ).toLp (ζ θ)) ρ := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  refine (TauCeti.aestronglyMeasurable_iff_forall_inner (𝕜 := ℝ)).2 fun v ↦ ?_
  rw [show (fun θ ↦ ⟪v, (hζ θ).toLp (ζ θ)⟫_ℝ) = fun θ ↦ ∫ x, v x * ζ θ x ∂μ from funext fun θ ↦
    by rw [L2.inner_toLp]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      simp [RCLike.inner_apply, mul_comm])]
  exact ((Lp.aestronglyMeasurable v).comp_snd.mul hζ_meas).integral_prod_right'

/-- Bochner integrability of `θ ↦ rankOne (ζL2 θ) (ζL2 θ)` in `HilbertSchmidtOp`. -/
theorem integrable_rankOne_residual {ζL2 : Θ → Lp ℝ 2 μ} {ρ : Measure Θ}
    (hζ_meas : AEStronglyMeasurable ζL2 ρ) (hζ_int : Integrable (fun θ ↦ ‖ζL2 θ‖ ^ 2) ρ) :
    Integrable (fun θ ↦ HilbertSchmidtOp.rankOne (𝕜 := ℝ) (ζL2 θ) (ζL2 θ)) ρ :=
  hζ_int.mono' ((HilbertSchmidtOp.continuous_rankOne.comp
    (continuous_id.prodMk continuous_id)).comp_aestronglyMeasurable hζ_meas)
    (ae_of_all _ fun θ ↦ by simp [HilbertSchmidtOp.norm_rankOne, sq])

private lemma integrable_toContinuousLinearMap_rankOne {ζL2 : Θ → Lp ℝ 2 μ} {ρ : Measure Θ}
    (hint : Integrable (fun θ ↦ HilbertSchmidtOp.rankOne (𝕜 := ℝ) (ζL2 θ) (ζL2 θ)) ρ) :
    Integrable
      (fun θ ↦ (HilbertSchmidtOp.rankOne (𝕜 := ℝ) (ζL2 θ) (ζL2 θ)).toContinuousLinearMap) ρ := by
  simpa only [OperatorGauge.Carrier.toContinuousLinearMapL_apply] using
    (OperatorGauge.Carrier.toContinuousLinearMapL ((OperatorIdealFamily.hilbertSchmidt
      ℝ).operatorGauge (Lp ℝ 2 μ) (Lp ℝ 2 μ))).integrable_comp hint

private lemma residualCovOp_eq_integral {ζL2 : Θ → Lp ℝ 2 μ} {ρ : Measure Θ}
    (hint : Integrable (fun θ ↦ HilbertSchmidtOp.rankOne (𝕜 := ℝ) (ζL2 θ) (ζL2 θ)) ρ) :
    residualCovOp ζL2 ρ =
      ∫ θ, (HilbertSchmidtOp.rankOne (𝕜 := ℝ) (ζL2 θ) (ζL2 θ)).toContinuousLinearMap ∂ρ := by
  have h := ((OperatorGauge.Carrier.toContinuousLinearMapL ((OperatorIdealFamily.hilbertSchmidt
    ℝ).operatorGauge (Lp ℝ 2 μ) (Lp ℝ 2 μ))).integral_comp_comm hint).symm
  simp only [OperatorGauge.Carrier.toContinuousLinearMapL_apply] at h
  rw [residualCovOp_def, residualCovOpHS_def]; exact h

/-- Evaluation of `residualCovOp ζL2 (Measure.dirac θ₀)` at `ζL2 θ₀`. -/
theorem residualCovOp_apply_dirac_self [MeasurableSingletonClass Θ]
    (ζL2 : Θ → Lp ℝ 2 μ) (θ₀ : Θ) :
    residualCovOp ζL2 (Measure.dirac θ₀) (ζL2 θ₀) = ‖ζL2 θ₀‖ ^ 2 • ζL2 θ₀ := by
  have hmeas : AEStronglyMeasurable ζL2 (Measure.dirac θ₀) := aestronglyMeasurable_dirac
  have hint_sq : Integrable (fun θ ↦ ‖ζL2 θ‖ ^ 2) (Measure.dirac θ₀) := integrable_dirac (by simp)
  have hint := integrable_rankOne_residual hmeas hint_sq
  rw [residualCovOp_eq_integral hint,
    ContinuousLinearMap.integral_apply (integrable_toContinuousLinearMap_rankOne hint) _,
    integral_dirac, HilbertSchmidtOp.toContinuousLinearMap_rankOne,
    ContinuousLinearMap.smulRight_apply, _root_.innerSL_apply_apply, real_inner_self_eq_norm_sq]

private lemma inner_residualCovOp {ζL2 : Θ → Lp ℝ 2 μ} {ρ : Measure Θ}
    (hζ_meas : AEStronglyMeasurable ζL2 ρ) (hζ_int : Integrable (fun θ ↦ ‖ζL2 θ‖ ^ 2) ρ)
    (u v : Lp ℝ 2 μ) : ⟪u, residualCovOp ζL2 ρ v⟫_ℝ = ∫ θ, ⟪u, ζL2 θ⟫_ℝ * ⟪ζL2 θ, v⟫_ℝ ∂ρ := by
  have hint := integrable_rankOne_residual hζ_meas hζ_int
  have hint_op := integrable_toContinuousLinearMap_rankOne hint
  rw [residualCovOp_eq_integral hint, ContinuousLinearMap.integral_apply hint_op v,
    ← integral_inner (hint_op.apply_continuousLinearMap v) u]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    simp [inner_smul_right, real_inner_comm (ζL2 _) u, mul_comm])

/-- `residualCovOp ζL2 ρ` is self-adjoint on `Lp ℝ 2 μ`. -/
theorem isSelfAdjoint_residualCovOp {ζL2 : Θ → Lp ℝ 2 μ} {ρ : Measure Θ}
    (hζ_meas : AEStronglyMeasurable ζL2 ρ) (hζ_int : Integrable (fun θ ↦ ‖ζL2 θ‖ ^ 2) ρ) :
    IsSelfAdjoint (residualCovOp ζL2 ρ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
  change ⟪(residualCovOp ζL2 ρ) u, v⟫_ℝ = ⟪u, (residualCovOp ζL2 ρ) v⟫_ℝ
  have hL : ⟪(residualCovOp ζL2 ρ) u, v⟫_ℝ = ⟪v, (residualCovOp ζL2 ρ) u⟫_ℝ := real_inner_comm _ _
  rw [hL, inner_residualCovOp hζ_meas hζ_int v u, inner_residualCovOp hζ_meas hζ_int u v]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only; rw [mul_comm]; congr 1 <;> exact real_inner_comm _ _)

/-- `residualCovOp ζL2 ρ` is a positive operator on `Lp ℝ 2 μ`. -/
theorem isPositive_residualCovOp {ζL2 : Θ → Lp ℝ 2 μ} {ρ : Measure Θ}
    (hζ_meas : AEStronglyMeasurable ζL2 ρ) (hζ_int : Integrable (fun θ ↦ ‖ζL2 θ‖ ^ 2) ρ) :
    (residualCovOp ζL2 ρ).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨isSelfAdjoint_residualCovOp hζ_meas hζ_int, fun u ↦ ?_⟩
  change 0 ≤ ⟪residualCovOp ζL2 ρ u, u⟫_ℝ
  rw [real_inner_comm, inner_residualCovOp hζ_meas hζ_int u u]
  exact integral_nonneg fun θ ↦ by rw [real_inner_comm u (ζL2 θ)]; exact mul_self_nonneg _

/-- Trace-class membership and exact operator trace formula
`(residualCovOp ζL2 ρ).operatorTrace = ∫ θ, ‖ζL2 θ‖ ^ 2 ∂ρ`. -/
theorem nuclearENorm_lt_top_and_operatorTrace_residualCovOp [SFinite μ]
    {ζL2 : Θ → Lp ℝ 2 μ} {ρ : Measure Θ}
    (hζ_meas : AEStronglyMeasurable ζL2 ρ) (hζ_int : Integrable (fun θ ↦ ‖ζL2 θ‖ ^ 2) ρ) :
    (residualCovOp ζL2 ρ).nuclearENorm < ⊤ ∧
      (residualCovOp ζL2 ρ).operatorTrace = ∫ θ, ‖ζL2 θ‖ ^ 2 ∂ρ := by
  set T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := residualCovOp ζL2 ρ
  have hT_pos := isPositive_residualCovOp hζ_meas hζ_int
  have hT_comp : IsCompactOperator T := by
    obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 μ)
    exact ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top
      ((ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b).1
        (HilbertSchmidtOp.isHilbertSchmidt_toContinuousLinearMap (residualCovOpHS ζL2 ρ)))
  obtain ⟨s, e, nu, he_coe, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hT_comp hT_pos.isSymmetric
  have hTe (i : s) : T (e i) = nu i • e i := by rw [he_coe]; exact (hev i).apply_eq_smul
  have hnu_nn (i : s) : 0 ≤ nu i := by
    have hpos := hT_pos.inner_nonneg_right (e i)
    rwa [hTe, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow, mul_one]
      at hpos
  have hnu_eq (i : s) : nu i = ∫ θ, ⟪ζL2 θ, e i⟫_ℝ ^ 2 ∂ρ := by
    have hdiag : nu i = ⟪e i, T (e i)⟫_ℝ := by
      rw [hTe, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow, mul_one]
    rw [hdiag, show T = residualCovOp ζL2 ρ from rfl,
      inner_residualCovOp hζ_meas hζ_int (e i) (e i)]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      dsimp only; rw [real_inner_comm (e i) (ζL2 _), sq])
  have hint_comp (i : s) : Integrable (fun θ ↦ ⟪ζL2 θ, e i⟫_ℝ ^ 2) ρ := by
    refine hζ_int.mono' (((_root_.innerSLFlip ℝ (e i)).continuous.comp_aestronglyMeasurable
      hζ_meas).pow 2) (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc ⟪ζL2 θ, e i⟫_ℝ ^ 2 ≤ (‖ζL2 θ‖ * ‖e i‖) ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
            (abs_real_inner_le_norm (ζL2 θ) (e i)) 2
      _ = ‖ζL2 θ‖ ^ 2 := by rw [e.orthonormal.1 i, mul_one]
  have hnu_sum : Summable nu := summable_of_sum_le hnu_nn fun g ↦ by
    simp_rw [hnu_eq]; rw [← integral_finsetSum g fun i _ ↦ hint_comp i]
    exact integral_mono (integrable_finsetSum g fun i _ ↦ hint_comp i) hζ_int fun θ ↦ by
      simpa [real_inner_comm (e _), sq] using e.orthonormal.sum_inner_products_le (ζL2 θ) (s := g)
  have horth : Pairwise fun i j ↦ ⟪T (e i), T (e j)⟫_ℝ = 0 := fun i j hij ↦ by
    dsimp only; rw [hTe i, hTe j, inner_smul_left, inner_smul_right,
      e.orthonormal.inner_eq_zero hij, mul_zero, mul_zero]
  have hnorm_eq (i : s) : ‖T (e i)‖ = nu i := by
    rw [hTe i, norm_smul, Real.norm_eq_abs, e.orthonormal.1 i, mul_one, abs_of_nonneg (hnu_nn i)]
  have hsing_sum : Summable fun n : ℕ ↦ (T.singularValue n : ℝ) := by
    rw [show (fun n : ℕ ↦ (T.singularValue n : ℝ)) = TauCeti.decreasingRearrangement nu from
      funext fun n ↦ by
        simpa only [hnorm_eq] using e.singularValue_eq_decreasingRearrangement horth n]
    exact (TauCeti.summable_decreasingRearrangement_iff hnu_nn
      (by simpa only [hnorm_eq] using e.orthonormal.tendsto_norm_apply_cofinite hT_comp)).2 hnu_sum
  have hT_fin : T.nuclearENorm < ⊤ :=
    lt_top_iff_ne_top.2 ((T.nuclearENorm_ne_top_iff_summable).2 (NNReal.summable_coe.1 hsing_sum))
  have htrace_eq_tsum : T.operatorTrace = ∑' i : s, nu i := by
    have hT_mem : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        (Lp ℝ 2 μ) (Lp ℝ 2 μ)).finiteSubmodule := by
      rwa [TauCeti.OperatorGauge.mem_finiteSubmodule,
        TauCeti.OperatorIdealFamily.operatorGauge_apply,
        TauCeti.OperatorIdealFamily.gauge_traceClass]
    rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hT_mem e]
    exact tsum_congr fun i ↦ by
      rw [hTe i, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow, mul_one]
  have : Countable s := by
    let _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
    have hdisj : Set.PairwiseDisjoint (Set.univ : Set s) fun i ↦ Metric.ball (e i) (1 / 2) := by
      intro i _ j _ hij; refine Metric.ball_disjoint_ball ?_
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, e.orthonormal.1 i,
        e.orthonormal.1 j, e.orthonormal.2 hij]
      have h1 : (1 : ℝ) < √2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      linarith [show (1 : ℝ) * 1 - 2 * 0 + 1 * 1 = 2 by norm_num]
    exact Set.countable_univ_iff.1 (hdisj.countable_of_isOpen (fun _ _ ↦ Metric.isOpen_ball)
      fun i _ ↦ ⟨e i, Metric.mem_ball_self (by norm_num)⟩)
  have hparseval (θ : Θ) :
      (∑' i : s, ENNReal.ofReal (⟪ζL2 θ, e i⟫_ℝ ^ 2)) = ENNReal.ofReal (‖ζL2 θ‖ ^ 2) := by
    have hhas := e.hasSum_norm_sq_inner (ζL2 θ)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
      (by simpa [Real.norm_eq_abs, sq_abs, real_inner_comm] using hhas.summable)]
    congr 1; simpa [Real.norm_eq_abs, sq_abs, real_inner_comm] using hhas.tsum_eq
  have henn_eq : ENNReal.ofReal (∑' i : s, nu i) = ENNReal.ofReal (∫ θ, ‖ζL2 θ‖ ^ 2 ∂ρ) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hnu_nn hnu_sum]
    calc ∑' i : s, ENNReal.ofReal (nu i)
        = ∑' i : s, ∫⁻ θ, ENNReal.ofReal (⟪ζL2 θ, e i⟫_ℝ ^ 2) ∂ρ := tsum_congr fun i ↦ by
          rw [hnu_eq i]; exact ofReal_integral_eq_lintegral_ofReal (hint_comp i)
            (ae_of_all _ fun _ ↦ sq_nonneg _)
      _ = ∫⁻ θ, ∑' i : s, ENNReal.ofReal (⟪ζL2 θ, e i⟫_ℝ ^ 2) ∂ρ := (lintegral_tsum fun i ↦
            (hint_comp i).aestronglyMeasurable.aemeasurable.ennreal_ofReal).symm
      _ = ∫⁻ θ, ENNReal.ofReal (‖ζL2 θ‖ ^ 2) ∂ρ := lintegral_congr_ae (ae_of_all _ hparseval)
      _ = ENNReal.ofReal (∫ θ, ‖ζL2 θ‖ ^ 2 ∂ρ) :=
          (ofReal_integral_eq_lintegral_ofReal hζ_int (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
  exact ⟨hT_fin, htrace_eq_tsum.trans ((ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnu_nn)
    (integral_nonneg fun _ ↦ sq_nonneg _)).mp henn_eq)⟩

/-- `residualCovOp ζL2 ρ` is nuclear (trace-class). -/
theorem nuclearENorm_residualCovOp_lt_top [SFinite μ]
    {ζL2 : Θ → Lp ℝ 2 μ} {ρ : Measure Θ}
    (hζ_meas : AEStronglyMeasurable ζL2 ρ) (hζ_int : Integrable (fun θ ↦ ‖ζL2 θ‖ ^ 2) ρ) :
    (residualCovOp ζL2 ρ).nuclearENorm < ⊤ :=
  (nuclearENorm_lt_top_and_operatorTrace_residualCovOp hζ_meas hζ_int).1

/-- Exact operator trace `(residualCovOp ζL2 ρ).operatorTrace = ∫ θ, ‖ζL2 θ‖ ^ 2 ∂ρ`. -/
theorem operatorTrace_residualCovOp [SFinite μ]
    {ζL2 : Θ → Lp ℝ 2 μ} {ρ : Measure Θ}
    (hζ_meas : AEStronglyMeasurable ζL2 ρ) (hζ_int : Integrable (fun θ ↦ ‖ζL2 θ‖ ^ 2) ρ) :
    (residualCovOp ζL2 ρ).operatorTrace = ∫ θ, ‖ζL2 θ‖ ^ 2 ∂ρ :=
  (nuclearENorm_lt_top_and_operatorTrace_residualCovOp hζ_meas hζ_int).2

/-- Operator trace bound `(residualCovOp ζL2 ρ).operatorTrace ≤ R_ζ` under an a.e. uniform squared
feature norm bound on a probability measure `ρ`. -/
theorem operatorTrace_residualCovOp_le [SFinite μ]
    {ζL2 : Θ → Lp ℝ 2 μ} {ρ : Measure Θ} [IsProbabilityMeasure ρ]
    (hζ_meas : AEStronglyMeasurable ζL2 ρ) {R_ζ : ℝ} (hRζ : ∀ᵐ θ ∂ρ, ‖ζL2 θ‖ ^ 2 ≤ R_ζ) :
    (residualCovOp ζL2 ρ).operatorTrace ≤ R_ζ := by
  have hζ_int : Integrable (fun θ ↦ ‖ζL2 θ‖ ^ 2) ρ :=
    (integrable_const (max R_ζ 0)).mono' (hζ_meas.norm.pow 2) (hRζ.mono fun _ hθ ↦
      (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hθ.trans (le_max_left _ _)))
  rw [operatorTrace_residualCovOp hζ_meas hζ_int]
  exact (integral_mono_ae hζ_int (integrable_const R_ζ) hRζ).trans_eq (by simp)

private lemma qmp_fst_fst_snd [SFinite μ] {ρ : Measure Θ} [SFinite ρ] : QuasiMeasurePreserving
    (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Θ ↦ (q.2, q.1.1))
    ((μ.prod μ).prod ρ) (ρ.prod μ) :=
  (Measure.quasiMeasurePreserving_fst.comp
    (MeasureTheory.measurePreserving_prodAssoc ρ μ μ).symm.quasiMeasurePreserving).comp
    (Measure.measurePreserving_swap (μ := μ.prod μ) (ν := ρ)).quasiMeasurePreserving

private lemma qmp_snd_fst_snd [SFinite μ] {ρ : Measure Θ} [SFinite ρ] : QuasiMeasurePreserving
    (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Θ ↦ (q.2, q.1.2))
    ((μ.prod μ).prod ρ) (ρ.prod μ) :=
  qmp_fst_fst_snd.comp ((Measure.measurePreserving_swap (μ := μ) (ν := μ)).prod
    (MeasurePreserving.id ρ)).quasiMeasurePreserving

private lemma lintegral_enorm_sq_toLp {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 ν) : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν = ‖hf.toLp f‖ₑ ^ 2 := by
  rw [show ‖hf.toLp f‖ₑ = eLpNorm f 2 ν from by
      rw [← ofReal_norm, Lp.norm_toLp, ENNReal.ofReal_toReal hf.eLpNorm_ne_top],
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat, inv_mul_cancel₀ two_ne_zero,
    ENNReal.rpow_one]

private lemma lintegral_mul_enorm_le_prod {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂ν ≤ ‖hf.toLp f‖ₑ * ‖hg.toLp g‖ₑ := by
  have hle : ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂ν ≤
      (∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) * (∫⁻ x, ‖g x‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) := by
    simpa only [Pi.mul_apply, ENNReal.rpow_two, one_div] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
        hf.aestronglyMeasurable.eNorm hg.aestronglyMeasurable.eNorm
  have hr (u : α → ℝ) (hu : MemLp u 2 ν) : (∫⁻ x, ‖u x‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) = ‖hu.toLp u‖ₑ := by
    rw [lintegral_enorm_sq_toLp hu, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  exact hle.trans_eq (by rw [hr f hf, hr g hg])

/-- Square-integrability of `Function.uncurry (residualKernel ζ ρ)` on `μ.prod μ`. -/
theorem memLp_uncurry_residualKernel [SFinite μ] {ρ : Measure Θ} [IsFiniteMeasure ρ]
    {ζ : Θ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_meas : AEStronglyMeasurable (Function.uncurry ζ) (ρ.prod μ))
    (hζ : ∀ θ, MemLp (ζ θ) 2 μ) {R_ζ : ℝ}
    (hRζ : ∀ᵐ θ ∂ρ, ‖(hζ θ).toLp (ζ θ)‖ ^ 2 ≤ R_ζ) :
    MemLp (Function.uncurry (residualKernel ζ ρ)) 2 (μ.prod μ) := by
  have hk_asm : AEStronglyMeasurable (Function.uncurry (residualKernel ζ ρ)) (μ.prod μ) :=
    ((hζ_meas.comp_quasiMeasurePreserving qmp_fst_fst_snd).mul
      (hζ_meas.comp_quasiMeasurePreserving qmp_snd_fst_snd)).integral_prod_right'
  have hswap_meas : AEMeasurable (fun q : Θ × EuclideanSpace ℝ (Fin d) ↦ ‖ζ q.1 q.2‖ₑ ^ 2)
      (ρ.prod μ) := hζ_meas.eNorm.pow_const 2
  have hslice : ∀ᵐ θ ∂ρ, ∫⁻ x, ‖ζ θ x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal R_ζ := hRζ.mono fun θ hθ ↦ by
    rw [lintegral_enorm_sq_toLp (hζ θ), ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hθ
  have htot_le : ∫⁻ x, (∫⁻ θ, ‖ζ θ x‖ₑ ^ 2 ∂ρ) ∂μ ≤ ENNReal.ofReal R_ζ * ρ Set.univ := by
    rw [← lintegral_prod_symm (fun q : Θ × EuclideanSpace ℝ (Fin d) ↦ ‖ζ q.1 q.2‖ₑ ^ 2)
        hswap_meas, lintegral_prod _ hswap_meas]
    exact (lintegral_mono_ae hslice).trans_eq (by simp)
  have hae_p := (Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hζ_meas.prodMk_right).and
    (Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hζ_meas.prodMk_right)
  have hpoint_ae : ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ∂(μ.prod μ),
      ‖Function.uncurry (residualKernel ζ ρ) p‖ₑ ^ 2 ≤
        (∫⁻ θ, ‖ζ θ p.1‖ₑ ^ 2 ∂ρ) * (∫⁻ θ, ‖ζ θ p.2‖ₑ ^ 2 ∂ρ) := by
    filter_upwards [hae_p] with p ⟨hp1, hp2⟩
    have h1 : ‖Function.uncurry (residualKernel ζ ρ) p‖ₑ ≤ ∫⁻ θ, ‖ζ θ p.1‖ₑ * ‖ζ θ p.2‖ₑ ∂ρ := by
      change ‖residualKernel ζ ρ p.1 p.2‖ₑ ≤ _; rw [residualKernel_def]
      exact (eNorm_integral_le_lintegral_eNorm _).trans_eq
        (lintegral_congr fun θ ↦ eNorm_mul (ζ θ p.1) (ζ θ p.2))
    have h2 : ∫⁻ θ, ‖ζ θ p.1‖ₑ * ‖ζ θ p.2‖ₑ ∂ρ ≤
        (∫⁻ θ, ‖ζ θ p.1‖ₑ ^ 2 ∂ρ) ^ (1 / 2 : ℝ) * (∫⁻ θ, ‖ζ θ p.2‖ₑ ^ 2 ∂ρ) ^ (1 / 2 : ℝ) := by
      simpa only [Pi.mul_apply, ENNReal.rpow_two, one_div, Function.uncurry_apply_pair] using
        ENNReal.lintegral_mul_le_Lp_mul_Lq ρ Real.HolderConjugate.two_two hp1.eNorm hp2.eNorm
    calc ‖Function.uncurry (residualKernel ζ ρ) p‖ₑ ^ 2
        ≤ ((∫⁻ θ, ‖ζ θ p.1‖ₑ ^ 2 ∂ρ) ^ (1 / 2 : ℝ) *
            (∫⁻ θ, ‖ζ θ p.2‖ₑ ^ 2 ∂ρ) ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ bot_le (h1.trans h2) 2
      _ = (∫⁻ θ, ‖ζ θ p.1‖ₑ ^ 2 ∂ρ) * (∫⁻ θ, ‖ζ θ p.2‖ₑ ^ 2 ∂ρ) := by
          simp only [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat]; norm_num
  have hkp_le : ∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖Function.uncurry (residualKernel ζ ρ) p‖ₑ ^ 2 ∂(μ.prod μ) ≤
      (ENNReal.ofReal R_ζ * ρ Set.univ) ^ 2 :=
    (lintegral_mono_ae hpoint_ae).trans ((lintegral_prod_mul hswap_meas.lintegral_prod_left'
      hswap_meas.lintegral_prod_left').le.trans (by rw [sq]; exact mul_le_mul' htot_le htot_le))
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hk_asm]
  have hfin := hkp_le.trans_lt (ENNReal.pow_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (measure_lt_top _ _)))
  simp only [ENNReal.toReal_ofNat, one_div]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (by simpa [ENNReal.rpow_two] using hfin.ne)

/-- **Identification of `residualKernelOp` and `residualCovOp`**: the integral operator of
`residualKernel ζ ρ` equals the Bochner expectation of rank-one operators `ζ_θ ⊗ ζ_θ`. -/
theorem residualKernelOp_eq_residualCovOp [SFinite μ] {ρ : Measure Θ} [IsFiniteMeasure ρ]
    {ζ : Θ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_meas : AEStronglyMeasurable (Function.uncurry ζ) (ρ.prod μ))
    (hζ : ∀ θ, MemLp (ζ θ) 2 μ) {R_ζ : ℝ}
    (hRζ : ∀ᵐ θ ∂ρ, ‖(hζ θ).toLp (ζ θ)‖ ^ 2 ≤ R_ζ)
    (hk : MemLp (Function.uncurry (residualKernel ζ ρ)) 2 (μ.prod μ)) :
    residualKernelOp ζ ρ hk = residualCovOp (fun θ ↦ (hζ θ).toLp (ζ θ)) ρ := by
  let ζL2 : Θ → Lp ℝ 2 μ := fun θ ↦ (hζ θ).toLp (ζ θ)
  have hζL2_meas := aestronglyMeasurable_toLp_of_aestronglyMeasurable_uncurry hζ_meas hζ
  have hζL2_int := integrable_norm_sq_of_ae_le hζL2_meas hRζ
  ext v : 1; refine ext_inner_left ℝ fun u ↦ ?_
  have hlhs_ker : ⟪u, residualKernelOp ζ ρ hk v⟫_ℝ =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        u p.1 * residualKernel ζ ρ p.1 p.2 * v p.2 ∂(μ.prod μ) := by
    rw [residualKernelOp_def, inner_hilbertSchmidtIntegralCLM_right]; refine integral_congr_ae ?_
    filter_upwards [hk.coeFn_toLp] with p hp
    rw [hp, Function.uncurry_apply_pair, RCLike.conj_to_real]
  let F : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → Θ → ℝ :=
    fun p θ ↦ u p.1 * (ζ θ p.1 * ζ θ p.2) * v p.2
  have hF_asm : AEStronglyMeasurable (Function.uncurry F) ((μ.prod μ).prod ρ) :=
    (((Lp.aestronglyMeasurable u).comp_fst.comp_fst.mul
      ((hζ_meas.comp_quasiMeasurePreserving qmp_fst_fst_snd).mul
        (hζ_meas.comp_quasiMeasurePreserving qmp_snd_fst_snd))).mul
      (Lp.aestronglyMeasurable v).comp_snd.comp_fst)
  have hF_int : Integrable (Function.uncurry F) ((μ.prod μ).prod ρ) := by
    refine ⟨hF_asm, ?_⟩; rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hF_asm.eNorm]
    have hswap : ∫⁻ θ : Θ, ∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖Function.uncurry F (p, θ)‖ₑ ∂(μ.prod μ) ∂ρ =
        ∫⁻ θ : Θ, ∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (‖u p.1‖ₑ * ‖ζ θ p.1‖ₑ) * (‖ζ θ p.2‖ₑ * ‖v p.2‖ₑ) ∂(μ.prod μ) ∂ρ :=
      lintegral_congr_ae (ae_of_all _ fun θ ↦ lintegral_congr_ae (ae_of_all _ fun p ↦ by
        dsimp only [Function.uncurry, F]; rw [eNorm_mul, eNorm_mul, eNorm_mul]; ring))
    rw [hswap]
    have hθ_le : ∀ᵐ θ ∂ρ, ∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (‖u p.1‖ₑ * ‖ζ θ p.1‖ₑ) * (‖ζ θ p.2‖ₑ * ‖v p.2‖ₑ) ∂(μ.prod μ) ≤
        ‖u‖ₑ * ‖v‖ₑ * ENNReal.ofReal R_ζ := hRζ.mono fun θ hθ ↦ by
      have h1 : ∫⁻ x, ‖u x‖ₑ * ‖ζ θ x‖ₑ ∂μ ≤ ‖u‖ₑ * ‖ζL2 θ‖ₑ := by
        simpa only [Lp.toLp_coeFn] using lintegral_mul_enorm_le_prod (Lp.memLp u) (hζ θ)
      have h2 : ∫⁻ x', ‖ζ θ x'‖ₑ * ‖v x'‖ₑ ∂μ ≤ ‖ζL2 θ‖ₑ * ‖v‖ₑ := by
        simpa only [Lp.toLp_coeFn] using lintegral_mul_enorm_le_prod (hζ θ) (Lp.memLp v)
      have hR_enn : ‖ζL2 θ‖ₑ ^ 2 ≤ ENNReal.ofReal R_ζ := by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]; exact ENNReal.ofReal_le_ofReal hθ
      calc ∫⁻ p, (‖u p.1‖ₑ * ‖ζ θ p.1‖ₑ) * (‖ζ θ p.2‖ₑ * ‖v p.2‖ₑ) ∂(μ.prod μ)
          = (∫⁻ x, ‖u x‖ₑ * ‖ζ θ x‖ₑ ∂μ) * (∫⁻ x', ‖ζ θ x'‖ₑ * ‖v x'‖ₑ ∂μ) :=
            lintegral_prod_mul ((Lp.aestronglyMeasurable u).eNorm.mul
              (hζ θ).aestronglyMeasurable.eNorm) ((hζ θ).aestronglyMeasurable.eNorm.mul
              (Lp.aestronglyMeasurable v).eNorm)
        _ ≤ (‖u‖ₑ * ‖ζL2 θ‖ₑ) * (‖ζL2 θ‖ₑ * ‖v‖ₑ) := mul_le_mul' h1 h2
        _ = ‖u‖ₑ * ‖v‖ₑ * (‖ζL2 θ‖ₑ ^ 2) := by rw [sq]; ring
        _ ≤ ‖u‖ₑ * ‖v‖ₑ * ENNReal.ofReal R_ζ := mul_le_mul_of_nonneg_left hR_enn bot_le
    calc ∫⁻ θ, ∫⁻ p, (‖u p.1‖ₑ * ‖ζ θ p.1‖ₑ) * (‖ζ θ p.2‖ₑ * ‖v p.2‖ₑ) ∂(μ.prod μ) ∂ρ
        ≤ ∫⁻ _ : Θ, ‖u‖ₑ * ‖v‖ₑ * ENNReal.ofReal R_ζ ∂ρ := lintegral_mono_ae hθ_le
      _ = ‖u‖ₑ * ‖v‖ₑ * ENNReal.ofReal R_ζ * ρ Set.univ := by simp
      _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top) ENNReal.ofReal_lt_top)
          (measure_lt_top _ _)
  have hlhs_fubini :
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        u p.1 * residualKernel ζ ρ p.1 p.2 * v p.2 ∂(μ.prod μ) =
        ∫ θ, ∫ p, F p θ ∂(μ.prod μ) ∂ρ := by
    rw [show (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        u p.1 * residualKernel ζ ρ p.1 p.2 * v p.2) = fun p ↦ ∫ θ, F p θ ∂ρ from funext fun p ↦
      by rw [residualKernel_def, ← integral_const_mul, ← integral_mul_const]]
    exact integral_integral_swap hF_int
  rw [hlhs_ker, hlhs_fubini, inner_residualCovOp hζL2_meas hζL2_int u v]
  exact integral_congr_ae (ae_of_all _ fun θ ↦ by
    dsimp only
    rw [show (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ F p θ) =
        fun p ↦ (u p.1 * ζ θ p.1) * (ζ θ p.2 * v p.2) from funext fun p ↦ by dsimp only [F]; ring,
      integral_prod_mul (fun x ↦ u x * ζ θ x) (fun x' ↦ ζ θ x' * v x')]
    rw [show ∫ x, u x * ζ θ x ∂μ = ⟪u, ζL2 θ⟫_ℝ from by
      rw [L2.inner_toLp]; exact integral_congr_ae (ae_of_all _ fun x ↦ by
        simp [RCLike.inner_apply, mul_comm]),
      show ∫ x', ζ θ x' * v x' ∂μ = ⟪ζL2 θ, v⟫_ℝ from by
      rw [real_inner_comm, L2.inner_toLp]; exact integral_congr_ae (ae_of_all _ fun x' ↦ by
        simp [RCLike.inner_apply])])

end ResidualKernelOperator

end Papers.arxiv_2607_13382
