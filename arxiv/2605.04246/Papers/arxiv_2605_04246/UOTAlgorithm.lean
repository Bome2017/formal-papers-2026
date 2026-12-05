module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruto Nakashima, Siddhartha Ganguly, Kenji
   Kashima, "Globally Solving Unbalanced Optimal Transport and Density Control for Gaussian
   Distributions", arXiv:2605.04246, https://arxiv.org/abs/2605.04246. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04246.UOT

import PaperLib.Analysis.Matrix.LogDet
import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import TauCeti.Analysis.Matrix.PosDef

/-!
# Finite-Dimensional Reduction, Algorithmic Optimality, and Minimizer Existence for UOT

Formalization of the finite-dimensional reduction of static unbalanced optimal transport (UOT) for
multivariate Gaussian reference measures, compact sublevel coercivity of positive-definite
log-determinant functionals, reduced subproblem minimizer existence, closed-form optimal total
mass, algorithmic global optimality, and global UOT minimizer existence in `arXiv:2605.04246`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_04246.uotMeanCost`, `Papers.arxiv_2605_04246.uotCovCost`,
  `Papers.arxiv_2605_04246.uotFiniteDimObjective`, `Papers.arxiv_2605_04246.IsPosDefCovPair`,
  `Papers.arxiv_2605_04246.toReal_uotObjective_affineGaussianCoupling`,
  `Papers.arxiv_2605_04246.uotObjective_affineGaussianCoupling_eq_ofReal`.
* `Papers.arxiv_2605_04246.exists_uotMeanCost_minimizer`,
  `Papers.arxiv_2605_04246.exists_compact_sublevel_trace_sub_log_det`,
  `Papers.arxiv_2605_04246.exists_uotSubproblem_minimizer`,
  `Papers.arxiv_2605_04246.uotSubproblemOptVal`,
  `Papers.arxiv_2605_04246.uotSubproblemOptVal_eq_of_isMin`.
* `Papers.arxiv_2605_04246.uotAlgorithmPlan`,
  `Papers.arxiv_2605_04246.uotObjective_uotAlgorithmPlan_le`,
  `Papers.arxiv_2605_04246.totalMass_eq_optimalMassFormula_of_isUOTMinimizer`,
  `Papers.arxiv_2605_04246.uotObjective_zero_lt_top`,
  `Papers.arxiv_2605_04246.tendsto_uotEntropyRecession_atTop`,
  `Papers.arxiv_2605_04246.exists_uot_minimizer`.

## Source correspondence

* `\label{eq:finite-dim-uot}`,
  `\label{thm:uot-alg-optimal}` (`sections/3-Glob_Sol_UOT.tex`, `arXiv:2605.04246`):
  `uotMeanCost`, `uotCovCost`, `uotFiniteDimObjective`, `IsPosDefCovPair`,
  `toReal_uotObjective_affineGaussianCoupling`, `uotObjective_affineGaussianCoupling_eq_ofReal`,
  `exists_uotMeanCost_minimizer`, `exists_compact_sublevel_trace_sub_log_det`,
  `exists_uotSubproblem_minimizer`, `uotSubproblemOptVal`, `uotSubproblemOptVal_eq_of_isMin`,
  `uotAlgorithmPlan`, `uotObjective_uotAlgorithmPlan_le`,
  `totalMass_eq_optimalMassFormula_of_isUOTMinimizer`.
* `\label{prop:uot-existence}` (`sections/3-Glob_Sol_UOT.tex`, `arXiv:2605.04246`):
  `uotObjective_zero_lt_top`, `tendsto_uotEntropyRecession_atTop`, `exists_uot_minimizer`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set Topology
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace Ring

namespace Papers.arxiv_2605_04246

/-! ### Finite-dimensional UOT reduction, algorithm optimality, and minimizer existence -/

section FiniteDimUOTAndExistence
variable {d : ℕ}

/-- Reduced mean cost `M(m₁, m₂)` in the finite-dimensional UOT reformulation. -/
noncomputable def uotMeanCost (ref : ReferenceGaussianPair d) (γ : ℝ)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖m₂ - m₁‖ ^ 2 + γ / 2 * ⟪m₁ - ref.mα, ref.covα⁻¹.toEuclideanLin (m₁ - ref.mα)⟫ +
    γ / 2 * ⟪m₂ - ref.mβ, ref.covβ⁻¹.toEuclideanLin (m₂ - ref.mβ)⟫

/-- Definitional unfolding of `uotMeanCost`. -/
theorem uotMeanCost_def (ref : ReferenceGaussianPair d) (γ : ℝ)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) :
    uotMeanCost ref γ m₁ m₂ = ‖m₂ - m₁‖ ^ 2 +
      γ / 2 * ⟪m₁ - ref.mα, ref.covα⁻¹.toEuclideanLin (m₁ - ref.mα)⟫ +
      γ / 2 * ⟪m₂ - ref.mβ, ref.covβ⁻¹.toEuclideanLin (m₂ - ref.mβ)⟫ := by rfl

/-- Reduced covariance cost `C(S₁, S₂)` in the finite-dimensional UOT reformulation. -/
noncomputable def uotCovCost (ref : ReferenceGaussianPair d) (γ : ℝ)
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  -2 * (CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁)).trace +
    γ / 2 * (ref.covβ⁻¹ * S₂).trace - γ / 2 * Real.log S₂.det + S₂.trace +
    γ / 2 * (ref.covα⁻¹ * S₁).trace - γ / 2 * Real.log S₁.det + S₁.trace

/-- Definitional unfolding of `uotCovCost`. -/
theorem uotCovCost_def (ref : ReferenceGaussianPair d) (γ : ℝ)
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) :
    uotCovCost ref γ S₁ S₂ = -2 * (CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁)).trace +
      γ / 2 * (ref.covβ⁻¹ * S₂).trace - γ / 2 * Real.log S₂.det + S₂.trace +
      γ / 2 * (ref.covα⁻¹ * S₁).trace - γ / 2 * Real.log S₁.det + S₁.trace := by rfl

/-- Reduced finite-dimensional UOT objective `c * M(m₁, m₂) + c * C(S₁, S₂) + ψ(c)`. -/
noncomputable def uotFiniteDimObjective (ref : ReferenceGaussianPair d) (γ c : ℝ)
    (m₁ : EuclideanSpace ℝ (Fin d)) (S₁ : Matrix (Fin d) (Fin d) ℝ)
    (m₂ : EuclideanSpace ℝ (Fin d)) (S₂ : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  c * uotMeanCost ref γ m₁ m₂ + c * uotCovCost ref γ S₁ S₂ + uotPsi ref γ c

/-- Definitional unfolding of `uotFiniteDimObjective`. -/
theorem uotFiniteDimObjective_def (ref : ReferenceGaussianPair d) (γ c : ℝ)
    (m₁ : EuclideanSpace ℝ (Fin d)) (S₁ : Matrix (Fin d) (Fin d) ℝ)
    (m₂ : EuclideanSpace ℝ (Fin d)) (S₂ : Matrix (Fin d) (Fin d) ℝ) :
    uotFiniteDimObjective ref γ c m₁ S₁ m₂ S₂ =
      c * uotMeanCost ref γ m₁ m₂ + c * uotCovCost ref γ S₁ S₂ + uotPsi ref γ c := by rfl

/-- Positive-definiteness guard for marginal covariance pairs `(S₁, S₂)`. -/
def IsPosDefCovPair (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) : Prop := S₁.PosDef ∧ S₂.PosDef

/-- Definitional unfolding of `IsPosDefCovPair`. -/
theorem isPosDefCovPair_def (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) :
    IsPosDefCovPair S₁ S₂ ↔ S₁.PosDef ∧ S₂.PosDef := by rfl

@[simp]
theorem isPosDefCovPair_iff {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ} :
    IsPosDefCovPair S₁ S₂ ↔ S₁.PosDef ∧ S₂.PosDef := by rfl

private lemma inner_inv_sub_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪x - y, A.toEuclideanLin (x - y)⟫ = ⟪y - x, A.toEuclideanLin (y - x)⟫ := by
  rw [show x - y = -(y - x) by abel, map_neg, inner_neg_left, inner_neg_right, neg_neg]

private lemma uotObjective_affineGaussianCoupling_ne_top (ref : ReferenceGaussianPair d) (γ : ℝ)
    {c : ℝ} (hc : 0 ≤ c) (m₁ : EuclideanSpace ℝ (Fin d)) {S₁ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (m₂ : EuclideanSpace ℝ (Fin d)) {S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₂ : S₂.PosDef) : uotObjective ref γ (affineGaussianCoupling c m₁ S₁ m₂ S₂) ≠ ⊤ := by
  rw [uotObjective_def, fst_affineGaussianCoupling,
    snd_affineGaussianCoupling c m₁ hS₁ m₂ hS₂.posSemidef,
    ReferenceGaussianPair.α_def, ReferenceGaussianPair.β_def]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
    ⟨(hasFiniteSecondMoment_affineGaussianCoupling c m₁ S₁ m₂ S₂).integrable_norm_sub_sq
        |>.lintegral_lt_top.ne,
     ENNReal.mul_ne_top ENNReal.ofReal_ne_top
       (klDiv_unbalancedGaussian_ne_top hc ref.hcα hS₁ ref.hcovα)⟩,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (klDiv_unbalancedGaussian_ne_top hc ref.hcβ hS₂ ref.hcovβ)⟩

/-- Real-valued finite-dimensional reduction of `(uotObjective ...).toReal` on
`affineGaussianCoupling` (`0 < c`, `0 ≤ γ`, `S₁.PosDef`, `S₂.PosDef`). -/
theorem toReal_uotObjective_affineGaussianCoupling (ref : ReferenceGaussianPair d)
    {γ : ℝ} (hγ : 0 ≤ γ) {c : ℝ} (hc : 0 < c) (m₁ : EuclideanSpace ℝ (Fin d))
    {S₁ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef) (m₂ : EuclideanSpace ℝ (Fin d))
    {S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₂ : S₂.PosDef) :
    (uotObjective ref γ (affineGaussianCoupling c m₁ S₁ m₂ S₂)).toReal =
      uotFiniteDimObjective ref γ c m₁ S₁ m₂ S₂ := by
  rw [toReal_uotObjective ref hγ (hasFiniteSecondMoment_affineGaussianCoupling c m₁ S₁ m₂ S₂)
      (uotObjective_affineGaussianCoupling_ne_top ref γ hc.le m₁ hS₁ m₂ hS₂),
    integral_norm_sub_sq_affineGaussianCoupling hc.le m₁ hS₁ m₂ hS₂.posSemidef,
    fst_affineGaussianCoupling, snd_affineGaussianCoupling c m₁ hS₁ m₂ hS₂.posSemidef,
    ReferenceGaussianPair.α_def, ReferenceGaussianPair.β_def,
    toReal_klDiv_unbalancedGaussian hc ref.hcα m₁ ref.mα hS₁ ref.hcovα,
    toReal_klDiv_unbalancedGaussian hc ref.hcβ m₂ ref.mβ hS₂ ref.hcovβ]
  simp only [Fintype.card_fin, TauCeti.gaussianWassersteinSq_def, uotFiniteDimObjective_def,
    uotMeanCost_def, uotCovCost_def, uotPsi_def, ReferenceGaussianPair.logDetConst_def,
    Real.log_div ref.hcovα.det_pos.ne' hS₁.det_pos.ne',
    Real.log_div ref.hcovβ.det_pos.ne' hS₂.det_pos.ne',
    norm_sub_rev m₁ m₂, inner_inv_sub_comm _ ref.mα m₁, inner_inv_sub_comm _ ref.mβ m₂]; ring

/-- Exact finite-dimensional reduction of `uotObjective` on `affineGaussianCoupling` in `ℝ≥0∞`. -/
theorem uotObjective_affineGaussianCoupling_eq_ofReal (ref : ReferenceGaussianPair d)
    {γ : ℝ} (hγ : 0 ≤ γ) {c : ℝ} (hc : 0 < c) (m₁ : EuclideanSpace ℝ (Fin d))
    {S₁ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef) (m₂ : EuclideanSpace ℝ (Fin d))
    {S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₂ : S₂.PosDef) :
    uotObjective ref γ (affineGaussianCoupling c m₁ S₁ m₂ S₂) =
      ENNReal.ofReal (uotFiniteDimObjective ref γ c m₁ S₁ m₂ S₂) := by
  rw [← ENNReal.ofReal_toReal (uotObjective_affineGaussianCoupling_ne_top ref γ hc.le m₁ hS₁ m₂
      hS₂), toReal_uotObjective_affineGaussianCoupling ref hγ hc m₁ hS₁ m₂ hS₂]

private lemma norm_sq_le_const_mul_inner_inv_of_posDef {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) : ∃ K : ℝ, 0 ≤ K ∧ ∀ v : EuclideanSpace ℝ (Fin d),
      0 ≤ ⟪v, A⁻¹.toEuclideanLin v⟫ ∧ ‖v‖ ^ 2 ≤ K * ⟪v, A⁻¹.toEuclideanLin v⟫ := by
  have hinner_eq : ∀ v : EuclideanSpace ℝ (Fin d),
      ⟪v, A⁻¹.toEuclideanLin v⟫ = star v.ofLp ⬝ᵥ A⁻¹ *ᵥ v.ofLp := fun v ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp]
  have hnn : ∀ v : EuclideanSpace ℝ (Fin d), 0 ≤ ⟪v, A⁻¹.toEuclideanLin v⟫ := fun v ↦ by
    rw [hinner_eq]; exact hA.inv.posSemidef.dotProduct_mulVec_nonneg v.ofLp
  by_cases hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty
  · obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn
      hne (show Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪v, A⁻¹.toEuclideanLin v⟫ by
        fun_prop).continuousOn
    rw [isMinOn_iff] at hmin
    have hc_pos : 0 < ⟪u₀, A⁻¹.toEuclideanLin u₀⟫ := by
      rw [hinner_eq]; refine hA.inv.dotProduct_mulVec_pos fun h ↦ ?_
      have : ‖u₀‖ = 1 := by simpa using hu₀
      rw [show u₀ = 0 from (WithLp.ofLp_eq_zero _).mp h, norm_zero] at this; norm_num at this
    refine ⟨⟪u₀, A⁻¹.toEuclideanLin u₀⟫⁻¹, inv_nonneg.mpr hc_pos.le, fun v ↦ ⟨hnn v, ?_⟩⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hle := hmin (‖v‖⁻¹ • v) (by simp [norm_smul, inv_mul_cancel₀ hvn.ne'])
      rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial] at hle
      have hmul : ⟪u₀, A⁻¹.toEuclideanLin u₀⟫ * ‖v‖ ^ 2 ≤ ⟪v, A⁻¹.toEuclideanLin v⟫ :=
        (mul_le_mul_of_nonneg_right hle (sq_nonneg ‖v‖)).trans_eq (by field_simp [hvn.ne'])
      calc ‖v‖ ^ 2
          = ⟪u₀, A⁻¹.toEuclideanLin u₀⟫⁻¹ * (⟪u₀, A⁻¹.toEuclideanLin u₀⟫ * ‖v‖ ^ 2) := by
            field_simp [hc_pos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hc_pos.le)
  · exact ⟨0, le_rfl, fun v ↦ ⟨hnn v, by
      have hv : v = 0 := by_contra fun h ↦ hne ⟨‖v‖⁻¹ • v, by
        simp [norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr h).ne']⟩
      simp [hv]⟩⟩

/-- Global minimizer existence for the reduced mean cost `uotMeanCost ref γ` (`0 < γ`). -/
theorem exists_uotMeanCost_minimizer (ref : ReferenceGaussianPair d) {γ : ℝ} (hγ : 0 < γ) :
    ∃ m₁ m₂ : EuclideanSpace ℝ (Fin d), ∀ m₁' m₂' : EuclideanSpace ℝ (Fin d),
      uotMeanCost ref γ m₁ m₂ ≤ uotMeanCost ref γ m₁' m₂' := by
  obtain ⟨Kα, hKα, hboundα⟩ := norm_sq_le_const_mul_inner_inv_of_posDef ref.hcovα
  obtain ⟨Kβ, hKβ, hboundβ⟩ := norm_sq_le_const_mul_inner_inv_of_posDef ref.hcovβ
  set v₀ : ℝ := uotMeanCost ref γ ref.mα ref.mβ
  let R₁ := Real.sqrt (Kα * (2 * v₀ / γ)) + ‖ref.mα‖
  let R₂ := Real.sqrt (Kβ * (2 * v₀ / γ)) + ‖ref.mβ‖
  let B : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    Metric.closedBall 0 R₁ ×ˢ Metric.closedBall 0 R₂
  have hmem₀ : (ref.mα, ref.mβ) ∈ B :=
    ⟨by simp [R₁, le_add_of_nonneg_left (Real.sqrt_nonneg _)],
     by simp [R₂, le_add_of_nonneg_left (Real.sqrt_nonneg _)]⟩
  obtain ⟨⟨m₁, m₂⟩, _, hmin⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁).prod
    (isCompact_closedBall 0 R₂)).exists_isMinOn ⟨(ref.mα, ref.mβ), hmem₀⟩
    (show Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      uotMeanCost ref γ p.1 p.2 by simp only [uotMeanCost_def]; fun_prop).continuousOn
  rw [isMinOn_iff] at hmin; refine ⟨m₁, m₂, fun m₁' m₂' ↦ ?_⟩
  by_cases hle : uotMeanCost ref γ m₁' m₂' ≤ v₀
  · refine hmin (m₁', m₂') ?_
    obtain ⟨hqα_nn, hnormα⟩ := hboundα (m₁' - ref.mα)
    obtain ⟨hqβ_nn, hnormβ⟩ := hboundβ (m₂' - ref.mβ)
    rw [uotMeanCost_def] at hle
    have h1 : ⟪m₁' - ref.mα, ref.covα⁻¹.toEuclideanLin (m₁' - ref.mα)⟫ ≤ 2 * v₀ / γ := by
      rw [le_div_iff₀ hγ]; linarith [sq_nonneg ‖m₂' - m₁'‖,
        mul_nonneg (div_nonneg hγ.le zero_le_two) hqβ_nn]
    have h2 : ⟪m₂' - ref.mβ, ref.covβ⁻¹.toEuclideanLin (m₂' - ref.mβ)⟫ ≤ 2 * v₀ / γ := by
      rw [le_div_iff₀ hγ]; linarith [sq_nonneg ‖m₂' - m₁'‖,
        mul_nonneg (div_nonneg hγ.le zero_le_two) hqα_nn]
    refine ⟨?_, ?_⟩ <;> simp only [Metric.mem_closedBall, dist_zero_right]
    · calc ‖m₁'‖ = ‖(m₁' - ref.mα) + ref.mα‖ := by congr 1; abel
        _ ≤ ‖m₁' - ref.mα‖ + ‖ref.mα‖ := norm_add_le _ _
        _ ≤ Real.sqrt (Kα * (2 * v₀ / γ)) + ‖ref.mα‖ := by
          gcongr; rw [← Real.sqrt_sq (norm_nonneg _)]
          exact Real.sqrt_le_sqrt (hnormα.trans (mul_le_mul_of_nonneg_left h1 hKα))
    · calc ‖m₂'‖ = ‖(m₂' - ref.mβ) + ref.mβ‖ := by congr 1; abel
        _ ≤ ‖m₂' - ref.mβ‖ + ‖ref.mβ‖ := norm_add_le _ _
        _ ≤ Real.sqrt (Kβ * (2 * v₀ / γ)) + ‖ref.mβ‖ := by
          gcongr; rw [← Real.sqrt_sq (norm_nonneg _)]
          exact Real.sqrt_le_sqrt (hnormβ.trans (mul_le_mul_of_nonneg_left h2 hKβ))
  · exact (hmin (ref.mα, ref.mβ) hmem₀).trans (not_le.mp hle).le

private lemma isClosed_posSemidef_set {ι : Type*} [Finite ι] :
    IsClosed {M : Matrix ι ι ℝ | M.PosSemidef} := by
  have := Fintype.ofFinite ι
  rw [show {M : Matrix ι ι ℝ | M.PosSemidef} = {M : Matrix ι ι ℝ | Mᴴ = M} ∩
      ⋂ v : ι → ℝ, {M : Matrix ι ι ℝ | 0 ≤ star v ⬝ᵥ M *ᵥ v} by
    ext M; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian]]
  refine (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
    (isClosed_iInter fun v ↦ isClosed_le continuous_const ?_)
  simp only [star_trivial, dotProduct, Matrix.mulVec]; fun_prop

private lemma abs_entry_le_trace_of_posSemidef {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (i j : ι) : |M i j| ≤ M.trace := by
  classical
  have hle_tr : ∀ k : ι, M k k ≤ M.trace := fun k ↦ Finset.single_le_sum (fun l _ ↦ by
    simpa only [star_trivial, Matrix.mulVec_single_one, single_dotProduct, one_mul,
      Matrix.col_apply] using hM.dotProduct_mulVec_nonneg (Pi.single l 1)) (Finset.mem_univ k)
  have hsym : M j i = M i j := by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using
      congrFun (congrFun hM.isHermitian.eq i) j
  have hp := hM.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have hm := hM.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_single_one,
    add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, single_dotProduct, one_mul,
    Matrix.col_apply, hsym] at hp hm
  exact abs_le.mpr ⟨by linarith [hle_tr i, hle_tr j], by linarith [hle_tr i, hle_tr j]⟩

/-- Uniform lower bound and compact positive-definite sublevel enclosure for the matrix divergence
functional `S ↦ (A⁻¹ * S).trace - Real.log S.det` when `A.PosDef`. -/
theorem exists_compact_sublevel_trace_sub_log_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (B : ℝ) :
    (∀ S : Matrix ι ι ℝ, S.PosDef →
      (Fintype.card ι : ℝ) - Real.log A.det ≤ (A⁻¹ * S).trace - Real.log S.det) ∧
    ∃ K : Set (Matrix ι ι ℝ), IsCompact K ∧
      (∀ S ∈ K, S.PosSemidef ∧ Real.exp (-B) ≤ S.det ∧ S.PosDef) ∧
      (∀ S : Matrix ι ι ℝ, S.PosDef → (A⁻¹ * S).trace - Real.log S.det ≤ B → S ∈ K) := by
  obtain ⟨C, hC⟩ := hA.exists_generalLinearGroup_mul_transpose_eq
  let D : Matrix ι ι ℝ := ((C⁻¹ : GL ι ℝ) : Matrix ι ι ℝ)
  have hCD : (C : Matrix ι ι ℝ) * D = 1 := by simp [D]
  have hDC : D * (C : Matrix ι ι ℝ) = 1 := by simp [D]
  have hD_inj : Function.Injective (fun v ↦ v ᵥ* D) := fun x y hxy ↦ by
    dsimp only at hxy
    calc x = (x ᵥ* D) ᵥ* (C : Matrix ι ι ℝ) := by
          rw [Matrix.vecMul_vecMul, hDC, Matrix.vecMul_one]
      _ = (y ᵥ* D) ᵥ* (C : Matrix ι ι ℝ) := by rw [hxy]
      _ = y := by rw [Matrix.vecMul_vecMul, hDC, Matrix.vecMul_one]
  have hAinv : A⁻¹ = Dᵀ * D := Matrix.inv_eq_right_inv <| by
    calc A * (Dᵀ * D) = (C : Matrix ι ι ℝ) * ((C : Matrix ι ι ℝ)ᵀ * Dᵀ) * D := by
          simp only [← hC, Matrix.mul_assoc]
      _ = (C : Matrix ι ι ℝ) * (D * (C : Matrix ι ι ℝ))ᵀ * D := by rw [Matrix.transpose_mul]
      _ = 1 := by rw [hDC, Matrix.transpose_one, Matrix.mul_one, hCD]
  have hcong : ∀ {S : Matrix ι ι ℝ}, S.PosDef → (D * S * Dᵀ).PosDef ∧
      (C : Matrix ι ι ℝ) * (D * S * Dᵀ) * (C : Matrix ι ι ℝ)ᵀ = S ∧
      (A⁻¹ * S).trace = (D * S * Dᵀ).trace ∧
      Real.log S.det = Real.log A.det + Real.log (D * S * Dᵀ).det := fun {S} hS ↦ by
    set X := D * S * Dᵀ
    have hX : X.PosDef := by
      simpa only [X, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hS.mul_mul_conjTranspose_same (B := D) hD_inj
    have hCX : (C : Matrix ι ι ℝ) * X * (C : Matrix ι ι ℝ)ᵀ = S := by
      calc (C : Matrix ι ι ℝ) * X * (C : Matrix ι ι ℝ)ᵀ
          = ((C : Matrix ι ι ℝ) * D) * S * ((C : Matrix ι ι ℝ) * D)ᵀ := by
            simp only [X, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = S := by rw [hCD, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    have hdetS : S.det = A.det * X.det := by rw [← hCX, ← hC]; simp only [Matrix.det_mul]; ring
    exact ⟨hX, hCX, by rw [hAinv, Matrix.mul_assoc, Matrix.trace_mul_comm Dᵀ (D * S)],
      by rw [hdetS, Real.log_mul hA.det_pos.ne' hX.det_pos.ne']⟩
  refine ⟨fun S hS ↦ by obtain ⟨hX, _, htr, hlog⟩ := hcong hS; linarith
    [Matrix.log_det_le_trace_sub_card hX], ?_⟩
  let T : ℝ := max (2 * (B + Real.log A.det - (Fintype.card ι : ℝ) +
    (Fintype.card ι : ℝ) * Real.log 2)) 0
  let Box : Set (Matrix ι ι ℝ) := Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-T) T
  let K : Set (Matrix ι ι ℝ) :=
    ((fun X : Matrix ι ι ℝ ↦ (C : Matrix ι ι ℝ) * X * (C : Matrix ι ι ℝ)ᵀ) '' Box) ∩
      ({S : Matrix ι ι ℝ | S.PosSemidef} ∩ {S : Matrix ι ι ℝ | Real.exp (-B) ≤ S.det})
  refine ⟨K, ((isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (by fun_prop)).inter_right (isClosed_posSemidef_set.inter
      (isClosed_le continuous_const continuous_id.matrix_det)),
    fun S ⟨_, hpsd, hdet⟩ ↦ ⟨hpsd, hdet, hpsd.posDef_iff_det_ne_zero.mpr
      (lt_of_lt_of_le (Real.exp_pos (-B)) hdet).ne'⟩, fun S hS hle ↦ ?_⟩
  obtain ⟨hX, hCX, htr, hlog⟩ := hcong hS
  have htr_nn : 0 ≤ (D * S * Dᵀ).trace := by
    by_cases hempty : IsEmpty ι
    · simp [Matrix.trace]
    · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hempty
      exact (abs_nonneg _).trans (abs_entry_le_trace_of_posSemidef hX.posSemidef i₀ i₀)
  have hdet_lb : Real.exp (-B) ≤ S.det := by
    simpa only [Real.exp_log hS.det_pos] using
      Real.exp_le_exp.mpr (by linarith : -B ≤ Real.log S.det)
  have hhalf := Matrix.log_det_le_trace_sub_card (hX.smul (by norm_num : (0 : ℝ) < 2⁻¹))
  have hlog_half : Real.log ((2⁻¹ : ℝ) • (D * S * Dᵀ)).det =
      -(Fintype.card ι : ℝ) * Real.log 2 + Real.log (D * S * Dᵀ).det := by
    rw [Matrix.det_smul, Fintype.card, Real.log_mul (pow_pos (by norm_num) _).ne' hX.det_pos.ne',
      Real.log_pow, Real.log_inv]; ring
  rw [hlog_half, Matrix.trace_smul, smul_eq_mul] at hhalf
  refine ⟨⟨D * S * Dᵀ, fun i _ j _ ↦ abs_le.mp ((abs_entry_le_trace_of_posSemidef hX.posSemidef
    i j).trans (le_trans (by linarith) (le_max_left _ 0))), hCX⟩, hS.posSemidef, hdet_lb⟩

private lemma exists_uotCovCost_minimizer (ref : ReferenceGaussianPair d) {γ : ℝ} (hγ : 0 < γ) :
    ∃ S₁ S₂ : Matrix (Fin d) (Fin d) ℝ, IsPosDefCovPair S₁ S₂ ∧
      ∀ S₁' S₂' : Matrix (Fin d) (Fin d) ℝ, IsPosDefCovPair S₁' S₂' →
        uotCovCost ref γ S₁ S₂ ≤ uotCovCost ref γ S₁' S₂' := by
  have hcov_eq : ∀ S₁ S₂ : Matrix (Fin d) (Fin d) ℝ, uotCovCost ref γ S₁ S₂ =
      TauCeti.gaussianWassersteinSq 0 0 S₁ S₂ +
        γ / 2 * ((ref.covα⁻¹ * S₁).trace - Real.log S₁.det) +
        γ / 2 * ((ref.covβ⁻¹ * S₂).trace - Real.log S₂.det) := fun S₁ S₂ ↦ by
    rw [uotCovCost_def, TauCeti.gaussianWassersteinSq_def, sub_self, norm_zero,
      zero_pow two_ne_zero]; ring
  set C₀ : ℝ := uotCovCost ref γ ref.covα ref.covβ
  obtain ⟨hlb₁, K₁, hK₁_comp, hK₁_pd, hK₁_sub⟩ := exists_compact_sublevel_trace_sub_log_det
    ref.hcovα (2 * (C₀ - γ / 2 * ((d : ℝ) - Real.log ref.covβ.det)) / γ)
  obtain ⟨hlb₂, K₂, hK₂_comp, hK₂_pd, hK₂_sub⟩ := exists_compact_sublevel_trace_sub_log_det
    ref.hcovβ (2 * (C₀ - γ / 2 * ((d : ℝ) - Real.log ref.covα.det)) / γ)
  simp only [Fintype.card_fin] at hlb₁ hlb₂
  have hsub : ∀ {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}, S₁.PosDef → S₂.PosDef →
      uotCovCost ref γ S₁ S₂ ≤ C₀ → (S₁, S₂) ∈ K₁ ×ˢ K₂ := fun {S₁ S₂} hS₁ hS₂ hle ↦ by
    have hgw := MeasureTheory.gaussianWassersteinSq_nonneg_of_posSemidef
      hS₁.posSemidef hS₂.posSemidef 0 0
    have h1 := hlb₁ S₁ hS₁; have h2 := hlb₂ S₂ hS₂; rw [hcov_eq] at hle
    exact ⟨hK₁_sub S₁ hS₁ (by rw [le_div_iff₀ hγ]; nlinarith),
      hK₂_sub S₂ hS₂ (by rw [le_div_iff₀ hγ]; nlinarith)⟩
  have hmem₀ : (ref.covα, ref.covβ) ∈ K₁ ×ˢ K₂ := hsub ref.hcovα ref.hcovβ le_rfl
  have hs1 : ContinuousOn (fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ ↦
      CFC.sqrt p.1) (K₁ ×ˢ K₂) :=
    Matrix.continuousOn_cfc_sqrt.comp continuous_fst.continuousOn fun p hp ↦ (hK₁_pd p.1 hp.1).1
  have hsqrt_inner : ContinuousOn (fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ ↦
      CFC.sqrt (CFC.sqrt p.1 * p.2 * CFC.sqrt p.1)) (K₁ ×ˢ K₂) :=
    Matrix.continuousOn_cfc_sqrt.comp ((hs1.mul continuous_snd.continuousOn).mul hs1)
      fun p hp ↦ by
        have hs : (CFC.sqrt p.1)ᴴ = CFC.sqrt p.1 :=
          (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg p.1)).isHermitian.eq
        change (CFC.sqrt p.1 * p.2 * CFC.sqrt p.1).PosSemidef
        nth_rw 2 [← hs]; exact (hK₂_pd p.2 hp.2).1.mul_mul_conjTranspose_same (CFC.sqrt p.1)
  have hcont : ContinuousOn (fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ ↦
      uotCovCost ref γ p.1 p.2) (K₁ ×ˢ K₂) := by
    rw [show (fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ ↦
        uotCovCost ref γ p.1 p.2) = fun p ↦
          -2 * (CFC.sqrt (CFC.sqrt p.1 * p.2 * CFC.sqrt p.1)).trace -
          γ / 2 * Real.log p.2.det - γ / 2 * Real.log p.1.det +
          (γ / 2 * (ref.covβ⁻¹ * p.2).trace + p.2.trace +
            γ / 2 * (ref.covα⁻¹ * p.1).trace + p.1.trace) from funext fun p ↦ by
      rw [uotCovCost_def]; ring]
    exact (((continuousOn_const.mul (continuous_id.matrix_trace.comp_continuousOn
        hsqrt_inner)).sub
      (continuousOn_const.mul (ContinuousOn.log continuous_snd.matrix_det.continuousOn fun p hp ↦
        (lt_of_lt_of_le (Real.exp_pos _) (hK₂_pd p.2 hp.2).2.1).ne'))).sub
      (continuousOn_const.mul (ContinuousOn.log continuous_fst.matrix_det.continuousOn fun p hp ↦
        (lt_of_lt_of_le (Real.exp_pos _) (hK₁_pd p.1 hp.1).2.1).ne'))).add
      (show Continuous fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ ↦
        γ / 2 * (ref.covβ⁻¹ * p.2).trace + p.2.trace +
          γ / 2 * (ref.covα⁻¹ * p.1).trace + p.1.trace
        by fun_prop).continuousOn
  obtain ⟨⟨S₁, S₂⟩, hS_mem, hmin⟩ := (hK₁_comp.prod hK₂_comp).exists_isMinOn ⟨_, hmem₀⟩ hcont
  rw [isMinOn_iff] at hmin
  refine ⟨S₁, S₂, ⟨(hK₁_pd S₁ hS_mem.1).2.2, (hK₂_pd S₂ hS_mem.2).2.2⟩,
    fun S₁' S₂' ⟨hS₁', hS₂'⟩ ↦ ?_⟩
  by_cases hle : uotCovCost ref γ S₁' S₂' ≤ C₀
  · exact hmin (S₁', S₂') (hsub hS₁' hS₂' hle)
  · exact (hmin (ref.covα, ref.covβ) hmem₀).trans (not_le.mp hle).le

/-- **Existence of a positive-definite global minimizer for the reduced UOT subproblem**: when
`0 < γ`, `uotMeanCost ref γ m₁ m₂ + uotCovCost ref γ S₁ S₂` attains its global minimum over
`IsPosDefCovPair S₁ S₂`. -/
theorem exists_uotSubproblem_minimizer (ref : ReferenceGaussianPair d) {γ : ℝ} (hγ : 0 < γ) :
    ∃ (m₁ : EuclideanSpace ℝ (Fin d)) (S₁ : Matrix (Fin d) (Fin d) ℝ)
      (m₂ : EuclideanSpace ℝ (Fin d)) (S₂ : Matrix (Fin d) (Fin d) ℝ),
      IsPosDefCovPair S₁ S₂ ∧
      ∀ (m₁' : EuclideanSpace ℝ (Fin d)) (S₁' : Matrix (Fin d) (Fin d) ℝ)
        (m₂' : EuclideanSpace ℝ (Fin d)) (S₂' : Matrix (Fin d) (Fin d) ℝ),
        IsPosDefCovPair S₁' S₂' → uotMeanCost ref γ m₁ m₂ + uotCovCost ref γ S₁ S₂ ≤
          uotMeanCost ref γ m₁' m₂' + uotCovCost ref γ S₁' S₂' := by
  obtain ⟨m₁, m₂, hm⟩ := exists_uotMeanCost_minimizer ref hγ
  obtain ⟨S₁, S₂, hS, hcov⟩ := exists_uotCovCost_minimizer ref hγ
  exact ⟨m₁, S₁, m₂, S₂, hS,
    fun m₁' S₁' m₂' S₂' hS' ↦ add_le_add (hm m₁' m₂') (hcov S₁' S₂' hS')⟩

/-- Optimal value `p*` of the reduced UOT subproblem over `IsPosDefCovPair S₁ S₂`. -/
noncomputable def uotSubproblemOptVal (ref : ReferenceGaussianPair d) (γ : ℝ) : ℝ :=
  sInf ((fun q : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ×
      EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ↦
      uotMeanCost ref γ q.1 q.2.2.1 + uotCovCost ref γ q.2.1 q.2.2.2) ''
    {q | IsPosDefCovPair q.2.1 q.2.2.2})

/-- Definitional unfolding of `uotSubproblemOptVal`. -/
theorem uotSubproblemOptVal_def (ref : ReferenceGaussianPair d) (γ : ℝ) :
    uotSubproblemOptVal ref γ = sInf ((fun q : EuclideanSpace ℝ (Fin d) ×
      Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ↦
      uotMeanCost ref γ q.1 q.2.2.1 + uotCovCost ref γ q.2.1 q.2.2.2) ''
    {q | IsPosDefCovPair q.2.1 q.2.2.2}) := by rfl

/-- Any minimizer `(m₁, S₁, m₂, S₂)` of the reduced subproblem evaluates to
`uotSubproblemOptVal ref γ`. -/
theorem uotSubproblemOptVal_eq_of_isMin (ref : ReferenceGaussianPair d) {γ : ℝ}
    {m₁ : EuclideanSpace ℝ (Fin d)} {S₁ : Matrix (Fin d) (Fin d) ℝ}
    {m₂ : EuclideanSpace ℝ (Fin d)} {S₂ : Matrix (Fin d) (Fin d) ℝ} (hS : IsPosDefCovPair S₁ S₂)
    (hmin : ∀ m₁' S₁' m₂' S₂', IsPosDefCovPair S₁' S₂' →
      uotMeanCost ref γ m₁ m₂ + uotCovCost ref γ S₁ S₂ ≤
        uotMeanCost ref γ m₁' m₂' + uotCovCost ref γ S₁' S₂') :
    uotSubproblemOptVal ref γ = uotMeanCost ref γ m₁ m₂ + uotCovCost ref γ S₁ S₂ := by
  rw [uotSubproblemOptVal_def]
  exact IsLeast.csInf_eq ⟨⟨(m₁, S₁, m₂, S₂), hS, rfl⟩,
    by rintro _ ⟨⟨m₁', S₁', m₂', S₂'⟩, hS', rfl⟩; exact hmin m₁' S₁' m₂' S₂' hS'⟩

/-- Algorithmic UOT output plan with mass `optimalMassFormula ref γ (M + C)`. -/
noncomputable def uotAlgorithmPlan (ref : ReferenceGaussianPair d) (γ : ℝ)
    (m₁ : EuclideanSpace ℝ (Fin d)) (S₁ : Matrix (Fin d) (Fin d) ℝ)
    (m₂ : EuclideanSpace ℝ (Fin d)) (S₂ : Matrix (Fin d) (Fin d) ℝ) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  affineGaussianCoupling
    (optimalMassFormula ref γ (uotMeanCost ref γ m₁ m₂ + uotCovCost ref γ S₁ S₂)) m₁ S₁ m₂ S₂

/-- Definitional unfolding of `uotAlgorithmPlan`. -/
theorem uotAlgorithmPlan_def (ref : ReferenceGaussianPair d) (γ : ℝ)
    (m₁ : EuclideanSpace ℝ (Fin d)) (S₁ : Matrix (Fin d) (Fin d) ℝ)
    (m₂ : EuclideanSpace ℝ (Fin d)) (S₂ : Matrix (Fin d) (Fin d) ℝ) :
    uotAlgorithmPlan ref γ m₁ S₁ m₂ S₂ = affineGaussianCoupling
      (optimalMassFormula ref γ (uotMeanCost ref γ m₁ m₂ + uotCovCost ref γ S₁ S₂))
      m₁ S₁ m₂ S₂ := by rfl

@[simp]
theorem hasFiniteSecondMoment_uotAlgorithmPlan (ref : ReferenceGaussianPair d) (γ : ℝ)
    (m₁ : EuclideanSpace ℝ (Fin d)) (S₁ : Matrix (Fin d) (Fin d) ℝ)
    (m₂ : EuclideanSpace ℝ (Fin d)) (S₂ : Matrix (Fin d) (Fin d) ℝ) :
    HasFiniteSecondMoment (uotAlgorithmPlan ref γ m₁ S₁ m₂ S₂) := by
  rw [uotAlgorithmPlan_def]; exact hasFiniteSecondMoment_affineGaussianCoupling _ m₁ S₁ m₂ S₂

@[simp]
theorem totalMass_uotAlgorithmPlan (ref : ReferenceGaussianPair d) (γ : ℝ)
    (m₁ : EuclideanSpace ℝ (Fin d)) (S₁ : Matrix (Fin d) (Fin d) ℝ)
    (m₂ : EuclideanSpace ℝ (Fin d)) (S₂ : Matrix (Fin d) (Fin d) ℝ) :
    totalMass (uotAlgorithmPlan ref γ m₁ S₁ m₂ S₂) =
      optimalMassFormula ref γ (uotMeanCost ref γ m₁ m₂ + uotCovCost ref γ S₁ S₂) := by
  rw [uotAlgorithmPlan_def, totalMass_affineGaussianCoupling (optimalMassFormula_pos _ _ _).le]

/-- **Global optimality of `uotAlgorithmPlan`**: whenever `(m₁, S₁, m₂, S₂)` minimizes
`uotMeanCost + uotCovCost` over `IsPosDefCovPair` and `0 < γ`, `uotAlgorithmPlan` globally
minimizes `uotObjective ref γ` over all finite-second-moment plans. -/
theorem uotObjective_uotAlgorithmPlan_le (ref : ReferenceGaussianPair d) {γ : ℝ} (hγ : 0 < γ)
    {m₁ : EuclideanSpace ℝ (Fin d)} {S₁ : Matrix (Fin d) (Fin d) ℝ}
    {m₂ : EuclideanSpace ℝ (Fin d)} {S₂ : Matrix (Fin d) (Fin d) ℝ} (hS : IsPosDefCovPair S₁ S₂)
    (hmin : ∀ m₁' S₁' m₂' S₂', IsPosDefCovPair S₁' S₂' →
      uotMeanCost ref γ m₁ m₂ + uotCovCost ref γ S₁ S₂ ≤
        uotMeanCost ref γ m₁' m₂' + uotCovCost ref γ S₁' S₂')
    {p : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hp : HasFiniteSecondMoment p) :
    uotObjective ref γ (uotAlgorithmPlan ref γ m₁ S₁ m₂ S₂) ≤ uotObjective ref γ p := by
  set pStar := uotMeanCost ref γ m₁ m₂ + uotCovCost ref γ S₁ S₂
  set cStar := optimalMassFormula ref γ pStar
  have hcStar : 0 < cStar := optimalMassFormula_pos ref γ pStar
  have halg_val : uotObjective ref γ (uotAlgorithmPlan ref γ m₁ S₁ m₂ S₂) =
      ENNReal.ofReal (cStar * pStar + uotPsi ref γ cStar) := by
    rw [uotAlgorithmPlan_def,
      uotObjective_affineGaussianCoupling_eq_ofReal ref hγ.le hcStar m₁ hS.1 m₂ hS.2,
      uotFiniteDimObjective_def]; congr 1; ring
  have := hp.isFiniteMeasure
  rcases (totalMass_nonneg p).eq_or_lt with h0 | hc
  · have hp0 : p = 0 := (totalMass_eq_zero_iff p).mp h0.symm; subst hp0
    rw [halg_val, uotObjective_zero, ← uotPsi_zero ref γ]
    exact ENNReal.ofReal_le_ofReal
      (by simpa only [zero_mul, zero_add] using optimalMass_le_mass_objective ref hγ pStar le_rfl)
  · by_cases htop : uotObjective ref γ p = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨_, _, hS₁', hS₂'⟩ := posDef_marginals_of_uotObjective_ne_top ref hγ hp hc htop
      refine le_trans ?_ (uotObjective_momentMatchedAffineGaussianPlan_le ref hγ hp)
      rw [momentMatchedAffineGaussianPlan_def, halg_val,
        uotObjective_affineGaussianCoupling_eq_ofReal ref hγ.le hc _ hS₁' _ hS₂',
        uotFiniteDimObjective_def]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsub_le := hmin (∫ x, x ∂normalizeMeasure p.fst)
        (TauCeti.covMatrix (normalizeMeasure p.fst)) (∫ y, y ∂normalizeMeasure p.snd)
        (TauCeti.covMatrix (normalizeMeasure p.snd)) ⟨hS₁', hS₂'⟩
      have hmass_le := optimalMass_le_mass_objective ref hγ pStar hc.le; nlinarith

/-- **Unique optimal mass characterization for UOT**: for `0 < γ`, every global minimizer `p` of
`uotObjective ref γ` has total mass `optimalMassFormula ref γ (uotSubproblemOptVal ref γ)`. -/
theorem totalMass_eq_optimalMassFormula_of_isUOTMinimizer (ref : ReferenceGaussianPair d)
    {γ : ℝ} (hγ : 0 < γ) {p : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hp : HasFiniteSecondMoment p)
    (hopt : ∀ q, HasFiniteSecondMoment q → uotObjective ref γ p ≤ uotObjective ref γ q) :
    totalMass p = optimalMassFormula ref γ (uotSubproblemOptVal ref γ) := by
  obtain ⟨m₁, S₁, m₂, S₂, hS, hmin⟩ := exists_uotSubproblem_minimizer ref hγ
  rw [uotSubproblemOptVal_eq_of_isMin ref hS hmin]
  set pStar := uotMeanCost ref γ m₁ m₂ + uotCovCost ref γ S₁ S₂
  set cStar := optimalMassFormula ref γ pStar
  have hcStar : 0 < cStar := optimalMassFormula_pos ref γ pStar
  have halg_val : uotObjective ref γ (uotAlgorithmPlan ref γ m₁ S₁ m₂ S₂) =
      ENNReal.ofReal (cStar * pStar + uotPsi ref γ cStar) := by
    rw [uotAlgorithmPlan_def,
      uotObjective_affineGaussianCoupling_eq_ofReal ref hγ.le hcStar m₁ hS.1 m₂ hS.2,
      uotFiniteDimObjective_def]; congr 1; ring
  have hnn_alg : 0 ≤ cStar * pStar + uotPsi ref γ cStar := by
    have htr_nn : 0 ≤ (uotObjective ref γ
        (affineGaussianCoupling cStar m₁ S₁ m₂ S₂)).toReal := ENNReal.toReal_nonneg
    rw [toReal_uotObjective_affineGaussianCoupling ref hγ.le hcStar m₁ hS.1 m₂ hS.2,
      uotFiniteDimObjective_def] at htr_nn; linarith
  have hp_le_alg := hopt _ (hasFiniteSecondMoment_uotAlgorithmPlan ref γ m₁ S₁ m₂ S₂)
  have hp_fin : uotObjective ref γ p ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [halg_val]; exact ENNReal.ofReal_ne_top) hp_le_alg
  have := hp.isFiniteMeasure; by_contra hne
  rcases (totalMass_nonneg p).eq_or_lt with h0 | hc
  · have hp0 : p = 0 := (totalMass_eq_zero_iff p).mp h0.symm; subst hp0
    have hstrict := strict_min_mass_objective ref hγ pStar le_rfl hcStar.ne
    rw [zero_mul, zero_add, uotPsi_zero] at hstrict
    rw [uotObjective_zero, halg_val, ENNReal.ofReal_le_ofReal_iff hnn_alg] at hp_le_alg; linarith
  · obtain ⟨_, _, hS₁', hS₂'⟩ := posDef_marginals_of_uotObjective_ne_top ref hγ hp hc hp_fin
    have hchain := le_trans (uotObjective_momentMatchedAffineGaussianPlan_le ref hγ hp) hp_le_alg
    rw [momentMatchedAffineGaussianPlan_def, halg_val,
      uotObjective_affineGaussianCoupling_eq_ofReal ref hγ.le hc _ hS₁' _ hS₂',
      ENNReal.ofReal_le_ofReal_iff hnn_alg, uotFiniteDimObjective_def] at hchain
    have hsub_le := hmin (∫ x, x ∂normalizeMeasure p.fst)
      (TauCeti.covMatrix (normalizeMeasure p.fst)) (∫ y, y ∂normalizeMeasure p.snd)
      (TauCeti.covMatrix (normalizeMeasure p.snd)) ⟨hS₁', hS₂'⟩
    have hstrict := strict_min_mass_objective ref hγ pStar hc.le hne; nlinarith

/-- Strict feasibility of the null transport plan: `uotObjective ref γ 0 < ⊤`. -/
theorem uotObjective_zero_lt_top (ref : ReferenceGaussianPair d) (γ : ℝ) :
    uotObjective ref γ 0 < ⊤ := by rw [uotObjective_zero]; exact ENNReal.ofReal_lt_top

/-- Superlinear recession limit `lim_{s → +∞} γ * (s * log s - s + 1) / s = +∞` (`0 < γ`). -/
theorem tendsto_uotEntropyRecession_atTop {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun s : ℝ ↦ γ * (s * Real.log s - s + 1) / s) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop hγ
    (Real.tendsto_log_atTop.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs; rw [le_div_iff₀ hs]; nlinarith

/-- **Existence of a global minimizer for UOT**: for any `ReferenceGaussianPair d` and `0 < γ`,
there exists a finite-second-moment plan globally minimizing `uotObjective ref γ`. -/
theorem exists_uot_minimizer (ref : ReferenceGaussianPair d) {γ : ℝ} (hγ : 0 < γ) :
    ∃ pStar : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      HasFiniteSecondMoment pStar ∧
      ∀ p, HasFiniteSecondMoment p → uotObjective ref γ pStar ≤ uotObjective ref γ p := by
  obtain ⟨m₁, S₁, m₂, S₂, hS, hmin⟩ := exists_uotSubproblem_minimizer ref hγ
  exact ⟨uotAlgorithmPlan ref γ m₁ S₁ m₂ S₂, hasFiniteSecondMoment_uotAlgorithmPlan ..,
    fun p hp ↦ uotObjective_uotAlgorithmPlan_le ref hγ hS hmin hp⟩

end FiniteDimUOTAndExistence

end Papers.arxiv_2605_04246
