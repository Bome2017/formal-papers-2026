module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Bing, Chao Wang, "Adaptive Kernel Ridge
   Regression with Linear Structure: Sharp Oracle Inequalities and Minimax Optimality",
   arXiv:2605.11806, https://arxiv.org/abs/2605.11806. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11806.MinimaxRates
public import Papers.arxiv_2605_11806.RandomDesignRidge

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Compactness.Compact

/-!
# Intended-Domain Joint Non-Vacuity and Mercer Witnesses (`arXiv:2605.11806`)

Constructs non-degenerate intended-domain models jointly inhabiting the main fixed-design,
random-design, ridge-regularized, and minimax rate theorems of Bing and Wang (`arXiv:2605.11806`):

* `coinMeasure`, `rademacherNoise`, `isZeroMeanVarNoise_rademacher`,
  `fixedDesign_joint_nonvacuity`: full-rank non-collinear fixed-design witness in `ℝ²`
  (`n = 3, d = 2`) with strictly positive-definite nonlinear kernel `1 + x₀²y₀² + x₁²y₁²`,
  symmetric Rademacher noise (`σ = 1`), and signal combining nonzero linear and RKHS parts,
  jointly inhabiting `krr_predRisk_le`, `akrr_predRisk_le`, `akrr_var_sum_le_krr_var_sum`,
  `twoStep_predRisk_le`, `akrr_var_le_twoStep_var_add_dim`, `akrrRidge_predRisk_le`,
  `akrrRidge_var_sum_le_krr_var_sum`, and `ridge_hat_matrix_sq_trace_le`.
* `atomicCompactSet`, `atomicMeasure`, `atomicKernel`, `atomicMercerDecomposition`: reusable
  infinite-dimensional Mercer RKHS builder on the compact domain `{0} ∪ {2⁻ᵏ : k ∈ ℕ} ⊆ ℝ¹`.
* `condRademacherNoise_spec`, `randomDesign_polynomial_joint_nonvacuity`,
  `randomDesign_exponential_joint_nonvacuity`: non-degenerate random-design witnesses (`d = 1`,
  uniform across all sample sizes `n ≥ 1` / `n ≥ 2`) with genuine `HasMercerDecomposition`,
  `IsCondZeroMeanVarNoise` (`σ = 1`), full-rank sample design a.s., nonzero linear and RKHS
  unit-ball signal components in `adaptiveModelClass`, and explicit two-sided polynomial
  (`μ_j = (j+1)⁻⁴`) and exponential (`μ_j = 4⁻⁽ʲ⁺¹⁾`) eigenvalue bounds jointly inhabiting
  `akrr_random_predRisk_le`, `akrrRidge_random_predRisk_le`,
  `akrr_random_predRisk_adaptiveModelClass_le`, `akrr_random_predRisk_polynomial_rate`,
  `akrr_random_predRisk_sobolev_rate`, and `akrr_random_predRisk_exponential_rate`.
-/

@[expose] public section

namespace Papers.arxiv_2605_11806

open Filter Matrix MeasureTheory ProbabilityTheory RKHS Topology
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder

/-! ### Rademacher probability measure and fixed-design `ℝ²` (`n = 3, d = 2`) witness -/

section FixedDesignNonVacuity

/-- Symmetric Rademacher probability measure `½ δ_true + ½ δ_false` on `Bool`. -/
noncomputable def coinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

theorem isProbabilityMeasure_coinMeasure : IsProbabilityMeasure coinMeasure := by
  refine ⟨?_⟩
  simp only [coinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    mul_one]
  exact ENNReal.add_halves 1

/-- Independent symmetric Rademacher noise vector `ε ω i ∈ {-1, 1}` on `Fin n → Bool`. -/
def rademacherNoise (n : ℕ) (ω : Fin n → Bool) (i : Fin n) : ℝ :=
  if ω i then 1 else -1

@[simp]
theorem rademacherNoise_sq (n : ℕ) (ω : Fin n → Bool) (i : Fin n) :
    rademacherNoise n ω i ^ 2 = 1 := by
  dsimp only [rademacherNoise]
  split_ifs <;> norm_num

theorem integral_coinMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂coinMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have _ : ∀ b : Bool, IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := fun _ ↦ ⟨by simp⟩
  have hint : ∀ b : Bool, Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := fun _ ↦
    Integrable.of_finite
  rw [coinMeasure, integral_add_measure (hint true) (hint false), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp

theorem isZeroMeanVarNoise_rademacher (n : ℕ) :
    let _ := isProbabilityMeasure_coinMeasure
    IsZeroMeanVarNoise (Measure.pi fun _ : Fin n ↦ coinMeasure) (rademacherNoise n) 1 := by
  let _ := isProbabilityMeasure_coinMeasure
  let P : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ coinMeasure
  have hmeas : ∀ i : Fin n, Measurable (fun ω : Fin n → Bool ↦ rademacherNoise n ω i) :=
    fun i ↦ measurable_of_countable _
  have hindep : iIndepFun (fun i (ω : Fin n → Bool) ↦ rademacherNoise n ω i) P :=
    ProbabilityTheory.iIndepFun_pi (fun i ↦
      (Measurable.ite (measurableSet_singleton true) measurable_const measurable_const :
        Measurable fun b : Bool ↦ if b then (1 : ℝ) else -1).aemeasurable)
  have hmem : ∀ i : Fin n, MemLp (fun ω : Fin n → Bool ↦ rademacherNoise n ω i) 2 P :=
    fun i ↦ MemLp.of_bound (hmeas i).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]
      dsimp only [rademacherNoise]
      split_ifs <;> norm_num)
  have hzero : ∀ i : Fin n, ∫ ω, rademacherNoise n ω i ∂P = 0 := fun i ↦ by
    have heval := (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ coinMeasure) i).map_eq
    have hmap : ∫ ω, rademacherNoise n ω i ∂P =
        ∫ b : Bool, (if b then (1 : ℝ) else -1) ∂coinMeasure := by
      let g : Bool → ℝ := fun b ↦ if b then 1 else -1
      have h1 : (fun ω : Fin n → Bool ↦ rademacherNoise n ω i) =
          fun ω ↦ g (ω i) := rfl
      dsimp only [P]
      rw [h1, ← integral_map (measurable_pi_apply i).aemeasurable
        (measurable_of_countable g).aestronglyMeasurable, heval]
    rw [hmap, integral_coinMeasure]
    norm_num
  have hsq : ∀ i : Fin n, ∫ ω, rademacherNoise n ω i ^ 2 ∂P = 1 ^ 2 := fun i ↦ by
    simp only [rademacherNoise_sq, one_pow, integral_const, Measure.real, measure_univ,
      ENNReal.toReal_one, smul_eq_mul, mul_one]
  exact ⟨zero_le_one, hindep, hmem, hzero, hsq⟩

private noncomputable def fixedDesignPts : Fin 3 → ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
  | 0 => ⟨WithLp.toLp 2 ![1, 0], Set.mem_univ _⟩
  | 1 => ⟨WithLp.toLp 2 ![0, 1], Set.mem_univ _⟩
  | 2 => ⟨WithLp.toLp 2 ![1, 1], Set.mem_univ _⟩

private lemma fixedDesignPts_injective :
    Function.Injective (designMatrix fixedDesignPts).mulVec := by
  intro v w hvw
  have h0 := congrFun hvw 0
  have h1 := congrFun hvw 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, designMatrix_apply, fixedDesignPts,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero, zero_add] at h0 h1
  ext i
  fin_cases i <;> assumption

private noncomputable def fixedPolyFeature (x : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2)))) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, (x : EuclideanSpace ℝ (Fin 2)) 0 ^ 2, (x : EuclideanSpace ℝ (Fin 2)) 1 ^ 2]

private noncomputable def fixedPolyKernel
    (x y : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2)))) : ℝ :=
  ⟪fixedPolyFeature x, fixedPolyFeature y⟫_ℝ

private lemma posSemidef_fixedPolyKernel : Matrix.PosSemidef fixedPolyKernel :=
  TauCeti.posSemidef_of_inner_eq (Φ₀ := fixedPolyFeature) fun _ _ ↦ rfl

/-- Joint non-vacuity for fixed-design theorems (`krr_predRisk_le`, `akrr_predRisk_le`,
`akrr_var_sum_le_krr_var_sum`, `twoStep_predRisk_le`, `akrr_var_le_twoStep_var_add_dim`,
`akrrRidge_predRisk_le`, `akrrRidge_var_sum_le_krr_var_sum`, `ridge_hat_matrix_sq_trace_le`) on a
non-collinear full-rank design `X : Fin 3 → ℝ²` with strictly positive-definite nonlinear kernel,
Rademacher noise `σ = 1`, and signal combining nonzero linear and RKHS parts. -/
theorem fixedDesign_joint_nonvacuity :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ℝ)
      (X : Fin 3 → ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2)))) (ε : Ω → Fin 3 → ℝ)
      (fStar : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2))) → ℝ),
      IsZeroMeanVarNoise P ε 1 ∧ Function.Injective (designMatrix X).mulVec ∧
        (∃ αStar : EuclideanSpace ℝ (Fin 2), αStar ≠ 0 ∧
          ∃ gStar : H, gStar ≠ 0 ∧
            ∀ x, fStar x = ⟪(x : EuclideanSpace ℝ (Fin 2)), αStar⟫_ℝ + gStar x) ∧
        0 < (projCompMatrix X * kernelMatrix H X * projCompMatrix X).trace ∧
        ∀ (hX : Function.Injective (designMatrix X).mulVec) {mu lam : ℝ} (hmu : 0 < mu),
          0 < lam →
          predRisk P (fun i _ ↦ X i)
              (fun ω ↦ akrrPred H X (fun i ↦ fStar (X i) + ε ω i) lam) fStar ≤
            (⨅ p : EuclideanSpace ℝ (Fin 2) × H,
              fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin 2)), p.1⟫_ℝ + p.2 x) fStar +
                lam * ‖p.2‖ ^ 2) +
              (1 ^ 2 / (3 : ℝ)) *
                ((2 : ℝ) + ∑ i : Fin 3,
                  (sortedEig (posSemidef_conj_self
                    (projCompMatrix_posSemidef hX)
                    (kernelMatrix_posSemidef H X)).isHermitian.isSymm i /
                    (sortedEig (posSemidef_conj_self
                      (projCompMatrix_posSemidef hX)
                      (kernelMatrix_posSemidef H X)).isHermitian.isSymm i + lam)) ^ 2) ∧
          predRisk P (fun i _ ↦ X i)
              (fun ω ↦ akrrRidgePred H X (fun i ↦ fStar (X i) + ε ω i) mu lam) fStar ≤
            (⨅ p : EuclideanSpace ℝ (Fin 2) × H,
              fixedPredRisk X (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin 2)), p.1⟫_ℝ + p.2 x) fStar +
                mu * ‖p.1‖ ^ 2 + lam * ‖p.2‖ ^ 2) +
              ((2 * 1 ^ 2) / (3 : ℝ)) *
                ((∑ j : Fin 2,
                    (sortedEig ((gramMatrix_posSemidef (designMatrix X)).smul
                      (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) 3))).isHermitian.isSymm j /
                      (sortedEig ((gramMatrix_posSemidef (designMatrix X)).smul
                        (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) 3))).isHermitian.isSymm j +
                        mu)) ^ 2) +
                  ∑ i : Fin 3,
                    (sortedEig (posSemidef_conj_self
                      (ridgeCompMatrix_posSemidef X (by decide : 0 < 3) hmu)
                      (kernelMatrix_posSemidef H X)).isHermitian.isSymm i /
                      (sortedEig (posSemidef_conj_self
                        (ridgeCompMatrix_posSemidef X (by decide : 0 < 3) hmu)
                        (kernelMatrix_posSemidef H X)).isHermitian.isSymm i + lam)) ^ 2) := by
  let _ := isProbabilityMeasure_coinMeasure
  let hk := posSemidef_fixedPolyKernel
  let _ := hk.rkhs
  let gStar : hk.KolmogorovSpace := RKHS.kerFun hk.KolmogorovSpace (fixedDesignPts 0) 1
  let αStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -1]
  have hnoise := isZeroMeanVarNoise_rademacher 3
  refine ⟨Fin 3 → Bool, inferInstance, Measure.pi fun _ ↦ coinMeasure, inferInstance,
    hk.KolmogorovSpace, inferInstance, inferInstance, inferInstance, hk.rkhs,
    fixedDesignPts, rademacherNoise 3,
    fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin 2)), αStar⟫_ℝ + gStar x,
    hnoise, fixedDesignPts_injective, ?_, ?_, ?_⟩
  · refine ⟨αStar, ?_, gStar, ?_, fun _ ↦ rfl⟩
    · intro h0
      have h := congrFun (congrArg WithLp.ofLp h0) 0
      simp [αStar] at h
    · intro h0
      have hk0 : RKHS.kernel hk.KolmogorovSpace (fixedDesignPts 0) (fixedDesignPts 0) 1 = 0 := by
        rw [← RKHS.kerFun_apply]
        change gStar (fixedDesignPts 0) = 0
        rw [h0, RKHS.coe_zero, Pi.zero_apply]
      rw [hk.rkhs_kernel_one] at hk0
      simp [fixedPolyKernel, fixedPolyFeature, fixedDesignPts] at hk0
  · let Q := projCompMatrix fixedDesignPts
    let K := kernelMatrix hk.KolmogorovSpace fixedDesignPts
    let u : Fin 3 → ℝ := ![1, 1, -1]
    have hPu : (designMatrix fixedDesignPts)ᵀ *ᵥ u = 0 := by
      ext j
      fin_cases j <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, designMatrix_apply,
          fixedDesignPts, u]
    have hQu : Q *ᵥ u = u := by
      dsimp only [Q]
      rw [projCompMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, projMatrix_def,
        ← Matrix.mulVec_mulVec, hPu, Matrix.mulVec_zero, sub_zero]
    have hQ_pos : 0 < u ⬝ᵥ ((Q * K * Q) *ᵥ u) := by
      have hQT : Qᵀ = Q := (projCompMatrix_isSymm fixedDesignPts).eq
      have hquad : u ⬝ᵥ ((Q * K * Q) *ᵥ u) = u ⬝ᵥ (K *ᵥ u) := by
        calc u ⬝ᵥ ((Q * K * Q) *ᵥ u)
            = u ⬝ᵥ (Q *ᵥ (K *ᵥ (Q *ᵥ u))) := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = (Qᵀ *ᵥ u) ⬝ᵥ (K *ᵥ u) := by
              rw [hQu, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
          _ = u ⬝ᵥ (K *ᵥ u) := by rw [hQT, hQu]
      rw [hquad]
      have hK_entry : ∀ i j : Fin 3,
          K i j = (3 : ℝ)⁻¹ * fixedPolyKernel (fixedDesignPts i) (fixedDesignPts j) := by
        intro i j
        simp [K, kernelMatrix_apply, hk.rkhs_kernel_one]
      have hval : u ⬝ᵥ (K *ᵥ u) = (3 : ℝ)⁻¹ := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hK_entry, fixedPolyKernel,
          fixedPolyFeature, fixedDesignPts, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, u]
        norm_num
      rw [hval]
      norm_num
    have hV_psd : (Q * K * Q).PosSemidef :=
      posSemidef_conj_self (projCompMatrix_posSemidef fixedDesignPts_injective)
        (kernelMatrix_posSemidef hk.KolmogorovSpace fixedDesignPts)
    have hu_le : u ⬝ᵥ ((Q * K * Q) *ᵥ u) ≤ (u ⬝ᵥ u) * (Q * K * Q).trace := by
      let V := Q * K * Q
      have heig : ∀ w : EuclideanSpace ℝ (Fin 3),
          ⟪V.toEuclideanLin w, w⟫_ℝ ≤ ‖w‖ ^ 2 * V.trace := fun w ↦ by
        let B := hV_psd.isHermitian.eigenvectorBasis
        have hdecomp : w = ∑ i : Fin 3, ⟪B i, w⟫_ℝ • B i :=
          (B.sum_repr' w).symm
        have hV_inner : ⟪V.toEuclideanLin w, w⟫_ℝ =
            ∑ i : Fin 3, hV_psd.isHermitian.eigenvalues i * ⟪B i, w⟫_ℝ ^ 2 := by
          conv_lhs => rw [hdecomp]
          simp only [map_sum, map_smul, inner_sum, real_inner_smul_right]
          have hBi : ∀ i : Fin 3, V.toEuclideanLin (B i) =
              hV_psd.isHermitian.eigenvalues i • B i := fun i ↦ by
            ext j
            have h := congrFun (hV_psd.isHermitian.mulVec_eigenvectorBasis i) j
            simpa [Matrix.toLpLin_apply] using h
          simp only [hBi, sum_inner, real_inner_smul_left, orthonormal_iff_ite.mp B.orthonormal,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        have hnorm_sq : ‖w‖ ^ 2 = ∑ i : Fin 3, ⟪B i, w⟫_ℝ ^ 2 := by
          rw [← B.sum_sq_norm_inner_right w]
          simp [Real.norm_eq_abs, sq_abs]
        have htr_eigs : V.trace = ∑ i : Fin 3, hV_psd.isHermitian.eigenvalues i :=
          hV_psd.isHermitian.trace_eq_sum_eigenvalues
        rw [hV_inner, hnorm_sq, htr_eigs, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hei : 0 ≤ hV_psd.isHermitian.eigenvalues i := hV_psd.eigenvalues_nonneg i
        have hle_sum : hV_psd.isHermitian.eigenvalues i ≤
            ∑ j : Fin 3, hV_psd.isHermitian.eigenvalues j :=
          Finset.single_le_sum (fun j _ ↦ hV_psd.eigenvalues_nonneg j) (Finset.mem_univ i)
        nlinarith [sq_nonneg ⟪B i, w⟫_ℝ]
      have heq_quad : ⟪V.toEuclideanLin (WithLp.toLp 2 u), WithLp.toLp 2 u⟫_ℝ =
          u ⬝ᵥ (V *ᵥ u) := by
        simp [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, dotProduct]
      have heq_norm : ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp [dotProduct, sq]
      have h1 := heig (WithLp.toLp 2 u)
      rwa [heq_quad, heq_norm] at h1
    have hnorm_u_pos : (0 : ℝ) < u ⬝ᵥ u := by
      simp [u, dotProduct, Fin.sum_univ_three]
      norm_num
    nlinarith
  · intro hX mu lam hmu hlam
    exact ⟨akrr_predRisk_le hk.KolmogorovSpace (by decide : 0 < 3) hnoise hX
        (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin 2)), αStar⟫_ℝ + gStar x) hlam,
      akrrRidge_predRisk_le hk.KolmogorovSpace (by decide : 0 < 3) hnoise fixedDesignPts
        (fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin 2)), αStar⟫_ℝ + gStar x) hmu hlam⟩

end FixedDesignNonVacuity

/-! ### Compact-domain infinite-dimensional atomic Mercer RKHS builder -/

section AtomicMercerBuilder

/-- Point `2⁻ᵏ e₀ ∈ ℝ¹`. -/
noncomputable def atomicVec (k : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![(2 : ℝ) ^ (-(k : ℤ))]

/-- Compact countable domain `{0} ∪ {2⁻ᵏ e₀ : k ∈ ℕ} ⊆ ℝ¹`. -/
noncomputable def atomicCompactSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  insert 0 (Set.range atomicVec)

theorem atomicVec_coord (k : ℕ) : (atomicVec k) 0 = (1 / 2 : ℝ) ^ k := by
  simp [atomicVec, _root_.zpow_neg, zpow_natCast, one_div]

theorem atomicVec_norm (k : ℕ) : ‖atomicVec k‖ = (1 / 2 : ℝ) ^ k := by
  rw [EuclideanSpace.norm_eq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    atomicVec_coord, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
  exact abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k)

theorem tendsto_atomicVec_zero : Tendsto atomicVec atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero, atomicVec_norm]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem isCompact_atomicCompactSet : IsCompact atomicCompactSet :=
  tendsto_atomicVec_zero.isCompact_insert_range

/-- Enumerated support point `2⁻ᵏ e₀` inside `↥atomicCompactSet`. -/
noncomputable def atomicPt (k : ℕ) : ↥atomicCompactSet :=
  ⟨atomicVec k, Set.mem_insert_of_mem _ ⟨k, rfl⟩⟩

/-- Accumulation point `0` inside `↥atomicCompactSet`. -/
def atomicZero : ↥atomicCompactSet :=
  ⟨0, Set.mem_insert _ _⟩

theorem atomicPt_injective : Function.Injective atomicPt := by
  intro j k hjk
  have hc : (atomicPt j : EuclideanSpace ℝ (Fin 1)) 0 =
      (atomicPt k : EuclideanSpace ℝ (Fin 1)) 0 := congrArg (fun x ↦ x.1 0) hjk
  dsimp only [atomicPt] at hc
  rw [atomicVec_coord, atomicVec_coord] at hc
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) h).ne' hc
  · exact (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) h).ne hc

@[simp]
theorem atomicPt_eq_iff (j k : ℕ) : atomicPt j = atomicPt k ↔ j = k :=
  atomicPt_injective.eq_iff

theorem atomicPt_ne_zero (k : ℕ) : atomicPt k ≠ atomicZero := by
  intro h
  have hc : (atomicPt k : EuclideanSpace ℝ (Fin 1)) 0 =
      (atomicZero : EuclideanSpace ℝ (Fin 1)) 0 := congrArg (fun x ↦ x.1 0) h
  dsimp only [atomicPt, atomicZero] at hc
  rw [atomicVec_coord, PiLp.zero_apply] at hc
  exact (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ k).ne' hc

theorem mem_atomicCompactSet_eq (x : ↥atomicCompactSet) :
    x = atomicZero ∨ ∃ k : ℕ, x = atomicPt k := by
  rcases x.2 with hx0 | ⟨k, hk⟩
  · left; exact Subtype.ext hx0
  · right; exact ⟨k, Subtype.ext hk.symm⟩

theorem dist_atomicPt_zero (k : ℕ) : dist (atomicPt k) atomicZero = (1 / 2 : ℝ) ^ k := by
  change dist (atomicVec k) (0 : EuclideanSpace ℝ (Fin 1)) = (1 / 2 : ℝ) ^ k
  rw [dist_zero_right, atomicVec_norm]

theorem atomicPt_eq_of_dist_lt {k : ℕ} {x : ↥atomicCompactSet}
    (hx : dist x (atomicPt k) < (1 / 2 : ℝ) ^ (k + 2)) : x = atomicPt k := by
  rcases mem_atomicCompactSet_eq x with rfl | ⟨j, rfl⟩
  · rw [dist_comm, dist_atomicPt_zero] at hx
    have hpow : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  · have hd : dist (atomicPt j) (atomicPt k) = |(1 / 2 : ℝ) ^ j - (1 / 2 : ℝ) ^ k| := by
      change ‖atomicVec j - atomicVec k‖ = _
      rw [EuclideanSpace.norm_eq]
      simp [Finset.univ_unique, atomicVec_coord, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    rw [hd] at hx
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · have hle : (1 / 2 : ℝ) ^ (k - 1) ≤ (1 / 2 : ℝ) ^ j :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hstep : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ (k - 1) - (1 / 2 : ℝ) ^ k := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        simp only [Nat.succ_sub_one, pow_succ]
        linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m from by positivity]
      have h2 : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith [le_abs_self ((1 / 2 : ℝ) ^ j - (1 / 2 : ℝ) ^ k)]
    · rfl
    · have hle : (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ (k + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hkj)
      have h2 : (1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by ring
      have h1 : (1 / 2 : ℝ) ^ k = 2 * (1 / 2 : ℝ) ^ (k + 1) := by ring
      have hk1 : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
      linarith [neg_le_abs ((1 / 2 : ℝ) ^ j - (1 / 2 : ℝ) ^ k)]

theorem atomicZero_mem_ball_iff (N : ℕ) {x : ↥atomicCompactSet} :
    dist x atomicZero < (1 / 2 : ℝ) ^ N → x = atomicZero ∨ ∃ k : ℕ, N < k ∧ x = atomicPt k := by
  intro hx
  rcases mem_atomicCompactSet_eq x with rfl | ⟨k, rfl⟩
  · exact Or.inl rfl
  · rw [dist_atomicPt_zero] at hx
    refine Or.inr ⟨k, ?_, rfl⟩
    by_contra hle
    rw [not_lt] at hle
    have hpow : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
    linarith

/-- Discrete probability measure `∑' k, w k • δ_{atomicPt k}` on `↥atomicCompactSet`. -/
noncomputable def atomicMeasure (m𝒳 : MeasurableSpace ↥atomicCompactSet) (w : ℕ → ℝ) :
    Measure ↥atomicCompactSet :=
  let _ := m𝒳
  Measure.sum fun k : ℕ ↦ ENNReal.ofReal (w k) • Measure.dirac (atomicPt k)

theorem isProbabilityMeasure_atomicMeasure (m𝒳 : MeasurableSpace ↥atomicCompactSet) {w : ℕ → ℝ}
    (hw_nn : ∀ k, 0 ≤ w k) (hw_sum : HasSum w 1) : IsProbabilityMeasure (atomicMeasure m𝒳 w) := by
  let _ := m𝒳
  refine ⟨?_⟩
  rw [atomicMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hw_nn hw_sum.summable, hw_sum.tsum_eq, ENNReal.ofReal_one]

@[simp]
theorem atomicMeasure_singleton_zero (m𝒳 : MeasurableSpace ↥atomicCompactSet)
    (hB : BorelSpace ↥atomicCompactSet) (w : ℕ → ℝ) :
    atomicMeasure m𝒳 w {atomicZero} = 0 := by
  let _ := m𝒳
  let _ := hB
  rw [atomicMeasure, Measure.sum_apply _ (measurableSet_singleton _)]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_apply, Set.mem_singleton_iff]
  simp_rw [atomicPt_ne_zero]
  simp

theorem integrable_norm_sq_atomicMeasure (m𝒳 : MeasurableSpace ↥atomicCompactSet)
    (hB : BorelSpace ↥atomicCompactSet) {w : ℕ → ℝ} (hw_nn : ∀ k, 0 ≤ w k) (hw_sum : HasSum w 1) :
    Integrable (fun x : ↥atomicCompactSet ↦ ‖(x : EuclideanSpace ℝ (Fin 1))‖ ^ 2)
      (atomicMeasure m𝒳 w) := by
  let _ := m𝒳
  let _ := hB
  let _ := isProbabilityMeasure_atomicMeasure m𝒳 hw_nn hw_sum
  refine Integrable.of_mem_Icc (0 : ℝ) (1 : ℝ) ?_ (ae_of_all _ fun x ↦ ?_)
  · exact ((continuous_subtype_val (p := fun x : EuclideanSpace ℝ (Fin 1) ↦ x ∈ atomicCompactSet)
      ).norm.aemeasurable).pow_const 2
  · refine ⟨sq_nonneg _, ?_⟩
    rcases mem_atomicCompactSet_eq x with rfl | ⟨k, rfl⟩
    · simp [atomicZero]
    · simp only [atomicPt, atomicVec_norm]
      have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k from by positivity]

/-- Diagonal value `μ k / w k` at `atomicPt k` (`0` at `atomicZero`). -/
noncomputable def atomicDiagVal (w μ : ℕ → ℝ) (x : ↥atomicCompactSet) : ℝ := by
  classical
  exact if h : ∃ k : ℕ, x = atomicPt k then μ (Nat.find h) / w (Nat.find h) else 0

@[simp]
theorem atomicDiagVal_pt (w μ : ℕ → ℝ) (k : ℕ) :
    atomicDiagVal w μ (atomicPt k) = μ k / w k := by
  classical
  dsimp only [atomicDiagVal]
  split_ifs with h
  · have hfind : Nat.find h = k := (atomicPt_injective (Nat.find_spec h)).symm
    rw [hfind]
  · exact False.elim (h ⟨k, rfl⟩)

@[simp]
theorem atomicDiagVal_zero (w μ : ℕ → ℝ) :
    atomicDiagVal w μ atomicZero = 0 := by
  classical
  dsimp only [atomicDiagVal]
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    exact False.elim (atomicPt_ne_zero j hj.symm)
  · rfl

/-- Diagonal continuous Mercer kernel on `↥atomicCompactSet`. -/
noncomputable def atomicKernel (w μ : ℕ → ℝ) (x y : ↥atomicCompactSet) : ℝ := by
  classical
  exact if x = y then atomicDiagVal w μ x else 0

@[simp]
theorem atomicKernel_apply_pt_self (w μ : ℕ → ℝ) (k : ℕ) :
    atomicKernel w μ (atomicPt k) (atomicPt k) = μ k / w k := by
  classical
  simp [atomicKernel]

@[simp]
theorem atomicKernel_apply_ne (w μ : ℕ → ℝ) {x y : ↥atomicCompactSet} (hxy : x ≠ y) :
    atomicKernel w μ x y = 0 := by
  classical
  simp [atomicKernel, hxy]

@[simp]
theorem atomicKernel_apply_zero_left (w μ : ℕ → ℝ) (y : ↥atomicCompactSet) :
    atomicKernel w μ atomicZero y = 0 := by
  classical
  dsimp only [atomicKernel]
  split_ifs with h
  · exact atomicDiagVal_zero w μ
  · rfl

@[simp]
theorem atomicKernel_apply_zero_right (w μ : ℕ → ℝ) (x : ↥atomicCompactSet) :
    atomicKernel w μ x atomicZero = 0 := by
  classical
  dsimp only [atomicKernel]
  split_ifs with h
  · rw [h, atomicDiagVal_zero]
  · rfl

theorem posSemidef_atomicKernel (w μ : ℕ → ℝ) (hw_nn : ∀ k, 0 ≤ w k) (hμ_nn : ∀ k, 0 ≤ μ k) :
    Matrix.PosSemidef (atomicKernel w μ) := by
  classical
  refine ⟨Matrix.ext fun x y ↦ ?_, fun c ↦ ?_⟩
  · change star (atomicKernel w μ y x) = atomicKernel w μ x y
    rw [star_trivial]
    dsimp only [atomicKernel]
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  · have hdiag_nn : ∀ x, 0 ≤ atomicDiagVal w μ x := fun x ↦ by
      rcases mem_atomicCompactSet_eq x with rfl | ⟨k, rfl⟩
      · simp
      · simp [div_nonneg (hμ_nn k) (hw_nn k)]
    have hsum_eq : (c.sum fun x cx ↦ c.sum fun y cy ↦ star cx * atomicKernel w μ x y * cy) =
        c.sum fun x cx ↦ cx ^ 2 * atomicDiagVal w μ x := by
      refine Finsupp.sum_congr fun x _ ↦ ?_
      have hsingle : (c.sum fun y cy ↦ star (c x) * atomicKernel w μ x y * cy) =
          star (c x) * atomicKernel w μ x x * c x :=
        Finsupp.sum_eq_single x (fun y _ hy ↦ by simp [atomicKernel_apply_ne w μ hy.symm]) (by simp)
      rw [hsingle, star_trivial, show atomicKernel w μ x x = atomicDiagVal w μ x from by
        simp [atomicKernel]]
      ring
    rw [hsum_eq, RCLike.nonneg_iff]
    refine ⟨?_, rfl⟩
    rw [Finsupp.sum]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (sq_nonneg (c x)) (hdiag_nn x)

theorem continuous_atomicKernel (w μ : ℕ → ℝ) (hw_pos : ∀ k, 0 < w k) (hμ_nn : ∀ k, 0 ≤ μ k)
    (htend : Tendsto (fun k ↦ μ k / w k) atTop (𝓝 0)) :
    Continuous (fun p : ↥atomicCompactSet × ↥atomicCompactSet ↦ atomicKernel w μ p.1 p.2) := by
  rw [Metric.continuous_iff]
  rintro ⟨x, y⟩ ε hε
  rcases mem_atomicCompactSet_eq x with rfl | ⟨k, rfl⟩
  · rcases mem_atomicCompactSet_eq y with rfl | ⟨l, rfl⟩
    · rw [Metric.tendsto_atTop] at htend
      obtain ⟨N, hN⟩ := htend ε hε
      refine ⟨(1 / 2 : ℝ) ^ N, by positivity, ?_⟩
      rintro ⟨u, v⟩ huv
      have hu : dist u atomicZero < (1 / 2 : ℝ) ^ N :=
        (le_max_left _ _).trans_lt huv
      rw [atomicKernel_apply_zero_left, Real.dist_eq, sub_zero]
      rcases atomicZero_mem_ball_iff N hu with rfl | ⟨k, hkN, rfl⟩
      · simpa using hε
      · by_cases hv : atomicPt k = v
        · subst hv
          rw [atomicKernel_apply_pt_self, abs_of_nonneg (div_nonneg (hμ_nn k) (hw_pos k).le)]
          have hk := hN k hkN.le
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hμ_nn k) (hw_pos k).le)] at hk
          exact hk
        · rw [atomicKernel_apply_ne w μ hv, abs_zero]
          exact hε
    · refine ⟨min ((1 / 2 : ℝ) ^ (l + 2)) ((1 / 2 : ℝ) ^ l), by positivity, ?_⟩
      rintro ⟨u, v⟩ huv
      have hu : dist u atomicZero < (1 / 2 : ℝ) ^ l :=
        ((le_max_left _ _).trans_lt huv).trans_le (min_le_right _ _)
      have hv : dist v (atomicPt l) < (1 / 2 : ℝ) ^ (l + 2) :=
        ((le_max_right _ _).trans_lt huv).trans_le (min_le_left _ _)
      rw [atomicPt_eq_of_dist_lt hv]
      have hne : u ≠ atomicPt l := by
        rintro rfl
        rw [dist_atomicPt_zero] at hu
        exact hu.false
      rw [atomicKernel_apply_ne w μ hne, atomicKernel_apply_zero_left, dist_self]
      exact hε
  · rcases mem_atomicCompactSet_eq y with rfl | ⟨l, rfl⟩
    · refine ⟨min ((1 / 2 : ℝ) ^ (k + 2)) ((1 / 2 : ℝ) ^ k), by positivity, ?_⟩
      rintro ⟨u, v⟩ huv
      have hu : dist u (atomicPt k) < (1 / 2 : ℝ) ^ (k + 2) :=
        ((le_max_left _ _).trans_lt huv).trans_le (min_le_left _ _)
      have hv : dist v atomicZero < (1 / 2 : ℝ) ^ k :=
        ((le_max_right _ _).trans_lt huv).trans_le (min_le_right _ _)
      rw [atomicPt_eq_of_dist_lt hu]
      have hne : atomicPt k ≠ v := by
        rintro rfl
        rw [dist_atomicPt_zero] at hv
        exact hv.false
      rw [atomicKernel_apply_ne w μ hne, atomicKernel_apply_zero_right, dist_self]
      exact hε
    · refine ⟨min ((1 / 2 : ℝ) ^ (k + 2)) ((1 / 2 : ℝ) ^ (l + 2)), by positivity, ?_⟩
      rintro ⟨u, v⟩ huv
      have hu : dist u (atomicPt k) < (1 / 2 : ℝ) ^ (k + 2) :=
        ((le_max_left _ _).trans_lt huv).trans_le (min_le_left _ _)
      have hv : dist v (atomicPt l) < (1 / 2 : ℝ) ^ (l + 2) :=
        ((le_max_right _ _).trans_lt huv).trans_le (min_le_right _ _)
      rw [atomicPt_eq_of_dist_lt hu, atomicPt_eq_of_dist_lt hv, dist_self]
      exact hε

/-- Orthonormal basis functions `φ_j(x) = w_j⁻¹/² 1_{x = x_j}` for `L²(atomicMeasure w)`. -/
noncomputable def atomicPhi (w : ℕ → ℝ) (j : ℕ) (x : ↥atomicCompactSet) : ℝ := by
  classical
  exact if x = atomicPt j then (w j) ^ (-(1 / 2 : ℝ)) else 0

@[simp]
theorem atomicPhi_pt_self (w : ℕ → ℝ) (j : ℕ) :
    atomicPhi w j (atomicPt j) = (w j) ^ (-(1 / 2 : ℝ)) := by
  classical
  simp [atomicPhi]

@[simp]
theorem atomicPhi_pt_ne (w : ℕ → ℝ) {j k : ℕ} (hjk : k ≠ j) :
    atomicPhi w j (atomicPt k) = 0 := by
  classical
  simp [atomicPhi, hjk]

@[simp]
theorem atomicPhi_zero (w : ℕ → ℝ) (j : ℕ) :
    atomicPhi w j atomicZero = 0 := by
  classical
  simp [atomicPhi, (atomicPt_ne_zero j).symm]

theorem measurable_atomicPhi (m𝒳 : MeasurableSpace ↥atomicCompactSet)
    (hB : BorelSpace ↥atomicCompactSet) (w : ℕ → ℝ) (j : ℕ) : Measurable (atomicPhi w j) := by
  let _ := m𝒳
  let _ := hB
  classical
  exact Measurable.ite (measurableSet_singleton _) measurable_const measurable_const

theorem memLp_atomicPhi (m𝒳 : MeasurableSpace ↥atomicCompactSet)
    (hB : BorelSpace ↥atomicCompactSet) (w : ℕ → ℝ) (hw_nn : ∀ k, 0 ≤ w k) (hw_sum : HasSum w 1)
    (j : ℕ) : MemLp (atomicPhi w j) 2 (atomicMeasure m𝒳 w) := by
  let _ := m𝒳
  let _ := hB
  let _ := isProbabilityMeasure_atomicMeasure m𝒳 hw_nn hw_sum
  refine MemLp.of_bound (measurable_atomicPhi m𝒳 hB w j).aestronglyMeasurable
    |(w j) ^ (-(1 / 2 : ℝ))| (ae_of_all _ fun x ↦ ?_)
  classical
  rw [Real.norm_eq_abs]
  dsimp only [atomicPhi]
  split_ifs
  · exact le_rfl
  · simp

theorem integrable_atomicMeasure_of_bound (m𝒳 : MeasurableSpace ↥atomicCompactSet)
    (hB : BorelSpace ↥atomicCompactSet) {w : ℕ → ℝ} (hw_nn : ∀ k, 0 ≤ w k) (hw_sum : HasSum w 1)
    {f : ↥atomicCompactSet → ℝ} {C : ℝ} (hf_bd : ∀ x, |f x| ≤ C) :
    Integrable f (atomicMeasure m𝒳 w) ∧
      ∫ x, f x ∂(atomicMeasure m𝒳 w) = ∑' k, w k * f (atomicPt k) := by
  let _ := m𝒳
  let _ := hB
  have hc : ∀ k : ℕ, ENNReal.ofReal (w k) ≠ ⊤ := fun _ ↦ ENNReal.ofReal_ne_top
  have hsum : Summable (fun k : ℕ ↦ (ENNReal.ofReal (w k)).toReal * ‖f (atomicPt k)‖) := by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
      (fun k ↦ ?_) (hw_sum.summable.mul_left C)
    rw [ENNReal.toReal_ofReal (hw_nn k), Real.norm_eq_abs, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hf_bd _) (hw_nn k)
  refine ⟨integrable_sum_dirac hc hsum, ?_⟩
  rw [atomicMeasure, integral_sum_dirac hc]
  refine tsum_congr fun k ↦ ?_
  rw [ENNReal.toReal_ofReal (hw_nn k), smul_eq_mul]

/-- Complete `HasMercerDecomposition` for the atomic Mercer model on `↥atomicCompactSet`. -/
noncomputable def atomicMercerDecomposition (m𝒳 : MeasurableSpace ↥atomicCompactSet)
    (hB : BorelSpace ↥atomicCompactSet) (w μ : ℕ → ℝ) (hw_pos : ∀ k, 0 < w k)
    (hw_sum : HasSum w 1) (hμ_nn : ∀ k, 0 ≤ μ k) (hμ_anti : Antitone μ) (hμ_pos : 0 < μ 0)
    (htend : Tendsto (fun k ↦ μ k / w k) atTop (𝓝 0)) :
    let _ := m𝒳
    let hk := posSemidef_atomicKernel w μ (fun k ↦ (hw_pos k).le) hμ_nn
    let _ := hk.rkhs
    HasMercerDecomposition (atomicMeasure m𝒳 w) hk.KolmogorovSpace := by
  let _ := m𝒳
  let _ := hB
  intro _ hk _
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ (hw_pos k).le
  let _ := isProbabilityMeasure_atomicMeasure m𝒳 hw_nn hw_sum
  have hdiag_bd : ∃ C : ℝ, ∀ x : ↥atomicCompactSet, |atomicKernel w μ x x| ≤ C := by
    have hlim := Metric.tendsto_atTop.mp htend 1 zero_lt_one
    obtain ⟨N, hN⟩ := hlim
    let M : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
      (fun k ↦ μ k / w k) + 1
    refine ⟨max M 1, fun x ↦ ?_⟩
    rcases mem_atomicCompactSet_eq x with rfl | ⟨k, rfl⟩
    · simp
    · rw [atomicKernel_apply_pt_self, abs_of_nonneg (div_nonneg (hμ_nn k) (hw_nn k))]
      by_cases hkN : k < N + 1
      · exact (le_add_of_le_of_nonneg (Finset.le_sup' (fun j ↦ μ j / w j)
          (Finset.mem_range.mpr hkN)) zero_le_one).trans (le_max_left _ _)
      · have hk_ge : N ≤ k := by omega
        have h := hN k hk_ge
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hμ_nn k) (hw_nn k))] at h
        exact h.le.trans (le_max_right _ _)
  have hint_diag : Integrable (fun x : ↥atomicCompactSet ↦
      RKHS.kernel hk.KolmogorovSpace x x 1) (atomicMeasure m𝒳 w) := by
    obtain ⟨C, hC⟩ := hdiag_bd
    have heq : (fun x : ↥atomicCompactSet ↦ RKHS.kernel hk.KolmogorovSpace x x 1) =
        fun x ↦ atomicKernel w μ x x := funext fun x ↦ hk.rkhs_kernel_one x x
    rw [heq]
    exact (integrable_atomicMeasure_of_bound m𝒳 hB hw_nn hw_sum hC).1
  have hmem : ∀ j, MemLp (atomicPhi w j) 2 (atomicMeasure m𝒳 w) :=
    memLp_atomicPhi m𝒳 hB w hw_nn hw_sum
  have horth : Orthonormal ℝ (fun j ↦ (hmem j).toLp (atomicPhi w j)) := by
    rw [orthonormal_iff_ite]
    intro j k
    rw [L2.inner_def]
    have hae : (fun x ↦ ⟪(hmem j).toLp (atomicPhi w j) x,
          (hmem k).toLp (atomicPhi w k) x⟫_ℝ) =ᵐ[atomicMeasure m𝒳 w]
        fun x ↦ atomicPhi w j x * atomicPhi w k x := by
      filter_upwards [(hmem j).coeFn_toLp, (hmem k).coeFn_toLp] with x hj hk'
      rw [hj, hk', RCLike.inner_apply, conj_trivial, mul_comm]
    rw [integral_congr_ae hae]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      have hbd : ∀ x, |atomicPhi w j x * atomicPhi w j x| ≤ (w j)⁻¹ := fun x ↦ by
        rcases mem_atomicCompactSet_eq x with rfl | ⟨m, rfl⟩
        · simp [inv_nonneg.mpr (hw_nn j)]
        · by_cases hmj : m = j
          · subst hmj
            rw [atomicPhi_pt_self, abs_mul, ← sq,
              abs_of_nonneg (Real.rpow_nonneg (hw_nn m) _),
              ← Real.rpow_natCast, ← Real.rpow_mul (hw_nn m)]
            norm_num
            rw [Real.rpow_neg_one]
          · simp [atomicPhi_pt_ne w hmj, inv_nonneg.mpr (hw_nn j)]
      have hint_eq := (integrable_atomicMeasure_of_bound m𝒳 hB hw_nn hw_sum
        (f := fun x ↦ atomicPhi w j x * atomicPhi w j x) hbd).2
      rw [hint_eq, tsum_eq_single j]
      · simp only [atomicPhi_pt_self]
        rw [← Real.rpow_add (hw_pos j)]
        norm_num
        rw [Real.rpow_neg_one, mul_inv_cancel₀ (hw_pos j).ne']
      · intro m hm; simp [atomicPhi_pt_ne w hm]
    · simp only [hjk, ↓reduceIte]
      have hzero : (fun x ↦ atomicPhi w j x * atomicPhi w k x) = fun _ ↦ 0 := by
        ext x
        rcases mem_atomicCompactSet_eq x with rfl | ⟨m, rfl⟩
        · simp
        · by_cases hmj : m = j
          · subst hmj; rw [atomicPhi_pt_ne w hjk, mul_zero]
          · simp [atomicPhi_pt_ne w hmj]
      rw [hzero, integral_zero]
  have hcomp : (Submodule.span ℝ (Set.range fun j ↦ (hmem j).toLp (atomicPhi w j)))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro g hg
    have hg_zero : ∀ j : ℕ,
        ⟪(hmem j).toLp (atomicPhi w j), g⟫_ℝ = 0 := fun j ↦
      (Submodule.mem_orthogonal _ g).mp hg _ (Submodule.subset_span ⟨j, rfl⟩)
    have hpt_zero : ∃ S : Set ↥atomicCompactSet, atomicMeasure m𝒳 w Sᶜ = 0 ∧
        ∀ x ∈ S, g x = 0 := by
      let S : Set ↥atomicCompactSet :=
        {x | ∀ j, (hmem j).toLp (atomicPhi w j) x = atomicPhi w j x}
      have hSc : atomicMeasure m𝒳 w Sᶜ = 0 := by
        have hsub : Sᶜ = ⋃ j : ℕ, {x | (hmem j).toLp (atomicPhi w j) x ≠ atomicPhi w j x} := by
          ext x; simp [S]
        rw [hsub, measure_iUnion_null_iff]
        intro j
        exact ae_iff.mp (hmem j).coeFn_toLp
      have hgj : ∀ j : ℕ, (g : ↥atomicCompactSet → ℝ) (atomicPt j) = 0 := fun j ↦ by
        have hin := hg_zero j
        rw [L2.inner_def] at hin
        have hae : (fun x ↦ ⟪(hmem j).toLp (atomicPhi w j) x, g x⟫_ℝ) =ᵐ[atomicMeasure m𝒳 w]
            fun x ↦ atomicPhi w j x * g x := by
          filter_upwards [(hmem j).coeFn_toLp] with x hj
          rw [hj, RCLike.inner_apply, conj_trivial, mul_comm]
        rw [integral_congr_ae hae] at hin
        have hint : Integrable (fun x ↦ atomicPhi w j x * g x) (atomicMeasure m𝒳 w) := by
          refine ((hmem j).integrable_mul (Lp.memLp g)).congr ?_
          filter_upwards [(hmem j).coeFn_toLp] with x hj
          simp only [Pi.mul_apply]
        have hint' : Integrable (fun x ↦ atomicPhi w j x * g x)
            (Measure.sum fun k : ℕ ↦ ENNReal.ofReal (w k) • Measure.dirac (atomicPt k)) := hint
        have hin' : ∫ x, atomicPhi w j x * g x
            ∂(Measure.sum fun k : ℕ ↦ ENNReal.ofReal (w k) • Measure.dirac (atomicPt k)) = 0 := hin
        rw [integral_sum_measure hint'] at hin'
        have hsingle : ∀ k : ℕ, k ≠ j →
            ∫ x, atomicPhi w j x * g x ∂(ENNReal.ofReal (w k) • Measure.dirac (atomicPt k)) =
              0 := fun k hkj ↦ by
          rw [integral_smul_measure, integral_dirac, atomicPhi_pt_ne w hkj, zero_mul, smul_zero]
        rw [tsum_eq_single j hsingle, integral_smul_measure, integral_dirac,
          ENNReal.toReal_ofReal (hw_nn j), atomicPhi_pt_self, smul_eq_mul] at hin'
        have hw_half_pos : (0 : ℝ) < w j * (w j) ^ (-(1 / 2 : ℝ)) :=
          mul_pos (hw_pos j) (Real.rpow_pos_of_pos (hw_pos j) _)
        have hmul : (w j * (w j) ^ (-(1 / 2 : ℝ))) * g (atomicPt j) = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left hw_half_pos.ne'
      refine ⟨S ∩ {atomicZero}ᶜ, ?_, fun x hx ↦ ?_⟩
      · have hsub : (S ∩ {atomicZero}ᶜ)ᶜ ⊆ Sᶜ ∪ {atomicZero} := by
          intro x hx
          simp only [Set.mem_compl_iff, Set.mem_inter_iff, not_and, not_not, Set.mem_union,
            Set.mem_singleton_iff] at hx ⊢
          tauto
        exact measure_mono_null hsub (measure_union_null hSc (atomicMeasure_singleton_zero m𝒳 hB w))
      · rcases mem_atomicCompactSet_eq x with rfl | ⟨j, rfl⟩
        · exact False.elim (hx.2 rfl)
        · exact hgj j
    obtain ⟨S, hSc, hSg⟩ := hpt_zero
    apply MeasureTheory.Lp.ext
    have hae_S : ∀ᵐ x ∂atomicMeasure m𝒳 w, x ∈ S := hSc
    filter_upwards [hae_S, Lp.coeFn_zero ℝ 2 (atomicMeasure m𝒳 w)] with x hx hz
    simp [hSg x hx]
  refine
    { continuous_kernel := ?_
      integrable_diag := hint_diag
      μ := μ
      mu_nonneg := hμ_nn
      mu_antitone := hμ_anti
      mu_zero_pos := hμ_pos
      φ := atomicPhi w
      phi_measurable := measurable_atomicPhi m𝒳 hB w
      phi_memLp := hmem
      phi_orthonormal := horth
      phi_orthogonal_eq_bot := hcomp
      hasSum_kernel := ?_ }
  · have heq : (fun p : ↥atomicCompactSet × ↥atomicCompactSet ↦
        RKHS.kernel hk.KolmogorovSpace p.1 p.2 1) = fun p ↦ atomicKernel w μ p.1 p.2 := by
      ext p; exact hk.rkhs_kernel_one p.1 p.2
    rw [heq]
    exact continuous_atomicKernel w μ hw_pos hμ_nn htend
  · intro x y
    rw [hk.rkhs_kernel_one]
    rcases mem_atomicCompactSet_eq x with rfl | ⟨k, rfl⟩
    · simp only [atomicPhi_zero, mul_zero, zero_mul, atomicKernel_apply_zero_left]
      exact hasSum_zero
    · by_cases hxy : atomicPt k = y
      · subst hxy
        rw [atomicKernel_apply_pt_self]
        convert hasSum_single k
          (f := fun j : ℕ ↦ μ j * atomicPhi w j (atomicPt k) * atomicPhi w j (atomicPt k))
          (fun j hj ↦ by simp [atomicPhi_pt_ne w (Ne.symm hj)]) using 1
        simp only [atomicPhi_pt_self]
        rw [mul_assoc, ← Real.rpow_add (hw_pos k)]
        norm_num
        rw [Real.rpow_neg_one, div_eq_mul_inv]
      · rw [atomicKernel_apply_ne w μ hxy]
        have h0 : ∀ j : ℕ, μ j * atomicPhi w j (atomicPt k) * atomicPhi w j y = 0 := fun j ↦ by
          by_cases hjk : k = j
          · subst hjk
            rcases mem_atomicCompactSet_eq y with rfl | ⟨l, rfl⟩
            · simp
            · have hkl : l ≠ k := fun h ↦ hxy (by rw [h])
              simp [atomicPhi_pt_ne w hkl]
          · simp [atomicPhi_pt_ne w hjk]
        simp_rw [h0]
        exact hasSum_zero

end AtomicMercerBuilder

/-! ### Conditional Rademacher noise and random-design minimax witnesses -/

section RandomDesignNonVacuity

/-- Product probability space `Ω = Fin n → (↥atomicCompactSet × Bool)` with i.i.d. covariates `X`
and symmetric Rademacher conditional noise `ε` (`σ = 1`). -/
noncomputable def condRademacherMeasure (m𝒳 : MeasurableSpace ↥atomicCompactSet)
    (n : ℕ) (ρ : Measure ↥atomicCompactSet) :
    Measure (Fin n → ↥atomicCompactSet × Bool) :=
  let _ := m𝒳
  Measure.pi fun _ : Fin n ↦ ρ.prod coinMeasure

theorem isProbabilityMeasure_condRademacherMeasure (m𝒳 : MeasurableSpace ↥atomicCompactSet)
    (n : ℕ) (ρ : Measure ↥atomicCompactSet)
    [IsProbabilityMeasure ρ] : IsProbabilityMeasure (condRademacherMeasure m𝒳 n ρ) := by
  let _ := m𝒳
  let _ := isProbabilityMeasure_coinMeasure
  dsimp only [condRademacherMeasure]
  infer_instance

theorem condRademacherNoise_spec (m𝒳 : MeasurableSpace ↥atomicCompactSet)
    (hB : BorelSpace ↥atomicCompactSet) {n : ℕ} (hn : 0 < n) {w : ℕ → ℝ} (hw_nn : ∀ k, 0 ≤ w k)
    (hw_sum : HasSum w 1) :
    let _ := m𝒳
    let _ := hB
    let _ := isProbabilityMeasure_atomicMeasure m𝒳 hw_nn hw_sum
    let P := condRademacherMeasure m𝒳 n (atomicMeasure m𝒳 w)
    let _ := isProbabilityMeasure_condRademacherMeasure m𝒳 n (atomicMeasure m𝒳 w)
    let X : Fin n → (Fin n → ↥atomicCompactSet × Bool) → ↥atomicCompactSet :=
      fun i ω ↦ (ω i).1
    let ε : (Fin n → ↥atomicCompactSet × Bool) → Fin n → ℝ :=
      fun ω i ↦ if (ω i).2 then 1 else -1
    IsCondZeroMeanVarNoise P X ε 1 ∧
      (∀ i, Measure.map (X i) P = atomicMeasure m𝒳 w) ∧
      (∀ᵐ ω ∂P, Function.Injective (designMatrix (fun i ↦ X i ω)).mulVec) := by
  let _ := m𝒳
  let _ := hB
  let mBool : MeasurableSpace Bool := inferInstance
  let mΩ : MeasurableSpace (Fin n → ↥atomicCompactSet × Bool) := inferInstance
  let ρ := atomicMeasure m𝒳 w
  let _ := isProbabilityMeasure_atomicMeasure m𝒳 hw_nn hw_sum
  let _ := isProbabilityMeasure_coinMeasure
  let P := condRademacherMeasure m𝒳 n ρ
  let _ := isProbabilityMeasure_condRademacherMeasure m𝒳 n ρ
  let X : Fin n → (Fin n → ↥atomicCompactSet × Bool) → ↥atomicCompactSet :=
    fun i ω ↦ (ω i).1
  let ε : (Fin n → ↥atomicCompactSet × Bool) → Fin n → ℝ :=
    fun ω i ↦ if (ω i).2 then 1 else -1
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have hB_meas : ∀ i, Measurable (fun ω : Fin n → ↥atomicCompactSet × Bool ↦ (ω i).2) :=
    fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  have hε_meas : ∀ i, Measurable (fun ω ↦ ε ω i) := fun i ↦
    Measurable.ite ((measurableSet_singleton true).preimage (hB_meas i))
      measurable_const measurable_const
  have hindep : iIndepFun (fun i ω ↦ (X i ω, ε ω i)) P := by
    let φ : ↥atomicCompactSet × Bool → ↥atomicCompactSet × ℝ :=
      fun p ↦ (p.1, if p.2 then (1 : ℝ) else -1)
    have hφ : Measurable φ :=
      Measurable.prodMk measurable_fst (Measurable.ite
        ((measurableSet_singleton true).preimage measurable_snd)
        measurable_const measurable_const)
    exact ProbabilityTheory.iIndepFun_pi
      (X := fun _ : Fin n ↦ φ) (μ := fun _ : Fin n ↦ ρ.prod coinMeasure)
      (fun _ ↦ hφ.aemeasurable)
  have hmem : ∀ i, MemLp (fun ω ↦ ε ω i) 2 P := fun i ↦
    MemLp.of_bound (hε_meas i).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; dsimp only [ε]; split_ifs <;> norm_num)
  have hX_dist : ∀ i, Measure.map (X i) P = ρ := fun i ↦ by
    dsimp only [P, condRademacherMeasure]
    have heval := (MeasureTheory.measurePreserving_eval
      (fun _ : Fin n ↦ ρ.prod coinMeasure) i).map_eq
    calc Measure.map (X i) (Measure.pi fun _ : Fin n ↦ ρ.prod coinMeasure)
        = Measure.map (Prod.fst ∘ Function.eval i)
            (Measure.pi fun _ : Fin n ↦ ρ.prod coinMeasure) := rfl
      _ = Measure.map Prod.fst
            (Measure.map (Function.eval i) (Measure.pi fun _ : Fin n ↦ ρ.prod coinMeasure)) :=
          (Measure.map_map measurable_fst (measurable_pi_apply i)).symm
      _ = Measure.map Prod.fst (ρ.prod coinMeasure) := by rw [heval]
      _ = ρ := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hB_dist : ∀ i, Measure.map (fun ω ↦ (ω i).2) P = coinMeasure := fun i ↦ by
    dsimp only [P, condRademacherMeasure]
    have heval := (MeasureTheory.measurePreserving_eval
      (fun _ : Fin n ↦ ρ.prod coinMeasure) i).map_eq
    calc Measure.map (fun ω ↦ (ω i).2) (Measure.pi fun _ : Fin n ↦ ρ.prod coinMeasure)
        = Measure.map (Prod.snd ∘ Function.eval i)
            (Measure.pi fun _ : Fin n ↦ ρ.prod coinMeasure) := rfl
      _ = Measure.map Prod.snd
            (Measure.map (Function.eval i) (Measure.pi fun _ : Fin n ↦ ρ.prod coinMeasure)) :=
          (Measure.map_map measurable_snd (measurable_pi_apply i)).symm
      _ = Measure.map Prod.snd (ρ.prod coinMeasure) := by rw [heval]
      _ = coinMeasure := by rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hIndep_BX : ∀ i, (fun ω ↦ (ω i).2) ⟂ᵢ[P] X i := fun i ↦ by
    rw [indepFun_iff_map_prod_eq_prod_map_map (hB_meas i).aemeasurable (hX_meas i).aemeasurable]
    have heval := (MeasureTheory.measurePreserving_eval
      (fun _ : Fin n ↦ ρ.prod coinMeasure) i).map_eq
    have hcomp : (fun ω : Fin n → ↥atomicCompactSet × Bool ↦ ((ω i).2, X i ω)) =
        Prod.swap ∘ Function.eval i := rfl
    have hmap_swap : Measure.map (fun ω ↦ ((ω i).2, X i ω)) P =
        Measure.map Prod.swap
          (Measure.map (Function.eval i) (Measure.pi fun _ : Fin n ↦ ρ.prod coinMeasure)) := by
      dsimp only [P, condRademacherMeasure]
      rw [hcomp, Measure.map_map measurable_swap (measurable_pi_apply i)]
    rw [hmap_swap, heval, Measure.prod_swap, hB_dist i, hX_dist i]
  have hcond_zero : ∀ i,
      P[fun ω ↦ ε ω i | MeasurableSpace.comap (X i) m𝒳] =ᵐ[P] 0 := fun i ↦ by
    have hle1 : MeasurableSpace.comap (fun ω : Fin n → ↥atomicCompactSet × Bool ↦ (ω i).2)
        mBool ≤ mΩ := (hB_meas i).comap_le
    have hle2 : MeasurableSpace.comap (X i) m𝒳 ≤ mΩ := (hX_meas i).comap_le
    let g : Bool → ℝ := fun b ↦ if b then 1 else -1
    have hg : Measurable g := measurable_of_countable g
    have hsm : StronglyMeasurable[
        MeasurableSpace.comap (fun ω : Fin n → ↥atomicCompactSet × Bool ↦ (ω i).2) mBool]
        (fun ω ↦ ε ω i) := by
      have hmeas : Measurable[
          MeasurableSpace.comap (fun ω : Fin n → ↥atomicCompactSet × Bool ↦ (ω i).2) mBool]
          (fun ω ↦ ε ω i) :=
        hg.comp (comap_measurable (f := fun ω : Fin n → ↥atomicCompactSet × Bool ↦ (ω i).2))
      exact hmeas.stronglyMeasurable
    have hce := condExp_indep_eq hle1 hle2 hsm (hIndep_BX i)
    have hint : ∫ ω, ε ω i ∂P = 0 := by
      have h1 : (fun ω ↦ ε ω i) = fun ω ↦ g ((ω i).2) := rfl
      rw [h1, ← integral_map (hB_meas i).aemeasurable hg.aestronglyMeasurable,
        hB_dist i, integral_coinMeasure]
      norm_num [g]
    refine hce.trans (ae_of_all _ fun ω ↦ ?_)
    simp [hint]
  have hcond_sq : ∀ i,
      P[fun ω ↦ ε ω i ^ 2 | MeasurableSpace.comap (X i) m𝒳] =ᵐ[P]
        fun _ ↦ (1 : ℝ) ^ 2 := fun i ↦ by
    have h1 : (fun ω ↦ ε ω i ^ 2) = fun _ ↦ (1 : ℝ) ^ 2 := by
      ext ω; dsimp only [ε]; split_ifs <;> norm_num
    have hmX : MeasurableSpace.comap (X i) m𝒳 ≤ mΩ := (hX_meas i).comap_le
    rw [h1, condExp_const hmX]
  have hX_full : ∀ᵐ ω ∂P, Function.Injective (designMatrix (fun i ↦ X i ω)).mulVec := by
    let i₀ : Fin n := ⟨0, hn⟩
    have hnull : P {ω | X i₀ ω = atomicZero} = 0 := by
      have hpre : {ω | X i₀ ω = atomicZero} = X i₀ ⁻¹' {atomicZero} := rfl
      rw [hpre, ← Measure.map_apply (hX_meas i₀) (measurableSet_singleton _), hX_dist i₀,
        atomicMeasure_singleton_zero m𝒳 hB w]
    have hae : ∀ᵐ ω ∂P, X i₀ ω ≠ atomicZero := ae_iff.mpr (by
      simpa only [not_not] using hnull)
    filter_upwards [hae] with ω hω
    intro v w hvw
    have h0 := congrFun hvw i₀
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue, designMatrix_apply] at h0
    have hne : ((X i₀ ω : EuclideanSpace ℝ (Fin 1)) 0) ≠ 0 := fun hz ↦ hω (Subtype.ext (by
      ext j
      fin_cases j
      exact hz))
    ext j
    fin_cases j
    exact mul_left_cancel₀ hne h0
  exact ⟨⟨zero_le_one, hX_meas, hε_meas, hindep, hmem, hcond_zero, hcond_sq⟩, hX_dist, hX_full⟩

private lemma hasSum_inv_mul_succ :
    HasSum (fun k : ℕ ↦ (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹) 1 := by
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ =
      1 - ((N : ℝ) + 1)⁻¹ := fun N ↦ by
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by positivity)]
  simp_rw [hpart]
  have ht : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa only [sub_zero] using tendsto_const_nhds.sub ht

private lemma polynomial_atomic_has_rate_and_nonvacuity (m𝒳 : MeasurableSpace ↥atomicCompactSet)
    (hB : BorelSpace ↥atomicCompactSet) :
    let _ := m𝒳
    let _ := hB
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H ↥atomicCompactSet ℝ) (M : HasMercerDecomposition (atomicMeasure m𝒳
        (fun k : ℕ ↦ (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹)) H)
      (X : Fin 3 → Ω → ↥atomicCompactSet) (ε : Ω → Fin 3 → ℝ)
      (fStar : ↥atomicCompactSet → ℝ),
      IsCondZeroMeanVarNoise P X ε 1 ∧
        (∀ i, Measure.map (X i) P = atomicMeasure m𝒳
          (fun k : ℕ ↦ (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹)) ∧
        (∀ᵐ ω ∂P, Function.Injective (designMatrix (fun i ↦ X i ω)).mulVec) ∧
        Integrable (fun x : ↥atomicCompactSet ↦ ‖(x : EuclideanSpace ℝ (Fin 1))‖ ^ 2)
          (atomicMeasure m𝒳 (fun k : ℕ ↦ (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹)) ∧
        (∀ j : ℕ, 1 * ((j : ℝ) + 1) ^ (-2 * (2 : ℝ)) ≤ M.μ j ∧
          M.μ j ≤ 1 * ((j : ℝ) + 1) ^ (-2 * (2 : ℝ))) ∧
        fStar ∈ adaptiveModelClass H (atomicMeasure m𝒳
          (fun k : ℕ ↦ (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹)) ∧
        (∃ αStar : EuclideanSpace ℝ (Fin 1), αStar ≠ 0 ∧ ∃ gStar ∈ rkhsUnitBall H,
          gStar ≠ 0 ∧ ∀ x, fStar x = ⟪(x : EuclideanSpace ℝ (Fin 1)), αStar⟫_ℝ + gStar x) ∧
        let _ := isProbabilityMeasure_atomicMeasure m𝒳
          (w := fun k : ℕ ↦ (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹)
          (fun _ ↦ by positivity) hasSum_inv_mul_succ
        let hX2 := integrable_norm_sq_atomicMeasure m𝒳 hB
          (w := fun k : ℕ ↦ (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹)
          (fun _ ↦ by positivity) hasSum_inv_mul_succ
        let _ : CompactSpace ↥atomicCompactSet :=
          isCompact_iff_compactSpace.mp isCompact_atomicCompactSet
        projLinearOrthL2 hX2 ((memLp_rkhs_of_mercer M (RKHS.kerFun H (atomicPt 0)
          ((Real.sqrt (M.μ 0 / (((0 : ℝ) + 1) * ((0 : ℝ) + 2))⁻¹))⁻¹))).toLp _) ≠ 0 := by
  let _ := m𝒳
  let _ := hB
  let w : ℕ → ℝ := fun k ↦ (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹
  let μ : ℕ → ℝ := fun j ↦ ((j : ℝ) + 1) ^ (-4 : ℝ)
  have hw_pos : ∀ k, 0 < w k := fun k ↦ by dsimp only [w]; positivity
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ (hw_pos k).le
  have hμ_nn : ∀ j, 0 ≤ μ j := fun j ↦ by dsimp only [μ]; positivity
  have hμ_anti : Antitone μ := fun i j hij ↦ by
    dsimp only [μ]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
      (by norm_num)
  have hμ_pos : 0 < μ 0 := by dsimp only [μ]; norm_num
  have htend : Tendsto (fun k ↦ μ k / w k) atTop (𝓝 0) := by
    have hbd : ∀ k : ℕ, ‖μ k / w k‖ ≤ 2 * ((k : ℝ) + 1) ^ (-2 : ℝ) := fun k ↦ by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (k : ℝ) + 2 ≤ 2 * ((k : ℝ) + 1) := by
        linarith [show (0 : ℝ) ≤ k from by positivity]
      have heq : μ k / w k = ((k : ℝ) + 1) ^ (-4 : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
        simp [μ, w, div_eq_mul_inv]
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hμ_nn k) (hw_nn k)), heq]
      have hstep : ((k : ℝ) + 1) ^ (-4 : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤
          ((k : ℝ) + 1) ^ (-4 : ℝ) * (2 * ((k : ℝ) + 1) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ ((k : ℝ) + 1) * (2 * ((k : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hk2 hk1.le
          _ = 2 * ((k : ℝ) + 1) ^ 2 := by ring
      have hpow_simp : ((k : ℝ) + 1) ^ (-4 : ℝ) * (2 * ((k : ℝ) + 1) ^ 2) =
          2 * ((k : ℝ) + 1) ^ (-2 : ℝ) := by
        rw [← Real.rpow_natCast ((k : ℝ) + 1) 2]
        calc ((k : ℝ) + 1) ^ (-4 : ℝ) * (2 * ((k : ℝ) + 1) ^ (2 : ℝ))
            = 2 * (((k : ℝ) + 1) ^ (-4 : ℝ) * ((k : ℝ) + 1) ^ (2 : ℝ)) := by ring
          _ = 2 * ((k : ℝ) + 1) ^ (-2 : ℝ) := by rw [← Real.rpow_add hk1]; norm_num
      exact hstep.trans_eq hpow_simp
    have ht2 : Tendsto (fun k : ℕ ↦ 2 * ((k : ℝ) + 1) ^ (-2 : ℝ)) atTop (𝓝 0) := by
      have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      simpa only [Function.comp_def, mul_zero] using ht.const_mul 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht2
      (Eventually.of_forall fun k ↦ div_nonneg (hμ_nn k) (hw_nn k))
      (Eventually.of_forall fun k ↦ (le_abs_self _).trans (hbd k))
  let _ := isProbabilityMeasure_atomicMeasure m𝒳 hw_nn hasSum_inv_mul_succ
  let _ : CompactSpace ↥atomicCompactSet := isCompact_iff_compactSpace.mp isCompact_atomicCompactSet
  let hk := posSemidef_atomicKernel w μ hw_nn hμ_nn
  let _ := hk.rkhs
  let M := atomicMercerDecomposition m𝒳 hB w μ hw_pos hasSum_inv_mul_succ
    hμ_nn hμ_anti hμ_pos htend
  have hM_mu : M.μ = μ := rfl
  obtain ⟨hcond, hX_dist, hX_full⟩ :=
    condRademacherNoise_spec m𝒳 hB (n := 3) (by decide : 0 < 3) hw_nn
      hasSum_inv_mul_succ
  let _ := isProbabilityMeasure_condRademacherMeasure m𝒳 3 (atomicMeasure m𝒳 w)
  let X : Fin 3 → (Fin 3 → ↥atomicCompactSet × Bool) → ↥atomicCompactSet := fun i ω ↦ (ω i).1
  let ε : (Fin 3 → ↥atomicCompactSet × Bool) → Fin 3 → ℝ := fun ω i ↦ if (ω i).2 then 1 else -1
  let αStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  let c : ℝ := (Real.sqrt (M.μ 0 / w 0))⁻¹
  let gStar : hk.KolmogorovSpace := RKHS.kerFun hk.KolmogorovSpace (atomicPt 0) c
  have hdiag0 : RKHS.kernel hk.KolmogorovSpace (atomicPt 0) (atomicPt 0) 1 = M.μ 0 / w 0 := by
    rw [hk.rkhs_kernel_one, atomicKernel_apply_pt_self, hM_mu]
  have hc_pos : 0 < c := by
    dsimp only [c]
    rw [hM_mu]
    positivity
  have hg_norm : ‖gStar‖ ^ 2 = 1 := by
    have heq : gStar = c • RKHS.kerFun hk.KolmogorovSpace (atomicPt 0) 1 := by
      dsimp only [gStar]; rw [← map_smul, smul_eq_mul, mul_one]
    rw [heq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hkn : ‖RKHS.kerFun hk.KolmogorovSpace (atomicPt 0) 1‖ ^ 2 = M.μ 0 / w 0 := by
      rw [← hdiag0, hk.rkhs_kerFun_one]
      simp [hk.rkhs_kernel_one]
    rw [hkn, hM_mu]
    have hmw : 0 < μ 0 / w 0 := div_pos hμ_pos (hw_pos 0)
    calc c ^ 2 * (μ 0 / w 0)
        = ((Real.sqrt (μ 0 / w 0))⁻¹) ^ 2 * (μ 0 / w 0) := by
          dsimp only [c]; rw [hM_mu]
      _ = 1 := by
          rw [inv_pow, Real.sq_sqrt hmw.le, inv_mul_cancel₀ hmw.ne']
  have hg_mem : gStar ∈ rkhsUnitBall hk.KolmogorovSpace := by
    rw [mem_rkhsUnitBall_iff]
    exact hg_norm.le
  have hg_ne : gStar ≠ 0 := fun h0 ↦ by
    simp [h0] at hg_norm
  have hα_ne : αStar ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrArg WithLp.ofLp h0) 0
    simp [αStar] at h
  have hf_mem : (fun x : ↥atomicCompactSet ↦
        ⟪(x : EuclideanSpace ℝ (Fin 1)), αStar⟫_ℝ + gStar x) ∈
      adaptiveModelClass hk.KolmogorovSpace (atomicMeasure m𝒳 w) := by
    have hX2 := integrable_norm_sq_atomicMeasure m𝒳 hB hw_nn hasSum_inv_mul_succ
    exact ⟨memLp_linear_of_integrable_sq hX2 αStar |>.add (memLp_rkhs_of_mercer M gStar),
      αStar, gStar, hg_mem, fun _ ↦ rfl⟩
  refine ⟨Fin 3 → ↥atomicCompactSet × Bool, inferInstance,
    condRademacherMeasure m𝒳 3 (atomicMeasure m𝒳 w), inferInstance,
    hk.KolmogorovSpace, inferInstance, inferInstance, inferInstance, hk.rkhs,
    M, X, ε, fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin 1)), αStar⟫_ℝ + gStar x,
    hcond, hX_dist, hX_full, integrable_norm_sq_atomicMeasure m𝒳 hB hw_nn hasSum_inv_mul_succ,
    fun j ↦ ?_, hf_mem, ⟨αStar, hα_ne, gStar, hg_mem, hg_ne, fun _ ↦ rfl⟩, ?_⟩
  · rw [hM_mu]
    norm_num [μ]
  · intro hX2 _ hzero
    have hproj_eq : (memLp_rkhs_of_mercer M gStar).toLp ⇑gStar ∈ linearSpanL2 hX2 := by
      rw [← Submodule.starProjection_eq_self_iff (K := linearSpanL2 hX2)]
      have h1 : projLinearOrthL2 hX2 ((memLp_rkhs_of_mercer M gStar).toLp ⇑gStar) = 0 := by
        dsimp only [gStar, c, w]
        norm_num at hzero ⊢
        exact hzero
      rw [projLinearOrthL2_eq_one_sub, sub_apply, one_apply_eq_self, sub_eq_zero] at h1
      exact h1.symm
    obtain ⟨β, hβ⟩ := hproj_eq
    have hae : (fun x : ↥atomicCompactSet ↦ ⟪(x : EuclideanSpace ℝ (Fin 1)), β⟫_ℝ)
        =ᵐ[atomicMeasure m𝒳 w] ⇑gStar := by
      have h1 : (fun x : ↥atomicCompactSet ↦ ⟪(x : EuclideanSpace ℝ (Fin 1)), β⟫_ℝ)
          =ᵐ[atomicMeasure m𝒳 w] ((memLp_linear_of_integrable_sq hX2 β).toLp _) :=
        ((memLp_linear_of_integrable_sq hX2 β).coeFn_toLp).symm
      have h2 := (memLp_rkhs_of_mercer M gStar).coeFn_toLp
      change ((memLp_linear_of_integrable_sq hX2 β).toLp _) =
        (memLp_rkhs_of_mercer M gStar).toLp ⇑gStar at hβ
      rw [hβ] at h1
      exact h1.trans h2
    have hpt1 : atomicMeasure m𝒳 w {atomicPt 1} ≠ 0 := by
      rw [atomicMeasure, Measure.sum_apply _ (measurableSet_singleton _)]
      have hle := le_tsum (f := fun k : ℕ ↦
        ((ENNReal.ofReal (w k) • Measure.dirac (atomicPt k)) {atomicPt 1})) 1
      have hpos1 : 0 < (ENNReal.ofReal (w 1) • Measure.dirac (atomicPt 1)) {atomicPt 1} := by
        simp [hw_pos 1]
      exact (lt_of_lt_of_le hpos1 hle).ne'
    have hpt0 : atomicMeasure m𝒳 w {atomicPt 0} ≠ 0 := by
      rw [atomicMeasure, Measure.sum_apply _ (measurableSet_singleton _)]
      have hle := le_tsum (f := fun k : ℕ ↦
        ((ENNReal.ofReal (w k) • Measure.dirac (atomicPt k)) {atomicPt 0})) 0
      have hpos0 : 0 < (ENNReal.ofReal (w 0) • Measure.dirac (atomicPt 0)) {atomicPt 0} := by
        simp [hw_pos 0]
      exact (lt_of_lt_of_le hpos0 hle).ne'
    have heval_eq : ∀ k : ℕ, atomicMeasure m𝒳 w {atomicPt k} ≠ 0 →
        ⟪((atomicPt k : ↥atomicCompactSet) : EuclideanSpace ℝ (Fin 1)), β⟫_ℝ = gStar (atomicPt k) :=
      fun k hk_ne ↦ by
        by_contra hne
        have hsub : ({atomicPt k} : Set ↥atomicCompactSet) ⊆
            {x : ↥atomicCompactSet | ⟪(x : EuclideanSpace ℝ (Fin 1)), β⟫_ℝ ≠ gStar x} := by
          intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hne
        exact hk_ne (measure_mono_null hsub (ae_iff.mp hae))
    have h1 := heval_eq 1 hpt1
    have h0 := heval_eq 0 hpt0
    have hg_eq : gStar = c • RKHS.kerFun hk.KolmogorovSpace (atomicPt 0) 1 := by
      dsimp only [gStar]; rw [← map_smul, smul_eq_mul, mul_one]
    have hg1 : gStar (atomicPt 1) = 0 := by
      rw [hg_eq, RKHS.coe_smul, Pi.smul_apply, RKHS.kerFun_apply, hk.rkhs_kernel_one,
        atomicKernel_apply_ne w μ (by simp), smul_zero]
    have hg0 : gStar (atomicPt 0) = c * (M.μ 0 / w 0) := by
      rw [hg_eq, RKHS.coe_smul, Pi.smul_apply, RKHS.kerFun_apply, hk.rkhs_kernel_one,
        atomicKernel_apply_pt_self, smul_eq_mul, hM_mu]
    have hβ0 : β 0 = 0 := by
      simp only [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        RCLike.inner_apply, conj_trivial] at h1
      rw [show ((atomicPt 1 : ↥atomicCompactSet) : EuclideanSpace ℝ (Fin 1)) 0 = (1 / 2 : ℝ) ^ 1
        from atomicVec_coord 1, hg1] at h1
      nlinarith
    have h0' : 0 = c * (M.μ 0 / w 0) := by
      simp only [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        RCLike.inner_apply, conj_trivial, hβ0, zero_mul, hg0] at h0
      exact h0
    have hpos_rhs : 0 < c * (M.μ 0 / w 0) := by
      rw [hM_mu]; exact mul_pos hc_pos (div_pos hμ_pos (hw_pos 0))
    linarith

/-- Intended-domain joint non-vacuity for random-design oracle inequalities and polynomial /
Sobolev minimax rate theorems (`krr_random_predRisk_le`, `akrr_random_predRisk_le`,
`akrrRidge_random_predRisk_le`, `akrr_random_predRisk_adaptiveModelClass_le`,
`akrr_random_predRisk_polynomial_rate`, `akrr_random_predRisk_sobolev_rate`), exposing the
two-sided polynomial Mercer spectrum bounds and quantifying `C₂ > 0` uniformly before `∀ n`. -/
theorem randomDesign_polynomial_joint_nonvacuity :
    ∃ (𝒳 : Set (EuclideanSpace ℝ (Fin 1))) (_ : MeasurableSpace ↥𝒳) (_ : BorelSpace ↥𝒳)
      (ρ : Measure ↥𝒳) (_ : IsProbabilityMeasure ρ)
      (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H ↥𝒳 ℝ) (M : HasMercerDecomposition ρ H)
      (fStar : ↥𝒳 → ℝ)
      (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin 1))‖ ^ 2) ρ),
      (∀ j : ℕ, 1 * ((j : ℝ) + 1) ^ (-2 * (2 : ℝ)) ≤ M.μ j ∧
        M.μ j ≤ 1 * ((j : ℝ) + 1) ^ (-2 * (2 : ℝ))) ∧
        fStar ∈ adaptiveModelClass H ρ ∧
        (∃ αStar : EuclideanSpace ℝ (Fin 1), αStar ≠ 0 ∧ ∃ gStar ∈ rkhsUnitBall H,
          gStar ≠ 0 ∧ ∀ x, fStar x = ⟪(x : EuclideanSpace ℝ (Fin 1)), αStar⟫_ℝ + gStar x) ∧
        ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (n : ℕ) (hn : 0 < n),
          ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
            (X : Fin n → Ω → ↥𝒳) (ε : Ω → Fin n → ℝ),
            IsCondZeroMeanVarNoise P X ε 1 ∧ (∀ i, Measure.map (X i) P = ρ) ∧
              (∀ᵐ ω ∂P, Function.Injective (designMatrix (fun i ↦ X i ω)).mulVec) ∧
              (∀ {mu lam : ℝ}, 0 < mu → 0 < lam →
                predRisk P X (fun ω ↦ akrrPred H (fun i ↦ X i ω)
                    (fun i ↦ fStar (X i ω) + ε ω i) lam) fStar ≤
                  (⨅ p : EuclideanSpace ℝ (Fin 1) × H,
                    predRisk P X (fun _ x ↦ ⟪(x : EuclideanSpace ℝ (Fin 1)), p.1⟫_ℝ + p.2 x)
                      fStar + lam * ‖p.2‖ ^ 2) +
                    1 ^ 2 * ((1 : ℝ) / (n : ℝ) + kernelComplexity n M.μ lam ^ 2 / lam) ∧
                predRisk P X (fun ω ↦ akrrRidgePred H (fun i ↦ X i ω)
                    (fun i ↦ fStar (X i ω) + ε ω i) mu lam) fStar ≤
                  (⨅ p : EuclideanSpace ℝ (Fin 1) × H,
                    predRisk P X (fun _ x ↦ ⟪(x : EuclideanSpace ℝ (Fin 1)), p.1⟫_ℝ + p.2 x)
                      fStar + mu * ‖p.1‖ ^ 2 + lam * ‖p.2‖ ^ 2) +
                    1 ^ 2 * ((n : ℝ)⁻¹ * ∑ j : Fin 1, sortedEig (popCovMatrix_isSymm hX2) j /
                      (sortedEig (popCovMatrix_isSymm hX2) j + mu) +
                      kernelComplexity n M.μ lam ^ 2 / lam)) ∧
              (let δn := criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos;
                predRisk P X (fun ω ↦ akrrPred H (fun i ↦ X i ω)
                    (fun i ↦ fStar (X i ω) + ε ω i) δn) fStar ≤
                  (1 + 1 ^ 2) * C₂ * (n : ℝ) ^ (-(4 / 5 : ℝ)) +
                    1 ^ 2 * ((1 : ℝ) / (n : ℝ))) := by
  let m𝒳 : MeasurableSpace ↥atomicCompactSet := borel ↥atomicCompactSet
  let hB : BorelSpace ↥atomicCompactSet := ⟨rfl⟩
  let _ := m𝒳
  let _ := hB
  let w : ℕ → ℝ := fun k : ℕ ↦ (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹
  have hw_nn : ∀ k, 0 ≤ w k := fun _ ↦ by dsimp only [w]; positivity
  obtain ⟨_, _, _, _, H, h1, h2, h3, h4, M, _, _, fStar,
    _, _, _, hX2, hμ_bd, hf_mem, hsig, _⟩ :=
    polynomial_atomic_has_rate_and_nonvacuity m𝒳 hB
  let ρ := atomicMeasure m𝒳 w
  let _ := isProbabilityMeasure_atomicMeasure m𝒳 hw_nn hasSum_inv_mul_succ
  obtain ⟨C₂, hC₂, hpoly⟩ := akrr_random_predRisk_polynomial_rate (β := 2) (c₁ := 1) (c₂ := 1)
    (by norm_num) zero_lt_one le_rfl
  refine ⟨atomicCompactSet, m𝒳, hB, ρ, inferInstance,
    H, h1, h2, h3, h4, M, fStar, hX2, hμ_bd, hf_mem, hsig, C₂, hC₂, fun n hn ↦ ?_⟩
  obtain ⟨hcond, hX_dist, hX_full⟩ :=
    condRademacherNoise_spec m𝒳 hB hn hw_nn hasSum_inv_mul_succ
  let _ := isProbabilityMeasure_condRademacherMeasure m𝒳 n ρ
  let Xn : Fin n → (Fin n → ↥atomicCompactSet × Bool) → ↥atomicCompactSet := fun i ω ↦ (ω i).1
  let εn : (Fin n → ↥atomicCompactSet × Bool) → Fin n → ℝ :=
    fun ω i ↦ if (ω i).2 then 1 else -1
  obtain ⟨hpoly1, -⟩ := hpoly hn H M hμ_bd hcond hX_dist hX_full hX2 hf_mem
  refine ⟨Fin n → ↥atomicCompactSet × Bool, inferInstance, condRademacherMeasure m𝒳 n ρ,
    inferInstance, Xn, εn, hcond, hX_dist, hX_full, ?_,
    by simpa [show -(2 * (2 : ℝ) / (2 * 2 + 1)) = -(4 / 5 : ℝ) from by norm_num] using hpoly1⟩
  intro mu lam hmu hlam
  exact ⟨by simpa using (akrr_random_predRisk_le H hn M hcond hX_dist hX_full hf_mem.1 hX2 hlam),
    akrrRidge_random_predRisk_le H hn M hcond hX_dist hf_mem.1 hX2 hmu hlam⟩

/-- Intended-domain joint non-vacuity for exponential eigenvalue decay (`μ_j = 4⁻⁽ʲ⁺¹⁾`) and
`akrr_random_predRisk_exponential_rate`, exposing the two-sided exponential Mercer spectrum bounds,
nonzero linear and RKHS signal components, and uniform `C₂ > 0` across all `n ≥ 2`. -/
theorem randomDesign_exponential_joint_nonvacuity :
    ∃ (𝒳 : Set (EuclideanSpace ℝ (Fin 1))) (_ : MeasurableSpace ↥𝒳) (_ : BorelSpace ↥𝒳)
      (ρ : Measure ↥𝒳) (_ : IsProbabilityMeasure ρ)
      (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H ↥𝒳 ℝ) (M : HasMercerDecomposition ρ H)
      (fStar : ↥𝒳 → ℝ),
      Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin 1))‖ ^ 2) ρ ∧
        (∀ j : ℕ, 1 * Real.exp (-(2 * Real.log 2) * ((j : ℝ) + 1)) ≤ M.μ j ∧
          M.μ j ≤ 1 * Real.exp (-(2 * Real.log 2) * ((j : ℝ) + 1))) ∧
        fStar ∈ adaptiveModelClass H ρ ∧
        (∃ αStar : EuclideanSpace ℝ (Fin 1), αStar ≠ 0 ∧ ∃ gStar ∈ rkhsUnitBall H,
          gStar ≠ 0 ∧ ∀ x, fStar x = ⟪(x : EuclideanSpace ℝ (Fin 1)), αStar⟫_ℝ + gStar x) ∧
        ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (n : ℕ) (hn2 : 2 ≤ n),
          ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
            (X : Fin n → Ω → ↥𝒳) (ε : Ω → Fin n → ℝ),
            IsCondZeroMeanVarNoise P X ε 1 ∧ (∀ i, Measure.map (X i) P = ρ) ∧
              (∀ᵐ ω ∂P, Function.Injective (designMatrix (fun i ↦ X i ω)).mulVec) ∧
              (let δn := criticalRadius (by omega : 0 < n) M.mu_nonneg M.summable_mu M.mu_zero_pos;
                predRisk P X (fun ω ↦ akrrPred H (fun i ↦ X i ω)
                    (fun i ↦ fStar (X i ω) + ε ω i) δn) fStar ≤
                  (1 + 1 ^ 2) * C₂ * (Real.log (n : ℝ) / (n : ℝ)) +
                    1 ^ 2 * ((1 : ℝ) / (n : ℝ))) := by
  let m𝒳 : MeasurableSpace ↥atomicCompactSet := borel ↥atomicCompactSet
  let hB : BorelSpace ↥atomicCompactSet := ⟨rfl⟩
  let _ := m𝒳
  let _ := hB
  let w : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
  let μ : ℕ → ℝ := fun j ↦ Real.exp (-(2 * Real.log 2) * ((j : ℝ) + 1))
  have hw_pos : ∀ k, 0 < w k := fun k ↦ by dsimp only [w]; positivity
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ (hw_pos k).le
  have hw_sum : HasSum w 1 := by
    have hgeom : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) 2 := by
      have h := hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
      norm_num at h
      exact h
    have h := hgeom.mul_left (1 / 2 : ℝ)
    simpa [w, pow_succ', mul_comm] using h
  have hμ_eq : ∀ j : ℕ, μ j = (1 / 4 : ℝ) ^ (j + 1) := fun j ↦ by
    dsimp only [μ]
    calc Real.exp (-(2 * Real.log 2) * ((j : ℝ) + 1))
        = Real.exp ((Real.log (1 / 4 : ℝ)) * ((j : ℝ) + 1)) := by
          congr 1
          have hlog : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
            rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
            ring
          rw [hlog]
      _ = (Real.exp (Real.log (1 / 4 : ℝ))) ^ (j + 1 : ℕ) := by
          rw [Real.exp_mul, ← Real.rpow_natCast]; push_cast; rfl
      _ = (1 / 4 : ℝ) ^ (j + 1) := by rw [Real.exp_log (by norm_num)]
  have hμ_nn : ∀ j, 0 ≤ μ j := fun j ↦ by rw [hμ_eq]; positivity
  have hμ_anti : Antitone μ := fun i j hij ↦ by
    rw [hμ_eq, hμ_eq]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hμ_pos : 0 < μ 0 := by rw [hμ_eq]; norm_num
  have htend : Tendsto (fun k ↦ μ k / w k) atTop (𝓝 0) := by
    have heq : (fun k : ℕ ↦ μ k / w k) = fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) := funext fun k ↦ by
      rw [hμ_eq]
      dsimp only [w]
      have : (1 / 4 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1) := by
        rw [← mul_pow]; norm_num
      rw [this, mul_div_cancel_right₀ _ (by positivity)]
    rw [heq]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  let ρ := atomicMeasure m𝒳 w
  let _ := isProbabilityMeasure_atomicMeasure m𝒳 hw_nn hw_sum
  let hk := posSemidef_atomicKernel w μ hw_nn hμ_nn
  let _ := hk.rkhs
  let M := atomicMercerDecomposition m𝒳 hB w μ hw_pos hw_sum hμ_nn hμ_anti hμ_pos htend
  have hM_mu : M.μ = μ := rfl
  have hX2 := integrable_norm_sq_atomicMeasure m𝒳 hB hw_nn hw_sum
  have hμ_bd : ∀ j : ℕ, 1 * Real.exp (-(2 * Real.log 2) * ((j : ℝ) + 1)) ≤ M.μ j ∧
      M.μ j ≤ 1 * Real.exp (-(2 * Real.log 2) * ((j : ℝ) + 1)) := fun j ↦ by
    rw [hM_mu]; dsimp only [μ]; constructor <;> linarith
  let αStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  let gStar : hk.KolmogorovSpace := RKHS.kerFun hk.KolmogorovSpace (atomicPt 0) 1
  have hkn_half : ‖gStar‖ ^ 2 = 1 / 2 := by
    have hkn : ‖gStar‖ ^ 2 = M.μ 0 / w 0 := by
      dsimp only [gStar]
      rw [hk.rkhs_kerFun_one]
      simp [hM_mu]
    rw [hkn, hM_mu, hμ_eq 0]
    dsimp only [w]
    norm_num
  have hg_ball : gStar ∈ rkhsUnitBall hk.KolmogorovSpace := by
    rw [mem_rkhsUnitBall_iff]
    linarith
  have hg_ne : gStar ≠ 0 := fun h0 ↦ by simp [h0] at hkn_half
  have hα_ne : αStar ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrArg WithLp.ofLp h0) 0
    simp [αStar] at h
  have hf_mem : (fun x : ↥atomicCompactSet ↦
        ⟪(x : EuclideanSpace ℝ (Fin 1)), αStar⟫_ℝ + gStar x) ∈
      adaptiveModelClass hk.KolmogorovSpace ρ :=
    ⟨(memLp_linear_of_integrable_sq hX2 αStar).add (memLp_rkhs_of_mercer M gStar),
      αStar, gStar, hg_ball, fun _ ↦ rfl⟩
  have hγ : 0 < 2 * Real.log 2 := mul_pos two_pos (Real.log_pos one_lt_two)
  obtain ⟨C₂, hC₂, hexp⟩ := akrr_random_predRisk_exponential_rate hγ zero_lt_one le_rfl
  refine ⟨atomicCompactSet, m𝒳, hB, ρ, inferInstance,
    hk.KolmogorovSpace, inferInstance, inferInstance, inferInstance, hk.rkhs,
    M, fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin 1)), αStar⟫_ℝ + gStar x,
    hX2, hμ_bd, hf_mem, ⟨αStar, hα_ne, gStar, hg_ball, hg_ne, fun _ ↦ rfl⟩,
    C₂, hC₂, fun n hn2 ↦ ?_⟩
  have hn : 0 < n := by omega
  obtain ⟨hcond, hX_dist, hX_full⟩ := condRademacherNoise_spec m𝒳 hB hn hw_nn hw_sum
  let _ := isProbabilityMeasure_condRademacherMeasure m𝒳 n ρ
  let Xn : Fin n → (Fin n → ↥atomicCompactSet × Bool) → ↥atomicCompactSet := fun i ω ↦ (ω i).1
  let εn : (Fin n → ↥atomicCompactSet × Bool) → Fin n → ℝ :=
    fun ω i ↦ if (ω i).2 then 1 else -1
  obtain ⟨hexp1, -⟩ := hexp hn2 hk.KolmogorovSpace M hμ_bd hcond hX_dist hX_full hX2 hf_mem
  exact ⟨Fin n → ↥atomicCompactSet × Bool, inferInstance, condRademacherMeasure m𝒳 n ρ,
    inferInstance, Xn, εn, hcond, hX_dist, hX_full, by simpa using hexp1⟩

end RandomDesignNonVacuity

end Papers.arxiv_2605_11806
