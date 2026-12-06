module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Kimiaei, Shima Shabani, Michael
   Breuss, "Reservoir Zero-Coordinatewise Projected Subspace Search for Minimization Over Sparse
   Symmetric Sets in Machine Learning", arXiv:2606.28124, https://arxiv.org/abs/2606.28124.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.BernoulliProduct
public import Papers.arxiv_2606_28124.GlobalConvergence
public import Papers.arxiv_2606_28124.LocalLinearRate

import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.Process.PathLaw.Filtration

/-!
# Intended-Domain Non-Vacuity Witnesses and Source Discrepancy Counterexamples

Non-degenerate intended-domain witnesses and compiling source-errata counterexamples for
`arXiv:2606.28124`:

1. **Deterministic local linear rate & ZCW separation (`n = 3`, `s = 2` on `lpClosedBall 3 1 10`)**:
   - `witness_basicFeasible_not_isZCWPoint`: a genuinely basic-feasible non-ZCW-stationary point on
     `lpClosedBall 3 1 10` (`n = 3`, `s = 2`) where
     `exists_zcwSuperSupport_descent_of_isBasicFeasible` produces a strict descent super support
     `{1, 2}`.
   - `witness_localLinear_and_complexity`: joint inhabitation of `IsSymmetricConstraint`,
     `IsZCWPoint`, `HasRestrictedStrongConvexity`, `HasRestrictedPGErrorBound`,
     `HasLocalCandidateRichness`, `local_linear_rate_under_safeguard_ball`, and
     `local_log_iteration_complexity` on `C = lpClosedBall 3 1 10`, anisotropic smooth quadratic
     `witnessQuadratic` with nonzero boundary gradient at `witnessStar = (2, 2, 0)`, non-stationary
     geometrically converging iterates `witnessIter k = (2 + 4⁻ᵏ, 2 + 4⁻ᵏ, 0)`, and strictly
     positive relative errors `ξ k > 0`.
2. **Stochastic global convergence (`(ℕ → Bool, Filtration.piLE, bernoulliHomMeasure ℕ (1/2))`)**:
   - `witness_ae_isZCWPoint_global_and_safeguard`: joint inhabitation of
     `ae_isZCWPoint_accumulation_of_rzcw_pss` and `ae_isZCWPoint_all_accumulation_of_safeguard`
     on genuine i.i.d. fair Bernoulli coin tosses (`p_inj = 1 / 2`) with random support sampling
     `T (k + 1) ω`.
3. **Compiling errata counterexamples on genuine carriers**:
   - `counterexample_activation_to_swap_without_basicFeasible`: shows
     Lemma 2 fails without basic feasibility of `x*` (`n = 2, s = 1,
     C = Set.univ`, smooth strongly convex quadratic `errataQuadratic(x) = (x₀ - 1)² + x₁²`,
     `errataStar = (3/2, 0)`).
   - `counterexample_rzcw_pss_zcw_without_basicFeasible`: shows Theorem 3 and
     Corollary 1 fail without basic feasibility or active-subspace
     candidate richness, on `errataQuadratic` with genuine fair Bernoulli activation
     (`p_inj = 1 / 2`) and strictly decreasing iterates `x^k = (3/2 + 2^{-(k+1)}, 0) → (3/2, 0)`.

## Main declarations

- `Papers.arxiv_2606_28124.witnessQuadratic`, `Papers.arxiv_2606_28124.witnessQuadraticGrad`,
  `Papers.arxiv_2606_28124.witnessStar`, `Papers.arxiv_2606_28124.witnessSupport`,
  `Papers.arxiv_2606_28124.witnessIter`.
- `Papers.arxiv_2606_28124.witness_basicFeasible_not_isZCWPoint`,
  `Papers.arxiv_2606_28124.witness_localLinear_and_complexity`.
- `Papers.arxiv_2606_28124.fairCoinMeasure`,
  `Papers.arxiv_2606_28124.witness_ae_isZCWPoint_global_and_safeguard`,
  `Papers.arxiv_2606_28124.witness_ae_isZCWPoint_pg_candidates`.
- `Papers.arxiv_2606_28124.errataQuadratic`, `Papers.arxiv_2606_28124.errataQuadraticGrad`,
  `Papers.arxiv_2606_28124.errataStar`,
  `Papers.arxiv_2606_28124.counterexample_activation_to_swap_without_basicFeasible`,
  `Papers.arxiv_2606_28124.counterexample_rzcw_pss_zcw_without_basicFeasible`.

## Source correspondence

- Lemma 2:
  `counterexample_activation_to_swap_without_basicFeasible`.
- Theorem 3, Corollary 1:
  `counterexample_rzcw_pss_zcw_without_basicFeasible`.
- Joint intended-domain non-vacuity for Section 2.2, and Theorem 4:
  `witness_basicFeasible_not_isZCWPoint`, `witness_localLinear_and_complexity`,
  `witness_ae_isZCWPoint_global_and_safeguard`, `witness_ae_isZCWPoint_pg_candidates`.

## Formalization Notes

See `README.md#formalization-notes` for details on Lemma 2, Theorem 3, and
Corollary 1.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2606_28124

/-! ### 1. Deterministic `n = 3, s = 2` witnesses on `lpClosedBall 3 1 10` -/

section DeterministicWitnesses

private lemma fin3_cases_eq {x y : EuclideanSpace ℝ (Fin 3)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

private lemma vec3_2 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

private def diagLin3 (c0 c1 c2 : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearMap :=
    { toFun := fun x ↦ WithLp.toLp 2 ![c0 * x 0, c1 * x 1, c2 * x 2]
      map_add' := fun u v ↦ fin3_cases_eq
        (by simp; ring) (by simp; ring) (by simp [vec3_2]; ring)
      map_smul' := fun r u ↦ fin3_cases_eq
        (by simp; ring) (by simp; ring) (by simp [vec3_2]; ring) }
  cont := by
    refine Continuous.comp (PiLp.continuous_toLp 2 _) (continuous_pi fun i ↦ ?_)
    have hc : ∀ j : Fin 3, Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x j := fun j ↦
      PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j
    fin_cases i
    · exact continuous_const.mul (hc 0)
    · exact continuous_const.mul (hc 1)
    · exact continuous_const.mul (hc 2)

@[simp]
private lemma diagLin3_0 (c0 c1 c2 : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    diagLin3 c0 c1 c2 x 0 = c0 * x 0 := rfl
@[simp]
private lemma diagLin3_1 (c0 c1 c2 : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    diagLin3 c0 c1 c2 x 1 = c1 * x 1 := rfl
@[simp]
private lemma diagLin3_2 (c0 c1 c2 : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    diagLin3 c0 c1 c2 x 2 = c2 * x 2 := rfl

private lemma hasFDerivAt_anisoQuad3 (a0 a1 a2 b0 b1 b2 : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 3) ↦
        a0 * (z 0 - b0) ^ 2 + a1 * (z 1 - b1) ^ 2 + a2 * (z 2 - b2) ^ 2)
      (innerSL ℝ
        (WithLp.toLp 2 ![2 * a0 * (x 0 - b0), 2 * a1 * (x 1 - b1), 2 * a2 * (x 2 - b2)]))
      x := by
  have hcoord : ∀ j : Fin 3, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z j)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j) x := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).hasFDerivAt
  have h0 := (((hcoord 0).sub_const b0).pow 2).const_mul a0
  have h1 := (((hcoord 1).sub_const b1).pow 2).const_mul a1
  have h2 := (((hcoord 2).sub_const b2).pow 2).const_mul a2
  refine ((h0.add h1).add h2).congr_fderiv ?_
  ext h
  simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  change a0 * (2 * (x 0 - b0) ^ (2 - 1) * h 0) + a1 * (2 * (x 1 - b1) ^ (2 - 1) * h 1) +
      a2 * (2 * (x 2 - b2) ^ (2 - 1) * h 2) =
    h 0 * (2 * a0 * (x 0 - b0)) + h 1 * (2 * a1 * (x 1 - b1)) + h 2 * (2 * a2 * (x 2 - b2))
  ring

private lemma contDiff_anisoQuad3 (a0 a1 a2 b0 b1 b2 : ℝ) :
    ContDiff ℝ 2 fun z : EuclideanSpace ℝ (Fin 3) ↦
      a0 * (z 0 - b0) ^ 2 + a1 * (z 1 - b1) ^ 2 + a2 * (z 2 - b2) ^ 2 := by
  have h0 : ContDiff ℝ 2 fun z : EuclideanSpace ℝ (Fin 3) ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0) z - b0) ^ 2 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).contDiff.sub contDiff_const).pow 2
  have h1 : ContDiff ℝ 2 fun z : EuclideanSpace ℝ (Fin 3) ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1) z - b1) ^ 2 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).contDiff.sub contDiff_const).pow 2
  have h2 : ContDiff ℝ 2 fun z : EuclideanSpace ℝ (Fin 3) ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2) z - b2) ^ 2 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff.sub contDiff_const).pow 2
  exact ((contDiff_const.mul h0).add (contDiff_const.mul h1)).add (contDiff_const.mul h2)

private lemma mem_lpClosedBall1_3_iff (r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ lpClosedBall 3 1 r ↔ |x 0| + |x 1| + |x 2| ≤ r := by
  rw [mem_lpClosedBall_iff, PiLp.norm_eq_sum (by norm_num)]
  simp [Fin.sum_univ_three, add_assoc]

/-- Smooth anisotropic quadratic objective on `EuclideanSpace ℝ (Fin 3)` used in non-vacuity
witnesses. -/
@[nolint defsWithUnderscore]
def witnessQuadratic (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 * (x 0 - 2) ^ 2 + 2 * (x 1 - 2) ^ 2 + 1 * (x 2 - 1) ^ 2

/-- Gradient of `witnessQuadratic`. -/
@[nolint defsWithUnderscore]
def witnessQuadraticGrad (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![2 * (x 0 - 2), 4 * (x 1 - 2), 2 * (x 2 - 1)]

/-- Non-global-minimum ZCW stationary point `(2, 2, 0)` for `witnessQuadratic`. -/
@[nolint defsWithUnderscore]
def witnessStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 2, 0]

/-- Stabilized cardinality-2 active support `{0, 1}` in `Fin 3`. -/
@[nolint defsWithUnderscore]
def witnessSupport : Finset (Fin 3) := {0, 1}

/-- Strictly non-stationary geometrically convergent iterate trajectory `(2 + 4⁻ᵏ, 2 + 4⁻ᵏ, 0)`. -/
@[nolint defsWithUnderscore]
noncomputable def witnessIter (k : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![2 + (1 / 4 : ℝ) ^ k, 2 + (1 / 4 : ℝ) ^ k, 0]

private lemma witnessQuadratic_hasFDerivAt (z : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt witnessQuadratic (innerSL ℝ (witnessQuadraticGrad z)) z := by
  have h := hasFDerivAt_anisoQuad3 1 2 1 2 2 1 z
  rw [show WithLp.toLp 2 ![2 * 1 * (z 0 - 2), 2 * 2 * (z 1 - 2), 2 * 1 * (z 2 - 1)] =
      witnessQuadraticGrad z from fin3_cases_eq
        (by change 2 * 1 * (z 0 - 2) = 2 * (z 0 - 2); ring)
        (by change 2 * 2 * (z 1 - 2) = 4 * (z 1 - 2); ring)
        (by change 2 * 1 * (z 2 - 1) = 2 * (z 2 - 1); ring)] at h
  exact h

private lemma witnessQuadraticGrad_eq_add_diagLin3 (z : EuclideanSpace ℝ (Fin 3)) :
    witnessQuadraticGrad z = witnessQuadraticGrad 0 + diagLin3 2 4 2 z :=
  fin3_cases_eq (by simp [witnessQuadraticGrad, PiLp.add_apply]; ring)
    (by simp [witnessQuadraticGrad, PiLp.add_apply]; ring)
    (by simp [witnessQuadraticGrad, PiLp.add_apply, vec3_2]; ring)

private lemma witnessQuadraticGrad_lipschitz (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖witnessQuadraticGrad u - witnessQuadraticGrad v‖ ≤ 4 * ‖u - v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, witnessQuadraticGrad,
    Matrix.cons_val_zero, Matrix.cons_val_one, vec3_2]
  nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2)]

private lemma witnessSupport_activeSupport (k : ℕ) :
    activeSupport (witnessIter k) = witnessSupport := by
  ext i
  fin_cases i
  · rw [mem_activeSupport_iff]
    have hne : witnessIter k 0 ≠ 0 := by
      change 2 + (1 / 4 : ℝ) ^ k ≠ 0; positivity
    exact ⟨fun _ ↦ by simp [witnessSupport], fun _ ↦ hne⟩
  · rw [mem_activeSupport_iff]
    have hne : witnessIter k 1 ≠ 0 := by
      change 2 + (1 / 4 : ℝ) ^ k ≠ 0; positivity
    exact ⟨fun _ ↦ by simp [witnessSupport], fun _ ↦ hne⟩
  · simp [witnessIter, witnessSupport, vec3_2]

private lemma witnessStar_activeSupport : activeSupport witnessStar = witnessSupport := by
  ext i; fin_cases i <;> simp [witnessStar, witnessSupport, vec3_2]

private lemma witnessIter_mem_ball (k : ℕ) : witnessIter k ∈ Metric.ball witnessStar 2 := by
  rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, witnessIter, witnessStar,
    Matrix.cons_val_zero, Matrix.cons_val_one, vec3_2, add_sub_cancel_left]
  have hp : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hp0 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k := by positivity
  nlinarith

private lemma wit_proj_eq_self {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ Metric.ball witnessStar 2) :
    Optimization.metricProj (restrictedSet (lpClosedBall 3 1 10) witnessSupport)
      (restrictSupport witnessSupport z -
        (1 / 4 : ℝ) • restrictSupport witnessSupport (witnessQuadraticGrad z)) =
      restrictSupport witnessSupport z -
        (1 / 4 : ℝ) • restrictSupport witnessSupport (witnessQuadraticGrad z) := by
  refine Optimization.metricProj_eq_self ?_
  rw [mem_restrictedSet_iff, mem_lpClosedBall1_3_iff]
  have hnorm : ‖z - witnessStar‖ < 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have h0 : |z 0 - 2| < 2 := by
    have ha := (EuclideanSpace.abs_apply_le_pi_norm (z - witnessStar) 0).trans_lt
      ((EuclideanSpace.pi_norm_le_norm (z - witnessStar)).trans_lt hnorm)
    simpa [PiLp.sub_apply, witnessStar] using ha
  have he0 : embedSupport witnessSupport (restrictSupport witnessSupport z -
      (1 / 4 : ℝ) • restrictSupport witnessSupport (witnessQuadraticGrad z)) 0 =
      (z 0 + 2) / 2 := by
    rw [embedSupport_apply_mem _ (by simp [witnessSupport])]
    simp [witnessQuadraticGrad]; ring
  have he1 : embedSupport witnessSupport (restrictSupport witnessSupport z -
      (1 / 4 : ℝ) • restrictSupport witnessSupport (witnessQuadraticGrad z)) 1 = 2 := by
    rw [embedSupport_apply_mem _ (by simp [witnessSupport])]
    simp [witnessQuadraticGrad]
  have he2 : embedSupport witnessSupport (restrictSupport witnessSupport z -
      (1 / 4 : ℝ) • restrictSupport witnessSupport (witnessQuadraticGrad z)) 2 = 0 :=
    embedSupport_apply_notMem _ (by simp [witnessSupport])
  rw [he0, he1, he2, abs_zero, add_zero]
  have hle_half : |(z 0 + 2) / 2| ≤ 3 := by
    rw [abs_le]; constructor <;> linarith [abs_le.mp h0.le]
  have h2_eq : |(2 : ℝ)| = 2 := by norm_num
  linarith

private lemma wit_hasRestrictedPGErrorBound :
    HasRestrictedPGErrorBound (lpClosedBall 3 1 10) witnessQuadratic witnessQuadraticGrad
      witnessStar witnessSupport (Metric.ball witnessStar 2) 4 2 := by
  refine ⟨by norm_num, fun z hz hsupp ↦ ?_⟩
  rw [restrictedProjGradMap_def, wit_proj_eq_self hz,
    show restrictSupport witnessSupport z -
      (restrictSupport witnessSupport z -
        (1 / 4 : ℝ) • restrictSupport witnessSupport (witnessQuadraticGrad z)) =
      (1 / 4 : ℝ) • restrictSupport witnessSupport (witnessQuadraticGrad z) by abel,
    smul_smul, show (4 : ℝ) * (1 / 4) = 1 by norm_num, one_smul]
  rw [EuclideanSpace.real_norm_sq_eq]
  have hz2 : z 2 = 0 := by
    by_contra hne
    have hmem := hsupp (mem_activeSupport_iff.mpr hne)
    simp [witnessSupport] at hmem
  have hsum : ∑ j : witnessSupport,
      (restrictSupport witnessSupport (witnessQuadraticGrad z) j) ^ 2 =
      (witnessQuadraticGrad z 0) ^ 2 + (witnessQuadraticGrad z 1) ^ 2 := by
    change ∑ j : witnessSupport, (witnessQuadraticGrad z j.1) ^ 2 = _
    rw [Finset.sum_coe_sort witnessSupport (fun i ↦ (witnessQuadraticGrad z i) ^ 2)]
    simp [witnessSupport, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
  rw [hsum]
  simp only [witnessQuadraticGrad, witnessQuadratic, witnessStar, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, vec3_2, hz2]
  nlinarith [sq_nonneg (z 0 - 2), sq_nonneg (z 1 - 2)]

private lemma wit_hasRSC :
    HasRestrictedStrongConvexity witnessQuadratic witnessSupport
      (Metric.ball witnessStar 2) 2 4 := by
  refine ⟨contDiff_anisoQuad3 1 2 1 2 2 1, by norm_num, by norm_num, fun x _ _ v ↦ ?_⟩
  have hf_eq : fderiv ℝ witnessQuadratic = fun z ↦ innerSL ℝ (witnessQuadraticGrad z) :=
    funext fun z ↦ (witnessQuadratic_hasFDerivAt z).fderiv
  have hlin : fderiv ℝ (fun z ↦ innerSL ℝ (witnessQuadraticGrad z)) x =
      (innerSL ℝ (E := EuclideanSpace ℝ (Fin 3))).comp (diagLin3 2 4 2) := by
    have hcon : (fun z ↦ innerSL ℝ (witnessQuadraticGrad z)) =
        fun z ↦ innerSL ℝ (witnessQuadraticGrad 0) +
          ((innerSL ℝ (E := EuclideanSpace ℝ (Fin 3))).comp (diagLin3 2 4 2)) z := by
      ext z u
      simp only [add_apply, ContinuousLinearMap.coe_comp,
        Function.comp_apply, innerSL_apply_apply, witnessQuadraticGrad_eq_add_diagLin3 z,
        inner_add_left]
    rw [hcon]
    exact (((innerSL ℝ).comp (diagLin3 2 4 2)).hasFDerivAt.const_add
      (innerSL ℝ (witnessQuadraticGrad 0))).fderiv
  rw [hf_eq, hlin, ContinuousLinearMap.coe_comp, Function.comp_apply, innerSL_apply_apply,
    PiLp.inner_apply, Fin.sum_univ_three]
  simp only [diagLin3_0, diagLin3_1, diagLin3_2, RCLike.inner_apply, conj_trivial]
  have he2 : embedSupport witnessSupport v 2 = 0 :=
    embedSupport_apply_notMem _ (by simp [witnessSupport])
  have hnv : ‖v‖ ^ 2 =
      (embedSupport witnessSupport v 0) ^ 2 + (embedSupport witnessSupport v 1) ^ 2 := by
    rw [← LinearIsometry.norm_map (embedSupport witnessSupport) v,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, he2]
    ring
  rw [hnv, he2]
  constructor <;> nlinarith [sq_nonneg (embedSupport witnessSupport v 0),
    sq_nonneg (embedSupport witnessSupport v 1)]

private lemma wit_isZCWPoint :
    IsZCWPoint .type2 (lpClosedBall 3 1 10) 2 witnessQuadratic
      witnessQuadraticGrad witnessStar := by
  have hx_mem : witnessStar ∈ lpClosedBall 3 1 10 ∩ sparseSet 3 2 := by
    refine ⟨(mem_lpClosedBall1_3_iff 10 witnessStar).mpr
      (by simp [witnessStar, vec3_2]; norm_num), ?_⟩
    rw [mem_sparseSet_iff, ← card_activeSupport_eq_l0Norm, witnessStar_activeSupport]
    simp [witnessSupport]
  have hfull : IsFullSupport 2 witnessStar := by
    rw [isFullSupport_iff, ← card_activeSupport_eq_l0Norm, witnessStar_activeSupport]
    simp [witnessSupport]
  refine ⟨(isBasicFeasible_iff_unique_superSupport hfull).mpr ⟨hx_mem.1, fun w _ ↦ ?_⟩, ?_⟩
  · have h0 : restrictSupport (activeSupport witnessStar) (witnessQuadraticGrad witnessStar) =
        0 := by
      ext j
      obtain ⟨j, hj⟩ := j
      have hj' := hj
      rw [witnessStar_activeSupport] at hj'
      simp only [witnessSupport, Finset.mem_insert, Finset.mem_singleton] at hj'
      rw [restrictSupport_apply, PiLp.zero_apply]
      rcases hj' with rfl | rfl <;>
        simp [witnessQuadraticGrad, witnessStar]
    rw [h0, inner_zero_left]
  · intro T hT y hy
    rcases hT with ⟨qStar, jStar, _, _, _, hexch, _, hTeq, _⟩
    have hq_in : qStar ∈ activeSupport witnessStar := (mem_leastActiveIndices_iff.mp hexch.1).1
    have hq_not : qStar ∉ T := by rw [hTeq]; simp
    have hq_01 : qStar = 0 ∨ qStar = 1 := by
      rw [witnessStar_activeSupport] at hq_in; simpa [witnessSupport] using hq_in
    have hy01 : y 0 = 0 ∨ y 1 = 0 := by
      rcases hq_01 with rfl | rfl
      · exact Or.inl (by by_contra hne; exact hq_not (hy.2 (mem_activeSupport_iff.mpr hne)))
      · exact Or.inr (by by_contra hne; exact hq_not (hy.2 (mem_activeSupport_iff.mpr hne)))
    have hfx : witnessQuadratic witnessStar = 1 := by
      simp [witnessQuadratic, witnessStar, vec3_2]
    rw [hfx]
    rcases hy01 with hy0 | hy1
    · simp only [witnessQuadratic, hy0]; nlinarith [sq_nonneg (y 1 - 2), sq_nonneg (y 2 - 1)]
    · simp only [witnessQuadratic, hy1]; nlinarith [sq_nonneg (y 0 - 2), sq_nonneg (y 2 - 1)]

/-- **Active separation between `IsBasicFeasible` and `IsZCWPoint` (`n = 3, s = 2`)**: on
`lpClosedBall 3 1 10` with `f(x) = (x₀ - 1)² + (x₁ - 1)² + (x₂ - 5)²`, the point `(1, 1, 0)` is
basic feasible, admits ZCW super support `{1, 2}`, violates `IsZCWPoint`, and receives a strict
descent gap from `exists_zcwSuperSupport_descent_of_isBasicFeasible`. -/
theorem witness_basicFeasible_not_isZCWPoint :
    let C := lpClosedBall 3 1 10
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
      1 * (x 0 - 1) ^ 2 + 1 * (x 1 - 1) ^ 2 + 1 * (x 2 - 5) ^ 2
    let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦
      WithLp.toLp 2 ![2 * (x 0 - 1), 2 * (x 1 - 1), 2 * (x 2 - 5)]
    let x_bf : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
    IsSymmetricConstraint .type2 C ∧
      IsCompact C ∧
      IsBasicFeasible C 2 g x_bf ∧
      IsZCWSuperSupport .type2 2 g x_bf ({1, 2} : Finset (Fin 3)) ∧
      ¬ IsZCWPoint .type2 C 2 f g x_bf ∧
      ∃ TStar δ, IsZCWSuperSupport .type2 2 g x_bf TStar ∧ 0 < δ ∧
        ∃ z ∈ liftedFixedSupport C TStar, f z ≤ f x_bf - 2 * δ := by
  intro C f g x_bf
  have hact_eq : activeSupport x_bf = {0, 1} := by
    ext i; fin_cases i <;> simp [x_bf, vec3_2]
  have hx_mem : x_bf ∈ C ∩ sparseSet 3 2 := by
    refine ⟨(mem_lpClosedBall1_3_iff 10 x_bf).mpr
      (by simp [x_bf, vec3_2]; norm_num), ?_⟩
    rw [mem_sparseSet_iff, ← card_activeSupport_eq_l0Norm, hact_eq]; simp
  have hfull : IsFullSupport 2 x_bf := by
    rw [isFullSupport_iff, ← card_activeSupport_eq_l0Norm, hact_eq]; simp
  have hbf : IsBasicFeasible C 2 g x_bf := by
    refine (isBasicFeasible_iff_unique_superSupport hfull).mpr ⟨hx_mem.1, fun w _ ↦ ?_⟩
    have h0 : restrictSupport (activeSupport x_bf) (g x_bf) = 0 := by
      ext j
      obtain ⟨j, hj⟩ := j
      have hj' := hj
      rw [hact_eq] at hj'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj'
      rw [restrictSupport_apply]
      rcases hj' with rfl | rfl <;> simp [g, x_bf]
    simp [h0]
  have hsuper : IsZCWSuperSupport .type2 2 g x_bf ({1, 2} : Finset (Fin 3)) := by
    have hQ : leastActiveIndices .type2 x_bf = {0, 1} := by
      ext i; simp only [mem_leastActiveIndices_iff, hact_eq]
      fin_cases i <;> simp [x_bf]
    have hexch : IsZCWExchangeIndices .type2 g x_bf 0 2 := by
      refine ⟨by rw [hQ]; simp, fun q hq ↦ ?_, by simp [x_bf, vec3_2], fun j hj ↦ ?_⟩
      · rw [hQ] at hq
        rcases Finset.mem_insert.mp hq with rfl | hq1
        · exact le_rfl
        · rw [Finset.mem_singleton.mp hq1]; simp [g, x_bf]
      · have hj2 : j = 2 := by fin_cases j <;> simp [x_bf, vec3_2] at hj ⊢
        subst hj2; exact le_rfl
    have hπ : IsZCWSortingPerm .type2 g x_bf 1 := by
      refine isZCWSortingPerm_iff.mpr fun i j hij ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp [g, x_bf, vec3_2] at hij ⊢
    refine ⟨0, 2, 1, 1, by norm_num, hexch, hπ, ?_, by simp⟩
    ext i; fin_cases i <;> simp [hact_eq]
  have hz_mem : WithLp.toLp 2 ![0, 1, 5] ∈ liftedFixedSupport C ({1, 2} : Finset (Fin 3)) := by
    refine mem_liftedFixedSupport_iff.mpr ⟨(mem_lpClosedBall1_3_iff 10 _).mpr
      (by simp [vec3_2]; norm_num), fun i hi ↦ ?_⟩
    fin_cases i <;> simp [vec3_2] at hi ⊢
  have hfz : f (WithLp.toLp 2 ![0, 1, 5]) < f x_bf := by
    simp [f, x_bf, vec3_2]
  have hnot : ¬ IsZCWPoint .type2 C 2 f g x_bf := fun hzcw ↦
    not_le_of_gt hfz (hzcw.2 {1, 2} hsuper _ hz_mem)
  obtain ⟨TStar, δ, hTStar, hδ, _, z, hz, hle⟩ :=
    exists_zcwSuperSupport_descent_of_isBasicFeasible hbf hnot
  exact ⟨isSymmetricConstraint_lpClosedBall 1, isCompact_lpClosedBall 3 1 10,
    hbf, hsuper, hnot, TStar, δ, hTStar, hδ, z, hz, hle⟩

/-- **Joint non-vacuity witness for local linear rate and logarithmic complexity**:
on `n = 3, s = 2`, `C = lpClosedBall 3 1 10`, `witnessQuadratic`, nonzero boundary gradient at
`witnessStar = (2, 2, 0)`, non-stationary iterates `witnessIter k = (2 + 4⁻ᵏ, 2 + 4⁻ᵏ, 0)`, and
strictly positive relative errors `ξ k = (1/4) δ^k > 0`, every hypothesis of
`local_linear_rate_under_safeguard_ball` and `local_log_iteration_complexity` is jointly
inhabited. -/
theorem witness_localLinear_and_complexity :
    let C := lpClosedBall 3 1 10
    let trial : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦
      restrictedPGTrial C witnessSupport 4 witnessQuadraticGrad (witnessIter k)
    let cand : ℕ → Set (EuclideanSpace ℝ (Fin 3)) := fun k ↦
      {witnessIter k, witnessIter (k + 1), trial k}
    let ξ : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) * candGap witnessQuadratic (witnessIter k) (cand k)
    IsSymmetricConstraint .type2 C ∧
      IsZCWPoint .type2 C 2 witnessQuadratic witnessQuadraticGrad witnessStar ∧
      HasRestrictedStrongConvexity witnessQuadratic witnessSupport (Metric.ball witnessStar 2)
        2 4 ∧
      HasRestrictedPGErrorBound C witnessQuadratic witnessQuadraticGrad witnessStar witnessSupport
        (Metric.ball witnessStar 2) 4 2 ∧
      HasLocalCandidateRichness C cand witnessQuadratic witnessQuadraticGrad witnessIter
        witnessSupport 4 0 ∧
      (∀ k, witnessIter k ≠ witnessStar ∧
        0 < candGap witnessQuadratic (witnessIter k) (cand k) ∧ 0 < ξ k) ∧
      (∃ K, (∀ k ≥ K, witnessQuadratic (witnessIter (k + 1)) - witnessQuadratic witnessStar ≤
          (1 - localLinearRateConst 4 (1 / 2) 2) *
            (witnessQuadratic (witnessIter k) - witnessQuadratic witnessStar)) ∧
        (∀ m : ℕ, witnessQuadratic (witnessIter (K + m)) - witnessQuadratic witnessStar ≤
          (1 - localLinearRateConst 4 (1 / 2) 2) ^ m *
            (witnessQuadratic (witnessIter K) - witnessQuadratic witnessStar))) := by
  intro C trial cand ξ
  have hC_sym : IsSymmetricConstraint .type2 C := isSymmetricConstraint_lpClosedBall 1
  have htrial_eq : ∀ k, trial k =
      WithLp.toLp 2 ![2 + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k, 2, 0] := fun k ↦ by
    dsimp only [trial]; rw [restrictedPGTrial_def]
    rw [wit_proj_eq_self (witnessIter_mem_ball k)]
    refine fin3_cases_eq ?_ ?_ ?_
    · rw [embedSupport_apply_mem _ (by simp [witnessSupport])]
      simp [witnessIter, witnessQuadraticGrad]; ring
    · rw [embedSupport_apply_mem _ (by simp [witnessSupport])]
      simp [witnessIter, witnessQuadraticGrad]
    · rw [embedSupport_apply_notMem _ (by simp [witnessSupport])]
      simp [vec3_2]
  have hval_xk : ∀ k, witnessQuadratic (witnessIter k) = 1 + 3 * (1 / 16 : ℝ) ^ k := fun k ↦ by
    simp only [witnessQuadratic, witnessIter, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, vec3_2, add_sub_cancel_left]
    rw [show ((1 / 4 : ℝ) ^ k) ^ 2 = (1 / 16 : ℝ) ^ k by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    ring
  have hval_tr : ∀ k, witnessQuadratic (trial k) = 1 + (1 / 4 : ℝ) * (1 / 16 : ℝ) ^ k :=
    fun k ↦ by
      rw [htrial_eq k]
      simp only [witnessQuadratic, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_2,
        add_sub_cancel_left, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, add_zero]
      rw [mul_pow, show ((1 / 4 : ℝ) ^ k) ^ 2 = (1 / 16 : ℝ) ^ k by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      ring
  have hmin_cand : ∀ k,
      candMin witnessQuadratic (cand k) = witnessQuadratic (witnessIter (k + 1)) := fun k ↦ by
    have hfin : (cand k).Finite := by simp [cand]
    refine le_antisymm (candMin_le witnessQuadratic hfin (by simp [cand])) ?_
    rw [candMin_def]
    refine le_csInf (Set.Nonempty.image witnessQuadratic ⟨witnessIter k, by simp [cand]⟩) ?_
    rintro _ ⟨z, hz, rfl⟩
    simp only [cand, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    have hp : (0 : ℝ) < (1 / 16 : ℝ) ^ k := by positivity
    rcases hz with rfl | rfl | rfl
    · rw [hval_xk, hval_xk, pow_succ]; linarith
    · exact le_rfl
    · rw [hval_tr, hval_xk, pow_succ]; linarith
  have hxStar_mem : witnessStar ∈ liftedFixedSupport C witnessSupport :=
    mem_liftedFixedSupport_iff.mpr
      ⟨(mem_lpClosedBall1_3_iff 10 _).mpr
        (by simp [witnessStar, vec3_2]; norm_num),
        witnessStar_activeSupport.le⟩
  have hx0_mem : witnessIter 0 ∈ C ∩ sparseSet 3 2 := by
    refine ⟨(mem_lpClosedBall1_3_iff 10 _).mpr
      (by simp [witnessIter, vec3_2]; norm_num), ?_⟩
    rw [mem_sparseSet_iff, ← card_activeSupport_eq_l0Norm, witnessSupport_activeSupport 0]
    simp [witnessSupport]
  have hfull0 : IsFullSupport 2 (witnessIter 0) := by
    rw [isFullSupport_iff, ← card_activeSupport_eq_l0Norm, witnessSupport_activeSupport 0]
    simp [witnessSupport]
  have halpha0 : ∀ i ∈ activeSupport (witnessIter 0), (2 : ℝ) ≤ |witnessIter 0 i| := fun i hi ↦ by
    rw [witnessSupport_activeSupport 0] at hi
    fin_cases i <;> simp [witnessIter, witnessSupport] at hi ⊢ <;> norm_num
  have hbdd : Bornology.IsBounded (feasibleSublevel C 2 witnessQuadratic (witnessIter 0)) :=
    (isCompact_lpClosedBall 3 1 10).isBounded.subset fun _ hx ↦ hx.1.1
  have hΩ_sub : ∀ k, cand k ⊆ C ∩ sparseSet 3 2 := fun k z hz ↦ by
    have hmem_l : ∀ w ∈ liftedFixedSupport C witnessSupport, w ∈ C ∩ sparseSet 3 2 :=
      liftedFixedSupport_subset_sparse (by simp [witnessSupport])
    have hx_l : ∀ m, witnessIter m ∈ liftedFixedSupport C witnessSupport := fun m ↦ by
      refine mem_liftedFixedSupport_iff.mpr ⟨(mem_lpClosedBall1_3_iff 10 _).mpr ?_,
        (witnessSupport_activeSupport m).le⟩
      have hp1 : (1 / 4 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hp0 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ m := by positivity
      simp only [witnessIter, PiLp.toLp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, vec3_2, abs_zero, add_zero]
      rw [abs_of_nonneg (by linarith)]
      linarith
    simp only [cand, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact hmem_l _ (hx_l k)
    · exact hmem_l _ (hx_l (k + 1))
    · exact hmem_l _ (restrictedPGTrial_mem_liftedFixedSupport hC_sym.isClosed hC_sym.convex
        4 witnessQuadraticGrad (hx_l k))
  have hsafe : ∀ k, witnessIter (k + 1) ∈
      safeguardAdmissible 2 witnessQuadratic (witnessIter k) (cand k) 2 1 := fun k ↦ by
    refine mem_safeguardAdmissible_iff.mpr ⟨by simp [cand], ?_, fun i hi ↦ ?_, Or.inl ?_⟩
    · rw [isFullSupport_iff, ← card_activeSupport_eq_l0Norm, witnessSupport_activeSupport (k + 1)]
      simp [witnessSupport]
    · rw [witnessSupport_activeSupport (k + 1)] at hi
      have hge0 : (2 : ℝ) ≤ |witnessIter (k + 1) 0| := by
        change (2 : ℝ) ≤ |2 + (1 / 4 : ℝ) ^ (k + 1)|
        rw [abs_of_nonneg (by positivity)]
        linarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (k + 1) by positivity]
      have hge1 : (2 : ℝ) ≤ |witnessIter (k + 1) 1| := by
        change (2 : ℝ) ≤ |2 + (1 / 4 : ℝ) ^ (k + 1)|
        rw [abs_of_nonneg (by positivity)]
        linarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (k + 1) by positivity]
      fin_cases i
      · exact hge0
      · exact hge1
      · simp [witnessSupport] at hi
    · rw [witnessSupport_activeSupport (k + 1), witnessSupport_activeSupport k]
  have hrich : HasLocalCandidateRichness C cand witnessQuadratic witnessQuadraticGrad
      witnessIter witnessSupport 4 0 := fun k _ ↦ ⟨trial k, by simp [cand], le_rfl⟩
  have hgap_pos : ∀ k, 0 < candGap witnessQuadratic (witnessIter k) (cand k) := fun k ↦ by
    rw [candGap_def, hmin_cand k, hval_xk, hval_xk, pow_succ]
    have hp : (0 : ℝ) < (1 / 16 : ℝ) ^ k := by positivity
    linarith
  obtain ⟨K, _, hrate⟩ := local_linear_rate_under_safeguard_ball (ξ := ξ) (η := 1 / 2)
    hC_sym.isClosed hC_sym.convex (by norm_num : (0 : ℝ) < 2) hxStar_mem wit_hasRSC
    (fun z _ _ ↦ witnessQuadratic_hasFDerivAt z) wit_hasRestrictedPGErrorBound
    (fun z hz ↦ by
      have hz2 : z 2 = 0 := by
        by_contra hne
        have hm := hz.2.2 (mem_activeSupport_iff.mpr hne)
        simp [witnessSupport] at hm
      simp only [witnessQuadratic, witnessStar, PiLp.toLp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, vec3_2, hz2]
      norm_num
      nlinarith [sq_nonneg (z 0 - 2), sq_nonneg (z 1 - 2)])
    hbdd hx0_mem hfull0 halpha0 (by norm_num) (by norm_num) hΩ_sub (fun k ↦ by simp [cand])
    (fun k ↦ by simp [cand]) hsafe (fun k ↦ by
      rw [hmin_cand k]; dsimp [ξ]; linarith [(hgap_pos k).le])
    ⟨by norm_num, by norm_num⟩ (fun k ↦ by dsimp [ξ]; linarith [(hgap_pos k).le])
    (fun T hT ↦ by
      obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp hT
      exact (hk k le_rfl).symm.trans (witnessSupport_activeSupport k))
    (fun k _ ↦ witnessIter_mem_ball k) hrich
  refine ⟨hC_sym, wit_isZCWPoint, wit_hasRSC, wit_hasRestrictedPGErrorBound, hrich, fun k ↦ ?_,
    K, hrate⟩
  refine ⟨fun h ↦ ?_, hgap_pos k, mul_pos (by norm_num) (hgap_pos k)⟩
  have hx0 : witnessIter k 0 = witnessStar 0 := congrArg (fun v ↦ v 0) h
  simp [witnessIter, witnessStar] at hx0

end DeterministicWitnesses

/-! ### 2. Fair Bernoulli probability helpers & global convergence witness -/

section ProbabilisticHelpersAndWitness

/-- Fair i.i.d. Bernoulli coin-flip measure on `ℕ → Bool` (`p = 1 / 2`). -/
@[nolint defsWithUnderscore]
noncomputable def fairCoinMeasure : Measure (ℕ → Bool) :=
  bernoulliHomMeasure ℕ ⟨1 / 2, by constructor <;> norm_num⟩

private lemma isProb_fairCoinMeasure : IsProbabilityMeasure fairCoinMeasure := by
  dsimp only [fairCoinMeasure]; infer_instance

private lemma condEventProb_fairCoinMeasure_succ (k : ℕ) :
    condEventProb (Filtration.piLE (X := fun _ : ℕ ↦ Bool)) fairCoinMeasure
      (fun j ↦ {ω : ℕ → Bool | ω j = true}) k =ᵐ[fairCoinMeasure] fun _ ↦ (1 / 2 : ℝ) := by
  have : IsProbabilityMeasure fairCoinMeasure := isProb_fairCoinMeasure
  let pHalf : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let S : Set ℕ := {k + 1}
  let T : Set ℕ := Set.Iic k
  have hST : Disjoint S T := Set.disjoint_singleton_left.mpr (by simp [T])
  have hσ_eq : Filtration.piLE (X := fun _ : ℕ ↦ Bool) k =
      MeasurableSpace.comap (fun ω : ℕ → Bool ↦ T.domRestrict ω) MeasurableSpace.pi := by
    rw [Filtration.piLE_eq_comap_frestrictLe]
    refine le_antisymm (Measurable.comap_le ?_) (Measurable.comap_le ?_)
    · have h : Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) k =
          (fun (w : T → Bool) (j : Finset.Iic k) ↦
            w ⟨j.1, Finset.mem_Iic.mp j.2⟩) ∘ fun ω : ℕ → Bool ↦ T.domRestrict ω := rfl
      rw [h]
      exact (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _).comp (comap_measurable _)
    · have h : (fun ω : ℕ → Bool ↦ T.domRestrict ω) =
          (fun (u : Finset.Iic k → Bool) (j : T) ↦
            u ⟨j.1, Finset.mem_Iic.mpr j.2⟩) ∘
            Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) k := rfl
      rw [h]
      exact (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _).comp (comap_measurable _)
  have hindep : Indep
      (MeasurableSpace.comap (fun ω : ℕ → Bool ↦ S.domRestrict ω) MeasurableSpace.pi)
      (Filtration.piLE (X := fun _ : ℕ ↦ Bool) k) fairCoinMeasure := by
    rw [hσ_eq]
    exact indep_comap_domRestrict_bernoulliProdMeasure (fun _ ↦ pHalf) hST
  have hle1 : MeasurableSpace.comap (fun ω : ℕ → Bool ↦ S.domRestrict ω) MeasurableSpace.pi ≤
      (MeasurableSpace.pi : MeasurableSpace (ℕ → Bool)) :=
    (@measurable_pi_iff (ℕ → Bool) (↥S) (fun _ ↦ Bool) MeasurableSpace.pi
      (fun _ ↦ inferInstance) (fun ω ↦ S.domRestrict ω)).mpr
      (fun j ↦ measurable_pi_apply j.1) |>.comap_le
  have hle2 : Filtration.piLE (X := fun _ : ℕ ↦ Bool) k ≤
      (MeasurableSpace.pi : MeasurableSpace (ℕ → Bool)) := Filtration.le _ k
  have hA_m1 : MeasurableSet[MeasurableSpace.comap (fun ω : ℕ → Bool ↦ S.domRestrict ω)
      MeasurableSpace.pi] {ω : ℕ → Bool | ω (k + 1) = true} :=
    ⟨(fun z : S → Bool ↦ z ⟨k + 1, rfl⟩) ⁻¹' {true},
      (measurableSet_singleton true).preimage (measurable_pi_apply _), rfl⟩
  have hf_sm : StronglyMeasurable[MeasurableSpace.comap (fun ω : ℕ → Bool ↦ S.domRestrict ω)
      MeasurableSpace.pi]
      (({ω : ℕ → Bool | ω (k + 1) = true}).indicator (1 : (ℕ → Bool) → ℝ)) :=
    stronglyMeasurable_one.indicator hA_m1
  have hce := condExp_indep_eq (μ := fairCoinMeasure) hle1 hle2 hf_sm hindep
  have hA_top : MeasurableSet ({ω : ℕ → Bool | ω (k + 1) = true}) :=
    (measurableSet_singleton true).preimage (measurable_pi_apply (k + 1))
  have hint : fairCoinMeasure[({ω : ℕ → Bool | ω (k + 1) = true}).indicator
      (1 : (ℕ → Bool) → ℝ)] = (1 / 2 : ℝ) := by
    rw [integral_indicator_one hA_top, fairCoinMeasure, bernoulliHomMeasure_def,
      bernoulliProdMeasure_real_eval_true]
  filter_upwards [hce] with ω hω
  rw [condEventProb_apply, hω, hint]

private lemma measurableSet_fairCoin_succ (k : ℕ) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ Bool) (k + 1)]
      {ω : ℕ → Bool | ω (k + 1) = true} :=
  (measurableSet_singleton true).preimage (Filtration.adapted_piLE (k + 1))

/-- **Joint stochastic global-convergence and safeguard witness**: on `(ℕ → Bool, Filtration.piLE)`
under `fairCoinMeasure` (`p_inj = 1 / 2`), `A k = {ω | ω k = true}`, and random ZCW super
supports `T (k + 1) ω`, every hypothesis of `ae_isZCWPoint_accumulation_of_rzcw_pss` and
`ae_isZCWPoint_all_accumulation_of_safeguard` is jointly satisfied on `lpClosedBall 3 1 10`. -/
theorem witness_ae_isZCWPoint_global_and_safeguard :
    let C := lpClosedBall 3 1 10
    let μ := fairCoinMeasure
    let ℱ : Filtration ℕ MeasurableSpace.pi := Filtration.piLE (X := fun _ : ℕ ↦ Bool)
    let A : ℕ → Set (ℕ → Bool) := fun k ↦ {ω | ω k = true}
    let T : ℕ → (ℕ → Bool) → Finset (Fin 3) := fun k ω ↦ if ω k then {0, 2} else {1, 2}
    let r : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 3) := fun k ω ↦
      if ω k then WithLp.toLp 2 ![2, 0, 1] else WithLp.toLp 2 ![0, 2, 1]
    let cand : ℕ → (ℕ → Bool) → Set (EuclideanSpace ℝ (Fin 3)) := fun k ω ↦
      {witnessIter k, witnessIter (k + 1), r k ω}
    IsProbabilityMeasure μ ∧
      (∀ k, MeasurableSet[ℱ (k + 1)] (A (k + 1))) ∧
      (∀ k T₀, MeasurableSet[ℱ (k + 1)] {ω | T (k + 1) ω = T₀}) ∧
      (∀ k, ∀ᵐ ω ∂μ, condEventProb ℱ μ A k ω = 1 / 2) ∧
      (∀ᵐ ω ∂μ, ∀ k, (cand k ω).Finite ∧ witnessIter k ∈ cand k ω ∧
        witnessIter (k + 1) ∈ cand k ω ∧
        witnessQuadratic (witnessIter (k + 1)) ≤ candMin witnessQuadratic (cand k ω) ∧
        (ω ∈ A (k + 1) → r (k + 1) ω ∈ cand (k + 1) ω ∧
          ∃ zMin ∈ liftedFixedSupport C (T (k + 1) ω),
            IsMinOn witnessQuadratic (liftedFixedSupport C (T (k + 1) ω)) zMin ∧
            witnessQuadratic (r (k + 1) ω) ≤
              candMin witnessQuadratic (liftedFixedSupport C (T (k + 1) ω))) ∧
        witnessIter (k + 1) ∈
          safeguardAdmissible 2 witnessQuadratic (witnessIter k) (cand k ω) 2 1) ∧
      (∀ᵐ _ω ∂μ, ∀ xStar : EuclideanSpace ℝ (Fin 3),
        MapClusterPt xStar atTop (fun k ↦ witnessIter k) →
        IsZCWPoint .type2 C 2 witnessQuadratic witnessQuadraticGrad xStar) := by
  intro C μ ℱ A T r cand
  have : IsProbabilityMeasure μ := isProb_fairCoinMeasure
  have hC_sym : IsSymmetricConstraint .type2 C := isSymmetricConstraint_lpClosedBall 1
  have hA_meas : ∀ k, MeasurableSet[ℱ (k + 1)] (A (k + 1)) := measurableSet_fairCoin_succ
  have hT_meas : ∀ k T₀, MeasurableSet[ℱ (k + 1)] {ω | T (k + 1) ω = T₀} := fun k T₀ ↦ by
    have hpre : {ω : ℕ → Bool | T (k + 1) ω = T₀} =
        (fun ω : ℕ → Bool ↦ ω (k + 1)) ⁻¹'
          {b : Bool | (if b then ({0, 2} : Finset (Fin 3)) else {1, 2}) = T₀} := rfl
    rw [hpre]
    exact MeasurableSet.of_discrete.preimage (Filtration.adapted_piLE (k + 1))
  have hlip : LipschitzGradOnBounded C witnessQuadratic witnessQuadraticGrad :=
    ⟨witnessQuadratic_hasFDerivAt,
      fun _ _ _ ↦ ⟨4, by norm_num, fun u _ v _ ↦ witnessQuadraticGrad_lipschitz u v⟩⟩
  have hx_feas : ∀ k, witnessIter k ∈ C ∩ sparseSet 3 2 := fun k ↦ by
    refine ⟨(mem_lpClosedBall1_3_iff 10 _).mpr ?_, ?_⟩
    · have hp1 : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hp0 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k := by positivity
      change |2 + (1 / 4 : ℝ) ^ k| + |2 + (1 / 4 : ℝ) ^ k| + |(0 : ℝ)| ≤ 10
      rw [abs_zero, add_zero, abs_of_nonneg (by positivity)]; linarith
    · rw [mem_sparseSet_iff, ← card_activeSupport_eq_l0Norm, witnessSupport_activeSupport k]
      simp [witnessSupport]
  have hval_r1 : witnessQuadratic (WithLp.toLp 2 ![2, 0, 1]) = 8 := by
    change 1 * (2 - 2 : ℝ) ^ 2 + 2 * (0 - 2) ^ 2 + 1 * (1 - 1) ^ 2 = 8; norm_num
  have hval_r2 : witnessQuadratic (WithLp.toLp 2 ![0, 2, 1]) = 4 := by
    change 1 * (0 - 2 : ℝ) ^ 2 + 2 * (2 - 2) ^ 2 + 1 * (1 - 1) ^ 2 = 4; norm_num
  have hr1_mem : ∀ ω k, ω (k + 1) = true →
      WithLp.toLp 2 ![2, 0, 1] ∈ liftedFixedSupport C (T (k + 1) ω) := fun ω k hω ↦
    mem_liftedFixedSupport_iff.mpr ⟨(mem_lpClosedBall1_3_iff 10 _).mpr
      (by change |(2 : ℝ)| + |(0 : ℝ)| + |(1 : ℝ)| ≤ 10; norm_num), fun i hi ↦ by
        have hT : T (k + 1) ω = {0, 2} := by simp [T, hω]
        rw [hT]; fin_cases i <;> simp at hi ⊢⟩
  have hr2_mem : ∀ ω k, ¬ ω (k + 1) = true →
      WithLp.toLp 2 ![0, 2, 1] ∈ liftedFixedSupport C (T (k + 1) ω) := fun ω k hω ↦
    mem_liftedFixedSupport_iff.mpr ⟨(mem_lpClosedBall1_3_iff 10 _).mpr
      (by change |(0 : ℝ)| + |(2 : ℝ)| + |(1 : ℝ)| ≤ 10; norm_num), fun i hi ↦ by
        have hT : T (k + 1) ω = {1, 2} := by simp [T, hω]
        rw [hT]; fin_cases i <;> simp at hi ⊢⟩
  have hsolve : ∀ᵐ ω ∂μ, ∀ k, ω ∈ A (k + 1) → IsFullSupport 2 (witnessIter (k + 1)) →
      ∃ zMin ∈ liftedFixedSupport C (T (k + 1) ω),
        IsMinOn witnessQuadratic (liftedFixedSupport C (T (k + 1) ω)) zMin :=
    Eventually.of_forall fun ω k _ _ ↦ by
      by_cases hω : ω (k + 1)
      · refine ⟨WithLp.toLp 2 ![2, 0, 1], hr1_mem ω k hω, fun z hz ↦ ?_⟩
        have hz1 : z 1 = 0 := by
          by_contra hne
          have hm := hz.2 (mem_activeSupport_iff.mpr hne)
          simp [T, hω] at hm
        rw [hval_r1]
        change (8 : ℝ) ≤ 1 * (z 0 - 2) ^ 2 + 2 * (z 1 - 2) ^ 2 + 1 * (z 2 - 1) ^ 2
        rw [hz1]
        nlinarith [sq_nonneg (z 0 - 2), sq_nonneg (z 2 - 1)]
      · refine ⟨WithLp.toLp 2 ![0, 2, 1], hr2_mem ω k hω, fun z hz ↦ ?_⟩
        have hz0 : z 0 = 0 := by
          by_contra hne
          have hm := hz.2 (mem_activeSupport_iff.mpr hne)
          simp [T, hω] at hm
        rw [hval_r2]
        change (4 : ℝ) ≤ 1 * (z 0 - 2) ^ 2 + 2 * (z 1 - 2) ^ 2 + 1 * (z 2 - 1) ^ 2
        rw [hz0]
        nlinarith [sq_nonneg (z 1 - 2), sq_nonneg (z 2 - 1)]
  have hr_cand : ∀ᵐ ω ∂μ, ∀ k, ω ∈ A (k + 1) → IsFullSupport 2 (witnessIter (k + 1)) →
      r (k + 1) ω ∈ cand (k + 1) ω ∧
        witnessQuadratic (r (k + 1) ω) ≤
          candMin witnessQuadratic (liftedFixedSupport C (T (k + 1) ω)) + 0 :=
    Eventually.of_forall fun ω k _ _ ↦ by
      refine ⟨by simp [cand], ?_⟩
      rw [add_zero, candMin_def]
      by_cases hω : ω (k + 1)
      · rw [show r (k + 1) ω = WithLp.toLp 2 ![2, 0, 1] from by simp [r, hω], hval_r1]
        refine le_csInf (Set.Nonempty.image witnessQuadratic ⟨_, hr1_mem ω k hω⟩) ?_
        rintro _ ⟨z, hz, rfl⟩
        have hz1 : z 1 = 0 := by
          by_contra hne; have hm := hz.2 (mem_activeSupport_iff.mpr hne); simp [T, hω] at hm
        change (8 : ℝ) ≤ 1 * (z 0 - 2) ^ 2 + 2 * (z 1 - 2) ^ 2 + 1 * (z 2 - 1) ^ 2
        rw [hz1]
        nlinarith [sq_nonneg (z 0 - 2), sq_nonneg (z 2 - 1)]
      · rw [show r (k + 1) ω = WithLp.toLp 2 ![0, 2, 1] from by simp [r, hω], hval_r2]
        refine le_csInf (Set.Nonempty.image witnessQuadratic ⟨_, hr2_mem ω k hω⟩) ?_
        rintro _ ⟨z, hz, rfl⟩
        have hz0 : z 0 = 0 := by
          by_contra hne; have hm := hz.2 (mem_activeSupport_iff.mpr hne); simp [T, hω] at hm
        change (4 : ℝ) ≤ 1 * (z 0 - 2) ^ 2 + 2 * (z 1 - 2) ^ 2 + 1 * (z 2 - 1) ^ 2
        rw [hz0]
        nlinarith [sq_nonneg (z 1 - 2), sq_nonneg (z 2 - 1)]
  have hval_xk : ∀ k, witnessQuadratic (witnessIter k) = 1 + 3 * (1 / 16 : ℝ) ^ k := fun k ↦ by
    have hp : ((1 / 4 : ℝ) ^ k) ^ 2 = (1 / 16 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    calc witnessQuadratic (witnessIter k)
        = 1 * (2 + (1 / 4 : ℝ) ^ k - 2) ^ 2 + 2 * (2 + (1 / 4 : ℝ) ^ k - 2) ^ 2 +
            1 * (0 - 1 : ℝ) ^ 2 := rfl
      _ = 1 + 3 * ((1 / 4 : ℝ) ^ k) ^ 2 := by ring
      _ = 1 + 3 * (1 / 16 : ℝ) ^ k := by rw [hp]
  have hacc : ∀ᵐ ω ∂μ, ∀ k,
      witnessQuadratic (witnessIter (k + 1)) ≤ candMin witnessQuadratic (cand k ω) + 0 :=
    Eventually.of_forall fun ω k ↦ by
      rw [add_zero, candMin_def]
      refine le_csInf (Set.Nonempty.image witnessQuadratic ⟨witnessIter k, by simp [cand]⟩) ?_
      rintro _ ⟨z, hz, rfl⟩
      simp only [cand, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      have hp : (0 : ℝ) < (1 / 16 : ℝ) ^ k := by positivity
      have hp1 : (1 / 16 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rcases hz with rfl | rfl | rfl
      · rw [hval_xk, hval_xk, pow_succ]; linarith
      · exact le_rfl
      · rw [hval_xk, pow_succ]
        by_cases hω : ω k
        · rw [show r k ω = WithLp.toLp 2 ![2, 0, 1] from by simp [r, hω], hval_r1]; linarith
        · rw [show r k ω = WithLp.toLp 2 ![0, 2, 1] from by simp [r, hω], hval_r2]; linarith
  have hx_tend : Tendsto witnessIter atTop (𝓝 witnessStar) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 2))
      (by norm_num : (1 / 4 : ℝ) < 1)
    refine Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
    rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
    have hsq : (witnessIter k 0 - witnessStar 0) ^ 2 + (witnessIter k 1 - witnessStar 1) ^ 2 +
        (witnessIter k 2 - witnessStar 2) ^ 2 = 2 * ((1 / 4 : ℝ) ^ k) ^ 2 := by
      change (2 + (1 / 4 : ℝ) ^ k - 2) ^ 2 + (2 + (1 / 4 : ℝ) ^ k - 2) ^ 2 +
        (0 - 0 : ℝ) ^ 2 = 2 * ((1 / 4 : ℝ) ^ k) ^ 2
      ring
    change (witnessIter k 0 - witnessStar 0) ^ 2 + (witnessIter k 1 - witnessStar 1) ^ 2 +
      (witnessIter k 2 - witnessStar 2) ^ 2 < ε ^ 2
    rw [hsq]
    have hpow : (1 / 4 : ℝ) ^ k < ε / 2 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans_lt hK
    have hp0 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k := by positivity
    nlinarith
  have hx_clust_eq : ∀ xStar : EuclideanSpace ℝ (Fin 3),
      MapClusterPt xStar atTop witnessIter → xStar = witnessStar := fun xStar hc ↦ by
    obtain ⟨φ, hφ_mono, hφ_t⟩ := hc.tendsto_subseq
    exact tendsto_nhds_unique hφ_t (hx_tend.comp hφ_mono.tendsto_atTop)
  have hzcw := ae_isZCWPoint_all_accumulation_of_safeguard (n := 3) (s := 2) hC_sym hlip
    (ℱ := ℱ) (μ := μ) (x := fun k _ ↦ witnessIter k) (cand := cand) (ξ := fun _ _ ↦ 0)
    (A := A) (T := T) (r := r) (εT := fun _ _ ↦ 0) (p_inj := 1 / 2) (α := 2) (δ_supp := 1)
    (fun _ ↦ measurable_const) hA_meas hT_meas
    (Eventually.of_forall fun _ ↦
      (isCompact_lpClosedBall 3 1 10).isBounded.subset fun _ hx ↦ hx.1.1)
    (Eventually.of_forall fun _ ↦ hx_feas) (Eventually.of_forall fun _ _ ↦ by simp [cand])
    (Eventually.of_forall fun _ _ ↦ by simp [cand]) hacc
    (Eventually.of_forall fun _ k ↦ by
      rw [hval_xk, hval_xk, pow_succ]
      have hp : (0 : ℝ) < (1 / 16 : ℝ) ^ k := by positivity
      linarith)
    (Eventually.of_forall fun _ ↦ Or.inl summable_zero) (by norm_num)
    (fun k ↦ by filter_upwards [condEventProb_fairCoinMeasure_succ k] with ω hω _; exact hω.ge)
    (Eventually.of_forall fun ω xStar hc _ TStar hTStar ⟨y, hy, hlt⟩ ↦ by
      obtain rfl := hx_clust_eq xStar hc
      exact absurd hlt (not_lt_of_ge (wit_isZCWPoint.2 TStar hTStar y hy)))
    hsolve hr_cand (Eventually.of_forall fun _ ↦ tendsto_const_nhds) (by norm_num) (by norm_num)
    (Eventually.of_forall fun _ ↦ by
      rw [isFullSupport_iff, ← card_activeSupport_eq_l0Norm, witnessSupport_activeSupport 0]
      simp [witnessSupport])
    (Eventually.of_forall fun _ i hi ↦ by
      rw [witnessSupport_activeSupport 0] at hi
      fin_cases i
      · change (2 : ℝ) ≤ |2 + (1 / 4 : ℝ) ^ 0|; norm_num
      · change (2 : ℝ) ≤ |2 + (1 / 4 : ℝ) ^ 0|; norm_num
      · simp [witnessSupport] at hi)
    (Eventually.of_forall fun _ k ↦ by
      refine mem_safeguardAdmissible_iff.mpr ⟨by simp [cand], ?_, fun i hi ↦ ?_, Or.inl ?_⟩
      · rw [isFullSupport_iff, ← card_activeSupport_eq_l0Norm,
          witnessSupport_activeSupport (k + 1)]
        simp [witnessSupport]
      · rw [witnessSupport_activeSupport (k + 1)] at hi
        have hge0 : (2 : ℝ) ≤ |witnessIter (k + 1) 0| := by
          change (2 : ℝ) ≤ |2 + (1 / 4 : ℝ) ^ (k + 1)|
          rw [abs_of_nonneg (by positivity)]
          linarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (k + 1) by positivity]
        have hge1 : (2 : ℝ) ≤ |witnessIter (k + 1) 1| := by
          change (2 : ℝ) ≤ |2 + (1 / 4 : ℝ) ^ (k + 1)|
          rw [abs_of_nonneg (by positivity)]
          linarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (k + 1) by positivity]
        fin_cases i
        · exact hge0
        · exact hge1
        · simp [witnessSupport] at hi
      · rw [witnessSupport_activeSupport (k + 1), witnessSupport_activeSupport k])
    (Eventually.of_forall fun _ xStar hc _ ↦ by
      obtain rfl := hx_clust_eq xStar hc; exact wit_isZCWPoint.1)
  have hfull_succ : ∀ k, IsFullSupport 2 (witnessIter (k + 1)) := fun k ↦ by
    rw [isFullSupport_iff, ← card_activeSupport_eq_l0Norm, witnessSupport_activeSupport (k + 1)]
    simp [witnessSupport]
  have hsafe_mem : ∀ᵐ ω ∂μ, ∀ k,
      witnessIter (k + 1) ∈ safeguardAdmissible 2 witnessQuadratic (witnessIter k) (cand k ω) 2 1 :=
    Eventually.of_forall fun _ k ↦ by
      refine mem_safeguardAdmissible_iff.mpr
        ⟨by simp [cand], hfull_succ k, fun i hi ↦ ?_, Or.inl ?_⟩
      · rw [witnessSupport_activeSupport (k + 1)] at hi
        have hge0 : (2 : ℝ) ≤ |witnessIter (k + 1) 0| := by
          change (2 : ℝ) ≤ |2 + (1 / 4 : ℝ) ^ (k + 1)|
          rw [abs_of_nonneg (by positivity)]
          linarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (k + 1) by positivity]
        have hge1 : (2 : ℝ) ≤ |witnessIter (k + 1) 1| := by
          change (2 : ℝ) ≤ |2 + (1 / 4 : ℝ) ^ (k + 1)|
          rw [abs_of_nonneg (by positivity)]
          linarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (k + 1) by positivity]
        fin_cases i
        · exact hge0
        · exact hge1
        · simp [witnessSupport] at hi
      · rw [witnessSupport_activeSupport (k + 1), witnessSupport_activeSupport k]
  have hjoint : ∀ᵐ ω ∂μ, ∀ k, (cand k ω).Finite ∧ witnessIter k ∈ cand k ω ∧
      witnessIter (k + 1) ∈ cand k ω ∧
      witnessQuadratic (witnessIter (k + 1)) ≤ candMin witnessQuadratic (cand k ω) ∧
      (ω ∈ A (k + 1) → r (k + 1) ω ∈ cand (k + 1) ω ∧
        ∃ zMin ∈ liftedFixedSupport C (T (k + 1) ω),
          IsMinOn witnessQuadratic (liftedFixedSupport C (T (k + 1) ω)) zMin ∧
          witnessQuadratic (r (k + 1) ω) ≤
            candMin witnessQuadratic (liftedFixedSupport C (T (k + 1) ω))) ∧
      witnessIter (k + 1) ∈
        safeguardAdmissible 2 witnessQuadratic (witnessIter k) (cand k ω) 2 1 := by
    filter_upwards [hacc, hsolve, hr_cand, hsafe_mem] with ω haccω hsolveω hrcandω hsafeω k
    refine ⟨by simp [cand], by simp [cand], by simp [cand],
      (by have h := haccω k; rwa [add_zero] at h), fun hωA ↦ ?_, hsafeω k⟩
    obtain ⟨zMin, hzMin, hmin⟩ := hsolveω k hωA (hfull_succ k)
    obtain ⟨hrin, hrle⟩ := hrcandω k hωA (hfull_succ k)
    exact ⟨hrin, zMin, hzMin, hmin, (by have h := hrle; rwa [add_zero] at h)⟩
  exact ⟨isProb_fairCoinMeasure, hA_meas, hT_meas, condEventProb_fairCoinMeasure_succ, hjoint,
    hzcw⟩

end ProbabilisticHelpersAndWitness

/-! ### 3. Compiling errata counterexamples on genuine carriers -/

section ErrataCounterexamples

/-- Smooth strongly convex quadratic `(x₀ - 1)² + x₁²` on `EuclideanSpace ℝ (Fin 2)` used in
errata counterexamples. -/
@[nolint defsWithUnderscore]
def errataQuadratic (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 0 - 1) ^ 2 + (x 1) ^ 2

/-- Gradient of `errataQuadratic`. -/
@[nolint defsWithUnderscore]
def errataQuadraticGrad (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2 * (x 0 - 1), 2 * x 1]

/-- Full-support point `(3/2, 0)` that violates basic feasibility for `errataQuadratic`. -/
@[nolint defsWithUnderscore]
noncomputable def errataStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 2, 0]

private lemma errataQuadratic_hasFDerivAt (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt errataQuadratic (innerSL ℝ (errataQuadraticGrad x)) x := by
  have hcoord : ∀ j : Fin 2, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z j)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j) x := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).hasFDerivAt
  have h0 := ((hcoord 0).sub_const 1).pow 2
  have h1 := (hcoord 1).pow 2
  refine (h0.add h1).congr_fderiv ?_
  ext h
  simp only [add_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
    innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, errataQuadraticGrad,
    RCLike.inner_apply, conj_trivial]
  change 2 * (x 0 - 1) ^ (2 - 1) * h 0 + 2 * x 1 ^ (2 - 1) * h 1 =
    h 0 * (2 * (x 0 - 1)) + h 1 * (2 * x 1)
  ring

private lemma errataQuadraticGrad_lipschitz (u v : EuclideanSpace ℝ (Fin 2)) :
    ‖errataQuadraticGrad u - errataQuadraticGrad v‖ ≤ 2 * ‖u - v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  change (2 * (u 0 - 1) - 2 * (v 0 - 1)) ^ 2 + (2 * u 1 - 2 * v 1) ^ 2 ≤
    2 ^ 2 * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2)
  nlinarith

private lemma errataStar_unique_zcwSuperSupport {TStar : Finset (Fin 2)}
    (hT : IsZCWSuperSupport .type2 1 errataQuadraticGrad errataStar TStar) : TStar = {1} := by
  rcases hT with ⟨qStar, jStar, _, _, _, hexch, _, hTeq, hcard⟩
  have hact : activeSupport errataStar = {0} := by
    ext i; fin_cases i <;> simp [errataStar]
  have hq : qStar = 0 := by
    have hm := (mem_leastActiveIndices_iff.mp hexch.1).1
    rw [hact, Finset.mem_singleton] at hm; exact hm
  have hj : jStar = 1 := by
    have hm := hexch.2.2.1
    fin_cases jStar
    · simp [errataStar] at hm
    · rfl
  have h1T : (1 : Fin 2) ∈ TStar := by rw [hTeq, hq, hj]; simp
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  rw [ha, Finset.mem_singleton] at h1T
  rw [ha, h1T]

private lemma errataStar_not_zcw :
    ¬ IsZCWPoint .type2 Set.univ 1 errataQuadratic errataQuadraticGrad errataStar := by
  intro ⟨⟨_, hvi⟩, _⟩
  have h0 : IsSuperSupport 1 errataStar {0} := by
    refine ⟨by simp, fun i hi ↦ ?_⟩
    fin_cases i <;> simp [errataStar] at hi ⊢
  have hge := hvi {0} h0 (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) trivial
  rw [← inner_eq_inner_restrictSupport] at hge
  have he : embedSupport ({0} : Finset (Fin 2))
      (WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) - restrictSupport {0} errataStar) =
      WithLp.toLp 2 ![-1 / 2, 0] := by
    ext i; fin_cases i
    · rw [embedSupport_apply_mem _ (by simp)]
      change (1 : ℝ) - 3 / 2 = -1 / 2; ring
    · rw [embedSupport_apply_notMem _ (by simp)]; rfl
  rw [he, PiLp.inner_apply, Fin.sum_univ_two] at hge
  simp only [RCLike.inner_apply, conj_trivial] at hge
  dsimp only [errataQuadraticGrad, errataStar] at hge
  change 0 ≤ (-1 / 2 : ℝ) * (2 * (3 / 2 - 1)) + 0 * (2 * 0) at hge
  linarith

/-- **Counterexample to unguarded Lemma 2 (`RZCW-PSS.tex` L1830–1858)**:
with `n = 2, s = 1, C = Set.univ` (closed, convex, type-2 symmetric), smooth quadratic
`errataQuadratic x = (x₀ - 1)² + x₁²` (bounded sublevels, globally `2`-Lipschitz gradient), and
full-support point `errataStar = (3/2, 0)` violating ZCW stationarity, every ZCW super support
`T*` of `errataStar` equals `{1}`, where `min_{supp(z) ⊆ {1}} f(z) = 1 > 1/4 = f(errataStar)`.
Hence no `δ > 0` yields restricted descent `≤ f(errataStar) - δ`. -/
theorem counterexample_activation_to_swap_without_basicFeasible :
    IsSymmetricConstraint .type2 (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      errataStar ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∩ sparseSet 2 1 ∧
      IsFullSupport 1 errataStar ∧
      LipschitzGradOnBounded Set.univ errataQuadratic errataQuadraticGrad ∧
      Bornology.IsBounded (feasibleSublevel Set.univ 1 errataQuadratic errataStar) ∧
      ¬ IsZCWPoint .type2 Set.univ 1 errataQuadratic errataQuadraticGrad errataStar ∧
      (∀ TStar : Finset (Fin 2),
        IsZCWSuperSupport .type2 1 errataQuadraticGrad errataStar TStar →
        TStar = {1} ∧
          (∀ z ∈ liftedFixedSupport Set.univ TStar,
            errataQuadratic errataStar + 3 / 4 ≤ errataQuadratic z) ∧
          ¬ ∃ δ > 0, ∀ zMin ∈ liftedFixedSupport Set.univ TStar,
            (∀ z ∈ liftedFixedSupport Set.univ TStar, errataQuadratic zMin ≤ errataQuadratic z) →
            errataQuadratic zMin ≤ errataQuadratic errataStar - δ) := by
  refine ⟨isSymmetricConstraint_univ, ⟨trivial, ?_⟩, ?_,
    ⟨errataQuadratic_hasFDerivAt,
      fun _ _ _ ↦ ⟨2, by norm_num, fun u _ v _ ↦ errataQuadraticGrad_lipschitz u v⟩⟩,
    ?_, errataStar_not_zcw, fun TStar hT ↦ ?_⟩
  · rw [mem_sparseSet_iff, ← card_activeSupport_eq_l0Norm]
    have ha : activeSupport errataStar = {0} := by
      ext i; fin_cases i <;> simp [errataStar]
    rw [ha]; simp
  · rw [isFullSupport_iff, ← card_activeSupport_eq_l0Norm]
    have ha : activeSupport errataStar = {0} := by
      ext i; fin_cases i <;> simp [errataStar]
    rw [ha]; simp
  · rw [Metric.isBounded_iff_subset_closedBall (WithLp.toLp 2 ![1, 0])]
    refine ⟨1, fun z hz ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hf : (z 0 - 1) ^ 2 + (z 1) ^ 2 ≤ (3 / 2 - 1 : ℝ) ^ 2 + 0 ^ 2 := hz.2
    change (z 0 - 1) ^ 2 + (z 1 - 0) ^ 2 ≤ 1 ^ 2
    linarith
  · obtain rfl := errataStar_unique_zcwSuperSupport hT
    have hge : ∀ z ∈ liftedFixedSupport Set.univ ({1} : Finset (Fin 2)),
        errataQuadratic errataStar + 3 / 4 ≤ errataQuadratic z := fun z hz ↦ by
      have hz0 : z 0 = 0 := by
        by_contra hne
        have hm := hz.2 (mem_activeSupport_iff.mpr hne)
        simp at hm
      change (3 / 2 - 1 : ℝ) ^ 2 + 0 ^ 2 + 3 / 4 ≤ (z 0 - 1) ^ 2 + (z 1) ^ 2
      rw [hz0]
      nlinarith [sq_nonneg (z 1)]
    refine ⟨rfl, hge, ?_⟩
    rintro ⟨δ, hδ, hmin⟩
    have h0_mem :
        (0 : EuclideanSpace ℝ (Fin 2)) ∈ liftedFixedSupport Set.univ ({1} : Finset (Fin 2)) :=
      mem_liftedFixedSupport_iff.mpr ⟨trivial, by simp⟩
    have h0_min :
        ∀ z ∈ liftedFixedSupport Set.univ ({1} : Finset (Fin 2)),
          errataQuadratic 0 ≤ errataQuadratic z := fun z hz ↦ by
      have hz0 : z 0 = 0 := by
        by_contra hne; have hm := hz.2 (mem_activeSupport_iff.mpr hne); simp at hm
      simp only [errataQuadratic, PiLp.zero_apply, hz0]; nlinarith [sq_nonneg (z 1)]
    have hle := hmin 0 h0_mem h0_min
    have hge0 := hge 0 h0_mem
    linarith

/-- **Counterexample to unguarded Theorem 3 and
Corollary 1**: on `n = 2, s = 1, C = Set.univ`,
`errataQuadratic x = (x₀ - 1)² + x₁²`, genuine fair Bernoulli activation `A^k = {ω | ω k = true}`
(`p_inj = 1 / 2`), and `x^k = (3/2 + 2^{-(k+1)}, 0) → errataStar = (3/2, 0)`, every hypothesis of
Theorem 3 and Corollary 1 holds (without basic
feasibility), including sublevel boundedness, global `2`-Lipschitz gradient, `ξ^k = 0`, uniform
support hitting with `c₀ = 1`, restricted ZCW minimization with `ε_T^k = 0`, and safeguard
admissibility (`α = 3 / 2, δ_supp = 1`). Yet `errataStar` is a full-support accumulation point on
every sample path and violates `IsZCWPoint`. -/
theorem counterexample_rzcw_pss_zcw_without_basicFeasible :
    let μ := fairCoinMeasure
    let ℱ : Filtration ℕ MeasurableSpace.pi := Filtration.piLE (X := fun _ : ℕ ↦ Bool)
    let x : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2) := fun k _ ↦
      WithLp.toLp 2 ![3 / 2 + (1 / 2 : ℝ) ^ (k + 1), 0]
    let cand : ℕ → (ℕ → Bool) → Set (EuclideanSpace ℝ (Fin 2)) := fun k _ ↦
      {WithLp.toLp 2 ![3 / 2 + (1 / 2 : ℝ) ^ (k + 1), 0],
       WithLp.toLp 2 ![3 / 2 + (1 / 2 : ℝ) ^ (k + 2), 0], 0}
    let A : ℕ → Set (ℕ → Bool) := fun k ↦ {ω | ω k = true}
    let T : ℕ → (ℕ → Bool) → Finset (Fin 2) := fun _ _ ↦ {1}
    let r : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
    IsProbabilityMeasure μ ∧
      IsSymmetricConstraint .type2 (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      LipschitzGradOnBounded Set.univ errataQuadratic errataQuadraticGrad ∧
      (∀ k, Measurable[ℱ k] (x (k + 1))) ∧
      (∀ k, MeasurableSet[ℱ (k + 1)] (A (k + 1))) ∧
      (∀ k T₀, MeasurableSet[ℱ (k + 1)] {ω | T (k + 1) ω = T₀}) ∧
      (∀ᵐ ω ∂μ, Bornology.IsBounded (feasibleSublevel Set.univ 1 errataQuadratic (x 0 ω))) ∧
      (∀ᵐ ω ∂μ, ∀ k, x k ω ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∩ sparseSet 2 1) ∧
      (∀ᵐ ω ∂μ, ∀ k, (cand k ω).Finite ∧ x k ω ∈ cand k ω ∧ x (k + 1) ω ∈ cand k ω) ∧
      (∀ᵐ ω ∂μ, ∀ k, errataQuadratic (x (k + 1) ω) ≤ candMin errataQuadratic (cand k ω) + 0 ∧
        errataQuadratic (x (k + 1) ω) ≤ errataQuadratic (x k ω)) ∧
      (∀ k, ∀ᵐ ω ∂μ, IsFullSupport 1 (x (k + 1) ω) → (1 / 2 : ℝ) ≤ condEventProb ℱ μ A k ω) ∧
      (∀ᵐ ω ∂μ, ∀ xStar : EuclideanSpace ℝ (Fin 2),
        MapClusterPt xStar atTop (fun k ↦ x k ω) → IsFullSupport 1 xStar →
        ∀ TStar : Finset (Fin 2), IsZCWSuperSupport .type2 1 errataQuadraticGrad xStar TStar →
        ∃ N ∈ 𝓝 xStar, ∃ c₀ > 0, ∀ k, x (k + 1) ω ∈ N → IsFullSupport 1 (x (k + 1) ω) →
          c₀ * condEventProb ℱ μ A k ω ≤
            condEventProb ℱ μ (fun j ↦ A j ∩ {ω' | T j ω' = TStar}) k ω) ∧
      (∀ᵐ ω ∂μ, ∀ k, ω ∈ A (k + 1) → IsFullSupport 1 (x (k + 1) ω) →
        (∃ zMin ∈ liftedFixedSupport Set.univ (T (k + 1) ω),
          IsMinOn errataQuadratic (liftedFixedSupport Set.univ (T (k + 1) ω)) zMin) ∧
        r (k + 1) ω ∈ cand (k + 1) ω ∧
        errataQuadratic (r (k + 1) ω) ≤
          candMin errataQuadratic (liftedFixedSupport Set.univ (T (k + 1) ω)) + 0) ∧
      (∀ᵐ ω ∂μ, IsFullSupport 1 (x 0 ω) ∧
        (∀ i ∈ activeSupport (x 0 ω), (3 / 2 : ℝ) ≤ |x 0 ω i|) ∧
        (∀ k, x (k + 1) ω ∈
          safeguardAdmissible 1 errataQuadratic (x k ω) (cand k ω) (3 / 2) 1)) ∧
      ¬ (∀ᵐ ω ∂μ, ∀ xStar : EuclideanSpace ℝ (Fin 2),
        MapClusterPt xStar atTop (fun k ↦ x k ω) → IsFullSupport 1 xStar →
        IsZCWPoint .type2 Set.univ 1 errataQuadratic errataQuadraticGrad xStar) ∧
      ¬ (∀ᵐ ω ∂μ, ∀ xStar : EuclideanSpace ℝ (Fin 2),
        MapClusterPt xStar atTop (fun k ↦ x k ω) →
        IsZCWPoint .type2 Set.univ 1 errataQuadratic errataQuadraticGrad xStar) := by
  intro μ ℱ x cand A T r
  have : IsProbabilityMeasure μ := isProb_fairCoinMeasure
  have hx_supp : ∀ k ω, activeSupport (x k ω) = {0} := fun k ω ↦ by
    ext i; fin_cases i
    · rw [mem_activeSupport_iff, Finset.mem_singleton]
      have hne : x k ω 0 ≠ 0 := by
        change 3 / 2 + (1 / 2 : ℝ) ^ (k + 1) ≠ 0; positivity
      exact ⟨fun _ ↦ rfl, fun _ ↦ hne⟩
    · simp [x]
  have hx_tend : Tendsto (fun k ↦ WithLp.toLp 2 ![3 / 2 + (1 / 2 : ℝ) ^ (k + 1), 0])
      atTop (𝓝 errataStar) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
    rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    change (3 / 2 + (1 / 2 : ℝ) ^ (k + 1) - 3 / 2) ^ 2 + (0 - 0 : ℝ) ^ 2 < ε ^ 2
    rw [add_sub_cancel_left, sub_self]
    have hp : (1 / 2 : ℝ) ^ (k + 1) < ε :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : K ≤ k + 1)).trans_lt hK
    have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
    nlinarith
  have hnot_zcw_ae : ¬ (∀ᵐ ω ∂μ, ∀ xStar : EuclideanSpace ℝ (Fin 2),
      MapClusterPt xStar atTop (fun k ↦ x k ω) → IsFullSupport 1 xStar →
      IsZCWPoint .type2 Set.univ 1 errataQuadratic errataQuadraticGrad xStar) := by
    intro h
    obtain ⟨ω, hω⟩ := h.exists
    exact errataStar_not_zcw (hω errataStar hx_tend.mapClusterPt (by
      rw [isFullSupport_iff, ← card_activeSupport_eq_l0Norm]
      have ha : activeSupport errataStar = {0} := by
        ext i; fin_cases i <;> simp [errataStar]
      rw [ha]; simp))
  have hnot_all_ae : ¬ (∀ᵐ ω ∂μ, ∀ xStar : EuclideanSpace ℝ (Fin 2),
      MapClusterPt xStar atTop (fun k ↦ x k ω) →
      IsZCWPoint .type2 Set.univ 1 errataQuadratic errataQuadraticGrad xStar) := fun h ↦
    hnot_zcw_ae (h.mono fun ω hω xStar hc _ ↦ hω xStar hc)
  have hx_dec : ∀ k, errataQuadratic (WithLp.toLp 2 ![3 / 2 + (1 / 2 : ℝ) ^ (k + 2), 0]) ≤
      errataQuadratic (WithLp.toLp 2 ![3 / 2 + (1 / 2 : ℝ) ^ (k + 1), 0]) := fun k ↦ by
    have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
    have hp : (1 / 2 : ℝ) ^ (k + 2) = (1 / 2) * (1 / 2) ^ (k + 1) := by rw [pow_succ]; ring
    change (3 / 2 + (1 / 2 : ℝ) ^ (k + 2) - 1) ^ 2 + 0 ^ 2 ≤
      (3 / 2 + (1 / 2 : ℝ) ^ (k + 1) - 1) ^ 2 + 0 ^ 2
    rw [hp]
    nlinarith
  have hx_lt_zero : ∀ k,
      errataQuadratic (WithLp.toLp 2 ![3 / 2 + (1 / 2 : ℝ) ^ (k + 2), 0]) ≤
        errataQuadratic 0 := fun k ↦ by
    have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 2) := by positivity
    have hp1 : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 / 4 := by
      have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) (by omega : 2 ≤ k + 2)
      norm_num at this ⊢; exact this
    change (3 / 2 + (1 / 2 : ℝ) ^ (k + 2) - 1) ^ 2 + 0 ^ 2 ≤ (0 - 1 : ℝ) ^ 2 + 0 ^ 2
    nlinarith
  refine ⟨isProb_fairCoinMeasure, isSymmetricConstraint_univ,
    ⟨errataQuadratic_hasFDerivAt,
      fun _ _ _ ↦ ⟨2, by norm_num, fun u _ v _ ↦ errataQuadraticGrad_lipschitz u v⟩⟩,
    fun _ ↦ measurable_const, measurableSet_fairCoin_succ,
    fun k T₀ ↦ by dsimp only [T]; exact MeasurableSet.const _,
    Eventually.of_forall fun ω ↦ ?_,
    Eventually.of_forall fun ω k ↦ ⟨trivial, ?_⟩,
    Eventually.of_forall fun ω k ↦ ⟨by simp [cand], by simp [cand, x], by simp [cand, x]⟩,
    Eventually.of_forall fun ω k ↦ ⟨?_, hx_dec k⟩,
    fun k ↦ by filter_upwards [condEventProb_fairCoinMeasure_succ k] with ω hω _; exact hω.ge,
    Eventually.of_forall fun ω xStar hc _ TStar hTStar ↦ ?_,
    Eventually.of_forall fun ω k _ _ ↦ ?_,
    Eventually.of_forall fun ω ↦ ⟨?_, fun i hi ↦ ?_, fun k ↦ ?_⟩,
    hnot_zcw_ae, hnot_all_ae⟩
  · rw [Metric.isBounded_iff_subset_closedBall (WithLp.toLp 2 ![1, 0])]
    refine ⟨1, fun z hz ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hf : (z 0 - 1) ^ 2 + (z 1) ^ 2 ≤ (3 / 2 + (1 / 2 : ℝ) ^ (0 + 1) - 1) ^ 2 + 0 ^ 2 :=
      hz.2
    change (z 0 - 1) ^ 2 + (z 1 - 0) ^ 2 ≤ 1 ^ 2
    norm_num at hf; linarith
  · rw [mem_sparseSet_iff, ← card_activeSupport_eq_l0Norm, hx_supp k ω]; simp
  · rw [add_zero, candMin_def]
    refine le_csInf (Set.Nonempty.image errataQuadratic
      ⟨WithLp.toLp 2 ![3 / 2 + (1 / 2 : ℝ) ^ (k + 1), 0], by simp [cand]⟩) ?_
    rintro _ ⟨z, hz, rfl⟩
    simp only [cand, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact hx_dec k
    · exact le_rfl
    · exact hx_lt_zero k
  · have hxStar : xStar = errataStar := tendsto_nhds_unique
      hc.tendsto_subseq.choose_spec.2 (hx_tend.comp hc.tendsto_subseq.choose_spec.1.tendsto_atTop)
    subst hxStar
    obtain rfl := errataStar_unique_zcwSuperSupport hTStar
    refine ⟨Set.univ, Filter.univ_mem, 1, zero_lt_one, fun k _ _ ↦ ?_⟩
    simp [T]
  · refine ⟨⟨0, mem_liftedFixedSupport_iff.mpr ⟨trivial, by simp [T]⟩, fun z hz ↦ ?_⟩,
        by simp [cand, r], ?_⟩
    · have hz0 : z 0 = 0 := by
        by_contra hne; have hm := hz.2 (mem_activeSupport_iff.mpr hne); simp [T] at hm
      change (0 - 1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 ≤ (z 0 - 1) ^ 2 + (z 1) ^ 2
      rw [hz0]; nlinarith [sq_nonneg (z 1)]
    · rw [add_zero, candMin_def]
      refine le_csInf (Set.Nonempty.image errataQuadratic ⟨0, mem_liftedFixedSupport_iff.mpr
          ⟨trivial, by simp [T]⟩⟩) ?_
      rintro _ ⟨z, hz, rfl⟩
      have hz0 : z 0 = 0 := by
        by_contra hne; have hm := hz.2 (mem_activeSupport_iff.mpr hne); simp [T] at hm
      dsimp only [r]
      change (0 - 1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 ≤ (z 0 - 1) ^ 2 + (z 1) ^ 2
      rw [hz0]; nlinarith [sq_nonneg (z 1)]
  · rw [isFullSupport_iff, ← card_activeSupport_eq_l0Norm, hx_supp 0 ω]; simp
  · rw [hx_supp 0 ω, Finset.mem_singleton] at hi; subst hi
    simp [x]; norm_num
  · refine mem_safeguardAdmissible_iff.mpr ⟨by simp [cand, x], ?_, fun i hi ↦ ?_, Or.inl ?_⟩
    · rw [isFullSupport_iff, ← card_activeSupport_eq_l0Norm, hx_supp (k + 1) ω]; simp
    · rw [hx_supp (k + 1) ω, Finset.mem_singleton] at hi; subst hi
      change (3 / 2 : ℝ) ≤ |3 / 2 + (1 / 2 : ℝ) ^ (k + 2)|
      rw [abs_of_nonneg (by positivity)]
      linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 2) by positivity]
    · rw [hx_supp (k + 1) ω, hx_supp k ω]

/-- **Non-vacuity witness for `ae_isZCWPoint_accumulation_of_pg_candidates` on
`C = Set.univ`**: on unconstrained `ℝ²` (`s = 1`) with `errataQuadratic x = (x₀ - 1)² + x₁²`,
fair Bernoulli activation `A^k = {ω | ω k = true}` (`p_inj = 1 / 2`), finite candidate sets
`cand k ω` of cardinality `≤ 4`, adaptive backtracking parameter `L k ω = 2 > L₀ = 1` (with
`L' = 1` genuinely failing quadratic majorization), and strictly non-stationary iterates
`x^k = (1 + 2^{-(k+1)}, 0) → (1, 0)` having nonzero active gradient `g_{T^*}(x^k) ≠ 0` at every
`k`, every hypothesis of `ae_isZCWPoint_accumulation_of_pg_candidates` holds and yields
almost-sure `IsZCWPoint` stationarity at the relative-interior limit `(1, 0)`. -/
theorem witness_ae_isZCWPoint_pg_candidates :
    let μ := fairCoinMeasure
    let x : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2) := fun k _ ↦
      WithLp.toLp 2 ![1 + (1 / 2 : ℝ) ^ (k + 1), 0]
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let cand : ℕ → (ℕ → Bool) → Set (EuclideanSpace ℝ (Fin 2)) := fun k _ ↦
      {WithLp.toLp 2 ![1 + (1 / 2 : ℝ) ^ (k + 1), 0],
       WithLp.toLp 2 ![1 + (1 / 2 : ℝ) ^ (k + 2), 0], xStar, 0}
    let ξ : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦
      (1 / 4 : ℝ) * candGap errataQuadratic (x k ω) (cand k ω)
    let L : ℕ → (ℕ → Bool) → ℝ := fun _ _ ↦ 2
    (∀ k ω, restrictSupport (activeSupport (x k ω)) (errataQuadraticGrad (x k ω)) ≠ 0) ∧
      (∀ᵐ ω ∂μ, ∀ k, (cand k ω).Finite ∧
        activeSupportPGTrial Set.univ (L k ω) errataQuadraticGrad (x k ω) ∈ cand k ω ∧
        errataQuadratic (x (k + 1) ω) ≤ candMin errataQuadratic (cand k ω) + ξ k ω) ∧
      (∀ᵐ ω ∂μ, ∀ xLim : EuclideanSpace ℝ (Fin 2),
        MapClusterPt xLim atTop (fun k ↦ x k ω) → IsFullSupport 1 xLim →
        IsZCWPoint .type2 Set.univ 1 errataQuadratic errataQuadraticGrad xLim) := by
  intro μ x xStar cand ξ L
  let ℱ : Filtration ℕ MeasurableSpace.pi := Filtration.piLE (X := fun _ : ℕ ↦ Bool)
  let A : ℕ → Set (ℕ → Bool) := fun k ↦ {ω | ω k = true}
  let T : ℕ → (ℕ → Bool) → Finset (Fin 2) := fun _ _ ↦ {1}
  let r : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
  have : IsProbabilityMeasure μ := isProb_fairCoinMeasure
  have hlip : LipschitzGradOnBounded Set.univ errataQuadratic errataQuadraticGrad :=
    ⟨errataQuadratic_hasFDerivAt,
      fun _ _ _ ↦ ⟨2, by norm_num, fun u _ v _ ↦ errataQuadraticGrad_lipschitz u v⟩⟩
  have hx_supp : ∀ k ω, activeSupport (x k ω) = {0} := fun k ω ↦ by
    ext i; fin_cases i
    · rw [mem_activeSupport_iff, Finset.mem_singleton]
      have hne : x k ω 0 ≠ 0 := by
        change 1 + (1 / 2 : ℝ) ^ (k + 1) ≠ 0; positivity
      exact ⟨fun _ ↦ rfl, fun _ ↦ hne⟩
    · simp [x]
  have hx_grad_nz :
      ∀ k ω, restrictSupport (activeSupport (x k ω)) (errataQuadraticGrad (x k ω)) ≠ 0 := by
    intro k ω h0
    have hval := congrArg (fun v ↦ v ⟨0, by rw [hx_supp k ω]; simp⟩) h0
    rw [restrictSupport_apply] at hval
    change 2 * (1 + (1 / 2 : ℝ) ^ (k + 1) - 1) = 0 at hval
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    linarith
  have hpg_eq : ∀ k ω (L' : ℝ), L' ≠ 0 →
      activeSupportPGTrial Set.univ L' errataQuadraticGrad (x k ω) =
        WithLp.toLp 2 ![1 + (1 - 2 / L') * (1 / 2 : ℝ) ^ (k + 1), 0] := by
    intro k ω L' hL'
    rw [activeSupportPGTrial_def]
    ext i; fin_cases i
    · have h0mem : (0 : Fin 2) ∈ activeSupport (x k ω) := by rw [hx_supp k ω]; simp
      change embedSupport (activeSupport (x k ω))
          (Optimization.metricProj (restrictedSet Set.univ (activeSupport (x k ω)))
            (restrictSupport (activeSupport (x k ω)) (x k ω) -
              (1 / L') •
                restrictSupport (activeSupport (x k ω)) (errataQuadraticGrad (x k ω)))) 0 =
        1 + (1 - 2 / L') * (1 / 2 : ℝ) ^ (k + 1)
      rw [embedSupport_apply_mem _ h0mem]
      have hres_eq : restrictedSet (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
          (activeSupport (x k ω)) = Set.univ := by ext w; simp [mem_restrictedSet_iff]
      rw [hres_eq, Optimization.metricProj_eq_self (Set.mem_univ _)]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, restrictSupport_apply,
        errataQuadraticGrad, x, Matrix.cons_val_zero]
      field_simp [hL']
      ring
    · have h1not : (1 : Fin 2) ∉ activeSupport (x k ω) := by rw [hx_supp k ω]; simp
      change embedSupport (activeSupport (x k ω))
          (Optimization.metricProj (restrictedSet Set.univ (activeSupport (x k ω)))
            (restrictSupport (activeSupport (x k ω)) (x k ω) -
              (1 / L') •
                restrictSupport (activeSupport (x k ω)) (errataQuadraticGrad (x k ω)))) 1 =
        (WithLp.toLp 2 ![1 + (1 - 2 / L') * (1 / 2 : ℝ) ^ (k + 1), 0] :
          EuclideanSpace ℝ (Fin 2)) 1
      rw [embedSupport_apply_notMem _ h1not]; rfl
  have hpg2 : ∀ k ω,
      activeSupportPGTrial Set.univ (L k ω) errataQuadraticGrad (x k ω) = xStar := fun k ω ↦ by
    rw [hpg_eq k ω 2 (by norm_num)]
    ext i; fin_cases i <;> simp [xStar]
  have hx_val : ∀ k,
      errataQuadratic (WithLp.toLp 2 ![1 + (1 / 2 : ℝ) ^ (k + 1), 0]) =
        ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 := fun k ↦ by
    change (1 + (1 / 2 : ℝ) ^ (k + 1) - 1) ^ 2 + (0 : ℝ) ^ 2 = ((1 / 2 : ℝ) ^ (k + 1)) ^ 2
    ring
  have hcand_min : ∀ k ω, candMin errataQuadratic (cand k ω) = 0 := fun k ω ↦ by
    rw [candMin_def]
    refine le_antisymm (csInf_le ((by simp [cand] : (cand k ω).Finite).image _).bddBelow
        ⟨xStar, by simp [cand], by change (1 - 1 : ℝ) ^ 2 + 0 ^ 2 = 0; norm_num⟩)
      (le_csInf ⟨0, xStar, by simp [cand], by
        change (1 - 1 : ℝ) ^ 2 + 0 ^ 2 = 0; norm_num⟩ ?_)
    rintro _ ⟨z, _, rfl⟩
    change 0 ≤ (z 0 - 1) ^ 2 + (z 1) ^ 2; positivity
  have hgap_val : ∀ k ω,
      candGap errataQuadratic (x k ω) (cand k ω) = ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 := fun k ω ↦ by
    rw [candGap_def, hcand_min k ω, sub_zero]; exact hx_val k
  have hacc_eq : ∀ k ω,
      errataQuadratic (x (k + 1) ω) ≤ candMin errataQuadratic (cand k ω) + ξ k ω := fun k ω ↦ by
    rw [hcand_min k ω, zero_add]
    dsimp only [ξ, x]
    rw [hgap_val k ω, hx_val (k + 1), pow_succ]
    ring_nf; exact le_rfl
  have hx_dec : ∀ k ω, errataQuadratic (x (k + 1) ω) ≤ errataQuadratic (x k ω) := fun k ω ↦ by
    dsimp only [x]; rw [hx_val (k + 1), hx_val k]
    have hpow : (1 / 2 : ℝ) ^ (k + 2) = (1 / 2) * (1 / 2) ^ (k + 1) := by rw [pow_succ]; ring
    rw [hpow]; nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ (k + 1))]
  have hx_tend : Tendsto (fun k ↦ WithLp.toLp 2 ![1 + (1 / 2 : ℝ) ^ (k + 1), 0])
      atTop (𝓝 xStar) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
    rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    change (1 + (1 / 2 : ℝ) ^ (k + 1) - 1) ^ 2 + (0 - 0 : ℝ) ^ 2 < ε ^ 2
    rw [add_sub_cancel_left, sub_self]
    have hp : (1 / 2 : ℝ) ^ (k + 1) < ε :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : K ≤ k + 1)).trans_lt hK
    have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
    nlinarith
  have hpg1 : ∀ k ω,
      activeSupportPGTrial Set.univ 1 errataQuadraticGrad (x k ω) =
        WithLp.toLp 2 ![1 - (1 / 2 : ℝ) ^ (k + 1), 0] := fun k ω ↦ by
    rw [hpg_eq k ω 1 one_ne_zero]
    ext i; fin_cases i
    · change 1 + (1 - 2 / 1) * (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2 : ℝ) ^ (k + 1); ring
    · rfl
  have hzcw := ae_isZCWPoint_accumulation_of_pg_candidates (n := 2) (s := 1)
    isSymmetricConstraint_univ hlip
    (fun z _ ↦ (LipschitzWith.of_dist_le_mul (K := 2) fun u v ↦ by
      simpa only [dist_eq_norm, NNReal.coe_ofNat] using
        errataQuadraticGrad_lipschitz u v).continuous.continuousAt)
    (ℱ := ℱ) (μ := μ) (x := x) (cand := cand) (ξ := ξ) (A := A) (T := T) (r := r)
    (εT := fun _ _ ↦ 0) (L := L) (p_inj := 1 / 2) (L₀ := 1)
    (fun _ ↦ measurable_const) measurableSet_fairCoin_succ
    (fun _ _ ↦ by dsimp only [T]; exact MeasurableSet.const _)
    (Eventually.of_forall fun ω ↦ by
      rw [Metric.isBounded_iff_subset_closedBall xStar]
      refine ⟨1, fun z hz ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) zero_le_one,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have hf : (z 0 - 1) ^ 2 + (z 1) ^ 2 ≤ (1 + (1 / 2 : ℝ) ^ (0 + 1) - 1) ^ 2 + 0 ^ 2 := hz.2
      change (z 0 - 1) ^ 2 + (z 1 - 0) ^ 2 ≤ 1 ^ 2
      norm_num at hf; linarith)
    (Eventually.of_forall fun ω k ↦ ⟨trivial, by
      rw [mem_sparseSet_iff, ← card_activeSupport_eq_l0Norm, hx_supp k ω]; simp⟩)
    (Eventually.of_forall fun ω k ↦ by simp [cand])
    (Eventually.of_forall fun ω k ↦ by simp [cand, x])
    (Eventually.of_forall fun ω k ↦ by simp [cand, x])
    (Eventually.of_forall fun ω k ↦ hacc_eq k ω)
    (Eventually.of_forall fun ω k ↦ hx_dec k ω)
    (Eventually.of_forall fun ω ↦ Or.inr ⟨1 / 4, ⟨by norm_num, by norm_num⟩, fun k ↦ le_rfl⟩)
    (by norm_num)
    (fun k ↦ by filter_upwards [condEventProb_fairCoinMeasure_succ k] with ω hω _; exact hω.ge)
    (Eventually.of_forall fun ω xLim hc _ _ _ ⟨y, _, hlt⟩ ↦ by
      have hxLim : xLim = xStar := tendsto_nhds_unique hc.tendsto_subseq.choose_spec.2
        (hx_tend.comp hc.tendsto_subseq.choose_spec.1.tendsto_atTop)
      subst hxLim
      have h0 : errataQuadratic xStar = 0 := by
        change (1 - 1 : ℝ) ^ 2 + 0 ^ 2 = 0; norm_num
      have hy0 : 0 ≤ errataQuadratic y := by
        change 0 ≤ (y 0 - 1) ^ 2 + (y 1) ^ 2; positivity
      linarith)
    (Eventually.of_forall fun ω k _ _ ↦
      ⟨0, mem_liftedFixedSupport_iff.mpr ⟨trivial, by simp [T]⟩, fun z hz ↦ by
        have hz0 : z 0 = 0 := by
          by_contra hne; have hm := hz.2 (mem_activeSupport_iff.mpr hne); simp [T] at hm
        change (0 - 1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 ≤ (z 0 - 1) ^ 2 + (z 1) ^ 2
        rw [hz0]; nlinarith [sq_nonneg (z 1)]⟩)
    (Eventually.of_forall fun ω k _ _ ↦ ⟨by simp [cand, r], by
      rw [add_zero, candMin_def]
      refine le_csInf (Set.Nonempty.image errataQuadratic ⟨0, mem_liftedFixedSupport_iff.mpr
          ⟨trivial, by simp [T]⟩⟩) ?_
      rintro _ ⟨z, hz, rfl⟩
      have hz0 : z 0 = 0 := by
        by_contra hne; have hm := hz.2 (mem_activeSupport_iff.mpr hne); simp [T] at hm
      dsimp only [r]
      change (0 - 1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 ≤ (z 0 - 1) ^ 2 + (z 1) ^ 2
      rw [hz0]; nlinarith [sq_nonneg (z 1)]⟩)
    (Eventually.of_forall fun _ ↦ tendsto_const_nhds)
    zero_lt_one
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by dsimp only [L]; norm_num)
    (Eventually.of_forall fun ω ↦ Eventually.of_forall fun k ↦ ⟨xStar, by simp [cand], by
      rw [hpg2 k ω]⟩)
    (Eventually.of_forall fun ω ↦ Eventually.of_forall fun k ↦ by
      rw [hpg2 k ω]
      have hLHS : errataQuadratic xStar = 0 := by
        change (1 - 1 : ℝ) ^ 2 + 0 ^ 2 = 0; norm_num
      have hnorm : ‖xStar - x k ω‖ ^ 2 = ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        change (1 - (1 + (1 / 2 : ℝ) ^ (k + 1))) ^ 2 + (0 - 0 : ℝ) ^ 2 =
          ((1 / 2 : ℝ) ^ (k + 1)) ^ 2
        ring
      have hinner : ⟪errataQuadraticGrad (x k ω), xStar - x k ω⟫_ℝ =
          -2 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp only [RCLike.inner_apply, conj_trivial]
        change (1 - (1 + (1 / 2 : ℝ) ^ (k + 1))) * (2 * (1 + (1 / 2 : ℝ) ^ (k + 1) - 1)) +
            (0 - 0) * (2 * 0) =
          -2 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2
        ring
      have hfx : errataQuadratic (x k ω) = ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 := hx_val k
      dsimp only [L]
      rw [hLHS, hfx, hinner, hnorm]; linarith)
    (Eventually.of_forall fun ω ↦ Eventually.of_forall fun k _ ↦ by
      refine ⟨1, le_rfl, by dsimp only [L]; norm_num, ?_⟩
      rw [hpg1 k ω]
      have hpg_val : errataQuadratic (WithLp.toLp 2 ![1 - (1 / 2 : ℝ) ^ (k + 1), 0]) =
          ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 := by
        change (1 - (1 / 2 : ℝ) ^ (k + 1) - 1) ^ 2 + (0 : ℝ) ^ 2 = ((1 / 2 : ℝ) ^ (k + 1)) ^ 2
        ring
      have hnorm : ‖WithLp.toLp 2 ![1 - (1 / 2 : ℝ) ^ (k + 1), 0] - x k ω‖ ^ 2 =
          4 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        change (1 - (1 / 2 : ℝ) ^ (k + 1) - (1 + (1 / 2 : ℝ) ^ (k + 1))) ^ 2 + (0 - 0 : ℝ) ^ 2 =
          4 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2
        ring
      have hinner : ⟪errataQuadraticGrad (x k ω),
            WithLp.toLp 2 ![1 - (1 / 2 : ℝ) ^ (k + 1), 0] - x k ω⟫_ℝ =
          -4 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp only [RCLike.inner_apply, conj_trivial]
        change (1 - (1 / 2 : ℝ) ^ (k + 1) - (1 + (1 / 2 : ℝ) ^ (k + 1))) *
              (2 * (1 + (1 / 2 : ℝ) ^ (k + 1) - 1)) +
            (0 - 0) * (2 * 0) =
          -4 * ((1 / 2 : ℝ) ^ (k + 1)) ^ 2
        ring
      have hfx : errataQuadratic (x k ω) = ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 := hx_val k
      have hp : (0 : ℝ) < ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 := by positivity
      dsimp only
      rw [hpg_val, hfx, hinner, hnorm]; linarith)
  exact ⟨hx_grad_nz, Eventually.of_forall fun ω k ↦ ⟨by simp [cand], by rw [hpg2 k ω]; simp [cand],
    hacc_eq k ω⟩, hzcw⟩

end ErrataCounterexamples

end Papers.arxiv_2606_28124
