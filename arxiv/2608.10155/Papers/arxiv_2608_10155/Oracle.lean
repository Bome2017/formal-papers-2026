module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kania, Abhinav Chakraborty, Edward
   Kennedy, Larry Wasserman, Sivaraman Balakrishnan, "Optimal Inference with Black-box
   Predictions", arXiv:2608.10155, https://arxiv.org/abs/2608.10155. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10155.PredGeometry

import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Oracle Inference with Multiple Black-Box Predictions (`arXiv:2608.10155`, Section 3 & Appendix C)

This module formalizes the oracle hypothesis testing upper and lower bounds from Section 3 and
Appendix C of `arXiv:2608.10155`, characterizing the minimax sample complexity of oracle tests that
have access to the prediction accuracy vector $r \in \mathbb{R}_+^m$, proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2608_10155.oracleTest_isValidTest`: type-I validity of `oracleTest` at level
  $\alpha \in (0, 1)$.
* `Papers.arxiv_2608_10155.oracle_disjoint_norm_inf_eq`,
  `Papers.arxiv_2608_10155.lemma_upperbound_oracle_test_arbitrary_predictions`: rate-continuity
  identities and oracle sample-complexity upper bound.
* `Papers.arxiv_2608_10155.remark_nonparametric`,
  `Papers.arxiv_2608_10155.exists_remark_parametric_internal_tangency_counterexample`,
  `Papers.arxiv_2608_10155.remark_parametric`,
  `Papers.arxiv_2608_10155.lemma_lowerbound_oracle_test_arbitrary_predictions`: nonparametric,
  parametric, and spherical-cap minimax lower bounds.

## Source correspondence

* `guess.tex` (`arXiv:2608.10155`):
  - `\label{sec:oracle}`, `\label{eq:oracle_test}`
  - `\label{lemma:upperbound_oracle_test_arbitrary_predictions}`,
    `\label{lemma:lowerbound_oracle_test_arbitrary_predictions}`
  - `\label{appx:ub_multiple_orthogonal_gaussian_seq_l2_testing}`,
    `\label{appx:lb_multiple_orthogonal_gaussian_seq_l2_testing}`

## Formalization Notes

In `\label{remark:parametric}` (`guess.tex:615-618`), when $S_\epsilon \cap B_r$ is a singleton via
internal tangency ($B_r \subseteq B_\epsilon$ touching $S_\epsilon$ at its farthest point from the
origin), the closest point $\theta_*(r)$ of $B_r$ to the origin lies strictly inside
$B_\epsilon^\circ$ outside $H_1(\epsilon, r)$, so $n \le C / \|\theta_*(r)\|_2^2$ does not preclude
powerful testing; see `exists_remark_parametric_internal_tangency_counterexample`, the sharp
repaired statement `remark_parametric`, and `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_10155

open MeasureTheory ProbabilityTheory Metric Submodule InformationTheory
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Validity of the Oracle Test and Oracle Separation Reductions -/

/-- The oracle test $\psi_{\mathrm{Oracle}}$ controls type-I error at
level $\alpha \in (0, 1)$ under the null measure $P_0 = \mathcal{N}(0, I_d / n)$. -/
theorem oracleTest_isValidTest {d m : ℕ} (n : ℕ)
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (r : Fin m → ℝ≥0)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsValidTest α {nullSeqMeasure d n} (oracleTest n θHat ε r α) := by
  by_cases hNe : (sepSphere d ε ∩ predBall θHat r).Nonempty
  · rw [oracleTest_of_nonempty n θHat ε r α hNe]
    have hHalf0 : 0 < α / 2 := by linarith
    have hHalf1 : α / 2 < 1 := by linarith
    have hEq1 : α * (1 / 2 : ℝ) = α / 2 := by ring
    have hEq2 : α * (1 - (1 / 2 : ℝ)) = α / 2 := by ring
    refine bonferroniTest_isValidTest (fun P hP ↦ by rcases hP with rfl; infer_instance)
      (C := 1 / 2) (by norm_num) (by norm_num) ?_ ?_
    · rw [hEq1]; exact chiSqTest_isValidTest d n hHalf0 hHalf1
    · rw [hEq2]; exact worstCosineTest_isValidTest n θHat ε r hHalf0 hHalf1
  · rw [oracleTest_of_not_nonempty n θHat ε r α hNe]
    exact likelihoodRatioTest_isValidTest n θHat r hα0 hα1

private lemma isProbabilityMeasure_of_mem_oracleAltMeasures {d m n : ℕ}
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)} {ε : ℝ} {r : Fin m → ℝ≥0}
    {P : Measure (EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ oracleAltMeasures n θHat ε r) : IsProbabilityMeasure P := by
  rw [oracleAltMeasures_def] at hP
  rcases hP with ⟨θ, _, rfl⟩
  infer_instance

private lemma bddAbove_typeII_oracleAltMeasures {d m n : ℕ}
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)} {ε : ℝ} {r : Fin m → ℝ≥0}
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    BddAbove ((fun Q : Measure (EuclideanSpace ℝ (Fin d)) ↦ Q.real {x | ψ x = 0}) ''
      oracleAltMeasures n θHat ε r) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  have : IsProbabilityMeasure Q := isProbabilityMeasure_of_mem_oracleAltMeasures hQ
  exact measureReal_le_one

private lemma worstCaseTypeIIError_oracleAltMeasures_nonneg {d m n : ℕ}
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)} {ε : ℝ} {r : Fin m → ℝ≥0}
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ worstCaseTypeIIError (oracleAltMeasures n θHat ε r) ψ := by
  by_cases hNe : (oracleAltMeasures n θHat ε r).Nonempty
  · obtain ⟨P, hP⟩ := hNe
    rw [worstCaseTypeIIError_def]
    exact measureReal_nonneg.trans (le_csSup (bddAbove_typeII_oracleAltMeasures ψ) ⟨P, hP, rfl⟩)
  · simp [Set.not_nonempty_iff_eq_empty.mp hNe]

/-- Any valid level-$\alpha$ test achieving worst-case type-II error $\le \beta$ against
$\mathcal{P}(\epsilon, r)$ certifies `IsOracleSeparation n α β θHat r ε'` for all
$\epsilon' \ge \epsilon$. -/
theorem isOracleSeparation_of_isPowerfulTest {d m n : ℕ} {α β ε ε' : ℝ}
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)} {r : Fin m → ℝ≥0}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hPow : IsPowerfulTest α β {nullSeqMeasure d n} (oracleAltMeasures n θHat ε r) ψ)
    (hLe : ε ≤ ε') :
    IsOracleSeparation n α β θHat r ε' := by
  rw [isPowerfulTest_iff] at hPow
  rw [isOracleSeparation_iff, minimaxTestingRisk_def]
  have hSub : oracleAltMeasures n θHat ε' r ⊆ oracleAltMeasures n θHat ε r := by
    rw [oracleAltMeasures_def, oracleAltMeasures_def]
    refine Set.image_mono fun _ hθ ↦ ?_
    rw [mem_altParamSet_iff] at hθ ⊢
    exact ⟨hLe.trans hθ.1, hθ.2⟩
  have hErrLe : worstCaseTypeIIError (oracleAltMeasures n θHat ε' r) ψ ≤
      worstCaseTypeIIError (oracleAltMeasures n θHat ε r) ψ := by
    by_cases hNe : (oracleAltMeasures n θHat ε' r).Nonempty
    · rw [worstCaseTypeIIError_def, worstCaseTypeIIError_def]
      refine csSup_le (Set.Nonempty.image _ hNe) ?_
      rintro _ ⟨P, hP, rfl⟩
      exact le_csSup (bddAbove_typeII_oracleAltMeasures ψ) ⟨P, hSub hP, rfl⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hNe, worstCaseTypeIIError_empty]
      exact worstCaseTypeIIError_oracleAltMeasures_nonneg ψ
  have hBdd : BddBelow (worstCaseTypeIIError (oracleAltMeasures n θHat ε' r) ''
      validTests α {nullSeqMeasure d n}) :=
    ⟨0, by rintro _ ⟨φ, _, rfl⟩; exact worstCaseTypeIIError_oracleAltMeasures_nonneg φ⟩
  exact (csInf_le hBdd ⟨ψ, mem_validTests_iff.mpr hPow.1, rfl⟩).trans (hErrLe.trans hPow.2)

/-! ### 2. Performance Upper Bound of the Oracle Test (Section 3 & Appendix C.1) -/

/-- Rate-continuity characterization at disjoint $S_\epsilon$ and $B_r$ (`guess.tex:587`): when
$B_r \neq \emptyset$, $\|\theta_*(r)\|_2^2$ equals both $\inf_{\theta \in B_r} \|\theta\|_2^2$ and
$\inf_{\theta \in B_r} \|\Pi_{\hat{U}} \theta\|_2^2$. -/
theorem oracle_disjoint_norm_inf_eq {d m : ℕ}
    (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m → ℝ≥0)
    (hNe : (predBall θHat r).Nonempty) :
    ‖closestBallPoint θHat r‖ ^ 2 = sInf ((fun θ ↦ ‖θ‖ ^ 2) '' predBall θHat r) ∧
      ‖closestBallPoint θHat r‖ ^ 2 =
        sInf ((fun θ ↦ ‖predProj θHat θ‖ ^ 2) '' predBall θHat r) := by
  obtain ⟨hMem, hSpan, hProjLe, _, _⟩ := closestBallPoint_variational θHat r hNe
  obtain ⟨_, hNormLe⟩ := closestBallPoint_spec θHat r hNe
  constructor
  · apply le_antisymm
    · refine le_csInf (Set.Nonempty.image _ hNe) ?_
      rintro _ ⟨θ, hθ, rfl⟩
      exact pow_le_pow_left₀ (norm_nonneg _) (hNormLe θ hθ) 2
    · exact csInf_le ⟨0, by rintro _ ⟨θ, _, rfl⟩; exact sq_nonneg _⟩
        ⟨closestBallPoint θHat r, hMem, rfl⟩
  · apply le_antisymm
    · refine le_csInf (Set.Nonempty.image _ hNe) ?_
      rintro _ ⟨θ, hθ, rfl⟩
      exact pow_le_pow_left₀ (norm_nonneg _) (hProjLe θ hθ) 2
    · have hFix : predProj θHat (closestBallPoint θHat r) = closestBallPoint θHat r := by
        rw [predProj_apply]
        exact Submodule.starProjection_eq_self_iff.mpr hSpan
      have hImg : ‖closestBallPoint θHat r‖ ^ 2 ∈
          (fun θ ↦ ‖predProj θHat θ‖ ^ 2) '' predBall θHat r :=
        ⟨closestBallPoint θHat r, hMem, by simp [hFix]⟩
      exact csInf_le ⟨0, by rintro _ ⟨θ, _, rfl⟩; exact sq_nonneg _⟩ hImg

private lemma real_mul_ge_of_ennreal_inv_le {C x : ℝ} {n : ℕ}
    (hC : 0 < C) (hx : 0 ≤ x)
    (h : ENNReal.ofReal C * (ENNReal.ofReal x)⁻¹ ≤ (n : ℝ≥0∞)) :
    0 < x ∧ C ≤ (n : ℝ) * x := by
  have hx_ne : x ≠ 0 := by
    intro hx0
    rw [hx0, ENNReal.ofReal_zero, ENNReal.inv_zero,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne'] at h
    exact ENNReal.natCast_ne_top n (top_le_iff.mp h)
  have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx_ne)
  have hOfRealNe0 : ENNReal.ofReal x ≠ 0 := (ENNReal.ofReal_pos.mpr hx_pos).ne'
  have hMul := mul_le_mul_of_nonneg_right h (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal x)
  rw [mul_assoc, ENNReal.inv_mul_cancel hOfRealNe0 ENNReal.ofReal_ne_top, mul_one,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)] at hMul
  exact ⟨hx_pos, (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hMul⟩

/-- Performance upper bound of the oracle test with multiple predictions: the alternative family
$\mathcal{P}(\epsilon, r)$ is nonempty whenever $B_r \not\subseteq B_\epsilon^\circ$, and there
exists $C > 0$ depending only on $\alpha \in (0, 1)$ and $\beta > 0$ such that for $\epsilon \ge 0$
and $\mathrm{rank}\,\hat{U} < d$, $\psi_{\mathrm{Oracle}}$ is valid at level $\alpha$ and powerful
at level $\beta$ whenever $n \ge C (\gamma_*(\epsilon, r)^{-2} \wedge \sqrt{d} \epsilon^{-2})$
(if $S_\epsilon \cap B_r \neq \emptyset$) or $n \ge C \|\theta_*(r)\|_2^{-2}$ (if
$S_\epsilon \cap B_r = \emptyset$). -/
theorem lemma_upperbound_oracle_test_arbitrary_predictions {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d m n : ℕ} (θHat : Fin m → EuclideanSpace ℝ (Fin d))
      (r : Fin m → ℝ≥0) {ε : ℝ},
      (¬ predBall θHat r ⊆ openSepBall d ε → (oracleAltMeasures n θHat ε r).Nonempty) ∧
      (0 ≤ ε → Module.finrank ℝ (predSpan θHat) < d →
        (((sepSphere d ε ∩ predBall θHat r).Nonempty →
            ENNReal.ofReal C * oracleCapRate θHat ε r ≤ (n : ℝ≥0∞) →
            IsPowerfulTest α β {nullSeqMeasure d n} (oracleAltMeasures n θHat ε r)
              (oracleTest n θHat ε r α)) ∧
         (¬ (sepSphere d ε ∩ predBall θHat r).Nonempty →
            ENNReal.ofReal C * (ENNReal.ofReal (‖closestBallPoint θHat r‖ ^ 2))⁻¹ ≤
              (n : ℝ≥0∞) →
            IsPowerfulTest α β {nullSeqMeasure d n} (oracleAltMeasures n θHat ε r)
              (oracleTest n θHat ε r α)))) := by
  have hHalf0 : 0 < α / 2 := by linarith
  have hHalf1 : α / 2 < 1 := by linarith
  set C := max (quadPowerConst (α / 2) β)
    (max (dirPowerConst (α / 2) β) (dirPowerConst α β))
  have hC_pos : 0 < C := lt_max_of_lt_left (quadPowerConst_pos hHalf0 hβ)
  refine ⟨C, hC_pos, fun {d m n} θHat r {ε} ↦ ⟨?_, fun _hε hRank ↦ ⟨?_, ?_⟩⟩⟩
  · intro hNotSub
    rw [oracleAltMeasures_def]
    exact Set.Nonempty.image _
      ((altParamSet_nonempty_iff_not_subset_openSepBall θHat ε r).mpr hNotSub)
  · intro hNe hn
    rw [isPowerfulTest_iff]
    refine ⟨oracleTest_isValidTest n θHat ε r hα0 hα1, ?_⟩
    rw [oracleTest_of_nonempty n θHat ε r α hNe]
    have hBin₁ := (isValidTest_iff.mp (chiSqTest_isValidTest d n hHalf0 hHalf1)).1
    have hBin₂ := (isValidTest_iff.mp (worstCosineTest_isValidTest n θHat ε r hHalf0 hHalf1)).1
    refine bonferroniTest_worstCaseTypeIIError_le hBin₁ hBin₂ hβ.le
      (fun _ hP ↦ isProbabilityMeasure_of_mem_oracleAltMeasures hP) ?_
    set a := (ENNReal.ofReal (minProjNorm θHat ε r ^ 2))⁻¹
    set b := ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (ε ^ 2)
    rw [oracleCapRate_def] at hn
    change ENNReal.ofReal C * (a ⊓ b) ≤ (n : ℝ≥0∞) at hn
    rcases le_total a b with hab | hba
    · right
      rw [inf_eq_left.mpr hab] at hn
      obtain ⟨hγSq_pos, hC_le⟩ := real_mul_ge_of_ennreal_inv_le hC_pos (sq_nonneg _) hn
      obtain ⟨_, _, hNormVec, _, _⟩ := lemma_Astar hRank hNe
      have hγ_nonneg : 0 ≤ minProjNorm θHat ε r := by
        rw [← hNormVec]; exact norm_nonneg _
      have hγ_pos : 0 < minProjNorm θHat ε r := by nlinarith
      have hDirC : dirPowerConst (α / 2) β ≤ C :=
        (le_max_left _ _).trans (le_max_right _ _)
      rw [worstCosineTest_eq_dirStat_quantileTest n θHat ε r (α / 2) hNe, oracleAltMeasures_def]
      refine dirStat_quantileTest_worstCaseTypeIIError_le hHalf0 hHalf1 hβ hγ_pos ?_
        (hDirC.trans hC_le)
      intro θ hθ
      have hInner := minProjNorm_sq_le_inner_minProjVec hRank hNe hθ
      rw [inner_smul_right, hNormVec]
      have hMul := mul_le_mul_of_nonneg_left hInner (inv_nonneg.mpr hγ_pos.le)
      rwa [sq, inv_mul_cancel_left₀ hγ_pos.ne'] at hMul
    · left
      rw [inf_eq_right.mpr hba] at hn
      have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hRank)
      have hSqrtPos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
      have hMulProd : ENNReal.ofReal (C * Real.sqrt (d : ℝ)) *
          (ENNReal.ofReal (ε ^ 2))⁻¹ ≤ (n : ℝ≥0∞) := by
        rw [ENNReal.ofReal_mul hC_pos.le, mul_assoc, ← div_eq_mul_inv]
        exact hn
      obtain ⟨hεSq_pos, hC_le⟩ := real_mul_ge_of_ennreal_inv_le
        (mul_pos hC_pos hSqrtPos) (sq_nonneg _) hMulProd
      have hε_pos : 0 < ε := by nlinarith
      have hQuadC : quadPowerConst (α / 2) β ≤ C := le_max_left _ _
      have hn_quad : quadPowerConst (α / 2) β * Real.sqrt (d : ℝ) ≤ (n : ℝ) * ε ^ 2 :=
        (mul_le_mul_of_nonneg_right hQuadC hSqrtPos.le).trans hC_le
      rw [oracleAltMeasures_def]
      exact chiSqTest_worstCaseTypeIIError_le hHalf0 hHalf1 hβ hε_pos
        (fun θ hθ ↦ (mem_altParamSet_iff.mp hθ).1) hn_quad
  · intro hDisj hn
    rw [isPowerfulTest_iff]
    refine ⟨oracleTest_isValidTest n θHat ε r hα0 hα1, ?_⟩
    rw [oracleTest_of_not_nonempty n θHat ε r α hDisj]
    by_cases hAltNe : (altParamSet θHat ε r).Nonempty
    · obtain ⟨hBNe, hAltEq, _, _⟩ := altParamSet_eq_predBall_of_disjoint hAltNe hDisj
      obtain ⟨_, _, _, hVar, _⟩ := closestBallPoint_variational θHat r hBNe
      obtain ⟨hNormSq_pos, hC_le⟩ := real_mul_ge_of_ennreal_inv_le hC_pos (sq_nonneg _) hn
      have hNormPos : 0 < ‖closestBallPoint θHat r‖ := by
        nlinarith [norm_nonneg (closestBallPoint θHat r)]
      have hDirC : dirPowerConst α β ≤ C := (le_max_right _ _).trans (le_max_right _ _)
      rw [likelihoodRatioTest_def, oracleAltMeasures_def, hAltEq]
      refine dirStat_quantileTest_worstCaseTypeIIError_le hα0 hα1 hβ hNormPos ?_
        (hDirC.trans hC_le)
      intro θ hθ
      rw [inner_smul_right]
      have hMul := mul_le_mul_of_nonneg_left (hVar θ hθ) (inv_nonneg.mpr hNormPos.le)
      rwa [sq, inv_mul_cancel_left₀ hNormPos.ne'] at hMul
    · rw [oracleAltMeasures_def, Set.not_nonempty_iff_eq_empty.mp hAltNe, Set.image_empty,
        worstCaseTypeIIError_empty]
      exact hβ.le

/-! ### 3. Minimax Lower Bounds: Remarks 2–3 and Lemma 2 (Section 3.1 & Appendix C.2) -/

private lemma minimaxTestingRisk_gt_of_mem_altParamSet {d m n : ℕ} (hn : 0 < n)
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)} {ε : ℝ} {r : Fin m → ℝ≥0}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hθ₀ : θ₀ ∈ altParamSet θHat ε r)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α + β < 1)
    (hLe : (n : ℝ) * ‖θ₀‖ ^ 2 ≤ Real.log (1 + fuzzyHypothesesConst α β)) :
    β < minimaxTestingRisk α {nullSeqMeasure d n} (oracleAltMeasures n θHat ε r) := by
  set η := fuzzyHypothesesConst α β
  have hη_pos : 0 < η := fuzzyHypothesesConst_pos hαβ
  set π : Measure (EuclideanSpace ℝ (Fin d)) := Measure.dirac θ₀
  have hId := one_add_chiSqDiv_bind_gaussianSeqMeasure hn π
  rw [Measure.dirac_prod_dirac,
    lintegral_dirac' _ (by fun_prop : Measurable fun p :
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (Real.exp ((n : ℝ) * ⟪p.1, p.2⟫)))] at hId
  simp only [real_inner_self_eq_norm_sq] at hId
  have hExpLe : Real.exp ((n : ℝ) * ‖θ₀‖ ^ 2) ≤ 1 + η := by
    rw [← Real.exp_log (by linarith : 0 < 1 + η)]
    exact Real.exp_le_exp.mpr hLe
  have hAddLe : 1 + chiSqDiv (π.bind (gaussianSeqMeasure d n)) (nullSeqMeasure d n) ≤
      1 + ENNReal.ofReal η := by
    rw [hId, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hη_pos.le]
    exact ENNReal.ofReal_le_ofReal hExpLe
  have hχ : chiSqDiv (π.bind (gaussianSeqMeasure d n)) (nullSeqMeasure d n) ≤
      ENNReal.ofReal η :=
    (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp hAddLe
  have haeEq : ∀ᵐ θ ∂π, θ = θ₀ := by
    rw [ae_iff]
    have hMeas : MeasurableSet {θ : EuclideanSpace ℝ (Fin d) | ¬ θ = θ₀} :=
      (measurableSet_singleton θ₀).compl
    rw [Measure.dirac_apply' θ₀ hMeas]
    simp
  have hSupp : ∀ᵐ θ ∂π, gaussianSeqMeasure d n θ ∈ oracleAltMeasures n θHat ε r := by
    filter_upwards [haeEq] with θ hθ
    rw [hθ, oracleAltMeasures_def]
    exact ⟨θ₀, hθ₀, rfl⟩
  exact minimaxTestingRisk_gt_of_chiSqDiv_bind_le
    (fun _ hP ↦ isProbabilityMeasure_of_mem_oracleAltMeasures hP)
    (measurable_gaussianSeqMeasure d hn) (fun _ ↦ inferInstance) π hSupp hα hαβ hχ

private lemma minimaxTestingRisk_gt_of_sphere_mixture {d m n : ℕ} (hn : 0 < n)
    {θHat : Fin m → EuclideanSpace ℝ (Fin d)} {ε : ℝ} {r : Fin m → ℝ≥0}
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (ι : E →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (w₀ : EuclideanSpace ℝ (Fin d)) (hOrth : ∀ u : E, ⟪w₀, ι u⟫ = 0)
    (ρ : ℝ) (hSupp : ∀ u : Metric.sphere (0 : E) 1, w₀ + ρ • ι u ∈ altParamSet θHat ε r)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α + β < 1)
    (hBound : (n : ℝ) * ‖w₀‖ ^ 2 + 2 * (n : ℝ) ^ 2 * ρ ^ 4 / (Module.finrank ℝ E : ℝ) ≤
      Real.log (1 + fuzzyHypothesesConst α β)) :
    β < minimaxTestingRisk α {nullSeqMeasure d n} (oracleAltMeasures n θHat ε r) := by
  set η := fuzzyHypothesesConst α β
  have hη_pos : 0 < η := fuzzyHypothesesConst_pos hαβ
  set σ := TauCeti.Probability.uniformSphereMeasure E
  set mE : ℝ := (Module.finrank ℝ E : ℝ)
  have hmE_pos : 0 < mE := Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ) (M := E))
  have hSqrtM_pos : 0 < Real.sqrt mE := Real.sqrt_pos.mpr hmE_pos
  let φ : Metric.sphere (0 : E) 1 → EuclideanSpace ℝ (Fin d) := fun u ↦ w₀ + ρ • ι (u : E)
  have hφ_cont : Continuous φ :=
    continuous_const.add ((ι.continuous.comp continuous_subtype_val).const_smul ρ)
  have hφ_meas : Measurable φ := hφ_cont.measurable
  set π : Measure (EuclideanSpace ℝ (Fin d)) := σ.map φ
  have hπ_prob : IsProbabilityMeasure π :=
    ⟨by rw [Measure.map_apply hφ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ Real.exp ((n : ℝ) * ⟪p.1, p.2⟫)
  have hG_cont : Continuous G := by unfold G; fun_prop
  have hInner_φ : ∀ u₁ u₂ : Metric.sphere (0 : E) 1,
      ⟪φ u₁, φ u₂⟫ = ‖w₀‖ ^ 2 + ρ ^ 2 * ⟪(u₁ : E), (u₂ : E)⟫ := by
    intro u₁ u₂
    dsimp only [φ]
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      inner_smul_right, hOrth u₂, mul_zero, add_zero, inner_smul_left, RCLike.conj_to_real,
      real_inner_comm w₀ (ι (u₁ : E)), hOrth u₁, mul_zero, zero_add, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, ι.inner_map_map]
    ring
  have hProdMap : π.prod π = (σ.prod σ).map (Prod.map φ φ) :=
    Measure.map_prod_map σ σ hφ_meas hφ_meas
  let F : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 → ℝ := fun q ↦ G (Prod.map φ φ q)
  have hF_cont : Continuous F := hG_cont.comp (hφ_cont.prodMap hφ_cont)
  have hF_int : Integrable F (σ.prod σ) := by
    refine Integrable.of_bound hF_cont.aestronglyMeasurable
      (Real.exp ((n : ℝ) * (‖w₀‖ ^ 2 + ρ ^ 2))) (.of_forall fun q ↦ ?_)
    dsimp only [F, G]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
    change ⟪φ q.1, φ q.2⟫ ≤ ‖w₀‖ ^ 2 + ρ ^ 2
    rw [hInner_φ q.1 q.2]
    have hCS : ⟪(q.1 : E), (q.2 : E)⟫ ≤ 1 := by
      have h1 := real_inner_le_norm (q.1 : E) (q.2 : E)
      have hn1 : ‖(q.1 : E)‖ = 1 := mem_sphere_zero_iff_norm.mp q.1.2
      have hn2 : ‖(q.2 : E)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2.2
      rwa [hn1, hn2, mul_one] at h1
    nlinarith [sq_nonneg ρ]
  have hG_int : Integrable G (π.prod π) := by
    rw [hProdMap]
    exact (integrable_map_measure hG_cont.aestronglyMeasurable
      (hφ_meas.prodMap hφ_meas).aemeasurable).mpr hF_int
  obtain ⟨hFin, hChiEq⟩ := one_add_toReal_chiSqDiv_bind_gaussianSeqMeasure hn π hG_int
  have hIntProd : ∫ p, G p ∂(π.prod π) = ∫ q, F q ∂(σ.prod σ) := by
    rw [hProdMap, integral_map (hφ_meas.prodMap hφ_meas).aemeasurable
      hG_cont.aestronglyMeasurable]
  have hFubini : ∫ q, F q ∂(σ.prod σ) ≤
      Real.exp ((n : ℝ) * ‖w₀‖ ^ 2 + 2 * (n : ℝ) ^ 2 * ρ ^ 4 / mE) := by
    rw [integral_prod F hF_int]
    have hInnerBound : ∀ u₁ : Metric.sphere (0 : E) 1,
        ∫ u₂, F (u₁, u₂) ∂σ ≤
          Real.exp ((n : ℝ) * ‖w₀‖ ^ 2 + 2 * (n : ℝ) ^ 2 * ρ ^ 4 / mE) := by
      intro u₁
      set v : E := ((n : ℝ) * ρ ^ 2 / Real.sqrt mE) • (u₁ : E)
      have hEq : ∀ u₂ : Metric.sphere (0 : E) 1,
          F (u₁, u₂) = Real.exp ((n : ℝ) * ‖w₀‖ ^ 2) *
            Real.exp ⟪v, Real.sqrt mE • (u₂ : E)⟫ := by
        intro u₂
        dsimp only [F, G, Prod.map_apply, v]
        rw [hInner_φ u₁ u₂, mul_add, Real.exp_add]
        congr 2
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        field_simp [hSqrtM_pos.ne']
      simp_rw [hEq]
      rw [integral_const_mul]
      have hSphere := integral_exp_inner_uniformSphereMeasure_le E v
      have hv_norm : 2 * ‖v‖ ^ 2 = 2 * (n : ℝ) ^ 2 * ρ ^ 4 / mE := by
        dsimp only [v]
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          mem_sphere_zero_iff_norm.mp u₁.2, one_pow, mul_one, div_pow, Real.sq_sqrt hmE_pos.le]
        ring
      calc
        Real.exp ((n : ℝ) * ‖w₀‖ ^ 2) * ∫ u₂, Real.exp ⟪v, Real.sqrt mE • (u₂ : E)⟫ ∂σ
          ≤ Real.exp ((n : ℝ) * ‖w₀‖ ^ 2) * Real.exp (2 * ‖v‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hSphere (Real.exp_nonneg _)
        _ = Real.exp ((n : ℝ) * ‖w₀‖ ^ 2 + 2 * (n : ℝ) ^ 2 * ρ ^ 4 / mE) := by
              rw [← Real.exp_add, hv_norm]
    calc
      ∫ u₁, (∫ u₂, F (u₁, u₂) ∂σ) ∂σ
        ≤ ∫ _, Real.exp ((n : ℝ) * ‖w₀‖ ^ 2 + 2 * (n : ℝ) ^ 2 * ρ ^ 4 / mE) ∂σ :=
            integral_mono hF_int.integral_prod_left (integrable_const _) hInnerBound
      _ = Real.exp ((n : ℝ) * ‖w₀‖ ^ 2 + 2 * (n : ℝ) ^ 2 * ρ ^ 4 / mE) := by
            rw [integral_const, probReal_univ, one_smul]
  have hToRealLe : (chiSqDiv (π.bind (gaussianSeqMeasure d n)) (nullSeqMeasure d n)).toReal ≤
      η := by
    have h1 : 1 + (chiSqDiv (π.bind (gaussianSeqMeasure d n)) (nullSeqMeasure d n)).toReal ≤
        1 + η := by
      rw [hChiEq, hIntProd, ← Real.exp_log (by linarith : 0 < 1 + η)]
      exact hFubini.trans (Real.exp_le_exp.mpr hBound)
    linarith
  have hχ : chiSqDiv (σ.bind (fun u ↦ gaussianSeqMeasure d n (φ u))) (nullSeqMeasure d n) ≤
      ENNReal.ofReal η := by
    have hBindEq : π.bind (gaussianSeqMeasure d n) =
        σ.bind (fun u ↦ gaussianSeqMeasure d n (φ u)) :=
      Measure.bind_map hφ_meas.aemeasurable (measurable_gaussianSeqMeasure d hn).aemeasurable
    rw [← hBindEq, ← ENNReal.ofReal_toReal hFin]
    exact ENNReal.ofReal_le_ofReal hToRealLe
  exact minimaxTestingRisk_gt_of_chiSqDiv_bind_le
    (fun _ hP ↦ isProbabilityMeasure_of_mem_oracleAltMeasures hP)
    ((measurable_gaussianSeqMeasure d hn).comp hφ_meas)
    (fun u ↦ isProbabilityMeasure_gaussianSeqMeasure d n (φ u)) σ
    (.of_forall fun u ↦ by rw [oracleAltMeasures_def]; exact ⟨φ u, hSupp u, rfl⟩)
    hα hαβ hχ

/-- Nonparametric minimax lower bound: there exists $C > 0$
depending only on $\alpha \ge 0$ and $\beta$ (with $\alpha + \beta < 1$) such that for $d > 0$,
$n > 0$, $\epsilon \ge 0$, and $S_\epsilon \subseteq B_r$, whenever
$n \le C \sqrt{d} / \epsilon^2$, the minimax testing risk exceeds $\beta$. -/
theorem remark_nonparametric {α β : ℝ} (hα : 0 ≤ α) (hαβ : α + β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d m n : ℕ}, 0 < d → 0 < n →
      ∀ (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m → ℝ≥0) {ε : ℝ},
        0 ≤ ε → sepSphere d ε ⊆ predBall θHat r →
        (n : ℝ≥0∞) ≤
          ENNReal.ofReal C * (ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (ε ^ 2)) →
        β < minimaxTestingRisk α {nullSeqMeasure d n} (oracleAltMeasures n θHat ε r) := by
  set L := Real.log (1 + fuzzyHypothesesConst α β)
  have hL_pos : 0 < L := Real.log_pos (by linarith [fuzzyHypothesesConst_pos hαβ])
  set C := Real.sqrt (L / 2)
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (by positivity)
  refine ⟨C, hC_pos, fun {d m n} hd hn θHat r {ε} hε hSub hnLe ↦ ?_⟩
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · have hZeroAlt : (0 : EuclideanSpace ℝ (Fin d)) ∈ altParamSet θHat 0 r :=
      mem_altParamSet_iff.mpr ⟨by simp, hSub (by simp)⟩
    exact minimaxTestingRisk_gt_of_mem_altParamSet hn hZeroAlt hα hαβ (by simpa using hL_pos.le)
  · have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hd)
    have hεSq_ne0 : ENNReal.ofReal (ε ^ 2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε_pos)).ne'
    have hMul := mul_le_mul_of_nonneg_right hnLe (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (ε ^ 2))
    rw [div_eq_mul_inv, ← mul_assoc, mul_assoc _ (ENNReal.ofReal (ε ^ 2))⁻¹,
      ENNReal.inv_mul_cancel hεSq_ne0 ENNReal.ofReal_ne_top, mul_one,
      ← ENNReal.ofReal_mul hC_pos.le, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n)] at hMul
    have hRealLe : (n : ℝ) * ε ^ 2 ≤ C * Real.sqrt (d : ℝ) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hMul
    have hSqLe : ((n : ℝ) * ε ^ 2) ^ 2 ≤ (C * Real.sqrt (d : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hRealLe 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ L / 2), Real.sq_sqrt hd_pos.le] at hSqLe
    have hExpBound : (n : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 +
        2 * (n : ℝ) ^ 2 * ε ^ 4 / (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) ≤ L := by
      rw [finrank_euclideanSpace_fin, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add,
        div_le_iff₀ hd_pos]
      nlinarith
    refine minimaxTestingRisk_gt_of_sphere_mixture hn (EuclideanSpace ℝ (Fin d))
      LinearIsometry.id 0 (fun _ ↦ by simp) ε (fun u ↦ ?_) hα hαβ hExpBound
    have hNorm : ‖(0 : EuclideanSpace ℝ (Fin d)) + ε • (u : EuclideanSpace ℝ (Fin d))‖ = ε := by
      rw [zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos,
        mem_sphere_zero_iff_norm.mp u.2, mul_one]
    exact mem_altParamSet_iff.mpr ⟨hNorm.ge, hSub (mem_sepSphere_iff.mpr hNorm)⟩

/-- Genuine-carrier counterexample to the internal-tangency singleton case of
`\label{remark:parametric}` (`guess.tex:615-618`): for any $d \ge 1$, $\alpha, \beta > 0$ with
$\alpha + \beta < 1$, and any constant $C > 0$, there exist $n = 1$, a nonzero prediction
$\hat{\theta}_1$, radius $r_1$, and separation $\epsilon > 0$ such that $H_1(\epsilon, r)$ is
nonempty, $S_\epsilon \cap B_r$ is a singleton, and $n \le C / \|\theta_*(r)\|_2^2$, yet the
chi-squared test $\psi_{\chi^2}^\alpha$ is valid and powerful against $\mathcal{P}(\epsilon, r)$. -/
theorem exists_remark_parametric_internal_tangency_counterexample {d : ℕ} (hd : 1 ≤ d)
    {α β C : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β) (hαβ : α + β < 1) (hC : 0 < C) :
    ∃ (n : ℕ) (θHat : Fin 1 → EuclideanSpace ℝ (Fin d)) (r : Fin 1 → ℝ≥0) (ε : ℝ),
      0 < n ∧ IsNonzeroPredictions θHat ∧ 0 < ε ∧
      (altParamSet θHat ε r).Nonempty ∧
      (∃ θ₀, sepSphere d ε ∩ predBall θHat r = {θ₀}) ∧
      (n : ℝ) ≤ C / ‖closestBallPoint θHat r‖ ^ 2 ∧
      IsPowerfulTest α β {nullSeqMeasure d n} (oracleAltMeasures n θHat ε r)
        (chiSqTest d n α) ∧
      minimaxTestingRisk α {nullSeqMeasure d n} (oracleAltMeasures n θHat ε r) ≤ β := by
  have hα1 : α < 1 := by linarith
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd0⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, hd0⟩
  have he₀_smul : ∀ {c : ℝ}, 0 ≤ c → ‖c • e₀‖ = c := fun hc ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, he₀_norm, mul_one]
  set s := Real.sqrt C
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hC
  have hs_sq : s ^ 2 = C := Real.sq_sqrt hC.le
  set Q := quadPowerConst α β * Real.sqrt (d : ℝ)
  have hQ_pos : 0 < Q :=
    mul_pos (quadPowerConst_pos hα0 hβ0) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd0))
  set M := max 1 (Real.sqrt Q / s)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let θHat : Fin 1 → EuclideanSpace ℝ (Fin d) := fun _ ↦ (s * (M + 1)) • e₀
  let r : Fin 1 → ℝ≥0 := fun _ ↦ ⟨s * M, by positivity⟩
  set ε := s * (2 * M + 1)
  have hε_pos : 0 < ε := by positivity
  have hNz : IsNonzeroPredictions θHat := isNonzeroPredictions_iff.mpr fun i h0 ↦ by
    have hNorm : ‖θHat i‖ = s * (M + 1) := he₀_smul (by positivity)
    rw [h0, norm_zero] at hNorm
    linarith [mul_pos hs_pos (by linarith : 0 < M + 1)]
  have hse₀_mem : s • e₀ ∈ predBall θHat r := mem_predBall_iff.mpr fun i ↦ by
    have hDiff : s • e₀ - θHat i = -((s * M) • e₀) := by dsimp only [θHat]; module
    rw [hDiff, norm_neg, he₀_smul (by positivity)]
    exact le_rfl
  have hClosestNorm : ‖closestBallPoint θHat r‖ = s := by
    obtain ⟨hMem, hMin⟩ := closestBallPoint_spec θHat r ⟨s • e₀, hse₀_mem⟩
    refine le_antisymm ((hMin _ hse₀_mem).trans (he₀_smul hs_pos.le).le) ?_
    have hDist : ‖closestBallPoint θHat r - θHat 0‖ ≤ s * M := mem_predBall_iff.mp hMem 0
    have hCenterNorm : ‖θHat 0‖ = s * (M + 1) := he₀_smul (by positivity)
    have hTri : ‖θHat 0‖ ≤ ‖closestBallPoint θHat r‖ + ‖closestBallPoint θHat r - θHat 0‖ := by
      simpa using norm_sub_le (closestBallPoint θHat r) (closestBallPoint θHat r - θHat 0)
    linarith
  have hεe₀_sphere : ε • e₀ ∈ sepSphere d ε := mem_sepSphere_iff.mpr (he₀_smul hε_pos.le)
  have hεe₀_ball : ε • e₀ ∈ predBall θHat r := mem_predBall_iff.mpr fun i ↦ by
    have hDiff : ε • e₀ - θHat i = (s * M) • e₀ := by dsimp only [θHat, ε]; module
    rw [hDiff, he₀_smul (by positivity)]
    exact le_rfl
  have hUnique : sepSphere d ε ∩ predBall θHat r = {ε • e₀} := by
    refine Set.Subset.antisymm (fun θ ⟨hS, hB⟩ ↦ ?_)
      (Set.singleton_subset_iff.mpr ⟨hεe₀_sphere, hεe₀_ball⟩)
    rw [Set.mem_singleton_iff]
    have hNormθ : ‖θ‖ = ε := mem_sepSphere_iff.mp hS
    have hDist : ‖θ - (s * (M + 1)) • e₀‖ ≤ s * M := mem_predBall_iff.mp hB 0
    set u := θ - (s * (M + 1)) • e₀
    have hu_sq : ‖u‖ ^ 2 ≤ (s * M) ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hDist 2
    have hDecomp : θ = (s * (M + 1)) • e₀ + u := by dsimp only [u]; abel
    have hθ_sq : ‖θ‖ ^ 2 = (s * (M + 1)) ^ 2 + 2 * (s * (M + 1)) * ⟪e₀, u⟫ + ‖u‖ ^ 2 := by
      rw [hDecomp, norm_add_sq_real, he₀_smul (by positivity), inner_smul_left,
        RCLike.conj_to_real]
      ring
    have hε_eq : ε = s * (M + 1) + s * M := by dsimp only [ε]; ring
    have hInnerGe : s * M ≤ ⟪e₀, u⟫ := by
      have h1 : (s * (M + 1) + s * M) ^ 2 ≤
          (s * (M + 1)) ^ 2 + 2 * (s * (M + 1)) * ⟪e₀, u⟫ + (s * M) ^ 2 := by
        rw [← hε_eq, ← hNormθ, hθ_sq]; linarith
      nlinarith [mul_pos hs_pos (by linarith : 0 < M + 1)]
    have hDiffEq : θ - ε • e₀ = u - (s * M) • e₀ := by rw [hDecomp, hε_eq]; module
    have hDiffSq : ‖θ - ε • e₀‖ ^ 2 ≤ 0 := by
      rw [hDiffEq, norm_sub_sq_real, he₀_smul (by positivity), inner_smul_right,
        real_inner_comm e₀ u]
      nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (by nlinarith [norm_nonneg (θ - ε • e₀)]) (norm_nonneg _)))
  have hQ_le_εSq : Q ≤ (1 : ℝ) * ε ^ 2 := by
    have h1 : Real.sqrt Q / s ≤ M := le_max_right _ _
    rw [div_le_iff₀ hs_pos] at h1
    have hLeε : Real.sqrt Q ≤ ε := by dsimp only [ε]; nlinarith [mul_pos hs_pos hM_pos]
    have hSq := pow_le_pow_left₀ (Real.sqrt_nonneg Q) hLeε 2
    rw [Real.sq_sqrt hQ_pos.le] at hSq
    simpa using hSq
  have hPow : IsPowerfulTest α β {nullSeqMeasure d 1} (oracleAltMeasures 1 θHat ε r)
      (chiSqTest d 1 α) := by
    rw [isPowerfulTest_iff, oracleAltMeasures_def]
    refine ⟨chiSqTest_isValidTest d 1 hα0 hα1,
      chiSqTest_worstCaseTypeIIError_le hα0 hα1 hβ0 hε_pos
        (fun θ hθ ↦ (mem_altParamSet_iff.mp hθ).1) (by simpa [Q] using hQ_le_εSq)⟩
  refine ⟨1, θHat, r, ε, zero_lt_one, hNz, hε_pos,
    ⟨ε • e₀, mem_altParamSet_iff.mpr ⟨(mem_sepSphere_iff.mp hεe₀_sphere).ge, hεe₀_ball⟩⟩,
    ⟨ε • e₀, hUnique⟩, ?_, hPow,
    isOracleSeparation_iff.mp (isOracleSeparation_of_isPowerfulTest hPow le_rfl)⟩
  rw [hClosestNorm, hs_sq, div_self hC.ne', Nat.cast_one]

/-- Repaired parametric minimax lower bound: there exists $C > 0$
depending only on $\alpha \ge 0$ and $\beta$ (with $\alpha + \beta < 1$) such that for $n > 0$ and
nonempty $H_1(\epsilon, r)$, no level-$\alpha$ valid test can achieve worst-case type-II error
$\le \beta$ whenever $n \|\theta_{\mathrm{alt},*}(\epsilon, r)\|_2^2 \le C$ (and hence whenever
$n \|\theta_*(r)\|_2^2 \le C$ provided $\theta_*(r) \in H_1(\epsilon, r)$, which holds in
particular when $S_\epsilon \cap B_r = \emptyset$ or under external tangency). -/
theorem remark_parametric {α β : ℝ} (hα : 0 ≤ α) (hαβ : α + β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d m n : ℕ}, 0 < n →
      ∀ (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m → ℝ≥0) {ε : ℝ},
        (altParamSet θHat ε r).Nonempty →
        (((n : ℝ) * ‖closestAltPoint θHat ε r‖ ^ 2 ≤ C →
            β < minimaxTestingRisk α {nullSeqMeasure d n} (oracleAltMeasures n θHat ε r)) ∧
         (closestBallPoint θHat r ∈ altParamSet θHat ε r →
            (n : ℝ) * ‖closestBallPoint θHat r‖ ^ 2 ≤ C →
            β < minimaxTestingRisk α {nullSeqMeasure d n} (oracleAltMeasures n θHat ε r)) ∧
         (¬ (sepSphere d ε ∩ predBall θHat r).Nonempty →
            (n : ℝ) * ‖closestBallPoint θHat r‖ ^ 2 ≤ C →
            β < minimaxTestingRisk α {nullSeqMeasure d n} (oracleAltMeasures n θHat ε r))) := by
  set C := Real.log (1 + fuzzyHypothesesConst α β)
  have hC_pos : 0 < C := Real.log_pos (by linarith [fuzzyHypothesesConst_pos hαβ])
  refine ⟨C, hC_pos, fun {d m n} hn θHat r {ε} hAltNe ↦ ⟨?_, ?_, ?_⟩⟩
  · intro hLe
    exact minimaxTestingRisk_gt_of_mem_altParamSet hn (closestAltPoint_spec θHat ε r hAltNe).1
      hα hαβ hLe
  · intro hMem hLe
    exact minimaxTestingRisk_gt_of_mem_altParamSet hn hMem hα hαβ hLe
  · intro hDisj hLe
    obtain ⟨hBNe, hAltEq, _, _⟩ := altParamSet_eq_predBall_of_disjoint hAltNe hDisj
    have hMem : closestBallPoint θHat r ∈ altParamSet θHat ε r := by
      rw [hAltEq]
      exact (closestBallPoint_spec θHat r hBNe).1
    exact minimaxTestingRisk_gt_of_mem_altParamSet hn hMem hα hαβ hLe

private lemma real_mul_le_of_le_ennreal_inv {C x : ℝ} {n : ℕ}
    (hC : 0 ≤ C) (hx : 0 ≤ x)
    (h : (n : ℝ≥0∞) ≤ ENNReal.ofReal C * (ENNReal.ofReal x)⁻¹) :
    (n : ℝ) * x ≤ C := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [hC]
  · have hMul := mul_le_mul_of_nonneg_right h (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal x)
    rw [mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hx_pos).ne'
      ENNReal.ofReal_ne_top, mul_one, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n)] at hMul
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp hMul

/-- Oracle spherical-cap minimax lower bound: there exists $C > 0$ depending only
on $\alpha \ge 0$ and $\beta$ (with $\alpha + \beta < 1$) such that for $n > 0$,
$\mathrm{rank}\,\hat{U} \le d / 2$, and $S_\epsilon \cap B_r \neq \emptyset$, whenever
$n \le C (\gamma_*(\epsilon, r)^{-2} \wedge \sqrt{d} \epsilon^{-2})$, the minimax testing risk
exceeds $\beta$. -/
theorem lemma_lowerbound_oracle_test_arbitrary_predictions {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α + β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d m n : ℕ}, 0 < n →
      ∀ (θHat : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m → ℝ≥0) {ε : ℝ},
        2 * Module.finrank ℝ (predSpan θHat) ≤ d →
        (sepSphere d ε ∩ predBall θHat r).Nonempty →
        (n : ℝ≥0∞) ≤ ENNReal.ofReal C * oracleCapRate θHat ε r →
        β < minimaxTestingRisk α {nullSeqMeasure d n} (oracleAltMeasures n θHat ε r) := by
  set L := Real.log (1 + fuzzyHypothesesConst α β)
  have hL_pos : 0 < L := Real.log_pos (by linarith [fuzzyHypothesesConst_pos hαβ])
  set C := min (L / 2) (Real.sqrt (L / 8))
  have hC_pos : 0 < C := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  refine ⟨C, hC_pos, fun {d m n} hn θHat r {ε} hRank2 hNe hnLe ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · obtain ⟨θ₀, hS₀, hB₀⟩ := hNe
    have hθ₀_zero : θ₀ = 0 := Subsingleton.elim θ₀ 0
    subst hθ₀_zero
    have hε0 : ε = 0 := by simpa using (mem_sepSphere_iff.mp hS₀).symm
    subst hε0
    exact minimaxTestingRisk_gt_of_mem_altParamSet hn
      (mem_altParamSet_iff.mpr ⟨by simp, hB₀⟩) hα hαβ (by simpa using hL_pos.le)
  · have hRankLt : Module.finrank ℝ (predSpan θHat) < d := by omega
    have hOrthRankPos : 0 < Module.finrank ℝ (predSpan θHat)ᗮ := by
      rw [finrank_predSpan_orth_eq]; omega
    have : Nontrivial (predSpan θHat)ᗮ := Module.nontrivial_of_finrank_pos hOrthRankPos
    obtain ⟨_, hVecImg, hVecNorm, hLeEps, _⟩ := lemma_Astar hRankLt hNe
    obtain ⟨θTilde, ⟨hSTilde, hBTilde⟩, hProjTilde⟩ := hVecImg
    have hε_nonneg : 0 ≤ ε := by rw [← mem_sepSphere_iff.mp hSTilde]; exact norm_nonneg θTilde
    set w₀ := minProjVec θHat ε r
    have hw₀_mem : w₀ ∈ predSpan θHat := minProjVec_mem_predSpan θHat ε r hNe
    have hγ_nonneg : 0 ≤ minProjNorm θHat ε r := by rw [← hVecNorm]; exact norm_nonneg w₀
    have hDiffNonneg : 0 ≤ ε ^ 2 - ‖w₀‖ ^ 2 := by
      rw [hVecNorm]
      exact sub_nonneg.mpr (pow_le_pow_left₀ hγ_nonneg hLeEps 2)
    set ρ := Real.sqrt (ε ^ 2 - ‖w₀‖ ^ 2)
    have hρ_sq : ρ ^ 2 = ε ^ 2 - ‖w₀‖ ^ 2 := Real.sq_sqrt hDiffNonneg
    have hρ4_le : ρ ^ 4 ≤ ε ^ 4 := by
      have hle : ρ ^ 2 ≤ ε ^ 2 := by linarith [sq_nonneg ‖w₀‖]
      calc
        ρ ^ 4 = (ρ ^ 2) ^ 2 := by ring
        _ ≤ (ε ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg ρ) hle 2
        _ = ε ^ 4 := by ring
    have hOrthW₀ : ∀ u : (predSpan θHat)ᗮ, ⟪w₀, (predSpan θHat)ᗮ.subtypeₗᵢ u⟫ = 0 := by
      intro u
      rw [Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype, real_inner_comm]
      exact (Submodule.mem_orthogonal' (predSpan θHat) u.1).mp u.2 w₀ hw₀_mem
    have hSupp : ∀ u : Metric.sphere (0 : (predSpan θHat)ᗮ) 1,
        w₀ + ρ • (predSpan θHat)ᗮ.subtypeₗᵢ u ∈ altParamSet θHat ε r := by
      intro u
      set θ := w₀ + ρ • (predSpan θHat)ᗮ.subtypeₗᵢ u
      have hu_norm : ‖(predSpan θHat)ᗮ.subtypeₗᵢ u‖ = 1 := by
        rw [LinearIsometry.norm_map]
        exact mem_sphere_zero_iff_norm.mp u.2
      have hNormθSq : ‖θ‖ ^ 2 = ε ^ 2 := by
        dsimp only [θ]
        rw [norm_add_sq_real, inner_smul_right, hOrthW₀ u, mul_zero, mul_zero, add_zero,
          norm_smul, Real.norm_eq_abs, hu_norm, mul_one, sq_abs, hρ_sq, add_sub_cancel]
      have hNormθ : ‖θ‖ = ε := by
        have h := congrArg Real.sqrt hNormθSq
        rwa [Real.sqrt_sq (norm_nonneg θ), Real.sqrt_sq hε_nonneg] at h
      refine mem_altParamSet_iff.mpr ⟨hNormθ.ge, mem_predBall_iff.mpr fun i ↦ ?_⟩
      have hInnerEq : ⟪θ, θHat i⟫ = ⟪θTilde, θHat i⟫ := by
        dsimp only [θ]
        have huOrth : ⟪(predSpan θHat)ᗮ.subtypeₗᵢ u, θHat i⟫ = 0 :=
          (Submodule.mem_orthogonal' (predSpan θHat) u.1.1).mp u.1.2 _ (θHat_mem_predSpan θHat i)
        rw [inner_add_left, inner_smul_left, huOrth, mul_zero, add_zero, ← hProjTilde,
          predProj_apply, Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.mpr (θHat_mem_predSpan θHat i)]
      have hDistEq : ‖θ - θHat i‖ ^ 2 = ‖θTilde - θHat i‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_sub_sq_real, hNormθ, mem_sepSphere_iff.mp hSTilde, hInnerEq]
      exact le_of_sq_le_sq (hDistEq ▸ pow_le_pow_left₀ (norm_nonneg _)
        (mem_predBall_iff.mp hBTilde i) 2) (r i).coe_nonneg
    rw [oracleCapRate_def] at hnLe
    have hnLe1 : (n : ℝ≥0∞) ≤ ENNReal.ofReal C * (ENNReal.ofReal (minProjNorm θHat ε r ^ 2))⁻¹ :=
      hnLe.trans (mul_le_mul_of_nonneg_left inf_le_left (zero_le : (0 : ℝ≥0∞) ≤ _))
    have hnLe2 : (n : ℝ≥0∞) ≤ ENNReal.ofReal C *
        (ENNReal.ofReal (Real.sqrt (d : ℝ)) / ENNReal.ofReal (ε ^ 2)) :=
      hnLe.trans (mul_le_mul_of_nonneg_left inf_le_right (zero_le : (0 : ℝ≥0∞) ≤ _))
    have hTerm1 : (n : ℝ) * ‖w₀‖ ^ 2 ≤ L / 2 := by
      rw [hVecNorm]
      exact (real_mul_le_of_le_ennreal_inv hC_pos.le (sq_nonneg _) hnLe1).trans (min_le_left _ _)
    have hTerm2 : 2 * (n : ℝ) ^ 2 * ρ ^ 4 / (Module.finrank ℝ (predSpan θHat)ᗮ : ℝ) ≤ L / 2 := by
      have hd_real : 0 < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      have hmE_ge : (d : ℝ) / 2 ≤ (Module.finrank ℝ (predSpan θHat)ᗮ : ℝ) := by
        rw [finrank_predSpan_orth_eq, Nat.cast_sub hRankLt.le]
        have h2 : 2 * (Module.finrank ℝ (predSpan θHat) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hRank2
        linarith
      have hProdLe : (n : ℝ≥0∞) ≤
          ENNReal.ofReal (C * Real.sqrt (d : ℝ)) * (ENNReal.ofReal (ε ^ 2))⁻¹ := by
        rwa [ENNReal.ofReal_mul hC_pos.le, mul_assoc, ← div_eq_mul_inv]
      have hRealLe : (n : ℝ) * ε ^ 2 ≤ C * Real.sqrt (d : ℝ) :=
        real_mul_le_of_le_ennreal_inv (by positivity) (sq_nonneg _) hProdLe
      have hSqLe : ((n : ℝ) * ε ^ 2) ^ 2 ≤ (C * Real.sqrt (d : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hRealLe 2
      rw [mul_pow, mul_pow, Real.sq_sqrt hd_real.le] at hSqLe
      have hSqLe' : (n : ℝ) ^ 2 * ε ^ 4 ≤ C ^ 2 * (d : ℝ) := by
        linarith [show (ε ^ 2) ^ 2 = ε ^ 4 by ring]
      have hC_sq : C ^ 2 ≤ L / 8 := by
        have hle : C ≤ Real.sqrt (L / 8) := min_le_right _ _
        calc
          C ^ 2 ≤ (Real.sqrt (L / 8)) ^ 2 := pow_le_pow_left₀ hC_pos.le hle 2
          _ = L / 8 := Real.sq_sqrt (by positivity)
      calc
        2 * (n : ℝ) ^ 2 * ρ ^ 4 / (Module.finrank ℝ (predSpan θHat)ᗮ : ℝ)
          ≤ 2 * (n : ℝ) ^ 2 * ε ^ 4 / (Module.finrank ℝ (predSpan θHat)ᗮ : ℝ) := by gcongr
        _ ≤ 2 * (n : ℝ) ^ 2 * ε ^ 4 / ((d : ℝ) / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hmE_ge
        _ = 4 * ((n : ℝ) ^ 2 * ε ^ 4) / (d : ℝ) := by ring
        _ ≤ 4 * (C ^ 2 * (d : ℝ)) / (d : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hd_real.le
        _ = 4 * C ^ 2 := by field_simp [hd_real.ne']
        _ ≤ L / 2 := by linarith
    exact minimaxTestingRisk_gt_of_sphere_mixture hn (predSpan θHat)ᗮ
      (predSpan θHat)ᗮ.subtypeₗᵢ w₀ hOrthW₀ ρ hSupp hα hαβ (by linarith)

end Papers.arxiv_2608_10155
