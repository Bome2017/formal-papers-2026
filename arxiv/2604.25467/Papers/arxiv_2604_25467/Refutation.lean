module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuchen Zhu, Zhengyang Huang, Yuqi Xu,
   Peijin Li, "Subspace Optimization for Efficient Federated Learning under Heterogeneous Data",
   arXiv:2604.25467 (v1), https://arxiv.org/abs/2604.25467v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25467.ProbAPI

import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Counterexample and Disproof of Theorem 1 and Corollary 1

Explicit two-dimensional, two-client counterexample (`d = 2`, `r = 1`, `N = 2`, `K = 2`,
`T = 1200`, `L = 2 ^ (-6000 : ℤ)`, `b = 2 ^ (2500 : ℤ)`, `σ = 1`, `C_* = 100`) on
`EuclideanSpace ℝ (Fin 2)` and `(ℕ × Option (Fin 2 × Fin 2)) → Bool`, refuting both Theorem 1
(`thm:convergence`) and Corollary 1 (`eq:corollary_harmonic_refined_main_bound`) under all
standing assumptions (`ass:A1`--`ass:A3`), full joint independence, and stepsize conditions
(1)--(4).

## Main declarations

* `standing_assumptions_inhabited`: joint non-vacuity witness for `ass:A1`--`ass:A3`, round and
  cross-round independence, `IsGLB (Set.range (globalObjective F)) FStar`, `c^0 = avg c_i^0`,
  nonzero initial gradient, and exact oracle variance `σ ^ 2`.
* `refute_cor_harmonic`: literal universally quantified disproof of Corollary 1
  (`eq:corollary_harmonic_refined_main_bound`).
* `refute_thm_convergence`: literal universally quantified disproof of Theorem 1
  (`thm:convergence`).

## Source correspondence

* `theory.tex` (`sec:theory`): Theorem `\label{thm:convergence}`, Steps 1--7 (`L1020--L1302`),
  and Corollary
  `\label{eq:corollary_harmonic_refined_main_bound}` (`L1306--L1458`).

## Formalization Notes

* `thm:convergence` and Corollary `eq:corollary_harmonic_refined_main_bound` fail when `L ≪ 1`
  and client gradient heterogeneity `‖∇F_i(x^0)‖` is large relative to `1`: Step 7 asserts
  `Φ_0 = Δ_F + M C_0 ≤ Δ_F + C_0` up to a constant factor, overlooking that
  `M = 72 L^2 η̃ K^3 η_l^2 / ρ` scales as `1 / L` rather than `O(1)`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2604_25467

/-! ### 1. Counterexample setup and standing assumptions -/

section CounterexampleSetup

private def ceL : ℝ := (2 : ℝ) ^ (-6000 : ℤ)
private def ceB : ℝ := (2 : ℝ) ^ (2500 : ℤ)
private lemma ceL_pos : 0 < ceL := by dsimp [ceL]; positivity
private lemma ceB_pos : 0 < ceB := by dsimp [ceB]; positivity

private def ceE0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
private def ceE1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
private lemma ceE0_apply_zero : ceE0 0 = 1 := rfl
private lemma ceE0_apply_one : ceE0 1 = 0 := rfl

private lemma ceE0_norm : ‖ceE0‖ = 1 := by
  have hsq : ‖ceE0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [ceE0_apply_zero, ceE0_apply_one]
  nlinarith [norm_nonneg ceE0]

private lemma inner_ceE0 (x : EuclideanSpace ℝ (Fin 2)) : ⟪ceE0, x⟫ = x 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [ceE0_apply_zero, ceE0_apply_one]

private def ceE0Row : Matrix (Fin 1) (Fin 2) ℝ := ![![1, 0]]
private def ceE1Row : Matrix (Fin 1) (Fin 2) ℝ := ![![0, 1]]

private lemma xProj_ceE0Row (v : EuclideanSpace ℝ (Fin 2)) :
    xProj ceE0Row v = WithLp.toLp 2 ![v 0] := by
  rw [xProj_def]; ext i; fin_cases i
  change (ceE0Row.mulVec v.ofLp) 0 = v 0
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; simp [ceE0Row]

private lemma xProj_ceE1Row (v : EuclideanSpace ℝ (Fin 2)) :
    xProj ceE1Row v = WithLp.toLp 2 ![v 1] := by
  rw [xProj_def]; ext i; fin_cases i
  change (ceE1Row.mulVec v.ofLp) 0 = v 1
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; simp [ceE1Row]

private lemma transpose_ceE0Row (z : EuclideanSpace ℝ (Fin 1)) :
    ceE0Rowᵀ.toEuclideanLin z = z 0 • ceE0 := by
  ext i; fin_cases i <;>
  · change (ceE0Rowᵀ.mulVec z.ofLp) _ = (z 0 • ceE0).ofLp _
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    dsimp only [ceE0Row, ceE0, Matrix.transpose]
    simp

private lemma transpose_ceE1Row (z : EuclideanSpace ℝ (Fin 1)) :
    ceE1Rowᵀ.toEuclideanLin z = z 0 • ceE1 := by
  ext i; fin_cases i <;>
  · change (ceE1Rowᵀ.mulVec z.ofLp) _ = (z 0 • ceE1).ofLp _
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    dsimp only [ceE1Row, ceE1, Matrix.transpose]
    simp

private lemma projMat_ceE0Row (v : EuclideanSpace ℝ (Fin 2)) :
    (projMat ceE0Row).toEuclideanLin v = v 0 • ceE0 := by
  rw [← transpose_toEuclideanLin_xProj, xProj_ceE0Row, transpose_ceE0Row]; rfl

private lemma projMat_ceE1Row (v : EuclideanSpace ℝ (Fin 2)) :
    (projMat ceE1Row).toEuclideanLin v = v 1 • ceE1 := by
  rw [← transpose_toEuclideanLin_xProj, xProj_ceE1Row, transpose_ceE1Row]; rfl

private def ceF : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun i x ↦ if i = 0 then (ceL / 2) * ‖x‖ ^ 2 + ceB * x 0 else -ceB * x 0

private def ceGradF : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun i x ↦ if i = 0 then ceL • x + ceB • ceE0 else (-ceB) • ceE0

private lemma ceF_hasClientLipschitzGrad : HasClientLipschitzGrad ceL ceF ceGradF := by
  rw [hasClientLipschitzGrad_iff]
  intro i; fin_cases i
  · change TauCeti.HasLipschitzGrad ceL (ceF 0) (ceGradF 0)
    have hF0 : ceF 0 = fun z ↦ (ceL / 2) * ‖z‖ ^ 2 + ceB * z 0 :=
      funext fun z ↦ by simp [ceF]
    have hG0 : ∀ x, ceGradF 0 x = ceL • x + ceB • ceE0 := fun x ↦ by simp [ceGradF]
    refine ⟨ceL_pos.le, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (ceL / 2) * ‖z‖ ^ 2)
          (innerSL ℝ (ceL • x)) x := by
        have hbase := (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x).const_smul ceL
        have hfun : (ceL • fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2 / 2) =
            fun z ↦ (ceL / 2) * ‖z‖ ^ 2 := funext fun z ↦ by simp [smul_eq_mul]; ring
        rw [hfun] at hbase
        exact hbase.congr_fderiv (by ext v; simp [smul_eq_mul])
      have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ceB * z 0)
          (innerSL ℝ (ceB • ceE0)) x := by
        rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ ceB * z 0) = ⇑(innerSL ℝ (ceB • ceE0)) from
          funext fun z ↦ by simp [innerSL_apply_apply, inner_ceE0]]
        exact (innerSL ℝ (ceB • ceE0)).hasFDerivAt
      rw [hF0, hG0 x]
      exact (h1.add h2).congr_fderiv (by ext v; simp [innerSL_apply_apply])
    · rw [hG0 x, hG0 y, show ceL • x + ceB • ceE0 - (ceL • y + ceB • ceE0) = ceL • (x - y) by
        rw [smul_sub]; abel, norm_smul, Real.norm_of_nonneg ceL_pos.le]
  · change TauCeti.HasLipschitzGrad ceL (ceF 1) (ceGradF 1)
    have hF1 : ceF 1 = fun z ↦ -ceB * z 0 := funext fun z ↦ by simp [ceF]
    have hG1 : ∀ x, ceGradF 1 x = (-ceB) • ceE0 := fun x ↦ by simp [ceGradF]
    refine ⟨ceL_pos.le, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [hF1, hG1 x, show (fun z : EuclideanSpace ℝ (Fin 2) ↦ -ceB * z 0) =
          ⇑(innerSL ℝ ((-ceB) • ceE0)) from
        funext fun z ↦ by simp [innerSL_apply_apply, inner_ceE0]]
      exact (innerSL ℝ ((-ceB) • ceE0)).hasFDerivAt
    · rw [hG1 x, hG1 y, sub_self, norm_zero]; exact mul_nonneg ceL_pos.le (norm_nonneg _)

private lemma ceGlobalObjective_eq (x : EuclideanSpace ℝ (Fin 2)) :
    globalObjective ceF x = (ceL / 4) * ‖x‖ ^ 2 := by
  rw [globalObjective_def, Fin.sum_univ_two]
  simp only [ceF, ↓reduceIte, Fin.isValue]
  norm_num; ring

private lemma ceGlobalObjective_isGLB : IsGLB (Set.range (globalObjective ceF)) 0 := by
  refine ⟨fun y ⟨x, hx⟩ ↦ ?_, fun b hb ↦ hb ⟨0, by rw [ceGlobalObjective_eq]; simp⟩⟩
  rw [← hx, ceGlobalObjective_eq]
  exact mul_nonneg (div_nonneg ceL_pos.le zero_le_four) (sq_nonneg _)

private lemma ceGlobalGrad_eq (x : EuclideanSpace ℝ (Fin 2)) :
    globalGrad ceGradF x = (ceL / 2) • x := by
  rw [globalGrad_def, Fin.sum_univ_two]; simp only [ceGradF, ↓reduceIte, Fin.isValue]; norm_num
  ext i; simp [PiLp.smul_apply, smul_eq_mul]; ring

private def ceG : Fin 2 → EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2) :=
  fun i x s ↦ ceGradF i x + (if s then (1 : ℝ) else -1) • ceE0

private def ceMu : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

private lemma ceMu_prob : IsProbabilityMeasure ceMu := by dsimp [ceMu]; infer_instance

private lemma ceG_variance_eq (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ s, ‖ceG i x s - ceGradF i x‖ ^ 2 ∂ceMu = 1 := by
  have : IsProbabilityMeasure ceMu := ceMu_prob
  have hcongr : (fun s : Bool ↦ ‖ceG i x s - ceGradF i x‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
    ext s; cases s <;> simp [ceG, ceE0_norm]
  rw [hcongr, integral_const, probReal_univ, one_smul]

private lemma ceG_oracle (i : Fin 2) : IsStochasticGradOracle (ceGradF i) 1 (ceG i) ceMu := by
  have : IsProbabilityMeasure ceMu := ceMu_prob
  have hg_cont : Continuous (ceGradF i) :=
    ((hasClientLipschitzGrad_iff.1 ceF_hasClientLipschitzGrad) i).continuous_grad
  rw [isStochasticGradOracle_iff]
  refine ⟨zero_le_one, ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (hg_cont.comp continuous_fst).stronglyMeasurable.add
      ((measurable_of_countable (fun s : Bool ↦ (if s then (1 : ℝ) else -1) • ceE0)).comp
        measurable_snd).stronglyMeasurable
  · have hsm : AEStronglyMeasurable (ceG i x) ceMu :=
      (stronglyMeasurable_const.add
        (measurable_of_countable _).stronglyMeasurable).aestronglyMeasurable
    refine MemLp.of_bound hsm (‖ceGradF i x‖ + 1) (Eventually.of_forall fun s ↦ ?_)
    calc ‖ceG i x s‖ ≤ ‖ceGradF i x‖ + ‖(if s then (1 : ℝ) else -1) • ceE0‖ := norm_add_le _ _
      _ = ‖ceGradF i x‖ + 1 := by cases s <;> simp [ceE0_norm]
  · rw [ceMu, integral_bernoulliMeasure]
    simp only [ceG, ↓reduceIte, Bool.false_eq_true]
    ext j; simp [PiLp.smul_apply, smul_eq_mul]; ring
  · rw [ceG_variance_eq i x, one_pow]

private abbrev CeIdx := ℕ × Option (Fin 2 × Fin 2)
private abbrev CeOmega := CeIdx → Bool
private def ceProb : Measure CeOmega := Measure.infinitePi (fun _ : CeIdx ↦ ceMu)

private lemma ceProb_isProb : IsProbabilityMeasure ceProb := by
  have : IsProbabilityMeasure ceMu := ceMu_prob; dsimp [ceProb]; infer_instance

private def ceP (t : ℕ) (ω : CeOmega) : Matrix (Fin 1) (Fin 2) ℝ :=
  if ω (t, none) then ceE0Row else ceE1Row

private def ceXi (t : ℕ) (ω : CeOmega) (i k : Fin 2) : Bool := ω (t, some (i, k))

private lemma ceP_measurable (t : ℕ) : Measurable (ceP t) :=
  (measurable_of_countable (fun b : Bool ↦ if b then ceE0Row else ceE1Row)).comp
    (measurable_pi_apply (t, none))

private lemma ceXi_measurable (t : ℕ) (i k : Fin 2) : Measurable (fun ω ↦ ceXi t ω i k) :=
  measurable_pi_apply (t, some (i, k))

private lemma ceXi_map_eq (t : ℕ) (i k : Fin 2) :
    ceProb.map (fun ω ↦ ceXi t ω i k) = ceMu := by
  have : IsProbabilityMeasure ceMu := ceMu_prob
  exact Measure.infinitePi_map_eval (fun _ : CeIdx ↦ ceMu) (t, some (i, k))

private lemma ceE0Row_orthonormal : ceE0Rowᵀ.IsOrthonormalCols := by
  rw [isOrthonormalCols_transpose_iff]; ext i j; fin_cases i; fin_cases j
  rw [Matrix.mul_apply, Fin.sum_univ_two]; dsimp only [ceE0Row, Matrix.transpose]; simp

private lemma ceE1Row_orthonormal : ceE1Rowᵀ.IsOrthonormalCols := by
  rw [isOrthonormalCols_transpose_iff]; ext i j; fin_cases i; fin_cases j
  rw [Matrix.mul_apply, Fin.sum_univ_two]; dsimp only [ceE1Row, Matrix.transpose]; simp

private lemma ceP_orthonormal (t : ℕ) (ω : CeOmega) : (ceP t ω)ᵀ.IsOrthonormalCols := by
  dsimp [ceP]; split_ifs <;> [exact ceE0Row_orthonormal; exact ceE1Row_orthonormal]

private lemma ceP_isRandomSubspaceProjector (t : ℕ) :
    IsRandomSubspaceProjector 1 2 (ceP t) ceProb := by
  have : IsProbabilityMeasure ceMu := ceMu_prob
  rw [isRandomSubspaceProjector_iff]
  refine ⟨ceP_measurable t, ceP_orthonormal t, fun v ↦ ?_⟩
  let φ : Bool → EuclideanSpace ℝ (Fin 2) :=
    fun b ↦ (projMat (if b then ceE0Row else ceE1Row)).toEuclideanLin v
  have hsum : (projMat ceE0Row).toEuclideanLin v + (projMat ceE1Row).toEuclideanLin v = v := by
    rw [projMat_ceE0Row, projMat_ceE1Row]; ext i; fin_cases i <;> simp [ceE0, ceE1]
  rw [show (fun ω ↦ (projMat (ceP t ω)).toEuclideanLin v) = fun ω ↦ φ (ω (t, none)) from rfl,
    ← integral_map (measurable_pi_apply (t, none)).aemeasurable
      (measurable_of_countable φ).aestronglyMeasurable]
  dsimp only [ceProb]
  rw [Measure.infinitePi_map_eval (fun _ : CeIdx ↦ ceMu) (t, none), ceMu, integral_bernoulliMeasure]
  dsimp [φ]; simp only [one_div]
  rw [show (1 - (2⁻¹ : ℝ)) = 2⁻¹ by norm_num, ← smul_add, hsum]; simp [subspaceRatio_def]

private def ceCoordMap : CeIdx → Bool → Sum (Matrix (Fin 1) (Fin 2) ℝ) Bool
  | (_, none), b => Sum.inl (if b then ceE0Row else ceE1Row)
  | (_, some _), b => Sum.inr b

private lemma ceJointIndep :
    iIndepFun (fun p : CeIdx ↦
      roundFamily (ceP p.1) (fun a b ω ↦ ceXi p.1 ω a b) p.2) ceProb := by
  have : IsProbabilityMeasure ceMu := ceMu_prob
  have heq : (fun p : CeIdx ↦
      roundFamily (ceP p.1) (fun a b ω ↦ ceXi p.1 ω a b) p.2) =
      fun p ω ↦ ceCoordMap p (ω p) := by
    funext p ω; rcases p with ⟨t, o⟩; rw [roundFamily_def]; cases o <;> rfl
  rw [heq]
  exact iIndepFun_infinitePi (X := ceCoordMap) fun _ ↦ measurable_of_countable _

private lemma ceRoundIndep (t : ℕ) :
    iIndepFun (roundFamily (ceP t) (fun a b ω ↦ ceXi t ω a b)) ceProb :=
  iIndepFun.precomp (g := fun o : Option (Fin 2 × Fin 2) ↦ (t, o))
    (fun _ _ h ↦ (Prod.mk.inj h).2) ceJointIndep

private def ceS0 : RoundState 2 2 := ⟨(2 / ceL) • ceE0, fun _ ↦ 0, 0⟩

private lemma ceS0_ctrl_avg :
    ceS0.globCtrl = (2 : ℝ)⁻¹ • ∑ i : Fin 2, ceS0.clientCtrl i := by simp [ceS0]

private lemma ceS0_deltaF : globalObjective ceF ceS0.model - 0 = ceL⁻¹ := by
  rw [ceGlobalObjective_eq, sub_zero]
  simp only [ceS0, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_two ceL_pos.le),
    ceE0_norm, mul_one]
  field_simp [ceL_pos.ne']; norm_num

private lemma ceS0_grad_norm_sq : ‖globalGrad ceGradF ceS0.model‖ ^ 2 = 1 := by
  rw [ceGlobalGrad_eq]; simp only [ceS0, smul_smul]
  rw [show (ceL / 2) * (2 / ceL) = 1 by field_simp [ceL_pos.ne'], one_smul, ceE0_norm, one_pow]

private lemma ceS0_ctrlError_eq :
    (2 : ℝ)⁻¹ * ∑ i : Fin 2, ‖ceS0.clientCtrl i - ceGradF i ceS0.model‖ ^ 2 =
      ((2 + ceB) ^ 2 + ceB ^ 2) / 2 := by
  rw [Fin.sum_univ_two]
  have hg0 : ceGradF 0 ceS0.model = (2 + ceB) • ceE0 := by
    simp only [ceGradF, ↓reduceIte, ceS0, smul_smul]
    rw [show ceL * (2 / ceL) = 2 by field_simp [ceL_pos.ne'], ← add_smul]
  have hg1 : ceGradF 1 ceS0.model = (-ceB) • ceE0 := by simp [ceGradF]
  rw [hg0, hg1]
  simp only [ceS0, zero_sub, norm_neg, norm_smul, ceE0_norm, mul_one,
    Real.norm_of_nonneg (by linarith [ceB_pos] : 0 ≤ 2 + ceB),
    Real.norm_of_nonneg ceB_pos.le]
  ring

end CounterexampleSetup

/-! ### 2. Corollary 1 stepsizes, Theorem 1 conditions, and RHS upper bounds -/

section StepsizesAndBounds

private def ceRho : ℝ := subspaceRatio 1 2
private lemma ceRho_def : ceRho = subspaceRatio 1 2 := rfl
private lemma ceRho_eq : ceRho = 1 / 2 := by simp [ceRho, subspaceRatio_def]

private def ceDeltaF : ℝ := globalObjective ceF ceS0.model - 0
private lemma ceDeltaF_def : ceDeltaF = globalObjective ceF ceS0.model - 0 := rfl

private def ceC0 : ℝ := (2 : ℝ)⁻¹ * ∑ i : Fin 2, ‖ceS0.clientCtrl i - ceGradF i ceS0.model‖ ^ 2
private lemma ceC0_def :
    ceC0 = (2 : ℝ)⁻¹ * ∑ i : Fin 2, ‖ceS0.clientCtrl i - ceGradF i ceS0.model‖ ^ 2 := rfl

private lemma ceL_mul_sum_bounds :
    1 ≤ ceL * (ceDeltaF + ceC0) ∧ ceL * (ceDeltaF + ceC0) ≤ 101 / 100 := by
  have hD : ceL * ceDeltaF = 1 := by rw [ceDeltaF, ceS0_deltaF, mul_inv_cancel₀ ceL_pos.ne']
  have hC0 : ceC0 = ((2 + ceB) ^ 2 + ceB ^ 2) / 2 := ceS0_ctrlError_eq
  have hC0_nn : 0 ≤ ceC0 := by rw [hC0]; positivity
  have hB2 : (2 : ℝ) ≤ ceB := by
    have h1 : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ (2500 : ℤ) :=
      zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (by decide)
    simpa [ceB] using h1
  have hC0_le : ceC0 ≤ 5 / 2 * ceB ^ 2 := by
    rw [hC0]
    have hsq : (2 + ceB) ^ 2 ≤ (2 * ceB) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  have hLB2 : ceL * ceB ^ 2 ≤ 1 / 1024 := by
    rw [ceL, ceB, ← zpow_natCast ((2 : ℝ) ^ (2500 : ℤ)) 2, ← zpow_mul, ← zpow_add₀ two_ne_zero]
    have hpow : (2 : ℝ) ^ (-6000 + (2500 : ℤ) * ((2 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-10 : ℤ) :=
      zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (by decide)
    norm_num at hpow; exact hpow
  have hLC0 : ceL * ceC0 ≤ 1 / 100 := by
    have := mul_le_mul_of_nonneg_left hC0_le ceL_pos.le; linarith
  rw [mul_add, hD]; exact ⟨by linarith [mul_nonneg ceL_pos.le hC0_nn], by linarith⟩

private lemma ceSum_pos : 0 < ceDeltaF + ceC0 := by
  have h1 := ceL_mul_sum_bounds.1; by_contra! hle
  nlinarith [mul_nonpos_of_nonneg_of_nonpos ceL_pos.le hle]

private def ceEtaL : ℝ :=
  min ((2 * (2 : ℝ) * ceL)⁻¹)
    (min (Real.sqrt (ceRho / (864 * ceL ^ 2 * (2 : ℝ) ^ 3)))
      (Real.sqrt ((ceDeltaF + ceC0) /
        ((100 : ℝ) * ceL * (2 : ℝ) * (1 : ℝ) ^ 2 * (1200 : ℝ) * ceRho))))
private lemma ceEtaL_def : ceEtaL =
    min ((2 * (2 : ℝ) * ceL)⁻¹)
      (min (Real.sqrt (ceRho / (864 * ceL ^ 2 * (2 : ℝ) ^ 3)))
        (Real.sqrt ((ceDeltaF + ceC0) /
          ((100 : ℝ) * ceL * (2 : ℝ) * (1 : ℝ) ^ 2 * (1200 : ℝ) * ceRho)))) := rfl

private def ceEta0 : ℝ := min ((4 * ceL)⁻¹) (ceRho / (2 * ceL))
private lemma ceEta0_def : ceEta0 = min ((4 * ceL)⁻¹) (ceRho / (2 * ceL)) := rfl

private def ceEta1 : ℝ :=
  Real.sqrt (2 * (2 : ℝ) * (2 : ℝ) * (ceDeltaF + ceC0) / (ceL * (1 : ℝ) ^ 2 * (1200 : ℝ)))
private lemma ceEta1_def : ceEta1 =
    Real.sqrt (2 * (2 : ℝ) * (2 : ℝ) * (ceDeltaF + ceC0) / (ceL * (1 : ℝ) ^ 2 * (1200 : ℝ))) :=
  rfl

private def ceEtaTilde : ℝ := (ceEta0⁻¹ + ceEta1⁻¹)⁻¹
private lemma ceEtaTilde_def : ceEtaTilde = (ceEta0⁻¹ + ceEta1⁻¹)⁻¹ := rfl

private def ceEtaG : ℝ := ceEtaTilde / (ceEtaL * (2 : ℝ))
private lemma ceEtaG_def : ceEtaG = ceEtaTilde / (ceEtaL * (2 : ℝ)) := rfl

private lemma ceEtaL_pos : 0 < ceEtaL := by
  rw [ceEtaL, ceRho_eq]
  exact lt_min (by positivity [ceL_pos])
    (lt_min (Real.sqrt_pos.2 (by positivity [ceL_pos]))
      (Real.sqrt_pos.2 (by positivity [ceL_pos, ceSum_pos])))

private lemma ceEta0_eq : ceEta0 = (4 * ceL)⁻¹ := by
  rw [ceEta0, ceRho_eq, show (1 / 2 : ℝ) / (2 * ceL) = (4 * ceL)⁻¹ by ring, min_self]

private lemma ceEta1_pos : 0 < ceEta1 := by
  rw [ceEta1]; exact Real.sqrt_pos.2 (by positivity [ceL_pos, ceSum_pos])

private lemma ceEtaTilde_pos : 0 < ceEtaTilde := by
  rw [ceEtaTilde, ceEta0_eq]
  exact inv_pos.2 (add_pos (by positivity [ceL_pos]) (inv_pos.2 ceEta1_pos))

private lemma ceEtaG_pos : 0 < ceEtaG := div_pos ceEtaTilde_pos (mul_pos ceEtaL_pos two_pos)

private lemma ceEffectiveStepSize : effectiveStepSize ceEtaG ceEtaL 2 = ceEtaTilde := by
  rw [effectiveStepSize_def, ceEtaG]; norm_num; field_simp [ceEtaL_pos.ne']

private lemma ceEtaL_bounds : (400 : ℝ)⁻¹ ≤ ceL * ceEtaL ∧ ceL * ceEtaL ≤ 1 / 4 := by
  have hU : ceL * ceEtaL ≤ 1 / 4 := by
    calc ceL * ceEtaL ≤ ceL * (2 * (2 : ℝ) * ceL)⁻¹ :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) ceL_pos.le
      _ = 1 / 4 := by field_simp [ceL_pos.ne']; norm_num
  refine ⟨?_, hU⟩
  rw [ceEtaL, mul_min_of_nonneg _ _ ceL_pos.le, mul_min_of_nonneg _ _ ceL_pos.le]
  refine le_min ?_ (le_min ?_ ?_)
  · have : ceL * (2 * (2 : ℝ) * ceL)⁻¹ = 1 / 4 := by field_simp [ceL_pos.ne']; norm_num
    linarith
  · refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg ceL_pos.le (Real.sqrt_nonneg _)) ?_
    rw [mul_pow, Real.sq_sqrt (by rw [ceRho_eq]; positivity [ceL_pos]), ceRho_eq,
      show ceL ^ 2 * ((1 / 2 : ℝ) / (864 * ceL ^ 2 * (2 : ℝ) ^ 3)) = 1 / 13824 by
        field_simp [ceL_pos.ne']; norm_num]
    norm_num
  · refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg ceL_pos.le (Real.sqrt_nonneg _)) ?_
    rw [mul_pow, Real.sq_sqrt (by rw [ceRho_eq]; positivity [ceL_pos, ceSum_pos.le]), ceRho_eq,
      show ceL ^ 2 * ((ceDeltaF + ceC0) /
          ((100 : ℝ) * ceL * (2 : ℝ) * (1 : ℝ) ^ 2 * (1200 : ℝ) * (1 / 2))) =
        ceL * (ceDeltaF + ceC0) / 120000 by field_simp [ceL_pos.ne']; ring]
    linarith [ceL_mul_sum_bounds.1]

private lemma ceEtaTilde_bounds :
    (17 : ℝ)⁻¹ ≤ ceL * ceEtaTilde ∧ ceL * ceEtaTilde ≤ (16 : ℝ)⁻¹ := by
  have hsq : (ceL * ceEta1) ^ 2 = ceL * (ceDeltaF + ceC0) / 150 := by
    rw [ceEta1, mul_pow, Real.sq_sqrt (by positivity [ceL_pos, ceSum_pos.le])]
    field_simp [ceL_pos.ne']; ring
  have h1a : (13 : ℝ)⁻¹ ≤ ceL * ceEta1 :=
    le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg ceL_pos.le (Real.sqrt_nonneg _))
      (by rw [hsq]; linarith [ceL_mul_sum_bounds.1])
  have h1b : ceL * ceEta1 ≤ (12 : ℝ)⁻¹ :=
    le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (by rw [hsq]; linarith [ceL_mul_sum_bounds.2])
  have hinv : (ceL * ceEtaTilde)⁻¹ = 4 + (ceL * ceEta1)⁻¹ := by
    rw [ceEtaTilde, mul_inv, inv_inv, ceEta0_eq, inv_inv]
    field_simp [ceL_pos.ne', ceEta1_pos.ne']
  have h1_low : 12 ≤ (ceL * ceEta1)⁻¹ := by
    have h := inv_anti₀ (mul_pos ceL_pos ceEta1_pos) h1b; rwa [inv_inv] at h
  have h1_upp : (ceL * ceEta1)⁻¹ ≤ 13 := by
    have h := inv_anti₀ (by norm_num) h1a; rwa [inv_inv] at h
  refine ⟨?_, ?_⟩
  · have h := inv_anti₀ (inv_pos.2 (mul_pos ceL_pos ceEtaTilde_pos))
      (by linarith : (ceL * ceEtaTilde)⁻¹ ≤ 17)
    rwa [inv_inv] at h
  · have h := inv_anti₀ (by norm_num) (by linarith : 16 ≤ (ceL * ceEtaTilde)⁻¹)
    rwa [inv_inv] at h

private lemma ce_conditions_hold :
    ceEtaL ≤ (2 * (2 : ℝ) * ceL)⁻¹ ∧
      ceEtaTilde ≤ (4 * ceL)⁻¹ ∧
      72 * (2 : ℝ) ^ 3 * ceL ^ 2 * ceEtaL ^ 2 ≤ ceRho / 8 ∧
      3456 * ceL ^ 4 * ceEtaTilde ^ 2 * (2 : ℝ) ^ 3 * ceEtaL ^ 2 / ceRho ^ 3 ≤ 1 ∧
      4 * ceL ^ 2 * ceEtaTilde ^ 2 / ceRho ^ 2 ≤ 1 := by
  have h1a : ceEtaL ≤ (2 * (2 : ℝ) * ceL)⁻¹ := min_le_left _ _
  have h1b : ceEtaTilde ≤ (4 * ceL)⁻¹ := by
    have h := inv_anti₀ (by rw [ceEta0_eq]; positivity [ceL_pos] : 0 < ceEta0⁻¹)
      (le_add_of_nonneg_right (inv_nonneg.2 ceEta1_pos.le))
    rw [inv_inv, ← ceEtaTilde, ceEta0_eq] at h; exact h
  have h2_sq : ceEtaL ^ 2 ≤ ceRho / (864 * ceL ^ 2 * (2 : ℝ) ^ 3) := by
    have hsq := pow_le_pow_left₀ ceEtaL_pos.le ((min_le_right _ _).trans (min_le_left _ _)) 2
    rwa [Real.sq_sqrt (by rw [ceRho_eq]; positivity [ceL_pos])] at hsq
  have h2 : 72 * (2 : ℝ) ^ 3 * ceL ^ 2 * ceEtaL ^ 2 ≤ ceRho / 8 := by
    have hmul := mul_le_mul_of_nonneg_left h2_sq
      (by positivity [ceL_pos] : 0 ≤ 72 * (2 : ℝ) ^ 3 * ceL ^ 2)
    rw [show 72 * (2 : ℝ) ^ 3 * ceL ^ 2 * (ceRho / (864 * ceL ^ 2 * (2 : ℝ) ^ 3)) = ceRho / 12 by
      field_simp [ceL_pos.ne']; ring] at hmul
    have : 0 ≤ ceRho := by rw [ceRho_eq]; norm_num
    linarith
  have h4 : 4 * ceL ^ 2 * ceEtaTilde ^ 2 / ceRho ^ 2 ≤ 1 := by
    have hle : ceL * ceEtaTilde ≤ 1 / 4 := by
      have hm := mul_le_mul_of_nonneg_left h1b ceL_pos.le
      have heq : ceL * (4 * ceL)⁻¹ = 1 / 4 := by field_simp [ceL_pos.ne']
      linarith
    have hsq := pow_le_pow_left₀ (mul_nonneg ceL_pos.le ceEtaTilde_pos.le) hle 2
    rw [mul_pow] at hsq; norm_num at hsq; rw [ceRho_eq]; norm_num; linarith
  have h3 : 3456 * ceL ^ 4 * ceEtaTilde ^ 2 * (2 : ℝ) ^ 3 * ceEtaL ^ 2 / ceRho ^ 3 ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left h2_sq
      (by rw [ceRho_eq]; positivity [ceL_pos] :
        0 ≤ 3456 * ceL ^ 4 * ceEtaTilde ^ 2 * (2 : ℝ) ^ 3 / ceRho ^ 3)
    have hrho_ne : ceRho ≠ 0 := by rw [ceRho_eq]; norm_num
    have hsimp : 3456 * ceL ^ 4 * ceEtaTilde ^ 2 * (2 : ℝ) ^ 3 / ceRho ^ 3 *
          (ceRho / (864 * ceL ^ 2 * (2 : ℝ) ^ 3)) = 4 * ceL ^ 2 * ceEtaTilde ^ 2 / ceRho ^ 2 := by
      field_simp [ceL_pos.ne', hrho_ne]; ring
    rw [show 3456 * ceL ^ 4 * ceEtaTilde ^ 2 * (2 : ℝ) ^ 3 * ceEtaL ^ 2 / ceRho ^ 3 =
      3456 * ceL ^ 4 * ceEtaTilde ^ 2 * (2 : ℝ) ^ 3 / ceRho ^ 3 * ceEtaL ^ 2 by ring]
    exact hmul.trans (hsimp ▸ h4)
  exact ⟨h1a, h1b, h2, h3, h4⟩

private lemma ce_rhs_cor_lt_one :
    112 * ceL / ceRho ^ 2 * ((ceDeltaF + ceC0) / (1200 : ℝ)) +
      8 * Real.sqrt 2 / ceRho * ((1 : ℝ) / Real.sqrt ((2 : ℝ) * (2 : ℝ) * (1200 : ℝ))) *
        Real.sqrt (ceL * (ceDeltaF + ceC0)) < 1 := by
  have hS := ceL_mul_sum_bounds.2
  have ht1 : 112 * ceL / ceRho ^ 2 * ((ceDeltaF + ceC0) / (1200 : ℝ)) ≤ 38 / 100 := by
    rw [ceRho_eq, show 112 * ceL / (1 / 2 : ℝ) ^ 2 * ((ceDeltaF + ceC0) / (1200 : ℝ)) =
      (448 / 1200) * (ceL * (ceDeltaF + ceC0)) by ring]; linarith
  have ht2 : 8 * Real.sqrt 2 / ceRho *
        ((1 : ℝ) / Real.sqrt ((2 : ℝ) * (2 : ℝ) * (1200 : ℝ))) *
        Real.sqrt (ceL * (ceDeltaF + ceC0)) ≤ 33 / 100 := by
    rw [ceRho_eq]
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hS) (by positivity)).trans
      (le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_)
    simp only [mul_pow, div_pow, one_pow, Real.sq_sqrt zero_le_two,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 * 2 * 1200),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 101 / 100)]
    norm_num
  linarith

private lemma ce_rhs_thm_lt_one :
    8 * (ceDeltaF + ceC0) / (ceRho * ceEtaTilde * (1200 : ℝ)) +
      4 * ceL * (1 : ℝ) ^ 2 * ceEtaTilde / (ceRho * (2 : ℝ) * (2 : ℝ)) +
      8000 * ceL ^ 2 * (2 : ℝ) * ceEtaL ^ 2 * (1 : ℝ) ^ 2 / ceRho < 1 := by
  have hS := ceL_mul_sum_bounds.2
  have ht1 : 8 * (ceDeltaF + ceC0) / (ceRho * ceEtaTilde * (1200 : ℝ)) ≤ 23 / 100 := by
    rw [ceRho_eq, show 8 * (ceDeltaF + ceC0) / ((1 / 2 : ℝ) * ceEtaTilde * (1200 : ℝ)) =
      (ceL * (ceDeltaF + ceC0)) * (ceL * ceEtaTilde)⁻¹ / 75 by
        field_simp [ceL_pos.ne', ceEtaTilde_pos.ne']; ring]
    have hinv : (ceL * ceEtaTilde)⁻¹ ≤ 17 := by
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < (17 : ℝ)⁻¹) ceEtaTilde_bounds.1
      rwa [inv_inv] at h
    have hmul := mul_le_mul hS hinv (inv_nonneg.2 (mul_pos ceL_pos ceEtaTilde_pos).le)
      (by norm_num)
    linarith
  have ht2 : 4 * ceL * (1 : ℝ) ^ 2 * ceEtaTilde / (ceRho * (2 : ℝ) * (2 : ℝ)) ≤ 13 / 100 := by
    rw [ceRho_eq, show 4 * ceL * (1 : ℝ) ^ 2 * ceEtaTilde / ((1 / 2 : ℝ) * (2 : ℝ) * (2 : ℝ)) =
      2 * (ceL * ceEtaTilde) by norm_num; ring]
    linarith [ceEtaTilde_bounds.2]
  have ht3 : 8000 * ceL ^ 2 * (2 : ℝ) * ceEtaL ^ 2 * (1 : ℝ) ^ 2 / ceRho ≤ 27 / 100 := by
    have hle : ceEtaL ^ 2 ≤ (ceDeltaF + ceC0) /
        ((100 : ℝ) * ceL * (2 : ℝ) * (1 : ℝ) ^ 2 * (1200 : ℝ) * ceRho) := by
      have h2 := pow_le_pow_left₀ ceEtaL_pos.le ((min_le_right _ _).trans (min_le_right _ _)) 2
      rwa [Real.sq_sqrt (by rw [ceRho_eq]; positivity [ceL_pos, ceSum_pos.le])] at h2
    have hmul := mul_le_mul_of_nonneg_left hle
      (by rw [ceRho_eq]; positivity [ceL_pos] :
        0 ≤ 8000 * ceL ^ 2 * (2 : ℝ) * (1 : ℝ) ^ 2 / ceRho)
    rw [ceRho_eq] at hmul ⊢
    rw [show 8000 * ceL ^ 2 * (2 : ℝ) * (1 : ℝ) ^ 2 / (1 / 2) *
        ((ceDeltaF + ceC0) / ((100 : ℝ) * ceL * (2 : ℝ) * (1 : ℝ) ^ 2 * (1200 : ℝ) * (1 / 2))) =
      (4 / 15) * (ceL * (ceDeltaF + ceC0)) by field_simp [ceL_pos.ne']; ring] at hmul
    rw [show 8000 * ceL ^ 2 * (2 : ℝ) * ceEtaL ^ 2 * (1 : ℝ) ^ 2 / (1 / 2) =
      8000 * ceL ^ 2 * (2 : ℝ) * (1 : ℝ) ^ 2 / (1 / 2) * ceEtaL ^ 2 by ring]
    linarith
  linarith

end StepsizesAndBounds

/-! ### 3. Iterate evolution, cylinder event, and expectation lower bound -/

section CounterexampleLowerBound

private lemma xRes_ceE0Row (v : EuclideanSpace ℝ (Fin 2)) :
    xRes ceE0Row v = v 1 • ceE1 := by
  rw [xRes_eq_one_sub_projMat, map_sub, LinearMap.sub_apply, one_toEuclideanLin, projMat_ceE0Row]
  ext i; fin_cases i <;> simp [ceE0, ceE1]

private lemma xRes_ceE1Row (v : EuclideanSpace ℝ (Fin 2)) :
    xRes ceE1Row v = v 0 • ceE0 := by
  rw [xRes_eq_one_sub_projMat, map_sub, LinearMap.sub_apply, one_toEuclideanLin, projMat_ceE1Row]
  ext i; fin_cases i <;> simp [ceE0, ceE1]

private def SecondCoordZero (st : RoundState 2 2) : Prop :=
  st.model 1 = 0 ∧ (∀ i : Fin 2, st.clientCtrl i 1 = 0) ∧ st.globCtrl 1 = 0

private lemma roundState_ext {d N : ℕ} {s₁ s₂ : RoundState d N}
    (hm : s₁.model = s₂.model) (hc : s₁.clientCtrl = s₂.clientCtrl)
    (hg : s₁.globCtrl = s₂.globCtrl) : s₁ = s₂ := by
  cases s₁; cases s₂; simp only [RoundState.mk.injEq]; exact ⟨hm, hc, hg⟩

private lemma ceG_coord_one_eq_zero {i : Fin 2} {y : EuclideanSpace ℝ (Fin 2)} (hy : y 1 = 0)
    (s : Bool) : ceG i y s 1 = 0 := by
  fin_cases i <;> cases s <;> simp [ceG, ceGradF, ceE0_apply_one, hy]

private lemma localProjIterates_ceE1Row_eq_zero {st : RoundState 2 2} (hst : SecondCoordZero st)
    (ξr : Fin 2 → Fin 2 → Bool) (i : Fin 2) (k : ℕ) :
    localProjIterates ceG ceEtaL ceE1Row st.model st.clientCtrl st.globCtrl ξr i k = 0 := by
  induction k with
  | zero => rw [localProjIterates_zero]; ext j; fin_cases j; simp [xProj_ceE1Row, hst.1]
  | succ k ih =>
    by_cases hk : k < 2
    · rw [localProjIterates_succ_of_lt _ _ _ _ _ _ _ _ hk, ih, map_zero, zero_add]
      have hyk1 : (xRes ceE1Row st.model) 1 = 0 := by simp [xRes_ceE1Row, ceE0_apply_one]
      have hg1 : xProj ceE1Row (ceG i (xRes ceE1Row st.model) (ξr i ⟨k, hk⟩)) = 0 := by
        ext j; fin_cases j; simp [xProj_ceE1Row, ceG_coord_one_eq_zero hyk1]
      have hc1 : xProj ceE1Row (st.clientCtrl i) = 0 := by
        ext j; fin_cases j; simp [xProj_ceE1Row, hst.2.1 i]
      have hc2 : xProj ceE1Row st.globCtrl = 0 := by
        ext j; fin_cases j; simp [xProj_ceE1Row, hst.2.2]
      rw [hg1, hc1, hc2]; simp
    · rw [localProjIterates_succ_of_not_lt _ _ _ _ _ _ _ _ hk, ih]

private lemma ssfStep_ceE1Row_eq_self {st : RoundState 2 2} (hst : SecondCoordZero st)
    (ξr : Fin 2 → Fin 2 → Bool) : ssfStep ceG ceEtaG ceEtaL ceE1Row st ξr = st := by
  have hx_proj : xProj ceE1Row st.model = 0 := by
    ext j; fin_cases j; simp [xProj_ceE1Row, hst.1]
  have hgrad1 : ∀ i (k : Fin 2),
      localGrad ceG ceEtaL ceE1Row st.model st.clientCtrl st.globCtrl ξr i k 1 = 0 := fun i k ↦ by
    rw [localGrad_def, localFullIterates_def, localProjIterates_ceE1Row_eq_zero hst]
    exact ceG_coord_one_eq_zero (by simp [xRes_ceE1Row, ceE0_apply_one]) _
  refine roundState_ext ?_ (funext fun i ↦ ?_) ?_
  · rw [ssfStep_model, nextX_def, nextXProj_def]
    simp only [hx_proj, localProjIterates_ceE1Row_eq_zero hst, sub_self, Finset.sum_const_zero,
      smul_zero, map_zero, zero_add, xRes_ceE1Row]
    ext j; fin_cases j <;> simp [ceE0_apply_zero, ceE0_apply_one, hst.1]
  · rw [ssfStep_clientCtrl, nextClientCtrl_def]
    simp only [map_sub, LinearMap.sub_apply, one_toEuclideanLin, projMat_ceE1Row]
    have hsum1 : (∑ k : Fin 2,
        localGrad ceG ceEtaL ceE1Row st.model st.clientCtrl st.globCtrl ξr i k) 1 = 0 := by
      rw [Fin.sum_univ_two]; simp [PiLp.add_apply, hgrad1]
    rw [hsum1, zero_smul, smul_zero, add_zero, hst.2.1 i, zero_smul, sub_zero]
  · rw [ssfStep_globCtrl, nextGlobCtrl_def]
    simp only [projMat_ceE1Row, xRes_ceE1Row]
    have hsum1 : (∑ i : Fin 2, ∑ k : Fin 2,
        localGrad ceG ceEtaL ceE1Row st.model st.clientCtrl st.globCtrl ξr i k) 1 = 0 := by
      simp only [Fin.sum_univ_two, PiLp.add_apply, hgrad1, add_zero]
    rw [hsum1, zero_smul, smul_zero, zero_add]
    ext j; fin_cases j <;> simp [ceE0_apply_zero, ceE0_apply_one, hst.2.2]

private lemma ssfIterates_secondCoordZero (t : ℕ) (ω : CeOmega) :
    SecondCoordZero (ssfIterates ceG ceEtaG ceEtaL ceS0 ceP ceXi t ω) := by
  induction t with
  | zero => rw [ssfIterates_zero]; exact ⟨by simp [ceS0, ceE0_apply_one], fun _ ↦ rfl, rfl⟩
  | succ t ih =>
    rw [ssfIterates_succ]; dsimp [ceP]; split_ifs
    · refine ⟨?_, fun i ↦ ?_, ?_⟩
      · simp [ssfStep_model, nextX_def, transpose_ceE0Row, xRes_ceE0Row, ceE0_apply_one, ih.1]
      · simp only [ssfStep_clientCtrl, nextClientCtrl_def, map_sub, LinearMap.sub_apply,
          one_toEuclideanLin, projMat_ceE0Row]
        simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, ceE0_apply_one, ih.2.1 i]
      · simp [ssfStep_globCtrl, nextGlobCtrl_def, projMat_ceE0Row, xRes_ceE0Row,
          ceE0_apply_one, ih.2.2]
    · rw [ssfStep_ceE1Row_eq_self ih]; exact ih

private lemma round0_model_coord0_ge (ω : CeOmega) (h0 : ω (0, none) = true) :
    (2 : ℝ) ^ (2483 : ℤ) / ceL ≤
      (ssfIterates ceG ceEtaG ceEtaL ceS0 ceP ceXi 1 ω).model 0 := by
  have hP0 : ceP 0 ω = ceE0Row := by simp [ceP, h0]
  rw [ssfIterates_succ, ssfIterates_zero, ssfStep_model, hP0,
    nextX_eq_sub_projMat two_pos two_pos ceG ceEtaG ceEtaL ceE0Row ceS0.model
      ceS0.clientCtrl ceS0_ctrl_avg (ceXi 0 ω), ceEffectiveStepSize]
  let s00 : ℝ := if ceXi 0 ω 0 0 then 1 else -1
  let s01 : ℝ := if ceXi 0 ω 0 1 then 1 else -1
  let s10 : ℝ := if ceXi 0 ω 1 0 then 1 else -1
  let s11 : ℝ := if ceXi 0 ω 1 1 then 1 else -1
  have hs00 : -1 ≤ s00 ∧ s00 ≤ 1 := by dsimp [s00]; split_ifs <;> norm_num
  have hs01 : s01 ≤ 1 := by dsimp [s01]; split_ifs <;> norm_num
  have hs10 : s10 ≤ 1 := by dsimp [s10]; split_ifs <;> norm_num
  have hs11 : s11 ≤ 1 := by dsimp [s11]; split_ifs <;> norm_num
  have hm0 : ceS0.model = (2 / ceL) • ceE0 := rfl
  have hc0 : ceS0.clientCtrl 0 = 0 := rfl
  have hgg : ceS0.globCtrl = 0 := rfl
  have he0_0 : ((2 / ceL) • ceE0) 0 = 2 / ceL := by simp [ceE0_apply_zero]
  have hx0_res : xRes ceE0Row ceS0.model = 0 := by simp [xRes_ceE0Row, hm0, ceE0_apply_one]
  have hg00 : localGrad ceG ceEtaL ceE0Row ceS0.model ceS0.clientCtrl ceS0.globCtrl
      (ceXi 0 ω) 0 0 = (2 + ceB + s00) • ceE0 := by
    rw [localGrad_def, Fin.val_zero, localFullIterates_zero, hm0]
    simp only [ceG, ceGradF, ↓reduceIte, s00, smul_smul]
    rw [show ceL * (2 / ceL) = 2 by field_simp [ceL_pos.ne'], ← add_smul, ← add_smul]
  have hy01 : localFullIterates ceG ceEtaL ceE0Row ceS0.model ceS0.clientCtrl
      ceS0.globCtrl (ceXi 0 ω) 0 1 = (2 / ceL - ceEtaL * (2 + ceB + s00)) • ceE0 := by
    rw [localFullIterates_def, localProjIterates_succ_of_lt _ _ _ _ _ _ _ _ zero_lt_two,
      localProjIterates_zero, hx0_res]
    simp only [add_zero]
    rw [hc0, hgg, show xProj ceE0Row (0 : EuclideanSpace ℝ (Fin 2)) = 0 by
        rw [xProj_ceE0Row]; ext j; fin_cases j; rfl,
      sub_zero, add_zero, map_sub, map_smul, transpose_toEuclideanLin_xProj, projMat_ceE0Row,
      hm0, he0_0]
    have hg_eq : ceG 0 ((2 / ceL) • ceE0) (ceXi 0 ω 0 ⟨0, zero_lt_two⟩) = (2 + ceB + s00) • ceE0 :=
      by simpa [localGrad_def, localFullIterates_zero, hm0] using hg00
    rw [hg_eq, transpose_toEuclideanLin_xProj, projMat_ceE0Row]
    simp only [PiLp.smul_apply, smul_eq_mul, ceE0_apply_zero, mul_one, smul_smul, sub_smul]
  have hg01 : localGrad ceG ceEtaL ceE0Row ceS0.model ceS0.clientCtrl ceS0.globCtrl
      (ceXi 0 ω) 0 1 = (2 - ceL * ceEtaL * (2 + ceB + s00) + ceB + s01) • ceE0 := by
    rw [localGrad_def, Fin.val_one, hy01]; simp only [ceG, ceGradF, ↓reduceIte, s01, smul_smul]
    rw [show ceL * (2 / ceL - ceEtaL * (2 + ceB + s00)) = 2 - ceL * ceEtaL * (2 + ceB + s00) by
      field_simp [ceL_pos.ne'], ← add_smul, ← add_smul]
  have hg10 : localGrad ceG ceEtaL ceE0Row ceS0.model ceS0.clientCtrl ceS0.globCtrl
      (ceXi 0 ω) 1 0 = (-ceB + s10) • ceE0 := by
    rw [localGrad_def, Fin.val_zero, localFullIterates_zero]; simp [ceG, ceGradF, s10, add_smul]
  have hg11 : localGrad ceG ceEtaL ceE0Row ceS0.model ceS0.clientCtrl ceS0.globCtrl
      (ceXi 0 ω) 1 1 = (-ceB + s11) • ceE0 := by
    rw [localGrad_def, Fin.val_one]; simp [ceG, ceGradF, s11, add_smul]
  have hsum_all : ∑ i : Fin 2, ∑ k : Fin 2,
      localGrad ceG ceEtaL ceE0Row ceS0.model ceS0.clientCtrl ceS0.globCtrl (ceXi 0 ω) i k =
      (4 - ceL * ceEtaL * (2 + ceB + s00) + s00 + s01 + s10 + s11) • ceE0 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hg00, hg01, hg10, hg11]
    simp only [← add_smul]; congr 1; ring
  rw [hsum_all, map_smul, projMat_ceE0Row]
  simp only [ceS0, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ceE0_apply_zero]
  rw [show 2 / ceL * 1 - ceEtaTilde * ((((2 : ℕ) : ℝ) * (2 : ℕ))⁻¹ *
      ((4 - ceL * ceEtaL * (2 + ceB + s00) + s00 + s01 + s10 + s11) * 1 * 1)) =
    2 / ceL + (ceEtaTilde / 4) *
      (ceL * ceEtaL * (2 + ceB + s00) - 4 - (s00 + s01 + s10 + s11)) by norm_num; ring]
  have hinner_ge : (2 : ℝ) ^ (2490 : ℤ) ≤
      ceL * ceEtaL * (2 + ceB + s00) - 4 - (s00 + s01 + s10 + s11) := by
    have hle1 : (400 : ℝ)⁻¹ * ceB ≤ ceL * ceEtaL * (2 + ceB + s00) :=
      (mul_le_mul_of_nonneg_left (by linarith [hs00.1]) (by norm_num)).trans
        (mul_le_mul_of_nonneg_right ceEtaL_bounds.1 (by linarith [ceB_pos, hs00.1]))
    have h2491 : (2 : ℝ) ^ (2491 : ℤ) ≤ (400 : ℝ)⁻¹ * ceB := by
      rw [show (2 : ℝ) ^ (2491 : ℤ) = (2 : ℝ) ^ (-9 : ℤ) * ceB by
        rw [ceB, ← zpow_add₀ two_ne_zero]; rfl]
      exact mul_le_mul_of_nonneg_right (by norm_num) ceB_pos.le
    have h2490_split : (2 : ℝ) ^ (2491 : ℤ) = 2 * (2 : ℝ) ^ (2490 : ℤ) := by
      rw [show (2491 : ℤ) = 1 + 2490 by decide, zpow_add₀ two_ne_zero]; norm_num
    have h2490_ge8 : (8 : ℝ) ≤ (2 : ℝ) ^ (2490 : ℤ) := by
      have h := zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (show (3 : ℤ) ≤ 2490 by decide)
      norm_num at h; exact h
    have hge_prod : 2 * (2 : ℝ) ^ (2490 : ℤ) ≤ ceL * ceEtaL * (2 + ceB + s00) :=
      h2490_split ▸ h2491.trans hle1
    have hsum_s : s00 + s01 + s10 + s11 ≤ 4 := by linarith [hs00.2, hs01, hs10, hs11]
    calc (2 : ℝ) ^ (2490 : ℤ)
        = 2 * (2 : ℝ) ^ (2490 : ℤ) - (2 : ℝ) ^ (2490 : ℤ) := by ring
      _ ≤ 2 * (2 : ℝ) ^ (2490 : ℤ) - 8 := sub_le_sub_left h2490_ge8 _
      _ ≤ ceL * ceEtaL * (2 + ceB + s00) - 4 - 4 := by
          rw [sub_sub, show (4 : ℝ) + 4 = 8 by norm_num]; exact sub_le_sub_right hge_prod 8
      _ ≤ ceL * ceEtaL * (2 + ceB + s00) - 4 - (s00 + s01 + s10 + s11) :=
          sub_le_sub_left hsum_s _
  have heta_ge : (2 : ℝ) ^ (-7 : ℤ) / ceL ≤ ceEtaTilde / 4 := by
    have hlow := (by norm_num : (2 : ℝ) ^ (-7 : ℤ) * 4 ≤ (17 : ℝ)⁻¹).trans ceEtaTilde_bounds.1
    rw [div_le_div_iff₀ ceL_pos (by norm_num)]; linarith
  have hprod_ge : (2 : ℝ) ^ (2483 : ℤ) / ceL ≤
      (ceEtaTilde / 4) * (ceL * ceEtaL * (2 + ceB + s00) - 4 - (s00 + s01 + s10 + s11)) := by
    rw [show (2 : ℝ) ^ (2483 : ℤ) / ceL = ((2 : ℝ) ^ (-7 : ℤ) / ceL) * (2 : ℝ) ^ (2490 : ℤ) by
      rw [div_mul_eq_mul_div, ← zpow_add₀ two_ne_zero]; rfl]
    exact mul_le_mul heta_ge hinner_ge (by positivity) (div_nonneg ceEtaTilde_pos.le (by norm_num))
  linarith [div_nonneg zero_le_two ceL_pos.le]

private def ceCyl (t : ℕ) : Set CeOmega :=
  {ω | ω (0, none) = true ∧ ∀ s ∈ Finset.Ico 1 t, ω (s, none) = false}

private lemma ceCyl_measurable (t : ℕ) : MeasurableSet (ceCyl t) := by
  rw [show ceCyl t = {ω : CeOmega | ω (0, none) = true} ∩
      ⋂ s ∈ Finset.Ico 1 t, {ω : CeOmega | ω (s, none) = false} from by ext ω; simp [ceCyl]]
  exact ((measurable_pi_apply (0, none)) (measurableSet_singleton true)).inter
    (Finset.measurableSet_biInter _ fun s _ ↦
      (measurable_pi_apply (s, none)) (measurableSet_singleton false))

private lemma ceCyl_measure_ge (t : ℕ) (ht1 : 1 ≤ t) (htT : t < 1200) :
    (2 : ℝ) ^ (-1200 : ℤ) ≤ ceProb.real (ceCyl t) := by
  have : IsProbabilityMeasure ceMu := ceMu_prob
  let I : Finset CeIdx :=
    (Finset.range t).image (fun s : ℕ ↦ (s, (none : Option (Fin 2 × Fin 2))))
  let B : CeIdx → Set Bool := fun p ↦ match p with
    | (0, none) => {true}
    | (_, none) => {false}
    | (_, some _) => Set.univ
  have hcyl_eq : ceCyl t = Set.pi (I : Set CeIdx) B := by
    ext ω
    simp only [ceCyl, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, I, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨h0, hs⟩ ⟨s, o⟩ ⟨s', hs', hEq⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
      subst s; subst o
      rcases eq_or_ne s' 0 with rfl | hne
      · simpa [B] using h0
      · simpa [B, hne] using hs s' (Finset.mem_Ico.2 ⟨Nat.one_le_iff_ne_zero.2 hne, hs'⟩)
    · intro h; refine ⟨by simpa [B] using h (0, none) ⟨0, ht1, rfl⟩, fun s hs ↦ ?_⟩
      have hne : s ≠ 0 := Nat.ne_of_gt (Finset.mem_Ico.1 hs).1
      simpa [B, hne] using h (s, none) ⟨s, (Finset.mem_Ico.1 hs).2, rfl⟩
  have hBm : ∀ p ∈ I, MeasurableSet (B p) := fun p _ ↦ by
    rcases p with ⟨s, o⟩; cases o with
    | none => cases s <;> exact measurableSet_singleton _
    | some _ => simp only [B]; exact MeasurableSet.univ
  have hinj : Function.Injective (fun s : ℕ ↦ (s, (none : Option (Fin 2 × Fin 2)))) :=
    fun _ _ h ↦ (Prod.mk.inj h).1
  have hreal : ceProb.real (ceCyl t) = ((2 : ℝ)⁻¹) ^ t := by
    rw [measureReal_def, hcyl_eq, ceProb, Measure.infinitePi_pi _ hBm, ENNReal.toReal_prod,
      Finset.prod_image (fun a _ b _ h ↦ hinj h)]
    have hterm : ∀ s ∈ Finset.range t, (ceMu (B (s, none))).toReal = (2 : ℝ)⁻¹ := fun s _ ↦ by
      rw [← measureReal_def]; cases s with
      | zero =>
        simp only [B, ceMu]
        rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl
          (by decide)]; norm_num
      | succ k =>
        simp only [B, ceMu]
        rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by decide)
          rfl]; norm_num
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
  rw [hreal, show (2 : ℝ) ^ (-1200 : ℤ) = ((2 : ℝ)⁻¹) ^ (1200 : ℕ) by
    rw [inv_pow, ← zpow_natCast, ← zpow_neg]; rfl]
  exact pow_le_pow_of_le_one (by positivity) (by norm_num) htT.le

private lemma ssfIterates_eq_one_on_ceCyl (t : ℕ) (ht : 1 ≤ t) (ω : CeOmega) (hω : ω ∈ ceCyl t) :
    ssfIterates ceG ceEtaG ceEtaL ceS0 ceP ceXi t ω =
      ssfIterates ceG ceEtaG ceEtaL ceS0 ceP ceXi 1 ω := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hωk : ω ∈ ceCyl k := ⟨hω.1, fun s hs ↦ hω.2 s (Finset.mem_Ico.2
      ⟨(Finset.mem_Ico.1 hs).1, (Finset.mem_Ico.1 hs).2.trans (Nat.lt_succ_self k)⟩)⟩
    have hPk : ceP k ω = ceE1Row := by
      simp [ceP, hω.2 k (Finset.mem_Ico.2 ⟨hk, Nat.lt_succ_self k⟩)]
    rw [ssfIterates_succ, hPk, ssfStep_ceE1Row_eq_self (ssfIterates_secondCoordZero k ω), ih hωk]

private abbrev CeRoundBits := Bool × (Fin 2 → Fin 2 → Bool)

private def cePrefix (t : ℕ) (ω : CeOmega) : Fin t → CeRoundBits :=
  fun s ↦ (ω (s.1, none), fun i k ↦ ω (s.1, some (i, k)))

private def ceStateFun : (t : ℕ) → (Fin t → CeRoundBits) → RoundState 2 2
  | 0, _ => ceS0
  | t + 1, p =>
    let st := ceStateFun t (fun s ↦ p s.castSucc)
    let Pmat := if (p (Fin.last t)).1 then ceE0Row else ceE1Row
    ssfStep ceG ceEtaG ceEtaL Pmat st (p (Fin.last t)).2

private lemma ssfIterates_eq_ceStateFun (t : ℕ) (ω : CeOmega) :
    ssfIterates ceG ceEtaG ceEtaL ceS0 ceP ceXi t ω = ceStateFun t (cePrefix t ω) := by
  induction t with
  | zero => rw [ssfIterates_zero]; rfl
  | succ t ih => rw [ssfIterates_succ, ih]; rfl

private lemma ce_round_grad_integrable (t : ℕ) :
    Integrable (fun ω ↦ ‖globalGrad ceGradF
      (ssfIterates ceG ceEtaG ceEtaL ceS0 ceP ceXi t ω).model‖ ^ 2) ceProb := by
  classical
  have : IsProbabilityMeasure ceProb := ceProb_isProb
  let φ : (Fin t → CeRoundBits) → ℝ := fun p ↦ ‖globalGrad ceGradF (ceStateFun t p).model‖ ^ 2
  have hfun : (fun ω ↦ φ (cePrefix t ω)) = fun ω ↦ ∑ p : Fin t → CeRoundBits,
      ({ω' : CeOmega | cePrefix t ω' = p}).indicator (fun _ ↦ φ p) ω := by
    ext ω; symm
    refine (Finset.sum_eq_single (cePrefix t ω) ?_ ?_).trans (by simp)
    · intro p _ hp; simp [Set.indicator_of_notMem, hp.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hpre : ∀ p : Fin t → CeRoundBits, MeasurableSet {ω : CeOmega | cePrefix t ω = p} := by
    intro p
    have hset : {ω : CeOmega | cePrefix t ω = p} =
        (⋂ s : Fin t, {ω : CeOmega | ω (s.1, none) = (p s).1}) ∩
        (⋂ s : Fin t, ⋂ i : Fin 2, ⋂ k : Fin 2,
          {ω : CeOmega | ω (s.1, some (i, k)) = (p s).2 i k}) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, cePrefix, funext_iff,
        Prod.ext_iff]
      constructor
      · intro h; exact ⟨fun s ↦ (h s).1, fun s i k ↦ (h s).2 i k⟩
      · rintro ⟨h1, h2⟩ s; exact ⟨h1 s, h2 s⟩
    rw [hset]
    exact (MeasurableSet.iInter fun (s : Fin t) ↦
      (measurable_pi_apply (s.1, none)) (measurableSet_singleton _)).inter
      (MeasurableSet.iInter fun (s : Fin t) ↦ MeasurableSet.iInter fun (i : Fin 2) ↦
        MeasurableSet.iInter fun (k : Fin 2) ↦
          (measurable_pi_apply (s.1, some (i, k))) (measurableSet_singleton _))
  have hm : Measurable (fun ω ↦ φ (cePrefix t ω)) := by
    rw [hfun]; exact Finset.measurable_sum Finset.univ fun p _ ↦ measurable_const.indicator (hpre p)
  rw [show (fun ω ↦ ‖globalGrad ceGradF
        (ssfIterates ceG ceEtaG ceEtaL ceS0 ceP ceXi t ω).model‖ ^ 2) =
      fun ω ↦ φ (cePrefix t ω) from funext fun ω ↦ by rw [ssfIterates_eq_ceStateFun]]
  refine (integrable_const (∑ p : Fin t → CeRoundBits, |φ p|)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun p _ ↦ abs_nonneg (φ p)) (Finset.mem_univ (cePrefix t ω))

private lemma ce_round_grad_integral_ge_one (t : ℕ) (ht : t < 1200) :
    1 ≤ ∫ ω, ‖globalGrad ceGradF
      (ssfIterates ceG ceEtaG ceEtaL ceS0 ceP ceXi t ω).model‖ ^ 2 ∂ceProb := by
  have : IsProbabilityMeasure ceProb := ceProb_isProb
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · simp only [ssfIterates_zero, ceS0_grad_norm_sq, integral_const, probReal_univ, one_smul]
    norm_num
  · let c : ℝ := (2 : ℝ) ^ (4964 : ℤ)
    have hpt : ∀ ω, (ceCyl t).indicator (fun _ ↦ c) ω ≤
        ‖globalGrad ceGradF (ssfIterates ceG ceEtaG ceEtaL ceS0 ceP ceXi t ω).model‖ ^ 2 := by
      intro ω; by_cases hω : ω ∈ ceCyl t
      · rw [Set.indicator_of_mem hω, ssfIterates_eq_one_on_ceCyl t ht1 ω hω, ceGlobalGrad_eq]
        have hnorm_sq : ((2 : ℝ) ^ (2483 : ℤ) / ceL) ^ 2 ≤
            ‖(ssfIterates ceG ceEtaG ceEtaL ceS0 ceP ceXi 1 ω).model‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          have h0_sq : ((2 : ℝ) ^ (2483 : ℤ) / ceL) ^ 2 ≤
              ‖(ssfIterates ceG ceEtaG ceEtaL ceS0 ceP ceXi 1 ω).model 0‖ ^ 2 := by
            rw [Real.norm_eq_abs, sq_abs]
            exact pow_le_pow_left₀ (by positivity [ceL_pos]) (round0_model_coord0_ge ω hω.1) 2
          linarith [sq_nonneg ‖(ssfIterates ceG ceEtaG ceEtaL ceS0 ceP ceXi 1 ω).model 1‖]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg ceL_pos.le zero_le_two), mul_pow]
        have hcalc : (ceL / 2) ^ 2 * ((2 : ℝ) ^ (2483 : ℤ) / ceL) ^ 2 = c := by
          dsimp [c]
          rw [div_pow, div_pow, div_mul_div_comm, mul_comm (ceL ^ 2),
            mul_div_mul_right _ _ (pow_ne_zero 2 ceL_pos.ne'),
            ← zpow_natCast (2 : ℝ) 2, ← zpow_natCast ((2 : ℝ) ^ (2483 : ℤ)) 2, ← zpow_mul,
            div_eq_mul_inv, ← zpow_neg, ← zpow_add₀ two_ne_zero]
          rfl
        nlinarith [mul_le_mul_of_nonneg_left hnorm_sq (sq_nonneg (ceL / 2))]
      · rw [Set.indicator_of_notMem hω]; exact sq_nonneg _
    have hmono := integral_mono ((integrable_const c).indicator (ceCyl_measurable t))
      (ce_round_grad_integrable t) hpt
    rw [integral_indicator (ceCyl_measurable t), setIntegral_const, smul_eq_mul] at hmono
    have hlow : (2 : ℝ) ^ (3764 : ℤ) ≤ ceProb.real (ceCyl t) * c := by
      rw [show (2 : ℝ) ^ (3764 : ℤ) = (2 : ℝ) ^ (-1200 : ℤ) * c by
        dsimp [c]; rw [← zpow_add₀ two_ne_zero]; rfl]
      exact mul_le_mul_of_nonneg_right (ceCyl_measure_ge t ht1 ht) (by dsimp [c]; positivity)
    have hbig : 1 < (2 : ℝ) ^ (3764 : ℤ) := by
      have h := zpow_lt_zpow_right₀ (one_lt_two : (1 : ℝ) < 2) (show (0 : ℤ) < 3764 by decide)
      simpa using h
    exact hbig.le.trans (hlow.trans hmono)

end CounterexampleLowerBound

/-! ### 4. Public non-vacuity and refutation theorems -/

/-- Joint non-vacuity witness showing that Assumptions A1--A3 (`HasClientLipschitzGrad`,
`IsStochasticGradOracle`, `IsRandomSubspaceProjector`), full per-round and cross-round
independence (`iIndepFun`), exact global infimum (`IsGLB`), `c^0 = (1 / N) ∑_i c_i^0`,
strict subspace compression `0 < r < d`, nonzero initial gradient, and exact oracle variance
`σ ^ 2` are jointly inhabited on the counterexample instance. -/
theorem standing_assumptions_inhabited :
    ∃ (d r N K T : ℕ) (Ω Ωs : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Ωs)
      (prob : Measure Ω) (_ : IsProbabilityMeasure prob)
      (μ : Fin N → Measure Ωs) (_ : ∀ i, IsProbabilityMeasure (μ i))
      (L σ FStar : ℝ)
      (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
      (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
      (P : ℕ → Ω → Matrix (Fin r) (Fin d) ℝ)
      (ξ : ℕ → Ω → Fin N → Fin K → Ωs)
      (s₀ : RoundState d N),
      0 < d ∧ 0 < r ∧ r < d ∧ 0 < N ∧ 0 < K ∧ 0 < T ∧ 0 < L ∧ 0 < σ ∧
        HasClientLipschitzGrad L F gradF ∧
        (∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i)) ∧
        IsGLB (Set.range (globalObjective F)) FStar ∧
        (∀ t, IsRandomSubspaceProjector r d (P t) prob) ∧
        (∀ t i k, Measurable (fun ω ↦ ξ t ω i k)) ∧
        (∀ t i k, prob.map (fun ω ↦ ξ t ω i k) = μ i) ∧
        (∀ t, iIndepFun (roundFamily (P t) (fun a b ω ↦ ξ t ω a b)) prob) ∧
        iIndepFun (fun p : ℕ × Option (Fin N × Fin K) ↦
          roundFamily (P p.1) (fun a b ω ↦ ξ p.1 ω a b) p.2) prob ∧
        s₀.globCtrl = (N : ℝ)⁻¹ • ∑ i : Fin N, s₀.clientCtrl i ∧
        globalGrad gradF s₀.model ≠ 0 ∧
        (∀ i x, ∫ s, ‖g i x s - gradF i x‖ ^ 2 ∂(μ i) = σ ^ 2) := by
  refine ⟨2, 1, 2, 2, 1200, CeOmega, Bool, inferInstance, inferInstance,
    ceProb, ceProb_isProb, (fun _ ↦ ceMu), (fun _ ↦ ceMu_prob), ceL, 1, 0,
    ceF, ceGradF, ceG, ceP, ceXi, ceS0,
    by decide, by decide, by decide, by decide, by decide, by decide, ceL_pos, one_pos,
    ceF_hasClientLipschitzGrad, ceG_oracle, ceGlobalObjective_isGLB,
    ceP_isRandomSubspaceProjector, ceXi_measurable, ceXi_map_eq, ceRoundIndep,
    ceJointIndep, ceS0_ctrl_avg, ?_, fun i x ↦ by rw [ceG_variance_eq, one_pow]⟩
  intro h0
  have hnorm : ‖globalGrad ceGradF ceS0.model‖ ^ 2 = 0 := by simp [h0]
  linarith [ceS0_grad_norm_sq]

/-- Literal disproof of Corollary 1 (`eq:corollary_harmonic_refined_main_bound`, `theory.tex:1306`)
under all standing assumptions (`ass:A1`--`ass:A3`), full joint independence, `IsGLB` global
minimum, `c^0 = (1 / N) ∑_i c_i^0`, and the exact harmonic stepsize definitions
(`eq:eta_l_refined_choice`, `eq:def_harmonic_tilde_eta_refined`, `eq:eta0_eta1_explicit_defs`). -/
theorem refute_cor_harmonic :
    ¬ (∀ (d r N K T : ℕ)
        (_ : 0 < d) (_ : 0 < r) (_ : r ≤ d) (_ : 0 < N) (_ : 0 < K) (hT : 0 < T)
        {Ω Ωs : Type} [MeasurableSpace Ω] [MeasurableSpace Ωs]
        (prob : Measure Ω) [IsProbabilityMeasure prob]
        (μ : Fin N → Measure Ωs) [∀ i, IsProbabilityMeasure (μ i)]
        (L σ FStar : ℝ) (_ : 0 < L) (_ : 0 < σ)
        (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
        (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
        (_ : HasClientLipschitzGrad L F gradF)
        (_ : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
        (_ : IsGLB (Set.range (globalObjective F)) FStar)
        (P : ℕ → Ω → Matrix (Fin r) (Fin d) ℝ)
        (_ : ∀ t, IsRandomSubspaceProjector r d (P t) prob)
        (ξ : ℕ → Ω → Fin N → Fin K → Ωs)
        (_ : ∀ t i k, Measurable (fun ω ↦ ξ t ω i k))
        (_ : ∀ t i k, prob.map (fun ω ↦ ξ t ω i k) = μ i)
        (_ : ∀ t, iIndepFun (roundFamily (P t) (fun a b ω ↦ ξ t ω a b)) prob)
        (_ : iIndepFun (fun p : ℕ × Option (Fin N × Fin K) ↦
          roundFamily (P p.1) (fun a b ω ↦ ξ p.1 ω a b) p.2) prob)
        (s₀ : RoundState d N)
        (_ : s₀.globCtrl = (N : ℝ)⁻¹ • ∑ i : Fin N, s₀.clientCtrl i),
        let ρ := subspaceRatio r d
        let ΔF := globalObjective F s₀.model - FStar
        let C₀ := (N : ℝ)⁻¹ * ∑ i : Fin N, ‖s₀.clientCtrl i - gradF i s₀.model‖ ^ 2
        let CStar : ℝ := 100
        let ηl := min ((2 * (K : ℝ) * L)⁻¹)
          (min (Real.sqrt (ρ / (864 * L ^ 2 * (K : ℝ) ^ 3)))
            (Real.sqrt ((ΔF + C₀) / (CStar * L * (K : ℝ) * σ ^ 2 * (T : ℝ) * ρ))))
        let η0 := min ((4 * L)⁻¹) (ρ / (2 * L))
        let η1 := Real.sqrt (2 * (N : ℝ) * (K : ℝ) * (ΔF + C₀) / (L * σ ^ 2 * (T : ℝ)))
        let ηTilde := (η0⁻¹ + η1⁻¹)⁻¹
        let ηg := ηTilde / (ηl * (K : ℝ))
        (Finset.range T).inf' (Finset.nonempty_range_iff.2 hT.ne')
          (fun t ↦ ∫ ω, ‖globalGrad gradF
            (ssfIterates g ηg ηl s₀ P ξ t ω).model‖ ^ 2 ∂prob) ≤
          112 * L / ρ ^ 2 * ((ΔF + C₀) / (T : ℝ)) +
            8 * Real.sqrt 2 / ρ * (σ / Real.sqrt ((N : ℝ) * (K : ℝ) * (T : ℝ))) *
              Real.sqrt (L * (ΔF + C₀))) := by
  intro hClaim
  have : IsProbabilityMeasure ceMu := ceMu_prob
  have : IsProbabilityMeasure ceProb := ceProb_isProb
  have hBound := hClaim 2 1 2 2 1200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ceProb (fun _ ↦ ceMu) ceL 1 0 ceL_pos one_pos ceF ceGradF ceG
    ceF_hasClientLipschitzGrad ceG_oracle ceGlobalObjective_isGLB
    ceP ceP_isRandomSubspaceProjector ceXi ceXi_measurable ceXi_map_eq
    ceRoundIndep ceJointIndep ceS0 ceS0_ctrl_avg
  dsimp only at hBound; simp only [Nat.cast_ofNat] at hBound
  rw [← ceRho_def, ← ceDeltaF_def, ← ceC0_def] at hBound
  rw [← ceEta0_def, ← ceEta1_def, ← ceEtaTilde_def, ← ceEtaL_def, ← ceEtaG_def] at hBound
  have hMin : 1 ≤ (Finset.range 1200).inf' (Finset.nonempty_range_iff.2 (by decide))
      (fun t ↦ ∫ ω, ‖globalGrad ceGradF
        (ssfIterates ceG ceEtaG ceEtaL ceS0 ceP ceXi t ω).model‖ ^ 2 ∂ceProb) :=
    Finset.le_inf' _ _ fun t ht ↦ ce_round_grad_integral_ge_one t (Finset.mem_range.1 ht)
  linarith [ce_rhs_cor_lt_one]

/-- Literal disproof of Theorem 1 (`thm:convergence`, `theory.tex:1020`) under all standing
assumptions (`ass:A1`--`ass:A3`), full joint independence, `IsGLB` global minimum,
`c^0 = (1 / N) ∑_i c_i^0`, positive constant stepsizes `0 < ηl, ηg`, and Theorem 1's
stepsize conditions (1)--(4). -/
theorem refute_thm_convergence :
    ¬ (∀ (d r N K T : ℕ)
        (_ : 0 < d) (_ : 0 < r) (_ : r ≤ d) (_ : 0 < N) (_ : 0 < K) (hT : 0 < T)
        {Ω Ωs : Type} [MeasurableSpace Ω] [MeasurableSpace Ωs]
        (prob : Measure Ω) [IsProbabilityMeasure prob]
        (μ : Fin N → Measure Ωs) [∀ i, IsProbabilityMeasure (μ i)]
        (L σ FStar : ℝ) (_ : 0 < L) (_ : 0 < σ)
        (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
        (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
        (_ : HasClientLipschitzGrad L F gradF)
        (_ : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
        (_ : IsGLB (Set.range (globalObjective F)) FStar)
        (P : ℕ → Ω → Matrix (Fin r) (Fin d) ℝ)
        (_ : ∀ t, IsRandomSubspaceProjector r d (P t) prob)
        (ξ : ℕ → Ω → Fin N → Fin K → Ωs)
        (_ : ∀ t i k, Measurable (fun ω ↦ ξ t ω i k))
        (_ : ∀ t i k, prob.map (fun ω ↦ ξ t ω i k) = μ i)
        (_ : ∀ t, iIndepFun (roundFamily (P t) (fun a b ω ↦ ξ t ω a b)) prob)
        (_ : iIndepFun (fun p : ℕ × Option (Fin N × Fin K) ↦
          roundFamily (P p.1) (fun a b ω ↦ ξ p.1 ω a b) p.2) prob)
        (s₀ : RoundState d N)
        (_ : s₀.globCtrl = (N : ℝ)⁻¹ • ∑ i : Fin N, s₀.clientCtrl i)
        (ηg ηl : ℝ) (_ : 0 < ηl) (_ : 0 < ηg),
        let ρ := subspaceRatio r d
        let ηTilde := effectiveStepSize ηg ηl K
        ηl ≤ (2 * (K : ℝ) * L)⁻¹ →
        ηTilde ≤ (4 * L)⁻¹ →
        72 * (K : ℝ) ^ 3 * L ^ 2 * ηl ^ 2 ≤ ρ / 8 →
        3456 * L ^ 4 * ηTilde ^ 2 * (K : ℝ) ^ 3 * ηl ^ 2 / ρ ^ 3 ≤ 1 →
        4 * L ^ 2 * ηTilde ^ 2 / ρ ^ 2 ≤ 1 →
        let ΔF := globalObjective F s₀.model - FStar
        let C₀ := (N : ℝ)⁻¹ * ∑ i : Fin N, ‖s₀.clientCtrl i - gradF i s₀.model‖ ^ 2
        (Finset.range T).inf' (Finset.nonempty_range_iff.2 hT.ne')
          (fun t ↦ ∫ ω, ‖globalGrad gradF
            (ssfIterates g ηg ηl s₀ P ξ t ω).model‖ ^ 2 ∂prob) ≤
          8 * (ΔF + C₀) / (ρ * ηTilde * (T : ℝ)) +
            4 * L * σ ^ 2 * ηTilde / (ρ * (N : ℝ) * (K : ℝ)) +
            8000 * L ^ 2 * (K : ℝ) * ηl ^ 2 * σ ^ 2 / ρ) := by
  intro hClaim
  have : IsProbabilityMeasure ceMu := ceMu_prob
  have : IsProbabilityMeasure ceProb := ceProb_isProb
  obtain ⟨h1a, h1b, h2, h3, h4⟩ := ce_conditions_hold
  rw [← ceEffectiveStepSize] at h1b h3 h4
  have hBound := hClaim 2 1 2 2 1200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ceProb (fun _ ↦ ceMu) ceL 1 0 ceL_pos one_pos ceF ceGradF ceG
    ceF_hasClientLipschitzGrad ceG_oracle ceGlobalObjective_isGLB
    ceP ceP_isRandomSubspaceProjector ceXi ceXi_measurable ceXi_map_eq
    ceRoundIndep ceJointIndep ceS0 ceS0_ctrl_avg
    ceEtaG ceEtaL ceEtaL_pos ceEtaG_pos
    (by simpa [Nat.cast_ofNat] using h1a) h1b
    (by simpa [Nat.cast_ofNat, ceRho] using h2)
    (by simpa [Nat.cast_ofNat, ceRho] using h3)
    (by simpa [ceRho] using h4)
  dsimp only at hBound; simp only [Nat.cast_ofNat] at hBound
  rw [ceEffectiveStepSize, ← ceRho_def, ← ceDeltaF_def, ← ceC0_def] at hBound
  have hMin : 1 ≤ (Finset.range 1200).inf' (Finset.nonempty_range_iff.2 (by decide))
      (fun t ↦ ∫ ω, ‖globalGrad ceGradF
        (ssfIterates ceG ceEtaG ceEtaL ceS0 ceP ceXi t ω).model‖ ^ 2 ∂ceProb) :=
    Finset.le_inf' _ _ fun t ht ↦ ce_round_grad_integral_ge_one t (Finset.mem_range.1 ht)
  linarith [ce_rhs_thm_lt_one]

private lemma ceBitsIndep :
    iIndepFun (fun (p : CeIdx) (ω : CeOmega) ↦ ω p) ceProb := by
  have : IsProbabilityMeasure ceMu := ceMu_prob
  exact iIndepFun_infinitePi (X := fun _ (b : Bool) ↦ b) fun _ ↦ measurable_id

private lemma ceRound0_mixed_term_neg :
    ∫ ω, ⟪(projMat (ceP 0 ω)).toEuclideanLin
        (avgLocalFullGrad ceGradF ceG ceEtaL (ceP 0 ω) ceS0.model ceS0.clientCtrl
          ceS0.globCtrl (ceXi 0 ω)),
      (projMat (ceP 0 ω)).toEuclideanLin
        (avgLocalNoise ceGradF ceG ceEtaL (ceP 0 ω) ceS0.model ceS0.clientCtrl
          ceS0.globCtrl (ceXi 0 ω))⟫ ∂ceProb =
      -(ceL * ceEtaL / 32) := by
  have : IsProbabilityMeasure ceMu := ceMu_prob
  have : IsProbabilityMeasure ceProb := ceProb_isProb
  let B0 : CeOmega → ℝ := fun ω ↦ if ω (0, none) then 1 else 0
  let S : Fin 2 × Fin 2 → CeOmega → ℝ := fun p ω ↦
    if ω (0, some p) then (1 : ℝ) else -1
  have hB0_m : Measurable B0 :=
    (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
      (measurable_pi_apply (0, none))
  have hS_m : ∀ p : Fin 2 × Fin 2, Measurable (S p) := fun p ↦
    (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
      (measurable_pi_apply (0, some p))
  have hB0_int : Integrable B0 ceProb :=
    (integrable_const (1 : ℝ)).mono' hB0_m.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        dsimp [B0]; split_ifs <;> norm_num)
  have hS_int : ∀ p, Integrable (S p) ceProb := fun p ↦
    (integrable_const (1 : ℝ)).mono' (hS_m p).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        dsimp [S]; split_ifs <;> norm_num)
  have hBS_int : ∀ p, Integrable (fun ω ↦ B0 ω * S p ω) ceProb := fun p ↦
    (integrable_const (1 : ℝ)).mono' (hB0_m.mul (hS_m p)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        dsimp [B0, S]; cases ω (0, none) <;> cases ω (0, some p) <;> norm_num)
  have hBSS_int : ∀ p, Integrable (fun ω ↦ B0 ω * S (0, 0) ω * S p ω) ceProb := fun p ↦
    (integrable_const (1 : ℝ)).mono'
      ((hB0_m.mul (hS_m (0, 0))).mul (hS_m p)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        dsimp [B0, S]
        cases ω (0, none) <;> cases ω (0, some (0, 0)) <;> cases ω (0, some p) <;> norm_num)
  have hB0_exp : ∫ ω, B0 ω ∂ceProb = 1 / 2 := by
    let φ : Bool → ℝ := fun b ↦ if b then 1 else 0
    rw [show B0 = fun ω ↦ φ (ω (0, none)) from rfl,
      ← integral_map (measurable_pi_apply (0, none)).aemeasurable
        (measurable_of_countable φ).aestronglyMeasurable,
      ceProb, Measure.infinitePi_map_eval (fun _ : CeIdx ↦ ceMu) (0, none),
      ceMu, integral_bernoulliMeasure]
    dsimp [φ]; norm_num
  have hS_exp : ∀ p, ∫ ω, S p ω ∂ceProb = 0 := fun p ↦ by
    let φ : Bool → ℝ := fun b ↦ if b then 1 else -1
    rw [show S p = fun ω ↦ φ (ω (0, some p)) from rfl,
      ← integral_map (measurable_pi_apply (0, some p)).aemeasurable
        (measurable_of_countable φ).aestronglyMeasurable,
      ceProb, Measure.infinitePi_map_eval (fun _ : CeIdx ↦ ceMu) (0, some p),
      ceMu, integral_bernoulliMeasure]
    dsimp [φ]; norm_num
  have hBS_exp : ∀ p, ∫ ω, B0 ω * S p ω ∂ceProb = 0 := fun p ↦ by
    have hind0 : IndepFun (fun ω ↦ ω (0, none)) (fun ω ↦ ω (0, some p)) ceProb :=
      ceBitsIndep.indepFun (by simp)
    have hind : IndepFun B0 (S p) ceProb :=
      hind0.comp (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else 0))
        (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else -1))
    rw [IndepFun.integral_fun_mul_eq_mul_integral hind hB0_m.aestronglyMeasurable
      (hS_m p).aestronglyMeasurable, hS_exp p, mul_zero]
  have hBSS_exp : ∀ p : Fin 2 × Fin 2, p ≠ (0, 0) →
      ∫ ω, B0 ω * S (0, 0) ω * S p ω ∂ceProb = 0 := fun p hp ↦ by
    let Z : CeIdx → CeOmega → Bool := fun idx ω ↦ ω idx
    have hZm : ∀ idx, Measurable (Z idx) := fun idx ↦ measurable_pi_apply idx
    let T₁ : Set CeIdx := {(0, none), (0, some (0, 0))}
    let T₂ : Set CeIdx := {(0, some p)}
    have hdisj : Disjoint T₁ T₂ := by
      rw [Set.disjoint_singleton_right]
      rintro (h | h)
      · cases h
      · exact hp (Option.some.inj (Prod.mk.inj h).2)
    have hB0_b : Measurable[TauCeti.Probability.blockSigma Z T₁] B0 := by
      have hm : Measurable[TauCeti.Probability.blockSigma Z T₁] (Z (0, none)) :=
        TauCeti.Probability.measurable_blockSigma_of_mem (by simp [T₁])
      exact (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp hm
    have hS00_b : Measurable[TauCeti.Probability.blockSigma Z T₁] (S (0, 0)) := by
      have hm : Measurable[TauCeti.Probability.blockSigma Z T₁] (Z (0, some (0, 0))) :=
        TauCeti.Probability.measurable_blockSigma_of_mem (by simp [T₁])
      exact (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp hm
    have hSp_b : Measurable[TauCeti.Probability.blockSigma Z T₂] (S p) := by
      have hm : Measurable[TauCeti.Probability.blockSigma Z T₂] (Z (0, some p)) :=
        TauCeti.Probability.measurable_blockSigma_of_mem (by simp [T₂])
      exact (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp hm
    have hind : IndepFun (fun ω ↦ B0 ω * S (0, 0) ω) (S p) ceProb :=
      TauCeti.Probability.indepFun_of_measurable_blockSigma
        (ceBitsIndep.precomp Subtype.val_injective) (fun o _ ↦ hZm o) hdisj
        (hB0_b.mul hS00_b) hSp_b
    rw [IndepFun.integral_fun_mul_eq_mul_integral hind
      (hB0_m.mul (hS_m (0, 0))).aestronglyMeasurable (hS_m p).aestronglyMeasurable,
      hS_exp p, mul_zero]
  let c₀ : ℝ := (4 - ceL * ceEtaL * (2 + ceB)) / 16
  let c₁ : ℝ := -(ceL * ceEtaL / 16)
  have hm_eq : ∀ ω, ⟪(projMat (ceP 0 ω)).toEuclideanLin
        (avgLocalFullGrad ceGradF ceG ceEtaL (ceP 0 ω) ceS0.model ceS0.clientCtrl
          ceS0.globCtrl (ceXi 0 ω)),
      (projMat (ceP 0 ω)).toEuclideanLin
        (avgLocalNoise ceGradF ceG ceEtaL (ceP 0 ω) ceS0.model ceS0.clientCtrl
          ceS0.globCtrl (ceXi 0 ω))⟫ =
      c₀ * (B0 ω * S (0, 0) ω + B0 ω * S (0, 1) ω + B0 ω * S (1, 0) ω +
        B0 ω * S (1, 1) ω) +
        c₁ * (B0 ω + B0 ω * S (0, 0) ω * S (0, 1) ω +
          B0 ω * S (0, 0) ω * S (1, 0) ω + B0 ω * S (0, 0) ω * S (1, 1) ω) := by
    intro ω
    rcases hP0 : ω (0, none) with _ | _
    · have hP : ceP 0 ω = ceE1Row := by simp [ceP, hP0]
      have hB0 : B0 ω = 0 := by simp [B0, hP0]
      have hst : SecondCoordZero ceS0 := ⟨by simp [ceS0, ceE0_apply_one], fun _ ↦ rfl, rfl⟩
      have hxRes : xRes ceE1Row ceS0.model = (2 / ceL) • ceE0 := by
        simp [xRes_ceE1Row, ceS0, ceE0_apply_zero]
      have hfull : ∀ i (k : Fin 2), localFullIterates ceG ceEtaL ceE1Row ceS0.model
          ceS0.clientCtrl ceS0.globCtrl (ceXi 0 ω) i k.1 = (2 / ceL) • ceE0 := fun i k ↦ by
        rw [localFullIterates_def, localProjIterates_ceE1Row_eq_zero hst, map_zero, zero_add,
          hxRes]
      have hgrad_sum : avgLocalFullGrad ceGradF ceG ceEtaL ceE1Row ceS0.model ceS0.clientCtrl
          ceS0.globCtrl (ceXi 0 ω) = ceE0 := by
        rw [avgLocalFullGrad_def]; simp_rw [hfull]
        have h0 : ceGradF 0 ((2 / ceL) • ceE0) = (2 + ceB) • ceE0 := by
          simp only [ceGradF, ↓reduceIte, smul_smul]
          rw [show ceL * (2 / ceL) = 2 by field_simp [ceL_pos.ne'], add_smul]
        have h1 : ceGradF 1 ((2 / ceL) • ceE0) = (-ceB) • ceE0 := by
          simp [ceGradF]
        rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, h0, h1]
        module
      rw [hP, hgrad_sum, projMat_ceE1Row, ceE0_apply_one, zero_smul, inner_zero_left, hB0]
      simp
    · have hP : ceP 0 ω = ceE0Row := by simp [ceP, hP0]
      have hB0 : B0 ω = 1 := by simp [B0, hP0]
      have hm0 : ceS0.model = (2 / ceL) • ceE0 := rfl
      have hx0_res : xRes ceE0Row ceS0.model = 0 := by
        simp [xRes_ceE0Row, hm0, ceE0_apply_one]
      have hS00 : S (0, 0) ω = if ceXi 0 ω 0 0 then 1 else -1 := rfl
      have hS01 : S (0, 1) ω = if ceXi 0 ω 0 1 then 1 else -1 := rfl
      have hS10 : S (1, 0) ω = if ceXi 0 ω 1 0 then 1 else -1 := rfl
      have hS11 : S (1, 1) ω = if ceXi 0 ω 1 1 then 1 else -1 := rfl
      have hg00 : localGrad ceG ceEtaL ceE0Row ceS0.model ceS0.clientCtrl ceS0.globCtrl
          (ceXi 0 ω) 0 0 = (2 + ceB + S (0, 0) ω) • ceE0 := by
        rw [localGrad_def, Fin.val_zero, localFullIterates_zero, hm0]
        simp only [ceG, ceGradF, ↓reduceIte, hS00, smul_smul]
        rw [show ceL * (2 / ceL) = 2 by field_simp [ceL_pos.ne'], ← add_smul, ← add_smul]
      have hy01 : localFullIterates ceG ceEtaL ceE0Row ceS0.model ceS0.clientCtrl
          ceS0.globCtrl (ceXi 0 ω) 0 1 =
          (2 / ceL - ceEtaL * (2 + ceB + S (0, 0) ω)) • ceE0 := by
        rw [localFullIterates_def, localProjIterates_succ_of_lt _ _ _ _ _ _ _ _ zero_lt_two,
          localProjIterates_zero, hx0_res, add_zero]
        have hzero : xProj ceE0Row (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
          rw [xProj_ceE0Row]; ext j; fin_cases j; rfl
        have hg_eq : ceG 0 ((2 / ceL) • ceE0) (ceXi 0 ω 0 ⟨0, zero_lt_two⟩) =
            (2 + ceB + S (0, 0) ω) • ceE0 := by
          simpa [localGrad_def, localFullIterates_zero, hm0] using hg00
        rw [show ceS0.clientCtrl 0 = 0 from rfl, show ceS0.globCtrl = 0 from rfl, hzero,
          sub_zero, add_zero, add_zero, map_sub, map_smul, transpose_toEuclideanLin_xProj,
          projMat_ceE0Row, hm0, show ((2 / ceL) • ceE0) 0 = 2 / ceL by simp [ceE0_apply_zero],
          hg_eq, transpose_toEuclideanLin_xProj, projMat_ceE0Row]
        simp only [PiLp.smul_apply, smul_eq_mul, ceE0_apply_zero, mul_one, smul_smul, sub_smul]
      have hGF00 : ceGradF 0 (localFullIterates ceG ceEtaL ceE0Row ceS0.model ceS0.clientCtrl
          ceS0.globCtrl (ceXi 0 ω) 0 0) = (2 + ceB) • ceE0 := by
        rw [localFullIterates_zero, hm0]; simp only [ceGradF, ↓reduceIte, smul_smul]
        rw [show ceL * (2 / ceL) = 2 by field_simp [ceL_pos.ne'], ← add_smul]
      have hGF01 : ceGradF 0 (localFullIterates ceG ceEtaL ceE0Row ceS0.model ceS0.clientCtrl
          ceS0.globCtrl (ceXi 0 ω) 0 1) =
          (2 - ceL * ceEtaL * (2 + ceB + S (0, 0) ω) + ceB) • ceE0 := by
        rw [hy01]; simp only [ceGradF, ↓reduceIte, smul_smul]
        rw [show ceL * (2 / ceL - ceEtaL * (2 + ceB + S (0, 0) ω)) =
          2 - ceL * ceEtaL * (2 + ceB + S (0, 0) ω) by field_simp [ceL_pos.ne'], ← add_smul]
      have hGF1 : ∀ k : Fin 2, ceGradF 1 (localFullIterates ceG ceEtaL ceE0Row ceS0.model
          ceS0.clientCtrl ceS0.globCtrl (ceXi 0 ω) 1 k.1) = (-ceB) • ceE0 := fun _ ↦ by
        simp [ceGradF]
      have havgG : avgLocalFullGrad ceGradF ceG ceEtaL ceE0Row ceS0.model ceS0.clientCtrl
          ceS0.globCtrl (ceXi 0 ω) =
          ((4 - ceL * ceEtaL * (2 + ceB) - ceL * ceEtaL * S (0, 0) ω) / 4) • ceE0 := by
        rw [avgLocalFullGrad_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Fin.val_zero, Fin.val_one]
        have hGF1_0 := hGF1 0
        have hGF1_1 := hGF1 1
        simp only [Fin.val_zero, Fin.val_one] at hGF1_0 hGF1_1
        rw [hGF00, hGF01, hGF1_0, hGF1_1]
        simp only [← add_smul, smul_smul]; congr 1; norm_num; ring
      have hn : ∀ i k : Fin 2, localNoise ceGradF ceG ceEtaL ceE0Row ceS0.model ceS0.clientCtrl
          ceS0.globCtrl (ceXi 0 ω) i k = S (i, k) ω • ceE0 := fun i k ↦ by
        rw [localNoise_def, localGrad_def]; dsimp [ceG, S]; abel
      have havgN : avgLocalNoise ceGradF ceG ceEtaL ceE0Row ceS0.model ceS0.clientCtrl
          ceS0.globCtrl (ceXi 0 ω) =
          ((S (0, 0) ω + S (0, 1) ω + S (1, 0) ω + S (1, 1) ω) / 4) • ceE0 := by
        rw [avgLocalNoise_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
          hn 0 0, hn 0 1, hn 1 0, hn 1 1]
        simp only [← add_smul, smul_smul]; congr 1; norm_num; ring
      have hpE0 : (projMat ceE0Row).toEuclideanLin ceE0 = ceE0 := by
        rw [projMat_ceE0Row, ceE0_apply_zero, one_smul]
      rw [hP, havgG, havgN, map_smul, map_smul, hpE0, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, ceE0_norm, one_pow, mul_one, hB0]
      have hS00_sq : S (0, 0) ω * S (0, 0) ω = 1 := by
        dsimp [S]; cases ω (0, some (0, 0)) <;> norm_num
      calc ((4 - ceL * ceEtaL * (2 + ceB) - ceL * ceEtaL * S (0, 0) ω) / 4) *
            ((S (0, 0) ω + S (0, 1) ω + S (1, 0) ω + S (1, 1) ω) / 4)
          = c₀ * (1 * S (0, 0) ω + 1 * S (0, 1) ω + 1 * S (1, 0) ω + 1 * S (1, 1) ω) +
              c₁ * (S (0, 0) ω * S (0, 0) ω + 1 * S (0, 0) ω * S (0, 1) ω +
                1 * S (0, 0) ω * S (1, 0) ω + 1 * S (0, 0) ω * S (1, 1) ω) := by
            dsimp [c₀, c₁]; ring
        _ = _ := by rw [hS00_sq]
  simp_rw [hm_eq]
  have hL00 := hBS_int (0, 0)
  have hL01 := hBS_int (0, 1)
  have hL10 := hBS_int (1, 0)
  have hL11 := hBS_int (1, 1)
  have hR01 := hBSS_int (0, 1)
  have hR10 := hBSS_int (1, 0)
  have hR11 := hBSS_int (1, 1)
  have hLsum : ∫ ω, (B0 ω * S (0, 0) ω + B0 ω * S (0, 1) ω +
      B0 ω * S (1, 0) ω + B0 ω * S (1, 1) ω) ∂ceProb = 0 := by
    have h0123 := integral_add ((hL00.add hL01).add hL10) hL11
    have h012 := integral_add (hL00.add hL01) hL10
    have h01 := integral_add hL00 hL01
    dsimp only [Pi.add_apply] at h0123 h012 h01
    rw [h0123, h012, h01, hBS_exp (0, 0), hBS_exp (0, 1), hBS_exp (1, 0), hBS_exp (1, 1)]
    ring
  have hRsum : ∫ ω, (B0 ω + B0 ω * S (0, 0) ω * S (0, 1) ω +
      B0 ω * S (0, 0) ω * S (1, 0) ω + B0 ω * S (0, 0) ω * S (1, 1) ω) ∂ceProb = 1 / 2 := by
    have h0123 := integral_add ((hB0_int.add hR01).add hR10) hR11
    have h012 := integral_add (hB0_int.add hR01) hR10
    have h01 := integral_add hB0_int hR01
    dsimp only [Pi.add_apply] at h0123 h012 h01
    rw [h0123, h012, h01, hB0_exp, hBSS_exp (0, 1) (by decide), hBSS_exp (1, 0) (by decide),
      hBSS_exp (1, 1) (by decide)]
    ring
  have hI1 : Integrable (fun ω ↦ c₀ * (B0 ω * S (0, 0) ω + B0 ω * S (0, 1) ω +
      B0 ω * S (1, 0) ω + B0 ω * S (1, 1) ω)) ceProb :=
    (((hL00.add hL01).add hL10).add hL11).const_mul c₀
  have hI2 : Integrable (fun ω ↦ c₁ * (B0 ω + B0 ω * S (0, 0) ω * S (0, 1) ω +
      B0 ω * S (0, 0) ω * S (1, 0) ω + B0 ω * S (0, 0) ω * S (1, 1) ω)) ceProb :=
    (((hB0_int.add hR01).add hR10).add hR11).const_mul c₁
  have hsplit := integral_add hI1 hI2
  rw [hsplit, integral_const_mul, integral_const_mul, hLsum, hRsum]
  dsimp [c₁]; ring

/-- Literal disproof of the vanishing mixed-term claim `E[⟪𝒫_t ḡ_t, 𝒫_t ξ̄_t⟫] = 0` in the
proof of Lemma 3 (`theory.tex:529-542`), even under all standing assumptions (`ass:A1`--`ass:A3`),
global minimum existence (`IsGLB`), `c^t = (1 / N) ∑_i c_i^t`, `ηl ≤ (2 K L)⁻¹`, and
`4 L η̃ ≤ 1`. -/
theorem refute_lemma3_mixed_term_zero :
    ¬ (∀ (d r N K : ℕ)
        (_ : 0 < d) (_ : 0 < r) (_ : r ≤ d) (_ : 0 < N) (_ : 0 < K)
        {Ω Ωs : Type} [MeasurableSpace Ω] [MeasurableSpace Ωs]
        (prob : Measure Ω) [IsProbabilityMeasure prob]
        (μ : Fin N → Measure Ωs) [∀ i, IsProbabilityMeasure (μ i)]
        (L σ FStar : ℝ) (_ : 0 < L) (_ : 0 < σ)
        (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
        (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
        (_ : HasClientLipschitzGrad L F gradF)
        (_ : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
        (_ : IsGLB (Set.range (globalObjective F)) FStar)
        (P : Ω → Matrix (Fin r) (Fin d) ℝ)
        (_ : IsRandomSubspaceProjector r d P prob)
        (ηg ηl : ℝ) (_ : 0 < ηl) (_ : 0 < ηg)
        (_ : ηl ≤ (2 * (K : ℝ) * L)⁻¹)
        (_ : 4 * L * effectiveStepSize ηg ηl K ≤ 1)
        (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
        (cGlob : EuclideanSpace ℝ (Fin d))
        (_ : cGlob = (N : ℝ)⁻¹ • ∑ i : Fin N, cClient i)
        (ξ : Fin N → Fin K → Ω → Ωs)
        (_ : ∀ i k, Measurable (ξ i k))
        (_ : ∀ i k, prob.map (ξ i k) = μ i)
        (_ : iIndepFun (roundFamily P ξ) prob),
        ∫ ω, ⟪(projMat (P ω)).toEuclideanLin
            (avgLocalFullGrad gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω)),
          (projMat (P ω)).toEuclideanLin
            (avgLocalNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω))⟫ ∂prob = 0) := by
  intro hClaim
  have : IsProbabilityMeasure ceMu := ceMu_prob
  have : IsProbabilityMeasure ceProb := ceProb_isProb
  obtain ⟨h1a, h1b, _, _, _⟩ := ce_conditions_hold
  rw [← ceEffectiveStepSize] at h1b
  have hηt : 4 * ceL * effectiveStepSize ceEtaG ceEtaL 2 ≤ 1 := by
    have h4L : 0 ≤ 4 * ceL := by positivity [ceL_pos]
    calc 4 * ceL * effectiveStepSize ceEtaG ceEtaL 2 ≤ 4 * ceL * (4 * ceL)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity [ceL_pos])
  have hZero := hClaim 2 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ceProb (fun _ ↦ ceMu) ceL 1 0 ceL_pos one_pos ceF ceGradF ceG
    ceF_hasClientLipschitzGrad ceG_oracle ceGlobalObjective_isGLB
    (ceP 0) (ceP_isRandomSubspaceProjector 0) ceEtaG ceEtaL ceEtaL_pos ceEtaG_pos
    (by simpa [Nat.cast_ofNat] using h1a) hηt
    ceS0.model ceS0.clientCtrl ceS0.globCtrl ceS0_ctrl_avg
    (fun i k ω ↦ ceXi 0 ω i k) (ceXi_measurable 0) (ceXi_map_eq 0) (ceRoundIndep 0)
  rw [ceRound0_mixed_term_neg] at hZero
  have hneg : -(ceL * ceEtaL / 32) < 0 := neg_lt_zero.2 (by positivity [ceL_pos, ceEtaL_pos])
  linarith

end Papers.arxiv_2604_25467

end
