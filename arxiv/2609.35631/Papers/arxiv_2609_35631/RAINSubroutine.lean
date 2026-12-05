module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sucheol Lee, Donghwan Kim, "Accelerated
   Algorithms for Stochastic Monotone Inclusions with Fixed Queries", arXiv:2609.35631,
   https://arxiv.org/abs/2609.35631. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35631.RRSEGCore

import PaperLib.Optimization.MonotoneOperator.ThreeOperatorSplitting

/-!
# RAIN Subroutine: Tikhonov Reduction, Multi-Stage Regularization, and Inner SEG

Constructive first-principles building blocks under standard Lean axioms for the Recursive
Anchored Inexact Extragradient (RAIN) method from *Accelerated Algorithms for Stochastic
Monotone Inclusions with Fixed Queries* (`arXiv:2609.35631`, Appendix A.1):

1. **Outer Tikhonov regularization reduction**: `rain_regularization_norm_le` and
   `rain_regularization_norm_le_two` for $G(z) = F(z) + \lambda (z - z_0)$.
2. **Multi-stage recursive doubling regularization**: `rainLambda`, `rainAccum`, `rainStageOp`,
   `rainStageRoot`, distance transport (`norm_rainStageRoot_succ_sub_le`), telescoping bound
   (`norm_G_rainStage_le`), and Cauchy–Schwarz second-moment bounds
   (`integral_norm_G_sq_le_of_stage_errors`, `integral_norm_G_sq_le_of_stage_errors_sixteen`).
3. **Inner stochastic extragradient (SEG) subroutine**: `segIter`, `IsRAINSampleSeq`,
   `rainInterleave`, filtration measurability (`stronglyMeasurable_segIter`), and $K$-step
   $L^2$ contraction (`integral_segIter_sub_root_sq_le`).

## Main declarations

- `Papers.arxiv_2609_35631.rain_regularization_norm_le`,
  `Papers.arxiv_2609_35631.rain_regularization_norm_le_two`
- `Papers.arxiv_2609_35631.rainLambda`, `Papers.arxiv_2609_35631.rainAccum`,
  `Papers.arxiv_2609_35631.rainStageOp`, `Papers.arxiv_2609_35631.rainStageRoot`,
  `Papers.arxiv_2609_35631.norm_rainStageRoot_succ_sub_le`,
  `Papers.arxiv_2609_35631.norm_G_rainStage_le`,
  `Papers.arxiv_2609_35631.integral_norm_G_sq_le_of_stage_errors`,
  `Papers.arxiv_2609_35631.integral_norm_G_sq_le_of_stage_errors_sixteen`
- `Papers.arxiv_2609_35631.segIter`, `Papers.arxiv_2609_35631.IsRAINSampleSeq`,
  `Papers.arxiv_2609_35631.stronglyMeasurable_segIter`,
  `Papers.arxiv_2609_35631.integral_segIter_sub_root_sq_le`

## Source correspondence

Supports `appendices/rain.tex` (Appendix A.1,
`\label{prop:rain-squared-residual}`), which is assembled in `Papers.arxiv_2609_35631.RAIN`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace MeasureTheory NNReal ProbabilityTheory

namespace Papers.arxiv_2609_35631

/-! ### 1. Outer Tikhonov Regularization Reduction -/

section OuterRegularization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Outer Tikhonov regularization bound (Chen–Luo): for monotone $F$ with $F(z_\star) = 0$,
$\|z_0 - z_\star\| \le D$, and $\lambda \ge 0$, we have
$\|F(z)\| \le \|F(z) + \lambda(z - z_0)\| + \lambda D$. -/
theorem rain_regularization_norm_le {F : H → H} (hF : IsMonotoneOperator F) {z₀ zStar : H}
    (hzStar : F zStar = 0) {D lam : ℝ} (hD : ‖z₀ - zStar‖ ≤ D) (hlam : 0 ≤ lam) (z : H) :
    ‖F z‖ ≤ ‖regOp F lam z₀ z‖ + lam * D := by
  have hmono : 0 ≤ ⟪F z, z - zStar⟫_ℝ := by
    simpa [hzStar, sub_zero, real_inner_comm] using hF z zStar
  have hG : regOp F lam z₀ z = F z + lam • (z - z₀) := rfl
  have hid : ‖F z‖ ^ 2 =
      ⟪F z, regOp F lam z₀ z⟫_ℝ - lam * ⟪F z, z - zStar⟫_ℝ + lam * ⟪F z, z₀ - zStar⟫_ℝ := by
    rw [hG, inner_add_right, real_inner_smul_right,
      show z - z₀ = (z - zStar) - (z₀ - zStar) by abel, inner_sub_right]
    rw [real_inner_self_eq_norm_sq]
    ring
  have hinner_G : ⟪F z, regOp F lam z₀ z⟫_ℝ ≤ ‖F z‖ * ‖regOp F lam z₀ z‖ :=
    real_inner_le_norm _ _
  have hinner_z0 : ⟪F z, z₀ - zStar⟫_ℝ ≤ ‖F z‖ * D :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hD (norm_nonneg _))
  have hsq : ‖F z‖ ^ 2 ≤ ‖F z‖ * (‖regOp F lam z₀ z‖ + lam * D) := by
    have h1 := mul_nonneg hlam hmono
    have h2 := mul_le_mul_of_nonneg_left hinner_z0 hlam
    linarith [hid, hinner_G, h1, h2]
  rcases eq_or_lt_of_le (norm_nonneg (F z)) with h0 | hpos
  · have hD0 : 0 ≤ D := (norm_nonneg _).trans hD
    rw [← h0]; positivity
  · exact le_of_mul_le_mul_left (by nlinarith) hpos

/-- Outer Tikhonov regularization variant with factor $2$:
$\|F(z)\| \le 2 \|F(z) + \lambda(z - z_0)\| + \lambda D$. -/
theorem rain_regularization_norm_le_two {F : H → H} (hF : IsMonotoneOperator F) {z₀ zStar : H}
    (hzStar : F zStar = 0) {D lam : ℝ} (hD : ‖z₀ - zStar‖ ≤ D) (hlam : 0 ≤ lam) (z : H) :
    ‖F z‖ ≤ 2 * ‖regOp F lam z₀ z‖ + lam * D := by
  linarith [rain_regularization_norm_le hF hzStar hD hlam z, norm_nonneg (regOp F lam z₀ z)]

end OuterRegularization

/-! ### 2. Multi-Stage Recursive Regularization Telescoping & Second Moment -/

section MultiStageRegularization

/-- Stage regularization weight $\lambda_s = 2^s \mu$. -/
def rainLambda (μ : ℝ) (s : ℕ) : ℝ := (2 : ℝ) ^ s * μ

/-- Definitional unfolding of `rainLambda`. -/
theorem rainLambda_def (μ : ℝ) (s : ℕ) : rainLambda μ s = (2 : ℝ) ^ s * μ := rfl

/-- Base stage weight `rainLambda μ 0 = μ`. -/
@[simp, grind =]
theorem rainLambda_zero (μ : ℝ) : rainLambda μ 0 = μ := by simp [rainLambda]

/-- Doubling recurrence `rainLambda μ (s + 1) = 2 * rainLambda μ s`. -/
@[simp, grind =]
theorem rainLambda_succ (μ : ℝ) (s : ℕ) : rainLambda μ (s + 1) = 2 * rainLambda μ s := by
  simp [rainLambda, pow_succ]; ring

/-- Positivity of `rainLambda` when `0 < μ`. -/
theorem rainLambda_pos {μ : ℝ} (hμ : 0 < μ) (s : ℕ) : 0 < rainLambda μ s := by
  rw [rainLambda_def]; positivity

/-- Nonnegativity of `rainLambda` when `0 ≤ μ`. -/
theorem rainLambda_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (s : ℕ) : 0 ≤ rainLambda μ s := by
  rw [rainLambda_def]; positivity

/-- Cumulative stage regularization $\Lambda_s = (2^s - 1)\mu = \sum_{j < s} \lambda_j$. -/
def rainAccum (μ : ℝ) (s : ℕ) : ℝ := ((2 : ℝ) ^ s - 1) * μ

/-- Definitional unfolding of `rainAccum`. -/
theorem rainAccum_def (μ : ℝ) (s : ℕ) : rainAccum μ s = ((2 : ℝ) ^ s - 1) * μ := rfl

/-- Initial cumulative regularization `rainAccum μ 0 = 0`. -/
@[simp, grind =]
theorem rainAccum_zero (μ : ℝ) : rainAccum μ 0 = 0 := by simp [rainAccum]

/-- One-step recurrence `rainAccum μ (s + 1) = rainAccum μ s + rainLambda μ s`. -/
@[simp, grind =]
theorem rainAccum_succ (μ : ℝ) (s : ℕ) :
    rainAccum μ (s + 1) = rainAccum μ s + rainLambda μ s := by
  simp [rainAccum, rainLambda, pow_succ]; ring

/-- Nonnegativity of `rainAccum` when `0 ≤ μ`. -/
theorem rainAccum_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (s : ℕ) : 0 ≤ rainAccum μ s := by
  induction s with
  | zero => simp
  | succ s ih => rw [rainAccum_succ]; exact add_nonneg ih (rainLambda_nonneg hμ s)

/-- Partial sum identity $\sum_{j < s} \lambda_j = \Lambda_s$. -/
theorem sum_range_rainLambda (μ : ℝ) (s : ℕ) :
    ∑ j ∈ Finset.range s, rainLambda μ j = rainAccum μ s := by
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_range_succ, ih, rainAccum_succ]

/-- Identity $\mu + \Lambda_s = \lambda_s$. -/
theorem add_rainAccum_eq_rainLambda (μ : ℝ) (s : ℕ) :
    μ + rainAccum μ s = rainLambda μ s := by
  simp [rainAccum, rainLambda]; ring

section StageOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Stage-$s$ regularized operator $G_s(x) := G(x) + \sum_{j=0}^{s-1} \lambda_j (x - z_{j+1})$. -/
def rainStageOp (G : H → H) (μ : ℝ) (z : ℕ → H) (s : ℕ) (x : H) : H :=
  G x + ∑ j ∈ Finset.range s, rainLambda μ j • (x - z (j + 1))

/-- Definitional unfolding of `rainStageOp`. -/
theorem rainStageOp_def (G : H → H) (μ : ℝ) (z : ℕ → H) (s : ℕ) (x : H) :
    rainStageOp G μ z s x = G x + ∑ j ∈ Finset.range s, rainLambda μ j • (x - z (j + 1)) := rfl

/-- Stage-$0$ operator coincides with `G`. -/
@[simp, grind =]
theorem rainStageOp_zero (G : H → H) (μ : ℝ) (z : ℕ → H) (x : H) :
    rainStageOp G μ z 0 x = G x := by simp [rainStageOp]

/-- Recursive update from stage $s$ to stage $s + 1$ for `rainStageOp`. -/
@[simp, grind =]
theorem rainStageOp_succ (G : H → H) (μ : ℝ) (z : ℕ → H) (s : ℕ) (x : H) :
    rainStageOp G μ z (s + 1) x =
      rainStageOp G μ z s x + rainLambda μ s • (x - z (s + 1)) := by
  simp [rainStageOp, Finset.sum_range_succ, add_assoc]

/-- Stage-$s$ operator is `(rainLambda μ s)`-strongly monotone when $G$ is $\mu$-strongly monotone.
-/
theorem isStronglyMonotoneOperator_rainStageOp {G : H → H} {μ : ℝ}
    (hG : IsStronglyMonotoneOperator μ G) (z : ℕ → H) (s : ℕ) :
    IsStronglyMonotoneOperator (rainLambda μ s) (rainStageOp G μ z s) := by
  intro x y
  have hsub : rainStageOp G μ z s x - rainStageOp G μ z s y =
      (G x - G y) + rainAccum μ s • (x - y) := by
    simp only [rainStageOp_def]
    rw [← sum_range_rainLambda μ s, Finset.sum_smul]
    have hsum_sub :
        (∑ j ∈ Finset.range s, rainLambda μ j • (x - z (j + 1))) -
          (∑ j ∈ Finset.range s, rainLambda μ j • (y - z (j + 1))) =
          ∑ j ∈ Finset.range s, rainLambda μ j • (x - y) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← smul_sub, show (x - z (j + 1)) - (y - z (j + 1)) = x - y by abel]
    rw [show (G x + ∑ j ∈ Finset.range s, rainLambda μ j • (x - z (j + 1))) -
          (G y + ∑ j ∈ Finset.range s, rainLambda μ j • (y - z (j + 1))) =
        (G x - G y) + ((∑ j ∈ Finset.range s, rainLambda μ j • (x - z (j + 1))) -
          (∑ j ∈ Finset.range s, rainLambda μ j • (y - z (j + 1)))) by abel, hsum_sub]
  rw [hsub, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    ← add_rainAccum_eq_rainLambda μ s, add_mul]
  linarith [hG x y]

/-- Stage-$s$ operator is `(M + rainAccum μ s)`-Lipschitz when $G$ is $M$-Lipschitz
($M, \mu \ge 0$). -/
theorem lipschitzWith_rainStageOp {G : H → H} {μ M : ℝ} (hμ : 0 ≤ μ) (hM : 0 ≤ M)
    (hG : LipschitzWith M.toNNReal G) (z : ℕ → H) (s : ℕ) :
    LipschitzWith (M + rainAccum μ s).toNNReal (rainStageOp G μ z s) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hacc : 0 ≤ rainAccum μ s := rainAccum_nonneg hμ s
  rw [Real.coe_toNNReal (M + rainAccum μ s) (add_nonneg hM hacc), dist_eq_norm, dist_eq_norm]
  have hsub : rainStageOp G μ z s x - rainStageOp G μ z s y =
      (G x - G y) + ∑ j ∈ Finset.range s, rainLambda μ j • (x - y) := by
    simp only [rainStageOp_def]
    rw [show (G x + ∑ j ∈ Finset.range s, rainLambda μ j • (x - z (j + 1))) -
          (G y + ∑ j ∈ Finset.range s, rainLambda μ j • (y - z (j + 1))) =
        (G x - G y) + ∑ j ∈ Finset.range s,
          (rainLambda μ j • (x - z (j + 1)) - rainLambda μ j • (y - z (j + 1))) by
        rw [Finset.sum_sub_distrib]; abel]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_sub, show (x - z (j + 1)) - (y - z (j + 1)) = x - y by abel]
  have hsum_eq : ∑ j ∈ Finset.range s, rainLambda μ j • (x - y) = rainAccum μ s • (x - y) := by
    rw [← Finset.sum_smul, sum_range_rainLambda]
  rw [hsub, hsum_eq]
  have hG_le := hG.dist_le_mul x y
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal M hM] at hG_le
  have htri := norm_add_le (G x - G y) (rainAccum μ s • (x - y))
  rw [norm_smul, Real.norm_of_nonneg hacc] at htri
  linarith [show M * ‖x - y‖ + rainAccum μ s * ‖x - y‖ = (M + rainAccum μ s) * ‖x - y‖ by ring]

/-- Unique zero $z_s^\star$ of `rainStageOp G μ z s`, defined via `regZero` on
`MonotoneOperator.ofFun 0`. -/
noncomputable def rainStageRoot (G : H → H) (μ : ℝ) (z : ℕ → H) (s : ℕ) : H :=
  regZero (fun y ↦ rainStageOp G μ z s y - rainLambda μ s • y)
    (MonotoneOperator.ofFun (0 : H → H)) (rainLambda μ s) 0

/-- Definitional unfolding of `rainStageRoot`. -/
theorem rainStageRoot_def (G : H → H) (μ : ℝ) (z : ℕ → H) (s : ℕ) :
    rainStageRoot G μ z s =
      regZero (fun y ↦ rainStageOp G μ z s y - rainLambda μ s • y)
        (MonotoneOperator.ofFun (0 : H → H)) (rainLambda μ s) 0 := rfl

private lemma isMonotone_rainStageOp_sub {G : H → H} {μ : ℝ}
    (hG_mono : IsStronglyMonotoneOperator μ G) (z : ℕ → H) (s : ℕ) :
    IsMonotoneOperator (fun y ↦ rainStageOp G μ z s y - rainLambda μ s • y) := by
  intro x y
  have hs := isStronglyMonotoneOperator_rainStageOp hG_mono z s x y
  have hsub : (rainStageOp G μ z s x - rainLambda μ s • x) -
      (rainStageOp G μ z s y - rainLambda μ s • y) =
      (rainStageOp G μ z s x - rainStageOp G μ z s y) - rainLambda μ s • (x - y) := by
    rw [smul_sub]; abel
  rw [hsub, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  linarith

private lemma lipschitzWith_rainStageOp_sub {G : H → H} {μ M : ℝ} (hμ : 0 ≤ μ) (hM : 0 ≤ M)
    (hG_lip : LipschitzWith M.toNNReal G) (z : ℕ → H) (s : ℕ) :
    LipschitzWith ((M + rainAccum μ s) + rainLambda μ s).toNNReal
      (fun y ↦ rainStageOp G μ z s y - rainLambda μ s • y) := by
  have h1 := lipschitzWith_rainStageOp hμ hM hG_lip z s
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hnn : 0 ≤ (M + rainAccum μ s) + rainLambda μ s :=
    add_nonneg (add_nonneg hM (rainAccum_nonneg hμ s)) (rainLambda_nonneg hμ s)
  rw [Real.coe_toNNReal _ hnn, dist_eq_norm, dist_eq_norm]
  have hlip := h1.dist_le_mul x y
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (add_nonneg hM (rainAccum_nonneg hμ s))]
    at hlip
  have hsub : (rainStageOp G μ z s x - rainLambda μ s • x) -
      (rainStageOp G μ z s y - rainLambda μ s • y) =
      (rainStageOp G μ z s x - rainStageOp G μ z s y) - rainLambda μ s • (x - y) := by
    rw [smul_sub]; abel
  rw [hsub]
  have htri := norm_sub_le (rainStageOp G μ z s x - rainStageOp G μ z s y)
    (rainLambda μ s • (x - y))
  rw [norm_smul, Real.norm_of_nonneg (rainLambda_nonneg hμ s)] at htri
  linarith

section StageRootHilbert

variable [CompleteSpace H]

/-- Characterization: `rainStageRoot G μ z s` is the unique point $r$ with
`rainStageOp G μ z s r = 0`. -/
theorem rainStageOp_eq_zero_iff_eq_rainStageRoot {G : H → H} {μ M : ℝ} (hμ : 0 < μ) (hM : 0 ≤ M)
    (hG_mono : IsStronglyMonotoneOperator μ G) (hG_lip : LipschitzWith M.toNNReal G)
    (z : ℕ → H) (s : ℕ) (r : H) :
    rainStageOp G μ z s r = 0 ↔ r = rainStageRoot G μ z s := by
  have hm := isMonotone_rainStageOp_sub hG_mono z s
  have hl := lipschitzWith_rainStageOp_sub hμ.le hM hG_lip z s
  have hA : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun (0 : H → H)) :=
    MonotoneOperator.isMaximalMonotone_ofFun_of_continuous (fun _ _ ↦ by simp) continuous_const
  have hz := mem_zeroSet_inclusionOp_regOp_iff_eq_regZero hm hl hA (rainLambda_pos hμ s) 0 r
  rw [mem_zeroSet_inclusionOp_ofFun_zero_iff] at hz
  simpa [regOp_apply, rainStageRoot_def] using hz

/-- The stage-$s$ root satisfies `rainStageOp G μ z s (rainStageRoot G μ z s) = 0`. -/
theorem rainStageOp_rainStageRoot {G : H → H} {μ M : ℝ} (hμ : 0 < μ) (hM : 0 ≤ M)
    (hG_mono : IsStronglyMonotoneOperator μ G) (hG_lip : LipschitzWith M.toNNReal G)
    (z : ℕ → H) (s : ℕ) :
    rainStageOp G μ z s (rainStageRoot G μ z s) = 0 :=
  (rainStageOp_eq_zero_iff_eq_rainStageRoot hμ hM hG_mono hG_lip z s _).mpr rfl

/-- Membership of `rainStageRoot G μ z s` in the zero set of the corresponding inclusion. -/
theorem rainStageRoot_mem_zeroSet {G : H → H} {μ M : ℝ} (hμ : 0 < μ) (hM : 0 ≤ M)
    (hG_mono : IsStronglyMonotoneOperator μ G) (hG_lip : LipschitzWith M.toNNReal G)
    (z : ℕ → H) (s : ℕ) :
    rainStageRoot G μ z s ∈
      MonotoneOperator.zeroSet
        (inclusionOp (rainStageOp G μ z s) (MonotoneOperator.ofFun 0)) := by
  rw [mem_zeroSet_inclusionOp_ofFun_zero_iff]
  exact rainStageOp_rainStageRoot hμ hM hG_mono hG_lip z s

/-- **Distance transport** between consecutive RAIN stage roots:
$\|z_{s+1} - z_{s+1}^\star\| \le \|z_{s+1} - z_s^\star\|$. -/
theorem norm_rainStageRoot_succ_sub_le {G : H → H} {μ M : ℝ} (hμ : 0 < μ) (hM : 0 ≤ M)
    (hG_mono : IsStronglyMonotoneOperator μ G) (hG_lip : LipschitzWith M.toNNReal G)
    (z : ℕ → H) (s : ℕ) :
    ‖z (s + 1) - rainStageRoot G μ z (s + 1)‖ ≤ ‖z (s + 1) - rainStageRoot G μ z s‖ := by
  set r0 := rainStageRoot G μ z s
  set r1 := rainStageRoot G μ z (s + 1)
  have hr0 := rainStageOp_rainStageRoot hμ hM hG_mono hG_lip z s
  have hr1 := rainStageOp_rainStageRoot hμ hM hG_mono hG_lip z (s + 1)
  have hdiff : rainStageOp G μ z s r1 - rainStageOp G μ z s r0 +
      rainLambda μ s • (r1 - z (s + 1)) = 0 := by
    rw [rainStageOp_succ] at hr1
    rw [hr0, sub_zero, hr1]
  have hinner_Op := isStronglyMonotoneOperator_rainStageOp hG_mono z s r1 r0
  have hlam : 0 < rainLambda μ s := rainLambda_pos hμ s
  have hdot : rainLambda μ s * ‖r1 - r0‖ ^ 2 ≤
      -(rainLambda μ s * ⟪r1 - z (s + 1), r1 - r0⟫_ℝ) := by
    have h0 : ⟪rainStageOp G μ z s r1 - rainStageOp G μ z s r0 +
        rainLambda μ s • (r1 - z (s + 1)), r1 - r0⟫_ℝ = 0 := by rw [hdiff, inner_zero_left]
    rw [inner_add_left, real_inner_smul_left] at h0
    linarith
  have hle_inner : ‖r1 - r0‖ ^ 2 ≤ ⟪z (s + 1) - r1, r1 - r0⟫_ℝ := by
    have hneg : -(⟪r1 - z (s + 1), r1 - r0⟫_ℝ) = ⟪z (s + 1) - r1, r1 - r0⟫_ℝ := by
      rw [← inner_neg_left, neg_sub]
    rw [← hneg]
    nlinarith
  have hsq_exp : ‖z (s + 1) - r0‖ ^ 2 =
      ‖z (s + 1) - r1‖ ^ 2 + 2 * ⟪z (s + 1) - r1, r1 - r0⟫_ℝ + ‖r1 - r0‖ ^ 2 := by
    rw [show z (s + 1) - r0 = (z (s + 1) - r1) + (r1 - r0) by abel, norm_add_sq_real]
  have hsq : ‖z (s + 1) - r1‖ ^ 2 ≤ ‖z (s + 1) - r0‖ ^ 2 := by nlinarith [sq_nonneg ‖r1 - r0‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Root motion bound** between consecutive RAIN stage roots:
$\|z_{s+1}^\star - z_s^\star\| \le \frac{1}{2} \|z_{s+1} - z_s^\star\|$. -/
theorem norm_rainStageRoot_succ_sub_rainStageRoot_le {G : H → H} {μ M : ℝ} (hμ : 0 < μ) (hM : 0 ≤ M)
    (hG_mono : IsStronglyMonotoneOperator μ G) (hG_lip : LipschitzWith M.toNNReal G)
    (z : ℕ → H) (s : ℕ) :
    ‖rainStageRoot G μ z (s + 1) - rainStageRoot G μ z s‖ ≤
      (1 / 2 : ℝ) * ‖z (s + 1) - rainStageRoot G μ z s‖ := by
  set r0 := rainStageRoot G μ z s
  set r1 := rainStageRoot G μ z (s + 1)
  have hr0 := rainStageOp_rainStageRoot hμ hM hG_mono hG_lip z s
  have hr1 := rainStageOp_rainStageRoot hμ hM hG_mono hG_lip z (s + 1)
  have hdiff : rainStageOp G μ z s r1 - rainStageOp G μ z s r0 +
      rainLambda μ s • (r1 - z (s + 1)) = 0 := by
    rw [rainStageOp_succ] at hr1; rw [hr0, sub_zero, hr1]
  have hinner_Op := isStronglyMonotoneOperator_rainStageOp hG_mono z s r1 r0
  have hlam : 0 < rainLambda μ s := rainLambda_pos hμ s
  have h0 : ⟪rainStageOp G μ z s r1 - rainStageOp G μ z s r0 +
      rainLambda μ s • (r1 - z (s + 1)), r1 - r0⟫_ℝ = 0 := by rw [hdiff, inner_zero_left]
  rw [inner_add_left, real_inner_smul_left] at h0
  have hsplit : ⟪r1 - z (s + 1), r1 - r0⟫_ℝ = ‖r1 - r0‖ ^ 2 - ⟪z (s + 1) - r0, r1 - r0⟫_ℝ := by
    rw [show r1 - z (s + 1) = (r1 - r0) - (z (s + 1) - r0) by abel, inner_sub_left,
      real_inner_self_eq_norm_sq]
  rw [hsplit] at h0
  have h2 : 2 * ‖r1 - r0‖ ^ 2 ≤ ⟪z (s + 1) - r0, r1 - r0⟫_ℝ := by nlinarith
  have hcs := h2.trans (real_inner_le_norm (z (s + 1) - r0) (r1 - r0))
  by_cases hr : ‖r1 - r0‖ = 0
  · rw [hr]; positivity
  · have hrpos : 0 < ‖r1 - r0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
    nlinarith

/-- **Multi-stage telescoping bound**: for $S \ge 1$ with $M \le \lambda_{S-1}$,
$\|G(z_S)\| \le \sum_{s=0}^{S-1} \lambda_s \|z_{s+1} - z_s^\star\|$. -/
theorem norm_G_rainStage_le {G : H → H} {μ M : ℝ} (hμ : 0 < μ) (hM : 0 ≤ M)
    (hG_mono : IsStronglyMonotoneOperator μ G) (hG_lip : LipschitzWith M.toNNReal G)
    (z : ℕ → H) {S : ℕ} (hS : 1 ≤ S) (hMS : M ≤ rainLambda μ (S - 1)) :
    ‖G (z S)‖ ≤ ∑ s ∈ Finset.range S, rainLambda μ s * ‖z (s + 1) - rainStageRoot G μ z s‖ := by
  set r := rainStageRoot G μ z
  have hGs : ∀ s : ℕ, ‖G (r (s + 1)) - G (r s)‖ ≤ rainLambda μ s * ‖z (s + 1) - r s‖ := fun s ↦ by
    have hrs := rainStageOp_rainStageRoot hμ hM hG_mono hG_lip z s
    have hrs1 := rainStageOp_rainStageRoot hμ hM hG_mono hG_lip z (s + 1)
    have hdiff : rainStageOp G μ z s (r (s + 1)) - rainStageOp G μ z s (r s) =
        -(rainLambda μ s • (r (s + 1) - z (s + 1))) := by
      rw [rainStageOp_succ] at hrs1
      rw [hrs, sub_zero]
      exact eq_neg_of_add_eq_zero_left hrs1
    have hsplit : rainStageOp G μ z s (r (s + 1)) - rainStageOp G μ z s (r s) =
        (G (r (s + 1)) - G (r s)) + rainAccum μ s • (r (s + 1) - r s) := by
      simp only [rainStageOp_def]
      rw [← sum_range_rainLambda μ s, Finset.sum_smul]
      rw [show (G (r (s + 1)) + ∑ j ∈ Finset.range s, rainLambda μ j • (r (s + 1) - z (j + 1))) -
          (G (r s) + ∑ j ∈ Finset.range s, rainLambda μ j • (r s - z (j + 1))) =
          (G (r (s + 1)) - G (r s)) + ∑ j ∈ Finset.range s,
            (rainLambda μ j • (r (s + 1) - z (j + 1)) - rainLambda μ j • (r s - z (j + 1))) by
          rw [Finset.sum_sub_distrib]; abel]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← smul_sub, show (r (s + 1) - z (j + 1)) - (r s - z (j + 1)) = r (s + 1) - r s by abel]
    have hG_inner : 0 ≤ ⟪G (r (s + 1)) - G (r s), r (s + 1) - r s⟫_ℝ := by
      have hm := hG_mono (r (s + 1)) (r s)
      have h0 : 0 ≤ μ * ‖r (s + 1) - r s‖ ^ 2 := mul_nonneg hμ.le (sq_nonneg _)
      exact h0.trans hm
    have hacc_nn : 0 ≤ rainAccum μ s := rainAccum_nonneg hμ.le s
    have hnorm_G : ‖G (r (s + 1)) - G (r s)‖ ^ 2 ≤
        ‖(G (r (s + 1)) - G (r s)) + rainAccum μ s • (r (s + 1) - r s)‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right]
      have hc : 0 ≤ 2 * (rainAccum μ s * ⟪G (r (s + 1)) - G (r s), r (s + 1) - r s⟫_ℝ) :=
        mul_nonneg two_pos.le (mul_nonneg hacc_nn hG_inner)
      linarith [sq_nonneg ‖rainAccum μ s • (r (s + 1) - r s)‖]
    have hnorm_rhs : ‖-(rainLambda μ s • (r (s + 1) - z (s + 1)))‖ =
        rainLambda μ s * ‖r (s + 1) - z (s + 1)‖ := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (rainLambda_pos hμ s).le]
    have hstep1 : ‖G (r (s + 1)) - G (r s)‖ ≤ rainLambda μ s * ‖r (s + 1) - z (s + 1)‖ := by
      rw [← hnorm_rhs, ← hdiff, hsplit]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_G
    have hstep2 : ‖r (s + 1) - z (s + 1)‖ ≤ ‖z (s + 1) - r s‖ := by
      rw [← norm_neg, neg_sub]
      exact norm_rainStageRoot_succ_sub_le hμ hM hG_mono hG_lip z s
    exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (rainLambda_pos hμ s).le)
  have hGr0 : G (r 0) = 0 := by
    have h0 := rainStageOp_rainStageRoot hμ hM hG_mono hG_lip z 0
    simpa [rainStageOp_zero] using h0
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hS
  simp only [Nat.add_sub_cancel] at hMS
  have hGm_tel : ‖G (r m)‖ ≤ ∑ s ∈ Finset.range m, rainLambda μ s * ‖z (s + 1) - r s‖ := by
    rw [show G (r m) = ∑ s ∈ Finset.range m, (G (r (s + 1)) - G (r s)) by
      rw [Finset.sum_range_sub (fun s ↦ G (r s)) m, hGr0, sub_zero]]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ hGs s)
  have hG_diff_m : ‖G (z (m + 1)) - G (r m)‖ ≤ M * ‖z (m + 1) - r m‖ := by
    have h := hG_lip.dist_le_mul (z (m + 1)) (r m)
    rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal M hM] at h
  have htri_m : ‖G (z (m + 1))‖ ≤ ‖G (r m)‖ + M * ‖z (m + 1) - r m‖ := by
    have h := norm_add_le (G (r m)) (G (z (m + 1)) - G (r m))
    rw [add_sub_cancel] at h
    linarith
  have hm_term2 : M * ‖z (m + 1) - r m‖ ≤ rainLambda μ m * ‖z (m + 1) - r m‖ :=
    mul_le_mul_of_nonneg_right hMS (norm_nonneg _)
  rw [Finset.sum_range_succ]
  linarith

end StageRootHilbert

end StageOperators

section SecondMomentLift

/-- **Cauchy–Schwarz second-moment lift** from per-stage MSE to $\mathbb{E}\|G(z_S)\|^2$. -/
theorem integral_norm_G_sq_le_of_stage_errors {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup H] {G : H → H} {z : ℕ → Ω → H}
    {lam : ℕ → ℝ} {S : ℕ} {e : ℕ → Ω → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hG_sm : StronglyMeasurable (fun ω ↦ G (z S ω)))
    (he_lp : ∀ s < S, MemLp (e s) 2 P)
    (hG_bound : ∀ ω, ‖G (z S ω)‖ ≤ ∑ s ∈ Finset.range S, lam s * e s ω)
    (hstage : ∀ s < S, lam s ^ 2 * (S : ℝ) ^ 2 * ∫ ω, e s ω ^ 2 ∂P ≤ δ ^ 2) :
    ∫ ω, ‖G (z S ω)‖ ^ 2 ∂P ≤ δ ^ 2 := by
  have hsum_lp : MemLp (fun ω ↦ ∑ s ∈ Finset.range S, lam s * e s ω) 2 P := by
    have haux : ∀ t : Finset ℕ, (∀ s ∈ t, MemLp (fun ω ↦ lam s * e s ω) 2 P) →
        MemLp (fun ω ↦ ∑ s ∈ t, lam s * e s ω) 2 P := by
      intro t ht
      induction t using Finset.induction with
      | empty => simp
      | @insert a t ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (ht a (Finset.mem_insert_self a t)).add
          (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
    exact haux (Finset.range S) fun s hs ↦ (he_lp s (Finset.mem_range.mp hs)).const_mul (lam s)
  have hsum_int : Integrable (fun ω ↦ (∑ s ∈ Finset.range S, lam s * e s ω) ^ 2) P := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hsum_lp.aestronglyMeasurable).mp hsum_lp
  have hG_lp : MemLp (fun ω ↦ G (z S ω)) 2 P :=
    MemLp.mono' hsum_lp hG_sm.aestronglyMeasurable (ae_of_all P fun ω ↦ hG_bound ω)
  have hG_int : Integrable (fun ω ↦ ‖G (z S ω)‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hG_sm.aestronglyMeasurable).mp hG_lp
  have hmono : ∫ ω, ‖G (z S ω)‖ ^ 2 ∂P ≤ ∫ ω, (∑ s ∈ Finset.range S, lam s * e s ω) ^ 2 ∂P :=
    integral_mono hG_int hsum_int fun ω ↦ pow_le_pow_left₀ (norm_nonneg _) (hG_bound ω) 2
  have hsqrt_le : Real.sqrt (∫ ω, (∑ s ∈ Finset.range S, lam s * e s ω) ^ 2 ∂P) ≤ δ := by
    have hmink := sqrt_integral_sq_sum_le (Finset.range S) (f := fun s ω ↦ lam s * e s ω)
      fun s hs ↦ (he_lp s (Finset.mem_range.mp hs)).const_mul (lam s)
    refine hmink.trans ?_
    rcases Nat.eq_zero_or_pos S with rfl | hSpos
    · simpa using hδ
    · have hSreal : (0 : ℝ) < S := by exact_mod_cast hSpos
      have hterm : ∀ s ∈ Finset.range S,
          Real.sqrt (∫ ω, (lam s * e s ω) ^ 2 ∂P) ≤ δ / S := fun s hs ↦ by
        have hs' := Finset.mem_range.mp hs
        rw [show (fun ω ↦ (lam s * e s ω) ^ 2) = fun ω ↦ lam s ^ 2 * e s ω ^ 2 by ext ω; ring,
          integral_const_mul]
        rw [Real.sqrt_le_iff]
        refine ⟨div_nonneg hδ hSreal.le, ?_⟩
        rw [div_pow, le_div_iff₀ (sq_pos_of_pos hSreal)]
        linarith [hstage s hs']
      calc ∑ s ∈ Finset.range S, Real.sqrt (∫ ω, (lam s * e s ω) ^ 2 ∂P)
          ≤ ∑ _ ∈ Finset.range S, (δ / S) := Finset.sum_le_sum hterm
        _ = (S : ℝ) * (δ / S) := by simp
        _ = δ := mul_div_cancel₀ δ hSreal.ne'
  have hsq_le : ∫ ω, (∑ s ∈ Finset.range S, lam s * e s ω) ^ 2 ∂P ≤ δ ^ 2 := by
    have hnn : 0 ≤ ∫ ω, (∑ s ∈ Finset.range S, lam s * e s ω) ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    simpa [Real.sq_sqrt hnn] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  exact hmono.trans hsq_le

/-- Explicit constant-$16$ Cauchy–Schwarz second-moment lift matching the appendix bound. -/
theorem integral_norm_G_sq_le_of_stage_errors_sixteen {Ω H : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup H] {G : H → H} {z : ℕ → Ω → H}
    {lam : ℕ → ℝ} {S : ℕ} {e : ℕ → Ω → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hG_sm : StronglyMeasurable (fun ω ↦ G (z S ω)))
    (he_lp : ∀ s < S, MemLp (e s) 2 P)
    (hG_bound : ∀ ω, ‖G (z S ω)‖ ≤ 16 * ∑ s ∈ Finset.range S, lam s * e s ω)
    (hstage : ∀ s < S, 256 * lam s ^ 2 * (S : ℝ) ^ 2 * ∫ ω, e s ω ^ 2 ∂P ≤ δ ^ 2) :
    ∫ ω, ‖G (z S ω)‖ ^ 2 ∂P ≤ δ ^ 2 := by
  refine integral_norm_G_sq_le_of_stage_errors (lam := fun s ↦ 16 * lam s) hδ hG_sm he_lp ?_ ?_
  · intro ω
    simpa only [Finset.mul_sum, mul_assoc] using hG_bound ω
  · intro s hs
    have h := hstage s hs
    linarith

end SecondMomentLift

end MultiStageRegularization

/-! ### 3. Inner Stochastic Extragradient (SEG) Subroutine -/

section SEGSubroutine

section SEGDefs

variable {Ξ H : Type*} [AddCommGroup H] [SMul ℝ H]

/-- Inner Stochastic Extragradient (SEG) loop on an operator oracle `Gξ`:
`y_t = x_t - η Gξ(ξ_t, x_t)`, `x_{t+1} = y_t - η (Gξ(ζ_t, y_t) - Gξ(ξ_t, x_t))`. -/
def segIter (Gξ : Ξ → H → H) (η : ℝ) (x₀ : H) (ξ ζ : ℕ → Ξ) : ℕ → H
  | 0 => x₀
  | t + 1 =>
    let x := segIter Gξ η x₀ ξ ζ t
    let y := x - η • Gξ (ξ t) x
    y - η • (Gξ (ζ t) y - Gξ (ξ t) x)

/-- Definitional unfolding of `segIter` via `Nat.rec`. -/
theorem segIter_def (Gξ : Ξ → H → H) (η : ℝ) (x₀ : H) (ξ ζ : ℕ → Ξ) (t : ℕ) :
    segIter Gξ η x₀ ξ ζ t =
      Nat.rec x₀ (fun k x ↦
        let y := x - η • Gξ (ξ k) x
        y - η • (Gξ (ζ k) y - Gξ (ξ k) x)) t := by
  induction t <;> simp [segIter, *]

/-- Initial iterate of `segIter`. -/
@[simp, grind =]
theorem segIter_zero (Gξ : Ξ → H → H) (η : ℝ) (x₀ : H) (ξ ζ : ℕ → Ξ) :
    segIter Gξ η x₀ ξ ζ 0 = x₀ := rfl

/-- One-step recursion equation for `segIter`. -/
@[simp, grind =]
theorem segIter_succ (Gξ : Ξ → H → H) (η : ℝ) (x₀ : H) (ξ ζ : ℕ → Ξ) (t : ℕ) :
    segIter Gξ η x₀ ξ ζ (t + 1) =
      let x := segIter Gξ η x₀ ξ ζ t
      let y := x - η • Gξ (ξ t) x
      y - η • (Gξ (ζ t) y - Gξ (ξ t) x) := rfl

end SEGDefs

section SEGInterleave

/-- Interleaved sample stream combining `ξ` on even indices and `ζ` on odd indices. -/
def rainInterleave {Ω Ξ : Type*} (ξ ζ : ℕ → Ω → Ξ) : ℕ → Ω → Ξ
  | 0 => ξ 0
  | n + 1 => if n % 2 = 0 then ζ (n / 2) else ξ ((n + 1) / 2)

private lemma rainInterleave_two_mul {Ω Ξ : Type*} (ξ ζ : ℕ → Ω → Ξ) (k : ℕ) :
    rainInterleave ξ ζ (2 * k) = ξ k := by
  cases k with
  | zero => rfl
  | succ k =>
    have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    simp [rainInterleave, Nat.mul_add, hdiv]

private lemma rainInterleave_two_mul_add_one {Ω Ξ : Type*} (ξ ζ : ℕ → Ω → Ξ) (k : ℕ) :
    rainInterleave ξ ζ (2 * k + 1) = ζ k := by
  have hmod : (2 * k) % 2 = 0 := by omega
  have hdiv : (2 * k) / 2 = k := by omega
  simp [rainInterleave, hmod, hdiv]

/-- Double i.i.d. sample sequence for RAIN (`ξ` and `ζ` together form an i.i.d. `Pξ`-stream). -/
def IsRAINSampleSeq {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) (Pξ : Measure Ξ) (ξ ζ : ℕ → Ω → Ξ) : Prop :=
  (∀ k, Measurable (ξ k)) ∧ (∀ k, Measurable (ζ k)) ∧
    (∀ k, P.map (ξ k) = Pξ) ∧ (∀ k, P.map (ζ k) = Pξ) ∧
    iIndepFun (rainInterleave ξ ζ) P

/-- Definitional characterization of `IsRAINSampleSeq`. -/
theorem isRAINSampleSeq_def {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) (Pξ : Measure Ξ) (ξ ζ : ℕ → Ω → Ξ) :
    IsRAINSampleSeq P Pξ ξ ζ ↔
      (∀ k, Measurable (ξ k)) ∧ (∀ k, Measurable (ζ k)) ∧
        (∀ k, P.map (ξ k) = Pξ) ∧ (∀ k, P.map (ζ k) = Pξ) ∧
        iIndepFun (rainInterleave ξ ζ) P := Iff.rfl

/-- Measurability of every entry of the interleaved sample stream `rainInterleave`. -/
theorem rainInterleave_measurable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ξ ζ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable (ξ k)) (hζ : ∀ k, Measurable (ζ k)) (n : ℕ) :
    Measurable (rainInterleave ξ ζ n) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · simpa [rainInterleave_two_mul] using hξ k
  · simpa [rainInterleave_two_mul_add_one] using hζ k

end SEGInterleave

section SEGContraction

variable {Ω Ξ H : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Adapted strong measurability of the `t`-th inner SEG iterate with respect to the
interleaved prefix filtration at index `2 * (off + t)`. -/
theorem stronglyMeasurable_segIter {Fξ : Ξ → H → H}
    (hFξ : IsSeparablyJointlyStronglyMeasurable Fξ)
    {x₀ : Ω → H} {ξ ζ : ℕ → Ω → Ξ}
    (hξ : ∀ k, Measurable (ξ k)) (hζ : ∀ k, Measurable (ζ k))
    (off : ℕ) (η : ℝ) {C : Ω → H → H}
    (hC_sm :
      let ℱ := prefixFiltration (rainInterleave ξ ζ) (rainInterleave_measurable hξ hζ)
      ∀ (m : MeasurableSpace Ω) (x : Ω → H),
        ℱ (2 * off) ≤ m → StronglyMeasurable[m] x → StronglyMeasurable[m] (fun ω ↦ C ω (x ω)))
    (hx₀ : StronglyMeasurable[prefixFiltration (rainInterleave ξ ζ)
      (rainInterleave_measurable hξ hζ) (2 * off)] x₀) (t : ℕ) :
    StronglyMeasurable[prefixFiltration (rainInterleave ξ ζ)
      (rainInterleave_measurable hξ hζ) (2 * (off + t))]
      (fun ω ↦ segIter (fun s x ↦ Fξ s x + C ω x) η (x₀ ω)
        (fun j ↦ ξ (off + j) ω) (fun j ↦ ζ (off + j) ω) t) := by
  let ℱ := prefixFiltration (rainInterleave ξ ζ) (rainInterleave_measurable hξ hζ)
  induction t with
  | zero => simpa using hx₀
  | succ t ih =>
    have hle1 : 2 * (off + t) ≤ 2 * (off + t) + 1 := by omega
    have hle2 : 2 * (off + t) + 1 ≤ 2 * (off + (t + 1)) := by omega
    have hle01 : ℱ (2 * off) ≤ ℱ (2 * (off + t) + 1) := ℱ.mono (by omega)
    have hle02 : ℱ (2 * off) ≤ ℱ (2 * (off + (t + 1))) := ℱ.mono (by omega)
    have hx_m1 := ih.mono (ℱ.mono hle1)
    have hξ_m1 : Measurable[ℱ (2 * (off + t) + 1)] (ξ (off + t)) := by
      rw [← rainInterleave_two_mul ξ ζ (off + t)]
      exact measurable_prefixFiltration_of_lt _ _ (by omega)
    have hζ_m2 : Measurable[ℱ (2 * (off + (t + 1)))] (ζ (off + t)) := by
      rw [← rainInterleave_two_mul_add_one ξ ζ (off + t)]
      exact measurable_prefixFiltration_of_lt _ _ (by omega)
    have hFξ_x : StronglyMeasurable[ℱ (2 * (off + t) + 1)]
        (fun ω ↦ Fξ (ξ (off + t) ω) (segIter (fun s x ↦ Fξ s x + C ω x) η (x₀ ω)
          (fun j ↦ ξ (off + j) ω) (fun j ↦ ζ (off + j) ω) t)) :=
      stronglyMeasurable_eval_oracle hFξ hξ_m1 hx_m1
    have hGx_m1 : StronglyMeasurable[ℱ (2 * (off + t) + 1)]
        (fun ω ↦ Fξ (ξ (off + t) ω) (segIter (fun s x ↦ Fξ s x + C ω x) η (x₀ ω)
          (fun j ↦ ξ (off + j) ω) (fun j ↦ ζ (off + j) ω) t) +
          C ω (segIter (fun s x ↦ Fξ s x + C ω x) η (x₀ ω)
          (fun j ↦ ξ (off + j) ω) (fun j ↦ ζ (off + j) ω) t)) :=
      hFξ_x.add (hC_sm _ _ hle01 hx_m1)
    have hy_m1 : StronglyMeasurable[ℱ (2 * (off + t) + 1)]
        (fun ω ↦ segIter (fun s x ↦ Fξ s x + C ω x) η (x₀ ω)
            (fun j ↦ ξ (off + j) ω) (fun j ↦ ζ (off + j) ω) t -
          η • (Fξ (ξ (off + t) ω) (segIter (fun s x ↦ Fξ s x + C ω x) η (x₀ ω)
            (fun j ↦ ξ (off + j) ω) (fun j ↦ ζ (off + j) ω) t) +
            C ω (segIter (fun s x ↦ Fξ s x + C ω x) η (x₀ ω)
            (fun j ↦ ξ (off + j) ω) (fun j ↦ ζ (off + j) ω) t))) :=
      hx_m1.sub (hGx_m1.const_smul η)
    have hy_m2 := hy_m1.mono (ℱ.mono hle2)
    have hFξ_y : StronglyMeasurable[ℱ (2 * (off + (t + 1)))]
        (fun ω ↦ Fξ (ζ (off + t) ω)
          (segIter (fun s x ↦ Fξ s x + C ω x) η (x₀ ω)
            (fun j ↦ ξ (off + j) ω) (fun j ↦ ζ (off + j) ω) t -
          η • (Fξ (ξ (off + t) ω) (segIter (fun s x ↦ Fξ s x + C ω x) η (x₀ ω)
            (fun j ↦ ξ (off + j) ω) (fun j ↦ ζ (off + j) ω) t) +
            C ω (segIter (fun s x ↦ Fξ s x + C ω x) η (x₀ ω)
            (fun j ↦ ξ (off + j) ω) (fun j ↦ ζ (off + j) ω) t)))) :=
      stronglyMeasurable_eval_oracle hFξ hζ_m2 hy_m2
    have hGy_m2 := hFξ_y.add (hC_sm _ _ hle02 hy_m2)
    exact hy_m2.sub ((hGy_m2.sub (hGx_m1.mono (ℱ.mono hle2))).const_smul η)

variable [CompleteSpace H]

private lemma memLp_segIter_sub {F : H → H} {Fξ : Ξ → H → H} {σ : ℝ}
    (hF : Continuous F) (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {C : Ω → H → H} {μ M η : ℝ} (hμ : 0 ≤ μ) (h2μM : 2 * μ ≤ M)
    (hη : 0 < η) (hηM : η * M ≤ 1 / 3)
    (hB_strong : ∀ ω, IsStronglyMonotoneOperator μ (fun x ↦ F x + C ω x))
    (hB_lip : ∀ ω, LipschitzWith M.toNNReal (fun x ↦ F x + C ω x))
    {ξ ζ : ℕ → Ω → Ξ} (hsamp : IsRAINSampleSeq P Pξ ξ ζ)
    (off : ℕ)
    (hC_sm :
      let ℱ := prefixFiltration (rainInterleave ξ ζ)
        (rainInterleave_measurable hsamp.1 hsamp.2.1)
      ∀ (m : MeasurableSpace Ω) (x : Ω → H),
        ℱ (2 * off) ≤ m → StronglyMeasurable[m] x → StronglyMeasurable[m] (fun ω ↦ C ω (x ω)))
    {x₀ r : Ω → H}
    (hx₀_sm : StronglyMeasurable[prefixFiltration (rainInterleave ξ ζ)
      (rainInterleave_measurable hsamp.1 hsamp.2.1) (2 * off)] x₀)
    (hr_sm : StronglyMeasurable[prefixFiltration (rainInterleave ξ ζ)
      (rainInterleave_measurable hsamp.1 hsamp.2.1) (2 * off)] r)
    (hr_zero : ∀ ω, F (r ω) + C ω (r ω) = 0)
    (hx₀r_lp : MemLp (fun ω ↦ x₀ ω - r ω) 2 P) (t : ℕ) :
    MemLp (fun ω ↦ segIter (fun s x ↦ Fξ s x + C ω x) η (x₀ ω)
      (fun j ↦ ξ (off + j) ω) (fun j ↦ ζ (off + j) ω) t - r ω) 2 P ∧
    ∫ ω, ‖segIter (fun s x ↦ Fξ s x + C ω x) η (x₀ ω)
        (fun j ↦ ξ (off + j) ω) (fun j ↦ ζ (off + j) ω) t - r ω‖ ^ 2 ∂P ≤
      (1 - (4 / 3) * η * μ) ^ t * ∫ ω, ‖x₀ ω - r ω‖ ^ 2 ∂P +
        (∑ j ∈ Finset.range t, (1 - (4 / 3) * η * μ) ^ j) * ((5 / 2) * η ^ 2 * σ ^ 2) := by
  obtain ⟨hξ_meas, hζ_meas, hξ_law, hζ_law, h_indep⟩ := hsamp
  let ℱ := prefixFiltration (rainInterleave ξ ζ) (rainInterleave_measurable hξ_meas hζ_meas)
  have hA : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun (0 : H → H)) :=
    MonotoneOperator.isMaximalMonotone_ofFun_of_continuous
      (fun x y ↦ by simp) continuous_const
  have hM : 0 ≤ M := by linarith
  induction t with
  | zero =>
    exact ⟨by simpa [segIter_zero] using hx₀r_lp, by simp [segIter_zero]⟩
  | succ t ih =>
    obtain ⟨ih_lp, ih_bd⟩ := ih
    have hm₀₁ : ℱ (2 * (off + t)) ≤ ℱ (2 * (off + t) + 1) := ℱ.mono (by omega)
    have hm₁Ω : ℱ (2 * (off + t) + 1) ≤ mΩ := ℱ.le _
    have h2off : ℱ (2 * off) ≤ ℱ (2 * (off + t)) := ℱ.mono (by omega)
    have h2off1 : ℱ (2 * off) ≤ ℱ (2 * (off + t) + 1) := h2off.trans hm₀₁
    have hr_m0 : StronglyMeasurable[ℱ (2 * (off + t))] r := hr_sm.mono h2off
    let xt : Ω → H := fun ω ↦ segIter (fun s x ↦ Fξ s x + C ω x) η (x₀ ω)
      (fun j ↦ ξ (off + j) ω) (fun j ↦ ζ (off + j) ω) t
    have hxt_m0 : StronglyMeasurable[ℱ (2 * (off + t))] xt :=
      stronglyMeasurable_segIter hor.2.1 hξ_meas hζ_meas off η hC_sm hx₀_sm t
    let B : Ω → H → H := fun ω x ↦ F x + C ω x
    have hBx_m0 : StronglyMeasurable[ℱ (2 * (off + t))] (fun ω ↦ B ω (xt ω)) :=
      (hF.comp_stronglyMeasurable hxt_m0).add (hC_sm _ _ h2off hxt_m0)
    let ε : Ω → H := fun ω ↦ oracleNoise F Fξ (ξ (off + t) ω) (xt ω)
    have hξ_m1 : Measurable[ℱ (2 * (off + t) + 1)] (ξ (off + t)) := by
      rw [← rainInterleave_two_mul ξ ζ (off + t)]
      exact measurable_prefixFiltration_of_lt _ _ (by omega)
    have hFξ_xt_m1 : StronglyMeasurable[ℱ (2 * (off + t) + 1)]
        (fun ω ↦ Fξ (ξ (off + t) ω) (xt ω)) :=
      stronglyMeasurable_eval_oracle hor.2.1 hξ_m1 (hxt_m0.mono hm₀₁)
    have hε_m1 : StronglyMeasurable[ℱ (2 * (off + t) + 1)] ε :=
      hFξ_xt_m1.sub (hF.comp_stronglyMeasurable (hxt_m0.mono hm₀₁))
    have hy_m1 : StronglyMeasurable[ℱ (2 * (off + t) + 1)]
        (fun ω ↦ fbfMid (MonotoneOperator.ofFun 0) (B ω) η (xt ω) (ε ω)) :=
      stronglyMeasurable_fbfMid hA hη (hxt_m0.mono hm₀₁) (hBx_m0.mono hm₀₁) hε_m1
    have hBy_m1 : StronglyMeasurable[ℱ (2 * (off + t) + 1)]
        (fun ω ↦ B ω (fbfMid (MonotoneOperator.ofFun 0) (B ω) η (xt ω) (ε ω))) :=
      (hF.comp_stronglyMeasurable hy_m1).add (hC_sm _ _ h2off1 hy_m1)
    let ζt : Ω → H := fun ω ↦
      oracleNoise F Fξ (ζ (off + t) ω)
        (fbfMid (MonotoneOperator.ofFun 0) (B ω) η (xt ω) (ε ω))
    have hind_ξ : Indep (ℱ (2 * (off + t)))
        (MeasurableSpace.comap (ξ (off + t)) inferInstance) P := by
      rw [← rainInterleave_two_mul ξ ζ (off + t)]
      exact h_indep.indep_prefixFiltration (rainInterleave_measurable hξ_meas hζ_meas)
        (2 * (off + t))
    have hind_ζ : Indep (ℱ (2 * (off + t) + 1))
        (MeasurableSpace.comap (ζ (off + t)) inferInstance) P := by
      rw [← rainInterleave_two_mul_add_one ξ ζ (off + t)]
      exact h_indep.indep_prefixFiltration (rainInterleave_measurable hξ_meas hζ_meas)
        (2 * (off + t) + 1)
    have hε_lp : MemLp ε 2 P :=
      memLp_oracleNoise_comp (ℱ.le _) hF hor (hξ_meas (off + t)) (hξ_law (off + t)) hind_ξ hxt_m0
    have hζ_lp : MemLp ζt 2 P :=
      memLp_oracleNoise_comp hm₁Ω hF hor (hζ_meas (off + t)) (hζ_law (off + t)) hind_ζ hy_m1
    have hε_sq : P[fun ω ↦ ‖ε ω‖ ^ 2 | ℱ (2 * (off + t))] ≤ᵐ[P] fun _ ↦ σ ^ 2 :=
      condExp_norm_oracleNoise_comp_sq_ae_le (ℱ.le _) hF hor (hξ_meas (off + t))
        (hξ_law (off + t)) hind_ξ hxt_m0
    have hζ_mean : P[ζt | ℱ (2 * (off + t) + 1)] =ᵐ[P] 0 :=
      condExp_oracleNoise_comp_ae_eq_zero hm₁Ω hF hor (hζ_meas (off + t))
        (hζ_law (off + t)) hind_ζ hy_m1
    have hζ_sq : P[fun ω ↦ ‖ζt ω‖ ^ 2 | ℱ (2 * (off + t) + 1)] ≤ᵐ[P] fun _ ↦ σ ^ 2 :=
      condExp_norm_oracleNoise_comp_sq_ae_le hm₁Ω hF hor (hζ_meas (off + t))
        (hζ_law (off + t)) hind_ζ hy_m1
    have hr_zero' : ∀ ω, r ω ∈ MonotoneOperator.zeroSet
        (inclusionOp (B ω) (MonotoneOperator.ofFun 0)) := fun ω ↦ by
      rw [mem_zeroSet_inclusionOp_ofFun_zero_iff]
      exact hr_zero ω
    have hζ_meas_m : StronglyMeasurable ζt :=
      (stronglyMeasurable_eval_oracle hor.2.1 (hζ_meas (off + t)) (hy_m1.mono hm₁Ω)).sub
        (hF.comp_stronglyMeasurable (hy_m1.mono hm₁Ω))
    have hBy_meas : StronglyMeasurable
        (fun ω ↦ B ω (fbfMid (MonotoneOperator.ofFun 0) (B ω) η (xt ω) (ε ω))) :=
      hBy_m1.mono hm₁Ω
    have hnext_eq : ∀ ω,
        segIter (fun s x ↦ Fξ s x + C ω x) η (x₀ ω)
          (fun j ↦ ξ (off + j) ω) (fun j ↦ ζ (off + j) ω) (t + 1) =
        fbfNext (MonotoneOperator.ofFun 0) (fun x ↦ F x + C ω x) η (xt ω) (ε ω) (ζt ω) :=
      fun ω ↦ by
      rw [segIter_succ]
      have hy_eq : fbfMid (MonotoneOperator.ofFun 0) (B ω) η (xt ω) (ε ω) =
          xt ω - η • (Fξ (ξ (off + t) ω) (xt ω) + C ω (xt ω)) := by
        rw [fbfMid_apply, MonotoneOperator.resolvent_ofFun_zero]
        dsimp only [B, ε]; rw [oracleNoise_apply]; congr 2; abel
      change _ = fbfNext (MonotoneOperator.ofFun 0) (B ω) η (xt ω) (ε ω) (ζt ω)
      rw [fbfNext_apply]
      dsimp only [ζt]
      rw [hy_eq]
      dsimp only [B, ε]
      rw [oracleNoise_apply, oracleNoise_apply]
      dsimp only [xt]
      congr 1; congr 1; abel
    have hnext_lp : MemLp (fun ω ↦ segIter (fun s x ↦ Fξ s x + C ω x) η (x₀ ω)
        (fun j ↦ ξ (off + j) ω) (fun j ↦ ζ (off + j) ω) (t + 1) - r ω) 2 P := by
      simp_rw [hnext_eq]
      exact memLp_fbfNext_sub (ℱ.le _) hA hM hB_lip hη hxt_m0 hr_m0 hBx_m0 (hε_m1.mono hm₁Ω)
        hBy_meas hζ_meas_m hr_zero' ih_lp hε_lp hζ_lp
    refine ⟨hnext_lp, ?_⟩
    have hstep := integral_fbfNext_sub_sq_le_of_condExp hm₀₁ hm₁Ω hA hμ hB_strong hB_lip h2μM hη
      hηM hxt_m0 hr_m0 hBx_m0 hε_m1 hBy_m1 hr_zero' ih_lp hε_lp hζ_lp hε_sq hζ_mean hζ_sq
    simp_rw [← hnext_eq] at hstep
    have hq_nn : 0 ≤ 1 - (4 / 3) * η * μ := by
      have : (4 / 3) * η * μ ≤ (4 / 3) * (1 / 6) := by nlinarith
      linarith
    have h1 := hstep.trans (add_le_add (mul_le_mul_of_nonneg_left ih_bd hq_nn) le_rfl)
    refine h1.trans_eq ?_
    rw [Finset.sum_range_succ', pow_zero]
    simp_rw [pow_succ']
    rw [← Finset.mul_sum]
    ring

/-- **$K$-step constant-stepsize SEG contraction** (`rainStageOp` specialization via
`integral_fbfNext_sub_sq_le_of_condExp` at `A = MonotoneOperator.ofFun 0`). -/
theorem integral_segIter_sub_root_sq_le {F : H → H} {Fξ : Ξ → H → H} {σ : ℝ}
    (hF : Continuous F) (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {C : Ω → H → H} {μ M η : ℝ} (hμ : 0 < μ) (h2μM : 2 * μ ≤ M)
    (hη : 0 < η) (hηM : η * M ≤ 1 / 3)
    (hB_strong : ∀ ω, IsStronglyMonotoneOperator μ (fun x ↦ F x + C ω x))
    (hB_lip : ∀ ω, LipschitzWith M.toNNReal (fun x ↦ F x + C ω x))
    {ξ ζ : ℕ → Ω → Ξ} (hsamp : IsRAINSampleSeq P Pξ ξ ζ)
    (off : ℕ)
    (hC_sm :
      let ℱ := prefixFiltration (rainInterleave ξ ζ)
        (rainInterleave_measurable hsamp.1 hsamp.2.1)
      ∀ (m : MeasurableSpace Ω) (x : Ω → H),
        ℱ (2 * off) ≤ m → StronglyMeasurable[m] x → StronglyMeasurable[m] (fun ω ↦ C ω (x ω)))
    {x₀ r : Ω → H}
    (hx₀_sm : StronglyMeasurable[prefixFiltration (rainInterleave ξ ζ)
      (rainInterleave_measurable hsamp.1 hsamp.2.1) (2 * off)] x₀)
    (hr_sm : StronglyMeasurable[prefixFiltration (rainInterleave ξ ζ)
      (rainInterleave_measurable hsamp.1 hsamp.2.1) (2 * off)] r)
    (hr_zero : ∀ ω, F (r ω) + C ω (r ω) = 0)
    (hx₀r_lp : MemLp (fun ω ↦ x₀ ω - r ω) 2 P) (K : ℕ) :
    MemLp (fun ω ↦ segIter (fun s x ↦ Fξ s x + C ω x) η (x₀ ω)
        (fun j ↦ ξ (off + j) ω) (fun j ↦ ζ (off + j) ω) K - r ω) 2 P ∧
      ∫ ω, ‖segIter (fun s x ↦ Fξ s x + C ω x) η (x₀ ω)
          (fun j ↦ ξ (off + j) ω) (fun j ↦ ζ (off + j) ω) K - r ω‖ ^ 2 ∂P ≤
        (1 - (4 / 3) * η * μ) ^ K * ∫ ω, ‖x₀ ω - r ω‖ ^ 2 ∂P +
          (15 * η * σ ^ 2) / (8 * μ) := by
  have hm := memLp_segIter_sub hF hor hμ.le h2μM hη hηM hB_strong hB_lip hsamp off hC_sm
    hx₀_sm hr_sm hr_zero hx₀r_lp K
  refine ⟨hm.1, hm.2.trans ?_⟩
  set q := 1 - (4 / 3) * η * μ
  have hq0 : 0 ≤ q := by dsimp [q]; nlinarith
  have hq1 : q < 1 := by dsimp [q]; nlinarith [mul_pos hη hμ]
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hsum : ∑ j ∈ Finset.range K, q ^ j ≤ 1 / (1 - q) := by
    have hmul : (∑ j ∈ Finset.range K, q ^ j) * (1 - q) = 1 - q ^ K := geom_sum_mul_neg q K
    have hle1 : 1 - q ^ K ≤ 1 := by linarith [pow_nonneg hq0 K]
    exact (le_div_iff₀ h1q).mpr (by linarith)
  have hvar : (∑ j ∈ Finset.range K, q ^ j) * ((5 / 2) * η ^ 2 * σ ^ 2) ≤
      (15 * η * σ ^ 2) / (8 * μ) := by
    have hmul := mul_le_mul_of_nonneg_right hsum (by positivity : 0 ≤ (5 / 2) * η ^ 2 * σ ^ 2)
    refine hmul.trans_eq ?_
    dsimp [q]
    field_simp [hμ.ne', hη.ne']
    ring
  linarith [hm.2]

end SEGContraction

end SEGSubroutine

end Papers.arxiv_2609_35631
