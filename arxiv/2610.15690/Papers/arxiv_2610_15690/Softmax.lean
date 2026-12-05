module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanjie Dong, "Notes on Uniform Policy Score
   Bounds and Lipschitz Continuity for Truncated Gaussian, Product Cauchy, Boltzmann, and
   Softmax Policies", arXiv:2610.15690 (v1), https://arxiv.org/abs/2610.15690v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15690.Regularity

/-!
# Finite-Action Softmax Policies with Linear Logits: Score Bounds and Lipschitz Continuity

This module formalizes Section 5 of Yanjie Dong, *"Notes on Uniform Policy Score Bounds and
Lipschitz Continuity for Truncated Gaussian, Product Cauchy, Boltzmann, and Softmax Policies"*
(`arXiv:2610.15690v1`).

Given a finite action set $\mathcal{A}$ (modeled by a `Fintype` `α`), a state feature map
$\phi : \mathcal{S} \to \mathbb{R}^d$ with $\lVert \phi(s) \rVert_2 \le B$, temperature $\tau > 0$,
and parameter matrix $W \in \mathbb{R}^{K \times d}$, the linear-logit softmax policy assigns
probabilities
$$
p_i = \pi_W(i \mid s) = \frac{\exp((W\phi(s))_i / \tau)}{\sum_{j=1}^K \exp((W\phi(s))_j / \tau)}.
$$
Exploiting the simplex geometry $\lVert e_a - p \rVert_2 \le \sqrt{2}$ and the sharp Popoviciu
spectral-norm bound $\lVert \mathrm{diag}(p) - p p^\top \rVert_{\mathrm{op}} \le 1/2$ on the
softmax Jacobian yields action-count-independent regularity constants
$R_\pi = \sqrt{2} B / \tau$ and $L_\pi = B^2 / (2 \tau^2)$.

## Main declarations

- **Finite-action linear-logit softmax policy**: `softmaxNormalizer`, `softmaxProb`,
  `softmaxProbVec`, `sum_softmaxProb`, `softmaxProb_le_one`.
- **Simplex distance and softmax Jacobian bounds**: `norm_sq_single_sub_prob_eq`,
  `norm_sq_single_sub_prob_le_two_mul_sq`, `norm_sq_single_sub_prob_le_two`,
  `norm_single_sub_prob_le_sqrt_two`, `softmaxJacobian`, `isSymm_softmaxJacobian`,
  `inner_softmaxJacobian_self`, `abs_sub_coord_le_sqrt_two_mul_norm`,
  `inner_softmaxJacobian_self_le`, `norm_softmaxJacobian_toEuclideanLin_le`,
  `l2_opNorm_softmaxJacobian_le`.
- **Softmax score, Fréchet derivative, and regularity**: `softmaxScoreFormula`,
  `hasFrobeniusGradAt_log_softmaxProb`, `policyScore_softmaxProb`, `softmaxRadius`,
  `softmaxLipschitzConst`, `nuclearNorm_softmaxScore_le`, `nuclearNorm_policyScore_softmax_le`,
  `hasFDerivAt_softmaxScoreFormula`, `nuclearNorm_fderiv_softmaxScoreFormula_le`,
  `nuclearNorm_softmaxScore_sub_le`, `nuclearNorm_policyScore_softmax_sub_le`,
  `satisfiesScoreRegularity_softmax`, `softmax_score_regularity`.
- **Section 5 specializations and sharpness witnesses**:
  - Single-action ($K = 1$) zero-score specialization: `softmaxProb_eq_one_of_unique`,
    `softmaxScoreFormula_eq_zero_of_unique`, `policyScore_softmaxProb_eq_zero_of_unique`,
    `satisfiesScoreRegularity_softmax_unique`.
  - Two-logit ($\mathcal{A} = \mathrm{Fin}\ 2$) Jacobian eigenvalue $1/2$ attainment:
    `softmaxJacobian_two_free_logits_eigenvector`, `l2_opNorm_softmaxJacobian_two_free_logits`.
  - Single free binary logit specialization: `binaryLogitProb`, `binaryLogitPolicy`,
    `binaryLogitScore`, `hasEuclideanGradAt_log_binaryLogitPolicy`,
    `euclideanGrad_log_binaryLogitPolicy`, `hasFDerivAt_binaryLogitScore`,
    `norm_binaryLogitScore_le`, `norm_binaryLogitScore_sub_le`, `binaryLogitScore_regularity`.
  - Direct $K$-logit specialization ($d = 1$, $\phi = 1$, $B = 1$):
    `satisfiesScoreRegularity_directLogitSoftmax`,
    `norm_colVec_policyScore_directLogitSoftmax_le`,
    `norm_colVec_policyScore_directLogitSoftmax_sub_le`.

## Source correspondence

- Section 5 (`\section{Finite-action softmax with linear logits}`, lines 514–608):
  - Softmax probability distribution (`\label{eq:softmax-density}`, Equation (31)):
    `softmaxNormalizer`, `softmaxProb`, `softmaxProbVec`.
  - Proposition 4:
    - Closed-form score (`\label{eq:softmax-score}`, Equation (32)): `softmaxScoreFormula`,
      `policyScore_softmaxProb`.
    - Regularity constants (`\label{eq:softmax-constants}`, Equation (33)): `softmaxRadius`,
      `softmaxLipschitzConst`, `satisfiesScoreRegularity_softmax`, `softmax_score_regularity`.
    - $K = 1$ zero-score remark (lines 541–542): `policyScore_softmaxProb_eq_zero_of_unique`,
      `satisfiesScoreRegularity_softmax_unique`.
    - Simplex norm bound $\lVert e_a - p \rVert_2^2 \le 2(1 - p_a)^2 \le 2$ (lines 546–551):
      `norm_sq_single_sub_prob_eq`, `norm_sq_single_sub_prob_le_two_mul_sq`,
      `norm_sq_single_sub_prob_le_two`, `norm_single_sub_prob_le_sqrt_two`.
    - Softmax Jacobian $\mathrm{diag}(p) - p p^\top$ (`\label{eq:softmax-jacobian}`,
      Equation (34)): `softmaxJacobian`, `inner_softmaxJacobian_self`.
    - Jacobian quadratic-form and spectral-norm bound (`\label{eq:softmax-jacobian-bound}`,
      Equation (35)): `inner_softmaxJacobian_self_nonneg`, `inner_softmaxJacobian_self_le`,
      `norm_softmaxJacobian_toEuclideanLin_le`, `l2_opNorm_softmaxJacobian_le`,
      `softmaxJacobian_quadratic_and_opNorm_bounds`.
    - Score directional derivative and nuclear-norm bound (lines 570–581):
      `hasFDerivAt_softmaxScoreFormula`, `nuclearNorm_fderiv_softmaxScoreFormula_le`.
  - Two-logit eigenvalue $1/2$ attainment at $p = (1/2, 1/2)$ (lines 587–588):
    `softmaxJacobian_two_free_logits_eigenvector`, `l2_opNorm_softmaxJacobian_two_free_logits`.
  - Single free binary logit constants $R_\pi = B/\tau$, $L_\pi = B^2/(4\tau^2)$
    (`\label{eq:binary-constants}`, Equation (36), lines 590–604): `binaryLogitProb`,
    `binaryLogitPolicy`, `binaryLogitScore`, `hasEuclideanGradAt_log_binaryLogitPolicy`,
    `hasFDerivAt_binaryLogitScore`, `norm_binaryLogitScore_le`, `norm_binaryLogitScore_sub_le`,
    `binaryLogitScore_regularity`.
  - Direct $K$-logit specialization ($d = 1$, $\phi = 1$, $B = 1$, lines 605–607):
    `satisfiesScoreRegularity_directLogitSoftmax`,
    `norm_colVec_policyScore_directLogitSoftmax_le`,
    `norm_colVec_policyScore_directLogitSoftmax_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Matrix InnerProductSpace RealInnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2610_15690

/-! ### 1. Finite-Action Linear-Logit Softmax Policy -/

section SoftmaxPolicy

variable {S_state α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq κ]

/-- The softmax partition function (normalizer)
`Z_W(s) = \sum_{j \in \mathcal{A}} \exp((W \phi(s))_j / \tau)` for temperature `τ`, state feature
map `φ : S_state → EuclideanSpace ℝ κ`, and parameter matrix `W : Matrix α κ ℝ`. -/
noncomputable def softmaxNormalizer
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix α κ ℝ) (s : S_state) : ℝ :=
  ∑ j : α, Real.exp (W.toEuclideanLin (φ s) j / τ)

/-- Definitional expansion of `softmaxNormalizer`. -/
theorem softmaxNormalizer_def
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix α κ ℝ) (s : S_state) :
    softmaxNormalizer τ φ W s = ∑ j : α, Real.exp (W.toEuclideanLin (φ s) j / τ) := rfl

/-- The softmax normalizer is always nonnegative. -/
theorem softmaxNormalizer_nonneg
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix α κ ℝ) (s : S_state) :
    0 ≤ softmaxNormalizer τ φ W s :=
  Finset.sum_nonneg fun j _ ↦ (Real.exp_pos (W.toEuclideanLin (φ s) j / τ)).le

/-- On a nonempty finite action space, the softmax normalizer is strictly positive. -/
theorem softmaxNormalizer_pos [Nonempty α]
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix α κ ℝ) (s : S_state) :
    0 < softmaxNormalizer τ φ W s :=
  Finset.sum_pos (fun j _ ↦ Real.exp_pos (W.toEuclideanLin (φ s) j / τ)) Finset.univ_nonempty

/-- On a nonempty finite action space, the softmax normalizer is nonzero. -/
theorem softmaxNormalizer_ne_zero [Nonempty α]
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix α κ ℝ) (s : S_state) :
    softmaxNormalizer τ φ W s ≠ 0 :=
  (softmaxNormalizer_pos τ φ W s).ne'

/-- The finite-action linear-logit softmax probability
`\pi_W(i \mid s) = \exp((W \phi(s))_i / \tau) / \sum_{j} \exp((W \phi(s))_j / \tau)`. -/
noncomputable def softmaxProb
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix α κ ℝ) (s : S_state) (i : α) : ℝ :=
  Real.exp (W.toEuclideanLin (φ s) i / τ) / softmaxNormalizer τ φ W s

/-- Definitional expansion of `softmaxProb`. -/
theorem softmaxProb_def
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix α κ ℝ) (s : S_state) (i : α) :
    softmaxProb τ φ W s i =
      Real.exp (W.toEuclideanLin (φ s) i / τ) / softmaxNormalizer τ φ W s := rfl

/-- Each softmax probability is nonnegative. -/
theorem softmaxProb_nonneg
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix α κ ℝ) (s : S_state) (i : α) :
    0 ≤ softmaxProb τ φ W s i :=
  div_nonneg (Real.exp_pos _).le (softmaxNormalizer_nonneg τ φ W s)

/-- On a nonempty finite action space, each softmax probability is strictly positive. -/
theorem softmaxProb_pos [Nonempty α]
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix α κ ℝ) (s : S_state) (i : α) :
    0 < softmaxProb τ φ W s i :=
  div_pos (Real.exp_pos _) (softmaxNormalizer_pos τ φ W s)

/-- On a nonempty finite action space, each softmax probability is nonzero. -/
theorem softmaxProb_ne_zero [Nonempty α]
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix α κ ℝ) (s : S_state) (i : α) :
    softmaxProb τ φ W s i ≠ 0 :=
  (softmaxProb_pos τ φ W s i).ne'

/-- The softmax probabilities sum to `1` over a nonempty finite action space. -/
@[simp, grind =] theorem sum_softmaxProb [Nonempty α]
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix α κ ℝ) (s : S_state) :
    ∑ i : α, softmaxProb τ φ W s i = 1 := by
  simp only [softmaxProb_def, ← Finset.sum_div]
  exact div_self (softmaxNormalizer_ne_zero τ φ W s)

/-- Each softmax probability is at most `1`. -/
theorem softmaxProb_le_one [Nonempty α]
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix α κ ℝ) (s : S_state) (i : α) :
    softmaxProb τ φ W s i ≤ 1 := by
  rw [← sum_softmaxProb τ φ W s]
  exact Finset.single_le_sum (fun j _ ↦ softmaxProb_nonneg τ φ W s j) (Finset.mem_univ i)

/-- The softmax probability vector `p = (\pi_W(i \mid s))_{i \in \mathcal{A}}` viewed in
`EuclideanSpace ℝ α`. -/
noncomputable def softmaxProbVec
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix α κ ℝ) (s : S_state) :
    EuclideanSpace ℝ α :=
  WithLp.toLp 2 (softmaxProb τ φ W s)

/-- Definitional expansion of `softmaxProbVec`. -/
theorem softmaxProbVec_def
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix α κ ℝ) (s : S_state) :
    softmaxProbVec τ φ W s = WithLp.toLp 2 (softmaxProb τ φ W s) := rfl

/-- Coordinate evaluation of `softmaxProbVec`. -/
@[simp, grind =] theorem softmaxProbVec_apply
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix α κ ℝ) (s : S_state) (i : α) :
    softmaxProbVec τ φ W s i = softmaxProb τ φ W s i := rfl

end SoftmaxPolicy

/-! ### 2. Simplex Distance Bound and Softmax Jacobian -/

section SimplexAndJacobian

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
private lemma sum_sq_le_sq_sum {s : Finset α} {p : α → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) :
    ∑ i ∈ s, p i ^ 2 ≤ (∑ i ∈ s, p i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hx_nn : 0 ≤ p x := hp x (Finset.mem_insert_self x s)
    have hs_nn : ∀ i ∈ s, 0 ≤ p i := fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ s, p i := Finset.sum_nonneg hs_nn
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    calc
      p x ^ 2 + ∑ i ∈ s, p i ^ 2 ≤ p x ^ 2 + (∑ i ∈ s, p i) ^ 2 :=
        add_le_add_right (ih hs_nn) (p x ^ 2)
      _ ≤ (p x + ∑ i ∈ s, p i) ^ 2 := by nlinarith

/-- For any vector `p : α → ℝ` and coordinate `a : α`,
`\lVert e_a - p \rVert_2^2 = (1 - p_a)^2 + \sum_{i \ne a} p_i^2`. -/
theorem norm_sq_single_sub_prob_eq (p : α → ℝ) (a : α) :
    ‖EuclideanSpace.single a (1 : ℝ) - WithLp.toLp 2 p‖ ^ 2 =
      (1 - p a) ^ 2 + ∑ i ∈ Finset.univ.erase a, p i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
  congr 1
  · simp [sq]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hia : i ≠ a := Finset.ne_of_mem_erase hi
    simp [hia, sq]

omit [DecidableEq α] in
private lemma prob_le_one {p : α → ℝ} (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : α, p i = 1) (a : α) :
    p a ≤ 1 := by
  rw [← hp_sum]; exact Finset.single_le_sum (fun i _ ↦ hp_nn i) (Finset.mem_univ a)

/-- For a probability vector `p : α → ℝ`, `\sum_{i \ne a} p_i^2 \le (1 - p_a)^2`. -/
theorem sum_erase_sq_le_one_sub_sq {p : α → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : α, p i = 1) (a : α) :
    ∑ i ∈ Finset.univ.erase a, p i ^ 2 ≤ (1 - p a) ^ 2 := by
  have herase_sum : ∑ i ∈ Finset.univ.erase a, p i = 1 - p a := by
    linarith [Finset.add_sum_erase Finset.univ p (Finset.mem_univ a)]
  rw [← herase_sum]; exact sum_sq_le_sq_sum fun i _ ↦ hp_nn i

/-- First simplex distance inequality: for any probability vector `p : α → ℝ`,
`\lVert e_a - p \rVert_2^2 \le 2 (1 - p_a)^2`. -/
theorem norm_sq_single_sub_prob_le_two_mul_sq {p : α → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : α, p i = 1) (a : α) :
    ‖EuclideanSpace.single a (1 : ℝ) - WithLp.toLp 2 p‖ ^ 2 ≤ 2 * (1 - p a) ^ 2 := by
  rw [norm_sq_single_sub_prob_eq]; linarith [sum_erase_sq_le_one_sub_sq hp_nn hp_sum a]

/-- Second simplex distance inequality: for any probability vector `p : α → ℝ`,
`\lVert e_a - p \rVert_2^2 \le 2`. -/
theorem norm_sq_single_sub_prob_le_two {p : α → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : α, p i = 1) (a : α) :
    ‖EuclideanSpace.single a (1 : ℝ) - WithLp.toLp 2 p‖ ^ 2 ≤ 2 := by
  have hsq_le : (1 - p a) ^ 2 ≤ 1 := by nlinarith [hp_nn a, prob_le_one hp_nn hp_sum a]
  exact (norm_sq_single_sub_prob_le_two_mul_sq hp_nn hp_sum a).trans (by linarith)

/-- Euclidean simplex distance bound: for any probability vector `p : α → ℝ`,
`\lVert e_a - p \rVert_2 \le \sqrt{2}`. -/
theorem norm_single_sub_prob_le_sqrt_two {p : α → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : α, p i = 1) (a : α) :
    ‖EuclideanSpace.single a (1 : ℝ) - WithLp.toLp 2 p‖ ≤ Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (norm_sq_single_sub_prob_le_two hp_nn hp_sum a)

/-- Specialization of `norm_single_sub_prob_le_sqrt_two` to `softmaxProbVec`. -/
theorem norm_single_sub_softmaxProbVec_le_sqrt_two {S_state κ : Type*}
    [Nonempty α] [Fintype κ] [DecidableEq κ]
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix α κ ℝ) (s : S_state) (a : α) :
    ‖EuclideanSpace.single a (1 : ℝ) - softmaxProbVec τ φ W s‖ ≤ Real.sqrt 2 :=
  norm_single_sub_prob_le_sqrt_two (softmaxProb_nonneg τ φ W s) (sum_softmaxProb τ φ W s) a

omit [Fintype α] in
/-- The softmax Jacobian matrix `\mathrm{diag}(p) - p p^\top : Matrix α α ℝ` of `p` with respect to
the scaled logits. -/
def softmaxJacobian (p : α → ℝ) : Matrix α α ℝ := Matrix.diagonal p - Matrix.vecMulVec p p

omit [Fintype α] in
/-- Definitional expansion of `softmaxJacobian`. -/
theorem softmaxJacobian_def (p : α → ℝ) :
    softmaxJacobian p = Matrix.diagonal p - Matrix.vecMulVec p p := rfl

omit [Fintype α] in
/-- Entrywise formula for `softmaxJacobian`. -/
@[simp, grind =] theorem softmaxJacobian_apply (p : α → ℝ) (i j : α) :
    softmaxJacobian p i j = (if i = j then p i else 0) - p i * p j := by
  simp [softmaxJacobian, Matrix.diagonal, Matrix.vecMulVec_apply]

omit [Fintype α] in
/-- The softmax Jacobian matrix `\mathrm{diag}(p) - p p^\top` is symmetric. -/
theorem isSymm_softmaxJacobian (p : α → ℝ) : (softmaxJacobian p).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, softmaxJacobian_apply]
  by_cases h : i = j
  · subst h; ring
  · simp [h, Ne.symm h, mul_comm]

/-- Coordinate evaluation of `(softmaxJacobian p).toEuclideanLin v`. -/
theorem softmaxJacobian_toEuclideanLin_apply (p : α → ℝ) (v : EuclideanSpace ℝ α) (i : α) :
    (softmaxJacobian p).toEuclideanLin v i = p i * v i - p i * ∑ j : α, p j * v j := by
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, softmaxJacobian_apply, sub_mul,
    Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · simp only [mul_assoc, ← Finset.mul_sum]

/-- **Variance quadratic-form identity for the softmax Jacobian**:
when `\sum_i p_i = 1`,
`v^\top (\mathrm{diag}(p) - p p^\top) v = \sum_i p_i (v_i - \sum_j p_j v_j)^2`. -/
theorem inner_softmaxJacobian_self {p : α → ℝ} (hp_sum : ∑ i : α, p i = 1)
    (v : EuclideanSpace ℝ α) :
    ⟪v, (softmaxJacobian p).toEuclideanLin v⟫_ℝ =
      ∑ i : α, p i * (v i - ∑ j : α, p j * v j) ^ 2 := by
  let m : ℝ := ∑ j : α, p j * v j
  have hm : ∑ j : α, p j * v j = m := rfl
  have h_lhs : ⟪v, (softmaxJacobian p).toEuclideanLin v⟫_ℝ =
      (∑ i : α, p i * v i ^ 2) - m ^ 2 := by
    rw [PiLp.inner_apply]
    have hstep (i : α) : (softmaxJacobian p).toEuclideanLin v i * v i =
        p i * v i ^ 2 - m * (p i * v i) := by
      rw [softmaxJacobian_toEuclideanLin_apply, hm]; ring
    simp only [RCLike.inner_apply, conj_trivial, hstep, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hm, sq]
  have h_rhs : (∑ i : α, p i * (v i - m) ^ 2) = (∑ i : α, p i * v i ^ 2) - m ^ 2 := by
    have hterm (i : α) : p i * (v i - m) ^ 2 =
        p i * v i ^ 2 - 2 * m * (p i * v i) + m ^ 2 * p i := by ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hm,
      hp_sum, mul_one]
    ring
  rw [h_lhs, h_rhs]

omit [DecidableEq α] in
/-- Squared coordinate difference bound: `(v_i - v_j)^2 \le 2 \lVert v \rVert_2^2` for all
`v : EuclideanSpace ℝ α` and `i, j : α`. -/
theorem sq_sub_coord_le_two_mul_norm_sq (v : EuclideanSpace ℝ α) (i j : α) :
    (v i - v j) ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
  classical
  by_cases hij : i = j
  · subst hij; rw [sub_self, sq, mul_zero]; exact mul_nonneg zero_le_two (sq_nonneg ‖v‖)
  · have hpair : v i ^ 2 + v j ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i, j} : Finset α))
        fun k _ _ ↦ mul_self_nonneg (v k)
      rw [Finset.sum_pair hij] at hsum
      simpa only [RCLike.inner_apply, conj_trivial, sq] using hsum
    nlinarith [sq_nonneg (v i + v j)]

omit [DecidableEq α] in
/-- Coordinate width bound: `|v_i - v_j| \le \sqrt{2} \lVert v \rVert_2` for all
`v : EuclideanSpace ℝ α` and `i, j : α`. -/
theorem abs_sub_coord_le_sqrt_two_mul_norm (v : EuclideanSpace ℝ α) (i j : α) :
    |v i - v j| ≤ Real.sqrt 2 * ‖v‖ := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg v),
    ← Real.sqrt_mul zero_le_two (‖v‖ ^ 2)]
  exact Real.sqrt_le_sqrt (sq_sub_coord_le_two_mul_norm_sq v i j)

/-- Positive-semidefiniteness of the softmax Jacobian: for any probability vector `p`,
`0 ≤ v^\top (\mathrm{diag}(p) - p p^\top) v`. -/
theorem inner_softmaxJacobian_self_nonneg {p : α → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : α, p i = 1) (v : EuclideanSpace ℝ α) :
    0 ≤ ⟪v, (softmaxJacobian p).toEuclideanLin v⟫_ℝ := by
  rw [inner_softmaxJacobian_self hp_sum]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp_nn i) (sq_nonneg _)

/-- Upper quadratic-form bound for the softmax Jacobian via Popoviciu's inequality and the
`\sqrt{2} \lVert v \rVert_2` range-width bound:
`v^\top (\mathrm{diag}(p) - p p^\top) v \le \frac{1}{2} \lVert v \rVert_2^2`. -/
theorem inner_softmaxJacobian_self_le {p : α → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : α, p i = 1) (v : EuclideanSpace ℝ α) :
    ⟪v, (softmaxJacobian p).toEuclideanLin v⟫_ℝ ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
  have hne : (Finset.univ : Finset α).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hp_sum
    norm_num at hp_sum
  let vmin : ℝ := Finset.univ.inf' hne fun i ↦ v i
  let vmax : ℝ := Finset.univ.sup' hne fun i ↦ v i
  have hv_mem (i : α) : v i ∈ Set.Icc vmin vmax :=
    ⟨Finset.inf'_le (fun j : α ↦ v j) (Finset.mem_univ i),
      Finset.le_sup' (fun j : α ↦ v j) (Finset.mem_univ i)⟩
  have hwidth_nonneg : 0 ≤ vmax - vmin :=
    sub_nonneg.mpr ((hv_mem hne.choose).1.trans (hv_mem hne.choose).2)
  have hwidth_le : vmax - vmin ≤ Real.sqrt 2 * ‖v‖ := by
    rw [sub_le_iff_le_add]
    refine Finset.sup'_le hne (fun j : α ↦ v j) fun i _ ↦ ?_
    have hmin_ge : v i - Real.sqrt 2 * ‖v‖ ≤ vmin := by
      refine Finset.le_inf' hne (fun j : α ↦ v j) fun j _ ↦ ?_
      linarith [(le_abs_self (v i - v j)).trans (abs_sub_coord_le_sqrt_two_mul_norm v i j)]
    linarith
  rw [inner_softmaxJacobian_self hp_sum]
  calc
    ∑ i : α, p i * (v i - ∑ j : α, p j * v j) ^ 2
        ≤ (vmax - vmin) ^ 2 / 4 := sum_variance_le_sq_div_four hp_nn hp_sum hv_mem
    _ ≤ (Real.sqrt 2 * ‖v‖) ^ 2 / 4 := by gcongr
    _ = (1 / 2 : ℝ) * ‖v‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]; ring

/-- Linear-map operator bound for the softmax Jacobian:
`\lVert (\mathrm{diag}(p) - p p^\top) v \rVert_2 \le \frac{1}{2} \lVert v \rVert_2`. -/
theorem norm_softmaxJacobian_toEuclideanLin_le {p : α → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : α, p i = 1) (v : EuclideanSpace ℝ α) :
    ‖(softmaxJacobian p).toEuclideanLin v‖ ≤ (1 / 2 : ℝ) * ‖v‖ :=
  norm_toEuclideanLin_le_of_quadratic_bounds (isSymm_softmaxJacobian p) (by norm_num)
    (inner_softmaxJacobian_self_nonneg hp_nn hp_sum)
    (inner_softmaxJacobian_self_le hp_nn hp_sum) v

/-- **Spectral-norm bound for the softmax Jacobian**:
`\lVert \mathrm{diag}(p) - p p^\top \rVert_{\mathrm{op}} \le 1 / 2` for every probability vector
`p : α → ℝ`. -/
theorem l2_opNorm_softmaxJacobian_le {p : α → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : α, p i = 1) :
    ‖softmaxJacobian p‖ ≤ 1 / 2 :=
  l2_opNorm_le_of_quadratic_bounds (isSymm_softmaxJacobian p) (by norm_num)
    (inner_softmaxJacobian_self_nonneg hp_nn hp_sum)
    (inner_softmaxJacobian_self_le hp_nn hp_sum)

/-- Combined quadratic-form and spectral-norm bounds for the softmax Jacobian
$\mathrm{diag}(p) - p p^\top$. -/
theorem softmaxJacobian_quadratic_and_opNorm_bounds {p : α → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : α, p i = 1) :
    (∀ v : EuclideanSpace ℝ α,
      0 ≤ ⟪v, (softmaxJacobian p).toEuclideanLin v⟫_ℝ ∧
        ⟪v, (softmaxJacobian p).toEuclideanLin v⟫_ℝ ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2) ∧
      ‖softmaxJacobian p‖ ≤ 1 / 2 :=
  ⟨fun v ↦ ⟨inner_softmaxJacobian_self_nonneg hp_nn hp_sum v,
    inner_softmaxJacobian_self_le hp_nn hp_sum v⟩,
    l2_opNorm_softmaxJacobian_le hp_nn hp_sum⟩

end SimplexAndJacobian

/-! ### 3. Softmax Score, Fréchet Derivative, and Regularity -/

section SoftmaxScoreAndRegularity

variable {S_state α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]

/-- The closed-form linear-logit softmax policy score
`S_W(s, a) = \tau^{-1} (e_a - p) \phi(s)^\top`. -/
noncomputable def softmaxScoreFormula
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix α κ ℝ) (s : S_state) (a : α) :
    Matrix α κ ℝ :=
  τ⁻¹ • rankOneMatrix (EuclideanSpace.single a 1 - softmaxProbVec τ φ W s) (φ s)

/-- Definitional expansion of `softmaxScoreFormula`. -/
theorem softmaxScoreFormula_def
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix α κ ℝ) (s : S_state) (a : α) :
    softmaxScoreFormula τ φ W s a =
      τ⁻¹ • rankOneMatrix (EuclideanSpace.single a 1 - softmaxProbVec τ φ W s) (φ s) := rfl

/-- Entrywise evaluation of `softmaxScoreFormula`. -/
@[simp, grind =] theorem softmaxScoreFormula_apply
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix α κ ℝ) (s : S_state) (a : α)
    (i : α) (j : κ) :
    softmaxScoreFormula τ φ W s a i j =
      τ⁻¹ * ((EuclideanSpace.single a (1 : ℝ) i - softmaxProb τ φ W s i) * φ s j) := rfl

/-- Uniform nuclear-score bound radius `R_\pi = \sqrt{2} B / \tau` for the linear-logit softmax
policy. -/
noncomputable def softmaxRadius (B τ : ℝ) : ℝ := Real.sqrt 2 * B / τ

/-- Definitional expansion of `softmaxRadius`. -/
theorem softmaxRadius_def (B τ : ℝ) : softmaxRadius B τ = Real.sqrt 2 * B / τ := rfl

/-- Global score Lipschitz constant `L_\pi = B^2 / (2 \tau^2)` for the linear-logit softmax policy.
-/
noncomputable def softmaxLipschitzConst (B τ : ℝ) : ℝ := B ^ 2 / (2 * τ ^ 2)

/-- Definitional expansion of `softmaxLipschitzConst`. -/
theorem softmaxLipschitzConst_def (B τ : ℝ) :
    softmaxLipschitzConst B τ = B ^ 2 / (2 * τ ^ 2) := rfl

private lemma hasFrobeniusGradAt_logit_coord
    (φs : EuclideanSpace ℝ κ) (W : Matrix α κ ℝ) (i : α) :
    HasFrobeniusGradAt (fun W' : Matrix α κ ℝ ↦ W'.toEuclideanLin φs i)
      (rankOneMatrix (EuclideanSpace.single i 1) φs) W := by
  have heq : (fun W' : Matrix α κ ℝ ↦ W'.toEuclideanLin φs i) =
      (fun W' : Matrix α κ ℝ ↦
        frobeniusInner W' (rankOneMatrix (EuclideanSpace.single i 1) φs)) := by
    ext W'; rw [frobeniusInner_rankOneMatrix_right, PiLp.inner_apply]; simp
  rw [heq]; exact hasFrobeniusGradAt_frobeniusInner_const _ W

private lemma hasFrobeniusGradAt_scaled_logit
    (τ : ℝ) (φs : EuclideanSpace ℝ κ) (W : Matrix α κ ℝ) (i : α) :
    HasFrobeniusGradAt (fun W' : Matrix α κ ℝ ↦ W'.toEuclideanLin φs i / τ)
      (τ⁻¹ • rankOneMatrix (EuclideanSpace.single i 1) φs) W :=
  (hasFrobeniusGradAt_logit_coord φs W i).div_const τ

private lemma hasFrobeniusGradAt_exp_scaled_logit
    (τ : ℝ) (φs : EuclideanSpace ℝ κ) (W : Matrix α κ ℝ) (i : α) :
    HasFrobeniusGradAt (fun W' : Matrix α κ ℝ ↦ Real.exp (W'.toEuclideanLin φs i / τ))
      (Real.exp (W.toEuclideanLin φs i / τ) •
        (τ⁻¹ • rankOneMatrix (EuclideanSpace.single i 1) φs)) W := by
  rw [hasFrobeniusGradAt_iff, frobeniusInnerCLM_smul]
  exact (Real.hasDerivAt_exp (W.toEuclideanLin φs i / τ)).comp_hasFDerivAt W
    (hasFrobeniusGradAt_scaled_logit τ φs W i)

omit [DecidableEq α] [DecidableEq κ] in
private lemma hasFrobeniusGradAt_sum {ι' : Type*} (s : Finset ι')
    {f : ι' → Matrix α κ ℝ → ℝ} {G : ι' → Matrix α κ ℝ} {W : Matrix α κ ℝ}
    (h : ∀ j ∈ s, HasFrobeniusGradAt (f j) (G j) W) :
    HasFrobeniusGradAt (fun W' ↦ ∑ j ∈ s, f j W') (∑ j ∈ s, G j) W := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using hasFrobeniusGradAt_const 0 W
  | @insert x s hx ih =>
    simpa only [Finset.sum_insert hx] using (h x (Finset.mem_insert_self x s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma hasFrobeniusGradAt_softmaxNormalizer
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix α κ ℝ) (s : S_state) :
    HasFrobeniusGradAt (fun W' : Matrix α κ ℝ ↦ softmaxNormalizer τ φ W' s)
      (∑ j : α, Real.exp (W.toEuclideanLin (φ s) j / τ) •
        (τ⁻¹ • rankOneMatrix (EuclideanSpace.single j 1) (φ s))) W :=
  hasFrobeniusGradAt_sum Finset.univ fun j _ ↦
    hasFrobeniusGradAt_exp_scaled_logit τ (φ s) W j

/-- The log softmax probability `W' ↦ Real.log (softmaxProb τ φ W' s a)` has Frobenius matrix
gradient `softmaxScoreFormula τ φ W s a` at `W`. -/
theorem hasFrobeniusGradAt_log_softmaxProb [Nonempty α]
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix α κ ℝ) (s : S_state) (a : α) :
    HasFrobeniusGradAt (fun W' : Matrix α κ ℝ ↦ Real.log (softmaxProb τ φ W' s a))
      (softmaxScoreFormula τ φ W s a) W := by
  have hlog_eq : (fun W' : Matrix α κ ℝ ↦ Real.log (softmaxProb τ φ W' s a)) =
      (fun W' : Matrix α κ ℝ ↦
        W'.toEuclideanLin (φ s) a / τ - Real.log (softmaxNormalizer τ φ W' s)) := by
    ext W'
    rw [softmaxProb_def,
      Real.log_div (Real.exp_ne_zero _) (softmaxNormalizer_ne_zero τ φ W' s), Real.log_exp]
  have hgrad_sub := (hasFrobeniusGradAt_scaled_logit τ (φ s) W a).sub
    ((hasFrobeniusGradAt_softmaxNormalizer τ φ W s).log (softmaxNormalizer_ne_zero τ φ W s))
  have hmat_eq :
      τ⁻¹ • rankOneMatrix (EuclideanSpace.single a 1) (φ s) -
        (softmaxNormalizer τ φ W s)⁻¹ •
          ∑ j : α, Real.exp (W.toEuclideanLin (φ s) j / τ) •
            (τ⁻¹ • rankOneMatrix (EuclideanSpace.single j 1) (φ s)) =
      softmaxScoreFormula τ φ W s a := by
    ext i k
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      rankOneMatrix_apply, softmaxScoreFormula_apply, softmaxProb_def, div_eq_mul_inv,
      Finset.mul_sum]
    rw [Finset.sum_eq_single i]
    · have hii : (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ α) i = 1 := by simp
      rw [hii]; ring
    · intro j _ hji
      have hij : (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ α) i = 0 := by
        simp [Ne.symm hji]
      rw [hij]; ring
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [hlog_eq, ← hmat_eq]; exact hgrad_sub

/-- **Closed-form linear-logit softmax policy score**:
`S_W(s, a) = \tau^{-1} (e_a - p) \phi(s)^\top`. -/
theorem policyScore_softmaxProb [Nonempty α] (τ : ℝ)
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix α κ ℝ) (s : S_state) (a : α) :
    policyScore (softmaxProb τ φ) W s a = softmaxScoreFormula τ φ W s a :=
  (hasFrobeniusGradAt_log_softmaxProb τ φ W s a).policyScore_eq

/-- Uniform nuclear-norm bound on `softmaxScoreFormula`: if `\lVert \phi(s) \rVert_2 \le B` and
`0 < τ`, then `\lVert S_W(s, a) \rVert_* \le \sqrt{2} B / \tau`. -/
theorem nuclearNorm_softmaxScore_le [Nonempty α] {τ B : ℝ} (hτ : 0 < τ)
    (φ : S_state → EuclideanSpace ℝ κ) (hφ : ∀ s, ‖φ s‖ ≤ B)
    (W : Matrix α κ ℝ) (s : S_state) (a : α) :
    (softmaxScoreFormula τ φ W s a).nuclearNorm ≤ softmaxRadius B τ := by
  rw [softmaxScoreFormula_def, Matrix.nuclearNorm_smul,
    abs_of_pos (inv_pos.mpr hτ), nuclearNorm_rankOneMatrix, softmaxRadius_def, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hτ.le)
  exact mul_le_mul (norm_single_sub_softmaxProbVec_le_sqrt_two τ φ W s a) (hφ s)
    (norm_nonneg (φ s)) (Real.sqrt_nonneg 2)

/-- Uniform nuclear-norm bound on `policyScore (softmaxProb τ φ)`: if
`\lVert \phi(s) \rVert_2 \le B` and `0 < τ`, then
`\lVert S_W(s, a) \rVert_* \le \sqrt{2} B / \tau`. -/
theorem nuclearNorm_policyScore_softmax_le [Nonempty α] {τ B : ℝ} (hτ : 0 < τ)
    (φ : S_state → EuclideanSpace ℝ κ) (hφ : ∀ s, ‖φ s‖ ≤ B)
    (W : Matrix α κ ℝ) (s : S_state) (a : α) :
    (policyScore (softmaxProb τ φ) W s a).nuclearNorm ≤ softmaxRadius B τ := by
  rw [policyScore_softmaxProb τ φ W s a]; exact nuclearNorm_softmaxScore_le hτ φ hφ W s a

/-- The linear-logit softmax policy satisfies the first regularity requirement
`HasUniformScoreBound` with `R_\pi = \sqrt{2} B / \tau`. -/
theorem hasUniformScoreBound_softmax [Nonempty α] {τ B : ℝ} (hτ : 0 < τ)
    (φ : S_state → EuclideanSpace ℝ κ) (hφ : ∀ s, ‖φ s‖ ≤ B) :
    HasUniformScoreBound (policyScore (softmaxProb τ φ)) (Set.univ : Set α)
      (softmaxRadius B τ) :=
  fun W s a _ ↦ nuclearNorm_policyScore_softmax_le hτ φ hφ W s a

/-- The continuous linear operator representing the Fréchet derivative of `W ↦ softmaxScoreFormula`
at `W`:
`U ↦ -\tau^{-2} (\mathrm{diag}(p) - p p^\top) U \phi(s) \phi(s)^\top`. -/
noncomputable def softmaxScoreFDerivCLM
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix α κ ℝ) (s : S_state) :
    Matrix α κ ℝ →L[ℝ] Matrix α κ ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun U ↦
        -(τ ^ 2)⁻¹ • rankOneMatrix
          ((softmaxJacobian (softmaxProb τ φ W s)).toEuclideanLin (U.toEuclideanLin (φ s)))
          (φ s)
      map_add' := fun U₁ U₂ ↦ by
        rw [map_add, LinearMap.add_apply, map_add, rankOneMatrix_add_left, smul_add]
      map_smul' := fun c U ↦ by
        rw [map_smul, LinearMap.smul_apply, map_smul, rankOneMatrix_smul_left, smul_comm,
          RingHom.id_apply] }

/-- Evaluation of `softmaxScoreFDerivCLM` in direction `U`. -/
@[simp, grind =] theorem softmaxScoreFDerivCLM_apply
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (W U : Matrix α κ ℝ) (s : S_state) :
    softmaxScoreFDerivCLM τ φ W s U =
      -(τ ^ 2)⁻¹ • rankOneMatrix
        ((softmaxJacobian (softmaxProb τ φ W s)).toEuclideanLin (U.toEuclideanLin (φ s)))
        (φ s) := rfl

private lemma frobeniusInner_softmaxScoreFormula
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (W U : Matrix α κ ℝ) (s : S_state) (i : α) :
    softmaxProb τ φ W s i * frobeniusInner (softmaxScoreFormula τ φ W s i) U =
      τ⁻¹ * (softmaxJacobian (softmaxProb τ φ W s)).toEuclideanLin (U.toEuclideanLin (φ s)) i := by
  rw [softmaxScoreFormula_def, frobeniusInner_smul_left, frobeniusInner_rankOneMatrix_left,
    inner_sub_left, softmaxJacobian_toEuclideanLin_apply]
  have h1 : ⟪EuclideanSpace.single i (1 : ℝ), U.toEuclideanLin (φ s)⟫_ℝ =
      U.toEuclideanLin (φ s) i := by rw [PiLp.inner_apply]; simp
  have h2 : ⟪softmaxProbVec τ φ W s, U.toEuclideanLin (φ s)⟫_ℝ =
      ∑ j : α, softmaxProb τ φ W s j * U.toEuclideanLin (φ s) j := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
  rw [h1, h2]; ring

private lemma hasFDerivAt_softmaxProb [Nonempty α]
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix α κ ℝ) (s : S_state) (i : α) :
    HasFDerivAt (fun W' : Matrix α κ ℝ ↦ softmaxProb τ φ W' s i)
      (softmaxProb τ φ W s i • frobeniusInnerCLM (softmaxScoreFormula τ φ W s i)) W := by
  have heq : (fun W' : Matrix α κ ℝ ↦ softmaxProb τ φ W' s i) =
      (fun W' : Matrix α κ ℝ ↦ Real.exp (Real.log (softmaxProb τ φ W' s i))) := by
    ext W'; exact (Real.exp_log (softmaxProb_pos τ φ W' s i)).symm
  rw [heq]
  have hcomp := (Real.hasDerivAt_exp (Real.log (softmaxProb τ φ W s i))).comp_hasFDerivAt W
    (hasFrobeniusGradAt_log_softmaxProb τ φ W s i)
  rwa [Real.exp_log (softmaxProb_pos τ φ W s i)] at hcomp

/-- **Fréchet derivative of the softmax score formula**:
`D_W S_W(s, a)[U] = -\tau^{-2} (\mathrm{diag}(p) - p p^\top) U \phi(s) \phi(s)^\top`. -/
theorem hasFDerivAt_softmaxScoreFormula [Nonempty α]
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix α κ ℝ) (s : S_state) (a : α) :
    HasFDerivAt (fun W' : Matrix α κ ℝ ↦ softmaxScoreFormula τ φ W' s a)
      (softmaxScoreFDerivCLM τ φ W s) W := by
  let M_i (i : α) : Matrix α κ ℝ := τ⁻¹ • rankOneMatrix (EuclideanSpace.single i (1 : ℝ)) (φ s)
  let L_i (i : α) : Matrix α κ ℝ →L[ℝ] ℝ :=
    softmaxProb τ φ W s i • frobeniusInnerCLM (softmaxScoreFormula τ φ W s i)
  have hscore_eq : (fun W' : Matrix α κ ℝ ↦ softmaxScoreFormula τ φ W' s a) =
      (fun W' : Matrix α κ ℝ ↦ M_i a - ∑ i : α, softmaxProb τ φ W' s i • M_i i) := by
    ext W' j k
    simp only [softmaxScoreFormula_apply, M_i, Matrix.sub_apply, Matrix.sum_apply,
      Matrix.smul_apply, rankOneMatrix_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · have hjj : (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ α) j = 1 := by simp
      rw [hjj]; ring
    · intro i _ hij
      have hji : (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ α) j = 0 := by
        simp [Ne.symm hij]
      rw [hji]; ring
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hsum_u (u : Finset α) : HasFDerivAt
      (fun W' : Matrix α κ ℝ ↦ ∑ i ∈ u, softmaxProb τ φ W' s i • M_i i)
      (∑ i ∈ u, (L_i i).smulRight (M_i i)) W := by
    induction u using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using hasFDerivAt_const (0 : Matrix α κ ℝ) W
    | @insert i u hi ih =>
      have hadd := ((hasFDerivAt_softmaxProb τ φ W s i).smul_const (M_i i)).add ih
      change HasFDerivAt
        (fun W' : Matrix α κ ℝ ↦
          softmaxProb τ φ W' s i • M_i i + ∑ j ∈ u, softmaxProb τ φ W' s j • M_i j)
        ((L_i i).smulRight (M_i i) + ∑ j ∈ u, (L_i j).smulRight (M_i j)) W at hadd
      simpa only [Finset.sum_insert hi] using hadd
  have hsub_deriv : HasFDerivAt
      (fun W' : Matrix α κ ℝ ↦ M_i a - ∑ i : α, softmaxProb τ φ W' s i • M_i i)
      (-(∑ i : α, (L_i i).smulRight (M_i i))) W := by
    have h0 := (hasFDerivAt_const (M_i a) W).sub (hsum_u Finset.univ)
    rwa [zero_sub] at h0
  have hclm : -(∑ i : α, (L_i i).smulRight (M_i i)) = softmaxScoreFDerivCLM τ φ W s := by
    ext U j k
    simp only [neg_apply, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, L_i, M_i,
      frobeniusInnerCLM_apply, frobeniusInner_softmaxScoreFormula, softmaxScoreFDerivCLM_apply,
      Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply, rankOneMatrix_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · have hjj : (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ α) j = 1 := by simp
      rw [hjj]; ring
    · intro i _ hij
      have hji : (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ α) j = 0 := by
        simp [Ne.symm hij]
      rw [hji]; ring
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  rw [hscore_eq, ← hclm]; exact hsub_deriv

/-- Nuclear-norm bound on the directional Fréchet derivative of the softmax score:
if `‖φ s‖ ≤ B`, then
`\lVert D_W S_W(s, a)[U] \rVert_* \le \frac{B^2}{2 \tau^2} \lVert U \rVert_{\mathrm{op}}`. -/
theorem nuclearNorm_fderiv_softmaxScoreFormula_le [Nonempty α] {B : ℝ}
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (hφ : ∀ s, ‖φ s‖ ≤ B)
    (W U : Matrix α κ ℝ) (s : S_state) :
    (softmaxScoreFDerivCLM τ φ W s U).nuclearNorm ≤ softmaxLipschitzConst B τ * ‖U‖ := by
  have hB : 0 ≤ B := (norm_nonneg (φ s)).trans (hφ s)
  rw [softmaxScoreFDerivCLM_apply, Matrix.nuclearNorm_smul, abs_neg,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg τ)), nuclearNorm_rankOneMatrix]
  have hjac :
      ‖(softmaxJacobian (softmaxProb τ φ W s)).toEuclideanLin (U.toEuclideanLin (φ s))‖ ≤
        (1 / 2 : ℝ) * ‖U.toEuclideanLin (φ s)‖ :=
    norm_softmaxJacobian_toEuclideanLin_le (softmaxProb_nonneg τ φ W s)
      (sum_softmaxProb τ φ W s) (U.toEuclideanLin (φ s))
  have hUφ : ‖U.toEuclideanLin (φ s)‖ ≤ ‖U‖ * ‖φ s‖ :=
    ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) U).le_opNorm (φ s)
  have hprod :
      ‖(softmaxJacobian (softmaxProb τ φ W s)).toEuclideanLin (U.toEuclideanLin (φ s))‖ *
          ‖φ s‖ ≤ (1 / 2 : ℝ) * B ^ 2 * ‖U‖ := by
    calc
      ‖(softmaxJacobian (softmaxProb τ φ W s)).toEuclideanLin (U.toEuclideanLin (φ s))‖ * ‖φ s‖
          ≤ ((1 / 2 : ℝ) * (‖U‖ * ‖φ s‖)) * ‖φ s‖ := by
            refine mul_le_mul (hjac.trans (mul_le_mul_of_nonneg_left hUφ (by norm_num)))
              le_rfl (norm_nonneg (φ s)) (by positivity)
      _ = (1 / 2 : ℝ) * ‖U‖ * (‖φ s‖ * ‖φ s‖) := by ring
      _ ≤ (1 / 2 : ℝ) * ‖U‖ * (B * B) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hφ s) (hφ s) (norm_nonneg (φ s)) hB) (by positivity)
      _ = (1 / 2 : ℝ) * B ^ 2 * ‖U‖ := by ring
  calc
    (τ ^ 2)⁻¹ *
        (‖(softmaxJacobian (softmaxProb τ φ W s)).toEuclideanLin (U.toEuclideanLin (φ s))‖ *
          ‖φ s‖)
        ≤ (τ ^ 2)⁻¹ * ((1 / 2 : ℝ) * B ^ 2 * ‖U‖) :=
          mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr (sq_nonneg τ))
    _ = softmaxLipschitzConst B τ * ‖U‖ := by rw [softmaxLipschitzConst_def]; ring

/-- Global nuclear-to-operator Lipschitz continuity of `softmaxScoreFormula`:
`\lVert S_W(s, a) - S_{W'}(s, a) \rVert_* \le
\frac{B^2}{2 \tau^2} \lVert W - W' \rVert_{\mathrm{op}}`. -/
theorem nuclearNorm_softmaxScore_sub_le [Nonempty α] {B : ℝ}
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (hφ : ∀ s, ‖φ s‖ ≤ B)
    (W W' : Matrix α κ ℝ) (s : S_state) (a : α) :
    (softmaxScoreFormula τ φ W s a - softmaxScoreFormula τ φ W' s a).nuclearNorm ≤
      softmaxLipschitzConst B τ * ‖W - W'‖ := by
  have hL : 0 ≤ softmaxLipschitzConst B τ :=
    div_nonneg (sq_nonneg B) (mul_nonneg zero_le_two (sq_nonneg τ))
  exact nuclearNorm_sub_le_of_hasFDerivAt_le hL
    (fun Z ↦ hasFDerivAt_softmaxScoreFormula τ φ Z s a)
    (fun Z U ↦ nuclearNorm_fderiv_softmaxScoreFormula_le τ φ hφ Z U s) W W'

/-- Global nuclear-to-operator Lipschitz continuity of `policyScore (softmaxProb τ φ)`:
`\lVert S_W(s, a) - S_{W'}(s, a) \rVert_* \le
\frac{B^2}{2 \tau^2} \lVert W - W' \rVert_{\mathrm{op}}`. -/
theorem nuclearNorm_policyScore_softmax_sub_le [Nonempty α] {B : ℝ} (τ : ℝ)
    (φ : S_state → EuclideanSpace ℝ κ) (hφ : ∀ s, ‖φ s‖ ≤ B)
    (W W' : Matrix α κ ℝ) (s : S_state) (a : α) :
    (policyScore (softmaxProb τ φ) W s a - policyScore (softmaxProb τ φ) W' s a).nuclearNorm ≤
      softmaxLipschitzConst B τ * ‖W - W'‖ := by
  rw [policyScore_softmaxProb τ φ W s a, policyScore_softmaxProb τ φ W' s a]
  exact nuclearNorm_softmaxScore_sub_le τ φ hφ W W' s a

/-- The linear-logit softmax policy satisfies the second regularity requirement
`HasScoreLipschitz` with `L_\pi = B^2 / (2 \tau^2)`. -/
theorem hasScoreLipschitz_softmax [Nonempty α] {B : ℝ} (τ : ℝ)
    (φ : S_state → EuclideanSpace ℝ κ) (hφ : ∀ s, ‖φ s‖ ≤ B) :
    HasScoreLipschitz (policyScore (softmaxProb τ φ)) (Set.univ : Set α)
      (softmaxLipschitzConst B τ) :=
  fun W W' s a _ ↦ nuclearNorm_policyScore_softmax_sub_le τ φ hφ W W' s a

/-- **Linear-logit softmax score regularity**:
when `\lVert \phi(s) \rVert_2 \le B` for all `s` and `0 < τ`, the finite-action linear-logit
softmax policy satisfies both regularity requirements on `Set.univ` with
`R_\pi = \sqrt{2} B / \tau` and `L_\pi = B^2 / (2 \tau^2)`. -/
theorem satisfiesScoreRegularity_softmax [Nonempty α] {τ B : ℝ} (hτ : 0 < τ)
    (φ : S_state → EuclideanSpace ℝ κ) (hφ : ∀ s, ‖φ s‖ ≤ B) :
    SatisfiesScoreRegularity (policyScore (softmaxProb τ φ)) (Set.univ : Set α)
      (softmaxRadius B τ) (softmaxLipschitzConst B τ) :=
  ⟨hasUniformScoreBound_softmax hτ φ hφ, hasScoreLipschitz_softmax τ φ hφ⟩

/-- Full statement of linear-logit softmax score formula and regularity:
closed-form policy score `S_W(s, a) = \tau^{-1} (e_a - p) \phi(s)^\top` together with
uniform nuclear-score bound `R_\pi = \sqrt{2} B / \tau` and global nuclear-to-operator score
Lipschitz constant `L_\pi = B^2 / (2 \tau^2)`. -/
theorem softmax_score_regularity [Nonempty α] {τ B : ℝ} (hτ : 0 < τ)
    (φ : S_state → EuclideanSpace ℝ κ) (hφ : ∀ s, ‖φ s‖ ≤ B) :
    (∀ (W : Matrix α κ ℝ) (s : S_state) (a : α),
      policyScore (softmaxProb τ φ) W s a = softmaxScoreFormula τ φ W s a) ∧
      SatisfiesScoreRegularity (policyScore (softmaxProb τ φ)) (Set.univ : Set α)
        (softmaxRadius B τ) (softmaxLipschitzConst B τ) :=
  ⟨policyScore_softmaxProb τ φ, satisfiesScoreRegularity_softmax hτ φ hφ⟩

end SoftmaxScoreAndRegularity

/-! ### 4. Specializations and Sharpness Witnesses -/

section SpecializationsAndSharpness

variable {S_state α κ : Type*}

/-! #### 4.1 Single-Action (`K = 1`) Zero-Score Specialization -/

/-- When the action space has a single element (`[Unique α]`), the softmax probability is
identically `1`. -/
@[simp, grind =] theorem softmaxProb_eq_one_of_unique
    [Unique α] [Fintype κ] [DecidableEq κ]
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix α κ ℝ) (s : S_state) (a : α) :
    softmaxProb τ φ W s a = 1 := by
  rw [softmaxProb_def, softmaxNormalizer_def, Fintype.sum_unique, Subsingleton.elim a default]
  exact div_self (Real.exp_ne_zero _)

/-- When `[Unique α]`, the closed-form softmax score formula is identically `0`. -/
@[simp, grind =] theorem softmaxScoreFormula_eq_zero_of_unique
    [Unique α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix α κ ℝ) (s : S_state) (a : α) :
    softmaxScoreFormula τ φ W s a = 0 := by
  ext i j; rw [Subsingleton.elim i a]; simp [softmaxScoreFormula_apply]

/-- When `[Unique α]` (`K = 1`), the softmax policy score is identically `0`. -/
@[simp, grind =] theorem policyScore_softmaxProb_eq_zero_of_unique
    [Unique α] [DecidableEq α] [Fintype κ] [DecidableEq κ] (τ : ℝ)
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix α κ ℝ) (s : S_state) (a : α) :
    policyScore (softmaxProb τ φ) W s a = 0 := by
  rw [policyScore_softmaxProb τ φ W s a, softmaxScoreFormula_eq_zero_of_unique]

/-- For `K = 1` (`[Unique α]`), the softmax policy satisfies both regularity requirements with
`R_\pi = 0` and `L_\pi = 0`. -/
theorem satisfiesScoreRegularity_softmax_unique
    [Unique α] [DecidableEq α] [Fintype κ] [DecidableEq κ] (τ : ℝ)
    (φ : S_state → EuclideanSpace ℝ κ) :
    SatisfiesScoreRegularity (policyScore (softmaxProb τ φ)) (Set.univ : Set α) 0 0 :=
  ⟨fun W s a _ ↦ by simp [policyScore_softmaxProb_eq_zero_of_unique τ],
    fun W W' s a _ ↦ by simp [policyScore_softmaxProb_eq_zero_of_unique τ]⟩

/-! #### 4.2 Two Free Logits (`α = Fin 2`) Jacobian Eigenvalue `1/2` Attainment -/

/-- The uniform binary probability distribution `p = (1/2, 1/2)` on `Fin 2`. -/
noncomputable def uniformBinaryProb : Fin 2 → ℝ := fun _ ↦ 1 / 2

/-- Definitional evaluation of `uniformBinaryProb`. -/
@[simp, grind =] theorem uniformBinaryProb_apply (i : Fin 2) :
    uniformBinaryProb i = 1 / 2 := rfl

/-- Nonnegativity of `uniformBinaryProb`. -/
theorem uniformBinaryProb_nonneg (i : Fin 2) : 0 ≤ uniformBinaryProb i := by
  simp [uniformBinaryProb]

/-- `uniformBinaryProb` sums to `1`. -/
theorem sum_uniformBinaryProb : ∑ i : Fin 2, uniformBinaryProb i = 1 := by
  simp [uniformBinaryProb]

/-- For two free logits at `p = (1/2, 1/2)`, the vector `v = (1, -1)` is an eigenvector of the
softmax Jacobian `\mathrm{diag}(p) - p p^\top` with eigenvalue `1 / 2`. -/
theorem softmaxJacobian_two_free_logits_eigenvector :
    (softmaxJacobian uniformBinaryProb).toEuclideanLin (WithLp.toLp 2 ![1, -1]) =
      (1 / 2 : ℝ) • WithLp.toLp 2 ![1, -1] := by
  ext i
  fin_cases i
  · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      softmaxJacobian_apply]
  · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      softmaxJacobian_apply]
    norm_num

/-- **Sharpness of the `1/2` softmax Jacobian spectral-norm bound**:
for two free logits (`Fin 2`) and `p = (1/2, 1/2)`,
`\lVert \mathrm{diag}(p) - p p^\top \rVert_{\mathrm{op}} = 1 / 2`. -/
theorem l2_opNorm_softmaxJacobian_two_free_logits :
    ‖softmaxJacobian uniformBinaryProb‖ = 1 / 2 := by
  refine le_antisymm
    (l2_opNorm_softmaxJacobian_le uniformBinaryProb_nonneg sum_uniformBinaryProb) ?_
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hv_sq : ‖v‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [v]; norm_num
  have hv_pos : 0 < ‖v‖ := by
    by_contra hle
    have hzero : ‖v‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg v)
    rw [hzero] at hv_sq; norm_num at hv_sq
  have hle : ‖(softmaxJacobian uniformBinaryProb).toEuclideanLin v‖ ≤
      ‖softmaxJacobian uniformBinaryProb‖ * ‖v‖ :=
    ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
      (softmaxJacobian uniformBinaryProb)).le_opNorm v
  rw [softmaxJacobian_two_free_logits_eigenvector, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hle
  exact le_of_mul_le_mul_right hle hv_pos

/-! #### 4.3 Single Free Binary Logit Specialization -/

section BinaryLogit

variable [Fintype κ]

/-- The positive-class probability
`p = \pi_w(1 \mid s) = \exp(\langle w, \phi(s) \rangle / \tau) /
(1 + \exp(\langle w, \phi(s) \rangle / \tau))`
for a single free binary logit with parameter vector `w : EuclideanSpace ℝ κ`. -/
noncomputable def binaryLogitProb
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (w : EuclideanSpace ℝ κ) (s : S_state) : ℝ :=
  Real.exp (⟪w, φ s⟫_ℝ / τ) / (1 + Real.exp (⟪w, φ s⟫_ℝ / τ))

/-- Definitional expansion of `binaryLogitProb`. -/
theorem binaryLogitProb_def
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (w : EuclideanSpace ℝ κ) (s : S_state) :
    binaryLogitProb τ φ w s =
      Real.exp (⟪w, φ s⟫_ℝ / τ) / (1 + Real.exp (⟪w, φ s⟫_ℝ / τ)) := rfl

private lemma one_add_exp_pos (x : ℝ) : 0 < 1 + Real.exp x := by linarith [Real.exp_pos x]

/-- `binaryLogitProb` is strictly positive. -/
theorem binaryLogitProb_pos
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (w : EuclideanSpace ℝ κ) (s : S_state) :
    0 < binaryLogitProb τ φ w s :=
  div_pos (Real.exp_pos _) (one_add_exp_pos _)

/-- `binaryLogitProb` is nonnegative. -/
theorem binaryLogitProb_nonneg
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (w : EuclideanSpace ℝ κ) (s : S_state) :
    0 ≤ binaryLogitProb τ φ w s :=
  (binaryLogitProb_pos τ φ w s).le

/-- Complementary probability formula:
`1 - \pi_w(1 \mid s) = \frac{1}{1 + \exp(\langle w, \phi(s) \rangle / \tau)}`. -/
theorem one_sub_binaryLogitProb
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (w : EuclideanSpace ℝ κ) (s : S_state) :
    1 - binaryLogitProb τ φ w s = 1 / (1 + Real.exp (⟪w, φ s⟫_ℝ / τ)) := by
  rw [binaryLogitProb_def]
  have hne : 1 + Real.exp (⟪w, φ s⟫_ℝ / τ) ≠ 0 := (one_add_exp_pos _).ne'
  field_simp [hne]; ring

/-- `1 - binaryLogitProb` is strictly positive. -/
theorem one_sub_binaryLogitProb_pos
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (w : EuclideanSpace ℝ κ) (s : S_state) :
    0 < 1 - binaryLogitProb τ φ w s := by
  rw [one_sub_binaryLogitProb]; exact div_pos one_pos (one_add_exp_pos _)

/-- `binaryLogitProb` is strictly less than `1`. -/
theorem binaryLogitProb_lt_one
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (w : EuclideanSpace ℝ κ) (s : S_state) :
    binaryLogitProb τ φ w s < 1 :=
  sub_pos.mp (one_sub_binaryLogitProb_pos τ φ w s)

/-- `binaryLogitProb` is at most `1`. -/
theorem binaryLogitProb_le_one
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (w : EuclideanSpace ℝ κ) (s : S_state) :
    binaryLogitProb τ φ w s ≤ 1 :=
  (binaryLogitProb_lt_one τ φ w s).le

/-- Bernoulli variance bound `p (1 - p) \le 1 / 4` for `binaryLogitProb`. -/
theorem binaryLogitProb_mul_one_sub_le_quarter
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (w : EuclideanSpace ℝ κ) (s : S_state) :
    binaryLogitProb τ φ w s * (1 - binaryLogitProb τ φ w s) ≤ 1 / 4 := by
  linarith [sq_nonneg (binaryLogitProb τ φ w s - 1 / 2)]

/-- The binary-logit policy distribution `\pi_w(y \mid s)` on `Fin 2`, with `\pi_w(1 \mid s) = p`
and `\pi_w(0 \mid s) = 1 - p`. -/
noncomputable def binaryLogitPolicy
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (w : EuclideanSpace ℝ κ) (s : S_state)
    (y : Fin 2) : ℝ :=
  if y = 1 then binaryLogitProb τ φ w s else 1 - binaryLogitProb τ φ w s

/-- Definitional expansion of `binaryLogitPolicy`. -/
theorem binaryLogitPolicy_def
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (w : EuclideanSpace ℝ κ) (s : S_state)
    (y : Fin 2) :
    binaryLogitPolicy τ φ w s y =
      if y = 1 then binaryLogitProb τ φ w s else 1 - binaryLogitProb τ φ w s := rfl

/-- Evaluation of `binaryLogitPolicy` at action `0 : Fin 2`. -/
@[simp, grind =] theorem binaryLogitPolicy_zero
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (w : EuclideanSpace ℝ κ) (s : S_state) :
    binaryLogitPolicy τ φ w s 0 = 1 - binaryLogitProb τ φ w s := rfl

/-- Evaluation of `binaryLogitPolicy` at action `1 : Fin 2`. -/
@[simp, grind =] theorem binaryLogitPolicy_one
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (w : EuclideanSpace ℝ κ) (s : S_state) :
    binaryLogitPolicy τ φ w s 1 = binaryLogitProb τ φ w s := rfl

/-- Every action has strictly positive probability under `binaryLogitPolicy`. -/
theorem binaryLogitPolicy_pos
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (w : EuclideanSpace ℝ κ) (s : S_state)
    (y : Fin 2) :
    0 < binaryLogitPolicy τ φ w s y := by
  fin_cases y
  · exact one_sub_binaryLogitProb_pos τ φ w s
  · exact binaryLogitProb_pos τ φ w s

/-- `binaryLogitPolicy` sums to `1` over `Fin 2`. -/
theorem sum_binaryLogitPolicy
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (w : EuclideanSpace ℝ κ) (s : S_state) :
    ∑ y : Fin 2, binaryLogitPolicy τ φ w s y = 1 := by
  simp [Fin.sum_univ_two]

/-- The vector score `(y - p) \phi(s) / \tau` of the single free binary logit policy. -/
noncomputable def binaryLogitScore
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (w : EuclideanSpace ℝ κ) (s : S_state)
    (y : Fin 2) : EuclideanSpace ℝ κ :=
  (((if y = 1 then (1 : ℝ) else 0) - binaryLogitProb τ φ w s) / τ) • φ s

/-- Definitional expansion of `binaryLogitScore`. -/
theorem binaryLogitScore_def
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (w : EuclideanSpace ℝ κ) (s : S_state)
    (y : Fin 2) :
    binaryLogitScore τ φ w s y =
      (((if y = 1 then (1 : ℝ) else 0) - binaryLogitProb τ φ w s) / τ) • φ s := rfl

/-- Evaluation of `binaryLogitScore` at `y = 0`. -/
@[simp, grind =] theorem binaryLogitScore_zero
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (w : EuclideanSpace ℝ κ) (s : S_state) :
    binaryLogitScore τ φ w s 0 = (-binaryLogitProb τ φ w s / τ) • φ s := by
  simp [binaryLogitScore]

/-- Evaluation of `binaryLogitScore` at `y = 1`. -/
@[simp, grind =] theorem binaryLogitScore_one
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (w : EuclideanSpace ℝ κ) (s : S_state) :
    binaryLogitScore τ φ w s 1 = ((1 - binaryLogitProb τ φ w s) / τ) • φ s := by
  simp [binaryLogitScore]

private lemma hasEuclideanGradAt_const (c : ℝ) (w : EuclideanSpace ℝ κ) :
    HasEuclideanGradAt (fun _ : EuclideanSpace ℝ κ ↦ c) 0 w := by
  rw [hasEuclideanGradAt_iff, map_zero]; exact hasFDerivAt_const c w

private lemma HasEuclideanGradAt.exp
    {g : EuclideanSpace ℝ κ → ℝ} {v w : EuclideanSpace ℝ κ}
    (h : HasEuclideanGradAt g v w) :
    HasEuclideanGradAt (fun x ↦ Real.exp (g x)) (Real.exp (g w) • v) w := by
  rw [hasEuclideanGradAt_iff, map_smul]; exact (Real.hasDerivAt_exp (g w)).comp_hasFDerivAt w h

private lemma hasEuclideanGradAt_inner_div (τ : ℝ) (φs w : EuclideanSpace ℝ κ) :
    HasEuclideanGradAt (fun w' : EuclideanSpace ℝ κ ↦ ⟪w', φs⟫_ℝ / τ) (τ⁻¹ • φs) w := by
  have h_inner : (fun w' : EuclideanSpace ℝ κ ↦ ⟪w', φs⟫_ℝ) = innerSL ℝ φs := by
    ext w'; rw [innerSL_apply_apply, real_inner_comm]
  have h1 : HasEuclideanGradAt (fun w' : EuclideanSpace ℝ κ ↦ ⟪w', φs⟫_ℝ) φs w := by
    rw [hasEuclideanGradAt_iff, h_inner]; exact (innerSL ℝ φs).hasFDerivAt
  simpa only [← div_eq_inv_mul] using h1.const_smul τ⁻¹

private lemma hasEuclideanGradAt_one_add_exp
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (w : EuclideanSpace ℝ κ) (s : S_state) :
    HasEuclideanGradAt
      (fun w' : EuclideanSpace ℝ κ ↦ 1 + Real.exp (⟪w', φ s⟫_ℝ / τ))
      (Real.exp (⟪w, φ s⟫_ℝ / τ) • (τ⁻¹ • φ s)) w := by
  have hadd := (hasEuclideanGradAt_const 1 w).add (hasEuclideanGradAt_inner_div τ (φ s) w).exp
  rwa [zero_add] at hadd

private lemma hasEuclideanGradAt_log_one_add_exp
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (w : EuclideanSpace ℝ κ) (s : S_state) :
    HasEuclideanGradAt
      (fun w' : EuclideanSpace ℝ κ ↦ Real.log (1 + Real.exp (⟪w', φ s⟫_ℝ / τ)))
      ((binaryLogitProb τ φ w s / τ) • φ s) w := by
  have hlog := (hasEuclideanGradAt_one_add_exp τ φ w s).log (one_add_exp_pos _).ne'
  have hvec :
      (1 + Real.exp (⟪w, φ s⟫_ℝ / τ))⁻¹ • (Real.exp (⟪w, φ s⟫_ℝ / τ) • (τ⁻¹ • φ s)) =
        (binaryLogitProb τ φ w s / τ) • φ s := by
    rw [smul_smul, smul_smul, binaryLogitProb_def]; congr 1; ring
  rwa [hvec] at hlog

/-- The log binary-logit policy `w' ↦ Real.log (binaryLogitPolicy τ φ w' s y)` has Euclidean
gradient `binaryLogitScore τ φ w s y = ((y - p) / \tau) \phi(s)` at `w`. -/
theorem hasEuclideanGradAt_log_binaryLogitPolicy
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (w : EuclideanSpace ℝ κ) (s : S_state)
    (y : Fin 2) :
    HasEuclideanGradAt (fun w' : EuclideanSpace ℝ κ ↦ Real.log (binaryLogitPolicy τ φ w' s y))
      (binaryLogitScore τ φ w s y) w := by
  by_cases hy : y = 0
  · subst hy
    have hlog_eq :
        (fun w' : EuclideanSpace ℝ κ ↦ Real.log (binaryLogitPolicy τ φ w' s 0)) =
          (fun w' : EuclideanSpace ℝ κ ↦ -Real.log (1 + Real.exp (⟪w', φ s⟫_ℝ / τ))) := by
      ext w'; rw [binaryLogitPolicy_zero, one_sub_binaryLogitProb, one_div, Real.log_inv]
    rw [hlog_eq, binaryLogitScore_zero]
    have hneg := (hasEuclideanGradAt_log_one_add_exp τ φ w s).neg
    rwa [← neg_smul, ← neg_div] at hneg
  · have hy1 : y = 1 := by fin_cases y <;> first | contradiction | rfl
    subst hy1
    have hlog_eq :
        (fun w' : EuclideanSpace ℝ κ ↦ Real.log (binaryLogitPolicy τ φ w' s 1)) =
          (fun w' : EuclideanSpace ℝ κ ↦
            ⟪w', φ s⟫_ℝ / τ - Real.log (1 + Real.exp (⟪w', φ s⟫_ℝ / τ))) := by
      ext w'
      rw [binaryLogitPolicy_one, binaryLogitProb_def,
        Real.log_div (Real.exp_ne_zero _) (one_add_exp_pos _).ne', Real.log_exp]
    rw [hlog_eq, binaryLogitScore_one]
    have hsub := (hasEuclideanGradAt_inner_div τ (φ s) w).sub
      (hasEuclideanGradAt_log_one_add_exp τ φ w s)
    have hvec : τ⁻¹ • φ s - (binaryLogitProb τ φ w s / τ) • φ s =
        ((1 - binaryLogitProb τ φ w s) / τ) • φ s := by rw [← sub_smul]; congr 1; ring
    rwa [hvec] at hsub

/-- Closed-form Euclidean gradient of `w' ↦ Real.log (binaryLogitPolicy τ φ w' s y)`. -/
theorem euclideanGrad_log_binaryLogitPolicy [DecidableEq κ]
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (w : EuclideanSpace ℝ κ) (s : S_state)
    (y : Fin 2) :
    euclideanGrad (fun w' : EuclideanSpace ℝ κ ↦ Real.log (binaryLogitPolicy τ φ w' s y)) w =
      binaryLogitScore τ φ w s y :=
  (hasEuclideanGradAt_log_binaryLogitPolicy τ φ w s y).euclideanGrad_eq

/-- The continuous linear operator representing the Fréchet derivative of `w ↦ binaryLogitScore`:
`u ↦ -\frac{p(1 - p)}{\tau^2} \langle \phi(s), u \rangle \phi(s)`. -/
noncomputable def binaryLogitScoreFDerivCLM
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (w : EuclideanSpace ℝ κ) (s : S_state) :
    EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ :=
  (-(binaryLogitProb τ φ w s * (1 - binaryLogitProb τ φ w s) / τ ^ 2)) •
    (innerSL ℝ (φ s)).smulRight (φ s)

/-- Evaluation of `binaryLogitScoreFDerivCLM` on direction `u`. -/
@[simp, grind =] theorem binaryLogitScoreFDerivCLM_apply
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (w u : EuclideanSpace ℝ κ) (s : S_state) :
    binaryLogitScoreFDerivCLM τ φ w s u =
      (-(binaryLogitProb τ φ w s * (1 - binaryLogitProb τ φ w s) / τ ^ 2) * ⟪φ s, u⟫_ℝ) •
        φ s := by
  simp [binaryLogitScoreFDerivCLM, smul_smul]

private lemma hasFDerivAt_binaryLogitProb
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (w : EuclideanSpace ℝ κ) (s : S_state) :
    HasFDerivAt (fun w' : EuclideanSpace ℝ κ ↦ binaryLogitProb τ φ w' s)
      ((binaryLogitProb τ φ w s * (1 - binaryLogitProb τ φ w s) / τ) • innerSL ℝ (φ s)) w := by
  have heq : (fun w' : EuclideanSpace ℝ κ ↦ binaryLogitProb τ φ w' s) =
      (fun w' : EuclideanSpace ℝ κ ↦ Real.exp (Real.log (binaryLogitPolicy τ φ w' s 1))) := by
    ext w'; rw [binaryLogitPolicy_one, Real.exp_log (binaryLogitProb_pos τ φ w' s)]
  rw [heq]
  have hcomp := (Real.hasDerivAt_exp (Real.log (binaryLogitPolicy τ φ w s 1))).comp_hasFDerivAt w
    (hasEuclideanGradAt_log_binaryLogitPolicy τ φ w s 1)
  rw [binaryLogitPolicy_one, Real.exp_log (binaryLogitProb_pos τ φ w s),
    binaryLogitScore_one, map_smul, smul_smul, ← mul_div_assoc] at hcomp
  exact hcomp

/-- **Fréchet derivative of the single free binary logit vector score**:
`D_w S_w(s, y)[u] = -\frac{p (1 - p)}{\tau^2} \langle \phi(s), u \rangle \phi(s)`. -/
theorem hasFDerivAt_binaryLogitScore
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (w : EuclideanSpace ℝ κ) (s : S_state)
    (y : Fin 2) :
    HasFDerivAt (fun w' : EuclideanSpace ℝ κ ↦ binaryLogitScore τ φ w' s y)
      (binaryLogitScoreFDerivCLM τ φ w s) w := by
  let c : ℝ := if y = 1 then (1 : ℝ) else 0
  have hsub : HasFDerivAt
      (fun w' : EuclideanSpace ℝ κ ↦ (c - binaryLogitProb τ φ w' s) / τ)
      ((-(binaryLogitProb τ φ w s * (1 - binaryLogitProb τ φ w s) / τ ^ 2)) •
        innerSL ℝ (φ s)) w := by
    have hprob : HasEuclideanGradAt (fun w' : EuclideanSpace ℝ κ ↦ binaryLogitProb τ φ w' s)
        ((binaryLogitProb τ φ w s * (1 - binaryLogitProb τ φ w s) / τ) • φ s) w := by
      rw [hasEuclideanGradAt_iff, map_smul]; exact hasFDerivAt_binaryLogitProb τ φ w s
    have h1 := ((hasEuclideanGradAt_const c w).sub hprob).const_smul τ⁻¹
    rw [hasEuclideanGradAt_iff] at h1
    have hfun : (fun x : EuclideanSpace ℝ κ ↦ τ⁻¹ * (c - binaryLogitProb τ φ x s)) =
        (fun x : EuclideanSpace ℝ κ ↦ (c - binaryLogitProb τ φ x s) / τ) := by ext x; ring
    have hclm :
        innerSL ℝ (τ⁻¹ • (0 - (binaryLogitProb τ φ w s * (1 - binaryLogitProb τ φ w s) / τ) •
          φ s)) =
        (-(binaryLogitProb τ φ w s * (1 - binaryLogitProb τ φ w s) / τ ^ 2)) •
          innerSL ℝ (φ s) := by
      rw [zero_sub, smul_neg, smul_smul, ← neg_smul, map_smul]; congr 1; ring
    rwa [hfun, hclm] at h1
  have hsmul := hsub.smul_const (φ s)
  have hclm2 :
      ((-(binaryLogitProb τ φ w s * (1 - binaryLogitProb τ φ w s) / τ ^ 2)) •
        innerSL ℝ (φ s)).smulRight (φ s) =
      binaryLogitScoreFDerivCLM τ φ w s := by ext u; simp [binaryLogitScoreFDerivCLM, smul_smul]
  rwa [hclm2] at hsmul

/-- Operator-norm bound on the derivative of the binary logit score:
if `\lVert \phi(s) \rVert_2 \le B`, then
`\lVert D_w S_w(s, y) \rVert_{\mathrm{op}} \le \frac{B^2}{4 \tau^2}`. -/
theorem opNorm_binaryLogitScoreFDerivCLM_le {B : ℝ}
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (hφ : ∀ s, ‖φ s‖ ≤ B)
    (w : EuclideanSpace ℝ κ) (s : S_state) :
    ‖binaryLogitScoreFDerivCLM τ φ w s‖ ≤ B ^ 2 / (4 * τ ^ 2) := by
  have hB : 0 ≤ B := (norm_nonneg (φ s)).trans (hφ s)
  have hL : 0 ≤ B ^ 2 / (4 * τ ^ 2) :=
    div_nonneg (sq_nonneg B) (mul_nonneg (by norm_num) (sq_nonneg τ))
  refine ContinuousLinearMap.opNorm_le_bound _ hL fun u ↦ ?_
  rw [binaryLogitScoreFDerivCLM_apply, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg]
  have hp_nn : 0 ≤ binaryLogitProb τ φ w s * (1 - binaryLogitProb τ φ w s) / τ ^ 2 :=
    div_nonneg (mul_nonneg (binaryLogitProb_nonneg τ φ w s)
      (one_sub_binaryLogitProb_pos τ φ w s).le) (sq_nonneg τ)
  rw [abs_of_nonneg hp_nn]
  have hp_le :
      binaryLogitProb τ φ w s * (1 - binaryLogitProb τ φ w s) / τ ^ 2 ≤ 1 / (4 * τ ^ 2) := by
    calc
      binaryLogitProb τ φ w s * (1 - binaryLogitProb τ φ w s) / τ ^ 2
          ≤ (1 / 4) / τ ^ 2 :=
            div_le_div_of_nonneg_right (binaryLogitProb_mul_one_sub_le_quarter τ φ w s)
              (sq_nonneg τ)
      _ = 1 / (4 * τ ^ 2) := by ring
  have hcs : |⟪φ s, u⟫_ℝ| * ‖φ s‖ ≤ B ^ 2 * ‖u‖ := by
    calc
      |⟪φ s, u⟫_ℝ| * ‖φ s‖ ≤ (‖φ s‖ * ‖u‖) * ‖φ s‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (φ s) u) (norm_nonneg (φ s))
      _ = (‖φ s‖ * ‖φ s‖) * ‖u‖ := by ring
      _ ≤ (B * B) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hφ s) (hφ s) (norm_nonneg (φ s)) hB)
          (norm_nonneg u)
      _ = B ^ 2 * ‖u‖ := by ring
  calc
    (binaryLogitProb τ φ w s * (1 - binaryLogitProb τ φ w s) / τ ^ 2) * |⟪φ s, u⟫_ℝ| * ‖φ s‖
        = (binaryLogitProb τ φ w s * (1 - binaryLogitProb τ φ w s) / τ ^ 2) *
            (|⟪φ s, u⟫_ℝ| * ‖φ s‖) := by ring
    _ ≤ (1 / (4 * τ ^ 2)) * (B ^ 2 * ‖u‖) :=
        mul_le_mul hp_le hcs (by positivity) (by positivity)
    _ = B ^ 2 / (4 * τ ^ 2) * ‖u‖ := by ring

/-- **Uniform Euclidean score bound for a single free binary logit**:
when `0 < τ` and `\lVert \phi(s) \rVert_2 \le B`,
`\lVert S_w(s, y) \rVert_2 \le B / \tau`. -/
theorem norm_binaryLogitScore_le {τ B : ℝ} (hτ : 0 < τ)
    (φ : S_state → EuclideanSpace ℝ κ) (hφ : ∀ s, ‖φ s‖ ≤ B)
    (w : EuclideanSpace ℝ κ) (s : S_state) (y : Fin 2) :
    ‖binaryLogitScore τ φ w s y‖ ≤ B / τ := by
  rw [binaryLogitScore_def, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hτ]
  have habs : |(if y = 1 then (1 : ℝ) else 0) - binaryLogitProb τ φ w s| ≤ 1 := by
    have hp0 := binaryLogitProb_nonneg τ φ w s
    have hp1 := binaryLogitProb_le_one τ φ w s
    fin_cases y <;> simp [abs_le] <;> constructor <;> linarith
  calc
    (|(if y = 1 then (1 : ℝ) else 0) - binaryLogitProb τ φ w s| / τ) * ‖φ s‖
        ≤ (1 / τ) * B :=
          mul_le_mul (div_le_div_of_nonneg_right habs hτ.le) (hφ s)
            (norm_nonneg (φ s)) (by positivity)
    _ = B / τ := one_div_mul_eq_div τ B

omit [Fintype κ] in
private lemma abs_logistic_sub_le (x y : ℝ) :
    |Real.exp x / (1 + Real.exp x) - Real.exp y / (1 + Real.exp y)| ≤ (1 / 4 : ℝ) * |x - y| := by
  let σ : ℝ → ℝ := fun t ↦ Real.exp t / (1 + Real.exp t)
  have hderiv (t : ℝ) : HasDerivAt σ (σ t * (1 - σ t)) t := by
    have hne : 1 + Real.exp t ≠ 0 := (one_add_exp_pos t).ne'
    have hq := (Real.hasDerivAt_exp t).div
      ((hasDerivAt_const t (1 : ℝ)).add (Real.hasDerivAt_exp t)) hne
    change HasDerivAt σ
      ((Real.exp t * (1 + Real.exp t) - Real.exp t * (0 + Real.exp t)) /
        (1 + Real.exp t) ^ 2) t at hq
    have hval :
        (Real.exp t * (1 + Real.exp t) - Real.exp t * (0 + Real.exp t)) / (1 + Real.exp t) ^ 2 =
          σ t * (1 - σ t) := by dsimp only [σ]; field_simp [hne]; ring
    rwa [hval] at hq
  have hdiff : Differentiable ℝ σ := fun t ↦ (hderiv t).differentiableAt
  have hbound (t : ℝ) : ‖deriv σ t‖ ≤ (1 / 4 : ℝ) := by
    rw [(hderiv t).deriv, Real.norm_eq_abs]
    have h0 : 0 ≤ σ t := div_nonneg (Real.exp_pos t).le (one_add_exp_pos t).le
    have h1 : 0 ≤ 1 - σ t := by
      have hne : 1 + Real.exp t ≠ 0 := (one_add_exp_pos t).ne'
      have heq : 1 - σ t = 1 / (1 + Real.exp t) := by dsimp only [σ]; field_simp [hne]; ring
      rw [heq]; exact div_nonneg zero_le_one (one_add_exp_pos t).le
    rw [abs_of_nonneg (mul_nonneg h0 h1)]
    linarith [sq_nonneg (σ t - 1 / 2)]
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
    (s := Set.univ) (fun t _ ↦ hdiff t) (fun t _ ↦ hbound t) convex_univ
    (Set.mem_univ y) (Set.mem_univ x)
  simpa only [σ, Real.norm_eq_abs] using hmv

/-- **Global Euclidean score Lipschitz bound for a single free binary logit**:
when `\lVert \phi(s) \rVert_2 \le B`,
`\lVert S_w(s, y) - S_{w'}(s, y) \rVert_2 \le \frac{B^2}{4 \tau^2} \lVert w - w' \rVert_2`. -/
theorem norm_binaryLogitScore_sub_le {B : ℝ}
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (hφ : ∀ s, ‖φ s‖ ≤ B)
    (w w' : EuclideanSpace ℝ κ) (s : S_state) (y : Fin 2) :
    ‖binaryLogitScore τ φ w s y - binaryLogitScore τ φ w' s y‖ ≤
      (B ^ 2 / (4 * τ ^ 2)) * ‖w - w'‖ := by
  have hB : 0 ≤ B := (norm_nonneg (φ s)).trans (hφ s)
  have hsub_eq :
      binaryLogitScore τ φ w s y - binaryLogitScore τ φ w' s y =
        ((binaryLogitProb τ φ w' s - binaryLogitProb τ φ w s) / τ) • φ s := by
    rw [binaryLogitScore_def, binaryLogitScore_def, ← sub_smul]; congr 1; ring
  rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_div, abs_sub_comm]
  have hprob_sub :
      |binaryLogitProb τ φ w s - binaryLogitProb τ φ w' s| ≤
        (1 / 4 : ℝ) * (‖w - w'‖ * ‖φ s‖ / |τ|) := by
    calc
      |binaryLogitProb τ φ w s - binaryLogitProb τ φ w' s|
          ≤ (1 / 4 : ℝ) * |⟪w, φ s⟫_ℝ / τ - ⟪w', φ s⟫_ℝ / τ| :=
            abs_logistic_sub_le (⟪w, φ s⟫_ℝ / τ) (⟪w', φ s⟫_ℝ / τ)
      _ = (1 / 4 : ℝ) * (|⟪w - w', φ s⟫_ℝ| / |τ|) := by
            rw [← sub_div, ← inner_sub_left, abs_div]
      _ ≤ (1 / 4 : ℝ) * (‖w - w'‖ * ‖φ s‖ / |τ|) := by
            gcongr; exact abs_real_inner_le_norm (w - w') (φ s)
  have hφ_sq : ‖φ s‖ * ‖φ s‖ ≤ B ^ 2 := by
    rw [sq]; exact mul_le_mul (hφ s) (hφ s) (norm_nonneg (φ s)) hB
  calc
    (|binaryLogitProb τ φ w s - binaryLogitProb τ φ w' s| / |τ|) * ‖φ s‖
        ≤ ((1 / 4 : ℝ) * (‖w - w'‖ * ‖φ s‖ / |τ|) / |τ|) * ‖φ s‖ := by gcongr
    _ = (‖φ s‖ * ‖φ s‖) / (4 * τ ^ 2) * ‖w - w'‖ := by rw [← sq_abs τ]; ring
    _ ≤ B ^ 2 / (4 * τ ^ 2) * ‖w - w'‖ := by gcongr

/-- Combined Euclidean score bound `R_\pi = B / \tau` and global Lipschitz bound
`L_\pi = B^2 / (4 \tau^2)` for the single free binary logit policy. -/
theorem binaryLogitScore_regularity {τ B : ℝ} (hτ : 0 < τ)
    (φ : S_state → EuclideanSpace ℝ κ) (hφ : ∀ s, ‖φ s‖ ≤ B) :
    (∀ (w : EuclideanSpace ℝ κ) (s : S_state) (y : Fin 2),
      ‖binaryLogitScore τ φ w s y‖ ≤ B / τ) ∧
      (∀ (w w' : EuclideanSpace ℝ κ) (s : S_state) (y : Fin 2),
        ‖binaryLogitScore τ φ w s y - binaryLogitScore τ φ w' s y‖ ≤
          (B ^ 2 / (4 * τ ^ 2)) * ‖w - w'‖) :=
  ⟨fun w s y ↦ norm_binaryLogitScore_le hτ φ hφ w s y,
    fun w w' s y ↦ norm_binaryLogitScore_sub_le τ φ hφ w w' s y⟩

end BinaryLogit

/-! #### 4.4 Direct `K`-Logit Specialization (`d = 1`, `φ = 1`, `B = 1`) -/

section DirectLogit

variable [Fintype α] [DecidableEq α] [Nonempty α]

/-- The constant unit feature map `\phi(s) = 1 \in \mathbb{R}^1` for a directly parameterized
vector of `K` logits. -/
noncomputable def directLogitFeature : S_state → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

/-- Definitional expansion of `directLogitFeature`. -/
theorem directLogitFeature_def (s : S_state) :
    directLogitFeature s = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := rfl

/-- The constant unit feature vector in `EuclideanSpace ℝ (Fin 1)` has Euclidean norm `1`. -/
@[simp, grind =] theorem norm_directLogitFeature (s : S_state) :
    ‖directLogitFeature s‖ = 1 := by
  simp [directLogitFeature]

/-- **Direct `K`-logit softmax score regularity**:
taking `d = 1` (`Fin 1`) and `\phi(s) = 1` (`B = 1`) yields uniform score bound
`R_\pi = \sqrt{2} / \tau` and global Lipschitz constant `L_\pi = 1 / (2 \tau^2)`. -/
theorem satisfiesScoreRegularity_directLogitSoftmax {τ : ℝ} (hτ : 0 < τ) :
    SatisfiesScoreRegularity
      (policyScore (softmaxProb τ (directLogitFeature : S_state → EuclideanSpace ℝ (Fin 1))))
      (Set.univ : Set α) (Real.sqrt 2 / τ) (1 / (2 * τ ^ 2)) := by
  have hreg := satisfiesScoreRegularity_softmax (α := α) hτ
    (directLogitFeature : S_state → EuclideanSpace ℝ (Fin 1))
    (fun s ↦ (norm_directLogitFeature s).le)
  have hR : softmaxRadius 1 τ = Real.sqrt 2 / τ := by simp [softmaxRadius_def]
  have hL : softmaxLipschitzConst 1 τ = 1 / (2 * τ ^ 2) := by simp [softmaxLipschitzConst_def]
  rwa [hR, hL] at hreg

/-- In the direct `K`-logit parameterization (`d = 1`), the Euclidean norm of the column score
vector `colVec (S_W(s, a))` is at most `\sqrt{2} / \tau`. -/
theorem norm_colVec_policyScore_directLogitSoftmax_le {τ : ℝ} (hτ : 0 < τ)
    (W : Matrix α (Fin 1) ℝ) (s : S_state) (a : α) :
    ‖colVec (policyScore (softmaxProb τ directLogitFeature) W s a)‖ ≤ Real.sqrt 2 / τ := by
  rw [← nuclearNorm_col_eq_norm]
  exact (satisfiesScoreRegularity_directLogitSoftmax hτ).1 W s a (Set.mem_univ a)

/-- In the direct `K`-logit parameterization (`d = 1`), both matrix norms reduce to the Euclidean
norm on `EuclideanSpace ℝ α`, giving
`\lVert \mathrm{colVec}(S_W(s, a)) - \mathrm{colVec}(S_{W'}(s, a)) \rVert_2 \le
\frac{1}{2 \tau^2} \lVert \mathrm{colVec}(W - W') \rVert_2`. -/
theorem norm_colVec_policyScore_directLogitSoftmax_sub_le {τ : ℝ} (hτ : 0 < τ)
    (W W' : Matrix α (Fin 1) ℝ) (s : S_state) (a : α) :
    ‖colVec (policyScore (softmaxProb τ directLogitFeature) W s a -
        policyScore (softmaxProb τ directLogitFeature) W' s a)‖ ≤
      (1 / (2 * τ ^ 2)) * ‖colVec (W - W')‖ := by
  rw [← nuclearNorm_col_eq_norm, ← l2_opNorm_col_eq_norm]
  exact (satisfiesScoreRegularity_directLogitSoftmax hτ).2 W W' s a (Set.mem_univ a)

end DirectLogit

end SpecializationsAndSharpness

end Papers.arxiv_2610_15690
