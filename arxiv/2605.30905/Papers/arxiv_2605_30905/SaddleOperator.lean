module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Chen, "A Unifying View of Anchoring
   via Operator-Side Tikhonov Regularization", arXiv:2605.30905,
   https://arxiv.org/abs/2605.30905v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2605_30905.Extragradient
public import Papers.arxiv_2605_30905.FixedPointExtensions
public import Papers.arxiv_2605_30905.ForwardStep
public import Papers.arxiv_2605_30905.PastExtragradient

/-!
# Bilinear Saddle-Point Operator, Unregularized Divergence, and Joint Instantiations

Formalizes the canonical bilinear minimax saddle-point / skew-symmetric operator
$F(u, v) = (v, -u)$ on the $L^2$ Hilbert product `WithLp 2 (H × H)` from `arXiv:2605.30905`
(`arXiv:2605.30905v1`), proving that $F$ is monotone, $1$-Lipschitz, skew-orthogonal, has unique
zero $(0, 0)$, fails cocoercivity and strict contractivity on every nontrivial Hilbert space, and
causes the plain forward step to strictly recede and diverge geometrically, while jointly
instantiating all regularized monotone-equation and fixed-point convergence theorems (including on
the infinite-dimensional real sequence space $\ell^2(\mathbb{N})$) under standard Lean axioms.

## Main declarations

- Bilinear saddle-point operator: `skewSaddleOp`, `inner_skewSaddleOp_self`,
  `isMonotoneOperator_skewSaddleOp`, `norm_skewSaddleOp`, `lipschitzWith_one_skewSaddleOp`,
  `skewSaddleOp_eq_zero_iff`, `not_isCocoercive_skewSaddleOp`,
  `not_contractingWith_skewSaddleOp`.
- Unregularized forward-step recession and divergence: `norm_forwardStep_skewSaddleOp`,
  `lt_norm_forwardStep_skewSaddleOp`, `norm_forwardSeq_skewSaddleOp`.
- Infinite-dimensional joint instantiations on $\ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$:
  `l2SkewSaddleAnchor`, `norm_l2SkewSaddleAnchor_eq_one`, `l2SkewSaddle_monotone_joint_bounds`,
  `l2SkewSaddle_fixedPoint_joint_bounds`.

## Source correspondence

Anchored to `{background_and_related_works.tex,me_gd_rev.tex}`
(`arXiv:2605.30905v1`):
- Saddle-point monotone operator instance and non-cocoercivity
  (`background_and_related_works.tex:48-51, 79-89`): `skewSaddleOp`,
  `isMonotoneOperator_skewSaddleOp`, `lipschitzWith_one_skewSaddleOp`,
  `not_isCocoercive_skewSaddleOp`.
- Skew-symmetric plain forward-step strict recession and divergence (`me_gd_rev.tex:19-27`):
  `inner_skewSaddleOp_self`, `norm_forwardStep_skewSaddleOp`, `lt_norm_forwardStep_skewSaddleOp`,
  `norm_forwardSeq_skewSaddleOp`.
- Joint specialization of `\label{thm:reg_forward}`, and
  `\label{prop:halpern_viscosity}` on infinite-dimensional $\ell^2(\mathbb{N})$:
  `l2SkewSaddle_monotone_joint_bounds`, `l2SkewSaddle_fixedPoint_joint_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_30905

open Filter Set
open scoped ENNReal InnerProductSpace NNReal lp

/-! ### Bilinear Saddle-Point / Skew-Symmetric Operator on `WithLp 2 (H × H)` -/

section SkewSaddle

/-- Canonical bilinear minimax saddle-point operator $F(u, v) = (v, -u)$ associated with the
bilinear convex-concave Lagrangian $\mathcal{L}(u, v) = \langle u, v \rangle$ on
`WithLp 2 (H × H)`. -/
def skewSaddleOp (H : Type*) [AddCommGroup H] (z : WithLp 2 (H × H)) : WithLp 2 (H × H) :=
  WithLp.toLp 2 (z.snd, -z.fst)

theorem skewSaddleOp_def (H : Type*) [AddCommGroup H] :
    skewSaddleOp H = fun z : WithLp 2 (H × H) ↦ WithLp.toLp 2 (z.snd, -z.fst) := by rfl

@[simp, grind =]
theorem skewSaddleOp_apply (H : Type*) [AddCommGroup H] (z : WithLp 2 (H × H)) :
    skewSaddleOp H z = WithLp.toLp 2 (z.snd, -z.fst) := by rfl

/-- The origin $0 = (0, 0)$ is a zero of `skewSaddleOp`. -/
theorem skewSaddleOp_zero (H : Type*) [AddCommGroup H] :
    skewSaddleOp H 0 = 0 := by
  apply WithLp.ofLp_injective
  ext <;> simp [skewSaddleOp_apply]

/-- Additivity of `skewSaddleOp` under subtraction: $F(x) - F(y) = F(x - y)$. -/
theorem skewSaddleOp_sub (H : Type*) [AddCommGroup H] (x y : WithLp 2 (H × H)) :
    skewSaddleOp H x - skewSaddleOp H y = skewSaddleOp H (x - y) := by
  apply WithLp.ofLp_injective
  ext
  · simp only [skewSaddleOp_apply, WithLp.ofLp_sub, WithLp.ofLp_toLp, Prod.fst_sub, WithLp.sub_snd]
  · simp only [skewSaddleOp_apply, WithLp.ofLp_sub, WithLp.ofLp_toLp, Prod.snd_sub, WithLp.sub_fst]
    abel

section Normed

variable {H : Type*} [NormedAddCommGroup H]

/-- Norm-preserving isometry property $\|F(z)\| = \|z\|$ of `skewSaddleOp`. -/
theorem norm_skewSaddleOp (z : WithLp 2 (H × H)) :
    ‖skewSaddleOp H z‖ = ‖z‖ := by
  have hsq : ‖skewSaddleOp H z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp only [skewSaddleOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, norm_neg]
    ring
  nlinarith [norm_nonneg (skewSaddleOp H z), norm_nonneg z]

/-- `skewSaddleOp` is $1$-Lipschitz (nonexpansive) on `WithLp 2 (H × H)`. -/
theorem lipschitzWith_one_skewSaddleOp :
    LipschitzWith 1 (skewSaddleOp H) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, skewSaddleOp_sub, norm_skewSaddleOp]

/-- The unique zero of `skewSaddleOp` is the saddle point $0 = (0, 0)$. -/
theorem skewSaddleOp_eq_zero_iff {z : WithLp 2 (H × H)} :
    skewSaddleOp H z = 0 ↔ z = 0 := by
  rw [← norm_eq_zero, norm_skewSaddleOp, norm_eq_zero]

/-- On any nontrivial normed group, `skewSaddleOp` is nonexpansive with fixed point $0$
but is not a contraction for any factor $K$. -/
theorem not_contractingWith_skewSaddleOp [Nontrivial H] (K : ℝ≥0) :
    ¬ ContractingWith K (skewSaddleOp H) := by
  rintro ⟨hK_lt, hLip⟩
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  set z : WithLp 2 (H × H) := WithLp.toLp 2 (u, 0)
  have hz_ne : z ≠ 0 := by
    intro hz0
    exact hu (congrArg (fun w : WithLp 2 (H × H) ↦ w.ofLp.1) hz0)
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hd := hLip.dist_le_mul z 0
  rw [dist_eq_norm, dist_eq_norm, skewSaddleOp_zero, sub_zero, sub_zero, norm_skewSaddleOp] at hd
  have hK_real : (K : ℝ) < 1 := by exact_mod_cast hK_lt
  nlinarith

end Normed

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Skew-orthogonality $\langle F(z), z \rangle = 0$ of `skewSaddleOp` at every point. -/
theorem inner_skewSaddleOp_self (z : WithLp 2 (H × H)) :
    ⟪skewSaddleOp H z, z⟫_ℝ = 0 := by
  rw [WithLp.prod_inner_apply]
  simp only [skewSaddleOp_apply, WithLp.ofLp_toLp, WithLp.ofLp_fst, WithLp.ofLp_snd,
    inner_neg_left, real_inner_comm z.snd z.fst]
  ring

/-- The bilinear saddle-point operator `skewSaddleOp` is monotone on `WithLp 2 (H × H)`. -/
theorem isMonotoneOperator_skewSaddleOp :
    IsMonotoneOperator (skewSaddleOp H) := by
  intro x y
  rw [skewSaddleOp_sub, inner_skewSaddleOp_self]

/-- On any nontrivial inner product space, `skewSaddleOp` is not $\beta$-cocoercive for any
$\beta > 0$, confirming that the monotone-equation theorems cover genuinely non-cocoercive saddle
operators. -/
theorem not_isCocoercive_skewSaddleOp [Nontrivial H] {β : ℝ} (hβ : 0 < β) :
    ¬ IsCocoercive β (skewSaddleOp H) := by
  intro hco
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  set z : WithLp 2 (H × H) := WithLp.toLp 2 (u, 0)
  have hz_ne : z ≠ 0 := by
    intro hz0
    exact hu (congrArg (fun w : WithLp 2 (H × H) ↦ w.ofLp.1) hz0)
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hineq := hco z 0
  rw [skewSaddleOp_zero, sub_zero, sub_zero, inner_skewSaddleOp_self, norm_skewSaddleOp] at hineq
  have hpos : 0 < β * ‖z‖ ^ 2 := mul_pos hβ (sq_pos_of_pos hnorm_pos)
  linarith

/-- Exact step-norm amplification $\|z - \eta F(z)\| = \sqrt{1 + \eta^2} \|z\|$ of the plain
unregularized forward step on `skewSaddleOp`. -/
theorem norm_forwardStep_skewSaddleOp (η : ℝ) (z : WithLp 2 (H × H)) :
    ‖forwardStep (skewSaddleOp H) η z‖ = Real.sqrt (1 + η ^ 2) * ‖z‖ := by
  have hsq : ‖forwardStep (skewSaddleOp H) η z‖ ^ 2 = (Real.sqrt (1 + η ^ 2) * ‖z‖) ^ 2 := by
    rw [norm_forwardStep_sq_of_inner_zero (inner_skewSaddleOp_self z) η, norm_skewSaddleOp,
      mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hrhs_nn : 0 ≤ Real.sqrt (1 + η ^ 2) * ‖z‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  nlinarith [norm_nonneg (forwardStep (skewSaddleOp H) η z)]

/-- Strict recession of the plain forward step on `skewSaddleOp`: for every $z \ne 0$ and
$\eta \ne 0$, $\|z\| < \|z - \eta F(z)\|$. -/
theorem lt_norm_forwardStep_skewSaddleOp {η : ℝ} (hη : η ≠ 0)
    {z : WithLp 2 (H × H)} (hz : z ≠ 0) :
    ‖z‖ < ‖forwardStep (skewSaddleOp H) η z‖ := by
  rw [norm_forwardStep_skewSaddleOp]
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hgt1 : 1 < Real.sqrt (1 + η ^ 2) := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith [sq_pos_of_ne_zero hη])
  nlinarith

/-- Geometric norm growth $\|x_k\| = (1 + \eta^2)^{k/2} \|z_0\|$ along the constant-step
unregularized forward sequence on `skewSaddleOp`. -/
theorem norm_forwardSeq_skewSaddleOp (η : ℝ) (z₀ : WithLp 2 (H × H)) (k : ℕ) :
    ‖forwardSeq (skewSaddleOp H) (fun _ : ℕ ↦ η) z₀ k‖ =
      (Real.sqrt (1 + η ^ 2)) ^ k * ‖z₀‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [forwardSeq_succ, norm_forwardStep_skewSaddleOp, ih]
    ring

end InnerProduct

end SkewSaddle

/-! ### Unconditional Infinite-Dimensional Joint Instantiations on $\ell^2(\mathbb{N})$ -/

section InfiniteDimInstantiation

/-- Infinite-dimensional real sequence Hilbert space $\ell^2(\mathbb{N})$. -/
abbrev RealL2Seq : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- Unit-norm anchor $(e_0, 0)$ in `WithLp 2 (RealL2Seq × RealL2Seq)`. -/
noncomputable def l2SkewSaddleAnchor : WithLp 2 (RealL2Seq × RealL2Seq) :=
  WithLp.toLp 2 (lp.single 2 (0 : ℕ) (1 : ℝ), 0)

theorem l2SkewSaddleAnchor_def :
    l2SkewSaddleAnchor = WithLp.toLp 2 (lp.single 2 (0 : ℕ) (1 : ℝ), 0) := by rfl

/-- The anchor `l2SkewSaddleAnchor` has unit anchored radius $\|z_0 - 0\| = 1 > 0$. -/
theorem norm_l2SkewSaddleAnchor_eq_one :
    ‖l2SkewSaddleAnchor‖ = 1 := by
  have hsq : ‖l2SkewSaddleAnchor‖ ^ 2 = 1 := by
    rw [l2SkewSaddleAnchor_def, WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_zero,
      lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
    norm_num
  nlinarith [norm_nonneg l2SkewSaddleAnchor]

private lemma nontrivial_realL2Seq : Nontrivial RealL2Seq := by
  refine ⟨lp.single 2 (0 : ℕ) (1 : ℝ), 0, fun h ↦ ?_⟩
  have hn : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1‖ = ‖(0 : RealL2Seq)‖ := congrArg norm h
  rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, norm_zero] at hn
  norm_num at hn

/-- Joint infinite-dimensional instantiation of the regularized monotone-equation theorems on the
non-cocoercive bilinear saddle operator `skewSaddleOp RealL2Seq` with unit-norm anchor: plain
forward step strictly recedes, regularized zeros exist uniquely, and `regForwardSeq`,
`regExtragradientSeq`, and `regPastExtragradientSeq` satisfy their $O(1 / \sqrt{k})$ and $O(1 / k)$
residual bounds simultaneously. -/
theorem l2SkewSaddle_monotone_joint_bounds :
    let F := skewSaddleOp RealL2Seq
    let z₀ := l2SkewSaddleAnchor
    ¬ IsCocoercive 1 F ∧
    ‖z₀‖ < ‖forwardStep F 1 z₀‖ ∧
    (∃! z : WithLp 2 (RealL2Seq × RealL2Seq), regMonotoneOp F z₀ (1 / 8) z = 0) ∧
    (∀ k : ℕ, 1 ≤ k →
      operatorResidual F (regForwardSeq F z₀ (regForwardEta 1) regForwardDelta k) ≤
        24 / Real.sqrt ((k : ℝ) + 3)) ∧
    (∀ k : ℕ, 1 ≤ k →
      operatorResidual F (regExtragradientSeq F z₀ (1 / 8) regExtragradientDelta k) ≤
        128 / ((k : ℝ) + 31)) ∧
    (∀ k : ℕ, 1 ≤ k →
      operatorResidual F
          (regPastExtragradientSeq F z₀ z₀ (1 / 8) regPastExtragradientDelta k) ≤
        256 / ((k : ℝ) + 63)) := by
  have hNontriv : Nontrivial RealL2Seq := nontrivial_realL2Seq
  have hz₀_norm : ‖l2SkewSaddleAnchor - (0 : WithLp 2 (RealL2Seq × RealL2Seq))‖ = 1 := by
    rw [sub_zero, norm_l2SkewSaddleAnchor_eq_one]
  have hz₀_ne : l2SkewSaddleAnchor ≠ 0 := by
    intro h0
    have hnorm := norm_l2SkewSaddleAnchor_eq_one
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  have hMono := isMonotoneOperator_skewSaddleOp (H := RealL2Seq)
  have hLip := lipschitzWith_one_skewSaddleOp (H := RealL2Seq)
  have hZero : skewSaddleOp RealL2Seq 0 = 0 := skewSaddleOp_zero RealL2Seq
  refine ⟨not_isCocoercive_skewSaddleOp one_pos,
    lt_norm_forwardStep_skewSaddleOp one_ne_zero hz₀_ne,
    existsUnique_regMonotoneOp_eq_zero hMono hLip l2SkewSaddleAnchor (by norm_num),
    fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have h := operatorResidual_regForwardSeq_le zero_lt_one hMono hLip l2SkewSaddleAnchor hZero hk
    simpa only [NNReal.coe_one, hz₀_norm, mul_one] using h
  · have h := operatorResidual_regExtragradientSeq_le
      zero_lt_one hMono hLip l2SkewSaddleAnchor hZero hk
    simpa only [NNReal.coe_one, hz₀_norm, mul_one] using h
  · have h := operatorResidual_regPastExtragradientSeq_le
      zero_lt_one hMono hLip l2SkewSaddleAnchor hZero hk
    simpa only [NNReal.coe_one, hz₀_norm, mul_one] using h

/-- Joint infinite-dimensional instantiation of the Halpern, episodic Halpern, and viscosity
Halpern residual theorems on the non-contractive nonexpansive rotation `skewSaddleOp RealL2Seq`
with nontrivial affine contraction $g(z) = \frac{1}{2} z + \frac{1}{2} z_0$. -/
theorem l2SkewSaddle_fixedPoint_joint_bounds :
    let T := skewSaddleOp RealL2Seq
    let z₀ := l2SkewSaddleAnchor
    let g : WithLp 2 (RealL2Seq × RealL2Seq) → WithLp 2 (RealL2Seq × RealL2Seq) :=
      fun z ↦ (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z₀
    (∀ K : ℝ≥0, ¬ ContractingWith K T) ∧
    (∀ k : ℕ, 1 ≤ k → fixedPointResidual T (halpernSeq T z₀ halpernDelta k) ≤ 8 / ((k : ℝ) + 1)) ∧
    (∀ K : ℕ, 1 ≤ K →
      ‖episodicHalpernSeq T z₀ episodicDelta episodicSteps K -
          T (episodicHalpernSeq T z₀ episodicDelta episodicSteps K)‖ ≤
        12 * (2 : ℝ) ^ (-(K : ℤ))) ∧
    (∀ k : ℕ, 1 ≤ k →
      fixedPointResidual T (viscosityHalpernSeq T g z₀ (viscosityDelta (1 / 2)) k) ≤
        8 / ((1 / 2 : ℝ) * (k : ℝ) + 3 / 2)) := by
  have hNontriv : Nontrivial RealL2Seq := nontrivial_realL2Seq
  have hT : LipschitzWith 1 (skewSaddleOp RealL2Seq) := lipschitzWith_one_skewSaddleOp
  have hFix : (0 : WithLp 2 (RealL2Seq × RealL2Seq)) ∈
      Function.fixedPoints (skewSaddleOp RealL2Seq) := skewSaddleOp_zero RealL2Seq
  have hz₀_norm : ‖l2SkewSaddleAnchor - (0 : WithLp 2 (RealL2Seq × RealL2Seq))‖ = 1 := by
    rw [sub_zero, norm_l2SkewSaddleAnchor_eq_one]
  set g : WithLp 2 (RealL2Seq × RealL2Seq) → WithLp 2 (RealL2Seq × RealL2Seq) :=
    fun z ↦ (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • l2SkewSaddleAnchor
  have hg : ContractingWith (Real.toNNReal (1 - (1 / 2 : ℝ))) g := by
    have hnn : (0 : ℝ) ≤ 1 - 1 / 2 := by norm_num
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    · change ((Real.toNNReal (1 - (1 / 2 : ℝ)) : ℝ≥0) : ℝ) < 1
      rw [Real.coe_toNNReal _ hnn]; norm_num
    · rw [Real.coe_toNNReal _ hnn, dist_eq_norm, dist_eq_norm]
      dsimp only [g]
      rw [add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith [norm_nonneg (x - y)]
  have hg0 : ‖g 0 - 0‖ / (1 / 2 : ℝ) = 1 := by
    dsimp only [g]
    rw [smul_zero, zero_add, sub_zero, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), norm_l2SkewSaddleAnchor_eq_one]
    norm_num
  refine ⟨not_contractingWith_skewSaddleOp, fun k hk ↦ ?_, fun K hK ↦ ?_, fun k hk ↦ ?_⟩
  · have h := fixedPointResidual_halpernSeq_le hT l2SkewSaddleAnchor hFix hk
    simpa only [hz₀_norm, mul_one] using h
  · have h := norm_sub_episodicHalpernSeq_le hT l2SkewSaddleAnchor hFix hK
    simpa only [hz₀_norm, mul_one] using h
  · have h := fixedPointResidual_viscosityHalpernSeq_le
      hT (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      hg l2SkewSaddleAnchor hFix hk
    rw [hz₀_norm, hg0, max_self, mul_one,
      show (1 / 2 : ℝ) * (k : ℝ) + 2 - 1 / 2 = (1 / 2 : ℝ) * (k : ℝ) + 3 / 2 by ring] at h
    exact h

end InfiniteDimInstantiation

end Papers.arxiv_2605_30905
