module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Ben Basat, Michael Mitzenmacher, Shay
   Vargaftik, "TORQUE: Optimizing What (not) to Quantize Before and After Rotation",
   arXiv:2609.36032, https://arxiv.org/abs/2609.36032. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ran Ben Basat, Michael Mitzenmacher,
Shay Vargaftik, "TORQUE: Optimizing What (not) to Quantize Before and After Rotation",
arXiv:2609.36032 (v1), https://arxiv.org/abs/2609.36032.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2609.36032/README.md.
-/
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2609_36032.PreRotation

/-!
# Expected Bit Budget, Joint Parameter Optimization, and Implementation Variants

This module formalizes the expected storage bit budget, the joint two-stage parameter
selection problem and its one-count-per-pair reduction, alternative dimension/index/entropy
coding variants, and magnitude-bucket interval pruning for TORQUE
(arXiv:2609.36032v1, Sections 2.2–2.3, Section 3, Appendix B, and Appendix D).

* **Retained scalar cost and expected bit budget (Section 2.2, Equations 3–4)**:
  `retainedScalarCost` ($L = v + p$), `blockPostScalarCost`
  ($v_{\mathrm{post}} + p_{\mathrm{block}}/q$),
  `postRotationBitCost` ($T(c,s) = d[p_d(c)L_{\mathrm{post}} + (1 - p_d(c))s]$),
  `expectedBitCost` ($\mathcal{B}(k,c,s) = k L_{\mathrm{pre}} + T(c,s)$), and
  `exactRetentionBitCost` ($k L_{\mathrm{pre}}$ when $\rho_k = 0$), together with the equivalence
  between block-level and coordinate-level post-rotation expected bit costs when $q \mid d$.
* **Joint optimization and one-count-per-pair reduction (Section 2.3, Equation 5)**:
  `jointObjective` ($\rho_k(x)\,\epsilon(c,s)$), `IsFeasibleChoice` ($k \le d$ and
  $\mathcal{B}(k,c,s) \le d b$), baseline dominance over post-rotation-only ($k = 0$) and
  unretained ($k = 0, c = \infty$) candidates, and `maxFeasibleK`
  ($k_{\max}(c,s) = \min\{d, \lfloor(d b - T(c,s)) / L_{\mathrm{pre}}\rfloor\}$), with the
  exact characterization `isFeasibleChoice_iff_le_maxFeasibleK` and optimality theorem
  `jointObjective_maxFeasibleK_le`.
* **Alternative implementation choices and Gaussian-model entropy rate (Appendix B, Equation 7)**:
  `reducedDimBitCost` and `reducedDimObjective` for reduced rotation dimension $m = d - k$;
  `fixedIndexBits` ($\lceil \log_2 n \rceil$), `gapIndexBits` ($\lceil \log_2(d - k + 1) \rceil$),
  and `enumerativeSubsetBits` ($\lceil \log_2 \binom{m/q}{r} \rceil$); and `binaryEntropyBits`
  ($H(\pi) = -\pi \log_2 \pi - (1-\pi)\log_2(1-\pi)$) with `gaussianBlockRate`
  ($b_G(c,s) = H(\pi)/q + v\pi + (1-\pi)s$) and `gaussianTwoStageBitCost`.
* **Magnitude-bucket interval bounds and candidate pruning (Appendix D)**:
  `bucket_sum_sq_mem_Icc`, `multi_bucket_residualVec_sq_mem_Icc`,
  `bucket_objective_mem_Icc`, the ten-coordinate numerical benchmark
  `bucket_ten_coords_example`, and `candidate_pruning_of_upper_lt_lower`.

## Main declarations

* `Papers.«arxiv-2609.36032».retainedScalarCost`, `Papers.«arxiv-2609.36032».blockPostScalarCost`:
  per-scalar and per-coordinate block retention bit costs (Equation 3).
* `Papers.«arxiv-2609.36032».postRotationBitCost`, `Papers.«arxiv-2609.36032».expectedBitCost`,
  `Papers.«arxiv-2609.36032».exactRetentionBitCost`: post-rotation expected bit cost $T(c,s)$,
  two-stage expected bit budget $\mathcal{B}(k,c,s)$ (Equation 4), and zero-residual bit cost.
* `Papers.«arxiv-2609.36032».jointObjective`, `Papers.«arxiv-2609.36032».IsFeasibleChoice`,
  `Papers.«arxiv-2609.36032».maxFeasibleK`: joint parameter selection objective
  $\rho_k \epsilon(c,s)$ (Equation 5), budget feasibility predicate, and closed-form largest
  feasible pre-rotation count $k_{\max}(c,s)$.
* `Papers.«arxiv-2609.36032».isFeasibleChoice_iff_le_maxFeasibleK`,
  `Papers.«arxiv-2609.36032».isFeasibleChoice_maxFeasibleK`,
  `Papers.«arxiv-2609.36032».jointObjective_maxFeasibleK_le`: exact feasibility characterization
  and optimality of $k_{\max}(c,s)$ for fixed $(c,s)$.
* `Papers.«arxiv-2609.36032».reducedDimBitCost`, `Papers.«arxiv-2609.36032».reducedDimObjective`:
  expected bit budget and objective when retained coordinates are removed before rotation
  ($m = d - k$).
* `Papers.«arxiv-2609.36032».fixedIndexBits`, `Papers.«arxiv-2609.36032».gapIndexBits`,
  `Papers.«arxiv-2609.36032».enumerativeSubsetBits`: index bit widths for fixed-width, gap, and
  enumerative subset encodings.
* `Papers.«arxiv-2609.36032».binaryEntropyBits`, `Papers.«arxiv-2609.36032».gaussianBlockRate`,
  `Papers.«arxiv-2609.36032».gaussianTwoStageBitCost`: binary Shannon entropy $H(\pi)$ in bits and
  the Gaussian-model per-coordinate and two-stage bit rates (Equation 7).
* `Papers.«arxiv-2609.36032».bucket_sum_sq_mem_Icc`,
  `Papers.«arxiv-2609.36032».multi_bucket_residualVec_sq_mem_Icc`,
  `Papers.«arxiv-2609.36032».multi_bucket_objective_mem_Icc`,
  `Papers.«arxiv-2609.36032».multi_bucket_jointObjective_mem_Icc`,
  `Papers.«arxiv-2609.36032».bucket_ten_coords_example`,
  `Papers.«arxiv-2609.36032».candidate_pruning_of_upper_lt_lower`: magnitude-bucket interval
  bounds and candidate pruning rule.

## Source correspondence

* `\label{eq:retained-cost}` (Section 2.2, Equation 3; Section 3, line 451; Appendix B, line 735):
  `Papers.«arxiv-2609.36032».retainedScalarCost`,
  `Papers.«arxiv-2609.36032».blockPostScalarCost`,
  `Papers.«arxiv-2609.36032».mul_blockPostScalarCost`.
* `\label{eq:joint-rate}` (Section 2.2, Equation 4, lines 343–356):
  `Papers.«arxiv-2609.36032».postRotationBitCost`,
  `Papers.«arxiv-2609.36032».expectedBitCost`,
  `Papers.«arxiv-2609.36032».exactRetentionBitCost`,
  `Papers.«arxiv-2609.36032».block_postRotationBitCost_eq`.
* `\label{sec:torque:subsec:opt_sol}` and `\label{eq:joint-selector}` (Section 2.3, Equation 5,
  lines 392–426; Appendix A, line 709):
  `Papers.«arxiv-2609.36032».jointObjective`,
  `Papers.«arxiv-2609.36032».IsFeasibleChoice`,
  `Papers.«arxiv-2609.36032».jointObjective_le_postRotationOnly_baseline`,
  `Papers.«arxiv-2609.36032».jointObjective_le_unretained_baseline`,
  `Papers.«arxiv-2609.36032».maxFeasibleK`,
  `Papers.«arxiv-2609.36032».isFeasibleChoice_iff_le_maxFeasibleK`,
  `Papers.«arxiv-2609.36032».not_isFeasibleChoice_of_lt_postRotationBitCost`,
  `Papers.«arxiv-2609.36032».isFeasibleChoice_maxFeasibleK`,
  `Papers.«arxiv-2609.36032».jointObjective_maxFeasibleK_le`.
* `\label{app:implementation}` and `\label{eq:gaussian-rate}` (Appendix B, Equation 7,
  lines 717–760):
  `Papers.«arxiv-2609.36032».reducedDimBitCost`,
  `Papers.«arxiv-2609.36032».reducedDimObjective`,
  `Papers.«arxiv-2609.36032».fixedIndexBits`,
  `Papers.«arxiv-2609.36032».gapIndexBits`,
  `Papers.«arxiv-2609.36032».gapIndexBits_le_fixedIndexBits`,
  `Papers.«arxiv-2609.36032».enumerativeSubsetBits`,
  `Papers.«arxiv-2609.36032».choose_le_two_pow_enumerativeSubsetBits`,
  `Papers.«arxiv-2609.36032».binaryEntropyBits`,
  `Papers.«arxiv-2609.36032».gaussianBlockRate`,
  `Papers.«arxiv-2609.36032».gaussianTwoStageBitCost`.
* `\label{app:local-runtime}` (Appendix D, lines 867–881):
  `Papers.«arxiv-2609.36032».bucket_sum_sq_mem_Icc`,
  `Papers.«arxiv-2609.36032».multi_bucket_residualVec_sq_mem_Icc`,
  `Papers.«arxiv-2609.36032».multi_bucket_objective_mem_Icc`,
  `Papers.«arxiv-2609.36032».multi_bucket_jointObjective_mem_Icc`,
  `Papers.«arxiv-2609.36032».bucket_ten_coords_example`,
  `Papers.«arxiv-2609.36032».candidate_pruning_of_upper_lt_lower`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_36032

/-! ### Storing Retained Values and Expected Bit Budget (Section 2.2, Equations 3–4) -/

section BitBudget

/-- The total storage cost in bits per retained scalar (Equation 3, `\label{eq:retained-cost}`):
$L_{\mathrm{pre}} = v_{\mathrm{pre}} + p_{\mathrm{pre}}$ before rotation and
$L_{\mathrm{post}} = v_{\mathrm{post}} + p_{\mathrm{post}}$ after rotation, where $v$ is the value
bit cost and $p$ is the position index bit cost. -/
def retainedScalarCost (v p : ℝ) : ℝ :=
  v + p

@[simp, grind =]
theorem retainedScalarCost_def (v p : ℝ) :
    retainedScalarCost v p = v + p := by
  rfl

/-- If the value and index bit costs are nonnegative, the per-scalar retention cost is
nonnegative. -/
theorem retainedScalarCost_nonneg {v p : ℝ} (hv : 0 ≤ v) (hp : 0 ≤ p) :
    0 ≤ retainedScalarCost v p := by
  rw [retainedScalarCost_def]
  linarith

/-- If the value bit cost is strictly positive and the index bit cost is nonnegative, the
per-scalar retention cost is strictly positive. -/
theorem retainedScalarCost_pos {v p : ℝ} (hv : 0 < v) (hp : 0 ≤ p) :
    0 < retainedScalarCost v p := by
  rw [retainedScalarCost_def]
  linarith

/-- The post-rotation storage cost per retained coordinate for vector quantization with block size
$q$ (Section 2.2, line 354 and Appendix B, line 735): each retained block of $q$ coordinates shares
a single block index of $p_{\mathrm{block}}$ bits, giving an amortized index cost of
$p_{\mathrm{block}} / q$ bits per coordinate and total per-coordinate cost
$L_{\mathrm{post}} = v_{\mathrm{post}} + p_{\mathrm{block}} / q$. -/
noncomputable def blockPostScalarCost (vPost pBlock : ℝ) (q : ℕ) : ℝ :=
  retainedScalarCost vPost (pBlock / (q : ℝ))

theorem blockPostScalarCost_def (vPost pBlock : ℝ) (q : ℕ) :
    blockPostScalarCost vPost pBlock q = retainedScalarCost vPost (pBlock / (q : ℝ)) := by
  rfl

@[simp, grind =]
theorem blockPostScalarCost_eq (vPost pBlock : ℝ) (q : ℕ) :
    blockPostScalarCost vPost pBlock q = vPost + pBlock / (q : ℝ) := by
  rfl

/-- Multiplying the per-coordinate block retention cost `blockPostScalarCost` by a nonzero block
size $q$ recovers the total per-block retention cost $q v_{\mathrm{post}} + p_{\mathrm{block}}$
(Section 3, line 451). -/
theorem mul_blockPostScalarCost (vPost pBlock : ℝ) {q : ℕ} (hq : q ≠ 0) :
    (q : ℝ) * blockPostScalarCost vPost pBlock q = (q : ℝ) * vPost + pBlock := by
  have hq_real : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  rw [blockPostScalarCost_eq, mul_add, mul_div_cancel₀ _ hq_real]

/-- The expected post-rotation storage bit cost
$T(c,s) = d \big[p_d(c) L_{\mathrm{post}} + (1 - p_d(c)) s\big]$ (Section 2.2, Equation 4 and
Section 2.3, line 412), where $d$ is the rotation dimension, $p_d(c)$ (`pRet`) is the expected
fraction of coordinates retained after rotation, $L_{\mathrm{post}}$ is the per-coordinate retention
cost after rotation, and $s$ is the per-coordinate inlier quantizer bit allocation. -/
def postRotationBitCost (d : ℕ) (pRet Lpost s : ℝ) : ℝ :=
  (d : ℝ) * (pRet * Lpost + (1 - pRet) * s)

theorem postRotationBitCost_def (d : ℕ) (pRet Lpost s : ℝ) :
    postRotationBitCost d pRet Lpost s = (d : ℝ) * (pRet * Lpost + (1 - pRet) * s) := by
  rfl

@[simp, grind =]
theorem postRotationBitCost_zero_dim (pRet Lpost s : ℝ) :
    postRotationBitCost 0 pRet Lpost s = 0 := by
  simp [postRotationBitCost_def]

/-- When no coordinates are retained after rotation ($c = \infty$, so $p_d(\infty) = 0$), the
expected post-rotation bit cost reduces to $d s$. -/
@[simp, grind =]
theorem postRotationBitCost_no_retention (d : ℕ) (Lpost s : ℝ) :
    postRotationBitCost d 0 Lpost s = (d : ℝ) * s := by
  rw [postRotationBitCost_def]
  ring

/-- When all coordinates are retained after rotation ($p_d(c) = 1$), the expected post-rotation bit
cost equals $d L_{\mathrm{post}}$. -/
@[simp, grind =]
theorem postRotationBitCost_full_retention (d : ℕ) (Lpost s : ℝ) :
    postRotationBitCost d 1 Lpost s = (d : ℝ) * Lpost := by
  rw [postRotationBitCost_def]
  ring

/-- For a valid retention probability $0 \le p_{\mathrm{ret}} \le 1$ and nonnegative costs
$L_{\mathrm{post}}, s \ge 0$, the expected post-rotation bit cost is nonnegative. -/
theorem postRotationBitCost_nonneg (d : ℕ) {pRet Lpost s : ℝ}
    (hp₀ : 0 ≤ pRet) (hp₁ : pRet ≤ 1) (hL : 0 ≤ Lpost) (hs : 0 ≤ s) :
    0 ≤ postRotationBitCost d pRet Lpost s := by
  rw [postRotationBitCost_def]
  refine mul_nonneg (Nat.cast_nonneg d) (add_nonneg (mul_nonneg hp₀ hL) ?_)
  exact mul_nonneg (sub_nonneg.mpr hp₁) hs

/-- The expected total number of stored bits (Equation 4, `\label{eq:joint-rate}`):
$\mathcal{B}(k,c,s) = k L_{\mathrm{pre}} + d \big[p_d(c) L_{\mathrm{post}} + (1 - p_d(c)) s\big]$.
-/
def expectedBitCost (d k : ℕ) (Lpre pRet Lpost s : ℝ) : ℝ :=
  (k : ℝ) * Lpre + postRotationBitCost d pRet Lpost s

theorem expectedBitCost_def (d k : ℕ) (Lpre pRet Lpost s : ℝ) :
    expectedBitCost d k Lpre pRet Lpost s =
      (k : ℝ) * Lpre + postRotationBitCost d pRet Lpost s := by
  rfl

/-- Expanded formula for the expected bit budget $\mathcal{B}(k,c,s)$ matching Equation (4). -/
theorem expectedBitCost_eq (d k : ℕ) (Lpre pRet Lpost s : ℝ) :
    expectedBitCost d k Lpre pRet Lpost s =
      (k : ℝ) * Lpre + (d : ℝ) * (pRet * Lpost + (1 - pRet) * s) := by
  rfl

/-- With no pre-rotation coordinate retention ($k = 0$), the expected bit budget reduces to the
post-rotation bit cost $T(c,s)$. -/
@[simp, grind =]
theorem expectedBitCost_zero_k (d : ℕ) (Lpre pRet Lpost s : ℝ) :
    expectedBitCost d 0 Lpre pRet Lpost s = postRotationBitCost d pRet Lpost s := by
  simp [expectedBitCost_def]

/-- With no post-rotation retention ($c = \infty \implies p_d(\infty) = 0$), the expected bit budget
equals $k L_{\mathrm{pre}} + d s$. -/
@[simp, grind =]
theorem expectedBitCost_no_post_retention (d k : ℕ) (Lpre Lpost s : ℝ) :
    expectedBitCost d k Lpre 0 Lpost s = (k : ℝ) * Lpre + (d : ℝ) * s := by
  simp [expectedBitCost_def]

/-- When $L_{\mathrm{pre}} \ge 0$, the expected bit budget $\mathcal{B}(k,c,s)$ is nondecreasing in
the pre-rotation retention count $k$. -/
theorem expectedBitCost_mono_k (d : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {Lpre : ℝ} (hL : 0 ≤ Lpre)
    (pRet Lpost s : ℝ) :
    expectedBitCost d k₁ Lpre pRet Lpost s ≤ expectedBitCost d k₂ Lpre pRet Lpost s := by
  rw [expectedBitCost_def, expectedBitCost_def]
  have hk_real : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hk
  linarith [mul_le_mul_of_nonneg_right hk_real hL]

/-- The deterministic bit cost $\mathcal{B} = k L_{\mathrm{pre}}$ used when $\rho_k = 0$ so that the
remaining vector vanishes and rotation/quantization are skipped (Section 2.2, line 350). -/
def exactRetentionBitCost (k : ℕ) (Lpre : ℝ) : ℝ :=
  (k : ℝ) * Lpre

@[simp, grind =]
theorem exactRetentionBitCost_def (k : ℕ) (Lpre : ℝ) :
    exactRetentionBitCost k Lpre = (k : ℝ) * Lpre := by
  rfl

/-- The two-stage expected bit budget decomposes as the exact pre-rotation retention cost plus the
post-rotation expected bit cost. -/
theorem expectedBitCost_eq_exactRetentionBitCost_add (d k : ℕ) (Lpre pRet Lpost s : ℝ) :
    expectedBitCost d k Lpre pRet Lpost s =
      exactRetentionBitCost k Lpre + postRotationBitCost d pRet Lpost s := by
  rfl

/-- Equivalence of the block-level and coordinate-level post-rotation expected bit budget formulas
for vector quantization (Section 2.2, lines 352–354): if $d = m_{\mathrm{blocks}} \cdot q$ consists
of $m_{\mathrm{blocks}}$ blocks of $q > 0$ coordinates each, where each block is retained with
probability $p_{d,q}(c)$ (`pRet`) at cost $q v_{\mathrm{post}} + p_{\mathrm{block}}$ bits and
otherwise quantized at cost $q s$ bits, the total expected post-rotation bit cost equals
`postRotationBitCost (m_blocks * q) pRet (blockPostScalarCost vPost pBlock q) s`. -/
theorem block_postRotationBitCost_eq (m_blocks : ℕ) {q : ℕ} (hq : q ≠ 0)
    (pRet vPost pBlock s : ℝ) :
    (m_blocks : ℝ) * (pRet * ((q : ℝ) * vPost + pBlock) + (1 - pRet) * ((q : ℝ) * s)) =
      postRotationBitCost (m_blocks * q) pRet (blockPostScalarCost vPost pBlock q) s := by
  rw [postRotationBitCost_def, ← mul_blockPostScalarCost vPost pBlock hq, Nat.cast_mul]
  ring

end BitBudget

/-! ### Joint Parameter Selection and One-Count-Per-Pair Reduction (Section 2.3, Equation 5) -/

section JointOptimization

variable {d : ℕ}

/-- Retaining $0$ coordinates of a nonzero vector $x \neq 0$ leaves the full squared norm
($\rho_0 = 1$). -/
@[simp, grind =]
theorem topKResidualNormFrac_zero {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    topKResidualNormFrac x 0 = 1 := by
  have hcard : (topKSet x 0).card = 0 := card_topKSet x (Nat.zero_le d)
  have hempty : topKSet x 0 = ∅ := Finset.card_eq_zero.mp hcard
  rw [topKResidualNormFrac_def, hempty, residualNormFrac_empty hx]

/-- Retaining all $d$ coordinates of $x \in \mathbb{R}^d$ leaves zero residual norm fraction
($\rho_d = 0$). -/
@[simp, grind =]
theorem topKResidualNormFrac_self (x : EuclideanSpace ℝ (Fin d)) :
    topKResidualNormFrac x d = 0 := by
  have hcard : (topKSet x d).card = Fintype.card (Fin d) := by
    rw [card_topKSet x le_rfl, Fintype.card_fin]
  have huniv : topKSet x d = Finset.univ := Finset.eq_univ_of_card (topKSet x d) hcard
  rw [topKResidualNormFrac_def, huniv, residualNormFrac_univ]

/-- The top-$k$ residual norm fraction $\rho_k$ is always nonnegative. -/
theorem topKResidualNormFrac_nonneg (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    0 ≤ topKResidualNormFrac x k := by
  rw [topKResidualNormFrac_def]
  exact residualNormFrac_nonneg x (topKSet x k)

/-- The top-$k$ residual norm fraction $\rho_k$ is at most $1$. -/
theorem topKResidualNormFrac_le_one (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    topKResidualNormFrac x k ≤ 1 := by
  rw [topKResidualNormFrac_def]
  exact residualNormFrac_le_one x (topKSet x k)

/-- The joint parameter-selection objective $\rho_k(x)\,\epsilon(c,s)$ (Section 2.3, Equation 5,
`\label{eq:joint-selector}`). -/
noncomputable def jointObjective (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) (eps : ℝ) : ℝ :=
  topKResidualNormFrac x k * eps

theorem jointObjective_def (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) (eps : ℝ) :
    jointObjective x k eps = topKResidualNormFrac x k * eps := by
  rfl

/-- For $\epsilon \ge 0$, the joint objective $\rho_k(x)\,\epsilon$ is nonnegative. -/
theorem jointObjective_nonneg (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) {eps : ℝ} (heps : 0 ≤ eps) :
    0 ≤ jointObjective x k eps :=
  mul_nonneg (topKResidualNormFrac_nonneg x k) heps

/-- When $k = 0$ (retention only after rotation) and $x \neq 0$, the joint objective equals the
post-rotation error $\epsilon(c,s)$. -/
@[simp, grind =]
theorem jointObjective_zero_k {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (eps : ℝ) :
    jointObjective x 0 eps = eps := by
  rw [jointObjective_def, topKResidualNormFrac_zero hx, one_mul]

/-- When $k = d$ (all coordinates retained before rotation), the joint objective is $0$. -/
@[simp, grind =]
theorem jointObjective_full_k (x : EuclideanSpace ℝ (Fin d)) (eps : ℝ) :
    jointObjective x d eps = 0 := by
  rw [jointObjective_def, topKResidualNormFrac_self, zero_mul]

/-- For fixed $\epsilon \ge 0$, the joint objective $\rho_k(x)\,\epsilon$ is nonincreasing
(antitone) in $k$ on $\{0, \ldots, d\}$ (Section 2.3, line 412). -/
theorem jointObjective_antitone_k (x : EuclideanSpace ℝ (Fin d)) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (hk₂ : k₂ ≤ d) {eps : ℝ} (heps : 0 ≤ eps) :
    jointObjective x k₂ eps ≤ jointObjective x k₁ eps :=
  mul_le_mul_of_nonneg_right (topKResidualNormFrac_antitone x hk hk₂) heps

/-- Feasibility predicate for a parameter choice $(k, c, s)$ under a per-coordinate target budget of
$b$ bits (Section 2.3, Equation 5): $k \in \{0, \ldots, d\}$ and $\mathcal{B}(k,c,s) \le d b$. -/
def IsFeasibleChoice (d k : ℕ) (Lpre pRet Lpost s b : ℝ) : Prop :=
  k ≤ d ∧ expectedBitCost d k Lpre pRet Lpost s ≤ (d : ℝ) * b

theorem isFeasibleChoice_iff (d k : ℕ) (Lpre pRet Lpost s b : ℝ) :
    IsFeasibleChoice d k Lpre pRet Lpost s b ↔
      k ≤ d ∧ expectedBitCost d k Lpre pRet Lpost s ≤ (d : ℝ) * b :=
  Iff.rfl

/-- Baseline dominance over post-rotation-only retention (Section 2.3, line 405 and Appendix A,
line 709): since $k = 0$ is included in the candidate domain $\{0, \ldots, d\}$, any optimal
feasible triple $(k^*, c^*, s^*)$ achieves a modeled objective at most the post-rotation error
$\epsilon(c, s)$ of any feasible post-rotation-only baseline $(0, c, s)$. -/
theorem jointObjective_le_postRotationOnly_baseline {C S : Type*}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0)
    (Lpre Lpost b : ℝ) (pRet : C → ℝ) (sCost : S → ℝ) (eps : C → S → ℝ)
    {k_star : ℕ} {c_star c : C} {s_star s : S}
    (h_opt : ∀ k c' s',
      IsFeasibleChoice d k Lpre (pRet c') Lpost (sCost s') b →
        jointObjective x k_star (eps c_star s_star) ≤ jointObjective x k (eps c' s'))
    (h_base_feas : postRotationBitCost d (pRet c) Lpost (sCost s) ≤ (d : ℝ) * b) :
    jointObjective x k_star (eps c_star s_star) ≤ eps c s := by
  have h_feas_zero : IsFeasibleChoice d 0 Lpre (pRet c) Lpost (sCost s) b := by
    rw [isFeasibleChoice_iff, expectedBitCost_zero_k]
    exact ⟨Nat.zero_le d, h_base_feas⟩
  simpa [jointObjective_zero_k hx] using h_opt 0 c s h_feas_zero

/-- Baseline dominance over quantization without retention at either stage (Section 2.3, line 405):
when $k = 0$ and a threshold $c_\infty \in C$ with zero post-rotation retention
($p_d(c_\infty) = 0$) are included in the candidate search, any optimal feasible triple
$(k^*, c^*, s^*)$ achieves a modeled objective at most $\epsilon(c_\infty, s)$ for every bit
allocation $s \in S$ satisfying $s \le b$. -/
theorem jointObjective_le_unretained_baseline {C S : Type*}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0)
    (Lpre Lpost b : ℝ) (pRet : C → ℝ) (sCost : S → ℝ) (eps : C → S → ℝ)
    {k_star : ℕ} {c_star c_inf : C} {s_star s : S}
    (h_opt : ∀ k c' s',
      IsFeasibleChoice d k Lpre (pRet c') Lpost (sCost s') b →
        jointObjective x k_star (eps c_star s_star) ≤ jointObjective x k (eps c' s'))
    (h_no_ret : pRet c_inf = 0)
    (h_s_le : sCost s ≤ b) :
    jointObjective x k_star (eps c_star s_star) ≤ eps c_inf s := by
  refine jointObjective_le_postRotationOnly_baseline hx Lpre Lpost b pRet sCost eps h_opt ?_
  rw [h_no_ret, postRotationBitCost_no_retention]
  exact mul_le_mul_of_nonneg_left h_s_le (Nat.cast_nonneg d)

/-- The largest feasible pre-rotation retention count $k_{\max}(c,s)$ for a fixed post-rotation pair
$(c,s)$ (Section 2.3, line 414):
$k_{\max}(c,s) = \min\big\{d, \big\lfloor (d b - T(c,s)) / L_{\mathrm{pre}} \big\rfloor\big\}$. -/
noncomputable def maxFeasibleK (d : ℕ) (Lpre pRet Lpost s b : ℝ) : ℕ :=
  min d ⌊((d : ℝ) * b - postRotationBitCost d pRet Lpost s) / Lpre⌋₊

theorem maxFeasibleK_def (d : ℕ) (Lpre pRet Lpost s b : ℝ) :
    maxFeasibleK d Lpre pRet Lpost s b =
      min d ⌊((d : ℝ) * b - postRotationBitCost d pRet Lpost s) / Lpre⌋₊ := by
  rfl

/-- The largest feasible pre-rotation retention count $k_{\max}(c,s)$ never exceeds the input
dimension $d$. -/
theorem maxFeasibleK_le_dim (d : ℕ) (Lpre pRet Lpost s b : ℝ) :
    maxFeasibleK d Lpre pRet Lpost s b ≤ d :=
  Nat.min_le_left _ _

/-- Exact characterization of budget feasibility for fixed $(c,s)$ when $L_{\mathrm{pre}} > 0$
(Section 2.3, lines 412–416): a count $k \in \mathbb{N}$ is feasible if and only if the
post-rotation cost alone fits within the budget ($T(c,s) \le d b$) and
$k \le k_{\max}(c,s)$. -/
theorem isFeasibleChoice_iff_le_maxFeasibleK {d k : ℕ} {Lpre pRet Lpost s b : ℝ}
    (hL : 0 < Lpre) :
    IsFeasibleChoice d k Lpre pRet Lpost s b ↔
      postRotationBitCost d pRet Lpost s ≤ (d : ℝ) * b ∧
        k ≤ maxFeasibleK d Lpre pRet Lpost s b := by
  rw [isFeasibleChoice_iff, expectedBitCost_def, maxFeasibleK_def, le_min_iff]
  constructor
  · rintro ⟨hkd, hcost⟩
    have hk_nonneg : 0 ≤ (k : ℝ) * Lpre := mul_nonneg (Nat.cast_nonneg k) hL.le
    have hT : postRotationBitCost d pRet Lpost s ≤ (d : ℝ) * b := by linarith
    have hk_div :
        (k : ℝ) ≤ ((d : ℝ) * b - postRotationBitCost d pRet Lpost s) / Lpre := by
      rw [le_div_iff₀ hL]
      linarith
    have hdiv_nonneg :
        0 ≤ ((d : ℝ) * b - postRotationBitCost d pRet Lpost s) / Lpre :=
      div_nonneg (sub_nonneg.mpr hT) hL.le
    exact ⟨hT, hkd, (Nat.le_floor_iff hdiv_nonneg).mpr hk_div⟩
  · rintro ⟨hT, hkd, hk_floor⟩
    have hdiv_nonneg :
        0 ≤ ((d : ℝ) * b - postRotationBitCost d pRet Lpost s) / Lpre :=
      div_nonneg (sub_nonneg.mpr hT) hL.le
    have hk_div :
        (k : ℝ) ≤ ((d : ℝ) * b - postRotationBitCost d pRet Lpost s) / Lpre :=
      (Nat.le_floor_iff hdiv_nonneg).mp hk_floor
    rw [le_div_iff₀ hL] at hk_div
    exact ⟨hkd, by linarith⟩

/-- When the post-rotation expected bit cost alone exceeds the total budget ($T(c,s) > d b$) and
$L_{\mathrm{pre}} > 0$, no pre-rotation retention count $k \in \mathbb{N}$ is feasible
(Section 2.3, line 416). -/
theorem not_isFeasibleChoice_of_lt_postRotationBitCost {d k : ℕ} {Lpre pRet Lpost s b : ℝ}
    (hL : 0 < Lpre) (hT : (d : ℝ) * b < postRotationBitCost d pRet Lpost s) :
    ¬ IsFeasibleChoice d k Lpre pRet Lpost s b := by
  rw [isFeasibleChoice_iff_le_maxFeasibleK hL]
  exact fun h ↦ not_le_of_gt hT h.1

/-- Whenever the post-rotation cost satisfies $T(c,s) \le d b$ and $L_{\mathrm{pre}} > 0$, the count
$k_{\max}(c,s)$ is itself a feasible pre-rotation retention count. -/
theorem isFeasibleChoice_maxFeasibleK {d : ℕ} {Lpre pRet Lpost s b : ℝ}
    (hL : 0 < Lpre) (hT : postRotationBitCost d pRet Lpost s ≤ (d : ℝ) * b) :
    IsFeasibleChoice d (maxFeasibleK d Lpre pRet Lpost s b) Lpre pRet Lpost s b :=
  (isFeasibleChoice_iff_le_maxFeasibleK hL).mpr ⟨hT, le_rfl⟩

/-- **One-count-per-pair reduction** (Section 2.3, lines 412–416): for any fixed post-rotation pair
$(c,s)$ with $\epsilon(c,s) \ge 0$ and $L_{\mathrm{pre}} > 0$, the closed-form count
$k_{\max}(c,s)$ minimizes the joint objective $\rho_k(x)\,\epsilon(c,s)$ among all feasible
pre-rotation counts $k$. -/
theorem jointObjective_maxFeasibleK_le (x : EuclideanSpace ℝ (Fin d)) {k : ℕ}
    {Lpre pRet Lpost s b eps : ℝ}
    (hfeas : IsFeasibleChoice d k Lpre pRet Lpost s b)
    (hL : 0 < Lpre) (heps : 0 ≤ eps) :
    jointObjective x (maxFeasibleK d Lpre pRet Lpost s b) eps ≤ jointObjective x k eps := by
  have hk_le : k ≤ maxFeasibleK d Lpre pRet Lpost s b :=
    ((isFeasibleChoice_iff_le_maxFeasibleK hL).mp hfeas).2
  exact jointObjective_antitone_k x hk_le (maxFeasibleK_le_dim d Lpre pRet Lpost s b) heps

end JointOptimization

/-! ### Alternative Implementation Choices and Gaussian-Model Rate (Appendix B, Equation 7) -/

section ImplementationVariants

variable {d : ℕ}

/-- Expected bit cost when the $k$ retained pre-rotation coordinates are removed before rotation so
that the rotation operates in dimension $m = d - k$ (Appendix B, line 725):
$\mathcal{B}(k,c,s) = k L_{\mathrm{pre}} + (d - k)\big[p_{d-k}(c) L_{\mathrm{post}} +
(1 - p_{d-k}(c)) s\big]$. -/
def reducedDimBitCost (d k : ℕ) (Lpre : ℝ) (pRet : ℕ → ℝ) (Lpost s : ℝ) : ℝ :=
  (k : ℝ) * Lpre + postRotationBitCost (d - k) (pRet (d - k)) Lpost s

theorem reducedDimBitCost_def (d k : ℕ) (Lpre : ℝ) (pRet : ℕ → ℝ) (Lpost s : ℝ) :
    reducedDimBitCost d k Lpre pRet Lpost s =
      (k : ℝ) * Lpre + postRotationBitCost (d - k) (pRet (d - k)) Lpost s := by
  rfl

@[simp, grind =]
theorem reducedDimBitCost_zero_k (d : ℕ) (Lpre : ℝ) (pRet : ℕ → ℝ) (Lpost s : ℝ) :
    reducedDimBitCost d 0 Lpre pRet Lpost s = postRotationBitCost d (pRet d) Lpost s := by
  simp [reducedDimBitCost_def]

@[simp, grind =]
theorem reducedDimBitCost_full_k (d : ℕ) (Lpre : ℝ) (pRet : ℕ → ℝ) (Lpost s : ℝ) :
    reducedDimBitCost d d Lpre pRet Lpost s = (d : ℝ) * Lpre := by
  simp [reducedDimBitCost_def]

/-- Joint objective $\rho_k(x)\,\epsilon_{d - k}(c,s)$ when retained coordinates are removed before
rotation so that the post-rotation normalized squared error depends on the reduced dimension
$m = d - k$ (Appendix B, line 727). -/
noncomputable def reducedDimObjective (x : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (epsDim : ℕ → ℝ) : ℝ :=
  topKResidualNormFrac x k * epsDim (d - k)

theorem reducedDimObjective_def (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) (epsDim : ℕ → ℝ) :
    reducedDimObjective x k epsDim = topKResidualNormFrac x k * epsDim (d - k) := by
  rfl

/-- At any fixed pre-rotation retention count $k$, retaining the $k$ largest-magnitude coordinates
minimizes the reduced-dimension objective $\rho_{\mathcal{I}}\,\epsilon_{d-k}(c,s)$ over all index
sets $\mathcal{I}$ of cardinality $k$ (Appendix A, line 712 and Appendix B, line 727). -/
theorem reducedDimObjective_le_of_card_eq (x : EuclideanSpace ℝ (Fin d)) {k : ℕ}
    {I : Finset (Fin d)} (hI : I.card = k) (epsDim : ℕ → ℝ) (heps : 0 ≤ epsDim (d - k)) :
    reducedDimObjective x k epsDim ≤ residualNormFrac x I * epsDim (d - k) :=
  topKResidualNormFrac_mul_reduced_dim_le x hI epsDim heps

/-- Fixed-width index cost $\lceil \log_2 n \rceil$ bits for indexing $n$ coordinate or block
positions (Appendix B, line 735). -/
def fixedIndexBits (n : ℕ) : ℕ :=
  Nat.clog 2 n

@[simp, grind =]
theorem fixedIndexBits_def (n : ℕ) :
    fixedIndexBits n = Nat.clog 2 n := by
  rfl

/-- Gap-encoding index cost $\lceil \log_2(d - k + 1) \rceil$ bits per retained value when
recording where to reinsert each retained value among the $d - k$ remaining entries (Appendix B,
line 740). -/
def gapIndexBits (d k : ℕ) : ℕ :=
  Nat.clog 2 (d - k + 1)

@[simp, grind =]
theorem gapIndexBits_def (d k : ℕ) :
    gapIndexBits d k = Nat.clog 2 (d - k + 1) := by
  rfl

/-- Whenever at least one coordinate is retained ($1 \le k \le d$), each reinsertion gap index uses
no more bits than a fixed-width index over all $d$ positions:
$\lceil \log_2(d - k + 1) \rceil \le \lceil \log_2 d \rceil$ (Appendix B, line 740). -/
theorem gapIndexBits_le_fixedIndexBits {d k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ d) :
    gapIndexBits d k ≤ fixedIndexBits d := by
  rw [gapIndexBits_def, fixedIndexBits_def]
  exact Nat.clog_mono_right 2 (by omega)

/-- Enumerative subset index cost $\lceil \log_2 \binom{\text{numBlocks}}{r} \rceil$ bits for
jointly encoding which $r$ out of $\text{numBlocks} = m / q$ blocks are retained after rotation
(Appendix B, lines 745–746). -/
def enumerativeSubsetBits (numBlocks r : ℕ) : ℕ :=
  Nat.clog 2 (Nat.choose numBlocks r)

@[simp, grind =]
theorem enumerativeSubsetBits_def (numBlocks r : ℕ) :
    enumerativeSubsetBits numBlocks r = Nat.clog 2 (Nat.choose numBlocks r) := by
  rfl

/-- An enumerative code of length $\lceil \log_2 \binom{m/q}{r} \rceil$ bits has at least
$\binom{m/q}{r}$ distinct codewords and therefore suffices to index all subsets of $r$ retained
blocks (Appendix B, line 746). -/
theorem choose_le_two_pow_enumerativeSubsetBits (numBlocks r : ℕ) :
    Nat.choose numBlocks r ≤ 2 ^ enumerativeSubsetBits numBlocks r := by
  rw [enumerativeSubsetBits_def]
  exact Nat.le_pow_clog (by decide : 1 < 2) (Nat.choose numBlocks r)

/-- The binary Shannon entropy function in bits (Appendix B, Equation 7,
`\label{eq:gaussian-rate}`):
$H(\pi) = -\pi \log_2 \pi - (1 - \pi) \log_2 (1 - \pi)$. -/
noncomputable def binaryEntropyBits (π : ℝ) : ℝ :=
  -π * Real.logb 2 π - (1 - π) * Real.logb 2 (1 - π)

theorem binaryEntropyBits_def (π : ℝ) :
    binaryEntropyBits π = -π * Real.logb 2 π - (1 - π) * Real.logb 2 (1 - π) := by
  rfl

/-- $H(0) = 0$ (Appendix B, line 755). -/
@[simp, grind =]
theorem binaryEntropyBits_zero :
    binaryEntropyBits 0 = 0 := by
  simp [binaryEntropyBits_def]

/-- $H(1) = 0$ (Appendix B, line 755). -/
@[simp, grind =]
theorem binaryEntropyBits_one :
    binaryEntropyBits 1 = 0 := by
  simp [binaryEntropyBits_def]

/-- Symmetry of binary entropy: $H(1 - \pi) = H(\pi)$. -/
theorem binaryEntropyBits_symm (π : ℝ) :
    binaryEntropyBits (1 - π) = binaryEntropyBits π := by
  rw [binaryEntropyBits_def, binaryEntropyBits_def]
  have h : 1 - (1 - π) = π := sub_sub_cancel 1 π
  rw [h]
  ring

/-- At $\pi = 1 / 2$, the binary entropy is $H(1 / 2) = 1$ bit. -/
theorem binaryEntropyBits_half :
    binaryEntropyBits (1 / 2) = 1 := by
  have h_sub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have h_inv : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := one_div 2
  have h_log : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [h_inv, Real.logb_inv, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  rw [binaryEntropyBits_def, h_sub, h_log]
  ring

/-- For any probability $\pi \in [0, 1]$, the binary entropy $H(\pi)$ is nonnegative. -/
theorem binaryEntropyBits_nonneg {π : ℝ} (h₀ : 0 ≤ π) (h₁ : π ≤ 1) :
    0 ≤ binaryEntropyBits π := by
  rw [binaryEntropyBits_def]
  have hlog₁ : Real.logb 2 π ≤ 0 :=
    Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) h₀ h₁
  have hlog₂ : Real.logb 2 (1 - π) ≤ 0 :=
    Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) (sub_nonneg.mpr h₁) (by linarith)
  nlinarith

/-- The Gaussian-model per-coordinate bit cost under joint block-position encoding (Appendix B,
Equation 7, `\label{eq:gaussian-rate}`):
$b_G(c,s) = H(\pi) / q + v \pi + (1 - \pi) s$,
where $q$ is the block size, $\pi$ is the Gaussian block retention probability, $v$ is the retained
value bit cost per coordinate, and $s$ is the inlier code bit cost per coordinate. -/
noncomputable def gaussianBlockRate (q : ℕ) (v π s : ℝ) : ℝ :=
  binaryEntropyBits π / (q : ℝ) + v * π + (1 - π) * s

theorem gaussianBlockRate_def (q : ℕ) (v π s : ℝ) :
    gaussianBlockRate q v π s = binaryEntropyBits π / (q : ℝ) + v * π + (1 - π) * s := by
  rfl

/-- When the block retention probability is $\pi = 0$, the Gaussian-model rate equals the inlier bit
rate $s$. -/
@[simp, grind =]
theorem gaussianBlockRate_zero_prob (q : ℕ) (v s : ℝ) :
    gaussianBlockRate q v 0 s = s := by
  simp [gaussianBlockRate_def]

/-- When the block retention probability is $\pi = 1$, the Gaussian-model rate equals the retained
value bit cost $v$. -/
@[simp, grind =]
theorem gaussianBlockRate_one_prob (q : ℕ) (v s : ℝ) :
    gaussianBlockRate q v 1 s = v := by
  simp [gaussianBlockRate_def]

/-- For nonnegative bit costs $v, s \ge 0$ and retention probability $\pi \in [0, 1]$, the
Gaussian-model per-coordinate rate $b_G(c,s)$ is nonnegative. -/
theorem gaussianBlockRate_nonneg (q : ℕ) {v π s : ℝ}
    (hv : 0 ≤ v) (hs : 0 ≤ s) (hπ₀ : 0 ≤ π) (hπ₁ : π ≤ 1) :
    0 ≤ gaussianBlockRate q v π s := by
  rw [gaussianBlockRate_def]
  have h1 : 0 ≤ binaryEntropyBits π / (q : ℝ) :=
    div_nonneg (binaryEntropyBits_nonneg hπ₀ hπ₁) (Nat.cast_nonneg q)
  have h2 : 0 ≤ v * π := mul_nonneg hv hπ₀
  have h3 : 0 ≤ (1 - π) * s := mul_nonneg (sub_nonneg.mpr hπ₁) hs
  linarith

/-- The leading two-stage expected bit cost $k L_{\mathrm{pre}} + m b_G(c,s)$ under joint
block-position encoding at rotation dimension $m$ (Appendix B, line 759). -/
noncomputable def gaussianTwoStageBitCost (m k q : ℕ) (Lpre v π s : ℝ) : ℝ :=
  (k : ℝ) * Lpre + (m : ℝ) * gaussianBlockRate q v π s

theorem gaussianTwoStageBitCost_def (m k q : ℕ) (Lpre v π s : ℝ) :
    gaussianTwoStageBitCost m k q Lpre v π s =
      (k : ℝ) * Lpre + (m : ℝ) * gaussianBlockRate q v π s := by
  rfl

/-- For nonnegative bit costs $L_{\mathrm{pre}}, v, s \ge 0$ and $\pi \in [0, 1]$, the two-stage
Gaussian-model bit cost is nonnegative. -/
theorem gaussianTwoStageBitCost_nonneg (m k q : ℕ) {Lpre v π s : ℝ}
    (hL : 0 ≤ Lpre) (hv : 0 ≤ v) (hs : 0 ≤ s) (hπ₀ : 0 ≤ π) (hπ₁ : π ≤ 1) :
    0 ≤ gaussianTwoStageBitCost m k q Lpre v π s := by
  rw [gaussianTwoStageBitCost_def]
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg k) hL)
    (mul_nonneg (Nat.cast_nonneg m) (gaussianBlockRate_nonneg q hv hs hπ₀ hπ₁))

end ImplementationVariants

/-! ### Magnitude Bucket Interval Bounds and Candidate Pruning (Appendix D) -/

section MagnitudeBucketPruning

variable {d : ℕ}

/-- Per-bucket squared-norm interval bound (Appendix D, lines 873–875): if every coordinate $i$ in a
bucket $B \subseteq \{1, \ldots, d\}$ has magnitude bounded by $0 \le l \le |x_i| \le u$, then the
bucket's contribution $\sum_{i \in B} x_i^2$ to the remaining squared norm lies in
$[|B| l^2, |B| u^2]$. -/
theorem bucket_sum_sq_mem_Icc (x : EuclideanSpace ℝ (Fin d)) (B : Finset (Fin d))
    {l u : ℝ} (hl : 0 ≤ l) (hB : ∀ i ∈ B, l ≤ |x i| ∧ |x i| ≤ u) :
    (B.card : ℝ) * l ^ 2 ≤ ∑ i ∈ B, (x i) ^ 2 ∧
      ∑ i ∈ B, (x i) ^ 2 ≤ (B.card : ℝ) * u ^ 2 := by
  constructor
  · have h_le : ∑ _i ∈ B, l ^ 2 ≤ ∑ i ∈ B, (x i) ^ 2 := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [← sq_abs (x i)]
      exact pow_le_pow_left₀ hl (hB i hi).1 2
    simpa [Finset.sum_const, nsmul_eq_mul] using h_le
  · have h_le : ∑ i ∈ B, (x i) ^ 2 ≤ ∑ _i ∈ B, u ^ 2 := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [← sq_abs (x i)]
      exact pow_le_pow_left₀ (abs_nonneg (x i)) (hB i hi).2 2
    simpa [Finset.sum_const, nsmul_eq_mul] using h_le

/-- Concrete numerical example from Appendix D (lines 874–875): ten coordinates with magnitudes
between $0.10$ and $0.12$ contribute between $10 \times 0.10^2 = 0.10$ and
$10 \times 0.12^2 = 0.144$ to the remaining squared norm. -/
theorem bucket_ten_coords_example (x : EuclideanSpace ℝ (Fin d)) (B : Finset (Fin d))
    (hcard : B.card = 10)
    (hB : ∀ i ∈ B, (0.10 : ℝ) ≤ |x i| ∧ |x i| ≤ (0.12 : ℝ)) :
    (0.10 : ℝ) ≤ ∑ i ∈ B, (x i) ^ 2 ∧ ∑ i ∈ B, (x i) ^ 2 ≤ (0.144 : ℝ) := by
  obtain ⟨hL, hU⟩ := bucket_sum_sq_mem_Icc x B (by norm_num : (0 : ℝ) ≤ 0.10) hB
  rw [hcard] at hL hU
  constructor <;> linarith

/-- Multi-bucket residual squared-norm interval bound (Appendix D, lines 870–876): if the unretained
coordinate set $\mathcal{I}^c$ is partitioned into pairwise disjoint magnitude buckets
$\{B_b\}_{b \in \text{buckets}}$ with per-bucket magnitude bounds $0 \le l_b \le |x_i| \le u_b$
for all $i \in B_b$, then the residual squared norm $\|x - h_{\mathcal{I}}\|_2^2$ lies in
$\big[\sum_b |B_b| l_b^2,\ \sum_b |B_b| u_b^2\big]$. -/
theorem multi_bucket_residualVec_sq_mem_Icc {β : Type*}
    (x : EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d))
    (buckets : Finset β) (B : β → Finset (Fin d)) (l u : β → ℝ)
    (h_disj : (buckets : Set β).PairwiseDisjoint B)
    (h_part : buckets.biUnion B = Iᶜ)
    (hl : ∀ b ∈ buckets, 0 ≤ l b)
    (hB : ∀ b ∈ buckets, ∀ i ∈ B b, l b ≤ |x i| ∧ |x i| ≤ u b) :
    ∑ b ∈ buckets, ((B b).card : ℝ) * (l b) ^ 2 ≤ ‖residualVec x I‖ ^ 2 ∧
      ‖residualVec x I‖ ^ 2 ≤ ∑ b ∈ buckets, ((B b).card : ℝ) * (u b) ^ 2 := by
  rw [norm_residualVec_sq, ← h_part, Finset.sum_biUnion h_disj]
  exact ⟨Finset.sum_le_sum fun b hb ↦ (bucket_sum_sq_mem_Icc x (B b) (hl b hb) (hB b hb)).1,
    Finset.sum_le_sum fun b hb ↦ (bucket_sum_sq_mem_Icc x (B b) (hl b hb) (hB b hb)).2⟩

private theorem bucket_objective_mem_Icc (x : EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d))
    {sqLower sqUpper eps : ℝ}
    (hL : sqLower ≤ ‖residualVec x I‖ ^ 2)
    (hU : ‖residualVec x I‖ ^ 2 ≤ sqUpper)
    (heps : 0 ≤ eps) :
    (sqLower / ‖x‖ ^ 2) * eps ≤ residualNormFrac x I * eps ∧
      residualNormFrac x I * eps ≤ (sqUpper / ‖x‖ ^ 2) * eps := by
  rw [residualNormFrac_def]
  exact ⟨mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hL (sq_nonneg _)) heps,
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hU (sq_nonneg _)) heps⟩

/-- Multi-bucket objective interval bound (Appendix D, lines 875–876): given a partition of
$\mathcal{I}^c$ into pairwise disjoint magnitude buckets $\{B_b\}_{b \in \text{buckets}}$ with
$0 \le l_b \le |x_i| \le u_b$ for $i \in B_b$, and $\epsilon \ge 0$, the candidate objective
$\rho_{\mathcal{I}} \epsilon$ lies in
$\big[\big(\sum_b |B_b| l_b^2 / \|x\|_2^2\big) \epsilon,\
\big(\sum_b |B_b| u_b^2 / \|x\|_2^2\big) \epsilon\big]$. -/
theorem multi_bucket_objective_mem_Icc {β : Type*}
    (x : EuclideanSpace ℝ (Fin d)) (I : Finset (Fin d))
    (buckets : Finset β) (B : β → Finset (Fin d)) (l u : β → ℝ)
    (h_disj : (buckets : Set β).PairwiseDisjoint B)
    (h_part : buckets.biUnion B = Iᶜ)
    (hl : ∀ b ∈ buckets, 0 ≤ l b)
    (hB : ∀ b ∈ buckets, ∀ i ∈ B b, l b ≤ |x i| ∧ |x i| ≤ u b)
    {eps : ℝ} (heps : 0 ≤ eps) :
    ((∑ b ∈ buckets, ((B b).card : ℝ) * (l b) ^ 2) / ‖x‖ ^ 2) * eps ≤
        residualNormFrac x I * eps ∧
      residualNormFrac x I * eps ≤
        ((∑ b ∈ buckets, ((B b).card : ℝ) * (u b) ^ 2) / ‖x‖ ^ 2) * eps := by
  obtain ⟨hL, hU⟩ := multi_bucket_residualVec_sq_mem_Icc x I buckets B l u h_disj h_part hl hB
  exact bucket_objective_mem_Icc x I hL hU heps

/-- Top-$k$ multi-bucket objective interval bound (Appendix D, line 876): given a partition of
$(\text{topKSet}(x, k))^c$ into pairwise disjoint magnitude buckets $\{B_b\}_{b \in \text{buckets}}$
with $0 \le l_b \le |x_i| \le u_b$ for $i \in B_b$, and $\epsilon \ge 0$, `jointObjective x k eps`
lies in
$\big[\big(\sum_b |B_b| l_b^2 / \|x\|_2^2\big) \epsilon,\
\big(\sum_b |B_b| u_b^2 / \|x\|_2^2\big) \epsilon\big]$. -/
theorem multi_bucket_jointObjective_mem_Icc {β : Type*}
    (x : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (buckets : Finset β) (B : β → Finset (Fin d)) (l u : β → ℝ)
    (h_disj : (buckets : Set β).PairwiseDisjoint B)
    (h_part : buckets.biUnion B = (topKSet x k)ᶜ)
    (hl : ∀ b ∈ buckets, 0 ≤ l b)
    (hB : ∀ b ∈ buckets, ∀ i ∈ B b, l b ≤ |x i| ∧ |x i| ≤ u b)
    {eps : ℝ} (heps : 0 ≤ eps) :
    ((∑ b ∈ buckets, ((B b).card : ℝ) * (l b) ^ 2) / ‖x‖ ^ 2) * eps ≤
        jointObjective x k eps ∧
      jointObjective x k eps ≤
        ((∑ b ∈ buckets, ((B b).card : ℝ) * (u b) ^ 2) / ‖x‖ ^ 2) * eps := by
  rw [jointObjective_def, topKResidualNormFrac_def]
  exact multi_bucket_objective_mem_Icc x (topKSet x k) buckets B l u h_disj h_part hl hB heps

/-- **Candidate pruning rule** (Appendix D, lines 877–878): if candidate 1 has objective
$\text{obj}_1 \in [\text{lower}_1, \text{upper}_1]$ and candidate 2 has objective
$\text{obj}_2 \in [\text{lower}_2, \text{upper}_2]$ with $\text{upper}_2 < \text{lower}_1$, then
$\text{obj}_2 < \text{obj}_1$, so candidate 1 cannot win and can be skipped without sorting its
split bucket. -/
theorem candidate_pruning_of_upper_lt_lower
    {obj₁ lower₁ upper₁ obj₂ lower₂ upper₂ : ℝ}
    (h₁ : lower₁ ≤ obj₁ ∧ obj₁ ≤ upper₁)
    (h₂ : lower₂ ≤ obj₂ ∧ obj₂ ≤ upper₂)
    (h_prune : upper₂ < lower₁) :
    obj₂ < obj₁ :=
  lt_of_le_of_lt h₂.2 (lt_of_lt_of_le h_prune h₁.1)

end MagnitudeBucketPruning

/-! ### Concrete Non-Vacuity Benchmark for Joint Optimization (Section 3 Parameters) -/

section BenchmarkOptimization

/-- Concrete instantiation of the Section 3 bit-cost parameters ($v = 16$ value bits, $p = 8$ index
bits, so $L_{\mathrm{pre}} = L_{\mathrm{post}} = 24$ bits per retained scalar) in dimension $d = 4$
with per-coordinate budget $b = 10$ bits (total budget $d b = 40$ bits), inlier bit allocation
$s = 4$ bits, and no post-rotation retention ($p_{\mathrm{ret}} = 0$):
the post-rotation cost is $T = 16$ bits, the largest feasible pre-rotation retention count is
$k_{\max} = 1$, and retaining the single outlier coordinate of `benchmarkOutlierVec` strictly
improves `jointObjective` over the $k = 0$ baseline. -/
theorem benchmark_maxFeasibleK_example :
    retainedScalarCost 16 8 = 24 ∧
      maxFeasibleK 4 (retainedScalarCost 16 8) 0 (retainedScalarCost 16 8) 4 10 = 1 ∧
      IsFeasibleChoice 4 1 (retainedScalarCost 16 8) 0 (retainedScalarCost 16 8) 4 10 ∧
      jointObjective benchmarkOutlierVec 1 1 < jointObjective benchmarkOutlierVec 0 1 := by
  have hL : retainedScalarCost 16 8 = 24 := by
    rw [retainedScalarCost_def]
    norm_num
  have h_kmax : maxFeasibleK 4 24 0 24 4 10 = 1 := by
    rw [maxFeasibleK_def, postRotationBitCost_no_retention]
    have h_quot : (((4 : ℕ) : ℝ) * 10 - (4 : ℕ) * 4) / 24 = 1 := by norm_num
    rw [h_quot, Nat.floor_one]
    decide
  have h_feas : IsFeasibleChoice 4 1 24 0 24 4 10 := by
    rw [isFeasibleChoice_iff, expectedBitCost_no_post_retention]
    refine ⟨by decide, by norm_num⟩
  have h_lt : jointObjective benchmarkOutlierVec 1 1 < jointObjective benchmarkOutlierVec 0 1 := by
    have hx_ne : benchmarkOutlierVec ≠ 0 := by
      intro h
      have h0 : benchmarkOutlierVec 0 = 0 := by simp [h]
      norm_num [benchmarkOutlierVec_apply] at h0
    rw [jointObjective_def, mul_one, jointObjective_zero_k hx_ne]
    have h_res0_le : residualNormFrac benchmarkOutlierVec {0} ≤ 1 :=
      residualNormFrac_le_one benchmarkOutlierVec {0}
    exact lt_of_lt_of_le benchmarkOutlierVec_topKResidualNormFrac_lt.2 h_res0_le
  rw [hL]
  exact ⟨rfl, h_kmax, h_feas, h_lt⟩

end BenchmarkOptimization

end Papers.arxiv_2609_36032

end
