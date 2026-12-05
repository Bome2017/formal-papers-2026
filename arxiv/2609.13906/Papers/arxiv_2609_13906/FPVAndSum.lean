module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Ioan Bot, "Failure of Rockafellar's
   Sum Conjecture via an Explicit Non-(FPV) Operator", arXiv:2609.13906,
   https://arxiv.org/abs/2609.13906v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13906.MaximalMonotone

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Sign
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Failure of Type (FPV) and Rockafellar's Sum Conjecture

This module proves Sections 6, 7, and 2 (`Theorem \ref{thm:main}`) of `arXiv:2609.13906`:

1. `Proposition \ref{prop:nonconvexclosure}`: the norm closure $\overline{D} = \overline{\dom A}$
   is contained in $\{x \in X : |x_{0,0}| \ge 1\}$, the points $x^+ = x(2)$ and $x^- = x(-2)$ lie
   in $D$, their midpoint has $(0,0)$-coordinate $0$ and therefore lies outside $\overline{D}$, so
   $\overline{D}$ is nonconvex and $A$ is not of type `(FPV)`.
2. `Corollary \ref{cor:sum}`: for the closed half-space $C = \{x \in X : x_{0,0} \ge -1\}$, both
   $A$ and $N_C$ are maximally monotone and $\dom A \cap \mathrm{int}(\dom N_C) \ne \varnothing$,
   yet $(0, -e_{0,0})$ is strictly monotonically related to $\mathrm{gra}(A + N_C)$ with pairing
   $> 2/3$ while $0 \notin \dom(A + N_C)$, so $A + N_C$ is not maximally monotone and $c_0(I)$
   fails Rockafellar's sum property.
3. `Theorem \ref{thm:main}`: the combined main theorem summarizing maximal monotonicity, failure
   of type `(FPV)`, exact first-coordinate range $(-\infty, -1) \cup (1, +\infty)$, and
   nonconvexity of $\overline{\dom A}$.

## Main declarations

- `Papers.arxiv_2609_13906.closure_effectiveDomain_subset`: `\eqref{eq:closureprojection}`.
- `Papers.arxiv_2609_13906.xPlus`, `Papers.arxiv_2609_13906.xMinus`,
  `Papers.arxiv_2609_13906.midpoint_xPlus_xMinus_notMem_closure`,
  `Papers.arxiv_2609_13906.nonconvex_closure_effectiveDomain_botOperator`,
  `Papers.arxiv_2609_13906.not_isTypeFPV_botOperator`: `Proposition \ref{prop:nonconvexclosure}`.
- `Papers.arxiv_2609_13906.not_isDualMaximalMonotone_botOperator_add_dualNormalCone`,
  `Papers.arxiv_2609_13906.botOperator_sum_conjecture_counterexample`,
  `Papers.arxiv_2609_13906.not_hasRockafellarSumProperty_c0`: `Corollary \ref{cor:sum}`.
- `Papers.arxiv_2609_13906.botOperator_main`: `Theorem \ref{thm:main}`.
- `Papers.arxiv_2609_13906.erratum_midpoint_counterexample`: verification of the coefficient
  typo in `\eqref{eq:missing-midpoint}`.

## Source correspondence

- `path_fpv_note20260912.tex` (`arXiv:2609.13906`):
  - Section 6, `\label{prop:nonconvexclosure}`
    (`\eqref{eq:closureprojection}`–`\eqref{eq:missing-midpoint}`):
    `closure_effectiveDomain_subset`, `xPlus`, `xMinus`, `botCoord_xPlus`, `botCoord_xMinus`,
    `midpoint_xPlus_xMinus_apply`, `midpoint_xPlus_xMinus_notMem_closure`,
    `nonconvex_closure_effectiveDomain_botOperator`, `not_isTypeFPV_botOperator`.
  - Section 7, `\label{cor:sum}`: `isDualMaximalMonotone_dualNormalCone_halfSpaceC`,
    `effectiveDomain_botOperator_inter_interior_nonempty`,
    `pairing_zero_negEval_sub_botFunctional`,
    `not_isDualMaximalMonotone_botOperator_add_dualNormalCone`,
    `botOperator_sum_conjecture_counterexample`, `not_hasRockafellarSumProperty_c0`.
  - Section 2, `\label{thm:main}`: `botOperator_main`.

## Formalization Notes

In Section 6 (`\eqref{eq:missing-midpoint}`, line 468), the paper writes
$\frac{x^+ + x^-}{2} = -\sum_{b \ge 1} 2^{-b} e_{b,1}$; the true midpoint is
$-\sum_{b \ge 1} 8^{-b} e_{b,1}$, recorded in `midpoint_xPlus_xMinus_apply` and
`erratum_midpoint_counterexample`.
-/

public section

open Filter Topology
open scoped ENNReal ZeroAtInfty

namespace Papers.arxiv_2609_13906

/-! ### Continuity of Coordinate Evaluation at $(0, 0)$ -/

private lemma continuous_eval_zero_zero : Continuous (fun x : SpaceX ↦ x (0, 0)) := by
  have h : (fun x : SpaceX ↦ x (0, 0)) =
      fun x : SpaceX ↦ (ZeroAtInftyContinuousMap.evalCLM ℝ (0, 0) : StrongDual ℝ SpaceX) x := by
    funext x
    rw [ZeroAtInftyContinuousMap.evalCLM_apply]
  rw [h]
  exact (ZeroAtInftyContinuousMap.evalCLM ℝ (0, 0) : StrongDual ℝ SpaceX).continuous

/-! ### Nonconvexity of $\overline{\dom A}$ -/

/-- Closure projection bound `\eqref{eq:closureprojection}`:
$\overline{\dom A} \subseteq \{x \in c_0(I) : |x_{0,0}| \ge 1\}$. -/
theorem closure_effectiveDomain_subset :
    closure (MonotoneOperator.effectiveDomain botOperator) ⊆
      {x : SpaceX | 1 ≤ |x (0, 0)|} := by
  rw [effectiveDomain_botOperator]
  have hclosed : IsClosed {x : SpaceX | 1 ≤ |x (0, 0)|} :=
    isClosed_Ici.preimage continuous_eval_zero_zero.abs
  refine hclosed.closure_subset_iff.2 fun x hx ↦ ?_
  rw [Set.mem_ofPred_eq]
  exact (mem_botDomain_iff.1 hx).1.le

/-- The positive domain point $x^+ = x(2) = 2 e_{0,0} - \sum_{b \ge 1} 8^{-b} e_{b,0}$
(`\eqref{eq:two-domain-points}`). -/
noncomputable def xPlus : SpaceX :=
  examplePoint 2

/-- The negative domain point $x^- = x(-2) = -2 e_{0,0} - \sum_{b \ge 1} 8^{-b} e_{b,0}$
(`\eqref{eq:two-domain-points}`). -/
noncomputable def xMinus : SpaceX :=
  examplePoint (-2)

/-- Membership $x^+ \in \dom A$. -/
theorem xPlus_mem_effectiveDomain :
    xPlus ∈ MonotoneOperator.effectiveDomain botOperator := by
  rw [effectiveDomain_botOperator]
  exact examplePoint_mem_botDomain (by norm_num)

/-- Membership $x^- \in \dom A$. -/
theorem xMinus_mem_effectiveDomain :
    xMinus ∈ MonotoneOperator.effectiveDomain botOperator := by
  rw [effectiveDomain_botOperator]
  exact examplePoint_mem_botDomain (by norm_num)

/-- Output coordinates of $Ax^+$ (`Section 6`). -/
theorem botCoord_xPlus (i : Index) :
    botCoord xPlus i =
      if i.1 = 0 then
        if i.2 = 0 then 1 else 0
      else
        if i.2 = 0 then (2 : ℝ)⁻¹ ^ i.1 else 0 := by
  have h2 : (1 : ℝ) < |(2 : ℝ)| := by norm_num
  rw [xPlus, botCoord_examplePoint h2 i]
  have hs : (SignType.sign (2 : ℝ) : ℝ) = 1 := by
    rw [sign_pos (by norm_num), SignType.coe_one]
  have habs : |(2 : ℝ)| = 2 := by norm_num
  rw [hs, habs]
  rcases i with ⟨b, j⟩
  by_cases hb : b = 0
  · subst b
    by_cases hj : j = 0
    · simp [hj]
      norm_num
    · simp [hj]
  · by_cases hj : j = 0 <;> simp [hb, hj, one_div, inv_pow]

/-- Output coordinates of $Ax^-$ (`Section 6`). -/
theorem botCoord_xMinus (i : Index) :
    botCoord xMinus i =
      if i.1 = 0 then
        if i.2 = 0 then -1 else 0
      else
        if i.2 = 0 then (2 : ℝ)⁻¹ ^ i.1 else 0 := by
  have h2 : (1 : ℝ) < |(-2 : ℝ)| := by norm_num
  rw [xMinus, botCoord_examplePoint h2 i]
  have hs : (SignType.sign (-2 : ℝ) : ℝ) = -1 := by
    rw [sign_neg (by norm_num), SignType.coe_neg, SignType.coe_one]
  have habs : |(-2 : ℝ)| = 2 := by norm_num
  rw [hs, habs]
  rcases i with ⟨b, j⟩
  by_cases hb : b = 0
  · subst b
    by_cases hj : j = 0
    · subst j
      simp
      ring
    · simp [hj]
  · by_cases hj : j = 0 <;> simp [hb, hj, one_div, inv_pow]

/-- Exact coordinate formula of $\frac{x^+ + x^-}{2}$: its $(0,0)$-coordinate is $0$ and its
$(b, 0)$-coordinate for $b \ge 1$ is $-8^{-b}$. -/
theorem midpoint_xPlus_xMinus_apply (i : Index) :
    midpoint ℝ xPlus xMinus i =
      if i.1 ≠ 0 ∧ i.2 = 0 then -((8 : ℝ)⁻¹ ^ i.1) else 0 := by
  have hmid : midpoint ℝ xPlus xMinus = (2 : ℝ)⁻¹ • (xPlus + xMinus) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
  rw [hmid, smul_apply, add_apply, smul_eq_mul, xPlus, xMinus,
    examplePoint_apply (by norm_num : (1 : ℝ) < |(2 : ℝ)|),
    examplePoint_apply (by norm_num : (1 : ℝ) < |(-2 : ℝ)|)]
  have habs1 : |(2 : ℝ)| = 2 := by norm_num
  have habs2 : |(-2 : ℝ)| = 2 := by norm_num
  rw [habs1, habs2]
  rcases i with ⟨b, j⟩
  by_cases hb : b = 0
  · subst b
    by_cases hj : j = 0 <;> simp [hj]
  · by_cases hj : j = 0
    · subst j
      simp only [hb, ↓reduceIte, ne_eq, not_false_eq_true, and_self]
      have hpow : (4 * (2 : ℝ)) ^ b = (8 : ℝ) ^ b := by norm_num
      rw [hpow, one_div, inv_pow]
      ring
    · simp [hb, hj]

/-- The midpoint of $x^+$ and $x^-$ has $(0,0)$-coordinate equal to $0$. -/
theorem midpoint_xPlus_xMinus_zero_zero :
    midpoint ℝ xPlus xMinus (0, 0) = 0 := by
  simp [midpoint_xPlus_xMinus_apply]

/-- Counterexample verification for the Section 6 `\eqref{eq:missing-midpoint}` coefficient typo:
the $(1, 0)$-coordinate of $\frac{x^+ + x^-}{2}$ is $-1/8$, not $-1/2$. -/
theorem erratum_midpoint_counterexample :
    midpoint ℝ xPlus xMinus (1, 0) = -(1 / 8) ∧
      midpoint ℝ xPlus xMinus (1, 0) ≠ -(1 / 2) := by
  rw [midpoint_xPlus_xMinus_apply]
  simp only [ne_eq, one_ne_zero, not_false_eq_true, and_self, ↓reduceIte, pow_one]
  norm_num

/-- The midpoint of $x^+$ and $x^-$ does not belong to $\overline{\dom A}$
(`\eqref{eq:missing-midpoint}`). -/
theorem midpoint_xPlus_xMinus_notMem_closure :
    midpoint ℝ xPlus xMinus ∉ closure (MonotoneOperator.effectiveDomain botOperator) := by
  intro hmem
  have hbound := closure_effectiveDomain_subset hmem
  rw [Set.mem_ofPred_eq, midpoint_xPlus_xMinus_zero_zero, abs_zero] at hbound
  linarith

/-- Nonconvexity of $\overline{\dom A}$. -/
theorem nonconvex_closure_effectiveDomain_botOperator :
    ¬ Convex ℝ (closure (MonotoneOperator.effectiveDomain botOperator)) := by
  intro hconv
  have hmid_mem : midpoint ℝ xPlus xMinus ∈
      closure (MonotoneOperator.effectiveDomain botOperator) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv, smul_add]
    exact hconv (subset_closure xPlus_mem_effectiveDomain)
      (subset_closure xMinus_mem_effectiveDomain) (by norm_num) (by norm_num) (by norm_num)
  exact midpoint_xPlus_xMinus_notMem_closure hmid_mem

/-! ### Failure of Rockafellar's Sum Conjecture and Type (FPV) -/

/-- The half-space $C = \{x \in c_0(I) : x_{0,0} \ge -1\}$ is nonempty. -/
theorem halfSpaceC_nonempty : halfSpaceC.Nonempty :=
  ⟨0, by simp [mem_halfSpaceC_iff]⟩

/-- The half-space $C = \{x \in c_0(I) : x_{0,0} \ge -1\}$ is closed. -/
theorem isClosed_halfSpaceC : IsClosed halfSpaceC := by
  rw [halfSpaceC_def]
  exact isClosed_Ici.preimage continuous_eval_zero_zero

/-- The half-space $C = \{x \in c_0(I) : x_{0,0} \ge -1\}$ is convex. -/
theorem convex_halfSpaceC : Convex ℝ halfSpaceC := by
  rintro x hx y hy a b ha hb hab
  simp only [mem_halfSpaceC_iff, add_apply, smul_apply, smul_eq_mul] at hx hy ⊢
  nlinarith

/-- Every point with $x_{0,0} > -1$ lies in the interior of $C$. -/
theorem openHalfSpace_subset_interior_halfSpaceC :
    {x : SpaceX | -1 < x (0, 0)} ⊆ interior halfSpaceC := by
  have hopen : IsOpen {x : SpaceX | -1 < x (0, 0)} :=
    isOpen_Ioi.preimage continuous_eval_zero_zero
  refine hopen.subset_interior_iff.2 fun x hx ↦ ?_
  rw [Set.mem_ofPred_eq] at hx
  rw [mem_halfSpaceC_iff]
  exact hx.le

/-- The normal cone $N_C$ of $C = \{x \in c_0(I) : x_{0,0} \ge -1\}$ is maximally monotone
(`Corollary \ref{cor:sum}`). -/
theorem isDualMaximalMonotone_dualNormalCone_halfSpaceC :
    MonotoneOperator.IsMaximalDualMonotone (VariationalAnalysis.dualNormalCone halfSpaceC) :=
  MonotoneOperator.isMaximalDualMonotone_dualNormalCone
    halfSpaceC_nonempty isClosed_halfSpaceC convex_halfSpaceC

/-- Rockafellar's interior qualification $\dom A \cap \mathrm{int}(\dom N_C) \ne \varnothing$
holds at $x^+$ (`Corollary \ref{cor:sum}`). -/
theorem effectiveDomain_botOperator_inter_interior_nonempty :
    (MonotoneOperator.effectiveDomain botOperator ∩
      interior (MonotoneOperator.effectiveDomain
        (VariationalAnalysis.dualNormalCone halfSpaceC))).Nonempty := by
  refine ⟨xPlus, xPlus_mem_effectiveDomain, ?_⟩
  rw [MonotoneOperator.effectiveDomain_dualNormalCone]
  refine openHalfSpace_subset_interior_halfSpaceC ?_
  rw [Set.mem_ofPred_eq, xPlus, examplePoint_zero_zero (by norm_num)]
  norm_num

/-- Diagonal pairing identity $\langle x, Ax \rangle$ for $x \in D$ (`Section 7`). -/
theorem botFunctional_self_apply {x : SpaceX} (hx : x ∈ botDomain) :
    botFunctional x hx x =
      x (0, 0) * (x (0, 0) - (SignType.sign (x (0, 0)) : ℝ)) -
        ∑' b : ℕ, (4 : ℝ)⁻¹ ^ (b + 1) * (1 / |x (0, 0)| ^ (b + 1)) ^ 2 := by
  rw [botFunctional_apply]
  have hq_abs : Summable (fun i : Index ↦ |botCoord x i|) := (mem_botDomain_iff_abs.1 hx).2
  have hterm_sum : Summable (fun i : Index ↦ botCoord x i * x i) := by
    refine (hq_abs.mul_right ‖x‖).of_norm_bounded fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hi : |x i| ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs] using ZeroAtInftyContinuousMap.norm_coe_le_norm x i
    exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)
  have hprod_cond := (summable_prod_of_nonneg (f := fun i : Index ↦ |botCoord x i * x i|)
    (fun _ ↦ abs_nonneg _)).1 (summable_abs_iff.2 hterm_sum)
  have houter : Summable (fun b : ℕ ↦ ∑' j : ℕ, botCoord x (b, j) * x (b, j)) := by
    refine hprod_cond.2.of_norm_bounded fun b ↦ ?_
    calc
      ‖∑' j : ℕ, botCoord x (b, j) * x (b, j)‖ ≤
          ∑' j : ℕ, ‖botCoord x (b, j) * x (b, j)‖ :=
        norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hprod_cond.1 b)
      _ = ∑' j : ℕ, |botCoord x (b, j) * x (b, j)| := by
        simp only [Real.norm_eq_abs]
  have hiter : ∑' i : Index, botCoord x i * x i =
      ∑' b : ℕ, ∑' j : ℕ, botCoord x (b, j) * x (b, j) :=
    hterm_sum.tsum_prod
  have hb0 : ∑' j : ℕ, botCoord x (0, j) * x (0, j) =
      x (0, 0) * (x (0, 0) - (SignType.sign (x (0, 0)) : ℝ)) := by
    have hrow0 : Summable (fun j : ℕ ↦ botCoord x (0, j) * x (0, j)) :=
      summable_abs_iff.1 (hprod_cond.1 0)
    rw [hrow0.tsum_eq_zero_add]
    have hrest : ∑' m : ℕ, botCoord x (0, m + 1) * x (0, m + 1) = 0 := by
      have hfn : (fun m : ℕ ↦ botCoord x (0, m + 1) * x (0, m + 1)) = fun _ ↦ 0 := by
        funext m
        simp [botCoord_zero_of_ne_zero x (Nat.succ_ne_zero m)]
      rw [hfn, tsum_zero]
    rw [hrest, add_zero, botCoord_zero_zero]
    ring
  have hb_succ (b : ℕ) :
      ∑' j : ℕ, botCoord x (b + 1, j) * x (b + 1, j) =
        -((4 : ℝ)⁻¹ ^ (b + 1) *
          ∑' j : ℕ,
            (botCoord x (b + 1, j) + 2 * ∑' m : ℕ, botCoord x (b + 1, j + 1 + m)) *
              botCoord x (b + 1, j)) := by
    have hterm_eq :
        (fun j : ℕ ↦ botCoord x (b + 1, j) * x (b + 1, j)) =
        (fun j : ℕ ↦ -((4 : ℝ)⁻¹ ^ (b + 1)) *
          ((botCoord x (b + 1, j) + 2 * ∑' m : ℕ, botCoord x (b + 1, j + 1 + m)) *
            botCoord x (b + 1, j))) := by
      funext j
      rw [x_eq_tail_botCoord hx (Nat.succ_ne_zero b) j]
      simp only [Nat.succ_eq_add_one]
      ring
    rw [hterm_eq, tsum_mul_left, neg_mul]
  have hblock_sq (b : ℕ) :
      (∑' j : ℕ, botCoord x (b + 1, j)) ^ 2 = (1 / |x (0, 0)| ^ (b + 1)) ^ 2 := by
    rw [tsum_botCoord_block hx (Nat.succ_ne_zero b)]
  rw [hiter, houter.tsum_eq_zero_add, hb0]
  simp_rw [hb_succ, tsum_neg]
  rw [weighted_energy_identity hq_abs]
  simp_rw [hblock_sq]
  ring

/-- Strict monotonicity pairing bound (`Section 7`): for every $x \in D$ with $x_{0,0} > 1$,
$\langle 0 - x, -e_{0,0} - Ax \rangle = x_{0,0}^2 - \frac{1}{4x_{0,0}^2 - 1} > \frac{2}{3}$. -/
theorem pairing_zero_negEval_sub_botFunctional {x : SpaceX} (hx : x ∈ botDomain)
    (hx_gt : 1 < x (0, 0)) :
    (2 / 3 : ℝ) <
      ((-(ZeroAtInftyContinuousMap.evalCLM ℝ (0, 0) : StrongDual ℝ SpaceX)) -
        botFunctional x hx) (0 - x) := by
  have hs : (SignType.sign (x (0, 0)) : ℝ) = 1 := by
    rw [sign_pos (by linarith), SignType.coe_one]
  have habs : |x (0, 0)| = x (0, 0) := abs_of_pos (by linarith)
  have hself := botFunctional_self_apply hx
  rw [hs, habs] at hself
  have hpair :
      ((-(ZeroAtInftyContinuousMap.evalCLM ℝ (0, 0) : StrongDual ℝ SpaceX)) -
        botFunctional x hx) (0 - x) =
        x (0, 0) ^ 2 -
          ∑' b : ℕ, ((4 * x (0, 0) ^ 2)⁻¹) ^ (b + 1) := by
    rw [sub_apply, zero_sub, map_neg, map_neg, neg_apply,
      ZeroAtInftyContinuousMap.evalCLM_apply, neg_neg, hself]
    have hterm :
        (fun b : ℕ ↦ (4 : ℝ)⁻¹ ^ (b + 1) * (1 / x (0, 0) ^ (b + 1)) ^ 2) =
        (fun b : ℕ ↦ ((4 * x (0, 0) ^ 2)⁻¹) ^ (b + 1)) := by
      funext b
      rw [one_div, ← inv_pow, ← pow_mul, mul_comm (b + 1) 2, pow_mul, ← mul_pow]
      congr 1
      rw [mul_inv, inv_pow]
    rw [hterm]
    ring
  let r : ℝ := (4 * x (0, 0) ^ 2)⁻¹
  have hxsq_gt : 1 < x (0, 0) ^ 2 := by nlinarith
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt : r < 1 := by
    dsimp only [r]
    rw [inv_lt_one_iff₀]
    right
    linarith
  have hgeom : ∑' b : ℕ, r ^ (b + 1) = 1 / (4 * x (0, 0) ^ 2 - 1) := by
    have h1 : (∑' b : ℕ, r ^ (b + 1)) = (∑' b : ℕ, r ^ b) * r := by
      simp_rw [pow_succ]
      exact tsum_mul_right
    rw [h1, tsum_geometric_of_lt_one hr_nonneg hr_lt]
    have hden : 4 * x (0, 0) ^ 2 ≠ 0 := by positivity
    have hsub : 4 * x (0, 0) ^ 2 - 1 ≠ 0 := by linarith
    dsimp only [r]
    field_simp [hden, hsub]
  rw [hpair]
  change (2 / 3 : ℝ) < x (0, 0) ^ 2 - ∑' b : ℕ, r ^ (b + 1)
  rw [hgeom]
  have hfrac_lt : 1 / (4 * x (0, 0) ^ 2 - 1) < 1 / 3 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

/-- The sum $A + N_C$ is not maximally monotone (`Corollary \ref{cor:sum}`). -/
theorem not_isDualMaximalMonotone_botOperator_add_dualNormalCone :
    ¬ MonotoneOperator.IsMaximalDualMonotone
      (MonotoneOperator.opAdd botOperator (VariationalAnalysis.dualNormalCone halfSpaceC)) := by
  intro hmax
  let p₀ : StrongDual ℝ SpaceX := -ZeroAtInftyContinuousMap.evalCLM ℝ (0, 0)
  have hrel : ∀ ⦃x : SpaceX⦄ ⦃w : StrongDual ℝ SpaceX⦄,
      w ∈ MonotoneOperator.opAdd botOperator (VariationalAnalysis.dualNormalCone halfSpaceC) x →
        0 ≤ (p₀ - w) (0 - x) := by
    rintro x w ⟨a, ha, b, hb, rfl⟩
    rcases mem_botOperator_iff.1 ha with ⟨hx, rfl⟩
    have hxC : x ∈ halfSpaceC := (VariationalAnalysis.mem_dualNormalCone_iff.1 hb).1
    rw [mem_halfSpaceC_iff] at hxC
    have hx_abs : 1 < |x (0, 0)| := (mem_botDomain_iff.1 hx).1
    have hx_gt : 1 < x (0, 0) := by
      by_contra hle
      push Not at hle
      have habs_le : |x (0, 0)| ≤ 1 := abs_le.2 ⟨hxC, hle⟩
      linarith
    have hx_int : x ∈ interior halfSpaceC :=
      openHalfSpace_subset_interior_halfSpaceC (by rw [Set.mem_ofPred_eq]; linarith)
    have hb_zero : b = 0 := by
      rw [MonotoneOperator.dualNormalCone_eq_singleton_zero_of_mem_interior hx_int,
        Set.mem_singleton_iff] at hb
      exact hb
    rw [hb_zero, add_zero]
    exact le_trans (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (pairing_zero_negEval_sub_botFunctional hx hx_gt).le
  obtain ⟨a₀, ha₀, _, _, _⟩ := hmax.mem_of_monotone hrel
  have h0dom : (0 : SpaceX) ∈ botDomain := (mem_botOperator_iff.1 ha₀).1
  have h0gt : 1 < |(0 : SpaceX) (0, 0)| := (mem_botDomain_iff.1 h0dom).1
  rw [zero_apply, abs_zero] at h0gt
  linarith

/-- The operator $A$ is not of type `(FPV)` (`Proposition \ref{prop:nonconvexclosure}`). -/
theorem not_isTypeFPV_botOperator :
    ¬ MonotoneOperator.IsTypeFPV botOperator := by
  intro hfpv
  let U : Set SpaceX := {x : SpaceX | -1 < x (0, 0)}
  have hU_open : IsOpen U :=
    isOpen_Ioi.preimage continuous_eval_zero_zero
  have hU_conv : Convex ℝ U := by
    rintro x hx y hy a b ha hb hab
    simp only [U, Set.mem_ofPred_eq, add_apply, smul_apply, smul_eq_mul] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab
      subst hab
      simpa using hy
    · nlinarith
  have hU_dom : (U ∩ MonotoneOperator.effectiveDomain botOperator).Nonempty := by
    refine ⟨xPlus, ?_, xPlus_mem_effectiveDomain⟩
    simp only [U, Set.mem_ofPred_eq, xPlus,
      examplePoint_zero_zero (by norm_num : (1 : ℝ) < |(2 : ℝ)|)]
    norm_num
  have h0U : (0 : SpaceX) ∈ U := by simp [U]
  let p₀ : StrongDual ℝ SpaceX := -ZeroAtInftyContinuousMap.evalCLM ℝ (0, 0)
  have hmem : p₀ ∈ botOperator 0 := by
    refine hfpv.mem_of_monotoneOn_open_convex hU_open hU_conv hU_dom h0U fun x a hxU ha ↦ ?_
    rcases mem_botOperator_iff.1 ha with ⟨hx, rfl⟩
    simp only [U, Set.mem_ofPred_eq] at hxU
    have hx_abs : 1 < |x (0, 0)| := (mem_botDomain_iff.1 hx).1
    have hx_gt : 1 < x (0, 0) := by
      by_contra hle
      push Not at hle
      have habs_le : |x (0, 0)| ≤ 1 := abs_le.2 ⟨hxU.le, hle⟩
      linarith
    exact le_trans (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (pairing_zero_negEval_sub_botFunctional hx hx_gt).le
  have h0dom : (0 : SpaceX) ∈ botDomain := (mem_botOperator_iff.1 hmem).1
  have h0gt : 1 < |(0 : SpaceX) (0, 0)| := (mem_botDomain_iff.1 h0dom).1
  rw [zero_apply, abs_zero] at h0gt
  linarith

/-- Contrapositive Simons–Verona–Verona deduction (`Section 7`): failure of type `(FPV)` for $A$
already implies the existence of a nonempty closed convex set $K$ satisfying
$\dom A \cap \mathrm{int}(K) \ne \varnothing$ such that $A + N_K$ is not maximally monotone. -/
theorem exists_normalCone_counterexample_from_not_isTypeFPV :
    ∃ K : Set SpaceX, K.Nonempty ∧ IsClosed K ∧ Convex ℝ K ∧
      (MonotoneOperator.effectiveDomain botOperator ∩ interior K).Nonempty ∧
      ¬ MonotoneOperator.IsMaximalDualMonotone
        (MonotoneOperator.opAdd botOperator (VariationalAnalysis.dualNormalCone K)) :=
  MonotoneOperator.exists_not_isMaximalDualMonotone_opAdd_dualNormalCone_of_not_isTypeFPV
    botOperator_isDualMaximalMonotone not_isTypeFPV_botOperator

/-- Explicit counterexample to Rockafellar's sum conjecture in $c_0(I)$
(`Corollary \ref{cor:sum}`). -/
theorem botOperator_sum_conjecture_counterexample :
    MonotoneOperator.IsMaximalDualMonotone botOperator ∧
      MonotoneOperator.IsMaximalDualMonotone (VariationalAnalysis.dualNormalCone halfSpaceC) ∧
      (MonotoneOperator.effectiveDomain botOperator ∩
        interior (MonotoneOperator.effectiveDomain
          (VariationalAnalysis.dualNormalCone halfSpaceC))).Nonempty ∧
      ¬ MonotoneOperator.IsMaximalDualMonotone
        (MonotoneOperator.opAdd botOperator (VariationalAnalysis.dualNormalCone halfSpaceC)) :=
  ⟨botOperator_isDualMaximalMonotone,
    isDualMaximalMonotone_dualNormalCone_halfSpaceC,
    effectiveDomain_botOperator_inter_interior_nonempty,
    not_isDualMaximalMonotone_botOperator_add_dualNormalCone⟩

/-- The Banach space $X = c_0(\mathbb{N}_0 \times \mathbb{N})$ fails Rockafellar's sum property
(`Corollary \ref{cor:sum}`). -/
theorem not_hasRockafellarSumProperty_c0 :
    ¬ MonotoneOperator.HasRockafellarSumProperty SpaceX := by
  intro hsum
  exact not_isDualMaximalMonotone_botOperator_add_dualNormalCone
    (hsum botOperator (VariationalAnalysis.dualNormalCone halfSpaceC)
      botOperator_isDualMaximalMonotone
      isDualMaximalMonotone_dualNormalCone_halfSpaceC
      effectiveDomain_botOperator_inter_interior_nonempty)

/-! ### Main Theorem -/

/-- Main theorem of Boț (`arXiv:2609.13906`): the explicit operator
$A : c_0(\mathbb{N}_0 \times \mathbb{N}) \rightrightarrows \ell^1(\mathbb{N}_0 \times \mathbb{N})$
has nonempty domain, is maximally monotone, is not of type `(FPV)`, satisfies
$\{x_{0,0} : x \in \dom A\} = (-\infty, -1) \cup (1, +\infty)$, and has nonconvex domain
closure $\overline{\dom A}$. -/
theorem botOperator_main :
    (MonotoneOperator.effectiveDomain botOperator).Nonempty ∧
      MonotoneOperator.IsMaximalDualMonotone botOperator ∧
      ¬ MonotoneOperator.IsTypeFPV botOperator ∧
      (fun x : SpaceX ↦ x (0, 0)) '' MonotoneOperator.effectiveDomain botOperator =
        Set.Iio (-1) ∪ Set.Ioi 1 ∧
      ¬ Convex ℝ (closure (MonotoneOperator.effectiveDomain botOperator)) :=
  ⟨⟨xPlus, xPlus_mem_effectiveDomain⟩,
    botOperator_isDualMaximalMonotone,
    not_isTypeFPV_botOperator,
    by rw [effectiveDomain_botOperator]; exact firstCoord_image_botDomain,
    nonconvex_closure_effectiveDomain_botOperator⟩

end Papers.arxiv_2609_13906
