/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Wei, He-Yi Liu, Bo Zeng, "New Outer
   Approximation Algorithms for Nonsmooth Convex MINLP Problems", arXiv:2602.04122,
   https://arxiv.org/abs/2602.04122. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_04122/README.md.
-/

public import Papers.arxiv_2602_04122.Defs

import Mathlib.Analysis.Convex.Hull
import Mathlib.Topology.Order.Compact

/-!
# Feasible Nonlinear Subproblems and MILP Equivalence (`arXiv:2602.04122v1`)

Formalization of Section 3.1 (`Feasible Nonlinear Subproblem`, lines 457–665) of
`arXiv:2602.04122v1` under standard Lean axioms: existence of `NLP(y_j)` minimizers and Slater
KKT tuples, partial-to-joint subgradient lifting, cut validity for `LP(r, y_j)` (Propositions 3.1
and 3.2), bounds and convex-hull characterization of `Π_j`, `Υ_i`, `ρ_j` (`\eqref{3.15-260126}`),
and equivalence between `(P)` and the feasible-branch MILP reformulation (Theorem 3.1).

## Main declarations

- Subgradient restriction & KKT existence: `Papers.arxiv_2602_04122.IsFeasibleKKT.toPartial`,
  `Papers.arxiv_2602_04122.mem_subdifferential_slice_of_mem_subdifferential_joint`,
  `Papers.arxiv_2602_04122.exists_isNLPOptimal_of_mem_feasibleYSet`,
  `Papers.arxiv_2602_04122.exists_isFeasiblePartialKKT_of_isNLPOptimal`,
  `Papers.arxiv_2602_04122.exists_isFeasibleKKT_of_isFeasiblePartialKKT`,
  `Papers.arxiv_2602_04122.exists_isFeasibleKKT_of_isNLPOptimal`.
- Linear cuts & parameters: `Papers.arxiv_2602_04122.prop_3_1`, `prop_3_1_joint`,
  `lpFeasibleSet`, `prop_3_2`, `bddAbove_piSet`, `le_piParam_of_mem`, `bddAbove_upsilonSet`,
  `rhoParam_pos`, `remark_3_15_piParam_eq_sup_upsilonParam`.
- Feasible MILP equivalence: `Papers.arxiv_2602_04122.thm_3_1`,
  `mem_feasMILPSet_of_mem_minlpFeasibleSet`, `le_snd_of_mem_feasMILPSet`,
  `exists_isMINLPOptimal_of_nonempty`, `exists_isFeasMILPOptimal_not_minlpFeasible`.

## Formalization Notes

See `README.md#formalization-notes` for the finiteness assumption on `Y ∩ ℤ^p`.
-/

public section

open Filter Set TauCeti Optimization VariationalAnalysis
open scoped Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2602_04122

private lemma sub_toLp_pair {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (z : WithLp 2 (E × F)) (x : E) (y : F) :
    z - WithLp.toLp 2 (x, y) = WithLp.toLp 2 (z.fst - x, z.snd - y) := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ E F).injective
  simp only [map_sub, WithLp.prodContinuousLinearEquiv_apply]
  ext <;> rfl

/-! ### 1. Subgradient Restriction and Joint-to-Partial KKT -/

/-- Restricting a joint subgradient `(α, β) ∈ ∂φ(x, y)` to the first coordinate yields a partial
subgradient `α ∈ ∂(φ(·, y))(x)`. -/
theorem mem_subdifferential_slice_of_mem_subdifferential_joint
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {φ : WithLp 2 (E × F) → ℝ}
    {x : E} {y : F} {α : E} {β : F}
    (h : WithLp.toLp 2 (α, β) ∈
      subdifferential (innerₗ (WithLp 2 (E × F))) (fun z ↦ (φ z : EReal))
        (WithLp.toLp 2 (x, y))) :
    α ∈ subdifferential (innerₗ E) (fun z ↦ (φ (WithLp.toLp 2 (z, y)) : EReal)) x := by
  rw [mem_subdifferential_coe_iff] at h ⊢
  intro x'
  have h' := h (WithLp.toLp 2 (x', y))
  have hsub : WithLp.toLp 2 (x', y) - WithLp.toLp 2 (x, y) =
      WithLp.toLp 2 (x' - x, (0 : F)) := by
    rw [sub_toLp_pair]; simp
  rw [innerₗ_apply_apply, hsub, WithLp.prod_inner_apply] at h'
  rw [innerₗ_apply_apply]
  simpa using h'

/-- Every joint-subgradient KKT tuple restricts to a partial-subgradient KKT tuple. -/
theorem IsFeasibleKKT.toPartial {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin p)} {lam : Fin m → ℝ}
    {alpha : EuclideanSpace ℝ (Fin n)} {beta : EuclideanSpace ℝ (Fin p)}
    {xi : Fin m → EuclideanSpace ℝ (Fin n)} {eta : Fin m → EuclideanSpace ℝ (Fin p)}
    (h : IsFeasibleKKT f g X x y lam alpha beta xi eta) :
    IsFeasiblePartialKKT f g X x y lam alpha xi := by
  rw [isFeasibleKKT_iff] at h
  rcases h with ⟨hlam, hcompl, hnorm, halpha, hxi⟩
  rw [isFeasiblePartialKKT_iff]
  refine ⟨hlam, hcompl, mem_subdifferential_slice_of_mem_subdifferential_joint halpha,
    fun i ↦ mem_subdifferential_slice_of_mem_subdifferential_joint (hxi i), hnorm⟩

/-! ### 2. Subproblem Minimizers and KKT Existence -/

/-- For every feasible integer vector `y_j ∈ T`, compactness and nonemptiness of `nlpFeasibleSet`
guarantee an optimal solution `x_j` to `NLP(y_j)`. -/
theorem exists_isNLPOptimal_of_mem_feasibleYSet {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (hstand : IsMINLPStanding f g X Y)
    {yJ : EuclideanSpace ℝ (Fin p)} (hyJ : yJ ∈ feasibleYSet g X Y) :
    ∃ xJ : EuclideanSpace ℝ (Fin n), IsNLPOptimal f g X yJ xJ := by
  rw [mem_feasibleYSet_iff] at hyJ
  have hclosed_g : IsClosed (⋂ i : Fin m, {x | g i (WithLp.toLp 2 (x, yJ)) ≤ 0}) :=
    isClosed_iInter fun i ↦ isClosed_le (hstand.continuous_slice_g i yJ) continuous_const
  have hclosed_feas : IsClosed (nlpFeasibleSet g X yJ) := by
    have heq : nlpFeasibleSet g X yJ =
        X ∩ ⋂ i : Fin m, {x | g i (WithLp.toLp 2 (x, yJ)) ≤ 0} := by
      ext x; simp [mem_nlpFeasibleSet_iff]
    rw [heq]
    exact hstand.isClosed_X.inter hclosed_g
  have hcompact : IsCompact (nlpFeasibleSet g X yJ) :=
    hstand.isCompact_X.of_isClosed_subset hclosed_feas
      fun _ hx ↦ (mem_nlpFeasibleSet_iff.1 hx).1
  obtain ⟨xJ, hxJ_mem, hxJ_min⟩ :=
    hcompact.exists_isMinOn hyJ.2 (hstand.continuous_slice_f yJ).continuousOn
  exact ⟨xJ, isNLPOptimal_iff.2 ⟨hxJ_mem, hxJ_min⟩⟩

/-- Under standing assumptions and Slater qualification `(A1)`, any optimal solution `x_j` of
`NLP(y_j)` satisfies the partial-subgradient KKT conditions (`\eqref{3.4-251030}`–
`\eqref{3.5-251030}`). -/
theorem exists_isFeasiblePartialKKT_of_isNLPOptimal {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (hstand : IsMINLPStanding f g X Y)
    (hslater : HasMINLPSlater g X Y) {yJ : EuclideanSpace ℝ (Fin p)}
    (hyJ : yJ ∈ feasibleYSet g X Y) {xJ : EuclideanSpace ℝ (Fin n)}
    (hopt : IsNLPOptimal f g X yJ xJ) :
    ∃ (lam : Fin m → ℝ) (alpha : EuclideanSpace ℝ (Fin n))
      (xi : Fin m → EuclideanSpace ℝ (Fin n)),
      IsFeasiblePartialKKT f g X xJ yJ lam alpha xi := by
  rw [isNLPOptimal_iff, nlpFeasibleSet_eq_ineqFeasibleSet] at hopt
  have hsl := (hasMINLPSlater_iff.1 hslater) yJ hyJ
  obtain ⟨lam, alpha, xi, hlam, hcompl, halpha, hxi, hnorm⟩ :=
    lem_nonsmooth_slater_kkt hstand.convex_X (hstand.convex_slice_f yJ)
      (hstand.continuous_slice_f yJ) (fun i ↦ hstand.convex_slice_g i yJ)
      (fun i ↦ hstand.continuous_slice_g i yJ) hsl hopt.1 hopt.2
  exact ⟨lam, alpha, xi, isFeasiblePartialKKT_iff.2 ⟨hlam, hcompl, halpha, hxi, hnorm⟩⟩

/-- Every partial-subgradient KKT tuple lifts to a joint-subgradient KKT tuple
(`\eqref{3.6-251030}`) by partial subgradient lifting. -/
theorem exists_isFeasibleKKT_of_isFeasiblePartialKKT {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (hstand : IsMINLPStanding f g X Y)
    {xJ : EuclideanSpace ℝ (Fin n)} {yJ : EuclideanSpace ℝ (Fin p)} {lam : Fin m → ℝ}
    {alpha : EuclideanSpace ℝ (Fin n)} {xi : Fin m → EuclideanSpace ℝ (Fin n)}
    (hpart : IsFeasiblePartialKKT f g X xJ yJ lam alpha xi) :
    ∃ (beta : EuclideanSpace ℝ (Fin p)) (eta : Fin m → EuclideanSpace ℝ (Fin p)),
      IsFeasibleKKT f g X xJ yJ lam alpha beta xi eta := by
  rw [isFeasiblePartialKKT_iff] at hpart
  rcases hpart with ⟨hlam, hcompl, halpha, hxi, hnorm⟩
  rw [isMINLPStanding_iff] at hstand
  obtain ⟨beta, hbeta⟩ := lem_partial_subgradient_lifting hstand.1 hstand.2.1 halpha
  have heta_ex : ∀ i : Fin m, ∃ η : EuclideanSpace ℝ (Fin p),
      WithLp.toLp 2 (xi i, η) ∈ subdifferential (innerₗ (JointSpace n p))
        (fun z ↦ (g i z : EReal)) (WithLp.toLp 2 (xJ, yJ)) :=
    fun i ↦ lem_partial_subgradient_lifting (hstand.2.2.1 i) (hstand.2.2.2.1 i) (hxi i)
  choose eta heta using heta_ex
  exact ⟨beta, eta, isFeasibleKKT_iff.2 ⟨hlam, hcompl, hnorm, hbeta, heta⟩⟩

/-- Existence of a joint-subgradient KKT tuple at any optimal solution `x_j` of `NLP(y_j)` under
standing assumptions and `(A1)`. -/
theorem exists_isFeasibleKKT_of_isNLPOptimal {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (hstand : IsMINLPStanding f g X Y)
    (hslater : HasMINLPSlater g X Y) {yJ : EuclideanSpace ℝ (Fin p)}
    (hyJ : yJ ∈ feasibleYSet g X Y) {xJ : EuclideanSpace ℝ (Fin n)}
    (hopt : IsNLPOptimal f g X yJ xJ) :
    ∃ (lam : Fin m → ℝ) (alpha : EuclideanSpace ℝ (Fin n))
      (beta : EuclideanSpace ℝ (Fin p)) (xi : Fin m → EuclideanSpace ℝ (Fin n))
      (eta : Fin m → EuclideanSpace ℝ (Fin p)),
      IsFeasibleKKT f g X xJ yJ lam alpha beta xi eta := by
  obtain ⟨lam, alpha, xi, hpart⟩ :=
    exists_isFeasiblePartialKKT_of_isNLPOptimal hstand hslater hyJ hopt
  obtain ⟨beta, eta, hKKT⟩ := exists_isFeasibleKKT_of_isFeasiblePartialKKT hstand hpart
  exact ⟨lam, alpha, beta, xi, eta, hKKT⟩

/-! ### 3. Linear Cut Validity and `LP(r, y_j)` -/

/-- **Proposition 3.1** (`\label{pro3.1}`, `\eqref{3.7-251030}`): if `(λ, α, ξ)` satisfies the
partial KKT system at `x_j ∈ X`, then for any `r > 0` and `x ∈ X` satisfying the scaled
linearized constraints `g_i(x_j, y_j) + r ⟨ξ_i, x - x_j⟩ ≤ 0`, one has `⟨α, x - x_j⟩ ≥ 0`. -/
theorem prop_3_1 {n p m : ℕ} {f : JointSpace n p → ℝ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : Convex ℝ X)
    {xJ x : EuclideanSpace ℝ (Fin n)} {yJ : EuclideanSpace ℝ (Fin p)} {lam : Fin m → ℝ}
    {alpha : EuclideanSpace ℝ (Fin n)} {xi : Fin m → EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hxJ : xJ ∈ X) (hKKT : IsFeasiblePartialKKT f g X xJ yJ lam alpha xi) (hr : 0 < r)
    (hx : x ∈ X)
    (hg_lin : ∀ i : Fin m, g i (WithLp.toLp 2 (xJ, yJ)) + r * ⟪xi i, x - xJ⟫_ℝ ≤ 0) :
    0 ≤ ⟪alpha, x - xJ⟫_ℝ := by
  rw [isFeasiblePartialKKT_iff] at hKKT
  rcases hKKT with ⟨hlam, hcompl, _, _, hnorm⟩
  have hpolar : ⟪-(alpha + ∑ i : Fin m, lam i • xi i), x - xJ⟫_ℝ ≤ 0 :=
    (contingent_normal_polarity hX hxJ).1 hnorm (x - xJ) (sub_mem_contingentCone hX hxJ hx)
  rw [inner_neg_left, neg_nonpos, inner_add_left, sum_inner] at hpolar
  have hterm : ∀ i : Fin m, lam i * ⟪xi i, x - xJ⟫_ℝ ≤ 0 := by
    intro i
    have hmul : lam i * (g i (WithLp.toLp 2 (xJ, yJ)) + r * ⟪xi i, x - xJ⟫_ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hlam i) (hg_lin i)
    have heq : lam i * (g i (WithLp.toLp 2 (xJ, yJ)) + r * ⟪xi i, x - xJ⟫_ℝ) =
        lam i * g i (WithLp.toLp 2 (xJ, yJ)) + r * (lam i * ⟪xi i, x - xJ⟫_ℝ) := by ring
    rw [heq, hcompl i, zero_add] at hmul
    exact nonpos_of_mul_nonpos_right hmul hr
  have hsum_le : ∑ i : Fin m, ⟪lam i • xi i, x - xJ⟫_ℝ ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ by rw [real_inner_smul_left]; exact hterm i
  linarith

/-- Joint-inner-product variant of Proposition 3.1 using `IsFeasibleKKT` and slice direction
`(x - x_j, 0)`. -/
theorem prop_3_1_joint {n p m : ℕ} {f : JointSpace n p → ℝ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : Convex ℝ X)
    {xJ x : EuclideanSpace ℝ (Fin n)} {yJ : EuclideanSpace ℝ (Fin p)} {lam : Fin m → ℝ}
    {alpha : EuclideanSpace ℝ (Fin n)} {beta : EuclideanSpace ℝ (Fin p)}
    {xi : Fin m → EuclideanSpace ℝ (Fin n)} {eta : Fin m → EuclideanSpace ℝ (Fin p)}
    {r : ℝ} (hxJ : xJ ∈ X) (hKKT : IsFeasibleKKT f g X xJ yJ lam alpha beta xi eta)
    (hr : 0 < r) (hx : x ∈ X)
    (hg_lin : ∀ i : Fin m, g i (WithLp.toLp 2 (xJ, yJ)) +
      r * ⟪WithLp.toLp 2 (xi i, eta i),
        WithLp.toLp 2 (x - xJ, (0 : EuclideanSpace ℝ (Fin p)))⟫_ℝ ≤ 0) :
    0 ≤ ⟪WithLp.toLp 2 (alpha, beta),
      WithLp.toLp 2 (x - xJ, (0 : EuclideanSpace ℝ (Fin p)))⟫_ℝ := by
  have hg_lin' : ∀ i : Fin m, g i (WithLp.toLp 2 (xJ, yJ)) + r * ⟪xi i, x - xJ⟫_ℝ ≤ 0 :=
    fun i ↦ by simpa [WithLp.prod_inner_apply] using hg_lin i
  simpa [WithLp.prod_inner_apply] using prop_3_1 hX hxJ hKKT.toPartial hr hx hg_lin'

/-- Feasible set of the linear program `LP(r, y_j)` (`\eqref{3.10-251030}`). -/
def lpFeasibleSet {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (xJ : EuclideanSpace ℝ (Fin n))
    (yJ : EuclideanSpace ℝ (Fin p)) (xi : Fin m → EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ X | ∀ i : Fin m, g i (WithLp.toLp 2 (xJ, yJ)) + r * ⟪xi i, x - xJ⟫_ℝ ≤ 0}

lemma lpFeasibleSet_def {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (xJ : EuclideanSpace ℝ (Fin n))
    (yJ : EuclideanSpace ℝ (Fin p)) (xi : Fin m → EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    lpFeasibleSet g X xJ yJ xi r =
      {x ∈ X | ∀ i : Fin m, g i (WithLp.toLp 2 (xJ, yJ)) + r * ⟪xi i, x - xJ⟫_ℝ ≤ 0} := by
  rfl

@[simp]
lemma mem_lpFeasibleSet_iff {n p m : ℕ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {xJ : EuclideanSpace ℝ (Fin n)}
    {yJ : EuclideanSpace ℝ (Fin p)} {xi : Fin m → EuclideanSpace ℝ (Fin n)} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ lpFeasibleSet g X xJ yJ xi r ↔
      x ∈ X ∧ ∀ i : Fin m, g i (WithLp.toLp 2 (xJ, yJ)) + r * ⟪xi i, x - xJ⟫_ℝ ≤ 0 :=
  Iff.rfl

/-- **Proposition 3.2** (`\label{pro3.2}`, `\eqref{3.10-251030}`): for any `r > 0`, `x_j` is
an optimal solution of `LP(r, y_j)` with optimal value `f(x_j, y_j)`. -/
theorem prop_3_2 {n p m : ℕ} {f : JointSpace n p → ℝ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : Convex ℝ X)
    {xJ : EuclideanSpace ℝ (Fin n)} {yJ : EuclideanSpace ℝ (Fin p)} {lam : Fin m → ℝ}
    {alpha : EuclideanSpace ℝ (Fin n)} {xi : Fin m → EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hxJ : xJ ∈ nlpFeasibleSet g X yJ)
    (hKKT : IsFeasiblePartialKKT f g X xJ yJ lam alpha xi) (hr : 0 < r) :
    xJ ∈ lpFeasibleSet g X xJ yJ xi r ∧
    IsMinOn (fun x ↦ f (WithLp.toLp 2 (xJ, yJ)) + ⟪alpha, x - xJ⟫_ℝ)
      (lpFeasibleSet g X xJ yJ xi r) xJ ∧
    (⨅ x ∈ lpFeasibleSet g X xJ yJ xi r,
      ((f (WithLp.toLp 2 (xJ, yJ)) + ⟪alpha, x - xJ⟫_ℝ : ℝ) : EReal)) =
      (f (WithLp.toLp 2 (xJ, yJ)) : EReal) := by
  rw [mem_nlpFeasibleSet_iff] at hxJ
  have hxJ_lp : xJ ∈ lpFeasibleSet g X xJ yJ xi r :=
    mem_lpFeasibleSet_iff.2 ⟨hxJ.1, fun i ↦ by simpa using hxJ.2 i⟩
  have hmin : IsMinOn (fun x ↦ f (WithLp.toLp 2 (xJ, yJ)) + ⟪alpha, x - xJ⟫_ℝ)
      (lpFeasibleSet g X xJ yJ xi r) xJ := by
    intro x hx
    rw [mem_lpFeasibleSet_iff] at hx
    have hnn := prop_3_1 hX hxJ.1 hKKT hr hx.1 hx.2
    dsimp only; rw [sub_self, inner_zero_right, add_zero]
    exact le_add_of_nonneg_right hnn
  refine ⟨hxJ_lp, hmin, le_antisymm ?_ ?_⟩
  · exact (iInf₂_le xJ hxJ_lp).trans_eq (by simp)
  · exact le_iInf₂_iff.2 fun x hx ↦ EReal.coe_le_coe_iff.2 (by simpa using hmin hx)

/-! ### 4. Parameters `Π_j`, `Υ_i`, `ρ_j` and Convex-Hull Reformulation -/

private lemma inner_pair_le_of_ball {n p : ℕ} {xJ x : EuclideanSpace ℝ (Fin n)}
    {yJ y : EuclideanSpace ℝ (Fin p)} {ξ : EuclideanSpace ℝ (Fin n)}
    {η : EuclideanSpace ℝ (Fin p)} {rx ry : ℝ}
    (hx : x ∈ Metric.closedBall xJ rx) (hy : y ∈ Metric.closedBall yJ ry) :
    ⟪WithLp.toLp 2 (ξ, η), WithLp.toLp 2 (x - xJ, y - yJ)⟫_ℝ ≤ ‖ξ‖ * rx + ‖η‖ * ry := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx hy
  rw [WithLp.prod_inner_apply]
  have h1 : ⟪ξ, x - xJ⟫_ℝ ≤ ‖ξ‖ * rx :=
    (real_inner_le_norm ξ (x - xJ)).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg ξ))
  have h2 : ⟪η, y - yJ⟫_ℝ ≤ ‖η‖ * ry :=
    (real_inner_le_norm η (y - yJ)).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg η))
  linarith

private def slicePiSet {n p m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (Y : Set (EuclideanSpace ℝ (Fin p))) (xJ : EuclideanSpace ℝ (Fin n))
    (yJ : EuclideanSpace ℝ (Fin p)) (xi : Fin m → EuclideanSpace ℝ (Fin n))
    (eta : Fin m → EuclideanSpace ℝ (Fin p)) (i : Fin m) : Set ℝ :=
  {v : ℝ | ∃ x ∈ X, ∃ y ∈ intSubset Y,
    v = ⟪WithLp.toLp 2 (xi i, eta i), WithLp.toLp 2 (x - xJ, y - yJ)⟫_ℝ}

private lemma bddAbove_slicePiSet {n p m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (hX_bd : Bornology.IsBounded X)
    (hY_fin : (intSubset Y).Finite) (xJ : EuclideanSpace ℝ (Fin n))
    (yJ : EuclideanSpace ℝ (Fin p)) (xi : Fin m → EuclideanSpace ℝ (Fin n))
    (eta : Fin m → EuclideanSpace ℝ (Fin p)) (i : Fin m) :
    BddAbove (slicePiSet X Y xJ yJ xi eta i) := by
  obtain ⟨rx, _, hrx⟩ := hX_bd.subset_closedBall_lt 0 xJ
  obtain ⟨ry, _, hry⟩ := hY_fin.isBounded.subset_closedBall_lt 0 yJ
  refine ⟨‖xi i‖ * rx + ‖eta i‖ * ry, ?_⟩
  rintro v ⟨x, hx, y, hy, rfl⟩
  exact inner_pair_le_of_ball (hrx hx) (hry hy)

/-- Boundedness above of `piSet` under boundedness of `X` and finiteness of `Y ∩ ℤ^p`. -/
theorem bddAbove_piSet {n p m : ℕ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin p))}
    (hX_bd : Bornology.IsBounded X) (hY_fin : (intSubset Y).Finite)
    (xJ : EuclideanSpace ℝ (Fin n)) (yJ : EuclideanSpace ℝ (Fin p))
    (xi : Fin m → EuclideanSpace ℝ (Fin n)) (eta : Fin m → EuclideanSpace ℝ (Fin p)) :
    BddAbove (piSet g X Y xJ yJ xi eta) := by
  obtain ⟨rx, _, hrx⟩ := hX_bd.subset_closedBall_lt 0 xJ
  obtain ⟨ry, _, hry⟩ := hY_fin.isBounded.subset_closedBall_lt 0 yJ
  refine ⟨∑ i : Fin m, (‖xi i‖ * rx + ‖eta i‖ * ry), ?_⟩
  intro v hv
  rw [mem_piSet_iff] at hv
  rcases hv with ⟨i, _, x, hx, y, hy, rfl⟩
  have hle := inner_pair_le_of_ball (ξ := xi i) (η := eta i) (hrx hx) (hry hy)
  have hterm : ‖xi i‖ * rx + ‖eta i‖ * ry ≤
      ∑ k : Fin m, (‖xi k‖ * rx + ‖eta k‖ * ry) :=
    Finset.single_le_sum (f := fun k : Fin m ↦ ‖xi k‖ * rx + ‖eta k‖ * ry)
      (fun k _ ↦ by positivity) (Finset.mem_univ i)
  exact hle.trans hterm

/-- Every value in `piSet` is bounded above by `piParam`. -/
theorem le_piParam_of_mem {n p m : ℕ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin p))}
    (hX_bd : Bornology.IsBounded X) (hY_fin : (intSubset Y).Finite)
    {xJ : EuclideanSpace ℝ (Fin n)} {yJ : EuclideanSpace ℝ (Fin p)}
    {xi : Fin m → EuclideanSpace ℝ (Fin n)} {eta : Fin m → EuclideanSpace ℝ (Fin p)}
    {v : ℝ} (hv : v ∈ piSet g X Y xJ yJ xi eta) :
    v ≤ piParam g X Y xJ yJ xi eta := by
  rw [piParam_def]
  exact le_csSup (bddAbove_piSet hX_bd hY_fin xJ yJ xi eta) hv

/-- Boundedness above of `upsilonSet` under boundedness of `X` and finiteness of `Y ∩ ℤ^p`. -/
theorem bddAbove_upsilonSet {n p m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (hX_bd : Bornology.IsBounded X)
    (hY_fin : (intSubset Y).Finite) (xJ : EuclideanSpace ℝ (Fin n))
    (yJ : EuclideanSpace ℝ (Fin p)) (xi : Fin m → EuclideanSpace ℝ (Fin n))
    (eta : Fin m → EuclideanSpace ℝ (Fin p)) (i : Fin m) :
    BddAbove (upsilonSet X Y xJ yJ xi eta i) := by
  obtain ⟨rx, _, hrx⟩ := hX_bd.subset_closedBall_lt 0 xJ
  obtain ⟨ry, _, hry⟩ := hY_fin.isBounded.subset_closedBall_lt 0 yJ
  refine ⟨‖xi i‖ * rx + ‖eta i‖ * ry, ?_⟩
  intro v hv
  rw [mem_upsilonSet_iff] at hv
  rcases hv with ⟨x, hx, y, hy, rfl⟩
  have hconv_ball : convexHull ℝ (intSubset Y) ⊆ Metric.closedBall yJ ry :=
    convexHull_min hry (convex_closedBall yJ ry)
  exact inner_pair_le_of_ball (hrx hx) (hconv_ball hy)

/-- Positivity of `rhoParam` whenever `x_j` is feasible for `NLP(y_j)` (`\eqref{3.24-251030}`). -/
theorem rhoParam_pos {n p m : ℕ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin p))}
    {xJ : EuclideanSpace ℝ (Fin n)} {yJ : EuclideanSpace ℝ (Fin p)}
    {xi : Fin m → EuclideanSpace ℝ (Fin n)} {eta : Fin m → EuclideanSpace ℝ (Fin p)}
    (hxJ : xJ ∈ nlpFeasibleSet g X yJ) :
    0 < rhoParam g X Y xJ yJ xi eta := by
  rw [rhoParam_def, mem_nlpFeasibleSet_iff] at *
  dsimp only
  split_ifs with hJ
  · refine div_pos (neg_pos.2 ?_) hJ.2
    rw [Finset.sup'_lt_iff]
    intro i hi
    rw [mem_inactiveIndices_iff] at hi
    exact lt_of_le_of_ne (hxJ.2 i) hi
  · exact one_pos

private lemma upsilonParam_eq_sSup_slicePiSet {n p m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin p))}
    (hX_ne : X.Nonempty) (hX_bd : Bornology.IsBounded X) (hY_ne : (intSubset Y).Nonempty)
    (hY_fin : (intSubset Y).Finite) (xJ : EuclideanSpace ℝ (Fin n))
    (yJ : EuclideanSpace ℝ (Fin p)) (xi : Fin m → EuclideanSpace ℝ (Fin n))
    (eta : Fin m → EuclideanSpace ℝ (Fin p)) (i : Fin m) :
    upsilonParam X Y xJ yJ xi eta i = sSup (slicePiSet X Y xJ yJ xi eta i) := by
  obtain ⟨x₀, hx₀⟩ := hX_ne
  obtain ⟨y₀, hy₀⟩ := hY_ne
  have hS_ne : (slicePiSet X Y xJ yJ xi eta i).Nonempty := ⟨_, x₀, hx₀, y₀, hy₀, rfl⟩
  have hS_bdd := bddAbove_slicePiSet hX_bd hY_fin xJ yJ xi eta i
  have hU_ne : (upsilonSet X Y xJ yJ xi eta i).Nonempty :=
    ⟨_, mem_upsilonSet_iff.2 ⟨x₀, hx₀, y₀, subset_convexHull ℝ (intSubset Y) hy₀, rfl⟩⟩
  rw [upsilonParam_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le hU_ne fun v hv ↦ ?_
    rw [mem_upsilonSet_iff] at hv
    rcases hv with ⟨x, hx, y, hy, rfl⟩
    let C : Set (EuclideanSpace ℝ (Fin p)) :=
      {w | ∀ u ∈ X, ⟪WithLp.toLp 2 (xi i, eta i), WithLp.toLp 2 (u - xJ, w - yJ)⟫_ℝ ≤
        sSup (slicePiSet X Y xJ yJ xi eta i)}
    have hsub : intSubset Y ⊆ C := fun w hw u hu ↦ le_csSup hS_bdd ⟨u, hu, w, hw, rfl⟩
    have hconv : Convex ℝ C := by
      intro w₁ hw₁ w₂ hw₂ a b ha hb hab u hu
      have hyJ_eq : yJ = a • yJ + b • yJ := by rw [← add_smul, hab, one_smul]
      have hdiff : (a • w₁ + b • w₂) - yJ = a • (w₁ - yJ) + b • (w₂ - yJ) := by
        conv_lhs => rw [hyJ_eq]
        rw [smul_sub, smul_sub]; abel
      have h1 := hw₁ u hu
      have h2 := hw₂ u hu
      rw [WithLp.prod_inner_apply] at h1 h2 ⊢
      rw [hdiff, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have ha1 := mul_le_mul_of_nonneg_left h1 ha
      have hb2 := mul_le_mul_of_nonneg_left h2 hb
      have hs : a * sSup (slicePiSet X Y xJ yJ xi eta i) +
          b * sSup (slicePiSet X Y xJ yJ xi eta i) = sSup (slicePiSet X Y xJ yJ xi eta i) := by
        rw [← add_mul, hab, one_mul]
      have hconst : ⟪xi i, u - xJ⟫_ℝ = a * ⟪xi i, u - xJ⟫_ℝ + b * ⟪xi i, u - xJ⟫_ℝ := by
        rw [← add_mul, hab, one_mul]
      dsimp only at ha1 hb2 ⊢; linarith
    exact convexHull_min hsub hconv hy x hx
  · refine csSup_le hS_ne ?_
    rintro v ⟨x, hx, y, hy, rfl⟩
    exact le_csSup (bddAbove_upsilonSet hX_bd hY_fin xJ yJ xi eta i)
      (mem_upsilonSet_iff.2 ⟨x, hx, y, subset_convexHull ℝ (intSubset Y) hy, rfl⟩)

/-- **Remark on `\eqref{3.15-260126}`**: `Π_j = max_{i ∈ J(x_j)} Υ_i`, where `Υ_i` is the optimal
value of the convex-hull relaxation `P_i` over `X × conv(Y ∩ ℤ^p)`. -/
theorem remark_3_15_piParam_eq_sup_upsilonParam {n p m : ℕ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (hX_ne : X.Nonempty)
    (hX_bd : Bornology.IsBounded X) (hY_ne : (intSubset Y).Nonempty)
    (hY_fin : (intSubset Y).Finite) {xJ : EuclideanSpace ℝ (Fin n)}
    {yJ : EuclideanSpace ℝ (Fin p)} {xi : Fin m → EuclideanSpace ℝ (Fin n)}
    {eta : Fin m → EuclideanSpace ℝ (Fin p)}
    (hJ : (inactiveIndices g xJ yJ).Nonempty) :
    piParam g X Y xJ yJ xi eta =
      (inactiveIndices g xJ yJ).sup' hJ (upsilonParam X Y xJ yJ xi eta) := by
  rcases hJ with ⟨i₀, hi₀⟩
  rcases hX_ne with ⟨x₀, hx₀⟩
  rcases hY_ne with ⟨y₀, hy₀⟩
  have hpi_ne : (piSet g X Y xJ yJ xi eta).Nonempty :=
    ⟨_, mem_piSet_iff.2 ⟨i₀, hi₀, x₀, hx₀, y₀, hy₀, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · rw [piParam_def]
    refine csSup_le hpi_ne fun v hv ↦ ?_
    rw [mem_piSet_iff] at hv
    rcases hv with ⟨i, hi, x, hx, y, hy, rfl⟩
    have hv_ups : ⟪WithLp.toLp 2 (xi i, eta i), WithLp.toLp 2 (x - xJ, y - yJ)⟫_ℝ ≤
        upsilonParam X Y xJ yJ xi eta i := by
      rw [upsilonParam_eq_sSup_slicePiSet ⟨x₀, hx₀⟩ hX_bd ⟨y₀, hy₀⟩ hY_fin]
      exact le_csSup (bddAbove_slicePiSet hX_bd hY_fin xJ yJ xi eta i) ⟨x, hx, y, hy, rfl⟩
    exact hv_ups.trans (Finset.le_sup' (upsilonParam X Y xJ yJ xi eta) hi)
  · refine Finset.sup'_le ⟨i₀, hi₀⟩ _ fun i hi ↦ ?_
    rw [upsilonParam_eq_sSup_slicePiSet ⟨x₀, hx₀⟩ hX_bd ⟨y₀, hy₀⟩ hY_fin]
    refine csSup_le ⟨_, x₀, hx₀, y₀, hy₀, rfl⟩ ?_
    rintro v ⟨x, hx, y, hy, rfl⟩
    exact le_piParam_of_mem hX_bd hY_fin (mem_piSet_iff.2 ⟨i, hi, x, hx, y, hy, rfl⟩)

/-! ### 5. Feasible-Branch MILP Equivalence -/

/-- Any feasible point `z` of `(P)` yields a feasible point `(z, f z)` of the MILP
reformulation `\eqref{3.25-251030}`. -/
theorem mem_feasMILPSet_of_mem_minlpFeasibleSet {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (hX_bd : Bornology.IsBounded X)
    (hYfin : (intSubset Y).Finite)
    {xT : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {alpha : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {beta : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {xi : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n)}
    {eta : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p)}
    {rho : EuclideanSpace ℝ (Fin p) → ℝ}
    (hxT : ∀ yJ ∈ feasibleYSet g X Y, xT yJ ∈ nlpFeasibleSet g X yJ)
    (hKKT : ∀ yJ ∈ feasibleYSet g X Y, ∃ lam : Fin m → ℝ,
      IsFeasibleKKT f g X (xT yJ) yJ lam (alpha yJ) (beta yJ) (xi yJ) (eta yJ))
    (hrho : ∀ yJ ∈ feasibleYSet g X Y,
      rho yJ = rhoParam g X Y (xT yJ) yJ (xi yJ) (eta yJ))
    {z : JointSpace n p} (hz : z ∈ minlpFeasibleSet g X Y) :
    (z, f z) ∈ feasMILPSet f g X Y xT alpha beta xi eta rho := by
  rw [mem_minlpFeasibleSet_iff] at hz
  rcases hz with ⟨hzX, hzY, hzg⟩
  have hzsnd_T : z.snd ∈ feasibleYSet g X Y :=
    mem_feasibleYSet_iff.2 ⟨hzY, ⟨z.fst, mem_nlpFeasibleSet_iff.2 ⟨hzX, fun i ↦ hzg i⟩⟩⟩
  rw [mem_feasMILPSet_iff]
  refine ⟨hzX, hzsnd_T, ?_, ?_⟩
  · intro yJ hyJ
    obtain ⟨lam, hlam_KKT⟩ := hKKT yJ hyJ
    rw [isFeasibleKKT_iff] at hlam_KKT
    have hsub := hlam_KKT.2.2.2.1
    rw [mem_subdifferential_coe_iff] at hsub
    have hsub' := hsub z
    rwa [innerₗ_apply_apply, real_inner_comm, sub_toLp_pair] at hsub'
  · intro yJ hyJ i
    obtain ⟨lam, hlam_KKT⟩ := hKKT yJ hyJ
    rw [isFeasibleKKT_iff] at hlam_KKT
    have hsub := hlam_KKT.2.2.2.2 i
    rw [mem_subdifferential_coe_iff] at hsub
    have hsub' := hsub z
    rw [innerₗ_apply_apply, real_inner_comm, sub_toLp_pair] at hsub'
    have hxJ_feas := mem_nlpFeasibleSet_iff.1 (hxT yJ hyJ)
    have hgi_neg : g i (WithLp.toLp 2 (xT yJ, yJ)) +
        ⟪WithLp.toLp 2 (xi yJ i, eta yJ i),
          WithLp.toLp 2 (z.fst - xT yJ, z.snd - yJ)⟫_ℝ ≤ 0 := hsub'.trans (hzg i)
    rw [hrho yJ hyJ]
    by_cases hact : g i (WithLp.toLp 2 (xT yJ, yJ)) = 0
    · have hrho_pos := rhoParam_pos (hxT yJ hyJ) (Y := Y) (xi := xi yJ) (eta := eta yJ)
      rw [hact, zero_add]
      exact mul_nonpos_of_nonneg_of_nonpos hrho_pos.le (by linarith)
    · have hi_inact := mem_inactiveIndices_iff.2 hact
      have hle_pi := le_piParam_of_mem (xi := xi yJ) (eta := eta yJ) hX_bd hYfin
        (mem_piSet_iff.2 ⟨i, hi_inact, z.fst, hzX, z.snd, hzY, rfl⟩)
      rw [rhoParam_def]; dsimp only
      split_ifs with hcond
      · set J := inactiveIndices g (xT yJ) yJ
        set M := J.sup' hcond.1 fun k ↦ g k (WithLp.toLp 2 (xT yJ, yJ))
        set piV := piParam g X Y (xT yJ) yJ (xi yJ) (eta yJ)
        have hM_nonpos : M ≤ 0 := Finset.sup'_le hcond.1 _ fun k _ ↦ hxJ_feas.2 k
        have hrho_nn : 0 ≤ (-M) / piV := div_nonneg (neg_nonneg.2 hM_nonpos) hcond.2.le
        have hmul_le : ((-M) / piV) * ⟪WithLp.toLp 2 (xi yJ i, eta yJ i),
            WithLp.toLp 2 (z.fst - xT yJ, z.snd - yJ)⟫_ℝ ≤ -M :=
          (mul_le_mul_of_nonneg_left hle_pi hrho_nn).trans_eq (div_mul_cancel₀ _ hcond.2.ne')
        have hgi_le_sup : g i (WithLp.toLp 2 (xT yJ, yJ)) ≤ M :=
          Finset.le_sup' (fun k ↦ g k (WithLp.toLp 2 (xT yJ, yJ))) hi_inact
        linarith
      · have hpi_nonpos : piParam g X Y (xT yJ) yJ (xi yJ) (eta yJ) ≤ 0 := by
          by_contra hlt; exact hcond ⟨⟨i, hi_inact⟩, not_le.1 hlt⟩
        have hdir_nonpos := hle_pi.trans hpi_nonpos
        have hgi_le := hxJ_feas.2 i
        linarith

/-- For any feasible point `q = ((x̄, ȳ), θ̄)` of `\eqref{3.25-251030}`, Proposition 3.1 bounds
`θ̄` from below by `f(xT ȳ, ȳ)`. -/
theorem le_snd_of_mem_feasMILPSet {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (hX : Convex ℝ X)
    {xT : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {alpha : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {beta : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {xi : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n)}
    {eta : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p)}
    {rho : EuclideanSpace ℝ (Fin p) → ℝ} {q : JointSpace n p × ℝ}
    (hq : q ∈ feasMILPSet f g X Y xT alpha beta xi eta rho)
    (hxT : xT q.1.snd ∈ X) {lam : Fin m → ℝ}
    (hKKT : IsFeasibleKKT f g X (xT q.1.snd) q.1.snd lam
      (alpha q.1.snd) (beta q.1.snd) (xi q.1.snd) (eta q.1.snd))
    (hrho : 0 < rho q.1.snd) :
    f (WithLp.toLp 2 (xT q.1.snd, q.1.snd)) ≤ q.2 := by
  rw [mem_feasMILPSet_iff] at hq
  rcases hq with ⟨hqX, hqy, hobj, hcon⟩
  have hcon_y : ∀ i : Fin m, g i (WithLp.toLp 2 (xT q.1.snd, q.1.snd)) +
      rho q.1.snd * ⟪WithLp.toLp 2 (xi q.1.snd i, eta q.1.snd i),
        WithLp.toLp 2 (q.1.fst - xT q.1.snd, (0 : EuclideanSpace ℝ (Fin p)))⟫_ℝ ≤ 0 :=
    fun i ↦ by simpa [sub_self] using hcon q.1.snd hqy i
  have hnonneg := prop_3_1_joint hX hxT hKKT hrho hqX hcon_y
  have hobj_y : f (WithLp.toLp 2 (xT q.1.snd, q.1.snd)) +
      ⟪WithLp.toLp 2 (alpha q.1.snd, beta q.1.snd),
        WithLp.toLp 2 (q.1.fst - xT q.1.snd, (0 : EuclideanSpace ℝ (Fin p)))⟫_ℝ ≤ q.2 := by
    simpa [sub_self] using hobj q.1.snd hqy
  linarith

/-- Under standing assumptions and finiteness of `Y ∩ ℤ^p`, problem `(P)` attains its minimum
whenever its feasible set is nonempty. -/
theorem exists_isMINLPOptimal_of_nonempty {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (hstand : IsMINLPStanding f g X Y)
    (hYfin : (intSubset Y).Finite) (hne : (minlpFeasibleSet g X Y).Nonempty) :
    ∃ z : JointSpace n p, IsMINLPOptimal f g X Y z := by
  obtain ⟨z₀, hz₀⟩ := hne
  rw [mem_minlpFeasibleSet_iff] at hz₀
  have hT_sub : feasibleYSet g X Y ⊆ intSubset Y := fun _ hy ↦ (mem_feasibleYSet_iff.1 hy).1
  let Tfin := (hYfin.subset hT_sub).toFinset
  have hT_ne : Tfin.Nonempty := ⟨z₀.snd, (hYfin.subset hT_sub).mem_toFinset.2
    (mem_feasibleYSet_iff.2 ⟨hz₀.2.1, ⟨z₀.fst, mem_nlpFeasibleSet_iff.2 ⟨hz₀.1, hz₀.2.2⟩⟩⟩)⟩
  have hex_x : ∀ yJ, ∃ xJ, yJ ∈ feasibleYSet g X Y → IsNLPOptimal f g X yJ xJ := by
    intro yJ
    by_cases hy : yJ ∈ feasibleYSet g X Y
    · obtain ⟨xJ, hxJ⟩ := exists_isNLPOptimal_of_mem_feasibleYSet hstand hy
      exact ⟨xJ, fun _ ↦ hxJ⟩
    · exact ⟨0, fun h ↦ absurd h hy⟩
  choose xT hxT using hex_x
  obtain ⟨yStar, hyStar_mem, hyStar_min⟩ :=
    Tfin.exists_min_image (fun y ↦ f (WithLp.toLp 2 (xT y, y))) hT_ne
  have hyStar_T := (hYfin.subset hT_sub).mem_toFinset.1 hyStar_mem
  have hxStar_opt := isNLPOptimal_iff.1 (hxT yStar hyStar_T)
  have hxStar_feas := mem_nlpFeasibleSet_iff.1 hxStar_opt.1
  refine ⟨WithLp.toLp 2 (xT yStar, yStar), isMINLPOptimal_iff.2 ⟨?_, ?_⟩⟩
  · exact mem_minlpFeasibleSet_iff.2
      ⟨hxStar_feas.1, (mem_feasibleYSet_iff.1 hyStar_T).1, hxStar_feas.2⟩
  · intro w hw
    rw [mem_minlpFeasibleSet_iff] at hw
    have hw_T : w.snd ∈ feasibleYSet g X Y :=
      mem_feasibleYSet_iff.2 ⟨hw.2.1, ⟨w.fst, mem_nlpFeasibleSet_iff.2 ⟨hw.1, hw.2.2⟩⟩⟩
    have hw_opt := isNLPOptimal_iff.1 (hxT w.snd hw_T)
    exact (hyStar_min w.snd ((hYfin.subset hT_sub).mem_toFinset.2 hw_T)).trans
      (hw_opt.2 (mem_nlpFeasibleSet_iff.2 ⟨hw.1, hw.2.2⟩))

/-- **Theorem 3.1** (`\label{th3.1}`, `\eqref{3.25-251030}`): the feasible-branch MILP master
problem is equivalent to convex MINLP `(P)`. -/
theorem thm_3_1 {n p m : ℕ} {f : JointSpace n p → ℝ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin p))}
    (hstand : IsMINLPStanding f g X Y) (hYfin : (intSubset Y).Finite)
    {xT : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {alpha : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {beta : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {xi : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n)}
    {eta : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p)}
    {rho : EuclideanSpace ℝ (Fin p) → ℝ}
    (hxT : ∀ yJ ∈ feasibleYSet g X Y, IsNLPOptimal f g X yJ (xT yJ))
    (hKKT : ∀ yJ ∈ feasibleYSet g X Y, ∃ lam : Fin m → ℝ,
      IsFeasibleKKT f g X (xT yJ) yJ lam (alpha yJ) (beta yJ) (xi yJ) (eta yJ))
    (hrho : ∀ yJ ∈ feasibleYSet g X Y,
      rho yJ = rhoParam g X Y (xT yJ) yJ (xi yJ) (eta yJ)) :
    minlpOptVal f g X Y = feasMILPOptVal f g X Y xT alpha beta xi eta rho ∧
    (∀ z : JointSpace n p, IsMINLPOptimal f g X Y z →
      IsFeasMILPOptimal f g X Y xT alpha beta xi eta rho (z, f z)) ∧
    (∀ q : JointSpace n p × ℝ, IsFeasMILPOptimal f g X Y xT alpha beta xi eta rho q →
      q.1.snd ∈ feasibleYSet g X Y ∧
      IsMINLPOptimal f g X Y (WithLp.toLp 2 (xT q.1.snd, q.1.snd)) ∧
      q.2 = f (WithLp.toLp 2 (xT q.1.snd, q.1.snd))) := by
  have hX_bd := (isMINLPStanding_iff.1 hstand).2.2.2.2.2.2.1
  have hxT_feas : ∀ yJ ∈ feasibleYSet g X Y, xT yJ ∈ nlpFeasibleSet g X yJ :=
    fun yJ hyJ ↦ (isNLPOptimal_iff.1 (hxT yJ hyJ)).1
  have hmem : ∀ z ∈ minlpFeasibleSet g X Y,
      (z, f z) ∈ feasMILPSet f g X Y xT alpha beta xi eta rho :=
    fun z hz ↦ mem_feasMILPSet_of_mem_minlpFeasibleSet hX_bd hYfin hxT_feas hKKT hrho hz
  have hproj_feas : ∀ {yJ}, yJ ∈ feasibleYSet g X Y →
      WithLp.toLp 2 (xT yJ, yJ) ∈ minlpFeasibleSet g X Y := by
    intro yJ hyJ
    have hx := mem_nlpFeasibleSet_iff.1 (hxT_feas yJ hyJ)
    exact mem_minlpFeasibleSet_iff.2 ⟨hx.1, (mem_feasibleYSet_iff.1 hyJ).1, hx.2⟩
  have hle_snd : ∀ q ∈ feasMILPSet f g X Y xT alpha beta xi eta rho,
      f (WithLp.toLp 2 (xT q.1.snd, q.1.snd)) ≤ q.2 := by
    intro q hq
    have hqy := (mem_feasMILPSet_iff.1 hq).2.1
    have hx := hxT_feas q.1.snd hqy
    obtain ⟨lam, hlam_KKT⟩ := hKKT q.1.snd hqy
    have hrho_pos : 0 < rho q.1.snd := by rw [hrho q.1.snd hqy]; exact rhoParam_pos hx
    exact le_snd_of_mem_feasMILPSet hstand.convex_X hq (mem_nlpFeasibleSet_iff.1 hx).1
      hlam_KKT hrho_pos
  refine ⟨le_antisymm ?_ ?_, ?_, ?_⟩
  · rw [feasMILPOptVal_def]
    refine le_iInf₂_iff.2 fun q hq ↦ ?_
    exact (minlpOptVal_le f g X Y (hproj_feas (mem_feasMILPSet_iff.1 hq).2.1)).trans
      (EReal.coe_le_coe_iff.2 (hle_snd q hq))
  · rw [le_minlpOptVal_iff]
    intro z hz
    rw [feasMILPOptVal_def]
    exact iInf₂_le (z, f z) (hmem z hz)
  · intro z hz
    rw [isMINLPOptimal_iff] at hz
    rw [isFeasMILPOptimal_iff]
    exact ⟨hmem z hz.1, fun q hq ↦
      (hz.2 (hproj_feas (mem_feasMILPSet_iff.1 hq).2.1)).trans (hle_snd q hq)⟩
  · intro q hq
    rw [isFeasMILPOptimal_iff] at hq
    have hqy := (mem_feasMILPSet_iff.1 hq.1).2.1
    have hz₀ := hproj_feas hqy
    have hle_q := hle_snd q hq.1
    have hq_le := hq.2 (hmem _ hz₀)
    refine ⟨hqy, isMINLPOptimal_iff.2 ⟨hz₀, fun w hw ↦ hle_q.trans (hq.2 (hmem w hw))⟩,
      le_antisymm hq_le hle_q⟩

/-! ### 6. Projection Necessity Example -/

private def coordAffine1 (c d : ℝ) : EuclideanSpace ℝ (Fin 1) →ᴬ[ℝ] ℝ where
  toFun x := c * x 0 + d
  linear :=
    { toFun := fun x ↦ c * x 0
      map_add' := fun x y ↦ by simp only [PiLp.add_apply]; ring
      map_smul' := fun r x ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_vadd' x v := by
    simp only [vadd_eq_add, PiLp.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; ring
  cont := (continuous_const.mul (PiLp.continuous_apply 2 _ 0)).add continuous_const

private lemma coordAffine1_apply (c d : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    coordAffine1 c d x = c * x 0 + d := rfl

/-- Concrete example (`X = [-1, 1]`, `Y = {0}`, `f(x, y) = x^2`, `g(x, y) = x^2 - 1/4`) showing
that an optimal MILP solution `q = ((1, 0), 0)` need not satisfy `q.1 ∈ minlpFeasibleSet g X Y`,
explaining why Theorem 3.1 projects back to `(xT q.1.snd, q.1.snd)`. -/
theorem exists_isFeasMILPOptimal_not_minlpFeasible :
    ∃ (f : JointSpace 1 1 → ℝ) (g : Fin 1 → JointSpace 1 1 → ℝ)
      (X : Set (EuclideanSpace ℝ (Fin 1))) (Y : Set (EuclideanSpace ℝ (Fin 1)))
      (xT alpha : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (beta : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (xi : EuclideanSpace ℝ (Fin 1) → Fin 1 → EuclideanSpace ℝ (Fin 1))
      (eta : EuclideanSpace ℝ (Fin 1) → Fin 1 → EuclideanSpace ℝ (Fin 1))
      (rho : EuclideanSpace ℝ (Fin 1) → ℝ) (q : JointSpace 1 1 × ℝ),
      IsMINLPStanding f g X Y ∧ HasMINLPSlater g X Y ∧ (intSubset Y).Finite ∧
      (∀ yJ ∈ feasibleYSet g X Y, IsNLPOptimal f g X yJ (xT yJ)) ∧
      (∀ yJ ∈ feasibleYSet g X Y, ∃ lam : Fin 1 → ℝ,
        IsFeasibleKKT f g X (xT yJ) yJ lam (alpha yJ) (beta yJ) (xi yJ) (eta yJ)) ∧
      (∀ yJ ∈ feasibleYSet g X Y, rho yJ = rhoParam g X Y (xT yJ) yJ (xi yJ) (eta yJ)) ∧
      IsFeasMILPOptimal f g X Y xT alpha beta xi eta rho q ∧
      q.1 ∉ minlpFeasibleSet g X Y := by
  let f : JointSpace 1 1 → ℝ := fun z ↦ (z.fst 0) ^ 2
  let g : Fin 1 → JointSpace 1 1 → ℝ := fun _ z ↦ (z.fst 0) ^ 2 - 1 / 4
  let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (-1 : ℝ) 1}
  let Y : Set (EuclideanSpace ℝ (Fin 1)) := {0}
  let xT : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let alpha : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let beta : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let xi : EuclideanSpace ℝ (Fin 1) → Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let eta : EuclideanSpace ℝ (Fin 1) → Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let rho : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
  let xBar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let q : JointSpace 1 1 × ℝ := (WithLp.toLp 2 (xBar, (0 : EuclideanSpace ℝ (Fin 1))), 0)
  have hf_conv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    simp only [f, smul_eq_mul]
    have hlin : (a • z₁ + b • z₂).fst 0 = a * z₁.fst 0 + b * z₂.fst 0 := rfl
    rw [hlin]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (z₁.fst 0 - z₂.fst 0)),
      show a = 1 - b by linarith]
  have hf_cont : Continuous f :=
    ((PiLp.continuous_apply 2 _ 0).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.fst).pow 2
  have hg_conv : ∀ i : Fin 1, ConvexOn ℝ Set.univ (g i) := fun _ ↦
    ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ by
      have hle := hf_conv.2 (Set.mem_univ z₁) (Set.mem_univ z₂) ha hb hab
      simp only [f, g, smul_eq_mul] at hle ⊢; nlinarith⟩
  have hX_poly : IsConvexPolyhedron X := by
    let φ : Fin 2 → (EuclideanSpace ℝ (Fin 1) →ᴬ[ℝ] ℝ) :=
      ![coordAffine1 1 (-1), coordAffine1 (-1) (-1)]
    have hX_eq : X = {x | ∀ i : Fin 2, φ i x ≤ 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, X, Set.mem_Icc, Fin.forall_fin_two, φ, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, coordAffine1_apply]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hX_eq]; exact isConvexPolyhedron_setOf_forall φ
  have hX_bd : Bornology.IsBounded X := by
    refine (Metric.isBounded_closedBall : Bornology.IsBounded
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)).subset fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simpa only [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs] using
      abs_le.2 (by simpa [X] using hx)
  have hY_poly : IsConvexPolyhedron Y := by
    let ψ : Fin 2 → (EuclideanSpace ℝ (Fin 1) →ᴬ[ℝ] ℝ) := ![coordAffine1 1 0, coordAffine1 (-1) 0]
    have hY_eq : Y = {y | ∀ i : Fin 2, ψ i y ≤ 0} := by
      ext y
      simp only [Set.mem_ofPred_eq, Y, Set.mem_singleton_iff, Fin.forall_fin_two, ψ,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, coordAffine1_apply]
      constructor
      · rintro rfl; norm_num
      · rintro ⟨h1, h2⟩; have hy0 : y 0 = 0 := by linarith
        apply PiLp.ext; intro i; fin_cases i; exact hy0
    rw [hY_eq]; exact isConvexPolyhedron_setOf_forall ψ
  have hstand := isMINLPStanding_iff.2 ⟨hf_conv, hf_cont, hg_conv,
    fun _ ↦ hf_cont.sub continuous_const, hX_poly, ⟨0, by simp [X]⟩, hX_bd, hY_poly⟩
  have hYfin : (intSubset Y).Finite :=
    (Set.finite_singleton 0).subset fun _ hy ↦ (mem_intSubset_iff.1 hy).1
  have hsl : HasMINLPSlater g X Y := hasMINLPSlater_iff.2 fun _ _ ↦
    hasSlaterCondition_iff.2 ⟨0, by simp [X], fun _ ↦ by simp [g]⟩
  have hxT_opt : ∀ yJ ∈ feasibleYSet g X Y, IsNLPOptimal f g X yJ (xT yJ) := fun yJ _ ↦
    isNLPOptimal_iff.2 ⟨mem_nlpFeasibleSet_iff.2 ⟨by simp [X, xT], fun _ ↦ by simp [g, xT]⟩,
      fun x _ ↦ by simpa [f, xT] using sq_nonneg (x 0)⟩
  have hKKT : ∀ yJ ∈ feasibleYSet g X Y, ∃ lam : Fin 1 → ℝ,
      IsFeasibleKKT f g X (xT yJ) yJ lam (alpha yJ) (beta yJ) (xi yJ) (eta yJ) := by
    intro yJ _
    refine ⟨0, isFeasibleKKT_iff.2 ⟨fun _ ↦ le_rfl, fun _ ↦ by simp, ?_, ?_, fun _ ↦ ?_⟩⟩
    · rw [mem_normalCone_iff]; exact ⟨by simp [X, xT], fun _ _ ↦ by simp [alpha, xi]⟩
    · rw [mem_subdifferential_coe_iff]; intro z
      rw [innerₗ_apply_apply, WithLp.prod_inner_apply]; dsimp only [alpha, beta, xT, f]
      rw [inner_zero_right, inner_zero_right, add_zero, add_zero]
      exact (by rw [zero_pow two_ne_zero]; exact sq_nonneg (z.fst 0) :
        (0 : ℝ) ^ 2 ≤ (z.fst 0) ^ 2)
    · rw [mem_subdifferential_coe_iff]; intro z
      rw [innerₗ_apply_apply, WithLp.prod_inner_apply]; dsimp only [xi, eta, xT, g]
      rw [inner_zero_right, inner_zero_right, add_zero, add_zero]
      exact (by rw [zero_pow two_ne_zero]; linarith [sq_nonneg (z.fst 0)] :
        (0 : ℝ) ^ 2 - 1 / 4 ≤ (z.fst 0) ^ 2 - 1 / 4)
  have hrho : ∀ yJ ∈ feasibleYSet g X Y,
      rho yJ = rhoParam g X Y (xT yJ) yJ (xi yJ) (eta yJ) := by
    intro yJ _
    have hpi_le : piParam g X Y (xT yJ) yJ (xi yJ) (eta yJ) ≤ 0 := by
      rw [piParam_def]
      exact Real.sSup_nonpos fun v hv ↦ by
        rcases mem_piSet_iff.1 hv with ⟨_, _, _, _, _, _, rfl⟩; simp [xi, eta]
    rw [rhoParam_def]; dsimp only; split_ifs with h
    · exact absurd h.2 (not_lt.2 hpi_le)
    · rfl
  have h0_T : (0 : EuclideanSpace ℝ (Fin 1)) ∈ feasibleYSet g X Y :=
    mem_feasibleYSet_iff.2 ⟨mem_intSubset_iff.2 ⟨rfl, isIntegralVec_iff.2 fun _ ↦ ⟨0, by simp⟩⟩,
      ⟨0, mem_nlpFeasibleSet_iff.2 ⟨by simp [X], fun _ ↦ by simp [g]⟩⟩⟩
  have hq_opt : IsFeasMILPOptimal f g X Y xT alpha beta xi eta rho q := by
    rw [isFeasMILPOptimal_iff, mem_feasMILPSet_iff]
    refine ⟨⟨by simp [q, X, xBar], h0_T, fun _ _ ↦ by simp [q, f, xT, alpha, beta],
        fun _ _ _ ↦ by simp [q, g, xT, xi, eta]⟩, fun r hr ↦ ?_⟩
    exact by simpa [q, f, xT, alpha, beta] using (mem_feasMILPSet_iff.1 hr).2.2.1 0 h0_T
  have hq_not_minlp : q.1 ∉ minlpFeasibleSet g X Y := by
    intro hmem
    have hg0 := (mem_minlpFeasibleSet_iff.1 hmem).2.2 0
    simp [q, g, xBar] at hg0; norm_num at hg0
  exact ⟨f, g, X, Y, xT, alpha, beta, xi, eta, rho, q,
    hstand, hsl, hYfin, hxT_opt, hKKT, hrho, hq_opt, hq_not_minlp⟩

end Papers.arxiv_2602_04122
