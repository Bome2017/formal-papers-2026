module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Immanuel Bomze, Chiara Faccio, Francesco
   Rinaldi, Giovanni Spisso, "The Maximum Clique Problem under Adversarial Uncertainty: a
   min-max approach", arXiv:2601.05644, https://arxiv.org/abs/2601.05644. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Basic.Real.Basic

/-!
# Core Carriers, Regularized Adjacency Matrices, Feasible Domain, and Objectives

Foundational definitions and structural lemmas for Immanuel Bomze, Chiara Faccio, Francesco
Rinaldi, and Giovanni Spisso, *"The Maximum Clique Problem under Adversarial Uncertainty: a min-max
approach"* (`arXiv:2601.05644`, `v1`).

## Main declarations

- Joint continuous space and regularized graph matrices:
  `Papers.arxiv_2601_05644.StateVec`, `Papers.arxiv_2601_05644.regAdj`,
  `Papers.arxiv_2601_05644.denseRegAdj`, `Papers.arxiv_2601_05644.regUniverse`,
  `Papers.arxiv_2601_05644.quadForm`.
- Feasible regions, penalty objectives, and active matrix sets:
  `Papers.arxiv_2601_05644.feasibleDomain`, `Papers.arxiv_2601_05644.diam_sq_le_card_add_two`,
  `Papers.arxiv_2601_05644.exists_dist_sq_gt_card_add_one`,
  `Papers.arxiv_2601_05644.fU`, `Papers.arxiv_2601_05644.gU`,
  `Papers.arxiv_2601_05644.objF`, `Papers.arxiv_2601_05644.objG`,
  `Papers.arxiv_2601_05644.activeMatrices`.

## Source correspondence

Corresponds to `template.tex` Section 1 (`\label{sec:intro}`, equations `\eqref{adj}`,
`\eqref{msreg}`, `\eqref{grob}`) and
Section 2.1 (`\label{subsec:penalty}`, equations `\eqref{deffU}`, `\eqref{add_second_penalty}`,
`\eqref{original-v2}`), and Section 2.2 (`\eqref{actmat}`).

## Formalization Notes

- For `Fintype.card V ≥ 2` and `0 < ε ≤ 1 / Fintype.card V`, the squared diameter of
  `feasibleDomain V ε` strictly exceeds `Fintype.card V + 1` (Section 3 sets
  `D := diam(Δ^V_ε)^2 = n + 1`); `diam_sq_le_card_add_two` establishes the valid upper bound
  `n + 2`, and `exists_dist_sq_gt_card_add_one` witnesses the lower bound `> n + 1`.
-/

public section

open Filter Set Finset
open scoped BigOperators Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2601_05644

/-! ### 1. State Space, Regularized Adjacency Matrices, and Quadratic Forms -/

/-- Joint `(x, y)` product space `WithLp 2 (EuclideanSpace ℝ V × EuclideanSpace ℝ V)` with `L²` norm
and inner product `⟪z₁, z₂⟫ = ⟪z₁.fst, z₂.fst⟫ + ⟪z₁.snd, z₂.snd⟫`. -/
abbrev StateVec (V : Type*) := WithLp 2 (EuclideanSpace ℝ V × EuclideanSpace ℝ V)

section RegMatrices

variable {V : Type*}

/-- Regularized adjacency matrix `U = (1 / 2) • I + A_G` of a simple graph `G` on `V`. -/
noncomputable def regAdj (G : SimpleGraph V) : Matrix V V ℝ := by
  classical exact (1 / 2 : ℝ) • (1 : Matrix V V ℝ) + G.adjMatrix ℝ

/-- Definitional unfolding of `regAdj`. -/
theorem regAdj_def (G : SimpleGraph V) :
    regAdj G = by classical exact (1 / 2 : ℝ) • (1 : Matrix V V ℝ) + G.adjMatrix ℝ := by
  unfold regAdj; rfl

/-- Entrywise evaluation of `regAdj G`. -/
@[simp, grind =]
theorem regAdj_apply (G : SimpleGraph V) (i j : V) :
    regAdj G i j =
      by classical exact if i = j then (1 / 2 : ℝ) else if G.Adj i j then 1 else 0 := by
  classical
  rw [regAdj_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, G.adjMatrix_apply,
    smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Symmetry of `regAdj G`. -/
theorem isSymm_regAdj (G : SimpleGraph V) : (regAdj G).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, regAdj_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    rw [G.adj_comm]

/-- `regAdj` is injective on `SimpleGraph V`. -/
theorem regAdj_injective : Function.Injective (regAdj (V := V)) := by
  intro G₁ G₂ h
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · have hij' := congr_fun (congr_fun h i) j
    simp only [regAdj_apply, hij, ↓reduceIte] at hij'
    by_cases h₁ : G₁.Adj i j <;> by_cases h₂ : G₂.Adj i j <;> simp_all

/-- Densest regularized adjacency matrix `Ē = E - (1 / 2) • I = regAdj ⊤` on `V`. -/
noncomputable def denseRegAdj (V : Type*) : Matrix V V ℝ :=
  regAdj (⊤ : SimpleGraph V)

/-- Definitional unfolding of `denseRegAdj`. -/
theorem denseRegAdj_def : denseRegAdj V = regAdj (⊤ : SimpleGraph V) := by
  unfold denseRegAdj; rfl

/-- Entrywise evaluation of `denseRegAdj V`. -/
@[simp, grind =]
theorem denseRegAdj_apply (i j : V) :
    denseRegAdj V i j = by classical exact if i = j then (1 / 2 : ℝ) else 1 := by
  classical
  rw [denseRegAdj_def, regAdj_apply]
  by_cases hij : i = j <;> simp [hij]

/-- Entrywise formula for `denseRegAdj V - regAdj G` as the non-edge indicator of `G`. -/
@[grind =]
theorem denseRegAdj_sub_regAdj_apply (G : SimpleGraph V) (i j : V) :
    (denseRegAdj V - regAdj G) i j =
      by classical exact if i ≠ j ∧ ¬ G.Adj i j then 1 else 0 := by
  classical
  rw [Matrix.sub_apply, denseRegAdj_apply, regAdj_apply]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hadj : G.Adj i j <;> simp [hij, hadj]

/-- The universe `Ū = { (1 / 2) • I + A_G | G : SimpleGraph V }` of regularized adjacency
matrices on `V`. -/
noncomputable def regUniverse (V : Type*) : Set (Matrix V V ℝ) :=
  Set.range (regAdj (V := V))

/-- Definitional unfolding of `regUniverse`. -/
theorem regUniverse_def : regUniverse V = Set.range (regAdj (V := V)) := by
  unfold regUniverse; rfl

/-- Membership characterization for `regUniverse V`. -/
@[simp, grind =]
theorem mem_regUniverse_iff {U : Matrix V V ℝ} :
    U ∈ regUniverse V ↔ ∃ G : SimpleGraph V, regAdj G = U := by
  rw [regUniverse_def, Set.mem_range]

end RegMatrices

section QuadForms

variable {V : Type*} [Fintype V]

/-- Real quadratic form `xᵀ M x` on `EuclideanSpace ℝ V`. -/
noncomputable def quadForm (M : Matrix V V ℝ) (x : EuclideanSpace ℝ V) : ℝ :=
  dotProduct (WithLp.ofLp x) (M *ᵥ WithLp.ofLp x)

/-- Definitional unfolding of `quadForm`. -/
theorem quadForm_def (M : Matrix V V ℝ) (x : EuclideanSpace ℝ V) :
    quadForm M x = dotProduct (WithLp.ofLp x) (M *ᵥ WithLp.ofLp x) := by
  unfold quadForm; rfl

/-- Expanded sum formula `∑ i, ∑ j, M i j * x i * x j` for `quadForm M x`. -/
theorem quadForm_eq_sum (M : Matrix V V ℝ) (x : EuclideanSpace ℝ V) :
    quadForm M x = ∑ i, ∑ j, M i j * x i * x j := by
  simp only [quadForm_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Quadratic form of a matrix difference. -/
@[simp]
theorem quadForm_sub (M₁ M₂ : Matrix V V ℝ) (x : EuclideanSpace ℝ V) :
    quadForm (M₁ - M₂) x = quadForm M₁ x - quadForm M₂ x := by
  simp only [quadForm_def, Matrix.sub_mulVec, dotProduct_sub]

/-- Quadratic form of `denseRegAdj V` equals `(∑ i, x i) ^ 2 - (1 / 2) * ‖x‖ ^ 2`. -/
theorem quadForm_denseRegAdj (x : EuclideanSpace ℝ V) :
    quadForm (denseRegAdj V) x = (∑ i, x i) ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  classical
  rw [quadForm_eq_sum]
  have h1 : ∀ i j : V, denseRegAdj V i j * x i * x j =
      x i * x j - (if i = j then (1 / 2 : ℝ) * x i ^ 2 else 0) := fun i j ↦ by
    rw [denseRegAdj_apply]
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]
  simp only [h1, Finset.sum_sub_distrib]
  have hdiag : (∑ i : V, ∑ j : V, if i = j then (1 / 2 : ℝ) * x.ofLp i ^ 2 else 0) =
      (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hprod : (∑ i : V, ∑ j : V, x.ofLp i * x.ofLp j) = (∑ i : V, x.ofLp i) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  rw [hdiag, hprod]

/-- On `Optimization.stdSimplex V`, `quadForm (denseRegAdj V) x = 1 - (1 / 2) * ‖x‖ ^ 2`. -/
theorem quadForm_denseRegAdj_of_mem_stdSimplex {x : EuclideanSpace ℝ V}
    (hx : x ∈ Optimization.stdSimplex V) :
    quadForm (denseRegAdj V) x = 1 - (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  rw [quadForm_denseRegAdj, (Optimization.mem_stdSimplex_iff.1 hx).2, one_pow]

/-- Nonnegativity of `quadForm (denseRegAdj V - regAdj G) x` when `∀ i, 0 ≤ x i`. -/
theorem quadForm_denseRegAdj_sub_regAdj_nonneg (G : SimpleGraph V) {x : EuclideanSpace ℝ V}
    (hx : ∀ i, 0 ≤ x i) : 0 ≤ quadForm (denseRegAdj V - regAdj G) x := by
  classical
  rw [quadForm_eq_sum]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  rw [denseRegAdj_sub_regAdj_apply]
  split_ifs
  · exact mul_nonneg (mul_nonneg zero_le_one (hx i)) (hx j)
  · simp

/-- Lower bound `2 * x h * x k ≤ quadForm (denseRegAdj V - regAdj G) x` for any non-edge `(h, k)`
when `∀ i, 0 ≤ x i`. -/
theorem two_mul_le_quadForm_denseRegAdj_sub_regAdj {G : SimpleGraph V} {x : EuclideanSpace ℝ V}
    (hx : ∀ i, 0 ≤ x i) {h k : V} (hne : h ≠ k) (hnadj : ¬ G.Adj h k) :
    2 * x h * x k ≤ quadForm (denseRegAdj V - regAdj G) x := by
  classical
  rw [quadForm_eq_sum]
  let f : V → V → ℝ := fun i j ↦ (denseRegAdj V - regAdj G) i j * x i * x j
  have hf_nn : ∀ i j, 0 ≤ f i j := fun i j ↦ by
    simp only [f, denseRegAdj_sub_regAdj_apply]
    split_ifs
    · exact mul_nonneg (mul_nonneg zero_le_one (hx i)) (hx j)
    · simp
  have hnadj' : ¬ G.Adj k h := fun hadj ↦ hnadj hadj.symm
  have hterm : 2 * x h * x k = f h k + f k h := by
    simp only [f, denseRegAdj_sub_regAdj_apply, hne, hne.symm, hnadj, hnadj',
      ne_eq, not_false_eq_true, and_self, ↓reduceIte, one_mul]
    ring
  have hinj : ({(h, k), (k, h)} : Finset (V × V)) ⊆ Finset.univ := Finset.subset_univ _
  have hpair : ({(h, k), (k, h)} : Finset (V × V)).sum (fun p ↦ f p.1 p.2) ≤
      ∑ p : V × V, f p.1 p.2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hinj fun p _ _ ↦ hf_nn p.1 p.2
  have hne_pair : (h, k) ≠ (k, h) := fun heq ↦ hne (Prod.mk.inj heq).1
  rw [Finset.sum_pair hne_pair, ← hterm] at hpair
  simpa only [Fintype.sum_prod_type] using hpair

/-- Equivalence between vanishing of `quadForm (denseRegAdj V - regAdj G) x` (for `x ≥ 0`) and
the support `{i | x i ≠ 0}` being a clique in `G`. -/
theorem quadForm_denseRegAdj_sub_regAdj_eq_zero_iff (G : SimpleGraph V) {x : EuclideanSpace ℝ V}
    (hx : ∀ i, 0 ≤ x i) :
    quadForm (denseRegAdj V - regAdj G) x = 0 ↔ G.IsClique {i | x i ≠ 0} := by
  classical
  constructor
  · intro h0 u hu v hv huv
    by_contra hnadj
    have hpos : 0 < 2 * x u * x v := by
      have hu' : 0 < x u := lt_of_le_of_ne (hx u) (Ne.symm hu)
      have hv' : 0 < x v := lt_of_le_of_ne (hx v) (Ne.symm hv)
      positivity
    have hle := two_mul_le_quadForm_denseRegAdj_sub_regAdj hx huv hnadj
    linarith
  · intro hcl
    rw [quadForm_eq_sum]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [denseRegAdj_sub_regAdj_apply]
    split_ifs with h
    · by_cases hi : x i = 0
      · simp [hi]
      · by_cases hj : x j = 0
        · simp [hj]
        · exact absurd (hcl hi hj h.1) h.2
    · simp

/-- Continuity of `x ↦ quadForm M x`. -/
theorem continuous_quadForm (M : Matrix V V ℝ) : Continuous (quadForm M) := by
  have hfun : quadForm M = fun x : EuclideanSpace ℝ V ↦ ∑ i, ∑ j, M i j * x i * x j := by
    ext x; exact quadForm_eq_sum M x
  rw [hfun]
  exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
    (continuous_const.mul (PiLp.continuous_apply 2 _ i)).mul (PiLp.continuous_apply 2 _ j)

end QuadForms

/-! ### 2. Feasible Sets, Penalty Objectives, and Active Matrices -/

section Objectives

/-- Relaxed continuous feasible domain `Δ^V_ε`: `(x, y)` with `x ∈ stdSimplex V`,
`ε * y i ≤ x i ≤ y i`, and `0 ≤ y i ≤ 1`. -/
def feasibleDomain (V : Type*) [Fintype V] (ε : ℝ) : Set (StateVec V) :=
  {z | z.fst ∈ Optimization.stdSimplex V ∧
    (∀ i, ε * z.snd i ≤ z.fst i ∧ z.fst i ≤ z.snd i) ∧ (∀ i, 0 ≤ z.snd i ∧ z.snd i ≤ 1)}

variable {V : Type*} [Fintype V]

/-- Definitional unfolding of `feasibleDomain`. -/
theorem feasibleDomain_def (ε : ℝ) :
    feasibleDomain V ε = {z : StateVec V | z.fst ∈ Optimization.stdSimplex V ∧
      (∀ i, ε * z.snd i ≤ z.fst i ∧ z.fst i ≤ z.snd i) ∧ (∀ i, 0 ≤ z.snd i ∧ z.snd i ≤ 1)} := by
  unfold feasibleDomain; rfl

/-- Membership characterization for `feasibleDomain V ε`. -/
@[simp, grind =]
theorem mem_feasibleDomain_iff {ε : ℝ} {z : StateVec V} :
    z ∈ feasibleDomain V ε ↔ z.fst ∈ Optimization.stdSimplex V ∧
      (∀ i, ε * z.snd i ≤ z.fst i ∧ z.fst i ≤ z.snd i) ∧ (∀ i, 0 ≤ z.snd i ∧ z.snd i ≤ 1) := by
  rw [feasibleDomain_def, Set.mem_ofPred_eq]

/-- Convexity of `feasibleDomain V ε`. -/
theorem convex_feasibleDomain (ε : ℝ) : Convex ℝ (feasibleDomain V ε) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_feasibleDomain_iff] at hz₁ hz₂ ⊢
  refine ⟨Optimization.convex_stdSimplex hz₁.1 hz₂.1 ha hb hab, fun i ↦ ⟨?_, ?_⟩, fun i ↦ ⟨?_, ?_⟩⟩
  · have h1 := mul_le_mul_of_nonneg_left (hz₁.2.1 i).1 ha
    have h2 := mul_le_mul_of_nonneg_left (hz₂.2.1 i).1 hb
    change ε * (a * z₁.snd i + b * z₂.snd i) ≤ a * z₁.fst i + b * z₂.fst i
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (hz₁.2.1 i).2 ha
    have h2 := mul_le_mul_of_nonneg_left (hz₂.2.1 i).2 hb
    change a * z₁.fst i + b * z₂.fst i ≤ a * z₁.snd i + b * z₂.snd i
    linarith
  · change 0 ≤ a * z₁.snd i + b * z₂.snd i
    exact add_nonneg (mul_nonneg ha (hz₁.2.2 i).1) (mul_nonneg hb (hz₂.2.2 i).1)
  · have h1 := mul_le_mul_of_nonneg_left (hz₁.2.2 i).2 ha
    have h2 := mul_le_mul_of_nonneg_left (hz₂.2.2 i).2 hb
    change a * z₁.snd i + b * z₂.snd i ≤ 1
    linarith

/-- Closedness of `feasibleDomain V ε`. -/
theorem isClosed_feasibleDomain (ε : ℝ) : IsClosed (feasibleDomain V ε) := by
  have heq : feasibleDomain V ε =
      ((fun z : StateVec V ↦ z.fst) ⁻¹' Optimization.stdSimplex V) ∩
      (⋂ i, {z : StateVec V | ε * z.snd i ≤ z.fst i}) ∩
      (⋂ i, {z : StateVec V | z.fst i ≤ z.snd i}) ∩
      (⋂ i, {z : StateVec V | 0 ≤ z.snd i}) ∩
      (⋂ i, {z : StateVec V | z.snd i ≤ 1}) := by
    ext z
    simp only [mem_feasibleDomain_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
      Set.mem_ofPred_eq]
    constructor
    · intro ⟨h1, h2, h3⟩
      exact ⟨⟨⟨⟨h1, fun i ↦ (h2 i).1⟩, fun i ↦ (h2 i).2⟩, fun i ↦ (h3 i).1⟩, fun i ↦ (h3 i).2⟩
    · intro ⟨⟨⟨⟨h1, h2a⟩, h2b⟩, h3a⟩, h3b⟩
      exact ⟨h1, fun i ↦ ⟨h2a i, h2b i⟩, fun i ↦ ⟨h3a i, h3b i⟩⟩
  rw [heq]
  have hf : Continuous (fun z : StateVec V ↦ z.fst) := WithLp.continuous_fst 2 _ _
  have hs : Continuous (fun z : StateVec V ↦ z.snd) := WithLp.continuous_snd 2 _ _
  have hfc (i : V) : Continuous (fun z : StateVec V ↦ z.fst i) :=
    (PiLp.continuous_apply 2 _ i).comp hf
  have hsc (i : V) : Continuous (fun z : StateVec V ↦ z.snd i) :=
    (PiLp.continuous_apply 2 _ i).comp hs
  exact ((((Optimization.isClosed_stdSimplex.preimage hf).inter
    (isClosed_iInter fun i ↦ isClosed_le (continuous_const.mul (hsc i)) (hfc i))).inter
    (isClosed_iInter fun i ↦ isClosed_le (hfc i) (hsc i))).inter
    (isClosed_iInter fun i ↦ isClosed_le continuous_const (hsc i))).inter
    (isClosed_iInter fun i ↦ isClosed_le (hsc i) continuous_const)

/-- Compactness of `feasibleDomain V ε`. -/
theorem isCompact_feasibleDomain (ε : ℝ) : IsCompact (feasibleDomain V ε) := by
  have hsub : feasibleDomain V ε ⊆
      Metric.closedBall (0 : StateVec V) (Real.sqrt (1 + (Fintype.card V : ℝ))) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z‖ ^ 2 ≤ 1 + (Fintype.card V : ℝ) := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      have hx1 : ‖z.fst‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hx := Optimization.mem_stdSimplex_iff.1 hz.1
        calc ∑ i, ‖z.fst i‖ ^ 2
            = ∑ i, z.fst i * z.fst i := Finset.sum_congr rfl fun i _ ↦ by
                rw [Real.norm_eq_abs, sq_abs, sq]
          _ ≤ ∑ i, z.fst i * 1 := Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left (by
                  calc z.fst i ≤ ∑ j, z.fst j :=
                        Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)
                    _ = 1 := hx.2) (hx.1 i)
          _ = 1 := by simp [hx.2]
      have hy1 : ‖z.snd‖ ^ 2 ≤ (Fintype.card V : ℝ) := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i, ‖z.snd i‖ ^ 2
            ≤ ∑ _i : V, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
                rw [Real.norm_eq_abs, sq_abs]
                have hyi := hz.2.2 i
                nlinarith
          _ = (Fintype.card V : ℝ) := by simp
      linarith
    exact Real.le_sqrt_of_sq_le hsq
  exact (isCompact_closedBall _ _).of_isClosed_subset (isClosed_feasibleDomain ε) hsub

/-- Nonemptiness of `feasibleDomain V ε` when `[Nonempty V]` and `ε ≤ 1`. -/
theorem feasibleDomain_nonempty [Nonempty V] {ε : ℝ} (hε : ε ≤ 1) :
    (feasibleDomain V ε).Nonempty := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ if i = v₀ then (1 : ℝ) else 0),
    WithLp.toLp 2 (fun i ↦ if i = v₀ then (1 : ℝ) else 0)), ?_⟩
  rw [mem_feasibleDomain_iff]
  refine ⟨⟨fun i ↦ ?_, by simp⟩, fun i ↦ ?_, fun i ↦ ?_⟩
  · change 0 ≤ if i = v₀ then (1 : ℝ) else 0
    split_ifs <;> norm_num
  · change ε * (if i = v₀ then (1 : ℝ) else 0) ≤ (if i = v₀ then (1 : ℝ) else 0) ∧
      (if i = v₀ then (1 : ℝ) else 0) ≤ (if i = v₀ then (1 : ℝ) else 0)
    by_cases hi : i = v₀ <;> simp [hi, hε]
  · change 0 ≤ (if i = v₀ then (1 : ℝ) else 0) ∧ (if i = v₀ then (1 : ℝ) else 0) ≤ 1
    by_cases hi : i = v₀ <;> simp [hi]

/-- Valid squared-diameter upper bound `‖z₁ - z₂‖ ^ 2 ≤ Fintype.card V + 2` on
`feasibleDomain V ε`. -/
theorem diam_sq_le_card_add_two {ε : ℝ} {z₁ z₂ : StateVec V}
    (hz₁ : z₁ ∈ feasibleDomain V ε) (hz₂ : z₂ ∈ feasibleDomain V ε) :
    ‖z₁ - z₂‖ ^ 2 ≤ (Fintype.card V : ℝ) + 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  have hx : ‖(z₁ - z₂).fst‖ ^ 2 ≤ 2 := by
    rw [WithLp.sub_fst]
    have h1 := Optimization.mem_stdSimplex_iff.1 hz₁.1
    have h2 := Optimization.mem_stdSimplex_iff.1 hz₂.1
    have hle1 : ‖z₁.fst‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i, ‖z₁.fst i‖ ^ 2 = ∑ i, z₁.fst i * z₁.fst i := Finset.sum_congr rfl fun i _ ↦ by
              rw [Real.norm_eq_abs, sq_abs, sq]
        _ ≤ ∑ i, z₁.fst i * 1 := Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left ((Finset.single_le_sum (fun j _ ↦ h1.1 j)
                (Finset.mem_univ i)).trans_eq h1.2) (h1.1 i)
        _ = 1 := by simp [h1.2]
    have hle2 : ‖z₂.fst‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i, ‖z₂.fst i‖ ^ 2 = ∑ i, z₂.fst i * z₂.fst i := Finset.sum_congr rfl fun i _ ↦ by
              rw [Real.norm_eq_abs, sq_abs, sq]
        _ ≤ ∑ i, z₂.fst i * 1 := Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left ((Finset.single_le_sum (fun j _ ↦ h2.1 j)
                (Finset.mem_univ i)).trans_eq h2.2) (h2.1 i)
        _ = 1 := by simp [h2.2]
    have hinn : 0 ≤ ⟪z₁.fst, z₂.fst⟫ := by
      rw [PiLp.inner_apply]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (h2.1 i) (h1.1 i)
    rw [norm_sub_sq_real]
    linarith
  have hy : ‖(z₁ - z₂).snd‖ ^ 2 ≤ (Fintype.card V : ℝ) := by
    rw [WithLp.sub_snd, EuclideanSpace.norm_sq_eq]
    calc ∑ i, ‖(z₁.snd - z₂.snd) i‖ ^ 2
        ≤ ∑ _i : V, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
            have hy1 := hz₁.2.2 i
            have hy2 := hz₂.2.2 i
            nlinarith
      _ = (Fintype.card V : ℝ) := by simp
  linarith

/-- Witness showing that `diam(feasibleDomain V ε)^2 > Fintype.card V + 1` whenever
`2 ≤ Fintype.card V` and `0 < ε ≤ 1 / Fintype.card V` (Section 3 states `D = n + 1`). -/
theorem exists_dist_sq_gt_card_add_one (hn : 2 ≤ Fintype.card V) {ε : ℝ} (_hεpos : 0 < ε)
    (hεle : ε ≤ 1 / (Fintype.card V : ℝ)) :
    ∃ z₁ ∈ feasibleDomain V ε, ∃ z₂ ∈ feasibleDomain V ε,
      (Fintype.card V : ℝ) + 1 < ‖z₁ - z₂‖ ^ 2 := by
  classical
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.1 (by omega : 0 < Fintype.card V)
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_ge2 : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
  have hnm1_pos : (0 : ℝ) < n - 1 := by linarith
  have hnm1_le : 1 / (Fintype.card V : ℝ) ≤ 1 / (n - 1) :=
    div_le_div_of_nonneg_left zero_le_one hnm1_pos (by linarith)
  have hε_nm1 : ε ≤ 1 / (n - 1) := hεle.trans hnm1_le
  let z₁ : StateVec V := WithLp.toLp 2
    (WithLp.toLp 2 fun i ↦ if i = v₀ then 0 else 1 / (n - 1),
     WithLp.toLp 2 fun i ↦ if i = v₀ then 0 else 1)
  let z₂ : StateVec V := WithLp.toLp 2
    (WithLp.toLp 2 fun i ↦ if i = v₀ then 1 else 0,
     WithLp.toLp 2 fun i ↦ if i = v₀ then 1 else 0)
  have hz₁ : z₁ ∈ feasibleDomain V ε := by
    rw [mem_feasibleDomain_iff]
    have hsum1 : ∑ i : V, (if i = v₀ then (0 : ℝ) else 1 / (n - 1)) = 1 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v₀)]
      have hrest : ∑ i ∈ Finset.univ.erase v₀, (if i = v₀ then (0 : ℝ) else 1 / (n - 1)) =
          ∑ _i ∈ Finset.univ.erase v₀, (1 / (n - 1) : ℝ) :=
        Finset.sum_congr rfl fun i hi ↦ ite_eq_right fun h ↦ absurd h (Finset.mem_erase.1 hi).1
      rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]
      have hcard_eq : ((Fintype.card V - 1 : ℕ) : ℝ) = n - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
      rw [nsmul_eq_mul, hcard_eq, mul_one_div_cancel hnm1_pos.ne']
      simp
    have hle1 : 1 / (n - 1) ≤ 1 := (div_le_one hnm1_pos).2 (by linarith)
    refine ⟨⟨fun i ↦ ?_, hsum1⟩, fun i ↦ ?_, fun i ↦ ?_⟩
    · change 0 ≤ if i = v₀ then (0 : ℝ) else 1 / (n - 1)
      split_ifs <;> positivity
    · change ε * (if i = v₀ then (0 : ℝ) else 1) ≤ (if i = v₀ then 0 else 1 / (n - 1)) ∧
        (if i = v₀ then (0 : ℝ) else 1 / (n - 1)) ≤ (if i = v₀ then 0 else 1)
      by_cases hi : i = v₀
      · simp [hi]
      · simp only [hi, ↓reduceIte, mul_one]
        exact ⟨hε_nm1, hle1⟩
    · change 0 ≤ (if i = v₀ then (0 : ℝ) else 1) ∧ (if i = v₀ then (0 : ℝ) else 1) ≤ 1
      by_cases hi : i = v₀ <;> simp [hi]
  have hz₂ : z₂ ∈ feasibleDomain V ε := by
    rw [mem_feasibleDomain_iff]
    have hε1 : ε ≤ 1 := hεle.trans ((div_le_one (by linarith)).2 (by linarith))
    refine ⟨⟨fun i ↦ ?_, by simp [z₂]⟩, fun i ↦ ?_, fun i ↦ ?_⟩
    · change 0 ≤ if i = v₀ then (1 : ℝ) else 0
      split_ifs <;> norm_num
    · change ε * (if i = v₀ then (1 : ℝ) else 0) ≤ (if i = v₀ then 1 else 0) ∧
        (if i = v₀ then (1 : ℝ) else 0) ≤ (if i = v₀ then 1 else 0)
      by_cases hi : i = v₀
      · simp only [hi, ↓reduceIte, mul_one]
        exact ⟨hε1, le_rfl⟩
      · simp [hi]
    · change 0 ≤ (if i = v₀ then (1 : ℝ) else 0) ∧ (if i = v₀ then (1 : ℝ) else 0) ≤ 1
      by_cases hi : i = v₀ <;> simp [hi]
  refine ⟨z₁, hz₁, z₂, hz₂, ?_⟩
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd]
  have hx_sq : ‖z₁.fst - z₂.fst‖ ^ 2 = 1 + 1 / (n - 1) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (i : V) : ‖(z₁.fst - z₂.fst) i‖ ^ 2 =
        if i = v₀ then (1 : ℝ) else (1 / (n - 1)) ^ 2 := by
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      by_cases hi : i = v₀ <;> simp [z₁, z₂, hi]
    simp_rw [hterm]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v₀)]
    have hrest : ∑ i ∈ Finset.univ.erase v₀, (if i = v₀ then (1 : ℝ) else (1 / (n - 1)) ^ 2) =
        ∑ _i ∈ Finset.univ.erase v₀, (1 / (n - 1) : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ ite_eq_right fun h ↦ absurd h (Finset.mem_erase.1 hi).1
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]
    have hcard_eq : ((Fintype.card V - 1 : ℕ) : ℝ) = n - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
    rw [nsmul_eq_mul, hcard_eq]
    simp only [↓reduceIte]
    field_simp [hnm1_pos.ne']
    ring
  have hy_sq : ‖z₁.snd - z₂.snd‖ ^ 2 = n := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (i : V) : ‖(z₁.snd - z₂.snd) i‖ ^ 2 = 1 := by
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      by_cases hi : i = v₀ <;> simp [z₁, z₂, hi]
    simp_rw [hterm]
    simp [n]
  rw [hx_sq, hy_sq]
  have hpos_inv : 0 < 1 / (n - 1) := one_div_pos.2 hnm1_pos
  linarith

/-- Component penalty-maximization function
`f_U(x, y) = xᵀ U x - β xᵀ (Ē - U) x + (1 / (2 γ)) ‖y‖²`. -/
noncomputable def fU (β γ : ℝ) (G : SimpleGraph V) (z : StateVec V) : ℝ :=
  quadForm (regAdj G) z.fst - β * quadForm (denseRegAdj V - regAdj G) z.fst +
    (1 / (2 * γ)) * ‖z.snd‖ ^ 2

/-- Definitional unfolding of `fU`. -/
theorem fU_def (β γ : ℝ) (G : SimpleGraph V) (z : StateVec V) :
    fU β γ G z = quadForm (regAdj G) z.fst - β * quadForm (denseRegAdj V - regAdj G) z.fst +
      (1 / (2 * γ)) * ‖z.snd‖ ^ 2 := by
  unfold fU; rfl

/-- Component penalty-minimization function `g_U(x, y) = - f_U(x, y)`. -/
noncomputable def gU (β γ : ℝ) (G : SimpleGraph V) (z : StateVec V) : ℝ :=
  - fU β γ G z

/-- Definitional unfolding of `gU`. -/
theorem gU_def (β γ : ℝ) (G : SimpleGraph V) (z : StateVec V) :
    gU β γ G z = - fU β γ G z := by
  unfold gU; rfl

/-- Rewritten formula `g_U(x, y) = (1 + β) xᵀ (Ē - U) x - xᵀ Ē x - (1 / (2 γ)) ‖y‖²`. -/
theorem gU_eq (β γ : ℝ) (G : SimpleGraph V) (z : StateVec V) :
    gU β γ G z = (1 + β) * quadForm (denseRegAdj V - regAdj G) z.fst -
      quadForm (denseRegAdj V) z.fst - (1 / (2 * γ)) * ‖z.snd‖ ^ 2 := by
  rw [gU_def, fU_def, quadForm_sub]
  ring

/-- Simplified formula for `g_U(x, y)` when `x ∈ Optimization.stdSimplex V`. -/
theorem gU_eq_of_mem_stdSimplex (β γ : ℝ) (G : SimpleGraph V) {z : StateVec V}
    (hx : z.fst ∈ Optimization.stdSimplex V) :
    gU β γ G z = (1 / 2 : ℝ) * ‖z.fst‖ ^ 2 - 1 +
      (1 + β) * quadForm (denseRegAdj V - regAdj G) z.fst - (1 / (2 * γ)) * ‖z.snd‖ ^ 2 := by
  rw [gU_eq, quadForm_denseRegAdj_of_mem_stdSimplex hx]
  ring

/-- Adversarial max-min objective `F(x, y) = min_{U ∈ 𝒰} f_U(x, y)`. -/
noncomputable def objF (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ : ℝ)
    (z : StateVec V) : ℝ :=
  𝒰.inf' h𝒰 (fun G ↦ fU β γ G z)

/-- Definitional unfolding of `objF`. -/
theorem objF_def (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ : ℝ) (z : StateVec V) :
    objF 𝒰 h𝒰 β γ z = 𝒰.inf' h𝒰 (fun G ↦ fU β γ G z) := by
  unfold objF; rfl

/-- Adversarial min-max objective `G(x, y) = max_{U ∈ 𝒰} g_U(x, y)`. -/
noncomputable def objG (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ : ℝ)
    (z : StateVec V) : ℝ :=
  𝒰.sup' h𝒰 (fun G ↦ gU β γ G z)

/-- Definitional unfolding of `objG`. -/
theorem objG_def (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ : ℝ) (z : StateVec V) :
    objG 𝒰 h𝒰 β γ z = 𝒰.sup' h𝒰 (fun G ↦ gU β γ G z) := by
  unfold objG; rfl

/-- Negation identity `objF 𝒰 h𝒰 β γ z = - objG 𝒰 h𝒰 β γ z`. -/
@[simp]
theorem objF_eq_neg_objG (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ : ℝ)
    (z : StateVec V) : objF 𝒰 h𝒰 β γ z = - objG 𝒰 h𝒰 β γ z := by
  rw [objF_def, objG_def]
  apply le_antisymm
  · rw [le_neg]
    refine Finset.sup'_le h𝒰 _ fun G hG ↦ ?_
    have hinf : 𝒰.inf' h𝒰 (fun H ↦ fU β γ H z) ≤ fU β γ G z :=
      Finset.inf'_le (fun H ↦ fU β γ H z) hG
    rw [gU_def]
    linarith
  · refine Finset.le_inf' h𝒰 _ fun G hG ↦ ?_
    have hle : gU β γ G z ≤ 𝒰.sup' h𝒰 (fun H ↦ gU β γ H z) :=
      Finset.le_sup' (fun H ↦ gU β γ H z) hG
    rw [gU_def] at hle
    linarith

/-- Component upper bound `g_U(x, y) ≤ objG 𝒰 h𝒰 β γ z` for `G ∈ 𝒰`. -/
theorem gU_le_objG {𝒰 : Finset (SimpleGraph V)} (h𝒰 : 𝒰.Nonempty) (β γ : ℝ) {G : SimpleGraph V}
    (hG : G ∈ 𝒰) (z : StateVec V) : gU β γ G z ≤ objG 𝒰 h𝒰 β γ z := by
  rw [objG_def]
  exact Finset.le_sup' (fun H ↦ gU β γ H z) hG

/-- Upper bound equivalence `objG 𝒰 h𝒰 β γ z ≤ c ↔ ∀ G ∈ 𝒰, gU β γ G z ≤ c`. -/
theorem objG_le_iff {𝒰 : Finset (SimpleGraph V)} (h𝒰 : 𝒰.Nonempty) (β γ : ℝ) {z : StateVec V}
    {c : ℝ} : objG 𝒰 h𝒰 β γ z ≤ c ↔ ∀ G ∈ 𝒰, gU β γ G z ≤ c := by
  rw [objG_def, Finset.sup'_le_iff]

/-- Attainment of `objG 𝒰 h𝒰 β γ z` by some `G ∈ 𝒰`. -/
theorem exists_mem_eq_objG {𝒰 : Finset (SimpleGraph V)} (h𝒰 : 𝒰.Nonempty) (β γ : ℝ)
    (z : StateVec V) : ∃ G ∈ 𝒰, gU β γ G z = objG 𝒰 h𝒰 β γ z := by
  rw [objG_def]
  obtain ⟨G, hG, hEq⟩ := Finset.exists_mem_eq_sup' h𝒰 (fun G ↦ gU β γ G z)
  exact ⟨G, hG, hEq.symm⟩

/-- Active matrix set `𝒰(x, y) = { G ∈ 𝒰 | g_U(x, y) = G(x, y) }`. -/
noncomputable def activeMatrices (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ : ℝ)
    (z : StateVec V) : Finset (SimpleGraph V) := by
  classical exact 𝒰.filter fun G ↦ gU β γ G z = objG 𝒰 h𝒰 β γ z

/-- Definitional unfolding of `activeMatrices`. -/
theorem activeMatrices_def (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ : ℝ)
    (z : StateVec V) :
    activeMatrices 𝒰 h𝒰 β γ z = by
      classical exact 𝒰.filter fun G ↦ gU β γ G z = objG 𝒰 h𝒰 β γ z := by
  unfold activeMatrices; rfl

/-- Membership characterization for `activeMatrices`. -/
@[simp, grind =]
theorem mem_activeMatrices_iff {𝒰 : Finset (SimpleGraph V)} {h𝒰 : 𝒰.Nonempty} {β γ : ℝ}
    {z : StateVec V} {G : SimpleGraph V} :
    G ∈ activeMatrices 𝒰 h𝒰 β γ z ↔ G ∈ 𝒰 ∧ gU β γ G z = objG 𝒰 h𝒰 β γ z := by
  classical rw [activeMatrices_def, Finset.mem_filter]

/-- `activeMatrices 𝒰 h𝒰 β γ z` is always a subset of `𝒰`. -/
theorem activeMatrices_subset (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ : ℝ)
    (z : StateVec V) : activeMatrices 𝒰 h𝒰 β γ z ⊆ 𝒰 := fun _ h ↦ (mem_activeMatrices_iff.1 h).1

/-- `activeMatrices 𝒰 h𝒰 β γ z` is always nonempty. -/
theorem activeMatrices_nonempty (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ : ℝ)
    (z : StateVec V) : (activeMatrices 𝒰 h𝒰 β γ z).Nonempty := by
  obtain ⟨G, hG, hEq⟩ := exists_mem_eq_objG h𝒰 β γ z
  exact ⟨G, mem_activeMatrices_iff.2 ⟨hG, hEq⟩⟩

/-- Continuity of `gU β γ G`. -/
theorem continuous_gU (β γ : ℝ) (G : SimpleGraph V) : Continuous (gU β γ G) := by
  have hfun : gU β γ G = fun z : StateVec V ↦
      (1 + β) * quadForm (denseRegAdj V - regAdj G) z.fst - quadForm (denseRegAdj V) z.fst -
        (1 / (2 * γ)) * ‖z.snd‖ ^ 2 := by
    ext z; exact gU_eq β γ G z
  rw [hfun]
  have hf : Continuous (fun z : StateVec V ↦ z.fst) := WithLp.continuous_fst 2 _ _
  have hs : Continuous (fun z : StateVec V ↦ z.snd) := WithLp.continuous_snd 2 _ _
  exact ((continuous_const.mul ((continuous_quadForm _).comp hf)).sub
    ((continuous_quadForm _).comp hf)).sub (continuous_const.mul ((hs.norm).pow 2))

private lemma continuous_sup' {α β : Type*} [TopologicalSpace α] (s : Finset β)
    (hs : s.Nonempty) (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x ↦ s.sup' hs (fun b ↦ f b x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert b s hbs ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf b (Finset.mem_singleton_self b)
    · have heq : (fun x ↦ (insert b s).sup' hs (fun c ↦ f c x)) =
          fun x ↦ max (f b x) (s.sup' hs' (fun c ↦ f c x)) := by
        ext x; exact Finset.sup'_insert hs' fun c ↦ f c x
      rw [heq]
      exact (hf b (Finset.mem_insert_self b s)).max
        (ih hs' fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

/-- Continuity of `objG 𝒰 h𝒰 β γ`. -/
theorem continuous_objG (𝒰 : Finset (SimpleGraph V)) (h𝒰 : 𝒰.Nonempty) (β γ : ℝ) :
    Continuous (objG 𝒰 h𝒰 β γ) := by
  have hfun : objG 𝒰 h𝒰 β γ = fun z ↦ 𝒰.sup' h𝒰 (fun G ↦ gU β γ G z) := by
    ext z; exact objG_def 𝒰 h𝒰 β γ z
  rw [hfun]
  exact continuous_sup' 𝒰 h𝒰 (fun G z ↦ gU β γ G z) fun G _ ↦ continuous_gU β γ G

end Objectives

end Papers.arxiv_2601_05644
