module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elodie Maignant, Tim Conrad, Christoph von
   Tycowicz, "VeloTree: Inferring single-cell trajectories from RNA velocity fields with
   varifold distances", arXiv:2604.02380 (v1), https://arxiv.org/abs/2604.02380. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GromovHyperbolicDomains.HyperbolicityConst
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Papers.arxiv_2604_02380.Varifold

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases

/-!
# Rooted Tree Embeddings, Geometric Assumptions, and Path Varifold Decompositions

This module formalizes embedded rooted trees in Euclidean space $\mathbb{R}^d$, the three
geometric regularity assumptions on consecutive and branching edges (Assumptions 1--3), the
decomposition of pairwise varifold dissimilarities $\Delta_{ij}$ along unique tree paths, the
four-case classification of edge pairs on a simple path, and concrete intended-domain witnesses
in $\mathbb{R}^2$.

## Main declarations

- `Papers.arxiv_2604_02380.EmbeddedRootedTree`: rooted tree $(T, r)$ embedded in
  `EuclideanSpace ℝ (Fin d)` via injective vertex positions and unit-speed regular edge curves
  whose non-adjacent images are disjoint.
- `EmbeddedRootedTree.SatisfiesAssumption1`, `EmbeddedRootedTree.SatisfiesAssumption2`,
  `EmbeddedRootedTree.SatisfiesAssumption3`.
- `EmbeddedRootedTree.undirectedEdgeCurve`, `EmbeddedRootedTree.dissimilarity`,
  `EmbeddedRootedTree.dissimilarity_eq_diag_add_offDiag`,
  `EmbeddedRootedTree.uniquePath_edge_pair_cases`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2604.02380v1`):
- Section 4.1 (`\subsection{Assumptions}`): rooted tree embedding
  $T = (V, E, r) \hookrightarrow \bR^d$, Assumption 1, Assumption 2,
  and Assumption 3.
- Section 4.2 (`\subsection{Results}`): path decomposition of $\Delta_{ij}$ along the shortest
  path $i = i_1, \dots, i_N = j$ in $T$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_02380

open Filter MeasureTheory Set SimpleGraph
open scoped NNReal Topology

section TreeEmbeddingDefs

/-- A rooted tree $T = (V, E, r)$ embedded into $\mathbb{R}^d$ via an injective vertex map
$i \mapsto x_i$ and unit-speed regular smooth edge curves $\gamma_{x_u, x_v}$ connecting each
parent $u$ to each child $v$, such that non-adjacent edges have disjoint compact images
(Section 4.1). -/
structure EmbeddedRootedTree (V : Type*) (d : ℕ) where
  /-- Underlying simple graph on vertex type $V$. -/
  T : SimpleGraph V
  /-- Tree property (connected and acyclic). -/
  hT : T.IsTree
  /-- Distinguished root vertex $r \in V$. -/
  r : V
  /-- Injective spatial embedding $i \in V \mapsto x_i \in \mathbb{R}^d$. -/
  vertexPos : V → EuclideanSpace ℝ (Fin d)
  /-- Injectivity of the vertex embedding. -/
  vertexInj : Function.Injective vertexPos
  /-- Regular smooth edge curve for each parent-child edge $(u, v)$. -/
  edgeCurve : ∀ {u v : V}, hT.IsChild r u v → RegularCurve (EuclideanSpace ℝ (Fin d))
  /-- Unit-speed arc-length parameterization on $[0, \ell(\gamma_{x_u, x_v})]$. -/
  edgeUnitSpeed : ∀ {u v : V} (h : hT.IsChild r u v), (edgeCurve h).IsUnitSpeed
  /-- Each parent-child edge starts at $x_u$. -/
  edgeStart : ∀ {u v : V} (h : hT.IsChild r u v), (edgeCurve h).startPt = vertexPos u
  /-- Each parent-child edge ends at $x_v$. -/
  edgeEnd : ∀ {u v : V} (h : hT.IsChild r u v), (edgeCurve h).endPt = vertexPos v
  /-- Non-adjacent edges have disjoint embedded images in $\mathbb{R}^d$. -/
  edgeDisjointOfNotAdj :
    ∀ {u₁ v₁ u₂ v₂ : V} (h₁ : hT.IsChild r u₁ v₁) (h₂ : hT.IsChild r u₂ v₂),
      u₁ ≠ u₂ → u₁ ≠ v₂ → v₁ ≠ u₂ → v₁ ≠ v₂ →
      Disjoint ((edgeCurve h₁) '' Icc 0 (edgeCurve h₁).b)
        ((edgeCurve h₂) '' Icc 0 (edgeCurve h₂).b)

namespace EmbeddedRootedTree

variable {V : Type*} {d : ℕ} (ETree : EmbeddedRootedTree V d)

/-- **Assumption 1**: along any two consecutive parent-child edges $i < j < k$,
the Euclidean distance $\|x - y\|$ between $x \in \gamma_{x_i, x_j}$ and $y \in \gamma_{x_j, x_k}$
is monotone in the arc length $\ell(\gamma_{x, y}) = (\ell_1 - s) + u$. -/
def SatisfiesAssumption1 : Prop :=
  ∀ {i j k : V} (h₁ : ETree.hT.IsChild ETree.r i j) (h₂ : ETree.hT.IsChild ETree.r j k),
    ∀ s ∈ Icc 0 (ETree.edgeCurve h₁).b, ∀ s' ∈ Icc 0 (ETree.edgeCurve h₁).b,
    ∀ u ∈ Icc 0 (ETree.edgeCurve h₂).b, ∀ u' ∈ Icc 0 (ETree.edgeCurve h₂).b,
      ((ETree.edgeCurve h₁).b - s) + u ≤ ((ETree.edgeCurve h₁).b - s') + u' →
        ‖ETree.edgeCurve h₁ s - ETree.edgeCurve h₂ u‖ ≤
          ‖ETree.edgeCurve h₁ s' - ETree.edgeCurve h₂ u'‖

/-- **Assumption 2**: for any two distinct child edges $i < j$ and $i < k$
($j \neq k$) branching from $i$, the unit tangent separation $\|\vec{t}(x) - \vec{t}(y)\|$ is
monotone in $\ell(\gamma_{x_i, x}) + \ell(\gamma_{x_i, y}) = s + u$. -/
def SatisfiesAssumption2 : Prop :=
  ∀ {i j k : V} (h₁ : ETree.hT.IsChild ETree.r i j) (h₂ : ETree.hT.IsChild ETree.r i k),
    j ≠ k →
    ∀ s ∈ Icc 0 (ETree.edgeCurve h₁).b, ∀ s' ∈ Icc 0 (ETree.edgeCurve h₁).b,
    ∀ u ∈ Icc 0 (ETree.edgeCurve h₂).b, ∀ u' ∈ Icc 0 (ETree.edgeCurve h₂).b,
      s + u ≤ s' + u' →
        ‖(ETree.edgeCurve h₁).unitTangent s - (ETree.edgeCurve h₂).unitTangent u‖ ≤
          ‖(ETree.edgeCurve h₁).unitTangent s' - (ETree.edgeCurve h₂).unitTangent u'‖

/-- **Assumption 3**: for any two distinct child edges $i < j$ and $i < k$
($j \neq k$) branching from $i$, there exist a neighborhood $U_i$ of $x_i$ and an exponent
$0 < a < 2$ such that $\|\vec{t}(x) - \vec{t}(x_i)\| \ge \ell(\gamma_{x_i, x})^a$ on both
branches within $U_i$. -/
def SatisfiesAssumption3 : Prop :=
  ∀ {i j k : V} (h₁ : ETree.hT.IsChild ETree.r i j) (h₂ : ETree.hT.IsChild ETree.r i k),
    j ≠ k →
    ∃ U ∈ 𝓝 (ETree.vertexPos i), ∃ a : ℝ, 0 < a ∧ a < 2 ∧
      (∀ s ∈ Icc 0 (ETree.edgeCurve h₁).b, ETree.edgeCurve h₁ s ∈ U →
        s ^ a ≤ ‖(ETree.edgeCurve h₁).unitTangent s - (ETree.edgeCurve h₁).unitTangent 0‖) ∧
      (∀ u ∈ Icc 0 (ETree.edgeCurve h₂).b, ETree.edgeCurve h₂ u ∈ U →
        u ^ a ≤ ‖(ETree.edgeCurve h₂).unitTangent u - (ETree.edgeCurve h₂).unitTangent 0‖)

lemma isChild_asymm {u v : V} (h₁ : ETree.hT.IsChild ETree.r u v)
    (h₂ : ETree.hT.IsChild ETree.r v u) : False := by
  have d1 := h₁.vertexLength_eq
  have d2 := h₂.vertexLength_eq
  omega

/-- Canonical parent-to-child curve associated to any undirected tree edge `T.Adj u v`. -/
noncomputable def undirectedEdgeCurve {u v : V} (hadj : ETree.T.Adj u v) :
    RegularCurve (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact if h : ETree.hT.IsChild ETree.r u v then ETree.edgeCurve h
    else ETree.edgeCurve ((ETree.hT.adj_iff_isChild_or_isChild.mp hadj).resolve_left h)

lemma undirectedEdgeCurve_of_isChild {u v : V} (h : ETree.hT.IsChild ETree.r u v) :
    ETree.undirectedEdgeCurve h.adj = ETree.edgeCurve h := by
  classical
  simp [undirectedEdgeCurve, h]

lemma undirectedEdgeCurve_of_isChild_symm {u v : V} (h : ETree.hT.IsChild ETree.r v u) :
    ETree.undirectedEdgeCurve h.adj.symm = ETree.edgeCurve h := by
  classical
  have hnot : ¬ ETree.hT.IsChild ETree.r u v := fun h' ↦ ETree.isChild_asymm h' h
  simp [undirectedEdgeCurve, hnot]

lemma undirectedEdgeCurve_congr {u v u' v' : V} (h : ETree.T.Adj u v) (h' : ETree.T.Adj u' v')
    (hu : u = u') (hv : v = v') :
    ETree.undirectedEdgeCurve h = ETree.undirectedEdgeCurve h' := by
  subst hu hv; rfl

lemma undirectedEdgeCurve_symm {u v : V} (hadj : ETree.T.Adj u v) :
    ETree.undirectedEdgeCurve hadj.symm = ETree.undirectedEdgeCurve hadj := by
  rcases ETree.hT.adj_iff_isChild_or_isChild.mp hadj with h | h
  · rw [ETree.undirectedEdgeCurve_of_isChild h, ETree.undirectedEdgeCurve_of_isChild_symm h]
  · rw [ETree.undirectedEdgeCurve_of_isChild_symm h, ETree.undirectedEdgeCurve_of_isChild h]

lemma undirectedEdgeCurve_unitSpeed {u v : V} (hadj : ETree.T.Adj u v) :
    (ETree.undirectedEdgeCurve hadj).IsUnitSpeed := by
  rcases ETree.hT.adj_iff_isChild_or_isChild.mp hadj with h | h
  · rw [ETree.undirectedEdgeCurve_of_isChild h]; exact ETree.edgeUnitSpeed h
  · rw [ETree.undirectedEdgeCurve_of_isChild_symm h]; exact ETree.edgeUnitSpeed h

/-- The $k$-th edge curve along the unique path from $i$ to $j$ in $T$. -/
noncomputable def pathEdgeCurve (i j : V) (k : Fin (ETree.hT.uniquePath i j).length) :
    RegularCurve (EuclideanSpace ℝ (Fin d)) :=
  ETree.undirectedEdgeCurve ((ETree.hT.uniquePath i j).adj_getVert_succ k.2)

/-- Orientation sign of the $k$-th edge along the unique path from $i$ to $j$:
$+1$ when ascending toward the root ($v_{k+1}$ is parent of $v_k$) and $-1$ when descending. -/
noncomputable def pathEdgeSign (i j : V) (k : Fin (ETree.hT.uniquePath i j).length) : ℝ := by
  classical
  exact if ETree.hT.IsChild ETree.r
      ((ETree.hT.uniquePath i j).getVert (k + 1))
      ((ETree.hT.uniquePath i j).getVert k) then 1 else -1

lemma pathEdgeSign_sq (i j : V) (k : Fin (ETree.hT.uniquePath i j).length) :
    ETree.pathEdgeSign i j k ^ 2 = 1 := by
  classical
  unfold pathEdgeSign
  split_ifs <;> norm_num

lemma abs_pathEdgeSign (i j : V) (k : Fin (ETree.hT.uniquePath i j).length) :
    |ETree.pathEdgeSign i j k| = 1 := by
  classical
  unfold pathEdgeSign
  split_ifs <;> norm_num

/-- Squared varifold dissimilarity $\Delta_{ij} = d_{W^\ast}(\gamma_i, \gamma_j)^2$ between
nodes $i$ and $j$, expressed via the unique path decomposition along $T$ (Section 4.2). -/
noncomputable def dissimilarity (σ_x σ_t : ℝ) (i j : V) : ℝ :=
  varifoldChainNormSq σ_x σ_t (ETree.pathEdgeSign i j) (ETree.pathEdgeCurve i j)

lemma dissimilarity_def (σ_x σ_t : ℝ) (i j : V) :
    ETree.dissimilarity σ_x σ_t i j =
      varifoldChainNormSq σ_x σ_t (ETree.pathEdgeSign i j) (ETree.pathEdgeCurve i j) := rfl

@[simp] lemma dissimilarity_self (σ_x σ_t : ℝ) (i : V) :
    ETree.dissimilarity σ_x σ_t i i = 0 := by
  rw [dissimilarity_def, varifoldChainNormSq_def]
  simp

/-- On an edge $(u, v) \in E$, $\Delta_{uv} = \|\mu_{\gamma_{e_{uv}}}\|_{W^\ast}^2$. -/
theorem dissimilarity_adj (σ_x σ_t : ℝ) {u v : V} (hadj : ETree.T.Adj u v) :
    ETree.dissimilarity σ_x σ_t u v =
      varifoldInner σ_x σ_t (ETree.undirectedEdgeCurve hadj) (ETree.undirectedEdgeCurve hadj) := by
  have hpath : ETree.hT.uniquePath u v = SimpleGraph.Adj.toWalk hadj :=
    (ETree.hT.uniquePath_eq_of_isPath
      (Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne]))).symm
  rw [dissimilarity_def, varifoldChainNormSq_def]
  have hlen : (ETree.hT.uniquePath u v).length = 1 := by simp [hpath]
  have hsum : ∀ f : Fin (ETree.hT.uniquePath u v).length → ℝ,
      (∑ k, f k) = f ⟨0, by omega⟩ := fun f ↦ by
    rw [← Equiv.sum_comp (finCongr hlen).symm]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    congr 1
  rw [hsum]
  have hsum2 : ∀ g : Fin (ETree.hT.uniquePath u v).length → ℝ,
      (∑ l, g l) = g ⟨0, by omega⟩ := hsum
  rw [hsum2]
  have hsq : ETree.pathEdgeSign u v ⟨0, by omega⟩ * ETree.pathEdgeSign u v ⟨0, by omega⟩ = 1 := by
    rw [← sq]; exact ETree.pathEdgeSign_sq u v ⟨0, by omega⟩
  rw [hsq, one_mul]
  have h0 : (ETree.hT.uniquePath u v).getVert 0 = u := Walk.getVert_zero _
  have h1 : (ETree.hT.uniquePath u v).getVert 1 = v := by
    rw [← hlen]; exact Walk.getVert_length _
  have hedge : ETree.pathEdgeCurve u v ⟨0, by omega⟩ = ETree.undirectedEdgeCurve hadj := by
    simp only [pathEdgeCurve]
    exact ETree.undirectedEdgeCurve_congr _ _ h0 h1
  rw [hedge]

lemma dissimilarity_nonneg_adj (σ_x σ_t : ℝ) {u v : V} (hadj : ETree.T.Adj u v) :
    0 ≤ ETree.dissimilarity σ_x σ_t u v := by
  rw [ETree.dissimilarity_adj σ_x σ_t hadj]
  exact varifoldInner_nonneg _ _ _ _

lemma dissimilarity_pos_adj {σ_x σ_t : ℝ} {u v : V} (hadj : ETree.T.Adj u v) :
    0 < ETree.dissimilarity σ_x σ_t u v := by
  rw [ETree.dissimilarity_adj σ_x σ_t hadj, varifoldInner_def]
  let e := ETree.undirectedEdgeCurve hadj
  have hcont_r : ∀ s : ℝ, ContinuousOn (fun w ↦
      varifoldKernel σ_x σ_t (e s) (e.unitTangent s) (e w) (e.unitTangent w) *
        e.speed w * e.speed s) (Icc e.a e.b) := fun s ↦ by
    have hk : ContinuousOn (fun w ↦
        varifoldKernel σ_x σ_t (e s) (e.unitTangent s) (e w) (e.unitTangent w)) (Icc e.a e.b) := by
      simp only [varifoldKernel_def]
      exact (Real.continuous_exp.comp_continuousOn
          (((continuousOn_const.sub e.continuousOn).norm.pow 2).neg.div_const _)).mul
        (Real.continuous_exp.comp_continuousOn
          (((continuousOn_const.sub e.continuousOn_unitTangent).norm.pow 2).neg.div_const _))
    exact (hk.mul e.continuousOn_speed).mul continuousOn_const
  have hcont_l : ∀ w : ℝ, ContinuousOn (fun s ↦
      varifoldKernel σ_x σ_t (e s) (e.unitTangent s) (e w) (e.unitTangent w) *
        e.speed w * e.speed s) (Icc e.a e.b) := fun w ↦ by
    have hk : ContinuousOn (fun s ↦
        varifoldKernel σ_x σ_t (e s) (e.unitTangent s) (e w) (e.unitTangent w)) (Icc e.a e.b) := by
      simp only [varifoldKernel_def]
      exact (Real.continuous_exp.comp_continuousOn
          (((e.continuousOn.sub continuousOn_const).norm.pow 2).neg.div_const _)).mul
        (Real.continuous_exp.comp_continuousOn
          (((e.continuousOn_unitTangent.sub continuousOn_const).norm.pow 2).neg.div_const _))
    exact (hk.mul continuousOn_const).mul e.continuousOn_speed
  refine intervalIntegral.integral_pos e.hab ?_ (fun s _ ↦ ?_) ⟨e.b, right_mem_Icc.mpr e.hab.le, ?_⟩
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn e.continuousOn_speed
    rw [continuousOn_iff_continuous_domRestrict]
    have hrew : (Icc e.a e.b).domRestrict (fun s ↦ ∫ w in e.a..e.b,
        varifoldKernel σ_x σ_t (e s) (e.unitTangent s) (e w) (e.unitTangent w) *
          e.speed w * e.speed s) =
        fun s : Icc e.a e.b ↦ ∫ w in Ioc e.a e.b,
          varifoldKernel σ_x σ_t (e s) (e.unitTangent s) (e w) (e.unitTangent w) *
            e.speed w * e.speed s := by
      ext s; exact intervalIntegral.integral_of_le e.hab.le
    rw [hrew]
    refine continuous_of_dominated (bound := fun _ ↦ max M 0 * max M 0) ?_ ?_
      (integrableOn_const (by simp)) ?_
    · intro s
      exact ((hcont_r s).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · intro s
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
      have hw' : w ∈ Icc e.a e.b := Ioc_subset_Icc_self hw
      have hk0 := (varifoldKernel_pos σ_x σ_t (e s) (e.unitTangent s) (e w) (e.unitTangent w)).le
      have hk1 := varifoldKernel_le_one σ_x σ_t (e s) (e.unitTangent s) (e w) (e.unitTangent w)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hk0 (e.speed_nonneg w)) (e.speed_nonneg s))]
      have h1 : e.speed s ≤ max M 0 := by
        have hb := hM s s.2; rw [Real.norm_of_nonneg (e.speed_nonneg _)] at hb
        exact hb.trans (le_max_left _ _)
      have h2 : e.speed w ≤ max M 0 := by
        have hb := hM w hw'; rw [Real.norm_of_nonneg (e.speed_nonneg _)] at hb
        exact hb.trans (le_max_left _ _)
      calc
        varifoldKernel σ_x σ_t (e s) (e.unitTangent s) (e w) (e.unitTangent w) *
            e.speed w * e.speed s
          ≤ 1 * e.speed w * e.speed s :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk1 (e.speed_nonneg w))
              (e.speed_nonneg s)
        _ = e.speed s * e.speed w := by ring
        _ ≤ max M 0 * max M 0 := mul_le_mul h1 h2 (e.speed_nonneg w) (le_max_right M 0)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
      exact (hcont_l w).domRestrict
  · refine intervalIntegral.integral_nonneg e.hab.le fun w _ ↦ ?_
    have hk := (varifoldKernel_pos σ_x σ_t (e s) (e.unitTangent s) (e w) (e.unitTangent w)).le
    exact mul_nonneg (mul_nonneg hk (e.speed_nonneg w)) (e.speed_nonneg s)
  · refine intervalIntegral.integral_pos e.hab (hcont_r e.b)
      (fun w _ ↦ ?_) ⟨e.b, right_mem_Icc.mpr e.hab.le, ?_⟩
    · have hk := (varifoldKernel_pos σ_x σ_t (e e.b) (e.unitTangent e.b)
        (e w) (e.unitTangent w)).le
      exact mul_nonneg (mul_nonneg hk (e.speed_nonneg w)) (e.speed_nonneg e.b)
    · have hk := varifoldKernel_pos σ_x σ_t (e e.b) (e.unitTangent e.b) (e e.b) (e.unitTangent e.b)
      have hsp := e.speed_pos (right_mem_Icc.mpr e.hab.le)
      exact mul_pos (mul_pos hk hsp) hsp

/-- Expansion of $\Delta_{ij}$ into the sum of edge dissimilarities along `hT.uniquePath i j`
plus twice the sum of signed off-diagonal edge varifold inner products (Section 4.2). -/
theorem dissimilarity_eq_diag_add_offDiag (σ_x σ_t : ℝ) (i j : V) :
    ETree.dissimilarity σ_x σ_t i j =
      (∑ k : Fin (ETree.hT.uniquePath i j).length,
        ETree.dissimilarity σ_x σ_t
          ((ETree.hT.uniquePath i j).getVert k)
          ((ETree.hT.uniquePath i j).getVert (k + 1))) +
      2 * ∑ k : Fin (ETree.hT.uniquePath i j).length,
        ∑ l ∈ Finset.univ.filter (fun l : Fin (ETree.hT.uniquePath i j).length ↦ k < l),
          ETree.pathEdgeSign i j k * ETree.pathEdgeSign i j l *
            varifoldInner σ_x σ_t (ETree.pathEdgeCurve i j k) (ETree.pathEdgeCurve i j l) := by
  rw [dissimilarity_def, varifoldChainNormSq_fin_eq]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ETree.pathEdgeSign_sq, one_mul,
    ETree.dissimilarity_adj σ_x σ_t ((ETree.hT.uniquePath i j).adj_getVert_succ k.2)]
  rfl

/-- Four-case classification of any pair of distinct edges $k < l$ along `hT.uniquePath i j`:
consecutive ascending (`Lemma 1`), consecutive descending (`Lemma 1`), branching at the
lowest common ancestor (`Lemma 2`), or non-adjacent with disjoint compact images. -/
theorem uniquePath_edge_pair_cases (i j : V) :
    let p := ETree.hT.uniquePath i j
    ∀ (k l : Fin p.length), k < l →
      ((l : ℕ) = k + 1 ∧
        ∃ (h₁ : ETree.hT.IsChild ETree.r (p.getVert (l + 1)) (p.getVert l))
          (h₂ : ETree.hT.IsChild ETree.r (p.getVert l) (p.getVert k)),
          ETree.pathEdgeCurve i j k = ETree.edgeCurve h₂ ∧
          ETree.pathEdgeCurve i j l = ETree.edgeCurve h₁) ∨
      ((l : ℕ) = k + 1 ∧
        ∃ (h₁ : ETree.hT.IsChild ETree.r (p.getVert k) (p.getVert l))
          (h₂ : ETree.hT.IsChild ETree.r (p.getVert l) (p.getVert (l + 1))),
          ETree.pathEdgeCurve i j k = ETree.edgeCurve h₁ ∧
          ETree.pathEdgeCurve i j l = ETree.edgeCurve h₂) ∨
      ((l : ℕ) = k + 1 ∧ p.getVert k ≠ p.getVert (l + 1) ∧
        ∃ (h₁ : ETree.hT.IsChild ETree.r (p.getVert l) (p.getVert k))
          (h₂ : ETree.hT.IsChild ETree.r (p.getVert l) (p.getVert (l + 1))),
          ETree.pathEdgeCurve i j k = ETree.edgeCurve h₁ ∧
          ETree.pathEdgeCurve i j l = ETree.edgeCurve h₂) ∨
      ((k : ℕ) + 2 ≤ l ∧
        Disjoint ((ETree.pathEdgeCurve i j k) '' Icc 0 (ETree.pathEdgeCurve i j k).b)
          ((ETree.pathEdgeCurve i j l) '' Icc 0 (ETree.pathEdgeCurve i j l).b)) := by
  intro p k l hkl
  have hp : p.IsPath := ETree.hT.uniquePath_isPath i j
  by_cases hadj_idx : (l : ℕ) = k + 1
  · have hadj1 : ETree.T.Adj (p.getVert k) (p.getVert l) := by
      have hk1 : p.getVert ((k : ℕ) + 1) = p.getVert l := by rw [hadj_idx]
      exact hk1 ▸ p.adj_getVert_succ k.2
    have hadj2 : ETree.T.Adj (p.getVert l) (p.getVert (l + 1)) := p.adj_getVert_succ l.2
    have hne_uw : p.getVert k ≠ p.getVert (l + 1) := by
      intro heq
      have hlt_le : (l : ℕ) + 1 ≤ p.length := l.2
      exact absurd (hp.getVert_injOn (by simp) (by simp) heq) (by omega)
    rcases (ETree.hT.adj_iff_isChild_or_isChild (o := ETree.r)).mp hadj1 with h1_down | h1_up
    · rcases (ETree.hT.adj_iff_isChild_or_isChild (o := ETree.r)).mp hadj2 with h2_down | h2_up
      · right; left
        refine ⟨hadj_idx, h1_down, h2_down, ?_, ?_⟩
        · dsimp only [pathEdgeCurve]
          rw [ETree.undirectedEdgeCurve_congr (p.adj_getVert_succ k.2) hadj1 rfl
            (by rw [hadj_idx]), ETree.undirectedEdgeCurve_of_isChild h1_down]
        · dsimp only [pathEdgeCurve]
          rw [ETree.undirectedEdgeCurve_of_isChild h2_down]
      · exfalso
        exact hne_uw (h1_down.unique_parent h2_up)
    · rcases (ETree.hT.adj_iff_isChild_or_isChild (o := ETree.r)).mp hadj2 with h2_down | h2_up
      · right; right; left
        refine ⟨hadj_idx, hne_uw, h1_up, h2_down, ?_, ?_⟩
        · dsimp only [pathEdgeCurve]
          rw [ETree.undirectedEdgeCurve_congr (p.adj_getVert_succ k.2) hadj1 rfl
            (by rw [hadj_idx]), ETree.undirectedEdgeCurve_of_isChild_symm h1_up]
        · dsimp only [pathEdgeCurve]
          rw [ETree.undirectedEdgeCurve_of_isChild h2_down]
      · left
        refine ⟨hadj_idx, h2_up, h1_up, ?_, ?_⟩
        · dsimp only [pathEdgeCurve]
          rw [ETree.undirectedEdgeCurve_congr (p.adj_getVert_succ k.2) hadj1 rfl
            (by rw [hadj_idx]), ETree.undirectedEdgeCurve_of_isChild_symm h1_up]
        · dsimp only [pathEdgeCurve]
          rw [ETree.undirectedEdgeCurve_of_isChild_symm h2_up]
  · right; right; right
    have hgap : (k : ℕ) + 2 ≤ l := by omega
    refine ⟨hgap, ?_⟩
    have hadj1 : ETree.T.Adj (p.getVert k) (p.getVert (k + 1)) := p.adj_getVert_succ k.2
    have hadj2 : ETree.T.Adj (p.getVert l) (p.getVert (l + 1)) := p.adj_getVert_succ l.2
    have hinj := hp.getVert_injOn
    have h0 : (k : ℕ) ≤ p.length := by omega
    have h1 : (k : ℕ) + 1 ≤ p.length := k.2
    have h2 : (l : ℕ) ≤ p.length := by omega
    have h3 : (l : ℕ) + 1 ≤ p.length := l.2
    have hne02 : p.getVert k ≠ p.getVert l := fun e ↦ absurd (hinj h0 h2 e) (by omega)
    have hne03 : p.getVert k ≠ p.getVert (l + 1) := fun e ↦ absurd (hinj h0 h3 e) (by omega)
    have hne12 : p.getVert (k + 1) ≠ p.getVert l := fun e ↦ absurd (hinj h1 h2 e) (by omega)
    have hne13 : p.getVert (k + 1) ≠ p.getVert (l + 1) := fun e ↦ absurd (hinj h1 h3 e) (by omega)
    dsimp only [pathEdgeCurve]
    rcases (ETree.hT.adj_iff_isChild_or_isChild (o := ETree.r)).mp hadj1 with c1 | c1 <;>
    rcases (ETree.hT.adj_iff_isChild_or_isChild (o := ETree.r)).mp hadj2 with c2 | c2
    · rw [ETree.undirectedEdgeCurve_of_isChild c1, ETree.undirectedEdgeCurve_of_isChild c2]
      exact ETree.edgeDisjointOfNotAdj c1 c2 hne02 hne03 hne12 hne13
    · rw [ETree.undirectedEdgeCurve_of_isChild c1, ETree.undirectedEdgeCurve_of_isChild_symm c2]
      exact ETree.edgeDisjointOfNotAdj c1 c2 hne03 hne02 hne13 hne12
    · rw [ETree.undirectedEdgeCurve_of_isChild_symm c1, ETree.undirectedEdgeCurve_of_isChild c2]
      exact ETree.edgeDisjointOfNotAdj c1 c2 hne12 hne13 hne02 hne03
    · rw [ETree.undirectedEdgeCurve_of_isChild_symm c1,
        ETree.undirectedEdgeCurve_of_isChild_symm c2]
      exact ETree.edgeDisjointOfNotAdj c1 c2 hne13 hne12 hne03 hne02

end EmbeddedRootedTree

end TreeEmbeddingDefs

end Papers.arxiv_2604_02380
