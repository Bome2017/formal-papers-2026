module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuofeng Huang, Chengjie Yu, "Weighted
   discrete tori and weighted trigonometric sums", arXiv:2604.23302v1,
   https://arxiv.org/abs/2604.23302. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Weighted Simple Graphs, Laplacians, Heat Kernels, and Trace Formulas

This module formalizes the general analysis on weighted simple graphs $(G, m, w)$ from Section 2
of Huang and Yu, *Weighted discrete tori and weighted trigonometric sums* (`arXiv:2604.23302v1`),
covering weighted graphs, inner products, graph Laplacians on locally finite graphs,
discrete-time heat kernels, the spectral representation and discrete trace formula on finite
weighted graphs, transition probabilities, Markov operators, and Chapman–Kolmogorov identities.

## Main declarations

- **Weighted graphs and symmetric weights**: `WeightedSimpleGraph`, `WeightedSimpleGraph.weight`,
  `WeightedSimpleGraph.weight_symm`, `WeightedSimpleGraph.weight_self`,
  `WeightedSimpleGraph.weight_nonneg`, `WeightedSimpleGraph.weight_pos_iff`,
  `WeightedSimpleGraph.weight_eq_zero_iff`.
- **Weighted inner products**: `weightedInner`, `weightedInnerFinsupp`,
  `weightedInner_conj_symm`, `weightedInnerFinsupp_eq_tsum`,
  `weightedInnerFinsupp_eq_weightedInner`.
- **Graph Laplacian and formal self-adjointness**: `laplacian`, `realLaplacian`,
  `laplacianFinsupp`, `laplacian_eq_tsum`, `realLaplacian_eq_tsum`, `laplacian_ofReal`,
  `laplacian_add`, `laplacian_sub`, `laplacian_smul`, `laplacian_const`,
  `weightedInner_laplacian_eq_symm`, `weightedInnerFinsupp_laplacian_eq_symm`.
- **Discrete-time heat kernel and spectral trace formula**: `deltaMass`, `heatKernel`,
  `heatKernel_unique`, `heatKernel_eq_sum_eigenfunctions`,
  `heatKernel_eq_sum_eigenfunctions_complex`, `discrete_trace_formula`,
  `discrete_trace_formula_complex`, `discrete_trace_formula_of_card_eq`.
- **Weighted degree, transition probabilities, and Markov operator**: `weightedDeg`,
  `weightedDeg_eq_tsum`, `IsNormalized`, `transitionProbOne`,
  `finite_support_transitionProbOne`, `transitionProb`, `finite_support_transitionProb`,
  `markovOp`, `markovOp_iterate_eq_tsum`, `markovOpComplex`, `markovOpComplex_iterate_eq_tsum`,
  `transitionProb_add`, `heatKernel_eq_transitionProb_div`, `heatKernel_add`, `heatKernel_symm`.

## Source correspondence

Corresponds to Section 2 of `weighted-discrete-tori-2026-0425.tex` (`arXiv:2604.23302v1`,
lines 211–363):
- Definition 2.1 and symmetric edge weight $w_{xy}$ (lines 214–227): `WeightedSimpleGraph`,
  `WeightedSimpleGraph.weight`.
- Weighted inner product $\langle f, g \rangle$ (lines 228–229): `weightedInner`,
  `weightedInnerFinsupp`.
- Graph Laplacian $\Delta$ and formal self-adjointness (lines 231–235): `laplacian`,
  `realLaplacian`, `weightedInner_laplacian_eq_symm`, `weightedInnerFinsupp_laplacian_eq_symm`.
- Discrete-time heat kernel $q_n(x, y)$ (lines 237–247): `deltaMass`, `heatKernel`,
  `heatKernel_unique`.
- Proposition 2.1 (`\label{eq-heat-kernel-spec}`, lines 250–284):
  `heatKernel_eq_sum_eigenfunctions`, `discrete_trace_formula`.
- Weighted degree, transition probabilities $p_n(x, y)$, and Markov operator $P$
  (`\label{eq-heat-kernel-re-1}`, lines 286–320): `weightedDeg`, `IsNormalized`,
  `transitionProbOne`, `transitionProb`, `markovOp`, `markovOp_iterate_eq_tsum`,
  `transitionProb_add`.
- Lemma 2.1 (`\label{lem-p-q}`, lines 323–363): `heatKernel_eq_transitionProb_div`,
  `heatKernel_add`, `heatKernel_symm`.

## Formalization Notes

- In `weighted-discrete-tori-2026-0425.tex` (`arXiv:2604.23302v1`), line 296 displays
  $\mathrm{Deg}(x) = \frac{1}{m_x} \sum_{y \in V} \frac{w_{xy}}{m_x}$ with an extraneous factor
  $1 / m_x$ inside the summand, whereas line 293 and all
  subsequent formulas in the paper use $\mathrm{Deg}(x) = \frac{1}{m_x} \sum_{y \in V} w_{xy}$. We
  formalize `weightedDeg` using the mathematically intended definition
  $\frac{1}{m_x} \sum_{y \in V} w_{xy}$.
-/

@[expose] public section

namespace Papers.arxiv_2604_23302

open scoped ComplexConjugate InnerProductSpace

/-! ### Weighted Graphs and Symmetric Edge Weights -/

/-- A weighted simple graph $(G, m, w)$ consists of a simple graph $G$ on vertex type $V$, a
strictly positive vertex measure $m : V \to (0, \infty)$, and a strictly positive edge weight
$w : E(G) \to (0, \infty)$. -/
@[ext]
structure WeightedSimpleGraph (V : Type*) where
  /-- The underlying simple graph. -/
  graph : SimpleGraph V
  /-- The strictly positive vertex measure on vertices. -/
  vertexMeasure : V → ℝ
  /-- Strict positivity of the vertex measure at every vertex. -/
  vertexMeasure_pos : ∀ x, 0 < vertexMeasure x
  /-- The strictly positive weight assigned to each undirected edge. -/
  edgeWeight : graph.edgeSet → ℝ
  /-- Strict positivity of the edge weight on every edge. -/
  edgeWeight_pos : ∀ e, 0 < edgeWeight e

namespace WeightedSimpleGraph

section Weight

variable {V : Type*} (G : WeightedSimpleGraph V)

/-- Strict non-vanishing of the vertex measure at every vertex. -/
lemma vertexMeasure_ne_zero (x : V) : G.vertexMeasure x ≠ 0 :=
  (G.vertexMeasure_pos x).ne'

/-- Symmetric edge weight $w_{xy}$ extended to all pairs of vertices $(x, y) \in V \times V$ by
setting $w_{xy} = w(\{x, y\})$ when $x \sim y$ and $w_{xy} = 0$ otherwise. -/
noncomputable def weight (x y : V) : ℝ := by
  classical
  exact if h : G.graph.Adj x y then G.edgeWeight ⟨s(x, y), h⟩ else 0

/-- Unfolding equation for `WeightedSimpleGraph.weight`. -/
lemma weight_def (x y : V) :
    G.weight x y = @dite ℝ (G.graph.Adj x y) (Classical.propDecidable _)
      (fun h ↦ G.edgeWeight ⟨s(x, y), h⟩) (fun _ ↦ 0) :=
  rfl

@[simp, grind =]
lemma weight_of_adj {x y : V} (h : G.graph.Adj x y) :
    G.weight x y = G.edgeWeight ⟨s(x, y), h⟩ := by
  classical
  simp [weight, h]

@[simp, grind =]
lemma weight_of_not_adj {x y : V} (h : ¬G.graph.Adj x y) :
    G.weight x y = 0 := by
  classical
  simp [weight, h]

/-- Symmetry of the extended edge weight: $w_{xy} = w_{yx}$ for all $x, y \in V$. -/
theorem weight_symm (x y : V) : G.weight x y = G.weight y x := by
  by_cases h : G.graph.Adj x y
  · have h' : G.graph.Adj y x := h.symm
    rw [G.weight_of_adj h, G.weight_of_adj h']
    congr 1
    exact Subtype.ext Sym2.eq_swap
  · have h' : ¬G.graph.Adj y x := fun hyx ↦ h hyx.symm
    rw [G.weight_of_not_adj h, G.weight_of_not_adj h']

@[grind =]
lemma weight_self (x : V) : G.weight x x = 0 :=
  G.weight_of_not_adj (G.graph.loopless.irrefl x)

/-- Nonnegativity of the extended edge weight $w_{xy}$ for all $x, y \in V$. -/
theorem weight_nonneg (x y : V) : 0 ≤ G.weight x y := by
  by_cases h : G.graph.Adj x y
  · rw [G.weight_of_adj h]
    exact le_of_lt (G.edgeWeight_pos ⟨s(x, y), h⟩)
  · rw [G.weight_of_not_adj h]

@[simp, grind =]
lemma weight_pos_iff (x y : V) : 0 < G.weight x y ↔ G.graph.Adj x y := by
  constructor
  · intro hpos
    by_contra hadj
    rw [G.weight_of_not_adj hadj] at hpos
    exact lt_irrefl 0 hpos
  · intro hadj
    rw [G.weight_of_adj hadj]
    exact G.edgeWeight_pos ⟨s(x, y), hadj⟩

@[simp, grind =]
lemma weight_eq_zero_iff (x y : V) : G.weight x y = 0 ↔ ¬G.graph.Adj x y := by
  rw [← G.weight_pos_iff x y, not_lt]
  exact ⟨fun h ↦ le_of_eq h, fun h ↦ le_antisymm h (G.weight_nonneg x y)⟩

end Weight

/-- Two weighted simple graphs with the same underlying graph, vertex measure, and extended edge
weights are equal. -/
theorem ext_of_weight {V : Type*} {G₁ G₂ : WeightedSimpleGraph V} (hgraph : G₁.graph = G₂.graph)
    (hmeas : G₁.vertexMeasure = G₂.vertexMeasure)
    (hweight : ∀ x y, G₁.weight x y = G₂.weight x y) : G₁ = G₂ := by
  cases G₁ with
  | mk g₁ m₁ hm₁ w₁ hw₁ =>
    cases G₂ with
    | mk g₂ m₂ hm₂ w₂ hw₂ =>
      simp only at hgraph hmeas
      subst hgraph hmeas
      congr 1
      ext ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : g₁.Adj x y := he
        have hw := hweight x y
        rw [weight_of_adj _ hadj, weight_of_adj _ hadj] at hw
        exact hw

end WeightedSimpleGraph

/-! ### Weighted Inner Products -/

section InnerProduct

variable {V : Type*}

/-- Weighted $L^2$ inner product $\langle f, g \rangle = \sum_{x \in V} f(x) \overline{g(x)} m_x$
for functions $f, g : V \to \mathbb{C}$ on a finite vertex type. -/
def weightedInner [Fintype V] (G : WeightedSimpleGraph V) (f g : V → ℂ) : ℂ :=
  ∑ x : V, f x * star (g x) * (G.vertexMeasure x : ℂ)

/-- Unfolding equation for `weightedInner`. -/
lemma weightedInner_def [Fintype V] (G : WeightedSimpleGraph V) (f g : V → ℂ) :
    weightedInner G f g = ∑ x : V, f x * star (g x) * (G.vertexMeasure x : ℂ) :=
  rfl

/-- Weighted $L^2$ inner product $\langle f, g \rangle = \sum_{x \in V} f(x) \overline{g(x)} m_x$
for finitely supported functions $f, g : V \to_0 \mathbb{C}$ on an arbitrary vertex type. -/
noncomputable def weightedInnerFinsupp (G : WeightedSimpleGraph V) (f g : V →₀ ℂ) : ℂ :=
  f.sum fun x a ↦ a * star (g x) * (G.vertexMeasure x : ℂ)

/-- Unfolding equation for `weightedInnerFinsupp`. -/
lemma weightedInnerFinsupp_def (G : WeightedSimpleGraph V) (f g : V →₀ ℂ) :
    weightedInnerFinsupp G f g = f.sum fun x a ↦ a * star (g x) * (G.vertexMeasure x : ℂ) :=
  rfl

/-- Expresses `weightedInnerFinsupp` as an infinite sum over all vertices. -/
theorem weightedInnerFinsupp_eq_tsum (G : WeightedSimpleGraph V) (f g : V →₀ ℂ) :
    weightedInnerFinsupp G f g = ∑' x : V, f x * star (g x) * (G.vertexMeasure x : ℂ) := by
  symm
  refine tsum_eq_sum (s := f.support) ?_
  intro x hx
  rw [Finsupp.notMem_support_iff] at hx
  simp [hx]

/-- On a finite vertex type, `weightedInnerFinsupp` agrees with `weightedInner`. -/
theorem weightedInnerFinsupp_eq_weightedInner [Fintype V] (G : WeightedSimpleGraph V)
    (f g : V →₀ ℂ) :
    weightedInnerFinsupp G f g = weightedInner G f g := by
  rw [weightedInnerFinsupp_eq_tsum, tsum_fintype, weightedInner_def]

/-- Conjugate symmetry of `weightedInner`: $\overline{\langle f, g \rangle} = \langle g, f \rangle$.
-/
theorem weightedInner_conj_symm [Fintype V] (G : WeightedSimpleGraph V) (f g : V → ℂ) :
    star (weightedInner G f g) = weightedInner G g f := by
  simp only [weightedInner_def, star_sum, star_mul, star_star]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Complex.star_def, Complex.conj_ofReal]
  ring

/-- Conjugate symmetry of `weightedInnerFinsupp`. -/
theorem weightedInnerFinsupp_conj_symm (G : WeightedSimpleGraph V) (f g : V →₀ ℂ) :
    star (weightedInnerFinsupp G f g) = weightedInnerFinsupp G g f := by
  classical
  rw [weightedInnerFinsupp_def, weightedInnerFinsupp_def]
  have h1 : (f.sum fun x a ↦ a * star (g x) * (G.vertexMeasure x : ℂ)) =
      ∑ x ∈ f.support ∪ g.support, f x * star (g x) * (G.vertexMeasure x : ℂ) := by
    rw [Finsupp.sum_of_support_subset _ Finset.subset_union_left]
    simp
  have h2 : (g.sum fun x a ↦ a * star (f x) * (G.vertexMeasure x : ℂ)) =
      ∑ x ∈ f.support ∪ g.support, g x * star (f x) * (G.vertexMeasure x : ℂ) := by
    rw [Finsupp.sum_of_support_subset _ Finset.subset_union_right]
    simp
  rw [h1, h2, star_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  ring

@[simp]
lemma weightedInner_zero_left [Fintype V] (G : WeightedSimpleGraph V) (g : V → ℂ) :
    weightedInner G 0 g = 0 := by
  simp [weightedInner]

@[simp]
lemma weightedInner_zero_right [Fintype V] (G : WeightedSimpleGraph V) (f : V → ℂ) :
    weightedInner G f 0 = 0 := by
  simp [weightedInner]

lemma weightedInner_add_left [Fintype V] (G : WeightedSimpleGraph V) (f₁ f₂ g : V → ℂ) :
    weightedInner G (f₁ + f₂) g = weightedInner G f₁ g + weightedInner G f₂ g := by
  simp only [weightedInner, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma weightedInner_add_right [Fintype V] (G : WeightedSimpleGraph V) (f g₁ g₂ : V → ℂ) :
    weightedInner G f (g₁ + g₂) = weightedInner G f g₁ + weightedInner G f g₂ := by
  simp only [weightedInner, Pi.add_apply, star_add, mul_add, add_mul, Finset.sum_add_distrib]

lemma weightedInner_smul_left [Fintype V] (G : WeightedSimpleGraph V) (c : ℂ) (f g : V → ℂ) :
    weightedInner G (c • f) g = c * weightedInner G f g := by
  simp only [weightedInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

lemma weightedInner_smul_right [Fintype V] (G : WeightedSimpleGraph V) (c : ℂ) (f g : V → ℂ) :
    weightedInner G f (c • g) = star c * weightedInner G f g := by
  simp only [weightedInner, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

end InnerProduct

/-! ### Graph Laplacian on Locally Finite Weighted Graphs -/

section Laplacian

variable {V : Type*} (G : WeightedSimpleGraph V) [G.graph.LocallyFinite]

/-- Complex graph Laplacian $\Delta f(x) = \frac{1}{m_x} \sum_{y \sim x} (f(y) - f(x)) w_{xy}$
on a locally finite weighted simple graph. -/
noncomputable def laplacian (f : V → ℂ) (x : V) : ℂ :=
  (1 / (G.vertexMeasure x : ℂ)) *
    ∑ y ∈ G.graph.neighborFinset x, (f y - f x) * (G.weight x y : ℂ)

/-- Unfolding equation for `laplacian`. -/
lemma laplacian_def (f : V → ℂ) (x : V) :
    laplacian G f x = (1 / (G.vertexMeasure x : ℂ)) *
      ∑ y ∈ G.graph.neighborFinset x, (f y - f x) * (G.weight x y : ℂ) :=
  rfl

/-- Real graph Laplacian $\Delta f(x) = \frac{1}{m_x} \sum_{y \sim x} (f(y) - f(x)) w_{xy}$ on
a locally finite weighted simple graph. -/
noncomputable def realLaplacian (f : V → ℝ) (x : V) : ℝ :=
  (1 / G.vertexMeasure x) *
    ∑ y ∈ G.graph.neighborFinset x, (f y - f x) * G.weight x y

/-- Unfolding equation for `realLaplacian`. -/
lemma realLaplacian_def (f : V → ℝ) (x : V) :
    realLaplacian G f x = (1 / G.vertexMeasure x) *
      ∑ y ∈ G.graph.neighborFinset x, (f y - f x) * G.weight x y :=
  rfl

/-- Expresses `laplacian G f x` as an infinite sum over all vertices $y \in V$. -/
theorem laplacian_eq_tsum (f : V → ℂ) (x : V) :
    laplacian G f x =
      (1 / (G.vertexMeasure x : ℂ)) * ∑' y : V, (f y - f x) * (G.weight x y : ℂ) := by
  rw [laplacian_def]
  congr 1
  symm
  refine tsum_eq_sum (s := G.graph.neighborFinset x) ?_
  intro y hy
  rw [SimpleGraph.mem_neighborFinset] at hy
  simp [G.weight_of_not_adj hy]

/-- Expresses `realLaplacian G f x` as an infinite sum over all vertices $y \in V$. -/
theorem realLaplacian_eq_tsum (f : V → ℝ) (x : V) :
    realLaplacian G f x = (1 / G.vertexMeasure x) * ∑' y : V, (f y - f x) * G.weight x y := by
  rw [realLaplacian_def]
  congr 1
  symm
  refine tsum_eq_sum (s := G.graph.neighborFinset x) ?_
  intro y hy
  rw [SimpleGraph.mem_neighborFinset] at hy
  simp [G.weight_of_not_adj hy]

@[simp]
lemma laplacian_ofReal (f : V → ℝ) (x : V) :
    laplacian G (fun y ↦ (f y : ℂ)) x = (realLaplacian G f x : ℂ) := by
  simp only [laplacian_def, realLaplacian_def, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_sum, Complex.ofReal_sub]

lemma laplacian_star (f : V → ℂ) (x : V) :
    laplacian G (fun y ↦ star (f y)) x = star (laplacian G f x) := by
  rw [laplacian_def, laplacian_def]
  simp only [star_mul, star_div₀, star_one, Complex.star_def, Complex.conj_ofReal, star_sum,
    star_sub]
  rw [mul_comm _ (1 / (G.vertexMeasure x : ℂ))]
  refine congrArg ((1 / (G.vertexMeasure x : ℂ)) * ·) (Finset.sum_congr rfl fun y _ ↦ ?_)
  ring

@[simp]
lemma laplacian_zero (x : V) : laplacian G 0 x = 0 := by
  rw [laplacian_def]
  simp

@[simp]
lemma realLaplacian_zero (x : V) : realLaplacian G 0 x = 0 := by
  rw [realLaplacian_def]
  simp

/-- Additivity of `laplacian`: $\Delta(f + g)(x) = \Delta f(x) + \Delta g(x)$. -/
theorem laplacian_add (f g : V → ℂ) (x : V) :
    laplacian G (f + g) x = laplacian G f x + laplacian G g x := by
  rw [laplacian_def, laplacian_def, laplacian_def, ← mul_add, ← Finset.sum_add_distrib]
  refine congrArg ((1 / (G.vertexMeasure x : ℂ)) * ·) (Finset.sum_congr rfl fun y _ ↦ ?_)
  simp only [Pi.add_apply]
  ring

/-- Subtractivity of `laplacian`: $\Delta(f - g)(x) = \Delta f(x) - \Delta g(x)$. -/
theorem laplacian_sub (f g : V → ℂ) (x : V) :
    laplacian G (f - g) x = laplacian G f x - laplacian G g x := by
  rw [laplacian_def, laplacian_def, laplacian_def, ← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg ((1 / (G.vertexMeasure x : ℂ)) * ·) (Finset.sum_congr rfl fun y _ ↦ ?_)
  simp only [Pi.sub_apply]
  ring

/-- Homogeneity of `laplacian`: $\Delta(c \cdot f)(x) = c \Delta f(x)$. -/
theorem laplacian_smul (c : ℂ) (f : V → ℂ) (x : V) :
    laplacian G (c • f) x = c * laplacian G f x := by
  rw [laplacian_def, laplacian_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Vanishing of `laplacian` on constant functions: $\Delta c(x) = 0$. -/
theorem laplacian_const (c : ℂ) (x : V) :
    laplacian G (fun _ ↦ c) x = 0 := by
  rw [laplacian_def]
  simp

/-- Additivity of `realLaplacian`. -/
theorem realLaplacian_add (f g : V → ℝ) (x : V) :
    realLaplacian G (f + g) x = realLaplacian G f x + realLaplacian G g x := by
  apply Complex.ofReal_injective
  have hfg : (fun y ↦ ((f + g) y : ℂ)) = (fun y ↦ (f y : ℂ)) + (fun y ↦ (g y : ℂ)) := by
    ext y; simp
  rw [Complex.ofReal_add, ← laplacian_ofReal, ← laplacian_ofReal, ← laplacian_ofReal, hfg,
    laplacian_add]

/-- Subtractivity of `realLaplacian`. -/
theorem realLaplacian_sub (f g : V → ℝ) (x : V) :
    realLaplacian G (f - g) x = realLaplacian G f x - realLaplacian G g x := by
  apply Complex.ofReal_injective
  have hfg : (fun y ↦ ((f - g) y : ℂ)) = (fun y ↦ (f y : ℂ)) - (fun y ↦ (g y : ℂ)) := by
    ext y; simp
  rw [Complex.ofReal_sub, ← laplacian_ofReal, ← laplacian_ofReal, ← laplacian_ofReal, hfg,
    laplacian_sub]

/-- Homogeneity of `realLaplacian`. -/
theorem realLaplacian_smul (c : ℝ) (f : V → ℝ) (x : V) :
    realLaplacian G (c • f) x = c * realLaplacian G f x := by
  apply Complex.ofReal_injective
  have hcf : (fun y ↦ ((c • f) y : ℂ)) = (c : ℂ) • (fun y ↦ (f y : ℂ)) := by
    ext y; simp
  rw [Complex.ofReal_mul, ← laplacian_ofReal, ← laplacian_ofReal, hcf, laplacian_smul]

/-- Vanishing of `realLaplacian` on constant functions. -/
theorem realLaplacian_const (c : ℝ) (x : V) :
    realLaplacian G (fun _ ↦ c) x = 0 := by
  rw [realLaplacian_def]
  simp

lemma laplacian_finset_sum {ι : Type*} (s : Finset ι) (f : ι → V → ℂ) (x : V) :
    laplacian G (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, laplacian G (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [laplacian_def]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hfun : (fun y ↦ f a y + ∑ i ∈ s, f i y) = f a + fun y ↦ ∑ i ∈ s, f i y := rfl
    rw [hfun, laplacian_add, ih]

/-- Finite support of `laplacian G f` when `f : V →₀ ℂ` has finite support and $G$ is locally
finite. -/
lemma finite_support_laplacian (f : V →₀ ℂ) :
    (Function.support (laplacian G f)).Finite := by
  classical
  refine ((f.support ∪ f.support.biUnion fun v ↦ G.graph.neighborFinset v).finite_toSet).subset ?_
  intro x hx
  rw [Function.mem_support] at hx
  rw [Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion]
  by_cases hfx : f x = 0
  · right
    have hsum : ∑ y ∈ G.graph.neighborFinset x, (f y - f x) * (G.weight x y : ℂ) ≠ 0 := by
      intro h0
      apply hx
      simp [laplacian_def, h0]
    obtain ⟨y, hy, hy0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    refine ⟨y, ?_, ?_⟩
    · rw [Finsupp.mem_support_iff]
      intro hfy
      apply hy0
      simp [hfy, hfx]
    · rwa [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm, ← SimpleGraph.mem_neighborFinset]
  · exact Or.inl (Finsupp.mem_support_iff.mpr hfx)

/-- Graph Laplacian acting on finitely supported functions $V \to_0 \mathbb{C}$. -/
noncomputable def laplacianFinsupp (f : V →₀ ℂ) : V →₀ ℂ :=
  Finsupp.ofSupportFinite (laplacian G f) (finite_support_laplacian G f)

@[simp, grind =]
lemma laplacianFinsupp_apply (f : V →₀ ℂ) (x : V) :
    laplacianFinsupp G f x = laplacian G f x :=
  rfl

private lemma sum_neighbor_restrict (x : V) (S : Finset V) (h : V → ℂ)
    (hzero : ∀ y ∈ G.graph.neighborFinset x, y ∉ S → h y * (G.weight x y : ℂ) = 0) :
    ∑ y ∈ G.graph.neighborFinset x, h y * (G.weight x y : ℂ) =
      ∑ y ∈ S, h y * (G.weight x y : ℂ) := by
  classical
  trans ∑ y ∈ G.graph.neighborFinset x ∩ S, h y * (G.weight x y : ℂ)
  · symm
    refine Finset.sum_subset Finset.inter_subset_left fun y hy hnot ↦ ?_
    exact hzero y hy (fun hyS ↦ hnot (Finset.mem_inter.mpr ⟨hy, hyS⟩))
  · refine Finset.sum_subset Finset.inter_subset_right fun y hy hnot ↦ ?_
    have hadj : ¬G.graph.Adj x y := fun h ↦
      hnot (Finset.mem_inter.mpr ⟨(G.graph.mem_neighborFinset x y).mpr h, hy⟩)
    simp [G.weight_of_not_adj hadj]

private lemma sum_laplacian_mul_star_eq_symm (f g : V → ℂ) (S : Finset V)
    (hNf : ∀ x ∈ S, f x ≠ 0 → ∀ y ∈ G.graph.neighborFinset x, y ∈ S)
    (hNg : ∀ x ∈ S, g x ≠ 0 → ∀ y ∈ G.graph.neighborFinset x, y ∈ S) :
    ∑ x ∈ S, laplacian G f x * star (g x) * (G.vertexMeasure x : ℂ) =
      ∑ x ∈ S, f x * star (laplacian G g x) * (G.vertexMeasure x : ℂ) := by
  have hlhs : (∑ x ∈ S, laplacian G f x * star (g x) * (G.vertexMeasure x : ℂ)) =
      ∑ x ∈ S, ∑ y ∈ S, (f y - f x) * star (g x) * (G.weight x y : ℂ) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hm : (G.vertexMeasure x : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (G.vertexMeasure_ne_zero x)
    have hcancel : laplacian G f x * star (g x) * (G.vertexMeasure x : ℂ) =
        ∑ y ∈ G.graph.neighborFinset x, (f y - f x) * star (g x) * (G.weight x y : ℂ) := by
      rw [laplacian_def, mul_assoc (1 / (G.vertexMeasure x : ℂ)), Finset.sum_mul, Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      field_simp
    rw [hcancel]
    refine sum_neighbor_restrict G x S (fun y ↦ (f y - f x) * star (g x)) fun y hy hyS ↦ ?_
    by_cases hgx : g x = 0
    · simp [hgx]
    · exact False.elim (hyS (hNg x hx hgx y hy))
  have hrhs : (∑ x ∈ S, f x * star (laplacian G g x) * (G.vertexMeasure x : ℂ)) =
      ∑ x ∈ S, ∑ y ∈ S, f x * (star (g y) - star (g x)) * (G.weight x y : ℂ) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hm : (G.vertexMeasure x : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (G.vertexMeasure_ne_zero x)
    have hcancel : f x * star (laplacian G g x) * (G.vertexMeasure x : ℂ) =
        ∑ y ∈ G.graph.neighborFinset x, f x * (star (g y) - star (g x)) * (G.weight x y : ℂ) := by
      rw [← laplacian_star, laplacian_def, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      field_simp
    rw [hcancel]
    refine sum_neighbor_restrict G x S (fun y ↦ f x * (star (g y) - star (g x))) fun y hy hyS ↦ ?_
    by_cases hfx : f x = 0
    · simp [hfx]
    · exact False.elim (hyS (hNf x hx hfx y hy))
  rw [hlhs, hrhs]
  simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]
  have hswap : (∑ x ∈ S, ∑ y ∈ S, f y * star (g x) * (G.weight x y : ℂ)) =
      ∑ x ∈ S, ∑ y ∈ S, f x * star (g y) * (G.weight x y : ℂ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [G.weight_symm y x]
  rw [hswap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- Formal self-adjointness of the graph Laplacian on a finite weighted graph:
$\langle \Delta f, g \rangle = \langle f, \Delta g \rangle$. -/
theorem weightedInner_laplacian_eq_symm [Fintype V] (f g : V → ℂ) :
    weightedInner G (laplacian G f) g = weightedInner G f (laplacian G g) := by
  simp only [weightedInner_def]
  exact sum_laplacian_mul_star_eq_symm G f g Finset.univ
    (fun _ _ _ y _ ↦ Finset.mem_univ y) (fun _ _ _ y _ ↦ Finset.mem_univ y)

/-- Formal self-adjointness of the graph Laplacian on finitely supported functions:
$\langle \Delta f, g \rangle = \langle f, \Delta g \rangle$ for $f, g : V \to_0 \mathbb{C}$. -/
theorem weightedInnerFinsupp_laplacian_eq_symm (f g : V →₀ ℂ) :
    weightedInnerFinsupp G (laplacianFinsupp G f) g =
      weightedInnerFinsupp G f (laplacianFinsupp G g) := by
  classical
  let U : Finset V := f.support ∪ g.support
  let S : Finset V := U ∪ U.biUnion fun v ↦ G.graph.neighborFinset v
  have hU_sub : U ⊆ S := Finset.subset_union_left
  have hNf : ∀ x ∈ S, f x ≠ 0 → ∀ y ∈ G.graph.neighborFinset x, y ∈ S := by
    intro x _ hfx y hy
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨x, Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hfx), hy⟩)
  have hNg : ∀ x ∈ S, g x ≠ 0 → ∀ y ∈ G.graph.neighborFinset x, y ∈ S := by
    intro x _ hgx y hy
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨x, Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hgx), hy⟩)
  have h1 : weightedInnerFinsupp G (laplacianFinsupp G f) g =
      ∑ x ∈ S, laplacian G f x * star (g x) * (G.vertexMeasure x : ℂ) := by
    rw [weightedInnerFinsupp_eq_tsum]
    refine tsum_eq_sum fun x hx ↦ ?_
    have hgx : g x = 0 := Finsupp.notMem_support_iff.mp fun h ↦
      hx (hU_sub (Finset.mem_union_right _ h))
    simp [hgx]
  have h2 : weightedInnerFinsupp G f (laplacianFinsupp G g) =
      ∑ x ∈ S, f x * star (laplacian G g x) * (G.vertexMeasure x : ℂ) := by
    rw [weightedInnerFinsupp_eq_tsum]
    refine tsum_eq_sum fun x hx ↦ ?_
    have hfx : f x = 0 := Finsupp.notMem_support_iff.mp fun h ↦
      hx (hU_sub (Finset.mem_union_left _ h))
    simp [hfx]
  rw [h1, h2]
  exact sum_laplacian_mul_star_eq_symm G f g S hNf hNg

end Laplacian

/-! ### Discrete-Time Heat Kernel and Spectral Trace Formula -/

section HeatKernel

variable {V : Type*}

/-- Normalized Dirac mass $\delta_y(x) = \frac{1}{m_y} \mathbf{1}_y(x)$ at vertex $y \in V$. -/
noncomputable def deltaMass (G : WeightedSimpleGraph V) (y x : V) : ℝ := by
  classical
  exact if x = y then 1 / G.vertexMeasure y else 0

/-- Unfolding equation for `deltaMass`. -/
lemma deltaMass_def (G : WeightedSimpleGraph V) (y x : V) :
    deltaMass G y x = @ite ℝ (x = y) (Classical.propDecidable _) (1 / G.vertexMeasure y) 0 :=
  rfl

@[simp, grind =]
lemma deltaMass_self (G : WeightedSimpleGraph V) (x : V) :
    deltaMass G x x = 1 / G.vertexMeasure x := by
  classical
  simp [deltaMass]

@[simp, grind =]
lemma deltaMass_of_ne (G : WeightedSimpleGraph V) {y x : V} (h : x ≠ y) :
    deltaMass G y x = 0 := by
  classical
  simp [deltaMass, h]

/-- Symmetry of the normalized Dirac mass: $\delta_y(x) = \delta_x(y)$ for all $x, y \in V$. -/
theorem deltaMass_symm (G : WeightedSimpleGraph V) (x y : V) :
    deltaMass G y x = deltaMass G x y := by
  by_cases h : x = y
  · subst h; rfl
  · rw [deltaMass_of_ne G h, deltaMass_of_ne G (Ne.symm h)]

/-- Nonnegativity of `deltaMass`. -/
theorem deltaMass_nonneg (G : WeightedSimpleGraph V) (y x : V) : 0 ≤ deltaMass G y x := by
  by_cases h : x = y
  · subst h
    rw [deltaMass_self]
    exact one_div_nonneg.mpr (le_of_lt (G.vertexMeasure_pos x))
  · rw [deltaMass_of_ne G h]

@[simp]
lemma weightedInner_deltaMass_right [Fintype V] (G : WeightedSimpleGraph V) (f : V → ℂ) (y : V) :
    weightedInner G f (fun x ↦ (deltaMass G y x : ℂ)) = f y := by
  rw [weightedInner_def]
  have hsingle : ∀ x ∈ (Finset.univ : Finset V), x ≠ y →
      f x * star (deltaMass G y x : ℂ) * (G.vertexMeasure x : ℂ) = 0 := by
    intro x _ hx
    simp [deltaMass_of_ne G hx]
  rw [Finset.sum_eq_single y hsingle (fun hy ↦ False.elim (hy (Finset.mem_univ y)))]
  have hm : (G.vertexMeasure y : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (G.vertexMeasure_ne_zero y)
  simp [deltaMass_self, hm]

@[simp]
lemma weightedInner_deltaMass_left [Fintype V] (G : WeightedSimpleGraph V) (y : V) (f : V → ℂ) :
    weightedInner G (fun x ↦ (deltaMass G y x : ℂ)) f = star (f y) := by
  rw [← weightedInner_conj_symm, weightedInner_deltaMass_right]

/-- Discrete-time heat kernel $q_n : V \times V \to \mathbb{R}$ defined by $q_0(x, y) = \delta_y(x)$
and $q_{n+1}(x, y) = q_n(x, y) + \Delta_x q_n(x, y)$ for $n \ge 0$. -/
noncomputable def heatKernel (G : WeightedSimpleGraph V) [G.graph.LocallyFinite] :
    ℕ → V → V → ℝ
  | 0, x, y => deltaMass G y x
  | n + 1, x, y => heatKernel G n x y + realLaplacian G (fun z ↦ heatKernel G n z y) x

@[simp, grind =]
lemma heatKernel_zero (G : WeightedSimpleGraph V) [G.graph.LocallyFinite] (x y : V) :
    heatKernel G 0 x y = deltaMass G y x :=
  rfl

@[simp, grind =]
lemma heatKernel_succ (G : WeightedSimpleGraph V) [G.graph.LocallyFinite] (n : ℕ) (x y : V) :
    heatKernel G (n + 1) x y =
      heatKernel G n x y + realLaplacian G (fun z ↦ heatKernel G n z y) x :=
  rfl

lemma heatKernel_succ_sub (G : WeightedSimpleGraph V) [G.graph.LocallyFinite] (n : ℕ) (x y : V) :
    heatKernel G (n + 1) x y - heatKernel G n x y =
      realLaplacian G (fun z ↦ heatKernel G n z y) x :=
  add_sub_cancel_left _ _

/-- Uniqueness of the discrete-time heat kernel: any sequence $q_n : V \times V \to \mathbb{R}$
satisfying $q_{n+1}(x, y) - q_n(x, y) = \Delta_x q_n(x, y)$ and $q_0(x, y) = \delta_y(x)$ coincides
with `heatKernel G`. -/
theorem heatKernel_unique (G : WeightedSimpleGraph V) [G.graph.LocallyFinite]
    (q : ℕ → V → V → ℝ)
    (hq0 : ∀ x y, q 0 x y = deltaMass G y x)
    (hq_step : ∀ n x y, q (n + 1) x y - q n x y = realLaplacian G (fun z ↦ q n z y) x) :
    q = heatKernel G := by
  ext n x y
  induction n generalizing x y with
  | zero => exact hq0 x y
  | succ n ih =>
    have h1 : q (n + 1) x y = q n x y + realLaplacian G (fun z ↦ q n z y) x :=
      eq_add_of_sub_eq' (hq_step n x y)
    rw [h1, heatKernel_succ]
    simp_rw [ih]

private lemma sum_eigenfunctions_mul_star_eq_deltaMass (G : WeightedSimpleGraph V) [Fintype V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : Fintype.card ι = Fintype.card V)
    (f : ι → V → ℂ)
    (hf_ortho : ∀ i j, weightedInner G (f i) (f j) = if i = j then 1 else 0) (x y : V) :
    ∑ i : ι, f i x * star (f i y) = (deltaMass G y x : ℂ) := by
  classical
  let v : ι → EuclideanSpace ℂ V := fun i ↦
    WithLp.toLp 2 (fun z : V ↦ (Real.sqrt (G.vertexMeasure z) : ℂ) * f i z)
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [v, dotProduct, Pi.star_apply, star_mul, Complex.star_def, Complex.conj_ofReal]
    have hsum : (∑ z : V, (Real.sqrt (G.vertexMeasure z) : ℂ) * f j z *
        ((starRingEnd ℂ) (f i z) * (Real.sqrt (G.vertexMeasure z) : ℂ))) =
        weightedInner G (f j) (f i) := by
      rw [weightedInner_def]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hsq : (Real.sqrt (G.vertexMeasure z) : ℂ) * (Real.sqrt (G.vertexMeasure z) : ℂ) =
          (G.vertexMeasure z : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (G.vertexMeasure_pos z))]
      calc
        (Real.sqrt (G.vertexMeasure z) : ℂ) * f j z *
            ((starRingEnd ℂ) (f i z) * (Real.sqrt (G.vertexMeasure z) : ℂ))
          = f j z * (starRingEnd ℂ) (f i z) *
              ((Real.sqrt (G.vertexMeasure z) : ℂ) * (Real.sqrt (G.vertexMeasure z) : ℂ)) := by
            ring
        _ = f j z * star (f i z) * (G.vertexMeasure z : ℂ) := by
            rw [hsq, Complex.star_def]
    rw [hsum, hf_ortho j i]
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 h1.symm)
    · exact False.elim (h1 h2.symm)
    · rfl
  let b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V) :=
    OrthonormalBasis.mk hv (by
      rw [top_le_iff, Submodule.eq_top_iff_finrank_eq, finrank_span_eq_card hv.linearIndependent,
        hcard, finrank_euclideanSpace])
  let ey : EuclideanSpace ℂ V := EuclideanSpace.single y (1 : ℂ)
  have hrepr : ∑ i : ι, b.repr ey i • b i = ey := b.sum_repr ey
  have hcoord := congrArg (EuclideanSpace.projₗ x) hrepr
  simp only [map_sum, map_smul, PiLp.projₗ_apply, smul_eq_mul] at hcoord
  have hterm : ∀ i : ι, b.repr ey i * (b i) x =
      ((Real.sqrt (G.vertexMeasure y) : ℂ) * (Real.sqrt (G.vertexMeasure x) : ℂ)) *
        (f i x * star (f i y)) := by
    intro i
    have hbi : b i = v i := congrFun (OrthonormalBasis.coe_mk hv _) i
    rw [b.repr_apply_apply, hbi, EuclideanSpace.inner_single_right]
    simp only [v, map_mul, Complex.conj_ofReal]
    rw [Complex.star_def]
    ring
  simp_rw [hterm, ← Finset.mul_sum] at hcoord
  simp only [ey, PiLp.single_apply] at hcoord
  have hsx : (Real.sqrt (G.vertexMeasure x) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (G.vertexMeasure_pos x)).ne'
  have hsy : (Real.sqrt (G.vertexMeasure y) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (G.vertexMeasure_pos y)).ne'
  have hsxy : (Real.sqrt (G.vertexMeasure y) : ℂ) * (Real.sqrt (G.vertexMeasure x) : ℂ) ≠ 0 :=
    mul_ne_zero hsy hsx
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, deltaMass_self, Complex.ofReal_div, Complex.ofReal_one] at hcoord ⊢
    have hsq : (Real.sqrt (G.vertexMeasure x) : ℂ) * (Real.sqrt (G.vertexMeasure x) : ℂ) =
        (G.vertexMeasure x : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (G.vertexMeasure_pos x))]
    rw [hsq] at hcoord
    exact eq_one_div_of_mul_eq_one_right hcoord
  · simp only [hxy, ↓reduceIte, deltaMass_of_ne G hxy, Complex.ofReal_zero] at hcoord ⊢
    exact (mul_eq_zero.mp hcoord).resolve_left hsxy

/-- Spectral expansion of the discrete-time heat kernel for a unitary system of complex
eigenfunctions indexed by a finite type of cardinality `Fintype.card V` with complex
eigenvalues. -/
theorem heatKernel_eq_sum_eigenfunctions_complex (G : WeightedSimpleGraph V) [Fintype V]
    [G.graph.LocallyFinite] (f : Fin (Fintype.card V) → V → ℂ)
    (μ : Fin (Fintype.card V) → ℂ)
    (hf_ortho : ∀ i j, weightedInner G (f i) (f j) = if i = j then 1 else 0)
    (hf_eig : ∀ i x, laplacian G (f i) x = -μ i * f i x)
    (n : ℕ) (x y : V) :
    (heatKernel G n x y : ℂ) =
      ∑ i : Fin (Fintype.card V), (1 - μ i) ^ n * f i x * star (f i y) := by
  induction n generalizing x y with
  | zero =>
    simp only [heatKernel_zero, pow_zero, one_mul]
    exact (sum_eigenfunctions_mul_star_eq_deltaMass G (Fintype.card_fin _) f hf_ortho x y).symm
  | succ n ih =>
    rw [heatKernel_succ, Complex.ofReal_add, ← laplacian_ofReal]
    simp_rw [ih]
    have hfun : (fun z ↦ ∑ i : Fin (Fintype.card V), (1 - μ i) ^ n * f i z * star (f i y)) =
        fun z ↦ ∑ i : Fin (Fintype.card V), (((1 - μ i) ^ n * star (f i y)) • f i) z := by
      ext z
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hfun, laplacian_finset_sum]
    have hlap : (∑ i : Fin (Fintype.card V),
        laplacian G (((1 - μ i) ^ n * star (f i y)) • f i) x) =
        ∑ i : Fin (Fintype.card V), (1 - μ i) ^ n * (-μ i) * f i x * star (f i y) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [laplacian_smul, hf_eig i x]
      ring
    rw [hlap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Spectral expansion of the discrete-time heat kernel on a finite weighted graph:
$q_n(x, y) = \sum_{i=1}^N (1 - \mu_i)^n f_i(x) \overline{f_i(y)}$. -/
theorem heatKernel_eq_sum_eigenfunctions (G : WeightedSimpleGraph V) [Fintype V]
    [G.graph.LocallyFinite] (f : Fin (Fintype.card V) → V → ℂ)
    (μ : Fin (Fintype.card V) → ℝ)
    (hf_ortho : ∀ i j, weightedInner G (f i) (f j) = if i = j then 1 else 0)
    (hf_eig : ∀ i x, laplacian G (f i) x = -(μ i : ℂ) * f i x)
    (n : ℕ) (x y : V) :
    (heatKernel G n x y : ℂ) =
      ∑ i : Fin (Fintype.card V), ((1 : ℂ) - (μ i : ℂ)) ^ n * f i x * star (f i y) :=
  heatKernel_eq_sum_eigenfunctions_complex G f (fun i ↦ (μ i : ℂ)) hf_ortho hf_eig n x y

/-- Discrete trace formula on a finite weighted graph for complex eigenvalues:
$\sum_{i=1}^N (1 - \mu_i)^n = \sum_{x \in V} q_n(x, x) m_x$. -/
theorem discrete_trace_formula_complex (G : WeightedSimpleGraph V) [Fintype V]
    [G.graph.LocallyFinite] (f : Fin (Fintype.card V) → V → ℂ)
    (μ : Fin (Fintype.card V) → ℂ)
    (hf_ortho : ∀ i j, weightedInner G (f i) (f j) = if i = j then 1 else 0)
    (hf_eig : ∀ i x, laplacian G (f i) x = -μ i * f i x)
    (n : ℕ) :
    ∑ i : Fin (Fintype.card V), (1 - μ i) ^ n =
      ∑ x : V, (heatKernel G n x x : ℂ) * (G.vertexMeasure x : ℂ) := by
  symm
  calc
    ∑ x : V, (heatKernel G n x x : ℂ) * (G.vertexMeasure x : ℂ)
      = ∑ x : V, (∑ i : Fin (Fintype.card V),
          (1 - μ i) ^ n * f i x * star (f i x)) * (G.vertexMeasure x : ℂ) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [heatKernel_eq_sum_eigenfunctions_complex G f μ hf_ortho hf_eig n x x]
    _ = ∑ x : V, ∑ i : Fin (Fintype.card V),
          (1 - μ i) ^ n * (f i x * star (f i x) * (G.vertexMeasure x : ℂ)) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = ∑ i : Fin (Fintype.card V), (1 - μ i) ^ n * weightedInner G (f i) (f i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.mul_sum, weightedInner_def]
    _ = ∑ i : Fin (Fintype.card V), (1 - μ i) ^ n := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [hf_ortho i i]

/-- Discrete trace formula on a finite weighted graph for real eigenvalues:
$\sum_{i=1}^N (1 - \mu_i)^n = \sum_{x \in V} q_n(x, x) m_x$. -/
theorem discrete_trace_formula (G : WeightedSimpleGraph V) [Fintype V]
    [G.graph.LocallyFinite] (f : Fin (Fintype.card V) → V → ℂ)
    (μ : Fin (Fintype.card V) → ℝ)
    (hf_ortho : ∀ i j, weightedInner G (f i) (f j) = if i = j then 1 else 0)
    (hf_eig : ∀ i x, laplacian G (f i) x = -(μ i : ℂ) * f i x)
    (n : ℕ) :
    ∑ i : Fin (Fintype.card V), (1 - μ i) ^ n =
      ∑ x : V, heatKernel G n x x * G.vertexMeasure x := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_mul]
  exact discrete_trace_formula_complex G f (fun i ↦ (μ i : ℂ)) hf_ortho hf_eig n

/-- Discrete trace formula indexed by an arbitrary finite type `ι` of cardinality
`Fintype.card V`. -/
theorem discrete_trace_formula_of_card_eq (G : WeightedSimpleGraph V) [Fintype V]
    [G.graph.LocallyFinite] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι = Fintype.card V) (f : ι → V → ℂ) (μ : ι → ℝ)
    (hf_ortho : ∀ i j, weightedInner G (f i) (f j) = if i = j then 1 else 0)
    (hf_eig : ∀ i x, laplacian G (f i) x = -(μ i : ℂ) * f i x)
    (n : ℕ) :
    ∑ i : ι, (1 - μ i) ^ n = ∑ x : V, heatKernel G n x x * G.vertexMeasure x := by
  let e : Fin (Fintype.card V) ≃ ι :=
    (Fin.castOrderIso hcard.symm).toEquiv.trans (Fintype.equivFin ι).symm
  have h1 : (∑ i : ι, (1 - μ i) ^ n) = ∑ k : Fin (Fintype.card V), (1 - (μ ∘ e) k) ^ n :=
    (Fintype.sum_equiv e (fun k ↦ (1 - (μ ∘ e) k) ^ n) (fun i ↦ (1 - μ i) ^ n)
      (fun _ ↦ rfl)).symm
  rw [h1]
  refine discrete_trace_formula G (f ∘ e) (μ ∘ e) ?_ (fun k x ↦ hf_eig (e k) x) n
  intro k l
  rw [Function.comp_apply, Function.comp_apply, hf_ortho (e k) (e l)]
  simp only [e.apply_eq_iff_eq]

/-- Spectral expansion of the discrete-time heat kernel indexed by an arbitrary finite type `ι` of
cardinality `Fintype.card V`. -/
theorem heatKernel_eq_sum_eigenfunctions_of_card_eq (G : WeightedSimpleGraph V) [Fintype V]
    [G.graph.LocallyFinite] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι = Fintype.card V) (f : ι → V → ℂ) (μ : ι → ℝ)
    (hf_ortho : ∀ i j, weightedInner G (f i) (f j) = if i = j then 1 else 0)
    (hf_eig : ∀ i x, laplacian G (f i) x = -(μ i : ℂ) * f i x)
    (n : ℕ) (x y : V) :
    (heatKernel G n x y : ℂ) =
      ∑ i : ι, ((1 : ℂ) - (μ i : ℂ)) ^ n * f i x * star (f i y) := by
  let e : Fin (Fintype.card V) ≃ ι :=
    (Fin.castOrderIso hcard.symm).toEquiv.trans (Fintype.equivFin ι).symm
  have h1 : (∑ i : ι, ((1 : ℂ) - (μ i : ℂ)) ^ n * f i x * star (f i y)) =
      ∑ k : Fin (Fintype.card V), ((1 : ℂ) - ((μ ∘ e) k : ℂ)) ^ n * (f ∘ e) k x *
        star ((f ∘ e) k y) :=
    (Fintype.sum_equiv e
      (fun k ↦ ((1 : ℂ) - ((μ ∘ e) k : ℂ)) ^ n * (f ∘ e) k x * star ((f ∘ e) k y))
      (fun i ↦ ((1 : ℂ) - (μ i : ℂ)) ^ n * f i x * star (f i y)) (fun _ ↦ rfl)).symm
  rw [h1]
  refine heatKernel_eq_sum_eigenfunctions G (f ∘ e) (μ ∘ e) ?_ (fun k z ↦ hf_eig (e k) z) n x y
  intro k l
  rw [Function.comp_apply, Function.comp_apply, hf_ortho (e k) (e l)]
  simp only [e.apply_eq_iff_eq]

end HeatKernel

/-! ### Weighted Degree, Transition Probabilities, and Markov Operator -/

section MarkovAndTransition

variable {V : Type*} (G : WeightedSimpleGraph V) [G.graph.LocallyFinite]

/-- Weighted vertex degree $\mathrm{Deg}(x) = \frac{1}{m_x} \sum_{y \sim x} w_{xy}$. -/
noncomputable def weightedDeg (x : V) : ℝ :=
  (1 / G.vertexMeasure x) * ∑ y ∈ G.graph.neighborFinset x, G.weight x y

/-- Unfolding equation for `weightedDeg`. -/
lemma weightedDeg_def (x : V) :
    weightedDeg G x = (1 / G.vertexMeasure x) * ∑ y ∈ G.graph.neighborFinset x, G.weight x y :=
  rfl

/-- Expresses `weightedDeg G x` as an infinite sum over all vertices $y \in V$. -/
theorem weightedDeg_eq_tsum (x : V) :
    weightedDeg G x = (1 / G.vertexMeasure x) * ∑' y : V, G.weight x y := by
  rw [weightedDeg_def]
  congr 1
  symm
  refine tsum_eq_sum (s := G.graph.neighborFinset x) ?_
  intro y hy
  rw [SimpleGraph.mem_neighborFinset] at hy
  exact G.weight_of_not_adj hy

/-- Nonnegativity of `weightedDeg`. -/
theorem weightedDeg_nonneg (x : V) : 0 ≤ weightedDeg G x := by
  rw [weightedDeg_def]
  refine mul_nonneg (one_div_nonneg.mpr (le_of_lt (G.vertexMeasure_pos x))) ?_
  exact Finset.sum_nonneg fun y _ ↦ G.weight_nonneg x y

/-- Predicate expressing that a locally finite weighted graph is normalized, i.e.,
$\mathrm{Deg}(x) = 1$ for every vertex $x \in V$. -/
def IsNormalized : Prop :=
  ∀ x : V, weightedDeg G x = 1

@[simp, grind =]
lemma isNormalized_iff : IsNormalized G ↔ ∀ x : V, weightedDeg G x = 1 :=
  Iff.rfl

/-- One-step transition probability
$p_1(x, y) = (1 - \mathrm{Deg}(x)) \mathbf{1}_y(x) + \frac{w_{xy}}{m_x}$. -/
noncomputable def transitionProbOne (x y : V) : ℝ := by
  classical
  exact (1 - weightedDeg G x) * (if x = y then 1 else 0) + G.weight x y / G.vertexMeasure x

/-- Unfolding equation for `transitionProbOne`. -/
lemma transitionProbOne_def (x y : V) :
    transitionProbOne G x y =
      @ite ℝ (x = y) (Classical.propDecidable _) ((1 - weightedDeg G x) * 1)
        ((1 - weightedDeg G x) * 0) + G.weight x y / G.vertexMeasure x := by
  classical
  simp [transitionProbOne, mul_ite]

@[simp]
lemma transitionProbOne_self (x : V) :
    transitionProbOne G x x = 1 - weightedDeg G x := by
  classical
  simp [transitionProbOne]

lemma transitionProbOne_of_ne {x y : V} (h : x ≠ y) :
    transitionProbOne G x y = G.weight x y / G.vertexMeasure x := by
  classical
  simp [transitionProbOne, h]

/-- On a normalized weighted graph, $p_1(x, y) = w_{xy} / m_x$ for all $x, y \in V$. -/
theorem transitionProbOne_of_isNormalized (hG : IsNormalized G) (x y : V) :
    transitionProbOne G x y = G.weight x y / G.vertexMeasure x := by
  classical
  simp [transitionProbOne, hG x]

/-- Finite support of `transitionProbOne G x` in the target vertex $y$. -/
theorem finite_support_transitionProbOne (x : V) :
    (Function.support (transitionProbOne G x)).Finite := by
  classical
  refine ((insert x (G.graph.neighborFinset x)).finite_toSet).subset ?_
  intro y hy
  rw [Function.mem_support] at hy
  rw [Finset.mem_coe, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
  by_cases hxy : x = y
  · exact Or.inl hxy.symm
  · right
    by_contra hadj
    apply hy
    rw [transitionProbOne_of_ne G hxy, G.weight_of_not_adj hadj, zero_div]

/-- Finite support of `fun x ↦ transitionProbOne G x y` in the source vertex $x$. -/
theorem finite_support_transitionProbOne_left (y : V) :
    (Function.support (fun x ↦ transitionProbOne G x y)).Finite := by
  classical
  refine ((insert y (G.graph.neighborFinset y)).finite_toSet).subset ?_
  intro x hx
  rw [Function.mem_support] at hx
  rw [Finset.mem_coe, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
  by_cases hxy : x = y
  · exact Or.inl hxy
  · right
    by_contra hadj
    apply hx
    rw [transitionProbOne_of_ne G hxy, G.weight_of_not_adj (fun h ↦ hadj h.symm), zero_div]

private lemma tsum_transitionProbOne_mul_eq_sum {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [Module ℝ α] (x : V) (f : V → α) :
    (∑' y : V, transitionProbOne G x y • f y) =
      ∑ y ∈ (finite_support_transitionProbOne G x).toFinset, transitionProbOne G x y • f y := by
  refine tsum_eq_sum fun y hy ↦ ?_
  have hp : transitionProbOne G x y = 0 := by
    by_contra hne
    exact hy ((finite_support_transitionProbOne G x).mem_toFinset.mpr
      (Function.mem_support.mpr hne))
  simp [hp]

/-- Total mass of one-step transition probabilities out of any vertex $x \in V$ equals $1$:
$\sum_{y \in V} p_1(x, y) = 1$. -/
theorem tsum_transitionProbOne_eq_one (x : V) :
    ∑' y : V, transitionProbOne G x y = 1 := by
  classical
  have hsum : (∑' y : V, transitionProbOne G x y) =
      ∑ y ∈ insert x (G.graph.neighborFinset x), transitionProbOne G x y := by
    refine tsum_eq_sum fun y hy ↦ ?_
    rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or] at hy
    rw [transitionProbOne_of_ne G (Ne.symm hy.1), G.weight_of_not_adj hy.2, zero_div]
  rw [hsum, Finset.sum_insert (G.graph.notMem_neighborFinset_self x), transitionProbOne_self]
  have hnb : (∑ y ∈ G.graph.neighborFinset x, transitionProbOne G x y) = weightedDeg G x := by
    rw [weightedDeg_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hne : x ≠ y := fun h ↦ G.graph.notMem_neighborFinset_self x (h ▸ hy)
    rw [transitionProbOne_of_ne G hne, one_div, div_eq_inv_mul, mul_comm]
  rw [hnb, sub_add_cancel]

end MarkovAndTransition

section TransitionProbabilities

variable {V : Type*}

/-- The $n$-step transition probability $p_n(x, y)$ defined recursively by
$p_0(x, y) = \mathbf{1}_y(x)$ and $p_{n+1}(x, y) = \sum_{z \in V} p_n(x, z) p_1(z, y)$. -/
noncomputable def transitionProb (G : WeightedSimpleGraph V) [G.graph.LocallyFinite] :
    ℕ → V → V → ℝ
  | 0, x, y => by classical exact if x = y then 1 else 0
  | n + 1, x, y => ∑' z : V, transitionProb G n x z * transitionProbOne G z y

variable (G : WeightedSimpleGraph V) [G.graph.LocallyFinite]

@[simp, grind =]
lemma transitionProb_zero (x y : V) :
    transitionProb G 0 x y = @ite ℝ (x = y) (Classical.propDecidable _) 1 0 :=
  rfl

lemma transitionProb_zero_self (x : V) : transitionProb G 0 x x = 1 := by
  classical
  simp

lemma transitionProb_zero_of_ne {x y : V} (h : x ≠ y) : transitionProb G 0 x y = 0 := by
  classical
  simp [h]

@[simp, grind =]
lemma transitionProb_succ (n : ℕ) (x y : V) :
    transitionProb G (n + 1) x y = ∑' z : V, transitionProb G n x z * transitionProbOne G z y :=
  rfl

@[grind =]
lemma transitionProb_one (x y : V) :
    transitionProb G 1 x y = transitionProbOne G x y := by
  rw [transitionProb_succ]
  refine (tsum_eq_single x ?_).trans ?_
  · intro z hz
    rw [transitionProb_zero_of_ne G (Ne.symm hz), zero_mul]
  · rw [transitionProb_zero_self, one_mul]

/-- Finite support of `transitionProb G n x` in the target vertex $y$ for every $n \ge 0$ and
$x \in V$. -/
theorem finite_support_transitionProb (n : ℕ) (x : V) :
    (Function.support (transitionProb G n x)).Finite := by
  classical
  induction n generalizing x with
  | zero =>
    refine ({x} : Finset V).finite_toSet.subset ?_
    intro y hy
    rw [Function.mem_support] at hy
    rw [Finset.mem_coe, Finset.mem_singleton]
    by_contra hne
    exact hy (transitionProb_zero_of_ne G (Ne.symm hne))
  | succ n ih =>
    let S : Finset V := (ih x).toFinset
    let T : Finset V := S.biUnion fun z ↦ insert z (G.graph.neighborFinset z)
    refine T.finite_toSet.subset ?_
    intro y hy
    rw [Function.mem_support, transitionProb_succ] at hy
    have hex : ∃ z : V, transitionProb G n x z * transitionProbOne G z y ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : (∑' z : V, transitionProb G n x z * transitionProbOne G z y) = 0 := by
        simp [hall]
      exact hy h0
    obtain ⟨z, hz⟩ := hex
    rw [mul_ne_zero_iff] at hz
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨z, (ih x).mem_toFinset.mpr (Function.mem_support.mpr hz.1), ?_⟩
    rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset]
    by_cases hzy : z = y
    · exact Or.inl hzy.symm
    · right
      by_contra hadj
      apply hz.2
      rw [transitionProbOne_of_ne G hzy, G.weight_of_not_adj hadj, zero_div]

/-- Finite support of `fun x ↦ transitionProb G n x y` in the source vertex $x$ for every
$n \ge 0$ and $y \in V$. -/
theorem finite_support_transitionProb_left (n : ℕ) (y : V) :
    (Function.support (fun x ↦ transitionProb G n x y)).Finite := by
  classical
  induction n generalizing y with
  | zero =>
    refine ({y} : Finset V).finite_toSet.subset ?_
    intro x hx
    rw [Function.mem_support] at hx
    rw [Finset.mem_coe, Finset.mem_singleton]
    by_contra hne
    exact hx (transitionProb_zero_of_ne G hne)
  | succ n ih =>
    let U : Finset V := insert y (G.graph.neighborFinset y)
    let T : Finset V := U.biUnion fun z ↦ (ih z).toFinset
    refine T.finite_toSet.subset ?_
    intro x hx
    rw [Function.mem_support, transitionProb_succ] at hx
    have hex : ∃ z : V, transitionProb G n x z * transitionProbOne G z y ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : (∑' z : V, transitionProb G n x z * transitionProbOne G z y) = 0 := by
        simp [hall]
      exact hx h0
    obtain ⟨z, hz⟩ := hex
    rw [mul_ne_zero_iff] at hz
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨z, ?_, (ih z).mem_toFinset.mpr (Function.mem_support.mpr hz.1)⟩
    rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset]
    by_cases hzy : z = y
    · exact Or.inl hzy
    · right
      by_contra hadj
      apply hz.2
      rw [transitionProbOne_of_ne G hzy, G.weight_of_not_adj (fun h ↦ hadj h.symm), zero_div]

/-- Real Markov operator $(P f)(x) = \sum_{y \in V} p_1(x, y) f(y)$ on functions
$f : V \to \mathbb{R}$. -/
noncomputable def markovOp : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun f x := ∑' y : V, transitionProbOne G x y * f y
  map_add' f g := by
    classical
    ext x
    simp_rw [← smul_eq_mul, tsum_transitionProbOne_mul_eq_sum, Pi.add_apply, smul_add,
      Finset.sum_add_distrib]
  map_smul' c f := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← tsum_mul_left]
    refine tsum_congr fun y ↦ ?_
    ring

@[simp, grind =]
lemma markovOp_apply (f : V → ℝ) (x : V) :
    markovOp G f x = ∑' y : V, transitionProbOne G x y * f y :=
  rfl

private lemma tsum_transitionProb_mul_eq_sum {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [Module ℝ α] (n : ℕ) (x : V) (f : V → α) :
    (∑' y : V, transitionProb G n x y • f y) =
      ∑ y ∈ (finite_support_transitionProb G n x).toFinset, transitionProb G n x y • f y := by
  refine tsum_eq_sum fun y hy ↦ ?_
  have hp : transitionProb G n x y = 0 := by
    by_contra hne
    exact hy ((finite_support_transitionProb G n x).mem_toFinset.mpr
      (Function.mem_support.mpr hne))
  simp [hp]

/-- Iterates of the real Markov operator are represented by the $n$-step transition
probabilities: $(P^n f)(x) = \sum_{y \in V} p_n(x, y) f(y)$. -/
theorem markovOp_iterate_eq_tsum (n : ℕ) (f : V → ℝ) (x : V) :
    (markovOp G ^ n) f x = ∑' y : V, transitionProb G n x y * f y := by
  classical
  induction n generalizing f x with
  | zero =>
    rw [pow_zero]
    symm
    refine (tsum_eq_single x ?_).trans ?_
    · intro y hy
      rw [transitionProb_zero_of_ne G (Ne.symm hy), zero_mul]
    · rw [transitionProb_zero_self, one_mul]
      rfl
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, ih (markovOp G f) x]
    let A : Finset V := (finite_support_transitionProb G n x).toFinset
    let C : Finset V := A.biUnion fun z ↦ (finite_support_transitionProbOne G z).toFinset
    have hA : ∀ z ∉ A, transitionProb G n x z = 0 := by
      intro z hz
      by_contra hne
      exact hz ((finite_support_transitionProb G n x).mem_toFinset.mpr
        (Function.mem_support.mpr hne))
    have hC : ∀ z ∈ A, ∀ y ∉ C, transitionProbOne G z y = 0 := by
      intro z hz y hy
      by_contra hne
      exact hy (Finset.mem_biUnion.mpr ⟨z, hz,
        (finite_support_transitionProbOne G z).mem_toFinset.mpr (Function.mem_support.mpr hne)⟩)
    have hlhs : (∑' z : V, transitionProb G n x z * markovOp G f z) =
        ∑ z ∈ A, ∑ y ∈ C, transitionProb G n x z * (transitionProbOne G z y * f y) := by
      rw [tsum_eq_sum (s := A) (fun z hz ↦ by simp [hA z hz])]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      rw [markovOp_apply, tsum_eq_sum (s := C) (fun y hy ↦ by simp [hC z hz y hy]),
        Finset.mul_sum]
    have hrhs : (∑' y : V, transitionProb G (n + 1) x y * f y) =
        ∑ y ∈ C, ∑ z ∈ A, transitionProb G n x z * (transitionProbOne G z y * f y) := by
      have hsupp : ∀ y ∉ C, transitionProb G (n + 1) x y = 0 := by
        intro y hy
        rw [transitionProb_succ]
        have hfun : (fun z : V ↦ transitionProb G n x z * transitionProbOne G z y) = fun _ ↦ 0 := by
          ext z
          by_cases hz : z ∈ A
          · simp [hC z hz y hy]
          · simp [hA z hz]
        simp [hfun]
      rw [tsum_eq_sum (s := C) (fun y hy ↦ by rw [hsupp y hy, zero_mul])]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [transitionProb_succ, tsum_eq_sum (s := A) (fun z hz ↦ by simp [hA z hz]),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ ↦ mul_assoc _ _ _
    rw [hlhs, hrhs, Finset.sum_comm]

/-- Complex Markov operator $(P f)(x) = \sum_{y \in V} p_1(x, y) f(y)$ on functions
$f : V \to \mathbb{C}$. -/
noncomputable def markovOpComplex : (V → ℂ) →ₗ[ℂ] (V → ℂ) where
  toFun f x := ∑' y : V, (transitionProbOne G x y : ℂ) * f y
  map_add' f g := by
    classical
    ext x
    simp_rw [Pi.add_apply, ← Complex.real_smul, tsum_transitionProbOne_mul_eq_sum, smul_add,
      Finset.sum_add_distrib]
  map_smul' c f := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← tsum_mul_left]
    refine tsum_congr fun y ↦ ?_
    ring

@[simp, grind =]
lemma markovOpComplex_apply (f : V → ℂ) (x : V) :
    markovOpComplex G f x = ∑' y : V, (transitionProbOne G x y : ℂ) * f y :=
  rfl

/-- Iterates of the complex Markov operator are represented by the $n$-step transition
probabilities: $(P^n f)(x) = \sum_{y \in V} p_n(x, y) f(y)$. -/
theorem markovOpComplex_iterate_eq_tsum (n : ℕ) (f : V → ℂ) (x : V) :
    (markovOpComplex G ^ n) f x = ∑' y : V, (transitionProb G n x y : ℂ) * f y := by
  classical
  have hcomm : ∀ (k : ℕ) (u : V → ℝ) (z : V),
      (markovOpComplex G ^ k) (fun y ↦ (u y : ℂ)) z = ((markovOp G ^ k) u z : ℂ) := by
    intro k u z
    induction k generalizing z with
    | zero => rfl
    | succ k ihk =>
      rw [pow_succ', mul_apply_eq_comp, markovOpComplex_apply, pow_succ', mul_apply_eq_comp,
        markovOp_apply]
      simp_rw [ihk, ← Complex.real_smul, ← smul_eq_mul (transitionProbOne G z _),
        tsum_transitionProbOne_mul_eq_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
  have hdecomp : f = (fun y ↦ ((f y).re : ℂ)) + Complex.I • (fun y ↦ ((f y).im : ℂ)) := by
    ext y
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm Complex.I, Complex.re_add_im]
  rw [hdecomp, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    hcomm n (fun y ↦ (f y).re) x, hcomm n (fun y ↦ (f y).im) x,
    markovOp_iterate_eq_tsum, markovOp_iterate_eq_tsum]
  simp_rw [← Complex.real_smul, ← smul_eq_mul (transitionProb G n x _),
    tsum_transitionProb_mul_eq_sum]
  rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [Complex.real_smul, smul_eq_mul, Pi.add_apply, Pi.smul_apply, Complex.ofReal_mul]
  ring

/-- Chapman–Kolmogorov identity for $n$-step transition probabilities:
$p_{m+n}(x, y) = \sum_{z \in V} p_m(x, z) p_n(z, y)$ for all $m, n \ge 0$ and $x, y \in V$. -/
theorem transitionProb_add (m n : ℕ) (x y : V) :
    transitionProb G (m + n) x y = ∑' z : V, transitionProb G m x z * transitionProb G n z y := by
  classical
  let ey : V → ℝ := fun w ↦ if w = y then 1 else 0
  have heval : ∀ (k : ℕ) (u : V), (markovOp G ^ k) ey u = transitionProb G k u y := by
    intro k u
    rw [markovOp_iterate_eq_tsum]
    refine (tsum_eq_single y ?_).trans ?_
    · intro w hw
      simp [ey, hw]
    · simp [ey]
  have hpow : (markovOp G ^ (m + n)) ey x = ((markovOp G ^ m) ((markovOp G ^ n) ey)) x := by
    rw [pow_add, mul_apply_eq_comp]
  rw [heval (m + n) x, markovOp_iterate_eq_tsum] at hpow
  rw [hpow]
  refine tsum_congr fun z ↦ ?_
  rw [heval n z]

private lemma self_add_realLaplacian_eq_tsum (f : V → ℝ) (x : V) :
    f x + realLaplacian G f x = ∑' z : V, transitionProbOne G x z * f z := by
  classical
  have hsupp : ∀ z ∉ insert x (G.graph.neighborFinset x), transitionProbOne G x z * f z = 0 := by
    intro z hz
    rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or] at hz
    rw [transitionProbOne_of_ne G (Ne.symm hz.1), G.weight_of_not_adj hz.2, zero_div, zero_mul]
  rw [tsum_eq_sum hsupp, Finset.sum_insert (G.graph.notMem_neighborFinset_self x),
    transitionProbOne_self]
  have hnb : (∑ z ∈ G.graph.neighborFinset x, transitionProbOne G x z * f z) =
      (1 / G.vertexMeasure x) * ∑ z ∈ G.graph.neighborFinset x, f z * G.weight x z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hne : x ≠ z := fun h ↦ G.graph.notMem_neighborFinset_self x (h ▸ hz)
    rw [transitionProbOne_of_ne G hne]
    ring
  rw [hnb, realLaplacian_def, weightedDeg_def]
  have hsub : (∑ z ∈ G.graph.neighborFinset x, (f z - f x) * G.weight x z) =
      (∑ z ∈ G.graph.neighborFinset x, f z * G.weight x z) -
        f x * ∑ z ∈ G.graph.neighborFinset x, G.weight x z := by
    rw [Finset.mul_sum]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [hsub]
  ring

/-- Relation between the discrete-time heat kernel and transition probabilities:
$q_n(x, y) = p_n(x, y) / m_y$ for all $n \ge 0$ and $x, y \in V$. -/
theorem heatKernel_eq_transitionProb_div (n : ℕ) (x y : V) :
    heatKernel G n x y = transitionProb G n x y / G.vertexMeasure y := by
  induction n generalizing x y with
  | zero =>
    rw [heatKernel_zero]
    by_cases hxy : x = y
    · subst hxy
      rw [deltaMass_self, transitionProb_zero_self]
    · rw [deltaMass_of_ne G hxy, transitionProb_zero_of_ne G hxy, zero_div]
  | succ n ih =>
    rw [heatKernel_succ, self_add_realLaplacian_eq_tsum G (fun z ↦ heatKernel G n z y) x]
    simp_rw [ih, ← mul_div_assoc]
    rw [tsum_div_const]
    have hadd : transitionProb G (n + 1) x y =
        ∑' z : V, transitionProbOne G x z * transitionProb G n z y := by
      have h1 : n + 1 = 1 + n := Nat.add_comm n 1
      rw [h1, transitionProb_add]
      simp_rw [transitionProb_one]
    rw [hadd]

/-- Chapman–Kolmogorov identity for the discrete-time heat kernel:
$q_{m+n}(x, y) = \sum_{z \in V} q_m(x, z) q_n(z, y) m_z$ for all $m, n \ge 0$ and $x, y \in V$. -/
theorem heatKernel_add (m n : ℕ) (x y : V) :
    heatKernel G (m + n) x y =
      ∑' z : V, heatKernel G m x z * heatKernel G n z y * G.vertexMeasure z := by
  rw [heatKernel_eq_transitionProb_div, transitionProb_add, ← tsum_div_const]
  refine tsum_congr fun z ↦ ?_
  rw [heatKernel_eq_transitionProb_div G m x z, heatKernel_eq_transitionProb_div G n z y]
  have hmz : G.vertexMeasure z ≠ 0 := G.vertexMeasure_ne_zero z
  field_simp

/-- One-step recursion for the discrete-time heat kernel:
$q_{n+1}(x, y) = \sum_{z \in V} q_1(x, z) q_n(z, y) m_z$. -/
theorem heatKernel_succ_eq_tsum (n : ℕ) (x y : V) :
    heatKernel G (n + 1) x y =
      ∑' z : V, heatKernel G 1 x z * heatKernel G n z y * G.vertexMeasure z := by
  rw [Nat.add_comm n 1, heatKernel_add]

private lemma heatKernel_symm_one (x y : V) :
    heatKernel G 1 x y = heatKernel G 1 y x := by
  rw [heatKernel_eq_transitionProb_div G 1 x y, heatKernel_eq_transitionProb_div G 1 y x,
    transitionProb_one, transitionProb_one]
  by_cases hxy : x = y
  · subst hxy; rfl
  · rw [transitionProbOne_of_ne G hxy, transitionProbOne_of_ne G (Ne.symm hxy), G.weight_symm x y]
    ring

/-- Symmetry of the discrete-time heat kernel: $q_n(x, y) = q_n(y, x)$ for all $n \ge 0$ and
$x, y \in V$. -/
theorem heatKernel_symm (n : ℕ) (x y : V) :
    heatKernel G n x y = heatKernel G n y x := by
  induction n generalizing x y with
  | zero =>
    simp only [heatKernel_zero]
    exact deltaMass_symm G x y
  | succ n ih =>
    nth_rw 1 [Nat.add_comm n 1]
    rw [heatKernel_add G 1 n x y, heatKernel_add G n 1 y x]
    refine tsum_congr fun z ↦ ?_
    rw [heatKernel_symm_one G x z, ih z y, mul_comm (heatKernel G 1 z x)]

/-- Nonnegativity of one-step transition probabilities when $\mathrm{Deg}(x) \le 1$ everywhere.
-/
theorem transitionProbOne_nonneg_of_weightedDeg_le_one
    (hdeg : ∀ x, weightedDeg G x ≤ 1) (x y : V) :
    0 ≤ transitionProbOne G x y := by
  by_cases hxy : x = y
  · subst hxy
    rw [transitionProbOne_self]
    exact sub_nonneg.mpr (hdeg x)
  · rw [transitionProbOne_of_ne G hxy]
    exact div_nonneg (G.weight_nonneg x y) (le_of_lt (G.vertexMeasure_pos x))

/-- Nonnegativity of $n$-step transition probabilities when $\mathrm{Deg}(x) \le 1$ everywhere. -/
theorem transitionProb_nonneg_of_weightedDeg_le_one
    (hdeg : ∀ x, weightedDeg G x ≤ 1) (n : ℕ) (x y : V) :
    0 ≤ transitionProb G n x y := by
  induction n generalizing x y with
  | zero =>
    by_cases hxy : x = y
    · subst hxy
      rw [transitionProb_zero_self]
      exact zero_le_one
    · rw [transitionProb_zero_of_ne G hxy]
  | succ n ih =>
    rw [transitionProb_succ]
    exact tsum_nonneg fun z ↦
      mul_nonneg (ih x z) (transitionProbOne_nonneg_of_weightedDeg_le_one G hdeg z y)

/-- Nonnegativity of the discrete-time heat kernel when $\mathrm{Deg}(x) \le 1$ everywhere. -/
theorem heatKernel_nonneg_of_weightedDeg_le_one
    (hdeg : ∀ x, weightedDeg G x ≤ 1) (n : ℕ) (x y : V) :
    0 ≤ heatKernel G n x y := by
  rw [heatKernel_eq_transitionProb_div]
  exact div_nonneg (transitionProb_nonneg_of_weightedDeg_le_one G hdeg n x y)
    (le_of_lt (G.vertexMeasure_pos y))

end TransitionProbabilities

/-! ### Benchmark Witness on a Non-Uniform Weighted Path Graph -/

section BenchmarkWitness

private def path3Graph : SimpleGraph (Fin 3) where
  Adj i j := (i.val + 1 = j.val) ∨ (j.val + 1 = i.val)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

private instance : DecidableRel path3Graph.Adj := fun i j ↦
  inferInstanceAs (Decidable ((i.val + 1 = j.val) ∨ (j.val + 1 = i.val)))

private def path3Weighted : WeightedSimpleGraph (Fin 3) where
  graph := path3Graph
  vertexMeasure i := match i with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 3
  vertexMeasure_pos i := by fin_cases i <;> norm_num
  edgeWeight e := if (0 : Fin 3) ∈ e.val then 2 else 5
  edgeWeight_pos e := by split_ifs <;> norm_num

private noncomputable instance : path3Weighted.graph.LocallyFinite := fun _ ↦ Fintype.ofFinite _

private lemma path3_adj_01 : path3Graph.Adj 0 1 := Or.inl rfl

private lemma path3_weight_01 : path3Weighted.weight 0 1 = 2 := by
  rw [path3Weighted.weight_of_adj path3_adj_01]
  simp [path3Weighted]

private lemma path3_heatKernel_symm_02 (n : ℕ) :
    heatKernel path3Weighted n 0 2 = heatKernel path3Weighted n 2 0 :=
  heatKernel_symm path3Weighted n 0 2

end BenchmarkWitness

end Papers.arxiv_2604_23302

end
