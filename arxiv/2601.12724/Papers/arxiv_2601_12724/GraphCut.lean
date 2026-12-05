module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishabh Iyer, "Explicit Entropic
   Constructions for Coverage, Facility Location, and Graph Cuts", arXiv:2601.12724 (v1),
   https://arxiv.org/abs/2601.12724. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12724.Defs
public import Mathlib.Data.Sym.Sym2

/-!
# Entropic Construction for Monotone Graph-Cut--Like Objectives

Formalization of Section VIII of `arXiv:2601.12724v1`, stated on the
canonical `PaperLib` carriers `Optimization.graphCut` and `InformationTheory.IsEntropicRank`:

* **Monotone graph-cut--like objective**:
  For a finite vertex set $V$, a symmetric nonnegative weight matrix $S = (s_{ij})_{i, j \in V}$
  with zero diagonal $s_{ii} = 0$, and parameter $\lambda \in [0, \tfrac{1}{2}]$, define
  $$F(A) := \sum_{i \in A} \sum_{j \in V} s_{ij} - \lambda \sum_{i \in A} \sum_{j \in A} s_{ij},
  \qquad A \subseteq V,$$
  which coincides with canonical `Optimization.graphCut s lam A` for every symmetric matrix $S$
  (`graphCut_eq_rowSum_sub`).
* **Paper-faithful undirected-edge 3-variable shared/private decomposition**:
  For each undirected edge $e = \{i, j\}$ (`e : {e : Sym2 V // ¬ e.IsDiag}`) with weight
  $w_e = s_{ij}$, we index three mutually independent base components (`GraphCutEdgeComp V`):
  one shared variable $Z_e$ (`none`) with entropy $H(Z_e) = 2\lambda w_e \ge 0$, and two
  endpoint-private variables $U_{e, i}, U_{e, j}$ (`some ⟨i, _⟩`, `some ⟨j, _⟩`) with entropies
  $H(U_{e, i}) = H(U_{e, j}) = (1 - 2\lambda) w_e \ge 0$.
  * When $|\{i, j\} \cap A| = 0$, the edge contributes $0$.
  * When $|\{i, j\} \cap A| = 1$, the edge contributes $2\lambda w_e + (1 - 2\lambda) w_e = w_e$.
  * When $|\{i, j\} \cap A| = 2$, the edge contributes
    $2\lambda w_e + 2(1 - 2\lambda) w_e = 2(1 - \lambda) w_e$.
  Summing over all undirected edges and using $s_{ii} = 0$ establishes $H(X_A) = F(A)$ for all
  $A \subseteq V$, proving Theorem 6 (`isEntropicRank_graphCut`).
* **Parameter sharpness and concrete intended-domain witnesses**:
  Explicit non-degenerate examples on $K_2$ (`Fin 2`), together with a counterexample showing that
  for $\lambda > 1$, monotonicity and entropic realizability fail on $K_2$.

## Main declarations

* `Papers.arxiv_2601_12724.graphCut_eq_rowSum_sub`: equivalence between canonical
  `Optimization.graphCut s lam A` and
  $\sum_{i \in A} \sum_{j \in V} s_{ij} - \lambda \sum_{i \in A} \sum_{j \in A} s_{ij}$ for
  symmetric $s$.
* `Papers.arxiv_2601_12724.graphCutEdgeContribution`,
  `Papers.arxiv_2601_12724.graphCutEdgeContribution_of_notMem_of_notMem`,
  `Papers.arxiv_2601_12724.graphCutEdgeContribution_of_mem_of_notMem`,
  `Papers.arxiv_2601_12724.graphCutEdgeContribution_of_notMem_of_mem`,
  `Papers.arxiv_2601_12724.graphCutEdgeContribution_of_mem_of_mem`: per-edge shared + private
  entropy contributions for $|\{i, j\} \cap A| \in \{0, 1, 2\}$.
* `Papers.arxiv_2601_12724.GraphCutEdgeComp`,
  `Papers.arxiv_2601_12724.graphCutEdgeWeight`,
  `Papers.arxiv_2601_12724.graphCutVertexComponents`,
  `Papers.arxiv_2601_12724.sum_graphCutEdgeWeight_eq_graphCut`: exact undirected-edge
  3-variable shared/private decomposition matching `Optimization.graphCut s lam A` under symmetry
  and $s_{ii} = 0$.
* `Papers.arxiv_2601_12724.isEntropicRank_graphCut`,
  `Papers.arxiv_2601_12724.isPolymatroidRank_graphCut`: Theorem 6.
* `Papers.arxiv_2601_12724.k2WeightMatrix`,
  `Papers.arxiv_2601_12724.isEntropicRank_k2_graphCut`,
  `Papers.arxiv_2601_12724.not_isEntropicRank_graphCut_of_one_lt`: intended-domain $K_2$ witness
  and sharpness for $\lambda > 1$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2601.12724v1`):
* Section VIII:
  `graphCut_eq_rowSum_sub`, `graphCutEdgeContribution`, `GraphCutEdgeComp`,
  `graphCutEdgeWeight`, `graphCutVertexComponents`, `sum_graphCutEdgeWeight_eq_graphCut`,
  `isEntropicRank_graphCut`, `isPolymatroidRank_graphCut`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory PaperLib.InformationTheory Optimization

namespace Papers.arxiv_2601_12724

/-! ### Section VIII: Monotone Graph-Cut--Like Function is Entropic -/

section MonotoneGraphCut

variable {V : Type*}

/-- For any symmetric weight matrix $s : V \to V \to \mathbb{R}$, canonical
`Optimization.graphCut s lam A` agrees with the paper's formula
$F(A) = \sum_{i \in A} \sum_{j \in V} s_{ij} - \lambda \sum_{i \in A} \sum_{j \in A} s_{ij}$. -/
theorem graphCut_eq_rowSum_sub [Fintype V] {s : V → V → ℝ}
    (hs_symm : ∀ i j, s i j = s j i) (lam : ℝ) (A : Finset V) :
    graphCut s lam A = (∑ i ∈ A, ∑ j : V, s i j) - lam * ∑ i ∈ A, ∑ j ∈ A, s i j := by
  rw [graphCut_def, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hs_symm j i

/-- When $s$ is symmetric with $s_{ii} = 0$, evaluating `Optimization.graphCut s lam` on a
singleton `{i}` yields the weighted degree $\sum_{j \in V} s_{ij}$. -/
theorem graphCut_singleton [Fintype V] {s : V → V → ℝ}
    (hs_symm : ∀ i j, s i j = s j i) (hs_diag : ∀ i, s i i = 0) (lam : ℝ) (i : V) :
    graphCut s lam {i} = ∑ j : V, s i j := by
  rw [graphCut_eq_rowSum_sub hs_symm]
  simp [hs_diag i]

/-- Per-edge shared + private entropy contribution of an undirected edge $e = \{i, j\}$ with
weight $w_e = s_{ij}$ to a subset $A \subseteq V$:
* shared variable $Z_e$ of entropy $2\lambda w_e$ is included whenever $i \in A \lor j \in A$;
* private variable $U_{e, i}$ of entropy $(1 - 2\lambda) w_e$ is included whenever $i \in A$;
* private variable $U_{e, j}$ of entropy $(1 - 2\lambda) w_e$ is included whenever $j \in A$. -/
def graphCutEdgeContribution [DecidableEq V] (s : V → V → ℝ) (lam : ℝ) (A : Finset V)
    (i j : V) : ℝ :=
  (if i ∈ A ∨ j ∈ A then 2 * lam * s i j else 0) +
    (if i ∈ A then (1 - 2 * lam) * s i j else 0) +
    (if j ∈ A then (1 - 2 * lam) * s i j else 0)

/-- Definitional unfolding of `graphCutEdgeContribution`. -/
lemma graphCutEdgeContribution_def [DecidableEq V] (s : V → V → ℝ) (lam : ℝ) (A : Finset V)
    (i j : V) :
    graphCutEdgeContribution s lam A i j =
      (if i ∈ A ∨ j ∈ A then 2 * lam * s i j else 0) +
        (if i ∈ A then (1 - 2 * lam) * s i j else 0) +
        (if j ∈ A then (1 - 2 * lam) * s i j else 0) := by rfl

/-- **Case 1 ($|\{i, j\} \cap A| = 0$)**: when $i \notin A$ and $j \notin A$, the edge $\{i, j\}$
contributes $0$. -/
theorem graphCutEdgeContribution_of_notMem_of_notMem [DecidableEq V] (s : V → V → ℝ) (lam : ℝ)
    {A : Finset V} {i j : V} (hi : i ∉ A) (hj : j ∉ A) :
    graphCutEdgeContribution s lam A i j = 0 := by
  simp [graphCutEdgeContribution_def, hi, hj]

/-- **Case 2a ($|\{i, j\} \cap A| = 1$, $i \in A, j \notin A$)**: when $i \in A$ and $j \notin A$,
the edge $\{i, j\}$ contributes $2\lambda w_e + (1 - 2\lambda) w_e = w_e = s_{ij}$. -/
theorem graphCutEdgeContribution_of_mem_of_notMem [DecidableEq V] (s : V → V → ℝ) (lam : ℝ)
    {A : Finset V} {i j : V} (hi : i ∈ A) (hj : j ∉ A) :
    graphCutEdgeContribution s lam A i j = s i j := by
  simp only [graphCutEdgeContribution_def, hi, hj, true_or, ite_true, ite_false]
  ring

/-- **Case 2b ($|\{i, j\} \cap A| = 1$, $i \notin A, j \in A$)**: when $i \notin A$ and $j \in A$,
the edge $\{i, j\}$ contributes $2\lambda w_e + (1 - 2\lambda) w_e = w_e = s_{ij}$. -/
theorem graphCutEdgeContribution_of_notMem_of_mem [DecidableEq V] (s : V → V → ℝ) (lam : ℝ)
    {A : Finset V} {i j : V} (hi : i ∉ A) (hj : j ∈ A) :
    graphCutEdgeContribution s lam A i j = s i j := by
  simp only [graphCutEdgeContribution_def, hi, hj, or_true, ite_true, ite_false]
  ring

/-- **Case 3 ($|\{i, j\} \cap A| = 2$)**: when $i \in A$ and $j \in A$, the edge $\{i, j\}$
contributes $2\lambda w_e + 2(1 - 2\lambda) w_e = 2(1 - \lambda) w_e = 2(1 - \lambda) s_{ij}$. -/
theorem graphCutEdgeContribution_of_mem_of_mem [DecidableEq V] (s : V → V → ℝ) (lam : ℝ)
    {A : Finset V} {i j : V} (hi : i ∈ A) (hj : j ∈ A) :
    graphCutEdgeContribution s lam A i j = 2 * (1 - lam) * s i j := by
  simp only [graphCutEdgeContribution_def, hi, hj, or_self, ite_true]
  ring

/-- Base component index type for the undirected-edge 3-variable construction of Theorem 6:
each undirected edge $e = \{i, j\}$ (`¬ e.IsDiag`) carries three components:
* `⟨e, none⟩`: the shared edge variable $Z_e$,
* `⟨e, some ⟨v, hv⟩⟩` ($v \in \{i, j\}$): the two endpoint-private variables $U_{e,i}, U_{e,j}$. -/
abbrev GraphCutEdgeComp (V : Type*) : Type _ :=
  (e : {e : Sym2 V // ¬ e.IsDiag}) × Option {v : V // v ∈ e.1}

/-- Entropy weight assigned to each base component in `GraphCutEdgeComp V`:
* $H(Z_e) = 2\lambda w_e$ for `none`,
* $H(U_{e, v}) = (1 - 2\lambda) w_e$ for `some v`,
where $w_e = s_{ij}$ is lifted to `Sym2 V` via symmetry `hs_symm`. -/
def graphCutEdgeWeight {s : V → V → ℝ} (hs_symm : ∀ i j, s i j = s j i) (lam : ℝ)
    (c : GraphCutEdgeComp V) : ℝ :=
  match c.2 with
  | none => 2 * lam * Sym2.lift ⟨s, hs_symm⟩ c.1.1
  | some _ => (1 - 2 * lam) * Sym2.lift ⟨s, hs_symm⟩ c.1.1

/-- Evaluation of `graphCutEdgeWeight` on a shared edge component `⟨e, none⟩`. -/
@[simp] lemma graphCutEdgeWeight_none {s : V → V → ℝ} (hs_symm : ∀ i j, s i j = s j i) (lam : ℝ)
    (e : {e : Sym2 V // ¬ e.IsDiag}) :
    graphCutEdgeWeight hs_symm lam ⟨e, none⟩ = 2 * lam * Sym2.lift ⟨s, hs_symm⟩ e.1 := by rfl

/-- Evaluation of `graphCutEdgeWeight` on an endpoint-private component `⟨e, some v⟩`. -/
@[simp] lemma graphCutEdgeWeight_some {s : V → V → ℝ} (hs_symm : ∀ i j, s i j = s j i) (lam : ℝ)
    (e : {e : Sym2 V // ¬ e.IsDiag}) (v : {v : V // v ∈ e.1}) :
    graphCutEdgeWeight hs_symm lam ⟨e, some v⟩ =
      (1 - 2 * lam) * Sym2.lift ⟨s, hs_symm⟩ e.1 := by rfl

/-- When $s_{ij} \ge 0$ and $\lambda \in [0, \tfrac{1}{2}]$, every component weight
`graphCutEdgeWeight hs_symm lam c` is nonnegative. -/
theorem graphCutEdgeWeight_nonneg {s : V → V → ℝ} (hs_symm : ∀ i j, s i j = s j i)
    (hs_nonneg : ∀ i j, 0 ≤ s i j) {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1 / 2)
    (c : GraphCutEdgeComp V) :
    0 ≤ graphCutEdgeWeight hs_symm lam c := by
  have hw : 0 ≤ Sym2.lift ⟨s, hs_symm⟩ c.1.1 := by
    rcases c.1 with ⟨e, _⟩
    induction e using Sym2.ind with
    | _ i j => exact hs_nonneg i j
  rcases c with ⟨e, slot⟩
  cases slot with
  | none =>
    rw [graphCutEdgeWeight_none]
    exact mul_nonneg (by linarith) hw
  | some v =>
    rw [graphCutEdgeWeight_some]
    exact mul_nonneg (by linarith) hw

/-- Component subset assigned to vertex $k \in V$:
$X_k = \big((Z_e)_{e \ni k},\ (U_{e, k})_{e \ni k}\big)$. -/
def graphCutVertexComponents [Fintype V] [DecidableEq V] (k : V) :
    Finset (GraphCutEdgeComp V) :=
  let _ : DecidablePred fun c : GraphCutEdgeComp V ↦
      match c.2 with | none => k ∈ c.1.1 | some v => v.1 = k := fun ⟨_, slot⟩ ↦ by
    cases slot <;> dsimp <;> infer_instance
  Finset.univ.filter fun c : GraphCutEdgeComp V ↦
    match c.2 with
    | none => k ∈ c.1.1
    | some v => v.1 = k

/-- Membership characterization for `graphCutVertexComponents`. -/
@[simp, grind =] lemma mem_graphCutVertexComponents [Fintype V] [DecidableEq V] {k : V}
    {c : GraphCutEdgeComp V} :
    c ∈ graphCutVertexComponents k ↔
      match c.2 with
      | none => k ∈ c.1.1
      | some v => v.1 = k := by
  rcases c with ⟨_, _ | _⟩ <;> simp [graphCutVertexComponents]

/-- Membership of a shared component `⟨e, none⟩` in `A.biUnion graphCutVertexComponents`:
included iff at least one endpoint of $e$ lies in $A$. -/
theorem mem_biUnion_graphCutVertexComponents_none [Fintype V] [DecidableEq V] (A : Finset V)
    (e : {e : Sym2 V // ¬ e.IsDiag}) :
    (⟨e, none⟩ : GraphCutEdgeComp V) ∈ A.biUnion graphCutVertexComponents ↔
      ∃ k ∈ A, k ∈ e.1 := by
  simp

/-- Membership of a private component `⟨e, some v⟩` in `A.biUnion graphCutVertexComponents`:
included iff the endpoint `v` lies in $A$. -/
theorem mem_biUnion_graphCutVertexComponents_some [Fintype V] [DecidableEq V] (A : Finset V)
    (e : {e : Sym2 V // ¬ e.IsDiag}) (v : {v : V // v ∈ e.1}) :
    (⟨e, some v⟩ : GraphCutEdgeComp V) ∈ A.biUnion graphCutVertexComponents ↔ v.1 ∈ A := by
  simp

private lemma sum_edge_slots_eq_contribution [Fintype V] [DecidableEq V]
    {s : V → V → ℝ} (hs_symm : ∀ i j, s i j = s j i) (lam : ℝ) (A : Finset V)
    {i j : V} (hij : i ≠ j) :
    let e : {e : Sym2 V // ¬ e.IsDiag} := ⟨s(i, j), by simpa [Sym2.mk_isDiag_iff] using hij⟩
    (∑ slot : Option {v : V // v ∈ e.1},
      if (⟨e, slot⟩ : GraphCutEdgeComp V) ∈ A.biUnion graphCutVertexComponents
      then graphCutEdgeWeight hs_symm lam ⟨e, slot⟩ else 0) =
      graphCutEdgeContribution s lam A i j := by
  intro e
  rw [Fintype.sum_option]
  have hnone :
      (if (⟨e, none⟩ : GraphCutEdgeComp V) ∈ A.biUnion graphCutVertexComponents
        then graphCutEdgeWeight hs_symm lam ⟨e, none⟩ else 0) =
      if i ∈ A ∨ j ∈ A then 2 * lam * s i j else 0 := by
    have hiff : (⟨e, none⟩ : GraphCutEdgeComp V) ∈ A.biUnion graphCutVertexComponents ↔
        i ∈ A ∨ j ∈ A := by
      rw [mem_biUnion_graphCutVertexComponents_none]
      constructor
      · rintro ⟨k, hkA, hke⟩
        rcases Sym2.mem_iff.mp hke with rfl | rfl
        · exact Or.inl hkA
        · exact Or.inr hkA
      · rintro (hiA | hjA)
        · exact ⟨i, hiA, Sym2.mem_mk_left i j⟩
        · exact ⟨j, hjA, Sym2.mem_mk_right i j⟩
    rw [if_congr hiff rfl rfl, graphCutEdgeWeight_none]
    simp [e]
  let vi : {v : V // v ∈ e.1} := ⟨i, Sym2.mem_mk_left i j⟩
  let vj : {v : V // v ∈ e.1} := ⟨j, Sym2.mem_mk_right i j⟩
  have huniv : (Finset.univ : Finset {v : V // v ∈ e.1}) = {vi, vj} := by
    ext ⟨v, hv⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff, vi, vj]
    exact Sym2.mem_iff.mp hv
  have hne : vi ≠ vj := fun h ↦ hij (congrArg Subtype.val h)
  have hsome :
      (∑ v : {v : V // v ∈ e.1},
        if (⟨e, some v⟩ : GraphCutEdgeComp V) ∈ A.biUnion graphCutVertexComponents
        then graphCutEdgeWeight hs_symm lam ⟨e, some v⟩ else 0) =
      (if i ∈ A then (1 - 2 * lam) * s i j else 0) +
        (if j ∈ A then (1 - 2 * lam) * s i j else 0) := by
    rw [huniv, Finset.sum_pair hne]
    rw [if_congr (mem_biUnion_graphCutVertexComponents_some A e vi) rfl rfl,
      if_congr (mem_biUnion_graphCutVertexComponents_some A e vj) rfl rfl,
      graphCutEdgeWeight_some, graphCutEdgeWeight_some]
    simp [e, vi, vj]
  rw [hnone, hsome, graphCutEdgeContribution_def]
  ring

private lemma two_mul_sum_offDiag_sym2 [Fintype V] [DecidableEq V]
    {g : V → V → ℝ} (hg_symm : ∀ i j, g i j = g j i) :
    2 * (∑ e : {e : Sym2 V // ¬ e.IsDiag}, Sym2.lift ⟨g, hg_symm⟩ e.1) =
      ∑ p : {p : V × V // p.1 ≠ p.2}, g p.1.1 p.1.2 := by
  let φ : {p : V × V // p.1 ≠ p.2} → {e : Sym2 V // ¬ e.IsDiag} :=
    fun p ↦ ⟨s(p.1.1, p.1.2), by simpa [Sym2.mk_isDiag_iff] using p.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rcases e with ⟨e₀, he₀⟩
  induction e₀ using Sym2.ind with
  | _ i j =>
    have hij : i ≠ j := by simpa [Sym2.mk_isDiag_iff] using he₀
    let p₁ : {p : V × V // p.1 ≠ p.2} := ⟨(i, j), hij⟩
    let p₂ : {p : V × V // p.1 ≠ p.2} := ⟨(j, i), hij.symm⟩
    have hpne : p₁ ≠ p₂ := fun h ↦ hij (congrArg (fun q ↦ q.1.1) h)
    have hfib : Finset.univ.filter (fun p : {p : V × V // p.1 ≠ p.2} ↦ φ p = ⟨s(i, j), he₀⟩) =
        {p₁, p₂} := by
      ext ⟨⟨a, b⟩, hab⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq, φ, p₁, p₂, Sym2.eq, Sym2.rel_iff',
        Prod.swap_prod_mk]
    rw [hfib, Finset.sum_pair hpne]
    simp only [p₁, p₂, Sym2.lift_mk, hg_symm j i]
    ring

/-- **Exact undirected-edge 3-variable decomposition identity**: for any symmetric matrix $s : V
\to V \to \mathbb{R}$
with zero diagonal $s_{ii} = 0$, any $\lambda \in \mathbb{R}$, and any $A \subseteq V$, summing
`graphCutEdgeWeight hs_symm lam` over `A.biUnion graphCutVertexComponents` equals
`Optimization.graphCut s lam A`. -/
theorem sum_graphCutEdgeWeight_eq_graphCut [Fintype V] [DecidableEq V]
    {s : V → V → ℝ} (hs_symm : ∀ i j, s i j = s j i) (hs_diag : ∀ i, s i i = 0)
    (lam : ℝ) (A : Finset V) :
    ∑ c ∈ A.biUnion graphCutVertexComponents, graphCutEdgeWeight hs_symm lam c =
      graphCut s lam A := by
  have huniv : A.biUnion graphCutVertexComponents =
      Finset.univ ∩ A.biUnion graphCutVertexComponents := (Finset.univ_inter _).symm
  rw [huniv, ← Finset.sum_ite_mem Finset.univ (A.biUnion graphCutVertexComponents),
    Fintype.sum_sigma]
  have hsymm_contrib : ∀ i j : V,
      graphCutEdgeContribution s lam A i j = graphCutEdgeContribution s lam A j i := fun i j ↦ by
    rw [graphCutEdgeContribution_def, graphCutEdgeContribution_def, hs_symm i j,
      if_congr (or_comm (a := i ∈ A)) rfl rfl]
    ring
  have hedge : (∑ e : {e : Sym2 V // ¬ e.IsDiag}, ∑ slot : Option {v : V // v ∈ e.1},
      if (⟨e, slot⟩ : GraphCutEdgeComp V) ∈ A.biUnion graphCutVertexComponents
      then graphCutEdgeWeight hs_symm lam ⟨e, slot⟩ else 0) =
      ∑ e : {e : Sym2 V // ¬ e.IsDiag},
        Sym2.lift ⟨graphCutEdgeContribution s lam A, hsymm_contrib⟩ e.1 := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rcases e with ⟨e₀, he₀⟩
    induction e₀ using Sym2.ind with
    | _ i j =>
      have hij : i ≠ j := by simpa [Sym2.mk_isDiag_iff] using he₀
      simpa [Sym2.lift_mk] using sum_edge_slots_eq_contribution hs_symm lam A hij
  rw [hedge]
  have htwo := two_mul_sum_offDiag_sym2 hsymm_contrib
  have hpoint : ∀ i j : V,
      graphCutEdgeContribution s lam A i j =
        (if i ∈ A then s i j else 0) + (if j ∈ A then s i j else 0) -
          (if i ∈ A ∧ j ∈ A then 2 * lam * s i j else 0) := fun i j ↦ by
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · simp only [graphCutEdgeContribution_of_mem_of_mem s lam hi hj, hi, hj, and_self, ite_true]
      ring
    · simp only [graphCutEdgeContribution_of_mem_of_notMem s lam hi hj, hi, hj, and_false,
        ite_true, ite_false]
      ring
    · simp only [graphCutEdgeContribution_of_notMem_of_mem s lam hi hj, hi, hj, false_and,
        ite_true, ite_false]
      ring
    · simp [graphCutEdgeContribution_of_notMem_of_notMem s lam hi hj, hi, hj]
  have hoff_eq_all : (∑ p : {p : V × V // p.1 ≠ p.2},
      graphCutEdgeContribution s lam A p.1.1 p.1.2) =
      ∑ p : V × V, graphCutEdgeContribution s lam A p.1 p.2 := by
    have hbij : (∑ p : {p : V × V // p.1 ≠ p.2},
        graphCutEdgeContribution s lam A p.1.1 p.1.2) =
        ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ p.1 ≠ p.2),
          graphCutEdgeContribution s lam A p.1 p.2 := by
      refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
      · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩
      · intro p₁ _ p₂ _ h; exact Subtype.ext h
      · intro p hp
        exact ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hbij, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp [graphCutEdgeContribution_def, hs_diag i]
    · simp [hij]
  have hall : (∑ p : V × V, graphCutEdgeContribution s lam A p.1 p.2) =
      2 * graphCut s lam A := by
    simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ p : V × V, if p.1 ∈ A then s p.1 p.2 else 0) =
        ∑ i ∈ A, ∑ j : V, s i j := by
      rw [Fintype.sum_prod_type,
        show ∑ i ∈ A, ∑ j : V, s i j = ∑ i ∈ Finset.univ ∩ A, ∑ j : V, s i j by
          rw [Finset.univ_inter],
        ← Finset.sum_ite_mem Finset.univ A]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ A <;> simp [hi]
    have h2 : (∑ p : V × V, if p.2 ∈ A then s p.1 p.2 else 0) =
        ∑ i : V, ∑ j ∈ A, s i j := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show ∑ j ∈ A, s i j = ∑ j ∈ Finset.univ ∩ A, s i j by rw [Finset.univ_inter],
        ← Finset.sum_ite_mem Finset.univ A]
    have h3 : (∑ p : V × V, if p.1 ∈ A ∧ p.2 ∈ A then 2 * lam * s p.1 p.2 else 0) =
        2 * lam * ∑ i ∈ A, ∑ j ∈ A, s i j := by
      rw [Fintype.sum_prod_type,
        show ∑ i ∈ A, ∑ j ∈ A, s i j = ∑ i ∈ Finset.univ ∩ A, ∑ j ∈ A, s i j by
          rw [Finset.univ_inter],
        ← Finset.sum_ite_mem Finset.univ A, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ A
      · simp only [hi, true_and, ite_true,
          show ∑ j ∈ A, s i j = ∑ j ∈ Finset.univ ∩ A, s i j by rw [Finset.univ_inter],
          ← Finset.sum_ite_mem Finset.univ A, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j ∈ A <;> simp [hj]
      · simp [hi]
    have h12 : (∑ i ∈ A, ∑ j : V, s i j) = ∑ i : V, ∑ j ∈ A, s i j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ hs_symm i j
    rw [h1, h2, h3, h12, graphCut_def]
    ring
  linarith

/-- **Theorem 6 — Monotone graph-cut--like objective is
entropic for $\lambda \in [0, \tfrac{1}{2}]$**:
for any finite ground set $V$, symmetric nonnegative matrix $s : V \to V \to \mathbb{R}$ with
$s_{ii} = 0$, and parameter $\lambda \in [0, \tfrac{1}{2}]$, canonical `Optimization.graphCut s lam`
is an entropic rank function (`InformationTheory.IsEntropicRank`). -/
theorem isEntropicRank_graphCut [Fintype V] {s : V → V → ℝ}
    (hs_symm : ∀ i j, s i j = s j i) (hs_nonneg : ∀ i j, 0 ≤ s i j)
    (hs_diag : ∀ i, s i i = 0) {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1 / 2) :
    IsEntropicRank (graphCut s lam) := by
  classical
  have hent := isEntropicRank_biUnion_sum
    (graphCutEdgeWeight_nonneg hs_symm hs_nonneg hlam₀ hlam₁)
    (graphCutVertexComponents (V := V))
  have heq : (fun A : Finset V ↦
      ∑ c ∈ A.biUnion graphCutVertexComponents, graphCutEdgeWeight hs_symm lam c) =
      graphCut s lam :=
    funext (sum_graphCutEdgeWeight_eq_graphCut hs_symm hs_diag lam)
  rwa [heq] at hent

/-- Every monotone graph-cut--like objective with symmetric nonnegative weights, $s_{ii} = 0$, and
$\lambda \in [0, \tfrac{1}{2}]$ is a polymatroid rank function
(`InformationTheory.IsPolymatroidRank`). -/
theorem isPolymatroidRank_graphCut [Fintype V] [DecidableEq V]
    {s : V → V → ℝ} (hs_symm : ∀ i j, s i j = s j i) (hs_nonneg : ∀ i j, 0 ≤ s i j)
    (hs_diag : ∀ i, s i i = 0) {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1 / 2) :
    IsPolymatroidRank (graphCut s lam) :=
  (isEntropicRank_graphCut hs_symm hs_nonneg hs_diag hlam₀ hlam₁).isPolymatroidRank

end MonotoneGraphCut

/-! ### Parameter sharpness and concrete intended-domain witnesses -/

section SharpnessAndWitnesses

/-- Concrete symmetric off-diagonal adjacency matrix of $K_2$ on `Fin 2`. -/
def k2WeightMatrix (i j : Fin 2) : ℝ :=
  if i = j then 0 else 1

/-- Definitional unfolding of `k2WeightMatrix`. -/
lemma k2WeightMatrix_def (i j : Fin 2) :
    k2WeightMatrix i j = if i = j then 0 else 1 := by rfl

/-- `k2WeightMatrix` is symmetric. -/
lemma k2WeightMatrix_symm (i j : Fin 2) : k2WeightMatrix i j = k2WeightMatrix j i := by
  rw [k2WeightMatrix_def, k2WeightMatrix_def]
  by_cases h : i = j
  · subst h; rfl
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']

/-- `k2WeightMatrix` has nonnegative entries. -/
lemma k2WeightMatrix_nonneg (i j : Fin 2) : 0 ≤ k2WeightMatrix i j := by
  rw [k2WeightMatrix_def]; split_ifs <;> norm_num

/-- `k2WeightMatrix` has zero diagonal. -/
@[simp] lemma k2WeightMatrix_diag (i : Fin 2) : k2WeightMatrix i i = 0 := by
  simp [k2WeightMatrix_def]

/-- On $K_2$ (`Fin 2`), for $\lambda \in [0, \tfrac{1}{2}]$,
`Optimization.graphCut k2WeightMatrix lam` is entropic and evaluates to $1$ on singletons and
$2(1 - \lambda)$ on `Finset.univ`. -/
theorem isEntropicRank_k2_graphCut {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1 / 2) :
    IsEntropicRank (graphCut k2WeightMatrix lam) ∧
      graphCut k2WeightMatrix lam {0} = 1 ∧
      graphCut k2WeightMatrix lam Finset.univ = 2 * (1 - lam) := by
  refine ⟨isEntropicRank_graphCut k2WeightMatrix_symm k2WeightMatrix_nonneg
    k2WeightMatrix_diag hlam₀ hlam₁, ?_, ?_⟩
  · rw [graphCut_singleton k2WeightMatrix_symm k2WeightMatrix_diag, Fin.sum_univ_two]
    simp [k2WeightMatrix_def]
  · rw [graphCut_def]
    simp only [Fin.sum_univ_two, k2WeightMatrix_def]
    norm_num
    ring

/-- **Sharpness of monotonicity / entropicity on $K_2$**: for any $\lambda > 1$,
`Optimization.graphCut k2WeightMatrix lam` is not monotone and therefore not entropic
(`¬ IsEntropicRank`). -/
theorem not_isEntropicRank_graphCut_of_one_lt {lam : ℝ} (hlam : 1 < lam) :
    ¬ IsEntropicRank (graphCut k2WeightMatrix lam) := by
  intro hent
  have hpoly := hent.isPolymatroidRank
  have hle := hpoly.mono (Finset.subset_univ ({0} : Finset (Fin 2)))
  have h1 : graphCut k2WeightMatrix lam {0} = 1 := by
    rw [graphCut_singleton k2WeightMatrix_symm k2WeightMatrix_diag, Fin.sum_univ_two]
    simp [k2WeightMatrix_def]
  have h2 : graphCut k2WeightMatrix lam Finset.univ = 2 * (1 - lam) := by
    rw [graphCut_def]
    simp only [Fin.sum_univ_two, k2WeightMatrix_def]
    norm_num
    ring
  rw [h1, h2] at hle
  linarith

end SharpnessAndWitnesses

end Papers.arxiv_2601_12724

end
