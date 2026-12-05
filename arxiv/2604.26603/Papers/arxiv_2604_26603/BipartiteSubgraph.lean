module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sakshi Jain, Y. M. Borse, R. Barabde, "On
   main eigenvalues of zero-divisor graphs of reduced rings", arXiv:2604.26603,
   https://arxiv.org/abs/2604.26603v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2604_26603.ZeroDivisorQuotient

/-!
# Main Eigenvalues of the Induced Bipartite Subgraph of $\Gamma(\mathbb{F}_m^n)$

This module formalizes the induced bipartite subgraph $\Gamma'(R_n)$ of $\Gamma(\mathbb{F}_m^n)$
($m \ge 2$, $n \ge 2$) and its main spectrum.

## Main declarations

- `leftBipartiteSet`, `rightBipartiteSet`, and `bipartiteVertexSet`: the bipartite vertex parts
  $X_{*0} = \{a \in V(\Gamma(R_n)) \mid a_{n-1} \neq 0, a_n = 0\}$ and
  $X_{0*} = \{a \in V(\Gamma(R_n)) \mid a_{n-1} = 0, a_n \neq 0\}$ and total vertex count
  $2(m-1)m^{n-2}$.
- `bipartiteZeroDivisorSubgraph` and `isBipartite_bipartiteZeroDivisorSubgraph`: the induced
  subgraph $\Gamma'(R_n)$ and proof that it is bipartite with bipartition $(X_{*0}, X_{0*})$.
- `bipartiteZeroCoordPartition`, `quotientQ`, and `quotientQReal`: the induced equitable partition
  $\mathcal{D}' = \{D'_1, \dots, D'_{n-1}\}$, the $(n-1) \times (n-1)$ Pascal-type quotient matrix
  $Q[m, n]$, and proof of equitability (`isEquitablePartition_bipartiteZeroCoordPartition`).
- `walkMatrix_quotientQ_apply`: closed-form generalized Fibonacci entry formula
  $[W(Q)]_{i, k+1} = (m-1)^k F_{m,k}^{n-2} \gamma_{m,k}^{i-1}$.
- `det_walkMatrix_quotientQ` and `det_walkMatrix_quotientQ_ne_zero`: Vandermonde-diagonal
  factorization $W(Q) = V D$ and determinant product formula.
- `ncard_mainEigenvalues_bipartiteZeroDivisorSubgraph`: $\Gamma'(R_n)$ has exactly $n - 1$ main
  eigenvalues.
- `mainEigenvalues_bipartiteZeroDivisorSubgraph_eq_charpoly_roots`: the main eigenvalues of
  $\Gamma'(R_n)$ are precisely the eigenvalues of $Q[m, n]$, all of which are nonzero.

## Source correspondence

Corresponds to Section 5 (`\label{thm:Q-rank}` and surrounding items) of
`V2_Arxiv_Main_eigenvalues_of_ZDG_RR.tex` (`arXiv:2604.26603v2`):
- Vertex parts $X_{*0}, X_{0*}$ and size $2(m-1)m^{n-2}$ at L690–702: `leftBipartiteSet`,
  `rightBipartiteSet`, `bipartiteVertexSet`, `bipartiteZeroDivisorSubgraph`,
  `isBipartite_bipartiteZeroDivisorSubgraph`, `card_bipartiteVertexSet`.
- Quotient matrix $Q[m,n]$ definition at L704–713: `quotientQ`, `quotientQReal`,
  `quotientQ_two_four`, `quotientQ_three_four`, `isEquitablePartition_bipartiteZeroCoordPartition`.
- `\label{lem: entry of WQ}`: `walkMatrix_quotientQReal_apply`, `walkMatrix_quotientQ_apply`.
- `\label{thm:Q-rank}`: `ncard_mainEigenvalues_bipartiteZeroDivisorSubgraph`.
- Corollary at L841–850: `det_walkMatrix_quotientQ`.
- `\label{mainQcor}`: `mainEigenvalues_bipartiteZeroDivisorSubgraph_eq_charpoly_roots`.

## Formalization Notes

None.

All results are proved under standard Lean axioms.
-/

@[expose] public section

open scoped Polynomial Matrix

namespace Papers.arxiv_2604_26603

/-! ### 1. Bipartite Subgraph $\Gamma'(R_n)$ and Vertex Count -/

section BipartiteSubgraphDef

variable (F : Type*) [Field F]

/-- The left vertex part $X_{*0} = \{a \in V(\Gamma(\mathbb{F}_m^n)) \mid a_{n-1} \neq 0, a_n = 0\}$
(in 0-based indexing, coordinate `n - 2` is nonzero and coordinate `n - 1` is zero). -/
def leftBipartiteSet (n : ℕ) (hn : 2 ≤ n) : Set (Ring.nonZeroZeroDivisors (Fin n → F)) :=
  {a | a.1 ⟨n - 2, by omega⟩ ≠ 0 ∧ a.1 ⟨n - 1, by omega⟩ = 0}

/-- The right vertex part
$X_{0*} = \{a \in V(\Gamma(\mathbb{F}_m^n)) \mid a_{n-1} = 0, a_n \neq 0\}$
(in 0-based indexing, coordinate `n - 2` is zero and coordinate `n - 1` is nonzero). -/
def rightBipartiteSet (n : ℕ) (hn : 2 ≤ n) : Set (Ring.nonZeroZeroDivisors (Fin n → F)) :=
  {a | a.1 ⟨n - 2, by omega⟩ = 0 ∧ a.1 ⟨n - 1, by omega⟩ ≠ 0}

/-- The union $X_{*0} \cup X_{0*}$ spanning the induced bipartite subgraph $\Gamma'(R_n)$. -/
def bipartiteVertexSet (n : ℕ) (hn : 2 ≤ n) : Set (Ring.nonZeroZeroDivisors (Fin n → F)) :=
  leftBipartiteSet F n hn ∪ rightBipartiteSet F n hn

/-- The induced bipartite subgraph $\Gamma'(R_n)$ of $\Gamma(\mathbb{F}_m^n)$ on
$X_{*0} \cup X_{0*}$. -/
def bipartiteZeroDivisorSubgraph (n : ℕ) (hn : 2 ≤ n) :
    SimpleGraph (bipartiteVertexSet F n hn) :=
  (SimpleGraph.zeroDivisorGraph (Fin n → F)).induce (bipartiteVertexSet F n hn)

variable {F}

@[simp, grind =]
theorem mem_leftBipartiteSet_iff {n : ℕ} {hn : 2 ≤ n}
    {a : Ring.nonZeroZeroDivisors (Fin n → F)} :
    a ∈ leftBipartiteSet F n hn ↔
      a.1 ⟨n - 2, by omega⟩ ≠ 0 ∧ a.1 ⟨n - 1, by omega⟩ = 0 := Iff.rfl

@[simp, grind =]
theorem mem_rightBipartiteSet_iff {n : ℕ} {hn : 2 ≤ n}
    {a : Ring.nonZeroZeroDivisors (Fin n → F)} :
    a ∈ rightBipartiteSet F n hn ↔
      a.1 ⟨n - 2, by omega⟩ = 0 ∧ a.1 ⟨n - 1, by omega⟩ ≠ 0 := Iff.rfl

@[simp, grind =]
theorem mem_bipartiteVertexSet_iff {n : ℕ} {hn : 2 ≤ n}
    {a : Ring.nonZeroZeroDivisors (Fin n → F)} :
    a ∈ bipartiteVertexSet F n hn ↔
      a ∈ leftBipartiteSet F n hn ∨ a ∈ rightBipartiteSet F n hn := Iff.rfl

/-- Definitional unfolding of `bipartiteZeroDivisorSubgraph`. -/
theorem bipartiteZeroDivisorSubgraph_def (n : ℕ) (hn : 2 ≤ n) :
    bipartiteZeroDivisorSubgraph F n hn =
      (SimpleGraph.zeroDivisorGraph (Fin n → F)).induce (bipartiteVertexSet F n hn) := rfl

@[simp, grind =]
theorem bipartiteZeroDivisorSubgraph_adj {n : ℕ} {hn : 2 ≤ n}
    {u v : bipartiteVertexSet F n hn} :
    (bipartiteZeroDivisorSubgraph F n hn).Adj u v ↔
      (SimpleGraph.zeroDivisorGraph (Fin n → F)).Adj u.1 v.1 := Iff.rfl

/-- Decidability of adjacency in `bipartiteZeroDivisorSubgraph`. -/
scoped instance instDecidableRelBipartiteZeroDivisorSubgraphAdj
    [DecidableEq F] (n : ℕ) (hn : 2 ≤ n) :
    DecidableRel (bipartiteZeroDivisorSubgraph F n hn).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable ((SimpleGraph.zeroDivisorGraph (Fin n → F)).Adj _ _))

/-- Decidability of membership in `leftBipartiteSet`. -/
scoped instance instDecidableMemLeftBipartiteSet
    [DecidableEq F] (n : ℕ) (hn : 2 ≤ n) :
    DecidablePred (· ∈ leftBipartiteSet F n hn) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Decidability of membership in `rightBipartiteSet`. -/
scoped instance instDecidableMemRightBipartiteSet
    [DecidableEq F] (n : ℕ) (hn : 2 ≤ n) :
    DecidablePred (· ∈ rightBipartiteSet F n hn) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Decidability of membership in `bipartiteVertexSet`. -/
scoped instance instDecidableMemBipartiteVertexSet
    [DecidableEq F] (n : ℕ) (hn : 2 ≤ n) :
    DecidablePred (· ∈ bipartiteVertexSet F n hn) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- The sets $X_{*0}$ and $X_{0*}$ are disjoint. -/
theorem disjoint_leftBipartiteSet_rightBipartiteSet (n : ℕ) (hn : 2 ≤ n) :
    Disjoint (leftBipartiteSet F n hn) (rightBipartiteSet F n hn) :=
  Set.disjoint_left.mpr fun _ hl hr ↦ hl.1 hr.1

/-- No two vertices in $X_{*0}$ are adjacent in $\Gamma(\mathbb{F}_m^n)$. -/
theorem not_adj_of_mem_leftBipartiteSet {n : ℕ} {hn : 2 ≤ n}
    {a b : Ring.nonZeroZeroDivisors (Fin n → F)}
    (ha : a ∈ leftBipartiteSet F n hn) (hb : b ∈ leftBipartiteSet F n hn) :
    ¬ (SimpleGraph.zeroDivisorGraph (Fin n → F)).Adj a b := by
  rw [SimpleGraph.zeroDivisorGraph_adj]
  rintro ⟨_, hmul⟩
  have hcoord : a.1 ⟨n - 2, by omega⟩ * b.1 ⟨n - 2, by omega⟩ = 0 :=
    congrFun hmul ⟨n - 2, by omega⟩
  exact mul_ne_zero ha.1 hb.1 hcoord

/-- No two vertices in $X_{0*}$ are adjacent in $\Gamma(\mathbb{F}_m^n)$. -/
theorem not_adj_of_mem_rightBipartiteSet {n : ℕ} {hn : 2 ≤ n}
    {a b : Ring.nonZeroZeroDivisors (Fin n → F)}
    (ha : a ∈ rightBipartiteSet F n hn) (hb : b ∈ rightBipartiteSet F n hn) :
    ¬ (SimpleGraph.zeroDivisorGraph (Fin n → F)).Adj a b := by
  rw [SimpleGraph.zeroDivisorGraph_adj]
  rintro ⟨_, hmul⟩
  have hcoord : a.1 ⟨n - 1, by omega⟩ * b.1 ⟨n - 1, by omega⟩ = 0 :=
    congrFun hmul ⟨n - 1, by omega⟩
  exact mul_ne_zero ha.2 hb.2 hcoord

/-- The induced subgraph $\Gamma'(R_n)$ is bipartite with bipartition $(X_{*0}, X_{0*})$. -/
theorem isBipartite_bipartiteZeroDivisorSubgraph (n : ℕ) (hn : 2 ≤ n) :
    (bipartiteZeroDivisorSubgraph F n hn).IsBipartite := by
  classical
  refine ⟨SimpleGraph.Coloring.mk (fun v ↦ if v.1 ∈ leftBipartiteSet F n hn then (0 : Fin 2) else 1)
    ?_⟩
  intro u v hadj
  change (SimpleGraph.zeroDivisorGraph (Fin n → F)).Adj u.1 v.1 at hadj
  rcases u.2 with hu | hu <;> rcases v.2 with hv | hv
  · exact absurd hadj (not_adj_of_mem_leftBipartiteSet hu hv)
  · have hv' : v.1 ∉ leftBipartiteSet F n hn :=
      Set.disjoint_right.mp (disjoint_leftBipartiteSet_rightBipartiteSet n hn) hv
    simp [hu, hv']
  · have hu' : u.1 ∉ leftBipartiteSet F n hn :=
      Set.disjoint_right.mp (disjoint_leftBipartiteSet_rightBipartiteSet n hn) hu
    simp [hu', hv]
  · exact absurd hadj (not_adj_of_mem_rightBipartiteSet hu hv)

end BipartiteSubgraphDef

section BipartiteSubgraphCard

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- $|X_{*0}| = (m - 1) m^{n - 2}$. -/
theorem card_leftBipartiteSet (n : ℕ) (hn : 2 ≤ n) :
    Fintype.card (leftBipartiteSet F n hn) = (Fintype.card F - 1) * Fintype.card F ^ (n - 2) := by
  let e : leftBipartiteSet F n hn ≃ {c : F // c ≠ 0} × (Fin (n - 2) → F) :=
    { toFun := fun a ↦
        (⟨a.1.1 ⟨n - 2, by omega⟩, a.2.1⟩, fun r : Fin (n - 2) ↦ a.1.1 ⟨r.1, by omega⟩)
      invFun := fun p ↦
        ⟨⟨fun idx : Fin n ↦
            if h : idx.1 < n - 2 then p.2 ⟨idx.1, h⟩
            else if idx.1 = n - 2 then p.1.1
            else 0, by
          rw [mem_nonZeroZeroDivisors_pi_iff]
          refine ⟨⟨⟨n - 2, by omega⟩, ?_⟩, ⟨⟨n - 1, by omega⟩, ?_⟩⟩
          · dsimp only
            split_ifs
            · omega
            · exact p.1.2
            · omega
          · dsimp only
            split_ifs
            · omega
            · omega
            · rfl⟩, by
          constructor
          · dsimp only
            split_ifs
            · omega
            · exact p.1.2
            · omega
          · dsimp only
            split_ifs
            · omega
            · omega
            · rfl⟩
      left_inv := fun a ↦ by
        ext idx
        dsimp only
        split_ifs with h1 h2
        · rfl
        · exact congrArg a.1.1 (Fin.ext h2.symm)
        · have hidxlt := idx.isLt
          have hidx : idx = ⟨n - 1, by omega⟩ := Fin.ext (show idx.1 = n - 1 by omega)
          rw [hidx, a.2.2]
      right_inv := fun p ↦ by
        ext
        · dsimp only
          split_ifs
          · omega
          · rfl
          · omega
        · rename_i r
          have hrlt := r.isLt
          dsimp only
          exact dite_eq_left hrlt }
  have hcard_ne : Fintype.card {c : F // c ≠ 0} = Fintype.card F - 1 := by
    rw [Fintype.card_subtype_compl (fun c : F ↦ c = 0), Fintype.card_subtype_eq]
  rw [Fintype.card_congr e, Fintype.card_prod, hcard_ne, Fintype.card_fun, Fintype.card_fin]

/-- $|X_{0*}| = (m - 1) m^{n - 2}$. -/
theorem card_rightBipartiteSet (n : ℕ) (hn : 2 ≤ n) :
    Fintype.card (rightBipartiteSet F n hn) = (Fintype.card F - 1) * Fintype.card F ^ (n - 2) := by
  let swap : (Fin n → F) ≃ (Fin n → F) :=
    Equiv.piCongrLeft' (fun _ ↦ F) (Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩)
  have hmem : ∀ a : Ring.nonZeroZeroDivisors (Fin n → F),
      swap a.1 ∈ Ring.nonZeroZeroDivisors (Fin n → F) := fun a ↦ by
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := mem_nonZeroZeroDivisors_pi_iff.mp a.2
    rw [mem_nonZeroZeroDivisors_pi_iff]
    refine ⟨⟨Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ p, ?_⟩,
      ⟨Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ q, ?_⟩⟩
    · simpa [swap] using hp
    · simpa [swap] using hq
  let e : rightBipartiteSet F n hn ≃ leftBipartiteSet F n hn :=
    { toFun := fun a ↦ ⟨⟨swap a.1.1, hmem a.1⟩, by
        refine ⟨?_, ?_⟩
        · simpa [swap, Equiv.piCongrLeft'_apply, Equiv.swap_apply_left] using a.2.2
        · simpa [swap, Equiv.piCongrLeft'_apply, Equiv.swap_apply_right] using a.2.1⟩
      invFun := fun a ↦ ⟨⟨swap a.1.1, hmem a.1⟩, by
        refine ⟨?_, ?_⟩
        · simpa [swap, Equiv.piCongrLeft'_apply, Equiv.swap_apply_left] using a.2.2
        · simpa [swap, Equiv.piCongrLeft'_apply, Equiv.swap_apply_right] using a.2.1⟩
      left_inv := fun a ↦ by
        ext idx
        simp [swap]
      right_inv := fun a ↦ by
        ext idx
        simp [swap] }
  rw [Fintype.card_congr e, card_leftBipartiteSet n hn]

/-- The induced bipartite subgraph $\Gamma'(R_n)$ has $2(m - 1)m^{n - 2}$ vertices. -/
theorem card_bipartiteVertexSet (n : ℕ) (hn : 2 ≤ n) :
    Fintype.card (bipartiteVertexSet F n hn) =
      2 * (Fintype.card F - 1) * Fintype.card F ^ (n - 2) := by
  classical
  have huniv :
      (Finset.univ : Finset (bipartiteVertexSet F n hn)) =
        (Finset.univ.filter fun v : bipartiteVertexSet F n hn ↦
            v.1 ∈ leftBipartiteSet F n hn) ∪
          (Finset.univ.filter fun v : bipartiteVertexSet F n hn ↦
            v.1 ∈ rightBipartiteSet F n hn) := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact v.2
  have hdisj : Disjoint
      (Finset.univ.filter fun v : bipartiteVertexSet F n hn ↦ v.1 ∈ leftBipartiteSet F n hn)
      (Finset.univ.filter fun v : bipartiteVertexSet F n hn ↦ v.1 ∈ rightBipartiteSet F n hn) := by
    rw [Finset.disjoint_left]
    intro v hl hr
    exact Set.disjoint_left.mp (disjoint_leftBipartiteSet_rightBipartiteSet n hn)
      (Finset.mem_filter.mp hl).2 (Finset.mem_filter.mp hr).2
  have hcardL :
      (Finset.univ.filter fun v : bipartiteVertexSet F n hn ↦
          v.1 ∈ leftBipartiteSet F n hn).card = Fintype.card (leftBipartiteSet F n hn) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x ↦ ⟨⟨x.1, Or.inl x.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun x ↦ by ext; rfl
        right_inv := fun x ↦ by ext; rfl }
  have hcardR :
      (Finset.univ.filter fun v : bipartiteVertexSet F n hn ↦
          v.1 ∈ rightBipartiteSet F n hn).card = Fintype.card (rightBipartiteSet F n hn) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x ↦ ⟨⟨x.1, Or.inr x.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun x ↦ by ext; rfl
        right_inv := fun x ↦ by ext; rfl }
  rw [← Finset.card_univ, huniv, Finset.card_union_of_disjoint hdisj, hcardL, hcardR,
    card_leftBipartiteSet n hn, card_rightBipartiteSet n hn]
  ring

end BipartiteSubgraphCard

/-! ### 2. Induced Equitable Partition $\mathcal{D}'$ and Quotient Matrix $Q[m, n]$ -/

section QuotientQ

/-- The $(n-1) \times (n-1)$ Pascal-type quotient matrix $Q[\alpha, n]$ over $\mathbb{R}$ with
$(i, j)$-entry $\binom{i}{n-(j+1)-1}(\alpha - 1)^{n-(j+1)}$ for $(i+1)+(j+1) \ge n$ and $0$
otherwise (indexed by `i, j : Fin (n - 1)`). -/
def quotientQReal (α : ℝ) (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  Matrix.of fun i j : Fin (n - 1) ↦
    if n ≤ (i.1 + 1) + (j.1 + 1) then
      (i.1.choose (n - (j.1 + 1) - 1) : ℝ) * (α - 1) ^ (n - (j.1 + 1))
    else 0

/-- The $(n-1) \times (n-1)$ Pascal-type quotient matrix $Q[m, n]$ of the induced bipartite
subgraph $\Gamma'(R_n)$. -/
def quotientQ (m n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  Matrix.of fun i j : Fin (n - 1) ↦
    if n ≤ (i.1 + 1) + (j.1 + 1) then
      ((i.1.choose (n - (j.1 + 1) - 1) * (m - 1) ^ (n - (j.1 + 1)) : ℕ) : ℝ)
    else 0

/-- Definitional unfolding of `quotientQReal`. -/
theorem quotientQReal_def (α : ℝ) (n : ℕ) :
    quotientQReal α n = Matrix.of fun i j : Fin (n - 1) ↦
      if n ≤ (i.1 + 1) + (j.1 + 1) then
        (i.1.choose (n - (j.1 + 1) - 1) : ℝ) * (α - 1) ^ (n - (j.1 + 1))
      else 0 := rfl

/-- Entrywise evaluation of `quotientQReal`. -/
theorem quotientQReal_apply (α : ℝ) (n : ℕ) (i j : Fin (n - 1)) :
    quotientQReal α n i j =
      if n ≤ (i.1 + 1) + (j.1 + 1) then
        (i.1.choose (n - (j.1 + 1) - 1) : ℝ) * (α - 1) ^ (n - (j.1 + 1))
      else 0 := rfl

/-- Definitional unfolding of `quotientQ`. -/
theorem quotientQ_def (m n : ℕ) :
    quotientQ m n = Matrix.of fun i j : Fin (n - 1) ↦
      if n ≤ (i.1 + 1) + (j.1 + 1) then
        ((i.1.choose (n - (j.1 + 1) - 1) * (m - 1) ^ (n - (j.1 + 1)) : ℕ) : ℝ)
      else 0 := rfl

/-- Entrywise evaluation of `quotientQ`. -/
theorem quotientQ_apply (m n : ℕ) (i j : Fin (n - 1)) :
    quotientQ m n i j =
      if n ≤ (i.1 + 1) + (j.1 + 1) then
        ((i.1.choose (n - (j.1 + 1) - 1) * (m - 1) ^ (n - (j.1 + 1)) : ℕ) : ℝ)
      else 0 := rfl

theorem quotientQ_eq_quotientQReal {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    quotientQ m n = quotientQReal (m : ℝ) n := by
  ext i j
  simp only [quotientQ_apply, quotientQReal_apply]
  split_ifs with h
  · push_cast [Nat.cast_sub hm]
    rfl
  · rfl

@[simp]
theorem quotientQReal_apply_eq_choose (α : ℝ) (n : ℕ) (i j : Fin (n - 1)) :
    quotientQReal α n i j =
      (i.1.choose (n - (j.1 + 1) - 1) : ℝ) * (α - 1) ^ (n - (j.1 + 1)) := by
  rw [quotientQReal_apply]
  split_ifs with h
  · rfl
  · have hlt : i.1 < n - (j.1 + 1) - 1 := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]

/-- Concrete matrix verification for $Q[2, 4]$. -/
theorem quotientQ_two_four :
    quotientQ 2 4 = Matrix.of fun i j : Fin 3 ↦
      match i.1, j.1 with
      | 0, 2 => 1
      | 1, 1 => 1
      | 1, 2 => 1
      | 2, 0 => 1
      | 2, 1 => 2
      | 2, 2 => 1
      | _, _ => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quotientQ_apply]

/-- Concrete matrix verification for $Q[3, 4]$. -/
theorem quotientQ_three_four :
    quotientQ 3 4 = Matrix.of fun i j : Fin 3 ↦
      match i.1, j.1 with
      | 0, 2 => 2
      | 1, 1 => 4
      | 1, 2 => 2
      | 2, 0 => 8
      | 2, 1 => 8
      | 2, 2 => 2
      | _, _ => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quotientQ_apply]

end QuotientQ

section BipartitePartitionBasic

variable {F : Type*} [Field F] [DecidableEq F]

/-- The induced zero-coordinate partition $\mathcal{D}'$ on the vertices of $\Gamma'(R_n)$. -/
def bipartiteZeroCoordPartition {n : ℕ} {hn : 2 ≤ n}
    (v : bipartiteVertexSet F n hn) : Fin (n - 1) :=
  zeroCoordPartition v.1

@[simp, grind =]
theorem bipartiteZeroCoordPartition_apply {n : ℕ} {hn : 2 ≤ n}
    (v : bipartiteVertexSet F n hn) :
    bipartiteZeroCoordPartition v = zeroCoordPartition v.1 := rfl

/-- For `2 ≤ n`, the induced partition `bipartiteZeroCoordPartition` is surjective onto
`Fin (n - 1)`. -/
theorem surjective_bipartiteZeroCoordPartition {n : ℕ} (hn : 2 ≤ n) :
    Function.Surjective (bipartiteZeroCoordPartition (F := F) (hn := hn)) := by
  intro i
  have hi : i.1 < n - 1 := i.isLt
  let a : Fin n → F := fun idx ↦
    if idx.1 < i.1 then 0
    else if idx.1 < n - 1 then 1
    else 0
  have ha_left_cond : a ⟨n - 2, by omega⟩ ≠ 0 ∧ a ⟨n - 1, by omega⟩ = 0 := by
    refine ⟨?_, ?_⟩
    · dsimp only [a]
      split_ifs
      · omega
      · exact one_ne_zero
      · omega
    · dsimp only [a]
      split_ifs
      · omega
      · omega
      · rfl
  have ha_mem : a ∈ Ring.nonZeroZeroDivisors (Fin n → F) := by
    rw [mem_nonZeroZeroDivisors_pi_iff]
    exact ⟨⟨⟨n - 2, by omega⟩, ha_left_cond.1⟩, ⟨⟨n - 1, by omega⟩, ha_left_cond.2⟩⟩
  have ha_left : ⟨a, ha_mem⟩ ∈ leftBipartiteSet F n hn := ha_left_cond
  have hzero : Finset.univ.filter (fun idx : Fin n ↦ a idx = 0) =
      Finset.univ.filter (fun idx : Fin n ↦ idx.1 < i.1 ∨ idx.1 = n - 1) := by
    ext idx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, a]
    split_ifs with h1 h2
    · simp [h1]
    · simp [h1, show idx.1 ≠ n - 1 by omega]
    · have heq : idx.1 = n - 1 := by omega
      simp [heq]
  have hcard : zeroCoordCount ⟨a, ha_mem⟩ = i.1 + 1 := by
    rw [zeroCoordCount_def, hzero]
    have hunion :
        (Finset.univ.filter fun idx : Fin n ↦ idx.1 < i.1 ∨ idx.1 = n - 1) =
          (Finset.univ.filter fun idx : Fin n ↦ idx.1 < i.1) ∪ {⟨n - 1, by omega⟩} := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton, Fin.ext_iff]
    have hdisj : Disjoint (Finset.univ.filter fun idx : Fin n ↦ idx.1 < i.1)
        ({⟨n - 1, by omega⟩} : Finset (Fin n)) := by
      rw [Finset.disjoint_singleton_right]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hlt_card : (Finset.univ.filter fun idx : Fin n ↦ idx.1 < i.1).card = i.1 := by
      have hbij : (Finset.univ.filter fun idx : Fin n ↦ idx.1 < i.1).card =
          (Finset.range i.1).card :=
        Finset.card_bij (fun idx _ ↦ idx.1)
          (fun idx hidx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hidx).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
      rw [hbij, Finset.card_range]
    rw [hunion, Finset.card_union_of_disjoint hdisj, hlt_card, Finset.card_singleton]
  refine ⟨⟨⟨a, ha_mem⟩, Or.inl ha_left⟩, ?_⟩
  exact (zeroCoordCount_eq_iff_zeroCoordPartition_eq ⟨a, ha_mem⟩ i).mp hcard

end BipartitePartitionBasic

section BipartiteEquitable

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma bipartite_neighbor_count_left {n : ℕ} {hn : 2 ≤ n}
    {a : Ring.nonZeroZeroDivisors (Fin n → F)} (ha : a ∈ leftBipartiteSet F n hn)
    (j : Fin (n - 1)) :
    (Finset.univ.filter fun w : bipartiteVertexSet F n hn ↦
        bipartiteZeroCoordPartition w = j ∧
          (bipartiteZeroDivisorSubgraph F n hn).Adj ⟨a, Or.inl ha⟩ w).card =
      (((zeroCoordPartition a).1.choose (n - (j.1 + 1) - 1) *
        (Fintype.card F - 1) ^ (n - (j.1 + 1)) : ℕ) : ℕ) := by
  let Z₀ : Finset (Fin (n - 2)) :=
    Finset.univ.filter fun r : Fin (n - 2) ↦ a.1 ⟨r.1, by omega⟩ = 0
  have hZ₀_card : Z₀.card = (zeroCoordPartition a).1 := by
    have hsplit :
        (Finset.univ.filter fun idx : Fin n ↦ a.1 idx = 0) =
          (Z₀.image fun r : Fin (n - 2) ↦ (⟨r.1, by omega⟩ : Fin n)) ∪ {⟨n - 1, by omega⟩} := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image, Finset.mem_singleton, Z₀, Fin.ext_iff]
      constructor
      · intro h0
        by_cases hlt : idx.1 < n - 2
        · exact Or.inl ⟨⟨idx.1, hlt⟩, h0, rfl⟩
        · by_cases heq : idx.1 = n - 2
          · exfalso
            have hidx : idx = ⟨n - 2, by omega⟩ := Fin.ext heq
            exact ha.1 (hidx ▸ h0)
          · exact Or.inr (by omega)
      · rintro (⟨r, hr, heq⟩ | heq)
        · have : (⟨r.1, by omega⟩ : Fin n) = idx := Fin.ext heq
          rwa [← this]
        · have hidx : idx = ⟨n - 1, by omega⟩ := Fin.ext heq
          rw [hidx, ha.2]
    have hdisj : Disjoint (Z₀.image fun r : Fin (n - 2) ↦ (⟨r.1, by omega⟩ : Fin n))
        ({⟨n - 1, by omega⟩} : Finset (Fin n)) := by
      rw [Finset.disjoint_singleton_right, Finset.mem_image]
      rintro ⟨r, _, h⟩
      have := congrArg Fin.val h
      dsimp only at this
      omega
    have hc : zeroCoordCount a = Z₀.card + 1 := by
      rw [zeroCoordCount_def, hsplit, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective
          (f := fun r : Fin (n - 2) ↦ (⟨r.1, by omega⟩ : Fin n)) _
          (fun _ _ h ↦ Fin.ext (congrArg (Fin.val (n := n)) h)),
        Finset.card_singleton]
    rw [zeroCoordPartition_val]
    omega
  have hZ₀c_card : Z₀ᶜ.card = n - 2 - (zeroCoordPartition a).1 := by
    rw [Finset.card_compl, Fintype.card_fin, hZ₀_card]
  by_cases hsum : n ≤ ((zeroCoordPartition a).1 + 1) + (j.1 + 1)
  · let Fam := (Z₀.powersetCard (j.1 - (n - 2 - (zeroCoordPartition a).1))).image
      fun T : Finset (Fin (n - 2)) ↦ Z₀ᶜ ∪ T
    let Target := Fam.biUnion fun S : Finset (Fin (n - 2)) ↦
      Finset.univ.filter fun g : Fin (n - 2) → F ↦
        (Finset.univ.filter fun r : Fin (n - 2) ↦ g r = 0) = S
    have hmemTarget : ∀ g : Fin (n - 2) → F, g ∈ Target ↔
        Z₀ᶜ ⊆ (Finset.univ.filter fun r : Fin (n - 2) ↦ g r = 0) ∧
          (Finset.univ.filter fun r : Fin (n - 2) ↦ g r = 0).card = j.1 := fun g ↦ by
      simp only [Target, Fam, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powersetCard,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨S, ⟨T, ⟨hTZ, hTc⟩, rfl⟩, hSg⟩
        rw [hSg]
        refine ⟨Finset.subset_union_left, ?_⟩
        have hdisj : Disjoint Z₀ᶜ T := Finset.disjoint_left.mpr fun r hr₁ hr₂ ↦
          (Finset.mem_compl.mp hr₁) (hTZ hr₂)
        rw [Finset.card_union_of_disjoint hdisj, hZ₀c_card, hTc]
        have ha_lt := (zeroCoordPartition a).isLt
        omega
      · rintro ⟨hsub, hcard⟩
        let S := Finset.univ.filter fun r : Fin (n - 2) ↦ g r = 0
        refine ⟨S, ⟨S ∩ Z₀, ⟨Finset.inter_subset_right, ?_⟩, ?_⟩, rfl⟩
        · have hunion : Z₀ᶜ ∪ (S ∩ Z₀) = S := by
            ext r
            simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_inter]
            by_cases hrZ : r ∈ Z₀
            · simp [hrZ]
            · simpa [hrZ, S] using hsub (Finset.mem_compl.mpr hrZ)
          have hdisj : Disjoint Z₀ᶜ (S ∩ Z₀) := Finset.disjoint_left.mpr fun r hr₁ hr₂ ↦
            (Finset.mem_compl.mp hr₁) (Finset.mem_inter.mp hr₂).2
          have hc := congrArg Finset.card hunion
          rw [Finset.card_union_of_disjoint hdisj, hZ₀c_card] at hc
          change S.card = j.1 at hcard
          rw [hcard] at hc
          have ha_lt := (zeroCoordPartition a).isLt
          omega
        · ext r
          simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_inter]
          by_cases hrZ : r ∈ Z₀
          · simp [hrZ]
          · simpa [hrZ, S] using hsub (Finset.mem_compl.mpr hrZ)
    let Lift := Target ×ˢ (Finset.univ.filter fun c : F ↦ c ≠ 0)
    have hbij :
        (Finset.univ.filter fun w : bipartiteVertexSet F n hn ↦
            bipartiteZeroCoordPartition w = j ∧
              (bipartiteZeroDivisorSubgraph F n hn).Adj ⟨a, Or.inl ha⟩ w).card =
          Lift.card := by
      refine Finset.card_bij
        (fun w _ ↦ ((fun r : Fin (n - 2) ↦ w.1.1 ⟨r.1, by omega⟩), w.1.1 ⟨n - 1, by omega⟩))
        (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ h ↦ ?_) (fun p hp ↦ ?_)
      · obtain ⟨hj, hadj⟩ := (Finset.mem_filter.mp hw).2
        change (SimpleGraph.zeroDivisorGraph (Fin n → F)).Adj a w.1 at hadj
        have hwR : w.1 ∈ rightBipartiteSet F n hn := by
          rcases w.2 with hwL | hwR
          · exact absurd hadj (not_adj_of_mem_leftBipartiteSet ha hwL)
          · exact hwR
        rw [Finset.mem_product, hmemTarget, Finset.mem_filter]
        refine ⟨⟨fun r hr ↦ ?_, ?_⟩, Finset.mem_univ _, hwR.2⟩
        · have hr0 : a.1 ⟨r.1, by omega⟩ ≠ 0 := by
            simpa [Z₀] using hr
          have hmul := congrFun (SimpleGraph.zeroDivisorGraph_adj.mp hadj).2 ⟨r.1, by omega⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, (mul_eq_zero.mp hmul).resolve_left hr0⟩
        · have hsplit :
              (Finset.univ.filter fun idx : Fin n ↦ w.1.1 idx = 0) =
                ((Finset.univ.filter fun r : Fin (n - 2) ↦ w.1.1 ⟨r.1, by omega⟩ = 0).image
                  fun r : Fin (n - 2) ↦ (⟨r.1, by omega⟩ : Fin n)) ∪ {⟨n - 2, by omega⟩} := by
            ext idx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_image, Finset.mem_singleton, Fin.ext_iff]
            constructor
            · intro h0
              by_cases hlt : idx.1 < n - 2
              · exact Or.inl ⟨⟨idx.1, hlt⟩, h0, rfl⟩
              · by_cases heq : idx.1 = n - 2
                · exact Or.inr heq
                · exfalso
                  have hidxlt := idx.isLt
                  have hidx : idx = ⟨n - 1, by omega⟩ := Fin.ext (show idx.1 = n - 1 by omega)
                  exact hwR.2 (hidx ▸ h0)
            · rintro (⟨r, hr, heq⟩ | heq)
              · have : (⟨r.1, by omega⟩ : Fin n) = idx := Fin.ext heq
                rwa [← this]
              · have hidx : idx = ⟨n - 2, by omega⟩ := Fin.ext heq
                rw [hidx, hwR.1]
          have hdisj :
              Disjoint
                ((Finset.univ.filter fun r : Fin (n - 2) ↦ w.1.1 ⟨r.1, by omega⟩ = 0).image
                  fun r : Fin (n - 2) ↦ (⟨r.1, by omega⟩ : Fin n))
                ({⟨n - 2, by omega⟩} : Finset (Fin n)) := by
            rw [Finset.disjoint_singleton_right, Finset.mem_image]
            rintro ⟨r, _, h⟩
            have := congrArg Fin.val h
            dsimp only at this
            omega
          have hc := (zeroCoordCount_eq_iff_zeroCoordPartition_eq w.1 j).mpr hj
          rw [zeroCoordCount_def, hsplit, Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective
              (f := fun r : Fin (n - 2) ↦ (⟨r.1, by omega⟩ : Fin n)) _
              (fun _ _ h ↦ Fin.ext (congrArg (Fin.val (n := n)) h)),
            Finset.card_singleton] at hc
          dsimp only
          omega
      · obtain ⟨_, hadj₁⟩ := (Finset.mem_filter.mp hw₁).2
        obtain ⟨_, hadj₂⟩ := (Finset.mem_filter.mp hw₂).2
        change (SimpleGraph.zeroDivisorGraph (Fin n → F)).Adj a w₁.1 at hadj₁
        change (SimpleGraph.zeroDivisorGraph (Fin n → F)).Adj a w₂.1 at hadj₂
        have hw₁R : w₁.1 ∈ rightBipartiteSet F n hn := by
          rcases w₁.2 with hwL | hwR
          · exact absurd hadj₁ (not_adj_of_mem_leftBipartiteSet ha hwL)
          · exact hwR
        have hw₂R : w₂.1 ∈ rightBipartiteSet F n hn := by
          rcases w₂.2 with hwL | hwR
          · exact absurd hadj₂ (not_adj_of_mem_leftBipartiteSet ha hwL)
          · exact hwR
        have hfst : ∀ r : Fin (n - 2), w₁.1.1 ⟨r.1, by omega⟩ = w₂.1.1 ⟨r.1, by omega⟩ :=
          congrFun (Prod.mk.inj h).1
        have hsnd : w₁.1.1 ⟨n - 1, by omega⟩ = w₂.1.1 ⟨n - 1, by omega⟩ := (Prod.mk.inj h).2
        ext idx
        by_cases hlt : idx.1 < n - 2
        · exact hfst ⟨idx.1, hlt⟩
        · by_cases heq : idx.1 = n - 2
          · have hidx : idx = ⟨n - 2, by omega⟩ := Fin.ext heq
            rw [hidx, hw₁R.1, hw₂R.1]
          · have hidxlt := idx.isLt
            have hidx : idx = ⟨n - 1, by omega⟩ := Fin.ext (show idx.1 = n - 1 by omega)
            rw [hidx, hsnd]
      · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        obtain ⟨hsub, hcard⟩ := (hmemTarget p.1).mp hp1
        have hc0 : p.2 ≠ 0 := (Finset.mem_filter.mp hp2).2
        let b : Fin n → F := fun idx ↦
          if h : idx.1 < n - 2 then p.1 ⟨idx.1, h⟩
          else if idx.1 = n - 2 then 0
          else p.2
        have hb_right_cond : b ⟨n - 2, by omega⟩ = 0 ∧ b ⟨n - 1, by omega⟩ ≠ 0 := by
          refine ⟨?_, ?_⟩
          · dsimp only [b]
            split_ifs
            · omega
            · rfl
            · omega
          · dsimp only [b]
            split_ifs
            · omega
            · omega
            · exact hc0
        have hb_mem : b ∈ Ring.nonZeroZeroDivisors (Fin n → F) := by
          rw [mem_nonZeroZeroDivisors_pi_iff]
          exact ⟨⟨⟨n - 1, by omega⟩, hb_right_cond.2⟩, ⟨⟨n - 2, by omega⟩, hb_right_cond.1⟩⟩
        have hb_right : ⟨b, hb_mem⟩ ∈ rightBipartiteSet F n hn := hb_right_cond
        have hsplit :
            (Finset.univ.filter fun idx : Fin n ↦ b idx = 0) =
              ((Finset.univ.filter fun r : Fin (n - 2) ↦ p.1 r = 0).image
                fun r : Fin (n - 2) ↦ (⟨r.1, by omega⟩ : Fin n)) ∪ {⟨n - 2, by omega⟩} := by
          ext idx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, Finset.mem_singleton, b, Fin.ext_iff]
          split_ifs with h1 h2
          · exact ⟨fun h ↦ Or.inl ⟨⟨idx.1, h1⟩, h, rfl⟩,
              by rintro (⟨r, hr, h⟩ | heq)
                 · have hr' : r = ⟨idx.1, h1⟩ := Fin.ext h
                   exact hr' ▸ hr
                 · omega⟩
          · simp [h2]
          · constructor
            · intro h
              exact absurd h hc0
            · rintro (⟨r, _, heq⟩ | heq)
              · exact absurd (heq ▸ r.isLt) h1
              · exact absurd heq h2
        have hdisj :
            Disjoint ((Finset.univ.filter fun r : Fin (n - 2) ↦ p.1 r = 0).image
              fun r : Fin (n - 2) ↦ (⟨r.1, by omega⟩ : Fin n))
              ({⟨n - 2, by omega⟩} : Finset (Fin n)) := by
          rw [Finset.disjoint_singleton_right, Finset.mem_image]
          rintro ⟨r, _, h⟩
          have := congrArg Fin.val h
          dsimp only at this
          omega
        have hb_count : zeroCoordCount ⟨b, hb_mem⟩ = j.1 + 1 := by
          rw [zeroCoordCount_def, hsplit, Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective
              (f := fun r : Fin (n - 2) ↦ (⟨r.1, by omega⟩ : Fin n)) _
              (fun _ _ h ↦ Fin.ext (congrArg (Fin.val (n := n)) h)),
            Finset.card_singleton, hcard]
        have hadj : (SimpleGraph.zeroDivisorGraph (Fin n → F)).Adj a ⟨b, hb_mem⟩ := by
          rw [SimpleGraph.zeroDivisorGraph_adj_iff_val_ne]
          refine ⟨fun heq ↦ ha.1 (congrFun heq ⟨n - 2, by omega⟩ ▸ hb_right.1), ?_⟩
          ext idx
          by_cases hlt : idx.1 < n - 2
          · by_cases hrZ : (⟨idx.1, hlt⟩ : Fin (n - 2)) ∈ Z₀
            · have ha0 : a.1 idx = 0 := (Finset.mem_filter.mp hrZ).2
              simp [ha0]
            · have hb0 : p.1 ⟨idx.1, hlt⟩ = 0 :=
                (Finset.mem_filter.mp (hsub (Finset.mem_compl.mpr hrZ))).2
              simp [b, hlt, hb0]
          · by_cases heq : idx.1 = n - 2
            · have hidx : idx = ⟨n - 2, by omega⟩ := Fin.ext heq
              rw [hidx]
              simp only [Pi.mul_apply, Pi.zero_apply, hb_right_cond.1, mul_zero]
            · have hidxlt := idx.isLt
              have hidx : idx = ⟨n - 1, by omega⟩ := Fin.ext (show idx.1 = n - 1 by omega)
              rw [hidx]
              simp [ha.2]
        refine ⟨⟨⟨b, hb_mem⟩, Or.inr hb_right⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (zeroCoordCount_eq_iff_zeroCoordPartition_eq ⟨b, hb_mem⟩ j).mp hb_count, hadj⟩, ?_⟩
        refine Prod.ext (funext fun r ↦ ?_) ?_
        · have hrlt := r.isLt
          dsimp only [b]
          exact dite_eq_left hrlt
        · dsimp only [b]
          split_ifs
          · omega
          · omega
          · rfl
    rw [hbij, Finset.card_product]
    have hdisjT : (Fam : Set (Finset (Fin (n - 2)))).PairwiseDisjoint fun S ↦
        Finset.univ.filter fun g : Fin (n - 2) → F ↦
          (Finset.univ.filter fun r : Fin (n - 2) ↦ g r = 0) = S := by
      intro S₁ _ S₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro g hg₁ hg₂
      exact hne ((Finset.mem_filter.mp hg₁).2.symm.trans (Finset.mem_filter.mp hg₂).2)
    rw [Finset.card_biUnion hdisjT]
    simp_rw [card_pi_zeroSet_eq]
    have hconst : ∀ S ∈ Fam, (Fintype.card F - 1) ^ (n - 2 - S.card) =
        (Fintype.card F - 1) ^ (n - 2 - j.1) := fun S hS ↦ by
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨hTZ, hTc⟩ := Finset.mem_powersetCard.mp hT
      have hdisj : Disjoint Z₀ᶜ T := Finset.disjoint_left.mpr fun r hr₁ hr₂ ↦
        (Finset.mem_compl.mp hr₁) (hTZ hr₂)
      have hSc : (Z₀ᶜ ∪ T).card = j.1 := by
        rw [Finset.card_union_of_disjoint hdisj, hZ₀c_card, hTc]
        have ha_lt := (zeroCoordPartition a).isLt
        omega
      rw [hSc]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    have hFam_card : Fam.card =
        (Z₀.powersetCard (j.1 - (n - 2 - (zeroCoordPartition a).1))).card := by
      refine Finset.card_image_of_injOn fun T₁ hT₁ T₂ hT₂ heq ↦ ?_
      have h1 := (Finset.mem_powersetCard.mp hT₁).1
      have h2 := (Finset.mem_powersetCard.mp hT₂).1
      ext r
      by_cases hrZ : r ∈ Z₀
      · have hr_iff1 : r ∈ Z₀ᶜ ∪ T₁ ↔ r ∈ T₁ := by simp [hrZ]
        have hr_iff2 : r ∈ Z₀ᶜ ∪ T₂ ↔ r ∈ T₂ := by simp [hrZ]
        rw [← hr_iff1, ← hr_iff2, heq]
      · exact ⟨fun hr ↦ absurd (h1 hr) hrZ, fun hr ↦ absurd (h2 hr) hrZ⟩
    rw [hFam_card, Finset.card_powersetCard, hZ₀_card]
    have hcardC : (Finset.univ.filter fun c : F ↦ c ≠ 0).card = Fintype.card F - 1 := by
      rw [← Fintype.card_subtype, Fintype.card_subtype_compl (fun c : F ↦ c = 0),
        Fintype.card_subtype_eq]
    rw [hcardC]
    have hpow_combine :
        (Fintype.card F - 1) ^ (n - 2 - j.1) * (Fintype.card F - 1) =
          (Fintype.card F - 1) ^ (n - (j.1 + 1)) := by
      have hexp : n - 2 - j.1 + 1 = n - (j.1 + 1) := by have := j.isLt; omega
      rw [← pow_succ, hexp]
    rw [mul_assoc, hpow_combine]
    have hle : n - (j.1 + 1) - 1 ≤ (zeroCoordPartition a).1 := by omega
    have hsub : (zeroCoordPartition a).1 - (n - (j.1 + 1) - 1) =
        j.1 - (n - 2 - (zeroCoordPartition a).1) := by omega
    rw [← hsub, Nat.choose_symm hle]
  · have hempty :
        (Finset.univ.filter fun w : bipartiteVertexSet F n hn ↦
            bipartiteZeroCoordPartition w = j ∧
              (bipartiteZeroDivisorSubgraph F n hn).Adj ⟨a, Or.inl ha⟩ w) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w _ ⟨hj, hadj⟩
      change (SimpleGraph.zeroDivisorGraph (Fin n → F)).Adj a w.1 at hadj
      have hwR : w.1 ∈ rightBipartiteSet F n hn := by
        rcases w.2 with hwL | hwR
        · exact absurd hadj (not_adj_of_mem_leftBipartiteSet ha hwL)
        · exact hwR
      have hsub :
          Z₀ᶜ ⊆ Finset.univ.filter fun r : Fin (n - 2) ↦ w.1.1 ⟨r.1, by omega⟩ = 0 := by
        intro r hr
        have hr0 : a.1 ⟨r.1, by omega⟩ ≠ 0 := by simpa [Z₀] using hr
        have hmul := congrFun (SimpleGraph.zeroDivisorGraph_adj.mp hadj).2 ⟨r.1, by omega⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, (mul_eq_zero.mp hmul).resolve_left hr0⟩
      have hsplit :
          (Finset.univ.filter fun idx : Fin n ↦ w.1.1 idx = 0) =
            ((Finset.univ.filter fun r : Fin (n - 2) ↦ w.1.1 ⟨r.1, by omega⟩ = 0).image
              fun r : Fin (n - 2) ↦ (⟨r.1, by omega⟩ : Fin n)) ∪ {⟨n - 2, by omega⟩} := by
        ext idx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, Finset.mem_singleton, Fin.ext_iff]
        constructor
        · intro h0
          by_cases hlt : idx.1 < n - 2
          · exact Or.inl ⟨⟨idx.1, hlt⟩, h0, rfl⟩
          · by_cases heq : idx.1 = n - 2
            · exact Or.inr heq
            · exfalso
              have hidxlt := idx.isLt
              have hidx : idx = ⟨n - 1, by omega⟩ := Fin.ext (show idx.1 = n - 1 by omega)
              exact hwR.2 (hidx ▸ h0)
        · rintro (⟨r, hr, heq⟩ | heq)
          · have : (⟨r.1, by omega⟩ : Fin n) = idx := Fin.ext heq
            rwa [← this]
          · have hidx : idx = ⟨n - 2, by omega⟩ := Fin.ext heq
            rw [hidx, hwR.1]
      have hdisj :
          Disjoint
            ((Finset.univ.filter fun r : Fin (n - 2) ↦ w.1.1 ⟨r.1, by omega⟩ = 0).image
              fun r : Fin (n - 2) ↦ (⟨r.1, by omega⟩ : Fin n))
            ({⟨n - 2, by omega⟩} : Finset (Fin n)) := by
        rw [Finset.disjoint_singleton_right, Finset.mem_image]
        rintro ⟨r, _, h⟩
        have := congrArg Fin.val h
        dsimp only at this
        omega
      have hc := (zeroCoordCount_eq_iff_zeroCoordPartition_eq w.1 j).mpr hj
      rw [zeroCoordCount_def, hsplit, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective
          (f := fun r : Fin (n - 2) ↦ (⟨r.1, by omega⟩ : Fin n)) _
          (fun _ _ h ↦ Fin.ext (congrArg (Fin.val (n := n)) h)),
        Finset.card_singleton] at hc
      have hle_card := Finset.card_le_card hsub
      rw [hZ₀c_card] at hle_card
      have ha_lt := (zeroCoordPartition a).isLt
      omega
    rw [hempty, Finset.card_empty]
    have hgt : (zeroCoordPartition a).1 < n - (j.1 + 1) - 1 := by omega
    rw [Nat.choose_eq_zero_of_lt hgt, zero_mul]

/-- **Equitability of $\mathcal{D}'$**: the induced zero-coordinate partition
`bipartiteZeroCoordPartition` is an equitable partition of $\Gamma'(R_n)$ with quotient matrix
$Q[m, n]$. -/
theorem isEquitablePartition_bipartiteZeroCoordPartition {n : ℕ} (hn : 2 ≤ n) :
    Matrix.IsEquitablePartition (bipartiteZeroCoordPartition (F := F) (hn := hn))
      (quotientQ (Fintype.card F) n)
      ((bipartiteZeroDivisorSubgraph F n hn).adjMatrix ℝ) := by
  intro v j
  simp only [SimpleGraph.adjMatrix_apply]
  rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rcases v.2 with hvL | hvR
  · have hcnt := bipartite_neighbor_count_left hvL j
    have hcast :
        ((Finset.univ.filter fun w : bipartiteVertexSet F n hn ↦
            bipartiteZeroCoordPartition w = j ∧
              (bipartiteZeroDivisorSubgraph F n hn).Adj v w).card : ℝ) =
          (((zeroCoordPartition v.1).1.choose (n - (j.1 + 1) - 1) *
            (Fintype.card F - 1) ^ (n - (j.1 + 1)) : ℕ) : ℝ) := by
      exact_mod_cast hcnt
    rw [hcast, quotientQ_apply, bipartiteZeroCoordPartition_apply]
    split_ifs with hsum
    · rfl
    · have hgt : (zeroCoordPartition v.1).1 < n - (j.1 + 1) - 1 := by omega
      rw [Nat.choose_eq_zero_of_lt hgt]
      simp
  · let swap : (Fin n → F) ≃ (Fin n → F) :=
      Equiv.piCongrLeft' (fun _ ↦ F) (Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩)
    have hmem : ∀ a : Ring.nonZeroZeroDivisors (Fin n → F),
        swap a.1 ∈ Ring.nonZeroZeroDivisors (Fin n → F) := fun a ↦ by
      obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := mem_nonZeroZeroDivisors_pi_iff.mp a.2
      rw [mem_nonZeroZeroDivisors_pi_iff]
      refine ⟨⟨Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ p, ?_⟩,
        ⟨Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ q, ?_⟩⟩
      · simpa [swap] using hp
      · simpa [swap] using hq
    let sv : Ring.nonZeroZeroDivisors (Fin n → F) := ⟨swap v.1.1, hmem v.1⟩
    have hsvL : sv ∈ leftBipartiteSet F n hn := by
      refine ⟨?_, ?_⟩
      · simpa [sv, swap, Equiv.piCongrLeft'_apply, Equiv.swap_apply_left] using hvR.2
      · simpa [sv, swap, Equiv.piCongrLeft'_apply, Equiv.swap_apply_right] using hvR.1
    have hcount_sv : zeroCoordCount sv = zeroCoordCount v.1 := by
      simp only [zeroCoordCount_def]
      refine Finset.card_bij (fun idx _ ↦ Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ idx)
        (fun idx hidx ↦ ?_) (fun i₁ _ i₂ _ h ↦ (Equiv.swap _ _).injective h)
        (fun idx hidx ↦ ⟨Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ idx, ?_, by simp⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, sv, swap,
          Equiv.piCongrLeft'_apply] at hidx ⊢
        simpa using hidx
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, sv, swap,
          Equiv.piCongrLeft'_apply] at hidx ⊢
        simpa using hidx
    have hpart_sv : zeroCoordPartition sv = zeroCoordPartition v.1 := by
      ext
      simp [zeroCoordPartition_val, hcount_sv]
    have hbij :
        (Finset.univ.filter fun w : bipartiteVertexSet F n hn ↦
            bipartiteZeroCoordPartition w = j ∧
              (bipartiteZeroDivisorSubgraph F n hn).Adj v w).card =
          (Finset.univ.filter fun w : bipartiteVertexSet F n hn ↦
            bipartiteZeroCoordPartition w = j ∧
              (bipartiteZeroDivisorSubgraph F n hn).Adj ⟨sv, Or.inl hsvL⟩ w).card := by
      refine Finset.card_bij
        (fun w _ ↦ ⟨⟨swap w.1.1, hmem w.1⟩, by
          rcases w.2 with hwL | hwR
          · refine Or.inr ⟨?_, ?_⟩
            · simpa [swap, Equiv.piCongrLeft'_apply, Equiv.swap_apply_left] using hwL.2
            · simpa [swap, Equiv.piCongrLeft'_apply, Equiv.swap_apply_right] using hwL.1
          · refine Or.inl ⟨?_, ?_⟩
            · simpa [swap, Equiv.piCongrLeft'_apply, Equiv.swap_apply_left] using hwR.2
            · simpa [swap, Equiv.piCongrLeft'_apply, Equiv.swap_apply_right] using hwR.1⟩)
        (fun w hw ↦ ?_) (fun w₁ _ w₂ _ h ↦ ?_) (fun w hw ↦ ?_)
      · obtain ⟨hj, hadj⟩ := (Finset.mem_filter.mp hw).2
        change (SimpleGraph.zeroDivisorGraph (Fin n → F)).Adj v.1 w.1 at hadj
        have hcw : zeroCoordCount ⟨swap w.1.1, hmem w.1⟩ = zeroCoordCount w.1 := by
          simp only [zeroCoordCount_def]
          refine Finset.card_bij (fun idx _ ↦ Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ idx)
            (fun idx hidx ↦ ?_) (fun i₁ _ i₂ _ h ↦ (Equiv.swap _ _).injective h)
            (fun idx hidx ↦ ⟨Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ idx, ?_, by simp⟩)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, swap,
              Equiv.piCongrLeft'_apply] at hidx ⊢
            simpa using hidx
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, swap,
              Equiv.piCongrLeft'_apply] at hidx ⊢
            simpa using hidx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · ext; simpa [bipartiteZeroCoordPartition_apply, zeroCoordPartition_val, hcw] using
            congrArg Fin.val hj
        · change (SimpleGraph.zeroDivisorGraph (Fin n → F)).Adj sv ⟨swap w.1.1, hmem w.1⟩
          rw [SimpleGraph.zeroDivisorGraph_adj_iff_val_ne] at hadj ⊢
          refine ⟨fun heq ↦ hadj.1 (funext fun idx ↦ by
            have h := congrFun heq (Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ idx)
            simpa [sv, swap] using h), funext fun idx ↦ by
            have h := congrFun hadj.2 (Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ idx)
            simpa [sv, swap] using h⟩
      · ext idx
        have h := congrFun (congrArg (fun x : bipartiteVertexSet F n hn ↦ x.1.1) h)
          (Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ idx)
        simpa [swap] using h
      · obtain ⟨hj, hadj⟩ := (Finset.mem_filter.mp hw).2
        change (SimpleGraph.zeroDivisorGraph (Fin n → F)).Adj sv w.1 at hadj
        let w' : bipartiteVertexSet F n hn := ⟨⟨swap w.1.1, hmem w.1⟩, by
          rcases w.2 with hwL | hwR
          · refine Or.inr ⟨?_, ?_⟩
            · simpa [swap, Equiv.piCongrLeft'_apply, Equiv.swap_apply_left] using hwL.2
            · simpa [swap, Equiv.piCongrLeft'_apply, Equiv.swap_apply_right] using hwL.1
          · refine Or.inl ⟨?_, ?_⟩
            · simpa [swap, Equiv.piCongrLeft'_apply, Equiv.swap_apply_left] using hwR.2
            · simpa [swap, Equiv.piCongrLeft'_apply, Equiv.swap_apply_right] using hwR.1⟩
        have hcw' : zeroCoordCount w'.1 = zeroCoordCount w.1 := by
          simp only [zeroCoordCount_def]
          refine Finset.card_bij (fun idx _ ↦ Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ idx)
            (fun idx hidx ↦ ?_) (fun i₁ _ i₂ _ h ↦ (Equiv.swap _ _).injective h)
            (fun idx hidx ↦ ⟨Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ idx, ?_, by simp⟩)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, w', swap,
              Equiv.piCongrLeft'_apply] at hidx ⊢
            simpa using hidx
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, w', swap,
              Equiv.piCongrLeft'_apply] at hidx ⊢
            simpa using hidx
        refine ⟨w', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · ext; simpa [bipartiteZeroCoordPartition_apply, zeroCoordPartition_val, hcw'] using
            congrArg Fin.val hj
        · change (SimpleGraph.zeroDivisorGraph (Fin n → F)).Adj v.1 w'.1
          rw [SimpleGraph.zeroDivisorGraph_adj_iff_val_ne] at hadj ⊢
          refine ⟨fun heq ↦ hadj.1 (funext fun idx ↦ by
            have h := congrFun heq (Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ idx)
            simpa [sv, w', swap] using h), funext fun idx ↦ by
            have h := congrFun hadj.2 (Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ idx)
            simpa [sv, w', swap] using h⟩
        · ext idx
          simp [w', swap]
    rw [hbij, bipartite_neighbor_count_left hsvL j, hpart_sv, quotientQ_apply,
      bipartiteZeroCoordPartition_apply]
    split_ifs with hsum
    · push_cast
      rfl
    · have hgt : (zeroCoordPartition v.1).1 < n - (j.1 + 1) - 1 := by omega
      rw [Nat.choose_eq_zero_of_lt hgt]
      simp

end BipartiteEquitable

/-! ### 3. Entry Formula for $W(Q)$ and Factorization $W(Q) = V D$ -/

section WalkMatrixQ

private lemma sum_quotientQReal_mul (α : ℝ) (n : ℕ) (i : Fin (n - 1)) (v : Fin (n - 1) → ℝ) :
    ∑ j : Fin (n - 1), quotientQReal α n i j * v j =
      ∑ r ∈ Finset.range (i.1 + 1),
        (i.1.choose r : ℝ) * (α - 1) ^ (r + 1) *
          v ⟨n - 2 - r, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by have := i.isLt; omega)⟩ := by
  have hi := i.isLt
  let f : Finset.range (i.1 + 1) → Fin (n - 1) := fun r ↦ ⟨n - 2 - r.1, by omega⟩
  have hf_inj : Function.Injective f := fun r₁ r₂ h ↦ by
    have hv := congrArg Fin.val h
    simp only [f] at hv
    have hr1 : r₁.1 < i.1 + 1 := Finset.mem_range.mp r₁.2
    have hr2 : r₂.1 < i.1 + 1 := Finset.mem_range.mp r₂.2
    exact Subtype.ext (by omega)
  have hzero : ∀ j : Fin (n - 1), j ∉ Set.range f → quotientQReal α n i j * v j = 0 := by
    intro j hj
    rw [quotientQReal_apply_eq_choose]
    have hjlt := j.isLt
    by_cases hle : n - (j.1 + 1) - 1 ≤ i.1
    · exfalso
      apply hj
      refine ⟨⟨n - (j.1 + 1) - 1, Finset.mem_range.mpr (by omega)⟩, ?_⟩
      ext
      simp only [f]
      omega
    · rw [Nat.choose_eq_zero_of_lt (by omega : i.1 < n - (j.1 + 1) - 1)]
      simp
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) (fun j _ hj ↦
    hzero j (by simpa using hj)), Finset.sum_image (fun r₁ _ r₂ _ h ↦ hf_inj h),
    ← Finset.sum_coe_sort (Finset.range (i.1 + 1))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hr : r.1 < i.1 + 1 := Finset.mem_range.mp r.2
  have hsub1 : n - ((f r).1 + 1) = r.1 + 1 := by
    simp only [f]
    omega
  have hsub2 : n - ((f r).1 + 1) - 1 = r.1 := by omega
  rw [quotientQReal_apply_eq_choose, hsub2, hsub1]

private lemma quotientQReal_mulVec_genFibRatio_pow {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 2 ≤ n)
    (i : Fin (n - 1)) (l : ℕ) :
    (α - 1) ^ l * genFib α l ^ (n - 2) *
        ∑ j : Fin (n - 1), quotientQReal α n i j * genFibRatio α l ^ j.1 =
      (α - 1) ^ (l + 1) * genFib α (l + 1) ^ (n - 2) * genFibRatio α (l + 1) ^ i.1 := by
  have hl0 : genFib α l ≠ 0 := genFib_ne_zero hα l
  have hl1 : genFib α (l + 1) ≠ 0 := genFib_ne_zero hα (l + 1)
  have hγ0 : genFibRatio α l ≠ 0 := genFibRatio_ne_zero hα l
  have hi := i.isLt
  rw [sum_quotientQReal_mul]
  have hterm : ∀ r ∈ Finset.range (i.1 + 1),
      (i.1.choose r : ℝ) * (α - 1) ^ (r + 1) *
        genFibRatio α l ^
          (⟨n - 2 - r, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)⟩ : Fin (n - 1)).1 =
      (α - 1) * genFibRatio α l ^ (n - 2) *
        (((α - 1) / genFibRatio α l) ^ r * (1 : ℝ) ^ (i.1 - r) * (i.1.choose r : ℝ)) := by
    intro r hr
    have hr' : r < i.1 + 1 := Finset.mem_range.mp hr
    have hexp :
        (⟨n - 2 - r, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)⟩ : Fin (n - 1)).1 =
          n - 2 - r := rfl
    rw [hexp, one_pow, mul_one, div_pow]
    field_simp [hγ0]
    rw [mul_assoc _ (genFibRatio α l ^ (n - 2 - r)), ← pow_add,
      Nat.sub_add_cancel (by omega : r ≤ n - 2)]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    ← add_pow ((α - 1) / genFibRatio α l) (1 : ℝ) i.1,
    add_comm _ (1 : ℝ), one_add_sub_one_div_genFibRatio hl1]
  have hpow :
      (α - 1) ^ l * genFib α l ^ (n - 2) *
          ((α - 1) * genFibRatio α l ^ (n - 2) * genFibRatio α (l + 1) ^ i.1) =
        ((α - 1) ^ l * (α - 1)) * (genFib α l * genFibRatio α l) ^ (n - 2) *
          genFibRatio α (l + 1) ^ i.1 := by
    rw [mul_pow]
    ring
  rw [hpow, ← pow_succ, genFib_mul_genFibRatio hl0]

private lemma quotientQReal_pow_mulVec_one {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 2 ≤ n)
    (kv : ℕ) (i : Fin (n - 1)) :
    ((quotientQReal α n ^ kv) *ᵥ (fun _ : Fin (n - 1) ↦ (1 : ℝ))) i =
      (α - 1) ^ kv * genFib α kv ^ (n - 2) * genFibRatio α kv ^ i.1 := by
  induction kv generalizing i with
  | zero => simp
  | succ kv ih =>
    have hpow : (quotientQReal α n ^ (kv + 1)) *ᵥ (fun _ : Fin (n - 1) ↦ (1 : ℝ)) =
        (quotientQReal α n) *ᵥ ((quotientQReal α n ^ kv) *ᵥ fun _ : Fin (n - 1) ↦ (1 : ℝ)) := by
      rw [pow_succ', ← Matrix.mulVec_mulVec]
    rw [hpow, Matrix.mulVec, dotProduct]
    simp_rw [ih]
    have hmul := quotientQReal_mulVec_genFibRatio_pow hα hn i kv
    rw [← hmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ by ring

/-- **Walk matrix entry formula for $Q[\alpha, n]$**: for $\alpha > 1$, $n \ge 2$, and
$i, k \in \mathrm{Fin}(n - 1)$,
$$[W(Q)]_{i, k+1} = (\alpha - 1)^k F_{\alpha, k}^{n - 2} \gamma_{\alpha, k}^i.$$ -/
theorem walkMatrix_quotientQReal_apply {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 2 ≤ n)
    (i : Fin (n - 1)) (k : Fin (Fintype.card (Fin (n - 1)))) :
    walkMatrix (quotientQReal α n) i k =
      (α - 1) ^ k.1 * genFib α k.1 ^ (n - 2) * genFibRatio α k.1 ^ i.1 := by
  rw [walkMatrix_apply]
  exact quotientQReal_pow_mulVec_one hα hn k.1 i

/-- Walk matrix entry formula specialized to $Q[m, n]$ for $m \ge 2$ and $n \ge 2$. -/
theorem walkMatrix_quotientQ_apply {m : ℕ} (hm : 2 ≤ m) {n : ℕ} (hn : 2 ≤ n)
    (i : Fin (n - 1)) (k : Fin (Fintype.card (Fin (n - 1)))) :
    walkMatrix (quotientQ m n) i k =
      ((m : ℝ) - 1) ^ k.1 * genFib (m : ℝ) k.1 ^ (n - 2) * genFibRatio (m : ℝ) k.1 ^ i.1 := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  rw [quotientQ_eq_quotientQReal (by omega : 1 ≤ m)]
  exact walkMatrix_quotientQReal_apply hm1 hn i k

private noncomputable def vandermondeQ (α : ℝ) (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  (Matrix.vandermonde fun k : Fin (n - 1) ↦ genFibRatio α k.1)ᵀ

private noncomputable def diagQ (α : ℝ) (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  Matrix.diagonal fun k : Fin (n - 1) ↦ (α - 1) ^ k.1 * genFib α k.1 ^ (n - 2)

private lemma walkMatrix_quotientQReal_eq_mul {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 2 ≤ n) :
    (walkMatrix (quotientQReal α n)).submatrix id (finCongr (Fintype.card_fin (n - 1)).symm) =
      vandermondeQ α n * diagQ α n := by
  ext i k
  simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, vandermondeQ, diagQ,
    Matrix.transpose_apply, Matrix.vandermonde_apply, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [walkMatrix_quotientQReal_apply hα hn i (finCongr (Fintype.card_fin (n - 1)).symm k)]
  simp only [finCongr_apply, Fin.val_cast]
  ring

/-- Determinant of the walk matrix $W(Q[m, n])$:
$$\det(W(Q[m, n])) =
  \prod_{0 \le r < l \le n-2} (\gamma_{m, l} - \gamma_{m, r})
  \prod_{k=0}^{n-2} (m - 1)^k F_{m, k}^{n - 2}.$$ -/
theorem det_walkMatrix_quotientQ {m : ℕ} (hm : 2 ≤ m) {n : ℕ} (hn : 2 ≤ n) :
    ((walkMatrix (quotientQ m n)).submatrix id
        (finCongr (Fintype.card_fin (n - 1)).symm)).det =
      (∏ r : Fin (n - 1), ∏ l ∈ Finset.Ioi r,
          (genFibRatio (m : ℝ) l.1 - genFibRatio (m : ℝ) r.1)) *
        (∏ k : Fin (n - 1), ((m : ℝ) - 1) ^ k.1 * genFib (m : ℝ) k.1 ^ (n - 2)) := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  rw [quotientQ_eq_quotientQReal (by omega : 1 ≤ m),
    walkMatrix_quotientQReal_eq_mul hm1 hn, Matrix.det_mul,
    vandermondeQ, diagQ, det_transpose_vandermonde, Matrix.det_diagonal]

/-- For $m \ge 2$ and $n \ge 2$, the walk matrix $W(Q[m, n])$ has nonzero determinant. -/
theorem det_walkMatrix_quotientQ_ne_zero {m : ℕ} (hm : 2 ≤ m) {n : ℕ} (hn : 2 ≤ n) :
    ((walkMatrix (quotientQ m n)).submatrix id
        (finCongr (Fintype.card_fin (n - 1)).symm)).det ≠ 0 := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  rw [det_walkMatrix_quotientQ hm hn]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ ↦
    Finset.prod_ne_zero_iff.mpr fun l hl ↦ sub_ne_zero.mpr ?_)
    (Finset.prod_ne_zero_iff.mpr fun k _ ↦
      mul_ne_zero (pow_ne_zero k.1 (sub_ne_zero.mpr hm1.ne'))
        (pow_ne_zero (n - 2) (genFib_natCast_ne_zero hm k.1)))
  exact (genFibRatio_injective hm1).ne (Fin.val_ne_of_ne (Fin.ne_of_gt (Finset.mem_Ioi.mp hl)))

/-- For $m \ge 2$, the quotient matrix $Q[m, n]$ is invertible ($\det(Q[m, n]) \neq 0$). -/
theorem det_quotientQ_ne_zero {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    (quotientQ m n).det ≠ 0 := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  rw [quotientQ_eq_quotientQReal (by omega : 1 ≤ m)]
  let M := (quotientQReal (m : ℝ) n).submatrix id (Fin.revPerm : Equiv.Perm (Fin (n - 1)))
  have htri : Mᵀ.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    have hi := i.isLt
    have hj := j.isLt
    dsimp only [M]
    rw [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Fin.revPerm_apply,
      quotientQReal_apply_eq_choose, Fin.val_rev]
    have hlt : j.1 < n - ((n - 1 - (i.1 + 1)) + 1) - 1 := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
  have hdetM : M.det ≠ 0 := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    have hi := i.isLt
    dsimp only [M]
    rw [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Fin.revPerm_apply,
      quotientQReal_apply_eq_choose, Fin.val_rev]
    have hsub1 : n - ((n - 1 - (i.1 + 1)) + 1) - 1 = i.1 := by omega
    rw [hsub1, Nat.choose_self, Nat.cast_one, one_mul]
    exact pow_ne_zero _ (sub_ne_zero.mpr hm1.ne')
  have hperm := Matrix.det_permute' (Fin.revPerm : Equiv.Perm (Fin (n - 1)))
    (quotientQReal (m : ℝ) n)
  intro hdet0
  rw [hdet0, mul_zero] at hperm
  exact hdetM hperm

end WalkMatrixQ

/-! ### 4. Main Eigenvalues of $\Gamma'(R_n)$ -/

section MainSpectrumBipartite

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- For any finite field $\mathbb{F}_m$ ($m \ge 2$) and integer $n \ge 2$, the
induced bipartite subgraph $\Gamma'(R_n)$ has exactly $n - 1$ main eigenvalues. -/
theorem ncard_mainEigenvalues_bipartiteZeroDivisorSubgraph {n : ℕ} (hn : 2 ≤ n) :
    (bipartiteZeroDivisorSubgraph F n hn).mainEigenvalues.ncard = n - 1 := by
  have hm : 2 ≤ Fintype.card F := Fintype.one_lt_card
  exact (mainEigenvalues_eq_charpoly_roots_of_det_walkMatrix_ne_zero
    (surjective_bipartiteZeroCoordPartition (F := F) hn)
    (isEquitablePartition_bipartiteZeroCoordPartition (F := F) hn)
    (det_walkMatrix_quotientQ_ne_zero hm hn)
    (det_quotientQ_ne_zero hm n)).1

/-- The main eigenvalues of $\Gamma'(R_n)$ ($n \ge 2$) are precisely the
eigenvalues (characteristic roots) of $Q[m, n]$, all of which are nonzero. -/
theorem mainEigenvalues_bipartiteZeroDivisorSubgraph_eq_charpoly_roots {n : ℕ} (hn : 2 ≤ n) :
    (bipartiteZeroDivisorSubgraph F n hn).mainEigenvalues =
        {μ : ℝ | (quotientQ (Fintype.card F) n).charpoly.IsRoot μ} ∧
      ∀ μ ∈ (bipartiteZeroDivisorSubgraph F n hn).mainEigenvalues, μ ≠ 0 := by
  have hm : 2 ≤ Fintype.card F := Fintype.one_lt_card
  exact (mainEigenvalues_eq_charpoly_roots_of_det_walkMatrix_ne_zero
    (surjective_bipartiteZeroCoordPartition (F := F) hn)
    (isEquitablePartition_bipartiteZeroCoordPartition (F := F) hn)
    (det_walkMatrix_quotientQ_ne_zero hm hn)
    (det_quotientQ_ne_zero hm n)).2

end MainSpectrumBipartite

end Papers.arxiv_2604_26603
