module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuanshu Wu, Zijian Deng, "Counterexamples
   to Clique Immersion Conjecture for Direct Products", arXiv:2605.28518,
   https://arxiv.org/abs/2605.28518. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28518.BipartiteSubdivision

import PaperLib.Combinatorics.SimpleGraph.PairStability.ProductCvn
import PaperLib.Combinatorics.SpectralGraph.ProductMatrix
import Mathlib.Tactic.Ring

/-!
# Direct-Product Counterexamples to the Clique Immersion Conjecture

This module completes the formalization of the counterexamples
$B_t^{(p,q)} \times B_r^{(s,u)}$ to the Collins–Heenehan–McDonald direct-product clique immersion
conjecture:

1. **Connected components and parity invariant**: proves that
   $(B_t^{(p,q)}) \times (B_r^{(s,u)})$ is disconnected with exactly two connected components when
   $2 \le p + q$ and $2 \le s + u$, characterizes reachability via the `Bool` component parity
   invariant `productParity`, and identifies the two component supports with `samePartComponentSet`
   and `diffPartComponentSet`.
2. **Product degrees and branch-by-branch characterization**: computes vertex degrees and the
   maximum degree $(t - 1)(r - 1)$ in the direct product, showing for $4 \le t, r$ that a vertex
   attains degree at least $(t - 1)(r - 1)$ if and only if it belongs to `branchProdSet`.
3. **Component branch-vertex counts and algebraic gap**: counts the branch-by-branch vertices in
   each component (`p * s + q * u` and `p * u + q * s`), proves the exact gap identities
   $(t - 1)(r - 1) + 1 - (ps + qu) = (p - 1)(u - 1) + (q - 1)(s - 1)$ and
   $(t - 1)(r - 1) + 1 - (pu + qs) = (p - 1)(s - 1) + (q - 1)(u - 1)$, and deduces that
   $B_t^{(p,q)} \times B_r^{(s,u)}$ admits no $K_{(t-1)(r-1)+1}$-immersion for $p, q, s, u \ge 2$.
4. **Main proposition and conjecture refutation**: proves
   `immersionNum_bipartiteSubdividedClique_tensorProd_lt`, the unconditional refutation
   `not_directProductCliqueImmersionConjecture`, the infinite connected bipartite counterexample
   family `exists_connected_bipartite_counterexample_of_ge_four`, and concrete witnesses for
   $B_4^{(2,2)} \times B_4^{(2,2)}$.

## Main declarations

* `Papers.arxiv_2605_28518.card_connectedComponent_bipartiteSubdividedClique_tensorProd`,
  `Papers.arxiv_2605_28518.productParity`, `samePartComponentSet`, `diffPartComponentSet`,
  `reachable_bipartiteSubdividedClique_tensorProd_iff`, `connectedComponent_supp_eq_or`.
* `Papers.arxiv_2605_28518.degree_bipartiteSubdividedClique_tensorProd`, `branchProdSet`,
  `mem_branchProdSet_iff_degree_eq`, `mem_branchProdSet_iff_degree_ge`,
  `maxDegree_bipartiteSubdividedClique_tensorProd`.
* `Papers.arxiv_2605_28518.samePartBranchSet`, `diffPartBranchSet`, `ncard_samePartBranchSet`,
  `ncard_diffPartBranchSet`, `gap_same_part_eq`, `gap_diff_part_eq`, `max_branch_count_lt`,
  `not_hasCliqueImmersion_bipartiteSubdividedClique_tensorProd`.
* `Papers.arxiv_2605_28518.immersionNum_bipartiteSubdividedClique_tensorProd_lt`,
  `Papers.arxiv_2605_28518.not_directProductCliqueImmersionConjecture`,
  `Papers.arxiv_2605_28518.exists_connected_bipartite_counterexample_of_ge_four`,
  `Papers.arxiv_2605_28518.smallest_counterexample_bipartiteSubdividedClique_two_two`.

## Source correspondence

Chuanshu Wu and Zijian Deng, *Counterexamples to Clique Immersion Conjecture for Direct Products*,
`arXiv:2605.28518`: Abstract (lines 78–79) and Section 2 (lines 217–281).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_28518

open SimpleGraph
open scoped Finset

/-! ### 1. Connected Components and Parity Invariant of $B_t^{(p,q)} \times B_r^{(s,u)}$ -/

section ConnectedComponents

/-- Whenever $2 \le p + q$ and $2 \le s + u$, the direct product
$B_t^{(p,q)} \times B_r^{(s,u)}$ is disconnected. -/
theorem not_connected_bipartiteSubdividedClique_tensorProd {p q s u : ℕ}
    (hpq : 2 ≤ p + q) (hsu : 2 ≤ s + u) :
    ¬ ((bipartiteSubdividedClique p q).tensorProd
      (bipartiteSubdividedClique s u)).Connected := by
  have : Nontrivial (BipartiteSubdividedVert p q) := nontrivial_bipartiteSubdividedVert hpq
  have : Nontrivial (BipartiteSubdividedVert s u) := nontrivial_bipartiteSubdividedVert hsu
  exact not_tensorProd_connected_of_isBipartite
    (connected_bipartiteSubdividedClique (by omega))
    (connected_bipartiteSubdividedClique (by omega))
    (isBipartite_bipartiteSubdividedClique p q)
    (isBipartite_bipartiteSubdividedClique s u)

/-- Whenever $2 \le p + q$ and $2 \le s + u$, the direct product
$B_t^{(p,q)} \times B_r^{(s,u)}$ has exactly two connected components. -/
theorem card_connectedComponent_bipartiteSubdividedClique_tensorProd {p q s u : ℕ}
    (hpq : 2 ≤ p + q) (hsu : 2 ≤ s + u) :
    Nat.card ((bipartiteSubdividedClique p q).tensorProd
      (bipartiteSubdividedClique s u)).ConnectedComponent = 2 := by
  have : Nontrivial (BipartiteSubdividedVert p q) := nontrivial_bipartiteSubdividedVert hpq
  have : Nontrivial (BipartiteSubdividedVert s u) := nontrivial_bipartiteSubdividedVert hsu
  exact card_connectedComponent_tensorProd_of_isBipartite
    (connected_bipartiteSubdividedClique (by omega))
    (connected_bipartiteSubdividedClique (by omega))
    (isBipartite_bipartiteSubdividedClique p q)
    (isBipartite_bipartiteSubdividedClique s u)

/-- Parity invariant on vertices of $B_t^{(p,q)} \times B_r^{(s,u)}$: `true` when the two
coordinates lie in matching bipartition sides (`partLeft`/`partLeft` or `partRight`/`partRight`),
and `false` when they lie in opposite sides. -/
def productParity (p q s u : ℕ)
    (z : BipartiteSubdividedVert p q × BipartiteSubdividedVert s u) : Bool :=
  partColor p q z.1 == partColor s u z.2

theorem productParity_def (p q s u : ℕ)
    (z : BipartiteSubdividedVert p q × BipartiteSubdividedVert s u) :
    productParity p q s u z = (partColor p q z.1 == partColor s u z.2) := by rfl

@[simp, grind =] theorem productParity_apply (p q s u : ℕ)
    (z : BipartiteSubdividedVert p q × BipartiteSubdividedVert s u) :
    productParity p q s u z = (partColor p q z.1 == partColor s u z.2) := by rfl

/-- The same-parity vertex subset `(A' × C') ∪ (B' × D')` of
$B_t^{(p,q)} \times B_r^{(s,u)}$. -/
def samePartComponentSet (p q s u : ℕ) :
    Set (BipartiteSubdividedVert p q × BipartiteSubdividedVert s u) :=
  (partLeft p q ×ˢ partLeft s u) ∪ (partRight p q ×ˢ partRight s u)

theorem samePartComponentSet_def (p q s u : ℕ) :
    samePartComponentSet p q s u =
      (partLeft p q ×ˢ partLeft s u) ∪ (partRight p q ×ˢ partRight s u) := by rfl

/-- The opposite-parity vertex subset `(A' × D') ∪ (B' × C')` of
$B_t^{(p,q)} \times B_r^{(s,u)}$. -/
def diffPartComponentSet (p q s u : ℕ) :
    Set (BipartiteSubdividedVert p q × BipartiteSubdividedVert s u) :=
  (partLeft p q ×ˢ partRight s u) ∪ (partRight p q ×ˢ partLeft s u)

theorem diffPartComponentSet_def (p q s u : ℕ) :
    diffPartComponentSet p q s u =
      (partLeft p q ×ˢ partRight s u) ∪ (partRight p q ×ˢ partLeft s u) := by rfl

theorem disjoint_partLeftFinset_prod {p q s u : ℕ}
    (S₁ : Finset (BipartiteSubdividedVert s u)) (S₂ : Finset (BipartiteSubdividedVert s u)) :
    Disjoint (partLeftFinset p q ×ˢ S₁) (partRightFinset p q ×ˢ S₂) := by
  rw [← Finset.disjoint_coe, Finset.coe_product, Finset.coe_product, coe_partLeftFinset,
    coe_partRightFinset, Set.disjoint_left]
  rintro ⟨x, y⟩ ⟨hx1, _⟩ ⟨hx2, _⟩
  exact Set.disjoint_left.mp (disjoint_partLeft_partRight p q) hx1 hx2

/-- Finset counterpart of `samePartComponentSet`. -/
def samePartComponentFinset (p q s u : ℕ) :
    Finset (BipartiteSubdividedVert p q × BipartiteSubdividedVert s u) :=
  (partLeftFinset p q ×ˢ partLeftFinset s u).disjUnion
    (partRightFinset p q ×ˢ partRightFinset s u)
    (disjoint_partLeftFinset_prod _ _)

theorem samePartComponentFinset_def (p q s u : ℕ) :
    samePartComponentFinset p q s u =
      (partLeftFinset p q ×ˢ partLeftFinset s u).disjUnion
        (partRightFinset p q ×ˢ partRightFinset s u)
        (disjoint_partLeftFinset_prod _ _) := by rfl

/-- Finset counterpart of `diffPartComponentSet`. -/
def diffPartComponentFinset (p q s u : ℕ) :
    Finset (BipartiteSubdividedVert p q × BipartiteSubdividedVert s u) :=
  (partLeftFinset p q ×ˢ partRightFinset s u).disjUnion
    (partRightFinset p q ×ˢ partLeftFinset s u)
    (disjoint_partLeftFinset_prod _ _)

theorem diffPartComponentFinset_def (p q s u : ℕ) :
    diffPartComponentFinset p q s u =
      (partLeftFinset p q ×ˢ partRightFinset s u).disjUnion
        (partRightFinset p q ×ˢ partLeftFinset s u)
        (disjoint_partLeftFinset_prod _ _) := by rfl

@[simp] theorem coe_samePartComponentFinset (p q s u : ℕ) :
    (samePartComponentFinset p q s u :
      Set (BipartiteSubdividedVert p q × BipartiteSubdividedVert s u)) =
      samePartComponentSet p q s u := by
  rw [samePartComponentFinset_def, Finset.coe_disjUnion, Finset.coe_product, Finset.coe_product,
    coe_partLeftFinset, coe_partLeftFinset, coe_partRightFinset, coe_partRightFinset,
    samePartComponentSet_def]

@[simp] theorem coe_diffPartComponentFinset (p q s u : ℕ) :
    (diffPartComponentFinset p q s u :
      Set (BipartiteSubdividedVert p q × BipartiteSubdividedVert s u)) =
      diffPartComponentSet p q s u := by
  rw [diffPartComponentFinset_def, Finset.coe_disjUnion, Finset.coe_product, Finset.coe_product,
    coe_partLeftFinset, coe_partRightFinset, coe_partRightFinset, coe_partLeftFinset,
    diffPartComponentSet_def]

/-- A vertex pair lies in `samePartComponentSet p q s u` iff
`productParity p q s u` is `true`. -/
@[simp, grind =] theorem mem_samePartComponentSet_iff {p q s u : ℕ}
    {z : BipartiteSubdividedVert p q × BipartiteSubdividedVert s u} :
    z ∈ samePartComponentSet p q s u ↔ productParity p q s u z = true := by
  rw [samePartComponentSet_def, Set.mem_union, Set.mem_prod, Set.mem_prod, mem_partLeft_iff,
    mem_partLeft_iff, mem_partRight_iff, mem_partRight_iff, productParity_apply]
  cases partColor p q z.1 <;> cases partColor s u z.2 <;> decide

/-- A vertex pair lies in `diffPartComponentSet p q s u` iff
`productParity p q s u` is `false`. -/
@[simp, grind =] theorem mem_diffPartComponentSet_iff {p q s u : ℕ}
    {z : BipartiteSubdividedVert p q × BipartiteSubdividedVert s u} :
    z ∈ diffPartComponentSet p q s u ↔ productParity p q s u z = false := by
  rw [diffPartComponentSet_def, Set.mem_union, Set.mem_prod, Set.mem_prod, mem_partLeft_iff,
    mem_partLeft_iff, mem_partRight_iff, mem_partRight_iff, productParity_apply]
  cases partColor p q z.1 <;> cases partColor s u z.2 <;> decide

/-- `samePartComponentSet` and `diffPartComponentSet` are disjoint. -/
theorem disjoint_samePartComponentSet_diffPartComponentSet (p q s u : ℕ) :
    Disjoint (samePartComponentSet p q s u) (diffPartComponentSet p q s u) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  rw [mem_samePartComponentSet_iff] at h1
  rw [mem_diffPartComponentSet_iff] at h2
  exact Bool.false_ne_true (h2.symm.trans h1)

/-- `samePartComponentSet` and `diffPartComponentSet` partition the product vertex set. -/
theorem samePartComponentSet_union_diffPartComponentSet (p q s u : ℕ) :
    samePartComponentSet p q s u ∪ diffPartComponentSet p q s u = Set.univ := by
  ext z
  simp only [Set.mem_union, mem_samePartComponentSet_iff, mem_diffPartComponentSet_iff,
    Set.mem_univ, iff_true]
  cases productParity p q s u z <;> simp

/-- `productParity` is preserved along every edge of
$B_t^{(p,q)} \times B_r^{(s,u)}$. -/
theorem productParity_eq_of_adj {p q s u : ℕ}
    {z₁ z₂ : BipartiteSubdividedVert p q × BipartiteSubdividedVert s u}
    (h : ((bipartiteSubdividedClique p q).tensorProd (bipartiteSubdividedClique s u)).Adj z₁ z₂) :
    productParity p q s u z₁ = productParity p q s u z₂ := by
  rw [tensorProd_adj] at h
  have h1 := partColor_adj_eq_not h.1
  have h2 := partColor_adj_eq_not h.2
  simp only [productParity_apply, h1, h2]
  cases partColor p q z₂.1 <;> cases partColor s u z₂.2 <;> rfl

/-- `productParity` is invariant along every walk in $B_t^{(p,q)} \times B_r^{(s,u)}$. -/
theorem productParity_eq_of_walk {p q s u : ℕ}
    {z₁ z₂ : BipartiteSubdividedVert p q × BipartiteSubdividedVert s u}
    (w : ((bipartiteSubdividedClique p q).tensorProd
      (bipartiteSubdividedClique s u)).Walk z₁ z₂) :
    productParity p q s u z₁ = productParity p q s u z₂ := by
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (productParity_eq_of_adj hadj).trans ih

/-- `productParity` is invariant under reachability in $B_t^{(p,q)} \times B_r^{(s,u)}$. -/
theorem productParity_eq_of_reachable {p q s u : ℕ}
    {z₁ z₂ : BipartiteSubdividedVert p q × BipartiteSubdividedVert s u}
    (h : ((bipartiteSubdividedClique p q).tensorProd
      (bipartiteSubdividedClique s u)).Reachable z₁ z₂) :
    productParity p q s u z₁ = productParity p q s u z₂ := by
  obtain ⟨w⟩ := h
  exact productParity_eq_of_walk w

/-- Exact reachability characterization in $B_t^{(p,q)} \times B_r^{(s,u)}$ for $2 \le p + q$
and $2 \le s + u$: two vertices are reachable iff they have the same `productParity`. -/
theorem reachable_bipartiteSubdividedClique_tensorProd_iff {p q s u : ℕ}
    (hpq : 2 ≤ p + q) (hsu : 2 ≤ s + u)
    {z₁ z₂ : BipartiteSubdividedVert p q × BipartiteSubdividedVert s u} :
    ((bipartiteSubdividedClique p q).tensorProd
      (bipartiteSubdividedClique s u)).Reachable z₁ z₂ ↔
      productParity p q s u z₁ = productParity p q s u z₂ := by
  refine ⟨productParity_eq_of_reachable, fun hpar ↦ ?_⟩
  have : Nontrivial (BipartiteSubdividedVert p q) := nontrivial_bipartiteSubdividedVert hpq
  have : Nontrivial (BipartiteSubdividedVert s u) := nontrivial_bipartiteSubdividedVert hsu
  have hG := connected_bipartiteSubdividedClique (p := p) (q := q) (by omega)
  have hH := connected_bipartiteSubdividedClique (p := s) (q := u) (by omega)
  obtain ⟨wG⟩ := hG.preconnected z₁.1 z₂.1
  obtain ⟨wH⟩ := hH.preconnected z₁.2 z₂.2
  have hGw := (bipartiteSubdividedCliqueColoring p q).even_length_iff_congr wG
  have hHw := (bipartiteSubdividedCliqueColoring s u).even_length_iff_congr wH
  simp only [bipartiteSubdividedCliqueColoring_apply, Bool.coe_iff_coe] at hGw hHw
  simp only [productParity_apply] at hpar
  have hev : Even wG.length ↔ Even wH.length := by
    rw [hGw, hHw]
    cases h1 : partColor p q z₁.1 <;> cases h2 : partColor s u z₁.2 <;>
      cases h3 : partColor p q z₂.1 <;> cases h4 : partColor s u z₂.2 <;> simp_all
  have hmod : wG.length % 2 = wH.length % 2 := by
    rcases Nat.even_or_odd wG.length with hGe | hGo <;>
      rcases Nat.even_or_odd wH.length with hHe | hHo
    · obtain ⟨a, ha⟩ := hGe; obtain ⟨b, hb⟩ := hHe; omega
    · exact absurd (hev.mp hGe) (Nat.not_even_iff_odd.mpr hHo)
    · exact absurd (hev.mpr hHe) (Nat.not_even_iff_odd.mpr hGo)
    · obtain ⟨a, ha⟩ := hGo; obtain ⟨b, hb⟩ := hHo; omega
  exact tensorProd_reachable_of_same_parity hG hH wG wH hmod

/-- The support of the connected component of $z_0$ equals `samePartComponentSet` or
`diffPartComponentSet` according to `productParity p q s u z₀`. -/
theorem connectedComponent_supp_eq_ite {p q s u : ℕ} (hpq : 2 ≤ p + q) (hsu : 2 ≤ s + u)
    (z₀ : BipartiteSubdividedVert p q × BipartiteSubdividedVert s u) :
    (((bipartiteSubdividedClique p q).tensorProd
      (bipartiteSubdividedClique s u)).connectedComponentMk z₀).supp =
      if productParity p q s u z₀ then
        samePartComponentSet p q s u
      else
        diffPartComponentSet p q s u := by
  ext z
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq,
    reachable_bipartiteSubdividedClique_tensorProd_iff hpq hsu]
  cases productParity p q s u z₀
  · simp only [Bool.false_eq_true, ↓reduceIte, mem_diffPartComponentSet_iff]
  · simp only [↓reduceIte, mem_samePartComponentSet_iff]

/-- Every connected component of $B_t^{(p,q)} \times B_r^{(s,u)}$ ($2 \le p + q$, $2 \le s + u$)
has support equal to `samePartComponentSet p q s u` or `diffPartComponentSet p q s u`. -/
theorem connectedComponent_supp_eq_or {p q s u : ℕ} (hpq : 2 ≤ p + q) (hsu : 2 ≤ s + u)
    (K : ((bipartiteSubdividedClique p q).tensorProd
      (bipartiteSubdividedClique s u)).ConnectedComponent) :
    K.supp = samePartComponentSet p q s u ∨ K.supp = diffPartComponentSet p q s u := by
  induction K using ConnectedComponent.ind with
  | _ z₀ =>
    rw [connectedComponent_supp_eq_ite hpq hsu z₀]
    cases productParity p q s u z₀
    · exact Or.inr rfl
    · exact Or.inl rfl

end ConnectedComponents

/-! ### 2. Degrees in $B_t^{(p,q)} \times B_r^{(s,u)}$ and Branch-by-Branch Vertices -/

section ProductDegrees

/-- Degree multiplicative formula in $B_t^{(p,q)} \times B_r^{(s,u)}$:
$\deg(x, y) = \deg(x)\,\deg(y)$. -/
theorem degree_bipartiteSubdividedClique_tensorProd (p q s u : ℕ)
    (z : BipartiteSubdividedVert p q × BipartiteSubdividedVert s u) :
    ((bipartiteSubdividedClique p q).tensorProd (bipartiteSubdividedClique s u)).degree z =
      (bipartiteSubdividedClique p q).degree z.1 *
        (bipartiteSubdividedClique s u).degree z.2 := by
  rcases z with ⟨x, y⟩
  exact degree_tensorProd _ _ x y

/-- Set of branch-by-branch vertices in $B_t^{(p,q)} \times B_r^{(s,u)}$: pairs `(x, y)` where
both coordinates are branch vertices. -/
def branchProdSet (p q s u : ℕ) :
    Set (BipartiteSubdividedVert p q × BipartiteSubdividedVert s u) :=
  branchSet p q ×ˢ branchSet s u

theorem branchProdSet_def (p q s u : ℕ) :
    branchProdSet p q s u = branchSet p q ×ˢ branchSet s u := by rfl

@[simp, grind =] theorem mem_branchProdSet_iff (p q s u : ℕ)
    (z : BipartiteSubdividedVert p q × BipartiteSubdividedVert s u) :
    z ∈ branchProdSet p q s u ↔ z.1 ∈ branchSet p q ∧ z.2 ∈ branchSet s u := Iff.rfl

/-- Finset counterpart of `branchProdSet`. -/
def branchProdFinset (p q s u : ℕ) :
    Finset (BipartiteSubdividedVert p q × BipartiteSubdividedVert s u) :=
  branchFinset p q ×ˢ branchFinset s u

theorem branchProdFinset_def (p q s u : ℕ) :
    branchProdFinset p q s u = branchFinset p q ×ˢ branchFinset s u := by rfl

@[simp] theorem coe_branchProdFinset (p q s u : ℕ) :
    (branchProdFinset p q s u :
      Set (BipartiteSubdividedVert p q × BipartiteSubdividedVert s u)) =
      branchProdSet p q s u := by
  rw [branchProdFinset_def, Finset.coe_product, coe_branchFinset, coe_branchFinset,
    branchProdSet_def]

private lemma degree_bipartiteSubdividedClique_le {p q t : ℕ} (ht : p + q = t) (ht3 : 3 ≤ t)
    (x : BipartiteSubdividedVert p q) :
    (bipartiteSubdividedClique p q).degree x ≤ t - 1 := by
  rw [← maxDegree_bipartiteSubdividedClique ht ht3]
  exact (bipartiteSubdividedClique p q).degree_le_maxDegree x

/-- Every branch-by-branch vertex in $B_t^{(p,q)} \times B_r^{(s,u)}$ has degree
$(t - 1)(r - 1)$ whenever $p + q = t$ and $s + u = r$. -/
theorem degree_eq_of_mem_branchProdSet {p q t s u r : ℕ} (hpt : p + q = t) (hsr : s + u = r)
    {z : BipartiteSubdividedVert p q × BipartiteSubdividedVert s u}
    (hz : z ∈ branchProdSet p q s u) :
    ((bipartiteSubdividedClique p q).tensorProd (bipartiteSubdividedClique s u)).degree z =
      (t - 1) * (r - 1) := by
  rw [mem_branchProdSet_iff] at hz
  rw [degree_bipartiteSubdividedClique_tensorProd,
    degree_eq_of_mem_branchSet hpt hz.1, degree_eq_of_mem_branchSet hsr hz.2]

/-- Whenever $4 \le t$ and $4 \le r$, every vertex outside `branchProdSet p q s u` has degree
strictly less than $(t - 1)(r - 1)$. -/
theorem degree_lt_of_not_mem_branchProdSet {p q t s u r : ℕ} (hpt : p + q = t) (hsr : s + u = r)
    (ht4 : 4 ≤ t) (hr4 : 4 ≤ r)
    {z : BipartiteSubdividedVert p q × BipartiteSubdividedVert s u}
    (hz : z ∉ branchProdSet p q s u) :
    ((bipartiteSubdividedClique p q).tensorProd (bipartiteSubdividedClique s u)).degree z <
      (t - 1) * (r - 1) := by
  rw [mem_branchProdSet_iff, not_and_or] at hz
  rw [degree_bipartiteSubdividedClique_tensorProd]
  rcases hz with hz1 | hz2
  · have hd1 : (bipartiteSubdividedClique p q).degree z.1 = 2 :=
      degree_eq_two_of_not_mem_branchSet hz1
    have hd2 : (bipartiteSubdividedClique s u).degree z.2 ≤ r - 1 :=
      degree_bipartiteSubdividedClique_le hsr (by omega) z.2
    have hmul1 : 2 * (bipartiteSubdividedClique s u).degree z.2 ≤ 2 * (r - 1) :=
      Nat.mul_le_mul_left 2 hd2
    have hmul2 : 2 * (r - 1) < (t - 1) * (r - 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    rw [hd1]
    exact Nat.lt_of_le_of_lt hmul1 hmul2
  · have hd2 : (bipartiteSubdividedClique s u).degree z.2 = 2 :=
      degree_eq_two_of_not_mem_branchSet hz2
    have hd1 : (bipartiteSubdividedClique p q).degree z.1 ≤ t - 1 :=
      degree_bipartiteSubdividedClique_le hpt (by omega) z.1
    have hmul1 : (bipartiteSubdividedClique p q).degree z.1 * 2 ≤ (t - 1) * 2 :=
      Nat.mul_le_mul_right 2 hd1
    have hmul2 : (t - 1) * 2 < (t - 1) * (r - 1) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    rw [hd2]
    exact Nat.lt_of_le_of_lt hmul1 hmul2

/-- When $p + q = t$, $s + u = r$, and $4 \le t, r$, a vertex of $B_t^{(p,q)} \times B_r^{(s,u)}$
is branch-by-branch iff its degree equals $(t - 1)(r - 1)$. -/
theorem mem_branchProdSet_iff_degree_eq {p q t s u r : ℕ} (hpt : p + q = t) (hsr : s + u = r)
    (ht4 : 4 ≤ t) (hr4 : 4 ≤ r)
    {z : BipartiteSubdividedVert p q × BipartiteSubdividedVert s u} :
    z ∈ branchProdSet p q s u ↔
      ((bipartiteSubdividedClique p q).tensorProd (bipartiteSubdividedClique s u)).degree z =
        (t - 1) * (r - 1) := by
  refine ⟨degree_eq_of_mem_branchProdSet hpt hsr, fun hdeg ↦ ?_⟩
  by_contra hz
  have := degree_lt_of_not_mem_branchProdSet hpt hsr ht4 hr4 hz
  omega

/-- When $p + q = t$, $s + u = r$, and $4 \le t, r$, a vertex of $B_t^{(p,q)} \times B_r^{(s,u)}$
is branch-by-branch iff its degree is at least $(t - 1)(r - 1)$. -/
theorem mem_branchProdSet_iff_degree_ge {p q t s u r : ℕ} (hpt : p + q = t) (hsr : s + u = r)
    (ht4 : 4 ≤ t) (hr4 : 4 ≤ r)
    {z : BipartiteSubdividedVert p q × BipartiteSubdividedVert s u} :
    z ∈ branchProdSet p q s u ↔
      (t - 1) * (r - 1) ≤
        ((bipartiteSubdividedClique p q).tensorProd (bipartiteSubdividedClique s u)).degree z := by
  refine ⟨fun hz ↦ (degree_eq_of_mem_branchProdSet hpt hsr hz).ge, fun hdeg ↦ ?_⟩
  by_contra hz
  have := degree_lt_of_not_mem_branchProdSet hpt hsr ht4 hr4 hz
  omega

/-- When $p + q = t$, $s + u = r$, and $3 \le t, r$, the maximum degree of
$B_t^{(p,q)} \times B_r^{(s,u)}$ equals $(t - 1)(r - 1)$. -/
theorem maxDegree_bipartiteSubdividedClique_tensorProd {p q t s u r : ℕ}
    (hpt : p + q = t) (hsr : s + u = r) (ht3 : 3 ≤ t) (hr3 : 3 ≤ r) :
    ((bipartiteSubdividedClique p q).tensorProd (bipartiteSubdividedClique s u)).maxDegree =
      (t - 1) * (r - 1) := by
  refine le_antisymm (maxDegree_le_of_forall_degree_le _ ((t - 1) * (r - 1)) fun z ↦ ?_) ?_
  · rw [degree_bipartiteSubdividedClique_tensorProd]
    exact Nat.mul_le_mul (degree_bipartiteSubdividedClique_le hpt ht3 z.1)
      (degree_bipartiteSubdividedClique_le hsr hr3 z.2)
  · have hx : Nonempty (Fin p ⊕ Fin q) := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · exact ⟨.inr ⟨0, by omega⟩⟩
      · exact ⟨.inl ⟨0, hp⟩⟩
    have hy : Nonempty (Fin s ⊕ Fin u) := by
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · exact ⟨.inr ⟨0, by omega⟩⟩
      · exact ⟨.inl ⟨0, hs⟩⟩
    obtain ⟨x₀⟩ := hx
    obtain ⟨y₀⟩ := hy
    have hz : (Sum.inl x₀, Sum.inl y₀) ∈ branchProdSet p q s u := by
      simp [branchProdSet_def]
    rw [← degree_eq_of_mem_branchProdSet hpt hsr hz]
    exact ((bipartiteSubdividedClique p q).tensorProd
      (bipartiteSubdividedClique s u)).degree_le_maxDegree _

end ProductDegrees

/-! ### 3. Component Branch-Vertex Counts, Algebraic Gaps, and Immersion Exclusion -/

section CountsAndExclusion

/-- Branch-by-branch vertices lying in the same-parity component of
$B_t^{(p,q)} \times B_r^{(s,u)}$. -/
def samePartBranchSet (p q s u : ℕ) :
    Set (BipartiteSubdividedVert p q × BipartiteSubdividedVert s u) :=
  samePartComponentSet p q s u ∩ branchProdSet p q s u

theorem samePartBranchSet_def (p q s u : ℕ) :
    samePartBranchSet p q s u = samePartComponentSet p q s u ∩ branchProdSet p q s u := by rfl

/-- Branch-by-branch vertices lying in the opposite-parity component of
$B_t^{(p,q)} \times B_r^{(s,u)}$. -/
def diffPartBranchSet (p q s u : ℕ) :
    Set (BipartiteSubdividedVert p q × BipartiteSubdividedVert s u) :=
  diffPartComponentSet p q s u ∩ branchProdSet p q s u

theorem diffPartBranchSet_def (p q s u : ℕ) :
    diffPartBranchSet p q s u = diffPartComponentSet p q s u ∩ branchProdSet p q s u := by rfl

/-- Decomposition of `samePartBranchSet` as `(A × C) ∪ (B × D)`. -/
theorem samePartBranchSet_eq_union (p q s u : ℕ) :
    samePartBranchSet p q s u =
      (branchSetA p q ×ˢ branchSetA s u) ∪ (branchSetB p q ×ˢ branchSetB s u) := by
  ext z
  simp only [samePartBranchSet_def, Set.mem_inter_iff, mem_samePartComponentSet_iff,
    mem_branchProdSet_iff, Set.mem_union, Set.mem_prod,
    mem_branchSetA_iff_mem_branchSet_and_partColor,
    mem_branchSetB_iff_mem_branchSet_and_partColor, productParity_apply]
  cases partColor p q z.1 <;> cases partColor s u z.2 <;> simp

/-- Decomposition of `diffPartBranchSet` as `(A × D) ∪ (B × C)`. -/
theorem diffPartBranchSet_eq_union (p q s u : ℕ) :
    diffPartBranchSet p q s u =
      (branchSetA p q ×ˢ branchSetB s u) ∪ (branchSetB p q ×ˢ branchSetA s u) := by
  ext z
  simp only [diffPartBranchSet_def, Set.mem_inter_iff, mem_diffPartComponentSet_iff,
    mem_branchProdSet_iff, Set.mem_union, Set.mem_prod,
    mem_branchSetA_iff_mem_branchSet_and_partColor,
    mem_branchSetB_iff_mem_branchSet_and_partColor, productParity_apply]
  cases partColor p q z.1 <;> cases partColor s u z.2 <;> simp

theorem disjoint_branchFinsetA_prod {p q s u : ℕ}
    (S₁ : Finset (BipartiteSubdividedVert s u)) (S₂ : Finset (BipartiteSubdividedVert s u)) :
    Disjoint (branchFinsetA p q ×ˢ S₁) (branchFinsetB p q ×ˢ S₂) := by
  rw [← Finset.disjoint_coe, Finset.coe_product, Finset.coe_product, coe_branchFinsetA,
    coe_branchFinsetB, Set.disjoint_left]
  rintro ⟨x, y⟩ ⟨hx1, _⟩ ⟨hx2, _⟩
  exact Set.disjoint_left.mp (disjoint_branchSetA_branchSetB p q) hx1 hx2

/-- Finset counterpart of `samePartBranchSet`. -/
def samePartBranchFinset (p q s u : ℕ) :
    Finset (BipartiteSubdividedVert p q × BipartiteSubdividedVert s u) :=
  (branchFinsetA p q ×ˢ branchFinsetA s u).disjUnion
    (branchFinsetB p q ×ˢ branchFinsetB s u)
    (disjoint_branchFinsetA_prod _ _)

theorem samePartBranchFinset_def (p q s u : ℕ) :
    samePartBranchFinset p q s u =
      (branchFinsetA p q ×ˢ branchFinsetA s u).disjUnion
        (branchFinsetB p q ×ˢ branchFinsetB s u)
        (disjoint_branchFinsetA_prod _ _) := by rfl

/-- Finset counterpart of `diffPartBranchSet`. -/
def diffPartBranchFinset (p q s u : ℕ) :
    Finset (BipartiteSubdividedVert p q × BipartiteSubdividedVert s u) :=
  (branchFinsetA p q ×ˢ branchFinsetB s u).disjUnion
    (branchFinsetB p q ×ˢ branchFinsetA s u)
    (disjoint_branchFinsetA_prod _ _)

theorem diffPartBranchFinset_def (p q s u : ℕ) :
    diffPartBranchFinset p q s u =
      (branchFinsetA p q ×ˢ branchFinsetB s u).disjUnion
        (branchFinsetB p q ×ˢ branchFinsetA s u)
        (disjoint_branchFinsetA_prod _ _) := by rfl

@[simp] theorem coe_samePartBranchFinset (p q s u : ℕ) :
    (samePartBranchFinset p q s u :
      Set (BipartiteSubdividedVert p q × BipartiteSubdividedVert s u)) =
      samePartBranchSet p q s u := by
  rw [samePartBranchFinset_def, Finset.coe_disjUnion, Finset.coe_product, Finset.coe_product,
    coe_branchFinsetA, coe_branchFinsetA, coe_branchFinsetB, coe_branchFinsetB,
    ← samePartBranchSet_eq_union]

@[simp] theorem coe_diffPartBranchFinset (p q s u : ℕ) :
    (diffPartBranchFinset p q s u :
      Set (BipartiteSubdividedVert p q × BipartiteSubdividedVert s u)) =
      diffPartBranchSet p q s u := by
  rw [diffPartBranchFinset_def, Finset.coe_disjUnion, Finset.coe_product, Finset.coe_product,
    coe_branchFinsetA, coe_branchFinsetB, coe_branchFinsetB, coe_branchFinsetA,
    ← diffPartBranchSet_eq_union]

@[simp] theorem card_samePartBranchFinset (p q s u : ℕ) :
    #(samePartBranchFinset p q s u) = p * s + q * u := by
  rw [samePartBranchFinset_def, Finset.card_disjUnion,
    Finset.card_product, Finset.card_product, card_branchFinsetA, card_branchFinsetA,
    card_branchFinsetB, card_branchFinsetB]

@[simp] theorem card_diffPartBranchFinset (p q s u : ℕ) :
    #(diffPartBranchFinset p q s u) = p * u + q * s := by
  rw [diffPartBranchFinset_def, Finset.card_disjUnion,
    Finset.card_product, Finset.card_product, card_branchFinsetA, card_branchFinsetB,
    card_branchFinsetB, card_branchFinsetA]

/-- Exact number of branch-by-branch vertices in the same-parity component: $ps + qu$. -/
@[simp] theorem ncard_samePartBranchSet (p q s u : ℕ) :
    (samePartBranchSet p q s u).ncard = p * s + q * u := by
  rw [← coe_samePartBranchFinset, Set.ncard_coe_finset, card_samePartBranchFinset]

/-- Exact number of branch-by-branch vertices in the opposite-parity component: $pu + qs$. -/
@[simp] theorem ncard_diffPartBranchSet (p q s u : ℕ) :
    (diffPartBranchSet p q s u).ncard = p * u + q * s := by
  rw [← coe_diffPartBranchFinset, Set.ncard_coe_finset, card_diffPartBranchFinset]

/-- Every connected component of $B_t^{(p,q)} \times B_r^{(s,u)}$ ($2 \le p + q$, $2 \le s + u$)
contains either $ps + qu$ or $pu + qs$ branch-by-branch vertices. -/
theorem ncard_connectedComponent_supp_inter_branchProdSet {p q s u : ℕ}
    (hpq : 2 ≤ p + q) (hsu : 2 ≤ s + u)
    (K : ((bipartiteSubdividedClique p q).tensorProd
      (bipartiteSubdividedClique s u)).ConnectedComponent) :
    (K.supp ∩ branchProdSet p q s u).ncard = p * s + q * u ∨
      (K.supp ∩ branchProdSet p q s u).ncard = p * u + q * s := by
  rcases connectedComponent_supp_eq_or hpq hsu K with hK | hK <;> rw [hK]
  · exact Or.inl (by rw [← samePartBranchSet_def, ncard_samePartBranchSet])
  · exact Or.inr (by rw [← diffPartBranchSet_def, ncard_diffPartBranchSet])

/-- Upper bound on the number of branch-by-branch vertices in any connected component of
$B_t^{(p,q)} \times B_r^{(s,u)}$. -/
theorem ncard_connectedComponent_supp_inter_branchProdSet_le {p q s u : ℕ}
    (hpq : 2 ≤ p + q) (hsu : 2 ≤ s + u)
    (K : ((bipartiteSubdividedClique p q).tensorProd
      (bipartiteSubdividedClique s u)).ConnectedComponent) :
    (K.supp ∩ branchProdSet p q s u).ncard ≤ max (p * s + q * u) (p * u + q * s) := by
  rcases ncard_connectedComponent_supp_inter_branchProdSet hpq hsu K with h | h <;> rw [h]
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Subtraction-free algebraic identity for the same-parity branch-vertex gap:
$(ps + qu) + ((p - 1)(u - 1) + (q - 1)(s - 1)) = (t - 1)(r - 1) + 1$. -/
theorem add_gap_same_part_eq {p q t s u r : ℕ} (hpt : p + q = t) (hsr : s + u = r)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : 1 ≤ s) (hu : 1 ≤ u) :
    (p * s + q * u) + ((p - 1) * (u - 1) + (q - 1) * (s - 1)) = (t - 1) * (r - 1) + 1 := by
  obtain ⟨a, rfl⟩ : ∃ a, p = a + 1 := ⟨p - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = b + 1 := ⟨q - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, s = c + 1 := ⟨s - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, u = d + 1 := ⟨u - 1, by omega⟩
  subst hpt hsr
  simp only [Nat.add_sub_cancel]
  rw [show a + 1 + (b + 1) - 1 = a + b + 1 by omega,
    show c + 1 + (d + 1) - 1 = c + d + 1 by omega]
  ring

/-- Exact algebraic gap identity for the same-parity component:
$(t - 1)(r - 1) + 1 - (ps + qu) = (p - 1)(u - 1) + (q - 1)(s - 1)$. -/
theorem gap_same_part_eq {p q t s u r : ℕ} (hpt : p + q = t) (hsr : s + u = r)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : 1 ≤ s) (hu : 1 ≤ u) :
    (t - 1) * (r - 1) + 1 - (p * s + q * u) = (p - 1) * (u - 1) + (q - 1) * (s - 1) := by
  have h := add_gap_same_part_eq hpt hsr hp hq hs hu
  omega

/-- Subtraction-free algebraic identity for the opposite-parity branch-vertex gap:
$(pu + qs) + ((p - 1)(s - 1) + (q - 1)(u - 1)) = (t - 1)(r - 1) + 1$. -/
theorem add_gap_diff_part_eq {p q t s u r : ℕ} (hpt : p + q = t) (hsr : s + u = r)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : 1 ≤ s) (hu : 1 ≤ u) :
    (p * u + q * s) + ((p - 1) * (s - 1) + (q - 1) * (u - 1)) = (t - 1) * (r - 1) + 1 := by
  obtain ⟨a, rfl⟩ : ∃ a, p = a + 1 := ⟨p - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = b + 1 := ⟨q - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, s = c + 1 := ⟨s - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, u = d + 1 := ⟨u - 1, by omega⟩
  subst hpt hsr
  simp only [Nat.add_sub_cancel]
  rw [show a + 1 + (b + 1) - 1 = a + b + 1 by omega,
    show c + 1 + (d + 1) - 1 = c + d + 1 by omega]
  ring

/-- Exact algebraic gap identity for the opposite-parity component:
$(t - 1)(r - 1) + 1 - (pu + qs) = (p - 1)(s - 1) + (q - 1)(u - 1)$. -/
theorem gap_diff_part_eq {p q t s u r : ℕ} (hpt : p + q = t) (hsr : s + u = r)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : 1 ≤ s) (hu : 1 ≤ u) :
    (t - 1) * (r - 1) + 1 - (p * u + q * s) = (p - 1) * (s - 1) + (q - 1) * (u - 1) := by
  have h := add_gap_diff_part_eq hpt hsr hp hq hs hu
  omega

/-- For $p, q, s, u \ge 2$, the same-parity branch-vertex count falls short of
$(t - 1)(r - 1) + 1$ by at least $2$. -/
theorem two_le_gap_same_part {p q t s u r : ℕ} (hpt : p + q = t) (hsr : s + u = r)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 2 ≤ s) (hu : 2 ≤ u) :
    2 ≤ (t - 1) * (r - 1) + 1 - (p * s + q * u) := by
  rw [gap_same_part_eq hpt hsr (by omega) (by omega) (by omega) (by omega)]
  have h1 : 1 ≤ (p - 1) * (u - 1) := Nat.mul_pos (by omega) (by omega)
  have h2 : 1 ≤ (q - 1) * (s - 1) := Nat.mul_pos (by omega) (by omega)
  omega

/-- For $p, q, s, u \ge 2$, the opposite-parity branch-vertex count falls short of
$(t - 1)(r - 1) + 1$ by at least $2$. -/
theorem two_le_gap_diff_part {p q t s u r : ℕ} (hpt : p + q = t) (hsr : s + u = r)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 2 ≤ s) (hu : 2 ≤ u) :
    2 ≤ (t - 1) * (r - 1) + 1 - (p * u + q * s) := by
  rw [gap_diff_part_eq hpt hsr (by omega) (by omega) (by omega) (by omega)]
  have h1 : 1 ≤ (p - 1) * (s - 1) := Nat.mul_pos (by omega) (by omega)
  have h2 : 1 ≤ (q - 1) * (u - 1) := Nat.mul_pos (by omega) (by omega)
  omega

/-- Strict inequality $ps + qu < (t - 1)(r - 1) + 1$ for $p, q, s, u \ge 2$. -/
theorem branch_count_same_lt {p q t s u r : ℕ} (hpt : p + q = t) (hsr : s + u = r)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 2 ≤ s) (hu : 2 ≤ u) :
    p * s + q * u < (t - 1) * (r - 1) + 1 := by
  have hgap := two_le_gap_same_part hpt hsr hp hq hs hu
  omega

/-- Strict inequality $pu + qs < (t - 1)(r - 1) + 1$ for $p, q, s, u \ge 2$. -/
theorem branch_count_diff_lt {p q t s u r : ℕ} (hpt : p + q = t) (hsr : s + u = r)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 2 ≤ s) (hu : 2 ≤ u) :
    p * u + q * s < (t - 1) * (r - 1) + 1 := by
  have hgap := two_le_gap_diff_part hpt hsr hp hq hs hu
  omega

/-- Both components have strictly fewer than $(t - 1)(r - 1) + 1$ branch-by-branch vertices when
$p, q, s, u \ge 2$. -/
theorem max_branch_count_lt {p q t s u r : ℕ} (hpt : p + q = t) (hsr : s + u = r)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 2 ≤ s) (hu : 2 ≤ u) :
    max (p * s + q * u) (p * u + q * s) < (t - 1) * (r - 1) + 1 :=
  max_lt (branch_count_same_lt hpt hsr hp hq hs hu) (branch_count_diff_lt hpt hsr hp hq hs hu)

/-- General clique-immersion exclusion in $B_t^{(p,q)} \times B_r^{(s,u)}$ for any order
$m \ge (t - 1)(r - 1) + 1$ strictly exceeding $\max(ps + qu, pu + qs)$ whenever $4 \le t, r$. -/
theorem not_hasCliqueImmersion_bipartiteSubdividedClique_tensorProd_of_max_lt
    {p q t s u r m : ℕ} (hpt : p + q = t) (hsr : s + u = r) (ht4 : 4 ≤ t) (hr4 : 4 ≤ r)
    (hm_lt : max (p * s + q * u) (p * u + q * s) < m) (hm_ge : (t - 1) * (r - 1) + 1 ≤ m) :
    ¬ ((bipartiteSubdividedClique p q).tensorProd
      (bipartiteSubdividedClique s u)).HasCliqueImmersion m := by
  rw [hasCliqueImmersion_iff, hasImmersion_iff]
  rintro ⟨f, hf⟩
  let G := (bipartiteSubdividedClique p q).tensorProd (bipartiteSubdividedClique s u)
  have hm0 : 0 < m := by omega
  let i₀ : Fin m := ⟨0, hm0⟩
  let K : G.ConnectedComponent := G.connectedComponentMk (f i₀)
  have hsub : Set.range f ⊆ K.supp ∩ branchProdSet p q s u := by
    rintro _ ⟨i, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [ConnectedComponent.mem_supp_iff]
      exact isImmersion_top_connectedComponentMk_eq hf i i₀
    · rw [mem_branchProdSet_iff_degree_ge hpt hsr ht4 hr4]
      have hdeg := isImmersion_top_degree_ge hf i
      omega
  have hcard : m ≤ (K.supp ∩ branchProdSet p q s u).ncard := by
    have hfin : (K.supp ∩ branchProdSet p q s u).Finite := Set.toFinite _
    have hrange : (Set.range f).ncard = m := by
      rw [Set.ncard_range_of_injective hf.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [← hrange]
    exact Set.ncard_le_ncard hsub hfin
  have hle : (K.supp ∩ branchProdSet p q s u).ncard ≤ max (p * s + q * u) (p * u + q * s) :=
    ncard_connectedComponent_supp_inter_branchProdSet_le (by omega) (by omega) K
  omega

/-- Whenever $p + q = t$, $s + u = r$, and $p, q, s, u \ge 2$, the direct product
$B_t^{(p,q)} \times B_r^{(s,u)}$ contains no $K_{(t-1)(r-1)+1}$-immersion. -/
theorem not_hasCliqueImmersion_bipartiteSubdividedClique_tensorProd
    {p q t s u r : ℕ} (hpt : p + q = t) (hsr : s + u = r)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 2 ≤ s) (hu : 2 ≤ u) :
    ¬ ((bipartiteSubdividedClique p q).tensorProd
      (bipartiteSubdividedClique s u)).HasCliqueImmersion ((t - 1) * (r - 1) + 1) :=
  not_hasCliqueImmersion_bipartiteSubdividedClique_tensorProd_of_max_lt hpt hsr
    (by omega) (by omega) (max_branch_count_lt hpt hsr hp hq hs hu) le_rfl

end CountsAndExclusion

/-! ### 4. Main Proposition, Disproof of the Conjecture, Infinite Family, and Witness -/

section MainResults

/-- Main counterexample proposition: for $p + q = t$, $s + u = r$, and $p, q, s, u \ge 2$,
$\mathrm{im}(B_t^{(p,q)}) = t$ and $\mathrm{im}(B_r^{(s,u)}) = r$, while
$\mathrm{im}(B_t^{(p,q)} \times B_r^{(s,u)}) < (t - 1)(r - 1) + 1$. -/
theorem immersionNum_bipartiteSubdividedClique_tensorProd_lt
    {p q t s u r : ℕ} (hpt : p + q = t) (hsr : s + u = r)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 2 ≤ s) (hu : 2 ≤ u) :
    immersionNum (bipartiteSubdividedClique p q) = t ∧
      immersionNum (bipartiteSubdividedClique s u) = r ∧
      immersionNum
        ((bipartiteSubdividedClique p q).tensorProd (bipartiteSubdividedClique s u)) <
        (t - 1) * (r - 1) + 1 :=
  ⟨immersionNum_bipartiteSubdividedClique hpt (by omega),
   immersionNum_bipartiteSubdividedClique hsr (by omega),
   immersionNum_lt_iff.mpr
     (not_hasCliqueImmersion_bipartiteSubdividedClique_tensorProd hpt hsr hp hq hs hu)⟩

/-- Standalone strict inequality for the immersion number of
$B_t^{(p,q)} \times B_r^{(s,u)}$. -/
theorem immersionNum_tensorProd_lt_conjectured_bound
    {p q t s u r : ℕ} (hpt : p + q = t) (hsr : s + u = r)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 2 ≤ s) (hu : 2 ≤ u) :
    immersionNum
      ((bipartiteSubdividedClique p q).tensorProd (bipartiteSubdividedClique s u)) <
      (t - 1) * (r - 1) + 1 :=
  (immersionNum_bipartiteSubdividedClique_tensorProd_lt hpt hsr hp hq hs hu).2.2

/-- Unconditional refutation of the direct-product clique immersion conjecture, witnessed by
$B_4^{(2,2)} \times B_4^{(2,2)}$. -/
theorem not_directProductCliqueImmersionConjecture :
    ¬ DirectProductCliqueImmersionConjecture := by
  rw [directProductCliqueImmersionConjecture_iff.{0, 0}]
  intro hconj
  have : Nonempty (BipartiteSubdividedVert 2 2) := ⟨.inl (.inl 0)⟩
  have hmain := immersionNum_bipartiteSubdividedClique_tensorProd_lt
    (p := 2) (q := 2) (t := 4) (s := 2) (u := 2) (r := 4)
    rfl rfl le_rfl le_rfl le_rfl le_rfl
  have hle := hconj (BipartiteSubdividedVert 2 2) (BipartiteSubdividedVert 2 2)
    (bipartiteSubdividedClique 2 2) (bipartiteSubdividedClique 2 2) 4 4 hmain.1 hmain.2.1
  omega

/-- For every pair of integers $t, r \ge 4$, there exist finite connected bipartite graphs $G$ and
$H$ on `Fin n` and `Fin m` with $\mathrm{im}(G) = t$, $\mathrm{im}(H) = r$, and
$\mathrm{im}(G \times H) < (t - 1)(r - 1) + 1$. -/
theorem exists_connected_bipartite_counterexample_of_ge_four
    {t r : ℕ} (ht : 4 ≤ t) (hr : 4 ≤ r) :
    ∃ (n m : ℕ) (_ : NeZero n) (_ : NeZero m)
      (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)),
      G.Connected ∧ G.IsBipartite ∧ H.Connected ∧ H.IsBipartite ∧
        immersionNum G = t ∧ immersionNum H = r ∧
        immersionNum (G.tensorProd H) < (t - 1) * (r - 1) + 1 := by
  let q := t - 2
  let u := r - 2
  have hpt : 2 + q = t := by omega
  have hsr : 2 + u = r := by omega
  have hq : 2 ≤ q := by omega
  have hu : 2 ≤ u := by omega
  let V := BipartiteSubdividedVert 2 q
  let W := BipartiteSubdividedVert 2 u
  let n := Fintype.card V
  let m := Fintype.card W
  have : Nonempty V := ⟨.inl (.inl 0)⟩
  have : Nonempty W := ⟨.inl (.inl 0)⟩
  have hne_n : NeZero n := ⟨Fintype.card_ne_zero⟩
  have hne_m : NeZero m := ⟨Fintype.card_ne_zero⟩
  let eV : Fin n ≃ V := (Fintype.equivFin V).symm
  let eW : Fin m ≃ W := (Fintype.equivFin W).symm
  let G : SimpleGraph (Fin n) := (bipartiteSubdividedClique 2 q).comap eV
  let H : SimpleGraph (Fin m) := (bipartiteSubdividedClique 2 u).comap eW
  let isoG : G ≃g bipartiteSubdividedClique 2 q := ⟨eV, Iff.rfl⟩
  let isoH : H ≃g bipartiteSubdividedClique 2 u := ⟨eW, Iff.rfl⟩
  have hGconn : G.Connected :=
    isoG.connected_iff.mpr (connected_bipartiteSubdividedClique (by omega))
  have hHconn : H.Connected :=
    isoH.connected_iff.mpr (connected_bipartiteSubdividedClique (by omega))
  have hGbip : G.IsBipartite := by
    obtain ⟨c⟩ := isBipartite_bipartiteSubdividedClique 2 q
    exact ⟨c.comp isoG.toHom⟩
  have hHbip : H.IsBipartite := by
    obtain ⟨c⟩ := isBipartite_bipartiteSubdividedClique 2 u
    exact ⟨c.comp isoH.toHom⟩
  have hmain := immersionNum_bipartiteSubdividedClique_tensorProd_lt hpt hsr le_rfl hq le_rfl hu
  have himG : immersionNum G = t := (immersionNum_congr isoG).trans hmain.1
  have himH : immersionNum H = r := (immersionNum_congr isoH).trans hmain.2.1
  have himGH : immersionNum (G.tensorProd H) < (t - 1) * (r - 1) + 1 := by
    rw [immersionNum_congr (isoG.tensorProdCongr isoH)]
    exact hmain.2.2
  exact ⟨n, m, hne_n, hne_m, G, H, hGconn, hGbip, hHconn, hHbip, himG, himH, himGH⟩

/-- Concrete smallest intended-domain witness $B_4^{(2,2)} \times B_4^{(2,2)}$: each factor is a
$6$-vertex, $8$-edge connected bipartite graph with clique immersion number $4$, yet their direct
product has clique immersion number strictly less than $(4 - 1)(4 - 1) + 1 = 10$. -/
theorem smallest_counterexample_bipartiteSubdividedClique_two_two :
    Fintype.card (BipartiteSubdividedVert 2 2) = 6 ∧
      #(bipartiteSubdividedClique 2 2).edgeFinset = 8 ∧
      (bipartiteSubdividedClique 2 2).Connected ∧
      (bipartiteSubdividedClique 2 2).IsBipartite ∧
      immersionNum (bipartiteSubdividedClique 2 2) = 4 ∧
      immersionNum ((bipartiteSubdividedClique 2 2).tensorProd
        (bipartiteSubdividedClique 2 2)) < 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using card_bipartiteSubdividedVert (p := 2) (q := 2) (t := 4) rfl
  · simp [card_edgeFinset_bipartiteSubdividedClique]
  · exact connected_bipartiteSubdividedClique (by omega)
  · exact isBipartite_bipartiteSubdividedClique 2 2
  · exact immersionNum_bipartiteSubdividedClique (p := 2) (q := 2) (t := 4) rfl (by omega)
  · exact (immersionNum_bipartiteSubdividedClique_tensorProd_lt
      (p := 2) (q := 2) (t := 4) (s := 2) (u := 2) (r := 4)
      rfl rfl le_rfl le_rfl le_rfl le_rfl).2.2

/-- Concrete structural witness for $B_4^{(2,2)} \times B_4^{(2,2)}$: the product graph has $36$
vertices, $2$ connected components, maximum degree $9$, and $8$ branch-by-branch vertices in each
component. -/
theorem tensorProd_two_two_witness :
    Fintype.card (BipartiteSubdividedVert 2 2 × BipartiteSubdividedVert 2 2) = 36 ∧
      Nat.card ((bipartiteSubdividedClique 2 2).tensorProd
        (bipartiteSubdividedClique 2 2)).ConnectedComponent = 2 ∧
      ((bipartiteSubdividedClique 2 2).tensorProd
        (bipartiteSubdividedClique 2 2)).maxDegree = 9 ∧
      (samePartBranchSet 2 2 2 2).ncard = 8 ∧
      (diffPartBranchSet 2 2 2 2).ncard = 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, card_bipartiteSubdividedVert (p := 2) (q := 2) (t := 4) rfl]
    decide
  · exact card_connectedComponent_bipartiteSubdividedClique_tensorProd (by omega) (by omega)
  · exact maxDegree_bipartiteSubdividedClique_tensorProd
      (p := 2) (q := 2) (t := 4) (s := 2) (u := 2) (r := 4) rfl rfl (by omega) (by omega)
  · simp
  · simp

end MainResults

end Papers.arxiv_2605_28518
