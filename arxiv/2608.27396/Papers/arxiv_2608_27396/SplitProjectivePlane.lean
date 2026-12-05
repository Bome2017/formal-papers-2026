module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpan Sadhukhan, Suraj Kumar Sahoo, "Sharp
   quadratic χ-binding functions for powers of bipartite graphs", arXiv:2608.27396,
   https://arxiv.org/abs/2608.27396. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27396.ProjectivePlane
public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Split Projective-Plane Graph $\Gamma_q$

This module formalizes the split projective-plane graph $\Gamma_q = (A_q, B_q, E_q)$ from
Section 4 (`Results.tex`, Construction `\label{def:sppg}`) of Sadhukhan and Sahoo
(`arXiv:2608.27396`), together with:

1. **Lemma 4.1 (`lem:basic-split`)**: for every sign assignment $\xi$, $\Gamma_q(\xi)$ is
   bipartite, $C_4$-free, and satisfies $\Delta(\Gamma_q(\xi)) \le q + 1$ (with every
   point-vertex having degree $q + 1$).
2. **Adjacency characterizations in $\Gamma_q^2$**: exact characterizations of adjacency inside
   the point part $A_q$, inside the signed line part $B_q$, and across the bipartition.
3. **Deterministic reduction to Theorem 4.3 (`thm:r=2 lower bound`)**: bounds
   $\chi(\Gamma_q^2) \ge (q^2 + q + 1) / 13$ from $\alpha(\Gamma_q^2[A_q]) \le 13$,
   $\omega(\Gamma_q^2) \le 4q$ from $\omega(\Gamma_q^2[A_q]) < 4q$ and
   $\omega(\Gamma_q^2[B_q]) < 4q$, and $\omega(\Gamma_q^2) \ge q + 2$ from closed neighborhoods
   of point-vertices.
-/

public section

namespace Papers.arxiv_2608_27396

open SimpleGraph

/-! ### 1. Construction of the split projective-plane graph $\Gamma_q$ -/

section Construction

variable (K : Type*) [Field K]

/-- Vertex set of the split projective-plane graph $\Gamma_q$: point-vertices $A_q$ on the left
and signed line-vertices $B_q = \{b_{\ell, i} : \ell \in \mathcal{L}_q, i \in \{0, 1\}\}$ on the
right. -/
abbrev SplitPGVert : Type _ := PGPoint K ⊕ (PGLine K × Bool)

/-- The point-vertex bipartition class $A_q \subseteq V(\Gamma_q)$. -/
def pointPart : Set (SplitPGVert K) := Set.range Sum.inl

/-- The signed line-vertex bipartition class $B_q \subseteq V(\Gamma_q)$. -/
def linePart : Set (SplitPGVert K) := Set.range Sum.inr

/-- Every point-vertex lies in `pointPart K`. -/
@[simp]
theorem inl_mem_pointPart (p : PGPoint K) :
    Sum.inl p ∈ pointPart K :=
  ⟨p, rfl⟩

/-- Every signed line-vertex lies in `linePart K`. -/
@[simp]
theorem inr_mem_linePart (li : PGLine K × Bool) :
    Sum.inr li ∈ linePart K :=
  ⟨li, rfl⟩

/-- Adjacency predicate of the split projective-plane graph $\Gamma_q(\xi)$: a point $p$ is
adjacent to $b_{\ell, i}$ precisely when $p \in \ell$ and $\xi(p, \ell) = i$. -/
private def splitPGAdj (ξ : PGIncidence K → Bool) : SplitPGVert K → SplitPGVert K → Prop
  | Sum.inl p, Sum.inr (l, i) => ∃ h : p ∈ l, ξ ⟨(p, l), h⟩ = i
  | Sum.inr (l, i), Sum.inl p => ∃ h : p ∈ l, ξ ⟨(p, l), h⟩ = i
  | _, _ => False

/-- The split projective-plane graph $\Gamma_q(\xi)$ associated to an incidence sign assignment
$\xi : \mathrm{PGIncidence}\;K \to \mathrm{Bool}$. -/
def splitPG (ξ : PGIncidence K → Bool) : SimpleGraph (SplitPGVert K) where
  Adj := splitPGAdj K ξ
  symm := ⟨by
    rintro (p | ⟨l, i⟩) (q | ⟨m, j⟩) h
    · exact h.elim
    · exact h
    · exact h
    · exact h.elim⟩
  loopless := ⟨by
    rintro (p | ⟨l, i⟩) h
    · exact h
    · exact h⟩

variable {K}

/-- Point-to-line adjacency in $\Gamma_q(\xi)$. -/
@[simp]
theorem splitPG_adj_inl_inr (ξ : PGIncidence K → Bool) (p : PGPoint K) (l : PGLine K)
    (i : Bool) :
    (splitPG K ξ).Adj (Sum.inl p) (Sum.inr (l, i)) ↔ ∃ h : p ∈ l, ξ ⟨(p, l), h⟩ = i :=
  Iff.rfl

/-- Line-to-point adjacency in $\Gamma_q(\xi)$. -/
@[simp]
theorem splitPG_adj_inr_inl (ξ : PGIncidence K → Bool) (l : PGLine K) (i : Bool)
    (p : PGPoint K) :
    (splitPG K ξ).Adj (Sum.inr (l, i)) (Sum.inl p) ↔ ∃ h : p ∈ l, ξ ⟨(p, l), h⟩ = i :=
  Iff.rfl

/-- No two point-vertices are adjacent in $\Gamma_q(\xi)$. -/
@[simp]
theorem splitPG_adj_inl_inl (ξ : PGIncidence K → Bool) (p₁ p₂ : PGPoint K) :
    ¬ (splitPG K ξ).Adj (Sum.inl p₁) (Sum.inl p₂) :=
  id

/-- No two signed line-vertices are adjacent in $\Gamma_q(\xi)$. -/
@[simp]
theorem splitPG_adj_inr_inr (ξ : PGIncidence K → Bool) (li₁ li₂ : PGLine K × Bool) :
    ¬ (splitPG K ξ).Adj (Sum.inr li₁) (Sum.inr li₂) :=
  id

/-- Decidable adjacency for $\Gamma_q(\xi)$ (using classical decidability of incidence). -/
noncomputable instance instDecidableRelSplitPGAdj (ξ : PGIncidence K → Bool) :
    DecidableRel (splitPG K ξ).Adj := fun u v ↦ by
  cases u with
  | inl p =>
    cases v with
    | inl q => exact isFalse (splitPG_adj_inl_inl ξ p q)
    | inr li =>
      rcases li with ⟨l, i⟩
      rw [splitPG_adj_inl_inr]
      exact inferInstance
  | inr li =>
    cases v with
    | inl p =>
      rcases li with ⟨l, i⟩
      rw [splitPG_adj_inr_inl]
      exact inferInstance
    | inr mj => exact isFalse (splitPG_adj_inr_inr ξ li mj)

variable (K)

/-- The subgraph of $\Gamma_q(\xi)^2$ on the point-vertices $A_q$, pulled back along `Sum.inl`. -/
abbrev splitPGSquarePoint (ξ : PGIncidence K → Bool) :
    SimpleGraph (PGPoint K) :=
  ((splitPG K ξ).graphPower 2).comap Sum.inl

/-- The subgraph of $\Gamma_q(\xi)^2$ on the signed line-vertices $B_q$, pulled back along
`Sum.inr`. -/
abbrev splitPGSquareLine (ξ : PGIncidence K → Bool) :
    SimpleGraph (PGLine K × Bool) :=
  ((splitPG K ξ).graphPower 2).comap Sum.inr

/-- `splitPGSquarePoint K ξ` is isomorphic to the induced subgraph $\Gamma_q^2[A_q]$. -/
noncomputable def splitPGSquarePoint_iso_induce (ξ : PGIncidence K → Bool) :
    splitPGSquarePoint K ξ ≃g ((splitPG K ξ).graphPower 2).induce (pointPart K) where
  toFun p := ⟨Sum.inl p, ⟨p, rfl⟩⟩
  invFun v := v.2.choose
  left_inv p := Sum.inl.inj (⟨p, rfl⟩ : Sum.inl p ∈ pointPart K).choose_spec
  right_inv v := by
    apply Subtype.ext
    exact v.2.choose_spec
  map_rel_iff' := Iff.rfl

/-- `splitPGSquareLine K ξ` is isomorphic to the induced subgraph $\Gamma_q^2[B_q]$. -/
noncomputable def splitPGSquareLine_iso_induce (ξ : PGIncidence K → Bool) :
    splitPGSquareLine K ξ ≃g ((splitPG K ξ).graphPower 2).induce (linePart K) where
  toFun li := ⟨Sum.inr li, ⟨li, rfl⟩⟩
  invFun v := v.2.choose
  left_inv li := Sum.inr.inj (⟨li, rfl⟩ : Sum.inr li ∈ linePart K).choose_spec
  right_inv v := by
    apply Subtype.ext
    exact v.2.choose_spec
  map_rel_iff' := Iff.rfl

end Construction

/-! ### 2. Basic properties of $\Gamma_q$ (Lemma 4.1 / `lem:basic-split`) -/

section BasicProperties

variable (K : Type*) [Field K]

/-- The bipartition `(pointPart K, linePart K)` witnesses that $\Gamma_q(\xi)$ is bipartite. -/
theorem splitPG_isBipartiteWith (ξ : PGIncidence K → Bool) :
    (splitPG K ξ).IsBipartiteWith (pointPart K) (linePart K) where
  disjoint := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨li, h⟩
    exact Sum.inl_ne_inr h.symm
  mem_of_adj := by
    rintro (p | li) (q | mj) h
    · exact (splitPG_adj_inl_inl ξ p q h).elim
    · exact Or.inl ⟨⟨p, rfl⟩, ⟨mj, rfl⟩⟩
    · exact Or.inr ⟨⟨li, rfl⟩, ⟨q, rfl⟩⟩
    · exact (splitPG_adj_inr_inr ξ li mj h).elim

/-- For every sign assignment $\xi$, the graph $\Gamma_q(\xi)$ is bipartite. -/
theorem splitPG_isBipartite (ξ : PGIncidence K → Bool) : (splitPG K ξ).IsBipartite :=
  (splitPG_isBipartiteWith K ξ).isBipartite

/-- Two distinct point-vertices in $\Gamma_q(\xi)$ have at most one common neighbor. -/
private theorem eq_of_splitPG_adj_points {ξ : PGIncidence K → Bool} {p₁ p₂ : PGPoint K}
    {v₁ v₂ : SplitPGVert K} (hp : p₁ ≠ p₂)
    (h11 : (splitPG K ξ).Adj (Sum.inl p₁) v₁) (h21 : (splitPG K ξ).Adj (Sum.inl p₂) v₁)
    (h12 : (splitPG K ξ).Adj (Sum.inl p₁) v₂) (h22 : (splitPG K ξ).Adj (Sum.inl p₂) v₂) :
    v₁ = v₂ := by
  cases v₁ with
  | inl q => exact (splitPG_adj_inl_inl ξ p₁ q h11).elim
  | inr li₁ =>
    cases v₂ with
    | inl q => exact (splitPG_adj_inl_inl ξ p₁ q h12).elim
    | inr li₂ =>
      rcases li₁ with ⟨l₁, i₁⟩
      rcases li₂ with ⟨l₂, i₂⟩
      rw [splitPG_adj_inl_inr] at h11 h21 h12 h22
      rcases h11 with ⟨hm11, hi11⟩
      rcases h21 with ⟨hm21, _⟩
      rcases h12 with ⟨hm12, hi12⟩
      rcases h22 with ⟨hm22, _⟩
      have hl : l₁ = l₂ :=
        (eq_joinLine_of_mem hp hm11 hm21).trans (eq_joinLine_of_mem hp hm12 hm22).symm
      subst hl
      have hi : i₁ = i₂ := hi11.symm.trans hi12
      subst hi
      rfl

/-- For every sign assignment $\xi$, the split projective-plane graph $\Gamma_q(\xi)$ is
$C_4$-free. -/
theorem splitPG_c4Free (ξ : PGIncidence K → Bool) :
    (SimpleGraph.cycleGraph 4).Free (splitPG K ξ) := by
  intro ⟨f⟩
  have h01 : (splitPG K ξ).Adj (f 0) (f 1) := f.toHom.map_rel (by decide)
  have h12 : (splitPG K ξ).Adj (f 1) (f 2) := f.toHom.map_rel (by decide)
  have h23 : (splitPG K ξ).Adj (f 2) (f 3) := f.toHom.map_rel (by decide)
  have h30 : (splitPG K ξ).Adj (f 3) (f 0) := f.toHom.map_rel (by decide)
  have hne02 : f 0 ≠ f 2 := fun h ↦ by
    have := f.injective h
    exact absurd this (by decide)
  have hne13 : f 1 ≠ f 3 := fun h ↦ by
    have := f.injective h
    exact absurd this (by decide)
  cases hf0 : f 0 with
  | inl p₀ =>
    rw [hf0] at h01 h30
    cases hf1 : f 1 with
    | inl q => rw [hf1] at h01; exact splitPG_adj_inl_inl ξ p₀ q h01
    | inr li₁ =>
      rw [hf1] at h12
      cases hf2 : f 2 with
      | inr mj => rw [hf2] at h12; exact splitPG_adj_inr_inr ξ li₁ mj h12
      | inl p₂ =>
        have hp : p₀ ≠ p₂ := fun h ↦ hne02 (by rw [hf0, hf2, h])
        have h21 : (splitPG K ξ).Adj (Sum.inl p₂) (f 1) := by
          rw [hf1, ← hf2]; exact h12.symm
        have h23' : (splitPG K ξ).Adj (Sum.inl p₂) (f 3) := by
          rw [← hf2]; exact h23
        have h03 : (splitPG K ξ).Adj (Sum.inl p₀) (f 3) := h30.symm
        exact hne13 (eq_of_splitPG_adj_points K hp h01 h21 h03 h23')
  | inr li₀ =>
    rw [hf0] at h01 h30
    cases hf1 : f 1 with
    | inr mj => rw [hf1] at h01; exact splitPG_adj_inr_inr ξ li₀ mj h01
    | inl p₁ =>
      rw [hf1] at h12
      cases hf3 : f 3 with
      | inr mj => rw [hf3] at h30; exact splitPG_adj_inr_inr ξ mj li₀ h30
      | inl p₃ =>
        have hp : p₁ ≠ p₃ := fun h ↦ hne13 (by rw [hf1, hf3, h])
        have h10 : (splitPG K ξ).Adj (Sum.inl p₁) (f 0) := by
          rw [hf0, ← hf1]; exact h01.symm
        have h30' : (splitPG K ξ).Adj (Sum.inl p₃) (f 0) := by
          rw [hf0, ← hf3]; exact h30
        have h32 : (splitPG K ξ).Adj (Sum.inl p₃) (f 2) := by
          have h23' : (splitPG K ξ).Adj (f 2) (Sum.inl p₃) := by
            rw [← hf3]; exact h23
          exact h23'.symm
        exact hne02 (eq_of_splitPG_adj_points K hp h10 h30' h12 h32)

variable {K}

/-- Every point-vertex in $\Gamma_q(\xi)$ has degree exactly $q + 1$. -/
theorem splitPG_degree_point [Fintype K] (ξ : PGIncidence K → Bool)
    (p : PGPoint K) :
    (splitPG K ξ).degree (Sum.inl p) = Fintype.card K + 1 := by
  classical
  have hL : Nonempty (PGLine K) := by
    rw [← Fintype.card_pos_iff, card_pgLine]
    positivity
  obtain ⟨l₀⟩ := hL
  rw [SimpleGraph.degree, ← card_lines_through_point p]
  refine Finset.card_bij (fun (v : SplitPGVert K) _ ↦ Sum.elim (fun _ ↦ l₀) Prod.fst v) ?_ ?_ ?_
  · intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    cases v with
    | inl q => exact (splitPG_adj_inl_inl ξ p q hv).elim
    | inr li =>
      rcases li with ⟨l, i⟩
      rw [splitPG_adj_inl_inr] at hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ l, hv.1⟩
  · intro v₁ hv₁ v₂ hv₂ heq
    rw [SimpleGraph.mem_neighborFinset] at hv₁ hv₂
    cases v₁ with
    | inl q => exact (splitPG_adj_inl_inl ξ p q hv₁).elim
    | inr li₁ =>
      cases v₂ with
      | inl q => exact (splitPG_adj_inl_inl ξ p q hv₂).elim
      | inr li₂ =>
        rcases li₁ with ⟨l₁, i₁⟩
        rcases li₂ with ⟨l₂, i₂⟩
        dsimp only [Sum.elim_inr] at heq
        subst heq
        rw [splitPG_adj_inl_inr] at hv₁ hv₂
        rcases hv₁ with ⟨h1, hi1⟩
        rcases hv₂ with ⟨_, hi2⟩
        rw [← hi1, ← hi2]
  · intro l hl
    rw [Finset.mem_filter] at hl
    refine ⟨Sum.inr (l, ξ ⟨(p, l), hl.2⟩), ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset, splitPG_adj_inl_inr]
    exact ⟨hl.2, rfl⟩

/-- Every signed line-vertex in $\Gamma_q(\xi)$ has degree at most $q + 1$. -/
theorem splitPG_degree_line_le [Fintype K] (ξ : PGIncidence K → Bool)
    (li : PGLine K × Bool) :
    (splitPG K ξ).degree (Sum.inr li) ≤ Fintype.card K + 1 := by
  classical
  have hP : Nonempty (PGPoint K) := by
    rw [← Fintype.card_pos_iff, card_pgPoint]
    positivity
  obtain ⟨p₀⟩ := hP
  rcases li with ⟨l, i⟩
  rw [SimpleGraph.degree, ← card_points_on_line l]
  refine Finset.card_le_card_of_injOn (Sum.elim id (fun _ ↦ p₀)) ?_ ?_
  · intro v hv
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hv
    cases v with
    | inr mj => exact (splitPG_adj_inr_inr ξ (l, i) mj hv).elim
    | inl p =>
      rw [splitPG_adj_inr_inl] at hv
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hv.1⟩)
  · intro v₁ hv₁ v₂ hv₂ heq
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hv₁ hv₂
    cases v₁ with
    | inr mj => exact (splitPG_adj_inr_inr ξ (l, i) mj hv₁).elim
    | inl p₁ =>
      cases v₂ with
      | inr mj => exact (splitPG_adj_inr_inr ξ (l, i) mj hv₂).elim
      | inl p₂ =>
        dsimp only [Sum.elim_inl, id_eq] at heq
        rw [heq]

/-- For every sign assignment $\xi$, the maximum degree of $\Gamma_q(\xi)$ is at most $q + 1$. -/
theorem splitPG_maxDegree_le [Fintype K] (ξ : PGIncidence K → Bool) :
    (splitPG K ξ).maxDegree ≤ Fintype.card K + 1 := by
  classical
  have hne : Nonempty (SplitPGVert K) := by
    have hP : Nonempty (PGPoint K) := by
      rw [← Fintype.card_pos_iff, card_pgPoint]
      positivity
    exact ⟨Sum.inl hP.some⟩
  obtain ⟨v, hv⟩ := (splitPG K ξ).exists_maximal_degree_vertex
  rw [hv]
  cases v with
  | inl p => exact (splitPG_degree_point ξ p).le
  | inr li => exact splitPG_degree_line_le ξ li

end BasicProperties

/-! ### 3. Adjacency characterizations in $\Gamma_q^2$ -/

section SquareAdjacency

variable {K : Type*} [Field K]

/-- Two vertices in a bipartite graph at distance at most $2$ in the same part have a common
neighbor. -/
private theorem exists_common_neighbor_of_edist_le_two {V : Type*} {G : SimpleGraph V}
    {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (hed : G.edist u v ≤ 2) :
    ∃ w : V, G.Adj u w ∧ G.Adj w v := by
  have hlt : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (by simp) hed
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hlt
  have hlen : p.length ≤ 2 := by
    rw [← hp] at hed
    exact Nat.cast_le.mp hed
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ w _ hadj₁ p₁ =>
    cases p₁ with
    | nil => exact (hnadj hadj₁).elim
    | @cons _ z _ hadj₂ p₂ =>
      cases p₂ with
      | nil => exact ⟨w, hadj₁, hadj₂⟩
      | cons _ _ =>
        simp only [SimpleGraph.Walk.length_cons] at hlen
        omega

/-- Two distinct vertices with a common neighbor are at extended distance at most $2$. -/
private theorem edist_le_two_of_common_neighbor {V : Type*} {G : SimpleGraph V}
    {u v w : V} (h1 : G.Adj u w) (h2 : G.Adj w v) : G.edist u v ≤ 2 := by
  let hw : G.Walk u v := SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil)
  exact (G.edist_le hw).trans (by simp [hw])

/-- Exact adjacency characterization in $\Gamma_q^2[A_q]$: distinct points $p_1, p_2$ are
adjacent in $\Gamma_q^2$ iff $\xi(p_1, p_1 p_2) = \xi(p_2, p_1 p_2)$. -/
theorem splitPG_graphPower_two_adj_point_iff (ξ : PGIncidence K → Bool) {p₁ p₂ : PGPoint K} :
    (splitPGSquarePoint K ξ).Adj p₁ p₂ ↔
      ∃ hne : p₁ ≠ p₂,
        ξ ⟨(p₁, joinLine hne), left_mem_joinLine hne⟩ =
          ξ ⟨(p₂, joinLine hne), right_mem_joinLine hne⟩ := by
  simp only [splitPGSquarePoint, SimpleGraph.comap_adj, SimpleGraph.graphPower_adj, ne_eq,
    Sum.inl.injEq]
  constructor
  · rintro ⟨hne, hed⟩
    obtain ⟨w, h1, h2⟩ :=
      exists_common_neighbor_of_edist_le_two (Sum.inl_injective.ne hne)
        (splitPG_adj_inl_inl ξ p₁ p₂) hed
    cases w with
    | inl q => exact (splitPG_adj_inl_inl ξ p₁ q h1).elim
    | inr li =>
      rcases li with ⟨l, i⟩
      rw [splitPG_adj_inl_inr] at h1
      rw [splitPG_adj_inr_inl] at h2
      rcases h1 with ⟨hm1, hi1⟩
      rcases h2 with ⟨hm2, hi2⟩
      have hl : l = joinLine hne := eq_joinLine_of_mem hne hm1 hm2
      subst hl
      exact ⟨hne, hi1.trans hi2.symm⟩
  · rintro ⟨hne, hξ⟩
    refine ⟨hne, ?_⟩
    set l := joinLine hne
    set i := ξ ⟨(p₁, l), left_mem_joinLine hne⟩
    refine edist_le_two_of_common_neighbor (w := Sum.inr (l, i)) ?_ ?_
    · rw [splitPG_adj_inl_inr]
      exact ⟨left_mem_joinLine hne, rfl⟩
    · rw [splitPG_adj_inr_inl]
      exact ⟨right_mem_joinLine hne, hξ.symm⟩

/-- Point-side square adjacency for explicitly distinct points $p_1 \ne p_2$. -/
theorem splitPG_graphPower_two_adj_point_iff_of_ne (ξ : PGIncidence K → Bool)
    {p₁ p₂ : PGPoint K} (hne : p₁ ≠ p₂) :
    (splitPGSquarePoint K ξ).Adj p₁ p₂ ↔
      ξ ⟨(p₁, joinLine hne), left_mem_joinLine hne⟩ =
        ξ ⟨(p₂, joinLine hne), right_mem_joinLine hne⟩ := by
  rw [splitPG_graphPower_two_adj_point_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hne, h⟩⟩

/-- Exact adjacency characterization in $\Gamma_q^2[B_q]$: $(l_1, i_1)$ and $(l_2, i_2)$ are
adjacent in $\Gamma_q^2$ iff $l_1 \ne l_2$ and the intersection point $p = l_1 \cap l_2$ satisfies
$\xi(p, l_1) = i_1$ and $\xi(p, l_2) = i_2$. -/
theorem splitPG_graphPower_two_adj_line_iff (ξ : PGIncidence K → Bool)
    {l₁ l₂ : PGLine K} {i₁ i₂ : Bool} :
    (splitPGSquareLine K ξ).Adj (l₁, i₁) (l₂, i₂) ↔
      ∃ hne : l₁ ≠ l₂,
        ξ ⟨(meetPoint hne, l₁), meetPoint_mem_left hne⟩ = i₁ ∧
          ξ ⟨(meetPoint hne, l₂), meetPoint_mem_right hne⟩ = i₂ := by
  simp only [splitPGSquareLine, SimpleGraph.comap_adj, SimpleGraph.graphPower_adj, ne_eq,
    Sum.inr.injEq]
  constructor
  · rintro ⟨hne, hed⟩
    obtain ⟨w, h1, h2⟩ :=
      exists_common_neighbor_of_edist_le_two (Sum.inr_injective.ne hne)
        (splitPG_adj_inr_inr ξ (l₁, i₁) (l₂, i₂)) hed
    cases w with
    | inr mj => exact (splitPG_adj_inr_inr ξ (l₁, i₁) mj h1).elim
    | inl p =>
      rw [splitPG_adj_inr_inl] at h1
      rw [splitPG_adj_inl_inr] at h2
      rcases h1 with ⟨hm1, hi1⟩
      rcases h2 with ⟨hm2, hi2⟩
      have hlne : l₁ ≠ l₂ := by
        intro hl
        subst hl
        have hi : i₁ = i₂ := hi1.symm.trans hi2
        exact hne (by rw [hi])
      have hp : p = meetPoint hlne := eq_meetPoint_of_mem hlne hm1 hm2
      subst hp
      exact ⟨hlne, hi1, hi2⟩
  · rintro ⟨hlne, hi1, hi2⟩
    refine ⟨fun h ↦ hlne (congrArg Prod.fst h), ?_⟩
    refine edist_le_two_of_common_neighbor (w := Sum.inl (meetPoint hlne)) ?_ ?_
    · rw [splitPG_adj_inr_inl]
      exact ⟨meetPoint_mem_left hlne, hi1⟩
    · rw [splitPG_adj_inl_inr]
      exact ⟨meetPoint_mem_right hlne, hi2⟩

/-- The two signed copies $b_{\ell, 0}$ and $b_{\ell, 1}$ of the same line $\ell$ are never
adjacent in $\Gamma_q^2[B_q]$. -/
theorem not_splitPG_graphPower_two_adj_same_line (ξ : PGIncidence K → Bool) (l : PGLine K)
    (i₁ i₂ : Bool) : ¬ (splitPGSquareLine K ξ).Adj (l, i₁) (l, i₂) := by
  rw [splitPG_graphPower_two_adj_line_iff]
  rintro ⟨hne, _⟩
  exact hne rfl

/-- Cross-part vertices $p \in A_q$ and $b_{\ell, i} \in B_q$ are adjacent in $\Gamma_q^2$ iff
they are already adjacent in $\Gamma_q$. -/
theorem splitPG_graphPower_two_adj_cross_iff (ξ : PGIncidence K → Bool) (p : PGPoint K)
    (li : PGLine K × Bool) :
    ((splitPG K ξ).graphPower 2).Adj (Sum.inl p) (Sum.inr li) ↔
      (splitPG K ξ).Adj (Sum.inl p) (Sum.inr li) := by
  rw [SimpleGraph.graphPower_adj]
  constructor
  · rintro ⟨_, hed⟩
    have hlt : (splitPG K ξ).edist (Sum.inl p) (Sum.inr li) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) hed
    obtain ⟨w, hw⟩ := (splitPG K ξ).exists_walk_of_edist_ne_top hlt
    have hlen : w.length ≤ 2 := by
      rw [← hw] at hed
      exact Nat.cast_le.mp hed
    cases w with
    | @cons _ z _ h1 w₁ =>
      cases w₁ with
      | nil => exact h1
      | @cons _ y _ h2 w₂ =>
        cases w₂ with
        | nil =>
          cases z with
          | inl q => exact (splitPG_adj_inl_inl ξ p q h1).elim
          | inr mj => exact (splitPG_adj_inr_inr ξ mj li h2).elim
        | cons _ _ =>
          simp only [SimpleGraph.Walk.length_cons] at hlen
          omega
  · intro hadj
    refine ⟨Sum.inl_ne_inr, ?_⟩
    let hw : (splitPG K ξ).Walk (Sum.inl p) (Sum.inr li) :=
      SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil
    exact ((splitPG K ξ).edist_le hw).trans (by simp [hw])

end SquareAdjacency

/-! ### 4. Deterministic reduction to Theorem 4.3 (`thm:r=2 lower bound`) -/

section DeterministicReduction

/-- Standard chromatic-independence lower bound $|V| \le \alpha(G) \cdot \chi(G)$ for any finite
simple graph $G$. -/
theorem card_le_indepNum_mul_chromaticNumber {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (Fintype.card V : ℕ∞) ≤ (G.indepNum : ℕ∞) * G.chromaticNumber := by
  classical
  have hcol : G.Colorable G.chromaticNumber.toNat := G.colorable_chromaticNumber_of_fintype
  have hne : G.chromaticNumber ≠ ⊤ := by
    rw [SimpleGraph.chromaticNumber_ne_top_iff_exists]
    exact ⟨Fintype.card V, G.colorable_of_fintype⟩
  have hcoe : (G.chromaticNumber.toNat : ℕ∞) = G.chromaticNumber := ENat.natCast_toNat hne
  rw [← hcoe, ← Nat.cast_mul, Nat.cast_le]
  obtain ⟨c⟩ := hcol
  have hsum : Fintype.card V =
      ∑ k : Fin G.chromaticNumber.toNat, (Finset.univ.filter (fun v : V ↦ c v = k)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
  rw [hsum]
  calc
    ∑ k : Fin G.chromaticNumber.toNat, (Finset.univ.filter (fun v : V ↦ c v = k)).card
        ≤ ∑ _k : Fin G.chromaticNumber.toNat, G.indepNum := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hind :
              G.IsIndepSet ((Finset.univ.filter (fun v : V ↦ c v = k) : Finset V) : Set V) := by
            rw [SimpleGraph.isIndepSet_iff]
            intro u hu v hv _ hadj
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
            exact c.valid hadj (hu.trans hv.symm)
          exact hind.card_le_indepNum
    _ = G.indepNum * G.chromaticNumber.toNat := by
          rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm]

/-- Real-valued form of $|V| / k \le \chi(G)$ when $\alpha(G) \le k$ and $k > 0$. -/
theorem card_div_le_chromaticNumber_toNat {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : 0 < k) (hα : G.indepNum ≤ k) :
    (Fintype.card V : ℝ) / (k : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) := by
  have hne : G.chromaticNumber ≠ ⊤ := by
    rw [SimpleGraph.chromaticNumber_ne_top_iff_exists]
    exact ⟨Fintype.card V, G.colorable_of_fintype⟩
  have hnat : Fintype.card V ≤ k * G.chromaticNumber.toNat := by
    have h1 := card_le_indepNum_mul_chromaticNumber G
    rw [← ENat.natCast_toNat hne, ← Nat.cast_mul, Nat.cast_le] at h1
    exact h1.trans (Nat.mul_le_mul_right _ hα)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [div_le_iff₀ hk_pos]
  have hreal : (Fintype.card V : ℝ) ≤ (k : ℝ) * (G.chromaticNumber.toNat : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Chromatic number lower bound $q^2 + q + 1 \le 13 \cdot \chi(\Gamma_q^2)$ from
$\alpha(\Gamma_q^2[A_q]) \le 13$. -/
theorem splitPG_chromaticNumber_ge_of_indepNum_le {K : Type*} [Field K] [Fintype K]
    (ξ : PGIncidence K → Bool) (hα : (splitPGSquarePoint K ξ).indepNum ≤ 13) :
    ((Fintype.card K ^ 2 + Fintype.card K + 1 : ℕ) : ℕ∞) ≤
      13 * ((splitPG K ξ).graphPower 2).chromaticNumber := by
  classical
  have hhom : splitPGSquarePoint K ξ →g (splitPG K ξ).graphPower 2 :=
    ⟨Sum.inl, fun h ↦ h⟩
  have hmono : (splitPGSquarePoint K ξ).chromaticNumber ≤
      ((splitPG K ξ).graphPower 2).chromaticNumber :=
    SimpleGraph.chromaticNumber_mono_of_hom hhom
  have hcard : ((Fintype.card (PGPoint K) : ℕ) : ℕ∞) ≤
      ((splitPGSquarePoint K ξ).indepNum : ℕ∞) * (splitPGSquarePoint K ξ).chromaticNumber :=
    card_le_indepNum_mul_chromaticNumber (splitPGSquarePoint K ξ)
  rw [card_pgPoint] at hcard
  calc
    ((Fintype.card K ^ 2 + Fintype.card K + 1 : ℕ) : ℕ∞)
        ≤ ((splitPGSquarePoint K ξ).indepNum : ℕ∞) * (splitPGSquarePoint K ξ).chromaticNumber :=
          hcard
    _ ≤ (13 : ℕ∞) * ((splitPG K ξ).graphPower 2).chromaticNumber :=
          mul_le_mul' (Nat.cast_le.mpr hα) hmono

/-- Real-valued chromatic number lower bound $(q^2 + q + 1) / 13 \le \chi(\Gamma_q^2)$ from
$\alpha(\Gamma_q^2[A_q]) \le 13$. -/
theorem splitPG_chromaticNumber_toNat_ge_of_indepNum_le {K : Type*} [Field K] [Fintype K]
    (ξ : PGIncidence K → Bool) (hα : (splitPGSquarePoint K ξ).indepNum ≤ 13) :
    ((Fintype.card K : ℝ) ^ 2 + Fintype.card K + 1) / 13 ≤
      ((((splitPG K ξ).graphPower 2).chromaticNumber).toNat : ℝ) := by
  classical
  have hne : ((splitPG K ξ).graphPower 2).chromaticNumber ≠ ⊤ := by
    rw [SimpleGraph.chromaticNumber_ne_top_iff_exists]
    exact ⟨Fintype.card (SplitPGVert K), ((splitPG K ξ).graphPower 2).colorable_of_fintype⟩
  have h1 := splitPG_chromaticNumber_ge_of_indepNum_le ξ hα
  rw [← ENat.natCast_toNat hne] at h1
  have hnat : Fintype.card K ^ 2 + Fintype.card K + 1 ≤
      13 * (((splitPG K ξ).graphPower 2).chromaticNumber).toNat := by
    exact_mod_cast h1
  have hreal : (Fintype.card K : ℝ) ^ 2 + Fintype.card K + 1 ≤
      13 * ((((splitPG K ξ).graphPower 2).chromaticNumber).toNat : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Clique number upper bound $\omega(\Gamma_q^2) \le 4q$ from
$\omega(\Gamma_q^2[A_q]) < 4q$ and $\omega(\Gamma_q^2[B_q]) < 4q$. -/
theorem splitPG_cliqueNum_le_of_part_cliqueNum_lt {K : Type*} [Field K] [Fintype K]
    (ξ : PGIncidence K → Bool)
    (hA : (splitPGSquarePoint K ξ).cliqueNum < 4 * Fintype.card K)
    (hB : (splitPGSquareLine K ξ).cliqueNum < 4 * Fintype.card K) :
    ((splitPG K ξ).graphPower 2).cliqueNum ≤ 4 * Fintype.card K := by
  classical
  obtain ⟨C, hC_clique, hC_card⟩ :=
    ((splitPG K ξ).graphPower 2).exists_isNClique_cliqueNum
  rw [← hC_card]
  let CA : Finset (PGPoint K) := Finset.univ.filter (fun p ↦ Sum.inl p ∈ C)
  let CB : Finset (PGLine K × Bool) := Finset.univ.filter (fun li ↦ Sum.inr li ∈ C)
  have hcard_split : C.card = CA.card + CB.card := by
    have hdisj : Disjoint (CA.map ⟨Sum.inl, Sum.inl_injective⟩)
        (CB.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rw [Finset.mem_map] at hv1 hv2
      rcases hv1 with ⟨_, _, rfl⟩
      rcases hv2 with ⟨_, _, h⟩
      exact Sum.inl_ne_inr h.symm
    have hunion : C = CA.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        CB.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext v
      cases v with
      | inl p => simp [CA, CB]
      | inr li => simp [CA, CB]
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  have hCA_clique : (splitPGSquarePoint K ξ).IsClique (CA : Set (PGPoint K)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    simp only [CA, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact hC_clique hp₁ hp₂ (Sum.inl_injective.ne hne)
  have hCB_clique : (splitPGSquareLine K ξ).IsClique (CB : Set (PGLine K × Bool)) := by
    intro li₁ hli₁ li₂ hli₂ hne
    simp only [CB, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hli₁ hli₂
    exact hC_clique hli₁ hli₂ (Sum.inr_injective.ne hne)
  have hCA_lt : CA.card < 4 * Fintype.card K := lt_of_le_of_lt hCA_clique.card_le_cliqueNum hA
  have hCB_lt : CB.card < 4 * Fintype.card K := lt_of_le_of_lt hCB_clique.card_le_cliqueNum hB
  rw [hcard_split]
  by_cases hCA0 : CA.card = 0
  · omega
  · by_cases hCB0 : CB.card = 0
    · omega
    · have hnot_both : ¬ (2 ≤ CA.card ∧ 2 ≤ CB.card) := by
        rintro ⟨hCA2, hCB2⟩
        obtain ⟨p₁, hp₁, p₂, hp₂, hpne⟩ := Finset.one_lt_card.mp (by omega : 1 < CA.card)
        obtain ⟨li₁, hli₁, li₂, hli₂, hline⟩ := Finset.one_lt_card.mp (by omega : 1 < CB.card)
        simp only [CA, CB, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂ hli₁ hli₂
        have hadj : ∀ p ∈ ({p₁, p₂} : Finset (PGPoint K)),
            ∀ li ∈ ({li₁, li₂} : Finset (PGLine K × Bool)),
            (splitPG K ξ).Adj (Sum.inl p) (Sum.inr li) := by
          intro p hp li hli
          rw [← splitPG_graphPower_two_adj_cross_iff]
          have hpC : Sum.inl p ∈ C := by
            rcases Finset.mem_insert.mp hp with rfl | h
            · exact hp₁
            · rw [Finset.mem_singleton.mp h]; exact hp₂
          have hliC : Sum.inr li ∈ C := by
            rcases Finset.mem_insert.mp hli with rfl | h
            · exact hli₁
            · rw [Finset.mem_singleton.mp h]; exact hli₂
          exact hC_clique hpC hliC Sum.inl_ne_inr
        have h11 := hadj p₁ (by simp) li₁ (by simp)
        have h21 := hadj p₂ (by simp) li₁ (by simp)
        have h12 := hadj p₁ (by simp) li₂ (by simp)
        have h22 := hadj p₂ (by simp) li₂ (by simp)
        have heq := eq_of_splitPG_adj_points K hpne h11 h21 h12 h22
        exact hline (Sum.inr.inj heq)
      have hq_ge : 1 ≤ Fintype.card K := Fintype.card_pos
      by_cases hCA1 : CA.card = 1
      · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hCA1
        have hpC : Sum.inl p ∈ C := by
          have : p ∈ CA := by rw [hp]; simp
          exact (Finset.mem_filter.mp this).2
        have hCB_le : CB.card ≤ (splitPG K ξ).degree (Sum.inl p) := by
          rw [SimpleGraph.degree]
          refine Finset.card_le_card_of_injOn Sum.inr ?_ (fun _ _ _ _ h ↦ Sum.inr.inj h)
          intro li hli
          rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
          have hliC : Sum.inr li ∈ C := (Finset.mem_filter.mp (Finset.mem_coe.mp hli)).2
          exact (splitPG_graphPower_two_adj_cross_iff ξ p li).mp
            (hC_clique hpC hliC Sum.inl_ne_inr)
        rw [splitPG_degree_point] at hCB_le
        omega
      · have hCB1 : CB.card = 1 := by omega
        obtain ⟨li, hli⟩ := Finset.card_eq_one.mp hCB1
        have hliC : Sum.inr li ∈ C := by
          have : li ∈ CB := by rw [hli]; simp
          exact (Finset.mem_filter.mp this).2
        have hCA_le : CA.card ≤ (splitPG K ξ).degree (Sum.inr li) := by
          rw [SimpleGraph.degree]
          refine Finset.card_le_card_of_injOn Sum.inl ?_ (fun _ _ _ _ h ↦ Sum.inl.inj h)
          intro p hp
          rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
          have hpC : Sum.inl p ∈ C := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
          exact ((splitPG_graphPower_two_adj_cross_iff ξ p li).mp
            (hC_clique hpC hliC Sum.inl_ne_inr)).symm
        have hdeg := splitPG_degree_line_le ξ li
        omega

/-- Lower bound $\omega(\Gamma_q^2) \ge q + 2$ from the closed neighborhood $N_{\Gamma_q}[p]$ of
any point-vertex $p \in A_q$. -/
theorem splitPG_cliqueNum_ge {K : Type*} [Field K] [Fintype K]
    (ξ : PGIncidence K → Bool) :
    Fintype.card K + 2 ≤ ((splitPG K ξ).graphPower 2).cliqueNum := by
  classical
  have hne : Nonempty (PGPoint K) := by
    rw [← Fintype.card_pos_iff, card_pgPoint]
    positivity
  obtain ⟨p⟩ := hne
  let S : Finset (SplitPGVert K) := insert (Sum.inl p) ((splitPG K ξ).neighborFinset (Sum.inl p))
  have hS_clique : ((splitPG K ξ).graphPower 2).IsClique (S : Set (SplitPGVert K)) := by
    intro u hu v hv hneuv
    rw [SimpleGraph.graphPower_adj]
    refine ⟨hneuv, ?_⟩
    simp only [S, Finset.mem_coe, Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hu hv
    rcases hu with rfl | hu
    · rcases hv with rfl | hv
      · exact (hneuv rfl).elim
      · exact ((splitPG K ξ).edist_le (SimpleGraph.Walk.cons hv SimpleGraph.Walk.nil)).trans
          (by simp)
    · rcases hv with rfl | hv
      · exact ((splitPG K ξ).edist_le
          (SimpleGraph.Walk.cons hu.symm SimpleGraph.Walk.nil)).trans (by simp)
      · exact edist_le_two_of_common_neighbor hu.symm hv
  have hS_card : S.card = Fintype.card K + 2 := by
    have hnotmem : Sum.inl p ∉ (splitPG K ξ).neighborFinset (Sum.inl p) := by
      simp [SimpleGraph.mem_neighborFinset]
    rw [Finset.card_insert_of_notMem hnotmem, ← SimpleGraph.degree, splitPG_degree_point]
  rw [← hS_card]
  exact hS_clique.card_le_cliqueNum

end DeterministicReduction

end Papers.arxiv_2608_27396
