module

/- Source paper attribution (adapted work): Jorik Jooken, "An infinite family of bipartite
hypotraceable graphs", arXiv:2611.23018 (v1), https://arxiv.org/abs/2611.23018, Copyright (c) 2026
Jorik Jooken. Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). Provided without warranties (Section 5).
This Lean 4 module is an AI-generated formalization adapted from the source preprint; the
original author has not reviewed this adaptation (no endorsement implied). -/

public import Papers.arxiv_2611_23018.Basic

/-!
# The Ladder Graph L_r and Its Bipartite Supergraphs

This module formalizes the ladder graph $L_r$ ($r \ge 1$) on `Fin r × Bool` with partite sets
$X = \{x_0, \dots, x_{r-1}\}$ (`(i, false)`) and $Y = \{y_0, \dots, y_{r-1}\}$ (`(j, true)`),
together with its bipartition, vertex-swap automorphism, vertex degrees, exact edge count
$3r - 2$, the $r = 1$ isomorphism with $K_2$, the four prescribed-endpoint Hamiltonian path and
single-vertex-deletion path properties, and the family of bipartite supergraphs
$L_r \le S \le K_{r,r}$ (including edge-addition counting and the independent-set construction for
induced bipartite subgraphs).

## Main declarations

* `Papers.arxiv_2611_23018.ladderGraph`: the ladder graph $L_r$ on `Fin r × Bool` with
  $x_i \sim y_j$ iff $|i - j| \le 1$.
* `Papers.arxiv_2611_23018.ladderPartX`, `Papers.arxiv_2611_23018.ladderPartY`,
  `Papers.arxiv_2611_23018.isBipartiteWith_ladderGraph`,
  `Papers.arxiv_2611_23018.isBipartite_ladderGraph`: the canonical $r$-element bipartition of $L_r$.
* `Papers.arxiv_2611_23018.ladderFlip`: the involutive automorphism `(i, b) ↦ (i, !b)` of
  `ladderGraph r`.
* `degree_ladderGraph_zero`, `degree_ladderGraph_last`,
  `Papers.arxiv_2611_23018.degree_ladderGraph_interior`,
  `Papers.arxiv_2611_23018.card_edgeFinset_ladderGraph`: vertex degrees and the exact edge count
  $3r - 2$ for $r \ge 1$.
* `Papers.arxiv_2611_23018.ladderGraphOneIsoTop`: isomorphism
  `ladderGraph 1 ≃g (⊤ : SimpleGraph (Fin 2))`.
* `Papers.arxiv_2611_23018.ladderXL`, `Papers.arxiv_2611_23018.ladderXR`,
  `Papers.arxiv_2611_23018.ladderYL`, `Papers.arxiv_2611_23018.ladderYR`:
  the four terminal vertices $x_L, x_R, y_L, y_R$ of $L_r$ for $r \ge 1$.
* `Papers.arxiv_2611_23018.ladderGraph_hasHamPathBetween_xL_yR`,
  `Papers.arxiv_2611_23018.ladderGraph_hasHamPathBetween_yL_xR`,
  `Papers.arxiv_2611_23018.ladderGraph_induce_ne_x_hasHamPathBetween_yL_yR`,
  `Papers.arxiv_2611_23018.ladderGraph_induce_ne_y_hasHamPathBetween_xL_xR`: the four Hamiltonian
  path conditions for $L_r$ (and their monotone extensions to any supergraph $S \ge L_r$).
* `Papers.arxiv_2611_23018.completeBipartiteFinBool`,
  `Papers.arxiv_2611_23018.nonLadderBipartiteEdges`, `Papers.arxiv_2611_23018.ladderAddEdges`:
  the host complete bipartite graph $K_{r,r}$ on `Fin r × Bool`, the $r^2 - (3r - 2)$ non-ladder
  bipartite edges, and injective edge-addition supergraphs.
* `Papers.arxiv_2611_23018.indepLeft`, `Papers.arxiv_2611_23018.indepRight`,
  `Papers.arxiv_2611_23018.exists_bipartite_supergraph_induce_iso`: the $(\alpha + \beta)$-element
  independent set in $L_{\alpha + \beta + 1}$ and embedding of arbitrary bipartite graphs into
  supergraphs $L_r \le S \le K_{r,r}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2611.23018v1`), Section 2.4
(`\label{subsec:consequences}`):

* Definition of $L_r$ and conditions (`\ref{cond:S-paths}`) and (`\ref{cond:S-deletion}`) —
  `ladderGraph`, `ladderGraph_hasHamPathBetween_xL_yR`,
  `Papers.arxiv_2611_23018.ladderGraph_hasHamPathBetween_yL_xR`,
  `Papers.arxiv_2611_23018.ladderGraph_induce_ne_x_hasHamPathBetween_yL_yR`,
  `Papers.arxiv_2611_23018.ladderGraph_induce_ne_y_hasHamPathBetween_xL_xR`, and the
  `*_of_ladderGraph_le` supergraph monotonicity lemmas.
* Theorem (`\label{thm:edges}`), parts (i)–(ii) edge counts on $L_r \le S \le K_{r,r}$ —
  `Papers.arxiv_2611_23018.card_edgeFinset_ladderGraph`,
  `Papers.arxiv_2611_23018.card_edgeFinset_completeBipartiteFinBool`,
  `Papers.arxiv_2611_23018.card_nonLadderBipartiteEdges`, `Papers.arxiv_2611_23018.ladderAddEdges`,
  `Papers.arxiv_2611_23018.card_edgeFinset_ladderAddEdges`,
  `Papers.arxiv_2611_23018.ladderAddEdges_injOn`.
* Theorem (`\label{thm:edges}`, `\label{thm:induced}`), part (iii) induced bipartite subgraph
  construction — `Papers.arxiv_2611_23018.indepLeft`, `Papers.arxiv_2611_23018.indepRight`,
  `Papers.arxiv_2611_23018.isIndepSet_ladderGraph_indepLeft_union_indepRight`,
  `Papers.arxiv_2611_23018.exists_bipartite_supergraph_induce_iso`.
-/

@[expose] public section

namespace Papers.arxiv_2611_23018

open SimpleGraph Finset

section LadderDefinition

/-- The ladder graph `L_r` on `Fin r × Bool`, with partite sets `x_i = (i, false)` and
`y_j = (j, true)` and edges between `(i, false)` and `(j, true)` whenever `|i - j| ≤ 1`. -/
def ladderGraph (r : ℕ) : SimpleGraph (Fin r × Bool) where
  Adj u v := u.2 ≠ v.2 ∧ Int.natAbs ((u.1 : ℤ) - (v.1 : ℤ)) ≤ 1
  symm.symm _ _ h := ⟨h.1.symm, by have := h.2; omega⟩
  loopless.irrefl _ h := h.1 rfl

/-- Decidable adjacency relation for `ladderGraph r`. -/
instance instDecidableRelLadderGraphAdj (r : ℕ) : DecidableRel (ladderGraph r).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.2 ≠ v.2 ∧ Int.natAbs ((u.1 : ℤ) - (v.1 : ℤ)) ≤ 1))

@[simp]
theorem ladderGraph_adj (r : ℕ) (u v : Fin r × Bool) :
    (ladderGraph r).Adj u v ↔ u.2 ≠ v.2 ∧ Int.natAbs ((u.1 : ℤ) - (v.1 : ℤ)) ≤ 1 :=
  Iff.rfl

/-- Characterization of adjacency in `ladderGraph r` from the `false` part to the `true` part. -/
theorem ladderGraph_adj_false_true (r : ℕ) (i j : Fin r) :
    (ladderGraph r).Adj (i, false) (j, true) ↔ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ 1 := by
  simp

/-- Characterization of adjacency in `ladderGraph r` from the `true` part to the `false` part. -/
theorem ladderGraph_adj_true_false (r : ℕ) (i j : Fin r) :
    (ladderGraph r).Adj (i, true) (j, false) ↔ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ 1 := by
  simp

/-- The left partite set `X = {(i, false) | i : Fin r}` of `ladderGraph r`. -/
def ladderPartX (r : ℕ) : Finset (Fin r × Bool) :=
  Finset.univ.map ⟨fun i : Fin r ↦ (i, false), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩

/-- The right partite set `Y = {(j, true) | j : Fin r}` of `ladderGraph r`. -/
def ladderPartY (r : ℕ) : Finset (Fin r × Bool) :=
  Finset.univ.map ⟨fun j : Fin r ↦ (j, true), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩

@[simp]
theorem mem_ladderPartX {r : ℕ} {v : Fin r × Bool} : v ∈ ladderPartX r ↔ v.2 = false := by
  rcases v with ⟨i, b⟩
  cases b
  · simp only [ladderPartX, Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    exact ⟨i, rfl⟩
  · simp only [ladderPartX, Finset.mem_map, Finset.mem_univ, true_and, Bool.true_eq_false,
      iff_false]
    rintro ⟨a, ha⟩
    exact Bool.false_ne_true (congrArg Prod.snd ha)

@[simp]
theorem mem_ladderPartY {r : ℕ} {v : Fin r × Bool} : v ∈ ladderPartY r ↔ v.2 = true := by
  rcases v with ⟨i, b⟩
  cases b
  · simp only [ladderPartY, Finset.mem_map, Finset.mem_univ, true_and, Bool.false_eq_true,
      iff_false]
    rintro ⟨a, ha⟩
    have hsnd := congrArg Prod.snd ha
    simp at hsnd
  · simp only [ladderPartY, Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    exact ⟨i, rfl⟩

/-- The left partite set `ladderPartX r` has cardinality `r`. -/
@[simp]
theorem card_ladderPartX (r : ℕ) : (ladderPartX r).card = r := by
  simp [ladderPartX]

/-- The right partite set `ladderPartY r` has cardinality `r`. -/
@[simp]
theorem card_ladderPartY (r : ℕ) : (ladderPartY r).card = r := by
  simp [ladderPartY]

/-- The partite sets `ladderPartX r` and `ladderPartY r` are disjoint. -/
theorem disjoint_ladderPartX_ladderPartY (r : ℕ) : Disjoint (ladderPartX r) (ladderPartY r) := by
  rw [Finset.disjoint_left]
  intro v hvX hvY
  simp only [mem_ladderPartX] at hvX
  simp only [mem_ladderPartY] at hvY
  cases hvX.symm.trans hvY

/-- The union of `ladderPartX r` and `ladderPartY r` is all of `Fin r × Bool`. -/
@[simp]
theorem ladderPartX_union_ladderPartY (r : ℕ) : ladderPartX r ∪ ladderPartY r = Finset.univ := by
  ext ⟨i, b⟩
  cases b <;> simp

/-- `ladderGraph r` is bipartite with respect to `ladderPartX r` and `ladderPartY r`. -/
theorem isBipartiteWith_ladderGraph (r : ℕ) :
    (ladderGraph r).IsBipartiteWith ↑(ladderPartX r) ↑(ladderPartY r) := by
  refine ⟨Finset.disjoint_coe.mpr (disjoint_ladderPartX_ladderPartY r), fun u v hadj ↦ ?_⟩
  rcases u with ⟨i, bu⟩
  rcases v with ⟨j, bv⟩
  cases bu <;> cases bv
  · exact absurd rfl hadj.1
  · left; simp
  · right; simp
  · exact absurd rfl hadj.1

/-- The ladder graph `ladderGraph r` is bipartite. -/
theorem isBipartite_ladderGraph (r : ℕ) : (ladderGraph r).IsBipartite :=
  (isBipartiteWith_ladderGraph r).isBipartite

/-- The involutive graph automorphism of `ladderGraph r` swapping `(i, false)` and `(i, true)`. -/
def ladderFlip (r : ℕ) : ladderGraph r ≃g ladderGraph r where
  toFun v := (v.1, !v.2)
  invFun v := (v.1, !v.2)
  left_inv v := by rcases v with ⟨i, b⟩; cases b <;> rfl
  right_inv v := by rcases v with ⟨i, b⟩; cases b <;> rfl
  map_rel_iff' {u v} := by
    rcases u with ⟨i, bu⟩
    rcases v with ⟨j, bv⟩
    cases bu <;> cases bv <;> simp

@[simp]
theorem ladderFlip_apply (r : ℕ) (v : Fin r × Bool) : ladderFlip r v = (v.1, !v.2) := rfl

@[simp]
theorem ladderFlip_symm (r : ℕ) : (ladderFlip r).symm = ladderFlip r := rfl

/-- The ladder graph `L_1` is isomorphic to `K_2` (`⊤ : SimpleGraph (Fin 2)`). -/
def ladderGraphOneIsoTop : ladderGraph 1 ≃g (⊤ : SimpleGraph (Fin 2)) where
  toFun v := if v.2 then 1 else 0
  invFun k := if k = 0 then (0, false) else (0, true)
  left_inv v := by
    rcases v with ⟨i, b⟩
    fin_cases i
    cases b <;> rfl
  right_inv k := by
    fin_cases k <;> rfl
  map_rel_iff' {u v} := by
    rcases u with ⟨i, bu⟩
    rcases v with ⟨j, bv⟩
    fin_cases i
    fin_cases j
    cases bu <;> cases bv <;> decide

end LadderDefinition

section LadderEndpoints

/-- The left `X`-terminal `x_L = (0, false)` of `ladderGraph r` for `1 ≤ r`. -/
def ladderXL {r : ℕ} (hr : 1 ≤ r) : Fin r × Bool := (⟨0, hr⟩, false)

/-- The right `X`-terminal `x_R = (r - 1, false)` of `ladderGraph r` for `1 ≤ r`. -/
def ladderXR {r : ℕ} (hr : 1 ≤ r) : Fin r × Bool := (⟨r - 1, Nat.sub_lt hr one_pos⟩, false)

/-- The left `Y`-terminal `y_L = (0, true)` of `ladderGraph r` for `1 ≤ r`. -/
def ladderYL {r : ℕ} (hr : 1 ≤ r) : Fin r × Bool := (⟨0, hr⟩, true)

/-- The right `Y`-terminal `y_R = (r - 1, true)` of `ladderGraph r` for `1 ≤ r`. -/
def ladderYR {r : ℕ} (hr : 1 ≤ r) : Fin r × Bool := (⟨r - 1, Nat.sub_lt hr one_pos⟩, true)

/-- For `r = 1`, `x_L = x_R`. -/
theorem ladderXL_eq_ladderXR {r : ℕ} (hr : 1 ≤ r) (hr1 : r = 1) :
    ladderXL hr = ladderXR hr := by
  subst hr1
  rfl

/-- For `r = 1`, `y_L = y_R`. -/
theorem ladderYL_eq_ladderYR {r : ℕ} (hr : 1 ≤ r) (hr1 : r = 1) :
    ladderYL hr = ladderYR hr := by
  subst hr1
  rfl

/-- For `2 ≤ r`, `x_L ≠ x_R`. -/
theorem ladderXL_ne_ladderXR {r : ℕ} (hr : 2 ≤ r) :
    ladderXL (le_trans (by decide : 1 ≤ 2) hr) ≠
      ladderXR (le_trans (by decide : 1 ≤ 2) hr) := by
  intro h
  have hval := congrArg (fun v : Fin r × Bool ↦ v.1.1) h
  dsimp [ladderXL, ladderXR] at hval
  omega

/-- For `2 ≤ r`, `y_L ≠ y_R`. -/
theorem ladderYL_ne_ladderYR {r : ℕ} (hr : 2 ≤ r) :
    ladderYL (le_trans (by decide : 1 ≤ 2) hr) ≠
      ladderYR (le_trans (by decide : 1 ≤ 2) hr) := by
  intro h
  have hval := congrArg (fun v : Fin r × Bool ↦ v.1.1) h
  dsimp [ladderYL, ladderYR] at hval
  omega

/-- For `1 ≤ r`, `x_L ≠ y_L`. -/
theorem ladderXL_ne_ladderYL {r : ℕ} (hr : 1 ≤ r) : ladderXL hr ≠ ladderYL hr := by
  simp [ladderXL, ladderYL]

/-- For `1 ≤ r`, `x_L ≠ y_R`. -/
theorem ladderXL_ne_ladderYR {r : ℕ} (hr : 1 ≤ r) : ladderXL hr ≠ ladderYR hr := by
  simp [ladderXL, ladderYR]

/-- For `1 ≤ r`, `x_R ≠ y_L`. -/
theorem ladderXR_ne_ladderYL {r : ℕ} (hr : 1 ≤ r) : ladderXR hr ≠ ladderYL hr := by
  simp [ladderXR, ladderYL]

/-- For `1 ≤ r`, `x_R ≠ y_R`. -/
theorem ladderXR_ne_ladderYR {r : ℕ} (hr : 1 ≤ r) : ladderXR hr ≠ ladderYR hr := by
  simp [ladderXR, ladderYR]

theorem ladderFlip_ladderXL {r : ℕ} (hr : 1 ≤ r) :
    ladderFlip r (ladderXL hr) = ladderYL hr := rfl

theorem ladderFlip_ladderXR {r : ℕ} (hr : 1 ≤ r) :
    ladderFlip r (ladderXR hr) = ladderYR hr := rfl

theorem ladderFlip_ladderYL {r : ℕ} (hr : 1 ≤ r) :
    ladderFlip r (ladderYL hr) = ladderXL hr := rfl

theorem ladderFlip_ladderYR {r : ℕ} (hr : 1 ≤ r) :
    ladderFlip r (ladderYR hr) = ladderXR hr := rfl

end LadderEndpoints

section DegreesAndEdgeCount

private theorem natAbs_sub_le_one_iff {r : ℕ} (i j : Fin r) :
    Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ 1 ↔
      j.1 = i.1 ∨ (0 < i.1 ∧ j.1 + 1 = i.1) ∨ (i.1 + 1 < r ∧ j.1 = i.1 + 1) := by
  have hi := i.isLt
  have hj := j.isLt
  constructor
  · intro h
    have hle : (i : ℤ) - (j : ℤ) ≤ 1 ∧ -(1 : ℤ) ≤ (i : ℤ) - (j : ℤ) := by omega
    omega
  · rintro (h | ⟨_, h⟩ | ⟨_, h⟩) <;> omega

private theorem mem_neighborFinset_ladderGraph {r : ℕ} (i : Fin r) (b : Bool) (v : Fin r × Bool) :
    v ∈ (ladderGraph r).neighborFinset (i, b) ↔
      v.2 = !b ∧
        (v.1.1 = i.1 ∨ (0 < i.1 ∧ v.1.1 + 1 = i.1) ∨ (i.1 + 1 < r ∧ v.1.1 = i.1 + 1)) := by
  rw [mem_neighborFinset, ladderGraph_adj]
  rcases v with ⟨j, bv⟩
  cases b <;> cases bv <;> simp [natAbs_sub_le_one_iff]

/-- Degree of the `0`-th vertex `(⟨0, hr⟩, b)` in `ladderGraph r`: `1` when `r = 1` and `2` when
`2 ≤ r`. -/
theorem degree_ladderGraph_zero {r : ℕ} (hr : 1 ≤ r) (b : Bool) :
    (ladderGraph r).degree (⟨0, hr⟩, b) = if r = 1 then 1 else 2 := by
  by_cases hr1 : r = 1
  · subst hr1
    rw [← card_neighborFinset_eq_degree]
    have hset : (ladderGraph 1).neighborFinset (⟨0, hr⟩, b) = {(⟨0, hr⟩, !b)} := by
      ext ⟨j, bv⟩
      rw [mem_neighborFinset_ladderGraph]
      fin_cases j
      cases b <;> cases bv <;> simp
    rw [hset, Finset.card_singleton]
    rfl
  · rw [← card_neighborFinset_eq_degree]
    have hr2 : 1 < r := by omega
    have hset : (ladderGraph r).neighborFinset (⟨0, hr⟩, b) =
        {(⟨0, hr⟩, !b), (⟨1, hr2⟩, !b)} := by
      ext ⟨j, bv⟩
      rw [mem_neighborFinset_ladderGraph]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
      constructor
      · rintro ⟨hbv, hj | ⟨h0, _⟩ | ⟨_, hj⟩⟩
        · left; exact ⟨hj, hbv⟩
        · omega
        · right; exact ⟨hj, hbv⟩
      · rintro (⟨hj, hbv⟩ | ⟨hj, hbv⟩)
        · exact ⟨hbv, Or.inl hj⟩
        · exact ⟨hbv, Or.inr (Or.inr ⟨hr2, hj⟩)⟩
    rw [hset, Finset.card_pair]
    · split_ifs; rfl
    · intro h
      have h01 := congrArg (fun v : Fin r × Bool ↦ v.1.1) h
      simp at h01

/-- Degree of the last vertex `(⟨r - 1, _⟩, b)` in `ladderGraph r`: `1` when `r = 1` and `2`
when `2 ≤ r`. -/
theorem degree_ladderGraph_last {r : ℕ} (hr : 1 ≤ r) (b : Bool) :
    (ladderGraph r).degree (⟨r - 1, Nat.sub_lt hr one_pos⟩, b) = if r = 1 then 1 else 2 := by
  by_cases hr1 : r = 1
  · subst hr1
    simpa using degree_ladderGraph_zero hr b
  · rw [← card_neighborFinset_eq_degree]
    have hr2 : 2 ≤ r := by omega
    have hpred : r - 2 < r := by omega
    have hlast : r - 1 < r := Nat.sub_lt hr one_pos
    have hset : (ladderGraph r).neighborFinset (⟨r - 1, hlast⟩, b) =
        {(⟨r - 2, hpred⟩, !b), (⟨r - 1, hlast⟩, !b)} := by
      ext ⟨j, bv⟩
      rw [mem_neighborFinset_ladderGraph]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
      constructor
      · rintro ⟨hbv, hj | ⟨_, hj⟩ | ⟨hlt, _⟩⟩
        · right; exact ⟨hj, hbv⟩
        · left; exact ⟨by omega, hbv⟩
        · omega
      · rintro (⟨hj, hbv⟩ | ⟨hj, hbv⟩)
        · exact ⟨hbv, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
        · exact ⟨hbv, Or.inl hj⟩
    rw [hset, Finset.card_pair]
    · split_ifs; rfl
    · intro h
      have hval := congrArg (fun v : Fin r × Bool ↦ v.1.1) h
      dsimp at hval
      omega

/-- Degree of an interior vertex `(i, b)` with `0 < i.1` and `i.1 + 1 < r` in `ladderGraph r`
is `3`. -/
theorem degree_ladderGraph_interior {r : ℕ} {i : Fin r} (hi0 : 0 < i.1) (hir : i.1 + 1 < r)
    (b : Bool) : (ladderGraph r).degree (i, b) = 3 := by
  rw [← card_neighborFinset_eq_degree]
  have hprev : i.1 - 1 < r := by omega
  have hset : (ladderGraph r).neighborFinset (i, b) =
      {(⟨i.1 - 1, hprev⟩, !b), (i, !b), (⟨i.1 + 1, hir⟩, !b)} := by
    ext ⟨j, bv⟩
    rw [mem_neighborFinset_ladderGraph]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
    constructor
    · rintro ⟨hbv, hj | ⟨_, hj⟩ | ⟨_, hj⟩⟩
      · right; left; exact ⟨hj, hbv⟩
      · left; exact ⟨by omega, hbv⟩
      · right; right; exact ⟨hj, hbv⟩
    · rintro (⟨hj, hbv⟩ | ⟨hj, hbv⟩ | ⟨hj, hbv⟩)
      · exact ⟨hbv, Or.inr (Or.inl ⟨hi0, by omega⟩)⟩
      · exact ⟨hbv, Or.inl hj⟩
      · exact ⟨hbv, Or.inr (Or.inr ⟨hir, hj⟩)⟩
  rw [hset]
  have h12 : ((⟨i.1 - 1, hprev⟩ : Fin r), !b) ≠ (i, !b) := by
    intro h; have := congrArg (fun v : Fin r × Bool ↦ v.1.1) h; dsimp at this; omega
  have h13 : ((⟨i.1 - 1, hprev⟩ : Fin r), !b) ≠ ((⟨i.1 + 1, hir⟩ : Fin r), !b) := by
    intro h; have := congrArg (fun v : Fin r × Bool ↦ v.1.1) h; dsimp at this; omega
  have h23 : (i, !b) ≠ ((⟨i.1 + 1, hir⟩ : Fin r), !b) := by
    intro h; have := congrArg (fun v : Fin r × Bool ↦ v.1.1) h; dsimp at this; omega
  rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]

/-- Exact edge count of the ladder graph `L_r`: `#(ladderGraph r).edgeFinset = 3 * r - 2` for
`1 ≤ r`. -/
theorem card_edgeFinset_ladderGraph {r : ℕ} (hr : 1 ≤ r) :
    #(ladderGraph r).edgeFinset = 3 * r - 2 := by
  rw [← isBipartiteWith_sum_degrees_eq_card_edges (isBipartiteWith_ladderGraph r)]
  have hsum : ∑ v ∈ ladderPartX r, (ladderGraph r).degree v =
      ∑ i : Fin r, (ladderGraph r).degree (i, false) := by
    unfold ladderPartX
    rw [Finset.sum_map]
    rfl
  rw [hsum]
  by_cases hr1 : r = 1
  · subst hr1
    simpa using degree_ladderGraph_zero hr false
  · have hr2 : 2 ≤ r := by omega
    have hsplit : ∑ i : Fin r, (ladderGraph r).degree (i, false) =
        (ladderGraph r).degree (⟨0, hr⟩, false) +
          (ladderGraph r).degree (⟨r - 1, Nat.sub_lt hr one_pos⟩, false) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ 0 < i.1 ∧ i.1 + 1 < r),
            (ladderGraph r).degree (i, false) := by
      let S : Finset (Fin r) := {⟨0, hr⟩, ⟨r - 1, Nat.sub_lt hr one_pos⟩}
      have hne : (⟨0, hr⟩ : Fin r) ≠ ⟨r - 1, Nat.sub_lt hr one_pos⟩ := by
        intro h
        have := congrArg Fin.val h
        dsimp at this
        omega
      have hcomp : Finset.univ \ S =
          Finset.univ.filter (fun i : Fin r ↦ 0 < i.1 ∧ i.1 + 1 < r) := by
        ext i
        simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, Finset.mem_filter]
        have hi := i.isLt
        omega
      rw [← Finset.sum_sdiff (Finset.subset_univ S), hcomp,
        Finset.sum_pair hne, add_comm]
    have hfilt : (Finset.univ.filter (fun i : Fin r ↦ 0 < i.1 ∧ i.1 + 1 < r)).card = r - 2 := by
      have hbij : (Finset.univ.filter (fun i : Fin r ↦ 0 < i.1 ∧ i.1 + 1 < r)).card =
          (Finset.Ico 1 (r - 1)).card := by
        refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_)
          (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [Finset.mem_Ico]
          omega
        · simp only [Finset.mem_Ico] at hk
          refine ⟨⟨k, by omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
      rw [hbij, Nat.card_Ico]
      omega
    have hint : ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ 0 < i.1 ∧ i.1 + 1 < r),
        (ladderGraph r).degree (i, false) = 3 * (r - 2) := by
      rw [Finset.sum_congr rfl (fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact degree_ladderGraph_interior hi.1 hi.2 false)]
      rw [Finset.sum_const, hfilt, smul_eq_mul, mul_comm]
    rw [hsplit, degree_ladderGraph_zero hr false, degree_ladderGraph_last hr false, hint]
    split_ifs
    omega

end DegreesAndEdgeCount

section HamiltonianPaths

private def ladderZigzagSeg (r a : ℕ) :
    ∀ (k : ℕ) (hak : a + k < r),
      (ladderGraph r).Walk (⟨a, by omega⟩, false) (⟨a + k, hak⟩, true)
  | 0, hak =>
    Walk.cons (by simp) Walk.nil
  | k + 1, hak =>
    let q := ladderZigzagSeg r a k (by omega)
    let u₁ : Fin r × Bool := (⟨a + k, by omega⟩, true)
    let u₂ : Fin r × Bool := (⟨a + (k + 1), hak⟩, false)
    let u₃ : Fin r × Bool := (⟨a + (k + 1), hak⟩, true)
    have h₁ : (ladderGraph r).Adj u₁ u₂ := by
      rw [ladderGraph_adj_true_false]
      dsimp [u₁, u₂]
      omega
    have h₂ : (ladderGraph r).Adj u₂ u₃ := by
      rw [ladderGraph_adj_false_true]
      dsimp [u₂, u₃]
      omega
    q.append (.cons h₁ (.cons h₂ .nil))

private theorem mem_support_ladderZigzagSeg {r a k : ℕ} (hak : a + k < r) (v : Fin r × Bool) :
    v ∈ (ladderZigzagSeg r a k hak).support ↔ a ≤ v.1.1 ∧ v.1.1 ≤ a + k := by
  induction k generalizing v with
  | zero =>
    rcases v with ⟨i, b⟩
    dsimp [ladderZigzagSeg]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Fin.ext_iff]
    cases b <;> simp <;> omega
  | succ k ih =>
    dsimp [ladderZigzagSeg]
    rw [Walk.support_append_cons]
    simp only [List.mem_append, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false, ih]
    rcases v with ⟨i, b⟩
    cases b <;> simp only [Prod.mk.injEq, Fin.ext_iff, Bool.false_eq_true, Bool.true_eq_false,
      and_false, and_true, or_false, false_or] <;> omega

private theorem isPath_ladderZigzagSeg {r a k : ℕ} (hak : a + k < r) :
    (ladderZigzagSeg r a k hak).IsPath := by
  induction k with
  | zero =>
    dsimp [ladderZigzagSeg]
    exact Walk.IsPath.cons Walk.IsPath.nil (by simp)
  | succ k ih =>
    dsimp [ladderZigzagSeg]
    rw [Walk.isPath_append_cons]
    refine ⟨ih (by omega), Walk.IsPath.cons Walk.IsPath.nil (by simp), ?_⟩
    rw [List.disjoint_left]
    intro v hv1 hv2
    rw [mem_support_ladderZigzagSeg] at hv1
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
      at hv2
    rcases hv2 with rfl | rfl <;> dsimp at hv1 <;> omega

/-- `ladderGraph r` has a Hamiltonian path from `x_L` to `y_R` for `1 ≤ r`. -/
theorem ladderGraph_hasHamPathBetween_xL_yR {r : ℕ} (hr : 1 ≤ r) :
    HasHamPathBetween (ladderGraph r) (ladderXL hr) (ladderYR hr) := by
  dsimp only [ladderXL, ladderYR]
  have hlt : 0 + (r - 1) < r := by omega
  refine ⟨(ladderZigzagSeg r 0 (r - 1) hlt).copy rfl (by ext <;> simp), ?_, fun v ↦ ?_⟩
  · simp [isPath_ladderZigzagSeg hlt]
  · rw [Walk.support_copy, mem_support_ladderZigzagSeg]
    have hv := v.1.isLt
    omega

/-- `ladderGraph r` has a Hamiltonian path from `y_L` to `x_R` for `1 ≤ r`. -/
theorem ladderGraph_hasHamPathBetween_yL_xR {r : ℕ} (hr : 1 ≤ r) :
    HasHamPathBetween (ladderGraph r) (ladderYL hr) (ladderXR hr) := by
  have h := (ladderGraph_hasHamPathBetween_xL_yR hr).map_iso (ladderFlip r)
  rw [ladderFlip_ladderXL, ladderFlip_ladderYR] at h
  exact h

private def ladderRevZigzag {r : ℕ} (hr : 1 ≤ r) (k : ℕ) (hk : k < r) :
    (ladderGraph r).Walk (ladderYL hr) (⟨k, hk⟩, false) :=
  ((ladderZigzagSeg r 0 k (by omega)).map (ladderFlip r).toHom).copy
    (by ext <;> simp [ladderYL]) (by ext <;> simp)

private theorem isPath_ladderRevZigzag {r : ℕ} (hr : 1 ≤ r) {k : ℕ} (hk : k < r) :
    (ladderRevZigzag hr k hk).IsPath := by
  unfold ladderRevZigzag
  rw [Walk.isPath_copy]
  exact (isPath_ladderZigzagSeg (by omega)).map (ladderFlip r).injective

private theorem mem_support_ladderRevZigzag {r : ℕ} (hr : 1 ≤ r) {k : ℕ} (hk : k < r)
    (v : Fin r × Bool) : v ∈ (ladderRevZigzag hr k hk).support ↔ v.1.1 ≤ k := by
  unfold ladderRevZigzag
  rw [Walk.support_copy, Walk.support_map]
  simp only [List.mem_map, mem_support_ladderZigzagSeg, Nat.zero_le, true_and]
  constructor
  · rintro ⟨w, hw, rfl⟩
    dsimp
    omega
  · intro hv
    refine ⟨(v.1, !v.2), by dsimp; omega, ?_⟩
    rcases v with ⟨i, b⟩
    cases b <;> rfl

private def ladderLeftPrefix {r : ℕ} (hr : 1 ≤ r) (j : Fin r) :
    (ladderGraph r).Walk (ladderYL hr) (j, true) :=
  if hj0 : j.1 = 0 then
    Walk.nil.copy rfl (by ext <;> simp [ladderYL, hj0])
  else
    have hlt0 : j.1 - 1 < r := by omega
    have hadj : (ladderGraph r).Adj (⟨j.1 - 1, hlt0⟩, false) (j, true) := by
      rw [ladderGraph_adj_false_true]
      dsimp
      omega
    (ladderRevZigzag hr (j.1 - 1) hlt0).concat hadj

private theorem isPath_ladderLeftPrefix {r : ℕ} (hr : 1 ≤ r) (j : Fin r) :
    (ladderLeftPrefix hr j).IsPath := by
  unfold ladderLeftPrefix
  split_ifs with hj0
  · simp [Walk.isPath_copy]
  · rw [Walk.isPath_concat]
    have hlt0 : j.1 - 1 < r := by omega
    refine ⟨isPath_ladderRevZigzag hr hlt0, ?_⟩
    rw [mem_support_ladderRevZigzag]
    dsimp
    omega

private theorem mem_support_ladderLeftPrefix {r : ℕ} (hr : 1 ≤ r) (j : Fin r) (v : Fin r × Bool) :
    v ∈ (ladderLeftPrefix hr j).support ↔ v.1.1 < j.1 ∨ v = (j, true) := by
  unfold ladderLeftPrefix
  split_ifs with hj0
  · rw [Walk.support_copy, Walk.support_nil, List.mem_singleton]
    constructor
    · rintro rfl
      right
      ext <;> simp [ladderYL, hj0]
    · rintro (h | rfl)
      · omega
      · ext <;> simp [ladderYL, hj0]
  · rw [Walk.support_concat, List.mem_append, mem_support_ladderRevZigzag, List.mem_singleton]
    constructor
    · rintro (h | rfl)
      · left; omega
      · right; rfl
    · rintro (h | rfl)
      · left; omega
      · right; rfl

/-- For every `1 ≤ r` and `j : Fin r`, deleting `x_j = (j, false)` from `ladderGraph r` leaves
a graph with a Hamiltonian path from `y_L` to `y_R`. -/
theorem ladderGraph_induce_ne_x_hasHamPathBetween_yL_yR {r : ℕ} (hr : 1 ≤ r) (j : Fin r) :
    HasHamPathBetween ((ladderGraph r).induce {v | v ≠ (j, false)})
      ⟨ladderYL hr, by simp [ladderYL]⟩ ⟨ladderYR hr, by simp [ladderYR]⟩ := by
  by_cases hjr : j.1 + 1 = r
  · have hlast : (j, true) = ladderYR hr := by
      ext <;> simp [ladderYR]; omega
    let p : (ladderGraph r).Walk (ladderYL hr) (ladderYR hr) :=
      (ladderLeftPrefix hr j).copy rfl hlast
    have hp : p.IsPath := by simpa [p] using isPath_ladderLeftPrefix hr j
    have hs : ∀ v ∈ p.support, v ∈ {v | v ≠ (j, false)} := by
      intro v hv
      simp only [p, Walk.support_copy, mem_support_ladderLeftPrefix] at hv
      intro heq
      subst heq
      rcases hv with h | h <;> simp at h
    have hcov : ∀ v ∈ {v | v ≠ (j, false)}, v ∈ p.support := by
      intro v hv
      simp only [p, Walk.support_copy, mem_support_ladderLeftPrefix]
      have hvlt := v.1.isLt
      rcases lt_trichotomy v.1.1 j.1 with hlt | heq | hgt
      · exact Or.inl hlt
      · right
        rcases v with ⟨i, b⟩
        cases b
        · exfalso; apply hv; exact Prod.ext (Fin.ext heq) rfl
        · exact Prod.ext (Fin.ext heq) rfl
      · omega
    exact HasHamPathBetween.induce_of_walk hp hs hcov
  · have hjlt : j.1 + 1 < r := by have := j.isLt; omega
    have hadj : (ladderGraph r).Adj (j, true) (⟨j.1 + 1, hjlt⟩, false) := by
      rw [ladderGraph_adj_true_false]
      dsimp
      omega
    let k : ℕ := r - 1 - (j.1 + 1)
    have hlt : (j.1 + 1) + k < r := by omega
    let q : (ladderGraph r).Walk (⟨j.1 + 1, hjlt⟩, false) (ladderYR hr) :=
      (ladderZigzagSeg r (j.1 + 1) k hlt).copy rfl (by ext <;> simp [ladderYR]; omega)
    let p : (ladderGraph r).Walk (ladderYL hr) (ladderYR hr) :=
      (ladderLeftPrefix hr j).append (.cons hadj q)
    have hp : p.IsPath := by
      rw [Walk.isPath_append_cons]
      refine ⟨isPath_ladderLeftPrefix hr j, ?_, ?_⟩
      · simpa [q] using isPath_ladderZigzagSeg hlt
      · rw [List.disjoint_left]
        intro v hv1 hv2
        rw [mem_support_ladderLeftPrefix] at hv1
        simp only [q, Walk.support_copy, mem_support_ladderZigzagSeg] at hv2
        rcases hv1 with h | rfl
        · omega
        · dsimp at hv2; omega
    have hs : ∀ v ∈ p.support, v ∈ {v | v ≠ (j, false)} := by
      intro v hv
      simp only [p, Walk.support_append_cons, List.mem_append, mem_support_ladderLeftPrefix,
        q, Walk.support_copy, mem_support_ladderZigzagSeg] at hv
      intro heq
      subst heq
      rcases hv with (h | h) | ⟨h, _⟩ <;> simp at h
    have hcov : ∀ v ∈ {v | v ≠ (j, false)}, v ∈ p.support := by
      intro v hv
      simp only [p, Walk.support_append_cons, List.mem_append, mem_support_ladderLeftPrefix,
        q, Walk.support_copy, mem_support_ladderZigzagSeg]
      have hvlt := v.1.isLt
      rcases lt_trichotomy v.1.1 j.1 with hlt' | heq | hgt'
      · exact Or.inl (Or.inl hlt')
      · left; right
        rcases v with ⟨i, b⟩
        cases b
        · exfalso; apply hv; exact Prod.ext (Fin.ext heq) rfl
        · exact Prod.ext (Fin.ext heq) rfl
      · right; omega
    exact HasHamPathBetween.induce_of_walk hp hs hcov

private def ladderFlipInduceIso {r : ℕ} (j : Fin r) :
    (ladderGraph r).induce {v | v ≠ (j, false)} ≃g
      (ladderGraph r).induce {v | v ≠ (j, true)} where
  toFun v := ⟨ladderFlip r v.1, fun h ↦ v.2 ((ladderFlip r).injective (by simpa using h))⟩
  invFun v := ⟨ladderFlip r v.1, fun h ↦ v.2 ((ladderFlip r).injective (by simpa using h))⟩
  left_inv v := Subtype.ext ((ladderFlip r).left_inv v.1)
  right_inv v := Subtype.ext ((ladderFlip r).right_inv v.1)
  map_rel_iff' := (ladderFlip r).map_rel_iff

/-- For every `1 ≤ r` and `j : Fin r`, deleting `y_j = (j, true)` from `ladderGraph r` leaves
a graph with a Hamiltonian path from `x_L` to `x_R`. -/
theorem ladderGraph_induce_ne_y_hasHamPathBetween_xL_xR {r : ℕ} (hr : 1 ≤ r) (j : Fin r) :
    HasHamPathBetween ((ladderGraph r).induce {v | v ≠ (j, true)})
      ⟨ladderXL hr, by simp [ladderXL]⟩ ⟨ladderXR hr, by simp [ladderXR]⟩ := by
  exact (ladderGraph_induce_ne_x_hasHamPathBetween_yL_yR hr j).map_iso (ladderFlipInduceIso j)

end HamiltonianPaths

section BipartiteSupergraphs

/-- The complete bipartite graph `K_{r,r}` on `Fin r × Bool`, with partite sets `ladderPartX r`
and `ladderPartY r`. -/
def completeBipartiteFinBool (r : ℕ) : SimpleGraph (Fin r × Bool) where
  Adj u v := u.2 ≠ v.2
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := h rfl

/-- Decidable adjacency relation for `completeBipartiteFinBool r`. -/
instance instDecidableRelCompleteBipartiteFinBoolAdj (r : ℕ) :
    DecidableRel (completeBipartiteFinBool r).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.2 ≠ v.2))

@[simp]
theorem completeBipartiteFinBool_adj (r : ℕ) (u v : Fin r × Bool) :
    (completeBipartiteFinBool r).Adj u v ↔ u.2 ≠ v.2 :=
  Iff.rfl

/-- `completeBipartiteFinBool r` is bipartite with respect to `ladderPartX r` and
`ladderPartY r`. -/
theorem isBipartiteWith_completeBipartiteFinBool (r : ℕ) :
    (completeBipartiteFinBool r).IsBipartiteWith ↑(ladderPartX r) ↑(ladderPartY r) := by
  refine ⟨Finset.disjoint_coe.mpr (disjoint_ladderPartX_ladderPartY r), fun u v hadj ↦ ?_⟩
  rcases u with ⟨i, bu⟩
  rcases v with ⟨j, bv⟩
  cases bu <;> cases bv
  · exact absurd rfl hadj
  · left; simp
  · right; simp
  · exact absurd rfl hadj

/-- `completeBipartiteFinBool r` is bipartite. -/
theorem isBipartite_completeBipartiteFinBool (r : ℕ) : (completeBipartiteFinBool r).IsBipartite :=
  (isBipartiteWith_completeBipartiteFinBool r).isBipartite

/-- The complete bipartite graph `K_{r,r}` on `Fin r × Bool` has `r ^ 2` edges. -/
theorem card_edgeFinset_completeBipartiteFinBool (r : ℕ) :
    #(completeBipartiteFinBool r).edgeFinset = r ^ 2 := by
  rw [← isBipartiteWith_sum_degrees_eq_card_edges (isBipartiteWith_completeBipartiteFinBool r)]
  have hdeg (v : Fin r × Bool) (hv : v ∈ ladderPartX r) :
      (completeBipartiteFinBool r).degree v = r := by
    rw [← card_neighborFinset_eq_degree,
      isBipartiteWith_neighborFinset (isBipartiteWith_completeBipartiteFinBool r) hv]
    have hsub : (ladderPartY r).filter ((completeBipartiteFinBool r).Adj v) = ladderPartY r := by
      rw [Finset.filter_eq_self]
      intro w hw
      rw [mem_ladderPartX] at hv
      rw [mem_ladderPartY] at hw
      simp [hv, hw]
    rw [hsub, card_ladderPartY]
  rw [Finset.sum_congr rfl hdeg, Finset.sum_const, card_ladderPartX, smul_eq_mul, sq]

/-- Every edge of `ladderGraph r` is an edge of `completeBipartiteFinBool r`. -/
theorem ladderGraph_le_completeBipartiteFinBool (r : ℕ) :
    ladderGraph r ≤ completeBipartiteFinBool r :=
  fun _ _ h ↦ h.1

/-- A graph `S` on `Fin r × Bool` is a subgraph of `completeBipartiteFinBool r` if and only if it
is bipartite with respect to `ladderPartX r` and `ladderPartY r`. -/
theorem le_completeBipartiteFinBool_iff_isBipartiteWith {r : ℕ}
    {S : SimpleGraph (Fin r × Bool)} :
    S ≤ completeBipartiteFinBool r ↔
      S.IsBipartiteWith ↑(ladderPartX r) ↑(ladderPartY r) := by
  constructor
  · intro hS
    refine ⟨Finset.disjoint_coe.mpr (disjoint_ladderPartX_ladderPartY r), fun u v hadj ↦ ?_⟩
    have hadj' := hS hadj
    rcases u with ⟨i, bu⟩
    rcases v with ⟨j, bv⟩
    cases bu <;> cases bv
    · exact absurd rfl hadj'
    · left; simp
    · right; simp
    · exact absurd rfl hadj'
  · intro hS u v hadj
    rcases hS.mem_of_adj hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
      simp only [Finset.mem_coe, mem_ladderPartX, mem_ladderPartY] at hu hv <;>
      simp [hu, hv]

/-- Any supergraph `S` of `ladderGraph r` on `Fin r × Bool` has a Hamiltonian `x_L y_R`-path. -/
theorem hasHamPathBetween_xL_yR_of_ladderGraph_le {r : ℕ} {S : SimpleGraph (Fin r × Bool)}
    (hr : 1 ≤ r) (hS : ladderGraph r ≤ S) : HasHamPathBetween S (ladderXL hr) (ladderYR hr) :=
  (ladderGraph_hasHamPathBetween_xL_yR hr).mono hS

/-- Any supergraph `S` of `ladderGraph r` on `Fin r × Bool` has a Hamiltonian `y_L x_R`-path. -/
theorem hasHamPathBetween_yL_xR_of_ladderGraph_le {r : ℕ} {S : SimpleGraph (Fin r × Bool)}
    (hr : 1 ≤ r) (hS : ladderGraph r ≤ S) : HasHamPathBetween S (ladderYL hr) (ladderXR hr) :=
  (ladderGraph_hasHamPathBetween_yL_xR hr).mono hS

/-- Deleting any `x_j` from a supergraph `S` of `ladderGraph r` leaves a Hamiltonian
`y_L y_R`-path. -/
theorem induce_ne_x_hasHamPathBetween_yL_yR_of_ladderGraph_le {r : ℕ}
    {S : SimpleGraph (Fin r × Bool)} (hr : 1 ≤ r) (hS : ladderGraph r ≤ S) (j : Fin r) :
    HasHamPathBetween (S.induce {v | v ≠ (j, false)})
      ⟨ladderYL hr, by simp [ladderYL]⟩ ⟨ladderYR hr, by simp [ladderYR]⟩ :=
  (ladderGraph_induce_ne_x_hasHamPathBetween_yL_yR hr j).mono (fun _ _ h ↦ hS h)

/-- Deleting any `y_j` from a supergraph `S` of `ladderGraph r` leaves a Hamiltonian
`x_L x_R`-path. -/
theorem induce_ne_y_hasHamPathBetween_xL_xR_of_ladderGraph_le {r : ℕ}
    {S : SimpleGraph (Fin r × Bool)} (hr : 1 ≤ r) (hS : ladderGraph r ≤ S) (j : Fin r) :
    HasHamPathBetween (S.induce {v | v ≠ (j, true)})
      ⟨ladderXL hr, by simp [ladderXL]⟩ ⟨ladderXR hr, by simp [ladderXR]⟩ :=
  (ladderGraph_induce_ne_y_hasHamPathBetween_xL_xR hr j).mono (fun _ _ h ↦ hS h)

/-- The edges of `completeBipartiteFinBool r` that are not edges of `ladderGraph r`. -/
def nonLadderBipartiteEdges (r : ℕ) : Finset (Sym2 (Fin r × Bool)) :=
  (completeBipartiteFinBool r).edgeFinset \ (ladderGraph r).edgeFinset

/-- For `1 ≤ r`, there are `r ^ 2 - (3 * r - 2)` bipartite edges outside `ladderGraph r`. -/
theorem card_nonLadderBipartiteEdges {r : ℕ} (hr : 1 ≤ r) :
    (nonLadderBipartiteEdges r).card = r ^ 2 - (3 * r - 2) := by
  unfold nonLadderBipartiteEdges
  rw [Finset.card_sdiff_of_subset (edgeFinset_mono (ladderGraph_le_completeBipartiteFinBool r)),
    card_edgeFinset_completeBipartiteFinBool, card_edgeFinset_ladderGraph hr]

/-- The supergraph obtained from `ladderGraph r` by adding the edges in `E'`. -/
def ladderAddEdges (r : ℕ) (E' : Finset (Sym2 (Fin r × Bool))) :
    SimpleGraph (Fin r × Bool) :=
  ladderGraph r ⊔ fromEdgeSet (E' : Set (Sym2 (Fin r × Bool)))

/-- Decidable adjacency relation for `ladderAddEdges r E'`. -/
instance instDecidableRelLadderAddEdgesAdj (r : ℕ) (E' : Finset (Sym2 (Fin r × Bool))) :
    DecidableRel (ladderAddEdges r E').Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((ladderGraph r).Adj u v ∨ (fromEdgeSet (E' : Set (Sym2 (Fin r × Bool)))).Adj u v))

/-- `ladderGraph r` is a subgraph of `ladderAddEdges r E'`. -/
theorem ladderGraph_le_ladderAddEdges (r : ℕ) (E' : Finset (Sym2 (Fin r × Bool))) :
    ladderGraph r ≤ ladderAddEdges r E' :=
  le_sup_left

/-- For any `E' ⊆ nonLadderBipartiteEdges r`, `ladderAddEdges r E'` is a subgraph of
`completeBipartiteFinBool r`. -/
theorem ladderAddEdges_le_completeBipartiteFinBool {r : ℕ}
    {E' : Finset (Sym2 (Fin r × Bool))} (hE' : E' ⊆ nonLadderBipartiteEdges r) :
    ladderAddEdges r E' ≤ completeBipartiteFinBool r := by
  refine sup_le (ladderGraph_le_completeBipartiteFinBool r) ?_
  rw [fromEdgeSet_le]
  intro e he
  have he' : e ∈ E' := he.1
  have hsub : nonLadderBipartiteEdges r ⊆ (completeBipartiteFinBool r).edgeFinset :=
    Finset.sdiff_subset
  exact (mem_edgeFinset).mp (hsub (hE' he'))

/-- For `E' ⊆ nonLadderBipartiteEdges r`, `ladderAddEdges r E'` is bipartite with parts
`ladderPartX r` and `ladderPartY r`. -/
theorem isBipartiteWith_ladderAddEdges {r : ℕ} {E' : Finset (Sym2 (Fin r × Bool))}
    (hE' : E' ⊆ nonLadderBipartiteEdges r) :
    (ladderAddEdges r E').IsBipartiteWith ↑(ladderPartX r) ↑(ladderPartY r) :=
  le_completeBipartiteFinBool_iff_isBipartiteWith.mp
    (ladderAddEdges_le_completeBipartiteFinBool hE')

/-- For `E' ⊆ nonLadderBipartiteEdges r`, `ladderAddEdges r E'` is bipartite. -/
theorem isBipartite_ladderAddEdges {r : ℕ} {E' : Finset (Sym2 (Fin r × Bool))}
    (hE' : E' ⊆ nonLadderBipartiteEdges r) : (ladderAddEdges r E').IsBipartite :=
  (isBipartiteWith_ladderAddEdges hE').isBipartite

/-- The edge finset of `ladderAddEdges r E'` is `(ladderGraph r).edgeFinset ∪ E'` whenever
`E' ⊆ nonLadderBipartiteEdges r`. -/
theorem edgeFinset_ladderAddEdges {r : ℕ} {E' : Finset (Sym2 (Fin r × Bool))}
    (hE' : E' ⊆ nonLadderBipartiteEdges r) :
    (ladderAddEdges r E').edgeFinset = (ladderGraph r).edgeFinset ∪ E' := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet, Finset.mem_union, mem_edgeFinset, mem_edgeSet]
    simp only [ladderAddEdges, sup_adj, fromEdgeSet_adj]
    constructor
    · rintro (h | ⟨he, _⟩)
      · exact Or.inl h
      · exact Or.inr he
    · rintro (h | he)
      · exact Or.inl h
      · right
        have hecb : s(u, v) ∈ (completeBipartiteFinBool r).edgeFinset :=
          Finset.sdiff_subset (hE' he)
        rw [mem_edgeFinset, mem_edgeSet] at hecb
        exact ⟨he, hecb.ne⟩

/-- For `1 ≤ r` and `E' ⊆ nonLadderBipartiteEdges r`, `ladderAddEdges r E'` has exactly
`(3 * r - 2) + E'.card` edges. -/
theorem card_edgeFinset_ladderAddEdges {r : ℕ} (hr : 1 ≤ r)
    {E' : Finset (Sym2 (Fin r × Bool))} (hE' : E' ⊆ nonLadderBipartiteEdges r) :
    #(ladderAddEdges r E').edgeFinset = (3 * r - 2) + E'.card := by
  rw [edgeFinset_ladderAddEdges hE', Finset.card_union_of_disjoint]
  · rw [card_edgeFinset_ladderGraph hr]
  · rw [Finset.disjoint_left]
    intro e heL heE
    have hnot := (Finset.mem_sdiff.mp (hE' heE)).2
    exact hnot heL

/-- The map `E' ↦ ladderAddEdges r E'` is injective on subsets of `nonLadderBipartiteEdges r`. -/
theorem ladderAddEdges_injOn (r : ℕ) :
    Set.InjOn (ladderAddEdges r) {E' | E' ⊆ nonLadderBipartiteEdges r} := by
  intro E₁ hE₁ E₂ hE₂ heq
  have h1 : (ladderAddEdges r E₁).edgeFinset = (ladderAddEdges r E₂).edgeFinset := by
    ext e
    simp only [mem_edgeFinset, heq]
  rw [edgeFinset_ladderAddEdges hE₁, edgeFinset_ladderAddEdges hE₂] at h1
  have hdisj₁ : Disjoint (ladderGraph r).edgeFinset E₁ := by
    rw [Finset.disjoint_left]
    intro e heL heE
    exact (Finset.mem_sdiff.mp (hE₁ heE)).2 heL
  have hdisj₂ : Disjoint (ladderGraph r).edgeFinset E₂ := by
    rw [Finset.disjoint_left]
    intro e heL heE
    exact (Finset.mem_sdiff.mp (hE₂ heE)).2 heL
  ext e
  have he := Finset.ext_iff.mp h1 e
  simp only [Finset.mem_union] at he
  constructor
  · intro h
    have heL : e ∉ (ladderGraph r).edgeFinset := Finset.disjoint_right.mp hdisj₁ h
    rcases he.mp (Or.inr h) with hL | h2
    · exact absurd hL heL
    · exact h2
  · intro h
    have heL : e ∉ (ladderGraph r).edgeFinset := Finset.disjoint_right.mp hdisj₂ h
    rcases he.mpr (Or.inr h) with hL | h1'
    · exact absurd hL heL
    · exact h1'

end BipartiteSupergraphs

section IndependentSetConstruction

/-- The left independent-set piece `A = {(i, false) | i < α}` in `Fin (α + β + 1) × Bool`. -/
def indepLeft (α β : ℕ) : Finset (Fin (α + β + 1) × Bool) :=
  Finset.univ.filter (fun v ↦ v.2 = false ∧ v.1.1 < α)

/-- The right independent-set piece `B = {(j, true) | α + 1 ≤ j}` in
`Fin (α + β + 1) × Bool`. -/
def indepRight (α β : ℕ) : Finset (Fin (α + β + 1) × Bool) :=
  Finset.univ.filter (fun v ↦ v.2 = true ∧ α + 1 ≤ v.1.1)

@[simp]
theorem mem_indepLeft {α β : ℕ} {v : Fin (α + β + 1) × Bool} :
    v ∈ indepLeft α β ↔ v.2 = false ∧ v.1.1 < α := by
  simp [indepLeft]

@[simp]
theorem mem_indepRight {α β : ℕ} {v : Fin (α + β + 1) × Bool} :
    v ∈ indepRight α β ↔ v.2 = true ∧ α + 1 ≤ v.1.1 := by
  simp [indepRight]

/-- `indepLeft α β` is a subset of `ladderPartX (α + β + 1)`. -/
theorem indepLeft_subset_ladderPartX (α β : ℕ) :
    indepLeft α β ⊆ ladderPartX (α + β + 1) := by
  intro v hv
  simp only [mem_indepLeft] at hv
  simp [hv.1]

/-- `indepRight α β` is a subset of `ladderPartY (α + β + 1)`. -/
theorem indepRight_subset_ladderPartY (α β : ℕ) :
    indepRight α β ⊆ ladderPartY (α + β + 1) := by
  intro v hv
  simp only [mem_indepRight] at hv
  simp [hv.1]

/-- `indepLeft α β` has cardinality `α`. -/
@[simp]
theorem card_indepLeft (α β : ℕ) : (indepLeft α β).card = α := by
  have hbij : (indepLeft α β).card = (Finset.range α).card := by
    refine Finset.card_bij (fun v _ ↦ v.1.1) (fun v hv ↦ ?_) (fun u hu v hv huv ↦ ?_)
      (fun k hk ↦ ?_)
    · simp only [mem_indepLeft] at hv
      exact Finset.mem_range.mpr hv.2
    · simp only [mem_indepLeft] at hu hv
      ext
      · exact huv
      · exact hu.1.trans hv.1.symm
    · simp only [Finset.mem_range] at hk
      exact ⟨(⟨k, by omega⟩, false), by simp [hk], rfl⟩
  rw [hbij, Finset.card_range]

/-- `indepRight α β` has cardinality `β`. -/
@[simp]
theorem card_indepRight (α β : ℕ) : (indepRight α β).card = β := by
  have hbij : (indepRight α β).card = (Finset.Ico (α + 1) (α + β + 1)).card := by
    refine Finset.card_bij (fun v _ ↦ v.1.1) (fun v hv ↦ ?_) (fun u hu v hv huv ↦ ?_)
      (fun k hk ↦ ?_)
    · simp only [mem_indepRight] at hv
      simp only [Finset.mem_Ico]
      exact ⟨hv.2, v.1.isLt⟩
    · simp only [mem_indepRight] at hu hv
      ext
      · exact huv
      · exact hu.1.trans hv.1.symm
    · simp only [Finset.mem_Ico] at hk
      exact ⟨(⟨k, hk.2⟩, true), by simp [hk.1], rfl⟩
  rw [hbij, Nat.card_Ico]
  omega

/-- `indepLeft α β` and `indepRight α β` are disjoint. -/
theorem disjoint_indepLeft_indepRight (α β : ℕ) :
    Disjoint (indepLeft α β) (indepRight α β) :=
  Finset.disjoint_of_subset_left (indepLeft_subset_ladderPartX α β)
    (Finset.disjoint_of_subset_right (indepRight_subset_ladderPartY α β)
      (disjoint_ladderPartX_ladderPartY (α + β + 1)))

/-- No edge of `ladderGraph (α + β + 1)` joins a vertex in `indepLeft α β` to a vertex in
`indepRight α β`. -/
theorem not_adj_ladderGraph_indepLeft_indepRight {α β : ℕ} {u v : Fin (α + β + 1) × Bool}
    (hu : u ∈ indepLeft α β) (hv : v ∈ indepRight α β) :
    ¬ (ladderGraph (α + β + 1)).Adj u v := by
  simp only [mem_indepLeft] at hu
  simp only [mem_indepRight] at hv
  rw [ladderGraph_adj]
  intro h
  omega

/-- `indepLeft α β ∪ indepRight α β` is an independent set in `ladderGraph (α + β + 1)`. -/
theorem isIndepSet_ladderGraph_indepLeft_union_indepRight (α β : ℕ) :
    (ladderGraph (α + β + 1)).IsIndepSet ↑(indepLeft α β ∪ indepRight α β) := by
  rw [isIndepSet_iff]
  intro u hu v hv _
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hu hv
  rcases hu with huL | huR <;> rcases hv with hvL | hvR
  · simp only [mem_indepLeft] at huL hvL
    rw [ladderGraph_adj]
    intro h
    exact h.1 (huL.1.trans hvL.1.symm)
  · exact not_adj_ladderGraph_indepLeft_indepRight huL hvR
  · exact fun hadj ↦ not_adj_ladderGraph_indepLeft_indepRight hvL huR hadj.symm
  · simp only [mem_indepRight] at huR hvR
    rw [ladderGraph_adj]
    intro h
    exact h.1 (huR.1.trans hvR.1.symm)

/-- Every edge between `indepLeft α β` and `indepRight α β` belongs to
`nonLadderBipartiteEdges (α + β + 1)`. -/
theorem sym2_mem_nonLadderBipartiteEdges_of_mem_indep {α β : ℕ}
    {u v : Fin (α + β + 1) × Bool} (hu : u ∈ indepLeft α β) (hv : v ∈ indepRight α β) :
    s(u, v) ∈ nonLadderBipartiteEdges (α + β + 1) := by
  rw [nonLadderBipartiteEdges, Finset.mem_sdiff, mem_edgeFinset, mem_edgeFinset,
    mem_edgeSet, mem_edgeSet]
  refine ⟨?_, not_adj_ladderGraph_indepLeft_indepRight hu hv⟩
  simp only [mem_indepLeft] at hu
  simp only [mem_indepRight] at hv
  simp [hu.1, hv.1]

/-- Any bipartite graph `H` on a finite vertex set partitioned into `A` and `B` of sizes `α` and
`β` embeds as an induced subgraph of a bipartite supergraph `S` satisfying
`ladderGraph (α + β + 1) ≤ S ≤ completeBipartiteFinBool (α + β + 1)`. -/
theorem exists_bipartite_supergraph_induce_iso {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {A B : Finset V} (hAB : H.IsBipartiteWith ↑A ↑B)
    (huniv : A ∪ B = Finset.univ) (α β : ℕ) (hA : A.card = α) (hB : B.card = β) :
    ∃ S : SimpleGraph (Fin (α + β + 1) × Bool),
      ladderGraph (α + β + 1) ≤ S ∧
      S ≤ completeBipartiteFinBool (α + β + 1) ∧
      Nonempty (H ≃g S.induce ↑(indepLeft α β ∪ indepRight α β)) := by
  classical
  have hdisjAB : Disjoint A B := Finset.disjoint_coe.mp hAB.disjoint
  have hdisjLR : Disjoint (indepLeft α β) (indepRight α β) := disjoint_indepLeft_indepRight α β
  have heA : Nonempty (A ≃ indepLeft α β) := by
    rw [← Fintype.card_eq, Fintype.card_coe, Fintype.card_coe, hA, card_indepLeft]
  have heB : Nonempty (B ≃ indepRight α β) := by
    rw [← Fintype.card_eq, Fintype.card_coe, Fintype.card_coe, hB, card_indepRight]
  obtain ⟨eA⟩ := heA
  obtain ⟨eB⟩ := heB
  let f : V → Fin (α + β + 1) × Bool := fun v ↦
    if hv : v ∈ A then (eA ⟨v, hv⟩).1
    else (eB ⟨v, by
      have : v ∈ A ∪ B := by rw [huniv]; exact Finset.mem_univ v
      exact (Finset.mem_union.mp this).resolve_left hv⟩).1
  have hf_memA {v : V} (hv : v ∈ A) : f v ∈ indepLeft α β := by
    simp only [f]
    split_ifs
    exact (eA ⟨v, hv⟩).2
  have hf_memB {v : V} (hv : v ∈ B) : f v ∈ indepRight α β := by
    have hvA : v ∉ A := Finset.disjoint_right.mp hdisjAB hv
    simp only [f]
    split_ifs
    exact (eB ⟨v, hv⟩).2
  have hf_mem {v : V} : f v ∈ indepLeft α β ∪ indepRight α β := by
    have hv : v ∈ A ∪ B := by rw [huniv]; exact Finset.mem_univ v
    rcases Finset.mem_union.mp hv with hvA | hvB
    · exact Finset.mem_union_left _ (hf_memA hvA)
    · exact Finset.mem_union_right _ (hf_memB hvB)
  have hf_inj : Function.Injective f := by
    intro u v huv
    have hu : u ∈ A ∪ B := by rw [huniv]; exact Finset.mem_univ u
    have hv : v ∈ A ∪ B := by rw [huniv]; exact Finset.mem_univ v
    rcases Finset.mem_union.mp hu with huA | huB <;>
      rcases Finset.mem_union.mp hv with hvA | hvB
    · simp only [f] at huv
      split_ifs at huv
      exact congrArg Subtype.val (eA.injective (Subtype.ext huv))
    · exfalso
      have hL := hf_memA huA
      have hR := hf_memB hvB
      rw [huv] at hL
      exact Finset.disjoint_left.mp hdisjLR hL hR
    · exfalso
      have hR := hf_memB huB
      have hL := hf_memA hvA
      rw [huv] at hR
      exact Finset.disjoint_right.mp hdisjLR hR hL
    · have huA : u ∉ A := Finset.disjoint_right.mp hdisjAB huB
      have hvA : v ∉ A := Finset.disjoint_right.mp hdisjAB hvB
      simp only [f] at huv
      split_ifs at huv
      exact congrArg Subtype.val (eB.injective (Subtype.ext huv))
  have hf_surj : ∀ w ∈ indepLeft α β ∪ indepRight α β, ∃ v : V, f v = w := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwL | hwR
    · refine ⟨(eA.symm ⟨w, hwL⟩).1, ?_⟩
      have hmem : (eA.symm ⟨w, hwL⟩).1 ∈ A := (eA.symm ⟨w, hwL⟩).2
      simp only [f]
      split_ifs
      exact congrArg Subtype.val (eA.apply_symm_apply ⟨w, hwL⟩)
    · refine ⟨(eB.symm ⟨w, hwR⟩).1, ?_⟩
      have hmem : (eB.symm ⟨w, hwR⟩).1 ∈ B := (eB.symm ⟨w, hwR⟩).2
      have hnotA : (eB.symm ⟨w, hwR⟩).1 ∉ A := Finset.disjoint_right.mp hdisjAB hmem
      simp only [f]
      split_ifs
      exact congrArg Subtype.val (eB.apply_symm_apply ⟨w, hwR⟩)
  let E' : Finset (Sym2 (Fin (α + β + 1) × Bool)) :=
    H.edgeFinset.image (Sym2.map f)
  have hE' : E' ⊆ nonLadderBipartiteEdges (α + β + 1) := by
    intro e he
    simp only [E', Finset.mem_image] at he
    rcases he with ⟨e₀, he₀, rfl⟩
    induction e₀ using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet] at he₀
      rw [Sym2.map_mk]
      rcases hAB.mem_of_adj he₀ with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
      · exact sym2_mem_nonLadderBipartiteEdges_of_mem_indep (hf_memA huA) (hf_memB hvB)
      · rw [Sym2.eq_swap]
        exact sym2_mem_nonLadderBipartiteEdges_of_mem_indep (hf_memA hvA) (hf_memB huB)
  let S := ladderAddEdges (α + β + 1) E'
  refine ⟨S, ladderGraph_le_ladderAddEdges _ _, ladderAddEdges_le_completeBipartiteFinBool hE',
    ⟨?_⟩⟩
  have hindep := isIndepSet_ladderGraph_indepLeft_union_indepRight α β
  rw [isIndepSet_iff] at hindep
  refine RelIso.ofSurjective ⟨⟨fun v ↦ ⟨f v, hf_mem⟩, ?_⟩, ?_⟩ ?_
  · intro u v huv
    dsimp at huv
    exact hf_inj (congrArg Subtype.val huv)
  · intro u v
    constructor
    · intro hadj
      change S.Adj (f u) (f v) at hadj
      rcases hadj with hLad | hE
      · exfalso
        by_cases hne : f u = f v
        · exact hLad.ne hne
        · exact hindep hf_mem hf_mem hne hLad
      · rw [fromEdgeSet_adj] at hE
        simp only [E', Finset.mem_coe, Finset.mem_image] at hE
        rcases hE.1 with ⟨e₀, he₀, heeq⟩
        induction e₀ using Sym2.ind with
        | _ a b =>
          rw [mem_edgeFinset, mem_edgeSet] at he₀
          rw [Sym2.map_mk, Sym2.eq_iff] at heeq
          rcases heeq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [← hf_inj ha, ← hf_inj hb]; exact he₀
          · rw [← hf_inj ha, ← hf_inj hb]; exact he₀.symm
    · intro hadj
      change S.Adj (f u) (f v)
      right
      rw [fromEdgeSet_adj]
      refine ⟨?_, hf_inj.ne hadj.ne⟩
      simp only [E', Finset.mem_coe, Finset.mem_image]
      exact ⟨s(u, v), (mem_edgeFinset).mpr ((mem_edgeSet H).mpr hadj), rfl⟩
  · rintro ⟨w, hw⟩
    obtain ⟨v, rfl⟩ := hf_surj w hw
    exact ⟨v, rfl⟩

end IndependentSetConstruction

end Papers.arxiv_2611_23018
