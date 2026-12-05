module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Salehi, "Cantor's Powerset Theorem,
   Graph-Theoretically", arXiv:2602.13663 (v2), https://arxiv.org/abs/2602.13663, DOI:
   https://doi.org/10.1080/00255572.2026.2648570. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.BoxProduct

/-!
# Definitions for Graph-Theoretic Anti-Diagonal Sets

This module defines the vertex predicates and anti-diagonal vertex sets introduced in Saeed Salehi,
"Cantor's Powerset Theorem, Graph-Theoretically" (`arXiv:2602.13663v2`), formulated on canonical
`Digraph V` carriers (`Mathlib.Combinatorics.Digraph.Basic`), `Digraph.outNeighborSet`
(`PaperLib.Combinatorics.Digraph.Basic`), and `Digraph.walkOutSet`
(`PaperLib.Combinatorics.Digraph.BoxProduct`).

## Main declarations

- `Papers.arxiv_2602_13663.IsLooped`, `Papers.arxiv_2602_13663.IsUnlooped`:
  self-loop and loop-free vertex predicates, related to `Digraph.IsLoopless`.
- `Papers.arxiv_2602_13663.antiDiag`: Cantor's anti-diagonal set $\mathcal{D}$ of unlooped
  vertices.
- `Papers.arxiv_2602_13663.antiDiagNat`: Quine's $n$-step anti-diagonal set $\mathcal{D}_n$ of
  vertices admitting no closed directed walk of length $n + 1$, together with `Fin`-indexed and
  `List`-chain characterizations and the convention $\mathcal{D}_0 = \mathcal{D}$.
- `Papers.arxiv_2602_13663.IsInfiniteWalkFrom`, `Papers.arxiv_2602_13663.antiDiagInf`:
  infinite directed walks starting at a vertex and Raja's anti-diagonal set $\mathcal{D}_\infty$.
- `Papers.arxiv_2602_13663.antiDiagSet`: Salehi's generalized anti-diagonal set $\mathcal{D}_S$
  for $S \subseteq \mathbb{N}$.
- `Papers.arxiv_2602_13663.memDigraph`: the directed membership graph associated with a map
  `V → Set V`.

## Source correspondence

- `arXiv-Cantor-graph.tex` (`arXiv:2602.13663v2`):
  - Lines 58–61: `Digraph V` and `Digraph.outNeighborSet` for $G = (V, E)$ and $\mathsf{Out}(v)$.
  - Lines 71–75: `IsLooped`, `IsUnlooped`, `antiDiag` ($\mathcal{D}$).
  - Lines 93–97, 136: `antiDiagNat` ($\mathcal{D}_n$, $\mathcal{D}_0 = \mathcal{D}$) and
    `antiDiagInf` ($\mathcal{D}_\infty$).
  - Lines 99–106: `antiDiagSet` ($\mathcal{D}_S$).
  - Title (line 47): `memDigraph`, relating the graph-theoretic setup to Cantor's powerset theorem.
-/

public section

namespace Papers.arxiv_2602_13663

section LoopedAndCantor

variable {V : Type*}

/-- A vertex `v` in a digraph `D` is *looped* when it has a self-loop `D.Adj v v`. -/
def IsLooped (D : Digraph V) (v : V) : Prop :=
  D.Adj v v

/-- Definitional unfolding of `IsLooped`. -/
lemma isLooped_def (D : Digraph V) (v : V) : IsLooped D v = D.Adj v v := by
  rw [IsLooped]

/-- Membership characterization for `IsLooped`. -/
@[simp, grind =]
theorem isLooped_iff {D : Digraph V} {v : V} : IsLooped D v ↔ D.Adj v v :=
  .rfl

/-- A vertex `v` in a digraph `D` is *unlooped* when `¬ D.Adj v v`. -/
def IsUnlooped (D : Digraph V) (v : V) : Prop :=
  ¬ D.Adj v v

/-- Definitional unfolding of `IsUnlooped`. -/
lemma isUnlooped_def (D : Digraph V) (v : V) : IsUnlooped D v = ¬ D.Adj v v := by
  rw [IsUnlooped]

/-- Membership characterization for `IsUnlooped`. -/
@[simp, grind =]
theorem isUnlooped_iff {D : Digraph V} {v : V} : IsUnlooped D v ↔ ¬ D.Adj v v :=
  .rfl

/-- A vertex is unlooped if and only if it is not looped. -/
theorem isUnlooped_iff_not_isLooped {D : Digraph V} {v : V} :
    IsUnlooped D v ↔ ¬ IsLooped D v :=
  .rfl

/-- A digraph is loopless if and only if every vertex is unlooped. -/
theorem isLoopless_iff_forall_isUnlooped {D : Digraph V} :
    D.IsLoopless ↔ ∀ v : V, IsUnlooped D v :=
  .rfl

/-- Cantor's anti-diagonal set $\mathcal{D} = \{u \in V \mid \neg u E u\}$ of all unlooped
vertices in `D`. -/
def antiDiag (D : Digraph V) : Set V :=
  {u : V | ¬ D.Adj u u}

/-- Definitional unfolding of `antiDiag`. -/
lemma antiDiag_def (D : Digraph V) : antiDiag D = {u : V | ¬ D.Adj u u} := by
  rw [antiDiag]

/-- Membership characterization for Cantor's anti-diagonal set `antiDiag`. -/
@[simp, grind =]
theorem mem_antiDiag_iff {D : Digraph V} {v : V} : v ∈ antiDiag D ↔ ¬ D.Adj v v :=
  .rfl

/-- `antiDiag D` is the set of all unlooped vertices of `D`. -/
theorem antiDiag_eq_setOf_isUnlooped (D : Digraph V) :
    antiDiag D = {u : V | IsUnlooped D u} := by
  ext u
  simp

/-- `antiDiag D` consists of vertices not lying in their own outgoing neighborhood. -/
theorem antiDiag_eq_setOf_notMem_outNeighborSet (D : Digraph V) :
    antiDiag D = {u : V | u ∉ D.outNeighborSet u} := by
  ext u
  simp

end LoopedAndCantor

section FiniteWalksAndQuine

variable {V : Type*}

/-- Characterization of `D.walkOutSet k u` via `Fin (k + 1)`-indexed directed walks. -/
theorem mem_walkOutSet_iff_exists_fin {D : Digraph V} {k : ℕ} {u v : V} :
    v ∈ D.walkOutSet k u ↔
      ∃ w : Fin (k + 1) → V,
        w 0 = u ∧ w (Fin.last k) = v ∧ ∀ i : Fin k, D.Adj (w i.castSucc) (w i.succ) := by
  induction k generalizing v with
  | zero =>
    rw [Digraph.walkOutSet_zero, Set.mem_singleton_iff]
    constructor
    · rintro rfl
      exact ⟨fun _ ↦ v, rfl, rfl, fun i ↦ Fin.elim0 i⟩
    · rintro ⟨w, hu, hv, -⟩
      have h0 : (0 : Fin 1) = Fin.last 0 := rfl
      rw [← hv, ← h0, hu]
  | succ k ih =>
    rw [Digraph.mem_walkOutSet_succ_iff]
    constructor
    · rintro ⟨z, hz, hzv⟩
      obtain ⟨w', hw0, hwl, hwadj⟩ := ih.mp hz
      let w : Fin (k + 2) → V := fun i ↦
        if h : i.val ≤ k then w' ⟨i.val, Nat.lt_succ_of_le h⟩ else v
      refine ⟨w, ?_, ?_, ?_⟩
      · simp [w, hw0]
      · simp [w, Fin.last]
      · intro i
        by_cases hi : i.val < k
        · have h1 : i.castSucc.val ≤ k := Nat.le_of_lt hi
          have h2 : i.succ.val ≤ k := hi
          dsimp only [w]
          simp only [h1, h2, ↓reduceDIte]
          exact hwadj ⟨i.val, hi⟩
        · have hik : i.val = k := Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hi) i.isLt
          have h1 : i.castSucc.val ≤ k := by simp [hik]
          have h2 : ¬ i.succ.val ≤ k := by simp [hik]
          have hcast : (⟨i.castSucc.val, Nat.lt_succ_of_le h1⟩ : Fin (k + 1)) = Fin.last k :=
            Fin.ext (by simpa using hik)
          dsimp only [w]
          simp only [h1, h2, ↓reduceDIte, hcast, hwl]
          exact hzv
    · rintro ⟨w, hw0, hwlast, hwadj⟩
      refine ⟨w (Fin.last k).castSucc, ih.mpr ⟨fun i ↦ w i.castSucc, hw0, rfl, fun i ↦ ?_⟩, ?_⟩
      · exact hwadj i.castSucc
      · have hlast : (Fin.last k).succ = Fin.last (k + 1) := Fin.succ_last k
        simpa [hlast, hwlast] using hwadj (Fin.last k)

/-- Quine's anti-diagonal set $\mathcal{D}_n$ (and $\mathcal{D}_0 = \mathcal{D}$), consisting of
all vertices `v` having no closed directed walk of length `n + 1` in `D`. -/
def antiDiagNat (D : Digraph V) (n : ℕ) : Set V :=
  {v : V | v ∉ D.walkOutSet (n + 1) v}

/-- Definitional unfolding of `antiDiagNat`. -/
lemma antiDiagNat_def (D : Digraph V) (n : ℕ) :
    antiDiagNat D n = {v : V | v ∉ D.walkOutSet (n + 1) v} := by
  rw [antiDiagNat]

/-- Membership characterization for `antiDiagNat`. -/
@[simp, grind =]
theorem mem_antiDiagNat_iff {D : Digraph V} {n : ℕ} {v : V} :
    v ∈ antiDiagNat D n ↔ v ∉ D.walkOutSet (n + 1) v :=
  .rfl

/-- The convention $\mathcal{D}_0 = \mathcal{D}$. -/
@[simp]
theorem antiDiagNat_zero (D : Digraph V) : antiDiagNat D 0 = antiDiag D := by
  ext v
  simp [Digraph.walkOutSet_one]

/-- Exact finite-sequence characterization of $\mathcal{D}_n$: `v ∈ antiDiagNat D n` iff there is
no closed walk $v E w_1 E \cdots E w_n E v$ of length `n + 1`. -/
theorem mem_antiDiagNat_iff_not_exists_fin {D : Digraph V} {n : ℕ} {v : V} :
    v ∈ antiDiagNat D n ↔
      ¬ ∃ w : Fin (n + 2) → V,
        w 0 = v ∧ w (Fin.last (n + 1)) = v ∧ ∀ i : Fin (n + 1), D.Adj (w i.castSucc) (w i.succ) :=
  not_congr mem_walkOutSet_iff_exists_fin

/-- Vertex-list characterization of $\mathcal{D}_n$: `v ∈ antiDiagNat D n` iff there is no list
`l` of `n` intermediate vertices with `(v :: l ++ [v]).IsChain D.Adj`. -/
theorem mem_antiDiagNat_iff_not_exists_list {D : Digraph V} {n : ℕ} {v : V} :
    v ∈ antiDiagNat D n ↔
      ¬ ∃ l : List V, l.length = n ∧ (v :: (l ++ [v])).IsChain D.Adj := by
  rw [mem_antiDiagNat_iff_not_exists_fin]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨w, hw0, hwlast, hwadj⟩
    refine ⟨List.ofFn (fun i : Fin n ↦ w i.succ.castSucc), List.length_ofFn, ?_⟩
    rw [List.isChain_iff_getElem]
    intro i hi
    have hlen :
        (v :: (List.ofFn (fun j : Fin n ↦ w j.succ.castSucc) ++ [v])).length = n + 2 := by
      simp
    have hi2 : i + 1 < n + 2 := hlen ▸ hi
    have hget : ∀ (j : ℕ) (hj : j < n + 2),
        (v :: (List.ofFn (fun k : Fin n ↦ w k.succ.castSucc) ++ [v]))[j]'(by simp; omega) =
          w ⟨j, hj⟩ := by
      intro j hj
      cases j with
      | zero => exact hw0.symm
      | succ j =>
        by_cases hjn : j < n
        · simp [List.getElem_append_left, hjn]
        · have hjeq : j = n := by omega
          subst hjeq
          have hlast :
              (v :: (List.ofFn (fun k : Fin j ↦ w k.succ.castSucc) ++ [v]))[j + 1]'(by simp) =
                v := by
            simp [List.getElem_append_right]
          exact hlast.trans hwlast.symm
    rw [hget i (Nat.lt_of_succ_lt hi2), hget (i + 1) hi2]
    exact hwadj ⟨i, Nat.lt_of_succ_lt_succ hi2⟩
  · rintro ⟨l, rfl, hchain⟩
    let full : List V := v :: (l ++ [v])
    have hflen : full.length = l.length + 2 := by
      simp [full]
    refine ⟨fun i ↦ full[i.val]'(by rw [hflen]; exact i.isLt), rfl, ?_, fun i ↦ ?_⟩
    · simp [full, List.getElem_append_right]
    · exact (List.isChain_iff_getElem.mp hchain) i.val
        (by rw [hflen]; exact Nat.succ_lt_succ i.isLt)

/-- Characterization of $\mathcal{D}_1$: `v ∈ antiDiagNat D 1` iff no `w` satisfies
`D.Adj v w ∧ D.Adj w v`. -/
theorem mem_antiDiagNat_one_iff {D : Digraph V} {v : V} :
    v ∈ antiDiagNat D 1 ↔ ¬ ∃ w : V, D.Adj v w ∧ D.Adj w v := by
  rw [mem_antiDiagNat_iff_not_exists_fin]
  refine not_congr ⟨fun ⟨w, hw0, hw2, hwadj⟩ ↦ ⟨w 1, ?_, ?_⟩, fun ⟨z, hvz, hzv⟩ ↦ ?_⟩
  · simpa [hw0] using hwadj 0
  · have hw12 : D.Adj (w 1) (w (Fin.last 2)) := hwadj 1
    rwa [hw2] at hw12
  · refine ⟨![v, z, v], rfl, rfl, fun i ↦ ?_⟩
    fin_cases i
    · exact hvz
    · exact hzv

end FiniteWalksAndQuine

section InfiniteAndSetAntiDiag

variable {V : Type*}

/-- Predicate asserting that `f : ℕ → V` is an infinite directed walk in `D` starting at `v`. -/
def IsInfiniteWalkFrom (D : Digraph V) (v : V) (f : ℕ → V) : Prop :=
  f 0 = v ∧ ∀ i : ℕ, D.Adj (f i) (f (i + 1))

/-- Definitional unfolding of `IsInfiniteWalkFrom`. -/
lemma isInfiniteWalkFrom_def (D : Digraph V) (v : V) (f : ℕ → V) :
    IsInfiniteWalkFrom D v f = (f 0 = v ∧ ∀ i : ℕ, D.Adj (f i) (f (i + 1))) := by
  rw [IsInfiniteWalkFrom]

/-- Characterization of `IsInfiniteWalkFrom`. -/
@[simp, grind =]
theorem isInfiniteWalkFrom_iff {D : Digraph V} {v : V} {f : ℕ → V} :
    IsInfiniteWalkFrom D v f ↔ f 0 = v ∧ ∀ i : ℕ, D.Adj (f i) (f (i + 1)) :=
  .rfl

/-- Raja's anti-diagonal set $\mathcal{D}_\infty$ of vertices from which no infinite directed walk
originates. -/
def antiDiagInf (D : Digraph V) : Set V :=
  {v : V | ¬ ∃ f : ℕ → V, IsInfiniteWalkFrom D v f}

/-- Definitional unfolding of `antiDiagInf`. -/
lemma antiDiagInf_def (D : Digraph V) :
    antiDiagInf D = {v : V | ¬ ∃ f : ℕ → V, IsInfiniteWalkFrom D v f} := by
  rw [antiDiagInf]

/-- Membership characterization for `antiDiagInf`. -/
@[simp, grind =]
theorem mem_antiDiagInf_iff {D : Digraph V} {v : V} :
    v ∈ antiDiagInf D ↔ ¬ ∃ f : ℕ → V, IsInfiniteWalkFrom D v f :=
  .rfl

/-- Salehi's generalized anti-diagonal set $\mathcal{D}_S$ associated with `S : Set ℕ`: the set of
vertices having no closed walk of length `n + 1` for any positive `n ∈ S`, and unlooped whenever
`0 ∈ S`. -/
def antiDiagSet (D : Digraph V) (S : Set ℕ) : Set V :=
  {v : V | (∀ n ∈ S, 0 < n → v ∉ D.walkOutSet (n + 1) v) ∧ (0 ∈ S → ¬ D.Adj v v)}

/-- Definitional unfolding of `antiDiagSet`. -/
lemma antiDiagSet_def (D : Digraph V) (S : Set ℕ) :
    antiDiagSet D S =
      {v : V | (∀ n ∈ S, 0 < n → v ∉ D.walkOutSet (n + 1) v) ∧ (0 ∈ S → ¬ D.Adj v v)} := by
  rw [antiDiagSet]

/-- Membership characterization for `antiDiagSet`. -/
@[simp, grind =]
theorem mem_antiDiagSet_iff {D : Digraph V} {S : Set ℕ} {v : V} :
    v ∈ antiDiagSet D S ↔
      (∀ n ∈ S, 0 < n → v ∉ D.walkOutSet (n + 1) v) ∧ (0 ∈ S → ¬ D.Adj v v) :=
  .rfl

/-- The directed membership graph associated with a map `f : V → Set V`, where `v` points to `w`
iff `w ∈ f v`. -/
def memDigraph (f : V → Set V) : Digraph V where
  Adj v w := w ∈ f v

/-- Definitional unfolding of `memDigraph`. -/
lemma memDigraph_def (f : V → Set V) : memDigraph f = ⟨fun v w ↦ w ∈ f v⟩ := by
  rw [memDigraph]

/-- Adjacency in `memDigraph f` is membership in `f`. -/
@[simp, grind =]
theorem memDigraph_adj (f : V → Set V) (v w : V) : (memDigraph f).Adj v w ↔ w ∈ f v :=
  .rfl

/-- The outgoing neighborhood of `v` in `memDigraph f` is `f v`. -/
@[simp]
theorem outNeighborSet_memDigraph (f : V → Set V) (v : V) :
    (memDigraph f).outNeighborSet v = f v := by
  ext w
  simp

/-- Cantor's anti-diagonal set of `memDigraph f` is `{v : V | v ∉ f v}`. -/
theorem antiDiag_memDigraph (f : V → Set V) : antiDiag (memDigraph f) = {v : V | v ∉ f v} := by
  ext v
  simp

end InfiniteAndSetAntiDiag

end Papers.arxiv_2602_13663
