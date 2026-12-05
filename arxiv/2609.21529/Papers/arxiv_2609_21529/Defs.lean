module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cunxiang Duan, Tingting Han, Lin-Peng
   Zhang, "Spectral Extremal Graphs without a $K_k$-Factor", arXiv:2609.21529,
   https://arxiv.org/abs/2609.21529. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HajnalSzemeredi
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Core Definitions for Spectral Extremal Graphs without a $K_k$-Factor

Foundational definitions and basic structural API for the formalization of
*Spectral Extremal Graphs without a $K_k$-Factor* (`arXiv:2609.21529`):

1. **`HasCliqueFactor`**: existence of a partition of the vertex set into pairwise disjoint
   $k$-cliques, together with isomorphism invariance, subgraph monotonicity, vertex-membership
   and minimum-degree obstructions, and equivalence with `Gᶜ.EquitablyColorable m` when
   `|V| = k * m`.
2. **`extremalGraph`**: the spectral extremal candidate
   $H_{n,k} = K_{k-2} \vee (K_{n-k+1} \cup K_1)$ built via `SimpleGraph.join` and
   `SimpleGraph.sum`, with vertex cardinality, connectedness for $k \ge 3$, and absence of a
   $K_k$-factor.
3. **`completeSplitGraph`**: the complete split comparison graph $K_a \vee \overline{K_b}$, with
   connectedness and embedding of any graph on `V` having a $b$-independent set.

## Main declarations

- `Papers.arxiv_2609_21529.HasCliqueFactor`
- `Papers.arxiv_2609_21529.extremalGraph`
- `Papers.arxiv_2609_21529.completeSplitGraph`

## Source correspondence

Corresponds to `main-15.tex` (`arXiv:2609.21529`):
- Section 1 (`main-15.tex:37-48, 60-64, 129-138`): `HasCliqueFactor`, `extremalGraph`,
  `not_hasCliqueFactor_extremalGraph`.
- Section 3 (`main-15.tex:616-620`): `completeSplitGraph`,
  `exists_le_iso_completeSplitGraph_of_isNIndepSet`.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2609_21529

/-! ### 1. $K_k$-Factors in Simple Graphs -/

section CliqueFactor

variable {V W : Type*} {G H : SimpleGraph V}

/-- A simple graph `G` has a **$K_k$-factor** if its vertex set can be partitioned into
pairwise vertex-disjoint $k$-cliques (`G.IsNClique k`). -/
@[expose] def HasCliqueFactor (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (P : Fin m → Finset V),
    (Set.univ : Set (Fin m)).PairwiseDisjoint (fun i ↦ (P i : Set V)) ∧
      (⋃ i : Fin m, (P i : Set V)) = Set.univ ∧
      ∀ i : Fin m, G.IsNClique k (P i)

/-- Definitional unfolding of `HasCliqueFactor`. -/
theorem hasCliqueFactor_def (G : SimpleGraph V) (k : ℕ) :
    HasCliqueFactor G k =
      ∃ (m : ℕ) (P : Fin m → Finset V),
        (Set.univ : Set (Fin m)).PairwiseDisjoint (fun i ↦ (P i : Set V)) ∧
          (⋃ i : Fin m, (P i : Set V)) = Set.univ ∧
          ∀ i : Fin m, G.IsNClique k (P i) :=
  rfl

/-- Logical characterization of `HasCliqueFactor`. -/
@[simp, grind =]
theorem hasCliqueFactor_iff {G : SimpleGraph V} {k : ℕ} :
    HasCliqueFactor G k ↔
      ∃ (m : ℕ) (P : Fin m → Finset V),
        (Set.univ : Set (Fin m)).PairwiseDisjoint (fun i ↦ (P i : Set V)) ∧
          (⋃ i : Fin m, (P i : Set V)) = Set.univ ∧
          ∀ i : Fin m, G.IsNClique k (P i) :=
  Iff.rfl

/-- Subgraph monotonicity of `HasCliqueFactor`: adding edges preserves the existence of a
$K_k$-factor. -/
theorem HasCliqueFactor.mono {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {k : ℕ}
    (h : HasCliqueFactor G₁ k) : HasCliqueFactor G₂ k := by
  obtain ⟨m, P, hdisj, hunion, hcliq⟩ := h
  exact ⟨m, P, hdisj, hunion, fun i ↦ ⟨(hcliq i).1.mono hle, (hcliq i).2⟩⟩

private lemma hasCliqueFactor_of_iso {A B : Type*} {GA : SimpleGraph A} {GB : SimpleGraph B}
    (f : GA ≃g GB) {k : ℕ} (h : HasCliqueFactor GA k) : HasCliqueFactor GB k := by
  obtain ⟨m, P, hdisj, hunion, hcliq⟩ := h
  refine ⟨m, fun i ↦ (P i).map f.toEquiv.toEmbedding, ?_, ?_, ?_⟩
  · intro i _ j _ hij
    simp only [Finset.coe_map, Equiv.coe_toEmbedding]
    exact (Set.disjoint_image_iff f.injective).mpr (hdisj (Set.mem_univ i) (Set.mem_univ j) hij)
  · ext b
    simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding,
      Set.mem_univ, iff_true]
    have hmem : f.symm b ∈ (⋃ i : Fin m, (P i : Set A)) := by rw [hunion]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
    exact ⟨i, f.symm b, hi, f.apply_symm_apply b⟩
  · intro i
    refine ⟨?_, ?_⟩
    · intro x hx y hy hne
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_map.mp hy
      exact f.map_adj_iff.mpr ((hcliq i).1 ha₁ ha₂ (fun h ↦ hne (congrArg f h)))
    · rw [Finset.card_map, (hcliq i).2]

/-- Existence of a $K_k$-factor is preserved under graph isomorphism. -/
theorem Iso.hasCliqueFactor_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) :
    HasCliqueFactor G k ↔ HasCliqueFactor H k :=
  ⟨hasCliqueFactor_of_iso e, hasCliqueFactor_of_iso e.symm⟩

/-- In a graph admitting a $K_k$-factor, every vertex belongs to some $k$-clique. -/
theorem HasCliqueFactor.exists_isNClique_mem {G : SimpleGraph V} {k : ℕ}
    (h : HasCliqueFactor G k) (v : V) :
    ∃ s : Finset V, G.IsNClique k s ∧ v ∈ s := by
  obtain ⟨m, P, -, hunion, hcliq⟩ := h
  have hv : v ∈ ⋃ i : Fin m, (P i : Set V) := by rw [hunion]; trivial
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
  exact ⟨P i, hcliq i, hi⟩

/-- If some vertex belongs to no $k$-clique of `G`, then `G` contains no $K_k$-factor. -/
theorem not_hasCliqueFactor_of_exists_forall_not_isNClique {G : SimpleGraph V} {k : ℕ}
    (hv : ∃ v : V, ∀ s : Finset V, G.IsNClique k s → v ∉ s) :
    ¬ HasCliqueFactor G k := by
  obtain ⟨v, hno⟩ := hv
  intro hfac
  obtain ⟨s, hs, hvs⟩ := hfac.exists_isNClique_mem v
  exact hno s hs hvs

/-- A vertex `v` of degree strictly less than `k - 1` cannot lie in any $k$-clique. -/
theorem not_mem_isNClique_of_degree_lt [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {v : V} (hdeg : G.degree v < k - 1) {s : Finset V} (hs : G.IsNClique k s) :
    v ∉ s := by
  classical
  intro hvs
  have hsub : s.erase v ⊆ G.neighborFinset v := fun w hw ↦ by
    rw [Finset.mem_erase] at hw
    rw [mem_neighborFinset]
    exact hs.1 hvs hw.2 hw.1.symm
  have hcard : k - 1 ≤ G.degree v := by
    rw [← card_neighborFinset_eq_degree]
    calc k - 1 = s.card - 1 := by rw [hs.2]
      _ = (s.erase v).card := (Finset.card_erase_of_mem hvs).symm
      _ ≤ (G.neighborFinset v).card := Finset.card_le_card hsub
  omega

/-- If some vertex of `G` has degree strictly less than `k - 1`, then `G` contains no
$K_k$-factor. -/
theorem not_hasCliqueFactor_of_degree_lt [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {v : V} (hdeg : G.degree v < k - 1) :
    ¬ HasCliqueFactor G k :=
  not_hasCliqueFactor_of_exists_forall_not_isNClique
    ⟨v, fun _ hs ↦ not_mem_isNClique_of_degree_lt hdeg hs⟩

/-- When `1 ≤ k` and `|V| = k * m`, a finite graph `G` has a $K_k$-factor if and only if
its complement `Gᶜ` is equitably `m`-colorable. -/
theorem hasCliqueFactor_iff_equitablyColorable_compl [Fintype V] {G : SimpleGraph V}
    {k m : ℕ} (hk : 1 ≤ k) (hcard : Fintype.card V = k * m) :
    HasCliqueFactor G k ↔ Gᶜ.EquitablyColorable m := by
  classical
  constructor
  · rintro ⟨m', P, hdisj, hunion, hcliq⟩
    have hm_eq : m' = m := by
      have hcard_disj : Fintype.card V = ∑ i : Fin m', (P i).card := by
        rw [← Finset.card_univ]
        have huniv_eq : (Finset.univ : Finset V) = Finset.univ.biUnion P := by
          ext v
          simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]
          have hv : v ∈ ⋃ i : Fin m', (P i : Set V) := by rw [hunion]; trivial
          exact Set.mem_iUnion.mp hv
        rw [huniv_eq, Finset.card_biUnion]
        intro i _ j _ hij
        change Disjoint (P i) (P j)
        rw [← Finset.disjoint_coe]
        exact hdisj (Set.mem_univ i) (Set.mem_univ j) hij
      have hsum : ∑ i : Fin m', (P i).card = m' * k := by
        simp only [Finset.sum_congr rfl (fun i _ ↦ (hcliq i).2), Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hmul : k * m' = k * m := by
        rw [← hcard, hcard_disj, hsum, mul_comm]
      exact Nat.mul_left_cancel hk hmul
    subst hm_eq
    have hex_col : ∀ v : V, ∃! i : Fin m', v ∈ P i := fun v ↦ by
      have hv : v ∈ ⋃ i : Fin m', (P i : Set V) := by rw [hunion]; trivial
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
      refine ⟨i, hi, fun j hj ↦ ?_⟩
      by_contra hji
      exact Set.disjoint_left.mp (hdisj (Set.mem_univ j) (Set.mem_univ i) hji) hj hi
    let f : V → Fin m' := fun v ↦ (hex_col v).choose
    have hf_mem : ∀ v : V, v ∈ P (f v) := fun v ↦ (hex_col v).choose_spec.1
    have hf_iff : ∀ (i : Fin m') (v : V), f v = i ↔ v ∈ P i := fun i v ↦
      ⟨fun h ↦ h ▸ hf_mem v, fun hv ↦ ((hex_col v).choose_spec.2 i hv).symm⟩
    let c : Gᶜ.Coloring (Fin m') :=
      Coloring.mk f fun {u v} hadj hcol ↦ by
        rw [compl_adj] at hadj
        have hu : u ∈ P (f u) := hf_mem u
        have hv : v ∈ P (f u) := (hf_iff (f u) v).mp hcol.symm
        exact hadj.2 ((hcliq (f u)).1 hu hv hadj.1)
    rw [equitablyColorable_iff_isEquitableColoring]
    refine ⟨c, (c.isEquitableColoring_fin_iff_forall_card_fiber_eq
      (by rwa [mul_comm])).mpr fun i ↦ ?_⟩
    have hfib : c.fiber i = P i := by
      ext v
      rw [Coloring.mem_fiber]
      exact hf_iff i v
    rw [hfib, (hcliq i).2]
  · intro h
    rw [equitablyColorable_iff_isEquitableColoring] at h
    obtain ⟨c, hc⟩ := h
    have hfib : ∀ i : Fin m, (c.fiber i).card = k :=
      (c.isEquitableColoring_fin_iff_forall_card_fiber_eq (by rwa [mul_comm])).mp hc
    refine ⟨m, c.fiber, fun i _ j _ hij ↦ ?_, ?_, fun i ↦ ⟨?_, hfib i⟩⟩
    · change Disjoint (c.fiber i : Set V) (c.fiber j : Set V)
      rw [Finset.disjoint_coe]
      exact c.disjoint_fiber hij
    · ext v
      simp only [Set.mem_iUnion, Finset.mem_coe, Coloring.mem_fiber, Set.mem_univ, iff_true]
      exact ⟨c v, rfl⟩
    · have hind : Gᶜ.IsIndepSet (c.fiber i : Set V) := c.isIndepSet_fiber i
      rwa [isIndepSet_compl] at hind

end CliqueFactor

/-! ### 2. The Extremal Candidate $H_{n,k}$ and Complete Split Graphs -/

section ExtremalGraph

/-- The spectral extremal candidate graph $H_{n,k} = K_{k-2} \vee (K_{n-k+1} \cup K_1)$,
modeled on `Fin (k - 2) ⊕ (Fin (n - k + 1) ⊕ Fin 1)`. -/
@[expose] def extremalGraph (n k : ℕ) :
    SimpleGraph (Fin (k - 2) ⊕ (Fin (n - k + 1) ⊕ Fin 1)) :=
  (⊤ : SimpleGraph (Fin (k - 2))).join
    ((⊤ : SimpleGraph (Fin (n - k + 1))) ⊕g (⊤ : SimpleGraph (Fin 1)))

/-- Definitional unfolding of `extremalGraph`. -/
theorem extremalGraph_def (n k : ℕ) :
    extremalGraph n k =
      (⊤ : SimpleGraph (Fin (k - 2))).join
        ((⊤ : SimpleGraph (Fin (n - k + 1))) ⊕g (⊤ : SimpleGraph (Fin 1))) :=
  rfl

/-- Characterization of adjacency in `extremalGraph n k`. -/
@[simp, grind =]
theorem extremalGraph_adj {n k : ℕ}
    (u v : Fin (k - 2) ⊕ (Fin (n - k + 1) ⊕ Fin 1)) :
    (extremalGraph n k).Adj u v ↔
      match u, v with
      | .inl a, .inl b => a ≠ b
      | .inl _, .inr _ => True
      | .inr _, .inl _ => True
      | .inr (.inl a), .inr (.inl b) => a ≠ b
      | .inr (.inr a), .inr (.inr b) => a ≠ b
      | .inr (.inl _), .inr (.inr _) => False
      | .inr (.inr _), .inr (.inl _) => False := by
  rcases u with a | (a | a) <;> rcases v with b | (b | b) <;>
    simp [extremalGraph_def]

/-- Decidability of adjacency in `extremalGraph n k`. -/
instance instDecidableRelExtremalGraphAdj (n k : ℕ) :
    DecidableRel (extremalGraph n k).Adj := fun u v ↦ by
  rcases u with a | (a | a) <;> rcases v with b | (b | b) <;>
    exact decidable_of_iff' _ (extremalGraph_adj _ _)

/-- The vertex count of `extremalGraph n k` equals `n` whenever `2 ≤ k` and `k ≤ n`. -/
theorem card_extremalGraph_verts {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    Fintype.card (Fin (k - 2) ⊕ (Fin (n - k + 1) ⊕ Fin 1)) = n := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- For `k ≥ 3`, `extremalGraph n k` is connected. -/
theorem connected_extremalGraph {n k : ℕ} (hk : 3 ≤ k) :
    (extremalGraph n k).Connected := by
  have hne : Nonempty (Fin (k - 2)) := ⟨⟨0, by omega⟩⟩
  let h0 : Fin (k - 2) := ⟨0, by omega⟩
  refine Connected.mk (fun u v ↦ ?_)
  by_cases huv : u = v
  · subst huv; exact ⟨Walk.nil⟩
  rcases u with a | a <;> rcases v with b | b
  · exact ⟨Walk.cons ((extremalGraph_adj (.inl a) (.inl b)).mpr fun h ↦
      huv (congrArg Sum.inl h)) Walk.nil⟩
  · exact ⟨Walk.cons ((extremalGraph_adj (.inl a) (.inr b)).mpr trivial) Walk.nil⟩
  · exact ⟨Walk.cons ((extremalGraph_adj (.inr a) (.inl b)).mpr trivial) Walk.nil⟩
  · exact ⟨Walk.cons ((extremalGraph_adj (.inr a) (.inl h0)).mpr trivial)
      (Walk.cons ((extremalGraph_adj (.inl h0) (.inr b)).mpr trivial) Walk.nil)⟩

/-- The isolated vertex of the $K_1$ part in `extremalGraph n k` has degree `k - 2`. -/
theorem degree_extremalGraph_inr_inr (n k : ℕ) :
    (extremalGraph n k).degree (.inr (.inr 0)) = k - 2 := by
  rw [← card_neighborFinset_eq_degree]
  have hset : (extremalGraph n k).neighborFinset (.inr (.inr 0)) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x
    rcases x with a | (a | a)
    · simp
    · simp
    · rw [mem_neighborFinset, extremalGraph_adj]
      simp [Fin.eq_zero a]
  rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- For `k ≥ 3`, `extremalGraph n k` contains no $K_k$-factor (the $K_1$-vertex has degree
`k - 2 < k - 1` and lies in no $k$-clique). -/
theorem not_hasCliqueFactor_extremalGraph {n k : ℕ} (hk : 3 ≤ k) :
    ¬ HasCliqueFactor (extremalGraph n k) k := by
  refine not_hasCliqueFactor_of_degree_lt (v := .inr (.inr 0)) ?_
  rw [degree_extremalGraph_inr_inr]
  omega

/-- The complete split graph $K_a \vee \overline{K_b}$ on `Fin a ⊕ Fin b`. -/
@[expose] def completeSplitGraph (a b : ℕ) : SimpleGraph (Fin a ⊕ Fin b) :=
  (⊤ : SimpleGraph (Fin a)).join (⊥ : SimpleGraph (Fin b))

/-- Definitional unfolding of `completeSplitGraph`. -/
theorem completeSplitGraph_def (a b : ℕ) :
    completeSplitGraph a b = (⊤ : SimpleGraph (Fin a)).join (⊥ : SimpleGraph (Fin b)) :=
  rfl

/-- Characterization of adjacency in `completeSplitGraph a b`. -/
@[simp, grind =]
theorem completeSplitGraph_adj {a b : ℕ} (u v : Fin a ⊕ Fin b) :
    (completeSplitGraph a b).Adj u v ↔
      match u, v with
      | .inl x, .inl y => x ≠ y
      | .inl _, .inr _ => True
      | .inr _, .inl _ => True
      | .inr _, .inr _ => False := by
  cases u <;> cases v <;> simp [completeSplitGraph_def]

/-- Decidability of adjacency in `completeSplitGraph a b`. -/
instance instDecidableRelCompleteSplitGraphAdj (a b : ℕ) :
    DecidableRel (completeSplitGraph a b).Adj := fun u v ↦ by
  rcases u with x | x <;> rcases v with y | y <;>
    exact decidable_of_iff' _ (completeSplitGraph_adj _ _)

/-- For `a ≥ 1`, `completeSplitGraph a b` is connected. -/
theorem connected_completeSplitGraph {a b : ℕ} (ha : 1 ≤ a) :
    (completeSplitGraph a b).Connected := by
  have : Nonempty (Fin a ⊕ Fin b) := ⟨.inl ⟨0, ha⟩⟩
  let h0 : Fin a := ⟨0, ha⟩
  refine Connected.mk (fun u v ↦ ?_)
  by_cases huv : u = v
  · subst huv; exact ⟨Walk.nil⟩
  rcases u with x | x <;> rcases v with y | y
  · exact ⟨Walk.cons ((completeSplitGraph_adj (.inl x) (.inl y)).mpr fun h ↦
      huv (congrArg Sum.inl h)) Walk.nil⟩
  · exact ⟨Walk.cons ((completeSplitGraph_adj (.inl x) (.inr y)).mpr trivial) Walk.nil⟩
  · exact ⟨Walk.cons ((completeSplitGraph_adj (.inr x) (.inl y)).mpr trivial) Walk.nil⟩
  · exact ⟨Walk.cons ((completeSplitGraph_adj (.inr x) (.inl h0)).mpr trivial)
      (Walk.cons ((completeSplitGraph_adj (.inl h0) (.inr y)).mpr trivial) Walk.nil)⟩

/-- Any graph `G` on `V` containing an independent set of size `b` is a subgraph of a graph
isomorphic to `completeSplitGraph (|V| - b) b`. -/
theorem exists_le_iso_completeSplitGraph_of_isNIndepSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} {b : ℕ} {I : Finset V} (hI : G.IsNIndepSet b I) :
    ∃ H : SimpleGraph V, G ≤ H ∧ Nonempty (H ≃g completeSplitGraph (Fintype.card V - b) b) := by
  classical
  have hI_card : I.card = b := hI.card_eq
  have hIc_card : (Finset.univ \ I).card = Fintype.card V - b := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, hI_card]
  let A : Finset V := Finset.univ \ I
  let eA : ↥A ≃ Fin (Fintype.card V - b) := Fintype.equivFinOfCardEq (show Fintype.card A =
    Fintype.card V - b by rw [Fintype.card_coe]; exact hIc_card)
  let eB : ↥I ≃ Fin b := Fintype.equivFinOfCardEq (show Fintype.card I = b by
    rw [Fintype.card_coe]; exact hI_card)
  let eSplit : V ≃ ↥A ⊕ ↥I :=
    { toFun := fun v ↦ if hv : v ∈ I then .inr ⟨v, hv⟩ else
        .inl ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun v ↦ by by_cases hv : v ∈ I <;> simp [hv]
      right_inv := by
        rintro (⟨v, hv⟩ | ⟨v, hv⟩)
        · have hv' : v ∉ I := (Finset.mem_sdiff.mp hv).2
          simp [hv']
        · simp [hv] }
  let e : V ≃ Fin (Fintype.card V - b) ⊕ Fin b := eSplit.trans (Equiv.sumCongr eA eB)
  let H : SimpleGraph V := (completeSplitGraph (Fintype.card V - b) b).comap e
  refine ⟨H, fun u v huv ↦ ?_, ⟨⟨e, fun {u v} ↦ Iff.rfl⟩⟩⟩
  change (completeSplitGraph (Fintype.card V - b) b).Adj (e u) (e v)
  rw [completeSplitGraph_adj]
  have hne : e u ≠ e v := fun heq ↦ huv.ne (e.injective heq)
  by_cases hu : u ∈ I <;> by_cases hv : v ∈ I
  · exact absurd huv (hI.isIndepSet hu hv huv.ne)
  · simp [e, eSplit, hu, hv]
  · simp [e, eSplit, hu, hv]
  · simp only [e, Equiv.trans_apply, eSplit, Equiv.coe_fn_mk, hu, ↓reduceDIte,
      Equiv.sumCongr_apply, Sum.map_inl, hv]
    intro heq
    exact hne (by simp [e, eSplit, hu, hv, heq])

end ExtremalGraph

/-! ### 3. Non-Vacuity Witness and Small-Order Open Problem -/

section WitnessAndProblem

/-- Concrete non-vacuity witness on `extremalGraph 15 3` (`k = 3`, `m = 5`, `n = 15`): it has
`15` vertices, is connected, and has no `K₃`-factor. -/
theorem extremalGraph_15_3_witness :
    Fintype.card (Fin (3 - 2) ⊕ (Fin (15 - 3 + 1) ⊕ Fin 1)) = 15 ∧
      (extremalGraph 15 3).Connected ∧ ¬ HasCliqueFactor (extremalGraph 15 3) 3 :=
  ⟨card_extremalGraph_verts (by omega) (by omega), connected_extremalGraph (by omega),
    not_hasCliqueFactor_extremalGraph (by omega)⟩

end WitnessAndProblem

end Papers.arxiv_2609_21529
