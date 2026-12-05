module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Mendes Araújo, Faustino Maciala, Pedro
   Patrício, "Drazin Inverses and Walk Structure of Oriented Dutch Windmill Graphs",
   arXiv:2603.15543v1, https://arxiv.org/abs/2603.15543v1, DOI:
   https://doi.org/10.1515/ms-2025-1060. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15543.Basic

/-!
# Oriented Dutch Windmill Digraphs: Degrees, Petal Cycles, and Isomorphic Realizations

This module establishes the graph-theoretic properties, vertex degrees, arc counts, petal cycles
$C^k$, petal vertex sets $V^k$, and isomorphism-invariant realizations of the oriented Dutch
windmill digraph `Papers.arxiv_2603_15543.orientedDutchWindmill m n`, formalizing Section 2
(`lines 321--387`) of C. Mendes Araújo, Faustino Maciala, and Pedro Patrício, *Drazin inverses and
walk structure of oriented Dutch windmill graphs*, `arXiv:2603.15543v1`
(`Oriented_Duch_Windmill.tex`).

## Main declarations

- **Graph properties, degrees & arc count**:
  `Papers.arxiv_2603_15543.isLoopless_orientedDutchWindmill`,
  `Papers.arxiv_2603_15543.isOriented_orientedDutchWindmill`,
  `Papers.arxiv_2603_15543.not_isOriented_orientedDutchWindmill_two`,
  `Papers.arxiv_2603_15543.isOriented_orientedDutchWindmill_four_three`,
  `Papers.arxiv_2603_15543.outDegree_windmillCenter`,
  `Papers.arxiv_2603_15543.inDegree_windmillCenter`,
  `Papers.arxiv_2603_15543.outDegree_windmillPetalVertex`,
  `Papers.arxiv_2603_15543.inDegree_windmillPetalVertex`,
  `Papers.arxiv_2603_15543.arcCount_orientedDutchWindmill`.
- **Petal cycles & vertex sets**:
  `Papers.arxiv_2603_15543.windmillCycleVertices`,
  `Papers.arxiv_2603_15543.windmillCycleVertices_inter_eq`,
  `Papers.arxiv_2603_15543.windmillCyclePrefix`,
  `Papers.arxiv_2603_15543.length_windmillCyclePrefix`,
  `Papers.arxiv_2603_15543.mem_vertices_windmillCyclePrefix_iff`,
  `Papers.arxiv_2603_15543.isPath_windmillCyclePrefix`,
  `Papers.arxiv_2603_15543.windmillCycle`,
  `Papers.arxiv_2603_15543.length_windmillCycle`,
  `Papers.arxiv_2603_15543.isCycle_windmillCycle`,
  `Papers.arxiv_2603_15543.mem_vertices_windmillCycle_iff`,
  `Papers.arxiv_2603_15543.windmillCycle_injective`.
- **Isomorphic realizations**:
  `Papers.arxiv_2603_15543.IsOrientedDutchWindmill`,
  `Papers.arxiv_2603_15543.IsOrientedDutchWindmill.isOriented`,
  `Papers.arxiv_2603_15543.IsOrientedDutchWindmill.isLoopless`,
  `Papers.arxiv_2603_15543.IsOrientedDutchWindmill.card_eq`,
  `Papers.arxiv_2603_15543.IsOrientedDutchWindmill.nonempty`.

## Source correspondence

- `Oriented_Duch_Windmill.tex` (`arXiv:2603.15543v1`):
  - Section 2 (`lines 321--357`): concrete $D_3^4$ instance
    (`Papers.arxiv_2603_15543.isOriented_orientedDutchWindmill_four_three`).
  - Section 2 (`lines 361--363`): invariance under vertex relabeling / graph isomorphism
    (`Papers.arxiv_2603_15543.IsOrientedDutchWindmill`,
    `Papers.arxiv_2603_15543.IsOrientedDutchWindmill.isOriented`,
    `Papers.arxiv_2603_15543.IsOrientedDutchWindmill.card_eq`).
  - Section 2 (`lines 366--380`): looplessness, asymmetry for $n \ge 3$, vertex degrees, and
    arc count (`Papers.arxiv_2603_15543.isLoopless_orientedDutchWindmill`,
    `Papers.arxiv_2603_15543.isOriented_orientedDutchWindmill`,
    `Papers.arxiv_2603_15543.outDegree_windmillCenter`,
    `Papers.arxiv_2603_15543.inDegree_windmillCenter`,
    `Papers.arxiv_2603_15543.outDegree_windmillPetalVertex`,
    `Papers.arxiv_2603_15543.inDegree_windmillPetalVertex`,
    `Papers.arxiv_2603_15543.arcCount_orientedDutchWindmill`).
  - Section 2 (`lines 384--387`): directed cycles $C^k$ and vertex sets $V^k$
    (`Papers.arxiv_2603_15543.windmillCycleVertices`,
    `Papers.arxiv_2603_15543.windmillCycleVertices_inter_eq`,
    `Papers.arxiv_2603_15543.windmillCyclePrefix`,
    `Papers.arxiv_2603_15543.windmillCycle`,
    `Papers.arxiv_2603_15543.isCycle_windmillCycle`,
    `Papers.arxiv_2603_15543.windmillCycle_injective`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_15543

open Digraph Finset Function

/-! ### Graph Properties and Vertex Degrees -/

section GraphProperties

/-- The oriented Dutch windmill digraph `Papers.arxiv_2603_15543.orientedDutchWindmill m n` is
loopless for all `m, n : ℕ`. -/
theorem isLoopless_orientedDutchWindmill (m n : ℕ) : (orientedDutchWindmill m n).IsLoopless := by
  rw [isLoopless_iff]; intro v
  rcases eq_windmillCenter_or_exists_windmillPetalVertex m n v with rfl | ⟨k, j, rfl⟩
  · exact orientedDutchWindmill_adj_center_center m n
  · simp

/-- For `n ≥ 3`, `Papers.arxiv_2603_15543.orientedDutchWindmill m n` is an oriented (asymmetric)
digraph. -/
theorem isOriented_orientedDutchWindmill (m : ℕ) {n : ℕ} (hn : 3 ≤ n) :
    (orientedDutchWindmill m n).IsOriented := by
  rw [isOriented_iff]; intro u v huv hvu
  rcases eq_windmillCenter_or_exists_windmillPetalVertex m n u with rfl | ⟨k₁, j₁, rfl⟩
  · obtain ⟨_, k, rfl⟩ := orientedDutchWindmill_adj_center_left_iff.mp huv
    obtain ⟨_, k', hk'⟩ := orientedDutchWindmill_adj_center_right_iff.mp hvu
    exact petalStart_ne_petalEnd hn k k' hk'
  · rcases eq_windmillCenter_or_exists_windmillPetalVertex m n v with rfl | ⟨k₂, j₂, rfl⟩
    · obtain ⟨_, k, hk⟩ := orientedDutchWindmill_adj_center_right_iff.mp huv
      obtain ⟨_, k', hk'⟩ := orientedDutchWindmill_adj_center_left_iff.mp hvu
      exact petalStart_ne_petalEnd hn k' k (hk'.symm.trans hk)
    · rw [orientedDutchWindmill_adj_petalVertex_iff] at huv hvu; omega

/-- Sharpness of `3 ≤ n`: when `n = 2` and `1 ≤ m`, `orientedDutchWindmill m 2` has bidirected
2-cycles and is therefore not oriented. -/
theorem not_isOriented_orientedDutchWindmill_two {m : ℕ} (hm : 1 ≤ m) :
    ¬ (orientedDutchWindmill m 2).IsOriented := by
  intro hor; let k : Fin m := ⟨0, hm⟩
  have h1 := orientedDutchWindmill_adj_center_petalStart m 2 (by omega) k
  have h2 : (orientedDutchWindmill m 2).Adj (petalStart m 2 (by omega) k) (windmillCenter m 2) := by
    rw [petalStart_eq_petalEnd_iff.mpr ⟨rfl, rfl⟩]
    exact orientedDutchWindmill_adj_petalEnd_center m 2 (by omega) k
  exact hor.not_adj_symm h1 h2

/-- Concrete witness for the $4$-petal $3$-cycle windmill $D_3^4$:
`Papers.arxiv_2603_15543.orientedDutchWindmill 4 3` is oriented. -/
theorem isOriented_orientedDutchWindmill_four_three : (orientedDutchWindmill 4 3).IsOriented :=
  isOriented_orientedDutchWindmill 4 (le_refl 3)

private lemma outDegree_eq_one_of_existsUnique {V : Type*} [Fintype V] (D : Digraph V)
    {u : V} (h : ∃! v, D.Adj u v) : D.outDegree u = 1 := by
  classical
  obtain ⟨v₀, hv₀, huniq⟩ := h
  rw [D.outDegree_eq_card_filter, Finset.card_eq_one]
  refine ⟨v₀, Finset.ext fun v ↦ ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨huniq v, fun hveq ↦ hveq ▸ hv₀⟩

private lemma inDegree_eq_one_of_existsUnique {V : Type*} [Fintype V] (D : Digraph V)
    {v : V} (h : ∃! u, D.Adj u v) : D.inDegree v = 1 := by
  classical
  obtain ⟨u₀, hu₀, huniq⟩ := h
  rw [D.inDegree_eq_card_filter, Finset.card_eq_one]
  refine ⟨u₀, Finset.ext fun u ↦ ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨huniq u, fun hueq ↦ hueq ▸ hu₀⟩

/-- For `2 ≤ n`, the central vertex `Papers.arxiv_2603_15543.windmillCenter m n` has out-degree
`m`. -/
theorem outDegree_windmillCenter (m n : ℕ) (hn : 2 ≤ n) :
    (orientedDutchWindmill m n).outDegree (windmillCenter m n) = m := by
  rw [(orientedDutchWindmill m n).outDegree_eq_card_filter (windmillCenter m n)]
  have hset : Finset.univ.filter (fun v ↦ (orientedDutchWindmill m n).Adj (windmillCenter m n) v) =
      Finset.univ.image (petalStart m n hn) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hv ↦ let ⟨_, k, hk⟩ := orientedDutchWindmill_adj_center_left_iff.mp hv; ⟨k, hk.symm⟩,
      fun ⟨k, hk⟩ ↦ hk ▸ orientedDutchWindmill_adj_center_petalStart m n hn k⟩
  rw [hset, Finset.card_image_of_injective _ (petalStart_injective m n hn), Finset.card_fin]

/-- For `2 ≤ n`, the central vertex `Papers.arxiv_2603_15543.windmillCenter m n` has in-degree
`m`. -/
theorem inDegree_windmillCenter (m n : ℕ) (hn : 2 ≤ n) :
    (orientedDutchWindmill m n).inDegree (windmillCenter m n) = m := by
  rw [(orientedDutchWindmill m n).inDegree_eq_card_filter (windmillCenter m n)]
  have hset : Finset.univ.filter (fun u ↦ (orientedDutchWindmill m n).Adj u (windmillCenter m n)) =
      Finset.univ.image (petalEnd m n hn) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hu ↦
        let ⟨_, k, hk⟩ := orientedDutchWindmill_adj_center_right_iff.mp hu; ⟨k, hk.symm⟩,
      fun ⟨k, hk⟩ ↦ hk ▸ orientedDutchWindmill_adj_petalEnd_center m n hn k⟩
  rw [hset, Finset.card_image_of_injective _ (petalEnd_injective m n hn), Finset.card_fin]

/-- Every non-center petal vertex has out-degree `1`. -/
theorem outDegree_windmillPetalVertex (m n : ℕ) (k : Fin m) (j : Fin (n - 1)) :
    (orientedDutchWindmill m n).outDegree (windmillPetalVertex m n k j) = 1 :=
  outDegree_eq_one_of_existsUnique (orientedDutchWindmill m n)
    (existsUnique_adj_of_ne_center (windmillPetalVertex_ne_center m n k j))

/-- Every non-center petal vertex has in-degree `1`. -/
theorem inDegree_windmillPetalVertex (m n : ℕ) (k : Fin m) (j : Fin (n - 1)) :
    (orientedDutchWindmill m n).inDegree (windmillPetalVertex m n k j) = 1 :=
  inDegree_eq_one_of_existsUnique (orientedDutchWindmill m n)
    (existsUnique_adj_to_ne_center (windmillPetalVertex_ne_center m n k j))

/-- For `2 ≤ n`, `Papers.arxiv_2603_15543.orientedDutchWindmill m n` has `m * n` directed arcs. -/
theorem arcCount_orientedDutchWindmill (m n : ℕ) (hn : 2 ≤ n) :
    (orientedDutchWindmill m n).arcCount = m * n := by
  rw [← sum_outDegree_eq_arcCount, sum_windmillVertices, outDegree_windmillCenter m n hn]
  simp_rw [outDegree_windmillPetalVertex, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
  calc m + m * (n - 1) = m * 1 + m * (n - 1) := by rw [mul_one]
    _ = m * (1 + (n - 1)) := by rw [← mul_add]
    _ = m * n := by congr 1; omega

end GraphProperties

/-! ### Petal Cycles $C^k$ and Vertex Sets $V^k$ -/

section Cycles

/-- The vertex set $V^k$ of the `k`-th petal cycle $C^k$ in
`Papers.arxiv_2603_15543.orientedDutchWindmill m n`, consisting of `windmillCenter m n` and all
`windmillPetalVertex m n k j`. -/
@[expose] def windmillCycleVertices (m n : ℕ) (k : Fin m) : Set (Fin (m * (n - 1) + 1)) :=
  {v | v = windmillCenter m n ∨ ∃ j : Fin (n - 1), v = windmillPetalVertex m n k j}

/-- Definitional unfolding of `Papers.arxiv_2603_15543.windmillCycleVertices`. -/
theorem windmillCycleVertices_def (m n : ℕ) (k : Fin m) :
    windmillCycleVertices m n k =
      {v | v = windmillCenter m n ∨ ∃ j : Fin (n - 1), v = windmillPetalVertex m n k j} := rfl

/-- Membership characterization for `Papers.arxiv_2603_15543.windmillCycleVertices m n k`. -/
@[simp, grind =] theorem mem_windmillCycleVertices_iff {m n : ℕ} {k : Fin m}
    {v : Fin (m * (n - 1) + 1)} :
    v ∈ windmillCycleVertices m n k ↔
      v = windmillCenter m n ∨ ∃ j : Fin (n - 1), v = windmillPetalVertex m n k j := .rfl

/-- `windmillCenter m n` belongs to `windmillCycleVertices m n k` for all `k`. -/
theorem windmillCenter_mem_windmillCycleVertices (m n : ℕ) (k : Fin m) :
    windmillCenter m n ∈ windmillCycleVertices m n k := Or.inl rfl

/-- `windmillPetalVertex m n k j` belongs to `windmillCycleVertices m n k`. -/
theorem windmillPetalVertex_mem_windmillCycleVertices (m n : ℕ) (k : Fin m) (j : Fin (n - 1)) :
    windmillPetalVertex m n k j ∈ windmillCycleVertices m n k := Or.inr ⟨j, rfl⟩

/-- `windmillPetalVertex m n r j` lies in `windmillCycleVertices m n k` iff `r = k`. -/
theorem windmillPetalVertex_mem_windmillCycleVertices_iff (m n : ℕ) (k r : Fin m)
    (j : Fin (n - 1)) : windmillPetalVertex m n r j ∈ windmillCycleVertices m n k ↔ r = k := by
  simp

/-- `petalStart m n hn k` belongs to `windmillCycleVertices m n k`. -/
theorem petalStart_mem_windmillCycleVertices (m n : ℕ) (hn : 2 ≤ n) (k : Fin m) :
    petalStart m n hn k ∈ windmillCycleVertices m n k := by
  rw [petalStart_def]; exact windmillPetalVertex_mem_windmillCycleVertices m n k _

/-- `petalEnd m n hn k` belongs to `windmillCycleVertices m n k`. -/
theorem petalEnd_mem_windmillCycleVertices (m n : ℕ) (hn : 2 ≤ n) (k : Fin m) :
    petalEnd m n hn k ∈ windmillCycleVertices m n k := by
  rw [petalEnd_def]; exact windmillPetalVertex_mem_windmillCycleVertices m n k _

/-- Distinct petal vertex sets `V^k` and `V^r` (`k ≠ r`) intersect only at
`Papers.arxiv_2603_15543.windmillCenter m n`. -/
theorem windmillCycleVertices_inter_eq {m n : ℕ} {k r : Fin m} (hkr : k ≠ r) :
    windmillCycleVertices m n k ∩ windmillCycleVertices m n r = {windmillCenter m n} := by
  ext v; simp only [Set.mem_inter_iff, mem_windmillCycleVertices_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ h ▸ ⟨Or.inl rfl, Or.inl rfl⟩⟩
  rintro ⟨rfl | ⟨_, rfl⟩, hvr⟩
  · rfl
  · rcases hvr with h | ⟨_, h⟩
    · exact h
    · exact absurd (windmillPetalVertex_inj.mp h).1 hkr

/-- Directed prefix walk of length `d + 1` along petal `k`, from `windmillCenter m n`
to `windmillPetalVertex m n k ⟨d, hd⟩`. -/
@[expose] def windmillCyclePrefix (m n : ℕ) (hn : 2 ≤ n) (k : Fin m) :
    ∀ (d : ℕ) (hd : d < n - 1),
      TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom
        (windmillCenter m n) (windmillPetalVertex m n k ⟨d, hd⟩)
  | 0, _ =>
    (TauCeti.ArrowWalk.nil (windmillCenter m n)).cons
      ⟨(orientedDutchWindmill_adj_center_petalVertex_iff m n k _).mpr rfl⟩
  | d + 1, hd =>
    (windmillCyclePrefix m n hn k d (Nat.lt_of_succ_lt hd)).cons
      ⟨(orientedDutchWindmill_adj_petalVertex_iff m n k k _ ⟨d + 1, hd⟩).mpr ⟨rfl, rfl⟩⟩

/-- Base case `d = 0` unfolding for `Papers.arxiv_2603_15543.windmillCyclePrefix`. -/
theorem windmillCyclePrefix_zero (m n : ℕ) (hn : 2 ≤ n) (k : Fin m) (hd : 0 < n - 1) :
    windmillCyclePrefix m n hn k 0 hd =
      (TauCeti.ArrowWalk.nil (windmillCenter m n)).cons
        ⟨(orientedDutchWindmill_adj_center_petalVertex_iff m n k ⟨0, hd⟩).mpr rfl⟩ := rfl

/-- Inductive step `d + 1` unfolding for `Papers.arxiv_2603_15543.windmillCyclePrefix`. -/
theorem windmillCyclePrefix_succ (m n : ℕ) (hn : 2 ≤ n) (k : Fin m) (d : ℕ)
    (hd : d + 1 < n - 1) :
    windmillCyclePrefix m n hn k (d + 1) hd =
      (windmillCyclePrefix m n hn k d (Nat.lt_of_succ_lt hd)).cons
        ⟨(orientedDutchWindmill_adj_petalVertex_iff m n k k
          ⟨d, Nat.lt_of_succ_lt hd⟩ ⟨d + 1, hd⟩).mpr ⟨rfl, rfl⟩⟩ := rfl

/-- The walk `Papers.arxiv_2603_15543.windmillCyclePrefix m n hn k d hd` has length `d + 1`. -/
@[simp] theorem length_windmillCyclePrefix (m n : ℕ) (hn : 2 ≤ n) (k : Fin m)
    (d : ℕ) (hd : d < n - 1) :
    (windmillCyclePrefix m n hn k d hd).length = d + 1 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [windmillCyclePrefix_succ]; exact congrArg Nat.succ (ih (Nat.lt_of_succ_lt hd))

/-- Vertex membership characterization for `windmillCyclePrefix m n hn k d hd`. -/
theorem mem_vertices_windmillCyclePrefix_iff (m n : ℕ) (hn : 2 ≤ n) (k : Fin m)
    (d : ℕ) (hd : d < n - 1) (v : Fin (m * (n - 1) + 1)) :
    v ∈ (windmillCyclePrefix m n hn k d hd).vertices ↔
      v = windmillCenter m n ∨ ∃ j : Fin (n - 1), j.1 ≤ d ∧ v = windmillPetalVertex m n k j := by
  induction d with
  | zero =>
    rw [windmillCyclePrefix_zero, TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil,
      List.concat_eq_append, List.singleton_append, List.mem_cons, List.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨0, hd⟩, le_rfl, rfl⟩
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact Or.inl rfl
      · right; rw [(Fin.ext (Nat.eq_zero_of_le_zero hj) : j = ⟨0, hd⟩)]
  | succ d ih =>
    rw [windmillCyclePrefix_succ, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
      List.mem_append, List.mem_singleton, ih (Nat.lt_of_succ_lt hd)]
    refine ⟨?_, ?_⟩
    · rintro ((rfl | ⟨j, hj, rfl⟩) | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨j, Nat.le_succ_of_le hj, rfl⟩
      · exact Or.inr ⟨⟨d + 1, hd⟩, le_rfl, rfl⟩
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact Or.inl (Or.inl rfl)
      · rcases Nat.eq_or_lt_of_le hj with hjeq | hjlt
        · exact Or.inr (congrArg (windmillPetalVertex m n k) (Fin.ext hjeq))
        · exact Or.inl (Or.inr ⟨j, Nat.lt_succ_iff.mp hjlt, rfl⟩)

/-- Every prefix walk `windmillCyclePrefix m n hn k d hd` is a simple directed path. -/
theorem isPath_windmillCyclePrefix (m n : ℕ) (hn : 2 ≤ n) (k : Fin m)
    (d : ℕ) (hd : d < n - 1) :
    (windmillCyclePrefix m n hn k d hd).IsPath := by
  induction d with
  | zero =>
    rw [TauCeti.ArrowWalk.isPath_def, windmillCyclePrefix_zero, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_nil, List.concat_eq_append, List.singleton_append]
    simp [List.nodup_cons]
  | succ d ih =>
    rw [TauCeti.ArrowWalk.isPath_def, windmillCyclePrefix_succ, TauCeti.ArrowWalk.vertices_cons,
      List.concat_eq_append]
    refine List.nodup_append.mpr
      ⟨(TauCeti.ArrowWalk.isPath_def _).mp (ih (Nat.lt_of_succ_lt hd)), List.nodup_singleton _, ?_⟩
    intro v hv w hw
    rw [List.mem_singleton] at hw; subst hw; rintro rfl
    rw [mem_vertices_windmillCyclePrefix_iff] at hv
    rcases hv with h0 | ⟨j, hj, h⟩
    · exact windmillPetalVertex_ne_center m n k ⟨d + 1, hd⟩ h0
    · have hval : d + 1 = j.1 := congrArg Fin.val (windmillPetalVertex_inj.mp h).2; omega

/-- The `k`-th directed petal cycle $C^k$ of length `n` in `orientedDutchWindmill m n`,
starting and ending at `windmillCenter m n`. -/
@[expose] def windmillCycle (m n : ℕ) (hn : 2 ≤ n) (k : Fin m) :
    TauCeti.ArrowWalk (orientedDutchWindmill m n).AdjHom
      (windmillCenter m n) (windmillCenter m n) :=
  (windmillCyclePrefix m n hn k (n - 2)
      (Nat.sub_lt_self Nat.zero_lt_one (Nat.sub_pos_of_lt hn))).cons
    ⟨(orientedDutchWindmill_adj_petalVertex_center_iff m n k _).mpr (by dsimp only; omega)⟩

/-- Definitional unfolding of `Papers.arxiv_2603_15543.windmillCycle`. -/
theorem windmillCycle_def (m n : ℕ) (hn : 2 ≤ n) (k : Fin m) :
    windmillCycle m n hn k =
      (windmillCyclePrefix m n hn k (n - 2)
          (Nat.sub_lt_self Nat.zero_lt_one (Nat.sub_pos_of_lt hn))).cons
        ⟨(orientedDutchWindmill_adj_petalVertex_center_iff m n k _).mpr (by dsimp only; omega)⟩ :=
  rfl

/-- Every petal cycle `Papers.arxiv_2603_15543.windmillCycle m n hn k` has length `n`. -/
@[simp] theorem length_windmillCycle (m n : ℕ) (hn : 2 ≤ n) (k : Fin m) :
    (windmillCycle m n hn k).length = n := by
  rw [windmillCycle_def]
  change (windmillCyclePrefix m n hn k (n - 2) _).length + 1 = n
  rw [length_windmillCyclePrefix]; omega

/-- Every `Papers.arxiv_2603_15543.windmillCycle m n hn k` (`2 ≤ n`) is a directed cycle in the
sense of `TauCeti.ArrowWalk.IsCycle`. -/
theorem isCycle_windmillCycle (m n : ℕ) (hn : 2 ≤ n) (k : Fin m) :
    (windmillCycle m n hn k).IsCycle :=
  (isPath_windmillCyclePrefix m n hn k (n - 2) _).isCycle_cons _

/-- A vertex lies on `windmillCycle m n hn k` if and only if it lies in
`windmillCycleVertices m n k`. -/
theorem mem_vertices_windmillCycle_iff (m n : ℕ) (hn : 2 ≤ n) (k : Fin m)
    (v : Fin (m * (n - 1) + 1)) :
    v ∈ (windmillCycle m n hn k).vertices ↔ v ∈ windmillCycleVertices m n k := by
  rw [windmillCycle_def, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
    List.mem_append, List.mem_singleton, mem_vertices_windmillCyclePrefix_iff,
    mem_windmillCycleVertices_iff]
  refine ⟨?_, ?_⟩
  · rintro ((rfl | ⟨j, _, rfl⟩) | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨j, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨j, rfl⟩)
    · exact Or.inr rfl
    · exact Or.inl (Or.inr ⟨j, by have := j.isLt; omega, rfl⟩)

/-- Distinct petal indices `k₁ ≠ k₂` give distinct directed cycles
`Papers.arxiv_2603_15543.windmillCycle m n hn`. -/
theorem windmillCycle_injective (m n : ℕ) (hn : 2 ≤ n) :
    Injective (windmillCycle m n hn) := by
  intro k₁ k₂ h
  have hv : petalStart m n hn k₁ ∈ (windmillCycle m n hn k₂).vertices := by
    rw [← h, mem_vertices_windmillCycle_iff]; exact petalStart_mem_windmillCycleVertices m n hn k₁
  rw [mem_vertices_windmillCycle_iff, petalStart_def] at hv
  exact (windmillPetalVertex_mem_windmillCycleVertices_iff m n k₂ k₁ _).mp hv

@[simp] theorem windmillCycle_inj {m n : ℕ} {hn : 2 ≤ n} {k₁ k₂ : Fin m} :
    windmillCycle m n hn k₁ = windmillCycle m n hn k₂ ↔ k₁ = k₂ :=
  (windmillCycle_injective m n hn).eq_iff

end Cycles

/-! ### Isomorphic Realizations of $D_n^m$ -/

section IsomorphicRealizations

/-- A digraph `E` on a vertex type `W` is an oriented Dutch windmill graph of parameters `(m, n)`
if it is isomorphic to the canonical model `Papers.arxiv_2603_15543.orientedDutchWindmill m n`.
-/
@[expose] def IsOrientedDutchWindmill {W : Type*} (E : Digraph W) (m n : ℕ) : Prop :=
  Nonempty ((orientedDutchWindmill m n).Iso E)

/-- Definitional unfolding of `Papers.arxiv_2603_15543.IsOrientedDutchWindmill`. -/
theorem isOrientedDutchWindmill_def {W : Type*} (E : Digraph W) (m n : ℕ) :
    IsOrientedDutchWindmill E m n = Nonempty ((orientedDutchWindmill m n).Iso E) := rfl

/-- Characterization of `Papers.arxiv_2603_15543.IsOrientedDutchWindmill`. -/
@[grind =] theorem isOrientedDutchWindmill_iff {W : Type*} {E : Digraph W} {m n : ℕ} :
    IsOrientedDutchWindmill E m n ↔ Nonempty ((orientedDutchWindmill m n).Iso E) := .rfl

/-- The canonical digraph `Papers.arxiv_2603_15543.orientedDutchWindmill m n` is itself an
oriented Dutch windmill graph of parameters `(m, n)`. -/
theorem isOrientedDutchWindmill_self (m n : ℕ) :
    IsOrientedDutchWindmill (orientedDutchWindmill m n) m n :=
  ⟨RelIso.refl _⟩

/-- `Papers.arxiv_2603_15543.IsOrientedDutchWindmill` transfers along digraph isomorphisms. -/
theorem IsOrientedDutchWindmill.of_iso {W W' : Type*} {E : Digraph W} {E' : Digraph W'}
    {m n : ℕ} (h : IsOrientedDutchWindmill E m n) (φ : E.Iso E') :
    IsOrientedDutchWindmill E' m n :=
  let ⟨ψ⟩ := h; ⟨ψ.trans φ⟩

/-- Every isomorphic realization of $D_n^m$ is loopless. -/
theorem IsOrientedDutchWindmill.isLoopless {W : Type*} {E : Digraph W} {m n : ℕ}
    (h : IsOrientedDutchWindmill E m n) : E.IsLoopless :=
  let ⟨φ⟩ := h; φ.isLoopless_iff.mp (isLoopless_orientedDutchWindmill m n)

/-- For `n ≥ 3`, every isomorphic realization of $D_n^m$ is an oriented (asymmetric) digraph. -/
theorem IsOrientedDutchWindmill.isOriented {W : Type*} {E : Digraph W} {m n : ℕ}
    (h : IsOrientedDutchWindmill E m n) (hn : 3 ≤ n) : E.IsOriented :=
  let ⟨φ⟩ := h; φ.isOriented_iff.mp (isOriented_orientedDutchWindmill m hn)

/-- Any finite isomorphic realization of $D_n^m$ has `m * (n - 1) + 1` vertices. -/
theorem IsOrientedDutchWindmill.card_eq {W : Type*} [Fintype W] {E : Digraph W} {m n : ℕ}
    (h : IsOrientedDutchWindmill E m n) : Fintype.card W = m * (n - 1) + 1 :=
  let ⟨φ⟩ := h; (Fintype.card_congr φ.toEquiv).symm.trans (Fintype.card_fin _)

/-- Any isomorphic realization of $D_n^m$ has a nonempty vertex type. -/
theorem IsOrientedDutchWindmill.nonempty {W : Type*} {E : Digraph W} {m n : ℕ}
    (h : IsOrientedDutchWindmill E m n) : Nonempty W :=
  let ⟨φ⟩ := h; ⟨φ (windmillCenter m n)⟩

end IsomorphicRealizations

end Papers.arxiv_2603_15543
