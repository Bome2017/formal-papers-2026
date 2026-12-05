module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, Leeja R,
   "Hardness and Tractability of T_{h+1}-Free Edge Deletion", arXiv:2602.00644,
   https://arxiv.org/abs/2602.00644, DOI: https://doi.org/10.1016/j.tcs.2026.116312. Original
   paper copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth
public import Mathlib.Basic.Real.Basic

import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Interval Graphs and Nice Clique Path Decompositions

Paper-local formalization of interval graphs (Section 8, Definition 12 of arXiv:2602.00644) and
their nice clique path decompositions, establishing that every finite interval graph admits a
nice clique path decomposition of exact length `2 * Nat.card V + 1`, and is chordal.

## Main definitions

* `Papers.arxiv_2602_00644.intervalIntersectionGraph`
* `Papers.arxiv_2602_00644.IsIntervalGraph`
* `Papers.arxiv_2602_00644.IsCliquePathDecomposition`
* `Papers.arxiv_2602_00644.IsNiceCliquePathDecomposition`

## Main results

* `Papers.arxiv_2602_00644.IsIntervalGraph.exists_isNiceCliquePathDecomposition`
* `Papers.arxiv_2602_00644.IsNiceCliquePathDecomposition.existsUnique_introduce`
* `Papers.arxiv_2602_00644.IsNiceCliquePathDecomposition.existsUnique_forget`
* `Papers.arxiv_2602_00644.IsNiceCliquePathDecomposition.length_eq`
* `Papers.arxiv_2602_00644.IsIntervalGraph.isChordal`
-/

public section

namespace Papers.arxiv_2602_00644

open SimpleGraph

section IntervalGraphs

variable {V W : Type*}

/-- The interval intersection graph determined by endpoint functions `a, b : V → ℝ`, joining
distinct vertices `u ≠ v` if and only if `max (a u) (a v) ≤ min (b u) (b v)`. -/
@[expose]
def intervalIntersectionGraph (a b : V → ℝ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ max (a u) (a v) ≤ min (b u) (b v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [max_comm, min_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization of `intervalIntersectionGraph`. -/
@[simp]
lemma intervalIntersectionGraph_adj {a b : V → ℝ} {u v : V} :
    (intervalIntersectionGraph a b).Adj u v ↔ u ≠ v ∧ max (a u) (a v) ≤ min (b u) (b v) :=
  Iff.rfl

/-- A simple graph `G : SimpleGraph V` is an *interval graph* (Definition 12) if there exist
endpoint functions `a, b : V → ℝ` with `a v ≤ b v` for all `v : V` such that
`G = intervalIntersectionGraph a b`. -/
@[expose]
def IsIntervalGraph (G : SimpleGraph V) : Prop :=
  ∃ a b : V → ℝ, (∀ v : V, a v ≤ b v) ∧ G = intervalIntersectionGraph a b

/-- Endpoint characterization of `IsIntervalGraph`. -/
theorem isIntervalGraph_iff_exists_endpoints {G : SimpleGraph V} :
    IsIntervalGraph G ↔
      ∃ a b : V → ℝ, (∀ v : V, a v ≤ b v) ∧
        ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ max (a u) (a v) ≤ min (b u) (b v)) := by
  refine ⟨fun ⟨a, b, hle, hG⟩ ↦ ⟨a, b, hle, fun u v hne ↦ ?_⟩,
    fun ⟨a, b, hle, hadj⟩ ↦ ⟨a, b, hle, ?_⟩⟩
  · rw [hG, intervalIntersectionGraph_adj, and_iff_right hne]
  · ext u v
    by_cases hne : u = v
    · subst hne; simp
    · rw [hadj hne, intervalIntersectionGraph_adj, and_iff_right hne]

/-- Closed-interval set characterization of `IsIntervalGraph` (Definition 12). -/
theorem isIntervalGraph_iff_exists_Icc {G : SimpleGraph V} :
    IsIntervalGraph G ↔
      ∃ I : V → Set ℝ, (∀ v : V, ∃ a b : ℝ, a ≤ b ∧ I v = Set.Icc a b) ∧
        ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ (I u ∩ I v).Nonempty) := by
  rw [isIntervalGraph_iff_exists_endpoints]
  refine ⟨fun ⟨a, b, hle, hadj⟩ ↦
      ⟨fun v ↦ Set.Icc (a v) (b v), fun v ↦ ⟨a v, b v, hle v, rfl⟩, fun u v hne ↦ ?_⟩,
    fun ⟨I, hI, hadj⟩ ↦ ?_⟩
  · rw [hadj hne, Set.Icc_inter_Icc, Set.nonempty_Icc]
  · choose a b hle hIeq using hI
    refine ⟨a, b, hle, fun u v hne ↦ ?_⟩
    rw [hadj hne, hIeq u, hIeq v, Set.Icc_inter_Icc, Set.nonempty_Icc]

/-- Pulling back along an induced graph embedding `H ↪g G` preserves `IsIntervalGraph`. -/
theorem isIntervalGraph_of_embedding {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪g G)
    (hG : IsIntervalGraph G) : IsIntervalGraph H := by
  rw [isIntervalGraph_iff_exists_endpoints] at hG ⊢
  obtain ⟨a, b, hle, hadj⟩ := hG
  refine ⟨a ∘ f, b ∘ f, fun w ↦ hle (f w), fun u v hne ↦ ?_⟩
  rw [← f.map_adj_iff, hadj (f.injective.ne hne)]
  rfl

/-- Every finite path graph `pathGraph n` is an interval graph. -/
theorem isIntervalGraph_pathGraph (n : ℕ) : IsIntervalGraph (pathGraph n) := by
  rw [isIntervalGraph_iff_exists_endpoints]
  refine ⟨fun i ↦ (i.val : ℝ), fun i ↦ (i.val : ℝ) + 1,
    ⟨fun i ↦ by linarith, fun u v hne ↦ ?_⟩⟩
  rw [pathGraph_adj]
  have hne_val : u.val ≠ v.val := Fin.val_ne_of_ne hne
  constructor
  · dsimp only
    rintro (huv | hvu)
    · have : (v.val : ℝ) = (u.val : ℝ) + 1 := by exact_mod_cast huv.symm
      rw [this, max_eq_right (by linarith), min_eq_left (by linarith)]
    · have : (u.val : ℝ) = (v.val : ℝ) + 1 := by exact_mod_cast hvu.symm
      rw [this, max_eq_left (by linarith), min_eq_right (by linarith)]
  · intro hmax
    rcases lt_or_gt_of_ne hne_val with hlt | hlt
    · have hle_real : (v.val : ℝ) ≤ (u.val : ℝ) + 1 := by
        have h1 : (v.val : ℝ) ≤ max (u.val : ℝ) (v.val : ℝ) := le_max_right _ _
        have h2 : min ((u.val : ℝ) + 1) ((v.val : ℝ) + 1) ≤ (u.val : ℝ) + 1 := min_le_left _ _
        linarith
      have hle_nat : v.val ≤ u.val + 1 := by exact_mod_cast hle_real
      exact .inl (by omega)
    · have hle_real : (u.val : ℝ) ≤ (v.val : ℝ) + 1 := by
        have h1 : (u.val : ℝ) ≤ max (u.val : ℝ) (v.val : ℝ) := le_max_left _ _
        have h2 : min ((u.val : ℝ) + 1) ((v.val : ℝ) + 1) ≤ (v.val : ℝ) + 1 := min_le_right _ _
        linarith
      have hle_nat : u.val ≤ v.val + 1 := by exact_mod_cast hle_real
      exact .inr (by omega)

end IntervalGraphs

section CliquePathDecomposition

variable {V : Type*}

/-- A sequence of bags `B : Fin m → Set V` is a *clique path decomposition* of `G` if `B` is a
path decomposition of `G` and every bag `B i` is a clique in `G`. -/
@[expose]
def IsCliquePathDecomposition (G : SimpleGraph V) {m : ℕ} (B : Fin m → Set V) : Prop :=
  G.IsPathDecomposition B ∧ ∀ i : Fin m, G.IsClique (B i)

/-- Every clique path decomposition is a path decomposition. -/
theorem IsCliquePathDecomposition.isPathDecomposition {G : SimpleGraph V} {m : ℕ}
    {B : Fin m → Set V} (h : IsCliquePathDecomposition G B) : G.IsPathDecomposition B := h.1

/-- Every bag of a clique path decomposition is a clique in `G`. -/
theorem IsCliquePathDecomposition.isClique {G : SimpleGraph V} {m : ℕ} {B : Fin m → Set V}
    (h : IsCliquePathDecomposition G B) (i : Fin m) : G.IsClique (B i) := h.2 i

/-- Every clique path decomposition has positive length `1 ≤ m`. -/
theorem IsCliquePathDecomposition.one_le {G : SimpleGraph V} {m : ℕ} {B : Fin m → Set V}
    (h : IsCliquePathDecomposition G B) : 1 ≤ m := h.isPathDecomposition.one_le

/-- In a clique path decomposition, two vertices are adjacent iff they are distinct and share a
common bag. -/
theorem IsCliquePathDecomposition.adj_iff_exists_mem {G : SimpleGraph V} {m : ℕ}
    {B : Fin m → Set V} (h : IsCliquePathDecomposition G B) {u v : V} :
    G.Adj u v ↔ u ≠ v ∧ ∃ i : Fin m, u ∈ B i ∧ v ∈ B i :=
  ⟨fun hadj ↦ ⟨hadj.ne, h.isPathDecomposition.exists_bag_of_adj hadj⟩,
    fun ⟨hne, i, hu, hv⟩ ↦ h.isClique i hu hv hne⟩

/-- Every graph admitting a clique path decomposition is chordal. -/
theorem IsCliquePathDecomposition.isChordal {G : SimpleGraph V} {m : ℕ} {B : Fin m → Set V}
    (h : IsCliquePathDecomposition G B) : G.IsChordal :=
  (isPathDecomposition_iff_isTreeDecomposition_pathGraph.mp
    h.isPathDecomposition).isChordal_of_forall_isClique h.isClique

/-- Every graph admitting a clique path decomposition is an interval graph. -/
theorem IsCliquePathDecomposition.isIntervalGraph {G : SimpleGraph V} {m : ℕ}
    {B : Fin m → Set V} (h : IsCliquePathDecomposition G B) : IsIntervalGraph G := by
  classical
  let occ (v : V) : Finset (Fin m) := Finset.univ.filter fun i ↦ v ∈ B i
  have hne_occ (v : V) : (occ v).Nonempty := by
    obtain ⟨i, hi⟩ := h.isPathDecomposition.exists_mem_of_vertex v
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let a : V → ℝ := fun v ↦ (((occ v).min' (hne_occ v)).val : ℝ)
  let b : V → ℝ := fun v ↦ (((occ v).max' (hne_occ v)).val : ℝ)
  have hmem_iff (v : V) (i : Fin m) : v ∈ B i ↔ a v ≤ (i.val : ℝ) ∧ (i.val : ℝ) ≤ b v := by
    refine ⟨fun hvi ↦ ?_, fun ⟨hai, hbi⟩ ↦ ?_⟩
    · have hi : i ∈ occ v := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩
      exact ⟨Nat.cast_le.mpr (Fin.le_def.mp ((occ v).min'_le i hi)),
        Nat.cast_le.mpr (Fin.le_def.mp ((occ v).le_max' i hi))⟩
    · have hmin : v ∈ B ((occ v).min' (hne_occ v)) :=
        (Finset.mem_filter.mp ((occ v).min'_mem (hne_occ v))).2
      have hmax : v ∈ B ((occ v).max' (hne_occ v)) :=
        (Finset.mem_filter.mp ((occ v).max'_mem (hne_occ v))).2
      exact h.isPathDecomposition.inter_subset_of_le
        (Fin.le_def.mpr (Nat.cast_le.mp hai)) (Fin.le_def.mpr (Nat.cast_le.mp hbi)) ⟨hmin, hmax⟩
  rw [isIntervalGraph_iff_exists_endpoints]
  refine ⟨a, b, fun v ↦ Nat.cast_le.mpr (Fin.le_def.mp
      ((occ v).min'_le _ ((occ v).max'_mem (hne_occ v)))), fun u v hne ↦ ?_⟩
  rw [h.adj_iff_exists_mem, and_iff_right hne]
  refine ⟨fun ⟨i, hu, hv⟩ ↦ ?_, fun hmax ↦ ?_⟩
  · have hu' := (hmem_iff u i).mp hu
    have hv' := (hmem_iff v i).mp hv
    exact (max_le hu'.1 hv'.1).trans (le_min hu'.2 hv'.2)
  · rcases le_total (a u) (a v) with huv | hvu
    · refine ⟨(occ v).min' (hne_occ v), (hmem_iff u _).mpr ⟨huv, ?_⟩,
        (Finset.mem_filter.mp ((occ v).min'_mem (hne_occ v))).2⟩
      exact (le_max_right (a u) (a v)).trans (hmax.trans (min_le_left _ _))
    · refine ⟨(occ u).min' (hne_occ u),
        (Finset.mem_filter.mp ((occ u).min'_mem (hne_occ u))).2, (hmem_iff v _).mpr ⟨hvu, ?_⟩⟩
      exact (le_max_left (a u) (a v)).trans (hmax.trans (min_le_right _ _))

/-- A clique path decomposition `B : Fin m → Set V` is *nice* if `1 ≤ m`, `B 0 = ∅`,
`B (m - 1) = ∅`, and every transition `i ↦ i + 1` either introduces one new vertex
`B (i + 1) = insert v (B i)` (`v ∉ B i`) or forgets one existing vertex
`B (i + 1) = B i \ {v}` (`v ∈ B i`). -/
@[expose]
def IsNiceCliquePathDecomposition (G : SimpleGraph V) {m : ℕ} (B : Fin m → Set V) : Prop :=
  IsCliquePathDecomposition G B ∧
    ∃ hm : 1 ≤ m, B ⟨0, hm⟩ = ∅ ∧ B ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = ∅ ∧
      ∀ i : ℕ, (hi : i + 1 < m) →
        (∃ v ∉ B ⟨i, by omega⟩, B ⟨i + 1, hi⟩ = insert v (B ⟨i, by omega⟩)) ∨
        (∃ v ∈ B ⟨i, by omega⟩, B ⟨i + 1, hi⟩ = B ⟨i, by omega⟩ \ {v})

/-- Every nice clique path decomposition is a clique path decomposition. -/
theorem IsNiceCliquePathDecomposition.isCliquePathDecomposition {G : SimpleGraph V} {m : ℕ}
    {B : Fin m → Set V} (h : IsNiceCliquePathDecomposition G B) :
    IsCliquePathDecomposition G B :=
  h.1

/-- Every nice clique path decomposition is a path decomposition. -/
theorem IsNiceCliquePathDecomposition.isPathDecomposition {G : SimpleGraph V} {m : ℕ}
    {B : Fin m → Set V} (h : IsNiceCliquePathDecomposition G B) :
    G.IsPathDecomposition B :=
  h.isCliquePathDecomposition.isPathDecomposition

/-- Every graph admitting a nice clique path decomposition is chordal. -/
theorem IsNiceCliquePathDecomposition.isChordal {G : SimpleGraph V} {m : ℕ} {B : Fin m → Set V}
    (h : IsNiceCliquePathDecomposition G B) : G.IsChordal :=
  h.isCliquePathDecomposition.isChordal

/-- Every graph admitting a nice clique path decomposition is an interval graph. -/
theorem IsNiceCliquePathDecomposition.isIntervalGraph {G : SimpleGraph V} {m : ℕ}
    {B : Fin m → Set V} (h : IsNiceCliquePathDecomposition G B) : IsIntervalGraph G :=
  h.isCliquePathDecomposition.isIntervalGraph

private lemma nice_introduce_unique_aux {G : SimpleGraph V} {m : ℕ} {B : Fin m → Set V}
    (h : IsNiceCliquePathDecomposition G B) {v : V} {i₁ i₂ : ℕ}
    (h₁ : ∃ hi₁ : i₁ + 1 < m,
      v ∉ B ⟨i₁, by omega⟩ ∧ B ⟨i₁ + 1, hi₁⟩ = insert v (B ⟨i₁, by omega⟩))
    (h₂ : ∃ hi₂ : i₂ + 1 < m,
      v ∉ B ⟨i₂, by omega⟩ ∧ B ⟨i₂ + 1, hi₂⟩ = insert v (B ⟨i₂, by omega⟩)) :
    i₁ = i₂ := by
  by_contra hne
  wlog hlt : i₁ < i₂ generalizing i₁ i₂
  · exact this h₂ h₁ (Ne.symm hne) (by omega)
  obtain ⟨hi₁, _, hB₁⟩ := h₁
  obtain ⟨hi₂, hv₂, hB₂⟩ := h₂
  have hv_i1 : v ∈ B ⟨i₁ + 1, hi₁⟩ := hB₁ ▸ Set.mem_insert v _
  have hv_i2 : v ∈ B ⟨i₂ + 1, hi₂⟩ := hB₂ ▸ Set.mem_insert v _
  exact hv₂ (h.isPathDecomposition.inter_subset_of_le (Fin.le_def.mpr (by dsimp; omega))
    (Fin.le_def.mpr (by dsimp; omega)) ⟨hv_i1, hv_i2⟩)

private lemma nice_forget_unique_aux {G : SimpleGraph V} {m : ℕ} {B : Fin m → Set V}
    (h : IsNiceCliquePathDecomposition G B) {v : V} {i₁ i₂ : ℕ}
    (h₁ : ∃ hi₁ : i₁ + 1 < m, v ∈ B ⟨i₁, by omega⟩ ∧ B ⟨i₁ + 1, hi₁⟩ = B ⟨i₁, by omega⟩ \ {v})
    (h₂ : ∃ hi₂ : i₂ + 1 < m, v ∈ B ⟨i₂, by omega⟩ ∧ B ⟨i₂ + 1, hi₂⟩ = B ⟨i₂, by omega⟩ \ {v}) :
    i₁ = i₂ := by
  by_contra hne
  wlog hlt : i₁ < i₂ generalizing i₁ i₂
  · exact this h₂ h₁ (Ne.symm hne) (by omega)
  obtain ⟨hi₁, hv₁, hB₁⟩ := h₁
  obtain ⟨hi₂, hv₂, _⟩ := h₂
  have hv_not : v ∉ B ⟨i₁ + 1, hi₁⟩ := by rw [hB₁]; simp
  exact hv_not (h.isPathDecomposition.inter_subset_of_le (Fin.le_def.mpr (by dsimp; omega))
    (Fin.le_def.mpr (by dsimp; omega)) ⟨hv₁, hv₂⟩)

private lemma nice_eq_insert_of_notMem_mem {G : SimpleGraph V} {m : ℕ} {B : Fin m → Set V}
    (h : IsNiceCliquePathDecomposition G B) {v : V} {i : ℕ} (hi : i + 1 < m)
    (hnot : v ∉ B ⟨i, by omega⟩) (hmem : v ∈ B ⟨i + 1, hi⟩) :
    B ⟨i + 1, hi⟩ = insert v (B ⟨i, by omega⟩) := by
  obtain ⟨_, _, _, hstep⟩ := h.2
  rcases hstep i hi with ⟨w, _, hw⟩ | ⟨w, _, hw⟩
  · rw [hw] at hmem ⊢
    rcases Set.mem_insert_iff.mp hmem with rfl | hv_in
    · rfl
    · exact (hnot hv_in).elim
  · rw [hw] at hmem
    exact (hnot hmem.1).elim

private lemma nice_eq_sdiff_of_mem_notMem {G : SimpleGraph V} {m : ℕ} {B : Fin m → Set V}
    (h : IsNiceCliquePathDecomposition G B) {v : V} {i : ℕ} (hi : i + 1 < m)
    (hmem : v ∈ B ⟨i, by omega⟩) (hnot : v ∉ B ⟨i + 1, hi⟩) :
    B ⟨i + 1, hi⟩ = B ⟨i, by omega⟩ \ {v} := by
  obtain ⟨_, _, _, hstep⟩ := h.2
  rcases hstep i hi with ⟨w, _, hw⟩ | ⟨w, _, hw⟩
  · rw [hw] at hnot
    exact (hnot (Set.mem_insert_of_mem w hmem)).elim
  · rw [hw] at hnot ⊢
    have hvw : v = w := by
      by_contra hne
      exact hnot ⟨hmem, hne⟩
    subst hvw
    rfl

/-- In any nice clique path decomposition, every vertex `v : V` is introduced at a unique
transition index `i`. -/
theorem IsNiceCliquePathDecomposition.existsUnique_introduce {G : SimpleGraph V} {m : ℕ}
    {B : Fin m → Set V} (h : IsNiceCliquePathDecomposition G B) (v : V) :
    ∃! i : ℕ, ∃ hi : i + 1 < m,
      v ∉ B ⟨i, by omega⟩ ∧ B ⟨i + 1, hi⟩ = insert v (B ⟨i, by omega⟩) := by
  classical
  obtain ⟨hm, h0, _, _⟩ := h.2
  obtain ⟨k₀, hk₀⟩ := h.isPathDecomposition.exists_mem_of_vertex v
  have hex : ∃ k : ℕ, ∃ hk : k < m, v ∈ B ⟨k, hk⟩ := ⟨k₀.val, k₀.isLt, hk₀⟩
  let k := Nat.find hex
  obtain ⟨hk_lt, hvk⟩ := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra hk0
    have hkeq : k = 0 := by omega
    have hv0 : v ∈ B ⟨0, hm⟩ := by convert hvk using 2; exact Fin.ext hkeq.symm
    rw [h0] at hv0
    exact hv0
  have hk_prev : v ∉ B ⟨k - 1, by omega⟩ := fun hmem ↦
    Nat.find_min hex (by omega : k - 1 < k) ⟨by omega, hmem⟩
  have hk_lt' : (k - 1) + 1 < m := by omega
  have hvk' : v ∈ B ⟨(k - 1) + 1, hk_lt'⟩ := by
    rwa [show (⟨(k - 1) + 1, hk_lt'⟩ : Fin m) = ⟨k, hk_lt⟩ from Fin.ext (by dsimp; omega)]
  refine ⟨k - 1, ⟨hk_lt', hk_prev, nice_eq_insert_of_notMem_mem h hk_lt' hk_prev hvk'⟩,
    fun i hi ↦ nice_introduce_unique_aux h hi
      ⟨hk_lt', hk_prev, nice_eq_insert_of_notMem_mem h hk_lt' hk_prev hvk'⟩⟩

/-- In any nice clique path decomposition, every vertex `v : V` is forgotten at a unique
transition index `i`. -/
theorem IsNiceCliquePathDecomposition.existsUnique_forget {G : SimpleGraph V} {m : ℕ}
    {B : Fin m → Set V} (h : IsNiceCliquePathDecomposition G B) (v : V) :
    ∃! i : ℕ, ∃ hi : i + 1 < m,
      v ∈ B ⟨i, by omega⟩ ∧ B ⟨i + 1, hi⟩ = B ⟨i, by omega⟩ \ {v} := by
  classical
  obtain ⟨hm, _, hend, _⟩ := h.2
  obtain ⟨k₀, hk₀⟩ := h.isPathDecomposition.exists_mem_of_vertex v
  have hex : ∃ k : ℕ, ∃ hk : k < m, k₀.val < k ∧ v ∉ B ⟨k, hk⟩ := by
    by_cases hlast : k₀.val = m - 1
    · exfalso
      have hvend : v ∈ B ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
        convert hk₀ using 2; exact Fin.ext hlast.symm
      rw [hend] at hvend
      exact hvend
    · refine ⟨m - 1, Nat.sub_lt hm zero_lt_one, by have := k₀.isLt; omega, ?_⟩
      rw [hend]
      exact Set.notMem_empty v
  let k := Nat.find hex
  obtain ⟨hk_lt, hk₀_lt, hvk_not⟩ := Nat.find_spec hex
  have hk_prev : v ∈ B ⟨k - 1, by omega⟩ := by
    by_cases hprev : k - 1 = k₀.val
    · convert hk₀ using 2; exact Fin.ext hprev
    · by_contra hnot
      exact Nat.find_min hex (by omega : k - 1 < k) ⟨by omega, by omega, hnot⟩
  have hk_lt' : (k - 1) + 1 < m := by omega
  have hvk_not' : v ∉ B ⟨(k - 1) + 1, hk_lt'⟩ := by
    rwa [show (⟨(k - 1) + 1, hk_lt'⟩ : Fin m) = ⟨k, hk_lt⟩ from Fin.ext (by dsimp; omega)]
  refine ⟨k - 1, ⟨hk_lt', hk_prev, nice_eq_sdiff_of_mem_notMem h hk_lt' hk_prev hvk_not'⟩,
    fun i hi ↦ nice_forget_unique_aux h hi
      ⟨hk_lt', hk_prev, nice_eq_sdiff_of_mem_notMem h hk_lt' hk_prev hvk_not'⟩⟩

/-- Every nice clique path decomposition of a graph on a finite vertex type `V` has exact length
`m = 2 * Nat.card V + 1`. -/
theorem IsNiceCliquePathDecomposition.length_eq [Finite V] {G : SimpleGraph V} {m : ℕ}
    {B : Fin m → Set V} (h : IsNiceCliquePathDecomposition G B) : m = 2 * Nat.card V + 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨hm, _, _, hstep⟩ := h.2
  let stepTarget : Fin (m - 1) → V × Bool := fun i ↦
    if hins : ∃ v ∉ B ⟨i.val, by omega⟩, B ⟨i.val + 1, by omega⟩ = insert v (B ⟨i.val, by omega⟩)
    then (hins.choose, true)
    else (((hstep i.val (by omega)).resolve_left hins).choose, false)
  have hstep_intro {i : Fin (m - 1)} {v : V} (hres : stepTarget i = (v, true)) :
      v ∉ B ⟨i.val, by omega⟩ ∧ B ⟨i.val + 1, by omega⟩ = insert v (B ⟨i.val, by omega⟩) := by
    dsimp only [stepTarget] at hres
    by_cases hins : ∃ w ∉ B ⟨i.val, by omega⟩,
        B ⟨i.val + 1, by omega⟩ = insert w (B ⟨i.val, by omega⟩)
    · simp only [hins, ↓reduceDIte] at hres
      obtain ⟨rfl, -⟩ := Prod.mk.inj hres
      exact hins.choose_spec
    · simp only [hins, ↓reduceDIte] at hres
      cases (Prod.mk.inj hres).2
  have hstep_forget {i : Fin (m - 1)} {v : V} (hres : stepTarget i = (v, false)) :
      v ∈ B ⟨i.val, by omega⟩ ∧ B ⟨i.val + 1, by omega⟩ = B ⟨i.val, by omega⟩ \ {v} := by
    dsimp only [stepTarget] at hres
    by_cases hins : ∃ w ∉ B ⟨i.val, by omega⟩,
        B ⟨i.val + 1, by omega⟩ = insert w (B ⟨i.val, by omega⟩)
    · simp only [hins, ↓reduceDIte] at hres
      cases (Prod.mk.inj hres).2
    · simp only [hins, ↓reduceDIte] at hres
      obtain ⟨rfl, -⟩ := Prod.mk.inj hres
      exact ((hstep i.val (by omega)).resolve_left hins).choose_spec
  have hbij : Function.Bijective stepTarget := by
    refine ⟨fun i₁ i₂ heq ↦ ?_, ?_⟩
    · rcases hpair : stepTarget i₁ with ⟨v, b⟩
      have hpair₂ : stepTarget i₂ = (v, b) := heq.symm.trans hpair
      cases b with
      | true =>
        obtain ⟨hv₁, hB₁⟩ := hstep_intro hpair
        obtain ⟨hv₂, hB₂⟩ := hstep_intro hpair₂
        exact Fin.ext (nice_introduce_unique_aux h ⟨by omega, hv₁, hB₁⟩ ⟨by omega, hv₂, hB₂⟩)
      | false =>
        obtain ⟨hv₁, hB₁⟩ := hstep_forget hpair
        obtain ⟨hv₂, hB₂⟩ := hstep_forget hpair₂
        exact Fin.ext (nice_forget_unique_aux h ⟨by omega, hv₁, hB₁⟩ ⟨by omega, hv₂, hB₂⟩)
    · rintro ⟨v, b⟩
      cases b with
      | true =>
        obtain ⟨i, ⟨hi, hv, hB⟩, -⟩ := h.existsUnique_introduce v
        refine ⟨⟨i, by omega⟩, ?_⟩
        have hins : ∃ w ∉ B ⟨i, by omega⟩,
            B ⟨i + 1, hi⟩ = insert w (B ⟨i, by omega⟩) := ⟨v, hv, hB⟩
        simp only [stepTarget, hins, ↓reduceDIte]
        ext
        · dsimp only
          obtain ⟨hw_not, hwB⟩ := hins.choose_spec
          by_contra hne
          have hmem : v ∈ insert hins.choose (B ⟨i, by omega⟩) := by
            rw [← hwB, hB]; exact Set.mem_insert v _
          rcases Set.mem_insert_iff.mp hmem with hvw | hvB
          · exact hne hvw.symm
          · exact hv hvB
        · rfl
      | false =>
        obtain ⟨i, ⟨hi, hv, hB⟩, -⟩ := h.existsUnique_forget v
        refine ⟨⟨i, by omega⟩, ?_⟩
        have hnot_ins : ¬ ∃ w ∉ B ⟨i, by omega⟩,
            B ⟨i + 1, hi⟩ = insert w (B ⟨i, by omega⟩) := by
          rintro ⟨w, hw_not, hwB⟩
          have hmem : w ∈ B ⟨i, by omega⟩ \ {v} := by
            rw [← hB, hwB]; exact Set.mem_insert w _
          exact hw_not hmem.1
        simp only [stepTarget, hnot_ins, ↓reduceDIte]
        ext
        · dsimp only
          let w := ((hstep i hi).resolve_left hnot_ins).choose
          have hw_spec := ((hstep i hi).resolve_left hnot_ins).choose_spec
          change w = v
          by_contra hne
          have hmem : w ∈ B ⟨i + 1, hi⟩ := by rw [hB]; exact ⟨hw_spec.1, hne⟩
          rw [hw_spec.2] at hmem
          exact hmem.2 rfl
        · rfl
  have hcard := Fintype.card_congr (Equiv.ofBijective stepTarget hbij)
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, mul_comm,
    ← Nat.card_eq_fintype_card] at hcard
  omega

end CliquePathDecomposition

section Characterization

variable {V : Type*}

/-- Every interval graph on a finite vertex type `V` admits a clique path decomposition. -/
theorem IsIntervalGraph.exists_isCliquePathDecomposition [Finite V] {G : SimpleGraph V}
    (hG : IsIntervalGraph G) :
    ∃ (m : ℕ) (B : Fin m → Set V), IsCliquePathDecomposition G B := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hEmpty : IsEmpty V
  · refine ⟨1, fun _ ↦ ∅, ⟨le_rfl, ?_, fun u ↦ isEmptyElim u, fun _ _ _ _ _ _ h ↦ h.1⟩,
      fun _ ↦ isClique_empty⟩
    ext v; exact isEmptyElim v
  · have : Nonempty V := not_isEmpty_iff.mp hEmpty
    obtain ⟨a, b, hle, rfl⟩ := hG
    let S : Finset ℝ := Finset.univ.image a
    have hS : S.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
    let xs : List ℝ := S.sort (· ≤ ·)
    have hxs_len : 1 ≤ xs.length := by
      rw [Finset.length_sort]
      exact hS.card_pos
    have hxs_sorted : xs.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
    let x : Fin xs.length → ℝ := fun i ↦ xs[i]
    have hx_mono : Monotone x := fun i j hij ↦ by
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact hxs_sorted.rel_get_of_lt (Fin.lt_def.mp hlt)
    have hx_mem (v : V) : ∃ i : Fin xs.length, x i = a v := by
      have hav : a v ∈ xs :=
        (S.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem a (Finset.mem_univ v))
      obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hav
      exact ⟨⟨i, hi⟩, hxi⟩
    let B : Fin xs.length → Set V := fun i ↦ {v : V | a v ≤ x i ∧ x i ≤ b v}
    refine ⟨xs.length, B, ⟨hxs_len, ?_, ?_, ?_⟩, fun i u hu v hv hne ↦ ?_⟩
    · ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, B, Set.mem_ofPred_eq]
      obtain ⟨i, hi⟩ := hx_mem v
      exact ⟨i, hi ▸ le_rfl, hi ▸ hle v⟩
    · intro u v hadj
      rw [intervalIntersectionGraph_adj] at hadj
      rcases le_total (a u) (a v) with huv | hvu
      · obtain ⟨i, hi⟩ := hx_mem v
        have hmax : max (a u) (a v) = x i := by rw [hi, max_eq_right huv]
        exact ⟨i, ⟨huv.trans hi.symm.le, hmax ▸ hadj.2.trans (min_le_left _ _)⟩,
          ⟨hi ▸ le_rfl, hmax ▸ hadj.2.trans (min_le_right _ _)⟩⟩
      · obtain ⟨i, hi⟩ := hx_mem u
        have hmax : max (a u) (a v) = x i := by rw [hi, max_eq_left hvu]
        exact ⟨i, ⟨hi ▸ le_rfl, hmax ▸ hadj.2.trans (min_le_left _ _)⟩,
          ⟨hvu.trans hi.symm.le, hmax ▸ hadj.2.trans (min_le_right _ _)⟩⟩
    · intro i j l hij hjl v ⟨hvi, hvl⟩
      exact ⟨hvi.1.trans (hx_mono hij), (hx_mono hjl).trans hvl.2⟩
    · rw [intervalIntersectionGraph_adj]
      exact ⟨hne, (max_le hu.1 hv.1).trans (le_min hu.2 hv.2)⟩

/-- Every interval graph on an arbitrary vertex type `V` is chordal. -/
theorem IsIntervalGraph.isChordal {G : SimpleGraph V} (hG : IsIntervalGraph G) : G.IsChordal := by
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro m hm
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨_, _, hCPD⟩ := (isIntervalGraph_of_embedding f hG).exists_isCliquePathDecomposition
  exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hCPD.isChordal m hm).false
    Embedding.refl

private abbrev NiceStep {V : Type*} [DecidableEq V] (X Y : Finset V) : Prop :=
  (∃ v ∉ X, Y = insert v X) ∨ (∃ v ∈ X, Y = X.erase v)

private abbrev ListNice {V : Type*} [DecidableEq V] (L : List (Finset V)) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < L.length), NiceStep (L[i]'(Nat.lt_of_succ_lt hi)) (L[i + 1]'hi)

private abbrev ListInterp {V : Type*} (L : List (Finset V)) : Prop :=
  ∀ ⦃i j l : ℕ⦄ (hij : i ≤ j) (hjl : j ≤ l) (hl : l < L.length),
    ∀ v : V, v ∈ L[i]'(Nat.lt_of_le_of_lt (hij.trans hjl) hl) → v ∈ L[l] →
      v ∈ L[j]'(Nat.lt_of_le_of_lt hjl hl)

private def stepsDown {V : Type*} [DecidableEq V] (A : Finset V) : List V → List (Finset V)
  | [] => []
  | x :: xs => (A.erase x) :: stepsDown (A.erase x) xs

private def stepsUp {V : Type*} [DecidableEq V] (A : Finset V) : List V → List (Finset V)
  | [] => []
  | x :: xs => (insert x A) :: stepsUp (insert x A) xs

private noncomputable def bridgeBags {V : Type*} [DecidableEq V] (A B : Finset V) :
    List (Finset V) :=
  stepsDown A (A \ B).toList ++ stepsUp (A ∩ B) (B \ A).toList

private noncomputable def chainFrom {V : Type*} [DecidableEq V] (curr : Finset V) :
    List (Finset V) → List (Finset V)
  | [] => []
  | nxt :: rest => bridgeBags curr nxt ++ chainFrom nxt rest

private lemma stepsDown_getLast {V : Type*} [DecidableEq V] (A : Finset V) (xs : List V) :
    (A :: stepsDown A xs).getLast (List.cons_ne_nil _ _) = A \ xs.toFinset := by
  induction xs generalizing A with
  | nil => simp [stepsDown]
  | cons x xs ih =>
    dsimp only [stepsDown]
    rw [List.getLast_cons (List.cons_ne_nil _ _), ih (A.erase x)]
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert, not_or]
    tauto

private lemma stepsDown_props {V : Type*} [DecidableEq V] (A : Finset V) (xs : List V)
    (hnodup : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ A) :
    ListNice (A :: stepsDown A xs) ∧
      (∀ X ∈ A :: stepsDown A xs, A \ xs.toFinset ⊆ X ∧ X ⊆ A) ∧
      (∀ ⦃i j : ℕ⦄, ∀ (hij : i ≤ j) (hj : j < (A :: stepsDown A xs).length),
        (A :: stepsDown A xs)[j] ⊆ (A :: stepsDown A xs)[i]'(Nat.lt_of_le_of_lt hij hj)) := by
  induction xs generalizing A with
  | nil =>
    refine ⟨fun i hi ↦ by simp [stepsDown] at hi, fun X hX ↦ ?_, fun i j hij hj ↦ ?_⟩
    · simp only [stepsDown, List.mem_singleton] at hX
      subst hX; simp
    · simp only [stepsDown, List.length_singleton] at hj
      have hij0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hij0; subst hj0; exact Finset.Subset.rfl
  | cons x xs ih =>
    have hxA : x ∈ A := hsub x List.mem_cons_self
    have hnd' : xs.Nodup := (List.nodup_cons.mp hnodup).2
    have hnot : x ∉ xs := (List.nodup_cons.mp hnodup).1
    have hsub' : ∀ y ∈ xs, y ∈ A.erase x := fun y hy ↦
      Finset.mem_erase.mpr ⟨fun hyx ↦ hnot (hyx ▸ hy), hsub y (List.mem_cons_of_mem x hy)⟩
    obtain ⟨hnice_tl, hmem_tl, hanti_tl⟩ := ih (A.erase x) hnd' hsub'
    have hnice : ListNice (A :: stepsDown A (x :: xs)) := fun i hi ↦ by
      cases i with
      | zero => exact .inr ⟨x, hxA, rfl⟩
      | succ i => exact hnice_tl i (by simpa [stepsDown] using hi)
    have hmem : ∀ X ∈ A :: stepsDown A (x :: xs), A \ (x :: xs).toFinset ⊆ X ∧ X ⊆ A := by
      intro X hX
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact ⟨Finset.sdiff_subset, Finset.Subset.rfl⟩
      · obtain ⟨h1, h2⟩ := hmem_tl X hX'
        refine ⟨?_, h2.trans (Finset.erase_subset x A)⟩
        intro y hy
        apply h1
        simp only [List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert, not_or,
          Finset.mem_erase] at hy ⊢
        exact ⟨⟨hy.2.1, hy.1⟩, hy.2.2⟩
    have hanti : ∀ ⦃i j : ℕ⦄, ∀ (hij : i ≤ j) (hj : j < (A :: stepsDown A (x :: xs)).length),
        (A :: stepsDown A (x :: xs))[j] ⊆
          (A :: stepsDown A (x :: xs))[i]'(Nat.lt_of_le_of_lt hij hj) := by
      intro i j hij hj
      cases i with
      | zero => exact (hmem _ (List.getElem_mem hj)).2
      | succ i =>
        cases j with
        | zero => omega
        | succ j => exact hanti_tl (by omega) (by simpa [stepsDown] using hj)
    exact ⟨hnice, hmem, hanti⟩

private lemma stepsUp_getLast {V : Type*} [DecidableEq V] (A : Finset V) (ys : List V) :
    (A :: stepsUp A ys).getLast (List.cons_ne_nil _ _) = A ∪ ys.toFinset := by
  induction ys generalizing A with
  | nil => simp [stepsUp]
  | cons y ys ih =>
    dsimp only [stepsUp]
    rw [List.getLast_cons (List.cons_ne_nil _ _), ih (insert y A)]
    ext z
    simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]
    tauto

private lemma stepsUp_props {V : Type*} [DecidableEq V] (A : Finset V) (ys : List V)
    (hnodup : ys.Nodup) (hdisj : ∀ y ∈ ys, y ∉ A) :
    ListNice (A :: stepsUp A ys) ∧
      (∀ X ∈ A :: stepsUp A ys, A ⊆ X ∧ X ⊆ A ∪ ys.toFinset) ∧
      (∀ ⦃i j : ℕ⦄, ∀ (hij : i ≤ j) (hj : j < (A :: stepsUp A ys).length),
        (A :: stepsUp A ys)[i]'(Nat.lt_of_le_of_lt hij hj) ⊆ (A :: stepsUp A ys)[j]) := by
  induction ys generalizing A with
  | nil =>
    refine ⟨fun i hi ↦ by simp [stepsUp] at hi, fun X hX ↦ ?_, fun i j hij hj ↦ ?_⟩
    · simp only [stepsUp, List.mem_singleton] at hX
      subst hX; simp
    · simp only [stepsUp, List.length_singleton] at hj
      have hij0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hij0; subst hj0; exact Finset.Subset.rfl
  | cons y ys ih =>
    have hyA : y ∉ A := hdisj y List.mem_cons_self
    have hnd' : ys.Nodup := (List.nodup_cons.mp hnodup).2
    have hnot : y ∉ ys := (List.nodup_cons.mp hnodup).1
    have hdisj' : ∀ z ∈ ys, z ∉ insert y A := fun z hz hmem ↦ by
      rcases Finset.mem_insert.mp hmem with rfl | hzA
      · exact hnot hz
      · exact hdisj z (List.mem_cons_of_mem y hz) hzA
    obtain ⟨hnice_tl, hmem_tl, hmono_tl⟩ := ih (insert y A) hnd' hdisj'
    have hnice : ListNice (A :: stepsUp A (y :: ys)) := fun i hi ↦ by
      cases i with
      | zero => exact .inl ⟨y, hyA, rfl⟩
      | succ i => exact hnice_tl i (by simpa [stepsUp] using hi)
    have hmem : ∀ X ∈ A :: stepsUp A (y :: ys), A ⊆ X ∧ X ⊆ A ∪ (y :: ys).toFinset := by
      intro X hX
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact ⟨Finset.Subset.rfl, Finset.subset_union_left⟩
      · obtain ⟨h1, h2⟩ := hmem_tl X hX'
        refine ⟨(Finset.subset_insert y A).trans h1, fun z hz ↦ ?_⟩
        have hz' := h2 hz
        simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at hz' ⊢
        tauto
    have hmono : ∀ ⦃i j : ℕ⦄, ∀ (hij : i ≤ j) (hj : j < (A :: stepsUp A (y :: ys)).length),
        (A :: stepsUp A (y :: ys))[i]'(Nat.lt_of_le_of_lt hij hj) ⊆
          (A :: stepsUp A (y :: ys))[j] := by
      intro i j hij hj
      cases i with
      | zero => exact (hmem _ (List.getElem_mem hj)).1
      | succ i =>
        cases j with
        | zero => omega
        | succ j => exact hmono_tl (by omega) (by simpa [stepsUp] using hj)
    exact ⟨hnice, hmem, hmono⟩

private lemma getElem_glue_right {α : Type*} (P R : List α) (hP : P ≠ []) (hR : R ≠ [])
    (hjoin : P.getLast hP = R[0]'(List.length_pos_of_ne_nil hR))
    {k : ℕ} (hk1 : P.length - 1 ≤ k) (hk2 : k < (P ++ R.tail).length)
    (hkR : k - (P.length - 1) < R.length) :
    (P ++ R.tail)[k]'hk2 = R[k - (P.length - 1)]'hkR := by
  have hPlen : 1 ≤ P.length := List.length_pos_of_ne_nil hP
  by_cases hlt : k < P.length
  · have hkeq : k = P.length - 1 := by omega
    rw [List.getElem_append_left hlt]
    subst hkeq
    calc
      P[P.length - 1] = P.getLast hP := (List.getLast_eq_getElem hP).symm
      _ = R[0]'(List.length_pos_of_ne_nil hR) := hjoin
      _ = R[P.length - 1 - (P.length - 1)]'hkR := by congr 1; omega
  · have hle : P.length ≤ k := by omega
    rw [List.getElem_append_right hle, List.getElem_tail]
    congr 1; omega

private lemma listNice_glue {V : Type*} [DecidableEq V] (P R : List (Finset V)) (hP : P ≠ [])
    (hR : R ≠ []) (hjoin : P.getLast hP = R[0]'(List.length_pos_of_ne_nil hR))
    (hPnice : ListNice P) (hRnice : ListNice R) : ListNice (P ++ R.tail) := by
  intro i hi
  have hPlen : 1 ≤ P.length := List.length_pos_of_ne_nil hP
  have hRlen : 1 ≤ R.length := List.length_pos_of_ne_nil hR
  by_cases hlt : i + 1 < P.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
    exact hPnice i hlt
  · have hge : P.length - 1 ≤ i := by omega
    have hlen_eq : (P ++ R.tail).length = P.length + R.length - 1 := by
      simp only [List.length_append, List.length_tail]; omega
    have hiR : i - (P.length - 1) + 1 < R.length := by omega
    have h1 : (P ++ R.tail)[i]'(Nat.lt_of_succ_lt hi) = R[i - (P.length - 1)]'(by omega) :=
      getElem_glue_right P R hP hR hjoin hge (Nat.lt_of_succ_lt hi) (by omega)
    have h2 : (P ++ R.tail)[i + 1]'hi = R[i - (P.length - 1) + 1]'hiR := by
      rw [getElem_glue_right P R hP hR hjoin (by omega) hi (by omega)]
      congr 1; omega
    rw [h1, h2]
    exact hRnice (i - (P.length - 1)) hiR

private lemma listInterp_glue {V : Type*} (P R : List (Finset V)) (hP : P ≠ []) (hR : R ≠ [])
    (hjoin : P.getLast hP = R[0]'(List.length_pos_of_ne_nil hR))
    (hPinterp : ListInterp P) (hRinterp : ListInterp R)
    (hcross : ∀ X ∈ P, ∀ Y ∈ R, ∀ v, v ∈ X → v ∈ Y →
      v ∈ R[0]'(List.length_pos_of_ne_nil hR)) :
    ListInterp (P ++ R.tail) := by
  intro i j l hij hjl hl v hvi hvl
  have hPlen : 1 ≤ P.length := List.length_pos_of_ne_nil hP
  have hRlen : 1 ≤ R.length := List.length_pos_of_ne_nil hR
  have hlen_eq : (P ++ R.tail).length = P.length + R.length - 1 := by
    simp only [List.length_append, List.length_tail]; omega
  by_cases hlP : l < P.length
  · rw [List.getElem_append_left (by omega)] at hvi ⊢
    rw [List.getElem_append_left hlP] at hvl
    exact hPinterp hij hjl hlP v hvi hvl
  · by_cases hiP : P.length - 1 ≤ i
    · have hlR : l - (P.length - 1) < R.length := by omega
      rw [getElem_glue_right P R hP hR hjoin hiP _ (by omega)] at hvi
      rw [getElem_glue_right P R hP hR hjoin (by omega) hl hlR] at hvl
      rw [getElem_glue_right P R hP hR hjoin (by omega) _ (by omega)]
      exact hRinterp (Nat.sub_le_sub_right hij _) (Nat.sub_le_sub_right hjl _) hlR v hvi hvl
    · have hlR : l - (P.length - 1) < R.length := by omega
      rw [List.getElem_append_left (by omega)] at hvi
      rw [getElem_glue_right P R hP hR hjoin (by omega) hl hlR] at hvl
      have hvnxt : v ∈ R[0]'(List.length_pos_of_ne_nil hR) :=
        hcross P[i] (List.getElem_mem _) R[l - (P.length - 1)] (List.getElem_mem _) v hvi hvl
      by_cases hjP : j < P.length
      · rw [List.getElem_append_left hjP]
        have hvnxtP : v ∈ P[P.length - 1]'(by omega) := by
          rw [← List.getLast_eq_getElem hP, hjoin]; exact hvnxt
        exact hPinterp hij (by omega : j ≤ P.length - 1) (by omega) v hvi hvnxtP
      · rw [getElem_glue_right P R hP hR hjoin (by omega) _ (by omega)]
        exact hRinterp (Nat.zero_le _) (Nat.sub_le_sub_right hjl _) hlR v hvnxt hvl

private lemma bridgeBags_props {V : Type*} [DecidableEq V] (A B : Finset V) :
    (A :: bridgeBags A B).getLast (List.cons_ne_nil _ _) = B ∧
      ListNice (A :: bridgeBags A B) ∧
      ListInterp (A :: bridgeBags A B) ∧
      (∀ X ∈ A :: bridgeBags A B, A ∩ B ⊆ X ∧ (X ⊆ A ∨ X ⊆ B)) := by
  let L₁ := A :: stepsDown A (A \ B).toList
  let L₂ := (A ∩ B) :: stepsUp (A ∩ B) (B \ A).toList
  have hL₁_ne : L₁ ≠ [] := List.cons_ne_nil _ _
  have hL₂_ne : L₂ ≠ [] := List.cons_ne_nil _ _
  have hL₂_pos : 0 < L₂.length := List.length_pos_of_ne_nil hL₂_ne
  have hlast₁ : L₁.getLast hL₁_ne = A ∩ B := by rw [stepsDown_getLast]; ext x; simp
  have hlast₂ : L₂.getLast hL₂_ne = B := by rw [stepsUp_getLast]; ext x; simp; tauto
  have hjoin : L₁.getLast hL₁_ne = L₂[0]'hL₂_pos := hlast₁
  have hbridge_eq : A :: bridgeBags A B = L₁ ++ L₂.tail := rfl
  obtain ⟨hnice₁, hmem₁, hanti₁⟩ := stepsDown_props A (A \ B).toList
    (Finset.nodup_toList _) (fun x hx ↦ (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).1)
  obtain ⟨hnice₂, hmem₂, hmono₂⟩ := stepsUp_props (A ∩ B) (B \ A).toList
    (Finset.nodup_toList _) (fun x hx hmem ↦
      (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).2 (Finset.mem_inter.mp hmem).1)
  have hlast_bridge : (A :: bridgeBags A B).getLast (List.cons_ne_nil _ _) = B := by
    change (L₁ ++ L₂.tail).getLast _ = B
    by_cases htail : L₂.tail = []
    · simp only [htail, List.append_nil]
      have hL₂_sing : L₂ = [A ∩ B] := by change (A ∩ B) :: L₂.tail = [A ∩ B]; rw [htail]
      have hAB : A ∩ B = B := (by simp [hL₂_sing] : L₂.getLast hL₂_ne = A ∩ B).symm.trans hlast₂
      exact hlast₁.trans hAB
    · rw [List.getLast_append_of_right_ne_nil L₁ L₂.tail htail, List.getLast_tail]
      exact hlast₂
  have hmem_bridge : ∀ X ∈ A :: bridgeBags A B, A ∩ B ⊆ X ∧ (X ⊆ A ∨ X ⊆ B) := by
    intro X hX
    rw [hbridge_eq, List.mem_append] at hX
    rcases hX with hX₁ | hX₂
    · obtain ⟨ha, hb⟩ := hmem₁ X hX₁
      refine ⟨?_, .inl hb⟩
      intro x hx; apply ha
      simp only [Finset.mem_sdiff, Finset.mem_inter, List.mem_toFinset, Finset.mem_toList] at hx ⊢
      exact ⟨hx.1, fun h ↦ h.2 hx.2⟩
    · obtain ⟨ha, hb⟩ := hmem₂ X (List.mem_of_mem_tail hX₂)
      refine ⟨ha, .inr (hb.trans ?_)⟩
      intro x hx
      simp only [Finset.mem_union, Finset.mem_inter, List.mem_toFinset, Finset.mem_toList,
        Finset.mem_sdiff] at hx
      exact hx.elim (fun h ↦ h.2) (fun h ↦ h.1)
  have hinterp₁ : ListInterp L₁ := fun _ _ _ _ hjl hl _ _ hxl ↦ hanti₁ hjl hl hxl
  have hinterp₂ : ListInterp L₂ := fun _ _ _ hij hjl hl _ hxi _ ↦
    hmono₂ hij (Nat.lt_of_le_of_lt hjl hl) hxi
  have hcross : ∀ X ∈ L₁, ∀ Y ∈ L₂, ∀ x, x ∈ X → x ∈ Y → x ∈ L₂[0]'hL₂_pos := by
    intro X hX Y hY x hxX hxY
    have hxA : x ∈ A := (hmem₁ X hX).2 hxX
    have hxB : x ∈ B := by
      have hx_sub := (hmem₂ Y hY).2 hxY
      simp only [Finset.mem_union, Finset.mem_inter, List.mem_toFinset, Finset.mem_toList,
        Finset.mem_sdiff] at hx_sub
      exact hx_sub.elim (fun h ↦ h.2) (fun h ↦ h.1)
    exact Finset.mem_inter.mpr ⟨hxA, hxB⟩
  refine ⟨hlast_bridge, ?_, ?_, hmem_bridge⟩
  · change ListNice (L₁ ++ L₂.tail); exact listNice_glue L₁ L₂ hL₁_ne hL₂_ne hjoin hnice₁ hnice₂
  · change ListInterp (L₁ ++ L₂.tail)
    exact listInterp_glue L₁ L₂ hL₁_ne hL₂_ne hjoin hinterp₁ hinterp₂ hcross

private lemma chainFrom_props {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    ∀ (M : List (Finset V)) (curr : Finset V),
      (∀ X ∈ curr :: M, G.IsClique (X : Set V)) →
      ListInterp (curr :: M) →
      (curr :: chainFrom curr M).getLast (List.cons_ne_nil _ _) =
        (curr :: M).getLast (List.cons_ne_nil _ _) ∧
      ListNice (curr :: chainFrom curr M) ∧
      ListInterp (curr :: chainFrom curr M) ∧
      (∀ X ∈ curr :: chainFrom curr M, G.IsClique (X : Set V)) ∧
      (∀ X ∈ curr :: M, X ∈ curr :: chainFrom curr M) ∧
      (∀ X ∈ curr :: chainFrom curr M, ∀ v ∈ X, ∃ Z ∈ curr :: M, v ∈ Z)
  | [], curr, hcl, _ =>
    ⟨rfl, fun i hi ↦ by simp [chainFrom] at hi,
      fun i j l hij hjl hl x hxi _ ↦ by
        simp only [chainFrom, List.length_singleton] at hl
        have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hi0; subst hj0; exact hxi,
      hcl, fun X hX ↦ hX, fun X hX v hv ↦ ⟨X, hX, hv⟩⟩
  | nxt :: rest, curr, hcl, hinterp => by
    have hcl_tl : ∀ X ∈ nxt :: rest, G.IsClique (X : Set V) := fun X hX ↦
      hcl X (List.mem_cons_of_mem curr hX)
    have hinterp_tl : ListInterp (nxt :: rest) := fun i j l hij hjl hl ↦
      hinterp (Nat.succ_le_succ hij) (Nat.succ_le_succ hjl) (Nat.succ_lt_succ hl)
    obtain ⟨hlastR, hniceR, hinterpR, hclR, hmemR, hunionR⟩ :=
      chainFrom_props rest nxt hcl_tl hinterp_tl
    obtain ⟨hlastP, hniceP, hinterpP, hmemP⟩ := bridgeBags_props curr nxt
    let P := curr :: bridgeBags curr nxt
    let R := nxt :: chainFrom nxt rest
    have hP_ne : P ≠ [] := List.cons_ne_nil _ _
    have hR_ne : R ≠ [] := List.cons_ne_nil _ _
    have hR_pos : 0 < R.length := List.length_pos_of_ne_nil hR_ne
    have hjoin : P.getLast hP_ne = R[0]'hR_pos := hlastP
    have hchain_eq : curr :: chainFrom curr (nxt :: rest) = P ++ R.tail := rfl
    have hcross : ∀ X ∈ P, ∀ Y ∈ R, ∀ v, v ∈ X → v ∈ Y → v ∈ R[0]'hR_pos := by
      intro X hX Y hY v hvX hvY
      obtain ⟨Z, hZ, hvZ⟩ := hunionR Y hY v hvY
      rcases (hmemP X hX).2 with hXcurr | hXnxt
      · have hvcurr : v ∈ curr := hXcurr hvX
        rcases List.mem_cons.mp hZ with rfl | hZrest
        · exact hvZ
        · obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hZrest
          have hk2 : k + 2 < (curr :: nxt :: rest).length := by simp; omega
          have hv0 : v ∈ (curr :: nxt :: rest)[0] := hvcurr
          have hvk : v ∈ (curr :: nxt :: rest)[k + 2]'hk2 := by simpa [← hk_eq] using hvZ
          exact hinterp (by omega : 0 ≤ 1) (by omega : 1 ≤ k + 2) hk2 v hv0 hvk
      · exact hXnxt hvX
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (P ++ R.tail).getLast _ = (curr :: nxt :: rest).getLast _
      by_cases htail : R.tail = []
      · have hR_sing : R = [nxt] := by change nxt :: R.tail = [nxt]; rw [htail]
        have hgetLast : R.getLast hR_ne = nxt := by simp [hR_sing]
        simp only [htail, List.append_nil]
        exact hlastP.trans (hgetLast.symm.trans hlastR)
      · rw [List.getLast_append_of_right_ne_nil P R.tail htail, List.getLast_tail, hlastR]; rfl
    · rw [hchain_eq]; exact listNice_glue P R hP_ne hR_ne hjoin hniceP hniceR
    · rw [hchain_eq]; exact listInterp_glue P R hP_ne hR_ne hjoin hinterpP hinterpR hcross
    · intro X hX
      rw [hchain_eq, List.mem_append] at hX
      rcases hX with hXP | hXR
      · rcases (hmemP X hXP).2 with hXcurr | hXnxt
        · exact fun a ha b hb hab ↦ hcl curr List.mem_cons_self (hXcurr ha) (hXcurr hb) hab
        · exact fun a ha b hb hab ↦
            hcl nxt (List.mem_cons_of_mem curr List.mem_cons_self) (hXnxt ha) (hXnxt hb) hab
      · exact hclR X (List.mem_of_mem_tail hXR)
    · intro X hX
      rw [hchain_eq, List.mem_append]
      rcases List.mem_cons.mp hX with rfl | hXtl
      · exact .inl List.mem_cons_self
      · have hXR := hmemR X hXtl
        rcases List.mem_cons.mp hXR with rfl | hXtail
        · exact .inl (hlastP ▸ List.getLast_mem hP_ne)
        · exact .inr hXtail
    · intro X hX v hv
      rw [hchain_eq, List.mem_append] at hX
      rcases hX with hXP | hXR
      · rcases (hmemP X hXP).2 with hXcurr | hXnxt
        · exact ⟨curr, List.mem_cons_self, hXcurr hv⟩
        · exact ⟨nxt, List.mem_cons_of_mem curr List.mem_cons_self, hXnxt hv⟩
      · obtain ⟨Z, hZ, hvZ⟩ := hunionR X (List.mem_of_mem_tail hXR) v hv
        exact ⟨Z, List.mem_cons_of_mem curr hZ, hvZ⟩

private lemma isNiceCliquePathDecomposition_cast {G : SimpleGraph V} {m n : ℕ} (hmn : m = n)
    {B : Fin m → Set V} (h : IsNiceCliquePathDecomposition G B) :
    IsNiceCliquePathDecomposition G (fun i : Fin n ↦ B (Fin.cast hmn.symm i)) := by
  subst hmn; exact h

/-- Every clique path decomposition of a graph on a finite vertex type `V` can be refined into a
nice clique path decomposition of exact length `2 * Nat.card V + 1`. -/
theorem IsCliquePathDecomposition.exists_isNiceCliquePathDecomposition [Finite V]
    {G : SimpleGraph V} {m : ℕ} {B : Fin m → Set V} (h : IsCliquePathDecomposition G B) :
    ∃ B' : Fin (2 * Nat.card V + 1) → Set V, IsNiceCliquePathDecomposition G B' := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let C : Fin m → Finset V := fun i ↦ (Set.toFinite (B i)).toFinset
  have hC_coe (i : Fin m) : (C i : Set V) = B i := Set.Finite.coe_toFinset _
  let M : List (Finset V) := List.ofFn C ++ [∅]
  have hM_hcl : ∀ X ∈ (∅ : Finset V) :: M, G.IsClique (X : Set V) := by
    intro X hX
    rcases List.mem_cons.mp hX with rfl | hXM
    · simp
    · rcases List.mem_append.mp hXM with hXC | hX0
      · obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hXC
        rw [hC_coe]
        exact h.isClique i
      · rw [List.mem_singleton.mp hX0]; simp
  have hM_interp : ListInterp ((∅ : Finset V) :: M) := by
    intro i j l hij hjl hl v hvi hvl
    have hM_len : ((∅ : Finset V) :: M).length = m + 2 := by simp [M]
    have hl' : l < m + 2 := hM_len ▸ hl
    have hi0 : i ≠ 0 := by rintro rfl; simp at hvi
    have hl_last : l ≠ m + 1 := by
      rintro rfl
      have h_last : ((∅ : Finset V) :: M)[m + 1] = ∅ := by simp [M]
      rw [h_last] at hvl
      exact Finset.notMem_empty v hvl
    have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
    have hl_le : l ≤ m := by omega
    have get_mid {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ m)
        (hk3 : k < ((∅ : Finset V) :: M).length) :
        ((∅ : Finset V) :: M)[k]'hk3 = C ⟨k - 1, by omega⟩ := by
      cases k with
      | zero => omega
      | succ k' =>
        simp only [List.getElem_cons_succ, M]
        rw [List.getElem_append_left (by simp; omega), List.getElem_ofFn]
    rw [get_mid hi1 (by omega) (by omega)] at hvi
    rw [get_mid (by omega) hl_le hl] at hvl
    rw [get_mid (by omega) (by omega) (by omega)]
    rw [← Finset.mem_coe, hC_coe] at hvi hvl ⊢
    exact h.isPathDecomposition.inter_subset_of_le (Fin.le_def.mpr (by dsimp; omega))
      (Fin.le_def.mpr (by dsimp; omega)) ⟨hvi, hvl⟩
  obtain ⟨hlast, hnice, hinterp, hcl, hmemM, _⟩ := chainFrom_props M ∅ hM_hcl hM_interp
  let L : List (Finset V) := ∅ :: chainFrom ∅ M
  have hL_pos : 1 ≤ L.length := by simp [L]
  let B₀ : Fin L.length → Set V := fun i ↦ (L[i] : Set V)
  have hB₀_nice : IsNiceCliquePathDecomposition G B₀ := by
    refine ⟨⟨⟨hL_pos, ?_, ?_, ?_⟩, fun i ↦ hcl _ (List.getElem_mem i.isLt)⟩, hL_pos, ?_, ?_, ?_⟩
    · ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, B₀]
      obtain ⟨i, hi⟩ := h.isPathDecomposition.exists_mem_of_vertex v
      rw [← hC_coe i, Finset.mem_coe] at hi
      have hCi_mem : C i ∈ (∅ : Finset V) :: M :=
        List.mem_cons_of_mem ∅ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
      obtain ⟨k, hk, hLk⟩ := List.mem_iff_getElem.mp (hmemM (C i) hCi_mem)
      exact ⟨⟨k, hk⟩, by change v ∈ (L[k] : Set V); rw [hLk]; exact Finset.mem_coe.mpr hi⟩
    · intro u v hadj
      obtain ⟨i, hu, hv⟩ := h.isPathDecomposition.exists_bag_of_adj hadj
      rw [← hC_coe i, Finset.mem_coe] at hu hv
      have hCi_mem : C i ∈ (∅ : Finset V) :: M :=
        List.mem_cons_of_mem ∅ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
      obtain ⟨k, hk, hLk⟩ := List.mem_iff_getElem.mp (hmemM (C i) hCi_mem)
      exact ⟨⟨k, hk⟩,
        by change u ∈ (L[k] : Set V); rw [hLk]; exact Finset.mem_coe.mpr hu,
        by change v ∈ (L[k] : Set V); rw [hLk]; exact Finset.mem_coe.mpr hv⟩
    · intro i j l hij hjl v ⟨hvi, hvl⟩
      exact hinterp (Fin.le_def.mp hij) (Fin.le_def.mp hjl) l.isLt v hvi hvl
    · simp [B₀, L]
    · have hgetLast_M : ((∅ : Finset V) :: M).getLast (List.cons_ne_nil _ _) = ∅ := by simp [M]
      have hlast_eq : L.getLast (List.cons_ne_nil _ _) = ∅ := hlast.trans hgetLast_M
      change (L[L.length - 1]'(Nat.sub_lt hL_pos zero_lt_one) : Set V) = ∅
      rw [← List.getLast_eq_getElem (List.cons_ne_nil _ _), hlast_eq]
      simp
    · intro i hi
      rcases hnice i hi with ⟨v, hv, hins⟩ | ⟨v, hv, herase⟩
      · refine .inl ⟨v, hv, ?_⟩
        change (L[i + 1] : Set V) = insert v (L[i] : Set V)
        rw [hins, Finset.coe_insert]
      · refine .inr ⟨v, hv, ?_⟩
        change (L[i + 1] : Set V) = (L[i] : Set V) \ {v}
        rw [herase, Finset.coe_erase]
  exact ⟨_, isNiceCliquePathDecomposition_cast hB₀_nice.length_eq hB₀_nice⟩

/-- Every interval graph on a finite vertex type `V` admits a nice clique path decomposition of
length `2 * Nat.card V + 1`. -/
theorem IsIntervalGraph.exists_isNiceCliquePathDecomposition [Finite V] {G : SimpleGraph V}
    (hG : IsIntervalGraph G) :
    ∃ B : Fin (2 * Nat.card V + 1) → Set V, IsNiceCliquePathDecomposition G B := by
  obtain ⟨_, _, hCPD⟩ := hG.exists_isCliquePathDecomposition
  exact hCPD.exists_isNiceCliquePathDecomposition

end Characterization

end Papers.arxiv_2602_00644
