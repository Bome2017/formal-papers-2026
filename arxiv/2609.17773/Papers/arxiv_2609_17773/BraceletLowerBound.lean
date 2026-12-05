module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sammy Luo, Zixuan Xu, "Generalized short
   monochromatic odd cycles", arXiv:2609.17773, https://arxiv.org/abs/2609.17773. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17773.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# The Bracelet Graph $B_{r,n}$

This module formalizes the bracelet graph $B_{r,n}$ from Sammy Luo and Zixuan Xu,
"Generalized Short Monochromatic Odd Cycles" (`arXiv:2609.17773`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_17773.braceletAdj`, `Papers.arxiv_2609_17773.braceletGraph`:
  the bracelet graph $B_{r,n}$ on `Fin (r * n + 1)`.
- `Papers.arxiv_2609_17773.braceletGraph_adj_zero_iff`,
  `Papers.arxiv_2609_17773.braceletGraph_adj_of_block`,
  `Papers.arxiv_2609_17773.braceletGraph_adj_ne_zero_cases`:
  neighbor, block, and shift characterizations of edges in $B_{r,n}$.
- `Papers.arxiv_2609_17773.braceletGraph_two_iso_cycleGraph`,
  `Papers.arxiv_2609_17773.braceletGraph_one_iso_top`:
  isomorphisms $B_{2,n} \simeq C_{2n+1}$ and $B_{r,1} \simeq K_{r+1}$.
- `Papers.arxiv_2609_17773.not_colorable_braceletGraph`,
  `Papers.arxiv_2609_17773.colorable_braceletGraph_erase`,
  `Papers.arxiv_2609_17773.chromaticNumber_braceletGraph`:
  $\chi(B_{r,n}) = r + 1$ and $r$-colorability after removing any single vertex.
- `Papers.arxiv_2609_17773.le_diam_of_hom_braceletGraph`:
  any connected finite-diameter graph with chromatic number at least $r + 1$ mapping
  homomorphically into $B_{r,n}$ has diameter at least $n$.
-/

public section

namespace Papers.arxiv_2609_17773

section BraceletGraph

private lemma set_pair_eq_iff {x y a b : ℕ} (hxy : x ≠ y) :
    ({x, y} : Set ℕ) = {a, b} ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  constructor
  · intro h
    have hx : x ∈ ({a, b} : Set ℕ) := h ▸ by simp
    have hy : y ∈ ({a, b} : Set ℕ) := h ▸ by simp
    rcases hx with rfl | rfl <;> rcases hy with hy | hy
    · exact absurd hy.symm hxy
    · exact Or.inl ⟨rfl, hy⟩
    · exact Or.inr ⟨rfl, hy⟩
    · exact absurd hy.symm hxy
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [rfl; exact Set.pair_comm _ _]

/-- Adjacency predicate for the bracelet graph $B_{r,n}$ on `Fin (r * n + 1)`: distinct vertices
`u` and `v` are adjacent iff either `{u.1, v.1} = {0, r * n}` or they both lie in the same block
`[m * r, (m + 1) * r]` (for some `m < n`) without being the two endpoints
`{m * r, (m + 1) * r}`. -/
def braceletAdj (r n : ℕ) (u v : Fin (r * n + 1)) : Prop :=
  u ≠ v ∧ (({u.1, v.1} : Set ℕ) = {0, r * n} ∨
    ∃ m < n, m * r ≤ u.1 ∧ u.1 ≤ (m + 1) * r ∧
      m * r ≤ v.1 ∧ v.1 ≤ (m + 1) * r ∧
      ({u.1, v.1} : Set ℕ) ≠ {m * r, (m + 1) * r})

/-- Definitional unfolding of `braceletAdj`. -/
theorem braceletAdj_def (r n : ℕ) (u v : Fin (r * n + 1)) :
    braceletAdj r n u v = (u ≠ v ∧ (({u.1, v.1} : Set ℕ) = {0, r * n} ∨
      ∃ m < n, m * r ≤ u.1 ∧ u.1 ≤ (m + 1) * r ∧
        m * r ≤ v.1 ∧ v.1 ≤ (m + 1) * r ∧
        ({u.1, v.1} : Set ℕ) ≠ {m * r, (m + 1) * r})) := by rfl

/-- Arithmetic characterization of `braceletAdj`. -/
theorem braceletAdj_iff {r n : ℕ} {u v : Fin (r * n + 1)} :
    braceletAdj r n u v ↔ u.1 ≠ v.1 ∧
      ((u.1 = 0 ∧ v.1 = r * n ∨ u.1 = r * n ∧ v.1 = 0) ∨
        ∃ m < n, m * r ≤ u.1 ∧ u.1 ≤ (m + 1) * r ∧
          m * r ≤ v.1 ∧ v.1 ≤ (m + 1) * r ∧
          ¬ (u.1 = m * r ∧ v.1 = (m + 1) * r ∨ u.1 = (m + 1) * r ∧ v.1 = m * r)) := by
  rw [braceletAdj_def, ne_eq, Fin.ext_iff]
  refine and_congr_right fun hne ↦ ?_
  rw [set_pair_eq_iff hne]
  refine or_congr_right (exists_congr fun m ↦ and_congr_right fun _ ↦ ?_)
  simp [set_pair_eq_iff hne]

/-- Symmetry of `braceletAdj`. -/
theorem braceletAdj_symm (r n : ℕ) : Std.Symm (braceletAdj r n) := by
  refine ⟨fun u v h ↦ ?_⟩
  rw [braceletAdj_iff] at h ⊢
  rcases h with ⟨hne, (⟨h0, hrn⟩ | ⟨hrn, h0⟩) | ⟨m, hm, hu1, hu2, hv1, hv2, hnot⟩⟩
  · exact ⟨hne.symm, Or.inl (Or.inr ⟨hrn, h0⟩)⟩
  · exact ⟨hne.symm, Or.inl (Or.inl ⟨h0, hrn⟩)⟩
  · exact ⟨hne.symm, Or.inr ⟨m, hm, hv1, hv2, hu1, hu2, fun h' ↦ hnot (by tauto)⟩⟩

/-- Irreflexivity of `braceletAdj`. -/
theorem braceletAdj_loopless (r n : ℕ) : Std.Irrefl (braceletAdj r n) :=
  ⟨fun _ h ↦ h.1 rfl⟩

/-- The bracelet graph $B_{r,n}$ on `Fin (r * n + 1)`, obtained from the odd cycle $C_{2n+1}$ by
blowing up each odd-indexed vertex into a clique $K_{r-1}$. -/
def braceletGraph (r n : ℕ) : SimpleGraph (Fin (r * n + 1)) where
  Adj := braceletAdj r n
  symm := braceletAdj_symm r n
  loopless := braceletAdj_loopless r n

/-- Definitional unfolding of `braceletGraph`. -/
theorem braceletGraph_def (r n : ℕ) :
    braceletGraph r n =
      { Adj := braceletAdj r n
        symm := braceletAdj_symm r n
        loopless := braceletAdj_loopless r n } := by rfl

/-- Adjacency in `braceletGraph r n` is `braceletAdj r n`. -/
@[simp]
theorem braceletGraph_adj (r n : ℕ) (u v : Fin (r * n + 1)) :
    (braceletGraph r n).Adj u v ↔ braceletAdj r n u v := Iff.rfl

/-- Characterization of neighbors of the root vertex `0` in `braceletGraph r n`. -/
theorem braceletGraph_adj_zero_iff {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n)
    (v : Fin (r * n + 1)) :
    (braceletGraph r n).Adj 0 v ↔ (1 ≤ v.1 ∧ v.1 < r) ∨ v.1 = r * n := by
  rw [braceletGraph_adj, braceletAdj_iff]
  have hrn : 0 < r * n := Nat.mul_pos (by omega) hn
  constructor
  · rintro ⟨hne, (⟨_, hvn⟩ | ⟨hrn0, _⟩) | ⟨m, _, hm1, _, _, hv2, hnot⟩⟩
    · exact Or.inr hvn
    · exact absurd hrn0 hrn.ne
    · have hm0 : m = 0 := by
        by_contra h
        have : r ≤ m * r := Nat.le_mul_of_pos_left r (Nat.pos_of_ne_zero h)
        simp only [Fin.val_zero] at hm1; omega
      subst hm0
      simp only [Fin.val_zero, zero_mul, zero_add, one_mul] at hne hv2 hnot
      exact Or.inl ⟨by omega, lt_of_le_of_ne hv2 fun hvr ↦ hnot (Or.inl ⟨trivial, hvr⟩)⟩
  · rintro (⟨hv1, hvr⟩ | hvn)
    · refine ⟨by simp; omega, Or.inr ⟨0, hn, by simp, by simp, by simp, by simpa using hvr.le,
        fun h ↦ by simp at h; omega⟩⟩
    · exact ⟨by simp [hvn]; omega, Or.inl (Or.inl ⟨rfl, hvn⟩)⟩

/-- Characterization of neighbors of the end vertex `Fin.last (r * n)` in `braceletGraph r n`. -/
theorem braceletGraph_adj_last_iff {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n)
    (v : Fin (r * n + 1)) :
    (braceletGraph r n).Adj (Fin.last (r * n)) v ↔
      v.1 = 0 ∨ ((n - 1) * r < v.1 ∧ v.1 < r * n) := by
  rw [braceletGraph_adj, braceletAdj_iff]
  have hrn : 0 < r * n := Nat.mul_pos (by omega) hn
  have hpred : (n - 1 + 1) * r = r * n := by rw [Nat.sub_add_cancel hn, Nat.mul_comm]
  constructor
  · rintro ⟨hne, (⟨h0, _⟩ | ⟨_, hv0⟩) | ⟨m, hm, _, hm2, hv1, hv2, hnot⟩⟩
    · simp only [Fin.val_last] at h0; exact absurd h0.symm hrn.ne
    · exact Or.inl hv0
    · simp only [Fin.val_last] at hne hm2 hnot
      have hm_eq : m + 1 = n := by
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt hm) with hlt | heq
        · have := Nat.mul_le_mul_right r hlt
          rw [Nat.succ_mul] at this; rw [Nat.mul_comm r n] at hm2; omega
        · exact heq
      have hm_pred : m = n - 1 := by omega
      rw [hm_pred] at hv1 hv2 hnot; rw [hpred] at hv2 hnot
      exact Or.inr ⟨lt_of_le_of_ne hv1 fun hvl ↦ hnot (Or.inr ⟨rfl, hvl.symm⟩),
        lt_of_le_of_ne hv2 hne.symm⟩
  · rintro (hv0 | ⟨hv1, hv2⟩)
    · exact ⟨by simp [hv0]; omega, Or.inl (Or.inr ⟨Fin.val_last _, hv0⟩)⟩
    · refine ⟨by simp; omega, Or.inr ⟨n - 1, Nat.sub_lt hn Nat.one_pos, ?_⟩⟩
      have hle_rn : (n - 1) * r ≤ r * n := by
        rw [Nat.mul_comm r n]; exact Nat.mul_le_mul_right r (Nat.sub_le n 1)
      simp only [Fin.val_last, hpred]
      exact ⟨hle_rn, le_rfl, hv1.le, hv2.le, fun h ↦ by omega⟩

/-- The two extreme vertices `0` and `r * n` are adjacent in `braceletGraph r n`. -/
theorem braceletGraph_adj_of_ends {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n)
    {u v : Fin (r * n + 1)} (h : (u.1 = 0 ∧ v.1 = r * n) ∨ (u.1 = r * n ∧ v.1 = 0)) :
    (braceletGraph r n).Adj u v := by
  rw [braceletGraph_adj, braceletAdj_iff]
  have hrn : 0 < r * n := Nat.mul_pos (by omega) hn
  exact ⟨by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega, Or.inl h⟩

/-- Sufficient condition for adjacency within a single block `[m * r, (m + 1) * r]`. -/
theorem braceletGraph_adj_of_block {r n : ℕ} {u v : Fin (r * n + 1)} {m : ℕ}
    (hm : m < n) (hne : u ≠ v)
    (hu1 : m * r ≤ u.1) (hu2 : u.1 ≤ (m + 1) * r)
    (hv1 : m * r ≤ v.1) (hv2 : v.1 ≤ (m + 1) * r)
    (hnot : ¬ (u.1 = m * r ∧ v.1 = (m + 1) * r ∨ u.1 = (m + 1) * r ∧ v.1 = m * r)) :
    (braceletGraph r n).Adj u v := by
  rw [braceletGraph_adj, braceletAdj_iff]
  exact ⟨Fin.val_ne_of_ne hne, Or.inr ⟨m, hm, hu1, hu2, hv1, hv2, hnot⟩⟩

/-- Any vertex strictly in the interior of block `m` is adjacent to any distinct vertex in the
closed block `[m * r, (m + 1) * r]`. -/
theorem braceletGraph_adj_of_block_interior {r n : ℕ} {u v : Fin (r * n + 1)} {m : ℕ}
    (hm : m < n) (hne : u ≠ v)
    (hu1 : m * r < u.1) (hu2 : u.1 < (m + 1) * r)
    (hv1 : m * r ≤ v.1) (hv2 : v.1 ≤ (m + 1) * r) :
    (braceletGraph r n).Adj u v :=
  braceletGraph_adj_of_block hm hne hu1.le hu2.le hv1 hv2 (fun h ↦ by omega)

/-- The left endpoint `m * r` of block `m` is adjacent to every strictly interior vertex of
block `m`. -/
theorem braceletGraph_adj_of_block_left {r n : ℕ} {u v : Fin (r * n + 1)} {m : ℕ}
    (hm : m < n) (hu : u.1 = m * r) (hv1 : m * r < v.1) (hv2 : v.1 < (m + 1) * r) :
    (braceletGraph r n).Adj u v :=
  (braceletGraph_adj_of_block_interior hm (Fin.ne_of_val_ne (by omega))
    hv1 hv2 (by omega) (by omega)).symm

/-- The right endpoint `(m + 1) * r` of block `m` is adjacent to every strictly interior vertex
of block `m`. -/
theorem braceletGraph_adj_of_block_right {r n : ℕ} {u v : Fin (r * n + 1)} {m : ℕ}
    (hm : m < n) (hu : u.1 = (m + 1) * r) (hv1 : m * r < v.1) (hv2 : v.1 < (m + 1) * r) :
    (braceletGraph r n).Adj u v :=
  (braceletGraph_adj_of_block_interior hm (Fin.ne_of_val_ne (by omega))
    hv1 hv2 (by omega) (by omega)).symm

/-- Adjacency characterization for two nonzero vertices in `braceletGraph r n`. -/
theorem braceletGraph_adj_iff_of_ne_zero {r n : ℕ} {u v : Fin (r * n + 1)}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    (braceletGraph r n).Adj u v ↔
      u ≠ v ∧ ∃ m < n, m * r ≤ u.1 ∧ u.1 ≤ (m + 1) * r ∧
        m * r ≤ v.1 ∧ v.1 ≤ (m + 1) * r ∧
        ¬ (u.1 = m * r ∧ v.1 = (m + 1) * r ∨ u.1 = (m + 1) * r ∧ v.1 = m * r) := by
  rw [braceletGraph_adj, braceletAdj_iff]
  have hu0 : u.1 ≠ 0 := Fin.val_ne_of_ne hu
  have hv0 : v.1 ≠ 0 := Fin.val_ne_of_ne hv
  exact ⟨fun ⟨hne, h⟩ ↦ match h with
    | Or.inl (Or.inl ⟨h', _⟩) => absurd h' hu0
    | Or.inl (Or.inr ⟨_, h'⟩) => absurd h' hv0
    | Or.inr h' => ⟨Fin.ne_of_val_ne hne, h'⟩,
    fun ⟨hne, h⟩ ↦ ⟨Fin.val_ne_of_ne hne, Or.inr h⟩⟩

/-- Structural 5-case decomposition of an edge between two nonzero vertices in
`braceletGraph r n`. -/
theorem braceletGraph_adj_ne_zero_cases {r n : ℕ} {u v : Fin (r * n + 1)}
    (hu : u ≠ 0) (hv : v ≠ 0) (hadj : (braceletGraph r n).Adj u v) :
    ∃ m < n,
      (m * r < u.1 ∧ u.1 < (m + 1) * r ∧ m * r < v.1 ∧ v.1 < (m + 1) * r ∧ u ≠ v) ∨
      (u.1 = m * r ∧ m * r < v.1 ∧ v.1 < (m + 1) * r) ∨
      (m * r < u.1 ∧ u.1 < (m + 1) * r ∧ v.1 = m * r) ∨
      (u.1 = (m + 1) * r ∧ m * r < v.1 ∧ v.1 < (m + 1) * r) ∨
      (m * r < u.1 ∧ u.1 < (m + 1) * r ∧ v.1 = (m + 1) * r) := by
  rw [braceletGraph_adj_iff_of_ne_zero hu hv] at hadj
  rcases hadj with ⟨hne, m, hm, hu1, hu2, hv1, hv2, hnot⟩
  refine ⟨m, hm, ?_⟩
  by_cases hul : u.1 = m * r
  · exact Or.inr (Or.inl ⟨hul, lt_of_le_of_ne hv1 fun h ↦ hne (Fin.ext (hul.trans h)),
      lt_of_le_of_ne hv2 fun h ↦ hnot (Or.inl ⟨hul, h⟩)⟩)
  · by_cases hur : u.1 = (m + 1) * r
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hur,
        lt_of_le_of_ne hv1 fun h ↦ hnot (Or.inr ⟨hur, h.symm⟩),
        lt_of_le_of_ne hv2 fun h ↦ hne (Fin.ext (hur.trans h.symm))⟩)))
    · by_cases hvl : v.1 = m * r
      · exact Or.inr (Or.inr (Or.inl ⟨lt_of_le_of_ne hu1 (Ne.symm hul),
          lt_of_le_of_ne hu2 hur, hvl⟩))
      · by_cases hvr : v.1 = (m + 1) * r
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨lt_of_le_of_ne hu1 (Ne.symm hul),
            lt_of_le_of_ne hu2 hur, hvr⟩)))
        · exact Or.inl ⟨lt_of_le_of_ne hu1 (Ne.symm hul), lt_of_le_of_ne hu2 hur,
            lt_of_le_of_ne hv1 (Ne.symm hvl), lt_of_le_of_ne hv2 hvr, hne⟩

/-- Shifting two nonzero adjacent vertices of `braceletGraph r n` forward by `r` preserves
adjacency into `braceletGraph r (n + 1)`. -/
theorem braceletGraph_adj_shift {r n : ℕ} {u v : Fin (r * n + 1)}
    {u' v' : Fin (r * (n + 1) + 1)} (hu : u ≠ 0) (hv : v ≠ 0)
    (hu' : u'.1 = u.1 + r) (hv' : v'.1 = v.1 + r)
    (hadj : (braceletGraph r n).Adj u v) :
    (braceletGraph r (n + 1)).Adj u' v' := by
  rw [braceletGraph_adj_iff_of_ne_zero hu hv] at hadj
  rcases hadj with ⟨hne, m, hm, hu1, hu2, hv1, hv2, hnot⟩
  refine braceletGraph_adj_of_block (Nat.succ_lt_succ hm) (Fin.ne_of_val_ne (by omega))
    ?_ ?_ ?_ ?_ ?_ <;> · simp only [Nat.succ_mul] at *; omega

/-- For `r = 2`, the bracelet graph $B_{2,n}$ is isomorphic to the odd cycle $C_{2n+1}$. -/
def braceletGraph_two_iso_cycleGraph (n : ℕ) :
    braceletGraph 2 n ≃g SimpleGraph.cycleGraph (2 * n + 1) where
  toEquiv := Equiv.refl (Fin (2 * n + 1))
  map_rel_iff' {u v} := by
    rw [Equiv.refl_apply, Equiv.refl_apply, SimpleGraph.cycleGraph_adj',
      braceletGraph_adj, braceletAdj_iff]
    constructor
    · rintro (h | h)
      · have hne' : u.1 ≠ v.1 := Fin.val_ne_of_ne fun heq ↦ by subst heq; simp at h
        rcases Nat.lt_or_ge v.1 u.1 with hvu | huv
        · rw [Fin.sub_val_of_le (Fin.le_def.mpr hvu.le)] at h
          refine ⟨hne', Or.inr ⟨v.1 / 2, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> omega
        · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (lt_of_le_of_ne huv hne'))] at h
          exact ⟨hne', Or.inl (Or.inl ⟨by omega, by omega⟩)⟩
      · have hne' : u.1 ≠ v.1 := Fin.val_ne_of_ne fun heq ↦ by subst heq; simp at h
        rcases Nat.lt_or_ge u.1 v.1 with huv | hvu
        · rw [Fin.sub_val_of_le (Fin.le_def.mpr huv.le)] at h
          refine ⟨hne', Or.inr ⟨u.1 / 2, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> omega
        · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (lt_of_le_of_ne hvu hne'.symm))] at h
          exact ⟨hne', Or.inl (Or.inr ⟨by omega, by omega⟩)⟩
    · rintro ⟨hne, (⟨h0, h2n⟩ | ⟨h2n, h0⟩) | ⟨m, hm, hu1, hu2, hv1, hv2, hnot⟩⟩
      · left; rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega)), h0, h2n]; omega
      · right; rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega)), h0, h2n]; omega
      · rcases Nat.lt_or_ge u.1 v.1 with huv | huv
        · right; rw [Fin.sub_val_of_le (Fin.le_def.mpr huv.le)]; omega
        · left; rw [Fin.sub_val_of_le (Fin.le_def.mpr huv)]; omega

/-- Application of `braceletGraph_two_iso_cycleGraph` is the identity on `Fin (2 * n + 1)`. -/
@[simp]
theorem braceletGraph_two_iso_cycleGraph_apply (n : ℕ) (x : Fin (2 * n + 1)) :
    braceletGraph_two_iso_cycleGraph n x = x := by
  simp [braceletGraph_two_iso_cycleGraph]

/-- Inverse application of `braceletGraph_two_iso_cycleGraph` is the identity on
`Fin (2 * n + 1)`. -/
@[simp]
theorem braceletGraph_two_iso_cycleGraph_symm_apply (n : ℕ) (x : Fin (2 * n + 1)) :
    (braceletGraph_two_iso_cycleGraph n).symm x = x := by
  simp [braceletGraph_two_iso_cycleGraph]

/-- For `n = 1`, the bracelet graph $B_{r,1}$ is isomorphic to the complete graph $K_{r+1}$. -/
def braceletGraph_one_iso_top (r : ℕ) :
    braceletGraph r 1 ≃g (⊤ : SimpleGraph (Fin (r + 1))) where
  toEquiv := finCongr (by rw [mul_one])
  map_rel_iff' {u v} := by
    simp only [finCongr_apply, SimpleGraph.top_adj, ne_eq, Fin.ext_iff,
      Fin.val_cast, braceletGraph_adj, braceletAdj_iff]
    refine ⟨fun hne ↦ ⟨hne, ?_⟩, fun h ↦ h.1⟩
    by_cases hpair : u.1 = 0 ∧ v.1 = r ∨ u.1 = r ∧ v.1 = 0
    · exact Or.inl (by simpa [mul_one] using hpair)
    · refine Or.inr ⟨0, Nat.one_pos, by simp, ?_, by simp, ?_, ?_⟩
      · have := u.isLt; omega
      · have := v.isLt; omega
      · simpa using hpair

/-- `braceletGraph_one_iso_top` preserves underlying `Fin` values. -/
@[simp]
theorem braceletGraph_one_iso_top_val (r : ℕ) (x : Fin (r * 1 + 1)) :
    (braceletGraph_one_iso_top r x).1 = x.1 := by
  simp [braceletGraph_one_iso_top]

/-- The inverse of `braceletGraph_one_iso_top` preserves underlying `Fin` values. -/
@[simp]
theorem braceletGraph_one_iso_top_symm_val (r : ℕ) (x : Fin (r + 1)) :
    ((braceletGraph_one_iso_top r).symm x).1 = x.1 := by
  simp [braceletGraph_one_iso_top]

/-- For `2 ≤ r` and `1 ≤ n`, the bracelet graph $B_{r,n}$ is not `r`-colorable. -/
theorem not_colorable_braceletGraph {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) :
    ¬ (braceletGraph r n).Colorable r := by
  rintro ⟨C⟩
  have hstep : ∀ m (hm : m < n),
      C ⟨m * r, by
          have := Nat.mul_le_mul_right r hm; rw [Nat.succ_mul] at this
          rw [Nat.mul_comm r n]; omega⟩ =
      C ⟨(m + 1) * r, by
          have := Nat.mul_le_mul_right r (show m + 1 ≤ n by omega)
          rw [Nat.mul_comm r n]; omega⟩ := by
    intro m hm
    have hmn : (m + 1) * r ≤ r * n := by
      have := Nat.mul_le_mul_right r hm; rwa [Nat.mul_comm n r] at this
    have hsr : (m + 1) * r = m * r + r := Nat.succ_mul m r
    let f₁ : Fin r → Fin r := fun j ↦ C ⟨m * r + j.1, by have := j.isLt; omega⟩
    let f₂ : Fin r → Fin r := fun j ↦
      if j.1 = 0 then C ⟨(m + 1) * r, by omega⟩
      else C ⟨m * r + j.1, by have := j.isLt; omega⟩
    have hf₁_inj : Function.Injective f₁ := by
      intro a b hab; by_contra hne; apply C.valid _ hab
      refine braceletGraph_adj_of_block hm (by simp [Fin.ext_iff] at hne ⊢; omega)
        ?_ ?_ ?_ ?_ ?_ <;> (dsimp only; have := a.isLt; have := b.isLt; omega)
    have hf₂_inj : Function.Injective f₂ := by
      intro a b hab; by_contra hne
      have hne' : a.1 ≠ b.1 := Fin.val_ne_of_ne hne
      rcases eq_or_ne a.1 0 with ha | ha <;> rcases eq_or_ne b.1 0 with hb | hb
      · exact absurd (ha.trans hb.symm) hne'
      · simp only [f₂, ha, ↓reduceIte, hb] at hab; apply C.valid _ hab
        refine braceletGraph_adj_of_block_right hm rfl ?_ ?_ <;>
          (dsimp only; have := b.isLt; omega)
      · simp only [f₂, ha, ↓reduceIte, hb] at hab; apply C.valid _ hab
        refine (braceletGraph_adj_of_block_right hm rfl ?_ ?_).symm <;>
          (dsimp only; have := a.isLt; omega)
      · simp only [f₂, ha, ↓reduceIte, hb] at hab; apply C.valid _ hab
        refine braceletGraph_adj_of_block_interior hm
          (Fin.ne_of_val_ne (by dsimp only; omega)) ?_ ?_ ?_ ?_ <;>
          (dsimp only; have := a.isLt; have := b.isLt; omega)
    obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.mp hf₂_inj) (f₁ ⟨0, by omega⟩)
    by_cases hj0 : j.1 = 0
    · simpa [f₁, f₂, hj0] using hj.symm
    · have hfj : f₁ j = f₁ ⟨0, by omega⟩ := by simpa [f₂, hj0] using hj
      exact absurd (congrArg Fin.val (hf₁_inj hfj)) hj0
  have hchain : ∀ m (hm : m ≤ n), C ⟨0, Nat.zero_lt_succ _⟩ =
      C ⟨m * r, by have := Nat.mul_le_mul_right r hm; rw [Nat.mul_comm r n]; omega⟩ := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih => exact (ih (Nat.le_of_succ_le hm)).trans (hstep m hm)
  have hadj : (braceletGraph r n).Adj ⟨0, Nat.zero_lt_succ _⟩ ⟨r * n, Nat.lt_succ_self _⟩ :=
    braceletGraph_adj_of_ends hr hn (Or.inl ⟨rfl, rfl⟩)
  exact C.valid hadj (by simpa [Nat.mul_comm] using hchain n le_rfl)

private lemma div_mod_eq_of_mem_open_block {r w m : ℕ} (hr : 0 < r)
    (hw1 : m * r < w) (hw2 : w < (m + 1) * r) :
    w / r = m ∧ w % r = w - m * r ∧ 1 ≤ w % r ∧ w % r < r := by
  let a := w - m * r
  have hsr : (m + 1) * r = m * r + r := Nat.succ_mul m r
  have hrm : r * m = m * r := Nat.mul_comm r m
  have ha2 : a < r := by omega
  have hwa : w = a + r * m := by omega
  have hdiv : w / r = m := by
    rw [hwa, Nat.add_mul_div_left a m hr, Nat.div_eq_of_lt ha2, zero_add]
  have hmod : w % r = a := by
    rw [hwa, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha2]
  exact ⟨hdiv, hmod, by omega, by omega⟩

private lemma block_adj_lt_cases {r n m : ℕ} {u v : Fin (r * n + 1)}
    (huv : u.1 < v.1) (hu1 : m * r ≤ u.1) (hv2 : v.1 ≤ (m + 1) * r)
    (hnot : ¬ (u.1 = m * r ∧ v.1 = (m + 1) * r ∨ u.1 = (m + 1) * r ∧ v.1 = m * r)) :
    (m * r < u.1 ∧ u.1 < (m + 1) * r ∧ m * r < v.1 ∧ v.1 < (m + 1) * r) ∨
    (u.1 = m * r ∧ m * r < v.1 ∧ v.1 < (m + 1) * r) ∨
    (m * r < u.1 ∧ u.1 < (m + 1) * r ∧ v.1 = (m + 1) * r) := by
  by_cases hu : u.1 = m * r <;> by_cases hv : v.1 = (m + 1) * r
  · exact absurd (Or.inl ⟨hu, hv⟩) hnot
  · exact Or.inr (Or.inl ⟨hu, by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega, hv⟩)
  · exact Or.inl ⟨by omega, by omega, by omega, by omega⟩

/-- Deleting any single vertex from $B_{r,n}$ (for `2 ≤ r`) leaves an `r`-colorable graph. -/
theorem colorable_braceletGraph_erase {r n : ℕ} (hr : 2 ≤ r) (x : Fin (r * n + 1)) :
    ((braceletGraph r n).induce {y | y ≠ x}).Colorable r := by
  let j : ℕ := x.1 / r
  let c : ℕ := x.1 % r
  have hrpos : 0 < r := by omega
  have hjc : x.1 = j * r + c := (Nat.div_add_mod' x.1 r).symm
  have hc_lt : c < r := Nat.mod_lt x.1 hrpos
  have hj_le_n : j ≤ n := by
    rw [Nat.div_le_iff_le_mul_add_pred hrpos]; have := x.isLt; omega
  by_cases hc0 : c = 0
  · have hjc0 : x.1 = j * r := by omega
    let col : {y : Fin (r * n + 1) // y ≠ x} → Fin r := fun y ↦
      let m := y.1.1 / r; let a := y.1.1 % r
      if a = 0 then if m < j then ⟨0, hrpos⟩ else ⟨1, by omega⟩
      else if m < j then ⟨a, Nat.mod_lt _ hrpos⟩
      else if a = 1 then ⟨0, hrpos⟩ else ⟨a, Nat.mod_lt _ hrpos⟩
    refine ⟨SimpleGraph.Coloring.mk col ?_⟩
    intro y z hadj hcol
    wlog hyz : y.1.1 < z.1.1 generalizing y z
    · exact this hadj.symm hcol.symm
        (lt_of_le_of_ne (Nat.not_lt.mp hyz) (fun h ↦ hadj.ne (Subtype.ext (Fin.ext h.symm))))
    rw [SimpleGraph.induce_adj, braceletGraph_adj, braceletAdj_iff] at hadj
    have hcol_val : (col y).1 = (col z).1 := congrArg Fin.val hcol
    have hmod_zero : ∀ w : {w : Fin (r * n + 1) // w ≠ x}, ∀ k : ℕ, w.1.1 = k * r →
        (col w).1 = if k < j then 0 else 1 := fun w k hw ↦ by
      have hd : w.1.1 / r = k := by rw [hw, Nat.mul_div_left k hrpos]
      have hmd : w.1.1 % r = 0 := by rw [hw, Nat.mul_mod_left]
      simp only [col, hd, hmd, ↓reduceIte]; split_ifs <;> rfl
    rcases hadj with ⟨_, (⟨hy0, hzn⟩ | ⟨_, hz0⟩) | ⟨m, hm, hy1, _, _, hz2, hnot⟩⟩
    · have hj_pos : 0 < j :=
        Nat.pos_of_ne_zero fun hj0 ↦ y.2 (Fin.ext (by rw [hy0, hjc0, hj0, zero_mul]))
      have hj_lt : j < n := lt_of_le_of_ne hj_le_n fun hjeq ↦
        z.2 (Fin.ext (by rw [hjc0, hjeq, hzn, Nat.mul_comm]))
      rw [hmod_zero y 0 (by simpa using hy0),
        hmod_zero z n (by simpa [Nat.mul_comm] using hzn)] at hcol_val
      simp [hj_pos, not_lt.mpr hj_lt.le] at hcol_val
    · omega
    · have hint : ∀ w : {w : Fin (r * n + 1) // w ≠ x},
          m * r < w.1.1 → w.1.1 < (m + 1) * r →
          (col w).1 = (if m < j then w.1.1 - m * r
            else if w.1.1 - m * r = 1 then 0 else w.1.1 - m * r) ∧
          (col w).1 ≠ (if m < j then 0 else 1) := by
        intro w hw1 hw2
        obtain ⟨hd, hmd, ha1, ha2⟩ := div_mod_eq_of_mem_open_block hrpos hw1 hw2
        have ha0' : w.1.1 - m * r ≠ 0 := by omega
        have hval : (col w).1 = if m < j then w.1.1 - m * r
            else if w.1.1 - m * r = 1 then 0 else w.1.1 - m * r := by
          simp only [col, hd, hmd, ha0', ↓reduceIte]; split_ifs <;> rfl
        refine ⟨hval, ?_⟩; rw [hval]; split_ifs <;> omega
      rcases block_adj_lt_cases hyz hy1 hz2 hnot with
        ⟨hy1', hy2', hz1', hz2'⟩ | ⟨hyl, hz1', hz2'⟩ | ⟨hy1', hy2', hzr⟩
      · obtain ⟨hyc, _⟩ := hint y hy1' hy2'; obtain ⟨hzc, _⟩ := hint z hz1' hz2'
        rw [hyc, hzc] at hcol_val; split_ifs at hcol_val <;> omega
      · exact (hint z hz1' hz2').2 (hcol_val.symm.trans (hmod_zero y m hyl))
      · have hzx : z.1.1 ≠ j * r := fun h ↦ z.2 (Fin.ext (h.trans hjc0.symm))
        have hzc := hmod_zero z (m + 1) hzr
        have hzeq : (if m + 1 < j then 0 else 1) = if m < j then 0 else 1 := by
          by_cases hmj : m < j
          · simp [hmj, lt_of_le_of_ne (show m + 1 ≤ j by omega) (fun h ↦ hzx (by rw [hzr, h]))]
          · simp [hmj, show ¬ m + 1 < j by omega]
        exact (hint y hy1' hy2').2 (hcol_val.trans (hzc.trans hzeq))
  · have hc_pos : 1 ≤ c := by omega
    have hj_lt_n : j < n := lt_of_le_of_ne hj_le_n fun hjeq ↦ by
      have : x.1 = r * n + c := by rw [hjc, hjeq, Nat.mul_comm]
      have := x.isLt; omega
    let col : {y : Fin (r * n + 1) // y ≠ x} → Fin r := fun y ↦
      let m := y.1.1 / r; let a := y.1.1 % r
      if a = 0 then if m ≤ j then ⟨0, hrpos⟩ else ⟨1, by omega⟩
      else if m < j then ⟨a, Nat.mod_lt _ hrpos⟩
      else if m = j then ⟨if a < c then a + 1 else a, by
        split_ifs <;> have := Nat.mod_lt y.1.1 hrpos <;> omega⟩
      else if a = 1 then ⟨0, hrpos⟩ else ⟨a, Nat.mod_lt _ hrpos⟩
    refine ⟨SimpleGraph.Coloring.mk col ?_⟩
    intro y z hadj hcol
    wlog hyz : y.1.1 < z.1.1 generalizing y z
    · exact this hadj.symm hcol.symm
        (lt_of_le_of_ne (Nat.not_lt.mp hyz) (fun h ↦ hadj.ne (Subtype.ext (Fin.ext h.symm))))
    rw [SimpleGraph.induce_adj, braceletGraph_adj, braceletAdj_iff] at hadj
    have hcol_val : (col y).1 = (col z).1 := congrArg Fin.val hcol
    have hmod_zero : ∀ w : {w : Fin (r * n + 1) // w ≠ x}, ∀ k : ℕ, w.1.1 = k * r →
        (col w).1 = if k ≤ j then 0 else 1 := fun w k hw ↦ by
      have hd : w.1.1 / r = k := by rw [hw, Nat.mul_div_left k hrpos]
      have hmd : w.1.1 % r = 0 := by rw [hw, Nat.mul_mod_left]
      simp only [col, hd, hmd, ↓reduceIte]; split_ifs <;> rfl
    rcases hadj with ⟨_, (⟨hy0, hzn⟩ | ⟨_, hz0⟩) | ⟨m, hm, hy1, _, _, hz2, hnot⟩⟩
    · rw [hmod_zero y 0 (by simpa using hy0),
        hmod_zero z n (by simpa [Nat.mul_comm] using hzn)] at hcol_val
      simp [not_le.mpr hj_lt_n] at hcol_val
    · omega
    · have hint : ∀ w : {w : Fin (r * n + 1) // w ≠ x},
          m * r < w.1.1 → w.1.1 < (m + 1) * r →
          (col w).1 = (if m < j then w.1.1 - m * r
            else if m = j then
              if w.1.1 - m * r < c then (w.1.1 - m * r) + 1 else w.1.1 - m * r
            else if w.1.1 - m * r = 1 then 0 else w.1.1 - m * r) ∧
          (col w).1 ≠ (if m ≤ j then 0 else 1) ∧
          (m = j → (col w).1 ≠ 0 ∧ (col w).1 ≠ 1) := by
        intro w hw1 hw2
        obtain ⟨hd, hmd, ha1, ha2⟩ := div_mod_eq_of_mem_open_block hrpos hw1 hw2
        have ha0' : w.1.1 - m * r ≠ 0 := by omega
        have hwx : w.1.1 ≠ j * r + c := fun h ↦ w.2 (Fin.ext (h.trans hjc.symm))
        have hval : (col w).1 = if m < j then w.1.1 - m * r
            else if m = j then
              if w.1.1 - m * r < c then (w.1.1 - m * r) + 1 else w.1.1 - m * r
            else if w.1.1 - m * r = 1 then 0 else w.1.1 - m * r := by
          simp only [col, hd, hmd, ha0', ↓reduceIte]; split_ifs <;> rfl
        refine ⟨hval, ?_, ?_⟩
        · rw [hval]
          by_cases hmj : m < j
          · simp only [hmj, ↓reduceIte, hmj.le]; omega
          · by_cases heq : m = j
            · subst heq; simp only [hmj, ↓reduceIte, le_rfl]; split_ifs <;> omega
            · simp only [hmj, heq, ↓reduceIte, show ¬ m ≤ j by omega]; split_ifs <;> omega
        · intro heq; subst heq; simp only [hval, Nat.lt_irrefl, ↓reduceIte]
          split_ifs <;> omega
      rcases block_adj_lt_cases hyz hy1 hz2 hnot with
        ⟨hy1', hy2', hz1', hz2'⟩ | ⟨hyl, hz1', hz2'⟩ | ⟨hy1', hy2', hzr⟩
      · obtain ⟨hyc, _⟩ := hint y hy1' hy2'; obtain ⟨hzc, _⟩ := hint z hz1' hz2'
        rw [hyc, hzc] at hcol_val
        have hyx : y.1.1 ≠ j * r + c := fun h ↦ y.2 (Fin.ext (h.trans hjc.symm))
        have hzx : z.1.1 ≠ j * r + c := fun h ↦ z.2 (Fin.ext (h.trans hjc.symm))
        by_cases hmj : m < j
        · simp only [hmj, ↓reduceIte] at hcol_val; omega
        · by_cases heq : m = j
          · subst heq; simp only [hmj, ↓reduceIte] at hcol_val; split_ifs at hcol_val <;> omega
          · simp only [hmj, heq, ↓reduceIte] at hcol_val; split_ifs at hcol_val <;> omega
      · exact (hint z hz1' hz2').2.1 (hcol_val.symm.trans (hmod_zero y m hyl))
      · obtain ⟨_, hnot1, hnot01⟩ := hint y hy1' hy2'
        rw [hmod_zero z (m + 1) hzr] at hcol_val
        by_cases heq : m = j
        · subst heq; simp only [show ¬ j + 1 ≤ j by omega, ↓reduceIte] at hcol_val
          exact (hnot01 rfl).2 hcol_val
        · have hiff : (m + 1 ≤ j) ↔ (m ≤ j) := by omega
          simp only [hiff] at hcol_val; exact hnot1 hcol_val

/-- The chromatic number of $B_{r,n}$ (for `2 ≤ r`, `1 ≤ n`) is `r + 1`. -/
theorem chromaticNumber_braceletGraph {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) :
    (braceletGraph r n).chromaticNumber = ((r + 1 : ℕ) : ℕ∞) := by
  rw [show ((r + 1 : ℕ) : ℕ∞) = (r : ℕ∞) + 1 by norm_cast,
    SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable]
  refine ⟨?_, not_colorable_braceletGraph hr hn⟩
  obtain ⟨C⟩ := colorable_braceletGraph_erase hr ⟨0, Nat.zero_lt_succ _⟩
  let C' : Fin (r * n + 1) → Fin (r + 1) := fun y ↦
    if hy : y = ⟨0, Nat.zero_lt_succ _⟩ then ⟨r, Nat.lt_succ_self r⟩
    else ⟨(C ⟨y, hy⟩).1, Nat.lt_succ_of_lt (C ⟨y, hy⟩).isLt⟩
  refine ⟨SimpleGraph.Coloring.mk C' ?_⟩
  intro u v hadj heq
  by_cases hu : u = ⟨0, Nat.zero_lt_succ _⟩ <;> by_cases hv : v = ⟨0, Nat.zero_lt_succ _⟩
  · exact hadj.ne (hu.trans hv.symm)
  · simp only [C', hu, hv, ↓reduceDIte] at heq
    exact absurd (congrArg (Fin.val : Fin (r + 1) → ℕ) heq).symm (C ⟨v, hv⟩).isLt.ne
  · simp only [C', hu, hv, ↓reduceDIte] at heq
    exact absurd (congrArg (Fin.val : Fin (r + 1) → ℕ) heq) (C ⟨u, hu⟩).isLt.ne
  · simp only [C', hu, hv, ↓reduceDIte] at heq
    have hval : (C ⟨u, hu⟩).1 = (C ⟨v, hv⟩).1 :=
      congrArg (Fin.val : Fin (r + 1) → ℕ) heq
    exact C.valid (SimpleGraph.induce_adj.mpr hadj) (Fin.ext hval)

private def beadCoord (r n : ℕ) (u : Fin (r * n + 1)) : Fin (2 * n + 1) :=
  ⟨2 * (u.1 / r) + if u.1 % r = 0 then 0 else 1, by
    by_cases hr : r = 0
    · subst hr; have hu0 : u.1 = 0 := by have := u.isLt; omega
      simp [hu0]
    · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
      by_cases hu : u.1 = r * n
      · rw [hu, Nat.mul_div_right n hrpos, Nat.mul_mod_right r n]; simp
      · have hult : u.1 < r * n := by have := u.isLt; omega
        have hd : u.1 / r < n := by
          rw [Nat.div_lt_iff_lt_mul hrpos]; simpa [Nat.mul_comm] using hult
        split_ifs <;> omega⟩

private lemma beadCoord_lipschitz {r n : ℕ} (hr : 2 ≤ r) {u v : Fin (r * n + 1)}
    (hadj : (braceletGraph r n).Adj u v) :
    beadCoord r n u = beadCoord r n v ∨
      (SimpleGraph.cycleGraph (2 * n + 1)).Adj (beadCoord r n u) (beadCoord r n v) := by
  wlog huv : u.1 < v.1 generalizing u v
  · rcases this hadj.symm
      (lt_of_le_of_ne (Nat.not_lt.mp huv) (Fin.val_ne_of_ne hadj.ne).symm) with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have hrpos : 0 < r := by omega
  rw [braceletGraph_adj, braceletAdj_iff] at hadj
  rcases hadj with ⟨hne, (⟨hu0, hvn⟩ | ⟨_, hv0⟩) | ⟨m, _, hu1, _, _, hv2, hnot⟩⟩
  · right
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ hne (by simp [hn0] at hu0 hvn; omega)
    have hu_val : beadCoord r n u = ⟨0, by omega⟩ := by simp [beadCoord, hu0]
    have hv_val : beadCoord r n v = ⟨2 * n, by omega⟩ := by
      simp [beadCoord, hvn, Nat.mul_div_right n hrpos, Nat.mul_mod_right r n]
    rw [hu_val, hv_val, SimpleGraph.cycleGraph_adj']; left
    have h2n : (⟨0, by omega⟩ : Fin (2 * n + 1)) < ⟨2 * n, by omega⟩ := by
      rw [Fin.lt_def]; simp; omega
    rw [Fin.coe_sub_iff_lt.mpr h2n]; simp
  · omega
  · have hopen : ∀ w : Fin (r * n + 1), m * r < w.1 → w.1 < (m + 1) * r →
        (beadCoord r n w).1 = 2 * m + 1 := fun w hw1 hw2 ↦ by
      obtain ⟨hd, _, ha1, _⟩ := div_mod_eq_of_mem_open_block hrpos hw1 hw2
      have ha0 : w.1 % r ≠ 0 := by omega
      simp [beadCoord, hd, ha0]
    have hadj_succ : ∀ a b : Fin (2 * n + 1), a.1 + 1 = b.1 →
        (SimpleGraph.cycleGraph (2 * n + 1)).Adj a b := fun a b hab ↦ by
      rw [SimpleGraph.cycleGraph_adj']; right
      rw [Fin.sub_val_of_le (Fin.le_def.mpr (by omega))]; omega
    rcases block_adj_lt_cases huv hu1 hv2 hnot with
      ⟨hu1', hu2', hv1', hv2'⟩ | ⟨hul, hv1', hv2'⟩ | ⟨hu1', hu2', hvr⟩
    · exact Or.inl (Fin.ext ((hopen u hu1' hu2').trans (hopen v hv1' hv2').symm))
    · have hu_b : (beadCoord r n u).1 = 2 * m := by
        simp [beadCoord, hul, Nat.mul_div_left m hrpos, Nat.mul_mod_left]
      have hv_b := hopen v hv1' hv2'; exact Or.inr (hadj_succ _ _ (by omega))
    · have hu_b := hopen u hu1' hu2'
      have hd : v.1 / r = m + 1 := by rw [hvr, Nat.mul_div_left (m + 1) hrpos]
      have hmd : v.1 % r = 0 := by rw [hvr, Nat.mul_mod_left]
      have hv_b : (beadCoord r n v).1 = 2 * m + 2 := by simp [beadCoord, hd, hmd]; omega
      exact Or.inr (hadj_succ _ _ (by omega))

private lemma walk_dist_le_of_lipschitz {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : V → W) (hf : ∀ {x y : V}, G.Adj x y → f x = f y ∨ G'.Adj (f x) (f y))
    {u v : V} (p : G.Walk u v) : ∃ q : G'.Walk (f u) (f v), q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨.nil, le_rfl⟩
  | @cons a b c hadj p ih =>
    obtain ⟨q, hq⟩ := ih
    rcases hf hadj with heq | hadj'
    · exact ⟨q.copy heq.symm rfl, by
        rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons]
        exact Nat.le_succ_of_le hq⟩
    · exact ⟨.cons hadj' q, by simp; omega⟩

private lemma cycleGraph_odd_le_walk_length {n : ℕ} {x : Fin (2 * n + 1)}
    (w : (SimpleGraph.cycleGraph (2 * n + 1)).Walk 0 x) :
    min x.1 (2 * n + 1 - x.1) ≤ w.length := by
  have hstep : ∀ {a b : Fin (2 * n + 1)},
      (SimpleGraph.cycleGraph (2 * n + 1)).Adj a b →
      min b.1 (2 * n + 1 - b.1) ≤ min a.1 (2 * n + 1 - a.1) + 1 := by
    intro a b hadj
    rw [SimpleGraph.cycleGraph_adj'] at hadj
    rcases hadj with h | h
    · rcases le_or_gt b a with hba | hab
      · rw [Fin.sub_val_of_le hba] at h; omega
      · rw [Fin.coe_sub_iff_lt.mpr hab] at h; omega
    · rcases le_or_gt a b with hab | hba
      · rw [Fin.sub_val_of_le hab] at h; omega
      · rw [Fin.coe_sub_iff_lt.mpr hba] at h; omega
  suffices hgen : ∀ {u v : Fin (2 * n + 1)} (p : (SimpleGraph.cycleGraph (2 * n + 1)).Walk u v),
      min v.1 (2 * n + 1 - v.1) ≤ min u.1 (2 * n + 1 - u.1) + p.length by
    simpa using hgen w
  intro u v p
  induction p with
  | nil => simp
  | @cons a b c hadj p ih => have := hstep hadj; simp only [SimpleGraph.Walk.length_cons]; omega

/-- Any connected finite-diameter graph `H` with `¬ H.Colorable r` that admits a homomorphism to
$B_{r,n}$ (for `2 ≤ r`, `1 ≤ n`) must have diameter at least `n`. -/
theorem le_diam_of_hom_braceletGraph {W : Type*} {H : SimpleGraph W} {r n : ℕ}
    (hr : 2 ≤ r) (hn : 1 ≤ n) (hconn : H.Connected) (hed : H.ediam ≠ ⊤)
    (hnc : ¬ H.Colorable r) (φ : H →g braceletGraph r n) :
    n ≤ H.diam := by
  have hsurj : Function.Surjective φ := by
    intro x; by_contra hx
    let φ' : H →g (braceletGraph r n).induce {y | y ≠ x} :=
      { toFun := fun w ↦ ⟨φ w, fun h ↦ hx ⟨w, h⟩⟩, map_rel' := fun hadj ↦ φ.map_rel hadj }
    exact hnc ((colorable_braceletGraph_erase hr x).of_hom φ')
  let u₀ : Fin (r * n + 1) := ⟨(n / 2) * r + n % 2, by
    by_cases hpar : n % 2 = 0
    · have h1 := Nat.mul_le_mul_right r (Nat.div_le_self n 2); rw [Nat.mul_comm r n]; omega
    · have h1 : (n / 2 + 1) * r ≤ n * r := Nat.mul_le_mul_right r (by omega)
      have h2 : n % 2 < 2 := Nat.mod_lt n (by omega)
      rw [Nat.succ_mul] at h1; rw [Nat.mul_comm r n]; omega⟩
  have hu₀_coord : beadCoord r n u₀ = ⟨n, by omega⟩ := by
    have hrpos : 0 < r := by omega
    have hmod_lt : n % 2 < r := by omega
    have hdiv : u₀.1 / r = n / 2 := by
      simp only [u₀]; rw [Nat.add_comm, Nat.mul_comm (n / 2) r, Nat.add_mul_div_left _ _ hrpos,
        Nat.div_eq_of_lt hmod_lt, zero_add]
    have hmod : u₀.1 % r = n % 2 := by
      simp only [u₀]; rw [Nat.add_comm, Nat.mul_comm (n / 2) r, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hmod_lt]
    have hndm := Nat.div_add_mod n 2
    have hmod2 : n % 2 < 2 := Nat.mod_lt n (by omega)
    apply Fin.ext; change 2 * (u₀.1 / r) + (if u₀.1 % r = 0 then 0 else 1) = n
    rw [hdiv, hmod]; split_ifs <;> omega
  obtain ⟨a, ha⟩ := hsurj ⟨0, Nat.zero_lt_succ _⟩
  obtain ⟨b, hb⟩ := hsurj u₀
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist a b
  let pB := p.map φ
  obtain ⟨q, hq⟩ := walk_dist_le_of_lipschitz (beadCoord r n)
    (fun hadj ↦ beadCoord_lipschitz hr hadj) pB
  have h0_coord : beadCoord r n (φ a) = 0 := by rw [ha]; simp [beadCoord]
  have hb_coord : beadCoord r n (φ b) = ⟨n, by omega⟩ := by rw [hb, hu₀_coord]
  have hlen : n ≤ q.length := by
    have hle := cycleGraph_odd_le_walk_length (q.copy h0_coord hb_coord)
    rw [SimpleGraph.Walk.length_copy] at hle
    simpa [min_eq_left (by omega : n ≤ 2 * n + 1 - n)] using hle
  have hdist : H.dist a b ≤ H.diam := SimpleGraph.dist_le_diam hed
  have hpB_len : pB.length = H.dist a b := by rw [SimpleGraph.Walk.length_map, hp]
  omega

end BraceletGraph

end Papers.arxiv_2609_17773
