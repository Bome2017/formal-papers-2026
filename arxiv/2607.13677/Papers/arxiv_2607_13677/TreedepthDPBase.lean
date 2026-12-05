module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Jun Chang, Yi-Xuan Lee, Meng-Tsung Tsai,
   "Local Certification of Vertex and Edge Connectivity", arXiv:2607.13677,
   https://arxiv.org/abs/2607.13677. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13677.ProblematicPaths
public import Papers.arxiv_2607_13677.LowTreedepth

/-!
# Dynamic Programming on Treedepth Decompositions: Base Definitions and Validity

This module provides the foundational definitions and semantic validity invariants for the
treedepth dynamic programming algorithm in Section 4.4 of Yi-Jun Chang, Yi-Xuan Lee, and
Meng-Tsung Tsai, *"Local Certification of Vertex and Edge Connectivity"* (`arXiv:2607.13677`,
`main.tex:856-1072`):

1. **Spanning-tree treedepth geometry (`SpanningTD`)**:
   `ancSet`, `descSet`, `ancAt`, `ancAtChild`, disjointness and non-adjacency across distinct
   child subtrees.
2. **Cycle patterns, intervals, state descriptors, and partial solutions**:
   `dpTau := 36 ^ 5 + 1`, `LocalAncInfo`, `CyclePattern`, `IsPatternInterval`, `patternIntervals`,
   `patternIntervals_length_le_five`, `isPatternInterval_disjoint_internal`, `IsSublistPartition`,
   `PartialSol`, `mergePartialSol`, `isNonFacialComplete`, `DPTable`, `CyclePattern.liftSucc`,
   and `CyclePattern.forgetLast`.
3. **Semantic validity (`IsValidPartialSol`, `IsValidDPTable`)**:
   `planarLocalAncInfo`, `IsValidPartialSol.toCycle_spec`, and
   `six_le_length_of_isGChordlessCycle_not_isGFacialCycle`.
-/

public section

namespace Papers.arxiv_2607_13677

open SimpleGraph

/-! ### 1. Spanning-Tree Treedepth Decomposition Geometry -/

section SpanningTreeGeometry

variable {V : Type*}

/-- A rooted spanning-tree treedepth decomposition of `H` of height at most `h` with unique root
`root`, where every non-root vertex has a parent adjacent in `H` at depth `level - 1`. -/
structure SpanningTD (H : SimpleGraph V) (h : ℕ) where
  /-- Underlying treedepth decomposition of height `≤ h`. -/
  td : TreedepthDecomp H h
  /-- Unique root of the spanning tree. -/
  root : V
  /-- The root has no parent. -/
  parent_root : td.parent root = none
  /-- The root sits at level `0`. -/
  level_root : (td.level root : ℕ) = 0
  /-- Every non-root vertex has a parent adjacent in `H` at strictly one level above it. -/
  parent_of_ne_root : ∀ v : V, v ≠ root →
    ∃ p : V, td.parent v = some p ∧ H.Adj v p ∧ (td.level p : ℕ) + 1 = td.level v

/-- Construct a `SpanningTD H (2 ^ d)` for any finite connected graph `H` of treedepth `≤ d`. -/
theorem exists_spanningTD [Finite V] {H : SimpleGraph V} {d : ℕ}
    (hconn : H.Connected) (htd : HasTreedepthLe H d) (r : V) :
    Nonempty (SpanningTD H (2 ^ d)) := by
  obtain ⟨T, hpr, hdr, hstep⟩ := exists_spanning_treedepthDecomp hconn htd r
  exact ⟨⟨T, r, hpr, hdr, hstep⟩⟩

/-- Strict ancestors `A(v)` of `v` in `S` (`main.tex:856`). -/
def SpanningTD.ancSet {H : SimpleGraph V} {h : ℕ} (S : SpanningTD H h) (v : V) : Set V :=
  {a : V | IsForestAncestor S.td.parent a v ∧ a ≠ v}

/-- Subtree `D(v)` rooted at `v` (including `v`) in `S` (`main.tex:861`). -/
def SpanningTD.descSet {H : SimpleGraph V} {h : ℕ} (S : SpanningTD H h) (v : V) : Set V :=
  {w : V | IsForestAncestor S.td.parent v w}

/-- `v` itself belongs to `D(v)`. -/
theorem SpanningTD.mem_descSet_self {H : SimpleGraph V} {h : ℕ} (S : SpanningTD H h) (v : V) :
    v ∈ S.descSet v :=
  isForestAncestor_refl S.td.parent v

/-- `A(v)` and `D(v)` are disjoint. -/
theorem SpanningTD.disjoint_ancSet_descSet {H : SimpleGraph V} {h : ℕ}
    (S : SpanningTD H h) (v : V) : Disjoint (S.ancSet v) (S.descSet v) := by
  rw [Set.disjoint_left]
  rintro x ⟨hxv, hne⟩ hvx
  exact hne (S.td.ancestor_antisymm hxv hvx)

/-- If `S.td.parent u = some v`, then `A(u) = insert v (A(v))`. -/
theorem SpanningTD.ancSet_child {H : SimpleGraph V} {h : ℕ} (S : SpanningTD H h) {u v : V}
    (hp : S.td.parent u = some v) : S.ancSet u = insert v (S.ancSet v) := by
  ext a
  simp only [ancSet, Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro ⟨hau, hne⟩
    rw [isForestAncestor_iff] at hau
    rcases Relation.ReflTransGen.cases_tail hau with rfl | ⟨p, hap, hpu⟩
    · exact (hne rfl).elim
    · have hpv : p = v := Option.some.inj (hpu.symm.trans hp)
      subst p
      by_cases hav : a = v
      · exact Or.inl hav
      · exact Or.inr ⟨isForestAncestor_iff.mpr hap, hav⟩
  · rintro (hav | ⟨hav, _⟩)
    · subst a
      refine ⟨isForestAncestor_of_parent hp, fun h ↦ ?_⟩
      have := S.td.level_parent_lt u v hp; rw [h] at this; omega
    · refine ⟨hav.trans (isForestAncestor_of_parent hp), fun h ↦ ?_⟩
      have h1 := S.td.level_parent_lt u v hp
      by_cases heq : a = u
      · subst heq
        have := S.td.ancestor_antisymm hav (isForestAncestor_of_parent hp)
        rw [this] at h1; omega
      · exact heq h

/-- Distinct children `u₁ ≠ u₂` of `v` have disjoint subtrees `D(u₁)` and `D(u₂)`. -/
theorem SpanningTD.disjoint_descSet_of_children {H : SimpleGraph V} {h : ℕ}
    (S : SpanningTD H h) {v u₁ u₂ : V}
    (h1 : S.td.parent u₁ = some v) (h2 : S.td.parent u₂ = some v) (hne : u₁ ≠ u₂) :
    Disjoint (S.descSet u₁) (S.descSet u₂) := by
  rw [Set.disjoint_left]
  intro w hw1 hw2
  obtain ⟨p₁, hp₁, _, hd₁⟩ := S.parent_of_ne_root u₁
    (fun h ↦ by rw [h, S.parent_root] at h1; simp at h1)
  obtain ⟨p₂, hp₂, _, hd₂⟩ := S.parent_of_ne_root u₂
    (fun h ↦ by rw [h, S.parent_root] at h2; simp at h2)
  have e1 : p₁ = v := Option.some.inj (hp₁.symm.trans h1)
  have e2 : p₂ = v := Option.some.inj (hp₂.symm.trans h2)
  subst e1; subst e2
  rcases S.td.ancestor_total hw1 hw2 with h12 | h21
  · have := S.td.level_lt_of_ancestor h12 hne; omega
  · have := S.td.level_lt_of_ancestor h21 hne.symm; omega

/-- No edge of `H` joins two vertices lying in subtrees of distinct children of `v`. -/
theorem SpanningTD.not_adj_of_distinct_children {H : SimpleGraph V} {h : ℕ}
    (S : SpanningTD H h) {v u₁ u₂ x y : V}
    (h1 : S.td.parent u₁ = some v) (h2 : S.td.parent u₂ = some v) (hne : u₁ ≠ u₂)
    (hx : x ∈ S.descSet u₁) (hy : y ∈ S.descSet u₂) : ¬ H.Adj x y := by
  intro hadj
  have hdisj := S.disjoint_descSet_of_children h1 h2 hne
  rcases S.td.edge_comparable hadj with hxy | hyx
  · exact Set.disjoint_left.mp hdisj (hx.trans hxy) hy
  · exact Set.disjoint_left.mp hdisj hx (hy.trans hyx)

/-- No edge of `H` joins a vertex in `D(v)` to a vertex outside `A(v) ∪ D(v)`. -/
theorem SpanningTD.adj_mem_ancSet_union_descSet {H : SimpleGraph V} {h : ℕ}
    (S : SpanningTD H h) {v x y : V} (hx : x ∈ S.descSet v) (hadj : H.Adj x y) :
    y ∈ S.ancSet v ∪ S.descSet v := by
  rcases S.td.edge_comparable hadj with hxy | hyx
  · exact Or.inr (hx.trans hxy)
  · rcases S.td.ancestor_total hx hyx with hvy | hyv
    · exact Or.inr hvy
    · by_cases hyv_eq : y = v
      · subst hyv_eq; exact Or.inr (isForestAncestor_refl _ _)
      · exact Or.inl ⟨hyv, hyv_eq⟩

/-- Every vertex of `V` is a descendant of `S.root`. -/
theorem SpanningTD.descSet_root {H : SimpleGraph V} {h : ℕ} (S : SpanningTD H h) :
    S.descSet S.root = Set.univ := by
  ext v; simp only [descSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  suffices ∀ (k : ℕ) (w : V), (S.td.level w : ℕ) ≤ k → IsForestAncestor S.td.parent S.root w from
    this (S.td.level v) v le_rfl
  intro k
  induction k with
  | zero =>
    intro w hw
    by_cases hwr : w = S.root
    · subst hwr; exact isForestAncestor_refl _ _
    · obtain ⟨_, _, _, hd⟩ := S.parent_of_ne_root w hwr; omega
  | succ k ih =>
    intro w hw
    by_cases hwr : w = S.root
    · subst hwr; exact isForestAncestor_refl _ _
    · obtain ⟨p, hp, _, hd⟩ := S.parent_of_ne_root w hwr
      exact (ih p (by omega)).trans (isForestAncestor_of_parent hp)

/-- `A(S.root) = ∅`. -/
theorem SpanningTD.ancSet_root {H : SimpleGraph V} {h : ℕ} (S : SpanningTD H h) :
    S.ancSet S.root = ∅ := by
  ext a; simp only [ancSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨har, hne⟩
  have hlt := S.td.level_lt_of_ancestor har hne
  rw [S.level_root] at hlt; omega

/-- Climb `k` parent steps upward from `v` (returning `v` if `k = 0`). -/
def SpanningTD.climb {H : SimpleGraph V} {h : ℕ} (S : SpanningTD H h) : ℕ → V → V
  | 0, v => v
  | k + 1, v =>
    match S.td.parent v with
    | none => v
    | some p => S.climb k p

/-- Exact level and ancestor property of `S.climb k v` when `k ≤ S.td.level v`. -/
theorem SpanningTD.climb_spec {H : SimpleGraph V} {h : ℕ} (S : SpanningTD H h) :
    ∀ (k : ℕ) (v : V), k ≤ (S.td.level v : ℕ) →
      IsForestAncestor S.td.parent (S.climb k v) v ∧
      (S.td.level (S.climb k v) : ℕ) + k = S.td.level v := by
  intro k
  induction k with
  | zero => intro v _; exact ⟨isForestAncestor_refl _ _, by simp [climb]⟩
  | succ k ih =>
    intro v hk
    have hvr : v ≠ S.root := fun h ↦ by rw [h, S.level_root] at hk; omega
    obtain ⟨p, hp, _, hd⟩ := S.parent_of_ne_root v hvr
    have hcl : S.climb (k + 1) v = S.climb k p := by simp [climb, hp]
    rw [hcl]
    obtain ⟨h1, h2⟩ := ih p (by omega)
    exact ⟨h1.trans (isForestAncestor_of_parent hp), by omega⟩

/-- The unique ancestor of `v` at depth `i < S.td.level v` (`ancAt S v i`). -/
def SpanningTD.ancAt {H : SimpleGraph V} {h : ℕ} (S : SpanningTD H h) (v : V)
    (i : Fin (S.td.level v)) : V :=
  S.climb ((S.td.level v : ℕ) - i.1) v

/-- `ancAt S v i` lies in `A(v)` and has level `i`. -/
theorem SpanningTD.ancAt_spec {H : SimpleGraph V} {h : ℕ} (S : SpanningTD H h) (v : V)
    (i : Fin (S.td.level v)) :
    S.ancAt v i ∈ S.ancSet v ∧ (S.td.level (S.ancAt v i) : ℕ) = i.1 := by
  obtain ⟨hanc, hlev⟩ := S.climb_spec ((S.td.level v : ℕ) - i.1) v (by omega)
  change (S.td.level (S.ancAt v i) : ℕ) + ((S.td.level v : ℕ) - i.1) = S.td.level v at hlev
  have hi := i.2
  refine ⟨⟨hanc, fun heq ↦ ?_⟩, by omega⟩
  rw [heq] at hlev; omega

/-- `ancAt S v` is injective. -/
theorem SpanningTD.ancAt_injective {H : SimpleGraph V} {h : ℕ} (S : SpanningTD H h) (v : V) :
    Function.Injective (S.ancAt v) := by
  intro i j hij
  have hi := (S.ancAt_spec v i).2
  have hj := (S.ancAt_spec v j).2
  exact Fin.ext (by rw [← hi, hij, hj])

/-- Every ancestor `a ∈ A(v)` equals `S.ancAt v ⟨S.td.level a, _⟩`. -/
theorem SpanningTD.ancAt_of_mem_ancSet {H : SimpleGraph V} {h : ℕ} (S : SpanningTD H h)
    {v a : V} (ha : a ∈ S.ancSet v) :
    ∃ i : Fin (S.td.level v), S.ancAt v i = a := by
  have hlt := S.td.level_lt_of_ancestor ha.1 ha.2
  refine ⟨⟨S.td.level a, hlt⟩, ?_⟩
  have hsp := S.ancAt_spec v ⟨S.td.level a, hlt⟩
  have hsp2 : (S.td.level (S.ancAt v ⟨S.td.level a, hlt⟩) : ℕ) = S.td.level a := hsp.2
  rcases S.td.ancestor_total hsp.1.1 ha.1 with h1 | h2
  · by_contra hne
    have := S.td.level_lt_of_ancestor h1 hne; omega
  · by_contra hne
    have := S.td.level_lt_of_ancestor h2 (Ne.symm hne); omega

/-- The range of `S.ancAt v` is `S.ancSet v`. -/
theorem SpanningTD.range_ancAt {H : SimpleGraph V} {h : ℕ} (S : SpanningTD H h) (v : V) :
    Set.range (S.ancAt v) = S.ancSet v := by
  ext a
  constructor
  · rintro ⟨i, rfl⟩; exact (S.ancAt_spec v i).1
  · intro ha; exact S.ancAt_of_mem_ancSet ha

/-- For any child `u` of `v` (`S.td.parent u = some v`), `ancAt S u` extends `ancAt S v` by `v` at
the top index `S.td.level v`. -/
theorem SpanningTD.ancAt_child_eq {H : SimpleGraph V} {h : ℕ} (S : SpanningTD H h) {u v : V}
    (hp : S.td.parent u = some v) (i : Fin (S.td.level u)) :
    S.ancAt u i =
      if hi : i.1 < (S.td.level v : ℕ) then S.ancAt v ⟨i.1, hi⟩ else v := by
  obtain ⟨p, hp', _, hdep⟩ := S.parent_of_ne_root u
    (fun h ↦ by rw [h, S.parent_root] at hp; simp at hp)
  have hpv : p = v := Option.some.inj (hp'.symm.trans hp)
  subst p
  have hsp := S.ancAt_spec u i
  split_ifs with hi
  · have hspv := S.ancAt_spec v ⟨i.1, hi⟩
    have hspv2 : (S.td.level (S.ancAt v ⟨i.1, hi⟩) : ℕ) = i.1 := hspv.2
    have hancv : IsForestAncestor S.td.parent (S.ancAt v ⟨i.1, hi⟩) u :=
      hspv.1.1.trans (isForestAncestor_of_parent hp)
    rcases S.td.ancestor_total hsp.1.1 hancv with h1 | h2
    · by_contra hne
      have := S.td.level_lt_of_ancestor h1 hne; have := hsp.2; omega
    · by_contra hne
      have := S.td.level_lt_of_ancestor h2 (Ne.symm hne); have := hsp.2; omega
  · have hancv : IsForestAncestor S.td.parent v u := isForestAncestor_of_parent hp
    rcases S.td.ancestor_total hsp.1.1 hancv with h1 | h2
    · by_contra hne
      have := S.td.level_lt_of_ancestor h1 hne; have := hsp.2; omega
    · by_contra hne
      have := S.td.level_lt_of_ancestor h2 (Ne.symm hne); have := hsp.2; omega

/-- The ordered boundary map `ancAtChild S v : Fin (S.td.level v + 1) → V` shared by all children
of `v` (mapping `i < level v` to `S.ancAt v i` and `level v` to `v`). -/
def SpanningTD.ancAtChild {H : SimpleGraph V} {h : ℕ} (S : SpanningTD H h) (v : V)
    (i : Fin ((S.td.level v : ℕ) + 1)) : V :=
  if hi : i.1 < (S.td.level v : ℕ) then S.ancAt v ⟨i.1, hi⟩ else v

/-- Evaluation formula for `SpanningTD.ancAtChild`. -/
theorem SpanningTD.ancAtChild_eq {H : SimpleGraph V} {h : ℕ} (S : SpanningTD H h) (v : V)
    (i : Fin ((S.td.level v : ℕ) + 1)) :
    S.ancAtChild v i = if hi : i.1 < (S.td.level v : ℕ) then S.ancAt v ⟨i.1, hi⟩ else v := by
  rfl

/-- `ancAtChild S v` is injective. -/
theorem SpanningTD.ancAtChild_injective {H : SimpleGraph V} {h : ℕ} (S : SpanningTD H h) (v : V) :
    Function.Injective (S.ancAtChild v) := by
  intro i j hij
  dsimp only [ancAtChild] at hij
  by_cases hi : i.1 < (S.td.level v : ℕ) <;> by_cases hj : j.1 < (S.td.level v : ℕ)
  · simp only [dite_eq_left_of_eq_true (eq_true hi), dite_eq_left_of_eq_true (eq_true hj)] at hij
    exact Fin.ext (by simpa using congrArg Fin.val (S.ancAt_injective v hij))
  · simp only [dite_eq_left_of_eq_true (eq_true hi), dite_eq_right_of_eq_false (eq_false hj)] at hij
    exact ((S.ancAt_spec v ⟨i.1, hi⟩).1.2 hij).elim
  · simp only [dite_eq_right_of_eq_false (eq_false hi), dite_eq_left_of_eq_true (eq_true hj)] at hij
    exact ((S.ancAt_spec v ⟨j.1, hj⟩).1.2 hij.symm).elim
  · exact Fin.ext (by omega)

/-- The range of `ancAtChild S v` is `insert v (A(v))`. -/
theorem SpanningTD.range_ancAtChild {H : SimpleGraph V} {h : ℕ} (S : SpanningTD H h) (v : V) :
    Set.range (S.ancAtChild v) = insert v (S.ancSet v) := by
  ext a
  simp only [Set.mem_range, Set.mem_insert_iff]
  constructor
  · rintro ⟨i, rfl⟩
    dsimp only [ancAtChild]; split_ifs with hi
    · exact Or.inr (S.ancAt_spec v ⟨i.1, hi⟩).1
    · exact Or.inl rfl
  · rintro (hav | ha)
    · subst a; exact ⟨⟨S.td.level v, Nat.lt_succ_self _⟩, by simp [ancAtChild]⟩
    · obtain ⟨i, hi⟩ := S.ancAt_of_mem_ancSet ha
      exact ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, by simp [ancAtChild, i.2, hi]⟩

/-- For every non-root `w ∈ D(v)` with `w ≠ v`, there exists a unique child `u` of `v` such that
`w ∈ D(u)`. -/
theorem SpanningTD.mem_descSet_iff_eq_or_child {H : SimpleGraph V} {h : ℕ}
    (S : SpanningTD H h) (v w : V) :
    w ∈ S.descSet v ↔ w = v ∨ ∃ u : V, S.td.parent u = some v ∧ w ∈ S.descSet u := by
  constructor
  · intro hw
    by_cases hwv : w = v
    · exact Or.inl hwv
    · right
      have hlt := S.td.level_lt_of_ancestor hw (Ne.symm hwv)
      let u := S.climb ((S.td.level w : ℕ) - ((S.td.level v : ℕ) + 1)) w
      obtain ⟨huw, hulev⟩ := S.climb_spec ((S.td.level w : ℕ) - ((S.td.level v : ℕ) + 1)) w
        (by omega)
      change (S.td.level u : ℕ) + ((S.td.level w : ℕ) - ((S.td.level v : ℕ) + 1)) =
        S.td.level w at hulev
      have hur : u ≠ S.root := fun h ↦ by rw [h, S.level_root] at hulev; omega
      obtain ⟨p, hp, _, hplev⟩ := S.parent_of_ne_root u hur
      have hp_anc_w : IsForestAncestor S.td.parent p w :=
        (isForestAncestor_of_parent hp).trans huw
      have hpv : p = v := by
        rcases S.td.ancestor_total hp_anc_w hw with h1 | h2
        · by_contra hne; have := S.td.level_lt_of_ancestor h1 hne; omega
        · by_contra hne; have := S.td.level_lt_of_ancestor h2 (Ne.symm hne); omega
      subst p
      exact ⟨u, hp, huw⟩
  · rintro (hwv | ⟨u, hp, hwu⟩)
    · subst w; exact S.mem_descSet_self v
    · exact (isForestAncestor_of_parent hp).trans hwu

end SpanningTreeGeometry

/-! ### 2. Cycle Patterns, Intervals, State Descriptors, and Partial Solutions -/

section DPDefinitions

/-- Modular cancellation helper: if `(a + d) % m = (b + d) % m` and `0 < m`, then
`a % m = b % m`. -/
theorem mod_eq_of_add_mod_eq {a b d m : ℕ} (hm : 0 < m)
    (h : (a + d) % m = (b + d) % m) : a % m = b % m := by
  have hz : ((a % m : ℤ) - (b % m : ℤ)) % (m : ℤ) = 0 := by
    have h1z : ((a : ℤ) + d) % (m : ℤ) = ((b : ℤ) + d) % (m : ℤ) := by exact_mod_cast h
    have h2z := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h1z
    rw [show (a : ℤ) + d - (b + d) = a - b by ring] at h2z
    rw [Int.sub_emod, Int.emod_emod, Int.emod_emod, ← Int.sub_emod]
    exact h2z
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hz
  have hlt1 : (a % m : ℤ) < m := by exact_mod_cast Nat.mod_lt a hm
  have hlt2 : (b % m : ℤ) < m := by exact_mod_cast Nat.mod_lt b hm
  have hge1 : (0 : ℤ) ≤ a % m := Int.natCast_nonneg _
  have hge2 : (0 : ℤ) ≤ b % m := Int.natCast_nonneg _
  have hq0 : q = 0 := by nlinarith
  subst hq0; omega

/-- Two sublists of a `Nodup` list with identical membership are equal. -/
theorem eq_of_sublist_of_mem_iff {α : Type*} {L L₁ L₂ : List α} (hnd : L.Nodup)
    (h1 : L₁.Sublist L) (h2 : L₂.Sublist L) (hmem : ∀ x, x ∈ L₁ ↔ x ∈ L₂) : L₁ = L₂ := by
  induction L generalizing L₁ L₂ with
  | nil =>
    rw [List.sublist_nil.mp h1, List.sublist_nil.mp h2]
  | cons hd tl ih =>
    obtain ⟨hnot, hnd_tl⟩ := List.nodup_cons.mp hnd
    cases h1 with
    | cons _ h1' =>
      cases h2 with
      | cons _ h2' => exact ih hnd_tl h1' h2' hmem
      | cons_cons _ h2' =>
        have hhd : hd ∈ L₁ := (hmem hd).mpr List.mem_cons_self
        exact (hnot (h1'.subset hhd)).elim
    | cons_cons _ h1' =>
      cases h2 with
      | cons _ h2' =>
        have hhd : hd ∈ L₂ := (hmem hd).mp List.mem_cons_self
        exact (hnot (h2'.subset hhd)).elim
      | cons_cons _ h2' =>
        congr 1
        refine ih hnd_tl h1' h2' fun x ↦ ?_
        have hx := hmem x
        simp only [List.mem_cons] at hx
        constructor
        · intro hx1
          rcases hx.mp (Or.inr hx1) with rfl | hx2
          · exact (hnot (h1'.subset hx1)).elim
          · exact hx2
        · intro hx2
          rcases hx.mpr (Or.inr hx2) with rfl | hx1
          · exact (hnot (h2'.subset hx2)).elim
          · exact hx1

/-- Injectivity of `some`-slot indices when `(L.filterMap id).Nodup`. -/
theorem slot_getElem_inj_of_filterMap_nodup {α : Type*} {L : List (Option α)}
    (hL : (L.filterMap id).Nodup) {i j : ℕ} (hi : i < L.length) (hj : j < L.length) {y : α}
    (hyi : L[i]?.join = some y) (hyj : L[j]?.join = some y) : i = j := by
  induction L generalizing i j with
  | nil => simp at hi
  | cons hd tl ih =>
    simp only [List.length_cons] at hi hj
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getElem?_cons_zero, Option.join_some] at hyi
        simp only [List.getElem?_cons_succ] at hyj
        subst hyi
        simp only [List.filterMap_cons, id_eq, List.nodup_cons] at hL
        have hmem : y ∈ tl.filterMap id := by
          rw [List.mem_filterMap]
          refine ⟨some y, ?_, rfl⟩
          rw [List.getElem?_eq_getElem (by omega)] at hyj
          cases h : tl[j]'(by omega) with
          | none => simp [h] at hyj
          | some z =>
            simp only [h, Option.join_some, Option.some.injEq] at hyj
            rw [← hyj, ← h]; exact List.getElem_mem _
        exact (hL.1 hmem).elim
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.join_some] at hyj
        simp only [List.getElem?_cons_succ] at hyi
        subst hyj
        simp only [List.filterMap_cons, id_eq, List.nodup_cons] at hL
        have hmem : y ∈ tl.filterMap id := by
          rw [List.mem_filterMap]
          refine ⟨some y, ?_, rfl⟩
          rw [List.getElem?_eq_getElem (by omega)] at hyi
          cases h : tl[i]'(by omega) with
          | none => simp [h] at hyi
          | some z =>
            simp only [h, Option.join_some, Option.some.injEq] at hyi
            rw [← hyi, ← h]; exact List.getElem_mem _
        exact (hL.1 hmem).elim
      | succ j =>
        simp only [List.getElem?_cons_succ] at hyi hyj
        have hL' : (tl.filterMap id).Nodup := by
          cases hd with
          | none => simpa only [List.filterMap_cons, id_eq] using hL
          | some _ =>
            exact (List.nodup_cons.mp (by simpa only [List.filterMap_cons, id_eq] using hL)).2
        exact congrArg Nat.succ (ih hL' (by omega) (by omega) hyi hyj)

/-- Truncation threshold `τ := 36^5 + 1` (`main.tex:892`). -/
def dpTau : ℕ := 36 ^ 5 + 1

/-- Semantic value of `dpTau`. -/
theorem dpTau_eq : dpTau = 36 ^ 5 + 1 := by rfl

/-- Local ancestor knowledge available at a vertex of depth `t` (`anc : Fin t → α`):
vertex/face classification, radial adjacency, `G`-adjacency, and for each `G`-edge `s(u, w)` the
`≤ 2` faces incident to `s(u, w)`. -/
structure LocalAncInfo (α : Type*) (t : ℕ) where
  /-- Boundary vertices (e.g., `ancAt S v` or `ancAtChild S v`). -/
  anc : Fin t → α
  /-- `true` for vertices of `G`, `false` for faces of `M`. -/
  isVert : α → Bool
  /-- Radial adjacency on boundary pairs. -/
  adjRad : Fin t → Fin t → Bool
  /-- `G`-adjacency on boundary pairs. -/
  adjG : Fin t → Fin t → Bool
  /-- For boundary pairs `(i, j)` with `adjG i j = true`, the list (`≤ 2`) of faces incident to
  edge `s(anc i, anc j)`; empty otherwise. -/
  edgeFaces : Fin t → Fin t → List α

/-- Compute `StepCand` for a boundary vertex-pair `(i, j)` and a face `f : α` from
`LocalAncInfo`. -/
def LocalAncInfo.stepCand {α : Type*} [DecidableEq α] {t : ℕ} (info : LocalAncInfo α t)
    (i j : Fin t) (f : α) : List α :=
  if info.adjG i j && f ∈ info.edgeFaces i j then info.edgeFaces i j else [f]

/-- Evaluation formula for `LocalAncInfo.stepCand`. -/
theorem LocalAncInfo.stepCand_eq {α : Type*} [DecidableEq α] {t : ℕ} (info : LocalAncInfo α t)
    (i j : Fin t) (f : α) :
    info.stepCand i j f =
      if info.adjG i j && f ∈ info.edgeFaces i j then info.edgeFaces i j else [f] := by
  rfl

/-- A **cycle pattern** at boundary size `t` (`main.tex:899-909`): a cyclic list `seq` of length
`m ∈ {6, 8, 10}` over `Option (Fin t)` where every boundary index `some i` appears at most once. -/
@[ext]
structure CyclePattern (t : ℕ) where
  /-- Underlying cyclic sequence of boundary indices (`some i`) or placeholders (`none` for `⊥`). -/
  seq : List (Option (Fin t))
  /-- Valid cycle length `m ∈ {6, 8, 10}`. -/
  len_valid : seq.length = 6 ∨ seq.length = 8 ∨ seq.length = 10
  /-- Every boundary index appears at most once. -/
  nodup_some : ∀ (a b : Fin seq.length) (i : Fin t),
    seq[a.1] = some i → seq[b.1] = some i → a = b
deriving DecidableEq

/-- The length `m ∈ {6, 8, 10}` of a cycle pattern. -/
abbrev CyclePattern.len {t : ℕ} (π : CyclePattern t) : ℕ := π.seq.length

/-- Length projection equation for `CyclePattern.len`. -/
theorem CyclePattern.len_eq_length {t : ℕ} (π : CyclePattern t) :
    π.len = π.seq.length :=
  rfl

/-- `CyclePattern.len` is at least `6` and at most `10`. -/
theorem CyclePattern.len_bounds {t : ℕ} (π : CyclePattern t) :
    6 ≤ π.len ∧ π.len ≤ 10 := by
  rcases π.len_valid with h | h | h <;> simp [CyclePattern.len, h]

/-- Predicate characterizing an **interval** `(p, len)` of a cycle pattern `π` (`main.tex:911-924`):
`p < m`, `2 ≤ len < m`, `π[p]` and `π[(p + len) % m]` are `some`, and all strictly intermediate
entries `π[(p + k) % m]` (`0 < k < len`) are `none`. -/
def IsPatternInterval {t : ℕ} (π : CyclePattern t) (I : ℕ × ℕ) : Prop :=
  I.1 < π.len ∧ 2 ≤ I.2 ∧ I.2 < π.len ∧
  (π.seq[I.1]?.join).isSome ∧
  (π.seq[(I.1 + I.2) % π.len]?.join).isSome ∧
  ∀ k < I.2, 0 < k → π.seq[(I.1 + k) % π.len]?.join = none

/-- Characterization of `IsPatternInterval`. -/
theorem isPatternInterval_iff {t : ℕ} (π : CyclePattern t) (I : ℕ × ℕ) :
    IsPatternInterval π I ↔
      I.1 < π.len ∧ 2 ≤ I.2 ∧ I.2 < π.len ∧
      (π.seq[I.1]?.join).isSome ∧
      (π.seq[(I.1 + I.2) % π.len]?.join).isSome ∧
      ∀ k < I.2, 0 < k → π.seq[(I.1 + k) % π.len]?.join = none := by
  rfl

/-- Decidability of `IsPatternInterval`. -/
instance instDecidableIsPatternInterval {t : ℕ} (π : CyclePattern t) (I : ℕ × ℕ) :
    Decidable (IsPatternInterval π I) :=
  decidable_of_iff _ (isPatternInterval_iff π I).symm

/-- Canonical ordered list of all intervals of `π` (`ℐ(π)` in `main.tex:924`). -/
def patternIntervals {t : ℕ} (π : CyclePattern t) : List (ℕ × ℕ) :=
  ((List.range π.len).flatMap fun p ↦ (List.range π.len).map fun l ↦ (p, l)).filter
    (fun I ↦ decide (IsPatternInterval π I))

/-- Membership in `patternIntervals π` is equivalent to `IsPatternInterval π I`. -/
theorem mem_patternIntervals_iff {t : ℕ} (π : CyclePattern t) {I : ℕ × ℕ} :
    I ∈ patternIntervals π ↔ IsPatternInterval π I := by
  simp only [patternIntervals, List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map,
    decide_eq_true_eq, and_iff_right_iff_imp]
  intro hI
  exact ⟨I.1, hI.1, I.2, hI.2.2.1, rfl⟩

/-- `patternIntervals π` has no duplicates. -/
theorem patternIntervals_nodup {t : ℕ} (π : CyclePattern t) : (patternIntervals π).Nodup := by
  apply List.Nodup.filter
  rw [List.nodup_flatMap]
  refine ⟨fun p _ ↦ List.Nodup.map (fun _ _ h ↦ (Prod.mk.inj h).2) List.nodup_range, ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne fun p₁ _ p₂ _ hne ↦ ?_
  intro I h1 h2
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
  obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
  exact hne (Prod.mk.inj heq).1.symm

/-- Whether position `k < π.len` is an internal position of interval `I = (p, l)`. -/
def isInternalSlotOf (m : ℕ) (I : ℕ × ℕ) (k : ℕ) : Bool :=
  (List.range I.2).any fun step ↦ decide (0 < step ∧ (I.1 + step) % m = k)

/-- Semantic characterization of `isInternalSlotOf`. -/
theorem isInternalSlotOf_eq_true {m : ℕ} {I : ℕ × ℕ} {k : ℕ} :
    isInternalSlotOf m I k = true ↔
      ∃ step : ℕ, 0 < step ∧ step < I.2 ∧ (I.1 + step) % m = k := by
  simp only [isInternalSlotOf, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  exact ⟨fun ⟨s, h1, h2, h3⟩ ↦ ⟨s, h2, h1, h3⟩, fun ⟨s, h1, h2, h3⟩ ↦ ⟨s, h2, h1, h3⟩⟩

/-- Distinct intervals of `π` have disjoint internal slots. -/
theorem isPatternInterval_disjoint_internal {t : ℕ} {π : CyclePattern t}
    {I₁ I₂ : ℕ × ℕ} (h1 : I₁ ∈ patternIntervals π) (h2 : I₂ ∈ patternIntervals π) (hne : I₁ ≠ I₂)
    {k : ℕ} (h1k : isInternalSlotOf π.len I₁ k = true) :
    isInternalSlotOf π.len I₂ k = false := by
  have hm := π.len_bounds
  by_contra h2k
  have h2t : isInternalSlotOf π.len I₂ k = true := by
    cases h : isInternalSlotOf π.len I₂ k <;> simp_all
  obtain ⟨s₁, hs₁0, hs₁l, hk₁⟩ := isInternalSlotOf_eq_true.mp h1k
  obtain ⟨s₂, hs₂0, hs₂l, hk₂⟩ := isInternalSlotOf_eq_true.mp h2t
  have sp1 := (mem_patternIntervals_iff π).mp h1
  have sp2 := (mem_patternIntervals_iff π).mp h2
  have hwalk : ∀ d : ℕ, d ≤ s₁ → d ≤ s₂ →
      (I₁.1 + (s₁ - d)) % π.len = (I₂.1 + (s₂ - d)) % π.len := fun d hd1 hd2 ↦
    mod_eq_of_add_mod_eq (by omega) (by
      rw [show I₁.1 + (s₁ - d) + d = I₁.1 + s₁ by omega,
        show I₂.1 + (s₂ - d) + d = I₂.1 + s₂ by omega, hk₁, hk₂])
  have hs_eq : s₁ = s₂ := by
    by_contra hnes
    rcases lt_or_gt_of_ne hnes with hlt | hgt
    · have hw := hwalk s₁ le_rfl (le_of_lt hlt)
      simp only [Nat.sub_self, Nat.add_zero, Nat.mod_eq_of_lt sp1.1] at hw
      have hnone := sp2.2.2.2.2.2 (s₂ - s₁) (by omega) (by omega)
      rw [← hw] at hnone
      have hsm := sp1.2.2.2.1; rw [hnone] at hsm; simp at hsm
    · have hw := hwalk s₂ (le_of_lt hgt) le_rfl
      simp only [Nat.sub_self, Nat.add_zero, Nat.mod_eq_of_lt sp2.1] at hw
      have hnone := sp1.2.2.2.2.2 (s₁ - s₂) (by omega) (by omega)
      rw [hw] at hnone
      have hsm := sp2.2.2.2.1; rw [hnone] at hsm; simp at hsm
  subst hs_eq
  have hp_eq : I₁.1 = I₂.1 := by
    simpa [Nat.mod_eq_of_lt sp1.1, Nat.mod_eq_of_lt sp2.1] using hwalk s₁ le_rfl le_rfl
  have hl_eq : I₁.2 = I₂.2 := by
    by_contra hnel
    rcases lt_or_gt_of_ne hnel with hlt | hgt
    · have hnone := sp2.2.2.2.2.2 I₁.2 hlt (by omega)
      rw [← hp_eq] at hnone; have hsm := sp1.2.2.2.2.1; rw [hnone] at hsm; simp at hsm
    · have hnone := sp1.2.2.2.2.2 I₂.2 hgt (by omega)
      rw [hp_eq] at hnone; have hsm := sp2.2.2.2.2.1; rw [hnone] at hsm; simp at hsm
  exact hne (Prod.ext hp_eq hl_eq)

/-- Every `CyclePattern t` has at most `5` intervals (`main.tex:1189-1190`). -/
theorem patternIntervals_length_le_five {t : ℕ} (π : CyclePattern t) :
    (patternIntervals π).length ≤ 5 := by
  have hm := π.len_bounds
  let own : (ℕ × ℕ) → Finset (Fin π.len) := fun I ↦
    if h : I.1 < π.len then
      {⟨I.1, h⟩, ⟨(I.1 + 1) % π.len, Nat.mod_lt _ (by omega)⟩}
    else ∅
  have hown_card : ∀ I ∈ patternIntervals π, (own I).card = 2 := by
    intro I hI
    have hspec := (mem_patternIntervals_iff π).mp hI
    simp only [own, dite_eq_left_of_eq_true (eq_true hspec.1)]
    apply Finset.card_pair
    intro heq
    have hval : I.1 = (I.1 + 1) % π.len := by simpa using congrArg Fin.val heq
    have hI1 := hspec.1
    by_cases hlt : I.1 + 1 < π.len
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · rw [show I.1 + 1 = π.len by omega, Nat.mod_self] at hval; omega
  have hown_disj : ∀ I₁ ∈ patternIntervals π, ∀ I₂ ∈ patternIntervals π,
      I₁ ≠ I₂ → Disjoint (own I₁) (own I₂) := by
    intro I₁ h1 I₂ h2 hne
    have s1 := (mem_patternIntervals_iff π).mp h1
    have s2 := (mem_patternIntervals_iff π).mp h2
    have hl1 := s1.2.1; have hl2 := s2.2.1
    simp only [own, dite_eq_left_of_eq_true (eq_true s1.1),
      dite_eq_left_of_eq_true (eq_true s2.1)]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    have hnone1 : π.seq[(I₁.1 + 1) % π.len]?.join = none := s1.2.2.2.2.2 1 (by omega) (by omega)
    have hnone2 : π.seq[(I₂.1 + 1) % π.len]?.join = none := s2.2.2.2.2.2 1 (by omega) (by omega)
    have hsome1 : (π.seq[I₁.1]?.join).isSome := s1.2.2.2.1
    have hsome2 : (π.seq[I₂.1]?.join).isSome := s2.2.2.2.1
    rcases hx1 with rfl | rfl <;> rcases hx2 with heq | heq
    · have hp : I₁.1 = I₂.1 := by simpa using congrArg Fin.val heq
      have h1int : isInternalSlotOf π.len I₁ ((I₁.1 + 1) % π.len) = true :=
        isInternalSlotOf_eq_true.mpr ⟨1, by omega, by omega, rfl⟩
      have h2int : isInternalSlotOf π.len I₂ ((I₁.1 + 1) % π.len) = true :=
        isInternalSlotOf_eq_true.mpr ⟨1, by omega, by omega, by rw [hp]⟩
      rw [isPatternInterval_disjoint_internal h1 h2 hne h1int] at h2int; simp at h2int
    · have hv : I₁.1 = (I₂.1 + 1) % π.len := by simpa using congrArg Fin.val heq
      rw [hv, hnone2] at hsome1; simp at hsome1
    · have hv : (I₁.1 + 1) % π.len = I₂.1 := by simpa using congrArg Fin.val heq
      rw [← hv, hnone1] at hsome2; simp at hsome2
    · have hv : (I₁.1 + 1) % π.len = (I₂.1 + 1) % π.len := by simpa using congrArg Fin.val heq
      have h1int : isInternalSlotOf π.len I₁ ((I₁.1 + 1) % π.len) = true :=
        isInternalSlotOf_eq_true.mpr ⟨1, by omega, by omega, rfl⟩
      have h2int : isInternalSlotOf π.len I₂ ((I₁.1 + 1) % π.len) = true :=
        isInternalSlotOf_eq_true.mpr ⟨1, by omega, by omega, hv.symm⟩
      rw [isPatternInterval_disjoint_internal h1 h2 hne h1int] at h2int; simp at h2int
  let IF : Finset (ℕ × ℕ) := (patternIntervals π).toFinset
  have hsum : 2 * IF.card ≤ π.len := by
    have hdisj_set : (IF : Set (ℕ × ℕ)).PairwiseDisjoint own := fun a ha b hb hne ↦
      hown_disj a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) hne
    have hbu := Finset.card_biUnion hdisj_set
    have hle : (IF.biUnion own).card ≤ (Finset.univ : Finset (Fin π.len)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at hle
    calc 2 * IF.card
        = ∑ _I ∈ IF, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ I ∈ IF, (own I).card :=
          Finset.sum_congr rfl fun I hI ↦ (hown_card I (List.mem_toFinset.mp hI)).symm
      _ = (IF.biUnion own).card := hbu.symm
      _ ≤ π.len := hle
  have hlen_eq : (patternIntervals π).length = IF.card :=
    (List.toFinset_card_of_nodup (patternIntervals_nodup π)).symm
  omega

/-- Sublist partition of a canonical interval list `J` into complementary sublists `J₁` and `J₂`. -/
structure IsSublistPartition (J J₁ J₂ : List (ℕ × ℕ)) : Prop where
  /-- First part is a sublist of `J`. -/
  sub₁ : J₁.Sublist J
  /-- Second part is a sublist of `J`. -/
  sub₂ : J₂.Sublist J
  /-- Every interval in `J` belongs to `J₁` or `J₂`. -/
  mem_iff : ∀ I, I ∈ J ↔ I ∈ J₁ ∨ I ∈ J₂
  /-- The two parts are disjoint. -/
  disj : ∀ I, I ∈ J₁ → I ∉ J₂

/-- A **partial solution** for a pattern `π` (over node carrier `α`, polymorphic for both
`V ⊕ Face M` and `ℕ`):
- `slot` has length `π.len` and records the vertex/face occupying each realized position;
- `tripleCands` has length `π.len` and records `StepCand` (`≤ 2` faces) for every realized
  consecutive `(G-vertex, face, G-vertex)` triple starting at position `k`. -/
@[ext]
structure PartialSol (α : Type*) where
  /-- Realized nodes at each cyclic position (`none` if unrealized). -/
  slot : List (Option α)
  /-- Candidate face sets (`≤ 2` elements) for each realized `(u, f, w)` triple starting at `k`. -/
  tripleCands : List (Option (List α))
deriving DecidableEq

/-- Map a `PartialSol α` along a function `f : α → β`. -/
def PartialSol.map {α β : Type*} (f : α → β) (Q : PartialSol α) : PartialSol β :=
  ⟨Q.slot.map (Option.map f), Q.tripleCands.map (Option.map (List.map f))⟩

/-- Slot projection of `PartialSol.map`. -/
@[simp] theorem PartialSol.map_slot {α β : Type*} (f : α → β) (Q : PartialSol α) :
    (Q.map f).slot = Q.slot.map (Option.map f) := by rfl

/-- Triple-candidate projection of `PartialSol.map`. -/
@[simp] theorem PartialSol.map_tripleCands {α β : Type*} (f : α → β) (Q : PartialSol α) :
    (Q.map f).tripleCands = Q.tripleCands.map (Option.map (List.map f)) := by rfl

/-- `PartialSol.map f` is injective whenever `f` is injective. -/
theorem PartialSol.map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (PartialSol.map f) := by
  intro Q₁ Q₂ h
  have h1 : Q₁.slot.map (Option.map f) = Q₂.slot.map (Option.map f) :=
    congrArg PartialSol.slot h
  have h2 : Q₁.tripleCands.map (Option.map (List.map f)) =
      Q₂.tripleCands.map (Option.map (List.map f)) :=
    congrArg PartialSol.tripleCands h
  exact PartialSol.ext
    (List.map_injective_iff.mpr (Option.map_injective hf) h1)
    (List.map_injective_iff.mpr (Option.map_injective (List.map_injective_iff.mpr hf)) h2)

/-- Extract the subpath of `Q` realizing interval `I = (p, l)` (a list of length `l + 1`). -/
def PartialSol.intervalPath {α : Type*} (Q : PartialSol α) (I : ℕ × ℕ) : List (Option α) :=
  (List.range (I.2 + 1)).map fun s ↦ (Q.slot[(I.1 + s) % Q.slot.length]?).join

/-- Evaluation formula for `PartialSol.intervalPath`. -/
theorem PartialSol.intervalPath_eq {α : Type*} (Q : PartialSol α) (I : ℕ × ℕ) :
    Q.intervalPath I = (List.range (I.2 + 1)).map fun s ↦
      (Q.slot[(I.1 + s) % Q.slot.length]?).join := by
  rfl

/-- Merge two `PartialSol`s for disjoint interval subsets `J'` and `J''` of the same pattern `π`.
Any newly formed `(G-vertex, face, G-vertex)` triple across `J'` and `J''` has non-adjacent
endpoints in `G` (different child subtrees), so its `StepCand` is `[f]`. -/
def mergePartialSol {α : Type*} {t : ℕ} (info : LocalAncInfo α t)
    (Q₁ Q₂ : PartialSol α) : PartialSol α :=
  let m := Q₁.slot.length
  let slot := (List.range m).map fun k ↦
    match Q₁.slot[k]?.join with
    | some x => some x
    | none => Q₂.slot[k]?.join
  let tripleCands := (List.range m).map fun k ↦
    match Q₁.tripleCands[k]?.join with
    | some S => some S
    | none =>
      match Q₂.tripleCands[k]?.join with
      | some S => some S
      | none =>
        match slot[k]?.join, slot[(k + 1) % m]?.join, slot[(k + 2) % m]?.join with
        | some u, some f, some w =>
          if info.isVert u && !info.isVert f && info.isVert w then some [f] else none
        | _, _, _ => none
  ⟨slot, tripleCands⟩

/-- Slot list of `mergePartialSol`. -/
theorem mergePartialSol_slot {α : Type*} {t : ℕ} (info : LocalAncInfo α t)
    (Q₁ Q₂ : PartialSol α) :
    (mergePartialSol info Q₁ Q₂).slot = (List.range Q₁.slot.length).map fun k ↦
      match Q₁.slot[k]?.join with | some x => some x | none => Q₂.slot[k]?.join := by
  rfl

/-- Triple-candidate list of `mergePartialSol`. -/
theorem mergePartialSol_tripleCands {α : Type*} {t : ℕ} (info : LocalAncInfo α t)
    (Q₁ Q₂ : PartialSol α) :
    (mergePartialSol info Q₁ Q₂).tripleCands = (List.range Q₁.slot.length).map fun k ↦
      match Q₁.tripleCands[k]?.join with
      | some S => some S
      | none =>
        match Q₂.tripleCands[k]?.join with
        | some S => some S
        | none =>
          match (mergePartialSol info Q₁ Q₂).slot[k]?.join,
              (mergePartialSol info Q₁ Q₂).slot[(k + 1) % Q₁.slot.length]?.join,
              (mergePartialSol info Q₁ Q₂).slot[(k + 2) % Q₁.slot.length]?.join with
          | some u, some f, some w =>
            if info.isVert u && !info.isVert f && info.isVert w then some [f] else none
          | _, _, _ => none := by
  rfl

/-- Test whether a complete cycle `Q` (all slots `some`) is non-`G`-facial using `Q.tripleCands`:
true iff NO face `g` belongs to every `some S` in `Q.tripleCands`. -/
def isNonFacialComplete {α : Type*} [DecidableEq α] (Q : PartialSol α) : Bool :=
  let cands := Q.tripleCands.filterMap id
  match cands with
  | [] => false
  | S₀ :: rest => !(S₀.any fun g ↦ rest.all fun S ↦ g ∈ S)

/-- Evaluation formula for `isNonFacialComplete`. -/
theorem isNonFacialComplete_eq {α : Type*} [DecidableEq α] (Q : PartialSol α) :
    isNonFacialComplete Q =
      match Q.tripleCands.filterMap id with
      | [] => false
      | S₀ :: rest => !(S₀.any fun g ↦ rest.all fun S ↦ g ∈ S) := by
  rfl

/-- A **state descriptor** at boundary size `t`: a pattern `π` and a sublist `J` of
`patternIntervals π`. -/
abbrev StateDesc (t : ℕ) := CyclePattern t × List (ℕ × ℕ)

/-- A **DP table** at boundary size `t` (`main.tex:980-993`):
for each state descriptor `(π, J)`, a list of at most `dpTau` distinct `PartialSol α`s, together
with the minimum capped cycle length `ell ≤ 10`. -/
structure DPTable (α : Type*) (t : ℕ) where
  /-- Stored partial solutions per state descriptor `(π, J)`. -/
  entries : StateDesc t → List (PartialSol α)
  /-- Shortest (capped at `10`) `G`-chordless non-`G`-facial cycle length found so far. -/
  ell : ℕ

/-- Map a `DPTable α t` along `f : α → β`. -/
def DPTable.map {α β : Type*} {t : ℕ} (f : α → β) (T : DPTable α t) : DPTable β t :=
  ⟨fun sd ↦ (T.entries sd).map (PartialSol.map f), T.ell⟩

/-- Entries projection of `DPTable.map`. -/
@[simp] theorem DPTable.map_entries {α β : Type*} {t : ℕ} (f : α → β) (T : DPTable α t)
    (sd : StateDesc t) : (T.map f).entries sd = (T.entries sd).map (PartialSol.map f) := by rfl

/-- Minimum-length projection of `DPTable.map`. -/
@[simp] theorem DPTable.map_ell {α β : Type*} {t : ℕ} (f : α → β) (T : DPTable α t) :
    (T.map f).ell = T.ell := by rfl

/-- Lift a boundary pattern `π` of size `t` to size `t + 1` (by embedding `Fin t → Fin (t + 1)`
via `Fin.castSucc`), leaving index `t` unused. -/
def CyclePattern.liftSucc {t : ℕ} (π : CyclePattern t) : CyclePattern (t + 1) where
  seq := π.seq.map (Option.map Fin.castSucc)
  len_valid := by simpa using π.len_valid
  nodup_some := fun a b i ha hb ↦ by
    simp only [List.getElem_map] at ha hb
    cases h1 : π.seq[a.1]'(by simpa using a.2) with
    | none => simp [h1] at ha
    | some j₁ =>
      cases h2 : π.seq[b.1]'(by simpa using b.2) with
      | none => simp [h2] at hb
      | some j₂ =>
        simp only [h1, h2, Option.map_some, Option.some.injEq] at ha hb
        have hjj : j₁ = j₂ := Fin.castSucc_injective t (ha.trans hb.symm)
        subst hjj
        have := π.nodup_some ⟨a.1, by simpa using a.2⟩ ⟨b.1, by simpa using b.2⟩ j₁ h1 h2
        exact Fin.ext (by simpa using congrArg Fin.val this)

/-- Insert `Fin.last t` at a `none` position `p_v < π.len` of `π.liftSucc`. -/
def CyclePattern.insertLast {t : ℕ} (π : CyclePattern t) (p_v : ℕ) : CyclePattern (t + 1) where
  seq := (List.range π.len).map fun k ↦
    if k = p_v then some (Fin.last t)
    else (π.seq[k]?.join).map Fin.castSucc
  len_valid := by simpa [CyclePattern.len] using π.len_valid
  nodup_some := fun a b i ha hb ↦ by
    simp only [List.getElem_map, List.getElem_range] at ha hb
    have ha_lt : a.1 < π.len := by simpa [CyclePattern.len] using a.2
    have hb_lt : b.1 < π.len := by simpa [CyclePattern.len] using b.2
    by_cases hap : a.1 = p_v <;> by_cases hbp : b.1 = p_v
    · exact Fin.ext (hap.trans hbp.symm)
    · rw [ite_eq_left hap] at ha; rw [ite_eq_right hbp] at hb
      have hi : Fin.last t = i := Option.some.inj ha
      subst hi
      cases h2 : π.seq[b.1]?.join with
      | none => rw [h2] at hb; simp at hb
      | some j₂ =>
        rw [h2] at hb; simp only [Option.map_some, Option.some.injEq] at hb
        have hval := congrArg Fin.val hb; have hj₂ := j₂.2
        simp only [Fin.val_castSucc, Fin.val_last] at hval; omega
    · rw [ite_eq_right hap] at ha; rw [ite_eq_left hbp] at hb
      have hi : Fin.last t = i := Option.some.inj hb
      subst hi
      cases h1 : π.seq[a.1]?.join with
      | none => rw [h1] at ha; simp at ha
      | some j₁ =>
        rw [h1] at ha; simp only [Option.map_some, Option.some.injEq] at ha
        have hval := congrArg Fin.val ha; have hj₁ := j₁.2
        simp only [Fin.val_castSucc, Fin.val_last] at hval; omega
    · rw [ite_eq_right hap] at ha; rw [ite_eq_right hbp] at hb
      rw [List.getElem?_eq_getElem ha_lt] at ha
      rw [List.getElem?_eq_getElem hb_lt] at hb
      cases h1 : π.seq[a.1]'ha_lt with
      | none => rw [h1] at ha; simp at ha
      | some j₁ =>
        cases h2 : π.seq[b.1]'hb_lt with
        | none => rw [h2] at hb; simp at hb
        | some j₂ =>
          rw [h1] at ha; rw [h2] at hb
          simp only [Option.join_some, Option.map_some, Option.some.injEq] at ha hb
          have hjj : j₁ = j₂ := Fin.castSucc_injective t (ha.trans hb.symm)
          subst hjj
          have := π.nodup_some ⟨a.1, ha_lt⟩ ⟨b.1, hb_lt⟩ j₁ h1 h2
          exact Fin.ext (by simpa using congrArg Fin.val this)

/-- Sequence formula for `CyclePattern.liftSucc`. -/
theorem CyclePattern.liftSucc_seq {t : ℕ} (π : CyclePattern t) :
    π.liftSucc.seq = π.seq.map (Option.map Fin.castSucc) := by
  rfl

/-- Sequence formula for `CyclePattern.insertLast`. -/
theorem CyclePattern.insertLast_seq {t : ℕ} (π : CyclePattern t) (p_v : ℕ) :
    (π.insertLast p_v).seq = (List.range π.len).map fun k ↦
      if k = p_v then some (Fin.last t)
      else (π.seq[k]?.join).map Fin.castSucc := by
  rfl

/-- `patternIntervals π.liftSucc = patternIntervals π`. -/
theorem patternIntervals_liftSucc {t : ℕ} (π : CyclePattern t) :
    patternIntervals π.liftSucc = patternIntervals π := by
  have hlen : π.liftSucc.len = π.len := by simp [CyclePattern.len, CyclePattern.liftSucc]
  have hjoin : ∀ k : ℕ, (π.liftSucc.seq[k]?.join) = (π.seq[k]?.join).map Fin.castSucc := by
    intro k
    by_cases hk : k < π.len
    · rw [List.getElem?_eq_getElem (by rw [← CyclePattern.len, hlen]; exact hk),
        List.getElem?_eq_getElem hk]
      simp [CyclePattern.liftSucc]
    · rw [List.getElem?_eq_none (by rw [← CyclePattern.len, hlen]; omega),
        List.getElem?_eq_none (by rw [CyclePattern.len] at hk; omega)]
      rfl
  simp only [patternIntervals, hlen]
  congr 1; funext I
  congr 1; apply propext
  simp only [IsPatternInterval, hlen, hjoin, Option.isSome_map, Option.map_eq_none_iff]

end DPDefinitions

/-! ### 3. Semantic Validity of Partial Solutions and DP Tables -/

section DPValidity

variable {V : Type*} {G : SimpleGraph V}

/-- Concrete `LocalAncInfo` for an arbitrary boundary map `anc : Fin t → V ⊕ Face M`
in a planar map `M : PlanarMap G`. -/
noncomputable def planarLocalAncInfo (M : PlanarMap G) {t : ℕ}
    (anc : Fin t → V ⊕ Face M) : LocalAncInfo (V ⊕ Face M) t := by
  classical
  exact {
    anc := anc
    isVert := Sum.isLeft
    adjRad := fun i j ↦ decide ((radialGraph M).Adj (anc i) (anc j))
    adjG := fun i j ↦
      match anc i, anc j with
      | .inl u, .inl w => decide (G.Adj u w)
      | _, _ => false
    edgeFaces := fun i j ↦
      match anc i, anc j with
      | .inl u, .inl w =>
        if h : G.Adj u w then
          let d : G.Dart := ⟨(u, w), h⟩
          if faceOf M d = faceOf M d.symm then [.inr (faceOf M d)]
          else [.inr (faceOf M d), .inr (faceOf M d.symm)]
        else []
      | _, _ => []
  }

/-- Boundary map of `planarLocalAncInfo`. -/
theorem planarLocalAncInfo_anc {M : PlanarMap G} {t : ℕ} (anc : Fin t → V ⊕ Face M) :
    (planarLocalAncInfo M anc).anc = anc := by
  rfl

/-- Vertex-classification predicate of `planarLocalAncInfo`. -/
theorem planarLocalAncInfo_isVert {M : PlanarMap G} {t : ℕ} (anc : Fin t → V ⊕ Face M)
    (x : V ⊕ Face M) : (planarLocalAncInfo M anc).isVert x = x.isLeft := by
  rfl

/-- Radial adjacency predicate of `planarLocalAncInfo`. -/
theorem planarLocalAncInfo_adjRad {M : PlanarMap G} {t : ℕ} (anc : Fin t → V ⊕ Face M)
    (i j : Fin t) :
    (planarLocalAncInfo M anc).adjRad i j = true ↔ (radialGraph M).Adj (anc i) (anc j) := by
  classical
  change decide ((radialGraph M).Adj (anc i) (anc j)) = true ↔ _
  exact decide_eq_true_iff

/-- `G`-adjacency predicate of `planarLocalAncInfo`. -/
theorem planarLocalAncInfo_adjG {M : PlanarMap G} {t : ℕ} (anc : Fin t → V ⊕ Face M)
    (i j : Fin t) :
    (planarLocalAncInfo M anc).adjG i j = true ↔
      ∃ u w : V, anc i = .inl u ∧ anc j = .inl w ∧ G.Adj u w := by
  classical
  change (match anc i, anc j with | .inl u, .inl w => decide (G.Adj u w) | _, _ => false) = true ↔ _
  cases h1 : anc i <;> cases h2 : anc j <;> simp

/-- Exact formula for `(planarLocalAncInfo M anc).edgeFaces i j` when `anc i, anc j` are adjacent
`G`-vertices `u, w`. -/
theorem planarLocalAncInfo_edgeFaces_of_adj {M : PlanarMap G} {t : ℕ}
    {anc : Fin t → V ⊕ Face M} {i j : Fin t} {u w : V}
    (hi : anc i = .inl u) (hj : anc j = .inl w) (hadj : G.Adj u w) :
    let d : G.Dart := ⟨(u, w), hadj⟩
    (planarLocalAncInfo M anc).edgeFaces i j =
      @ite _ (faceOf M d = faceOf M d.symm) (Classical.propDecidable _)
        [.inr (faceOf M d)] [.inr (faceOf M d), .inr (faceOf M d.symm)] := by
  dsimp only [planarLocalAncInfo]; rw [hi, hj]; dsimp only
  rw [dite_eq_left hadj]; split_ifs <;> rfl

/-- `(planarLocalAncInfo M anc).edgeFaces i j` is empty whenever `adjG i j = false`. -/
theorem planarLocalAncInfo_edgeFaces_of_adjG_false {M : PlanarMap G} {t : ℕ}
    {anc : Fin t → V ⊕ Face M} {i j : Fin t}
    (h : (planarLocalAncInfo M anc).adjG i j = false) :
    (planarLocalAncInfo M anc).edgeFaces i j = [] := by
  classical
  dsimp only [planarLocalAncInfo] at h ⊢
  cases h1 : anc i <;> cases h2 : anc j
  · rw [h1, h2] at h; dsimp only at h ⊢; rw [dite_eq_right (of_decide_eq_false h)]
  · rfl
  · rfl
  · rfl

/-- Every element of `(planarLocalAncInfo M anc).edgeFaces i j` is a face `.inr g`. -/
theorem planarLocalAncInfo_edgeFaces_inr {M : PlanarMap G} {t : ℕ} (anc : Fin t → V ⊕ Face M)
    (i j : Fin t) {x : V ⊕ Face M} (hx : x ∈ (planarLocalAncInfo M anc).edgeFaces i j) :
    ∃ g : Face M, x = .inr g := by
  classical
  dsimp only [planarLocalAncInfo] at hx
  cases h1 : anc i <;> cases h2 : anc j <;> rw [h1, h2] at hx
  · dsimp only at hx
    split_ifs at hx
    · simp only [List.mem_singleton] at hx; exact ⟨_, hx⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩
    · simp only [List.not_mem_nil] at hx
  · simp only [List.not_mem_nil] at hx
  · simp only [List.not_mem_nil] at hx
  · simp only [List.not_mem_nil] at hx

/-- Every `edgeFaces` list in `planarLocalAncInfo` has length at most `2`. -/
theorem planarLocalAncInfo_edgeFaces_length_le {M : PlanarMap G} {t : ℕ}
    (anc : Fin t → V ⊕ Face M) (i j : Fin t) :
    ((planarLocalAncInfo M anc).edgeFaces i j).length ≤ 2 := by
  classical
  dsimp only [planarLocalAncInfo]
  cases anc i <;> cases anc j <;> (dsimp only; try split_ifs) <;> simp

/-- Every element of `(planarLocalAncInfo M anc).stepCand i j (.inr f)` is a face `.inr g`. -/
theorem planarLocalAncInfo_stepCand_inr {M : PlanarMap G} [DecidableEq (V ⊕ Face M)] {t : ℕ}
    (anc : Fin t → V ⊕ Face M) (i j : Fin t) (f : Face M) {x : V ⊕ Face M}
    (hx : x ∈ (planarLocalAncInfo M anc).stepCand i j (.inr f)) :
    ∃ g : Face M, x = .inr g := by
  dsimp only [LocalAncInfo.stepCand] at hx
  split_ifs at hx
  · exact planarLocalAncInfo_edgeFaces_inr anc i j hx
  · simp only [List.mem_singleton] at hx; exact ⟨f, hx⟩

/-- Membership in `(planarLocalAncInfo M anc).edgeFaces i j` characterizes `EdgeIncidentFace`. -/
theorem mem_planarLocalAncInfo_edgeFaces {M : PlanarMap G} {t : ℕ}
    {anc : Fin t → V ⊕ Face M} {i j : Fin t} {u w : V} {f : Face M}
    (hi : anc i = .inl u) (hj : anc j = .inl w) :
    .inr f ∈ (planarLocalAncInfo M anc).edgeFaces i j ↔
      G.Adj u w ∧ EdgeIncidentFace M s(u, w) f := by
  classical
  dsimp only [planarLocalAncInfo]
  rw [hi, hj]
  dsimp only
  by_cases hadj : G.Adj u w
  · rw [dite_eq_left_of_eq_true (eq_true hadj)]
    let d : G.Dart := ⟨(u, w), hadj⟩
    have hedge : d.edge = s(u, w) := rfl
    have hiff := edgeIncidentFace_iff_eq_faceOf_or_symm M d f
    rw [hedge] at hiff
    split_ifs with heq
    · simp only [List.mem_singleton, Sum.inr.injEq, hiff, hadj, true_and]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | h)
        · exact h
        · exact h.trans heq.symm
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq, hiff, hadj, true_and]
      exact Iff.rfl
  · rw [dite_eq_right_of_eq_false (eq_false hadj)]
    simp [hadj]

/-- `(planarLocalAncInfo M anc).stepCand i j (.inr f)` matches `StepCand M u f w`. -/
theorem mem_planarLocalAncInfo_stepCand {M : PlanarMap G} [DecidableEq (V ⊕ Face M)] {t : ℕ}
    {anc : Fin t → V ⊕ Face M} {i j : Fin t} {u w : V} {f g : Face M}
    (hi : anc i = .inl u) (hj : anc j = .inl w) :
    .inr g ∈ (planarLocalAncInfo M anc).stepCand i j (.inr f) ↔ g ∈ StepCand M u f w := by
  classical
  dsimp only [LocalAncInfo.stepCand]
  rw [mem_stepCand_iff]
  have hadjG : (planarLocalAncInfo M anc).adjG i j = decide (G.Adj u w) := by
    simp [planarLocalAncInfo, hi, hj]
  rw [hadjG]
  split_ifs with hcond
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hf_inc := (mem_planarLocalAncInfo_edgeFaces hi hj).mp hcond.2
    rw [mem_planarLocalAncInfo_edgeFaces hi hj]
    constructor
    · intro hg; exact Or.inr ⟨hf_inc.2, hg.2⟩
    · rintro (rfl | ⟨_, hg⟩)
      · exact hf_inc
      · exact ⟨hcond.1, hg⟩
  · simp only [List.mem_singleton, Sum.inr.injEq]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨hf, _⟩)
      · exact h
      · have hadj : G.Adj u w := by
          obtain ⟨d, _, hedge⟩ := (edgeIncidentFace_iff M).mp hf
          rcases Sym2.eq_iff.mp hedge with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h1 ▸ h2 ▸ d.adj
          · exact h2 ▸ h1 ▸ d.adj.symm
        have hmem := (mem_planarLocalAncInfo_edgeFaces hi hj).mpr ⟨hadj, hf⟩
        exact (hcond (by simp [hadj, hmem])).elim

/-- In any planar map `M`, every non-`G`-facial `G`-chordless cycle in `Λ(G)` has length at least
`6` (every length-`4` cycle in `Λ(G)` is `G`-facial). -/
theorem six_le_length_of_isGChordlessCycle_not_isGFacialCycle {W : Type*} {G' : SimpleGraph W}
    {M : PlanarMap G'} {C : List (W ⊕ Face M)}
    (hCch : IsGChordlessCycle M C) (hCnf : ¬ IsGFacialCycle M C) : 6 ≤ C.length := by
  have hCcyc := (isGChordlessCycle_iff.mp hCch).1
  have hC' := isSimpleCycleList_iff.mp hCcyc
  have hCeven := hCcyc.even_length_radial
  by_contra hlt6
  have h4 : C.length = 4 := by rcases hCeven.1 with ⟨m, hm⟩; omega
  have hst0 := hC'.2.2 0 (by omega); have hst1 := hC'.2.2 1 (by omega)
  have hst2 := hC'.2.2 2 (by omega); have hst3 := hC'.2.2 3 (by omega)
  simp only [h4] at hst0 hst1 hst2 hst3
  cases h0 : C[0]'(by omega) <;> cases h1 : C[1]'(by omega) <;>
    cases h2 : C[2]'(by omega) <;> cases h3' : C[3]'(by omega) <;>
    simp only [h0, h1, h2, h3'] at hst0 hst1 hst2 hst3
  all_goals first
    | exact (radialGraph_adj_inl_inl M _ _ hst0).elim
    | exact (radialGraph_adj_inl_inl M _ _ hst1).elim
    | exact (radialGraph_adj_inl_inl M _ _ hst2).elim
    | exact (radialGraph_adj_inr_inr M _ _ hst0).elim
    | exact (radialGraph_adj_inr_inr M _ _ hst1).elim
    | exact (radialGraph_adj_inr_inr M _ _ hst2).elim
    | (apply hCnf; rw [isGFacialCycle_iff]; refine ⟨hCcyc, ‹Face M›, fun w hw ↦ ?_⟩;
       obtain ⟨i, hi, hCi⟩ := List.getElem_of_mem (mem_radialVerts.mp hw);
       rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
         simp_all)

/-- Semantic validity of a `PartialSol (V ⊕ Face M)` for `(π, J)` with respect to boundary
`anc : Fin t → V ⊕ Face M` and allowed internal vertex set `IntSet : Set (V ⊕ Face M)`
(`main.tex:933-962`). -/
structure IsValidPartialSol (M : PlanarMap G) {t : ℕ} (anc : Fin t → V ⊕ Face M)
    (IntSet : Set (V ⊕ Face M)) (π : CyclePattern t) (J : List (ℕ × ℕ))
    (Q : PartialSol (V ⊕ Face M)) : Prop where
  /-- Slot list length matches `π.len`. -/
  slot_length : Q.slot.length = π.len
  /-- Triple-candidates list length matches `π.len`. -/
  tripleCands_length : Q.tripleCands.length = π.len
  /-- Slot placement matches boundary entries of `π` and internal slots of `J`. -/
  place : ∀ (k : ℕ) (hk : k < π.len),
    match π.seq[k]'hk with
    | some i => Q.slot[k]?.join = some (anc i)
    | none =>
      if ∃ I ∈ J, isInternalSlotOf π.len I k = true then
        ∃ w ∈ IntSet, Q.slot[k]?.join = some w
      else
        Q.slot[k]?.join = none
  /-- All realized vertices/faces are pairwise distinct. -/
  nodup : (Q.slot.filterMap id).Nodup
  /-- Every realized consecutive pair is an edge of `Λ(G)`. -/
  rad : ∀ (k : ℕ) (_ : k < π.len) (x y : V ⊕ Face M),
    Q.slot[k]?.join = some x → Q.slot[(k + 1) % π.len]?.join = some y →
    (radialGraph M).Adj x y
  /-- Chordlessness on all realized `G`-vertices. -/
  chord : ∀ (a b : ℕ) (_ : a < π.len) (_ : b < π.len) (u w : V),
    Q.slot[a]?.join = some (.inl u) → Q.slot[b]?.join = some (.inl w) → G.Adj u w →
    ((a + 2) % π.len = b ∨ (b + 2) % π.len = a) ∧
    (∀ f : Face M, (a + 2) % π.len = b →
      Q.slot[(a + 1) % π.len]?.join = some (.inr f) → EdgeIncidentFace M s(u, w) f) ∧
    (∀ f : Face M, (b + 2) % π.len = a →
      Q.slot[(b + 1) % π.len]?.join = some (.inr f) → EdgeIncidentFace M s(u, w) f)
  /-- Exact `StepCand` metadata on every realized `(u, f, w)` triple. -/
  cands : ∀ (k : ℕ) (_ : k < π.len),
    match Q.slot[k]?.join, Q.slot[(k + 1) % π.len]?.join, Q.slot[(k + 2) % π.len]?.join with
    | some (.inl u), some (.inr f), some (.inl w) =>
      ∃ S : List (V ⊕ Face M), Q.tripleCands[k]?.join = some S ∧
        (∀ x ∈ S, ∃ g : Face M, x = .inr g) ∧
        (∀ g : Face M, .inr g ∈ S ↔ g ∈ StepCand M u f w)
    | _, _, _ => Q.tripleCands[k]?.join = none

/-- Extract the underlying cycle `List (V ⊕ Face M)` from a complete `PartialSol`
(all slots `some`). -/
def PartialSol.toCycle {α : Type*} (Q : PartialSol α) : List α :=
  Q.slot.filterMap id

/-- Evaluation formula for `PartialSol.toCycle`. -/
theorem PartialSol.toCycle_eq {α : Type*} (Q : PartialSol α) :
    Q.toCycle = Q.slot.filterMap id := by
  rfl

/-- A valid complete `PartialSol` (all slots `some`) yields a `G`-chordless simple cycle of length
`π.len` in `Λ(G)` contained in `range anc ∪ IntSet`, and `isNonFacialComplete Q = true` iff it is
non-`G`-facial. -/
theorem IsValidPartialSol.toCycle_spec [Finite V] (h3 : G.IsVertexConnected 3) {M : PlanarMap G}
    [DecidableEq (V ⊕ Face M)] {t : ℕ}
    {anc : Fin t → V ⊕ Face M} {IntSet : Set (V ⊕ Face M)} {π : CyclePattern t} {J : List (ℕ × ℕ)}
    {Q : PartialSol (V ⊕ Face M)} (hQ : IsValidPartialSol M anc IntSet π J Q)
    (hcomp : ∀ (k : ℕ), k < π.len → (Q.slot[k]?.join).isSome) :
    let C := Q.toCycle
    C.length = π.len ∧
    (∀ x ∈ C, x ∈ Set.range anc ∪ IntSet) ∧
    IsSimpleCycleList (radialGraph M) C ∧
    IsGChordlessCycle M C ∧
    (isNonFacialComplete Q = true ↔ ¬ IsGFacialCycle M C) := by
  intro C
  obtain ⟨hslen, hclen, hplace, hnodup, hrad, hchord, hcands⟩ := hQ
  have hlen_bounds := π.len_bounds
  have hslot_some : ∀ (k : ℕ) (hk : k < π.len), ∃ x, Q.slot[k]'(by omega) = some x := by
    intro k hk
    have hs := hcomp k hk
    rw [List.getElem?_eq_getElem (by omega)] at hs
    cases h : Q.slot[k]'(by omega) with
    | none => simp [h] at hs
    | some x => exact ⟨x, rfl⟩
  have hmap : Q.slot = C.map some := by
    have hall : ∀ o ∈ Q.slot, o.isSome := by
      intro o ho
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ho
      obtain ⟨x, hx⟩ := hslot_some k (by omega)
      simp [hx]
    have haux : ∀ L : List (Option (V ⊕ Face M)), (∀ o ∈ L, o.isSome) →
        L = (L.filterMap id).map some := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons hd tl ih =>
        intro h
        cases hd with
        | none => simp at h
        | some x =>
          simpa using ih fun o ho ↦ h o (List.mem_cons_of_mem _ ho)
    exact haux Q.slot hall
  have hC_len : C.length = π.len := by
    have := congrArg List.length hmap
    simpa [hslen] using this.symm
  have hC_get : ∀ (k : ℕ) (hk : k < π.len), Q.slot[k]?.join = some (C[k]'(by omega)) := by
    intro k hk
    rw [List.getElem?_eq_getElem (by omega)]
    simp [hmap]
  have hC_sub : ∀ x ∈ C, x ∈ Set.range anc ∪ IntSet := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have hk_pi : k < π.len := by omega
    have hget := hC_get k hk_pi
    have hp := hplace k hk_pi
    cases hseq : π.seq[k]'hk_pi with
    | some i =>
      rw [hseq, hget] at hp
      exact Or.inl ⟨i, Option.some.inj hp.symm⟩
    | none =>
      rw [hseq] at hp
      split_ifs at hp with hex
      · obtain ⟨w, hw, hweq⟩ := hp
        rw [hget] at hweq
        exact Or.inr ((Option.some.inj hweq) ▸ hw)
      · rw [hget] at hp; simp at hp
  have hC_cyc : IsSimpleCycleList (radialGraph M) C := by
    rw [isSimpleCycleList_iff]
    refine ⟨by omega, hnodup, fun i hi ↦ ?_⟩
    have h1 := hC_get i (by omega)
    have h2 := hC_get ((i + 1) % π.len) (Nat.mod_lt _ (by omega))
    simp only [hC_len] at hi ⊢
    exact hrad i hi _ _ h1 h2
  have hC_chord : IsGChordlessCycle M C := by
    rw [isGChordlessCycle_iff]
    refine ⟨hC_cyc, fun u w hu hw hadj ↦ ?_⟩
    obtain ⟨a, ha, hCa⟩ := List.getElem_of_mem (mem_radialVerts.mp hu)
    obtain ⟨b, hb, hCb⟩ := List.getElem_of_mem (mem_radialVerts.mp hw)
    have hga := hC_get a (by omega); rw [hCa] at hga
    have hgb := hC_get b (by omega); rw [hCb] at hgb
    obtain ⟨hdist, hfac1, hfac2⟩ := hchord a b (by omega) (by omega) u w hga hgb hadj
    rw [isCycleFacialEdge_iff]
    rcases hdist with hdist | hdist
    · have hstep := (isSimpleCycleList_iff.mp hC_cyc).2.2 a ha
      cases hf : C[(a + 1) % C.length]'(Nat.mod_lt _ (by omega)) with
      | inl z => exact (radialGraph_adj_inl_inl M u z (by rwa [hCa, hf] at hstep)).elim
      | inr f =>
        have hgf := hC_get ((a + 1) % π.len) (Nat.mod_lt _ (by omega))
        simp only [hC_len] at hf
        rw [hf] at hgf
        exact ⟨a, ha, f, hfac1 f hdist hgf, Or.inl ⟨hCa, by simpa [hC_len] using hf,
          by simpa [hC_len, hdist] using hCb⟩⟩
    · have hstep := (isSimpleCycleList_iff.mp hC_cyc).2.2 b hb
      cases hf : C[(b + 1) % C.length]'(Nat.mod_lt _ (by omega)) with
      | inl z => exact (radialGraph_adj_inl_inl M w z (by rwa [hCb, hf] at hstep)).elim
      | inr f =>
        have hgf := hC_get ((b + 1) % π.len) (Nat.mod_lt _ (by omega))
        simp only [hC_len] at hf
        rw [hf] at hgf
        exact ⟨b, hb, f, hfac2 f hdist hgf, Or.inr ⟨hCb, by simpa [hC_len] using hf,
          by simpa [hC_len, hdist] using hCa⟩⟩
  have hnonfac : isNonFacialComplete Q = true ↔ ¬ IsGFacialCycle M C := by
    rw [isGFacialCycle_iff_exists_mem_stepCand h3 M hC_cyc]
    have htriples_nonempty : (Q.tripleCands.filterMap id).length > 0 := by
      have hstep0 := (isSimpleCycleList_iff.mp hC_cyc).2.2 0 (by omega)
      have hex_inl : ∃ k : ℕ, ∃ hk : k < π.len, ∃ u : V, C[k]'(by omega) = .inl u := by
        cases h0 : C[0]'(by omega) with
        | inl u => exact ⟨0, by omega, u, h0⟩
        | inr f =>
          cases h1 : C[1]'(by omega) with
          | inl u => exact ⟨1, by omega, u, h1⟩
          | inr f' =>
            have hmod : (0 + 1) % C.length = 1 := Nat.mod_eq_of_lt (by omega)
            simp only [hmod, h0, h1] at hstep0
            exact (radialGraph_adj_inr_inr M f f' hstep0).elim
      obtain ⟨k, hk, u, hCk⟩ := hex_inl
      have hst1 := (isSimpleCycleList_iff.mp hC_cyc).2.2 k (by omega)
      have hst2 := (isSimpleCycleList_iff.mp hC_cyc).2.2 ((k + 1) % C.length)
        (Nat.mod_lt _ (by omega))
      have hmod2 : ((k + 1) % C.length + 1) % C.length = (k + 2) % C.length := by
        rw [Nat.add_mod _ 1, Nat.mod_mod, ← Nat.add_mod]
      simp only [hmod2] at hst2
      cases hf : C[(k + 1) % C.length]'(Nat.mod_lt _ (by omega)) with
      | inl z => exact (radialGraph_adj_inl_inl M u z (by rwa [hCk, hf] at hst1)).elim
      | inr f =>
        cases hw : C[(k + 2) % C.length]'(Nat.mod_lt _ (by omega)) with
        | inr f' => exact (radialGraph_adj_inr_inr M f f' (by rwa [hf, hw] at hst2)).elim
        | inl w =>
          have hc := hcands k hk
          have h0 := hC_get k hk; rw [hCk] at h0
          have h1 := hC_get ((k + 1) % π.len) (Nat.mod_lt _ (by omega))
          have h2 := hC_get ((k + 2) % π.len) (Nat.mod_lt _ (by omega))
          simp only [hC_len] at hf hw
          rw [hf] at h1; rw [hw] at h2
          rw [h0, h1, h2] at hc
          obtain ⟨S, hS, _, _⟩ := hc
          have hmem : S ∈ Q.tripleCands.filterMap id := by
            rw [List.mem_filterMap]
            refine ⟨some S, ?_, rfl⟩
            rw [List.getElem?_eq_getElem (by omega)] at hS
            cases hq : Q.tripleCands[k]'(by omega) with
            | none => simp [hq] at hS
            | some S' =>
              simp only [hq, Option.join_some, Option.some.injEq] at hS
              rw [← hS, ← hq]; exact List.getElem_mem _
          exact List.length_pos_of_mem hmem
    have hcommon_iff :
        (∃ g : Face M, ∀ S ∈ Q.tripleCands.filterMap id, (.inr g : V ⊕ Face M) ∈ S) ↔
        (∃ g : Face M, ∀ (i : ℕ) (hi : i < C.length) (u w : V) (f : Face M),
          C[i]'hi = .inl u →
          C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = .inr f →
          C[(i + 2) % C.length]'(Nat.mod_lt _ (by omega)) = .inl w →
          g ∈ StepCand M u f w) := by
      constructor
      · rintro ⟨g, hg⟩
        refine ⟨g, fun i hi u w f h0 h1 h2 ↦ ?_⟩
        have hc := hcands i (by omega)
        have g0 := hC_get i (by omega); rw [h0] at g0
        have g1 := hC_get ((i + 1) % π.len) (Nat.mod_lt _ (by omega))
        have g2 := hC_get ((i + 2) % π.len) (Nat.mod_lt _ (by omega))
        simp only [hC_len] at h1 h2
        rw [h1] at g1; rw [h2] at g2
        rw [g0, g1, g2] at hc
        obtain ⟨S, hS, _, hSiff⟩ := hc
        have hmem : S ∈ Q.tripleCands.filterMap id := by
          rw [List.mem_filterMap]
          refine ⟨some S, ?_, rfl⟩
          rw [List.getElem?_eq_getElem (by omega)] at hS
          cases hq : Q.tripleCands[i]'(by omega) with
          | none => simp [hq] at hS
          | some S' =>
            simp only [hq, Option.join_some, Option.some.injEq] at hS
            rw [← hS, ← hq]; exact List.getElem_mem _
        exact (hSiff g).mp (hg S hmem)
      · rintro ⟨g, hg⟩
        refine ⟨g, fun S hS ↦ ?_⟩
        obtain ⟨o, ho, hoid⟩ := List.mem_filterMap.mp hS
        cases o with
        | none => simp at hoid
        | some S' =>
          have hSS : S' = S := Option.some.inj hoid; subst hSS
          obtain ⟨k, hk, hqk⟩ := List.getElem_of_mem ho
          have hc := hcands k (by omega)
          have hqk' : Q.tripleCands[k]?.join = some S' := by
            rw [List.getElem?_eq_getElem hk, hqk]; rfl
          have g0 := hC_get k (by omega)
          have g1 := hC_get ((k + 1) % π.len) (Nat.mod_lt _ (by omega))
          have g2 := hC_get ((k + 2) % π.len) (Nat.mod_lt _ (by omega))
          rw [g0, g1, g2] at hc
          have h1lt : (k + 1) % π.len < C.length := by rw [hC_len]; exact Nat.mod_lt _ (by omega)
          have h2lt : (k + 2) % π.len < C.length := by rw [hC_len]; exact Nat.mod_lt _ (by omega)
          cases h0 : C[k]'(by omega) with
          | inr _ => rw [h0] at hc; rw [hc] at hqk'; simp at hqk'
          | inl u =>
            cases h1 : C[(k + 1) % π.len]'h1lt with
            | inl _ => rw [h0, h1] at hc; rw [hc] at hqk'; simp at hqk'
            | inr f =>
              cases h2 : C[(k + 2) % π.len]'h2lt with
              | inr _ => rw [h0, h1, h2] at hc; rw [hc] at hqk'; simp at hqk'
              | inl w =>
                rw [h0, h1, h2] at hc
                obtain ⟨S'', hS'', _, hSiff⟩ := hc
                have heqS : S'' = S' := Option.some.inj (hS''.symm.trans hqk')
                subst heqS
                exact (hSiff g).mpr (hg k (by omega) u w f h0
                  (by simpa [hC_len] using h1) (by simpa [hC_len] using h2))
    rw [← hcommon_iff]
    dsimp only [isNonFacialComplete]
    cases hc : Q.tripleCands.filterMap id with
    | nil => rw [hc] at htriples_nonempty; simp at htriples_nonempty
    | cons S₀ rest =>
      rw [Bool.not_eq_true', Bool.eq_false_iff]
      apply not_iff_not.mpr
      simp only [List.any_eq_true, List.all_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨x, hxS₀, hrest⟩
        have hx_inr : ∃ g : Face M, x = .inr g := by
          have hS₀_mem : S₀ ∈ Q.tripleCands.filterMap id := by rw [hc]; exact List.mem_cons_self
          obtain ⟨o, ho, hoid⟩ := List.mem_filterMap.mp hS₀_mem
          cases o with
          | none => simp at hoid
          | some S' =>
            have : S' = S₀ := Option.some.inj hoid; subst this
            obtain ⟨k, hk, hqk⟩ := List.getElem_of_mem ho
            have hc' := hcands k (by omega)
            have hqk' : Q.tripleCands[k]?.join = some S' := by
              rw [List.getElem?_eq_getElem hk, hqk]; rfl
            cases hs0 : Q.slot[k]?.join with
            | none => rw [hs0] at hc'; rw [hc'] at hqk'; simp at hqk'
            | some x0 =>
              cases x0 with
              | inr _ => rw [hs0] at hc'; rw [hc'] at hqk'; simp at hqk'
              | inl u =>
                cases hs1 : Q.slot[(k + 1) % π.len]?.join with
                | none => rw [hs0, hs1] at hc'; rw [hc'] at hqk'; simp at hqk'
                | some x1 =>
                  cases x1 with
                  | inl _ => rw [hs0, hs1] at hc'; rw [hc'] at hqk'; simp at hqk'
                  | inr f =>
                    cases hs2 : Q.slot[(k + 2) % π.len]?.join with
                    | none => rw [hs0, hs1, hs2] at hc'; rw [hc'] at hqk'; simp at hqk'
                    | some x2 =>
                      cases x2 with
                      | inr _ => rw [hs0, hs1, hs2] at hc'; rw [hc'] at hqk'; simp at hqk'
                      | inl w =>
                        rw [hs0, hs1, hs2] at hc'
                        obtain ⟨S'', hS'', hS''inr, _⟩ := hc'
                        have heq : S'' = S' := Option.some.inj (hS''.symm.trans hqk')
                        exact hS''inr x (heq ▸ hxS₀)
        obtain ⟨g, rfl⟩ := hx_inr
        refine ⟨g, fun S hS ↦ ?_⟩
        rcases List.mem_cons.mp hS with rfl | hSr
        · exact hxS₀
        · exact hrest S hSr
      · rintro ⟨g, hg⟩
        exact ⟨.inr g, hg S₀ List.mem_cons_self, fun S hS ↦ hg S (List.mem_cons_of_mem _ hS)⟩
  exact ⟨hC_len, hC_sub, hC_cyc, hC_chord, hnonfac⟩

/-- Exact DP table invariant (`IsValidDPTable`): relative to boundary `anc : Fin t → V ⊕ Face M`
and internal region `IntSet : Set (V ⊕ Face M)` (disjoint from `range anc`):
1. Every entry `T.entries (π, J)` has length `≤ dpTau`, distinct `slot`s, and consists of valid
   `PartialSol`s for `(π, J)` with `J.Sublist (patternIntervals π)` (empty otherwise).
2. **Truncation completeness**: for every `(π, J)` with `J.Sublist (patternIntervals π)`, either
   `(T.entries (π, J)).length = dpTau` OR every valid `PartialSol` for `(π, J)` in `IntSet` is
   represented in `T.entries (π, J)` (with matching `slot`).
3. **`ell` soundness & completeness**: `T.ell ≤ 10`; if `T.ell < 10`, there exists a
   `G`-chordless non-`G`-facial cycle `C ⊆ range anc ∪ IntSet` of length `T.ell`; and for every
   `G`-chordless non-`G`-facial cycle `C ⊆ range anc ∪ IntSet`, `T.ell ≤ min 10 C.length`. -/
structure IsValidDPTable (M : PlanarMap G) {t : ℕ} (anc : Fin t → V ⊕ Face M)
    (IntSet : Set (V ⊕ Face M)) (T : DPTable (V ⊕ Face M) t) : Prop where
  /-- Every table entry has length `≤ dpTau`, pairwise distinct `slot`s, and valid members. -/
  entries_valid : ∀ sd : StateDesc t, (T.entries sd).length ≤ dpTau ∧
    ((T.entries sd).map PartialSol.slot).Nodup ∧
    ∀ Q ∈ T.entries sd, sd.2.Sublist (patternIntervals sd.1) ∧
      IsValidPartialSol M anc IntSet sd.1 sd.2 Q
  /-- Truncation completeness for every canonical state descriptor `(π, J)`. -/
  entries_complete : ∀ (π : CyclePattern t) (J : List (ℕ × ℕ)), J.Sublist (patternIntervals π) →
    (T.entries (π, J)).length = dpTau ∨
    ∀ Q : PartialSol (V ⊕ Face M), IsValidPartialSol M anc IntSet π J Q →
      ∃ Q' ∈ T.entries (π, J), Q'.slot = Q.slot
  /-- Capped minimum length is at most `10`. -/
  ell_le : T.ell ≤ 10
  /-- Whenever `T.ell < 10`, there exists a witnessing `G`-chordless non-`G`-facial cycle. -/
  ell_sound : T.ell < 10 → ∃ C : List (V ⊕ Face M),
    (∀ x ∈ C, x ∈ Set.range anc ∪ IntSet) ∧
    IsGChordlessCycle M C ∧ ¬ IsGFacialCycle M C ∧ C.length = T.ell
  /-- Every `G`-chordless non-`G`-facial cycle in `range anc ∪ IntSet` bounds `T.ell`. -/
  ell_complete : ∀ C : List (V ⊕ Face M),
    (∀ x ∈ C, x ∈ Set.range anc ∪ IntSet) →
    IsGChordlessCycle M C → ¬ IsGFacialCycle M C → T.ell ≤ min 10 C.length

end DPValidity

end Papers.arxiv_2607_13677
