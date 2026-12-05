module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Morse, Tamás Kozsik, "Fully Dynamic
   Breadth First Search and Spanning Trees in Directed Graphs", arXiv:2604.12370,
   https://arxiv.org/abs/2604.12370. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12370.StaticBFS
public import Papers.arxiv_2604_12370.IncrementalCorrectness
public import Papers.arxiv_2604_12370.DecrementalCorrectness

/-!
# Theorem 1 (Affected-Region Work Bound): Literal-Bound Refutation, Sharp Repair, and Witnesses

This file formalizes **Theorem 1** (*Affected-region work bound*, `main.tex` lines 395–405) of
Morse & Kozsik (*Fully Dynamic Breadth First Search and Spanning Trees in Directed Graphs*,
arXiv:2604.12370).

## Mathematical findings on Theorem 1

The paper defines the affected region `A = (A_V, A_E)` as the set `A_V` of vertices whose tree
parent or BFS level changes, together with examined edges `A_E` incident to `A_V` (`main.tex`
lines 388–390), and asserts an `O(|A_V| + |A_E|)` total update-time bound (`main.tex` lines
395–405), explicitly covering component-merging insertions.

However, **Invariant I2** requires maintaining a dense global level-contiguous inverse numbering
`bfs_int : V ↪ [0 .. |V_T| - 1]` / `bfs_revint`. Inserting or deleting a single vertex at level 1
along a path of length `n` shifts every subsequent level's global block
`[levelStart l .. levelEnd l]` by `±1`, forcing at least `n - 1` vertices whose parent and level are
completely unchanged to receive new `bfs_int` indices — even though `|A_V| = 1` and at most `2`
edges in the entire graph are incident to `A_V`. This refutes the literal `O(|A_V| + |A_E|)`
total-work bound for **every** algorithm maintaining Invariant I2 (in component-merging insertions,
connected insertions, and tree-edge deletions).

Conversely, the **sharp repaired bound** holds unconditionally for both Algorithm 1 and Algorithm 2:
graph-edge scans are strictly localized to the updated/detached BFST subtree rooted at `y`, every
update preserves Invariants I1–I3, BFST validity, and Corneil–Krueger BFS ordering, and worst-case
total work is `Θ(n + m)` (both `O(n + m)` upper bound and tight `Ω(n + m)` lower-bound family).

## Main definitions

* `Papers.arxiv_2604_12370.affectedVertices`:
  `A_V = {v | S'.pred v ≠ S.pred v ∨ S'.level v ≠ S.level v}`.
* `Papers.arxiv_2604_12370.incidentEdges`: all edges of `G` incident to `A_V` (upper-bounding
  `A_E`).
* `Papers.arxiv_2604_12370.renumberedVertices`: `{v | S'.bfsInt v ≠ S.bfsInt v}`.

## Main results

* `Papers.arxiv_2604_12370.affected_region_work_bound_false_insert_merge`: component-merging
  insertion family with `|A_V| = 1`, `|incidentEdges| = 1`, yet `≥ n - 1` renumbered vertices in
  every valid post-update state.
* `Papers.arxiv_2604_12370.affected_region_work_bound_false_insert_connected`: connected
  insertion family with `|A_V| = 1`, `|incidentEdges| ≤ 2`, yet `≥ n - 1` renumbered vertices.
* `Papers.arxiv_2604_12370.affected_region_work_bound_false_delete`: tree-edge deletion family
  with `|A_V| = 1`, `|incidentEdges| = 1`, yet `≥ n - 1` renumbered vertices.
* `Papers.arxiv_2604_12370.no_affected_region_linear_bound_insert` &
  `Papers.arxiv_2604_12370.no_affected_region_linear_bound_delete`: formal negations of any
  constant-factor `C * (|A_V| + |A_E|)` bound under Invariant I2.
* `Papers.arxiv_2604_12370.repaired_affected_region_work_bound`: sharp repaired Theorem 1 for
  both Algorithm 1 (`incBFS`) and Algorithm 2 (`decBFS`).
* `Papers.arxiv_2604_12370.worst_case_omega_nm`: tight `Ω(n + m)` worst-case family for `incBFS`.
* `Papers.arxiv_2604_12370.nonvacuity_dynamic_bfs`: concrete non-degenerate joint witness showing
  non-vacuity of `ValidBFSState`, `incBFS`, and `decBFS`.
-/

namespace Papers.arxiv_2604_12370

public section

section WorkBound

universe u
variable {V : Type u}

/-- The affected vertex set `A_V` (`main.tex` lines 388–389): vertices whose tree parent or BFS
level changes between pre-update state `S` and post-update state `S'`. -/
def affectedVertices [Fintype V] [DecidableEq V] (S S' : BFSState V) : Finset V :=
  Finset.univ.filter fun v ↦ S'.pred v ≠ S.pred v ∨ S'.level v ≠ S.level v

/-- All directed edges of `G` incident to a vertex subset `A` (an upper bound on the examined
affected edge set `A_E`, `main.tex` lines 389–390). -/
noncomputable def incidentEdges [Fintype V] (G : Digraph V) (A : Finset V) : Finset (V × V) :=
  @Finset.filter (V × V) (fun e ↦ G.Adj e.1 e.2 ∧ (e.1 ∈ A ∨ e.2 ∈ A))
    (Classical.decPred _) (Finset.univ ×ˢ Finset.univ)

/-- Vertices whose dense global BFS index `bfsInt` changes between `S` and `S'`. Maintaining
Invariant I2 requires updating `bfsInt` / `bfsRevInt` for every vertex in this set. -/
def renumberedVertices [Fintype V] (S S' : BFSState V) : Finset V :=
  Finset.univ.filter fun v ↦ S'.bfsInt v ≠ S.bfsInt v

/-! ### Helper lemma: `bfsInt` forced by cardinality of strictly closer levels -/

/-- In any valid BFS state `S`, if `S.level v = some d`, then the number of vertices at strictly
smaller distance `< d` is a lower bound on `S.bfsInt v`. Moreover, if `v` is the unique vertex at
level `d`, then `S.bfsInt v` equals that exact count. -/
private theorem bfsInt_eq_card_lt_of_unique [Fintype V] {G : Digraph V} {r : V}
    {S : BFSState V} (hS : ValidBFSState G r S) {v : V} {d : ℕ}
    (hlv : S.level v = some d) (huniq : ∀ w, S.level w = some d → w = v) :
    S.bfsInt v = some (Finset.univ.filter fun u ↦ ∃ k < d, S.level u = some k).card := by
  classical
  have hd_lt : d < S.bfsLevel.length := hS.invI2.level_lt_length hlv
  rcases Option.isSome_iff_exists.mp ((hS.bfsInt_isSome_iff v).mpr (by rw [hlv]; rfl)) with
    ⟨iv, hiv⟩
  have hget := (hS.bfsInt_iff_revInt v iv).mp hiv
  have hiv_lt : iv < S.bfsRevInt.length := by
    by_contra hge; rw [List.getElem?_eq_none (by omega)] at hget; cases hget
  have hveq : S.bfsRevInt[iv]'hiv_lt = v := by
    rw [List.getElem?_eq_getElem hiv_lt] at hget; exact Option.some.inj hget
  have hblk := (hS.invI2.level_block_iff d hd_lt iv hiv_lt).mp (hveq ▸ hlv)
  -- `iv = S.levelStart d` because every `j` in `[levelStart d .. S.bfsLevel[d]]` has
  -- `S.bfsRevInt[j] = v`!
  have hbl_lt_len : S.bfsLevel[d]'hd_lt < S.bfsRevInt.length := by
    have hne := hS.invI2.bfsLevel_nonempty
    have hlast := hS.invI2.bfsLevel_last
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
    have hlast_eq : S.bfsLevel[S.bfsLevel.length - 1]'(by omega) = S.bfsRevInt.length - 1 :=
      Option.some.inj hlast
    have hrev_pos : 0 < S.bfsRevInt.length := by
      cases h : S.bfsRevInt with
      | nil => have := hS.bfsRevInt_zero; simp [h] at this
      | cons _ _ => simp
    by_cases hde : d = S.bfsLevel.length - 1
    · subst hde; omega
    · have := hS.invI2.bfsLevel_strictMono hd_lt (show S.bfsLevel.length -
      1 < S.bfsLevel.length by omega)
        (by omega)
      omega
  have hiv_eq_start : iv = S.levelStart d := by
    have hst_lt : S.levelStart d < S.bfsRevInt.length := by omega
    have hst_lvl : S.level (S.bfsRevInt[S.levelStart d]'hst_lt) = some d :=
      (hS.invI2.level_block_iff d hd_lt (S.levelStart d) hst_lt).mpr ⟨le_rfl, by omega⟩
    have hst_eq_v : S.bfsRevInt[S.levelStart d]'hst_lt = v := huniq _ hst_lvl
    have hbi_st := (hS.bfsInt_iff_revInt v (S.levelStart d)).mpr
      (by rw [List.getElem?_eq_getElem hst_lt, hst_eq_v])
    rw [hiv] at hbi_st
    exact Option.some.inj hbi_st
  -- Now count `{u | ∃ k < d, S.level u = some k}` via bijection with `Fin (S.levelStart d)`!
  let f : Fin (S.levelStart d) → V := fun j ↦ S.bfsRevInt[j.1]'(by omega)
  have hf : Function.Injective f := fun a b hab ↦ by
    have h : (⟨a.1, by omega⟩ : Fin S.bfsRevInt.length) = ⟨b.1, by omega⟩ :=
      (List.nodup_iff_injective_getElem.mp hS.bfsRevInt_nodup) hab
    exact Fin.ext (congrArg (fun x : Fin S.bfsRevInt.length ↦ x.1) h)
  have himg : Finset.univ.image f =
      Finset.univ.filter (fun u ↦ ∃ k < d, S.level u = some k) := by
    ext u
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨⟨j, hj⟩, rfl⟩
      have hj_lt : j < S.bfsRevInt.length := by omega
      have hbi_j : S.bfsInt (S.bfsRevInt[j]'hj_lt) = some j :=
        (hS.bfsInt_iff_revInt _ j).mpr (List.getElem?_eq_getElem hj_lt)
      rcases Option.isSome_iff_exists.mp ((hS.bfsInt_isSome_iff _).mp (by rw [hbi_j]; rfl)) with
        ⟨k, hk⟩
      have hk_lt : k < S.bfsLevel.length := hS.invI2.level_lt_length hk
      have hblk_j := (hS.invI2.level_block_iff k hk_lt j hj_lt).mp hk
      refine ⟨k, ?_, hk⟩
      by_contra hge
      have hle : d ≤ k := by omega
      have hst_le : S.levelStart d ≤ S.levelStart k := by
        cases d with
        | zero => simp [BFSState.levelStart_zero]
        | succ m =>
          obtain ⟨m', hm'⟩ : ∃ m', k = m' + 1 := ⟨k - 1, by omega⟩
          rw [BFSState.levelStart_succ, hm', BFSState.levelStart_succ,
            List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
          simp only [Option.getD_some]
          by_cases hmm : m = m'
          · subst hmm; exact le_rfl
          · have := hS.invI2.bfsLevel_strictMono (show m < S.bfsLevel.length by omega)
              (show m' < S.bfsLevel.length by omega) (by omega)
            omega
      omega
    · rintro ⟨k, hk_lt_d, hku⟩
      have hk_lt : k < S.bfsLevel.length := hS.invI2.level_lt_length hku
      rcases Option.isSome_iff_exists.mp ((hS.bfsInt_isSome_iff u).mpr (by rw [hku]; rfl)) with
        ⟨j, hj⟩
      have hget_j := (hS.bfsInt_iff_revInt u j).mp hj
      have hj_len : j < S.bfsRevInt.length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at hget_j; cases hget_j
      have hueq : S.bfsRevInt[j]'hj_len = u := by
        rw [List.getElem?_eq_getElem hj_len] at hget_j; exact Option.some.inj hget_j
      have hblk_j := (hS.invI2.level_block_iff k hk_lt j hj_len).mp (hueq ▸ hku)
      have hj_lt_st : j < S.levelStart d := by
        obtain ⟨m, hm⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
        rw [hm, BFSState.levelStart_succ, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega)]
        simp only [Option.getD_some]
        by_cases hkm : k = m
        · subst hkm; omega
        · have := hS.invI2.bfsLevel_strictMono hk_lt (show m < S.bfsLevel.length by omega)
            (by omega)
          omega
      exact ⟨⟨j, hj_lt_st⟩, hueq⟩
  have hcard : (Finset.univ.filter fun u ↦ ∃ k < d, S.level u = some k).card = S.levelStart d := by
    rw [← himg, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  rw [hiv, hiv_eq_start, hcard]

/-! ### Counterexample graph families on `Fin (n + 2)` -/

/-- Directed path `0 → 1 → ... → n` plus isolated vertex `n + 1` on `Fin (n + 2)`. -/
def pathPlusIso (n : ℕ) : Digraph (Fin (n + 2)) where
  Adj u v := u.1 < n ∧ v.1 = u.1 + 1

private instance (n : ℕ) : DecidableRel (pathPlusIso n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 < n ∧ v.1 = u.1 + 1))

/-- Connected directed path `0 → 1 → ... → n + 1` on `Fin (n + 2)`. -/
def pathFull (n : ℕ) : Digraph (Fin (n + 2)) where
  Adj u v := u.1 < n + 1 ∧ v.1 = u.1 + 1

private instance (n : ℕ) : DecidableRel (pathFull n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 < n + 1 ∧ v.1 = u.1 + 1))

/-- Exact distances in `pathPlusIso n` from root `0`. -/
private theorem dist_pathPlusIso (n : ℕ) (v : Fin (n + 2)) :
    (v.1 ≤ n → dist (pathPlusIso n) 0 v = v.1) ∧
    (v.1 = n + 1 → dist (pathPlusIso n) 0 v = ⊤) := by
  have hwalk : ∀ k (u : Fin (n + 2)), HasWalkLen (pathPlusIso n) 0 k u → u.1 = k ∧ k ≤ n := by
    intro k
    induction k with
    | zero =>
      intro u hu; cases hu; exact ⟨rfl, Nat.zero_le n⟩
    | succ k ih =>
      intro u hu
      cases hu with
      | succ h1 h2 =>
        rename_i w
        rcases ih w h1 with ⟨hw, hkle⟩
        rcases h2 with ⟨hwlt, huw⟩
        exact ⟨by omega, by omega⟩
  have hex : ∀ k (hk : k ≤ n), HasWalkLen (pathPlusIso n) 0 k ⟨k, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; exact .zero
    | succ k ih =>
      intro hk
      exact .succ (ih (by omega)) ⟨by dsimp only; omega, rfl⟩
  constructor
  · intro hv
    apply le_antisymm
    · exact dist_le_of_hasWalkLen (by simpa using hex v.1 hv)
    · exact le_dist_of_forall_hasWalkLen fun k hk ↦ by
        rcases hwalk k v hk with ⟨heq, _⟩; exact_mod_cast le_of_eq heq
  · intro hv
    by_contra hne
    rcases (by
      cases hd : dist (pathPlusIso n) 0 v with
      | top => exact (hne hd).elim
      | coe k => exact ⟨k, hasWalkLen_of_dist_eq hd⟩ :
        ∃ k, HasWalkLen (pathPlusIso n) 0 k v) with ⟨k, hk⟩
    rcases hwalk k v hk with ⟨heq, hkle⟩
    omega

/-- Exact distances in `addEdge (pathPlusIso n) 0 ⟨n + 1, _⟩` from root `0`. -/
private theorem dist_pathPlusIso_add (n : ℕ) (v : Fin (n + 2)) :
    let G' := addEdge (pathPlusIso n) 0 ⟨n + 1, by omega⟩
    (v.1 ≤ n → dist G' 0 v = v.1) ∧
    (v.1 = n + 1 → dist G' 0 v = 1) := by
  let y : Fin (n + 2) := ⟨n + 1, by omega⟩
  let G' := addEdge (pathPlusIso n) 0 y
  have hwalk : ∀ k (u : Fin (n + 2)), HasWalkLen G' 0 k u →
      (u.1 ≤ n → u.1 = k) ∧ (u.1 = n + 1 → 1 ≤ k) := by
    intro k
    induction k with
    | zero =>
      intro u hu; cases hu; exact ⟨fun _ ↦ rfl, fun h ↦ by simp at h⟩
    | succ k ih =>
      intro u hu
      cases hu with
      | succ h1 h2 =>
        rename_i w
        rcases addEdge_adj.mp h2 with ⟨hwlt, huw⟩ | ⟨rfl, rfl⟩
        · rcases ih w h1 with ⟨hw1, _⟩
          have hwk := hw1 (by omega)
          exact ⟨fun _ ↦ by omega, fun h ↦ by omega⟩
        · exact ⟨fun h ↦ by simp [y] at h, fun _ ↦ by omega⟩
  constructor
  · intro hv
    apply le_antisymm
    · exact (dist_addEdge_le (pathPlusIso n) 0 0 y v).trans
        (le_of_eq ((dist_pathPlusIso n v).1 hv))
    · exact le_dist_of_forall_hasWalkLen fun k hk ↦ by
        exact_mod_cast le_of_eq ((hwalk k v hk).1 hv)
  · intro hv
    have hvy : v = y := Fin.ext hv
    subst hvy
    apply le_antisymm
    · have := dist_le_dist_add_one (addEdge_adj.mpr (Or.inr ⟨rfl, rfl⟩) : G'.Adj 0 y) (r := 0)
      rw [dist_self] at this; simpa using this
    · exact le_dist_of_forall_hasWalkLen fun k hk ↦ by
        exact_mod_cast (hwalk k y hk).2 rfl

/-- Exact distances in `pathFull n` and `addEdge (pathFull n) 0 ⟨n + 1, _⟩` from root `0`. -/
private theorem dist_pathFull_and_add (n : ℕ) (v : Fin (n + 2)) :
    dist (pathFull n) 0 v = v.1 ∧
    (v.1 ≤ n → dist (addEdge (pathFull n) 0 ⟨n + 1, by omega⟩) 0 v = v.1) ∧
    (v.1 = n + 1 → dist (addEdge (pathFull n) 0 ⟨n + 1, by omega⟩) 0 v = 1) := by
  let y : Fin (n + 2) := ⟨n + 1, by omega⟩
  let G' := addEdge (pathFull n) 0 y
  have hwalk0 : ∀ k (u : Fin (n + 2)), HasWalkLen (pathFull n) 0 k u → u.1 = k := by
    intro k
    induction k with
    | zero => intro u hu; cases hu; rfl
    | succ k ih =>
      intro u hu
      cases hu with
      | succ h1 h2 =>
        rename_i w
        have := ih w h1
        rcases h2 with ⟨_, huw⟩; omega
  have hex0 : ∀ k (hk : k ≤ n + 1), HasWalkLen (pathFull n) 0 k ⟨k, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; exact .zero
    | succ k ih => intro hk; exact .succ (ih (by omega)) ⟨by dsimp only; omega, rfl⟩
  have hdist0 : dist (pathFull n) 0 v = v.1 := le_antisymm
    (dist_le_of_hasWalkLen (by simpa using hex0 v.1 (by omega)))
    (le_dist_of_forall_hasWalkLen fun k hk ↦ by exact_mod_cast le_of_eq (hwalk0 k v hk))
  have hwalk1 : ∀ k (u : Fin (n + 2)), HasWalkLen G' 0 k u →
      (u.1 ≤ n → u.1 = k) ∧ (u.1 = n + 1 → 1 ≤ k) := by
    intro k
    induction k with
    | zero => intro u hu; cases hu; exact ⟨fun _ ↦ rfl, fun h ↦ by simp at h⟩
    | succ k ih =>
      intro u hu
      cases hu with
      | succ h1 h2 =>
        rename_i w
        rcases addEdge_adj.mp h2 with ⟨hwlt, huw⟩ | ⟨rfl, rfl⟩
        · by_cases hwn : w.1 ≤ n
          · have hwk := (ih w h1).1 hwn
            exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
          · omega
        · exact ⟨fun h ↦ by simp [y] at h, fun _ ↦ by omega⟩
  refine ⟨hdist0, fun hv ↦ le_antisymm
    ((dist_addEdge_le (pathFull n) 0 0 y v).trans (le_of_eq hdist0))
    (le_dist_of_forall_hasWalkLen fun k hk ↦ by exact_mod_cast le_of_eq ((hwalk1 k v hk).1 hv)),
    fun hv ↦ ?_⟩
  have hvy : v = y := Fin.ext hv
  subst hvy
  apply le_antisymm
  · have := dist_le_dist_add_one (addEdge_adj.mpr (Or.inr ⟨rfl, rfl⟩) : G'.Adj 0 y) (r := 0)
    rw [dist_self] at this; simpa using this
  · exact le_dist_of_forall_hasWalkLen fun k hk ↦ by exact_mod_cast (hwalk1 k y hk).2 rfl

/-- **Theorem 1 refutation (component-merging insertion, `main.tex` lines 395–405)**:
inserting `(0, n + 1)` into `pathPlusIso n` changes `pred` or `level` on **only 1 vertex**
(`|A_V| = 1`, `|incidentEdges| = 1`), yet Invariant I2 forces **every** valid post-update state
to renumber at least `n - 1` unaffected vertices (`2, ..., n`). -/
theorem affected_region_work_bound_false_insert_merge (n : ℕ)
    {S S' : BFSState (Fin (n + 2))}
    (hS : ValidBFSState (pathPlusIso n) 0 S)
    (hS' : ValidBFSState (addEdge (pathPlusIso n) 0 ⟨n + 1, by omega⟩) 0 S') :
    let G' := addEdge (pathPlusIso n) 0 ⟨n + 1, by omega⟩
    (affectedVertices S S').card = 1 ∧
    (incidentEdges G' (affectedVertices S S')).card = 1 ∧
    n - 1 ≤ (renumberedVertices S S').card := by
  let y : Fin (n + 2) := ⟨n + 1, by omega⟩
  let G' := addEdge (pathPlusIso n) 0 y
  have hS_lvl : ∀ v : Fin (n + 2),
      (v.1 ≤ n → S.level v = some v.1) ∧ (v.1 = n + 1 → S.level v = none) := by
    intro v
    constructor
    · intro hv; exact (hS.level_eq_some_iff_dist v v.1).mpr ((dist_pathPlusIso n v).1 hv)
    · intro hv
      cases h : S.level v with
      | none => rfl
      | some d =>
        have h1 := (hS.level_eq_some_iff_dist v d).mp h
        rw [(dist_pathPlusIso n v).2 hv] at h1; cases h1
  have hS'_lvl : ∀ v : Fin (n + 2),
      (v.1 ≤ n → S'.level v = some v.1) ∧ (v.1 = n + 1 → S'.level v = some 1) := by
    intro v
    constructor
    · intro hv; exact (hS'.level_eq_some_iff_dist v v.1).mpr ((dist_pathPlusIso_add n v).1 hv)
    · intro hv; exact (hS'.level_eq_some_iff_dist v 1).mpr ((dist_pathPlusIso_add n v).2 hv)
  have hpred_eq : ∀ v : Fin (n + 2), v ≠ y → S'.pred v = S.pred v := by
    intro v hvy
    have hvn : v.1 ≤ n := by have := v.2; have : v.1 ≠ n + 1 := fun h ↦ hvy (Fin.ext h); omega
    by_cases hv0 : v = 0
    · subst hv0; rw [hS.invI1.pred_root, hS'.invI1.pred_root]
    · have hvpos : 0 < v.1 := by
        cases h : v.1 with
        | zero => exact (hv0 (Fin.ext h)).elim
        | succ _ => omega
      have hlv : S.level v = some v.1 := (hS_lvl v).1 hvn
      have hlv' : S'.level v = some v.1 := (hS'_lvl v).1 hvn
      rcases Option.isSome_iff_exists.mp
        (hS.invI1.pred_isSome_of_ne_root (by rw [hlv]; rfl) hv0) with ⟨p, hp⟩
      rcases Option.isSome_iff_exists.mp
        (hS'.invI1.pred_isSome_of_ne_root (by rw [hlv']; rfl) hv0) with ⟨p', hp'⟩
      have hG : (pathPlusIso n).Adj p v := (hS.invI1.pred_spec hp).1
      have hG' : G'.Adj p' v := (hS'.invI1.pred_spec hp').1
      rcases addEdge_adj.mp hG' with hG'1 | ⟨_, h2⟩
      · have hpp' : p' = p := Fin.ext (by rcases hG with ⟨_, h1⟩; rcases hG'1 with ⟨_, h2⟩; omega)
        rw [hp, hp', hpp']
      · exact (hvy h2).elim
  have hAV : affectedVertices S S' = {y} := by
    ext v
    simp only [affectedVertices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      by_contra hne
      have hvn : v.1 ≤ n := by have := v.2; have : v.1 ≠ n + 1 := fun h1 ↦ hne (Fin.ext h1); omega
      rcases h with hp | hl
      · exact hp (hpred_eq v hne)
      · exact hl (((hS'_lvl v).1 hvn).trans ((hS_lvl v).1 hvn).symm)
    · rintro rfl
      right
      rw [(hS'_lvl y).2 rfl, (hS_lvl y).2 rfl]; simp
  have hAE : incidentEdges G' (affectedVertices S S') = {(0, y)} := by
    rw [hAV]
    ext ⟨a, b⟩
    simp only [incidentEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hadj, rfl | rfl⟩
      · rcases addEdge_adj.mp hadj with ⟨hlt, _⟩ | ⟨h1, rfl⟩
        · simp [y] at hlt
        · exact ⟨h1, rfl⟩
      · rcases addEdge_adj.mp hadj with ⟨hlt, h2⟩ | ⟨rfl, _⟩
        · simp [y] at h2; omega
        · exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨addEdge_adj.mpr (Or.inr ⟨rfl, rfl⟩), Or.inr rfl⟩
  -- For every `2 ≤ k ≤ n`, `S.bfsInt k = some k` while `S'.bfsInt k = some (k + 1)`.
  have hrenum : ∀ v : Fin (n + 2), 2 ≤ v.1 → v.1 ≤ n → v ∈ renumberedVertices S S' := by
    intro v hv2 hvn
    simp only [renumberedVertices, Finset.mem_filter, Finset.mem_univ, true_and]
    have huniq_S : ∀ w : Fin (n + 2), S.level w = some v.1 → w = v := by
      intro w hlw
      by_cases hwn : w.1 ≤ n
      · rw [(hS_lvl w).1 hwn] at hlw; exact Fin.ext (Option.some.inj hlw)
      · have hw1 : w.1 = n + 1 := by omega
        rw [(hS_lvl w).2 hw1] at hlw; cases hlw
    have huniq_S' : ∀ w : Fin (n + 2), S'.level w = some v.1 → w = v := by
      intro w hlw
      by_cases hwn : w.1 ≤ n
      · rw [(hS'_lvl w).1 hwn] at hlw; exact Fin.ext (Option.some.inj hlw)
      · have hw1 : w.1 = n + 1 := by omega
        rw [(hS'_lvl w).2 hw1] at hlw; have := Option.some.inj hlw; omega
    have hbi := bfsInt_eq_card_lt_of_unique hS ((hS_lvl v).1 hvn) huniq_S
    have hbi' := bfsInt_eq_card_lt_of_unique hS' ((hS'_lvl v).1 hvn) huniq_S'
    rw [hbi, hbi']
    intro heq
    have hcard_eq := Option.some.inj heq
    let A0 := Finset.univ.filter fun u : Fin (n + 2) ↦ ∃ k < v.1, S.level u = some k
    let A1 := Finset.univ.filter fun u : Fin (n + 2) ↦ ∃ k < v.1, S'.level u = some k
    have hsub : A0 ⊆ A1 := by
      intro u hu
      simp only [A0, A1, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rcases hu with ⟨k, hk, hlu⟩
      by_cases hun : u.1 ≤ n
      · rw [(hS_lvl u).1 hun] at hlu
        exact ⟨k, hk, ((hS'_lvl u).1 hun).trans hlu⟩
      · have hu1 : u.1 = n + 1 := by omega
        rw [(hS_lvl u).2 hu1] at hlu; cases hlu
    have hy_in_A1 : y ∈ A1 := by
      simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨1, by omega, (hS'_lvl y).2 rfl⟩
    have hy_not_A0 : y ∉ A0 := by
      simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
      intro k _ hlu; rw [(hS_lvl y).2 rfl] at hlu; cases hlu
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun h ↦ hy_not_A0 (h ▸ hy_in_A1)⟩)
    change A1.card = A0.card at hcard_eq
    omega
  refine ⟨by rw [hAV, Finset.card_singleton], by rw [hAE, Finset.card_singleton], ?_⟩
  let mid : Finset (Fin (n + 2)) := Finset.univ.filter fun v ↦ 2 ≤ v.1 ∧ v.1 ≤ n
  have hmid_sub : mid ⊆ renumberedVertices S S' := fun v hv ↦ by
    simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact hrenum v hv.1 hv.2
  have hmid_card : n - 1 ≤ mid.card := by
    let g : Fin (n - 1) → Fin (n + 2) := fun j ↦ ⟨j.1 + 2, by omega⟩
    have hg : Function.Injective g := fun a b hab ↦ Fin.ext (by
      have := congrArg Fin.val hab; dsimp [g] at this; omega)
    have hgsub : Finset.univ.image g ⊆ mid := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨⟨j, hj⟩, _, rfl⟩
      simp only [mid, g, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have := Finset.card_le_card hgsub
    rwa [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin] at this
  exact hmid_card.trans (Finset.card_le_card hmid_sub)

/-- **Theorem 1 refutation (tree-edge deletion, `main.tex` lines 395–405)**:
deleting tree edge `(0, n + 1)` from `addEdge (pathPlusIso n) 0 (n + 1)` changes `pred` or `level`
on **only 1 vertex** (`|A_V| = 1`, `|incidentEdges| = 1`), yet Invariant I2 forces **every** valid
post-deletion state to renumber at least `n - 1` unaffected vertices. -/
theorem affected_region_work_bound_false_delete (n : ℕ)
    {S S' : BFSState (Fin (n + 2))}
    (hS : ValidBFSState (addEdge (pathPlusIso n) 0 ⟨n + 1, by omega⟩) 0 S)
    (hS' : ValidBFSState
      (delEdge (addEdge (pathPlusIso n) 0 ⟨n + 1, by omega⟩) 0 ⟨n + 1, by omega⟩) 0 S') :
    let G := addEdge (pathPlusIso n) 0 ⟨n + 1, by omega⟩
    (affectedVertices S S').card = 1 ∧
    (incidentEdges G (affectedVertices S S')).card = 1 ∧
    n - 1 ≤ (renumberedVertices S S').card := by
  let y : Fin (n + 2) := ⟨n + 1, by omega⟩
  have hdel_eq : delEdge (addEdge (pathPlusIso n) 0 y) 0 y = pathPlusIso n := by
    ext u v
    simp only [delEdge_adj, addEdge_adj]
    constructor
    · rintro ⟨hG | hxy, hne⟩
      · exact hG
      · exact (hne hxy).elim
    · intro hG
      refine ⟨Or.inl hG, fun ⟨_, hv⟩ ↦ ?_⟩
      rcases hG with ⟨hlt, hvu⟩
      have hv' : v.1 = n + 1 := congrArg Fin.val hv
      omega
  have hS'_iso : ValidBFSState (pathPlusIso n) 0 S' := hdel_eq ▸ hS'
  rcases affected_region_work_bound_false_insert_merge n hS'_iso hS with ⟨h1, h2, h3⟩
  have hAV_symm : affectedVertices S S' = affectedVertices S' S := by
    ext v; simp only [affectedVertices, Finset.mem_filter, Finset.mem_univ, true_and, ne_comm]
  have hR_symm : renumberedVertices S S' = renumberedVertices S' S := by
    ext v; simp only [renumberedVertices, Finset.mem_filter, Finset.mem_univ, true_and, ne_comm]
  rw [hAV_symm, hR_symm]
  exact ⟨h1, h2, h3⟩

/-- **Theorem 1 refutation (connected-graph insertion, `main.tex` lines 395–405)**:
even when all vertices are already reachable before insertion, adding shortcut `(0, n + 1)` to the
directed path `0 → 1 → ... → n + 1` changes `pred` or `level` on **only 1 vertex** (`|A_V| = 1`,
`|incidentEdges| ≤ 2`), yet Invariant I2 forces **every** valid post-update state to renumber at
least `n - 1` unaffected vertices (`2, ..., n`). -/
theorem affected_region_work_bound_false_insert_connected (n : ℕ) (hn : 1 ≤ n)
    {S S' : BFSState (Fin (n + 2))}
    (hS : ValidBFSState (pathFull n) 0 S)
    (hS' : ValidBFSState (addEdge (pathFull n) 0 ⟨n + 1, by omega⟩) 0 S') :
    let G' := addEdge (pathFull n) 0 ⟨n + 1, by omega⟩
    (affectedVertices S S').card = 1 ∧
    (incidentEdges G' (affectedVertices S S')).card ≤ 2 ∧
    n - 1 ≤ (renumberedVertices S S').card := by
  let y : Fin (n + 2) := ⟨n + 1, by omega⟩
  let G' := addEdge (pathFull n) 0 y
  have hS_lvl : ∀ v : Fin (n + 2), S.level v = some v.1 := fun v ↦
    (hS.level_eq_some_iff_dist v v.1).mpr (dist_pathFull_and_add n v).1
  have hS'_lvl : ∀ v : Fin (n + 2),
      (v.1 ≤ n → S'.level v = some v.1) ∧ (v.1 = n + 1 → S'.level v = some 1) := fun v ↦
    ⟨fun hv ↦ (hS'.level_eq_some_iff_dist v v.1).mpr ((dist_pathFull_and_add n v).2.1 hv),
     fun hv ↦ (hS'.level_eq_some_iff_dist v 1).mpr ((dist_pathFull_and_add n v).2.2 hv)⟩
  have hpred_eq : ∀ v : Fin (n + 2), v ≠ y → S'.pred v = S.pred v := by
    intro v hvy
    have hvn : v.1 ≤ n := by have := v.2; have : v.1 ≠ n + 1 := fun h ↦ hvy (Fin.ext h); omega
    by_cases hv0 : v = 0
    · subst hv0; rw [hS.invI1.pred_root, hS'.invI1.pred_root]
    · rcases Option.isSome_iff_exists.mp
        (hS.invI1.pred_isSome_of_ne_root (by rw [hS_lvl v]; rfl) hv0) with ⟨p, hp⟩
      rcases Option.isSome_iff_exists.mp
        (hS'.invI1.pred_isSome_of_ne_root (by rw [(hS'_lvl v).1 hvn]; rfl) hv0) with ⟨p', hp'⟩
      have hG : (pathFull n).Adj p v := (hS.invI1.pred_spec hp).1
      have hG' : G'.Adj p' v := (hS'.invI1.pred_spec hp').1
      rcases addEdge_adj.mp hG' with hG'1 | ⟨_, h2⟩
      · have hpp' : p' = p := Fin.ext (by rcases hG with ⟨_, h1⟩; rcases hG'1 with ⟨_, h2⟩; omega)
        rw [hp, hp', hpp']
      · exact (hvy h2).elim
  have hAV : affectedVertices S S' = {y} := by
    ext v
    simp only [affectedVertices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      by_contra hne
      have hvn : v.1 ≤ n := by have := v.2; have : v.1 ≠ n + 1 := fun h1 ↦ hne (Fin.ext h1); omega
      rcases h with hp | hl
      · exact hp (hpred_eq v hne)
      · exact hl (((hS'_lvl v).1 hvn).trans (hS_lvl v).symm)
    · rintro rfl
      right
      rw [(hS'_lvl y).2 rfl, hS_lvl y]
      intro heq; have := Option.some.inj heq; simp [y] at this; omega
  have hAE_sub : incidentEdges G' (affectedVertices S S') ⊆
      {(0, y), (⟨n, by omega⟩, y)} := by
    rw [hAV]
    intro ⟨a, b⟩ hab
    simp only [incidentEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.mem_insert, Prod.mk.injEq] at hab ⊢
    rcases hab with ⟨hadj, rfl | rfl⟩
    · rcases addEdge_adj.mp hadj with ⟨hlt, _⟩ | ⟨h1, rfl⟩
      · simp [y] at hlt
      · exact Or.inl ⟨h1, rfl⟩
    · rcases addEdge_adj.mp hadj with ⟨hlt, h2⟩ | ⟨rfl, _⟩
      · right; exact ⟨Fin.ext (by simp [y] at h2; dsimp only; omega), rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
  have hrenum : ∀ v : Fin (n + 2), 2 ≤ v.1 → v.1 ≤ n → v ∈ renumberedVertices S S' := by
    intro v hv2 hvn
    simp only [renumberedVertices, Finset.mem_filter, Finset.mem_univ, true_and]
    have huniq_S : ∀ w : Fin (n + 2), S.level w = some v.1 → w = v := fun w hlw ↦ by
      rw [hS_lvl w] at hlw; exact Fin.ext (Option.some.inj hlw)
    have huniq_S' : ∀ w : Fin (n + 2), S'.level w = some v.1 → w = v := fun w hlw ↦ by
      by_cases hwn : w.1 ≤ n
      · rw [(hS'_lvl w).1 hwn] at hlw; exact Fin.ext (Option.some.inj hlw)
      · have hw1 : w.1 = n + 1 := by omega
        rw [(hS'_lvl w).2 hw1] at hlw; have := Option.some.inj hlw; omega
    have hbi := bfsInt_eq_card_lt_of_unique hS (hS_lvl v) huniq_S
    have hbi' := bfsInt_eq_card_lt_of_unique hS' ((hS'_lvl v).1 hvn) huniq_S'
    rw [hbi, hbi']
    intro heq
    have hcard_eq := Option.some.inj heq
    let A0 := Finset.univ.filter fun u : Fin (n + 2) ↦ ∃ k < v.1, S.level u = some k
    let A1 := Finset.univ.filter fun u : Fin (n + 2) ↦ ∃ k < v.1, S'.level u = some k
    have hsub : A0 ⊆ A1 := by
      intro u hu
      simp only [A0, A1, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rcases hu with ⟨k, hk, hlu⟩
      rw [hS_lvl u] at hlu
      have huk : u.1 = k := Option.some.inj hlu
      exact ⟨k, hk, ((hS'_lvl u).1 (by omega)).trans (by rw [huk])⟩
    have hy_in_A1 : y ∈ A1 := by
      simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨1, by omega, (hS'_lvl y).2 rfl⟩
    have hy_not_A0 : y ∉ A0 := by
      simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
      intro k hk hlu; rw [hS_lvl y] at hlu; have := Option.some.inj hlu; simp [y] at this; omega
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun h ↦ hy_not_A0 (h ▸ hy_in_A1)⟩)
    change A1.card = A0.card at hcard_eq
    omega
  refine ⟨by rw [hAV, Finset.card_singleton],
    (Finset.card_le_card hAE_sub).trans (Finset.card_le_two), ?_⟩
  let mid : Finset (Fin (n + 2)) := Finset.univ.filter fun v ↦ 2 ≤ v.1 ∧ v.1 ≤ n
  have hmid_sub : mid ⊆ renumberedVertices S S' := fun v hv ↦ by
    simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact hrenum v hv.1 hv.2
  have hmid_card : n - 1 ≤ mid.card := by
    let g : Fin (n - 1) → Fin (n + 2) := fun j ↦ ⟨j.1 + 2, by omega⟩
    have hg : Function.Injective g := fun a b hab ↦ Fin.ext (by
      have := congrArg Fin.val hab; dsimp [g] at this; omega)
    have hgsub : Finset.univ.image g ⊆ mid := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨⟨j, hj⟩, _, rfl⟩
      simp only [mid, g, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have := Finset.card_le_card hgsub
    rwa [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin] at this
  exact hmid_card.trans (Finset.card_le_card hmid_sub)

/-- Constructible `AdjLists` for any decidable finite digraph (canonical enumeration via
`Finset.univ.toList`). -/
private noncomputable def mkAdjLists [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] : AdjLists G :=
  AdjLists.ofFintype G

/-- **Formal negation of literal Theorem 1 for edge insertions (`main.tex` lines 395–405)**:
there is no universal constant `C` bounding the number of vertices renumbered under Invariant I2
by `C * (|A_V| + |incidentEdges G' A_V|)`. -/
theorem no_affected_region_linear_bound_insert :
    ¬ ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V)
      (r x y : V) (S S' : BFSState V),
      ValidBFSState G r S → ValidBFSState (addEdge G x y) r S' →
      (renumberedVertices S S').card ≤
        C * ((affectedVertices S S').card +
          (incidentEdges (addEdge G x y) (affectedVertices S S')).card) := by
  rintro ⟨C, hC⟩
  let n := 2 * C + 2
  let y : Fin (n + 2) := ⟨n + 1, by omega⟩
  classical
  let A0 := mkAdjLists (pathPlusIso n)
  let A1 := mkAdjLists (addEdge (pathPlusIso n) 0 y)
  let S := staticBFS A0 0
  let S' := staticBFS A1 0
  have hS : ValidBFSState (pathPlusIso n) 0 S := staticBFS_valid A0 0
  have hS' : ValidBFSState (addEdge (pathPlusIso n) 0 y) 0 S' := staticBFS_valid A1 0
  rcases affected_region_work_bound_false_insert_merge n hS hS' with ⟨hAV, hAE, hR⟩
  have hbound := hC (Fin (n + 2)) (pathPlusIso n) 0 0 y S S' hS hS'
  rw [hAV, hAE] at hbound
  omega

/-- **Formal negation of literal Theorem 1 for edge deletions (`main.tex` lines 395–405)**:
there is no universal constant `C` bounding the number of vertices renumbered under Invariant I2
after a deletion by `C * (|A_V| + |incidentEdges G A_V|)`. -/
theorem no_affected_region_linear_bound_delete :
    ¬ ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V)
      (r x y : V) (S S' : BFSState V),
      ValidBFSState G r S → ValidBFSState (delEdge G x y) r S' →
      (renumberedVertices S S').card ≤
        C * ((affectedVertices S S').card + (incidentEdges G (affectedVertices S S')).card) := by
  rintro ⟨C, hC⟩
  let n := 2 * C + 2
  let y : Fin (n + 2) := ⟨n + 1, by omega⟩
  classical
  let G := addEdge (pathPlusIso n) 0 y
  let A0 := mkAdjLists G
  let A1 := mkAdjLists (delEdge G 0 y)
  let S := staticBFS A0 0
  let S' := staticBFS A1 0
  have hS : ValidBFSState G 0 S := staticBFS_valid A0 0
  have hS' : ValidBFSState (delEdge G 0 y) 0 S' := staticBFS_valid A1 0
  rcases affected_region_work_bound_false_delete n hS hS' with ⟨hAV, hAE, hR⟩
  have hbound := hC (Fin (n + 2)) G 0 0 y S S' hS hS'
  rw [hAV, hAE] at hbound
  omega

/-! ### Sharp repaired Theorem 1 (both Algorithm 1 and Algorithm 2) -/

/-- **Repaired Theorem 1** (sharp work bound and invariant preservation for both Algorithm 1 and
Algorithm 2, replacing the refuted literal `O(|A_V| + |A_E|)` global bound of `main.tex` lines
395–405):
1. **Incremental update (`incBFS`)**: preserves `ValidBFSState` (I1–I3, BFST, BFS ordering, exact
   distances); outgoing graph-edge scans are strictly localized to the updated BFST subtree rooted
   at `y` (each scanned vertex visited at most once); total steps satisfy both the subtree-localized
   bound `1 + 2 * |V_T'| + ∑_{q ∈ scanned} deg⁺(q)` and the worst-case `O(n + m)` bound.
2. **Decremental update (`decBFS`)**: preserves `ValidBFSState` (I1–I3, BFST, BFS ordering, exact
   distances); incoming graph-edge scans are strictly localized to the pre-deletion detached subtree
   rooted at `y` (each vertex visited at most once); total steps satisfy both the subtree-localized
   bound `4 * |V_T| + ∑_{q ∈ preScan} deg⁻(q)` and the worst-case `O(n + m)` bound. -/
theorem repaired_affected_region_work_bound [Fintype V] [DecidableEq V] {G : Digraph V} {r x y : V}
    {S : BFSState V} (hS : ValidBFSState G r S)
    (A_inc : AdjLists (addEdge G x y)) (A_dec : AdjLists (delEdge G x y)) :
    let resInc := incBFS A_inc S
    let resDec := decBFS A_dec S
    ValidBFSState (addEdge G x y) r resInc.1 ∧
    IsBFSTree (addEdge G x y) resInc.1.treeDigraph r ∧
    IsBFSOrdering (addEdge G x y) resInc.1.bfsRevInt ∧
    resInc.2.scannedVertices.Nodup ∧
    (∀ q ∈ resInc.2.scannedVertices, Relation.ReflTransGen resInc.1.treeDigraph.Adj y q) ∧
    resInc.2.edgesScanned = (resInc.2.scannedVertices.map fun q ↦ (A_inc.adjSucc q).length).sum ∧
    resInc.2.totalSteps ≤ 1 + 2 * Fintype.card V + ∑ v : V, (A_inc.adjSucc v).length ∧
    ValidBFSState (delEdge G x y) r resDec.1 ∧
    IsBFSTree (delEdge G x y) resDec.1.treeDigraph r ∧
    IsBFSOrdering (delEdge G x y) resDec.1.bfsRevInt ∧
    resDec.2.preScanVertices.Nodup ∧
    (∀ q ∈ resDec.2.preScanVertices, InSubtree S y q) ∧
    resDec.2.preScanEdges = (resDec.2.preScanVertices.map fun q ↦ (A_dec.adjPred q).length).sum ∧
    resDec.2.totalSteps ≤ 4 * Fintype.card V + ∑ v : V, (A_dec.adjPred v).length := by
  have hIncS := incBFS_scanned_in_subtree A_inc hS
  have hIncW := incBFS_work_bound A_inc hS
  have hDecS := decBFS_prescan_in_subtree A_dec hS
  have hDecW := decBFS_work_bound A_dec hS
  exact ⟨incBFS_valid A_inc hS, incBFS_isBFSTree A_inc hS, incBFS_isBFSOrdering A_inc hS,
    hIncS.1, hIncS.2, hIncW.2.2.2.1, hIncW.2.2.2.2.2,
    decBFS_valid A_dec hS, decBFS_isBFSTree A_dec hS, decBFS_isBFSOrdering A_dec hS,
    hDecS.1, hDecS.2.1, hDecS.2.2, hDecW.2⟩

/-! ### Tight worst-case `Ω(n + m)` witness (`main.tex` line 401: `Θ(n + m)`) -/

/-- Root `0` isolated from a complete loopless digraph on `{1, ..., n}` (`Fin (n + 1)`). -/
def isolatedPlusClique (n : ℕ) : Digraph (Fin (n + 1)) where
  Adj u v := 0 < u.1 ∧ 0 < v.1 ∧ u ≠ v

private instance (n : ℕ) : DecidableRel (isolatedPlusClique n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (0 < u.1 ∧ 0 < v.1 ∧ u ≠ v))

/-- **Tight worst-case `Ω(n + m)` lower bound (`main.tex` line 401)**:
for every `n ≥ 1`, deleting bridge edge `(0, 1)` from `addEdge (isolatedPlusClique n) 0 1`
(which has `n + 1` vertices and `m = n * (n - 1) + 1` edges) detaches the entire `n`-vertex clique
and forces `decBFS` to visit all `n` clique vertices and inspect all `n * (n - 1)` internal clique
edges during Stage 1, achieving `totalSteps ≥ n + n * (n - 1)` — matching the `O(n + m)` upper
bound up to constant factors. -/
theorem worst_case_omega_nm (n : ℕ) (hn : 1 ≤ n) :
    let y : Fin (n + 1) := ⟨1, by omega⟩
    let G := addEdge (isolatedPlusClique n) 0 y
    let G' := delEdge G 0 y
    ∃ (A : AdjLists G') (S : BFSState (Fin (n + 1))),
      ValidBFSState G 0 S ∧
      ValidBFSState G' 0 (decBFS A S).1 ∧
      n + n * (n - 1) ≤ (decBFS A S).2.totalSteps := by
  classical
  let y : Fin (n + 1) := ⟨1, by omega⟩
  let G := addEdge (isolatedPlusClique n) 0 y
  let G' := delEdge G 0 y
  let A0 := mkAdjLists G
  let A1 := mkAdjLists G'
  let S := staticBFS A0 0
  have hS : ValidBFSState G 0 S := staticBFS_valid A0 0
  have hS' : ValidBFSState G' 0 (decBFS A1 S).1 := decBFS_valid A1 hS
  refine ⟨A1, S, hS, hS', ?_⟩
  have hG'_eq : G' = isolatedPlusClique n := by
    ext u v
    simp only [G', G, delEdge_adj, addEdge_adj]
    constructor
    · rintro ⟨h | h0, hne⟩
      · exact h
      · exact (hne h0).elim
    · intro h
      refine ⟨Or.inl h, fun ⟨hu0, _⟩ ↦ ?_⟩
      rcases h with ⟨hpos, _, _⟩; rw [hu0] at hpos; simp at hpos
  have hreachG : ∀ v : Fin (n + 1), Relation.ReflTransGen G.Adj 0 v := by
    intro v
    by_cases hv0 : v = 0
    · subst hv0; exact .refl
    · by_cases hvy : v = y
      · subst hvy; exact Relation.ReflTransGen.single (addEdge_adj.mpr (Or.inr ⟨rfl, rfl⟩))
      · exact (Relation.ReflTransGen.single (addEdge_adj.mpr (Or.inr ⟨rfl, rfl⟩))).tail
          (addEdge_adj.mpr (Or.inl ⟨by simp [y], by
            cases hv1 : v.1 with
            | zero => exact (hv0 (Fin.ext hv1)).elim
            | succ _ => omega, Ne.symm hvy⟩))
  have hpy : S.pred y = some 0 := by
    have hly : (S.level y).isSome = true := (hS.reach_iff y).mpr (hreachG y)
    have hy0 : y ≠ 0 := by intro h; have := congrArg Fin.val h; simp [y] at this
    rcases Option.isSome_iff_exists.mp (hS.invI1.pred_isSome_of_ne_root hly hy0) with ⟨p, hp⟩
    rcases hS.invI1.pred_spec hp with ⟨hGpy, dp, hdp, hdy⟩
    have hdist_y : dist G 0 y = 1 := le_antisymm
      (by have := dist_le_dist_add_one (addEdge_adj.mpr (Or.inr ⟨rfl, rfl⟩) : G.Adj 0 y) (r := 0)
          rw [dist_self] at this; simpa using this)
      (le_dist_of_forall_hasWalkLen fun k hk ↦ by
        cases k with
        | zero =>
          exfalso
          generalize hv : y = v at hk
          cases hk
          exact hy0 hv
        | succ m => exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
    have h1 := (hS.level_eq_some_iff_dist y (dp + 1)).mp hdy
    rw [hdist_y] at h1
    have hdp0 : dp = 0 := by have : dp + 1 = 1 := (Nat.cast_injective h1).symm; omega
    subst hdp0
    have hp0 : p = 0 := by
      have hdist_p := (hS.level_eq_some_iff_dist p 0).mp hdp
      cases hwk : hasWalkLen_of_dist_eq hdist_p
      rfl
    exact hp0 ▸ hp
  have hall_sub : ∀ v : Fin (n + 1), v ≠ 0 → InSubtree S y v := by
    intro v hv0
    have htree_reach : Relation.ReflTransGen S.treeDigraph.Adj 0 v :=
      (hS.isBFSTree.reachable_iff v).mpr (hreachG v)
    rcases Relation.ReflTransGen.cases_head htree_reach with h0v | ⟨w, h0w, hwv⟩
    · exact (hv0 h0v.symm).elim
    · have hpw : S.pred w = some 0 := (BFSState.treeDigraph_adj S 0 w).mp h0w
      have hG0w : G.Adj 0 w := (hS.invI1.pred_spec hpw).1
      rcases addEdge_adj.mp hG0w with ⟨hpos, _, _⟩ | ⟨_, hwy⟩
      · simp at hpos
      · exact hwy ▸ hwv
  rcases decBFS_spec A1 hS with ⟨_, _, hnd, _, hiff, hvis_len, hedges, _, _, _⟩
  have hpre_iff : ∀ v : Fin (n + 1), v ∈ (decBFS A1 S).2.preScanVertices ↔ v ≠ 0 := by
    intro v
    rw [hiff hpy v]
    exact ⟨fun hs ↦ (hs.ne_root_and_parent hS hpy).1, hall_sub v⟩
  let nz : Finset (Fin (n + 1)) := Finset.univ.filter fun v ↦ v ≠ 0
  have hnz_eq : (decBFS A1 S).2.preScanVertices.toFinset = nz := by
    ext v; simp [nz, hpre_iff]
  have hnz_card : nz.card = n := by
    have h1 : nz = Finset.univ.erase 0 := by ext v; simp [nz]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
    omega
  have hvis_eq : (decBFS A1 S).2.preScanVisited = n := by
    rw [hvis_len, ← List.toFinset_card_of_nodup hnd, hnz_eq, hnz_card]
  have hdeg_eq : ∀ q ∈ nz, (A1.adjPred q).length = n - 1 := by
    intro q hq
    have hq0 : q ≠ 0 := (Finset.mem_filter.mp hq).2
    have hqpos : 0 < q.1 := by
      cases h : q.1 with
      | zero => exact (hq0 (Fin.ext h)).elim
      | succ _ => omega
    have hset : (A1.adjPred q).toFinset = nz.erase q := by
      ext u
      simp only [List.mem_toFinset, A1.mem_pred_iff, hG'_eq, isolatedPlusClique, Finset.mem_erase,
        nz, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hupos, _, huq⟩
        exact ⟨huq, fun h ↦ by rw [h] at hupos; simp at hupos⟩
      · rintro ⟨huq, hu0⟩
        exact ⟨by cases h : u.1 with
          | zero => exact (hu0 (Fin.ext h)).elim
          | succ _ => omega, hqpos, huq⟩
    rw [← List.toFinset_card_of_nodup (A1.nodup_pred q), hset,
      Finset.card_erase_of_mem hq, hnz_card]
  have hedges_eq : (decBFS A1 S).2.preScanEdges = n * (n - 1) := by
    rw [hedges, ← List.sum_toFinset _ hnd, hnz_eq, Finset.sum_congr rfl hdeg_eq,
      Finset.sum_const, smul_eq_mul, hnz_card]
  rw [DecWork.totalSteps_eq]
  omega

/-! ### Joint non-vacuity witness on a non-degenerate graph with cycle, merge, and reattachment -/

/-- Concrete 5-vertex directed graph (`0 → 1 → 2 → 3`, `1 → 3`, `2 → 1`, isolated vertex `4`)
demonstrating joint non-vacuity of `ValidBFSState`, `staticBFS`, `incBFS` (component merge +
shortcut), and `decBFS` (tree-edge deletion with reattachment). -/
private def demoDigraph : Digraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 1)

private instance : DecidableRel demoDigraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _))

/-- Joint non-vacuity witness: on the 5-vertex cyclic graph `demoDigraph` rooted at `0`, `staticBFS`
produces a genuine non-degenerate `ValidBFSState` (4 reachable vertices, 1 isolated vertex),
`incBFS` merges vertex `4` into the BFST upon inserting `(1, 4)` (raising `bfsRevInt.length` to 5),
and `decBFS` repairs the BFST upon deleting tree edge `(1, 3)` by reattaching `3` via `2 → 3`
(raising `dist` to `3` from `2` to `3` while keeping all 5 vertices reachable). -/
theorem nonvacuity_dynamic_bfs :
    ∃ (G : Digraph (Fin 5)) (S₀ S₁ S₂ : BFSState (Fin 5)),
      ValidBFSState G 0 S₀ ∧
      ValidBFSState (addEdge G 1 4) 0 S₁ ∧
      ValidBFSState (delEdge (addEdge G 1 4) 1 3) 0 S₂ ∧
      S₀.level 4 = none ∧
      S₁.level 4 = some 2 ∧
      S₁.level 3 = some 2 ∧
      S₂.level 3 = some 3 := by
  classical
  let G := demoDigraph
  let G₁ := addEdge G 1 4
  let G₂ := delEdge G₁ 1 3
  let A₀ := mkAdjLists G
  let A₁ := mkAdjLists G₁
  let A₂ := mkAdjLists G₂
  let S₀ := staticBFS A₀ 0
  let S₁ := (incBFS A₁ S₀).1
  let S₂ := (decBFS A₂ S₁).1
  have hS₀ : ValidBFSState G 0 S₀ := staticBFS_valid A₀ 0
  have hS₁ : ValidBFSState G₁ 0 S₁ := incBFS_valid A₁ hS₀
  have hS₂ : ValidBFSState G₂ 0 S₂ := decBFS_valid A₂ hS₁
  refine ⟨G, S₀, S₁, S₂, hS₀, hS₁, hS₂, ?_, ?_, ?_, ?_⟩
  · -- `4` is unreachable in `demoDigraph`
    cases h : S₀.level 4 with
    | none => rfl
    | some d =>
      exfalso
      have hr := (hS₀.reach_iff 4).mp (by rw [h]; rfl)
      rcases Relation.ReflTransGen.cases_tail hr with h04 | ⟨a, _, ha4⟩
      · simp at h04
      · rcases ha4 with ⟨_, h4⟩ | ⟨_, h4⟩ | ⟨_, h4⟩ | ⟨_, h4⟩ | ⟨_, h4⟩ <;> simp at h4
  · -- `dist G₁ 0 4 = 2` via `0 → 1 → 4`
    apply (hS₁.level_eq_some_iff_dist 4 2).mpr
    apply le_antisymm
    · exact dist_le_of_hasWalkLen (HasWalkLen.succ
        (HasWalkLen.succ HasWalkLen.zero (addEdge_adj.mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))))
        (addEdge_adj.mpr (Or.inr ⟨rfl, rfl⟩)))
    · refine le_dist_of_forall_hasWalkLen fun k hk ↦ ?_
      cases hk with
      | succ h1 h2 =>
        rename_i a
        have ha1 : a = 1 := by
          rcases addEdge_adj.mp h2 with hG | ⟨rfl, _⟩
          · rcases hG with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h
          · rfl
        subst ha1
        cases h1 with
        | succ _ _ => exact_mod_cast Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
  · -- `dist G₁ 0 3 = 2` via `0 → 1 → 3`
    apply (hS₁.level_eq_some_iff_dist 3 2).mpr
    apply le_antisymm
    · exact dist_le_of_hasWalkLen (HasWalkLen.succ
        (HasWalkLen.succ HasWalkLen.zero (addEdge_adj.mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))))
        (addEdge_adj.mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
    · refine le_dist_of_forall_hasWalkLen fun k hk ↦ ?_
      cases hk with
      | succ h1 h2 =>
        rename_i a
        have ha0 : a ≠ 0 := by
          intro h; subst h
          rcases addEdge_adj.mp h2 with hG | ⟨h, _⟩
          · rcases hG with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
          · simp at h
        cases h1 with
        | zero => exact (ha0 rfl).elim
        | succ _ _ => exact_mod_cast Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
  · -- `dist G₂ 0 3 = 3` via `0 → 1 → 2 → 3` (since `(1, 3)` was deleted!)
    apply (hS₂.level_eq_some_iff_dist 3 3).mpr
    apply le_antisymm
    · exact dist_le_of_hasWalkLen (HasWalkLen.succ
        (HasWalkLen.succ
          (HasWalkLen.succ HasWalkLen.zero
            (delEdge_adj.mpr ⟨addEdge_adj.mpr (Or.inl (Or.inl ⟨rfl, rfl⟩)), by simp⟩))
          (delEdge_adj.mpr ⟨addEdge_adj.mpr (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))), by simp⟩))
        (delEdge_adj.mpr ⟨addEdge_adj.mpr (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))), by simp⟩))
    · refine le_dist_of_forall_hasWalkLen fun k hk ↦ ?_
      cases hk with
      | succ h1 h2 =>
        rename_i a
        have ha2 : a = 2 := by
          rcases delEdge_adj.mp h2 with ⟨h12, hne⟩
          rcases addEdge_adj.mp h12 with hG | ⟨_, h⟩
          · rcases hG with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h⟩
            · simp at h
            · simp at h
            · rfl
            · exact (hne ⟨rfl, rfl⟩).elim
            · simp at h
          · simp at h
        subst ha2
        cases h1 with
        | succ h11 h12 =>
          rename_i b
          have hb1 : b = 1 := by
            rcases delEdge_adj.mp h12 with ⟨h12', _⟩
            rcases addEdge_adj.mp h12' with hG | ⟨_, h⟩
            · rcases hG with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
              · simp at h
              · rfl
              · simp at h
              · simp at h
              · simp at h
            · simp at h
          subst hb1
          cases h11 with
          | succ _ _ =>
            exact_mod_cast Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))

end WorkBound

end

end Papers.arxiv_2604_12370
