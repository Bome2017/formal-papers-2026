module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Iľkovič, "$L_2$ Turán Problems for
   Small Tournaments and Stability", arXiv:2609.05042, https://arxiv.org/abs/2609.05042.
   Original paper copyright (c) 2026 Daniel Iľkovič, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.Copy
public import PaperLib.Combinatorics.Digraph.Tournament

/-!
# Core Definitions, Small Tournaments, and Extremal Constructions for Out-Degree $L_2$ Turán Theory

This module develops the foundational definitions, small self-converse tournament models, complete
multipartite directed Turán graphs, and extremal $R_4$-free constructions for
`arXiv:2609.05042`, proved under standard Lean axioms:

1. **Out-degree $L_2$ norm squared and $L_2$ Turán numbers**:
   `outDegreeSqSum` ($\|d^+_D\|_2^2 = \sum_{v \in V(D)} d^+_D(v)^2$) and `exL2Out`
   ($\mathrm{ex}^+_{L_2}(m, H)$) on loopless digraphs, together with monotonicity, isomorphism
   invariance, cubic upper bounds, achiever existence, and extremal characterization.
2. **Complete $r$-partite directed Turán graphs $T_r(m)$**:
   `directedTuran m r` as the bidirected digraph of `SimpleGraph.turanGraph m r`, pigeonhole
   tournament-freeness when $r < |V(H)|$, exact directed arc count
   $e(T_3(m)) = 2 \lfloor m^2 / 3 \rfloor$, and closed-form polynomial evaluations of
   `outDegreeSqSum (directedTuran m 3)` (modulo $3$) and `outDegreeSqSum (directedTuran m 4)`
   (modulo $4$).
3. **Small self-converse tournaments ($TT_k$, $R_4$, $\mathit{Reg}_5$)**:
   the transitive tournament `transitiveTournament k`, the strongly connected $4$-vertex tournament
   `r4Tournament` with out-degrees $(2, 2, 1, 1)$ and its uniqueness up to isomorphism among all
   $4$-vertex strongly connected tournaments
   (`nonempty_iso_r4Tournament_of_isTournament_isStronglyConnected`), and the regular $5$-vertex
   tournament `reg5Tournament`, together with self-converseness (`D.reverse.Iso D`) for all three.
4. **Extremal $R_4$-free digraphs $E(m)$**:
   `extremalR4CoreSize` and `extremalR4 m` ($T_3(m)$ for $m \not\equiv 1 \pmod 3$, and
   $T_3(m - 1) \to TT_1$ for $m \equiv 1 \pmod 3$), proving looplessness, $R_4$-freeness, and exact
   degree-square evaluations across all residue classes modulo $3$.

## Main declarations

- `Papers.arxiv_2609_05042.outDegreeSqSum`, `Papers.arxiv_2609_05042.exL2Out`,
  `Papers.arxiv_2609_05042.outDegreeSqSum_le_exL2Out`,
  `Papers.arxiv_2609_05042.exists_loopless_isFree_outDegreeSqSum_eq_exL2Out`,
  `Papers.arxiv_2609_05042.exL2Out_eq_iff`
- `Papers.arxiv_2609_05042.directedTuran`,
  `Papers.arxiv_2609_05042.isFree_directedTuran_of_isTournament`,
  `Papers.arxiv_2609_05042.arcCount_directedTuran_three`,
  `Papers.arxiv_2609_05042.outDegreeSqSum_directedTuran_three`,
  `Papers.arxiv_2609_05042.outDegreeSqSum_directedTuran_four`
- `Papers.arxiv_2609_05042.transitiveTournament`,
  `Papers.arxiv_2609_05042.r4Tournament`,
  `Papers.arxiv_2609_05042.nonempty_iso_r4Tournament_of_isTournament_isStronglyConnected`,
  `Papers.arxiv_2609_05042.reg5Tournament`
- `Papers.arxiv_2609_05042.extremalR4CoreSize`, `Papers.arxiv_2609_05042.extremalR4`,
  `Papers.arxiv_2609_05042.isFree_r4Tournament_extremalR4`,
  `Papers.arxiv_2609_05042.outDegreeSqSum_extremalR4`

## Source correspondence

- `main__5_.tex`:
  - Section 2 (lines 64–141, Figure 1 ): `outDegreeSqSum`, `exL2Out`,
    `directedTuran`, `transitiveTournament`, `r4Tournament`, `reg5Tournament`.
  - Section 3.1 (lines 177–211): `extremalR4CoreSize`, `extremalR4`, and exact $L_2$ degree-square
    evaluations for $T_3(m)$, $T_4(m)$, and $E(m)$.
  - Section 5, Parts 2–3 (lines 405–429): uniqueness of $R_4$ as the strongly connected tournament
    on $4$ vertices (`nonempty_iso_r4Tournament_of_isTournament_isStronglyConnected`) and internal
    directed edge count $e(T_3(k)) = 2 \lfloor k^2 / 3 \rfloor$ (`arcCount_directedTuran_three`).

## Formalization Notes

None.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2609_05042

/-! ### 1. Out-Degree $L_2$ Norm Squared and $L_2$ Turán Numbers -/

section OutDegreeSqSumAndExL2

/-- The $L_2$ norm squared of the out-degree sequence of a finite digraph `D`,
$\|d^+_D\|_2^2 = \sum_{v \in V} d^+_D(v)^2$. -/
noncomputable def outDegreeSqSum {V : Type*} [Fintype V] (D : Digraph V) : ℕ :=
  ∑ v : V, D.outDegree v ^ 2

/-- Definitional unfolding of `outDegreeSqSum`. -/
lemma outDegreeSqSum_def {V : Type*} [Fintype V] (D : Digraph V) :
    outDegreeSqSum D = ∑ v : V, D.outDegree v ^ 2 :=
  by rfl

/-- The empty digraph `⊥` has zero out-degree $L_2$ norm squared. -/
@[simp] theorem outDegreeSqSum_bot {V : Type*} [Fintype V] :
    outDegreeSqSum (⊥ : Digraph V) = 0 := by
  simp [outDegreeSqSum_def]

/-- Any digraph on an empty vertex type has zero out-degree $L_2$ norm squared. -/
theorem outDegreeSqSum_isEmpty {V : Type*} [Fintype V] [IsEmpty V] (D : Digraph V) :
    outDegreeSqSum D = 0 := by
  simp [outDegreeSqSum_def]

/-- `outDegreeSqSum` is monotone with respect to spanning subdigraph inclusion. -/
@[gcongr] theorem outDegreeSqSum_mono {V : Type*} [Fintype V] {D₁ D₂ : Digraph V}
    (h : D₁ ≤ D₂) : outDegreeSqSum D₁ ≤ outDegreeSqSum D₂ := by
  rw [outDegreeSqSum_def, outDegreeSqSum_def]
  exact Finset.sum_le_sum fun v _ ↦ Nat.pow_le_pow_left (Digraph.outDegree_mono h v) 2

/-- Digraph isomorphisms preserve the out-degree $L_2$ norm squared. -/
theorem outDegreeSqSum_iso_eq {V W : Type*} [Fintype V] [Fintype W]
    {D₁ : Digraph V} {D₂ : Digraph W} (φ : D₁.Iso D₂) :
    outDegreeSqSum D₁ = outDegreeSqSum D₂ := by
  rw [outDegreeSqSum_def, outDegreeSqSum_def,
    ← φ.toEquiv.sum_comp (fun w ↦ D₂.outDegree w ^ 2)]
  exact Finset.sum_congr rfl fun v _ ↦ congrArg (· ^ 2) (φ.outDegree_eq v).symm

/-- In any finite digraph `D`, every vertex has out-degree at most `Fintype.card V`. -/
theorem outDegree_le_card {V : Type*} [Fintype V] (D : Digraph V) (v : V) :
    D.outDegree v ≤ Fintype.card V := by
  rw [Digraph.outDegree_def, ← Nat.card_eq_fintype_card, ← Set.ncard_univ V]
  exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)

/-- In any finite loopless digraph `D`, every vertex has out-degree at most
`Fintype.card V - 1`. -/
theorem outDegree_le_card_sub_one_of_isLoopless {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) (v : V) : D.outDegree v ≤ Fintype.card V - 1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter]
  have hsub : Finset.univ.filter (fun w ↦ D.Adj v w) ⊆ Finset.univ.erase v := by
    intro w hw
    rw [Finset.mem_filter] at hw
    exact Finset.mem_erase.mpr ⟨(hD.ne_of_adj hw.2).symm, hw.1⟩
  exact (Finset.card_le_card hsub).trans (by simp [Finset.card_erase_of_mem])

/-- For any finite digraph `D`, `outDegreeSqSum D` is bounded above by `Fintype.card V ^ 3`. -/
theorem outDegreeSqSum_le_card_mul_sq {V : Type*} [Fintype V] (D : Digraph V) :
    outDegreeSqSum D ≤ Fintype.card V ^ 3 := by
  calc
    outDegreeSqSum D = ∑ v : V, D.outDegree v ^ 2 := outDegreeSqSum_def D
    _ ≤ ∑ _v : V, Fintype.card V ^ 2 :=
      Finset.sum_le_sum fun v _ ↦ Nat.pow_le_pow_left (outDegree_le_card D v) 2
    _ = Fintype.card V * Fintype.card V ^ 2 := by simp
    _ = Fintype.card V ^ 3 := by ring

/-- The out-degree $L_2$ Turán number $\mathrm{ex}^+_{L_2}(m, H)$, defined as the supremum of
`outDegreeSqSum D` over all loopless `H`-free digraphs `D` on `Fin m`. -/
noncomputable def exL2Out (m : ℕ) {U : Type*} (H : Digraph U) : ℕ :=
  sSup {s : ℕ | ∃ D : Digraph (Fin m), D.IsLoopless ∧ H.IsFree D ∧ outDegreeSqSum D = s}

/-- Definitional unfolding of `exL2Out`. -/
lemma exL2Out_def (m : ℕ) {U : Type*} (H : Digraph U) :
    exL2Out m H =
      sSup {s : ℕ | ∃ D : Digraph (Fin m), D.IsLoopless ∧ H.IsFree D ∧ outDegreeSqSum D = s} :=
  by rfl

/-- The set of achievable degree-square sums in `exL2Out m H` is bounded above (by `m ^ 3`). -/
theorem bddAbove_exL2Out_set (m : ℕ) {U : Type*} (H : Digraph U) :
    BddAbove
      {s : ℕ | ∃ D : Digraph (Fin m), D.IsLoopless ∧ H.IsFree D ∧ outDegreeSqSum D = s} := by
  refine ⟨m ^ 3, ?_⟩
  rintro s ⟨D, -, -, rfl⟩
  simpa using outDegreeSqSum_le_card_mul_sq D

/-- `exL2Out m H` is always bounded above by `m ^ 3`. -/
theorem exL2Out_le_cube (m : ℕ) {U : Type*} (H : Digraph U) :
    exL2Out m H ≤ m ^ 3 := by
  rw [exL2Out_def]
  refine csSup_le' ?_
  rintro s ⟨D, -, -, rfl⟩
  simpa using outDegreeSqSum_le_card_mul_sq D

/-- Every loopless `H`-free digraph `D` on any `m`-element finite vertex type `V` satisfies
`outDegreeSqSum D ≤ exL2Out m H`. -/
theorem outDegreeSqSum_le_exL2Out {V : Type*} [Fintype V] {m : ℕ} {U : Type*} {H : Digraph U}
    {D : Digraph V} (hm : Fintype.card V = m) (hD : D.IsLoopless) (hfree : H.IsFree D) :
    outDegreeSqSum D ≤ exL2Out m H := by
  let e : V ≃ Fin m := Fintype.equivOfCardEq (hm.trans (Fintype.card_fin m).symm)
  let φ : D.Iso (D.mapEquiv e) := D.isoMapEquiv e
  have hloop' : (D.mapEquiv e).IsLoopless := φ.isLoopless_iff.mp hD
  have hfree' : H.IsFree (D.mapEquiv e) := by
    rw [Digraph.isFree_iff] at hfree ⊢
    rwa [← φ.containsCopy_iff_right]
  rw [exL2Out_def]
  exact le_csSup (bddAbove_exL2Out_set m H)
    ⟨D.mapEquiv e, hloop', hfree', (outDegreeSqSum_iso_eq φ).symm⟩

/-- Specialization of `outDegreeSqSum_le_exL2Out` to `Digraph (Fin m)`. -/
theorem outDegreeSqSum_le_exL2Out_fin {m : ℕ} {U : Type*} {H : Digraph U} {D : Digraph (Fin m)}
    (hD : D.IsLoopless) (hfree : H.IsFree D) :
    outDegreeSqSum D ≤ exL2Out m H :=
  outDegreeSqSum_le_exL2Out (Fintype.card_fin m) hD hfree

/-- Whenever `H` has at least one directed arc, the empty digraph `⊥` on any vertex type is
`H`-free. -/
theorem isFree_bot_of_exists_adj {U V : Type*} {H : Digraph U} (hH : ∃ u v : U, H.Adj u v) :
    H.IsFree (⊥ : Digraph V) := by
  rw [Digraph.isFree_iff, Digraph.containsCopy_iff]
  rintro ⟨f⟩
  obtain ⟨u, v, huv⟩ := hH
  exact f.map_adj huv

/-- Whenever at least one loopless `H`-free digraph exists on `Fin m`, `exL2Out m H` is the
greatest element of the achievable `outDegreeSqSum` set. -/
theorem isGreatest_exL2Out {m : ℕ} {U : Type*} {H : Digraph U}
    (hne : ∃ D : Digraph (Fin m), D.IsLoopless ∧ H.IsFree D) :
    IsGreatest
      {s : ℕ | ∃ D : Digraph (Fin m), D.IsLoopless ∧ H.IsFree D ∧ outDegreeSqSum D = s}
      (exL2Out m H) := by
  obtain ⟨D, hD, hfree⟩ := hne
  have hS :
      {s : ℕ | ∃ D : Digraph (Fin m),
        D.IsLoopless ∧ H.IsFree D ∧ outDegreeSqSum D = s}.Nonempty :=
    ⟨outDegreeSqSum D, D, hD, hfree, rfl⟩
  rw [exL2Out_def]
  exact ⟨Nat.sSup_mem hS (bddAbove_exL2Out_set m H),
    fun _ hs ↦ le_csSup (bddAbove_exL2Out_set m H) hs⟩

/-- Whenever at least one loopless `H`-free digraph exists on `Fin m`, the supremum `exL2Out m H`
is attained by some loopless `H`-free digraph `D : Digraph (Fin m)`. -/
theorem exists_loopless_isFree_outDegreeSqSum_eq_exL2Out {m : ℕ} {U : Type*} {H : Digraph U}
    (hne : ∃ D : Digraph (Fin m), D.IsLoopless ∧ H.IsFree D) :
    ∃ D : Digraph (Fin m), D.IsLoopless ∧ H.IsFree D ∧ outDegreeSqSum D = exL2Out m H :=
  (isGreatest_exL2Out hne).1

/-- Whenever the forbidden digraph `H` has at least one directed arc, `(⊥ : Digraph (Fin m))` is
loopless and `H`-free, so `exL2Out m H` is attained by a loopless `H`-free digraph on `Fin m`. -/
theorem exists_loopless_isFree_outDegreeSqSum_eq_exL2Out_of_exists_adj (m : ℕ) {U : Type*}
    {H : Digraph U} (hH : ∃ u v : U, H.Adj u v) :
    ∃ D : Digraph (Fin m), D.IsLoopless ∧ H.IsFree D ∧ outDegreeSqSum D = exL2Out m H :=
  exists_loopless_isFree_outDegreeSqSum_eq_exL2Out
    ⟨⊥, Digraph.isLoopless_bot, isFree_bot_of_exists_adj hH⟩

/-- Isomorphic forbidden digraphs have equal out-degree $L_2$ Turán numbers. -/
theorem exL2Out_iso_right (m : ℕ) {U₁ U₂ : Type*} {H₁ : Digraph U₁} {H₂ : Digraph U₂}
    (φ : H₁.Iso H₂) : exL2Out m H₁ = exL2Out m H₂ := by
  rw [exL2Out_def, exL2Out_def]
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq, Digraph.isFree_iff, φ.containsCopy_iff_left]

/-- Characterization of `exL2Out m H = k` when at least one loopless `H`-free digraph exists on
`Fin m`: `exL2Out m H = k` holds if and only if some loopless `H`-free digraph achieves `k` and
every loopless `H`-free digraph on `Fin m` has `outDegreeSqSum ≤ k`. -/
theorem exL2Out_eq_iff {m k : ℕ} {U : Type*} {H : Digraph U}
    (hne : ∃ D : Digraph (Fin m), D.IsLoopless ∧ H.IsFree D) :
    exL2Out m H = k ↔
      (∃ D : Digraph (Fin m), D.IsLoopless ∧ H.IsFree D ∧ outDegreeSqSum D = k) ∧
        ∀ D : Digraph (Fin m), D.IsLoopless → H.IsFree D → outDegreeSqSum D ≤ k := by
  refine ⟨fun hk ↦ ?_, fun ⟨⟨D₀, hD₀, hfree₀, hk⟩, hub⟩ ↦ ?_⟩
  · subst hk
    exact ⟨exists_loopless_isFree_outDegreeSqSum_eq_exL2Out hne,
      fun D hD hfree ↦ outDegreeSqSum_le_exL2Out_fin hD hfree⟩
  · apply le_antisymm
    · rw [exL2Out_def]
      exact csSup_le ⟨k, D₀, hD₀, hfree₀, hk⟩ fun s ⟨D, hD, hfree, hs⟩ ↦ hs ▸ hub D hD hfree
    · exact hk ▸ outDegreeSqSum_le_exL2Out_fin hD₀ hfree₀

/-- Direct achiever-and-upper-bound criterion for `exL2Out m H = k`. -/
theorem exL2Out_eq_of_isLoopless_of_isFree_of_le {m k : ℕ} {U : Type*} {H : Digraph U}
    {D₀ : Digraph (Fin m)} (hD₀ : D₀.IsLoopless) (hfree₀ : H.IsFree D₀)
    (heq : outDegreeSqSum D₀ = k)
    (hle : ∀ D : Digraph (Fin m), D.IsLoopless → H.IsFree D → outDegreeSqSum D ≤ k) :
    exL2Out m H = k :=
  (exL2Out_eq_iff ⟨D₀, hD₀, hfree₀⟩).mpr ⟨⟨D₀, hD₀, hfree₀, heq⟩, hle⟩

end OutDegreeSqSumAndExL2

/-! ### 2. Complete $r$-Partite Directed Turán Graphs $T_r(m)$ -/

section DirectedTuran

/-- The complete `r`-partite directed Turán graph $T_r(m)$ on `Fin m`, realized as the bidirected
digraph of `SimpleGraph.turanGraph m r`. -/
def directedTuran (m r : ℕ) : Digraph (Fin m) :=
  (SimpleGraph.turanGraph m r).toDigraph

/-- Definitional unfolding of `directedTuran`. -/
lemma directedTuran_def (m r : ℕ) :
    directedTuran m r = (SimpleGraph.turanGraph m r).toDigraph :=
  by rfl

/-- Two vertices in `directedTuran m r` are adjacent if and only if they lie in distinct residue
classes modulo `r`. -/
@[simp, grind =] theorem directedTuran_adj {m r : ℕ} (u v : Fin m) :
    (directedTuran m r).Adj u v ↔ u.val % r ≠ v.val % r := by
  rw [directedTuran_def, SimpleGraph.toDigraph_adj, SimpleGraph.turanGraph_adj]

/-- Decidable adjacency instance for `directedTuran m r`. -/
instance instDecidableRelDirectedTuranAdj (m r : ℕ) :
    DecidableRel (directedTuran m r).Adj :=
  fun u v ↦ decidable_of_iff (u.val % r ≠ v.val % r) (directedTuran_adj u v).symm

/-- Every directed Turán graph `directedTuran m r` is loopless. -/
theorem isLoopless_directedTuran (m r : ℕ) : (directedTuran m r).IsLoopless := by
  rw [directedTuran_def]
  exact (SimpleGraph.turanGraph m r).isLoopless_toDigraph

/-- Every directed Turán graph `directedTuran m r` is symmetric. -/
theorem isSymmetric_directedTuran (m r : ℕ) : (directedTuran m r).IsSymmetric := by
  rw [directedTuran_def]
  exact (SimpleGraph.turanGraph m r).isSymmetric_toDigraph

/-- By the pigeonhole principle, `directedTuran m r` avoids every tournament `H` on strictly more
than `r` vertices (`0 < r < Fintype.card U`). -/
theorem isFree_directedTuran_of_isTournament {U : Type*} [Fintype U] {H : Digraph U} {m r : ℕ}
    (hH : H.IsTournament) (hr : 0 < r) (hcard : r < Fintype.card U) :
    H.IsFree (directedTuran m r) := by
  rw [Digraph.isFree_iff, Digraph.containsCopy_iff]
  rintro ⟨f⟩
  let cls : U → Fin r := fun u ↦ ⟨(f u).val % r, Nat.mod_lt _ hr⟩
  obtain ⟨u, v, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt cls (by simpa using hcard)
  have hmod : (f u).val % r = (f v).val % r := Fin.mk.inj heq
  rcases hH.adj_or_adj hne with huv | hvu
  · exact (directedTuran_adj (f u) (f v)).mp (f.map_adj huv) hmod
  · exact (directedTuran_adj (f v) (f u)).mp (f.map_adj hvu) hmod.symm

private lemma arcCount_toDigraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.toDigraph.arcCount = 2 * #G.edgeFinset := by
  classical
  have hout : ∀ v : V, G.toDigraph.outDegree v = G.degree v := fun v ↦ by
    rw [Digraph.outDegree_eq_card_filter, ← G.card_neighborFinset_eq_degree,
      G.neighborFinset_eq_filter]
    congr 1
    ext w
    simp
  rw [← G.toDigraph.sum_outDegree_eq_arcCount, ← G.sum_degrees_eq_twice_card_edges]
  exact Finset.sum_congr rfl fun v _ ↦ hout v

/-- The total number of directed arcs in `directedTuran m 3` is `2 * (m ^ 2 / 3)`. -/
theorem arcCount_directedTuran_three (m : ℕ) :
    (directedTuran m 3).arcCount = 2 * (m ^ 2 / 3) := by
  rw [directedTuran_def, arcCount_toDigraph]
  exact congrArg (2 * ·) (SimpleGraph.turanNumber_three (n := m))

/-- Out-degree of a vertex `u` in `directedTuran m r` in terms of the size of its modulo-`r`
part. -/
theorem outDegree_directedTuran (m r : ℕ) (u : Fin m) :
    (directedTuran m r).outDegree u =
      m - #(Finset.univ.filter fun v : Fin m ↦ v.val % r = u.val % r) := by
  rw [Digraph.outDegree_eq_card_filter]
  have hpart :=
    Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun v : Fin m ↦ v.val % r = u.val % r)
  have hcongr :
      #(Finset.univ.filter fun v : Fin m ↦ (directedTuran m r).Adj u v) =
        #(Finset.univ.filter fun v : Fin m ↦ ¬ v.val % r = u.val % r) := by
    congr 1
    ext v
    simp [directedTuran_adj, eq_comm]
  rw [hcongr]
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  omega

private lemma card_part_directedTuran_eq_sum_range (m r c : ℕ) :
    #(Finset.univ.filter fun v : Fin m ↦ v.val % r = c) =
      ∑ i ∈ Finset.range m, if i % r = c then 1 else 0 := by
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun i ↦ if i % r = c then 1 else 0)]

private lemma card_part_directedTuran_mul_add {r : ℕ} (hr : 0 < r) (q : ℕ) {k : ℕ}
    (hk : k ≤ r) {c : ℕ} (hc : c < r) :
    #(Finset.univ.filter fun v : Fin (r * q + k) ↦ v.val % r = c) =
      q + if c < k then 1 else 0 := by
  have hstep : ∀ (q' k' : ℕ), k' ≤ r →
      (∑ i ∈ Finset.range (r * q' + k'), if i % r = c then 1 else 0) =
        (∑ i ∈ Finset.range (r * q'), if i % r = c then 1 else 0) +
          if c < k' then 1 else 0 := by
    intro q' k' hk'
    rw [Finset.sum_range_add]
    congr 1
    have hmod :
        (∑ j ∈ Finset.range k', if (r * q' + j) % r = c then 1 else 0) =
          ∑ j ∈ Finset.range k', if j = c then 1 else 0 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjr : j < r := (Finset.mem_range.mp hj).trans_le hk'
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hjr]
    rw [hmod]
    simp [Finset.mem_range]
  have hmul : ∀ q' : ℕ,
      (∑ i ∈ Finset.range (r * q'), if i % r = c then 1 else 0) = q' := by
    intro q'
    induction q' with
    | zero => simp
    | succ q' ih =>
      have hsplit : r * (q' + 1) = r * q' + r := by ring
      rw [hsplit, hstep q' r le_rfl, ih]
      simp [hc]
  let _ := hr
  rw [card_part_directedTuran_eq_sum_range, hstep q k hk, hmul q]

private lemma sum_func_outDegree_directedTuran (m : ℕ) {r : ℕ} (hr : 0 < r) (g : ℕ → ℕ) :
    ∑ u : Fin m, g ((directedTuran m r).outDegree u) =
      ∑ c : Fin r,
        #(Finset.univ.filter fun v : Fin m ↦ v.val % r = c.val) *
          g (m - #(Finset.univ.filter fun v : Fin m ↦ v.val % r = c.val)) := by
  let cls : Fin m → Fin r := fun u ↦ ⟨u.val % r, Nat.mod_lt _ hr⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := cls)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hfib :
      Finset.univ.filter (fun u : Fin m ↦ cls u = c) =
        Finset.univ.filter (fun u : Fin m ↦ u.val % r = c.val) := by
    ext u
    simp [cls, Fin.ext_iff]
  rw [hfib]
  calc
    ∑ u ∈ Finset.univ.filter (fun u : Fin m ↦ u.val % r = c.val),
        g ((directedTuran m r).outDegree u)
      = ∑ _u ∈ Finset.univ.filter (fun u : Fin m ↦ u.val % r = c.val),
          g (m - #(Finset.univ.filter fun v : Fin m ↦ v.val % r = c.val)) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have huc : u.val % r = c.val := (Finset.mem_filter.mp hu).2
        rw [outDegree_directedTuran, huc]
    _ = #(Finset.univ.filter fun v : Fin m ↦ v.val % r = c.val) *
          g (m - #(Finset.univ.filter fun v : Fin m ↦ v.val % r = c.val)) := by
        simp

private lemma outDegreeSqSum_directedTuran_mul_add {r : ℕ} (hr : 0 < r) (q : ℕ) {k : ℕ}
    (hk : k ≤ r) :
    outDegreeSqSum (directedTuran (r * q + k) r) =
      ∑ c : Fin r,
        (q + if c.val < k then 1 else 0) *
          ((r * q + k) - (q + if c.val < k then 1 else 0)) ^ 2 := by
  rw [outDegreeSqSum_def, sum_func_outDegree_directedTuran (r * q + k) hr (· ^ 2)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [card_part_directedTuran_mul_add hr q hk c.isLt]

/-- In the balanced `3`-partite directed Turán graph `directedTuran (3 * q) 3`, every vertex has
out-degree `2 * q`. -/
theorem outDegree_directedTuran_three_mul (q : ℕ) (u : Fin (3 * q)) :
    (directedTuran (3 * q) 3).outDegree u = 2 * q := by
  rw [outDegree_directedTuran]
  have hcard :
      #(Finset.univ.filter fun v : Fin (3 * q) ↦ v.val % 3 = u.val % 3) = q := by
    simpa using
      card_part_directedTuran_mul_add (r := 3) (by decide) q (k := 0) (by decide)
        (Nat.mod_lt u.val (by decide))
  rw [hcard]
  omega

/-- Exact evaluation `outDegreeSqSum (directedTuran (3 * q) 3) = 12 * q ^ 3`. -/
theorem outDegreeSqSum_directedTuran_three_mul (q : ℕ) :
    outDegreeSqSum (directedTuran (3 * q) 3) = 12 * q ^ 3 := by
  have h := outDegreeSqSum_directedTuran_mul_add (r := 3) (by decide) q (k := 0) (by decide)
  rw [Nat.add_zero] at h
  rw [h, Fin.sum_univ_three]
  simp only [Nat.not_lt_zero, ↓reduceIte, Nat.add_zero]
  have hsub : 3 * q - q = 2 * q := by omega
  rw [hsub]
  ring

/-- Exact evaluation
`outDegreeSqSum (directedTuran (3 * q + 1) 3) = 12 * q ^ 3 + 12 * q ^ 2 + 2 * q`. -/
theorem outDegreeSqSum_directedTuran_three_mul_add_one (q : ℕ) :
    outDegreeSqSum (directedTuran (3 * q + 1) 3) = 12 * q ^ 3 + 12 * q ^ 2 + 2 * q := by
  rw [outDegreeSqSum_directedTuran_mul_add (r := 3) (by decide) q (k := 1) (by decide),
    Fin.sum_univ_three]
  have h0 : (0 : Fin 3).val < 1 := by decide
  have h1 : ¬ (1 : Fin 3).val < 1 := by decide
  have h2 : ¬ (2 : Fin 3).val < 1 := by decide
  simp only [h0, h1, h2, ↓reduceIte, Nat.add_zero]
  have hsub0 : 3 * q + 1 - (q + 1) = 2 * q := by omega
  have hsub1 : 3 * q + 1 - q = 2 * q + 1 := by omega
  rw [hsub0, hsub1]
  ring

/-- Exact evaluation
`outDegreeSqSum (directedTuran (3 * q + 2) 3) = 12 * q ^ 3 + 24 * q ^ 2 + 14 * q + 2`. -/
theorem outDegreeSqSum_directedTuran_three_mul_add_two (q : ℕ) :
    outDegreeSqSum (directedTuran (3 * q + 2) 3) = 12 * q ^ 3 + 24 * q ^ 2 + 14 * q + 2 := by
  rw [outDegreeSqSum_directedTuran_mul_add (r := 3) (by decide) q (k := 2) (by decide),
    Fin.sum_univ_three]
  have h0 : (0 : Fin 3).val < 2 := by decide
  have h1 : (1 : Fin 3).val < 2 := by decide
  have h2 : ¬ (2 : Fin 3).val < 2 := by decide
  simp only [h0, h1, h2, ↓reduceIte, Nat.add_zero]
  have hsub0 : 3 * q + 2 - (q + 1) = 2 * q + 1 := by omega
  have hsub2 : 3 * q + 2 - q = 2 * q + 2 := by omega
  rw [hsub0, hsub2]
  ring

/-- Combined exact evaluations of `outDegreeSqSum (directedTuran m 3)` across all three residue
classes modulo `3`. -/
theorem outDegreeSqSum_directedTuran_three (q : ℕ) :
    outDegreeSqSum (directedTuran (3 * q) 3) = 12 * q ^ 3 ∧
      outDegreeSqSum (directedTuran (3 * q + 1) 3) = 12 * q ^ 3 + 12 * q ^ 2 + 2 * q ∧
      outDegreeSqSum (directedTuran (3 * q + 2) 3) =
        12 * q ^ 3 + 24 * q ^ 2 + 14 * q + 2 :=
  ⟨outDegreeSqSum_directedTuran_three_mul q,
    outDegreeSqSum_directedTuran_three_mul_add_one q,
    outDegreeSqSum_directedTuran_three_mul_add_two q⟩

/-- Exact evaluation `outDegreeSqSum (directedTuran (4 * q) 4) = 36 * q ^ 3`. -/
theorem outDegreeSqSum_directedTuran_four_mul (q : ℕ) :
    outDegreeSqSum (directedTuran (4 * q) 4) = 36 * q ^ 3 := by
  have h := outDegreeSqSum_directedTuran_mul_add (r := 4) (by decide) q (k := 0) (by decide)
  rw [Nat.add_zero] at h
  rw [h, Fin.sum_univ_four]
  simp only [Nat.not_lt_zero, ↓reduceIte, Nat.add_zero]
  have hsub : 4 * q - q = 3 * q := by omega
  rw [hsub]
  ring

/-- Exact evaluation
`outDegreeSqSum (directedTuran (4 * q + 1) 4) = 36 * q ^ 3 + 27 * q ^ 2 + 3 * q`. -/
theorem outDegreeSqSum_directedTuran_four_mul_add_one (q : ℕ) :
    outDegreeSqSum (directedTuran (4 * q + 1) 4) = 36 * q ^ 3 + 27 * q ^ 2 + 3 * q := by
  rw [outDegreeSqSum_directedTuran_mul_add (r := 4) (by decide) q (k := 1) (by decide),
    Fin.sum_univ_four]
  have h0 : (0 : Fin 4).val < 1 := by decide
  have h1 : ¬ (1 : Fin 4).val < 1 := by decide
  have h2 : ¬ (2 : Fin 4).val < 1 := by decide
  have h3 : ¬ (3 : Fin 4).val < 1 := by decide
  simp only [h0, h1, h2, h3, ↓reduceIte, Nat.add_zero]
  have hsub0 : 4 * q + 1 - (q + 1) = 3 * q := by omega
  have hsub1 : 4 * q + 1 - q = 3 * q + 1 := by omega
  rw [hsub0, hsub1]
  ring

/-- Exact evaluation
`outDegreeSqSum (directedTuran (4 * q + 2) 4) = 36 * q ^ 3 + 54 * q ^ 2 + 22 * q + 2`. -/
theorem outDegreeSqSum_directedTuran_four_mul_add_two (q : ℕ) :
    outDegreeSqSum (directedTuran (4 * q + 2) 4) = 36 * q ^ 3 + 54 * q ^ 2 + 22 * q + 2 := by
  rw [outDegreeSqSum_directedTuran_mul_add (r := 4) (by decide) q (k := 2) (by decide),
    Fin.sum_univ_four]
  have h0 : (0 : Fin 4).val < 2 := by decide
  have h1 : (1 : Fin 4).val < 2 := by decide
  have h2 : ¬ (2 : Fin 4).val < 2 := by decide
  have h3 : ¬ (3 : Fin 4).val < 2 := by decide
  simp only [h0, h1, h2, h3, ↓reduceIte, Nat.add_zero]
  have hsub0 : 4 * q + 2 - (q + 1) = 3 * q + 1 := by omega
  have hsub2 : 4 * q + 2 - q = 3 * q + 2 := by omega
  rw [hsub0, hsub2]
  ring

/-- Exact evaluation
`outDegreeSqSum (directedTuran (4 * q + 3) 4) = 36 * q ^ 3 + 81 * q ^ 2 + 57 * q + 12`. -/
theorem outDegreeSqSum_directedTuran_four_mul_add_three (q : ℕ) :
    outDegreeSqSum (directedTuran (4 * q + 3) 4) = 36 * q ^ 3 + 81 * q ^ 2 + 57 * q + 12 := by
  rw [outDegreeSqSum_directedTuran_mul_add (r := 4) (by decide) q (k := 3) (by decide),
    Fin.sum_univ_four]
  have h0 : (0 : Fin 4).val < 3 := by decide
  have h1 : (1 : Fin 4).val < 3 := by decide
  have h2 : (2 : Fin 4).val < 3 := by decide
  have h3 : ¬ (3 : Fin 4).val < 3 := by decide
  simp only [h0, h1, h2, h3, ↓reduceIte, Nat.add_zero]
  have hsub0 : 4 * q + 3 - (q + 1) = 3 * q + 2 := by omega
  have hsub3 : 4 * q + 3 - q = 3 * q + 3 := by omega
  rw [hsub0, hsub3]
  ring

/-- Combined exact evaluations of `outDegreeSqSum (directedTuran m 4)` across all four residue
classes modulo `4`. -/
theorem outDegreeSqSum_directedTuran_four (q : ℕ) :
    outDegreeSqSum (directedTuran (4 * q) 4) = 36 * q ^ 3 ∧
      outDegreeSqSum (directedTuran (4 * q + 1) 4) = 36 * q ^ 3 + 27 * q ^ 2 + 3 * q ∧
      outDegreeSqSum (directedTuran (4 * q + 2) 4) =
        36 * q ^ 3 + 54 * q ^ 2 + 22 * q + 2 ∧
      outDegreeSqSum (directedTuran (4 * q + 3) 4) =
        36 * q ^ 3 + 81 * q ^ 2 + 57 * q + 12 :=
  ⟨outDegreeSqSum_directedTuran_four_mul q,
    outDegreeSqSum_directedTuran_four_mul_add_one q,
    outDegreeSqSum_directedTuran_four_mul_add_two q,
    outDegreeSqSum_directedTuran_four_mul_add_three q⟩

end DirectedTuran

/-! ### 3. Small Tournaments ($TT_k$, $R_4$, $\mathit{Reg}_5$) and Uniqueness of $R_4$ -/

section SmallTournaments

/-- The transitive tournament $TT_k$ on `Fin k`, with an arc `u → v` whenever `u < v`. -/
def transitiveTournament (k : ℕ) : Digraph (Fin k) :=
  Digraph.ofLinearOrder inferInstance

/-- Definitional unfolding of `transitiveTournament`. -/
lemma transitiveTournament_def (k : ℕ) :
    transitiveTournament k = Digraph.ofLinearOrder inferInstance :=
  by rfl

/-- Adjacency in `transitiveTournament k` is strict inequality `u < v` on `Fin k`. -/
@[simp, grind =] theorem transitiveTournament_adj {k : ℕ} (u v : Fin k) :
    (transitiveTournament k).Adj u v ↔ u < v := by
  rw [transitiveTournament_def, Digraph.ofLinearOrder_adj]

/-- Decidable adjacency instance for `transitiveTournament k`. -/
instance instDecidableRelTransitiveTournamentAdj (k : ℕ) :
    DecidableRel (transitiveTournament k).Adj :=
  fun u v ↦ decidable_of_iff (u < v) (transitiveTournament_adj u v).symm

/-- `transitiveTournament k` is a tournament on `Fin k`. -/
theorem isTournament_transitiveTournament (k : ℕ) :
    (transitiveTournament k).IsTournament := by
  rw [transitiveTournament_def]
  exact Digraph.isTournament_ofLinearOrder inferInstance

/-- `transitiveTournament k` is loopless. -/
theorem isLoopless_transitiveTournament (k : ℕ) :
    (transitiveTournament k).IsLoopless :=
  (isTournament_transitiveTournament k).isLoopless

/-- Every transitive tournament `transitiveTournament k` is self-converse via `Fin.revPerm`. -/
theorem nonempty_iso_reverse_transitiveTournament (k : ℕ) :
    Nonempty ((transitiveTournament k).reverse.Iso (transitiveTournament k)) := by
  refine ⟨⟨Fin.revPerm, ?_⟩⟩
  intro u v
  simp

/-- For `2 ≤ k`, `transitiveTournament k` contains at least one directed arc (`0 → 1`). -/
theorem hasArc_transitiveTournament {k : ℕ} (hk : 2 ≤ k) :
    ∃ u v : Fin k, (transitiveTournament k).Adj u v :=
  ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩

/-- The strongly connected $4$-vertex self-converse tournament $R_4$ on `Fin 4`, with Hamiltonian
$4$-cycle `0 → 1 → 2 → 3 → 0` and chords `0 → 2` and `1 → 3`. -/
def r4Tournament : Digraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
      (u = 1 ∧ (v = 2 ∨ v = 3)) ∨
      (u = 2 ∧ v = 3) ∨
      (u = 3 ∧ v = 0)

/-- Definitional unfolding of `r4Tournament`. -/
lemma r4Tournament_def :
    r4Tournament =
      ⟨fun u v ↦
        (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
          (u = 1 ∧ (v = 2 ∨ v = 3)) ∨
          (u = 2 ∧ v = 3) ∨
          (u = 3 ∧ v = 0)⟩ :=
  by rfl

/-- Adjacency characterization for `r4Tournament`. -/
@[simp, grind =] theorem r4Tournament_adj (u v : Fin 4) :
    r4Tournament.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
        (u = 1 ∧ (v = 2 ∨ v = 3)) ∨
        (u = 2 ∧ v = 3) ∨
        (u = 3 ∧ v = 0) :=
  .rfl

/-- Decidable adjacency instance for `r4Tournament`. -/
instance instDecidableRelR4TournamentAdj : DecidableRel r4Tournament.Adj :=
  fun u v ↦
    inferInstanceAs
      (Decidable
        ((u = 0 ∧ (v = 1 ∨ v = 2)) ∨
          (u = 1 ∧ (v = 2 ∨ v = 3)) ∨
          (u = 2 ∧ v = 3) ∨
          (u = 3 ∧ v = 0)))

/-- `r4Tournament` is a tournament on `Fin 4`. -/
theorem isTournament_r4Tournament : r4Tournament.IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne, Digraph.isLoopless_iff]
  refine ⟨fun v ↦ ?_, fun u v hne ↦ ?_⟩
  · fin_cases v <;> decide
  · fin_cases u <;> fin_cases v <;> simp_all

/-- `r4Tournament` is loopless. -/
theorem isLoopless_r4Tournament : r4Tournament.IsLoopless :=
  isTournament_r4Tournament.isLoopless

/-- `r4Tournament` is strongly connected (via the spanning cycle `0 → 1 → 2 → 3 → 0`). -/
theorem isStronglyConnected_r4Tournament : r4Tournament.IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  have h01 : r4Tournament.Adj 0 1 := by decide
  have h12 : r4Tournament.Adj 1 2 := by decide
  have h23 : r4Tournament.Adj 2 3 := by decide
  have h30 : r4Tournament.Adj 3 0 := by decide
  have h0 : ∀ v : Fin 4, ReflTransGen r4Tournament.Adj 0 v := by
    intro v
    fin_cases v
    · exact .refl
    · exact .single h01
    · exact (ReflTransGen.single h01).tail h12
    · exact ((ReflTransGen.single h01).tail h12).tail h23
  have hto0 : ∀ u : Fin 4, ReflTransGen r4Tournament.Adj u 0 := by
    intro u
    fin_cases u
    · exact .refl
    · exact ((ReflTransGen.single h12).tail h23).tail h30
    · exact (ReflTransGen.single h23).tail h30
    · exact .single h30
  exact fun u v ↦ (hto0 u).trans (h0 v)

/-- `r4Tournament` is self-converse via the order-reversing permutation `Fin.revPerm`
(`0 ↔ 3`, `1 ↔ 2`). -/
theorem nonempty_iso_reverse_r4Tournament :
    Nonempty (r4Tournament.reverse.Iso r4Tournament) := by
  refine ⟨⟨Fin.revPerm, ?_⟩⟩
  intro u v
  rw [Digraph.reverse_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- Out-degrees of `r4Tournament` are `(2, 2, 1, 1)` on `(0, 1, 2, 3)`. -/
theorem outDegree_r4Tournament (v : Fin 4) :
    r4Tournament.outDegree v = if v.val < 2 then 2 else 1 := by
  fin_cases v <;> rw [Digraph.outDegree_eq_card_filter] <;> decide

/-- Every vertex of `r4Tournament` has positive out-degree. -/
theorem outDegree_r4Tournament_pos (v : Fin 4) : 0 < r4Tournament.outDegree v := by
  rw [outDegree_r4Tournament]
  split_ifs <;> decide

private lemma nonempty_iso_r4Tournament_of_six_arcs {V : Type*} [Fintype V] {D : Digraph V}
    (hcard : Fintype.card V = 4) (htourn : D.IsTournament) {y₀ y₁ y₂ y₃ : V}
    (h01 : D.Adj y₀ y₁) (h12 : D.Adj y₁ y₂) (h23 : D.Adj y₂ y₃) (h30 : D.Adj y₃ y₀)
    (h02 : D.Adj y₀ y₂) (h13 : D.Adj y₁ y₃) :
    Nonempty (D.Iso r4Tournament) := by
  let f : Fin 4 → V := ![y₀, y₁, y₂, y₃]
  have hloop : D.IsLoopless := htourn.isLoopless
  have hne01 : y₀ ≠ y₁ := hloop.ne_of_adj h01
  have hne12 : y₁ ≠ y₂ := hloop.ne_of_adj h12
  have hne23 : y₂ ≠ y₃ := hloop.ne_of_adj h23
  have hne30 : y₃ ≠ y₀ := hloop.ne_of_adj h30
  have hne02 : y₀ ≠ y₂ := hloop.ne_of_adj h02
  have hne13 : y₁ ≠ y₃ := hloop.ne_of_adj h13
  have hfinj : Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm]
  have hmap : ∀ {i j : Fin 4}, r4Tournament.Adj i j → D.Adj (f i) (f j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  let c : r4Tournament.Copy D := ⟨⟨f, hmap⟩, hfinj⟩
  have hbij : Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp [hcard]⟩
  refine ⟨(RelIso.mk (Equiv.ofBijective f hbij) ?_).symm⟩
  intro i j
  change D.Adj (c i) (c j) ↔ r4Tournament.Adj i j
  exact c.map_adj_iff_of_isTournament isTournament_r4Tournament htourn.isOriented i j

/-- **Uniqueness of $R_4$**: every strongly connected tournament on $4$ vertices is isomorphic to
`r4Tournament`. -/
theorem nonempty_iso_r4Tournament_of_isTournament_isStronglyConnected
    {V : Type*} [Fintype V] {D : Digraph V} (hcard : Fintype.card V = 4)
    (htourn : D.IsTournament) (hstrong : D.IsStronglyConnected) :
    Nonempty (D.Iso r4Tournament) := by
  obtain ⟨l, hnodup, hmem, hlen, hchain⟩ := htourn.exists_hamiltonian_chain
  rw [hcard] at hlen
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  rcases rest with _ | ⟨_, _⟩
  swap
  · simp at hlen
  obtain ⟨hab, hchain₁⟩ := List.isChain_cons_cons.mp hchain
  obtain ⟨hbc, hchain₂⟩ := List.isChain_cons_cons.mp hchain₁
  obtain ⟨hcd, -⟩ := List.isChain_cons_cons.mp hchain₂
  obtain ⟨ha_not, hnodup₁⟩ := List.nodup_cons.mp hnodup
  obtain ⟨hb_not, hnodup₂⟩ := List.nodup_cons.mp hnodup₁
  obtain ⟨hc_not, -⟩ := List.nodup_cons.mp hnodup₂
  have hab_ne : a ≠ b := fun h ↦ ha_not (by simp [h])
  have hac_ne : a ≠ c := fun h ↦ ha_not (by simp [h])
  have had_ne : a ≠ d := fun h ↦ ha_not (by simp [h])
  have hbc_ne : b ≠ c := fun h ↦ hb_not (by simp [h])
  have hbd_ne : b ≠ d := fun h ↦ hb_not (by simp [h])
  have hcd_ne : c ≠ d := fun h ↦ hc_not (by simp [h])
  have hex_cyc :
      ∃ x₀ x₁ x₂ x₃ : V,
        x₀ ≠ x₂ ∧ x₁ ≠ x₃ ∧
          D.Adj x₀ x₁ ∧ D.Adj x₁ x₂ ∧ D.Adj x₂ x₃ ∧ D.Adj x₃ x₀ := by
    by_cases hda : D.Adj d a
    · exact ⟨a, b, c, d, hac_ne, hbd_ne, hab, hbc, hcd, hda⟩
    · have had : D.Adj a d := (htourn.adj_iff_not_adj had_ne).mpr hda
      have hd_nu : ({d} : Set V) ≠ Set.univ := fun hu ↦
        had_ne ((Set.mem_singleton_iff.mp (hu ▸ Set.mem_univ a)))
      obtain ⟨u₁, hu₁, v₁, hv₁, huv₁⟩ :=
        hstrong.exists_adj_mem_notMem ⟨d, rfl⟩ hd_nu
      rw [Set.mem_singleton_iff] at hu₁
      subst u₁
      have hv₁_cases : v₁ = a ∨ v₁ = b ∨ v₁ = c ∨ v₁ = d := by
        simpa using hmem v₁
      have hdb : D.Adj d b := by
        rcases hv₁_cases with rfl | rfl | rfl | rfl
        · exact (hda huv₁).elim
        · exact huv₁
        · exact (htourn.isOriented.not_adj_symm hcd huv₁).elim
        · exact (hv₁ rfl).elim
      have hac_nu : ({a} : Set V)ᶜ ≠ Set.univ := fun hu ↦
        (hu ▸ Set.mem_univ a : a ∈ ({a} : Set V)ᶜ) rfl
      obtain ⟨u₂, hu₂, v₂, hv₂, huv₂⟩ :=
        hstrong.exists_adj_mem_notMem (S := ({a} : Set V)ᶜ) ⟨d, had_ne.symm⟩ hac_nu
      have hv₂a : v₂ = a := Classical.not_not.mp hv₂
      subst v₂
      have hu₂_cases : u₂ = a ∨ u₂ = b ∨ u₂ = c ∨ u₂ = d := by
        simpa using hmem u₂
      have hca : D.Adj c a := by
        rcases hu₂_cases with rfl | rfl | rfl | rfl
        · exact (hu₂ rfl).elim
        · exact (htourn.isOriented.not_adj_symm hab huv₂).elim
        · exact huv₂
        · exact (hda huv₂).elim
      exact ⟨a, d, b, c, hab_ne, hcd_ne.symm, had, hdb, hbc, hca⟩
  obtain ⟨x₀, x₁, x₂, x₃, hx02, hx13, hx01, hx12, hx23, hx30⟩ := hex_cyc
  rcases htourn.adj_or_adj hx02 with h02 | h20 <;> rcases htourn.adj_or_adj hx13 with h13 | h31
  · exact nonempty_iso_r4Tournament_of_six_arcs hcard htourn hx01 hx12 hx23 hx30 h02 h13
  · exact nonempty_iso_r4Tournament_of_six_arcs hcard htourn hx30 hx01 hx12 hx23 h31 h02
  · exact nonempty_iso_r4Tournament_of_six_arcs hcard htourn hx12 hx23 hx30 hx01 h13 h20
  · exact nonempty_iso_r4Tournament_of_six_arcs hcard htourn hx23 hx30 hx01 hx12 h20 h31

/-- The regular $5$-vertex self-converse tournament $\mathit{Reg}_5$ on `Fin 5`, where `i → j`
holds whenever `j ≡ i + 1 (mod 5)` or `j ≡ i + 2 (mod 5)`. -/
def reg5Tournament : Digraph (Fin 5) where
  Adj i j := j.val = (i.val + 1) % 5 ∨ j.val = (i.val + 2) % 5

/-- Definitional unfolding of `reg5Tournament`. -/
lemma reg5Tournament_def :
    reg5Tournament = ⟨fun i j ↦ j.val = (i.val + 1) % 5 ∨ j.val = (i.val + 2) % 5⟩ :=
  by rfl

/-- Adjacency characterization for `reg5Tournament`. -/
@[simp, grind =] theorem reg5Tournament_adj (i j : Fin 5) :
    reg5Tournament.Adj i j ↔ j.val = (i.val + 1) % 5 ∨ j.val = (i.val + 2) % 5 :=
  .rfl

/-- Decidable adjacency instance for `reg5Tournament`. -/
instance instDecidableRelReg5TournamentAdj : DecidableRel reg5Tournament.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (j.val = (i.val + 1) % 5 ∨ j.val = (i.val + 2) % 5))

/-- `reg5Tournament` is a tournament on `Fin 5`. -/
theorem isTournament_reg5Tournament : reg5Tournament.IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne, Digraph.isLoopless_iff]
  refine ⟨fun v ↦ ?_, fun u v hne ↦ ?_⟩
  · fin_cases v <;> decide
  · fin_cases u <;> fin_cases v <;> simp_all

/-- `reg5Tournament` is loopless. -/
theorem isLoopless_reg5Tournament : reg5Tournament.IsLoopless :=
  isTournament_reg5Tournament.isLoopless

/-- Every vertex of `reg5Tournament` has out-degree `2`. -/
theorem outDegree_reg5Tournament (v : Fin 5) : reg5Tournament.outDegree v = 2 := by
  fin_cases v <;> rw [Digraph.outDegree_eq_card_filter] <;> decide

/-- `reg5Tournament` is strongly connected (via the spanning cycle `0 → 1 → 2 → 3 → 4 → 0`). -/
theorem isStronglyConnected_reg5Tournament : reg5Tournament.IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  have h01 : reg5Tournament.Adj 0 1 := by decide
  have h12 : reg5Tournament.Adj 1 2 := by decide
  have h23 : reg5Tournament.Adj 2 3 := by decide
  have h34 : reg5Tournament.Adj 3 4 := by decide
  have h40 : reg5Tournament.Adj 4 0 := by decide
  have h0 : ∀ v : Fin 5, ReflTransGen reg5Tournament.Adj 0 v := by
    intro v
    fin_cases v
    · exact .refl
    · exact .single h01
    · exact (ReflTransGen.single h01).tail h12
    · exact ((ReflTransGen.single h01).tail h12).tail h23
    · exact (((ReflTransGen.single h01).tail h12).tail h23).tail h34
  have hto0 : ∀ u : Fin 5, ReflTransGen reg5Tournament.Adj u 0 := by
    intro u
    fin_cases u
    · exact .refl
    · exact (((ReflTransGen.single h12).tail h23).tail h34).tail h40
    · exact ((ReflTransGen.single h23).tail h34).tail h40
    · exact (ReflTransGen.single h34).tail h40
    · exact .single h40
  exact fun u v ↦ (hto0 u).trans (h0 v)

/-- `reg5Tournament` is self-converse via `Fin.revPerm` (`i ↦ 4 - i`). -/
theorem nonempty_iso_reverse_reg5Tournament :
    Nonempty (reg5Tournament.reverse.Iso reg5Tournament) := by
  refine ⟨⟨Fin.revPerm, ?_⟩⟩
  intro u v
  rw [Digraph.reverse_adj]
  fin_cases u <;> fin_cases v <;> decide

end SmallTournaments

/-! ### 4. Extremal $R_4$-Free Digraphs $E(m)$ -/

section ExtremalR4

/-- Core $3$-partite block size $k(m)$ in the extremal $R_4$-free digraph $E(m)$:
`m - 1` when `m % 3 = 1`, and `m` otherwise. -/
def extremalR4CoreSize (m : ℕ) : ℕ :=
  if m % 3 = 1 then m - 1 else m

/-- Definitional unfolding of `extremalR4CoreSize`. -/
lemma extremalR4CoreSize_def (m : ℕ) :
    extremalR4CoreSize m = if m % 3 = 1 then m - 1 else m :=
  by rfl

/-- `extremalR4CoreSize m` never exceeds `m`. -/
theorem extremalR4CoreSize_le (m : ℕ) : extremalR4CoreSize m ≤ m := by
  rw [extremalR4CoreSize_def]
  split_ifs <;> omega

/-- When `m % 3 = 1`, `extremalR4CoreSize m = m - 1`. -/
theorem extremalR4CoreSize_eq_sub_one {m : ℕ} (hm : m % 3 = 1) :
    extremalR4CoreSize m = m - 1 := by
  simp [extremalR4CoreSize_def, hm]

/-- When `m % 3 ≠ 1`, `extremalR4CoreSize m = m`. -/
theorem extremalR4CoreSize_eq_self {m : ℕ} (hm : m % 3 ≠ 1) :
    extremalR4CoreSize m = m := by
  simp [extremalR4CoreSize_def, hm]

/-- The extremal $R_4$-free digraph $E(m)$ on `Fin m`: composed of a complete $3$-partite directed
Turán graph $T_3(k)$ on `{i | i < k}` (with `k = extremalR4CoreSize m`), a transitive tournament
$TT_{m - k}$ on `{i | k ≤ i}`, and all arcs directed from `{i | i < k}` to `{i | k ≤ i}`. -/
def extremalR4 (m : ℕ) : Digraph (Fin m) where
  Adj i j :=
    (i.val < extremalR4CoreSize m ∧ j.val < extremalR4CoreSize m ∧ i.val % 3 ≠ j.val % 3) ∨
      (i.val < extremalR4CoreSize m ∧ extremalR4CoreSize m ≤ j.val) ∨
      (extremalR4CoreSize m ≤ i.val ∧ extremalR4CoreSize m ≤ j.val ∧ i < j)

/-- Definitional unfolding of `extremalR4`. -/
lemma extremalR4_def (m : ℕ) :
    extremalR4 m =
      ⟨fun i j ↦
        (i.val < extremalR4CoreSize m ∧ j.val < extremalR4CoreSize m ∧ i.val % 3 ≠ j.val % 3) ∨
          (i.val < extremalR4CoreSize m ∧ extremalR4CoreSize m ≤ j.val) ∨
          (extremalR4CoreSize m ≤ i.val ∧ extremalR4CoreSize m ≤ j.val ∧ i < j)⟩ :=
  by rfl

/-- Adjacency characterization for `extremalR4 m`. -/
@[simp, grind =] theorem extremalR4_adj {m : ℕ} (i j : Fin m) :
    (extremalR4 m).Adj i j ↔
      (i.val < extremalR4CoreSize m ∧ j.val < extremalR4CoreSize m ∧ i.val % 3 ≠ j.val % 3) ∨
        (i.val < extremalR4CoreSize m ∧ extremalR4CoreSize m ≤ j.val) ∨
        (extremalR4CoreSize m ≤ i.val ∧ extremalR4CoreSize m ≤ j.val ∧ i < j) :=
  .rfl

/-- Decidable adjacency instance for `extremalR4 m`. -/
instance instDecidableRelExtremalR4Adj (m : ℕ) : DecidableRel (extremalR4 m).Adj :=
  fun i j ↦
    inferInstanceAs
      (Decidable
        ((i.val < extremalR4CoreSize m ∧ j.val < extremalR4CoreSize m ∧ i.val % 3 ≠ j.val % 3) ∨
          (i.val < extremalR4CoreSize m ∧ extremalR4CoreSize m ≤ j.val) ∨
          (extremalR4CoreSize m ≤ i.val ∧ extremalR4CoreSize m ≤ j.val ∧ i < j)))

/-- Because `m - extremalR4CoreSize m ≤ 1`, any vertex `i : Fin m` with
`extremalR4CoreSize m ≤ i.val` is a terminal sink with no outgoing arcs in `extremalR4 m`. -/
theorem not_adj_extremalR4_of_coreSize_le {m : ℕ} {i : Fin m}
    (hi : extremalR4CoreSize m ≤ i.val) (j : Fin m) :
    ¬ (extremalR4 m).Adj i j := by
  rw [extremalR4_adj]
  rw [extremalR4CoreSize_def] at hi ⊢
  split_ifs at hi ⊢ with hm
  · have hi_lt := i.isLt
    have hj_lt := j.isLt
    have hij : ¬ i < j := by
      rw [Fin.lt_def]
      omega
    intro h
    rcases h with ⟨hlt, -⟩ | ⟨hlt, -⟩ | ⟨-, -, hlt⟩
    · omega
    · omega
    · exact hij hlt
  · exact absurd hi (Nat.not_le_of_lt i.isLt)

/-- When `m % 3 ≠ 1`, `extremalR4 m` coincides with `directedTuran m 3`. -/
theorem extremalR4_eq_directedTuran {m : ℕ} (hm : m % 3 ≠ 1) :
    extremalR4 m = directedTuran m 3 := by
  ext i j
  rw [extremalR4_adj, directedTuran_adj, extremalR4CoreSize_eq_self hm]
  have hi : i.val < m := i.isLt
  have hj : j.val < m := j.isLt
  have hni : ¬ m ≤ i.val := Nat.not_le_of_lt hi
  have hnj : ¬ m ≤ j.val := Nat.not_le_of_lt hj
  simp [hi, hj, hni, hnj]

/-- On `1` vertex, both `extremalR4 1` and `directedTuran 1 3` have zero arcs and hence coincide. -/
theorem extremalR4_one : extremalR4 1 = directedTuran 1 3 := by
  ext i j
  fin_cases i
  fin_cases j
  decide

/-- Every `extremalR4 m` is loopless. -/
theorem isLoopless_extremalR4 (m : ℕ) : (extremalR4 m).IsLoopless := by
  intro i hi
  rw [extremalR4_adj] at hi
  rcases hi with ⟨-, -, hne⟩ | ⟨hlt, hle⟩ | ⟨-, -, hlt⟩
  · exact hne rfl
  · omega
  · exact lt_irrefl i hlt

/-- Every `extremalR4 m` is `r4Tournament`-free (`R_4`-free). -/
theorem isFree_r4Tournament_extremalR4 (m : ℕ) : r4Tournament.IsFree (extremalR4 m) := by
  by_cases hm : m % 3 = 1
  · rw [Digraph.isFree_iff, Digraph.containsCopy_iff]
    rintro ⟨f⟩
    have hf_lt : ∀ u : Fin 4, (f u).val < extremalR4CoreSize m := by
      intro u
      obtain ⟨w, huw⟩ := Digraph.outDegree_pos_iff.mp (outDegree_r4Tournament_pos u)
      by_contra hge
      exact not_adj_extremalR4_of_coreSize_le (Nat.le_of_not_lt hge) (f w) (f.map_adj huw)
    let g : Fin 4 → Fin (extremalR4CoreSize m) := fun u ↦ ⟨(f u).val, hf_lt u⟩
    have hginj : Injective g := fun u v huv ↦ f.injective (Fin.ext (Fin.mk.inj huv))
    have hgmap :
        ∀ {u v : Fin 4},
          r4Tournament.Adj u v → (directedTuran (extremalR4CoreSize m) 3).Adj (g u) (g v) := by
      intro u v huv
      have hadj := (extremalR4_adj (f u) (f v)).mp (f.map_adj huv)
      rw [directedTuran_adj]
      rcases hadj with ⟨-, -, hmod⟩ | ⟨-, hge⟩ | ⟨hge, -⟩
      · exact hmod
      · exact absurd (hf_lt v) (Nat.not_lt_of_ge hge)
      · exact absurd (hf_lt u) (Nat.not_lt_of_ge hge)
    have hfree_core : r4Tournament.IsFree (directedTuran (extremalR4CoreSize m) 3) :=
      isFree_directedTuran_of_isTournament isTournament_r4Tournament (by decide) (by simp)
    exact (Digraph.isFree_iff.mp hfree_core) ⟨⟨⟨g, hgmap⟩, hginj⟩⟩
  · rw [extremalR4_eq_directedTuran hm]
    exact isFree_directedTuran_of_isTournament isTournament_r4Tournament (by decide) (by simp)

private lemma outDegree_extremalR4_three_mul_add_one_castSucc (q : ℕ) (i : Fin (3 * q)) :
    (extremalR4 (3 * q + 1)).outDegree i.castSucc = 2 * q + 1 := by
  have hcore : extremalR4CoreSize (3 * q + 1) = 3 * q := by
    rw [extremalR4CoreSize_eq_sub_one (by omega)]
    omega
  rw [Digraph.outDegree_eq_card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  have hlast : (extremalR4 (3 * q + 1)).Adj i.castSucc (Fin.last (3 * q)) := by
    rw [extremalR4_adj, hcore, Fin.val_castSucc, Fin.val_last]
    exact .inr (.inl ⟨i.isLt, le_rfl⟩)
  have hinit :
      (∑ j : Fin (3 * q), if (extremalR4 (3 * q + 1)).Adj i.castSucc j.castSucc then 1 else 0) =
        (directedTuran (3 * q) 3).outDegree i := by
    rw [Digraph.outDegree_eq_card_filter, Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hij :
        (extremalR4 (3 * q + 1)).Adj i.castSucc j.castSucc ↔
          (directedTuran (3 * q) 3).Adj i j := by
      rw [extremalR4_adj, directedTuran_adj, hcore, Fin.val_castSucc, Fin.val_castSucc]
      have hi : i.val < 3 * q := i.isLt
      have hj : j.val < 3 * q := j.isLt
      have hni : ¬ 3 * q ≤ i.val := Nat.not_le_of_lt hi
      have hnj : ¬ 3 * q ≤ j.val := Nat.not_le_of_lt hj
      simp [hi, hj, hni, hnj]
    split_ifs <;> tauto
  simp only [hlast, ↓reduceIte]
  rw [hinit, outDegree_directedTuran_three_mul]

/-- Exact evaluation `outDegreeSqSum (extremalR4 (3 * q)) = 12 * q ^ 3`. -/
theorem outDegreeSqSum_extremalR4_three_mul (q : ℕ) :
    outDegreeSqSum (extremalR4 (3 * q)) = 12 * q ^ 3 := by
  rw [extremalR4_eq_directedTuran (by omega), outDegreeSqSum_directedTuran_three_mul]

/-- Exact evaluation
`outDegreeSqSum (extremalR4 (3 * q + 1)) = 12 * q ^ 3 + 12 * q ^ 2 + 3 * q` for all `q : ℕ`
(including `q = 0`, where both sides equal `0`). -/
theorem outDegreeSqSum_extremalR4_three_mul_add_one (q : ℕ) :
    outDegreeSqSum (extremalR4 (3 * q + 1)) = 12 * q ^ 3 + 12 * q ^ 2 + 3 * q := by
  have hcore : extremalR4CoreSize (3 * q + 1) = 3 * q := by
    rw [extremalR4CoreSize_eq_sub_one (by omega)]
    omega
  have hlast_zero : (extremalR4 (3 * q + 1)).outDegree (Fin.last (3 * q)) = 0 := by
    rw [Digraph.outDegree_eq_zero_iff]
    exact not_adj_extremalR4_of_coreSize_le (by simp [hcore])
  rw [outDegreeSqSum_def, Fin.sum_univ_castSucc, hlast_zero]
  simp_rw [outDegree_extremalR4_three_mul_add_one_castSucc]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    zero_pow (by decide : 2 ≠ 0), Nat.add_zero]
  ring

/-- Exact evaluation
`outDegreeSqSum (extremalR4 (3 * q + 2)) = 12 * q ^ 3 + 24 * q ^ 2 + 14 * q + 2`. -/
theorem outDegreeSqSum_extremalR4_three_mul_add_two (q : ℕ) :
    outDegreeSqSum (extremalR4 (3 * q + 2)) = 12 * q ^ 3 + 24 * q ^ 2 + 14 * q + 2 := by
  rw [extremalR4_eq_directedTuran (by omega), outDegreeSqSum_directedTuran_three_mul_add_two]

/-- Combined exact evaluations of `outDegreeSqSum (extremalR4 m)` across all three residue classes
modulo `3`. -/
theorem outDegreeSqSum_extremalR4 (q : ℕ) :
    outDegreeSqSum (extremalR4 (3 * q)) = 12 * q ^ 3 ∧
      outDegreeSqSum (extremalR4 (3 * q + 1)) = 12 * q ^ 3 + 12 * q ^ 2 + 3 * q ∧
      outDegreeSqSum (extremalR4 (3 * q + 2)) =
        12 * q ^ 3 + 24 * q ^ 2 + 14 * q + 2 :=
  ⟨outDegreeSqSum_extremalR4_three_mul q,
    outDegreeSqSum_extremalR4_three_mul_add_one q,
    outDegreeSqSum_extremalR4_three_mul_add_two q⟩

/-- Lower-bound witness for $TT_4$: `outDegreeSqSum (directedTuran m 3) ≤ exL2Out m TT₄`. -/
theorem outDegreeSqSum_directedTuran_three_le_exL2Out_tt4 (m : ℕ) :
    outDegreeSqSum (directedTuran m 3) ≤ exL2Out m (transitiveTournament 4) :=
  outDegreeSqSum_le_exL2Out_fin (isLoopless_directedTuran m 3)
    (isFree_directedTuran_of_isTournament (isTournament_transitiveTournament 4)
      (by decide) (by simp))

/-- Lower-bound witness for $R_4$: `outDegreeSqSum (extremalR4 m) ≤ exL2Out m R₄`. -/
theorem outDegreeSqSum_extremalR4_le_exL2Out_r4 (m : ℕ) :
    outDegreeSqSum (extremalR4 m) ≤ exL2Out m r4Tournament :=
  outDegreeSqSum_le_exL2Out_fin (isLoopless_extremalR4 m) (isFree_r4Tournament_extremalR4 m)

/-- Lower-bound witness for $\mathit{Reg}_5$:
`outDegreeSqSum (directedTuran m 4) ≤ exL2Out m Reg₅`. -/
theorem outDegreeSqSum_directedTuran_four_le_exL2Out_reg5 (m : ℕ) :
    outDegreeSqSum (directedTuran m 4) ≤ exL2Out m reg5Tournament :=
  outDegreeSqSum_le_exL2Out_fin (isLoopless_directedTuran m 4)
    (isFree_directedTuran_of_isTournament isTournament_reg5Tournament (by decide) (by simp))

end ExtremalR4

end Papers.arxiv_2609_05042
