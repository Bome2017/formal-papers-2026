module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ismaili Alaoui, Oded Lachish, Nikhil
   S. Mande, "Directed Cut-Query Complexity of Finding a King", arXiv:2610.40521 (v1),
   https://arxiv.org/abs/2610.40521. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_40521.Defs
public import PaperLib.Combinatorics.Digraph.ArcReversal

/-!
# Equivalence of King-Finding and Maximum-Outdegree Search

This module formalizes Section 2 (`\label{sec:structure}`) of Ziad Ismaili Alaoui, Oded Lachish,
and Nikhil S. Mande, *Directed Cut-Query Complexity of Finding a King* (`arXiv:2610.40521v1`):

1. **Cut-query degree formula & indistinguishability**:
   - `cutCount_add_choose_two` (`\label{eq:cut}`): for every tournament $T$ on a finite vertex
     set $V$ and $S \subseteq V$, $c_T(S) + \binom{|S|}{2} = \sum_{v \in S} d_T^+(v)$.
   - `cutQueryTree_eval_eq_of_outDegree_eq` and `cutQueryTree_trace_eq_of_outDegree_eq`
     (`\label{lem:indistinguishable}`): any two tournaments with identical outdegree vectors yield
     identical cut-query answers, query traces, and outputs under every deterministic algorithm.
2. **Covering, non-kings, and directed triangle reversal**:
   - `Covers.not_isKing` (`\label{obs:cover-no-king}`): any covered vertex in a tournament is not a
     king.
   - `exists_covers_of_not_isKing`, `Covers.outDegree_lt`, and `exists_outDegree_gt_of_not_isKing`
     (`\label{eq:cover-degree}`): every non-king is covered by some vertex of strictly larger
     outdegree.
   - `reverseTriangle`, `reverseTriangle_isTournament`, `reverseTriangle_outDegree`
     (`\label{obs:triangle}`): reversing all three edges of a directed triangle in a tournament
     yields a tournament with identical outdegrees.
   - `exists_realization_covers_of_lt` (`\label{lem:cover}`): whenever $\mathbf{d}$ is realizable
     and $d_v < d_w$, there is a realization of $\mathbf{d}$ in which $w$ covers $v$.
3. **Universal kings, algorithmic equivalence, and upper bound**:
   - `forall_realization_isKing_iff_max` (`\label{cor:universal}`): the vertices that are kings in
     every realization of $\mathbf{d}$ are precisely the maximum-outdegree vertices.
   - `solvesKing_iff_solvesMod` and `ddcKing_eq_ddcMod` (`\label{cor:equivalence}`):
     $\mathrm{D}_{\mathrm{dc}}(\mathrm{KING}_n) = \mathrm{D}_{\mathrm{dc}}(\mathrm{MOD}_n)$.
   - `ddcKing_le_sub_one` (`\label{prop:upper}`): for every $n \ge 1$,
     $\mathrm{D}_{\mathrm{dc}}(\mathrm{KING}_n) \le n - 1$.

## Main declarations

- `Papers.«arxiv-2610.40521».cutCount_add_choose_two`
- `Papers.«arxiv-2610.40521».cutQueryTree_eval_eq_of_outDegree_eq`
- `Papers.«arxiv-2610.40521».Covers.not_isKing`
- `Papers.«arxiv-2610.40521».exists_realization_covers_of_lt`
- `Papers.«arxiv-2610.40521».forall_realization_isKing_iff_max`
- `Papers.«arxiv-2610.40521».solvesKing_iff_solvesMod`
- `Papers.«arxiv-2610.40521».ddcKing_eq_ddcMod`
- `Papers.«arxiv-2610.40521».ddcKing_le_sub_one`

## Source correspondence

- `main.tex`:
  - `\label{eq:cut}` (`main.tex:93-95`): `cutCount_add_choose_two`,
    `cutCount_eq_sum_outDegree_sub`.
  - `\label{lem:indistinguishable}` (`main.tex:87-89`): `cutQueryTree_eval_eq_of_outDegree_eq`,
    `cutQueryTree_trace_eq_of_outDegree_eq`.
  - `\label{obs:cover-no-king}` (`main.tex:111-113`): `Covers.not_isKing`.
  - `\label{eq:cover-degree}` (`main.tex:115-119`): `exists_covers_of_not_isKing`,
    `Covers.outDegree_lt`, `exists_outDegree_gt_of_not_isKing`.
  - `\label{obs:triangle}` (`main.tex:122-124`): `reverseTriangle`,
    `reverseTriangle_isTournament`, `reverseTriangle_outDegree`.
  - `\label{lem:cover}` (`main.tex:129-131`): `exists_realization_covers_of_lt`.
  - `\label{cor:universal}` (`main.tex:152-154`): `forall_realization_isKing_iff_max`.
  - `\label{cor:equivalence}` (`main.tex:161-166`): `solvesKing_iff_solvesMod`,
    `ddcKing_eq_ddcMod`.
  - `\label{prop:upper}` (`main.tex:173-175`): `ddcKing_le_sub_one`.
-/

public section

open Finset

namespace Papers.arxiv_2610_40521

section CutDegreeAndIndistinguishability

variable {V : Type*}

/-- Counting internal tournament arcs inside `S` gives `(#S).choose 2`. -/
private lemma card_internal_arcs_eq_choose_two [Fintype V] [DecidableEq V] {D : Digraph V}
    [DecidableRel D.Adj] (hD : D.IsTournament) (S : Finset V) :
    #{p : V × V | p.1 ∈ S ∧ p.2 ∈ S ∧ D.Adj p.1 p.2} = (#S).choose 2 := by
  classical
  have htor : (D.induce (S : Set V)).IsTournament := hD.induce S
  have harc := htor.arcCount_eq_choose_two
  have hcard_s : Fintype.card (S : Set V) = #S := Fintype.card_coe S
  rw [Digraph.arcCount_eq_card_filter, hcard_s] at harc
  rw [← harc]
  refine Finset.card_bij (fun p hp ↦ (⟨p.1, (Finset.mem_filter.mp hp).2.1⟩,
      ⟨p.2, (Finset.mem_filter.mp hp).2.2.1⟩)) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
      (fun q hq ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact Digraph.induce_adj.mpr hp.2.2
  · exact Prod.ext (congrArg Subtype.val (Prod.mk.inj h).1)
      (congrArg Subtype.val (Prod.mk.inj h).2)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact ⟨(q.1.1, q.2.1), ⟨q.1.2, q.2.2, Digraph.induce_adj.mp hq⟩, rfl⟩

/-- Counting all outgoing arcs from `S` gives `∑ v ∈ S, D.outDegree v`. -/
private lemma card_all_out_arcs_eq_sum [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (S : Finset V) :
    #{p : V × V | p.1 ∈ S ∧ D.Adj p.1 p.2} = ∑ v ∈ S, D.outDegree v := by
  have heq : (Finset.univ.filter fun p : V × V ↦ p.1 ∈ S ∧ D.Adj p.1 p.2) =
      S.biUnion (fun v ↦ (Finset.univ.filter fun w : V ↦ D.Adj v w).map
        ⟨fun w ↦ (v, w), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_map]
    exact ⟨fun ⟨hp1, hadj⟩ ↦ ⟨p.1, hp1, p.2, hadj, Prod.ext rfl rfl⟩,
      fun ⟨v, hv, w, hadj, hp⟩ ↦ hp ▸ ⟨hv, hadj⟩⟩
  rw [heq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_map, Digraph.outDegree_eq_card_filter]
  · intro u _ v _ huv
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rintro _ ⟨w₁, _, rfl⟩ ⟨w₂, _, h2⟩
    exact huv (Prod.mk.inj h2).1.symm

/-- **Cut-degree identity (`\label{eq:cut}`)**: in a finite tournament `D`, the directed cut count
$c_D(S)$ plus $\binom{|S|}{2}$ equals $\sum_{v \in S} d_D^+(v)$. -/
theorem cutCount_add_choose_two [Fintype V] {D : Digraph V} (hD : D.IsTournament) (S : Finset V) :
    cutCount D S + (#S).choose 2 = ∑ v ∈ S, D.outDegree v := by
  classical
  rw [cutCount_eq_card_filter, ← card_internal_arcs_eq_choose_two hD S,
    ← card_all_out_arcs_eq_sum D S]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun p : V × V ↦ p.1 ∈ S ∧ D.Adj p.1 p.2)
    (p := fun p : V × V ↦ p.2 ∉ S)
  convert hsplit using 2
  · congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  · congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]; tauto

/-- Subtraction form of the cut-degree identity (`\label{eq:cut}`):
$c_D(S) = \sum_{v \in S} d_D^+(v) - \binom{|S|}{2}$. -/
theorem cutCount_eq_sum_outDegree_sub [Fintype V] {D : Digraph V} (hD : D.IsTournament)
    (S : Finset V) :
    cutCount D S = (∑ v ∈ S, D.outDegree v) - (#S).choose 2 := by
  have h := cutCount_add_choose_two hD S
  omega

/-- Two tournaments on `V` with identical outdegrees have identical directed cut counts on every
subset `S`. -/
theorem cutCount_eq_of_outDegree_eq [Fintype V] {D₁ D₂ : Digraph V} (hD₁ : D₁.IsTournament)
    (hD₂ : D₂.IsTournament) (hdeg : ∀ v : V, D₁.outDegree v = D₂.outDegree v) (S : Finset V) :
    cutCount D₁ S = cutCount D₂ S := by
  rw [cutCount_eq_sum_outDegree_sub hD₁, cutCount_eq_sum_outDegree_sub hD₂]
  congr 1
  exact Finset.sum_congr rfl fun v _ ↦ hdeg v

/-- **Cut-query indistinguishability (`\label{lem:indistinguishable}`)**: if tournaments `D₁` and
`D₂` on `V` have identical outdegrees, every deterministic cut-query algorithm produces the same
output on `D₁` and `D₂`. -/
theorem cutQueryTree_eval_eq_of_outDegree_eq {α : Type*} [Fintype V] {D₁ D₂ : Digraph V}
    (hD₁ : D₁.IsTournament) (hD₂ : D₂.IsTournament)
    (hdeg : ∀ v : V, D₁.outDegree v = D₂.outDegree v) (alg : CutQueryTree V α) :
    alg.eval (cutCount D₁) = alg.eval (cutCount D₂) := by
  have horacle : cutCount D₁ = cutCount D₂ := funext (cutCount_eq_of_outDegree_eq hD₁ hD₂ hdeg)
  rw [horacle]

/-- **Cut-query trace indistinguishability (`\label{lem:indistinguishable}`)**: if tournaments `D₁`
and `D₂` on `V` have identical outdegrees, every deterministic cut-query algorithm issues the
exact same sequence of queries on `D₁` and `D₂`. -/
theorem cutQueryTree_trace_eq_of_outDegree_eq {α : Type*} [Fintype V] {D₁ D₂ : Digraph V}
    (hD₁ : D₁.IsTournament) (hD₂ : D₂.IsTournament)
    (hdeg : ∀ v : V, D₁.outDegree v = D₂.outDegree v) (alg : CutQueryTree V α) :
    alg.trace (cutCount D₁) = alg.trace (cutCount D₂) := by
  have horacle : cutCount D₁ = cutCount D₂ := funext (cutCount_eq_of_outDegree_eq hD₁ hD₂ hdeg)
  rw [horacle]

end CutDegreeAndIndistinguishability

section CoveringAndTriangleReversal

variable {V : Type*}

/-- **Observation (`\label{obs:cover-no-king}`)**: if a vertex `w` covers a vertex `v` in a
tournament `D`, then `v` is not a king in `D`. -/
theorem Covers.not_isKing {D : Digraph V} (hD : D.IsTournament) {w v : V} (hcov : Covers D w v) :
    ¬ D.IsKing v := by
  obtain ⟨hwv, hwx⟩ := covers_iff.mp hcov
  intro hking
  rcases hking w with rfl | hvw | ⟨u, hvu, huw⟩
  · exact hD.isLoopless.not_adj_self w hwv
  · exact hD.isOriented.not_adj_symm hwv hvw
  · exact hD.isOriented.not_adj_symm (hwx u hvu) huw

/-- Converse of covering observation (`main.tex:115`): if `v` is not a king in a tournament `D`,
then some vertex `w` covers `v`. -/
theorem exists_covers_of_not_isKing {D : Digraph V} (hD : D.IsTournament) {v : V}
    (hnk : ¬ D.IsKing v) : ∃ w : V, Covers D w v := by
  rw [Digraph.isKing_iff] at hnk
  push Not at hnk
  obtain ⟨w, hwv_ne, hnvw, hno2⟩ := hnk
  refine ⟨w, covers_iff.mpr ⟨(hD.adj_iff_not_adj hwv_ne).mpr hnvw, fun x hvx ↦ ?_⟩⟩
  have hwx_ne : w ≠ x := fun hwx ↦ hnvw (hwx ▸ hvx)
  exact (hD.adj_iff_not_adj hwx_ne).mpr (hno2 x hvx)

/-- If `w` covers `v` in a finite tournament `D`, then `D.outDegree v < D.outDegree w`
(`main.tex:115`). -/
theorem Covers.outDegree_lt [Fintype V] {D : Digraph V} (hD : D.IsTournament) {w v : V}
    (hcov : Covers D w v) : D.outDegree v < D.outDegree w := by
  obtain ⟨hwv, hwx⟩ := covers_iff.mp hcov
  have hsub : insert v (D.outNeighborSet v) ⊆ D.outNeighborSet w := by
    rintro x (rfl | hvx)
    · exact hwv
    · exact hwx x hvx
  rw [Digraph.outDegree_eq_ncard, Digraph.outDegree_eq_ncard]
  calc
    (D.outNeighborSet v).ncard < (D.outNeighborSet v).ncard + 1 := Nat.lt_succ_self _
    _ = (insert v (D.outNeighborSet v)).ncard :=
      (Set.ncard_insert_of_notMem (hD.isLoopless.not_adj_self v) (Set.toFinite _)).symm
    _ ≤ (D.outNeighborSet w).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

/-- **Degree-witness characterization (`\label{eq:cover-degree}`)**: if `v` is not a king in a
finite tournament `D`, then there exists a vertex `w` with `D.outDegree v + 1 ≤ D.outDegree w`. -/
theorem exists_outDegree_gt_of_not_isKing [Fintype V] {D : Digraph V} (hD : D.IsTournament) {v : V}
    (hnk : ¬ D.IsKing v) : ∃ w : V, D.outDegree v + 1 ≤ D.outDegree w := by
  obtain ⟨w, hcov⟩ := exists_covers_of_not_isKing hD hnk
  exact ⟨w, Nat.succ_le_of_lt (hcov.outDegree_lt hD)⟩

/-- Reversing all three edges of a directed triangle `a → b → c → a` in a digraph `D`. -/
def reverseTriangle (D : Digraph V) (a b c : V) : Digraph V :=
  ((D.reverseArc a b).reverseArc b c).reverseArc c a

/-- Definitional unfolding of `reverseTriangle`. -/
lemma reverseTriangle_def (D : Digraph V) (a b c : V) :
    reverseTriangle D a b c = ((D.reverseArc a b).reverseArc b c).reverseArc c a := by rfl

/-- Reversing a triangle preserves the tournament property. -/
theorem reverseTriangle_isTournament {D : Digraph V} (hD : D.IsTournament) (a b c : V) :
    (reverseTriangle D a b c).IsTournament := by
  rw [reverseTriangle_def, Digraph.isTournament_iff, Digraph.isOrientationOf_reverseArc_iff,
    Digraph.isOrientationOf_reverseArc_iff, Digraph.isOrientationOf_reverseArc_iff]
  exact hD

/-- **Triangle-reversal outdegree invariance (`\label{obs:triangle}`)**: reversing all three
edges of a directed triangle `a → b → c → a` in a finite tournament preserves the outdegree of
every vertex. -/
theorem reverseTriangle_outDegree [Fintype V] {D : Digraph V} (hD : D.IsTournament) {a b c : V}
    (hab : D.Adj a b) (hbc : D.Adj b c) (hca : D.Adj c a) (u : V) :
    (reverseTriangle D a b c).outDegree u = D.outDegree u := by
  classical
  have hne_ab : a ≠ b := hD.isLoopless.ne_of_adj hab
  have hne_bc : b ≠ c := hD.isLoopless.ne_of_adj hbc
  have hne_ca : c ≠ a := hD.isLoopless.ne_of_adj hca
  let D₁ := D.reverseArc a b
  have hD₁ : D₁.IsTournament := (Digraph.isOrientationOf_reverseArc_iff).mpr hD
  have hbc₁ : D₁.Adj b c := by
    dsimp [D₁]
    simp [Digraph.reverseArc_adj, hne_ab.symm, hne_ca, hbc]
  let D₂ := D₁.reverseArc b c
  have hD₂ : D₂.IsTournament := (Digraph.isOrientationOf_reverseArc_iff).mpr hD₁
  have hca₂ : D₂.Adj c a := by
    dsimp [D₂, D₁]
    simp [Digraph.reverseArc_adj, hne_bc.symm, hne_ab, hne_ca, hca]
  rw [reverseTriangle_def]
  change (D₂.reverseArc c a).outDegree u = D.outDegree u
  by_cases hua : u = a
  · subst hua
    have h1 : D₁.outDegree u + 1 = D.outDegree u :=
      hD.isOrientationOf_top.outDegree_reverseArc_left_add_one hab
    have h2 : D₂.outDegree u = D₁.outDegree u :=
      Digraph.outDegree_reverseArc_of_ne (u := b) (v := c) (w := u) hne_ab hne_ca.symm
    have h3 : (D₂.reverseArc c u).outDegree u = D₂.outDegree u + 1 :=
      hD₂.isOrientationOf_top.outDegree_reverseArc_right hca₂
    omega
  · by_cases hub : u = b
    · subst hub
      have h1 : D₁.outDegree u = D.outDegree u + 1 :=
        hD.isOrientationOf_top.outDegree_reverseArc_right hab
      have h2 : D₂.outDegree u + 1 = D₁.outDegree u :=
        hD₁.isOrientationOf_top.outDegree_reverseArc_left_add_one hbc₁
      have h3 : (D₂.reverseArc c a).outDegree u = D₂.outDegree u :=
        Digraph.outDegree_reverseArc_of_ne (u := c) (v := a) (w := u) hne_bc hne_ab.symm
      omega
    · by_cases huc : u = c
      · subst huc
        have h1 : D₁.outDegree u = D.outDegree u :=
          Digraph.outDegree_reverseArc_of_ne (u := a) (v := b) (w := u) hne_ca hne_bc.symm
        have h2 : D₂.outDegree u = D₁.outDegree u + 1 :=
          hD₁.isOrientationOf_top.outDegree_reverseArc_right hbc₁
        have h3 : (D₂.reverseArc u a).outDegree u + 1 = D₂.outDegree u :=
          hD₂.isOrientationOf_top.outDegree_reverseArc_left_add_one hca₂
        omega
      · have h1 : D₁.outDegree u = D.outDegree u := Digraph.outDegree_reverseArc_of_ne hua hub
        have h2 : D₂.outDegree u = D₁.outDegree u := Digraph.outDegree_reverseArc_of_ne hub huc
        have h3 : (D₂.reverseArc c a).outDegree u = D₂.outDegree u :=
          Digraph.outDegree_reverseArc_of_ne huc hua
        omega

/-- Adjacency in `reverseTriangle D a b c` at a pair `(x, y)` when `x` is disjoint from
`{a, b, c}` agrees with `D`. -/
private lemma reverseTriangle_adj_of_notMem {D : Digraph V} {a b c x y : V}
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) :
    (reverseTriangle D a b c).Adj x y ↔ D.Adj x y := by
  rw [reverseTriangle_def,
    Digraph.reverseArc_adj_of_ne (fun h ↦ hxc h.1) (fun h ↦ hxa h.1),
    Digraph.reverseArc_adj_of_ne (fun h ↦ hxb h.1) (fun h ↦ hxc h.1),
    Digraph.reverseArc_adj_of_ne (fun h ↦ hxa h.1) (fun h ↦ hxb h.1)]

/-- Adjacency in `reverseTriangle D a b c` at `(x, y)` when `y` is disjoint from `{a, b, c}`
agrees with `D`. -/
private lemma reverseTriangle_adj_of_right_notMem {D : Digraph V} {a b c x y : V}
    (hya : y ≠ a) (hyb : y ≠ b) (hyc : y ≠ c) :
    (reverseTriangle D a b c).Adj x y ↔ D.Adj x y := by
  rw [reverseTriangle_def,
    Digraph.reverseArc_adj_of_ne (fun h ↦ hya h.2) (fun h ↦ hyc h.2),
    Digraph.reverseArc_adj_of_ne (fun h ↦ hyc h.2) (fun h ↦ hyb h.2),
    Digraph.reverseArc_adj_of_ne (fun h ↦ hyb h.2) (fun h ↦ hya h.2)]

/-- Reversing `a → b → c → a` in a tournament flips `(a, b)` to `(b, a)`. -/
private lemma reverseTriangle_adj_ba {D : Digraph V} (hD : D.IsTournament) {a b c : V}
    (hab : D.Adj a b) (hbc : D.Adj b c) (hca : D.Adj c a) :
    (reverseTriangle D a b c).Adj b a := by
  have hne_bc : b ≠ c := hD.isLoopless.ne_of_adj hbc
  have hne_ca : c ≠ a := hD.isLoopless.ne_of_adj hca
  rw [reverseTriangle_def]
  simp [Digraph.reverseArc_adj, hne_bc, hne_ca.symm, hab]

/-- Reversing `a → b → c → a` in a tournament flips `(c, a)` to `(a, c)`. -/
private lemma reverseTriangle_adj_ac {D : Digraph V} (hD : D.IsTournament) {a b c : V}
    (hab : D.Adj a b) (hbc : D.Adj b c) (hca : D.Adj c a) :
    (reverseTriangle D a b c).Adj a c := by
  have hne_ab : a ≠ b := hD.isLoopless.ne_of_adj hab
  have hne_bc : b ≠ c := hD.isLoopless.ne_of_adj hbc
  rw [reverseTriangle_def]
  simp [Digraph.reverseArc_adj, hne_ab, hne_bc.symm, hca]

/-- Step 1 of Lemma 6 (`main.tex:134`): given a tournament `D` realizing `d` with `d v < d w`,
produce a tournament `D'` realizing `d` with `D'.Adj w v`. -/
private lemma exists_realization_adj_of_lt {n : ℕ} {d : Fin n → ℕ} (hd : IsRealizableOutDegree d)
    {v w : Fin n} (hvw_deg : d v < d w) :
    ∃ D : Digraph (Fin n), D.IsTournament ∧ (∀ u, D.outDegree u = d u) ∧ D.Adj w v := by
  obtain ⟨D, hD, hD_deg⟩ := isRealizableOutDegree_iff.mp hd
  by_cases hwv : D.Adj w v
  · exact ⟨D, hD, hD_deg, hwv⟩
  · have hne : w ≠ v := fun h ↦ by subst h; exact lt_irrefl _ hvw_deg
    have hvw : D.Adj v w := (hD.adj_iff_not_adj hne.symm).mpr hwv
    have hex_y : ∃ y : Fin n, D.Adj w y ∧ D.Adj y v := by
      by_contra hno
      push Not at hno
      have hsub : D.outNeighborSet w ⊆ D.outNeighborSet v := by
        intro y hwy
        have hyv_ne : y ≠ v := fun h ↦ by subst h; exact hwv hwy
        exact (hD.adj_iff_not_adj hyv_ne.symm).mpr (hno y hwy)
      have hle : D.outDegree w ≤ D.outDegree v := by
        rw [Digraph.outDegree_eq_ncard, Digraph.outDegree_eq_ncard]
        exact Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [hD_deg w, hD_deg v] at hle
      omega
    obtain ⟨y, hwy, hyv⟩ := hex_y
    refine ⟨reverseTriangle D v w y, reverseTriangle_isTournament hD v w y, fun u ↦ ?_,
      reverseTriangle_adj_ba hD hvw hwy hyv⟩
    rw [reverseTriangle_outDegree hD hvw hwy hyv u, hD_deg u]

/-- Number of out-neighbors of `v` not beaten by `w` in `D`. -/
private noncomputable def uncoveredCount {n : ℕ} (D : Digraph (Fin n)) (w v : Fin n) : ℕ := by
  classical exact #{x : Fin n | D.Adj v x ∧ ¬ D.Adj w x}

/-- Step 2 of Lemma 6 (`main.tex:135-150`): induction on `uncoveredCount D w v`. -/
private lemma exists_covers_of_adj_and_lt {n : ℕ} {d : Fin n → ℕ} {v w : Fin n}
    (hvw_deg : d v < d w) :
    ∀ (m : ℕ) (D : Digraph (Fin n)), D.IsTournament → (∀ u, D.outDegree u = d u) → D.Adj w v →
      uncoveredCount D w v = m →
      ∃ D' : Digraph (Fin n), D'.IsTournament ∧ (∀ u, D'.outDegree u = d u) ∧ Covers D' w v
  | 0, D, hD, hdeg, hwv, hm => by
    classical
    refine ⟨D, hD, hdeg, covers_iff.mpr ⟨hwv, fun x hvx ↦ ?_⟩⟩
    by_contra hwx
    have hmem : x ∈ Finset.univ.filter (fun z : Fin n ↦ D.Adj v z ∧ ¬ D.Adj w z) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hvx, hwx⟩
    have hpos : 0 < uncoveredCount D w v := by
      unfold uncoveredCount
      convert Finset.card_pos.mpr ⟨x, hmem⟩
    omega
  | m + 1, D, hD, hdeg, hwv, hm => by
    classical
    let A := Finset.univ.filter (fun z : Fin n ↦ D.Adj v z ∧ ¬ D.Adj w z)
    let B := Finset.univ.filter (fun z : Fin n ↦ D.Adj w z ∧ ¬ D.Adj v z ∧ z ≠ v)
    let C := Finset.univ.filter (fun z : Fin n ↦ D.Adj v z ∧ D.Adj w z)
    have hdv_card : D.outDegree v = #C + #A := by
      rw [Digraph.outDegree_eq_card_filter]
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter (fun z : Fin n ↦ D.Adj v z))
        (p := fun z : Fin n ↦ D.Adj w z)
      convert hsplit.symm using 2
      · congr 1; ext z; simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      · congr 1; ext z; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    have hdw_card : D.outDegree w = 1 + #C + #B := by
      rw [Digraph.outDegree_eq_card_filter]
      have hv_mem : v ∈ Finset.univ.filter (fun z : Fin n ↦ D.Adj w z) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hwv⟩
      have herase := Finset.card_erase_add_one hv_mem
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ.filter (fun z : Fin n ↦ D.Adj w z)).erase v)
        (p := fun z : Fin n ↦ D.Adj v z)
      have hC_eq : Finset.filter (fun z : Fin n ↦ D.Adj v z)
          ((Finset.univ.filter (fun z : Fin n ↦ D.Adj w z)).erase v) = C := by
        ext z
        simp only [C, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
        refine ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨⟨?_, h1⟩, h2⟩⟩
        intro hzv
        subst hzv
        exact hD.isLoopless.not_adj_self z h2
      have hB_eq : Finset.filter (fun z : Fin n ↦ ¬ D.Adj v z)
          ((Finset.univ.filter (fun z : Fin n ↦ D.Adj w z)).erase v) = B := by
        ext z
        simp only [B, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
        tauto
      rw [hC_eq, hB_eq] at hsplit
      omega
    have hA_card : #A = m + 1 := by
      unfold uncoveredCount at hm
      convert hm
    have hB_pos : 0 < #B := by
      have hlt : D.outDegree v < D.outDegree w := by rw [hdeg v, hdeg w]; exact hvw_deg
      omega
    obtain ⟨x, hxA⟩ := Finset.card_pos.mp (by omega : 0 < #A)
    obtain ⟨y, hyB⟩ := Finset.card_pos.mp hB_pos
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hxA
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hyB
    obtain ⟨hvx, hnwx⟩ := hxA
    obtain ⟨hwy, hnvy, hyv_ne⟩ := hyB
    have hxv_ne : x ≠ v := (hD.isLoopless.ne_of_adj hvx).symm
    have hxw_ne : x ≠ w := fun h ↦ hD.isOriented.not_adj_symm hwv (h ▸ hvx)
    have hyw_ne : y ≠ w := (hD.isLoopless.ne_of_adj hwy).symm
    have hxy_ne : x ≠ y := fun h ↦ hnvy (h ▸ hvx)
    have hxw : D.Adj x w := (hD.adj_iff_not_adj hxw_ne).mpr hnwx
    have hyv : D.Adj y v := (hD.adj_iff_not_adj hyv_ne).mpr hnvy
    by_cases hxy : D.Adj x y
    · let D' := reverseTriangle D v x y
      have hD' : D'.IsTournament := reverseTriangle_isTournament hD v x y
      have hdeg' : ∀ u, D'.outDegree u = d u := fun u ↦ by
        rw [reverseTriangle_outDegree hD hvx hxy hyv u, hdeg u]
      have hwv' : D'.Adj w v := by
        rw [reverseTriangle_adj_of_notMem (hD.isLoopless.ne_of_adj hwv) hxw_ne.symm hyw_ne.symm]
        exact hwv
      have hA'_eq : Finset.univ.filter (fun z : Fin n ↦ D'.Adj v z ∧ ¬ D'.Adj w z) = A.erase x := by
        ext z
        simp only [A, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
        rcases eq_or_ne z x with rfl | hzx
        · simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_and]
          intro hvz'
          exfalso
          exact hD'.isOriented.not_adj_symm hvz' (reverseTriangle_adj_ba hD hvx hxy hyv)
        · by_cases hzy : z = y
          · rw [hzy]
            have hwy' : D'.Adj w y := by
              rw [reverseTriangle_adj_of_notMem (hD.isLoopless.ne_of_adj hwv)
                hxw_ne.symm hyw_ne.symm]
              exact hwy
            simp [hxy_ne.symm, hwy', hnvy]
          · rcases eq_or_ne z v with rfl | hzv
            · simp [hD.isLoopless.not_adj_self z, hD'.isLoopless.not_adj_self z]
            · have hvz_iff : D'.Adj v z ↔ D.Adj v z :=
                reverseTriangle_adj_of_right_notMem hzv hzx hzy
              have hwz_iff : D'.Adj w z ↔ D.Adj w z :=
                reverseTriangle_adj_of_right_notMem hzv hzx hzy
              simp [hzx, hvz_iff, hwz_iff]
      have hm' : uncoveredCount D' w v = m := by
        unfold uncoveredCount
        have heq_card : #{z : Fin n | D'.Adj v z ∧ ¬ D'.Adj w z} = #(A.erase x) := by
          convert congrArg Finset.card hA'_eq
        have hxA_mem : x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hvx, hnwx⟩
        rw [heq_card, Finset.card_erase_of_mem hxA_mem, hA_card]
        omega
      exact exists_covers_of_adj_and_lt hvw_deg m D' hD' hdeg' hwv' hm'
    · have hyx : D.Adj y x := (hD.adj_iff_not_adj hxy_ne.symm).mpr hxy
      let D' := reverseTriangle D w y x
      have hD' : D'.IsTournament := reverseTriangle_isTournament hD w y x
      have hdeg' : ∀ u, D'.outDegree u = d u := fun u ↦ by
        rw [reverseTriangle_outDegree hD hwy hyx hxw u, hdeg u]
      have hwv' : D'.Adj w v := by
        rw [reverseTriangle_adj_of_right_notMem (hD.isLoopless.ne_of_adj hwv).symm hyv_ne.symm
          hxv_ne.symm]
        exact hwv
      have hA'_eq : Finset.univ.filter (fun z : Fin n ↦ D'.Adj v z ∧ ¬ D'.Adj w z) = A.erase x := by
        ext z
        simp only [A, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
        rcases eq_or_ne z x with rfl | hzx
        · simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_and, not_not]
          intro _
          exact reverseTriangle_adj_ac hD hwy hyx hxw
        · rcases eq_or_ne z y with rfl | hzy
          · simp only [hzx, ne_eq, not_false_eq_true, true_and]
            have hvz' : ¬ D'.Adj v z := by
              rw [reverseTriangle_adj_of_notMem (hD.isLoopless.ne_of_adj hwv).symm
                hyv_ne.symm hxv_ne.symm]
              exact hnvy
            simp [hvz', hnvy]
          · by_cases hzw : z = w
            · rw [hzw]
              simp [hD.isOriented.not_adj_symm hwv, hD'.isOriented.not_adj_symm hwv']
            · have hvz_iff : D'.Adj v z ↔ D.Adj v z :=
                reverseTriangle_adj_of_right_notMem hzw hzy hzx
              have hwz_iff : D'.Adj w z ↔ D.Adj w z :=
                reverseTriangle_adj_of_right_notMem hzw hzy hzx
              simp [hzx, hvz_iff, hwz_iff]
      have hm' : uncoveredCount D' w v = m := by
        unfold uncoveredCount
        have heq_card : #{z : Fin n | D'.Adj v z ∧ ¬ D'.Adj w z} = #(A.erase x) := by
          convert congrArg Finset.card hA'_eq
        have hxA_mem : x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hvx, hnwx⟩
        rw [heq_card, Finset.card_erase_of_mem hxA_mem, hA_card]
        omega
      exact exists_covers_of_adj_and_lt hvw_deg m D' hD' hdeg' hwv' hm'

/-- **Covering realization lemma (`\label{lem:cover}`)**: if `d : Fin n → ℕ` is a realizable
outdegree vector and `d v < d w`, then there exists a tournament `D` realizing `d` in which `w`
covers `v`. -/
theorem exists_realization_covers_of_lt {n : ℕ} {d : Fin n → ℕ} (hd : IsRealizableOutDegree d)
    {v w : Fin n} (hvw_deg : d v < d w) :
    ∃ D : Digraph (Fin n), D.IsTournament ∧ (∀ u : Fin n, D.outDegree u = d u) ∧ Covers D w v := by
  obtain ⟨D₀, hD₀, hdeg₀, hwv₀⟩ := exists_realization_adj_of_lt hd hvw_deg
  exact exists_covers_of_adj_and_lt hvw_deg _ D₀ hD₀ hdeg₀ hwv₀ rfl

end CoveringAndTriangleReversal

section EquivalenceAndUpperBound

/-- **Universal kings (`\label{cor:universal}`)**: for every realizable outdegree vector
`d : Fin n → ℕ`, a vertex `v` is a king in every realization of `d` if and only if `v` has
maximum outdegree in `d`. -/
theorem forall_realization_isKing_iff_max {n : ℕ} {d : Fin n → ℕ} (hd : IsRealizableOutDegree d)
    (v : Fin n) :
    (∀ D : Digraph (Fin n), D.IsTournament → (∀ u : Fin n, D.outDegree u = d u) → D.IsKing v) ↔
      ∀ w : Fin n, d w ≤ d v := by
  refine ⟨fun hking w ↦ ?_, fun hmax D hD hdeg ↦ ?_⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨D, hD, hdeg, hcov⟩ := exists_realization_covers_of_lt hd hlt
    exact hcov.not_isKing hD (hking D hD hdeg)
  · refine hD.isKing_of_forall_outDegree_le fun w ↦ ?_
    rw [hdeg w, hdeg v]
    exact hmax w

/-- **Algorithmic equivalence (`\label{cor:equivalence}`)**: a deterministic directed cut-query
algorithm solves `KING_n` if and only if it solves `MOD_n`. -/
theorem solvesKing_iff_solvesMod (n : ℕ) (alg : CutQueryTree (Fin n) (Fin n)) :
    SolvesKing n alg ↔ SolvesMod n alg := by
  rw [solvesKing_iff, solvesMod_iff]
  refine ⟨fun hking D hD ↦ ?_, fun hmod D hD ↦ ?_⟩
  · by_contra hnmax
    rw [isMaxOutDegree_iff] at hnmax
    push Not at hnmax
    obtain ⟨w, hw⟩ := hnmax
    have hd : IsRealizableOutDegree (fun u : Fin n ↦ D.outDegree u) :=
      isRealizableOutDegree_iff.mpr ⟨D, hD, fun _ ↦ rfl⟩
    obtain ⟨D', hD', hdeg', hcov⟩ := exists_realization_covers_of_lt hd hw
    have heval : alg.eval (cutCount D) = alg.eval (cutCount D') :=
      cutQueryTree_eval_eq_of_outDegree_eq hD hD' (fun u ↦ (hdeg' u).symm) alg
    have hk' : D'.IsKing (alg.eval (cutCount D')) := hking D' hD'
    rw [← heval] at hk'
    exact hcov.not_isKing hD' hk'
  · exact hD.isKing_of_forall_outDegree_le (isMaxOutDegree_iff.mp (hmod D hD))

/-- **Complexity equality (`\label{cor:equivalence}`)**:
$\mathrm{D}_{\mathrm{dc}}(\mathrm{KING}_n) = \mathrm{D}_{\mathrm{dc}}(\mathrm{MOD}_n)$ for every
`n : ℕ`. -/
theorem ddcKing_eq_ddcMod (n : ℕ) : ddcKing n = ddcMod n := by
  rw [ddcKing_def, ddcMod_def]
  simp_rw [solvesKing_iff_solvesMod]

/-- Auxiliary `(n - 1)`-singleton query tree on `Fin (k + 1)` that queries `{0}, ..., {k - 1}`,
reconstructs `d⁺(k) = (k + 1).choose 2 - ∑ i < k, d⁺(i)`, and returns a maximum-degree vertex. -/
private noncomputable def singletonKingAux (k : ℕ) :
    (m : ℕ) → (Fin (k + 1) → ℕ) → CutQueryTree (Fin (k + 1)) (Fin (k + 1))
  | 0, degs =>
    let fullDegs : Fin (k + 1) → ℕ :=
      Function.update degs (Fin.last k) ((k + 1).choose 2 - ∑ i : Fin k, degs i.castSucc)
    let vMax := (Finset.exists_max_image Finset.univ fullDegs Finset.univ_nonempty).choose
    .output vMax
  | m + 1, degs =>
    if hm : m < k then
      .query {⟨m, Nat.lt_succ_of_lt hm⟩} fun ans ↦
        singletonKingAux k m (Function.update degs ⟨m, Nat.lt_succ_of_lt hm⟩ ans)
    else
      singletonKingAux k 0 degs

/-- Number of queries made by `singletonKingAux k m degs` when `m ≤ k` is `m`. -/
private lemma singletonKingAux_queriesMade (k : ℕ) :
    ∀ (m : ℕ), m ≤ k → ∀ (degs : Fin (k + 1) → ℕ) (oracle : Finset (Fin (k + 1)) → ℕ),
      (singletonKingAux k m degs).queriesMade oracle = m
  | 0, _, _, _ => by simp [singletonKingAux]
  | m + 1, hm, degs, oracle => by
    have hmk : m < k := Nat.lt_of_succ_le hm
    simp only [singletonKingAux]
    split_ifs
    rw [CutQueryTree.queriesMade_query, singletonKingAux_queriesMade k m (Nat.le_of_lt hmk)]

/-- Evaluation of `singletonKingAux k m degs` on `cutCount D` agrees with running from `0` after
recording `D.outDegree` at indices `< m`. -/
private lemma singletonKingAux_eval (k : ℕ) {D : Digraph (Fin (k + 1))} (hD : D.IsTournament) :
    ∀ (m : ℕ), m ≤ k → ∀ (degs : Fin (k + 1) → ℕ),
      (∀ i : Fin (k + 1), m ≤ i.1 → i.1 < k → degs i = D.outDegree i) →
      (singletonKingAux k m degs).eval (cutCount D) =
        (singletonKingAux k 0 (fun i ↦ if i.1 < k then D.outDegree i else 0)).eval (cutCount D)
  | 0, _, degs, hagree => by
    have hfull :
        Function.update degs (Fin.last k) ((k + 1).choose 2 - ∑ i : Fin k, degs i.castSucc) =
          Function.update (fun i : Fin (k + 1) ↦ if i.1 < k then D.outDegree i else 0)
            (Fin.last k)
            ((k + 1).choose 2 -
              ∑ i : Fin k, (fun j : Fin (k + 1) ↦ if j.1 < k then D.outDegree j else 0)
                i.castSucc) := by
      have hcast : ∀ i : Fin k, degs i.castSucc =
          (fun j : Fin (k + 1) ↦ if j.1 < k then D.outDegree j else 0) i.castSucc := by
        intro i
        simp only [Fin.val_castSucc, i.2, ↓reduceIte]
        exact hagree i.castSucc (Nat.zero_le _) i.2
      have hsum_eq : ∑ i : Fin k, degs i.castSucc =
          ∑ i : Fin k, (fun j : Fin (k + 1) ↦ if j.1 < k then D.outDegree j else 0) i.castSucc :=
        Finset.sum_congr rfl fun i _ ↦ hcast i
      ext v
      by_cases hv : v = Fin.last k
      · subst hv
        simp [hsum_eq]
      · have hvk : v.1 < k := by
          have hlt := v.2
          have hne : v.1 ≠ k := fun h ↦ hv (Fin.ext h)
          omega
        simp [hv, hvk, hagree v (Nat.zero_le _) hvk]
    simp only [singletonKingAux, CutQueryTree.eval_output, hfull]
  | m + 1, hm, degs, hagree => by
    have hmk : m < k := Nat.lt_of_succ_le hm
    have hstep : singletonKingAux k (m + 1) degs =
        CutQueryTree.query {⟨m, Nat.lt_succ_of_lt hmk⟩} fun ans ↦
          singletonKingAux k m (Function.update degs ⟨m, Nat.lt_succ_of_lt hmk⟩ ans) := by
      simp [singletonKingAux, hmk]
    rw [hstep, CutQueryTree.eval_query, cutCount_singleton hD.isLoopless]
    refine singletonKingAux_eval k hD m (Nat.le_of_lt hmk) _ fun i him hik ↦ ?_
    by_cases hidx : i = ⟨m, Nat.lt_succ_of_lt hmk⟩
    · subst hidx
      simp
    · rw [Function.update_of_ne hidx]
      refine hagree i ?_ hik
      have hne_val : i.1 ≠ m := fun h ↦ hidx (Fin.ext h)
      omega

/-- Explicit deterministic `(n - 1)`-query algorithm solving `KING_n` for `n = k + 1`. -/
private noncomputable def singletonKingAlg (k : ℕ) : CutQueryTree (Fin (k + 1)) (Fin (k + 1)) :=
  singletonKingAux k k (fun _ ↦ 0)

/-- `singletonKingAlg k` finds a king on every tournament on `Fin (k + 1)`. -/
private lemma singletonKingAlg_solvesKing (k : ℕ) : SolvesKing (k + 1) (singletonKingAlg k) := by
  rw [solvesKing_iff]
  intro D hD
  unfold singletonKingAlg
  rw [singletonKingAux_eval k hD k le_rfl (fun _ ↦ 0) (fun _ h1 h2 ↦ by omega)]
  simp only [singletonKingAux, CutQueryTree.eval_output]
  set fullDegs : Fin (k + 1) → ℕ :=
    Function.update (fun i : Fin (k + 1) ↦ if i.1 < k then D.outDegree i else 0) (Fin.last k)
      ((k + 1).choose 2 -
        ∑ i : Fin k, (fun j : Fin (k + 1) ↦ if j.1 < k then D.outDegree j else 0) i.castSucc)
  have hsum_all : ∑ v : Fin (k + 1), D.outDegree v = (k + 1).choose 2 := by
    have harc := hD.arcCount_eq_choose_two
    rw [Fintype.card_fin] at harc
    rw [← harc]
    classical
    rw [Digraph.arcCount_eq_card_filter, ← card_all_out_arcs_eq_sum D Finset.univ]
    congr 1
    ext p
    simp
  have hsum_split : (∑ i : Fin k, D.outDegree i.castSucc) + D.outDegree (Fin.last k) =
      (k + 1).choose 2 := by
    rw [← hsum_all, Fin.sum_univ_castSucc]
  have hfull_eq : ∀ v : Fin (k + 1), fullDegs v = D.outDegree v := by
    intro v
    by_cases hv : v = Fin.last k
    · subst hv
      simp only [fullDegs, Function.update_self, Fin.val_castSucc, Fin.is_lt, ↓reduceIte]
      omega
    · have hvk : v.1 < k := by
        have hlt := v.2
        have hne : v.1 ≠ k := fun h ↦ hv (Fin.ext h)
        omega
      simp [fullDegs, hv, hvk]
  have hvmax_spec :=
    (Finset.exists_max_image Finset.univ fullDegs Finset.univ_nonempty).choose_spec.2
  refine hD.isKing_of_forall_outDegree_le fun w ↦ ?_
  rw [← hfull_eq w, ← hfull_eq _]
  exact hvmax_spec w (Finset.mem_univ w)

/-- Existence of a deterministic `(n - 1)`-query algorithm for `KING_n` when `n ≥ 1`. -/
theorem exists_solvesKing_queries_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ alg : CutQueryTree (Fin n) (Fin n), SolvesKing n alg ∧ alg.worstCaseQueries ≤ n - 1 := by
  cases n with
  | zero => omega
  | succ k =>
    refine ⟨singletonKingAlg k, singletonKingAlg_solvesKing k, ?_⟩
    refine CutQueryTree.worstCaseQueries_le fun D _ ↦ ?_
    unfold singletonKingAlg
    rw [singletonKingAux_queriesMade k k le_rfl]
    omega

/-- **Upper bound (`\label{prop:upper}`)**: for every `n ≥ 1`,
$\mathrm{D}_{\mathrm{dc}}(\mathrm{KING}_n) \le n - 1$. -/
theorem ddcKing_le_sub_one {n : ℕ} (hn : 1 ≤ n) : ddcKing n ≤ n - 1 := by
  obtain ⟨alg, hsol, hq⟩ := exists_solvesKing_queries_le hn
  exact ddcKing_le_of_solvesKing hsol hq

end EquivalenceAndUpperBound

end Papers.arxiv_2610_40521
