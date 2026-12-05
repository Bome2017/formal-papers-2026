module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minhui Li, Shumin Zhang, Fengming Dong,
   "Vertex Removal and Vertex-Edge Domination", arXiv:2610.26912 (v1),
   https://arxiv.org/abs/2610.26912. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26912.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Vertex-Edge Domination Numbers of Paths and Cycles

Exact vertex-edge domination formulas for paths $P_m$ and cycles $C_n$, and the characterization
of cycles in $\mathcal{CVR}_{ve}$, from Section 3 of Minhui Li, Shumin Zhang, and Fengming Dong,
*Vertex Removal and Vertex-Edge Domination* (`arXiv:2610.26912v1`).

## Main declarations

- **Paths (`lines 1085–1090`)**:
  `vertexEdgeDominationNumber_pathGraph` ($\gamma_{ve}(P_m) = \lceil(m-1)/4\rceil = (m+2)/4$ for
  $m \ge 1$).
- **Cycles (`lines 1091–1098`)**:
  `vertexEdgeDominationNumber_cycleGraph` ($\gamma_{ve}(C_n) = \lceil n/4 \rceil = (n+3)/4$ for
  $n \ge 3$), `cycleGraphDeleteVertexIsoPathGraph`,
  `cycleGraph_veRemoveMinus_eq_univ_iff` ($C_n \in \mathcal{CVR}_{ve} \iff n \equiv 1, 2 \pmod 4$).

## Source correspondence

Corresponds to `VE-domination-LMH-2026-9-15.tex`:
- Section 3 (`lines 1085–1099`): exact formulas for $\gamma_{ve}(P_m)$ ($m \ge 1$) and
  $\gamma_{ve}(C_n)$ ($n \ge 3$), and the congruence characterization
  $C_n \in \mathcal{CVR}_{ve} \iff n \equiv 1, 2 \pmod 4$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_26912

open SimpleGraph

/-! ### 1. Exact Vertex-Edge Domination Number of Paths $P_m$ -/

section Paths

private lemma pathGraph_mem_closedNeighborSet_iff {m : ℕ} (u x : Fin m) :
    x ∈ (pathGraph m).closedNeighborSet u ↔
      x.1 = u.1 ∨ u.1 + 1 = x.1 ∨ x.1 + 1 = u.1 := by
  rw [(pathGraph m).mem_closedNeighborSet, Fin.ext_iff, pathGraph_adj]

/-- Upper bound $\gamma_{ve}(P_{k+5}) \le \gamma_{ve}(P_{k+1}) + 1$ obtained by adjoining vertex
$k + 2$, which vertex-edge dominates the four trailing edges of $P_{k+5}$. -/
private lemma vertexEdgeDominationNumber_pathGraph_add_five_le (k : ℕ) :
    (pathGraph (k + 5)).vertexEdgeDominationNumber ≤
      (pathGraph (k + 1)).vertexEdgeDominationNumber + 1 := by
  classical
  obtain ⟨S, hSdom, hScard⟩ := (pathGraph (k + 1)).exists_isVertexEdgeDominatingSet_card_eq
  let emb : Fin (k + 1) ↪ Fin (k + 5) := ⟨fun i ↦ ⟨i.1, by omega⟩, fun a b h ↦ by
    ext; exact Fin.mk.inj h⟩
  let w : Fin (k + 5) := ⟨k + 2, by omega⟩
  let T : Finset (Fin (k + 5)) := insert w (S.map emb)
  have hTdom : (pathGraph (k + 5)).IsVertexEdgeDominatingSet (T : Set (Fin (k + 5))) := by
    intro x y hadj
    have hxlt := x.isLt
    have hylt := y.isLt
    rw [pathGraph_adj] at hadj
    by_cases hxy : x.1 ≤ k ∧ y.1 ≤ k
    · obtain ⟨s, hsS, hdoms⟩ := hSdom (x := ⟨x.1, by omega⟩) (y := ⟨y.1, by omega⟩)
        (pathGraph_adj.mpr hadj)
      refine ⟨emb s, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_map.mpr ⟨s, Finset.mem_coe.mp hsS, rfl⟩)), ?_⟩
      rw [vertexEdgeDominates_iff, pathGraph_mem_closedNeighborSet_iff,
        pathGraph_mem_closedNeighborSet_iff] at hdoms ⊢
      dsimp only [emb] at hdoms ⊢
      omega
    · refine ⟨w, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
      rw [vertexEdgeDominates_iff, pathGraph_mem_closedNeighborSet_iff,
        pathGraph_mem_closedNeighborSet_iff]
      simp only [w]; omega
  have hle := (pathGraph (k + 5)).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hTdom
  have hTcard : T.card ≤ (S.map emb).card + 1 := (Finset.card_insert_le _ _).trans (by omega)
  rw [Finset.card_map, hScard] at hTcard
  omega

/-- Lower bound $\gamma_{ve}(P_{k+1}) + 1 \le \gamma_{ve}(P_{k+5})$: dominating the final edge
$(k+3, k+4)$ requires at least one vertex in $\{k+2, k+3, k+4\}$, which cannot dominate any edge
of $P_{k+1}$. -/
private lemma vertexEdgeDominationNumber_pathGraph_add_one_le_add_five (k : ℕ) :
    (pathGraph (k + 1)).vertexEdgeDominationNumber + 1 ≤
      (pathGraph (k + 5)).vertexEdgeDominationNumber := by
  classical
  obtain ⟨T, hTdom, hTcard⟩ := (pathGraph (k + 5)).exists_isVertexEdgeDominatingSet_card_eq
  let e1 : Fin (k + 5) := ⟨k + 3, by omega⟩
  let e2 : Fin (k + 5) := ⟨k + 4, by omega⟩
  have hadj_end : (pathGraph (k + 5)).Adj e1 e2 := by
    rw [pathGraph_adj]; left; dsimp [e1, e2]
  obtain ⟨z, hzT, hdomz⟩ := hTdom hadj_end
  have hzlt := z.isLt
  have hz_ge : k + 2 ≤ z.1 := by
    rw [vertexEdgeDominates_iff, pathGraph_mem_closedNeighborSet_iff,
      pathGraph_mem_closedNeighborSet_iff] at hdomz
    simp only [e1, e2] at hdomz
    omega
  let clamp (w : Fin (k + 5)) : Fin (k + 1) := ⟨min w.1 k, by omega⟩
  let S : Finset (Fin (k + 1)) := (T.erase z).image clamp
  have hSdom : (pathGraph (k + 1)).IsVertexEdgeDominatingSet (S : Set (Fin (k + 1))) := by
    intro x y hadj
    have hxlt := x.isLt
    have hylt := y.isLt
    rw [pathGraph_adj] at hadj
    obtain ⟨w, hwT, hdomw⟩ := hTdom (x := ⟨x.1, by omega⟩) (y := ⟨y.1, by omega⟩)
      (pathGraph_adj.mpr hadj)
    rw [vertexEdgeDominates_iff, pathGraph_mem_closedNeighborSet_iff,
      pathGraph_mem_closedNeighborSet_iff] at hdomw
    simp only at hdomw
    have hwz : w ≠ z := by rintro rfl; omega
    refine ⟨clamp w, Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨w, Finset.mem_erase.mpr ⟨hwz, Finset.mem_coe.mp hwT⟩, rfl⟩), ?_⟩
    rw [vertexEdgeDominates_iff, pathGraph_mem_closedNeighborSet_iff,
      pathGraph_mem_closedNeighborSet_iff]
    dsimp only [clamp]
    omega
  have hScard_lt : S.card < T.card :=
    Finset.card_image_le.trans_lt (Finset.card_erase_lt_of_mem hzT)
  have hle := (pathGraph (k + 1)).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hSdom
  omega

/-- **Section 3 (`lines 1085–1090`)**: For every $m \ge 1$, the vertex-edge domination number of
the path $P_m$ is $\gamma_{ve}(P_m) = \lceil(m - 1)/4\rceil = (m + 2) / 4$. -/
theorem vertexEdgeDominationNumber_pathGraph {m : ℕ} (hm : 1 ≤ m) :
    (pathGraph m).vertexEdgeDominationNumber = (m + 2) / 4 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | _ | _ | _ | k
    · omega
    · exact (pathGraph 1).vertexEdgeDominationNumber_eq_zero_iff.mpr (Subsingleton.elim _ _)
    · have hle : (pathGraph 2).vertexEdgeDominationNumber ≤ 1 := by
        have hS : (pathGraph 2).IsVertexEdgeDominatingSet
            (({0} : Finset (Fin 2)) : Set (Fin 2)) := by decide
        exact ((pathGraph 2).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hS).trans
          (by decide)
      have hge : 1 ≤ (pathGraph 2).vertexEdgeDominationNumber := by
        rw [one_le_vertexEdgeDominationNumber_iff]
        intro hbot
        have hadj : (pathGraph 2).Adj 0 1 := by decide
        rw [hbot] at hadj; exact hadj
      exact le_antisymm hle hge
    · have hle : (pathGraph 3).vertexEdgeDominationNumber ≤ 1 := by
        have hS : (pathGraph 3).IsVertexEdgeDominatingSet
            (({1} : Finset (Fin 3)) : Set (Fin 3)) := by decide
        exact ((pathGraph 3).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hS).trans
          (by decide)
      have hge : 1 ≤ (pathGraph 3).vertexEdgeDominationNumber := by
        rw [one_le_vertexEdgeDominationNumber_iff]
        intro hbot
        have hadj : (pathGraph 3).Adj 0 1 := by decide
        rw [hbot] at hadj; exact hadj
      exact le_antisymm hle hge
    · have hle : (pathGraph 4).vertexEdgeDominationNumber ≤ 1 := by
        have hS : (pathGraph 4).IsVertexEdgeDominatingSet
            (({1} : Finset (Fin 4)) : Set (Fin 4)) := by decide
        exact ((pathGraph 4).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hS).trans
          (by decide)
      have hge : 1 ≤ (pathGraph 4).vertexEdgeDominationNumber := by
        rw [one_le_vertexEdgeDominationNumber_iff]
        intro hbot
        have hadj : (pathGraph 4).Adj 0 1 := by decide
        rw [hbot] at hadj; exact hadj
      exact le_antisymm hle hge
    · have hstep1 := vertexEdgeDominationNumber_pathGraph_add_five_le k
      have hstep2 := vertexEdgeDominationNumber_pathGraph_add_one_le_add_five k
      have hrec := ih (k + 1) (by omega) (by omega)
      rw [show k + 1 + 1 + 1 + 1 + 1 = k + 5 by omega]
      omega

end Paths

/-! ### 2. Exact Vertex-Edge Domination Number of Cycles $C_n$ and $\mathcal{CVR}_{ve}$ -/

section Cycles

lemma fin_eq_one_add_iff {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u v : Fin n) :
    u = 1 + v ↔ v.1 + 1 = u.1 ∨ (v.1 = n - 1 ∧ u.1 = 0) := by
  have hult := u.isLt
  have hvlt := v.isLt
  rw [Fin.ext_iff, Fin.val_add, Fin.val_one']
  rw [Nat.mod_eq_of_lt (by omega : 1 < n)]
  by_cases hv : v.1 + 1 < n
  · rw [show 1 + v.1 = v.1 + 1 by omega, Nat.mod_eq_of_lt hv]; omega
  · have hvn : v.1 + 1 = n := by omega
    rw [show 1 + v.1 = n by omega, Nat.mod_self]; omega

/-- Coordinate characterization of adjacency in `cycleGraph n` for $n \ge 3$. -/
lemma cycleGraph_adj_iff_val {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (cycleGraph n).Adj u v ↔
      u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 ∨ (u.1 = 0 ∧ v.1 = n - 1) ∨ (v.1 = 0 ∧ u.1 = n - 1) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [cycleGraph_adj, sub_eq_iff_eq_add, sub_eq_iff_eq_add,
    fin_eq_one_add_iff hn u v, fin_eq_one_add_iff hn v u]
  omega

private lemma cycleGraph_mem_closedNeighborSet_iff {n : ℕ} (hn : 3 ≤ n) (u x : Fin n) :
    x ∈ (cycleGraph n).closedNeighborSet u ↔
      x.1 = u.1 ∨ u.1 + 1 = x.1 ∨ x.1 + 1 = u.1 ∨
      (u.1 = 0 ∧ x.1 = n - 1) ∨ (x.1 = 0 ∧ u.1 = n - 1) := by
  rw [(cycleGraph n).mem_closedNeighborSet, Fin.ext_iff, cycleGraph_adj_iff_val hn]

/-- Rotational automorphism $x \mapsto x + a$ of `cycleGraph n`. -/
def cycleGraphRotateIso (n : ℕ) [NeZero n] (a : Fin n) : cycleGraph n ≃g cycleGraph n where
  toEquiv := Equiv.addRight a
  map_rel_iff' := by
    intro x y
    change (cycleGraph n).Adj (x + a) (y + a) ↔ (cycleGraph n).Adj x y
    simp only [cycleGraph_adj', add_sub_add_right_eq_sub]

/-- Deleting any vertex `v` from `cycleGraph n` yields a graph isomorphic to deleting `0`. -/
def cycleGraphDeleteVertexIsoZero (n : ℕ) [NeZero n] (v : Fin n) :
    (cycleGraph n).deleteVertex v ≃g (cycleGraph n).deleteVertex 0 where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.1 - v, sub_ne_zero.mpr x.2⟩
      invFun := fun y ↦ ⟨y.1 + v, fun h ↦ y.2 ((eq_sub_of_add_eq h).trans (sub_self v))⟩
      left_inv := fun x ↦ Subtype.ext (sub_add_cancel x.1 v)
      right_inv := fun y ↦ Subtype.ext (add_sub_cancel_right y.1 v) }
  map_rel_iff' := by
    intro x y
    simp only [deleteVertex_adj, Equiv.coe_fn_mk, cycleGraph_adj', sub_sub_sub_cancel_right]

/-- **Section 3 (`line 1095`)**: For $n \ge 3$, deleting any vertex $v$ from $C_n$ yields a graph
isomorphic to the path $P_{n-1}$. -/
def cycleGraphDeleteVertexIsoPathGraph {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (cycleGraph n).deleteVertex v ≃g pathGraph (n - 1) := by
  have : NeZero n := ⟨by omega⟩
  refine (cycleGraphDeleteVertexIsoZero n v).trans ?_
  refine
    { toEquiv :=
        { toFun := fun x ↦ ⟨x.1.1 - 1, by
            have hx0 : x.1.1 ≠ 0 := fun h ↦ x.2 (Fin.ext h)
            have hxlt := x.1.isLt
            omega⟩
          invFun := fun i ↦ ⟨⟨i.1 + 1, by omega⟩, fun h ↦ by
            have hval := congrArg Fin.val h; simp only [Fin.val_zero] at hval; omega⟩
          left_inv := fun x ↦ by
            ext; have hx0 : x.1.1 ≠ 0 := fun h ↦ x.2 (Fin.ext h); simp only; omega
          right_inv := fun i ↦ by ext; simp only; omega }
      map_rel_iff' := ?_ }
  intro a b
  simp only [deleteVertex_adj, Equiv.coe_fn_mk, pathGraph_adj, cycleGraph_adj_iff_val hn]
  have ha0 : a.1.1 ≠ 0 := fun h ↦ a.2 (Fin.ext h)
  have hb0 : b.1.1 ≠ 0 := fun h ↦ b.2 (Fin.ext h)
  have halt := a.1.isLt
  have hblt := b.1.isLt
  omega

/-- **Section 3 (`lines 1091–1094`)**: For every $n \ge 3$, the vertex-edge domination number of
the cycle $C_n$ is $\gamma_{ve}(C_n) = \lceil n / 4 \rceil = (n + 3) / 4$. -/
theorem vertexEdgeDominationNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).vertexEdgeDominationNumber = (n + 3) / 4 := by
  classical
  have : NeZero n := ⟨by omega⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hSdom, hScard⟩ := (pathGraph (n - 3)).exists_isVertexEdgeDominatingSet_card_eq
    let emb : Fin (n - 3) ↪ Fin n := ⟨fun i ↦ ⟨i.1 + 2, by omega⟩, fun a b h ↦ by
      ext; have hval := congrArg Fin.val h; simp only at hval; omega⟩
    have hemb (s : Fin (n - 3)) : (emb s).1 = s.1 + 2 := rfl
    let T : Finset (Fin n) := insert 0 (S.map emb)
    have hTdom : (cycleGraph n).IsVertexEdgeDominatingSet (T : Set (Fin n)) := by
      intro x y hadj
      have hxlt := x.isLt
      have hylt := y.isLt
      rw [cycleGraph_adj_iff_val hn] at hadj
      by_cases hmid : (2 ≤ x.1 ∧ x.1 ≤ n - 2) ∧ (2 ≤ y.1 ∧ y.1 ≤ n - 2)
      · obtain ⟨s, hsS, hdoms⟩ := hSdom (x := ⟨x.1 - 2, by omega⟩) (y := ⟨y.1 - 2, by omega⟩)
          (pathGraph_adj.mpr (by simp only; omega))
        have hslt := s.isLt
        have hsval := hemb s
        refine ⟨emb s, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_map.mpr ⟨s, Finset.mem_coe.mp hsS, rfl⟩)), ?_⟩
        rw [vertexEdgeDominates_iff, pathGraph_mem_closedNeighborSet_iff,
          pathGraph_mem_closedNeighborSet_iff] at hdoms
        rw [vertexEdgeDominates_iff, cycleGraph_mem_closedNeighborSet_iff hn,
          cycleGraph_mem_closedNeighborSet_iff hn]
        simp only at hdoms
        omega
      · refine ⟨0, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
        rw [vertexEdgeDominates_iff, cycleGraph_mem_closedNeighborSet_iff hn,
          cycleGraph_mem_closedNeighborSet_iff hn, Fin.val_zero]
        omega
    have hle := (cycleGraph n).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hTdom
    have hTcard : T.card ≤ (S.map emb).card + 1 := (Finset.card_insert_le _ _).trans (by omega)
    rw [Finset.card_map, hScard] at hTcard
    rcases Nat.eq_or_lt_of_le hn with rfl | hn4
    · have h0 : (pathGraph (3 - 3)).vertexEdgeDominationNumber = 0 :=
        (pathGraph 0).vertexEdgeDominationNumber_eq_zero_iff.mpr (Subsingleton.elim _ _)
      omega
    · have hpath := vertexEdgeDominationNumber_pathGraph (m := n - 3) (by omega)
      omega
  · obtain ⟨T, hTdom, hTcard⟩ := (cycleGraph n).exists_isVertexEdgeDominatingSet_card_eq
    have hTne : T.Nonempty := by
      rcases T.eq_empty_or_nonempty with rfl | hne
      · exfalso
        have hadj : (cycleGraph n).Adj 0 1 := by
          rw [cycleGraph_adj_iff_val hn, Fin.val_zero, Fin.val_one']
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        obtain ⟨w, hw, _⟩ := hTdom hadj
        exact Finset.notMem_empty w (Finset.mem_coe.mp hw)
      · exact hne
    obtain ⟨v, hvT⟩ := hTne
    let T' : Finset (Fin n) := T.image (fun x ↦ x - v)
    have h0T' : (0 : Fin n) ∈ T' := Finset.mem_image.mpr ⟨v, hvT, sub_self v⟩
    have hT'card : T'.card = T.card :=
      Finset.card_image_of_injective T (fun a b h ↦ sub_left_injective h)
    have hT'dom : (cycleGraph n).IsVertexEdgeDominatingSet (T' : Set (Fin n)) := by
      intro x y hadj
      have hadj' : (cycleGraph n).Adj (x + v) (y + v) :=
        ((cycleGraphRotateIso n v).map_rel_iff).mpr hadj
      obtain ⟨w, hwT, hdomw⟩ := hTdom hadj'
      refine ⟨w - v, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨w, Finset.mem_coe.mp hwT, rfl⟩), ?_⟩
      rcases hdomw with hx | hy
      · refine Or.inl (((cycleGraph n).mem_closedNeighborSet _ _).mpr ?_)
        rcases ((cycleGraph n).mem_closedNeighborSet _ _).mp hx with h | h
        · left; exact eq_sub_of_add_eq h
        · right
          have h' : (cycleGraph n).Adj ((w - v) + v) (x + v) := by rwa [sub_add_cancel]
          exact ((cycleGraphRotateIso n v).map_rel_iff).mp h'
      · refine Or.inr (((cycleGraph n).mem_closedNeighborSet _ _).mpr ?_)
        rcases ((cycleGraph n).mem_closedNeighborSet _ _).mp hy with h | h
        · left; exact eq_sub_of_add_eq h
        · right
          have h' : (cycleGraph n).Adj ((w - v) + v) (y + v) := by rwa [sub_add_cancel]
          exact ((cycleGraphRotateIso n v).map_rel_iff).mp h'
    rcases Nat.eq_or_lt_of_le hn with rfl | hn4
    · have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨v, hvT⟩
      omega
    · let clamp (w : Fin n) : Fin (n - 3) := ⟨min (w.1 - 2) (n - 4), by omega⟩
      let S : Finset (Fin (n - 3)) := (T'.erase 0).image clamp
      have hSdom : (pathGraph (n - 3)).IsVertexEdgeDominatingSet (S : Set (Fin (n - 3))) := by
        intro x y hadj
        have hxlt := x.isLt
        have hylt := y.isLt
        rw [pathGraph_adj] at hadj
        have hadjC : (cycleGraph n).Adj ⟨x.1 + 2, by omega⟩ ⟨y.1 + 2, by omega⟩ := by
          rw [cycleGraph_adj_iff_val hn]; simp only; omega
        obtain ⟨w, hwT', hdomw⟩ := hT'dom hadjC
        have hwlt := w.isLt
        rw [vertexEdgeDominates_iff, cycleGraph_mem_closedNeighborSet_iff hn,
          cycleGraph_mem_closedNeighborSet_iff hn] at hdomw
        simp only at hdomw
        have hw0 : w ≠ 0 := by rintro rfl; simp only [Fin.val_zero] at hdomw; omega
        refine ⟨clamp w, Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨w, Finset.mem_erase.mpr ⟨hw0, Finset.mem_coe.mp hwT'⟩, rfl⟩), ?_⟩
        rw [vertexEdgeDominates_iff, pathGraph_mem_closedNeighborSet_iff,
          pathGraph_mem_closedNeighborSet_iff]
        dsimp only [clamp]
        omega
      have hScard_lt : S.card < T'.card :=
        Finset.card_image_le.trans_lt (Finset.card_erase_lt_of_mem h0T')
      have hle :=
        (pathGraph (n - 3)).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hSdom
      have hpath := vertexEdgeDominationNumber_pathGraph (m := n - 3) (by omega)
      omega

/-- **Section 3 (`lines 1095–1098`)**: For $n \ge 3$, $C_n \in \mathcal{CVR}_{ve}$ (that is,
$V(C_n) = V^-(C_n)$, or equivalently $\gamma_{ve}(C_n - v) \ne \gamma_{ve}(C_n)$ for every
$v \in V(C_n)$) if and only if $n \equiv 1, 2 \pmod 4$. -/
theorem cycleGraph_veRemoveMinus_eq_univ_iff {n : ℕ} (hn : 3 ≤ n) :
    veRemoveMinus (cycleGraph n) = Set.univ ↔ n % 4 = 1 ∨ n % 4 = 2 := by
  have : NeZero n := ⟨by omega⟩
  have hC := vertexEdgeDominationNumber_cycleGraph hn
  have hdel : ∀ v : Fin n,
      ((cycleGraph n).deleteVertex v).vertexEdgeDominationNumber = (n + 1) / 4 := by
    intro v
    rw [(cycleGraphDeleteVertexIsoPathGraph hn v).vertexEdgeDominationNumber_eq]
    rw [vertexEdgeDominationNumber_pathGraph (m := n - 1) (by omega)]
    congr 1; omega
  rw [Set.eq_univ_iff_forall]
  simp only [mem_veRemoveMinus, hC, hdel]
  constructor
  · intro hall
    have h0 := hall 0
    omega
  · intro hmod v
    omega

end Cycles

end Papers.arxiv_2610_26912
