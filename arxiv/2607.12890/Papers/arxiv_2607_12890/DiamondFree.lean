module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Lozano, Shahla Nasserasr, Thomas
   Wall, "Claw-free cubic graphs and zero forcing", arXiv:2607.12890v1,
   https://arxiv.org/abs/2607.12890v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12890.DiamondFreeTwelve
import PaperLib.Combinatorics.SimpleGraph.Kneser

/-!
# Theorem 2.4: Zero Forcing Bound in Diamond-Free Claw-Free Cubic Graphs

Formalizes Theorem 2.4 (`\label{diamond-freeZleqalpha}`, lines 559–582) of Jorge Lozano,
Shahla Nasserasr, and Thomas Wall, *"Claw-free cubic graphs and zero forcing"*, showing that
every finite connected claw-free cubic diamond-free graph $G$ on $n \ge 12$ vertices satisfies
$$Z(G) \le \alpha(G) = \frac{n}{3}.$$

## Main declarations

- `zeroForcingNumber_le_indepNum_of_isDiamondFree`: Theorem 2.4 ($Z(G) \le \alpha(G)$ for
  finite connected claw-free cubic diamond-free graphs on at least $12$ vertices).
- `zeroForcingNumber_le_card_div_three_of_isDiamondFree`: combined form $Z(G) \le n / 3$
  from Theorem 2.4 and Lemma 2.3.

## Proof outline

By Lemma 2.3 and the unit partition of claw-free cubic graphs, $n = 3T$ where $T$ is even,
so $6 \mid n$. The base case $n = 12$ holds by Remark 2.2 ($Z(G) = \alpha(G) = 4$). For
$n = 3k + 6 \ge 18$, either two triangle units $T_1, T_2$ share two cross-edges whose
remaining external neighbors $d_1, d_2$ are non-adjacent (Config I: contract $T_1 \cup T_2$
and add $\{d_1, d_2\}$), or two triangle units $T_1, T_2$ share a single cross-edge with
non-adjacent remaining external neighbors (Config II: remove $T_1 \cup T_2$ and add
$\{d_1, e_1\}, \{d_2, e_2\}$). Lifting a minimum forcing chain from the reduced graph(s)
gives $Z(G) \le k + 2 = n / 3 = \alpha(G)$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_12890

open SimpleGraph

section PrismZeroForcing

/-- Boolean adjacency predicate for `prismC3K2` with the edge `{u, v}` deleted. -/
def prismDelAdj (u v x y : Fin 3 × Fin 2) : Bool :=
  decide (prismC3K2.Adj x y) && !(decide (x = u ∧ y = v) || decide (x = v ∧ y = u))

private lemma prismDelAdj_eq_true_iff (u v x y : Fin 3 × Fin 2) :
    prismDelAdj u v x y = true ↔ (prismC3K2.deleteEdges {s(u, v)}).Adj x y := by
  simp only [prismDelAdj, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Bool.or_eq_false_iff, decide_eq_false_iff_not, deleteEdges_adj, Set.mem_singleton_iff,
    Sym2.eq_iff]
  tauto

/-- One synchronous zero forcing round on `Fin 3 × Fin 2` for `prismC3K2` minus `{u, v}`. -/
def prismDelStep (u v : Fin 3 × Fin 2) (S : Finset (Fin 3 × Fin 2)) :
    Finset (Fin 3 × Fin 2) :=
  let verts := List.product (List.finRange 3) (List.finRange 2)
  S ∪ Finset.univ.filter fun w ↦
    w ∉ S ∧ verts.any fun x ↦
      decide (x ∈ S) && prismDelAdj u v x w &&
        decide ((verts.countP fun y ↦ prismDelAdj u v x y && decide (y ∉ S)) = 1)

private lemma prismDelStep_subset_zeroForcingStep (u v : Fin 3 × Fin 2)
    (S : Finset (Fin 3 × Fin 2)) :
    (prismDelStep u v S : Set (Fin 3 × Fin 2)) ⊆
      (prismC3K2.deleteEdges {s(u, v)}).zeroForcingStep (S : Set (Fin 3 × Fin 2)) := by
  intro w hw
  simp only [Finset.mem_coe, prismDelStep, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    prismDelAdj_eq_true_iff] at hw
  rcases hw with hwS | ⟨hwS, x, _, ⟨hxS, hxw⟩, hcnt⟩
  · exact Or.inl hwS
  · right
    refine ⟨x, hxS, hwS, hxw, fun y hxy hyS ↦ ?_⟩
    let L := List.product (List.finRange 3) (List.finRange 2)
    have hL_nodup : L.Nodup :=
      List.Nodup.product (List.nodup_finRange 3) (List.nodup_finRange 2)
    have hmem : ∀ z : Fin 3 × Fin 2, z ∈ L := fun z ↦
      List.mem_product.mpr ⟨List.mem_finRange z.1, List.mem_finRange z.2⟩
    have hpw : (prismDelAdj u v x w && decide (w ∉ S)) = true := by
      rw [Bool.and_eq_true, prismDelAdj_eq_true_iff, decide_eq_true_eq]
      exact ⟨hxw, hwS⟩
    have hpy : (prismDelAdj u v x y && decide (y ∉ S)) = true := by
      rw [Bool.and_eq_true, prismDelAdj_eq_true_iff, decide_eq_true_eq]
      exact ⟨hxy, hyS⟩
    by_contra hne
    have hsub : ({w, y} : Finset (Fin 3 × Fin 2)) ⊆
        L.toFinset.filter (fun z ↦ (prismDelAdj u v x z && decide (z ∉ S)) = true) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [Finset.mem_filter, List.mem_toFinset]
      rcases hz with hzw | hzy
      · rw [hzw]; exact ⟨hmem w, hpw⟩
      · rw [hzy]; exact ⟨hmem y, hpy⟩
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm hne)] at hcard_le
    have hfilter_le :
        (L.toFinset.filter (fun z ↦ (prismDelAdj u v x z && decide (z ∉ S)) = true)).card ≤
          L.countP (fun z ↦ prismDelAdj u v x z && decide (z ∉ S)) :=
      calc (L.toFinset.filter (fun z ↦ (prismDelAdj u v x z && decide (z ∉ S)) = true)).card
          ≤ (L.filter (fun z ↦ prismDelAdj u v x z && decide (z ∉ S))).toFinset.card :=
            Finset.card_le_card fun z hz ↦ by
              simp only [Finset.mem_filter, List.mem_toFinset] at hz
              exact List.mem_toFinset.mpr (List.mem_filter.mpr hz)
        _ ≤ (L.filter (fun z ↦ prismDelAdj u v x z && decide (z ∉ S))).length :=
            List.toFinset_card_le _
        _ = L.countP (fun z ↦ prismDelAdj u v x z && decide (z ∉ S)) :=
            List.countP_eq_length_filter.symm
    have h1 : L.countP (fun z ↦ prismDelAdj u v x z && decide (z ∉ S)) = 1 := hcnt
    exact absurd (hcard_le.trans hfilter_le) (by omega)

private lemma prismDelStep_iterate_subset (u v : Fin 3 × Fin 2)
    (S : Finset (Fin 3 × Fin 2)) (n : ℕ) :
    ((prismDelStep u v)^[n] S : Set (Fin 3 × Fin 2)) ⊆
      ((prismC3K2.deleteEdges {s(u, v)}).zeroForcingStep)^[n] (S : Set (Fin 3 × Fin 2)) := by
  induction n with
  | zero => exact Set.Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (prismDelStep_subset_zeroForcingStep u v _).trans
      ((prismC3K2.deleteEdges {s(u, v)}).zeroForcingStep_mono ih)

/-- Search over 3-vertex subsets of `Fin 3 × Fin 2` for a zero forcing set of
`prismC3K2.deleteEdges {s(u, v)}`. -/
def hasThreeZFSPrismDel (u v : Fin 3 × Fin 2) : Bool :=
  let verts := List.product (List.finRange 3) (List.finRange 2)
  verts.any fun a ↦ verts.any fun b ↦ verts.any fun c ↦
    let S : Finset (Fin 3 × Fin 2) := {a, b, c}
    decide (S.card ≤ 3 ∧ ((prismDelStep u v)^[3] S).card = 6)

private lemma hasThreeZFSPrismDel_all :
    ∀ u ∈ List.product (List.finRange 3) (List.finRange 2),
      ∀ v ∈ List.product (List.finRange 3) (List.finRange 2),
        hasThreeZFSPrismDel u v = true := by
  decide

lemma zeroForcingNumber_prismC3K2_deleteEdges_le_three (u v : Fin 3 × Fin 2) :
    (prismC3K2.deleteEdges {s(u, v)}).zeroForcingNumber ≤ 3 := by
  have hall := hasThreeZFSPrismDel_all u
    (List.mem_product.mpr ⟨List.mem_finRange u.1, List.mem_finRange u.2⟩) v
    (List.mem_product.mpr ⟨List.mem_finRange v.1, List.mem_finRange v.2⟩)
  simp only [hasThreeZFSPrismDel, List.any_eq_true, decide_eq_true_eq] at hall
  obtain ⟨a, _, b, _, c, _, hcard, hcl6⟩ := hall
  set S : Finset (Fin 3 × Fin 2) := {a, b, c}
  have huniv : (prismDelStep u v)^[3] S = Finset.univ :=
    Finset.eq_univ_of_card ((prismDelStep u v)^[3] S) (by simpa [Fintype.card_prod] using hcl6)
  have hzf : (prismC3K2.deleteEdges {s(u, v)}).IsZeroForcingSet (S : Set (Fin 3 × Fin 2)) := by
    rw [isZeroForcingSet_iff]
    refine Set.eq_univ_of_univ_subset ?_
    have hsub := prismDelStep_iterate_subset u v S 3
    rw [huniv, Finset.coe_univ] at hsub
    exact hsub.trans (Set.subset_iUnion
      (fun n ↦ ((prismC3K2.deleteEdges {s(u, v)}).zeroForcingStep)^[n] (S : Set _)) 3)
  calc (prismC3K2.deleteEdges {s(u, v)}).zeroForcingNumber
      ≤ (S : Set (Fin 3 × Fin 2)).ncard :=
        (prismC3K2.deleteEdges {s(u, v)}).zeroForcingNumber_le_of_isZeroForcingSet hzf
    _ = S.card := Set.ncard_coe_finset S
    _ ≤ 3 := hcard

end PrismZeroForcing

section TriangleNeighborhood

variable {V : Type*} [Fintype V]

/-- Every vertex in a connected claw-free cubic diamond-free graph `G ≇ K₄` belongs to a
unique triangle unit and has a unique neighbor outside that triangle unit. -/
lemma exists_unique_tri_and_extNbr {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hdiam : IsDiamondFree G) (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) :
    (∀ x : V, ∃! t ∈ triangleUnits G, x ∈ t) ∧
    (∀ t ∈ triangleUnits G, ∀ x ∈ t, ∃! y : V, G.Adj x y ∧ y ∉ t) := by
  classical
  refine ⟨fun x ↦ ?_, fun t ht x hx ↦ ?_⟩
  · obtain ⟨u, ⟨hxu, hu⟩, huniq⟩ := exists_unique_unit_mem hconn hclaw hcubic hnk4 x
    have hu_tri : IsTriangleUnit G u :=
      hu.resolve_right fun hd ↦ not_isDiamondUnit_of_isDiamondFree hdiam u hd
    exact ⟨u, ⟨(mem_triangleUnits_iff G u).mpr hu_tri, hxu⟩,
      fun u' ⟨hu', hxu'⟩ ↦ huniq u' ⟨hxu', Or.inl ((mem_triangleUnits_iff G u').mp hu')⟩⟩
  · have htri : IsTriangleUnit G t := (mem_triangleUnits_iff G t).mp ht
    have hter : (t.erase x).card = 2 := by
      rw [Finset.card_erase_of_mem hx, htri.card_eq]
    obtain ⟨y, z, hyz, hter_eq⟩ := Finset.card_eq_two.mp hter
    have hy_mem : y ∈ t ∧ y ≠ x := by
      have hm : y ∈ t.erase x := by rw [hter_eq]; simp
      exact ⟨(Finset.mem_erase.mp hm).2, (Finset.mem_erase.mp hm).1⟩
    have hz_mem : z ∈ t ∧ z ≠ x := by
      have hm : z ∈ t.erase x := by rw [hter_eq]; simp
      exact ⟨(Finset.mem_erase.mp hm).2, (Finset.mem_erase.mp hm).1⟩
    have ht_eq : t = {x, y, z} := by
      rw [← Finset.insert_erase hx, hter_eq]
    have hsub : {y, z} ⊆ G.neighborFinset x := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset]
      rcases hw with rfl | rfl
      · exact htri.1.isClique hx hy_mem.1 hy_mem.2.symm
      · exact htri.1.isClique hx hz_mem.1 hz_mem.2.symm
    have hcard_sdiff : (G.neighborFinset x \ {y, z}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, card_neighborFinset_eq_degree, hcubic x,
        Finset.card_pair hyz]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
    have hw_in : w ∈ G.neighborFinset x \ {y, z} := by rw [hw_eq]; simp
    rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hw_in
    refine ⟨w, ⟨hw_in.1, ?_⟩, fun w' ⟨hxw', hw't⟩ ↦ ?_⟩
    · rw [ht_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      push Not
      exact ⟨(G.ne_of_adj hw_in.1).symm, hw_in.2.1, hw_in.2.2⟩
    · have hw'_in : w' ∈ G.neighborFinset x \ {y, z} := by
        rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        refine ⟨hxw', fun h ↦ hw't ?_, fun h ↦ hw't ?_⟩
        · rw [h]; exact hy_mem.1
        · rw [h]; exact hz_mem.1
      rw [hw_eq, Finset.mem_singleton] at hw'_in
      exact hw'_in

/-- A finite `3`-regular graph in which every vertex `x` has neighbors `y, z, w` with
`H.Adj y z`, `¬ H.Adj w y`, and `¬ H.Adj w z` is both claw-free and diamond-free. -/
lemma isClawFree_and_isDiamondFree_of_cubic_triangle_matching
    {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hcubic : H.IsRegularOfDegree 3)
    (htri : ∀ x : W, ∃ y z w : W,
      H.Adj x y ∧ H.Adj x z ∧ H.Adj x w ∧ H.Adj y z ∧ ¬ H.Adj w y ∧ ¬ H.Adj w z) :
    H.IsClawFree ∧ IsDiamondFree H := by
  classical
  have hN_eq : ∀ x a b c : W, H.Adj x a → H.Adj x b → H.Adj x c →
      a ≠ b → a ≠ c → b ≠ c → H.neighborFinset x = {a, b, c} := by
    intro x a b c ha hb hc hab hac hbc
    symm
    refine Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [mem_neighborFinset]; rcases hu with rfl | rfl | rfl <;> assumption
    · rw [card_neighborFinset_eq_degree, hcubic x, Finset.card_insert_of_notMem,
        Finset.card_pair hbc]
      simp [hab, hac]
  refine ⟨?_, ⟨fun emb ↦ ?_⟩⟩
  · intro x s hs_sub hs_ind
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs_ind.2
    have hxa : H.Adj x a := hs_sub (by simp)
    have hxb : H.Adj x b := hs_sub (by simp)
    have hxc : H.Adj x c := hs_sub (by simp)
    obtain ⟨y, z, w, hxy, hxz, hxw, hyz, hnwy, hnwz⟩ := htri x
    have hyz_ne : y ≠ z := H.ne_of_adj hyz
    have hyw_ne : y ≠ w := fun h ↦ hnwz (h ▸ hyz)
    have hzw_ne : z ≠ w := fun h ↦ hnwy (h ▸ hyz.symm)
    have hN1 := hN_eq x a b c hxa hxb hxc hab hac hbc
    have hN2 := hN_eq x y z w hxy hxz hxw hyz_ne hyw_ne hzw_ne
    have hy_in : y ∈ ({a, b, c} : Finset W) := by rw [← hN1, hN2]; simp
    have hz_in : z ∈ ({a, b, c} : Finset W) := by rw [← hN1, hN2]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in hz_in
    have hcl := hs_ind.1
    rcases hy_in with rfl | rfl | rfl <;> rcases hz_in with rfl | rfl | rfl
    · exact absurd rfl hyz_ne
    · exact hcl (by simp) (by simp) hab hyz
    · exact hcl (by simp) (by simp) hac hyz
    · exact hcl (by simp) (by simp) hab.symm hyz
    · exact absurd rfl hyz_ne
    · exact hcl (by simp) (by simp) hbc hyz
    · exact hcl (by simp) (by simp) hac.symm hyz
    · exact hcl (by simp) (by simp) hbc.symm hyz
    · exact absurd rfl hyz_ne
  · let p := emb 1
    let q := emb 2
    let r := emb 0
    let t := emb 3
    have hqr : q ≠ r := emb.injective.ne (by decide : (2 : Fin 4) ≠ 0)
    have hqt : q ≠ t := emb.injective.ne (by decide : (2 : Fin 4) ≠ 3)
    have hrt : r ≠ t := emb.injective.ne (by decide : (0 : Fin 4) ≠ 3)
    have hadj_pq : H.Adj p q := emb.map_adj_iff.mpr (by decide : SimpleGraph.diamondGraph.Adj 1 2)
    have hadj_pr : H.Adj p r := emb.map_adj_iff.mpr (by decide : SimpleGraph.diamondGraph.Adj 1 0)
    have hadj_pt : H.Adj p t := emb.map_adj_iff.mpr (by decide : SimpleGraph.diamondGraph.Adj 1 3)
    have hadj_qr : H.Adj q r := emb.map_adj_iff.mpr (by decide : SimpleGraph.diamondGraph.Adj 2 0)
    have hadj_qt : H.Adj q t := emb.map_adj_iff.mpr (by decide : SimpleGraph.diamondGraph.Adj 2 3)
    have hnadj_rt : ¬ H.Adj r t :=
      mt emb.map_adj_iff.mp (by decide : ¬ SimpleGraph.diamondGraph.Adj 0 3)
    obtain ⟨y, z, w, hpy, hpz, hpw, hyz, hnwy, hnwz⟩ := htri p
    have hyz_ne : y ≠ z := H.ne_of_adj hyz
    have hyw_ne : y ≠ w := fun h ↦ hnwz (h ▸ hyz)
    have hzw_ne : z ≠ w := fun h ↦ hnwy (h ▸ hyz.symm)
    have hN1 := hN_eq p q r t hadj_pq hadj_pr hadj_pt hqr hqt hrt
    have hN2 := hN_eq p y z w hpy hpz hpw hyz_ne hyw_ne hzw_ne
    have hw_in : w ∈ ({q, r, t} : Finset W) := by rw [← hN1, hN2]; simp
    have hy_in : y ∈ ({q, r, t} : Finset W) := by rw [← hN1, hN2]; simp
    have hz_in : z ∈ ({q, r, t} : Finset W) := by rw [← hN1, hN2]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in hy_in hz_in
    rcases hw_in with rfl | rfl | rfl <;>
      rcases hy_in with rfl | rfl | rfl <;>
      rcases hz_in with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hyz_ne
      | exact absurd rfl hyw_ne
      | exact absurd rfl hzw_ne
      | exact hnwy hadj_qr.symm
      | exact hnwy hadj_qt.symm
      | exact hnwz hadj_qr.symm
      | exact hnwz hadj_qt.symm
      | exact hnadj_rt hyz
      | exact hnadj_rt hyz.symm

end TriangleNeighborhood

section StructuralDichotomy

variable {V : Type*}

/-- Bundled triangle-unit partition and external-neighbor involution for a connected claw-free
cubic diamond-free graph `G ≇ K₄`. -/
structure TriUnitEnv (G : SimpleGraph V) where
  /-- The unique triangle unit containing a vertex. -/
  triOf : V → Finset V
  /-- The unique neighbor of a vertex lying outside its triangle unit. -/
  extNbr : V → V
  triOf_mem : ∀ x, x ∈ triOf x
  triOf_unit : ∀ x, IsTriangleUnit G (triOf x)
  triOf_eq_of_mem : ∀ {x y}, y ∈ triOf x → triOf y = triOf x
  extNbr_adj : ∀ x, G.Adj x (extNbr x)
  extNbr_notMem : ∀ x, extNbr x ∉ triOf x
  extNbr_uniq : ∀ {x y}, G.Adj x y → y ∉ triOf x → y = extNbr x
  extNbr_invol : ∀ x, extNbr (extNbr x) = x

/-- Construct the bundled triangle-unit environment `TriUnitEnv G` for a finite connected
claw-free cubic diamond-free graph `G ≇ K₄`. -/
noncomputable def mkTriUnitEnv [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hdiam : IsDiamondFree G) (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) :
    TriUnitEnv G := by
  classical
  have h := exists_unique_tri_and_extNbr hconn hclaw hcubic hdiam hnk4
  let triOf : V → Finset V := fun x ↦ Classical.choose (h.1 x)
  have htri_spec : ∀ x, triOf x ∈ triangleUnits G ∧ x ∈ triOf x :=
    fun x ↦ (Classical.choose_spec (h.1 x)).1
  have htri_uniq : ∀ {x t}, t ∈ triangleUnits G → x ∈ t → t = triOf x :=
    fun {x t} ht hxt ↦ (Classical.choose_spec (h.1 x)).2 t ⟨ht, hxt⟩
  let extNbr : V → V := fun x ↦
    Classical.choose (h.2 (triOf x) (htri_spec x).1 x (htri_spec x).2)
  have hext_spec : ∀ x, G.Adj x (extNbr x) ∧ extNbr x ∉ triOf x :=
    fun x ↦ (Classical.choose_spec (h.2 (triOf x) (htri_spec x).1 x (htri_spec x).2)).1
  have hext_uniq : ∀ {x y}, G.Adj x y → y ∉ triOf x → y = extNbr x :=
    fun {x y} hadj hnot ↦
      (Classical.choose_spec (h.2 (triOf x) (htri_spec x).1 x (htri_spec x).2)).2 y ⟨hadj, hnot⟩
  refine
    { triOf := triOf
      extNbr := extNbr
      triOf_mem := fun x ↦ (htri_spec x).2
      triOf_unit := fun x ↦ (mem_triangleUnits_iff G (triOf x)).mp (htri_spec x).1
      triOf_eq_of_mem := fun {x y} hy ↦ (htri_uniq (htri_spec x).1 hy).symm
      extNbr_adj := fun x ↦ (hext_spec x).1
      extNbr_notMem := fun x ↦ (hext_spec x).2
      extNbr_uniq := @hext_uniq
      extNbr_invol := fun x ↦ by
        have hx_not : x ∉ triOf (extNbr x) := fun hx ↦
          (hext_spec x).2 ((htri_uniq (htri_spec (extNbr x)).1 hx) ▸ (htri_spec (extNbr x)).2)
        exact (hext_uniq (hext_spec x).1.symm hx_not).symm }

lemma TriUnitEnv.not_adj_extNbr_of_mem {G : SimpleGraph V} (E : TriUnitEnv G)
    {x y : V} (hy : y ∈ E.triOf x) (hne : y ≠ x) : ¬ G.Adj (E.extNbr x) y := by
  intro hadj
  have hnot : E.extNbr x ∉ E.triOf y := by
    rw [E.triOf_eq_of_mem hy]; exact E.extNbr_notMem x
  have heq := E.extNbr_uniq hadj.symm hnot
  exact hne (by rw [← E.extNbr_invol x, ← E.extNbr_invol y, heq])

lemma TriUnitEnv.adj_iff {G : SimpleGraph V} (E : TriUnitEnv G) (x y : V) :
    G.Adj x y ↔ (y ∈ E.triOf x ∧ y ≠ x) ∨ y = E.extNbr x := by
  refine ⟨fun hadj ↦ ?_, fun h ↦ ?_⟩
  · by_cases hy : y ∈ E.triOf x
    · exact Or.inl ⟨hy, (G.ne_of_adj hadj).symm⟩
    · exact Or.inr (E.extNbr_uniq hadj hy)
  · rcases h with ⟨hy, hne⟩ | rfl
    · exact (E.triOf_unit x).1.isClique (E.triOf_mem x) hy hne.symm
    · exact E.extNbr_adj x

lemma TriUnitEnv.disjoint_of_ne {G : SimpleGraph V} (E : TriUnitEnv G)
    {x y : V} (hne : E.triOf x ≠ E.triOf y) : Disjoint (E.triOf x) (E.triOf y) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  exact hne ((E.triOf_eq_of_mem hzx).symm.trans (E.triOf_eq_of_mem hzy))

lemma TriUnitEnv.exists_pair_of_mem {G : SimpleGraph V} [DecidableEq V]
    (E : TriUnitEnv G) (x : V) :
    ∃ y z : V, y ≠ z ∧ y ≠ x ∧ z ≠ x ∧ E.triOf x = {x, y, z} := by
  have hcard : ((E.triOf x).erase x).card = 2 := by
    rw [Finset.card_erase_of_mem (E.triOf_mem x), (E.triOf_unit x).1.2]
  obtain ⟨y, z, hyz, heq⟩ := Finset.card_eq_two.mp hcard
  have hy : y ∈ (E.triOf x).erase x := by rw [heq]; simp
  have hz : z ∈ (E.triOf x).erase x := by rw [heq]; simp
  refine ⟨y, z, hyz, (Finset.mem_erase.mp hy).1, (Finset.mem_erase.mp hz).1, ?_⟩
  rw [← Finset.insert_erase (E.triOf_mem x), heq]

/-- Reduction Config I: two distinct triangle units `{a₁, b₁, c₁}` and `{a₂, b₂, c₂}` share
two cross-edges `a₁a₂` and `b₁b₂` while `extNbr c₁` and `extNbr c₂` are non-adjacent. -/
def HasConfigI {G : SimpleGraph V} [DecidableEq V] (E : TriUnitEnv G) : Prop :=
  ∃ a₁ b₁ c₁ a₂ b₂ c₂ : V,
    E.triOf a₁ = {a₁, b₁, c₁} ∧ E.triOf a₂ = {a₂, b₂, c₂} ∧ E.triOf a₁ ≠ E.triOf a₂ ∧
    a₁ ≠ b₁ ∧ a₁ ≠ c₁ ∧ b₁ ≠ c₁ ∧ a₂ ≠ b₂ ∧ a₂ ≠ c₂ ∧ b₂ ≠ c₂ ∧
    E.extNbr a₁ = a₂ ∧ E.extNbr b₁ = b₂ ∧ ¬ G.Adj (E.extNbr c₁) (E.extNbr c₂)

/-- Reduction Config II: two distinct triangle units `{a₁, b₁, c₁}` and `{a₂, b₂, c₂}` share
a single cross-edge `a₁a₂` while the remaining external neighbors satisfy
`¬ G.Adj (extNbr b₁) (extNbr c₁)` and `¬ G.Adj (extNbr b₂) (extNbr c₂)`. -/
def HasConfigII {G : SimpleGraph V} [DecidableEq V] (E : TriUnitEnv G) : Prop :=
  ∃ a₁ b₁ c₁ a₂ b₂ c₂ : V,
    E.triOf a₁ = {a₁, b₁, c₁} ∧ E.triOf a₂ = {a₂, b₂, c₂} ∧ E.triOf a₁ ≠ E.triOf a₂ ∧
    a₁ ≠ b₁ ∧ a₁ ≠ c₁ ∧ b₁ ≠ c₁ ∧ a₂ ≠ b₂ ∧ a₂ ≠ c₂ ∧ b₂ ≠ c₂ ∧
    E.extNbr a₁ = a₂ ∧
    E.extNbr b₁ ∉ E.triOf a₂ ∧ E.extNbr c₁ ∉ E.triOf a₂ ∧
    E.extNbr b₂ ∉ E.triOf a₁ ∧ E.extNbr c₂ ∉ E.triOf a₁ ∧
    ¬ G.Adj (E.extNbr b₁) (E.extNbr c₁) ∧ ¬ G.Adj (E.extNbr b₂) (E.extNbr c₂)

private lemma eq_univ_of_closed [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {S : Finset V} {v₀ : V} (hv₀ : v₀ ∈ S)
    (hclosed : ∀ u ∈ S, ∀ w : V, G.Adj u w → w ∈ S) : S = Finset.univ := by
  ext w
  simp only [Finset.mem_univ, iff_true]
  obtain ⟨p⟩ := hconn v₀ w
  revert hv₀
  induction p with
  | nil => exact id
  | @cons a b c hab _ ih => intro ha; exact ih (hclosed a ha b hab)

private lemma TriUnitEnv.extNbr_eq_iff {G : SimpleGraph V} (E : TriUnitEnv G) (x y : V) :
    E.extNbr x = y ↔ E.extNbr y = x :=
  ⟨fun h ↦ by rw [← h, E.extNbr_invol], fun h ↦ by rw [← h, E.extNbr_invol]⟩

private lemma TriUnitEnv.extNbr_injective {G : SimpleGraph V} (E : TriUnitEnv G)
    {x y : V} (h : E.extNbr x = E.extNbr y) : x = y := by
  rw [← E.extNbr_invol x, ← E.extNbr_invol y, h]

private lemma TriUnitEnv.not_mem_of_tri_ne {G : SimpleGraph V} (E : TriUnitEnv G)
    {x y : V} (hne : E.triOf x ≠ E.triOf y) : x ∉ E.triOf y :=
  fun hx ↦ hne (E.triOf_eq_of_mem hx)

private lemma TriUnitEnv.exists_third_of_two {G : SimpleGraph V} [DecidableEq V]
    (E : TriUnitEnv G) {x y : V} (hy : y ∈ E.triOf x) (hne : x ≠ y) :
    ∃ z : V, x ≠ z ∧ y ≠ z ∧ E.triOf x = {x, y, z} := by
  obtain ⟨u, v, huv, hux, hvx, hT⟩ := E.exists_pair_of_mem x
  have hy' : y ∈ ({u, v} : Finset V) := by
    have hm : y ∈ E.triOf x := hy
    rw [hT, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | h1 | h2
    · exact absurd rfl hne
    · simp [h1]
    · simp [h2]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
  rcases hy' with rfl | rfl
  · exact ⟨v, hvx.symm, huv, hT⟩
  · refine ⟨u, hux.symm, huv.symm, ?_⟩
    rw [hT]; ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Every finite connected claw-free cubic diamond-free graph on `n ≥ 18` vertices admits
either Reduction Config I or Reduction Config II. -/
lemma exists_configI_or_configII [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 18 ≤ Fintype.card V) (E : TriUnitEnv G) :
    HasConfigI E ∨ HasConfigII E := by
  have htwo_chain : ∀ {a₁ b₁ c₁ a₂ b₂ c₂ : V},
      E.triOf a₁ = {a₁, b₁, c₁} → E.triOf a₂ = {a₂, b₂, c₂} → E.triOf a₁ ≠ E.triOf a₂ →
      a₁ ≠ b₁ → a₁ ≠ c₁ → b₁ ≠ c₁ → a₂ ≠ b₂ → a₂ ≠ c₂ → b₂ ≠ c₂ →
      E.extNbr a₁ = a₂ → E.extNbr b₁ = b₂ → HasConfigI E ∨ HasConfigII E := by
    intro a₁ b₁ c₁ a₂ b₂ c₂ hT₁ hT₂ hne12 hab1 hac1 hbc1 hab2 hac2 hbc2 ha12 hb12
    let d₁ := E.extNbr c₁
    let d₂ := E.extNbr c₂
    have ha21 : E.extNbr a₂ = a₁ := (E.extNbr_eq_iff a₁ a₂).mp ha12
    have hb21 : E.extNbr b₂ = b₁ := (E.extNbr_eq_iff b₁ b₂).mp hb12
    have hd1_not1 : d₁ ∉ E.triOf a₁ := by
      rw [← E.triOf_eq_of_mem (by rw [hT₁]; simp : c₁ ∈ E.triOf a₁)]
      exact E.extNbr_notMem c₁
    have hd2_not2 : d₂ ∉ E.triOf a₂ := by
      rw [← E.triOf_eq_of_mem (by rw [hT₂]; simp : c₂ ∈ E.triOf a₂)]
      exact E.extNbr_notMem c₂
    have hd1_not2 : d₁ ∉ E.triOf a₂ := by
      intro hd12
      rw [hT₂, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hd12
      rcases hd12 with h1 | h2 | h3
      · have h := (E.extNbr_eq_iff c₁ a₂).mp h1
        rw [ha21] at h; exact hac1 h
      · have h := (E.extNbr_eq_iff c₁ b₂).mp h2
        rw [hb21] at h; exact hbc1 h
      · have hd2c : d₂ = c₁ := (E.extNbr_eq_iff c₁ c₂).mp h3
        let S6 : Finset V := {a₁, b₁, c₁, a₂, b₂, c₂}
        have hclosed : ∀ u ∈ S6, ∀ w, G.Adj u w → w ∈ S6 := by
          intro u hu w huw
          rw [E.adj_iff] at huw
          simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
          rcases hu with hu | hu | hu | hu | hu | hu
          · rw [hu] at huw
            rcases huw with ⟨hw, _⟩ | rfl
            · rw [hT₁] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; tauto
            · rw [ha12]; tauto
          · rw [hu] at huw
            rcases huw with ⟨hw, _⟩ | rfl
            · rw [E.triOf_eq_of_mem (by rw [hT₁]; simp : b₁ ∈ E.triOf a₁), hT₁] at hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw; tauto
            · rw [hb12]; tauto
          · rw [hu] at huw
            rcases huw with ⟨hw, _⟩ | rfl
            · rw [E.triOf_eq_of_mem (by rw [hT₁]; simp : c₁ ∈ E.triOf a₁), hT₁] at hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw; tauto
            · have : E.extNbr c₁ = c₂ := h3; rw [this]; tauto
          · rw [hu] at huw
            rcases huw with ⟨hw, _⟩ | rfl
            · rw [hT₂] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; tauto
            · rw [ha21]; tauto
          · rw [hu] at huw
            rcases huw with ⟨hw, _⟩ | rfl
            · rw [E.triOf_eq_of_mem (by rw [hT₂]; simp : b₂ ∈ E.triOf a₂), hT₂] at hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw; tauto
            · rw [hb21]; tauto
          · rw [hu] at huw
            rcases huw with ⟨hw, _⟩ | rfl
            · rw [E.triOf_eq_of_mem (by rw [hT₂]; simp : c₂ ∈ E.triOf a₂), hT₂] at hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw; tauto
            · have : E.extNbr c₂ = c₁ := hd2c; rw [this]; tauto
        have huniv := eq_univ_of_closed hconn (by simp [S6] : a₁ ∈ S6) hclosed
        have hle6 : Fintype.card V ≤ 6 := by
          rw [← Finset.card_univ, ← huniv]
          exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
              ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
                ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
                  ((Finset.card_insert_le _ _).trans (by simp)))))))))
        omega
    have hd2_not1 : d₂ ∉ E.triOf a₁ := by
      intro hd21
      rw [hT₁, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hd21
      rcases hd21 with h1 | h2 | h3
      · have h := (E.extNbr_eq_iff c₂ a₁).mp h1
        rw [ha12] at h; exact hac2 h
      · have h := (E.extNbr_eq_iff c₂ b₁).mp h2
        rw [hb12] at h; exact hbc2 h
      · have h := (E.extNbr_eq_iff c₂ c₁).mp h3
        apply hd1_not2; change E.extNbr c₁ ∈ E.triOf a₂; rw [h, hT₂]; simp
    have hd12_ne : d₁ ≠ d₂ := fun h ↦ by
      have hc12 : c₁ = c₂ := E.extNbr_injective h
      exact Finset.disjoint_left.mp (E.disjoint_of_ne hne12)
        (by rw [hT₁]; simp : c₁ ∈ E.triOf a₁) (by rw [hc12, hT₂]; simp : c₁ ∈ E.triOf a₂)
    by_cases hadj_d12 : G.Adj d₁ d₂
    · have hd2_in_Td1 : d₂ ∈ E.triOf d₁ := by
        by_contra hnot
        have h := (E.extNbr_uniq hadj_d12 hnot).trans (E.extNbr_invol c₁)
        apply hd2_not1; rw [h, hT₁]; simp
      obtain ⟨w, hd1w, hd2w, hTd1_eq⟩ := E.exists_third_of_two hd2_in_Td1 hd12_ne
      let y := E.extNbr w
      have hw_Td1 : E.triOf w = E.triOf d₁ :=
        E.triOf_eq_of_mem (by rw [hTd1_eq]; simp : w ∈ E.triOf d₁)
      have hTd1_ne1 : E.triOf d₁ ≠ E.triOf a₁ :=
        fun h ↦ hd1_not1 (by rw [← h]; exact E.triOf_mem d₁)
      have hTd1_ne2 : E.triOf d₁ ≠ E.triOf a₂ := fun h ↦ hd2_not2 (by rw [← h]; exact hd2_in_Td1)
      have hy_not_Td1 : y ∉ E.triOf d₁ := by
        rw [← hw_Td1]; exact E.extNbr_notMem w
      have hy_not1 : y ∉ E.triOf a₁ := by
        intro hy1
        rw [hT₁, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hy1
        rcases hy1 with h1 | h2 | h3
        · have h := (E.extNbr_eq_iff w a₁).mp h1; rw [ha12] at h
          apply E.not_mem_of_tri_ne hTd1_ne2; rw [h, hw_Td1, hTd1_eq]; simp
        · have h := (E.extNbr_eq_iff w b₁).mp h2; rw [hb12] at h
          apply E.not_mem_of_tri_ne hTd1_ne2
          rw [← E.triOf_eq_of_mem (by rw [hT₂]; simp : b₂ ∈ E.triOf a₂), h, hw_Td1, hTd1_eq]; simp
        · have h := (E.extNbr_eq_iff w c₁).mp h3
          exact hd1w h
      have hy_not2 : y ∉ E.triOf a₂ := by
        intro hy2
        rw [hT₂, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hy2
        rcases hy2 with h1 | h2 | h3
        · have h := (E.extNbr_eq_iff w a₂).mp h1; rw [ha21] at h
          apply E.not_mem_of_tri_ne hTd1_ne1; rw [h, hw_Td1, hTd1_eq]; simp
        · have h := (E.extNbr_eq_iff w b₂).mp h2; rw [hb21] at h
          apply E.not_mem_of_tri_ne hTd1_ne1
          rw [← E.triOf_eq_of_mem (by rw [hT₁]; simp : b₁ ∈ E.triOf a₁), h, hw_Td1, hTd1_eq]; simp
        · have h := (E.extNbr_eq_iff w c₂).mp h3
          exact hd2w h
      obtain ⟨y₁, y₂, hy12, hy1y, hy2y, hTy⟩ := E.exists_pair_of_mem y
      let z₁ := E.extNbr y₁
      let z₂ := E.extNbr y₂
      have hTd1_ne_Ty : E.triOf d₁ ≠ E.triOf y :=
        fun h ↦ hy_not_Td1 (by rw [h]; exact E.triOf_mem y)
      have hTy_ne1 : E.triOf y ≠ E.triOf a₁ := fun h ↦ hy_not1 (by rw [← h]; exact E.triOf_mem y)
      have hTy_ne2 : E.triOf y ≠ E.triOf a₂ := fun h ↦ hy_not2 (by rw [← h]; exact E.triOf_mem y)
      have hy1_ne_Td1 : E.triOf y₁ ≠ E.triOf d₁ :=
        (E.triOf_eq_of_mem (by rw [hTy]; simp : y₁ ∈ E.triOf y)).trans_ne hTd1_ne_Ty.symm
      have hy1_ne1 : E.triOf y₁ ≠ E.triOf a₁ :=
        (E.triOf_eq_of_mem (by rw [hTy]; simp : y₁ ∈ E.triOf y)).trans_ne hTy_ne1
      have hy1_ne2 : E.triOf y₁ ≠ E.triOf a₂ :=
        (E.triOf_eq_of_mem (by rw [hTy]; simp : y₁ ∈ E.triOf y)).trans_ne hTy_ne2
      have hy2_ne1 : E.triOf y₂ ≠ E.triOf a₁ :=
        (E.triOf_eq_of_mem (by rw [hTy]; simp : y₂ ∈ E.triOf y)).trans_ne hTy_ne1
      have hy2_ne2 : E.triOf y₂ ≠ E.triOf a₂ :=
        (E.triOf_eq_of_mem (by rw [hTy]; simp : y₂ ∈ E.triOf y)).trans_ne hTy_ne2
      by_cases hadj_z12 : G.Adj z₁ z₂
      · have hz2_in_Tz1 : z₂ ∈ E.triOf z₁ := by
          by_contra hnot
          have h := (E.extNbr_uniq hadj_z12 hnot).trans (E.extNbr_invol y₁)
          apply E.extNbr_notMem y₂
          change z₂ ∈ E.triOf y₂
          rw [h, E.triOf_eq_of_mem (by rw [hTy]; simp : y₂ ∈ E.triOf y), hTy]; simp
        have hz12_ne : z₁ ≠ z₂ := fun h ↦ hy12 (E.extNbr_injective h)
        obtain ⟨w'', hwz1', hwz2', hTz1_eq⟩ := E.exists_third_of_two hz2_in_Tz1 hz12_ne
        have hTy_rot : E.triOf y₁ = {y₁, y₂, y} := by
          rw [E.triOf_eq_of_mem (by rw [hTy]; simp : y₁ ∈ E.triOf y), hTy]
          ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        have hy1_ne_Tz1 : E.triOf y₁ ≠ E.triOf z₁ := by
          intro h
          apply E.extNbr_notMem y₁
          change z₁ ∈ E.triOf y₁
          rw [h, hTz1_eq]; simp
        refine Or.inl ⟨y₁, y₂, y, z₁, z₂, w'', hTy_rot, hTz1_eq, hy1_ne_Tz1,
          hy12, hy1y, hy2y, hz12_ne, hwz1', hwz2', rfl, rfl, ?_⟩
        intro hadj_ww''
        have hweq : E.extNbr y = w := E.extNbr_invol w
        rw [hweq] at hadj_ww''
        have hw''_not_Td1 : E.extNbr w'' ∉ E.triOf d₁ := by
          intro hmem
          rw [hTd1_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2 | h3
          · have hc1_in : c₁ ∈ E.triOf z₁ := by
              have h : w'' = c₁ := E.extNbr_injective h1
              rw [← h, hTz1_eq]; simp
            have hTz1_eq1 : E.triOf z₁ = E.triOf a₁ :=
              (E.triOf_eq_of_mem hc1_in).symm.trans
                (E.triOf_eq_of_mem (by rw [hT₁]; simp : c₁ ∈ E.triOf a₁))
            have hz1_in : z₁ ∈ E.triOf a₁ := by rw [← hTz1_eq1, hTz1_eq]; simp
            rw [hT₁, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz1_in
            rcases hz1_in with h | h | h
            · have hy1 := (E.extNbr_eq_iff y₁ a₁).mp h; rw [ha12] at hy1
              apply E.not_mem_of_tri_ne hy1_ne2; rw [← hy1, hT₂]; simp
            · have hy1 := (E.extNbr_eq_iff y₁ b₁).mp h; rw [hb12] at hy1
              apply E.not_mem_of_tri_ne hy1_ne2; rw [← hy1, hT₂]; simp
            · have hy1 : y₁ = d₁ := ((E.extNbr_eq_iff y₁ c₁).mp h).symm
              apply E.not_mem_of_tri_ne hy1_ne_Td1; rw [hy1, hTd1_eq]; simp
          · have hc2_in : c₂ ∈ E.triOf z₁ := by
              have h : w'' = c₂ := E.extNbr_injective h2
              rw [← h, hTz1_eq]; simp
            have hTz1_eq2 : E.triOf z₁ = E.triOf a₂ :=
              (E.triOf_eq_of_mem hc2_in).symm.trans
                (E.triOf_eq_of_mem (by rw [hT₂]; simp : c₂ ∈ E.triOf a₂))
            have hz1_in : z₁ ∈ E.triOf a₂ := by rw [← hTz1_eq2, hTz1_eq]; simp
            rw [hT₂, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz1_in
            rcases hz1_in with h | h | h
            · have hy1 := (E.extNbr_eq_iff y₁ a₂).mp h; rw [ha21] at hy1
              apply E.not_mem_of_tri_ne hy1_ne1; rw [← hy1, hT₁]; simp
            · have hy1 := (E.extNbr_eq_iff y₁ b₂).mp h; rw [hb21] at hy1
              apply E.not_mem_of_tri_ne hy1_ne1; rw [← hy1, hT₁]; simp
            · have hy1 : y₁ = d₂ := ((E.extNbr_eq_iff y₁ c₂).mp h).symm
              apply E.not_mem_of_tri_ne hy1_ne_Td1; rw [hy1, hTd1_eq]; simp
          · have hw_y : w'' = y := E.extNbr_injective (h3.trans hweq.symm)
            apply hy1_ne_Tz1
            rw [E.triOf_eq_of_mem (by rw [hTy]; simp : y₁ ∈ E.triOf y), ← hw_y]
            exact E.triOf_eq_of_mem (by rw [hTz1_eq]; simp : w'' ∈ E.triOf z₁)
        have hw''_not_Tw : E.extNbr w'' ∉ E.triOf w := by rwa [hw_Td1]
        have hw''_eq_w : w'' = w := E.extNbr_injective (E.extNbr_uniq hadj_ww'' hw''_not_Tw)
        have hTz1_eq_Td1 : E.triOf z₁ = E.triOf d₁ :=
          (E.triOf_eq_of_mem (by rw [← hw''_eq_w, hTz1_eq]; simp : w ∈ E.triOf z₁)).symm.trans
            hw_Td1
        have hz1_in_Td1 : z₁ ∈ E.triOf d₁ := by rw [← hTz1_eq_Td1, hTz1_eq]; simp
        rw [hTd1_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz1_in_Td1
        rcases hz1_in_Td1 with h1 | h2 | h3
        · have hy1 : y₁ = c₁ := E.extNbr_injective h1
          apply E.not_mem_of_tri_ne hy1_ne1; rw [hy1, hT₁]; simp
        · have hy1 : y₁ = c₂ := E.extNbr_injective h2
          apply E.not_mem_of_tri_ne hy1_ne2; rw [hy1, hT₂]; simp
        · exact hy1y (E.extNbr_injective (h3.trans hweq.symm))
      · have hTd1_rot : E.triOf w = {w, d₁, d₂} := by
          rw [hw_Td1, hTd1_eq]; ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        have hw_ne_Ty : E.triOf w ≠ E.triOf y := hw_Td1.trans_ne hTd1_ne_Ty
        refine Or.inr ⟨w, d₁, d₂, y, y₁, y₂, hTd1_rot, hTy, hw_ne_Ty,
          hd1w.symm, hd2w.symm, hd12_ne, hy1y.symm, hy2y.symm, hy12, rfl, ?_, ?_, ?_, ?_, ?_,
          hadj_z12⟩
        · intro hmem
          rw [hTy, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2 | h3
          · have h : y = c₁ := by
              rw [← h1, show d₁ = E.extNbr c₁ from rfl, E.extNbr_invol]
            apply hy_not1; rw [h, hT₁]; simp
          · have h : y₁ = c₁ := by
              rw [← h2, show d₁ = E.extNbr c₁ from rfl, E.extNbr_invol]
            apply E.not_mem_of_tri_ne hy1_ne1; rw [h, hT₁]; simp
          · have h : y₂ = c₁ := by
              rw [← h3, show d₁ = E.extNbr c₁ from rfl, E.extNbr_invol]
            apply E.not_mem_of_tri_ne hy2_ne1; rw [h, hT₁]; simp
        · intro hmem
          rw [hTy, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2 | h3
          · have h : y = c₂ := by
              rw [← h1, show d₂ = E.extNbr c₂ from rfl, E.extNbr_invol]
            apply hy_not2; rw [h, hT₂]; simp
          · have h : y₁ = c₂ := by
              rw [← h2, show d₂ = E.extNbr c₂ from rfl, E.extNbr_invol]
            apply E.not_mem_of_tri_ne hy1_ne2; rw [h, hT₂]; simp
          · have h : y₂ = c₂ := by
              rw [← h3, show d₂ = E.extNbr c₂ from rfl, E.extNbr_invol]
            apply E.not_mem_of_tri_ne hy2_ne2; rw [h, hT₂]; simp
        · intro hmem
          rw [hw_Td1, hTd1_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2 | h3
          · have h : y₁ = c₁ := by
              rw [← E.extNbr_invol y₁, h1, show d₁ = E.extNbr c₁ from rfl, E.extNbr_invol]
            apply E.not_mem_of_tri_ne hy1_ne1; rw [h, hT₁]; simp
          · have h : y₁ = c₂ := by
              rw [← E.extNbr_invol y₁, h2, show d₂ = E.extNbr c₂ from rfl, E.extNbr_invol]
            apply E.not_mem_of_tri_ne hy1_ne2; rw [h, hT₂]; simp
          · exact hy1y.symm ((E.extNbr_eq_iff y₁ w).mp h3)
        · intro hmem
          rw [hw_Td1, hTd1_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2 | h3
          · have h : y₂ = c₁ := by
              rw [← E.extNbr_invol y₂, h1, show d₁ = E.extNbr c₁ from rfl, E.extNbr_invol]
            apply E.not_mem_of_tri_ne hy2_ne1; rw [h, hT₁]; simp
          · have h : y₂ = c₂ := by
              rw [← E.extNbr_invol y₂, h2, show d₂ = E.extNbr c₂ from rfl, E.extNbr_invol]
            apply E.not_mem_of_tri_ne hy2_ne2; rw [h, hT₂]; simp
          · exact hy2y.symm ((E.extNbr_eq_iff y₂ w).mp h3)
        · intro hadj_c12
          have hce1 : E.extNbr d₁ = c₁ := E.extNbr_invol c₁
          have hce2 : E.extNbr d₂ = c₂ := E.extNbr_invol c₂
          rw [hce1, hce2] at hadj_c12
          have hc2_in1 : c₂ ∈ E.triOf a₁ := by
            rw [← E.triOf_eq_of_mem (by rw [hT₁]; simp : c₁ ∈ E.triOf a₁)]
            by_contra hnot
            have heq := E.extNbr_uniq hadj_c12 hnot
            apply hd1_not2; change E.extNbr c₁ ∈ E.triOf a₂; rw [← heq, hT₂]; simp
          exact Finset.disjoint_left.mp (E.disjoint_of_ne hne12)
            hc2_in1 (by rw [hT₂]; simp : c₂ ∈ E.triOf a₂)
    · exact Or.inl ⟨a₁, b₁, c₁, a₂, b₂, c₂, hT₁, hT₂, hne12,
        hab1, hac1, hbc1, hab2, hac2, hbc2, ha12, hb12, hadj_d12⟩
  have hne_V : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a₁⟩ := hne_V
  let a₂ := E.extNbr a₁
  have hne12 : E.triOf a₁ ≠ E.triOf a₂ := fun h ↦
    E.extNbr_notMem a₁ (by change a₂ ∈ E.triOf a₁; rw [h]; exact E.triOf_mem a₂)
  obtain ⟨b₁, c₁, hbc1, hb1a, hc1a, hT₁⟩ := E.exists_pair_of_mem a₁
  obtain ⟨b₂, c₂, hbc2, hb2a, hc2a, hT₂⟩ := E.exists_pair_of_mem a₂
  by_cases hb1_in2 : E.extNbr b₁ ∈ E.triOf a₂
  · rw [hT₂, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hb1_in2
    rcases hb1_in2 with h1 | h2 | h3
    · have h := (E.extNbr_eq_iff b₁ a₂).mp h1; dsimp [a₂] at h; rw [E.extNbr_invol] at h
      exact False.elim (hb1a h.symm)
    · exact htwo_chain hT₁ hT₂ hne12 hb1a.symm hc1a.symm hbc1
        hb2a.symm hc2a.symm hbc2 rfl h2
    · have hT₂' : E.triOf a₂ = {a₂, c₂, b₂} := by
        rw [hT₂]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      exact htwo_chain hT₁ hT₂' hne12 hb1a.symm hc1a.symm hbc1
        hc2a.symm hb2a.symm hbc2.symm rfl h3
  · by_cases hc1_in2 : E.extNbr c₁ ∈ E.triOf a₂
    · have hT₁' : E.triOf a₁ = {a₁, c₁, b₁} := by
        rw [hT₁]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hT₂, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hc1_in2
      rcases hc1_in2 with h1 | h2 | h3
      · have h := (E.extNbr_eq_iff c₁ a₂).mp h1; dsimp [a₂] at h; rw [E.extNbr_invol] at h
        exact False.elim (hc1a h.symm)
      · exact htwo_chain hT₁' hT₂ hne12 hc1a.symm hb1a.symm hbc1.symm
          hb2a.symm hc2a.symm hbc2 rfl h2
      · have hT₂' : E.triOf a₂ = {a₂, c₂, b₂} := by
          rw [hT₂]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        exact htwo_chain hT₁' hT₂' hne12 hc1a.symm hb1a.symm hbc1.symm
          hc2a.symm hb2a.symm hbc2.symm rfl h3
    · have hb2_not1 : E.extNbr b₂ ∉ E.triOf a₁ := by
        intro hm
        rw [hT₁, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2 | h3
        · exact hb2a ((E.extNbr_eq_iff b₂ a₁).mp h1).symm
        · apply hb1_in2; rw [(E.extNbr_eq_iff b₂ b₁).mp h2, hT₂]; simp
        · apply hc1_in2; rw [(E.extNbr_eq_iff b₂ c₁).mp h3, hT₂]; simp
      have hc2_not1 : E.extNbr c₂ ∉ E.triOf a₁ := by
        intro hm
        rw [hT₁, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2 | h3
        · exact hc2a ((E.extNbr_eq_iff c₂ a₁).mp h1).symm
        · apply hb1_in2; rw [(E.extNbr_eq_iff c₂ b₁).mp h2, hT₂]; simp
        · apply hc1_in2; rw [(E.extNbr_eq_iff c₂ c₁).mp h3, hT₂]; simp
      by_cases hadj_bc1 : G.Adj (E.extNbr b₁) (E.extNbr c₁)
      · have hc1_in_Tb1 : E.extNbr c₁ ∈ E.triOf (E.extNbr b₁) := by
          by_contra hnot
          have h := (E.extNbr_uniq hadj_bc1 hnot).trans (E.extNbr_invol b₁)
          apply E.extNbr_notMem b₁
          rw [E.triOf_eq_of_mem (by rw [hT₁]; simp : b₁ ∈ E.triOf a₁),
            (E.extNbr_eq_iff c₁ b₁).mp h, hT₁]; simp
        have hbc1_ext : E.extNbr b₁ ≠ E.extNbr c₁ := fun h ↦ hbc1 (E.extNbr_injective h)
        obtain ⟨u, hub1, huc1, hTb1⟩ := E.exists_third_of_two hc1_in_Tb1 hbc1_ext
        have hne1_b1 : E.triOf b₁ ≠ E.triOf (E.extNbr b₁) := fun h ↦
          E.extNbr_notMem b₁ (by rw [h]; exact E.triOf_mem _)
        have hT₁_rot : E.triOf b₁ = {b₁, c₁, a₁} := by
          rw [E.triOf_eq_of_mem (by rw [hT₁]; simp : b₁ ∈ E.triOf a₁), hT₁]
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        exact htwo_chain hT₁_rot hTb1 hne1_b1 hbc1 hb1a hc1a hbc1_ext hub1 huc1 rfl rfl
      · by_cases hadj_bc2 : G.Adj (E.extNbr b₂) (E.extNbr c₂)
        · have hc2_in_Tb2 : E.extNbr c₂ ∈ E.triOf (E.extNbr b₂) := by
            by_contra hnot
            have h := (E.extNbr_uniq hadj_bc2 hnot).trans (E.extNbr_invol b₂)
            apply E.extNbr_notMem b₂
            rw [E.triOf_eq_of_mem (by rw [hT₂]; simp : b₂ ∈ E.triOf a₂),
              (E.extNbr_eq_iff c₂ b₂).mp h, hT₂]; simp
          have hbc2_ext : E.extNbr b₂ ≠ E.extNbr c₂ := fun h ↦ hbc2 (E.extNbr_injective h)
          obtain ⟨u, hub2, huc2, hTb2⟩ := E.exists_third_of_two hc2_in_Tb2 hbc2_ext
          have hne2_b2 : E.triOf b₂ ≠ E.triOf (E.extNbr b₂) := fun h ↦
            E.extNbr_notMem b₂ (by rw [h]; exact E.triOf_mem _)
          have hT₂_rot : E.triOf b₂ = {b₂, c₂, a₂} := by
            rw [E.triOf_eq_of_mem (by rw [hT₂]; simp : b₂ ∈ E.triOf a₂), hT₂]
            ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          exact htwo_chain hT₂_rot hTb2 hne2_b2 hbc2 hb2a hc2a hbc2_ext hub2 huc2 rfl rfl
        · exact Or.inr ⟨a₁, b₁, c₁, a₂, b₂, c₂, hT₁, hT₂, hne12,
            hb1a.symm, hc1a.symm, hbc1, hb2a.symm, hc2a.symm, hbc2,
            rfl, hb1_in2, hc1_in2, hb2_not1, hc2_not1, hadj_bc1, hadj_bc2⟩

end StructuralDichotomy

section ZeroForcingClosureHelpers

variable {V : Type*}

/-- If `u` is already in the zero forcing closure of `B`, `G.Adj u v`, and every other neighbor
of `u` in `G` is in the zero forcing closure of `B`, then `v` is also in the zero forcing
closure of `B`. -/
lemma mem_zeroForcingClosure_of_neighbors [Finite V] {G : SimpleGraph V} {B : Set V}
    {u v : V} (hu : u ∈ G.zeroForcingClosure B) (hadj : G.Adj u v)
    (hother : ∀ w : V, G.Adj u w → w ≠ v → w ∈ G.zeroForcingClosure B) :
    v ∈ G.zeroForcingClosure B := by
  by_cases hv : v ∈ G.zeroForcingClosure B
  · exact hv
  · rw [← G.zeroForcingStep_zeroForcingClosure B]
    exact Or.inr ⟨u, hu, hv, hadj, fun w haw hwC ↦ by_contra fun hne ↦ hwC (hother w haw hne)⟩

/-- Along any forcing sequence `L'` in `G'` from `B'`, if a prefix of length `m` maps into a
set `C : Set V`, and at step `k < m` (`L'[k] = (u', v')`) we know `G.Adj u'.1 v'.1` and every
neighbor of `u'.1` in `G` outside `Subtype.val '' forcingPrefix B' L' k` already lies in `C`,
then `v'.1 ∈ C`. -/
lemma step_image_mem_of_forcingPrefix [Finite V] {G : SimpleGraph V} {B C : Set V}
    (hC : C = G.zeroForcingClosure B) {V' : Type*} {G' : SimpleGraph V'}
    {B' : Set V'} {L' : List (V' × V')} (hL' : G'.IsForcingSeq B' L')
    (f : V' → V) (k : ℕ) (hk : k < L'.length)
    (hpref : ∀ x' ∈ forcingPrefix B' L' k, f x' ∈ C)
    (hadj : G.Adj (f L'[k].1) (f L'[k].2))
    (hextra : ∀ w : V, G.Adj (f L'[k].1) w → w ≠ f L'[k].2 →
      (∀ w' : V', G'.Adj L'[k].1 w' → w' ≠ L'[k].2 → f w' ≠ w) → w ∈ C) :
    f L'[k].2 ∈ C := by
  rw [hC] at hpref ⊢
  have hzf := hL' ⟨k, hk⟩
  refine mem_zeroForcingClosure_of_neighbors (hpref L'[k].1 hzf.1) hadj fun w haw hwne ↦ ?_
  by_cases hex : ∃ w' : V', G'.Adj L'[k].1 w' ∧ w' ≠ L'[k].2 ∧ f w' = w
  · obtain ⟨w', haw', hne', rfl⟩ := hex
    have hw'_in : w' ∈ forcingPrefix B' L' k := by
      by_contra hnot
      exact hne' (hzf.2.2.2 w' haw' hnot)
    exact hpref w' hw'_in
  · push Not at hex
    rw [← hC]
    exact hextra w haw hwne fun w' haw' hne' ↦ hex w' haw' hne'

end ZeroForcingClosureHelpers

end Papers.arxiv_2607_12890
