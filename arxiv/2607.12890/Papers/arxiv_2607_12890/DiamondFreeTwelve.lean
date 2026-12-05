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

public import PaperLib.Combinatorics.SimpleGraph.Brooks
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Papers.arxiv_2607_12890.UnitPartition

/-!
# Independence Number and 12-Vertex Characterization of Diamond-Free Claw-Free Cubic Graphs

Formalization of Lemma 2.3 and Remark 2.2 from *Claw-free cubic graphs and zero forcing*
(`arXiv:2607.12890v1`) by Jorge Lozano, Shahla Nasserasr, and Thomas Wall, proved unconditionally
under standard Lean axioms.

## Main declarations

- **Lemma 2.3**: `indepNum_eq_card_div_three_of_isDiamondFree`,
  `indepNum_eq_triangleUnitCount_of_isDiamondFree`.
- **Remark 2.2 (`\label{Cubictriangle12}` & Figure 3)**: `diamondFreeTwelveA`,
  `diamondFreeTwelveB`, their structural invariants (`Connected`, `IsClawFree`,
  `IsRegularOfDegree 3`, `IsDiamondFree`, `zeroForcingNumber = 4`, `indepNum = 4`), and the
  isomorphism classification `exists_iso_diamondFreeTwelve_of_card_eq_twelve`.

## Source correspondence

Corresponds to Section 2.1 (lines 468–558) of
`ClawFreeCubic-Lozano-Nasserasr-Wall.tex`:
- Remark 2.2 (`468–470`, Figure `\ref{diamond-free-on-4-triangles}`): `diamondFreeTwelveA`,
  `diamondFreeTwelveB`, `exists_iso_diamondFreeTwelve_of_card_eq_twelve`.
- Lemma 2.3 (`550–558`): `indepNum_eq_card_div_three_of_isDiamondFree`,
  `indepNum_eq_triangleUnitCount_of_isDiamondFree`.

## Formalization Notes

The exclusion $G \not\cong K_4$ in Lemma 2.3 is stated explicitly (see `K4Counterexample.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2607_12890

open SimpleGraph

section Lemma23

private lemma eq_univ_of_closed_neighbors_aux {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {S : Finset V} {v : V} (hv : v ∈ S)
    (hclosed : ∀ u ∈ S, ∀ w, G.Adj u w → w ∈ S) : S = Finset.univ := by
  ext w
  simp only [Finset.mem_univ, iff_true]
  obtain ⟨p⟩ := hconn v w
  revert hv
  induction p with
  | nil => exact id
  | @cons a b c hab _ ih => intro ha; exact ih (hclosed a ha b hab)

private lemma cliqueFree_four_of_cubic_not_iso_top_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) : G.CliqueFree 4 := by
  classical
  intro s hs
  obtain ⟨v, x, y, z, hvx, hvy, hvz, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_four.mp hs.2
  have hcl := hs.1
  have havx : G.Adj v x := hcl (by simp) (by simp) hvx
  have havy : G.Adj v y := hcl (by simp) (by simp) hvy
  have havz : G.Adj v z := hcl (by simp) (by simp) hvz
  have haxy : G.Adj x y := hcl (by simp) (by simp) hxy
  have haxz : G.Adj x z := hcl (by simp) (by simp) hxz
  have hayz : G.Adj y z := hcl (by simp) (by simp) hyz
  have htriple : ∀ u a b c : V, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → a ≠ c → b ≠ c → G.neighborFinset u = {a, b, c} := by
    intro u a b c ha hb hc hab hac hbc
    symm
    refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset]; rcases hw with rfl | rfl | rfl <;> assumption
    · rw [card_neighborFinset_eq_degree, hcubic u, Finset.card_insert_of_notMem,
        Finset.card_pair hbc]
      simp [hab, hac]
  have hNv := htriple v x y z havx havy havz hxy hxz hyz
  have hNx := htriple x v y z havx.symm haxy haxz hvy hvz hyz
  have hNy := htriple y v x z havy.symm haxy.symm hayz hvx hvz hxz
  have hNz := htriple z v x y havz.symm haxz.symm hayz.symm hvx hvy hxy
  let S : Finset V := {v, x, y, z}
  have hclosed : ∀ u ∈ S, ∀ w, G.Adj u w → w ∈ S := by
    intro u hu w huw
    rw [← mem_neighborFinset] at huw
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl | rfl | rfl
    · rw [hNv] at huw; simp only [Finset.mem_insert, Finset.mem_singleton] at huw; tauto
    · rw [hNx] at huw; simp only [Finset.mem_insert, Finset.mem_singleton] at huw; tauto
    · rw [hNy] at huw; simp only [Finset.mem_insert, Finset.mem_singleton] at huw; tauto
    · rw [hNz] at huw; simp only [Finset.mem_insert, Finset.mem_singleton] at huw; tauto
  have huniv : S = Finset.univ :=
    eq_univ_of_closed_neighbors_aux hconn (v := v) (by simp [S]) hclosed
  have hcard : Fintype.card V = 4 := by
    rw [← Finset.card_univ, ← huniv]; simp [S, hvx, hvy, hvz, hxy, hxz, hyz]
  let f : Fin 4 → V := ![v, x, y, z]
  have hinj : Function.Injective f := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [f]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [hcard]⟩
  exact hnk4.false
    { toEquiv := Equiv.ofBijective f hbij
      map_rel_iff' := by
        intro i j
        simp only [Equiv.ofBijective_apply, top_adj]
        fin_cases i <;> fin_cases j <;>
          simp [f, havx, havx.symm, havy, havy.symm, havz, havz.symm, haxy, haxy.symm,
            haxz, haxz.symm, hayz, hayz.symm] }

/-- **Lemma 2.3 (triangle-unit form)**: in any finite connected claw-free cubic diamond-free
graph `G ≇ K₄`, the independence number equals the number of triangle units:
$\alpha(G) = T$. -/
theorem indepNum_eq_triangleUnitCount_of_isDiamondFree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hdiam : IsDiamondFree G) (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) :
    G.indepNum = triangleUnitCount G := by
  classical
  have hD : diamondUnitCount G = 0 := diamondUnitCount_eq_zero_of_isDiamondFree hdiam
  have hcard : Fintype.card V = 3 * triangleUnitCount G :=
    (isDiamondFree_of_diamondUnitCount_eq_zero hconn hclaw hcubic hnk4 hD).2
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
    rw [← hI.card_eq]
    have hD_empty : diamondUnits G = ∅ :=
      Finset.card_eq_zero.mp (by simpa [diamondUnitCount_def] using hD)
    have huniv : (triangleUnits G).biUnion id = Finset.univ := by
      have hbi := biUnion_units_eq_univ hconn hclaw hcubic hnk4
      rw [hD_empty] at hbi
      simpa using hbi
    have hI_sub : I ⊆ (triangleUnits G).biUnion (fun t ↦ I ∩ t) := by
      intro v hv
      have hv_u : v ∈ (triangleUnits G).biUnion id := by rw [huniv]; exact Finset.mem_univ v
      obtain ⟨t, ht, hvt⟩ := Finset.mem_biUnion.mp hv_u
      exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_inter.mpr ⟨hv, hvt⟩⟩
    calc I.card ≤ ((triangleUnits G).biUnion (fun t ↦ I ∩ t)).card := Finset.card_le_card hI_sub
      _ ≤ ∑ t ∈ triangleUnits G, (I ∩ t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ triangleUnits G, 1 := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          by_contra hgt
          have h2 : 1 < (I ∩ t).card := by omega
          obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
          rw [Finset.mem_inter] at hx hy
          have htri : IsTriangleUnit G t := (mem_triangleUnits_iff G t).mp ht
          exact hI.isIndepSet hx.1 hy.1 hxy (htri.1.isClique hx.2 hy.2 hxy)
      _ = triangleUnitCount G := by simp [triangleUnitCount_def]
  · have hcol : G.Colorable 3 :=
      colorable_of_forall_degree_le_of_cliqueFree (k := 3) le_rfl
        (fun v ↦ (hcubic.degree_eq v).le)
        (cliqueFree_four_of_cubic_not_iso_top_four hconn hcubic hnk4)
    by_cases hT0 : triangleUnitCount G = 0
    · omega
    · obtain ⟨S, hS⟩ := exists_isNIndepSet_of_colorable (n := triangleUnitCount G) hcol (by omega)
      exact hS.card_eq ▸ hS.isIndepSet.card_le_indepNum

/-- **Lemma 2.3 (`\label{triangleonly}`, lines 550–558)**: in any finite connected claw-free
cubic diamond-free graph `G ≇ K₄` on `n` vertices, $\alpha(G) = n / 3$. -/
theorem indepNum_eq_card_div_three_of_isDiamondFree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hdiam : IsDiamondFree G) (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) :
    G.indepNum = Fintype.card V / 3 := by
  have hD : diamondUnitCount G = 0 := diamondUnitCount_eq_zero_of_isDiamondFree hdiam
  have hcard : Fintype.card V = 3 * triangleUnitCount G :=
    (isDiamondFree_of_diamondUnitCount_eq_zero hconn hclaw hcubic hnk4 hD).2
  rw [indepNum_eq_triangleUnitCount_of_isDiamondFree hconn hclaw hcubic hdiam hnk4, hcard]
  omega

end Lemma23

section Remark22Graphs

/-- Cross-triangle matching predicate for `diamondFreeTwelveA`. -/
def matchTwelveA (u v : Fin 12) : Bool :=
  (u = 1 && v = 3) || (u = 3 && v = 1) ||
  (u = 2 && v = 10) || (u = 10 && v = 2) ||
  (u = 5 && v = 11) || (u = 11 && v = 5) ||
  (u = 0 && v = 7) || (u = 7 && v = 0) ||
  (u = 4 && v = 8) || (u = 8 && v = 4) ||
  (u = 9 && v = 6) || (u = 6 && v = 9)

/-- Cross-triangle matching predicate for `diamondFreeTwelveB`. -/
def matchTwelveB (u v : Fin 12) : Bool :=
  (u = 1 && v = 3) || (u = 3 && v = 1) ||
  (u = 2 && v = 5) || (u = 5 && v = 2) ||
  (u = 0 && v = 6) || (u = 6 && v = 0) ||
  (u = 4 && v = 9) || (u = 9 && v = 4) ||
  (u = 7 && v = 10) || (u = 10 && v = 7) ||
  (u = 8 && v = 11) || (u = 11 && v = 8)

/-- The first 12-vertex diamond-free claw-free cubic graph from Figure 3 (truncated tetrahedron):
four triangles `{0,1,2}`, `{3,4,5}`, `{6,7,8}`, `{9,10,11}` with cross-triangle matching
`(1,3), (2,10), (5,11), (0,7), (4,8), (9,6)`. -/
def diamondFreeTwelveA : SimpleGraph (Fin 12) where
  Adj u v := (u.val / 3 = v.val / 3 ∧ u ≠ v) ∨ matchTwelveA u v = true
  symm := ⟨by
    intro u v h
    fin_cases u <;> fin_cases v <;> revert h <;> decide⟩
  loopless := ⟨by
    intro u h
    fin_cases u <;> revert h <;> decide⟩

/-- Decidable adjacency instance for `diamondFreeTwelveA`. -/
instance instDecidableRelDiamondFreeTwelveA : DecidableRel diamondFreeTwelveA.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((u.val / 3 = v.val / 3 ∧ u ≠ v) ∨ matchTwelveA u v = true))

/-- Adjacency characterization for `diamondFreeTwelveA`. -/
@[simp, grind =]
lemma diamondFreeTwelveA_adj (u v : Fin 12) :
    diamondFreeTwelveA.Adj u v ↔
      (u.val / 3 = v.val / 3 ∧ u ≠ v) ∨ matchTwelveA u v = true := Iff.rfl

/-- The second 12-vertex diamond-free claw-free cubic graph from Figure 3:
four triangles `{0,1,2}`, `{3,4,5}`, `{6,7,8}`, `{9,10,11}` with double edges `(1,3),(2,5)` and
`(7,10),(8,11)` and single edges `(0,6),(4,9)`. -/
def diamondFreeTwelveB : SimpleGraph (Fin 12) where
  Adj u v := (u.val / 3 = v.val / 3 ∧ u ≠ v) ∨ matchTwelveB u v = true
  symm := ⟨by
    intro u v h
    fin_cases u <;> fin_cases v <;> revert h <;> decide⟩
  loopless := ⟨by
    intro u h
    fin_cases u <;> revert h <;> decide⟩

/-- Decidable adjacency instance for `diamondFreeTwelveB`. -/
instance instDecidableRelDiamondFreeTwelveB : DecidableRel diamondFreeTwelveB.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((u.val / 3 = v.val / 3 ∧ u ≠ v) ∨ matchTwelveB u v = true))

/-- Adjacency characterization for `diamondFreeTwelveB`. -/
@[simp, grind =]
lemma diamondFreeTwelveB_adj (u v : Fin 12) :
    diamondFreeTwelveB.Adj u v ↔
      (u.val / 3 = v.val / 3 ∧ u ≠ v) ∨ matchTwelveB u v = true := Iff.rfl

/-- Boolean checker for claw-freeness on `Fin 12`. -/
def isClawFree12 (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj] : Bool :=
  (List.finRange 12).all fun v ↦
    (List.finRange 12).all fun a ↦
      (List.finRange 12).all fun b ↦
        (List.finRange 12).all fun c ↦
          !(decide (G.Adj v a) && decide (G.Adj v b) && decide (G.Adj v c) &&
            decide (a ≠ b) && decide (a ≠ c) && decide (b ≠ c)) ||
          (decide (G.Adj a b) || decide (G.Adj a c) || decide (G.Adj b c))

private lemma isClawFree_of_isClawFree12 (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (h : isClawFree12 G = true) : G.IsClawFree := by
  simp only [isClawFree12, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq] at h
  intro v s hs hind
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hind.2
  have hind' := hind.1
  have h1 := h v trivial a trivial b trivial c trivial
  rcases h1 with (((((hva | hvb) | hvc) | h1) | h2) | h3) | ((hab' | hac') | hbc')
  · exact absurd (hs (by simp)) hva
  · exact absurd (hs (by simp)) hvb
  · exact absurd (hs (by simp)) hvc
  · exact absurd hab h1
  · exact absurd hac h2
  · exact absurd hbc h3
  · exact hind' (by simp) (by simp) hab hab'
  · exact hind' (by simp) (by simp) hac hac'
  · exact hind' (by simp) (by simp) hbc hbc'

/-- Boolean checker for diamond-freeness on `Fin 12`. -/
def isDiamondFree12 (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj] : Bool :=
  (List.finRange 12).all fun x₀ ↦
    (List.finRange 12).all fun x₁ ↦
      !(decide (G.Adj x₀ x₁)) ||
      (List.finRange 12).all fun x₂ ↦
        !(decide (G.Adj x₀ x₂) && decide (G.Adj x₁ x₂)) ||
        (List.finRange 12).all fun x₃ ↦
          !(decide (x₀ ≠ x₃) && decide (G.Adj x₁ x₃) && decide (G.Adj x₂ x₃)) ||
          decide (G.Adj x₀ x₃)

private lemma isDiamondFree_of_isDiamondFree12 (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (h : isDiamondFree12 G = true) : IsDiamondFree G := by
  simp only [isDiamondFree12, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq] at h
  refine ⟨fun f ↦ ?_⟩
  have h01 : G.Adj (f 0) (f 1) := f.map_adj_iff.mpr (by decide : diamondGraph.Adj 0 1)
  have h02 : G.Adj (f 0) (f 2) := f.map_adj_iff.mpr (by decide : diamondGraph.Adj 0 2)
  have h12 : G.Adj (f 1) (f 2) := f.map_adj_iff.mpr (by decide : diamondGraph.Adj 1 2)
  have h13 : G.Adj (f 1) (f 3) := f.map_adj_iff.mpr (by decide : diamondGraph.Adj 1 3)
  have h23 : G.Adj (f 2) (f 3) := f.map_adj_iff.mpr (by decide : diamondGraph.Adj 2 3)
  have hne03 : f 0 ≠ f 3 := fun heq ↦ (by decide : (0 : Fin 4) ≠ 3) (f.injective heq)
  have hn03 : ¬ G.Adj (f 0) (f 3) := fun hadj ↦
    (by decide : ¬ diamondGraph.Adj 0 3) (f.map_adj_iff.mp hadj)
  rcases h (f 0) trivial (f 1) trivial with h1 | h2
  · exact absurd h01 h1
  · rcases h2 (f 2) trivial with (h3 | h4) | h5
    · exact absurd h02 h3
    · exact absurd h12 h4
    · rcases h5 (f 3) trivial with ((hne | h6) | h7) | h8
      · exact absurd hne03 hne
      · exact absurd h13 h6
      · exact absurd h23 h7
      · exact hn03 h8

private lemma exists_closedNeighbor_erase_of_isZeroForcingSet_of_ncard_le_three
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) (hcard : 5 ≤ Fintype.card V)
    {B : Set V} (hB : G.IsZeroForcingSet B) (hB_le : B.ncard ≤ 3) :
    ∃ u v : V, G.Adj u v ∧ B = ((insert u (G.neighborFinset u)).erase v : Set V) := by
  classical
  have hne : B ≠ Set.univ := by
    intro huniv
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card] at hB_le
    omega
  have hstep_ne : G.zeroForcingStep B ≠ B := by
    intro hfix
    have hiter : ∀ n : ℕ, (G.zeroForcingStep)^[n] B = B := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, hfix]
    have hcl : G.zeroForcingClosure B = B := by ext v; simp [mem_zeroForcingClosure, hiter]
    exact hne (hcl ▸ hB)
  have hdiff : (G.zeroForcingStep B \ B).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hempty
    exact hstep_ne (Set.Subset.antisymm (Set.sdiff_eq_empty.mp hempty) (G.subset_zeroForcingStep B))
  obtain ⟨v, hv_step, hvB⟩ := hdiff
  obtain ⟨u, hu⟩ := ((G.mem_zeroForcingStep B v).mp hv_step).resolve_left hvB
  refine ⟨u, v, hu.2.2.1, ?_⟩
  let T : Finset V := (insert u (G.neighborFinset u)).erase v
  have hT_sub : (T : Set V) ⊆ B := by
    intro w hw
    simp only [T, Finset.coe_erase, Finset.coe_insert, Set.mem_sdiff, Set.mem_insert_iff,
      Finset.mem_coe, mem_neighborFinset, Set.mem_singleton_iff] at hw
    rcases hw with ⟨rfl | hadj, hwv⟩
    · exact hu.1
    · exact by_contra fun hwB ↦ hwv (hu.2.2.2 w hadj hwB)
  have hv_mem : v ∈ insert u (G.neighborFinset u) :=
    Finset.mem_insert_of_mem ((G.mem_neighborFinset u v).mpr hu.2.2.1)
  have hu_not_nb : u ∉ G.neighborFinset u := by simp
  have hT_card : T.card = 3 := by
    rw [Finset.card_erase_of_mem hv_mem, Finset.card_insert_of_notMem hu_not_nb,
      G.card_neighborFinset_eq_degree, hcubic u]
  have hB_fin : B = (B.toFinset : Set V) := (Set.coe_toFinset B).symm
  have hsub_fin : T ⊆ B.toFinset := fun w hw ↦ (Set.mem_toFinset).mpr (hT_sub hw)
  have hcard_fin : B.toFinset.card ≤ 3 := by rwa [← Set.ncard_coe_finset, ← hB_fin]
  have heq_fin : T = B.toFinset := Finset.eq_of_subset_of_card_le hsub_fin (by omega)
  rw [hB_fin, ← heq_fin]

private lemma list_eq_singleton_of_nodup_of_iff {α : Type*} {l : List α} {v : α}
    (hnd : l.Nodup) (hiff : ∀ x, x ∈ l ↔ x = v) : l = [v] := by
  cases l with
  | nil => exact absurd ((hiff v).mpr rfl) (by simp)
  | cons a tail =>
    have ha : a = v := (hiff a).mp List.mem_cons_self
    subst ha
    congr 1
    cases tail with
    | nil => rfl
    | cons b tail' =>
      exfalso
      have hb : b = a := (hiff b).mp (List.mem_cons_of_mem a List.mem_cons_self)
      exact (List.nodup_cons.mp hnd).1 (hb ▸ List.mem_cons_self)

/-- Boolean checker for sequential forcing lists on `Fin 12`. -/
def isForcingList12 (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (B : Finset (Fin 12)) : List (Fin 12 × Fin 12) → Bool
  | [] => true
  | (u, v) :: tail =>
    decide (u ∈ B) && decide (v ∉ B) && decide (G.Adj u v) &&
      ((List.finRange 12).countP (fun w ↦ decide (G.Adj u w) && decide (w ∉ B)) == 1) &&
      isForcingList12 G (insert v B) tail

private lemma isForcingSeq_of_isForcingList12 (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (B : Finset (Fin 12)) (L : List (Fin 12 × Fin 12))
    (h : isForcingList12 G B L = true) :
    G.IsForcingSeq (B : Set (Fin 12)) L := by
  induction L generalizing B with
  | nil => exact G.isForcingSeq_nil _
  | cons hd tail ih =>
    rcases hd with ⟨u, v⟩
    simp only [isForcingList12, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨huB, hvB⟩, huv⟩, hcnt⟩, htail⟩
    have hzf : G.ZeroForces (B : Set (Fin 12)) u v := by
      refine ⟨huB, hvB, huv, fun w huw hwB ↦ ?_⟩
      have hwB' : w ∉ B := fun hm ↦ hwB (Finset.mem_coe.mpr hm)
      by_contra hwv
      have hmem1 : w ∈ (List.finRange 12).filter
          (fun x ↦ decide (G.Adj u x) && decide (x ∉ B)) := by
        simp [huw, hwB']
      have hmem2 : v ∈ (List.finRange 12).filter
          (fun x ↦ decide (G.Adj u x) && decide (x ∉ B)) := by
        simp [huv, hvB]
      have hlen : ((List.finRange 12).filter
          (fun x ↦ decide (G.Adj u x) && decide (x ∉ B))).length = 1 := by
        rwa [← List.countP_eq_length_filter]
      obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp hlen
      rw [hz, List.mem_singleton] at hmem1 hmem2
      exact hwv (hmem1.trans hmem2.symm)
    have hih := ih (insert v B) htail
    intro i
    cases i using Fin.cases with
    | zero =>
      simpa [forcingPrefix_def] using hzf
    | succ j =>
      have hj := hih j
      have hpref : forcingPrefix (B : Set (Fin 12)) ((u, v) :: tail) (j.1 + 1) =
          forcingPrefix ((insert v B : Finset (Fin 12)) : Set (Fin 12)) tail j.1 := by
        ext x
        simp only [mem_forcingPrefix, List.take_succ_cons, List.map_cons, List.mem_cons,
          Finset.coe_insert, Set.mem_insert_iff]
        tauto
      rw [Fin.val_succ, hpref]
      exact hj

/-- Computable single zero forcing step on `Finset (Fin 12)`. -/
def finZStep12 (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (S : Finset (Fin 12)) : Finset (Fin 12) :=
  S ∪ (Finset.univ.filter fun v : Fin 12 ↦
    (List.finRange 12).any fun u ↦
      decide (u ∈ S) && decide (v ∉ S) && decide (G.Adj u v) &&
        ((List.finRange 12).countP (fun w ↦ decide (G.Adj u w) && decide (w ∉ S)) == 1))

private lemma finZStep12_coe (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (S : Finset (Fin 12)) :
    (finZStep12 G S : Set (Fin 12)) = G.zeroForcingStep (S : Set (Fin 12)) := by
  ext v
  simp only [finZStep12, Finset.coe_union, Finset.coe_filter, Finset.mem_univ, true_and,
    Set.mem_union, Set.mem_ofPred_eq, List.any_eq_true, List.mem_finRange, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, mem_zeroForcingStep, zeroForces_iff, Finset.mem_coe]
  refine or_congr Iff.rfl ⟨fun ⟨u, ⟨⟨⟨huS, hvS⟩, huv⟩, hcnt⟩⟩ ↦ ?_,
    fun ⟨u, huS, hvS, huv, huniq⟩ ↦ ?_⟩
  · refine ⟨u, huS, hvS, huv, fun w huw hwS ↦ ?_⟩
    by_contra hwv
    have hmem1 : w ∈ (List.finRange 12).filter
        (fun x ↦ decide (G.Adj u x) && decide (x ∉ S)) := by simp [huw, hwS]
    have hmem2 : v ∈ (List.finRange 12).filter
        (fun x ↦ decide (G.Adj u x) && decide (x ∉ S)) := by simp [huv, hvS]
    have hlen : ((List.finRange 12).filter
        (fun x ↦ decide (G.Adj u x) && decide (x ∉ S))).length = 1 := by
      rwa [← List.countP_eq_length_filter]
    obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp hlen
    rw [hz, List.mem_singleton] at hmem1 hmem2
    exact hwv (hmem1.trans hmem2.symm)
  · refine ⟨u, ⟨⟨⟨huS, hvS⟩, huv⟩, ?_⟩⟩
    rw [List.countP_eq_length_filter]
    have heq : (List.finRange 12).filter
        (fun x ↦ decide (G.Adj u x) && decide (x ∉ S)) = [v] := by
      refine list_eq_singleton_of_nodup_of_iff ((List.nodup_finRange 12).filter _) fun x ↦ ?_
      simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨fun ⟨hux, hxS⟩ ↦ huniq x hux hxS, fun hx ↦ hx ▸ ⟨huv, hvS⟩⟩
    rw [heq, List.length_singleton]

private lemma finZStep12_iterate_coe (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (S : Finset (Fin 12)) (n : ℕ) :
    ((finZStep12 G)^[n] S : Set (Fin 12)) = (G.zeroForcingStep)^[n] (S : Set (Fin 12)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', finZStep12_coe, ih]

/-- Boolean check that no vertex in `S` has a unique uncolored neighbor. -/
def isHalted12 (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (S : Finset (Fin 12)) : Bool :=
  (List.finRange 12).all fun u ↦
    !(decide (u ∈ S) &&
      ((List.finRange 12).countP (fun w ↦ decide (G.Adj u w) && decide (w ∉ S)) == 1))

private lemma finZStep12_fixed_of_isHalted12 (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    {S : Finset (Fin 12)} (h : isHalted12 G S = true) :
    finZStep12 G S = S := by
  ext v
  simp only [finZStep12, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    List.any_eq_true, List.mem_finRange, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    or_iff_left_iff_imp]
  rintro ⟨u, ⟨⟨⟨huS, _⟩, _⟩, hcnt⟩⟩
  simp only [isHalted12, List.all_eq_true, List.mem_finRange, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq] at h
  rcases h u (trivial) with hnotS | hne1
  · exact absurd huS hnotS
  · exact absurd hcnt hne1

private lemma zeroForcingClosure_ne_univ_of_four_steps (G : SimpleGraph (Fin 12))
    [DecidableRel G.Adj] {S₀ : Finset (Fin 12)}
    (hhalt : isHalted12 G ((finZStep12 G)^[4] S₀) = true)
    (hlt : ((finZStep12 G)^[4] S₀).card < 12) :
    ¬ G.IsZeroForcingSet (S₀ : Set (Fin 12)) := by
  intro hzf
  have hstep : finZStep12 G ((finZStep12 G)^[4] S₀) = (finZStep12 G)^[4] S₀ :=
    finZStep12_fixed_of_isHalted12 G hhalt
  have hiter : ∀ n : ℕ, (finZStep12 G)^[n + 4] S₀ = (finZStep12 G)^[4] S₀ := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [Nat.succ_add, Function.iterate_succ_apply', ih, hstep]
  have h12 : (finZStep12 G)^[12] S₀ = (finZStep12 G)^[4] S₀ := hiter 8
  have hcl := hzf
  rw [isZeroForcingSet_iff,
    ← G.zeroForcingStep_iterate_natCard_eq_zeroForcingClosure,
    Nat.card_eq_fintype_card, Fintype.card_fin, ← finZStep12_iterate_coe G S₀ 12, h12] at hcl
  have hcard : ((finZStep12 G)^[4] S₀).card = 12 := by
    rw [← Set.ncard_coe_finset, hcl, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-- `diamondFreeTwelveA` is 3-regular. -/
theorem diamondFreeTwelveA_isRegularOfDegree_three :
    diamondFreeTwelveA.IsRegularOfDegree 3 := by
  have hdeg : ∀ v ∈ List.finRange 12, diamondFreeTwelveA.degree v = 3 := by decide
  intro v; exact hdeg v (List.mem_finRange v)

/-- `diamondFreeTwelveA` is connected. -/
theorem diamondFreeTwelveA_connected : diamondFreeTwelveA.Connected := by
  have h0 : ∀ v ∈ List.finRange 12, diamondFreeTwelveA.Reachable 0 v := by
    intro v _
    fin_cases v <;> dsimp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk]
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : diamondFreeTwelveA.Adj 0 1)).trans
        (Adj.reachable (by decide))
    · exact (Adj.reachable (by decide : diamondFreeTwelveA.Adj 0 1)).trans
        ((Adj.reachable (by decide : diamondFreeTwelveA.Adj 1 3)).trans
          (Adj.reachable (by decide)))
    · exact (Adj.reachable (by decide : diamondFreeTwelveA.Adj 0 1)).trans
        ((Adj.reachable (by decide : diamondFreeTwelveA.Adj 1 3)).trans
          (Adj.reachable (by decide)))
    · exact (Adj.reachable (by decide : diamondFreeTwelveA.Adj 0 7)).trans
        (Adj.reachable (by decide))
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : diamondFreeTwelveA.Adj 0 7)).trans
        (Adj.reachable (by decide))
    · exact (Adj.reachable (by decide : diamondFreeTwelveA.Adj 0 2)).trans
        ((Adj.reachable (by decide : diamondFreeTwelveA.Adj 2 10)).trans
          (Adj.reachable (by decide)))
    · exact (Adj.reachable (by decide : diamondFreeTwelveA.Adj 0 2)).trans
        (Adj.reachable (by decide))
    · exact (Adj.reachable (by decide : diamondFreeTwelveA.Adj 0 2)).trans
        ((Adj.reachable (by decide : diamondFreeTwelveA.Adj 2 10)).trans
          (Adj.reachable (by decide)))
  exact Connected.mk fun u v ↦
    (h0 u (List.mem_finRange u)).symm.trans (h0 v (List.mem_finRange v))

/-- `diamondFreeTwelveA` is claw-free. -/
theorem diamondFreeTwelveA_isClawFree : diamondFreeTwelveA.IsClawFree :=
  isClawFree_of_isClawFree12 diamondFreeTwelveA (by decide)

/-- `diamondFreeTwelveA` is diamond-free. -/
theorem diamondFreeTwelveA_isDiamondFree : IsDiamondFree diamondFreeTwelveA :=
  isDiamondFree_of_isDiamondFree12 diamondFreeTwelveA (by decide)

/-- `diamondFreeTwelveA` has zero forcing number `4`. -/
theorem diamondFreeTwelveA_zeroForcingNumber_eq_four :
    diamondFreeTwelveA.zeroForcingNumber = 4 := by
  refine le_antisymm ?_ ?_
  · let B0 : Finset (Fin 12) := {0, 1, 2, 5}
    let L : List (Fin 12 × Fin 12) :=
      [(0, 7), (1, 3), (2, 10), (3, 4), (4, 8), (7, 6), (6, 9), (9, 11)]
    have hL : diamondFreeTwelveA.IsForcingSeq (B0 : Set (Fin 12)) L :=
      isForcingSeq_of_isForcingList12 diamondFreeTwelveA B0 L (by decide)
    have huniv : (B0 : Set (Fin 12)) ∪ {v | v ∈ L.map Prod.snd} = Set.univ := by
      ext v; fin_cases v <;> simp [B0, L]
    have hB_card : (B0 : Set (Fin 12)).ncard = 4 := by
      rw [Set.ncard_coe_finset]; decide
    exact (diamondFreeTwelveA.zeroForcingNumber_le_of_isZeroForcingSet
      (isZeroForcingSet_of_isForcingSeq hL huniv)).trans_eq hB_card
  · rw [le_zeroForcingNumber_iff]
    intro B hB
    by_contra hlt
    obtain ⟨u, v, huv, rfl⟩ := exists_closedNeighbor_erase_of_isZeroForcingSet_of_ncard_le_three
      diamondFreeTwelveA_isRegularOfDegree_three (by decide) hB (by omega)
    have hcheck : ∀ a ∈ List.finRange 12, ∀ b ∈ List.finRange 12,
        diamondFreeTwelveA.Adj a b →
        isHalted12 diamondFreeTwelveA ((finZStep12 diamondFreeTwelveA)^[4]
          ((insert a (diamondFreeTwelveA.neighborFinset a)).erase b)) = true ∧
        ((finZStep12 diamondFreeTwelveA)^[4]
          ((insert a (diamondFreeTwelveA.neighborFinset a)).erase b)).card < 12 := by decide
    have hc := hcheck u (List.mem_finRange u) v (List.mem_finRange v) huv
    exact zeroForcingClosure_ne_univ_of_four_steps diamondFreeTwelveA hc.1 hc.2 hB

/-- `diamondFreeTwelveA` has independence number `4`. -/
theorem diamondFreeTwelveA_indepNum_eq_four : diamondFreeTwelveA.indepNum = 4 := by
  have hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g diamondFreeTwelveA) :=
    ⟨fun e ↦ by simpa using Fintype.card_congr e.toEquiv⟩
  rw [indepNum_eq_card_div_three_of_isDiamondFree diamondFreeTwelveA_connected
    diamondFreeTwelveA_isClawFree diamondFreeTwelveA_isRegularOfDegree_three
    diamondFreeTwelveA_isDiamondFree hnk4, Fintype.card_fin]

/-- `diamondFreeTwelveB` is 3-regular. -/
theorem diamondFreeTwelveB_isRegularOfDegree_three :
    diamondFreeTwelveB.IsRegularOfDegree 3 := by
  have hdeg : ∀ v ∈ List.finRange 12, diamondFreeTwelveB.degree v = 3 := by decide
  intro v; exact hdeg v (List.mem_finRange v)

/-- `diamondFreeTwelveB` is connected. -/
theorem diamondFreeTwelveB_connected : diamondFreeTwelveB.Connected := by
  have h0 : ∀ v ∈ List.finRange 12, diamondFreeTwelveB.Reachable 0 v := by
    intro v _
    fin_cases v <;> dsimp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk]
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : diamondFreeTwelveB.Adj 0 1)).trans
        (Adj.reachable (by decide))
    · exact (Adj.reachable (by decide : diamondFreeTwelveB.Adj 0 1)).trans
        ((Adj.reachable (by decide : diamondFreeTwelveB.Adj 1 3)).trans
          (Adj.reachable (by decide)))
    · exact (Adj.reachable (by decide : diamondFreeTwelveB.Adj 0 2)).trans
        (Adj.reachable (by decide))
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : diamondFreeTwelveB.Adj 0 6)).trans
        (Adj.reachable (by decide))
    · exact (Adj.reachable (by decide : diamondFreeTwelveB.Adj 0 6)).trans
        (Adj.reachable (by decide))
    · exact (Adj.reachable (by decide : diamondFreeTwelveB.Adj 0 6)).trans
        ((Adj.reachable (by decide : diamondFreeTwelveB.Adj 6 7)).trans
          ((Adj.reachable (by decide : diamondFreeTwelveB.Adj 7 10)).trans
            (Adj.reachable (by decide))))
    · exact (Adj.reachable (by decide : diamondFreeTwelveB.Adj 0 6)).trans
        ((Adj.reachable (by decide : diamondFreeTwelveB.Adj 6 7)).trans
          (Adj.reachable (by decide)))
    · exact (Adj.reachable (by decide : diamondFreeTwelveB.Adj 0 6)).trans
        ((Adj.reachable (by decide : diamondFreeTwelveB.Adj 6 8)).trans
          (Adj.reachable (by decide)))
  exact Connected.mk fun u v ↦
    (h0 u (List.mem_finRange u)).symm.trans (h0 v (List.mem_finRange v))

/-- `diamondFreeTwelveB` is claw-free. -/
theorem diamondFreeTwelveB_isClawFree : diamondFreeTwelveB.IsClawFree :=
  isClawFree_of_isClawFree12 diamondFreeTwelveB (by decide)

/-- `diamondFreeTwelveB` is diamond-free. -/
theorem diamondFreeTwelveB_isDiamondFree : IsDiamondFree diamondFreeTwelveB :=
  isDiamondFree_of_isDiamondFree12 diamondFreeTwelveB (by decide)

/-- `diamondFreeTwelveB` has zero forcing number `4`. -/
theorem diamondFreeTwelveB_zeroForcingNumber_eq_four :
    diamondFreeTwelveB.zeroForcingNumber = 4 := by
  refine le_antisymm ?_ ?_
  · let B0 : Finset (Fin 12) := {0, 1, 2, 10}
    let L : List (Fin 12 × Fin 12) :=
      [(0, 6), (1, 3), (2, 5), (3, 4), (4, 9), (9, 11), (10, 7), (7, 8)]
    have hL : diamondFreeTwelveB.IsForcingSeq (B0 : Set (Fin 12)) L :=
      isForcingSeq_of_isForcingList12 diamondFreeTwelveB B0 L (by decide)
    have huniv : (B0 : Set (Fin 12)) ∪ {v | v ∈ L.map Prod.snd} = Set.univ := by
      ext v; fin_cases v <;> simp [B0, L]
    have hB_card : (B0 : Set (Fin 12)).ncard = 4 := by
      rw [Set.ncard_coe_finset]; decide
    exact (diamondFreeTwelveB.zeroForcingNumber_le_of_isZeroForcingSet
      (isZeroForcingSet_of_isForcingSeq hL huniv)).trans_eq hB_card
  · rw [le_zeroForcingNumber_iff]
    intro B hB
    by_contra hlt
    obtain ⟨u, v, huv, rfl⟩ := exists_closedNeighbor_erase_of_isZeroForcingSet_of_ncard_le_three
      diamondFreeTwelveB_isRegularOfDegree_three (by decide) hB (by omega)
    have hcheck : ∀ a ∈ List.finRange 12, ∀ b ∈ List.finRange 12,
        diamondFreeTwelveB.Adj a b →
        isHalted12 diamondFreeTwelveB ((finZStep12 diamondFreeTwelveB)^[4]
          ((insert a (diamondFreeTwelveB.neighborFinset a)).erase b)) = true ∧
        ((finZStep12 diamondFreeTwelveB)^[4]
          ((insert a (diamondFreeTwelveB.neighborFinset a)).erase b)).card < 12 := by decide
    have hc := hcheck u (List.mem_finRange u) v (List.mem_finRange v) huv
    exact zeroForcingClosure_ne_univ_of_four_steps diamondFreeTwelveB hc.1 hc.2 hB

/-- `diamondFreeTwelveB` has independence number `4`. -/
theorem diamondFreeTwelveB_indepNum_eq_four : diamondFreeTwelveB.indepNum = 4 := by
  have hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g diamondFreeTwelveB) :=
    ⟨fun e ↦ by simpa using Fintype.card_congr e.toEquiv⟩
  rw [indepNum_eq_card_div_three_of_isDiamondFree diamondFreeTwelveB_connected
    diamondFreeTwelveB_isClawFree diamondFreeTwelveB_isRegularOfDegree_three
    diamondFreeTwelveB_isDiamondFree hnk4, Fintype.card_fin]

end Remark22Graphs

section Remark22Classification

/-- **Remark 2.2 (`\label{Cubictriangle12}`, lines 468–470)**: every finite connected claw-free
cubic diamond-free graph `G` on `12` vertices is isomorphic to `diamondFreeTwelveA` or
`diamondFreeTwelveB`, and satisfies `G.zeroForcingNumber = 4` and `G.indepNum = 4`. -/
theorem exists_iso_diamondFreeTwelve_of_card_eq_twelve {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hdiam : IsDiamondFree G) (hcard : Fintype.card V = 12) :
    (Nonempty (G ≃g diamondFreeTwelveA) ∨ Nonempty (G ≃g diamondFreeTwelveB)) ∧
      G.zeroForcingNumber = 4 ∧ G.indepNum = 4 := by
  classical
  have hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G) :=
    ⟨fun e ↦ by have := Fintype.card_congr e.toEquiv; simp [hcard] at this⟩
  have hD : diamondUnitCount G = 0 := diamondUnitCount_eq_zero_of_isDiamondFree hdiam
  have hT : triangleUnitCount G = 4 := by
    have hc := (isDiamondFree_of_diamondUnitCount_eq_zero hconn hclaw hcubic hnk4 hD).2
    omega
  have hD_empty : diamondUnits G = ∅ :=
    Finset.card_eq_zero.mp (by simpa [diamondUnitCount_def] using hD)
  have hdisj_all := pairwiseDisjoint_units hconn hclaw hcubic hnk4
  have huniv_all : (triangleUnits G).biUnion id = Finset.univ := by
    have hbi := biUnion_units_eq_univ hconn hclaw hcubic hnk4
    rw [hD_empty] at hbi
    simpa using hbi
  let eT : Fin 4 ≃ triangleUnits G :=
    ((triangleUnits G).equivFinOfCardEq (by simpa [triangleUnitCount_def] using hT)).symm
  let T : Fin 4 → Finset V := fun i ↦ (eT i).1
  have hT_unit : ∀ i : Fin 4, IsTriangleUnit G (T i) :=
    fun i ↦ (mem_triangleUnits_iff G (T i)).mp (eT i).2
  have hT_inj : Function.Injective T := fun i j h ↦ eT.injective (Subtype.ext h)
  have hT_disj : ∀ {i j : Fin 4}, i ≠ j → Disjoint (T i) (T j) := fun {i j} hij ↦
    hdisj_all (Finset.mem_coe.mpr (Finset.mem_union_left _ (eT i).2))
      (Finset.mem_coe.mpr (Finset.mem_union_left _ (eT j).2)) (fun h ↦ hij (hT_inj h))
  have hT_cov : ∀ x : V, ∃! i : Fin 4, x ∈ T i := by
    intro x
    have hx : x ∈ (triangleUnits G).biUnion id := by rw [huniv_all]; exact Finset.mem_univ x
    obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.mp hx
    refine ⟨eT.symm ⟨t, ht⟩, by simpa [T] using hxt, fun j hj ↦ ?_⟩
    by_contra hji
    exact Finset.disjoint_left.mp (hT_disj hji) hj (by simpa [T] using hxt)
  have hex_ext : ∀ (i : Fin 4) {x : V}, x ∈ T i → ∃! y : V, G.Adj x y ∧ y ∉ T i := by
    intro i x hx
    have hsub : (T i).erase x ⊆ G.neighborFinset x := by
      intro w hw
      rw [Finset.mem_erase] at hw
      rw [mem_neighborFinset]
      exact (hT_unit i).1.isClique hx hw.2 hw.1.symm
    have hcard1 : (G.neighborFinset x \ (T i).erase x).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, card_neighborFinset_eq_degree, hcubic x,
        Finset.card_erase_of_mem hx, (hT_unit i).card_eq]
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
    have hym : y ∈ G.neighborFinset x \ (T i).erase x := by rw [hy]; simp
    rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_erase, not_and] at hym
    have hy_not : y ∉ T i := fun hyT ↦ hym.2 (G.ne_of_adj hym.1).symm hyT
    refine ⟨y, ⟨hym.1, hy_not⟩, fun y' ⟨hy'1, hy'2⟩ ↦ ?_⟩
    have hm' : y' ∈ G.neighborFinset x \ (T i).erase x := by
      rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_erase]
      exact ⟨hy'1, fun h ↦ hy'2 h.2⟩
    rw [hy, Finset.mem_singleton] at hm'
    exact hm'
  let idxOf : V → Fin 4 := fun x ↦ Classical.choose (hT_cov x)
  have hmem_idxOf : ∀ x : V, x ∈ T (idxOf x) := fun x ↦ (Classical.choose_spec (hT_cov x)).1
  have heq_idxOf : ∀ {i : Fin 4} {x : V}, x ∈ T i → idxOf x = i :=
    fun {i x} hx ↦ ((Classical.choose_spec (hT_cov x)).2 i hx).symm
  let extNbr : V → V := fun x ↦ Classical.choose (hex_ext (idxOf x) (hmem_idxOf x))
  have hext_adj : ∀ x : V, G.Adj x (extNbr x) :=
    fun x ↦ (Classical.choose_spec (hex_ext (idxOf x) (hmem_idxOf x))).1.1
  have hext_notMem : ∀ x : V, extNbr x ∉ T (idxOf x) :=
    fun x ↦ (Classical.choose_spec (hex_ext (idxOf x) (hmem_idxOf x))).1.2
  have hext_uniq : ∀ {x y : V}, G.Adj x y → y ∉ T (idxOf x) → y = extNbr x :=
    fun {x y} hadj hnot ↦
      (Classical.choose_spec (hex_ext (idxOf x) (hmem_idxOf x))).2 y ⟨hadj, hnot⟩
  have hext_invol : ∀ x : V, extNbr (extNbr x) = x := by
    intro x
    have hx_not : x ∉ T (idxOf (extNbr x)) := fun hx ↦
      hext_notMem x ((heq_idxOf hx).symm ▸ hmem_idxOf (extNbr x))
    exact (hext_uniq (hext_adj x).symm hx_not).symm
  let extIdx : V → Fin 4 := fun x ↦ idxOf (extNbr x)
  have hextIdx_ne : ∀ x : V, extIdx x ≠ idxOf x := fun x h ↦
    hext_notMem x (h ▸ hmem_idxOf (extNbr x))
  let M : Fin 4 → Fin 4 → ℕ := fun i j ↦ ((T i).filter fun x ↦ extIdx x = j).card
  have hM_diag : ∀ i : Fin 4, M i i = 0 := by
    intro i
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    have hidx : idxOf x = i := heq_idxOf hx
    exact hidx ▸ hextIdx_ne x
  have hM_symm : ∀ i j : Fin 4, M i j = M j i := by
    intro i j
    refine Finset.card_bij (fun x _ ↦ extNbr x) (fun x hx ↦ ?_)
      (fun x₁ _ x₂ _ h ↦ by rw [← hext_invol x₁, ← hext_invol x₂, h]) (fun y hy ↦ ?_)
    · rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.2 ▸ hmem_idxOf (extNbr x), by simp [extIdx, hext_invol, heq_idxOf hx.1]⟩
    · rw [Finset.mem_filter] at hy
      refine ⟨extNbr y, Finset.mem_filter.mpr ⟨hy.2 ▸ hmem_idxOf (extNbr y), ?_⟩, hext_invol y⟩
      simp [extIdx, hext_invol, heq_idxOf hy.1]
  have hM_sum : ∀ i : Fin 4, ∑ j : Fin 4, M i j = 3 := by
    intro i
    have hpart : (T i).card = ∑ j : Fin 4, ((T i).filter fun x ↦ extIdx x = j).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp
      · intro j₁ _ j₂ _ hne
        exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
    rw [← hpart, (hT_unit i).card_eq]
  have hM_le_two : ∀ i j : Fin 4, M i j ≤ 2 := by
    intro i j
    by_contra hgt
    have hle3 : M i j ≤ (T i).card := Finset.card_filter_le _ _
    rw [(hT_unit i).card_eq] at hle3
    have h3 : M i j = 3 := by omega
    have hij : i ≠ j := fun h ↦ by subst h; have := hM_diag i; omega
    have hall_j : ∀ x ∈ T i, extIdx x = j := by
      have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ (T i))
        (by change ((T i).card) ≤ M i j; rw [(hT_unit i).card_eq, h3])
      intro x hx; rw [← heq] at hx; exact (Finset.mem_filter.mp hx).2
    have hMji : M j i = 3 := by rw [hM_symm, h3]
    have hall_i : ∀ y ∈ T j, extIdx y = i := by
      have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ (T j))
        (by change ((T j).card) ≤ M j i; rw [(hT_unit j).card_eq, hMji])
      intro y hy; rw [← heq] at hy; exact (Finset.mem_filter.mp hy).2
    let S : Finset V := T i ∪ T j
    have hclosed : ∀ u ∈ S, ∀ w, G.Adj u w → w ∈ S := by
      intro u hu w huw
      simp only [S, Finset.mem_union] at hu ⊢
      rcases hu with hui | huj
      · by_cases hwT : w ∈ T i
        · exact Or.inl hwT
        · have hweq : w = extNbr u := hext_uniq huw ((heq_idxOf hui).symm ▸ hwT)
          right; rw [hweq, ← hall_j u hui]; exact hmem_idxOf (extNbr u)
      · by_cases hwT : w ∈ T j
        · exact Or.inr hwT
        · have hweq : w = extNbr u := hext_uniq huw ((heq_idxOf huj).symm ▸ hwT)
          left; rw [hweq, ← hall_i u huj]; exact hmem_idxOf (extNbr u)
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by rw [(hT_unit i).card_eq]; omega)
    have huniv : S = Finset.univ :=
      eq_univ_of_closed_neighbors_aux hconn (Finset.mem_union_left _ hu₀) hclosed
    have hS6 : S.card = 6 := by
      rw [Finset.card_union_of_disjoint (hT_disj hij), (hT_unit i).card_eq, (hT_unit j).card_eq]
    rw [← Finset.card_univ, ← huniv, hS6] at hcard
    omega
  have hadj_same_tri : ∀ {i : Fin 4} {x y : V}, x ∈ T i → y ∈ T i → x ≠ y → G.Adj x y :=
    fun {i _ _} hx hy hxy ↦ (hT_unit i).1.isClique hx hy hxy
  have hnadj_diff_tri : ∀ {i j : Fin 4} {x y : V},
      i ≠ j → x ∈ T i → y ∈ T j → G.Adj x y → y = extNbr x := by
    intro i j x y hij hx hy hadj
    refine hext_uniq hadj fun hyi ↦ ?_
    rw [heq_idxOf hx] at hyi
    exact Finset.disjoint_left.mp (hT_disj hij) hyi hy
  have hiso : Nonempty (G ≃g diamondFreeTwelveA) ∨ Nonempty (G ≃g diamondFreeTwelveB) := by
    by_cases hcase1 : ∀ i j : Fin 4, M i j ≤ 1
    · left
      have hM_one : ∀ i j : Fin 4, i ≠ j → M i j = 1 := by
        intro i j hij
        have hs := hM_sum i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hM_diag i, zero_add] at hs
        have hsum_le : ∑ k ∈ Finset.univ.erase i, M i k ≤ 3 := by
          calc ∑ k ∈ Finset.univ.erase i, M i k ≤ ∑ _k ∈ Finset.univ.erase i, 1 :=
                Finset.sum_le_sum fun k _ ↦ hcase1 i k
            _ = 3 := by simp
        by_contra hne1
        have h0 : M i j = 0 := by have := hcase1 i j; omega
        have hlt : ∑ k ∈ Finset.univ.erase i, M i k <
            ∑ _k ∈ Finset.univ.erase i, 1 :=
          Finset.sum_lt_sum (fun k _ ↦ hcase1 i k)
            ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩, by omega⟩
        simp at hlt; omega
      have hex_v : ∀ i j : Fin 4, ∃ x : V, i ≠ j → x ∈ T i ∧ extIdx x = j := by
        intro i j
        by_cases hij : i ≠ j
        · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hM_one i j hij)
          refine ⟨x, fun _ ↦ ?_⟩
          have hm : x ∈ (T i).filter fun w ↦ extIdx w = j := by rw [hx]; simp
          exact Finset.mem_filter.mp hm
        · obtain ⟨x, _⟩ := Finset.card_pos.mp (by rw [(hT_unit i).card_eq]; omega)
          exact ⟨x, fun h ↦ absurd h hij⟩
      let vAB : Fin 4 → Fin 4 → V := fun i j ↦ Classical.choose (hex_v i j)
      have hvAB_mem : ∀ {i j : Fin 4}, i ≠ j → vAB i j ∈ T i ∧ extIdx (vAB i j) = j :=
        fun {i j} hij ↦ Classical.choose_spec (hex_v i j) hij
      have hvAB_uniq : ∀ {i j : Fin 4}, i ≠ j →
          ∀ {x : V}, x ∈ T i → extIdx x = j → x = vAB i j := by
        intro i j hij x hx1 hx2
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (hM_one i j hij)
        have hm1 : x ∈ (T i).filter fun w ↦ extIdx w = j := Finset.mem_filter.mpr ⟨hx1, hx2⟩
        have hm2 : vAB i j ∈ (T i).filter fun w ↦ extIdx w = j :=
          Finset.mem_filter.mpr (hvAB_mem hij)
        rw [hy, Finset.mem_singleton] at hm1 hm2
        exact hm1.trans hm2.symm
      have hvAB_ext : ∀ {i j : Fin 4}, i ≠ j → extNbr (vAB i j) = vAB j i := by
        intro i j hij
        refine hvAB_uniq hij.symm ?_ ?_
        · have hidx : idxOf (extNbr (vAB i j)) = j := (hvAB_mem hij).2
          exact Eq.subst (motive := fun k ↦ extNbr (vAB i j) ∈ T k) hidx
            (hmem_idxOf (extNbr (vAB i j)))
        · simp [extIdx, hext_invol, heq_idxOf (hvAB_mem hij).1]
      have hvAB_inj : ∀ {i j₁ j₂ : Fin 4}, i ≠ j₁ → i ≠ j₂ →
          vAB i j₁ = vAB i j₂ → j₁ = j₂ := by
        intro i j₁ j₂ h1 h2 heq
        rw [← (hvAB_mem h1).2, ← (hvAB_mem h2).2, heq]
      let φRow : Fin 12 → Fin 4 := ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3]
      let φCol : Fin 12 → Fin 4 := ![2, 1, 3, 0, 2, 3, 3, 0, 1, 2, 0, 1]
      have hrc_ne : ∀ p ∈ List.finRange 12, φRow p ≠ φCol p := by decide
      have hadj_rc : ∀ p ∈ List.finRange 12, ∀ q ∈ List.finRange 12,
          diamondFreeTwelveA.Adj p q ↔
            (φRow p = φRow q ∧ φCol p ≠ φCol q) ∨
              (φRow p = φCol q ∧ φCol p = φRow q) := by decide
      have hrc_inj : ∀ p ∈ List.finRange 12, ∀ q ∈ List.finRange 12,
          φRow p = φRow q → φCol p = φCol q → p = q := by decide
      let φ : Fin 12 → V := fun p ↦ vAB (φRow p) (φCol p)
      have hφ_mem : ∀ p : Fin 12, φ p ∈ T (φRow p) :=
        fun p ↦ (hvAB_mem (hrc_ne p (List.mem_finRange p))).1
      have hφ_inj : Function.Injective φ := by
        intro p q heq
        have hr : φRow p = φRow q := by
          have hp := heq_idxOf (hφ_mem p)
          have hq := heq_idxOf (hφ_mem q)
          rw [heq] at hp
          exact hp.symm.trans hq
        have hc : φCol p = φCol q := by
          have h1 := hrc_ne p (List.mem_finRange p)
          have h2 : φRow p ≠ φCol q := hr ▸ hrc_ne q (List.mem_finRange q)
          have heq' : vAB (φRow p) (φCol p) = vAB (φRow p) (φCol q) := by
            simpa [φ, hr] using heq
          exact hvAB_inj h1 h2 heq'
        exact hrc_inj p (List.mem_finRange p) q (List.mem_finRange q) hr hc
      have hφ_bij : Function.Bijective φ :=
        (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by simp [hcard]⟩
      refine ⟨(Iso.symm
        { toEquiv := Equiv.ofBijective φ hφ_bij
          map_rel_iff' := by
            intro p q
            simp only [Equiv.ofBijective_apply]
            rw [hadj_rc p (List.mem_finRange p) q (List.mem_finRange q)]
            refine ⟨fun hadj ↦ ?_, fun h ↦ ?_⟩
            · by_cases hr : φRow p = φRow q
              · left
                refine ⟨hr, fun hc ↦ G.loopless.irrefl (φ p) ?_⟩
                have hpq : φ p = φ q := by dsimp only [φ]; rw [hr, hc]
                rwa [← hpq] at hadj
              · right
                have heq := hnadj_diff_tri hr (hφ_mem p) (hφ_mem q) hadj
                dsimp only [φ] at heq
                rw [hvAB_ext (hrc_ne p (List.mem_finRange p))] at heq
                have h1 : φRow q = φCol p := by
                  have hq := heq_idxOf (hφ_mem q)
                  have hp' := heq_idxOf (hvAB_mem (hrc_ne p (List.mem_finRange p)).symm).1
                  dsimp only [φ] at hq
                  rw [heq] at hq
                  exact hq.symm.trans hp'
                have h2 : φCol q = φRow p := by
                  have heq' : vAB (φCol p) (φCol q) = vAB (φCol p) (φRow p) := by
                    rwa [h1] at heq
                  exact hvAB_inj (h1 ▸ hrc_ne q (List.mem_finRange q))
                    (hrc_ne p (List.mem_finRange p)).symm heq'
                exact ⟨h2.symm, h1.symm⟩
            · rcases h with ⟨hr, hc⟩ | ⟨h1, h2⟩
              · exact hadj_same_tri (hφ_mem p) (hr ▸ hφ_mem q)
                  (fun heq ↦ hc (by
                    have heq' : vAB (φRow p) (φCol p) = vAB (φRow p) (φCol q) := by
                      simpa [φ, hr] using heq
                    exact hvAB_inj (hrc_ne p (List.mem_finRange p))
                      (hr ▸ hrc_ne q (List.mem_finRange q)) heq'))
              · have hext := hext_adj (φ p)
                have hpartner : extNbr (φ p) = φ q := by
                  dsimp only [φ]
                  rw [hvAB_ext (hrc_ne p (List.mem_finRange p)), h1, h2]
                rwa [hpartner] at hext })⟩
    · right
      push Not at hcase1
      obtain ⟨i₀, j₀, hM_gt⟩ := hcase1
      have hM_eq2 : M i₀ j₀ = 2 := by have := hM_le_two i₀ j₀; omega
      have hij₀ : i₀ ≠ j₀ := fun h ↦ by subst h; have := hM_diag i₀; omega
      have hrem_card : (Finset.univ \ ({i₀, j₀} : Finset (Fin 4))).card = 2 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_pair hij₀]
      obtain ⟨a₀, b₀, hab₀, hrem_eq⟩ := Finset.card_eq_two.mp hrem_card
      have ha_ne : a₀ ≠ i₀ ∧ a₀ ≠ j₀ := by
        have hm : a₀ ∈ Finset.univ \ ({i₀, j₀} : Finset (Fin 4)) := by rw [hrem_eq]; simp
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and, not_or] at hm
        exact hm
      have hb_ne : b₀ ≠ i₀ ∧ b₀ ≠ j₀ := by
        have hm : b₀ ∈ Finset.univ \ ({i₀, j₀} : Finset (Fin 4)) := by rw [hrem_eq]; simp
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and, not_or] at hm
        exact hm
      have huniv4 : ∀ z : Fin 4, z = i₀ ∨ z = j₀ ∨ z = a₀ ∨ z = b₀ := by
        intro z
        by_cases hz : z ∈ ({i₀, j₀} : Finset (Fin 4))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hz; tauto
        · have hm : z ∈ Finset.univ \ ({i₀, j₀} : Finset (Fin 4)) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩
          rw [hrem_eq] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm; tauto
      have hsum_four : ∀ r : Fin 4, M r i₀ + M r j₀ + M r a₀ + M r b₀ = 3 := by
        intro r
        have hs := hM_sum r
        have heq4 : (Finset.univ : Finset (Fin 4)) = {i₀, j₀, a₀, b₀} := by
          ext z; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          exact huniv4 z
        rw [heq4, Finset.sum_insert (by simp [hij₀, ha_ne.1.symm, hb_ne.1.symm]),
          Finset.sum_insert (by simp [ha_ne.2.symm, hb_ne.2.symm]),
          Finset.sum_insert (by simp [hab₀]), Finset.sum_singleton] at hs
        omega
      have hi₀_rem : M i₀ a₀ + M i₀ b₀ = 1 := by
        have := hsum_four i₀; rw [hM_diag i₀, hM_eq2] at this; omega
      obtain ⟨k₀, l₀, hkl₀, hki₀, hkj₀, hli₀, hlj₀, hMik, hMil⟩ :
          ∃ k₀ l₀ : Fin 4, k₀ ≠ l₀ ∧ k₀ ≠ i₀ ∧ k₀ ≠ j₀ ∧ l₀ ≠ i₀ ∧ l₀ ≠ j₀ ∧
            M i₀ k₀ = 1 ∧ M i₀ l₀ = 0 := by
        by_cases h1 : M i₀ a₀ = 1
        · exact ⟨a₀, b₀, hab₀, ha_ne.1, ha_ne.2, hb_ne.1, hb_ne.2, h1, by omega⟩
        · exact ⟨b₀, a₀, hab₀.symm, hb_ne.1, hb_ne.2, ha_ne.1, ha_ne.2, by omega, by omega⟩
      have huniv4' : ∀ z : Fin 4, z = i₀ ∨ z = j₀ ∨ z = k₀ ∨ z = l₀ := by
        intro z; rcases huniv4 z with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · by_cases hka : k₀ = a₀
          · subst hka; exact Or.inr (Or.inr (Or.inl h))
          · have hlb : l₀ = a₀ := by
              rcases huniv4 l₀ with h1 | h1 | h1 | h1
              · exact absurd h1 hli₀
              · exact absurd h1 hlj₀
              · exact h1
              · exfalso; apply hkl₀
                rcases huniv4 k₀ with h2 | h2 | h2 | h2
                · exact absurd h2 hki₀
                · exact absurd h2 hkj₀
                · exact absurd h2 hka
                · exact h2.trans h1.symm
            subst hlb; exact Or.inr (Or.inr (Or.inr h))
        · by_cases hkb : k₀ = b₀
          · subst hkb; exact Or.inr (Or.inr (Or.inl h))
          · have hla : l₀ = b₀ := by
              rcases huniv4 l₀ with h1 | h1 | h1 | h1
              · exact absurd h1 hli₀
              · exact absurd h1 hlj₀
              · exfalso; apply hkl₀
                rcases huniv4 k₀ with h2 | h2 | h2 | h2
                · exact absurd h2 hki₀
                · exact absurd h2 hkj₀
                · exact h2.trans h1.symm
                · exact absurd h2 hkb
              · exact h1
            subst hla; exact Or.inr (Or.inr (Or.inr h))
      have hsum_four' : ∀ r : Fin 4, M r i₀ + M r j₀ + M r k₀ + M r l₀ = 3 := by
        intro r
        have hs := hM_sum r
        have heq4 : (Finset.univ : Finset (Fin 4)) = {i₀, j₀, k₀, l₀} := by
          ext z; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          exact huniv4' z
        rw [heq4, Finset.sum_insert (by simp [hij₀, hki₀.symm, hli₀.symm]),
          Finset.sum_insert (by simp [hkj₀.symm, hlj₀.symm]),
          Finset.sum_insert (by simp [hkl₀]), Finset.sum_singleton] at hs
        omega
      have hj₀_rem : M j₀ k₀ + M j₀ l₀ = 1 := by
        have := hsum_four' j₀; rw [hM_symm j₀ i₀, hM_eq2, hM_diag j₀] at this; omega
      have hMjk : M j₀ k₀ = 0 := by
        by_contra hne
        have h1 : M j₀ k₀ = 1 := by omega
        have h0 : M j₀ l₀ = 0 := by omega
        have hsl := hsum_four' l₀
        rw [hM_symm l₀ i₀, hMil, hM_symm l₀ j₀, h0, hM_diag l₀] at hsl
        have hle := hM_le_two l₀ k₀
        omega
      have hMjl : M j₀ l₀ = 1 := by omega
      obtain ⟨v0, hv0_eq⟩ := Finset.card_eq_one.mp hMik
      have hv0_mem : v0 ∈ T i₀ ∧ extIdx v0 = k₀ := by
        have hm : v0 ∈ (T i₀).filter fun x ↦ extIdx x = k₀ := by rw [hv0_eq]; simp
        exact Finset.mem_filter.mp hm
      let v6 : V := extNbr v0
      have hv6_mem : v6 ∈ T k₀ ∧ extIdx v6 = i₀ :=
        ⟨hv0_mem.2 ▸ hmem_idxOf (extNbr v0), by simp [v6, extIdx, hext_invol, heq_idxOf hv0_mem.1]⟩
      obtain ⟨v4, hv4_eq⟩ := Finset.card_eq_one.mp hMjl
      have hv4_mem : v4 ∈ T j₀ ∧ extIdx v4 = l₀ := by
        have hm : v4 ∈ (T j₀).filter fun x ↦ extIdx x = l₀ := by rw [hv4_eq]; simp
        exact Finset.mem_filter.mp hm
      let v9 : V := extNbr v4
      have hv9_mem : v9 ∈ T l₀ ∧ extIdx v9 = j₀ :=
        ⟨hv4_mem.2 ▸ hmem_idxOf (extNbr v4), by simp [v9, extIdx, hext_invol, heq_idxOf hv4_mem.1]⟩
      have hTi_er : ((T i₀).erase v0).card = 2 := by
        rw [Finset.card_erase_of_mem hv0_mem.1, (hT_unit i₀).card_eq]
      obtain ⟨v1, v2, hv12, hTi_er_eq⟩ := Finset.card_eq_two.mp hTi_er
      have hv1_mem : v1 ∈ T i₀ ∧ v1 ≠ v0 := by
        have hm : v1 ∈ (T i₀).erase v0 := by rw [hTi_er_eq]; simp
        exact ⟨(Finset.mem_erase.mp hm).2, (Finset.mem_erase.mp hm).1⟩
      have hv2_mem : v2 ∈ T i₀ ∧ v2 ≠ v0 := by
        have hm : v2 ∈ (T i₀).erase v0 := by rw [hTi_er_eq]; simp
        exact ⟨(Finset.mem_erase.mp hm).2, (Finset.mem_erase.mp hm).1⟩
      have hv1_extIdx : extIdx v1 = j₀ := by
        rcases huniv4' (extIdx v1) with h | h | h | h
        · exact absurd h (heq_idxOf hv1_mem.1 ▸ hextIdx_ne v1)
        · exact h
        · exfalso; apply hv1_mem.2
          have hm : v1 ∈ (T i₀).filter fun x ↦ extIdx x = k₀ := Finset.mem_filter.mpr ⟨hv1_mem.1, h⟩
          rw [hv0_eq, Finset.mem_singleton] at hm; exact hm
        · exfalso
          have hm : v1 ∈ (T i₀).filter fun x ↦ extIdx x = l₀ := Finset.mem_filter.mpr ⟨hv1_mem.1, h⟩
          have hpos := Finset.card_pos.mpr ⟨v1, hm⟩
          change 0 < M i₀ l₀ at hpos; omega
      have hv2_extIdx : extIdx v2 = j₀ := by
        rcases huniv4' (extIdx v2) with h | h | h | h
        · exact absurd h (heq_idxOf hv2_mem.1 ▸ hextIdx_ne v2)
        · exact h
        · exfalso; apply hv2_mem.2
          have hm : v2 ∈ (T i₀).filter fun x ↦ extIdx x = k₀ := Finset.mem_filter.mpr ⟨hv2_mem.1, h⟩
          rw [hv0_eq, Finset.mem_singleton] at hm; exact hm
        · exfalso
          have hm : v2 ∈ (T i₀).filter fun x ↦ extIdx x = l₀ := Finset.mem_filter.mpr ⟨hv2_mem.1, h⟩
          have hpos := Finset.card_pos.mpr ⟨v2, hm⟩
          change 0 < M i₀ l₀ at hpos; omega
      let v3 : V := extNbr v1
      let v5 : V := extNbr v2
      have hv3_mem : v3 ∈ T j₀ ∧ extIdx v3 = i₀ :=
        ⟨hv1_extIdx ▸ hmem_idxOf (extNbr v1), by simp [v3, extIdx, hext_invol, heq_idxOf hv1_mem.1]⟩
      have hv5_mem : v5 ∈ T j₀ ∧ extIdx v5 = i₀ :=
        ⟨hv2_extIdx ▸ hmem_idxOf (extNbr v2), by simp [v5, extIdx, hext_invol, heq_idxOf hv2_mem.1]⟩
      have hv35 : v3 ≠ v5 :=
        fun h ↦ hv12 (by rw [← hext_invol v1, ← hext_invol v2]; exact congrArg extNbr h)
      have hv34 : v3 ≠ v4 := fun h ↦ hli₀ ((h ▸ hv3_mem.2).symm.trans hv4_mem.2).symm
      have hv54 : v5 ≠ v4 := fun h ↦ hli₀ ((h ▸ hv5_mem.2).symm.trans hv4_mem.2).symm
      have hTk_er : ((T k₀).erase v6).card = 2 := by
        rw [Finset.card_erase_of_mem hv6_mem.1, (hT_unit k₀).card_eq]
      obtain ⟨v7, v8, hv78, hTk_er_eq⟩ := Finset.card_eq_two.mp hTk_er
      have hv7_mem : v7 ∈ T k₀ ∧ v7 ≠ v6 := by
        have hm : v7 ∈ (T k₀).erase v6 := by rw [hTk_er_eq]; simp
        exact ⟨(Finset.mem_erase.mp hm).2, (Finset.mem_erase.mp hm).1⟩
      have hv8_mem : v8 ∈ T k₀ ∧ v8 ≠ v6 := by
        have hm : v8 ∈ (T k₀).erase v6 := by rw [hTk_er_eq]; simp
        exact ⟨(Finset.mem_erase.mp hm).2, (Finset.mem_erase.mp hm).1⟩
      have hv7_extIdx : extIdx v7 = l₀ := by
        rcases huniv4' (extIdx v7) with h | h | h | h
        · exfalso; apply hv7_mem.2
          have hm : v7 ∈ (T k₀).filter fun x ↦ extIdx x = i₀ := Finset.mem_filter.mpr ⟨hv7_mem.1, h⟩
          have hMk1 : M k₀ i₀ = 1 := by rw [hM_symm, hMik]
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hMk1
          have hw6 : v6 ∈ (T k₀).filter fun x ↦ extIdx x = i₀ :=
            Finset.mem_filter.mpr ⟨hv6_mem.1, hv6_mem.2⟩
          rw [hw, Finset.mem_singleton] at hm hw6
          exact hm.trans hw6.symm
        · exfalso
          have hm : v7 ∈ (T k₀).filter fun x ↦ extIdx x = j₀ := Finset.mem_filter.mpr ⟨hv7_mem.1, h⟩
          have hpos := Finset.card_pos.mpr ⟨v7, hm⟩
          have hMkj : M k₀ j₀ = 0 := by rw [hM_symm, hMjk]
          change 0 < M k₀ j₀ at hpos; omega
        · exact absurd h (heq_idxOf hv7_mem.1 ▸ hextIdx_ne v7)
        · exact h
      have hv8_extIdx : extIdx v8 = l₀ := by
        rcases huniv4' (extIdx v8) with h | h | h | h
        · exfalso; apply hv8_mem.2
          have hm : v8 ∈ (T k₀).filter fun x ↦ extIdx x = i₀ := Finset.mem_filter.mpr ⟨hv8_mem.1, h⟩
          have hMk1 : M k₀ i₀ = 1 := by rw [hM_symm, hMik]
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hMk1
          have hw6 : v6 ∈ (T k₀).filter fun x ↦ extIdx x = i₀ :=
            Finset.mem_filter.mpr ⟨hv6_mem.1, hv6_mem.2⟩
          rw [hw, Finset.mem_singleton] at hm hw6
          exact hm.trans hw6.symm
        · exfalso
          have hm : v8 ∈ (T k₀).filter fun x ↦ extIdx x = j₀ := Finset.mem_filter.mpr ⟨hv8_mem.1, h⟩
          have hpos := Finset.card_pos.mpr ⟨v8, hm⟩
          have hMkj : M k₀ j₀ = 0 := by rw [hM_symm, hMjk]
          change 0 < M k₀ j₀ at hpos; omega
        · exact absurd h (heq_idxOf hv8_mem.1 ▸ hextIdx_ne v8)
        · exact h
      let v10 : V := extNbr v7
      let v11 : V := extNbr v8
      have hv10_mem : v10 ∈ T l₀ ∧ extIdx v10 = k₀ :=
        ⟨hv7_extIdx ▸ hmem_idxOf (extNbr v7),
          by simp [v10, extIdx, hext_invol, heq_idxOf hv7_mem.1]⟩
      have hv11_mem : v11 ∈ T l₀ ∧ extIdx v11 = k₀ :=
        ⟨hv8_extIdx ▸ hmem_idxOf (extNbr v8),
          by simp [v11, extIdx, hext_invol, heq_idxOf hv8_mem.1]⟩
      have hv1011 : v10 ≠ v11 :=
        fun h ↦ hv78 (by rw [← hext_invol v7, ← hext_invol v8]; exact congrArg extNbr h)
      have hv109 : v10 ≠ v9 := fun h ↦ hkj₀ (hv10_mem.2.symm.trans (h ▸ hv9_mem.2))
      have hv119 : v11 ≠ v9 := fun h ↦ hkj₀ (hv11_mem.2.symm.trans (h ▸ hv9_mem.2))
      let ψ : Fin 12 → V := ![v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]
      let blkOf : Fin 4 → Fin 4 := ![i₀, j₀, k₀, l₀]
      have hblkOf_inj : Function.Injective blkOf := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> dsimp only [blkOf] at hab <;>
          first
          | rfl
          | exact absurd hab hij₀ | exact absurd hab hij₀.symm
          | exact absurd hab hki₀ | exact absurd hab hki₀.symm
          | exact absurd hab hli₀ | exact absurd hab hli₀.symm
          | exact absurd hab hkj₀ | exact absurd hab hkj₀.symm
          | exact absurd hab hlj₀ | exact absurd hab hlj₀.symm
          | exact absurd hab hkl₀ | exact absurd hab hkl₀.symm
      let blkIdx : Fin 12 → Fin 4 := fun p ↦ blkOf ⟨p.val / 3, by omega⟩
      let partner : Fin 12 → Fin 12 := ![6, 3, 5, 1, 9, 2, 0, 10, 11, 4, 7, 8]
      have hψ_blk : ∀ p ∈ List.finRange 12, ψ p ∈ T (blkIdx p) := by
        intro p _
        fin_cases p <;>
          simp [ψ, blkIdx, blkOf, hv0_mem.1, hv1_mem.1, hv2_mem.1, hv3_mem.1, hv4_mem.1,
            hv5_mem.1, hv6_mem.1, hv7_mem.1, hv8_mem.1, hv9_mem.1, hv10_mem.1, hv11_mem.1]
      have hψ_partner : ∀ p ∈ List.finRange 12, ψ (partner p) = extNbr (ψ p) := by
        intro p _
        fin_cases p <;>
          simp [ψ, partner, v3, v5, v6, v9, v10, v11, hext_invol]
      have hmatch_partner : ∀ p ∈ List.finRange 12, ∀ q ∈ List.finRange 12,
          matchTwelveB p q = true ↔ q = partner p := by decide
      have hblk_eq_iff : ∀ p ∈ List.finRange 12, ∀ q ∈ List.finRange 12,
          blkIdx p = blkIdx q ↔ p.val / 3 = q.val / 3 := by
        intro p _ q _
        exact ⟨fun h ↦ Fin.mk.inj (hblkOf_inj h), fun h ↦ by simp only [blkIdx, h]⟩
      have hψ_inj : Function.Injective ψ := by
        intro p q heq
        have hb : blkIdx p = blkIdx q := by
          have hp := heq_idxOf (hψ_blk p (List.mem_finRange p))
          have hq := heq_idxOf (hψ_blk q (List.mem_finRange q))
          rw [heq] at hp
          exact hp.symm.trans hq
        have hd := (hblk_eq_iff p (List.mem_finRange p) q (List.mem_finRange q)).mp hb
        fin_cases p <;> fin_cases q <;> simp at hd <;> dsimp only [ψ] at heq <;>
          first
          | rfl
          | exact absurd heq hv1_mem.2 | exact absurd heq hv1_mem.2.symm
          | exact absurd heq hv2_mem.2 | exact absurd heq hv2_mem.2.symm
          | exact absurd heq hv12 | exact absurd heq hv12.symm
          | exact absurd heq hv34 | exact absurd heq hv34.symm
          | exact absurd heq hv54 | exact absurd heq hv54.symm
          | exact absurd heq hv35 | exact absurd heq hv35.symm
          | exact absurd heq hv7_mem.2 | exact absurd heq hv7_mem.2.symm
          | exact absurd heq hv8_mem.2 | exact absurd heq hv8_mem.2.symm
          | exact absurd heq hv78 | exact absurd heq hv78.symm
          | exact absurd heq hv109 | exact absurd heq hv109.symm
          | exact absurd heq hv119 | exact absurd heq hv119.symm
          | exact absurd heq hv1011 | exact absurd heq hv1011.symm
      have hψ_bij : Function.Bijective ψ :=
        (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, by simp [hcard]⟩
      refine ⟨(Iso.symm
        { toEquiv := Equiv.ofBijective ψ hψ_bij
          map_rel_iff' := by
            intro p q
            simp only [Equiv.ofBijective_apply, diamondFreeTwelveB_adj]
            by_cases hd : p.val / 3 = q.val / 3
            · have hb := (hblk_eq_iff p (List.mem_finRange p) q (List.mem_finRange q)).mpr hd
              have hnotm : matchTwelveB p q ≠ true := by
                rw [ne_eq, hmatch_partner p (List.mem_finRange p) q (List.mem_finRange q)]
                intro hq
                have hno : ∀ r ∈ List.finRange 12, r.val / 3 ≠ (partner r).val / 3 := by decide
                exact hno p (List.mem_finRange p) (hq ▸ hd)
              simp only [hd, true_and, hnotm, Bool.false_eq_true, or_false]
              exact ⟨fun hadj ↦ hψ_inj.ne_iff.mp (G.ne_of_adj hadj),
                fun hpq ↦ hadj_same_tri (hψ_blk p (List.mem_finRange p))
                  (hb ▸ hψ_blk q (List.mem_finRange q)) (hψ_inj.ne hpq)⟩
            · have hb : blkIdx p ≠ blkIdx q := fun h ↦
                hd ((hblk_eq_iff p (List.mem_finRange p) q (List.mem_finRange q)).mp h)
              simp only [hd, false_and, false_or]
              rw [hmatch_partner p (List.mem_finRange p) q (List.mem_finRange q)]
              refine ⟨fun hadj ↦ ?_, fun hq ↦ ?_⟩
              · have heq := hnadj_diff_tri hb (hψ_blk p (List.mem_finRange p))
                  (hψ_blk q (List.mem_finRange q)) hadj
                rw [← hψ_partner p (List.mem_finRange p)] at heq
                exact hψ_inj heq
              · rw [hq, hψ_partner p (List.mem_finRange p)]
                exact hext_adj (ψ p) })⟩
  refine ⟨hiso, ?_, ?_⟩
  · rcases hiso with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · rw [e.zeroForcingNumber_eq, diamondFreeTwelveA_zeroForcingNumber_eq_four]
    · rw [e.zeroForcingNumber_eq, diamondFreeTwelveB_zeroForcingNumber_eq_four]
  · rcases hiso with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · rw [indepNum_eq_of_iso e, diamondFreeTwelveA_indepNum_eq_four]
    · rw [indepNum_eq_of_iso e, diamondFreeTwelveB_indepNum_eq_four]

end Remark22Classification

end Papers.arxiv_2607_12890
