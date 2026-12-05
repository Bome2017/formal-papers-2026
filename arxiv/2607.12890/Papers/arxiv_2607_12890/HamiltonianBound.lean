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

public import Papers.arxiv_2607_12890.ContractionMultigraph
public import Papers.arxiv_2607_12890.BasicBounds
public import Papers.arxiv_2607_12890.DiamondNecklace
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Hamiltonian Contraction Multigraph Zero Forcing Bound (`arXiv:2607.12890v1`)

Formalization of Section 2.3 (lines 1131–1157) of Jorge Lozano, Shahla Nasserasr, and Thomas Wall,
*"Claw-free cubic graphs and zero forcing"* (`arXiv:2607.12890v1`):
- `IsHamiltonianMultigraph`: Hamiltonian cycle predicate for `Graph α β` via `Graph.Walk.IsCycle`.
- Lemma `\label{no_cut_edge}` (`zeroForcingNumber_le_of_isHamiltonian_contractionMultigraph` and
  `zeroForcingNumber_le_of_triangleUnitCount_eq_zero_or_isHamiltonian`): if $M_{G'}$ is Hamiltonian
  (or $T = 0$), then $Z(G) \le \frac{T}{2} + D + 2$.
- Preservation of Hamiltonicity under contraction
  (`isHamiltonian_contractionMultigraph_of_isHamiltonian`)
  and the resulting bound `zeroForcingNumber_le_of_isHamiltonian` for Hamiltonian claw-free cubic
  graphs.
- Non-vacuity witness on the triangular prism $C_3 \Box K_2$ (`prismC3K2_isHamiltonian`,
  `prismC3K2_contractionMultigraph_isHamiltonian`).
-/

public section

namespace Papers.arxiv_2607_12890

open SimpleGraph
open scoped Graph

/-! ### 1. Hamiltonian Multigraph Predicate -/

section HamiltonianMultigraphDef

/-- A multigraph `M : Graph α β` is **Hamiltonian** if it admits a cycle (`Graph.Walk.IsCycle`)
rooted at some vertex `v ∈ V(M)` whose support visits every vertex of `M`. -/
def IsHamiltonianMultigraph {α β : Type*} (M : Graph α β) : Prop :=
  ∃ (v : α) (p : M.Walk v v), v ∈ V(M) ∧ p.IsCycle ∧ ∀ w ∈ V(M), w ∈ p.support

/-- Definitional expansion of `IsHamiltonianMultigraph`. -/
lemma isHamiltonianMultigraph_def {α β : Type*} (M : Graph α β) :
    IsHamiltonianMultigraph M =
      (∃ (v : α) (p : M.Walk v v), v ∈ V(M) ∧ p.IsCycle ∧ ∀ w ∈ V(M), w ∈ p.support) := by
  rfl

/-- Characterization of `IsHamiltonianMultigraph`. -/
@[simp, grind =]
lemma isHamiltonianMultigraph_iff {α β : Type*} (M : Graph α β) :
    IsHamiltonianMultigraph M ↔
      ∃ (v : α) (p : M.Walk v v), v ∈ V(M) ∧ p.IsCycle ∧ ∀ w ∈ V(M), w ∈ p.support := by
  rfl

end HamiltonianMultigraphDef

/-! ### 2. Walk Indexing and Diamond-Chain Zero Forcing Helpers -/

section ChainForcingHelpers

private lemma graphWalk_support_getElem_zero {α β : Type*} {M : Graph α β} {x y : α}
    (p : M.Walk x y) : p.support[0]'(by simp) = x := by cases p <;> simp

private lemma graphWalk_support_getElem_length {α β : Type*} {M : Graph α β} {x y : α}
    (p : M.Walk x y) : p.support[p.length]'(by simp) = y := by
  induction p with | nil => simp | cons _ _ q ih => simpa using ih

private lemma graphWalk_isLink_getElem {α β : Type*} {M : Graph α β} {x y : α}
    (p : M.Walk x y) : ∀ i (hi : i < p.length),
    M.IsLink (p.edges[i]'(by rw [Graph.Walk.length_edges]; exact hi))
      (p.support[i]'(by rw [Graph.Walk.length_support]; omega))
      (p.support[i + 1]'(by rw [Graph.Walk.length_support]; omega)) := by
  induction p with
  | nil => intro i hi; simp at hi
  | cons e h q ih =>
    intro i hi; cases i with
    | zero =>
      simp only [Graph.Walk.edges_cons, List.getElem_cons_zero, Graph.Walk.support_cons,
        zero_add, List.getElem_cons_succ, graphWalk_support_getElem_zero]; exact h
    | succ i' => simpa using ih i' (by simpa using hi)

private lemma mem_zeroForcingClosure_of_neighbors {V : Type*} [Finite V] {G : SimpleGraph V}
    {B : Set V} {u v : V} (hu : u ∈ G.zeroForcingClosure B) (hadj : G.Adj u v)
    (hother : ∀ w : V, G.Adj u w → w ≠ v → w ∈ G.zeroForcingClosure B) :
    v ∈ G.zeroForcingClosure B := by
  by_cases hv : v ∈ G.zeroForcingClosure B
  · exact hv
  · rw [← G.zeroForcingStep_zeroForcingClosure B]
    exact Or.inr ⟨u, hu, hv, hadj, fun w haw hwC ↦ by_contra fun hne ↦ hwC (hother w haw hne)⟩

private lemma neighborFinset_eq_triple_hb {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3) {u x y z : V}
    (hx : G.Adj u x) (hy : G.Adj u y) (hz : G.Adj u z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    G.neighborFinset u = {x, y, z} := by
  symm; refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [mem_neighborFinset]; rcases hw with rfl | rfl | rfl <;> assumption
  · rw [card_neighborFinset_eq_degree, hcubic u, Finset.card_insert_of_notMem,
      Finset.card_pair hyz]
    simp [hxy, hxz]

private lemma diamondUnit_hub_pair {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3) {d : Finset V} (hd : IsDiamondUnit G d)
    {a : V} (ha : a ∈ diamondTips G d) {h₁ : V} (hh₁ : h₁ ∈ diamondHubs G d) :
    ∃ h₂ : V,
      let b := otherDiamondTip G hcubic hd ha
      a ≠ b ∧ a ≠ h₁ ∧ a ≠ h₂ ∧ b ≠ h₁ ∧ b ≠ h₂ ∧ h₁ ≠ h₂ ∧ d = {a, b, h₁, h₂} ∧
      G.Adj h₁ h₂ ∧ G.Adj h₁ a ∧ G.Adj h₁ b ∧ G.Adj h₂ a ∧ G.Adj h₂ b := by
  obtain ⟨a₀, b₀, c₀, h₀, hab₀, hac₀, hah₀, hbc₀, hbh₀, hch₀, hdeq, htips, hhubs,
    _, hch, hca, hcb, hha, hhb, _, _⟩ := diamondUnit_tips_and_hubs hcubic hd
  set b := otherDiamondTip G hcubic hd ha
  have htip_pair : ({a, b} : Finset V) = {a₀, b₀} :=
    (diamondTips_eq_pair_of_mem hcubic hd ha).symm.trans htips
  have ha_eq : a = a₀ ∨ a = b₀ := by
    have : a ∈ ({a₀, b₀} : Finset V) := htip_pair ▸ (by simp)
    simpa [Finset.mem_insert, Finset.mem_singleton] using this
  have hne : a ≠ b := (otherDiamondTip_ne hcubic hd ha).symm
  have hb_eq : (a = a₀ ∧ b = b₀) ∨ (a = b₀ ∧ b = a₀) := by
    have hb_mem : b ∈ ({a₀, b₀} : Finset V) := htip_pair ▸ (by simp [b])
    rcases ha_eq with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
    · exact Or.inl ⟨rfl, hb_mem.resolve_left hne.symm⟩
    · exact Or.inr ⟨rfl, hb_mem.resolve_right hne.symm⟩
  have hh₁_eq : h₁ = c₀ ∨ h₁ = h₀ := by
    rw [hhubs, Finset.mem_insert, Finset.mem_singleton] at hh₁; exact hh₁
  have hset : ∀ u₁ u₂ u₃ u₄ : V, ({u₁, u₂, u₃, u₄} : Finset V) = {u₂, u₁, u₃, u₄} ∧
      ({u₁, u₂, u₃, u₄} : Finset V) = {u₁, u₂, u₄, u₃} :=
    fun u₁ u₂ u₃ u₄ ↦ ⟨by ext x; simp; tauto, by ext x; simp; tauto⟩
  rcases hb_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hh₁_eq with rfl | rfl
  · exact ⟨h₀, hab₀, hac₀, hah₀, hbc₀, hbh₀, hch₀, hdeq, hch, hca, hcb, hha, hhb⟩
  · exact ⟨c₀, hab₀, hah₀, hac₀, hbh₀, hbc₀, hch₀.symm,
      by rw [hdeq, (hset _ _ _ _).2], hch.symm, hha, hhb, hca, hcb⟩
  · exact ⟨h₀, hab₀.symm, hbc₀, hbh₀, hac₀, hah₀, hch₀,
      by rw [hdeq, (hset _ _ _ _).1], hch, hcb, hca, hhb, hha⟩
  · exact ⟨c₀, hab₀.symm, hbh₀, hbc₀, hah₀, hac₀, hch₀.symm,
      by rw [hdeq, (hset _ _ _ _).1, (hset _ _ _ _).2], hch.symm, hhb, hha, hcb, hca⟩

private lemma diamondStubStep_of_tri {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hclaw : G.IsClawFree)
    (hcubic : G.IsRegularOfDegree 3) (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G))
    {p : V × V} (hU : IsTriangleUnit G (unitOf G hconn hclaw hcubic hnk4 p.2)) :
    diamondStubStep hconn hclaw hcubic hnk4 p = p := dite_eq_left hU

private lemma diamondStubStep_of_diam {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hclaw : G.IsClawFree)
    (hcubic : G.IsRegularOfDegree 3) (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G))
    {p : V × V} (hU : ¬ IsTriangleUnit G (unitOf G hconn hclaw hcubic hnk4 p.2))
    (hd : IsDiamondUnit G (unitOf G hconn hclaw hcubic hnk4 p.2))
    (hcur : p.2 ∈ diamondTips G (unitOf G hconn hclaw hcubic hnk4 p.2)) :
    diamondStubStep hconn hclaw hcubic hnk4 p =
      (otherDiamondTip G hcubic hd hcur,
        diamondTipExt G hcubic hd (otherDiamondTip_mem hcubic hd hcur)) :=
  (dite_eq_right hU).trans (dite_eq_left hcur)

private lemma diamondStubStep_iterate_invariant' {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hclaw : G.IsClawFree)
    (hcubic : G.IsRegularOfDegree 3) (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G))
    {p₀ : V × V} (hadj₀ : G.Adj p₀.1 p₀.2)
    (hnot₀ : p₀.1 ∉ unitOf G hconn hclaw hcubic hnk4 p₀.2) :
    ∀ k : ℕ, G.Adj ((diamondStubStep hconn hclaw hcubic hnk4)^[k] p₀).1
        ((diamondStubStep hconn hclaw hcubic hnk4)^[k] p₀).2 ∧
      ((diamondStubStep hconn hclaw hcubic hnk4)^[k] p₀).1 ∉
        unitOf G hconn hclaw hcubic hnk4 ((diamondStubStep hconn hclaw hcubic hnk4)^[k] p₀).2 := by
  intro k; induction k with
  | zero => exact ⟨hadj₀, hnot₀⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set U := unitOf G hconn hclaw hcubic hnk4 ((diamondStubStep hconn hclaw hcubic hnk4)^[k] p₀).2
    by_cases hU : IsTriangleUnit G U
    · rw [diamondStubStep_of_tri hconn hclaw hcubic hnk4 hU]; exact ih
    · have hd := (unitOf_isUnit hconn hclaw hcubic hnk4 _).resolve_left hU
      obtain ⟨hcur, _⟩ := (adj_diamondUnit_boundary_iff hcubic hd
        (mem_unitOf hconn hclaw hcubic hnk4 _) ih.2).mp ih.1.symm
      rw [diamondStubStep_of_diam hconn hclaw hcubic hnk4 hU hd hcur]
      set tipOut := otherDiamondTip G hcubic hd hcur
      set htipOut := otherDiamondTip_mem hcubic hd hcur
      refine ⟨diamondTipExt_adj hcubic hd htipOut, fun hm ↦ ?_⟩
      have heq := unitOf_eq_of_mem_of_mem hconn hclaw hcubic hnk4 hm
      have htip_u : unitOf G hconn hclaw hcubic hnk4 tipOut = U :=
        unitOf_eq_of_mem_of_mem hconn hclaw hcubic hnk4 ((mem_diamondTips_iff G _ _).mp htipOut).1
      rw [htip_u] at heq
      exact diamondTipExt_notMem hcubic hd htipOut
        (by change _ ∈ U; rw [heq]; exact mem_unitOf hconn hclaw hcubic hnk4 _)

private lemma mem_closure_of_triple_nbrs {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3)
    {B : Set V} {u x y z : V} (hx : G.Adj u x) (hy : G.Adj u y) (hz : G.Adj u z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (huC : u ∈ G.zeroForcingClosure B) (hxC : x ∈ G.zeroForcingClosure B)
    (hyC : y ∈ G.zeroForcingClosure B) : z ∈ G.zeroForcingClosure B := by
  classical
  have hNu := neighborFinset_eq_triple_hb hcubic hx hy hz hxy hxz hyz
  refine mem_zeroForcingClosure_of_neighbors huC hz fun w haw hwne ↦ ?_
  have hwm : w ∈ ({x, y, z} : Finset V) := hNu ▸ (mem_neighborFinset G u w).mpr haw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hwm
  rcases hwm with rfl | rfl | rfl <;> [exact hxC; exact hyC; exact absurd rfl hwne]

private lemma chain_mem_zeroForcingClosure {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hclaw : G.IsClawFree)
    (hcubic : G.IsRegularOfDegree 3) (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G))
    {S : Set V} (hhubs : ∀ d ∈ diamondUnits G, ∃ h ∈ diamondHubs G d, h ∈ G.zeroForcingClosure S)
    (u : TriangleVert G) (hu : u.1 ∈ G.zeroForcingClosure S)
    (hext : triVertExt G hcubic
      ((mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 u).2)
      (mem_triOf hconn hclaw hcubic hnk4 u) ∈ G.zeroForcingClosure S) :
    (∀ d ∈ chainDiamonds hconn hclaw hcubic hnk4 u, (d : Set V) ⊆ G.zeroForcingClosure S) ∧
      (chainPartner hconn hclaw hcubic hnk4 u).1 ∈ G.zeroForcingClosure S ∧
      triVertExt G hcubic
        ((mem_triangleUnits_iff G _).mp
          (triOf hconn hclaw hcubic hnk4 (chainPartner hconn hclaw hcubic hnk4 u)).2)
        (mem_triOf hconn hclaw hcubic hnk4 (chainPartner hconn hclaw hcubic hnk4 u)) ∈
        G.zeroForcingClosure S := by
  classical
  let C := G.zeroForcingClosure S
  let ht := (mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 u).2
  let hu_mem := mem_triOf hconn hclaw hcubic hnk4 u
  let p₀ := (u.1, triVertExt G hcubic ht hu_mem)
  have hadj₀ : G.Adj p₀.1 p₀.2 := triVertExt_adj hcubic ht hu_mem
  have hnot₀ : p₀.1 ∉ unitOf G hconn hclaw hcubic hnk4 p₀.2 := fun hm ↦ by
    have heq := unitOf_eq_of_mem_of_mem hconn hclaw hcubic hnk4 hm
    change unitOf G hconn hclaw hcubic hnk4 u.1 = unitOf G hconn hclaw hcubic hnk4 p₀.2 at heq
    exact triVertExt_notMem hcubic ht hu_mem ((Finset.ext_iff.mp heq _).mpr (mem_unitOf ..))
  obtain ⟨k, _, _, hno_k, hv_eq, hlist⟩ := chainPartner_spec hconn hclaw hcubic hnk4 u
  let seq : ℕ → V × V := fun j ↦ (diamondStubStep hconn hclaw hcubic hnk4)^[j] p₀
  have hseq_inv := diamondStubStep_iterate_invariant' hconn hclaw hcubic hnk4 hadj₀ hnot₀
  have hstep_all : ∀ j ≤ k, (seq j).1 ∈ C ∧ (seq j).2 ∈ C ∧
      (∀ r < j, (unitOf G hconn hclaw hcubic hnk4 (seq r).2 : Set V) ⊆ C) := by
    intro j; induction j with
    | zero => intro _; exact ⟨hu, hext, fun r hr ↦ by omega⟩
    | succ j ih =>
      intro hj; obtain ⟨h1_j, h2_j, hprev⟩ := ih (by omega)
      set U := unitOf G hconn hclaw hcubic hnk4 (seq j).2
      have hntri : ¬ IsTriangleUnit G U := hno_k j (by omega)
      have hd : IsDiamondUnit G U :=
        (unitOf_isUnit hconn hclaw hcubic hnk4 (seq j).2).resolve_left hntri
      obtain ⟨hcur, _⟩ := (adj_diamondUnit_boundary_iff hcubic hd
        (mem_unitOf hconn hclaw hcubic hnk4 (seq j).2) (hseq_inv j).2).mp (hseq_inv j).1.symm
      have hseq_j1 : seq (j + 1) = (otherDiamondTip G hcubic hd hcur,
          diamondTipExt G hcubic hd (otherDiamondTip_mem hcubic hd hcur)) := by
        dsimp only [seq]; rw [Function.iterate_succ_apply']
        exact diamondStubStep_of_diam hconn hclaw hcubic hnk4 hntri hd hcur
      obtain ⟨h₁, hh₁_hub, hh₁_C⟩ := hhubs U ((mem_diamondUnits_iff G U).mpr hd)
      obtain ⟨h₂, hab, hah₁, hah₂, hbh₁, hbh₂, hh12, hU_eq, hadj12, hadj1a, hadj1b,
        hadj2a, hadj2b⟩ := diamondUnit_hub_pair hcubic hd hcur hh₁_hub
      let b := otherDiamondTip G hcubic hd hcur
      let next := diamondTipExt G hcubic hd (otherDiamondTip_mem hcubic hd hcur)
      have hmemU : ∀ z, z ∈ U ↔ z ∈ ({(seq j).2, b, h₁, h₂} : Finset V) := fun z ↦ by rw [hU_eq]
      have hh₂_C : h₂ ∈ C := mem_closure_of_triple_nbrs hcubic hadj1a.symm (hseq_inv j).1.symm
        hadj2a.symm (fun h ↦ (hseq_inv j).2 ((hmemU _).mpr (by simp [h]))) hh12
        (fun h ↦ (hseq_inv j).2 ((hmemU _).mpr (by simp [h]))) h2_j hh₁_C h1_j
      have hb_C : b ∈ C := mem_closure_of_triple_nbrs hcubic hadj1a hadj12 hadj1b hah₂ hab
        hbh₂.symm hh₁_C h2_j hh₂_C
      have hnext_not : next ∉ U :=
        diamondTipExt_notMem hcubic hd (otherDiamondTip_mem hcubic hd hcur)
      have hnext_C : next ∈ C := mem_closure_of_triple_nbrs hcubic hadj1b.symm hadj2b.symm
        (diamondTipExt_adj hcubic hd (otherDiamondTip_mem hcubic hd hcur)) hh12
        (fun h ↦ hnext_not ((hmemU _).mpr (by simp [h])))
        (fun h ↦ hnext_not ((hmemU _).mpr (by simp [h]))) hb_C hh₁_C hh₂_C
      have hU_sub_C : (U : Set V) ⊆ C := fun q hq ↦ by
        rw [Finset.mem_coe, hU_eq] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> [exact h2_j; exact hb_C; exact hh₁_C; exact hh₂_C]
      rw [hseq_j1]; refine ⟨hb_C, hnext_C, fun r hr ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr_lt | rfl
      · exact hprev r hr_lt
      · exact hU_sub_C
  obtain ⟨hk1, hk2, hsub_all⟩ := hstep_all k le_rfl
  refine ⟨fun d hd ↦ ?_, ?_, ?_⟩
  · rw [hlist, List.mem_ofFn] at hd; obtain ⟨j, rfl⟩ := hd; exact hsub_all j.val j.isLt
  · change (chainPartner hconn hclaw hcubic hnk4 u).1 ∈ C; rw [hv_eq]; exact hk2
  · let v := chainPartner hconn hclaw hcubic hnk4 u
    have htv := (mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 v).2
    have hv_mem := mem_triOf hconn hclaw hcubic hnk4 v
    have hext_eq : triVertExt G hcubic htv hv_mem = (seq k).1 :=
      (triVertExt_unique hcubic htv hv_mem
        (by change _ ∉ unitOf G hconn hclaw hcubic hnk4 v.1; rw [hv_eq]; exact (hseq_inv k).2)
        (by rw [hv_eq]; exact (hseq_inv k).1.symm)).symm
    rw [hext_eq]; exact hk1

end ChainForcingHelpers

/-! ### 3. Main Zero Forcing Upper Bound (Lemma 2.10) -/

section HamiltonianMultigraphBound

/-- **Lemma 2.10**: If `G` is a finite connected claw-free cubic graph
(`G ≇ K₄`) whose contraction multigraph $M_{G'}$ is Hamiltonian, then
$$Z(G) \le \frac{T}{2} + D + 2,$$
where $T = \mathrm{triangleUnitCount}\ G$ and $D = \mathrm{diamondUnitCount}\ G$. -/
theorem zeroForcingNumber_le_of_isHamiltonian_contractionMultigraph
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G))
    (hham : IsHamiltonianMultigraph (contractionMultigraph hconn hclaw hcubic hnk4)) :
    G.zeroForcingNumber ≤ triangleUnitCount G / 2 + diamondUnitCount G + 2 := by
  classical
  let M := contractionMultigraph hconn hclaw hcubic hnk4
  obtain ⟨v₀, p, _, hp_cyc, hp_span⟩ := (isHamiltonianMultigraph_iff M).mp hham
  have hp_ne_nil : p ≠ .nil := hp_cyc.ne_nil
  have hp_edges_nodup : p.edges.Nodup := (Graph.Walk.isTrail_def p).mp hp_cyc.isTrail
  have hp_drop_nodup : p.support.dropLast.Nodup :=
    (p.tail_support_perm_dropLast_support.nodup_iff).mp hp_cyc.support_tail_nodup
  have hmem_dropLast : ∀ t : triangleUnits G, t ∈ p.support.dropLast := fun t ↦ by
    have ht_sup := hp_span t (Set.mem_univ t)
    rw [← p.tail_support_perm_dropLast_support.mem_iff]
    cases p with
    | nil => exact absurd rfl hp_ne_nil
    | cons _ _ q =>
      simp only [Graph.Walk.support_cons, List.tail_cons, List.mem_cons] at ht_sup ⊢
      exact ht_sup.elim (fun h ↦ h ▸ Graph.Walk.end_mem_support q) id
  have hp_len_pos : 0 < p.length := by
    cases p with | nil => exact absurd rfl hp_ne_nil | cons _ _ _ => simp
  have hp_drop_len : p.support.dropLast.length = p.length := by
    rw [List.length_dropLast, Graph.Walk.length_support]; omega
  have hT_eq_len : triangleUnitCount G = p.length := by
    rw [triangleUnitCount_def, ← Fintype.card_coe, ← Finset.card_univ, ← hp_drop_len,
      ← List.toFinset_card_of_nodup hp_drop_nodup]
    exact (congrArg Finset.card (Finset.eq_univ_iff_forall.mpr fun t ↦
      List.mem_toFinset.mpr (hmem_dropLast t))).symm
  let T := triangleUnitCount G
  have hT_even : Even T := even_triangleUnitCount hconn hclaw hcubic hnk4
  have hT_pos : 0 < T := by dsimp [T]; rw [hT_eq_len]; exact hp_len_pos
  have hT_ge_two : 2 ≤ T := by obtain ⟨k, hk⟩ := hT_even; omega
  have : NeZero T := ⟨by omega⟩
  let idxFun : Fin T → triangleUnits G := fun i ↦
    p.support.dropLast[i.val]'(by rw [hp_drop_len, ← hT_eq_len]; exact i.isLt)
  have hidx_inj : Function.Injective idxFun := fun i j hij ↦ Fin.ext (Fin.mk.inj
    (List.nodup_iff_injective_getElem.mp hp_drop_nodup
      (a₁ := ⟨i.val, by rw [hp_drop_len, ← hT_eq_len]; exact i.isLt⟩)
      (a₂ := ⟨j.val, by rw [hp_drop_len, ← hT_eq_len]; exact j.isLt⟩) hij))
  let idx : Fin T ≃ triangleUnits G := Equiv.ofBijective idxFun
    ((Fintype.bijective_iff_injective_and_card idxFun).mpr
      ⟨hidx_inj, by rw [Fintype.card_fin, Fintype.card_coe, ← triangleUnitCount_def]⟩)
  have hidx_val : ∀ i : Fin T,
      idx i = p.support[i.val]'(by rw [Graph.Walk.length_support, ← hT_eq_len]; omega) :=
    fun i ↦ List.getElem_dropLast _
  let edgeAt : Fin T → Sym2 (TriangleVert G) := fun i ↦
    p.edges[i.val]'(by rw [Graph.Walk.length_edges, ← hT_eq_len]; exact i.isLt)
  have hedgeAt_inj : Function.Injective edgeAt := fun i j hij ↦ Fin.ext (Fin.mk.inj
    (List.nodup_iff_injective_getElem.mp hp_edges_nodup
      (a₁ := ⟨i.val, by rw [Graph.Walk.length_edges, ← hT_eq_len]; exact i.isLt⟩)
      (a₂ := ⟨j.val, by rw [Graph.Walk.length_edges, ← hT_eq_len]; exact j.isLt⟩) hij))
  have hedgeAt_link : ∀ i : Fin T, M.IsLink (edgeAt i) (idx i) (idx (i + 1)) := fun i ↦ by
    have hlink := graphWalk_isLink_getElem p i.val (by rw [← hT_eq_len]; exact i.isLt)
    have h2 : p.support[i.val + 1]'(by rw [Graph.Walk.length_support]; omega) = idx (i + 1) := by
      by_cases hi : i.val + 1 < T
      · rw [hidx_val (i + 1)]; simp [Fin.val_add, Nat.mod_eq_of_lt hi]
      · have hzero : (i + 1).val = 0 := by
          simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < T), show i.val + 1 = T by omega]
        rw [show idx (i + 1) = p.support[0]'(by simp) from by simp only [hidx_val (i + 1), hzero],
          graphWalk_support_getElem_zero]
        simp_rw [show i.val + 1 = p.length by omega]; exact graphWalk_support_getElem_length p
    rw [← (hidx_val i).symm, ← h2]; exact hlink
  have hex_b : ∀ i : Fin T, ∃ u : TriangleVert G,
      edgeAt i = s(u, chainPartner hconn hclaw hcubic hnk4 u) ∧
      triOf hconn hclaw hcubic hnk4 u = idx i ∧
      triOf hconn hclaw hcubic hnk4 (chainPartner hconn hclaw hcubic hnk4 u) = idx (i + 1) := by
    intro i; obtain ⟨u, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hedgeAt_link i
    · exact ⟨u, he, h1, h2⟩
    · exact ⟨chainPartner hconn hclaw hcubic hnk4 u,
        by rw [he, chainPartner_involutive, Sym2.eq_swap], h2,
        by rw [chainPartner_involutive]; exact h1⟩
  choose b hb_edge hb_tri hb_next using hex_b
  let a : Fin T → TriangleVert G := fun i ↦ chainPartner hconn hclaw hcubic hnk4 (b (i - 1))
  have ha_tri : ∀ i : Fin T, triOf hconn hclaw hcubic hnk4 (a i) = idx i := fun i ↦ by
    dsimp only [a]; rw [hb_next (i - 1), sub_add_cancel]
  have hab_ne : ∀ i : Fin T, a i ≠ b i := fun i heq ↦ by
    have hbp : b (i - 1) = chainPartner hconn hclaw hcubic hnk4 (b i) := by
      rw [← heq]; dsimp only [a]; rw [chainPartner_involutive]
    have h1 : edgeAt i = edgeAt (i - 1) := by
      rw [hb_edge i, hb_edge (i - 1), hbp, chainPartner_involutive, Sym2.eq_swap]
    have h01 : (0 : Fin T) = 1 := by simpa using congrArg (fun x ↦ i - x) (hedgeAt_inj h1)
    have hval := congrArg Fin.val h01; simp [Nat.mod_eq_of_lt (by omega : 1 < T)] at hval
  have hex_c : ∀ i : Fin T, ∃ c : TriangleVert G, triOf hconn hclaw hcubic hnk4 c = idx i ∧
      c ≠ a i ∧ c ≠ b i ∧ (idx i).1 = {(a i).1, (b i).1, c.1} := fun i ↦ by
    have htri := (mem_triangleUnits_iff G _).mp (idx i).2
    have ha_mem := (triOf_eq_iff hconn hclaw hcubic hnk4 (a i) (idx i)).mp (ha_tri i)
    have hb_mem := (triOf_eq_iff hconn hclaw hcubic hnk4 (b i) (idx i)).mp (hb_tri i)
    obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp (by
      have hsub : ({(a i).1, (b i).1} : Finset V) ⊆ (idx i).1 := fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      rw [Finset.card_sdiff_of_subset hsub, htri.card_eq,
        Finset.card_pair (Subtype.coe_ne_coe.mpr (hab_ne i))])
    have hc₀_mem : c₀ ∈ (idx i).1 \ {(a i).1, (b i).1} := by rw [hc₀]; simp
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc₀_mem
    obtain ⟨hc₀_in, hc₀_nea, hc₀_neb⟩ := hc₀_mem
    let c : TriangleVert G := ⟨c₀, (idx i).1, (idx i).2, hc₀_in⟩
    refine ⟨c, (triOf_eq_iff hconn hclaw hcubic hnk4 c (idx i)).mpr hc₀_in,
      fun h ↦ hc₀_nea (congrArg Subtype.val h), fun h ↦ hc₀_neb (congrArg Subtype.val h), ?_⟩
    symm; refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [htri.card_eq, Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hc₀_neb)]
      simp [c, Subtype.coe_ne_coe.mpr (hab_ne i), Ne.symm hc₀_nea]
  choose c hc_tri hca_ne hcb_ne hidx_triple using hex_c
  have hc_inj : Function.Injective c :=
    fun i j hij ↦ idx.injective (by rw [← hc_tri i, ← hc_tri j, hij])
  let partnerIdx : Fin T → Fin T := fun i ↦
    idx.symm (triOf hconn hclaw hcubic hnk4 (chainPartner hconn hclaw hcubic hnk4 (c i)))
  have hpartner_c : ∀ i : Fin T, chainPartner hconn hclaw hcubic hnk4 (c i) = c (partnerIdx i) := by
    intro i; let v := chainPartner hconn hclaw hcubic hnk4 (c i); let j := partnerIdx i
    have hv_mem : v.1 ∈ ({(a j).1, (b j).1, (c j).1} : Finset V) := by
      rw [← hidx_triple j]; exact (triOf_eq_iff hconn hclaw hcubic hnk4 v (idx j)).mp
        (idx.apply_symm_apply (triOf hconn hclaw hcubic hnk4 v)).symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
    rcases hv_mem with hv_eq | hv_eq | hv_eq
    · have hci : c i = b (j - 1) := by
        have h1 : chainPartner hconn hclaw hcubic hnk4 v = c i := chainPartner_involutive ..
        rw [← h1, Subtype.ext hv_eq]; dsimp only [a]; exact chainPartner_involutive ..
      exact absurd (hci.trans (congrArg b (idx.injective
        (by rw [← hc_tri i, ← hb_tri (j - 1), hci])).symm)) (hcb_ne i)
    · have hci : c i = a (j + 1) := by
        have h1 : chainPartner hconn hclaw hcubic hnk4 v = c i := chainPartner_involutive ..
        rw [← h1, Subtype.ext hv_eq]; dsimp only [a]; rw [add_sub_cancel_right]
      exact absurd (hci.trans (congrArg a (idx.injective
        (by rw [← hc_tri i, ← ha_tri (j + 1), hci])).symm)) (hca_ne i)
    · exact Subtype.ext hv_eq
  have hpartner_ne : ∀ i : Fin T, partnerIdx i ≠ i := fun i heq ↦
    chainPartner_ne hconn hclaw hcubic hnk4 (c i) ((hpartner_c i).trans (congrArg c heq))
  have hpartner_invol : Function.Involutive partnerIdx := fun i ↦
    hc_inj (by rw [← hpartner_c (partnerIdx i), ← hpartner_c i, chainPartner_involutive])
  let typeA : Finset (Fin T) := Finset.univ.filter fun i : Fin T ↦ i.val < (partnerIdx i).val
  let typeB : Finset (Fin T) := Finset.univ.filter fun i : Fin T ↦ (partnerIdx i).val < i.val
  have htypeA_card : typeA.card = T / 2 := by
    have hdisj : Disjoint typeA typeB :=
      Finset.disjoint_left.mpr fun i hiA hiB ↦ by rw [Finset.mem_filter] at hiA hiB; omega
    have hunion : typeA ∪ typeB = Finset.univ := by
      ext i; simp only [typeA, typeB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      have hne : i.val ≠ (partnerIdx i).val := fun h ↦ hpartner_ne i (Fin.ext h).symm; omega
    have hAB : typeA.card = typeB.card := Finset.card_bij (fun i _ ↦ partnerIdx i)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hpartner_invol i]; exact (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ hpartner_invol.injective h)
      (fun j hj ↦ ⟨partnerIdx j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hpartner_invol j]; exact (Finset.mem_filter.mp hj).2⟩, hpartner_invol j⟩)
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum; omega
  have hzero_typeA : (0 : Fin T) ∈ typeA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    have hne : (partnerIdx 0).val ≠ 0 := fun h ↦ hpartner_ne 0 (Fin.ext h)
    have h0 : (0 : Fin T).val = 0 := Fin.val_zero _; omega⟩
  have hhub_nonempty : ∀ d ∈ diamondUnits G, (diamondHubs G d).Nonempty := fun d hd ↦ by
    obtain ⟨_, _, c₀, _, _, _, _, _, _, _, _, _, hhubs, _⟩ :=
      diamondUnit_tips_and_hubs hcubic ((mem_diamondUnits_iff G d).mp hd)
    exact ⟨c₀, by rw [hhubs]; simp⟩
  have : Nonempty V := hconn.nonempty
  let hubChoice : Finset V → V := fun d ↦
    if hd : d ∈ diamondUnits G then (hhub_nonempty d hd).choose else Classical.arbitrary V
  let S : Finset V :=
    (idx 0).1 ∪ (typeA.erase 0).image (fun i ↦ (c i).1) ∪ (diamondUnits G).image hubChoice
  have hS_card : S.card ≤ T / 2 + diamondUnitCount G + 2 := by
    have hc1 : ((idx 0).1).card = 3 := ((mem_triangleUnits_iff G _).mp (idx 0).2).card_eq
    have hc2 : ((typeA.erase 0).image (fun i ↦ (c i).1)).card ≤ T / 2 - 1 :=
      Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem hzero_typeA, htypeA_card])
    have hc3 : ((diamondUnits G).image hubChoice).card ≤ diamondUnitCount G :=
      Finset.card_image_le.trans (by rw [diamondUnitCount_def])
    have hle : S.card ≤ ((idx 0).1).card + ((typeA.erase 0).image (fun i ↦ (c i).1)).card +
        ((diamondUnits G).image hubChoice).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hhalf : 1 ≤ T / 2 := Nat.div_pos hT_ge_two (by decide); omega
  let C := G.zeroForcingClosure (S : Set V)
  have hhubs_C : ∀ d ∈ diamondUnits G, ∃ h ∈ diamondHubs G d, h ∈ C := fun d hd ↦
    ⟨hubChoice d, by dsimp only [hubChoice]; split_ifs; exact (hhub_nonempty d hd).choose_spec,
      G.subset_zeroForcingClosure _ (Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨d, hd, rfl⟩)))⟩
  have htri_ext : ∀ (i : Fin T) (u : TriangleVert G), triOf hconn hclaw hcubic hnk4 u = idx i →
      (a i).1 ∈ C → (b i).1 ∈ C → (c i).1 ∈ C → u.1 ∈ C ∧ triVertExt G hcubic
        ((mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 u).2)
        (mem_triOf hconn hclaw hcubic hnk4 u) ∈ C := by
    intro i u hu_tri haC hbC hcC
    have hu_mem_idx : u.1 ∈ ({(a i).1, (b i).1, (c i).1} : Finset V) := by
      rw [← hidx_triple i]; exact (triOf_eq_iff hconn hclaw hcubic hnk4 u (idx i)).mp hu_tri
    have htu := (mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 u).2
    have hu_mem := mem_triOf hconn hclaw hcubic hnk4 u
    let extu := triVertExt G hcubic htu hu_mem
    have hext_not : extu ∉ ({(a i).1, (b i).1, (c i).1} : Finset V) := by
      rw [← hidx_triple i, ← hu_tri]; exact triVertExt_notMem hcubic htu hu_mem
    have hmem_of : ∀ x ∈ ({(a i).1, (b i).1, (c i).1} : Finset V),
        x ∈ (triOf hconn hclaw hcubic hnk4 u).1 :=
      fun x hx ↦ by rw [hu_tri, hidx_triple i]; exact hx
    have hpair_force : ∀ {y z : V}, y ∈ ({(a i).1, (b i).1, (c i).1} : Finset V) →
        z ∈ ({(a i).1, (b i).1, (c i).1} : Finset V) →
        u.1 ≠ y → u.1 ≠ z → y ≠ z → y ∈ C → z ∈ C → u.1 ∈ C → extu ∈ C :=
      fun hy hz huy huz hyz hyC hzC huC ↦ mem_closure_of_triple_nbrs hcubic
        (htu.1.isClique hu_mem (hmem_of _ hy) huy) (htu.1.isClique hu_mem (hmem_of _ hz) huz)
        (triVertExt_adj hcubic htu hu_mem) hyz (fun h ↦ hext_not (h ▸ hy))
        (fun h ↦ hext_not (h ▸ hz)) huC hyC hzC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem_idx
    rcases hu_mem_idx with hu_eq | hu_eq | hu_eq
    · refine ⟨hu_eq.symm ▸ haC, hpair_force (by simp) (by simp)
        (hu_eq ▸ Subtype.coe_ne_coe.mpr (hab_ne i)) (hu_eq ▸ Subtype.coe_ne_coe.mpr (hca_ne i).symm)
        (Subtype.coe_ne_coe.mpr (hcb_ne i).symm) hbC hcC (hu_eq.symm ▸ haC)⟩
    · refine ⟨hu_eq.symm ▸ hbC, hpair_force (by simp) (by simp)
        (hu_eq ▸ Subtype.coe_ne_coe.mpr (hab_ne i).symm)
        (hu_eq ▸ Subtype.coe_ne_coe.mpr (hcb_ne i).symm)
        (Subtype.coe_ne_coe.mpr (hca_ne i).symm) haC hcC (hu_eq.symm ▸ hbC)⟩
    · refine ⟨hu_eq.symm ▸ hcC, hpair_force (by simp) (by simp)
        (hu_eq ▸ Subtype.coe_ne_coe.mpr (hca_ne i)) (hu_eq ▸ Subtype.coe_ne_coe.mpr (hcb_ne i))
        (Subtype.coe_ne_coe.mpr (hab_ne i)) haC hbC (hu_eq.symm ▸ hcC)⟩
  have hind : ∀ k ≤ T, ∀ i : Fin T, i.val < k → (a i).1 ∈ C ∧ (b i).1 ∈ C ∧ (c i).1 ∈ C := by
    intro k; induction k with
    | zero => intro _ i hi; omega
    | succ k ih =>
      intro hk i hi; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | hi_eq
      · exact ih (by omega) i hi_lt
      · by_cases hk0 : k = 0
        · obtain rfl : i = 0 := Fin.ext (by simp [hi_eq, hk0])
          have hmemS : ∀ x ∈ (idx 0).1, x ∈ C := fun x hx ↦ G.subset_zeroForcingClosure _
            (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
          exact ⟨hmemS _ (by rw [hidx_triple 0]; simp), hmemS _ (by rw [hidx_triple 0]; simp),
            hmemS _ (by rw [hidx_triple 0]; simp)⟩
        · have hi_eq' : i = ⟨k, by omega⟩ := Fin.ext hi_eq; rw [hi_eq']
          let ik : Fin T := ⟨k, by omega⟩; let iprev : Fin T := ⟨k - 1, by omega⟩
          have hiprev_next : iprev + 1 = ik := by
            ext; simp [iprev, ik, Fin.val_add, Nat.mod_eq_of_lt (by omega : k - 1 + 1 < T)]; omega
          obtain ⟨hap, hbp, hcp⟩ := ih (by omega) iprev (by dsimp [iprev]; omega)
          obtain ⟨hb_C, hextb_C⟩ := htri_ext iprev (b iprev) (hb_tri iprev) hap hbp hcp
          obtain ⟨_, ha_C, hexta_C⟩ :=
            chain_mem_zeroForcingClosure hconn hclaw hcubic hnk4 hhubs_C (b iprev) hb_C hextb_C
          have ha_eq : chainPartner hconn hclaw hcubic hnk4 (b iprev) = a ik := by
            dsimp only [a]; rw [← hiprev_next, add_sub_cancel_right]
          rw [ha_eq] at ha_C hexta_C
          have hc_C : (c ik).1 ∈ C := by
            by_cases hlt : k < (partnerIdx ik).val
            · exact G.subset_zeroForcingClosure _ (Finset.mem_coe.mpr (Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ik, Finset.mem_erase.mpr
                  ⟨fun h0 ↦ by have := congrArg Fin.val h0; dsimp [ik] at this; omega,
                   Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩, rfl⟩))))
            · let j := partnerIdx ik
              have hne : j.val ≠ k := fun h ↦ hpartner_ne ik (Fin.ext h)
              obtain ⟨haj, hbj, hcj⟩ := ih (by omega) j (by omega)
              obtain ⟨hcj_C, hextcj_C⟩ := htri_ext j (c j) (hc_tri j) haj hbj hcj
              obtain ⟨_, hcpj_C, _⟩ :=
                chain_mem_zeroForcingClosure hconn hclaw hcubic hnk4 hhubs_C (c j) hcj_C hextcj_C
              rwa [hpartner_c j, hpartner_invol] at hcpj_C
          have hb_C' : (b ik).1 ∈ C := by
            let aik := a ik
            have hta := (mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 aik).2
            have ha_mem := mem_triOf hconn hclaw hcubic hnk4 aik
            have hb_in : (b ik).1 ∈ (triOf hconn hclaw hcubic hnk4 aik).1 := by
              rw [ha_tri ik, hidx_triple]; simp
            have hc_in : (c ik).1 ∈ (triOf hconn hclaw hcubic hnk4 aik).1 := by
              rw [ha_tri ik, hidx_triple]; simp
            have hext_not := triVertExt_notMem hcubic hta ha_mem
            exact mem_closure_of_triple_nbrs hcubic
              (hta.1.isClique ha_mem hc_in (Subtype.coe_ne_coe.mpr (hca_ne _).symm))
              (triVertExt_adj hcubic hta ha_mem)
              (hta.1.isClique ha_mem hb_in (Subtype.coe_ne_coe.mpr (hab_ne _)))
              (fun h ↦ hext_not (by rw [← h]; exact hc_in)) (Subtype.coe_ne_coe.mpr (hcb_ne _))
              (fun h ↦ hext_not (by rw [h]; exact hb_in)) ha_C hc_C hexta_C
          exact ⟨ha_C, hb_C', hc_C⟩
  have hall_tri : ∀ i : Fin T, (a i).1 ∈ C ∧ (b i).1 ∈ C ∧ (c i).1 ∈ C :=
    fun i ↦ hind T le_rfl i i.isLt
  have hzf_S : G.IsZeroForcingSet (S : Set V) := by
    rw [isZeroForcingSet_iff, Set.eq_univ_iff_forall]; intro v
    have hv_bi : v ∈ (triangleUnits G).biUnion id ∪ (diamondUnits G).biUnion id := by
      rw [biUnion_units_eq_univ hconn hclaw hcubic hnk4]; exact Finset.mem_univ v
    rcases Finset.mem_union.mp hv_bi with hvt | hvd
    · obtain ⟨t, ht, hvt_mem⟩ := Finset.mem_biUnion.mp hvt
      let i := idx.symm ⟨t, ht⟩
      have hteq : t = (idx i).1 := congrArg Subtype.val (idx.apply_symm_apply ⟨t, ht⟩).symm
      rw [id_eq, hteq, hidx_triple i] at hvt_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvt_mem
      obtain ⟨ha_C, hb_C, hc_C⟩ := hall_tri i; rcases hvt_mem with rfl | rfl | rfl <;> assumption
    · obtain ⟨d, hd, hvd_mem⟩ := Finset.mem_biUnion.mp hvd
      obtain ⟨_, _, L, ⟨hconn', hclaw', hcubic', hnk4', u, _, _, hL_eq⟩, hd_L⟩ :=
        exists_bracelet_or_maximalChain_of_mem_diamondUnits hconn hclaw hcubic hnk4 hT_pos hd
      cases (Subsingleton.elim hconn' hconn); cases (Subsingleton.elim hclaw' hclaw)
      cases (Subsingleton.elim hcubic' hcubic); cases (Subsingleton.elim hnk4' hnk4)
      let i := idx.symm (triOf hconn hclaw hcubic hnk4 u)
      obtain ⟨ha_C, hb_C, hc_C⟩ := hall_tri i
      obtain ⟨hu_C, hextu_C⟩ :=
        htri_ext i u (idx.apply_symm_apply (triOf hconn hclaw hcubic hnk4 u)).symm ha_C hb_C hc_C
      exact (chain_mem_zeroForcingClosure hconn hclaw hcubic hnk4 hhubs_C u hu_C hextu_C).1
        d (hL_eq ▸ hd_L) hvd_mem
  calc G.zeroForcingNumber ≤ (S : Set V).ncard := G.zeroForcingNumber_le_of_isZeroForcingSet hzf_S
    _ = S.card := Set.ncard_coe_finset S
    _ ≤ triangleUnitCount G / 2 + diamondUnitCount G + 2 := hS_card

/-- **Lemma 2.10 (full form including $T = 0$)**: If `G` is a finite connected claw-free cubic
graph (`G ≇ K₄`) such that either $T = 0$ (diamond necklace $N_D$) or $M_{G'}$ is Hamiltonian,
then $Z(G) \le \frac{T}{2} + D + 2$. -/
theorem zeroForcingNumber_le_of_triangleUnitCount_eq_zero_or_isHamiltonian
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G))
    (h : triangleUnitCount G = 0 ∨
      IsHamiltonianMultigraph (contractionMultigraph hconn hclaw hcubic hnk4)) :
    G.zeroForcingNumber ≤ triangleUnitCount G / 2 + diamondUnitCount G + 2 := by
  rcases h with hT | hham
  · obtain ⟨hm2, ⟨e⟩⟩ :=
      exists_iso_diamondNecklace_of_triangleUnitCount_eq_zero hconn hclaw hcubic hnk4 hT
    rw [e.zeroForcingNumber_eq, diamondNecklace_zeroForcingNumber hm2, hT]; omega
  · exact zeroForcingNumber_le_of_isHamiltonian_contractionMultigraph hconn hclaw hcubic hnk4 hham

end HamiltonianMultigraphBound

/-! ### 4. Hamiltonian Graphs Have Hamiltonian Contraction Multigraphs (Line 1133) -/

section HamiltonianGraphContraction

private lemma cycle_adj_mod {V : Type*} {G : SimpleGraph V} {v₀ : V}
    (q : G.Walk v₀ v₀) (hq_pos : 0 < q.length) (k : ℕ) :
    G.Adj (q.getVert (k % q.length)) (q.getVert ((k + 1) % q.length)) := by
  have hk_lt := Nat.mod_lt k hq_pos; have hadj := q.adj_getVert_succ hk_lt
  by_cases hlast : k % q.length + 1 = q.length
  · rw [show (k + 1) % q.length = 0 by rw [← Nat.mod_add_mod k q.length 1, hlast, Nat.mod_self],
      q.getVert_zero]; rwa [hlast, q.getVert_length] at hadj
  · rwa [show (k + 1) % q.length = k % q.length + 1 by
      rw [← Nat.mod_add_mod k q.length 1, Nat.mod_eq_of_lt (by omega)]]

private lemma cycle_getVert_mod_inj {V : Type*} {G : SimpleGraph V} {v₀ : V}
    (q : G.Walk v₀ v₀) (hq : q.IsCycle) (hq_pos : 0 < q.length) {a b : ℕ}
    (h : q.getVert (a % q.length) = q.getVert (b % q.length)) :
    a % q.length = b % q.length := by
  let norm : ℕ → ℕ := fun n ↦ if n % q.length = 0 then q.length else n % q.length
  have hnorm_mem : ∀ n, norm n ∈ {i | 1 ≤ i ∧ i ≤ q.length} := fun n ↦ by
    dsimp only [norm]; split_ifs with h0
    · exact ⟨hq_pos, le_rfl⟩
    · exact ⟨Nat.pos_of_ne_zero h0, (Nat.mod_lt n hq_pos).le⟩
  have hget_norm : ∀ n, q.getVert (norm n) = q.getVert (n % q.length) := fun n ↦ by
    dsimp only [norm]; split_ifs with h0
    · rw [h0, q.getVert_length, q.getVert_zero]
    · rfl
  have hnorm_eq := hq.getVert_injOn (hnorm_mem a) (hnorm_mem b)
    ((hget_norm a).trans (h.trans (hget_norm b).symm))
  dsimp only [norm] at hnorm_eq
  have ha_lt := Nat.mod_lt a hq_pos; have hb_lt := Nat.mod_lt b hq_pos
  split_ifs at hnorm_eq with ha0 hb0 hb0 <;> omega

private lemma cycle_getVert_inj_mod {V : Type*} {G : SimpleGraph V} {v₀ : V}
    (q : G.Walk v₀ v₀) (hq : q.IsCycle) (hq_pos : 0 < q.length) {a b : ℕ}
    (hab : a % q.length ≠ b % q.length) :
    q.getVert (a % q.length) ≠ q.getVert (b % q.length) :=
  fun heq ↦ hab (cycle_getVert_mod_inj q hq hq_pos heq)

private lemma mod_add_ne_of_lt {L r d₁ d₂ : ℕ} (hL : 0 < L) (hd₁ : d₁ < L) (hd₂ : d₂ < L)
    (hne : d₁ ≠ d₂) : (r + d₁) % L ≠ (r + d₂) % L := by
  intro hmod; have hr_lt := Nat.mod_lt r hL
  have hdiff : ((r + d₁) % L + (L - r % L)) % L = ((r + d₂) % L + (L - r % L)) % L := by rw [hmod]
  rw [Nat.add_mod ((r + d₁) % L), Nat.mod_mod, ← Nat.add_mod,
    Nat.add_mod ((r + d₂) % L), Nat.mod_mod, ← Nat.add_mod,
    show r + d₁ + (L - r % L) = L * (r / L + 1) + d₁ by
      have := Nat.div_add_mod r L; rw [Nat.mul_add, mul_one]; omega,
    show r + d₂ + (L - r % L) = L * (r / L + 1) + d₂ by
      have := Nat.div_add_mod r L; rw [Nat.mul_add, mul_one]; omega,
    Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hd₁, Nat.mod_eq_of_lt hd₂] at hdiff
  exact hne hdiff

private lemma mod_succ_eq {L a b : ℕ} (hL : 0 < L) (h : (a + 1) % L = b % L) :
    a % L = (b + L - 1) % L := by
  have h1 : (a + 1 + (L - 1)) % L = (b + (L - 1)) % L := by
    rw [Nat.add_mod (a + 1), h, ← Nat.add_mod]
  rwa [show a + 1 + (L - 1) = a + L by omega, Nat.add_mod_right,
    show b + (L - 1) = b + L - 1 by omega] at h1

private lemma mod_pred_eq {L a b : ℕ} (hL : 0 < L) (h : (a + L - 1) % L = b % L) :
    a % L = (b + 1) % L := by
  have h1 : (a + L - 1 + 1) % L = (b + 1) % L := by
    rw [Nat.add_mod (a + L - 1), h, ← Nat.add_mod]
  rwa [show a + L - 1 + 1 = a + L by omega, Nat.add_mod_right] at h1

private lemma cycle_not_adj_on_cycle_of_nbrs {V : Type*} {G : SimpleGraph V} {v₀ : V}
    (q : G.Walk v₀ v₀) (hq : q.IsCycle) (hq_pos : 0 < q.length) (r : ℕ) (u v : V)
    (hu : q.getVert (r % q.length) = u)
    (hup : q.getVert ((r + q.length - 1) % q.length) ≠ v)
    (hun : q.getVert ((r + 1) % q.length) ≠ v) {m : ℕ} (hm : q.getVert (m % q.length) = v) :
    q.getVert ((m + q.length - 1) % q.length) ≠ u ∧ q.getVert ((m + 1) % q.length) ≠ u :=
  ⟨fun hp ↦ hun (by rw [← mod_pred_eq hq_pos (cycle_getVert_mod_inj q hq hq_pos (hp.trans hu.symm)),
      hm]),
   fun hn ↦ hup (by rw [← mod_succ_eq hq_pos (cycle_getVert_mod_inj q hq hq_pos (hn.trans hu.symm)),
      hm])⟩

private lemma cycle_nbr_pair_of_deg_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ : V} (q : G.Walk v₀ v₀) (hq : q.IsCycle)
    (hq_ge : 3 ≤ q.length) (m : ℕ) {x y z : V}
    (hN : G.neighborFinset (q.getVert (m % q.length)) = {x, y, z})
    (hprev_ne : q.getVert ((m + q.length - 1) % q.length) ≠ z)
    (hnext_ne : q.getVert ((m + 1) % q.length) ≠ z) :
    q.getVert ((m + q.length - 1) % q.length) ≠ q.getVert ((m + 1) % q.length) ∧
    (q.getVert ((m + q.length - 1) % q.length) = x ∧ q.getVert ((m + 1) % q.length) = y ∨
     q.getVert ((m + q.length - 1) % q.length) = y ∧ q.getVert ((m + 1) % q.length) = x) := by
  have hq_pos : 0 < q.length := by omega
  let p := q.getVert ((m + q.length - 1) % q.length); let n := q.getVert ((m + 1) % q.length)
  have hne : p ≠ n := cycle_getVert_inj_mod q hq hq_pos fun hmod ↦
    mod_add_ne_of_lt hq_pos (by omega : q.length - 1 < q.length) (by omega : 1 < q.length)
      (by omega : q.length - 1 ≠ 1) (r := m)
      (by rwa [show m + (q.length - 1) = m + q.length - 1 by omega])
  have hp_adj : G.Adj (q.getVert (m % q.length)) p := by
    have hadj := cycle_adj_mod q hq_pos (m + q.length - 1)
    rw [show m + q.length - 1 + 1 = m + q.length by omega, Nat.add_mod_right] at hadj
    exact hadj.symm
  have hp_in : p ∈ ({x, y, z} : Finset V) :=
    hN ▸ (mem_neighborFinset G (q.getVert (m % q.length)) p).mpr hp_adj
  have hn_in : n ∈ ({x, y, z} : Finset V) :=
    hN ▸ (mem_neighborFinset G (q.getVert (m % q.length)) n).mpr (cycle_adj_mod q hq_pos m)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in hn_in
  have hp_xy : p = x ∨ p = y := hp_in.elim Or.inl (fun h ↦ Or.inr (h.resolve_right hprev_ne))
  have hn_xy : n = x ∨ n = y := hn_in.elim Or.inl (fun h ↦ Or.inr (h.resolve_right hnext_ne))
  refine ⟨hne, ?_⟩
  rcases hp_xy with hp | hp <;> rcases hn_xy with hn | hn
  · exact absurd (hp.trans hn.symm) hne
  · exact Or.inl ⟨hp, hn⟩
  · exact Or.inr ⟨hp, hn⟩
  · exact absurd (hp.trans hn.symm) hne

private lemma cycle_exists_getVert {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v₀ : V}
    {q : G.Walk v₀ v₀} (hq : q.IsHamiltonianCycle) (w : V) :
    ∃ m < q.length, q.getVert m = w := by
  obtain ⟨n, hn_eq, hn_le⟩ := Walk.mem_support_iff_exists_getVert.mp (hq.mem_support w)
  rcases Nat.lt_or_eq_of_le hn_le with hlt | rfl
  · exact ⟨n, hlt, hn_eq⟩
  · refine ⟨0, ?_, by rw [q.getVert_zero, ← q.getVert_length, hn_eq]⟩
    cases q with | nil => exact absurd rfl hq.isCycle.ne_nil | cons _ _ => simp

private lemma triangle_block_of_entry {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hclaw : G.IsClawFree)
    (hcubic : G.IsRegularOfDegree 3) (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G))
    {v₀ : V} (q : G.Walk v₀ v₀) (hq : q.IsHamiltonianCycle) (hcard_gt : 3 < Fintype.card V)
    (r : ℕ) (x : TriangleVert G) (hx : q.getVert (r % q.length) = x.1)
    (hprev : q.getVert ((r + q.length - 1) % q.length) ∉ (triOf hconn hclaw hcubic hnk4 x).1) :
    ∃ y : TriangleVert G,
      triOf hconn hclaw hcubic hnk4 y = triOf hconn hclaw hcubic hnk4 x ∧ y ≠ x ∧
      q.getVert ((r + 2) % q.length) = y.1 ∧
      q.getVert ((r + 3) % q.length) = triVertExt G hcubic
        ((mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 y).2)
        (mem_triOf hconn hclaw hcubic hnk4 y) ∧
      ∀ s : ℕ, s < 3 → unitOf G hconn hclaw hcubic hnk4 (q.getVert ((r + s) % q.length)) =
        (triOf hconn hclaw hcubic hnk4 x).1 := by
  have hq_len : q.length = Fintype.card V := hq.length_eq; have hq_pos : 0 < q.length := by omega
  let t := triOf hconn hclaw hcubic hnk4 x
  have ht := (mem_triangleUnits_iff G t.1).mp t.2
  have hx_mem : x.1 ∈ t.1 := mem_triOf hconn hclaw hcubic hnk4 x
  let extx := triVertExt G hcubic ht hx_mem
  have hprev_eq : q.getVert ((r + q.length - 1) % q.length) = extx := by
    refine triVertExt_unique hcubic ht hx_mem hprev ?_
    have hadj := cycle_adj_mod q hq_pos (r + q.length - 1)
    rw [show r + q.length - 1 + 1 = r + q.length by omega, Nat.add_mod_right, hx] at hadj
    exact hadj.symm
  let w₁ := q.getVert ((r + 1) % q.length)
  have hadj_xw1 : G.Adj x.1 w₁ := by rw [← hx]; exact cycle_adj_mod q hq_pos r
  have hw1_ne_ext : w₁ ≠ extx := by
    rw [← hprev_eq]; refine cycle_getVert_inj_mod q hq.isCycle hq_pos fun hmod ↦
      mod_add_ne_of_lt hq_pos (by omega : 1 < q.length) (by omega : q.length - 1 < q.length)
        (by omega) (r := r) (by rwa [show r + (q.length - 1) = r + q.length - 1 by omega])
  have hw1_mem : w₁ ∈ t.1 :=
    by_contra fun hnot ↦ hw1_ne_ext (triVertExt_unique hcubic ht hx_mem hnot hadj_xw1)
  have hw1_ne_x : w₁ ≠ x.1 := (G.ne_of_adj hadj_xw1).symm
  obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.mp (by
    have hsub : ({x.1, w₁} : Finset V) ⊆ t.1 := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    rw [Finset.card_sdiff_of_subset hsub, ht.card_eq, Finset.card_pair hw1_ne_x.symm])
  have hy₀_mem : y₀ ∈ t.1 \ {x.1, w₁} := by rw [hy₀]; simp
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hy₀_mem
  obtain ⟨hy₀_in, hy₀_nex, hy₀_new1⟩ := hy₀_mem
  have ht_eq : t.1 = {x.1, w₁, y₀} := by
    symm; refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · rw [ht.card_eq, Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hy₀_new1)]
      simp [hw1_ne_x.symm, Ne.symm hy₀_nex]
  let w₂ := q.getVert ((r + 2) % q.length)
  have hw2_ne_x : w₂ ≠ x.1 := by
    rw [← hx]; refine cycle_getVert_inj_mod q hq.isCycle hq_pos ?_
    simpa using mod_add_ne_of_lt hq_pos (by omega : 2 < q.length)
      (by omega : 0 < q.length) (by omega)
  let w1v : TriangleVert G := ⟨w₁, t.1, t.2, hw1_mem⟩
  have hw1_tri : (triOf hconn hclaw hcubic hnk4 w1v).1 = t.1 :=
    congrArg Subtype.val ((triOf_eq_iff hconn hclaw hcubic hnk4 w1v t).mpr hw1_mem)
  have htw1 := (mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 w1v).2
  have hw1_m := mem_triOf hconn hclaw hcubic hnk4 w1v
  let extw1 := triVertExt G hcubic htw1 hw1_m
  have hext_w1_not : extw1 ∉ t.1 := by rw [← hw1_tri]; exact triVertExt_notMem hcubic htw1 hw1_m
  have hNw1 : G.neighborFinset w₁ = {x.1, y₀, extw1} :=
    neighborFinset_eq_triple_hb hcubic hadj_xw1.symm
      (ht.1.isClique hw1_mem hy₀_in (Ne.symm hy₀_new1)) (triVertExt_adj hcubic htw1 hw1_m)
      (Ne.symm hy₀_nex) (fun h ↦ hext_w1_not (h ▸ hx_mem)) (fun h ↦ hext_w1_not (h ▸ hy₀_in))
  have hw2_eq_y0 : w₂ = y₀ := by
    have hw2_in : w₂ ∈ G.neighborFinset w₁ :=
      (mem_neighborFinset G w₁ w₂).mpr (cycle_adj_mod q hq_pos (r + 1))
    rw [hNw1] at hw2_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hw2_in
    rcases hw2_in with hw2_x | hw2_y0 | hw2_ext
    · exact absurd hw2_x hw2_ne_x
    · exact hw2_y0
    · exfalso; obtain ⟨m, hm_lt, hm_eq⟩ := cycle_exists_getVert hq y₀
      have hm_eq' : q.getVert (m % q.length) = y₀ := by rwa [Nat.mod_eq_of_lt hm_lt]
      let yv : TriangleVert G := ⟨y₀, t.1, t.2, hy₀_in⟩
      have hy_tri : (triOf hconn hclaw hcubic hnk4 yv).1 = t.1 :=
        congrArg Subtype.val ((triOf_eq_iff hconn hclaw hcubic hnk4 yv t).mpr hy₀_in)
      have hty := (mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 yv).2
      have hy_m := mem_triOf hconn hclaw hcubic hnk4 yv
      have hext_y_not : triVertExt G hcubic hty hy_m ∉ t.1 := by
        rw [← hy_tri]; exact triVertExt_notMem hcubic hty hy_m
      have hNy : G.neighborFinset (q.getVert (m % q.length)) =
          {triVertExt G hcubic hty hy_m, x.1, w₁} := by
        rw [hm_eq']; exact neighborFinset_eq_triple_hb hcubic (triVertExt_adj hcubic hty hy_m)
          (ht.1.isClique hy₀_in hx_mem hy₀_nex) (ht.1.isClique hy₀_in hw1_mem hy₀_new1)
          (fun h ↦ hext_y_not (h ▸ hx_mem)) (fun h ↦ hext_y_not (h ▸ hw1_mem)) hw1_ne_x.symm
      have hw1_prev : q.getVert (((r + 1) + q.length - 1) % q.length) ≠ y₀ := by
        rw [show r + 1 + q.length - 1 = r + q.length by omega, Nat.add_mod_right, hx]
        exact Ne.symm hy₀_nex
      have hw1_next : q.getVert (((r + 1) + 1) % q.length) ≠ y₀ := by
        change w₂ ≠ y₀; rw [hw2_ext]; exact fun h ↦ hext_w1_not (h ▸ hy₀_in)
      obtain ⟨hprev_y, hnext_y⟩ := cycle_not_adj_on_cycle_of_nbrs q hq.isCycle hq_pos
        (r + 1) w₁ y₀ rfl hw1_prev hw1_next hm_eq'
      obtain ⟨_, ⟨_, hnx⟩ | ⟨hpx, _⟩⟩ :=
        cycle_nbr_pair_of_deg_three q hq.isCycle (by omega) m hNy hprev_y hnext_y
      · exact (cycle_not_adj_on_cycle_of_nbrs q hq.isCycle hq_pos r x.1 y₀ hx
          (fun h ↦ hprev (h ▸ hy₀_in)) (Ne.symm hy₀_new1) hm_eq').2 hnx
      · exact (cycle_not_adj_on_cycle_of_nbrs q hq.isCycle hq_pos r x.1 y₀ hx
          (fun h ↦ hprev (h ▸ hy₀_in)) (Ne.symm hy₀_new1) hm_eq').1 hpx
  let y : TriangleVert G := ⟨y₀, t.1, t.2, hy₀_in⟩
  have hy_tri : triOf hconn hclaw hcubic hnk4 y = t :=
    (triOf_eq_iff hconn hclaw hcubic hnk4 y t).mpr hy₀_in
  have hw3_ext : q.getVert ((r + 3) % q.length) = triVertExt G hcubic
      ((mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 y).2)
      (mem_triOf hconn hclaw hcubic hnk4 y) := by
    have hty := (mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 y).2
    refine triVertExt_unique hcubic hty (mem_triOf hconn hclaw hcubic hnk4 y) ?_ (by
      change G.Adj y₀ (q.getVert ((r + 3) % q.length))
      rw [← hw2_eq_y0]; exact cycle_adj_mod q hq_pos (r + 2))
    rw [show (triOf hconn hclaw hcubic hnk4 y).1 = t.1 from congrArg Subtype.val hy_tri,
      ht_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    have hlt_len : ∀ k < 3, (r + k) % q.length ≠ (r + 3) % q.length →
        q.getVert ((r + k) % q.length) ≠ q.getVert ((r + 3) % q.length) :=
      fun _ _ ↦ cycle_getVert_inj_mod q hq.isCycle hq_pos
    rintro (h | h | h)
    · exact hlt_len 0 (by omega) (mod_add_ne_of_lt hq_pos (by omega : 0 < q.length)
        (by omega : 3 < q.length) (by omega)) (by simp [(h.trans hx.symm).symm])
    · exact hlt_len 1 (by omega) (mod_add_ne_of_lt hq_pos (by omega : 1 < q.length)
        (by omega : 3 < q.length) (by omega)) h.symm
    · exact hlt_len 2 (by omega) (mod_add_ne_of_lt hq_pos (by omega : 2 < q.length)
        (by omega : 3 < q.length) (by omega)) (h.trans hw2_eq_y0.symm).symm
  refine ⟨y, hy_tri, fun h ↦ hy₀_nex (congrArg Subtype.val h), hw2_eq_y0, hw3_ext, fun s hs ↦ ?_⟩
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
  · rw [add_zero, hx]; exact unitOf_eq_of_mem hconn hclaw hcubic hnk4 hx_mem (Or.inl ht)
  · exact unitOf_eq_of_mem hconn hclaw hcubic hnk4 hw1_mem (Or.inl ht)
  · exact unitOf_eq_of_mem hconn hclaw hcubic hnk4
      (show q.getVert ((r + 2) % q.length) ∈ t.1 by change w₂ ∈ t.1; rw [hw2_eq_y0]; exact hy₀_in)
      (Or.inl ht)

private lemma diamond_block_of_entry {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hclaw : G.IsClawFree)
    (hcubic : G.IsRegularOfDegree 3) (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G))
    {v₀ : V} (q : G.Walk v₀ v₀) (hq : q.IsHamiltonianCycle) (hcard_gt : 4 < Fintype.card V)
    (r : ℕ) {d : Finset V} (hd : IsDiamondUnit G d) {a : V} (ha : a ∈ diamondTips G d)
    (hcur : q.getVert (r % q.length) = a) (hprev : q.getVert ((r + q.length - 1) % q.length) ∉ d) :
    let b := otherDiamondTip G hcubic hd ha
    q.getVert ((r + 3) % q.length) = b ∧
    q.getVert ((r + 4) % q.length) =
      diamondTipExt G hcubic hd (otherDiamondTip_mem hcubic hd ha) ∧
    ∀ s : ℕ, s < 4 → unitOf G hconn hclaw hcubic hnk4 (q.getVert ((r + s) % q.length)) = d := by
  have hq_len : q.length = Fintype.card V := hq.length_eq; have hq_pos : 0 < q.length := by omega
  obtain ⟨a₀, b₀, c, h, _, hac₀, hah₀, hbc₀, hbh₀, hch, hdeq, htips, _, hnab₀,
    hadj_ch, hadj_ca₀, hadj_cb₀, hadj_ha₀, hadj_hb₀, _, _⟩ := diamondUnit_tips_and_hubs hcubic hd
  set b := otherDiamondTip G hcubic hd ha
  have hab : a ≠ b := (otherDiamondTip_ne hcubic hd ha).symm
  have ha_pair : a = a₀ ∨ a = b₀ := by simpa [htips] using ha
  have hb_pair : b = a₀ ∨ b = b₀ := by simpa [htips] using otherDiamondTip_mem hcubic hd ha
  have ⟨hac, hah, hbc, hbh, hdeq', hnab, hadj_ca, hadj_cb, hadj_ha, hadj_hb⟩ :
      a ≠ c ∧ a ≠ h ∧ b ≠ c ∧ b ≠ h ∧ d = {a, b, c, h} ∧ ¬ G.Adj a b ∧
      G.Adj c a ∧ G.Adj c b ∧ G.Adj h a ∧ G.Adj h b := by
    rcases ha_pair with rfl | rfl <;> rcases hb_pair with hb_eq | hb_eq
    · exact absurd hb_eq hab.symm
    · rw [← hb_eq] at hbc₀ hbh₀ hadj_cb₀ hadj_hb₀ hnab₀ hdeq
      exact ⟨hac₀, hah₀, hbc₀, hbh₀, hdeq, hnab₀, hadj_ca₀, hadj_cb₀, hadj_ha₀, hadj_hb₀⟩
    · rw [← hb_eq] at hac₀ hah₀ hadj_ca₀ hadj_ha₀ hnab₀
      refine ⟨hbc₀, hbh₀, hac₀, hah₀, ?_, fun h' ↦ hnab₀ h'.symm, hadj_cb₀, hadj_ca₀, hadj_hb₀,
        hadj_ha₀⟩
      rw [hdeq, ← hb_eq]; ext z; simp; tauto
    · exact absurd hb_eq hab.symm
  have hprev_eq : q.getVert ((r + q.length - 1) % q.length) = diamondTipExt G hcubic hd ha := by
    refine diamondTipExt_unique hcubic hd ha hprev ?_
    have hadj := cycle_adj_mod q hq_pos (r + q.length - 1)
    rw [show r + q.length - 1 + 1 = r + q.length by omega, Nat.add_mod_right, hcur] at hadj
    exact hadj.symm
  let w₁ := q.getVert ((r + 1) % q.length)
  have hadj_aw1 : G.Adj a w₁ := by rw [← hcur]; exact cycle_adj_mod q hq_pos r
  have hw1_ne_ext : w₁ ≠ diamondTipExt G hcubic hd ha := by
    rw [← hprev_eq]; refine cycle_getVert_inj_mod q hq.isCycle hq_pos fun hmod ↦
      mod_add_ne_of_lt hq_pos (by omega : 1 < q.length) (by omega : q.length - 1 < q.length)
        (by omega) (r := r) (by rwa [show r + (q.length - 1) = r + q.length - 1 by omega])
  have hw1_mem : w₁ ∈ d :=
    by_contra fun hnot ↦ hw1_ne_ext (diamondTipExt_unique hcubic hd ha hnot hadj_aw1)
  have hw1_ch : w₁ = c ∨ w₁ = h := by
    have hm := hw1_mem; simp only [hdeq', Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | heq_b | rfl | rfl
    · exact absurd rfl (G.ne_of_adj hadj_aw1).symm
    · exact absurd (heq_b ▸ hadj_aw1) hnab
    · exact Or.inl rfl
    · exact Or.inr rfl
  have handle_hub : ∀ h₁ h₂ : V, a ≠ h₁ → a ≠ h₂ → b ≠ h₁ → b ≠ h₂ → h₁ ≠ h₂ →
      d = {a, b, h₁, h₂} → G.Adj h₁ h₂ → G.Adj h₁ a → G.Adj h₁ b → G.Adj h₂ a → G.Adj h₂ b →
      w₁ = h₁ → q.getVert ((r + 3) % q.length) = b ∧
      q.getVert ((r + 4) % q.length) =
        diamondTipExt G hcubic hd (otherDiamondTip_mem hcubic hd ha) ∧
      ∀ s : ℕ, s < 4 → unitOf G hconn hclaw hcubic hnk4 (q.getVert ((r + s) % q.length)) = d := by
    intro h₁ h₂ hah₁ hah₂ hbh₁ hbh₂ hh12 hdeq'' hadj12 hadj1a hadj1b hadj2a hadj2b hw1_eq
    have hNa : G.neighborFinset (q.getVert (r % q.length)) =
        {diamondTipExt G hcubic hd ha, h₁, h₂} := by
      rw [hcur]; exact neighborFinset_eq_triple_hb hcubic (diamondTipExt_adj hcubic hd ha)
        hadj1a.symm hadj2a.symm
        (fun heq ↦ diamondTipExt_notMem hcubic hd ha (by rw [heq, hdeq'']; simp))
        (fun heq ↦ diamondTipExt_notMem hcubic hd ha (by rw [heq, hdeq'']; simp)) hh12
    obtain ⟨_, ⟨_, _⟩ | ⟨_, hnext_ext⟩⟩ := cycle_nbr_pair_of_deg_three q hq.isCycle (by omega) r
      hNa (fun heq ↦ hprev (by rw [heq, hdeq'']; simp)) (fun heq ↦ hh12 (hw1_eq.symm.trans heq))
    · obtain ⟨m, hm_lt, hm_eq⟩ := cycle_exists_getVert hq h₂
      have hm_eq' : q.getVert (m % q.length) = h₂ := by rwa [Nat.mod_eq_of_lt hm_lt]
      have hNh2 : G.neighborFinset (q.getVert (m % q.length)) = {h₁, b, a} := by
        rw [hm_eq']; exact neighborFinset_eq_triple_hb hcubic hadj12.symm hadj2b hadj2a
          hbh₁.symm hah₁.symm hab.symm
      obtain ⟨hh2_prev_ne, hh2_next_ne⟩ := cycle_not_adj_on_cycle_of_nbrs q hq.isCycle hq_pos
        r a h₂ hcur (fun h ↦ hprev (by rw [h, hdeq'']; simp))
        (fun h ↦ hh12 (hw1_eq.symm.trans h)) hm_eq'
      obtain ⟨_, ⟨hp_h1, hn_b⟩ | ⟨_, hn_h1⟩⟩ :=
        cycle_nbr_pair_of_deg_three q hq.isCycle (by omega) m hNh2 hh2_prev_ne hh2_next_ne
      · have hm_mod := mod_pred_eq hq_pos
          (cycle_getVert_mod_inj q hq.isCycle hq_pos (hp_h1.trans hw1_eq.symm))
        rw [show r + 1 + 1 = r + 2 by omega] at hm_mod
        have hw2_h2 : q.getVert ((r + 2) % q.length) = h₂ := by rw [← hm_mod, hm_eq']
        have hw3_b : q.getVert ((r + 3) % q.length) = b := by
          have h1 : (m + 1) % q.length = (r + 3) % q.length := by
            rw [Nat.add_mod m 1, hm_mod, ← Nat.add_mod]
          rwa [h1] at hn_b
        have hw4_ext : q.getVert ((r + 4) % q.length) =
            diamondTipExt G hcubic hd (otherDiamondTip_mem hcubic hd ha) := by
          refine diamondTipExt_unique hcubic hd (otherDiamondTip_mem hcubic hd ha) ?_ (by
            change G.Adj b _; rw [← hw3_b]; exact cycle_adj_mod q hq_pos (r + 3))
          simp only [hdeq'', Finset.mem_insert, Finset.mem_singleton]
          have hneq4 : ∀ k < 4, q.getVert ((r + k) % q.length) ≠ q.getVert ((r + 4) % q.length) :=
            fun k hk ↦ cycle_getVert_inj_mod q hq.isCycle hq_pos
              (mod_add_ne_of_lt hq_pos (by omega) (by omega) (by omega))
          rintro (h | h | h | h)
          · exact hneq4 0 (by omega) (by simp [(h.trans hcur.symm).symm])
          · exact hneq4 3 (by omega) (h.trans hw3_b.symm).symm
          · exact hneq4 1 (by omega) (h.trans hw1_eq.symm).symm
          · exact hneq4 2 (by omega) (h.trans hw2_h2.symm).symm
        have hmem_d : ∀ z ∈ ({a, b, h₁, h₂} : Finset V), unitOf G hconn hclaw hcubic hnk4 z = d :=
          fun z hz ↦ unitOf_eq_of_mem hconn hclaw hcubic hnk4 (hdeq'' ▸ hz) (Or.inr hd)
        refine ⟨hw3_b, hw4_ext, fun s hs ↦ ?_⟩
        rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl
        · rw [add_zero, hcur]; exact hmem_d a (by simp)
        · change unitOf G hconn hclaw hcubic hnk4 w₁ = d; rw [hw1_eq]; exact hmem_d h₁ (by simp)
        · rw [hw2_h2]; exact hmem_d h₂ (by simp)
        · rw [hw3_b]; exact hmem_d b (by simp)
      · have hm_mod := mod_succ_eq hq_pos
          (cycle_getVert_mod_inj q hq.isCycle hq_pos (hn_h1.trans hw1_eq.symm))
        rw [show r + 1 + q.length - 1 = r + q.length by omega, Nat.add_mod_right] at hm_mod
        exact absurd (hcur.symm.trans (by rw [← hm_mod, hm_eq'])) hah₂
    · exact absurd (hw1_eq.symm.trans hnext_ext) fun heq ↦
        diamondTipExt_notMem hcubic hd ha (heq ▸ (by rw [hdeq'']; simp))
  rcases hw1_ch with hw1_c | hw1_h
  · exact handle_hub c h hac hah hbc hbh hch hdeq' hadj_ch hadj_ca hadj_cb hadj_ha hadj_hb hw1_c
  · refine handle_hub h c hah hac hbh hbc hch.symm ?_ hadj_ch.symm hadj_ha hadj_hb hadj_ca hadj_cb
      hw1_h
    rw [hdeq']; ext z; simp; tauto

private lemma chain_block_of_entry {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hclaw : G.IsClawFree)
    (hcubic : G.IsRegularOfDegree 3) (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G))
    {v₀ : V} (q : G.Walk v₀ v₀) (hq : q.IsHamiltonianCycle) (hcard_gt : 4 < Fintype.card V) :
    ∀ k r : ℕ, ∀ p₀ : V × V,
      G.Adj p₀.1 p₀.2 → p₀.1 ∉ unitOf G hconn hclaw hcubic hnk4 p₀.2 →
      q.getVert (r % q.length) = p₀.2 → q.getVert ((r + q.length - 1) % q.length) = p₀.1 →
      (∀ j < k, ¬ IsTriangleUnit G
        (unitOf G hconn hclaw hcubic hnk4 ((diamondStubStep hconn hclaw hcubic hnk4)^[j] p₀).2)) →
      let seq := fun j ↦ (diamondStubStep hconn hclaw hcubic hnk4)^[j] p₀
      q.getVert ((r + 4 * k) % q.length) = (seq k).2 ∧
      q.getVert ((r + 4 * k + q.length - 1) % q.length) = (seq k).1 ∧
      ∀ s : ℕ, s < 4 * k → ¬ IsTriangleUnit G
        (unitOf G hconn hclaw hcubic hnk4 (q.getVert ((r + s) % q.length))) := by
  classical
  intro k; induction k with
  | zero =>
    intro r p₀ _ _ hr hr_prev _; simp only [Nat.mul_zero, add_zero, Function.iterate_zero, id_eq]
    exact ⟨hr, hr_prev, fun s hs ↦ by omega⟩
  | succ k ih =>
    intro r p₀ hadj₀ hnot₀ hr hr_prev hno
    have hq_len : q.length = Fintype.card V := hq.length_eq; have hq_pos : 0 < q.length := by omega
    obtain ⟨hk_cur, hk_prev, hk_ntri⟩ :=
      ih r p₀ hadj₀ hnot₀ hr hr_prev (fun j hj ↦ hno j (by omega))
    have hinv := diamondStubStep_iterate_invariant' hconn hclaw hcubic hnk4 hadj₀ hnot₀ k
    set pk := (diamondStubStep hconn hclaw hcubic hnk4)^[k] p₀
    set U := unitOf G hconn hclaw hcubic hnk4 pk.2
    have hntri_k : ¬ IsTriangleUnit G U := hno k (Nat.lt_succ_self k)
    have hd_k : IsDiamondUnit G U :=
      (unitOf_isUnit hconn hclaw hcubic hnk4 pk.2).resolve_left hntri_k
    obtain ⟨hcur_k, _⟩ := (adj_diamondUnit_boundary_iff hcubic hd_k
      (mem_unitOf hconn hclaw hcubic hnk4 pk.2) hinv.2).mp hinv.1.symm
    obtain ⟨hb_cur, hext_cur, hblk⟩ := diamond_block_of_entry hconn hclaw hcubic hnk4 q hq hcard_gt
      (r + 4 * k) hd_k hcur_k hk_cur (by rw [hk_prev]; exact hinv.2)
    have hstep_k : (diamondStubStep hconn hclaw hcubic hnk4)^[k + 1] p₀ =
        (otherDiamondTip G hcubic hd_k hcur_k,
          diamondTipExt G hcubic hd_k (otherDiamondTip_mem hcubic hd_k hcur_k)) := by
      rw [Function.iterate_succ_apply']
      exact diamondStubStep_of_diam hconn hclaw hcubic hnk4 hntri_k hd_k hcur_k
    dsimp only; rw [hstep_k]
    refine ⟨by rwa [show r + 4 * (k + 1) = r + 4 * k + 4 by omega],
      by rwa [show r + 4 * (k + 1) + q.length - 1 = r + 4 * k + 3 + q.length by omega,
        Nat.add_mod_right], fun s hs ↦ ?_⟩
    by_cases hs4 : s < 4 * k
    · exact hk_ntri s hs4
    · have hmod_s : (r + s) % q.length = (r + 4 * k + (s - 4 * k)) % q.length := by
        rw [show r + s = r + 4 * k + (s - 4 * k) by omega]
      rw [hmod_s, hblk (s - 4 * k) (by omega)]; exact hntri_k

/-- Remark in Section 2.3 (line 1133): If `G` is a Hamiltonian claw-free cubic graph (`G ≇ K₄`)
with at least one triangle unit ($T > 0$), then its contraction multigraph $M_{G'}$ is also
Hamiltonian. -/
theorem isHamiltonian_contractionMultigraph_of_isHamiltonian
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G))
    (hT : 0 < triangleUnitCount G) (hham : G.IsHamiltonian) :
    IsHamiltonianMultigraph (contractionMultigraph hconn hclaw hcubic hnk4) := by
  classical
  have hT_even : Even (triangleUnitCount G) := even_triangleUnitCount hconn hclaw hcubic hnk4
  have hT_ge_two : 2 ≤ triangleUnitCount G := by obtain ⟨m, hm⟩ := hT_even; omega
  have hcard_gt : 4 < Fintype.card V := by
    have hcard := card_eq_three_mul_add_four_mul hconn hclaw hcubic hnk4; omega
  obtain ⟨v₀, q, hq⟩ := show ∃ a, ∃ p : G.Walk a a, p.IsHamiltonianCycle from hham (by omega)
  have hq_len : q.length = Fintype.card V := hq.length_eq
  have hq_pos : 0 < q.length := by omega
  obtain ⟨t₀, ht₀_mem⟩ := Finset.card_pos.mp hT
  have ht₀ : IsTriangleUnit G t₀ := (mem_triangleUnits_iff G t₀).mp ht₀_mem
  obtain ⟨w₀, hw₀_mem⟩ := Finset.card_pos.mp (by rw [ht₀.card_eq]; omega)
  have hex_entry : ∃ m < q.length, q.getVert m ∈ t₀ ∧
      q.getVert ((m + q.length - 1) % q.length) ∉ t₀ := by
    obtain ⟨u₀, hu₀⟩ := Finset.sdiff_nonempty.mpr (show ¬ (Finset.univ : Finset V) ⊆ t₀ from
      fun hsub ↦ by
        have := (Finset.card_le_card hsub).trans (by rw [ht₀.card_eq]); simp at this; omega)
    rw [Finset.mem_sdiff] at hu₀
    obtain ⟨m₁, hm₁_lt, hm₁_eq⟩ := cycle_exists_getVert hq u₀
    obtain ⟨m₂, hm₂_lt, hm₂_eq⟩ := cycle_exists_getVert hq w₀
    have hexP : ∃ k : ℕ, q.getVert ((m₁ + k) % q.length) ∈ t₀ := ⟨m₂ + q.length - m₁, by
      rw [Nat.add_sub_cancel' (Nat.le_add_left_of_le hm₁_lt.le), Nat.add_mod_right,
        Nat.mod_eq_of_lt hm₂_lt, hm₂_eq]; exact hw₀_mem⟩
    let k₀ := Nat.find hexP
    have hk₀_pos : 0 < k₀ := by_contra fun h0 ↦ hu₀.2 (by
      have hspec := Nat.find_spec hexP
      change q.getVert ((m₁ + k₀) % q.length) ∈ t₀ at hspec
      rwa [show k₀ = 0 by omega, add_zero, Nat.mod_eq_of_lt hm₁_lt, hm₁_eq] at hspec)
    refine ⟨(m₁ + k₀) % q.length, Nat.mod_lt _ hq_pos, Nat.find_spec hexP, ?_⟩
    rw [show (m₁ + k₀) % q.length + q.length - 1 = (m₁ + k₀) % q.length + (q.length - 1) by omega,
      Nat.add_mod ((m₁ + k₀) % q.length), Nat.mod_mod, ← Nat.add_mod,
      show m₁ + k₀ + (q.length - 1) = m₁ + (k₀ - 1) + q.length by omega, Nat.add_mod_right]
    exact Nat.find_min hexP (by omega)
  obtain ⟨m₀, hm₀_lt, hm₀_in, hm₀_prev⟩ := hex_entry
  let x₀ : TriangleVert G := ⟨q.getVert m₀, t₀, ht₀_mem, hm₀_in⟩
  have hx₀_tri : (triOf hconn hclaw hcubic hnk4 x₀).1 = t₀ :=
    congrArg Subtype.val ((triOf_eq_iff hconn hclaw hcubic hnk4 x₀ ⟨t₀, ht₀_mem⟩).mpr hm₀_in)
  have hstep : ∀ (r : ℕ) (x : TriangleVert G), q.getVert (r % q.length) = x.1 →
      q.getVert ((r + q.length - 1) % q.length) ∉ (triOf hconn hclaw hcubic hnk4 x).1 →
      ∃ (y x' : TriangleVert G) (k : ℕ),
        triOf hconn hclaw hcubic hnk4 y = triOf hconn hclaw hcubic hnk4 x ∧ y ≠ x ∧
        chainPartner hconn hclaw hcubic hnk4 y = x' ∧
        q.getVert ((r + (3 + 4 * k)) % q.length) = x'.1 ∧
        q.getVert ((r + (3 + 4 * k) + q.length - 1) % q.length) ∉
          (triOf hconn hclaw hcubic hnk4 x').1 ∧
        (∀ s : ℕ, s < 3 + 4 * k →
          let u := unitOf G hconn hclaw hcubic hnk4 (q.getVert ((r + s) % q.length))
          (s < 3 → u = (triOf hconn hclaw hcubic hnk4 x).1) ∧
          (3 ≤ s → ¬ IsTriangleUnit G u)) := by
    intro r x hx hx_prev
    obtain ⟨y, hy_tri, hy_ne, _, hy_ext, hblk_t⟩ :=
      triangle_block_of_entry hconn hclaw hcubic hnk4 q hq (by omega) r x hx hx_prev
    obtain ⟨k, _, _, hno_k, hx'_eq, _⟩ := chainPartner_spec hconn hclaw hcubic hnk4 y
    let hty := (mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 y).2
    let hy_m := mem_triOf hconn hclaw hcubic hnk4 y
    let p₀ := (y.1, triVertExt G hcubic hty hy_m)
    have hadj₀ : G.Adj p₀.1 p₀.2 := triVertExt_adj hcubic hty hy_m
    have hnot₀ : p₀.1 ∉ unitOf G hconn hclaw hcubic hnk4 p₀.2 := fun hm ↦ by
      have heq := unitOf_eq_of_mem_of_mem hconn hclaw hcubic hnk4 hm
      change unitOf G hconn hclaw hcubic hnk4 y.1 = unitOf G hconn hclaw hcubic hnk4 p₀.2 at heq
      exact triVertExt_notMem hcubic hty hy_m ((Finset.ext_iff.mp heq _).mpr (mem_unitOf ..))
    have hprev_r3 : q.getVert ((r + 3 + q.length - 1) % q.length) = p₀.1 := by
      rwa [show r + 3 + q.length - 1 = r + 2 + q.length by omega, Nat.add_mod_right]
    obtain ⟨hk_cur, hk_prev, hk_ntri⟩ := chain_block_of_entry hconn hclaw hcubic hnk4 q hq hcard_gt
      k (r + 3) p₀ hadj₀ hnot₀ hy_ext hprev_r3 hno_k
    let x' := chainPartner hconn hclaw hcubic hnk4 y
    have hx'_cur : q.getVert ((r + (3 + 4 * k)) % q.length) = x'.1 := by
      rw [show r + (3 + 4 * k) = r + 3 + 4 * k by omega, hk_cur, ← hx'_eq]
    have hx'_prev_not : q.getVert ((r + (3 + 4 * k) + q.length - 1) % q.length) ∉
        (triOf hconn hclaw hcubic hnk4 x').1 := by
      rw [show r + (3 + 4 * k) + q.length - 1 = r + 3 + 4 * k + q.length - 1 by omega, hk_prev]
      have hinv := diamondStubStep_iterate_invariant' hconn hclaw hcubic hnk4 hadj₀ hnot₀ k
      rw [show (triOf hconn hclaw hcubic hnk4 x').1 = unitOf G hconn hclaw hcubic hnk4
        ((diamondStubStep hconn hclaw hcubic hnk4)^[k] p₀).2 from by rw [← hx'_eq]; rfl]
      exact hinv.2
    refine ⟨y, x', k, hy_tri, hy_ne, rfl, hx'_cur, hx'_prev_not,
      fun s hs ↦ ⟨fun hs3 ↦ hblk_t s hs3, fun hs3 ↦ ?_⟩⟩
    have h1 := hk_ntri (s - 3) (by omega); rwa [show r + 3 + (s - 3) = r + s by omega] at h1
  let stepFn : ℕ × TriangleVert G → ℕ × TriangleVert G := fun p ↦
    if h : q.getVert (p.1 % q.length) = p.2.1 ∧
        q.getVert ((p.1 + q.length - 1) % q.length) ∉ (triOf hconn hclaw hcubic hnk4 p.2).1 then
      let s := hstep p.1 p.2 h.1 h.2
      (p.1 + (3 + 4 * s.choose_spec.choose_spec.choose), s.choose_spec.choose)
    else p
  have hstep_apply : ∀ (p : ℕ × TriangleVert G) (h1 : q.getVert (p.1 % q.length) = p.2.1)
      (h2 : q.getVert ((p.1 + q.length - 1) % q.length) ∉ (triOf hconn hclaw hcubic hnk4 p.2).1),
      stepFn p = (p.1 + (3 + 4 * (hstep p.1 p.2 h1 h2).choose_spec.choose_spec.choose),
        (hstep p.1 p.2 h1 h2).choose_spec.choose) := fun p h1 h2 ↦ by
    dsimp only [stepFn]; split_ifs with hcond <;> [rfl; exact absurd ⟨h1, h2⟩ hcond]
  let seq : ℕ → ℕ × TriangleVert G := fun i ↦ stepFn^[i] (m₀, x₀)
  have hinv_seq : ∀ i : ℕ, q.getVert ((seq i).1 % q.length) = (seq i).2.1 ∧
      q.getVert (((seq i).1 + q.length - 1) % q.length) ∉
        (triOf hconn hclaw hcubic hnk4 (seq i).2).1 := by
    intro i; induction i with
    | zero => exact ⟨by simp [seq, Nat.mod_eq_of_lt hm₀_lt]; rfl, by simpa [seq, hx₀_tri]⟩
    | succ i ih =>
      dsimp only [seq]; rw [Function.iterate_succ_apply']
      have hs := (hstep (seq i).1 (seq i).2 ih.1 ih.2).choose_spec.choose_spec.choose_spec
      change q.getVert ((stepFn (seq i)).1 % q.length) = (stepFn (seq i)).2.1 ∧
        q.getVert (((stepFn (seq i)).1 + q.length - 1) % q.length) ∉
          (triOf hconn hclaw hcubic hnk4 (stepFn (seq i)).2).1
      rw [hstep_apply (seq i) ih.1 ih.2]; exact ⟨hs.2.2.2.1, hs.2.2.2.2.1⟩
  have hseq_prop : ∀ i : ℕ, q.getVert ((seq i).1 % q.length) = (seq i).2.1 ∧
      q.getVert (((seq i).1 + q.length - 1) % q.length) ∉
        (triOf hconn hclaw hcubic hnk4 (seq i).2).1 ∧
      ∃ (yi : TriangleVert G) (ki : ℕ),
        triOf hconn hclaw hcubic hnk4 yi = triOf hconn hclaw hcubic hnk4 (seq i).2 ∧
        yi ≠ (seq i).2 ∧ chainPartner hconn hclaw hcubic hnk4 yi = (seq (i + 1)).2 ∧
        (seq (i + 1)).1 = (seq i).1 + (3 + 4 * ki) ∧
        (∀ s : ℕ, s < 3 + 4 * ki →
          let u := unitOf G hconn hclaw hcubic hnk4 (q.getVert (((seq i).1 + s) % q.length))
          (s < 3 → u = (triOf hconn hclaw hcubic hnk4 (seq i).2).1) ∧
          (3 ≤ s → ¬ IsTriangleUnit G u)) := by
    intro i; obtain ⟨h1, h2⟩ := hinv_seq i
    have hsp : seq (i + 1) =
        ((seq i).1 + (3 + 4 * (hstep (seq i).1 (seq i).2 h1 h2).choose_spec.choose_spec.choose),
          (hstep (seq i).1 (seq i).2 h1 h2).choose_spec.choose) := by
      dsimp only [seq]; rw [Function.iterate_succ_apply']; exact hstep_apply (seq i) h1 h2
    have hs := (hstep (seq i).1 (seq i).2 h1 h2).choose_spec.choose_spec.choose_spec
    exact ⟨h1, h2, _, _, hs.1, hs.2.1, by rw [hsp]; exact hs.2.2.1, by rw [hsp], hs.2.2.2.2.2⟩
  let pos : ℕ → ℕ := fun i ↦ (seq i).1
  let vert : ℕ → TriangleVert G := fun i ↦ (seq i).2
  let tri : ℕ → triangleUnits G := fun i ↦ triOf hconn hclaw hcubic hnk4 (vert i)
  have hpos_zero : pos 0 = m₀ := rfl
  have hpos_strict : StrictMono pos := strictMono_nat_of_lt_succ fun i ↦ by
    obtain ⟨_, _, _, ki, _, _, _, hpi, _⟩ := hseq_prop i; change (seq i).1 < (seq (i + 1)).1; omega
  have hex_ge : ∃ M : ℕ, m₀ + q.length ≤ pos M := ⟨m₀ + q.length, hpos_strict.id_le _⟩
  let M := Nat.find hex_ge
  have hM_ge : m₀ + q.length ≤ pos M := Nat.find_spec hex_ge
  have hM_pos : 0 < M := by_contra fun h0 ↦ by rw [show M = 0 by omega, hpos_zero] at hM_ge; omega
  have hM_lt_prev : pos (M - 1) < m₀ + q.length :=
    by_contra fun hge ↦ Nat.find_min hex_ge (by omega : M - 1 < M) (by omega)
  have hpos_M_eq : pos M = m₀ + q.length := by
    obtain ⟨_, _, _, kM, _, _, _, hpM, hblkM⟩ := hseq_prop (M - 1)
    change pos (M - 1 + 1) = pos (M - 1) + (3 + 4 * kM) at hpM
    rw [show M - 1 + 1 = M by omega] at hpM
    by_contra hne; let s := m₀ + q.length - pos (M - 1)
    obtain ⟨htri_blk, hntri_blk⟩ := hblkM s (by omega)
    rw [show pos (M - 1) + s = m₀ + q.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hm₀_lt]
      at htri_blk hntri_blk
    by_cases hs3 : s < 3
    · have htri_eq : (tri (M - 1)).1 = t₀ := by rw [← hx₀_tri, ← htri_blk hs3]; rfl
      have hpu := (hblkM (s - 1) (by omega)).1 (by omega)
      rw [show pos (M - 1) + (s - 1) = m₀ + q.length - 1 by omega] at hpu
      change unitOf G hconn hclaw hcubic hnk4 (q.getVert ((m₀ + q.length - 1) % q.length)) =
        (tri (M - 1)).1 at hpu
      rw [htri_eq] at hpu; exact hm₀_prev (hpu ▸ mem_unitOf hconn hclaw hcubic hnk4 _)
    · exact hntri_blk (by omega) (by
        change IsTriangleUnit G (triOf hconn hclaw hcubic hnk4 x₀).1; rw [hx₀_tri]; exact ht₀)
  have hget_inj : ∀ a b : ℕ, m₀ ≤ a → a < m₀ + q.length → m₀ ≤ b → b < m₀ + q.length →
      q.getVert (a % q.length) = q.getVert (b % q.length) → a = b := fun a b _ _ _ _ hq_eq ↦
    by_contra fun _ ↦ mod_add_ne_of_lt hq_pos (by omega : a - m₀ < q.length)
      (by omega : b - m₀ < q.length) (by omega : a - m₀ ≠ b - m₀) (r := m₀) (by
        rw [show m₀ + (a - m₀) = a by omega, show m₀ + (b - m₀) = b by omega]
        exact cycle_getVert_mod_inj q hq.isCycle hq_pos hq_eq)
  have htri_inj_pos : ∀ i j : ℕ, i < M → j < M → tri i = tri j → i = j := by
    suffices haux : ∀ i j : ℕ, i < j → j < M → tri i = tri j → False by
      intro i j hi hj hij; rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact absurd hij (haux i j hlt hj)
      · rfl
      · exact absurd hij.symm (haux j i hgt hi)
    intro i j hij hj htri_eq
    have hpi_ge : m₀ ≤ pos i := hpos_zero ▸ hpos_strict.monotone (Nat.zero_le i)
    have hpj_ge : m₀ ≤ pos j := hpos_zero ▸ hpos_strict.monotone (Nat.zero_le j)
    have hpi_lt : pos i + 2 < m₀ + q.length := by
      obtain ⟨_, _, _, ki, _, _, _, hpi, _⟩ := hseq_prop i
      have := hpos_strict.monotone (by omega : i + 1 ≤ M - 1)
      change pos (i + 1) = pos i + (3 + 4 * ki) at hpi; omega
    have hpj_lt : pos j < m₀ + q.length := by have := hpos_strict.lt_iff_lt.mpr hj; omega
    have htri_mem : ∀ n s : ℕ, s < 3 → q.getVert ((pos n + s) % q.length) ∈ (tri n).1 :=
      fun n s hs ↦ by
      have hu := ((hseq_prop n).2.2.choose_spec.choose_spec.2.2.2.2 s (by omega)).1 hs
      change unitOf G hconn hclaw hcubic hnk4 (q.getVert ((pos n + s) % q.length)) = (tri n).1 at hu
      rw [← hu]; exact mem_unitOf hconn hclaw hcubic hnk4 _
    have hneq : ∀ a b : ℕ, m₀ ≤ a → a < b → b < m₀ + q.length →
        q.getVert (a % q.length) ≠ q.getVert (b % q.length) :=
      fun a b ha hab hb h ↦ by have := hget_inj a b ha (by omega) (by omega) hb h; omega
    have hti_eq : (tri i).1 = {q.getVert (pos i % q.length),
        q.getVert ((pos i + 1) % q.length), q.getVert ((pos i + 2) % q.length)} := by
      symm; refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> [simpa using htri_mem i 0 (by omega);
          exact htri_mem i 1 (by omega); exact htri_mem i 2 (by omega)]
      · rw [((mem_triangleUnits_iff G _).mp (tri i).2).card_eq, Finset.card_insert_of_notMem
          (by simp [hneq (pos i) (pos i + 1) hpi_ge (by omega) (by omega),
            hneq (pos i) (pos i + 2) hpi_ge (by omega) hpi_lt]),
          Finset.card_pair (hneq (pos i + 1) (pos i + 2) (by omega) (by omega) hpi_lt)]
    have hpj_mem : q.getVert (pos j % q.length) ∈ (tri i).1 := by
      rw [congrArg Subtype.val htri_eq]; simpa using htri_mem j 0 (by omega)
    rw [hti_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hpj_mem
    have hpi1_le : pos i + 3 ≤ pos j := by
      obtain ⟨_, _, _, ki, _, _, _, hpi, _⟩ := hseq_prop i
      have h1 : pos (i + 1) ≤ pos j := hpos_strict.monotone hij
      change pos (i + 1) = pos i + (3 + 4 * ki) at hpi; omega
    rcases hpj_mem with h | h | h
    · have := hget_inj (pos j) (pos i) hpj_ge hpj_lt hpi_ge (by omega) h; omega
    · have := hget_inj (pos j) (pos i + 1) hpj_ge hpj_lt (by omega) (by omega) h; omega
    · have := hget_inj (pos j) (pos i + 2) hpj_ge hpj_lt (by omega) hpi_lt h; omega
  have htri_surj : ∀ t : triangleUnits G, ∃ i < M, tri i = t := by
    intro t; have ht_unit := (mem_triangleUnits_iff G t.1).mp t.2
    obtain ⟨w, hw_t⟩ := Finset.card_pos.mp (by rw [ht_unit.card_eq]; omega)
    obtain ⟨m, hm_lt, hm_eq⟩ := cycle_exists_getVert hq w
    let m' := if m₀ ≤ m then m else m + q.length
    have hm'_range : m₀ ≤ m' ∧ m' < m₀ + q.length := by
      dsimp only [m']; split_ifs with hm
      · exact ⟨hm, Nat.lt_add_left m₀ hm_lt⟩
      · exact ⟨by omega, Nat.add_lt_add_right (Nat.not_le.mp hm) q.length⟩
    have hm'_mod : m' % q.length = m := by
      dsimp only [m']; split_ifs <;> [skip; rw [Nat.add_mod_right]] <;> exact Nat.mod_eq_of_lt hm_lt
    have hex_i : ∃ i < M, pos i ≤ m' ∧ m' < pos (i + 1) := by
      let S := (Finset.range M).filter (fun i ↦ pos i ≤ m')
      have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hM_pos, by rw [hpos_zero]; exact hm'_range.1⟩⟩
      let i := S.max' hS_ne; have hi_mem := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
      have hi_lt : i < M := Finset.mem_range.mp hi_mem.1
      refine ⟨i, hi_lt, hi_mem.2, by_contra fun hge ↦ ?_⟩
      have hle : pos (i + 1) ≤ m' := Nat.not_lt.mp hge
      by_cases hi1 : i + 1 = M
      · rw [hi1, hpos_M_eq] at hle; omega
      · have hle_max := Finset.le_max' S (i + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩)
        change i + 1 ≤ i at hle_max; omega
    obtain ⟨i, hi_lt, hpi_le, hpi1_gt⟩ := hex_i
    obtain ⟨_, _, _, ki, _, _, _, hpi_eq, hblki⟩ := hseq_prop i
    change pos (i + 1) = pos i + (3 + 4 * ki) at hpi_eq
    obtain ⟨htri_s, hntri_s⟩ := hblki (m' - pos i) (by omega)
    rw [show pos i + (m' - pos i) = m' by omega, hm'_mod, hm_eq] at htri_s hntri_s
    have hunit_w := unitOf_eq_of_mem hconn hclaw hcubic hnk4 hw_t (Or.inl ht_unit)
    exact ⟨i, hi_lt, Subtype.ext ((htri_s (by_contra fun hge ↦
      hntri_s (Nat.not_lt.mp hge) (hunit_w ▸ ht_unit))).symm.trans hunit_w)⟩
  let Mgraph := contractionMultigraph hconn hclaw hcubic hnk4
  let yFn : ℕ → TriangleVert G := fun i ↦ (hseq_prop i).2.2.choose
  have hyFn_spec : ∀ i : ℕ, triOf hconn hclaw hcubic hnk4 (yFn i) = tri i ∧ yFn i ≠ vert i ∧
      chainPartner hconn hclaw hcubic hnk4 (yFn i) = vert (i + 1) := fun i ↦ by
    have hs := (hseq_prop i).2.2.choose_spec.choose_spec; exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
  let edgeAt : ℕ → Sym2 (TriangleVert G) :=
    fun i ↦ s(yFn i, chainPartner hconn hclaw hcubic hnk4 (yFn i))
  have hedgeAt : ∀ i : ℕ, Mgraph.IsLink (edgeAt i) (tri i) (tri (i + 1)) := fun i ↦ by
    obtain ⟨hy_tri, _, hy_partner⟩ := hyFn_spec i
    exact ⟨yFn i, rfl, Or.inl ⟨hy_tri, congrArg (triOf hconn hclaw hcubic hnk4) hy_partner⟩⟩
  have hbuild_walk : ∀ n : ℕ, ∃ w : Mgraph.Walk (tri 0) (tri n),
      w.support = List.ofFn (fun j : Fin (n + 1) ↦ tri j.1) ∧
      w.edges = List.ofFn (fun j : Fin n ↦ edgeAt j.1) := by
    intro n; induction n with
    | zero => exact ⟨.nil, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨w, hw_sup, hw_edges⟩ := ih; refine ⟨w.append (hedgeAt n).toWalk, ?_, ?_⟩
      · conv_rhs => rw [List.ofFn_succ', List.concat_eq_append]
        rw [Graph.Walk.support_append, hw_sup, Graph.IsLink.support_toWalk, List.tail_cons]; rfl
      · conv_rhs => rw [List.ofFn_succ', List.concat_eq_append]
        rw [Graph.Walk.edges_append, hw_edges, Graph.IsLink.edges_toWalk]
  have hvert_M_eq : vert M = vert 0 := by
    apply Subtype.ext; have hcurM := (hseq_prop M).1
    change q.getVert (pos M % q.length) = (vert M).1 at hcurM
    rw [← hcurM, hpos_M_eq, Nat.add_mod_right, Nat.mod_eq_of_lt hm₀_lt]; rfl
  have htri_M_eq : tri M = tri 0 := congrArg (triOf hconn hclaw hcubic hnk4) hvert_M_eq
  obtain ⟨w_raw, hw_sup, hw_edges⟩ := hbuild_walk M
  let w : Mgraph.Walk (tri 0) (tri 0) := w_raw.copy rfl htri_M_eq
  have hw_cyc : w.IsCycle := by
    have hne_nil : w ≠ .nil := fun hnil ↦ by
      have hsup_len : w.support.length = 1 := by
        rw [Graph.Walk.length_support, show w.length = 0 by rw [hnil]; simp]
      rw [show w.support = w_raw.support by simp [w], hw_sup, List.length_ofFn] at hsup_len; omega
    have hnodup_tail : w.support.tail.Nodup := by
      have hsup_tail : w.support.tail = List.ofFn (fun j : Fin M ↦ tri (j.1 + 1)) := by
        rw [show w.support = w_raw.support by simp [w], hw_sup, List.ofFn_succ, List.tail_cons]
        simp
      rw [hsup_tail, List.nodup_ofFn]; intro a b hab; dsimp only at hab
      rcases (by omega : a.1 + 1 < M ∨ a.1 + 1 = M) with ha_lt | ha_eq <;>
        rcases (by omega : b.1 + 1 < M ∨ b.1 + 1 = M) with hb_lt | hb_eq
      · exact Fin.ext (by have := htri_inj_pos (a.1 + 1) (b.1 + 1) ha_lt hb_lt hab; omega)
      · rw [hb_eq, htri_M_eq] at hab; have := htri_inj_pos (a.1 + 1) 0 ha_lt hM_pos hab; omega
      · rw [ha_eq, htri_M_eq] at hab; have := htri_inj_pos 0 (b.1 + 1) hM_pos hb_lt hab; omega
      · exact Fin.ext (by omega)
    have htrail : w.IsTrail := by
      rw [Graph.Walk.isTrail_def, show w.edges = w_raw.edges by simp [w], hw_edges, List.nodup_ofFn]
      intro i j hij; rcases Sym2.eq_iff.mp hij with ⟨hy_eq, _⟩ | ⟨hy_eq, hcp_eq⟩
      · exact Fin.ext (htri_inj_pos i.1 j.1 i.2 j.2
          (by rw [← (hyFn_spec i.1).1, ← (hyFn_spec j.1).1, hy_eq]))
      · exfalso
        have hyi_v : yFn i.1 = vert (j.1 + 1) := by rw [hy_eq, (hyFn_spec j.1).2.2]
        have hyj_v : yFn j.1 = vert (i.1 + 1) := by rw [← hcp_eq, (hyFn_spec i.1).2.2]
        by_cases hjM : j.1 + 1 = M
        · have hyi0 : yFn i.1 = vert 0 := by rw [hyi_v, hjM, hvert_M_eq]
          exact (hyFn_spec 0).2.1
            ((htri_inj_pos i.1 0 i.2 hM_pos (by rw [← (hyFn_spec i.1).1, hyi0])) ▸ hyi0)
        · by_cases hiM : i.1 + 1 = M
          · have hyj0 : yFn j.1 = vert 0 := by rw [hyj_v, hiM, hvert_M_eq]
            exact (hyFn_spec 0).2.1
              ((htri_inj_pos j.1 0 j.2 hM_pos (by rw [← (hyFn_spec j.1).1, hyj0])) ▸ hyj0)
          · have h1 := htri_inj_pos i.1 (j.1 + 1) i.2 (by omega)
              (by rw [← (hyFn_spec i.1).1, hyi_v])
            have h2 := htri_inj_pos j.1 (i.1 + 1) j.2 (by omega)
              (by rw [← (hyFn_spec j.1).1, hyj_v]); omega
    exact (Graph.Walk.isCycle_def w).mpr ⟨hne_nil, (Graph.Walk.isTrail_def w).mp htrail,
      hnodup_tail⟩
  refine (isHamiltonianMultigraph_iff Mgraph).mpr ⟨tri 0, w, Set.mem_univ _, hw_cyc, fun t _ ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := htri_surj t
  rw [show w.support = w_raw.support by simp [w], hw_sup, List.mem_ofFn]; exact ⟨⟨i, by omega⟩, rfl⟩

/-- **Corollary of Lemma 2.10 (line 1133)**: Every finite Hamiltonian claw-free cubic graph `G`
satisfies $Z(G) \le \frac{T}{2} + D + 2$. -/
theorem zeroForcingNumber_le_of_isHamiltonian
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3) (hham : G.IsHamiltonian) :
    G.zeroForcingNumber ≤ triangleUnitCount G / 2 + diamondUnitCount G + 2 := by
  classical
  have hconn := hham.connected
  by_cases hk4 : Nonempty ((⊤ : SimpleGraph (Fin 4)) ≃g G)
  · obtain ⟨e⟩ := hk4; rw [← e.zeroForcingNumber_eq, SimpleGraph.zeroForcingNumber_top]
    have hno_diam : ∀ d : Finset (Fin 4), ¬ IsDiamondUnit (⊤ : SimpleGraph (Fin 4)) d :=
      fun d ⟨φ⟩ ↦ by
        have h : ∀ x y : Fin 4, x ≠ y → diamondGraph.Adj x y := fun x y hxy ↦
          φ.map_adj_iff.mp (by
            simp only [induce_adj, top_adj, ne_eq]
            exact fun heq ↦ hxy (φ.injective (Subtype.ext heq)))
        exact absurd (h 0 3 (by decide)) (by decide)
    have hT_k4 : 2 ≤ triangleUnitCount (⊤ : SimpleGraph (Fin 4)) := by
      rw [triangleUnitCount_def, ← Finset.card_pair
        (by decide : ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 1, 3})]
      refine Finset.card_le_card fun s hs ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> exact (mem_triangleUnits_iff _ _).mpr
        ((isTriangleUnit_iff _ _).mpr
          ⟨⟨fun a _ b _ hab ↦ by simp [hab], by decide⟩, fun d hd _ ↦ hno_diam d hd⟩)
    rw [← triangleUnitCount_eq_of_iso e]; simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  · have hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G) := not_nonempty_iff.mp hk4
    by_cases hT : triangleUnitCount G = 0
    · exact zeroForcingNumber_le_of_triangleUnitCount_eq_zero_or_isHamiltonian
        hconn hclaw hcubic hnk4 (Or.inl hT)
    · exact zeroForcingNumber_le_of_triangleUnitCount_eq_zero_or_isHamiltonian hconn hclaw hcubic
        hnk4 (Or.inr (isHamiltonian_contractionMultigraph_of_isHamiltonian hconn hclaw hcubic hnk4
          (Nat.pos_of_ne_zero hT) hham))

end HamiltonianGraphContraction

/-! ### 5. Non-Vacuity Witness on the Triangular Prism $C_3 \Box K_2$ -/

section NonVacuityWitness

/-- The triangular prism `prismC3K2` ($C_3 \Box K_2$) is Hamiltonian. -/
theorem prismC3K2_isHamiltonian : prismC3K2.IsHamiltonian := by
  let q : prismC3K2.Walk (0, 0) (0, 0) :=
    Walk.cons (v := (1, 0)) (by decide) (Walk.cons (v := (2, 0)) (by decide)
      (Walk.cons (v := (2, 1)) (by decide) (Walk.cons (v := (1, 1)) (by decide)
        (Walk.cons (v := (0, 1)) (by decide) (Walk.cons (v := (0, 0)) (by decide) Walk.nil)))))
  have hcyc : q.IsCycle := ⟨⟨(Walk.isTrail_def q).mpr (by decide), by simp [q]⟩, by decide⟩
  exact (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
    ⟨hcyc, (rfl : q.length = Fintype.card _)⟩).isHamiltonian

/-- `prismC3K2` is `3`-regular. -/
lemma prismC3K2_isRegularOfDegree_three : prismC3K2.IsRegularOfDegree 3 :=
  fun u ↦ by fin_cases u <;> decide

/-- `prismC3K2` is claw-free. -/
lemma prismC3K2_isClawFree : prismC3K2.IsClawFree := fun v t ht ⟨hind, hcard⟩ ↦ by
  have hteq : t = prismC3K2.neighborFinset v := Finset.eq_of_subset_of_card_le
    (fun x hx ↦ (mem_neighborFinset prismC3K2 v x).mpr (ht hx))
    (by rw [card_neighborFinset_eq_degree, prismC3K2_isRegularOfDegree_three v, hcard])
  exact (show ¬ prismC3K2.IsIndepSet (prismC3K2.neighborFinset v : Set (Fin 3 × Fin 2)) by
    fin_cases v <;> decide) (hteq ▸ hind)

/-- `prismC3K2` is not isomorphic to $K_4$. -/
lemma prismC3K2_iso_k4_isEmpty : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g prismC3K2) :=
  ⟨fun e ↦ by have := Fintype.card_congr e.toEquiv; simp at this⟩

/-- The contraction multigraph of the triangular prism `prismC3K2` is Hamiltonian, witnessing
non-vacuity of Lemma 2.10 (`zeroForcingNumber_le_of_isHamiltonian_contractionMultigraph`) and
`isHamiltonian_contractionMultigraph_of_isHamiltonian`. -/
theorem prismC3K2_contractionMultigraph_isHamiltonian :
    IsHamiltonianMultigraph
      (contractionMultigraph prismC3K2_isHamiltonian.connected prismC3K2_isClawFree
        prismC3K2_isRegularOfDegree_three prismC3K2_iso_k4_isEmpty) := by
  have hT_pos : 0 < triangleUnitCount prismC3K2 := by
    rw [triangleUnitCount_def, Finset.card_pos]
    refine ⟨{(0, 0), (1, 0), (2, 0)}, (mem_triangleUnits_iff prismC3K2 _).mpr ?_⟩
    rw [isTriangleUnit_iff]; refine ⟨⟨fun a ha b hb hab ↦ ?_, by decide⟩, fun d ⟨φ⟩ hsub ↦ ?_⟩
    · fin_cases a <;> fin_cases b <;> simp_all [prismC3K2_adj]
    · have h4 : d.card = 4 := by
        simpa [Fintype.card_coe] using (Fintype.card_congr φ.toEquiv).symm
      obtain ⟨w, hw_d, hw_not⟩ :
          ∃ w ∈ d, w ∉ ({(0, 0), (1, 0), (2, 0)} : Finset (Fin 3 × Fin 2)) :=
        Finset.not_subset.mp fun hds ↦ by
          have := (Finset.card_le_card hds).trans (by decide :
            ({(0, 0), (1, 0), (2, 0)} : Finset (Fin 3 × Fin 2)).card ≤ 3); omega
      have hw_snd : w.2 = 1 := by rcases w with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp_all
      obtain ⟨p₀, hp₀⟩ : ∃ p₀ : Fin 4, (φ p₀).1 = w :=
        ⟨φ.symm ⟨w, hw_d⟩, congrArg Subtype.val (φ.apply_symm_apply ⟨w, hw_d⟩)⟩
      obtain ⟨p₁, p₂, hp12, hadj1, hadj2⟩ := (by decide :
        ∀ x : Fin 4, ∃ y z : Fin 4, y ≠ z ∧ diamondGraph.Adj x y ∧ diamondGraph.Adj x z) p₀
      have hmem_t : ∀ {p : Fin 4}, diamondGraph.Adj p₀ p → (φ p).1.2 = 0 := fun {p} hp ↦ by
        have hdeq : d \ {w} = {(0, 0), (1, 0), (2, 0)} := (Finset.eq_of_subset_of_card_le
          (fun z hz ↦ Finset.mem_sdiff.mpr ⟨hsub hz,
            fun hzw ↦ hw_not (by simpa [Finset.mem_singleton.mp hzw] using hz)⟩)
          (by rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hw_d), h4,
                Finset.card_singleton]; decide)).symm
        have hin : (φ p).1 ∈ ({(0, 0), (1, 0), (2, 0)} : Finset (Fin 3 × Fin 2)) :=
          hdeq ▸ Finset.mem_sdiff.mpr ⟨(φ p).2, Finset.mem_singleton.not.mpr (fun heq ↦
            (diamondGraph.ne_of_adj hp) (φ.injective (Subtype.ext (hp₀.trans heq.symm))))⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hin
        rcases hin with heq | heq | heq <;> simp [heq]
      have hadj_w : ∀ {p : Fin 4}, diamondGraph.Adj p₀ p → prismC3K2.Adj w (φ p).1 :=
        fun {p} hp ↦ hp₀ ▸ (φ.map_adj_iff.mpr hp)
      have hfst1 := ((prismC3K2_adj w (φ p₁).1).mp (hadj_w hadj1)).elim
        (fun h ↦ absurd (h.2.symm.trans hw_snd) (by rw [hmem_t hadj1]; decide)) And.right
      have hfst2 := ((prismC3K2_adj w (φ p₂).1).mp (hadj_w hadj2)).elim
        (fun h ↦ absurd (h.2.symm.trans hw_snd) (by rw [hmem_t hadj2]; decide)) And.right
      exact hp12 (φ.injective (Subtype.ext (Prod.ext (hfst1.symm.trans hfst2)
        ((hmem_t hadj1).trans (hmem_t hadj2).symm))))
  exact isHamiltonian_contractionMultigraph_of_isHamiltonian
    prismC3K2_isHamiltonian.connected prismC3K2_isClawFree
    prismC3K2_isRegularOfDegree_three prismC3K2_iso_k4_isEmpty hT_pos prismC3K2_isHamiltonian

end NonVacuityWitness

end Papers.arxiv_2607_12890
