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

public import Papers.arxiv_2607_12890.BasicBounds
public import Papers.arxiv_2607_12890.DiamondFree
public import Papers.arxiv_2607_12890.DiamondFreeConfigI
public import Papers.arxiv_2607_12890.DiamondFreeTwelve
public import Papers.arxiv_2607_12890.UnitPartition

/-!
# Configuration II Reduction for Diamond-Free Graphs (`arXiv:2607.12890v1`)

Formalizes the Configuration II inductive step and triangle-unit divisibility helper used in the
proof of Theorem 2.4 (`\label{diamond-freeZleqalpha}`, lines 559–582) of Jorge Lozano, Shahla
Nasserasr, and Thomas Wall, *"Claw-free cubic graphs and zero forcing"*, under standard Lean axioms.

## Main declarations

- `three_dvd_card_of_triUnitEnv`: $3 \mid |V(G)|$ from a triangle-unit partition.
- `zeroForcingNumber_le_of_configII`: inductive bound $Z(G) \le \lfloor n / 3 \rfloor$ when a
  finite connected claw-free cubic diamond-free graph on $n \ge 18$ vertices contains
  Configuration II.

## Source correspondence

Corresponds to the Configuration II case of Theorem 2.4 (`\label{diamond-freeZleqalpha}`,
lines 559–582) of `ClawFreeCubic-Lozano-Nasserasr-Wall.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_12890

open SimpleGraph

section WalkAndComponentHelpers

/-- If `G` admits a `TriUnitEnv`, then `3` divides the number of vertices of `G`. -/
lemma three_dvd_card_of_triUnitEnv {V : Type*} [Fintype V]
   {G : SimpleGraph V} (E : TriUnitEnv G) : 3 ∣ Fintype.card V := by
  classical
  let P : Finset (Finset V) := Finset.univ.image E.triOf
  have huniv : (Finset.univ : Finset V) = P.biUnion id := by
    ext x; simp only [P, Finset.mem_univ, true_iff, Finset.mem_biUnion, Finset.mem_image, id_eq]
    exact ⟨E.triOf x, ⟨x, trivial, rfl⟩, E.triOf_mem x⟩
  have hdisj : (P : Set (Finset V)).PairwiseDisjoint id := by
    intro t₁ ht₁ t₂ ht₂ hne
    simp only [P, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ht₁ ht₂
    obtain ⟨x₁, rfl⟩ := ht₁; obtain ⟨x₂, rfl⟩ := ht₂; exact E.disjoint_of_ne hne
  have hcard : Fintype.card V = ∑ t ∈ P, t.card := by
    rw [← Finset.card_univ, huniv, Finset.card_biUnion hdisj]; rfl
  rw [hcard, Finset.sum_congr rfl fun t ht ↦ ?_, Finset.sum_const, smul_eq_mul]
  · exact dvd_mul_left 3 P.card
  · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht; exact (E.triOf_unit x).1.2

private lemma ncard_union3_le {V : Type*} (A B C : Set V) :
    (A ∪ B ∪ C).ncard ≤ A.ncard + B.ncard + C.ncard :=
  (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)

private lemma ncard_image_union_pair_le {α β : Type*} [DecidableEq α] (f : β → α)
    (S : Finset β) (T : Set α) (a b : α) :
    (((S.image f : Finset α) : Set α) ∪ T ∪ (({a, b} : Finset α) : Set α)).ncard ≤
    S.card + T.ncard + 2 := by
  have h1 := ncard_union3_le ((S.image f : Finset α) : Set α) T ({a, b} : Finset α)
  rw [Set.ncard_coe_finset, Set.ncard_coe_finset] at h1
  exact h1.trans (Nat.add_le_add
    (Nat.add_le_add_right Finset.card_image_le _) Finset.card_le_two)

private lemma ncard_drop2_union_quad_le {V : Type*} [Finite V] [DecidableEq V] {p : V → Prop}
    {B' : Set {x : V // p x}} {u' v' : {x : V // p x}} (huv : u' ≠ v') (hu' : u' ∈ B')
    (hv' : v' ∈ B') (a b c d : V) :
    (Subtype.val '' (B' \ {u', v'}) ∪ (({a, b, c, d} : Finset V) : Set V)).ncard ≤
    B'.ncard + 2 := by
  have hdrop : (B' \ {u', v'}).ncard + 2 = B'.ncard :=
    Set.ncard_pair huv ▸ Set.ncard_sdiff_add_ncard_of_subset
      (fun _ hx ↦ hx.elim (· ▸ hu') (· ▸ hv')) (Set.toFinite B')
  have h1 := ncard_image_val_union_le (B' \ {u', v'}) {a, b, c, d}
  have h2 : ({a, b, c, d} : Finset V).card ≤ 4 := (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right Finset.card_le_two 1)) 1)
  omega

private lemma union_two_tris_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V} (E : TriUnitEnv G)
    {x₁ y₁ z₁ x₂ y₂ z₂ : V} (h1 : E.triOf x₁ = {x₁, y₁, z₁}) (h2 : E.triOf x₂ = {x₂, y₂, z₂}) :
    ({x₁, y₁, z₁, x₂, y₂, z₂} : Finset V) = E.triOf x₁ ∪ E.triOf x₂ := by
  rw [h1, h2]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]; tauto

private lemma mem_two_tris_of_mem_tri {V : Type*} [DecidableEq V] {G : SimpleGraph V}
   (E : TriUnitEnv G) {R : Finset V} {x₁ x₂ u r : V} (hR : R = E.triOf x₁ ∪ E.triOf x₂)
    (hr : r ∈ R) (hru : r ∈ E.triOf u) : u ∈ R := by
  by_contra huR; exact notMem_two_tris_of_mem_tri E hR huR hru hr

private lemma extNbr_notMem_two_tris {V : Type*} [DecidableEq V] {G : SimpleGraph V}
   (E : TriUnitEnv G) {R : Finset V} {a₁ b₁ c₁ a₂ b₂ c₂ u : V} (hR : R = {a₁, b₁, c₁, a₂, b₂, c₂})
    (hT₁ : E.triOf a₁ = {a₁, b₁, c₁}) (hT₂ : E.triOf a₂ = {a₂, b₂, c₂}) (hu : u ∈ E.triOf a₁)
    (hnot2 : E.extNbr u ∉ E.triOf a₂) : E.extNbr u ∉ R := by
  rw [hR, notMem_two_tris_iff E hT₁ hT₂]
  refine ⟨fun h ↦ E.extNbr_notMem u ?_, fun h ↦ hnot2 (h ▸ E.triOf_mem _)⟩
  rw [E.triOf_eq_of_mem hu, ← h]; exact E.triOf_mem _

private lemma reachable_induce_of_closed {U : Type*} {H : SimpleGraph U}
   {P : U → Prop} (hclosed : ∀ u v : U, H.Adj u v → (P u ↔ P v)) {a b : U} (ha : P a) (hb : P b)
    (hab : H.Reachable a b) : (H.induce {u | P u}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  obtain ⟨w⟩ := hab
  induction w with
  | nil => exact Reachable.refl _
  | @cons x _ _ hxy _ ih =>
    have hy : P _ := (hclosed x _ hxy).mp ha
    exact (Adj.reachable (G := H.induce {u | P u}) (u := ⟨x, ha⟩) (v := ⟨_, hy⟩) hxy).trans
      (ih hy hb)

private lemma fin3_cases_of_distinct (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
   (x : Fin 3) : x = a ∨ x = b ∨ x = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;> revert hab hac hbc <;> decide

private lemma fin2_cases_of_ne (a b : Fin 2) (hab : a ≠ b) (x : Fin 2) : x = a ∨ x = b := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> revert hab <;> decide

private lemma prism_adj_iff (a b : Fin 3 × Fin 2) :
   prismC3K2.Adj a b ↔ (a.1 = b.1 ∧ a.2 ≠ b.2) ∨ (a.2 = b.2 ∧ a.1 ≠ b.1) := by
  rw [prismC3K2_adj]; tauto

private lemma prismC3K2_adj_cases (x₀ x₁ x₂ : Fin 3) (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂)
   (h12 : x₁ ≠ x₂) (c₀ c₁ : Fin 2) (hc : c₀ ≠ c₁) {s : Fin 3 × Fin 2}
    (has : prismC3K2.Adj (x₁, c₀) s) : s = (x₁, c₁) ∨ s = (x₀, c₀) ∨ s = (x₂, c₀) := by
  have hadj := (prism_adj_iff (x₁, c₀) s).mp has
  rcases fin3_cases_of_distinct x₀ x₁ x₂ h01 h02 h12 s.1 with h1 | h1 | h1 <;>
    rcases fin2_cases_of_ne c₀ c₁ hc s.2 with h2 | h2 <;> simp_all [Prod.ext_iff]

private lemma isClawFree_of_emb {U W : Type*} {H₁ : SimpleGraph U} {H₂ : SimpleGraph W}
    (e : H₁ ↪g H₂) (h : H₂.IsClawFree) : H₁.IsClawFree := by
  classical
  intro u s hs_sub hs_ind
  refine h (e u) (fun w hw ↦ ?_) ⟨fun a ha b hb hab hadj ↦ ?_,
    by rw [Finset.card_image_of_injective _ e.injective]; exact hs_ind.2⟩
  · obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hw; exact e.map_adj_iff.mpr (hs_sub hw')
  · obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    exact hs_ind.1 ha' hb' (fun h' ↦ hab (congrArg e h')) (e.map_adj_iff.mp hadj)

private lemma isRegularOfDegree_of_iso {U W : Type*} [Fintype U] [Fintype W] {H₁ : SimpleGraph U}
    {H₂ : SimpleGraph W} (e : H₁ ≃g H₂) {d : ℕ} (h : ∀ [DecidableRel H₂.Adj], H₂.IsRegularOfDegree
    d) : ∀ [DecidableRel H₁.Adj], H₁.IsRegularOfDegree d := by
  classical
  intro inst v; rw [← e.degree_eq v]; exact h (e v)

private lemma induced_comp_props {U : Type*} [Fintype U] {H : SimpleGraph U} [DecidableRel H.Adj]
    (hclaw : H.IsClawFree) (hdiam : IsDiamondFree H) (hcubic : H.IsRegularOfDegree 3) (hnk4 :
    IsEmpty ((⊤ : SimpleGraph (Fin 4)) ↪g H)) {P : U → Prop} [DecidablePred P] (hne : Nonempty {u
    : U // P u}) (hclosed : ∀ u v : U, H.Adj u v → (P u ↔ P v)) (hreach : ∀ u v : {u : U // P u},
    (H.induce {u | P u}).Reachable u v) : let G₁ := H.induce {u | P u}
    G₁.Connected ∧ G₁.IsClawFree ∧ IsDiamondFree G₁ ∧
    (∀ [DecidableRel G₁.Adj], G₁.IsRegularOfDegree 3) ∧
    IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G₁) := by
  classical
  intro G₁
  have hcub1 : ∀ [DecidableRel G₁.Adj], G₁.IsRegularOfDegree 3 := by
    intro inst u
    rw [← card_neighborFinset_eq_degree, ← hcubic u.1, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ w.1)
      (fun w hw ↦ (mem_neighborFinset H u.1 w.1).mpr ((mem_neighborFinset G₁ u w).mp hw))
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ by
        rw [mem_neighborFinset] at hw
        exact ⟨⟨w, (hclosed u.1 w hw).mp u.2⟩, (mem_neighborFinset G₁ u _).mpr hw, rfl⟩)
  exact ⟨⟨hreach⟩, isClawFree_of_emb (SimpleGraph.Embedding.induce {u | P u}) hclaw,
    ⟨fun f ↦ hdiam.false (f.trans (SimpleGraph.Embedding.induce {u | P u}))⟩, hcub1,
    ⟨fun e ↦ hnk4.false (e.toEmbedding.trans (SimpleGraph.Embedding.induce {u | P u}))⟩⟩

private lemma induce_reach_props {U : Type*} [Fintype U] {H : SimpleGraph U}
    (h : H.IsClawFree ∧ IsDiamondFree H ∧ (∀ [DecidableRel H.Adj], H.IsRegularOfDegree 3) ∧
      IsEmpty ((⊤ : SimpleGraph (Fin 4)) ↪g H)) {P : U → Prop} [DecidablePred P]
    {base : U} (hbase : P base) (hclosed : ∀ u v : U, H.Adj u v → (P u ↔ P v))
    (hreach : ∀ u : U, P u → H.Reachable base u) :
    let G₁ := H.induce {u | P u}
    G₁.Connected ∧ G₁.IsClawFree ∧ IsDiamondFree G₁ ∧
    (∀ [DecidableRel G₁.Adj], G₁.IsRegularOfDegree 3) ∧
    IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G₁) := by
  classical
  exact induced_comp_props h.1 h.2.1 h.2.2.1 h.2.2.2 ⟨⟨base, hbase⟩⟩ hclosed
    fun u v ↦ (reachable_induce_of_closed hclosed hbase u.2 (hreach u.1 u.2)).symm.trans
      (reachable_induce_of_closed hclosed hbase v.2 (hreach v.1 v.2))

private lemma comp_props_of_iso {U W : Type*} [Fintype U] [Fintype W]
    {H₁ : SimpleGraph U} {H₂ : SimpleGraph W} (e : H₁ ≃g H₂)
    (h : H₂.Connected ∧ H₂.IsClawFree ∧ IsDiamondFree H₂ ∧
      (∀ [DecidableRel H₂.Adj], H₂.IsRegularOfDegree 3) ∧
      IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g H₂)) :
    H₁.Connected ∧ H₁.IsClawFree ∧ IsDiamondFree H₁ ∧
      (∀ [DecidableRel H₁.Adj], H₁.IsRegularOfDegree 3) ∧
      IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g H₁) :=
  ⟨{ preconnected := fun u v ↦ by
      have hp := (h.1.preconnected (e u) (e v)).map e.symm.toHom
      rwa [show e.symm.toHom (e u) = u from e.symm_apply_apply u,
        show e.symm.toHom (e v) = v from e.symm_apply_apply v] at hp
     nonempty := h.1.nonempty.map e.symm },
    isClawFree_of_emb e.toEmbedding h.2.1, (isDiamondFree_iff_of_iso e).mpr h.2.2.1,
    isRegularOfDegree_of_iso e h.2.2.2.1, ⟨fun f ↦ h.2.2.2.2.false (f.trans e)⟩⟩

private lemma twelve_le_of_comp_props {U : Type*} [Fintype U] {H : SimpleGraph U}
    (h : H.Connected ∧ H.IsClawFree ∧ IsDiamondFree H ∧
      (∀ [DecidableRel H.Adj], H.IsRegularOfDegree 3) ∧
      IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g H)) (hnφ : ¬ Nonempty (prismC3K2 ≃g H)) :
    12 ≤ Fintype.card U := by
  classical
  exact twelve_le_card_of_isDiamondFree_of_ne_prismC3K2 h.1 h.2.1 h.2.2.2.1 h.2.2.2.2 h.2.2.1
    ⟨fun e ↦ hnφ ⟨e.symm⟩⟩

private lemma card_eq_six_of_prism_iso {U : Type*} [Fintype U] {H : SimpleGraph U}
    (φ : prismC3K2 ≃g H) : Fintype.card U = 6 := by
  rw [← Fintype.card_congr φ.toEquiv, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private lemma zfc_mem_union_inr {V : Type*} {G : SimpleGraph V} {A B : Set V} {v : V}
    (hv : v ∈ B) : v ∈ G.zeroForcingClosure (A ∪ B) :=
  G.subset_zeroForcingClosure _ (Or.inr hv)

private lemma force_ext_mid_of_tri {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (E : TriUnitEnv G) {B : Set V} {a b c e : V} (hT : E.triOf a = {a, b, c})
    (hb : b ∈ E.triOf a) (he : E.extNbr b = e) (ha : a ∈ G.zeroForcingClosure B)
    (hbC : b ∈ G.zeroForcingClosure B) (hcC : c ∈ G.zeroForcingClosure B) :
    e ∈ G.zeroForcingClosure B :=
  force_ext_of_tri E (triOf_perm E hb (hT.trans tri_rot12)) he hbC ha hcC

private lemma force_ext_last_of_tri {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (E : TriUnitEnv G) {B : Set V} {a b c d : V} (hT : E.triOf a = {a, b, c})
    (hc : c ∈ E.triOf a) (hd : E.extNbr c = d) (ha : a ∈ G.zeroForcingClosure B)
    (hbC : b ∈ G.zeroForcingClosure B) (hcC : c ∈ G.zeroForcingClosure B) :
    d ∈ G.zeroForcingClosure B :=
  force_ext_of_tri E (triOf_perm E hc (hT.trans tri_rot13)) hd hcC ha hbC

private lemma force_mid_of_tri {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (E : TriUnitEnv G) {B : Set V} {a b c e : V} (hT : E.triOf a = {a, b, c})
    (hb : b ∈ E.triOf a) (hbc : b ≠ c) (he : E.extNbr b = e) (hbC : b ∈ G.zeroForcingClosure B)
    (haC : a ∈ G.zeroForcingClosure B) (heC : e ∈ G.zeroForcingClosure B) :
    c ∈ G.zeroForcingClosure B :=
  force_third_of_tri E (triOf_perm E hb (hT.trans tri_cyc123)) hbc he hbC haC heC

private lemma force_first_of_tri {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (E : TriUnitEnv G) {B : Set V} {a b c e : V} (hT : E.triOf a = {a, b, c})
    (hb : b ∈ E.triOf a) (hba : b ≠ a) (he : E.extNbr b = e) (hbC : b ∈ G.zeroForcingClosure B)
    (hcC : c ∈ G.zeroForcingClosure B) (heC : e ∈ G.zeroForcingClosure B) :
    a ∈ G.zeroForcingClosure B :=
  force_third_of_tri E (triOf_perm E hb (hT.trans tri_rot12)) hba he hbC hcC heC

end WalkAndComponentHelpers

section ConfigIIReduction

variable {V : Type*} {G : SimpleGraph V}

private def twoPairAdj (G : SimpleGraph V) (R : Finset V) (e₁ d₁ e₂ d₂ : V)
    (u v : {x : V // x ∉ R}) : Prop :=
  u ≠ v ∧ (G.Adj u.1 v.1 ∨ (u.1 = e₁ ∧ v.1 = d₁) ∨ (u.1 = d₁ ∧ v.1 = e₁) ∨
    (u.1 = e₂ ∧ v.1 = d₂) ∨ (u.1 = d₂ ∧ v.1 = e₂))

private lemma twoPairAdj_swapBC {R : Finset V} {e₁ d₁ e₂ d₂ : V} {u v : {x : V // x ∉ R}} :
    twoPairAdj G R e₁ d₁ e₂ d₂ u v ↔ twoPairAdj G R d₁ e₁ e₂ d₂ u v := by
      simp only [twoPairAdj]; tauto

private lemma twoPairAdj_swap12 {R : Finset V} {e₁ d₁ e₂ d₂ : V} {u v : {x : V // x ∉ R}} :
    twoPairAdj G R e₁ d₁ e₂ d₂ u v ↔ twoPairAdj G R e₂ d₂ e₁ d₁ u v := by
      simp only [twoPairAdj]; tauto

private lemma twoPairAdj_swapBoth {R : Finset V} {e₁ d₁ e₂ d₂ : V} {u v : {x : V // x ∉ R}} :
    twoPairAdj G R e₁ d₁ e₂ d₂ u v ↔ twoPairAdj G R d₂ e₂ d₁ e₁ u v := by
      simp only [twoPairAdj]; tauto

/-- The reduced graph $G'$ in Configuration II obtained by removing $T_1 \cup T_2$ and adding the
edges $\{e_1, d_1\}$ and $\{e_2, d_2\}$. -/
private def configIIReduced (G : SimpleGraph V) (R : Finset V) (e₁ d₁ e₂ d₂ : V) :
    SimpleGraph {x : V // x ∉ R} where
  Adj := twoPairAdj G R e₁ d₁ e₂ d₂
  symm := ⟨fun u v ⟨hne, h⟩ ↦ ⟨hne.symm, by
    simpa only [G.adj_comm u.1 v.1, or_assoc, and_comm] using by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private def swapTwoPairsExt [DecidableEq V] (E : TriUnitEnv G) {R : Finset V} (x₁ y₁ x₂ y₂ : V)
   (hx₁ : x₁ ∉ R) (hy₁ : y₁ ∉ R) (hx₂ : x₂ ∉ R) (hy₂ : y₂ ∉ R)
    (hother : ∀ u : {z : V // z ∉ R}, u.1 ≠ x₁ → u.1 ≠ y₁ → u.1 ≠ x₂ → u.1 ≠ y₂ → E.extNbr u.1 ∉ R)
    (u : {z : V // z ∉ R}) : {z : V // z ∉ R} := if hu1 : u.1 = x₁ then ⟨y₁, hy₁⟩ else if hu2 :
    u.1 = y₁ then ⟨x₁, hx₁⟩ else if hu3 : u.1 = x₂ then ⟨y₂, hy₂⟩ else if hu4 : u.1 = y₂ then
    ⟨x₂, hx₂⟩ else ⟨E.extNbr u.1, hother u hu1 hu2 hu3 hu4⟩

private lemma swapTwoPairsExt_invol [DecidableEq V] (E : TriUnitEnv G) {R : Finset V} {x₁ y₁ x₂ y₂
    : V} (hx₁ : x₁ ∉ R) (hy₁ : y₁ ∉ R) (hx₂ : x₂ ∉ R) (hy₂ : y₂ ∉ R) (hother : ∀ u : {z : V // z ∉
    R}, u.1 ≠ x₁ → u.1 ≠ y₁ → u.1 ≠ x₂ → u.1 ≠ y₂ → E.extNbr u.1 ∉ R) (hxy1 : x₁ ≠ y₁) (hx2_1 : x₂
    ≠ x₁) (hx2_2 : x₂ ≠ y₁) (hy2_1 : y₂ ≠ x₁) (hy2_2 : y₂ ≠ y₁) (hxy2 : x₂ ≠ y₂) (hext_ne : ∀ u :
    {z : V // z ∉ R}, E.extNbr u.1 ≠ x₁ ∧ E.extNbr u.1 ≠ y₁ ∧ E.extNbr u.1 ≠ x₂ ∧ E.extNbr u.1 ≠
    y₂) (u : {z : V // z ∉ R}) : swapTwoPairsExt E x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ hother
    (swapTwoPairsExt E x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ hother u) = u := by
  have hext_u := hext_ne u; apply Subtype.ext; simp only [swapTwoPairsExt]
  split_ifs <;> dsimp only at * <;> simp_all [E.extNbr_invol]

private lemma swapTwoPairs_adj_iff [DecidableEq V] (E : TriUnitEnv G) {R : Finset V} {x₁ y₁ x₂ y₂
    : V} (hx₁ : x₁ ∉ R) (hy₁ : y₁ ∉ R) (hx₂ : x₂ ∉ R) (hy₂ : y₂ ∉ R) (hother : ∀ u : {z : V // z ∉
    R}, u.1 ≠ x₁ → u.1 ≠ y₁ → u.1 ≠ x₂ → u.1 ≠ y₂ → E.extNbr u.1 ∉ R) (hxy1 : x₁ ≠ y₁) (hx2_1 : x₂
    ≠ x₁) (hx2_2 : x₂ ≠ y₁) (hy2_1 : y₂ ≠ x₁) (hy2_2 : y₂ ≠ y₁) (hxy2 : x₂ ≠ y₂) (hext_ne : ∀ u :
    {z : V // z ∉ R}, E.extNbr u.1 ≠ x₁ ∧ E.extNbr u.1 ≠ y₁ ∧ E.extNbr u.1 ≠ x₂ ∧ E.extNbr u.1 ≠
    y₂) (u y : {z : V // z ∉ R}) : twoPairAdj G R x₁ y₁ x₂ y₂ u y ↔ (y.1 ∈ E.triOf u.1 ∧ y ≠ u) ∨
    y = swapTwoPairsExt E x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ hother u := by
  refine ⟨fun ⟨hne, hadj⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hadj with hadjG | ⟨hu1, hy2⟩ | ⟨hu2, hy1⟩ | ⟨hu3, hy4⟩ | ⟨hu4, hy3⟩
    · rcases (E.adj_iff u.1 y.1).mp hadjG with ⟨hy_tri, _⟩ | hy_ext
      · exact Or.inl ⟨hy_tri, hne.symm⟩
      · have hne_y := hext_ne y
        have hu_eq : u.1 = E.extNbr y.1 := by rw [hy_ext, E.extNbr_invol]
        exact Or.inr (Subtype.ext (by
          simp only [swapTwoPairsExt, hu_eq ▸ hne_y.1, hu_eq ▸ hne_y.2.1,
            hu_eq ▸ hne_y.2.2.1, hu_eq ▸ hne_y.2.2.2, ↓reduceDIte]; exact hy_ext))
    · exact Or.inr (Subtype.ext (by simp only [swapTwoPairsExt, hu1, ↓reduceDIte]; exact hy2))
    · exact Or.inr (Subtype.ext
        (by simp only [swapTwoPairsExt, hu2, hxy1.symm, ↓reduceDIte]; exact hy1))
    · exact Or.inr (Subtype.ext
        (by simp only [swapTwoPairsExt, hu3, hx2_1, hx2_2, ↓reduceDIte]; exact hy4))
    · exact Or.inr (Subtype.ext
        (by simp only [swapTwoPairsExt, hu4, hy2_1, hy2_2, hxy2.symm, ↓reduceDIte]; exact hy3))
  · rcases h with ⟨hy_tri, hyu⟩ | rfl
    · exact ⟨hyu.symm, Or.inl ((E.triOf_unit u.1).1.isClique (E.triOf_mem u.1) hy_tri
        (fun h ↦ hyu (Subtype.ext h.symm)))⟩
    · simp only [swapTwoPairsExt]
      split_ifs with h1 h2 h3 h4
      · exact ⟨fun h ↦ hxy1 (h1.symm.trans (congrArg Subtype.val h)), Or.inr (Or.inl ⟨h1, rfl⟩)⟩
      · exact ⟨fun h ↦ hxy1 ((congrArg Subtype.val h).symm.trans h2),
          Or.inr (Or.inr (Or.inl ⟨h2, rfl⟩))⟩
      · exact ⟨fun h ↦ hxy2 (h3.symm.trans (congrArg Subtype.val h)),
          Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩)))⟩
      · exact ⟨fun h ↦ hxy2 ((congrArg Subtype.val h).symm.trans h4),
          Or.inr (Or.inr (Or.inr (Or.inr ⟨h4, rfl⟩)))⟩
      · refine ⟨fun h ↦ E.extNbr_notMem u.1 ?_, Or.inl (E.extNbr_adj u.1)⟩
        have hv : E.extNbr u.1 = u.1 := congrArg Subtype.val h.symm
        rw [hv]; exact E.triOf_mem u.1

private lemma configIIReduced_props [Fintype V] [DecidableEq V] (E : TriUnitEnv G)
    {a₁ b₁ c₁ a₂ b₂ c₂ : V} (hT₁ : E.triOf a₁ = {a₁, b₁, c₁}) (hT₂ : E.triOf a₂ = {a₂, b₂, c₂})
    (hne12 : E.triOf a₁ ≠ E.triOf a₂) (hbc1 : b₁ ≠ c₁) (hbc2 : b₂ ≠ c₂) (ha12 : E.extNbr a₁ = a₂)
    (he1_not2 : E.extNbr b₁ ∉ E.triOf a₂) (hd1_not2 : E.extNbr c₁ ∉ E.triOf a₂)
    (he2_not1 : E.extNbr b₂ ∉ E.triOf a₁) (hd2_not1 : E.extNbr c₂ ∉ E.triOf a₁)
    (hnadj_1 : ¬ G.Adj (E.extNbr b₁) (E.extNbr c₁))
    (hnadj_2 : ¬ G.Adj (E.extNbr b₂) (E.extNbr c₂)) : let R : Finset V := {a₁, b₁, c₁, a₂, b₂, c₂}
    let G' := configIIReduced G R (E.extNbr b₁) (E.extNbr c₁) (E.extNbr b₂) (E.extNbr c₂)
    G'.IsClawFree ∧ IsDiamondFree G' ∧ (∀ [DecidableRel G'.Adj], G'.IsRegularOfDegree 3) ∧
    IsEmpty ((⊤ : SimpleGraph (Fin 4)) ↪g G') := by
  classical
  intro R G'
  have ha21 : E.extNbr a₂ = a₁ := by rw [← ha12, E.extNbr_invol]
  have hdisj : Disjoint (E.triOf a₁) (E.triOf a₂) := E.disjoint_of_ne hne12
  have hnot_in_R : ∀ z : V, z ∉ R ↔ E.triOf z ≠ E.triOf a₁ ∧ E.triOf z ≠ E.triOf a₂ :=
    notMem_two_tris_iff E hT₁ hT₂
  set e₁ := E.extNbr b₁; set d₁ := E.extNbr c₁; set e₂ := E.extNbr b₂; set d₂ := E.extNbr c₂
  have he1_inv : E.extNbr e₁ = b₁ := E.extNbr_invol b₁
  have hd1_inv : E.extNbr d₁ = c₁ := E.extNbr_invol c₁
  have he2_inv : E.extNbr e₂ = b₂ := E.extNbr_invol b₂
  have hd2_inv : E.extNbr d₂ = c₂ := E.extNbr_invol c₂
  have hne_ext12 : ∀ {x y : V}, x ∈ E.triOf a₁ → y ∈ E.triOf a₂ → E.extNbr x ≠ E.extNbr y :=
    fun {x y} hx hy h ↦ Finset.disjoint_left.mp hdisj hx
      (by rw [← E.extNbr_invol x, h, E.extNbr_invol]; exact hy)
  have he1d1 : e₁ ≠ d₁ := fun h ↦ hbc1 (by rw [← he1_inv, ← hd1_inv, h])
  have he1e2 : e₁ ≠ e₂ := hne_ext12 (by rw [hT₁]; simp) (by rw [hT₂]; simp)
  have he1d2 : e₁ ≠ d₂ := hne_ext12 (by rw [hT₁]; simp) (by rw [hT₂]; simp)
  have hd1e2 : d₁ ≠ e₂ := hne_ext12 (by rw [hT₁]; simp) (by rw [hT₂]; simp)
  have hd1d2 : d₁ ≠ d₂ := hne_ext12 (by rw [hT₁]; simp) (by rw [hT₂]; simp)
  have he2d2 : e₂ ≠ d₂ := fun h ↦ hbc2 (by rw [← he2_inv, ← hd2_inv, h])
  have he1_notR : e₁ ∉ R := extNbr_notMem_two_tris E rfl hT₁ hT₂ (by rw [hT₁]; simp) he1_not2
  have hd1_notR : d₁ ∉ R := extNbr_notMem_two_tris E rfl hT₁ hT₂ (by rw [hT₁]; simp) hd1_not2
  have he2_notR : e₂ ∉ R :=
    extNbr_notMem_two_tris E hex6_swap12 hT₂ hT₁ (by rw [hT₂]; simp) he2_not1
  have hd2_notR : d₂ ∉ R :=
    extNbr_notMem_two_tris E hex6_swap12 hT₂ hT₁ (by rw [hT₂]; simp) hd2_not1
  have hclosed : ∀ u : {x : V // x ∉ R}, ∀ z ∈ E.triOf u.1, z ∉ R := fun u z hz ↦ by
    rw [hnot_in_R, E.triOf_eq_of_mem hz]; exact (hnot_in_R u.1).mp u.2
  have hext_notR : ∀ u : {x : V // x ∉ R},
      u.1 ≠ e₁ → u.1 ≠ d₁ → u.1 ≠ e₂ → u.1 ≠ d₂ → E.extNbr u.1 ∉ R := by
    intro u hu1 hu2 hu3 hu4 hm; simp only [R, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h | h | h
    · exact ((hnot_in_R u.1).mp u.2).2 (by rw [← E.extNbr_invol u.1, h, ha12])
    · exact hu1 (by rw [← E.extNbr_invol u.1, h])
    · exact hu2 (by rw [← E.extNbr_invol u.1, h])
    · exact ((hnot_in_R u.1).mp u.2).1 (by rw [← E.extNbr_invol u.1, h, ha21])
    · exact hu3 (by rw [← E.extNbr_invol u.1, h])
    · exact hu4 (by rw [← E.extNbr_invol u.1, h])
  have hext_ne : ∀ u : {x : V // x ∉ R},
      E.extNbr u.1 ≠ e₁ ∧ E.extNbr u.1 ≠ d₁ ∧ E.extNbr u.1 ≠ e₂ ∧ E.extNbr u.1 ≠ d₂ := fun u ↦
    ⟨fun h ↦ u.2 (by rw [← E.extNbr_invol u.1, h]; simp [R, he1_inv]),
     fun h ↦ u.2 (by rw [← E.extNbr_invol u.1, h]; simp [R, hd1_inv]),
     fun h ↦ u.2 (by rw [← E.extNbr_invol u.1, h]; simp [R, he2_inv]),
     fun h ↦ u.2 (by rw [← E.extNbr_invol u.1, h]; simp [R, hd2_inv])⟩
  have hadj_iff' := swapTwoPairs_adj_iff E he1_notR hd1_notR he2_notR hd2_notR hext_notR
    he1d1 he1e2.symm hd1e2.symm he1d2.symm hd1d2.symm he2d2 hext_ne
  have hmain := isClawFree_and_isDiamondFree_of_tri_ext (H := G') (triSub E hclosed)
    (swapTwoPairsExt E e₁ d₁ e₂ d₂ he1_notR hd1_notR he2_notR hd2_notR hext_notR)
    (fun u ↦ by rw [card_triSub, (E.triOf_unit u.1).1.2])
    (fun u ↦ (mem_triSub E hclosed u u).mpr (E.triOf_mem u.1)) (fun {u y} hy ↦ by
      rw [mem_triSub] at hy; ext z; rw [mem_triSub, mem_triSub, E.triOf_eq_of_mem hy])
    (fun u y z hy hz hyz ↦ by
      rw [mem_triSub] at hy hz
      exact (hadj_iff' y z).mpr (Or.inl ⟨(E.triOf_eq_of_mem hy) ▸ hz, hyz.symm⟩))
    (swapTwoPairsExt_invol E he1_notR hd1_notR he2_notR hd2_notR hext_notR
      he1d1 he1e2.symm hd1e2.symm he1d2.symm hd1d2.symm he2d2 hext_ne) (fun u hm ↦ by
      rw [mem_triSub] at hm; simp only [swapTwoPairsExt] at hm
      split_ifs at hm with h1 h2 h3 h4
      · exact hnadj_1 ((E.triOf_unit e₁).1.isClique (E.triOf_mem e₁) (h1 ▸ hm) he1d1)
      · exact hnadj_1 ((E.triOf_unit d₁).1.isClique (E.triOf_mem d₁) (h2 ▸ hm) he1d1.symm).symm
      · exact hnadj_2 ((E.triOf_unit e₂).1.isClique (E.triOf_mem e₂) (h3 ▸ hm) he2d2)
      · exact hnadj_2 ((E.triOf_unit d₂).1.isClique (E.triOf_mem d₂) (h4 ▸ hm) he2d2.symm).symm
      · exact E.extNbr_notMem u.1 hm) (fun u y ↦ by rw [mem_triSub]; exact hadj_iff' u y)
  exact ⟨hmain.1, hmain.2.1, fun {inst} ↦ Subsingleton.elim inst _ ▸ hmain.2.2.1, hmain.2.2.2⟩

end ConfigIIReduction

section ConfigIIInduction

private lemma mem_base_of_act_without_ext {V : Type*} {G : SimpleGraph V} (E : TriUnitEnv G) {R :
    Finset V} {H : SimpleGraph {x : V // x ∉ R}} {B' : Set {x : V // x ∉ R}} {L' : List ({x : V //
    x ∉ R} × {x : V // x ∉ R})} (hL' : H.IsForcingSeq B' L') {e₁' d₁' : {x : V // x ∉ R}} {b₁ : V}
    (hb1R : b₁ ∈ R) (he1_ext : E.extNbr e₁'.1 = b₁) (hR_tri : ∀ u r, r ∈ R → r ∈ E.triOf u → u ∈
    R) (hH_e1 : ∀ v' : {x : V // x ∉ R}, H.Adj e₁' v' → v' = d₁' ∨ G.Adj e₁'.1 v'.1) (hG_lift : ∀
    u' v' : {x : V // x ∉ R}, G.Adj u'.1 v'.1 → H.Adj u' v') {k : ℕ} (hk : k < L'.length) (hLk1 :
    L'[k].1 = e₁') (hnotrav : ∀ (j : ℕ) (hj : j ≤ k), let p := L'[j]'(hj.trans_lt hk)
      p ≠ (e₁', d₁') ∧ p ≠ (d₁', e₁'))
    : e₁' ∈ B' := by
  classical
  have hzf : H.ZeroForces (forcingPrefix B' L' k) L'[k].1 L'[k].2 := hL' ⟨k, hk⟩
  rw [hLk1] at hzf; set z' := L'[k].2
  have hadj_ez : G.Adj e₁'.1 z'.1 :=
    (hH_e1 z' hzf.2.2.1).resolve_left fun h ↦ (hnotrav k le_rfl).1 (Prod.ext hLk1 h)
  have hz_in_tri : z'.1 ∈ E.triOf e₁'.1 := by
    rcases (E.adj_iff e₁'.1 z'.1).mp hadj_ez with ⟨hm, _⟩ | hext
    · exact hm
    · exact False.elim (z'.2 (by rw [hext, he1_ext]; exact hb1R))
  obtain ⟨u₁, u₂, hu12, hu1e, hu2e, htri_e0⟩ := E.exists_pair_of_mem e₁'.1
  have hz_mem : z'.1 ∈ ({e₁'.1, u₁, u₂} : Finset V) := htri_e0 ▸ hz_in_tri
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
  obtain ⟨y, hey, hzy, htri_e⟩ :
      ∃ y, y ≠ e₁'.1 ∧ z'.1 ≠ y ∧ E.triOf e₁'.1 = {e₁'.1, y, z'.1} := by
    rcases hz_mem with h | h | h
    · exact absurd h (G.ne_of_adj hadj_ez).symm
    · exact ⟨u₂, hu2e, h ▸ hu12, by rw [h, htri_e0, tri_swap23]⟩
    · exact ⟨u₁, hu1e, h ▸ hu12.symm, by rw [h, htri_e0]⟩
  let y' : {x : V // x ∉ R} := ⟨y, fun hyR ↦ e₁'.2 (hR_tri e₁'.1 y hyR (by rw [htri_e]; simp))⟩
  have hadj_yz : H.Adj y' z' := hG_lift y' z'
    ((E.triOf_unit e₁'.1).1.isClique (by rw [htri_e]; simp [y']) (by rw [htri_e]; simp) hzy.symm)
  by_contra he_notB
  rcases (mem_forcingPrefix B' L' k e₁').mp hzf.1 with heB | htake
  · exact he_notB heB
  · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp htake
    obtain ⟨j, hj, hpj⟩ := List.mem_take_iff_getElem.mp hp
    have hjk : j < k := lt_of_lt_of_le hj (Nat.min_le_left _ _)
    have hLj2 : L'[j].2 = e₁' := by simp [hpj, hpe]
    have hzf_j : H.ZeroForces (forcingPrefix B' L' j) L'[j].1 L'[j].2 := hL' ⟨j, hjk.trans hk⟩
    rw [hLj2] at hzf_j
    have hadj_je : G.Adj L'[j].1.1 e₁'.1 := ((hH_e1 L'[j].1 hzf_j.2.2.1.symm).resolve_left
      fun h ↦ (hnotrav j hjk.le).2 (Prod.ext h hLj2)).symm
    have hj_in_tri : L'[j].1.1 ∈ E.triOf e₁'.1 := by
      rcases (E.adj_iff e₁'.1 L'[j].1.1).mp hadj_je.symm with ⟨hm, _⟩ | hext
      · exact hm
      · exact False.elim (L'[j].1.2 (by rw [hext, he1_ext]; exact hb1R))
    rw [htri_e, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hj_in_tri
    have hz_not_j : z' ∉ forcingPrefix B' L' j := fun hz_j ↦
      hzf.2.1 (forcingPrefix_mono B' L' hjk.le hz_j)
    rcases hj_in_tri with hj_e | hj_y | hj_z
    · exact H.loopless.irrefl e₁' ((Subtype.ext hj_e : L'[j].1 = e₁') ▸ hzf_j.2.2.1)
    · exact (G.ne_of_adj hadj_ez).symm (congrArg Subtype.val
        (hzf_j.2.2.2 z' ((Subtype.ext hj_y : L'[j].1 = y') ▸ hadj_yz) hz_not_j))
    · exact hz_not_j ((Subtype.ext hj_z : L'[j].1 = z') ▸ hzf_j.1)

private lemma prism_component_forces {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V} (E
    : TriUnitEnv G) {R : Finset V} {H : SimpleGraph {x : V // x ∉ R}} {P : {x : V // x ∉ R} →
    Prop} {e₁' d₁' : {x : V // x ∉ R}} {a₁ b₁ c₁ a₂ : V} (hb1R : b₁ ∈ R) (hc1R : c₁ ∈ R) (hb1_inv
    : E.extNbr b₁ = e₁'.1) (hc1_inv : E.extNbr c₁ = d₁'.1) (hT₁ : E.triOf a₁ = {a₁, b₁, c₁}) (hab1
    : a₁ ≠ b₁) (ha12 : E.extNbr a₁ = a₂) (hnadj_ed : ¬ G.Adj e₁'.1 d₁'.1) (he1_P : P e₁') (hd1_P :
    P d₁') (hadj_ed : H.Adj e₁' d₁') (hinner : ∀ u : {u : {x : V // x ∉ R} // P u}, u ≠ ⟨e₁',
    he1_P⟩ → u ≠ ⟨d₁', hd1_P⟩ → ∀ w : V, G.Adj u.1.1 w → ∃ (hw : w ∉ R) (hP : P ⟨w, hw⟩),
    (H.induce {x | P x}).Adj u ⟨⟨w, hw⟩, hP⟩) (hG1_to_G : ∀ u v : {u : {x : V // x ∉ R} // P u}, u
    ≠ ⟨e₁', he1_P⟩ → u ≠ ⟨d₁', hd1_P⟩ → (H.induce {x | P x}).Adj u v → G.Adj u.1.1 v.1.1) (hG_to_P
    : ∀ (q : V) (hqR : q ∉ R), G.Adj d₁'.1 q → P ⟨q, hqR⟩) (hR_tri : ∀ u r, r ∈ R → r ∈ E.triOf u
    → u ∈ R) (φ : prismC3K2 ≃g H.induce {x | P x}) : ∃ S₁ : Finset {u : {x : V // x ∉ R} // P u},
    S₁.card ≤ 2 ∧ ∀ B : Set V, (∀ u ∈ S₁, u.1.1 ∈ B) → b₁ ∈ B → (∀ u : {u : {x : V // x ∉ R} // P
    u}, u.1.1 ∈ G.zeroForcingClosure B) ∧ c₁ ∈ G.zeroForcingClosure B ∧ a₁ ∈ G.zeroForcingClosure
    B ∧ a₂ ∈ G.zeroForcingClosure B := by
  classical
  have he1_inv : E.extNbr e₁'.1 = b₁ := by rw [← hb1_inv, E.extNbr_invol]
  have hd1_inv : E.extNbr d₁'.1 = c₁ := by rw [← hc1_inv, E.extNbr_invol]
  let e₁'' : {u : {x : V // x ∉ R} // P u} := ⟨e₁', he1_P⟩
  let d₁'' : {u : {x : V // x ∉ R} // P u} := ⟨d₁', hd1_P⟩
  obtain ⟨⟨i₀, j₀⟩, he1_φ⟩ : ∃ p, φ p = e₁'' := ⟨φ.symm e₁'', φ.apply_symm_apply e₁''⟩
  obtain ⟨⟨i₁, j₁⟩, hd1_φ⟩ : ∃ p, φ p = d₁'' := ⟨φ.symm d₁'', φ.apply_symm_apply d₁''⟩
  have hadj_p : prismC3K2.Adj (i₀, j₀) (i₁, j₁) := by
    rw [← φ.map_adj_iff, he1_φ, hd1_φ]; exact hadj_ed
  have hj_ne : j₀ ≠ j₁ := by
    intro hjeq; subst hjeq
    have hi_ne : i₀ ≠ i₁ := by
      rcases (prism_adj_iff (i₀, j₀) (i₁, j₀)).mp hadj_p with ⟨_, h⟩ | ⟨_, h⟩ <;> simp_all
    obtain ⟨i₂, hi20, hi21⟩ : ∃ i₂ : Fin 3, i₂ ≠ i₀ ∧ i₂ ≠ i₁ := by
      fin_cases i₀ <;> fin_cases i₁ <;> revert hi_ne <;> decide
    let w'' := φ (i₂, j₀)
    have hwe : w'' ≠ e₁'' := fun h ↦ hi20 (congrArg Prod.fst (φ.injective (h.trans he1_φ.symm)))
    have hwd : w'' ≠ d₁'' := fun h ↦ hi21 (congrArg Prod.fst (φ.injective (h.trans hd1_φ.symm)))
    have he_w_G : G.Adj w''.1.1 e₁'.1 := congrArg (·.1.1) he1_φ ▸ hG1_to_G w'' e₁'' hwe hwd
      (he1_φ ▸ φ.map_adj_iff.mpr ((prism_adj_iff _ _).mpr (Or.inr ⟨rfl, hi20⟩)))
    have hd_w_G : G.Adj w''.1.1 d₁'.1 := congrArg (·.1.1) hd1_φ ▸ hG1_to_G w'' d₁'' hwe hwd
      (hd1_φ ▸ φ.map_adj_iff.mpr ((prism_adj_iff _ _).mpr (Or.inr ⟨rfl, hi21⟩)))
    by_cases hw_tri : w''.1.1 ∈ E.triOf e₁'.1
    · have hd_not_tri : d₁'.1 ∉ E.triOf w''.1.1 := by
        rw [E.triOf_eq_of_mem hw_tri]; intro hd_tri
        have hne_ed : e₁'.1 ≠ d₁'.1 := fun h ↦ hi_ne (congrArg Prod.fst (φ.injective
          (he1_φ.trans ((Subtype.ext (Subtype.ext h) : e₁'' = d₁'').trans hd1_φ.symm))))
        exact hnadj_ed ((E.triOf_unit e₁'.1).1.isClique (E.triOf_mem e₁'.1) hd_tri hne_ed)
      exact w''.1.2 (by
        rw [← E.extNbr_invol w''.1.1, ← E.extNbr_uniq hd_w_G hd_not_tri, hd1_inv]; exact hc1R)
    · exact w''.1.2 (by rw [E.extNbr_uniq he_w_G.symm hw_tri, he1_inv]; exact hb1R)
  have hi_eq : i₁ = i₀ :=
    (prism_adj_iff (i₀, j₀) (i₁, j₁)).mp hadj_p |>.elim (·.1.symm) (fun h ↦ absurd h.1 hj_ne)
  obtain ⟨ia, ib, hia0, hib0, hiab⟩ : ∃ ia ib : Fin 3, ia ≠ i₀ ∧ ib ≠ i₀ ∧ ia ≠ ib := by
    fin_cases i₀ <;> decide
  refine ⟨{φ (i₀, j₀), φ (ia, j₀)}, Finset.card_le_two, fun B hS1 hb1B ↦ ?_⟩
  let C := G.zeroForcingClosure B
  have h00_C : (φ (i₀, j₀)).1.1 ∈ C := G.subset_zeroForcingClosure B (hS1 _ (by simp))
  have ha0_C : (φ (ia, j₀)).1.1 ∈ C := G.subset_zeroForcingClosure B (hS1 _ (by simp))
  have hb1_C : b₁ ∈ C := G.subset_zeroForcingClosure B hb1B
  have h_e1_eq : (φ (i₀, j₀)).1.1 = e₁'.1 := congrArg (·.1.1) he1_φ
  have h_d1_eq : (φ (i₀, j₁)).1.1 = d₁'.1 := hi_eq ▸ congrArg (·.1.1) hd1_φ
  have hne_ed'' : ∀ p : Fin 3 × Fin 2, p ≠ (i₀, j₀) → p ≠ (i₀, j₁) →
      φ p ≠ e₁'' ∧ φ p ≠ d₁'' := fun p hp0 hp1 ↦
    ⟨fun h ↦ hp0 (φ.injective (h.trans he1_φ.symm)),
     fun h ↦ (hi_eq ▸ hp1) (φ.injective (h.trans hd1_φ.symm))⟩
  have hadj_G_of_p : ∀ p r, p ≠ (i₀, j₀) → p ≠ (i₀, j₁) →
      prismC3K2.Adj p r → G.Adj (φ p).1.1 (φ r).1.1 := fun p r hp0 hp1 hpr ↦
    hG1_to_G (φ p) (φ r) (hne_ed'' p hp0 hp1).1 (hne_ed'' p hp0 hp1).2 (φ.map_adj_iff.mpr hpr)
  have hforce_p : ∀ p r, p ≠ (i₀, j₀) → p ≠ (i₀, j₁) → (φ p).1.1 ∈ C → prismC3K2.Adj p r →
      (∀ s, prismC3K2.Adj p s → s ≠ r → (φ s).1.1 ∈ C) → (φ r).1.1 ∈ C := by
    intro p r hp0 hp1 hpC hpr hoth
    refine mem_zeroForcingClosure_of_neighbors hpC (hadj_G_of_p p r hp0 hp1 hpr) fun q haq hqr ↦ ?_
    obtain ⟨hqR, hqP, hadj1⟩ := hinner (φ p) (hne_ed'' p hp0 hp1).1 (hne_ed'' p hp0 hp1).2 q haq
    let q'' : {u : {x : V // x ∉ R} // P u} := ⟨⟨q, hqR⟩, hqP⟩
    have hq_eq : (φ (φ.symm q'')).1.1 = q := congrArg (·.1.1) (φ.apply_symm_apply q'')
    rw [← hq_eq]
    exact hoth (φ.symm q'') (φ.map_adj_iff.mp (by rw [φ.apply_symm_apply]; exact hadj1))
      fun h ↦ hqr (by rw [← hq_eq, h])
  have hne01 : ∀ {x : Fin 3} {y : Fin 2}, x ≠ i₀ → (x, y) ≠ (i₀, j₀) ∧ (x, y) ≠ (i₀, j₁) :=
    fun hx ↦ ⟨fun h ↦ hx (congrArg Prod.fst h), fun h ↦ hx (congrArg Prod.fst h)⟩
  have h_tri_of_adj0 : ∀ {x : Fin 3}, x ≠ i₀ → (φ (x, j₀)).1.1 ∈ E.triOf e₁'.1 := fun hx ↦ by
    have h1 := h_e1_eq ▸ hadj_G_of_p _ _ (hne01 hx).1 (hne01 hx).2
      ((prism_adj_iff _ (i₀, j₀)).mpr (Or.inr ⟨rfl, hx⟩))
    rcases (E.adj_iff e₁'.1 (φ (_, j₀)).1.1).mp h1.symm with ⟨hm, _⟩ | hext
    · exact hm
    · exact False.elim ((φ (_, j₀)).1.2 (by rw [hext, he1_inv]; exact hb1R))
  have hb0_C : (φ (ib, j₀)).1.1 ∈ C := by
    refine mem_zeroForcingClosure_of_neighbors h00_C
      ((hadj_G_of_p (ib, j₀) (i₀, j₀) (hne01 hib0).1 (hne01 hib0).2
        ((prism_adj_iff _ _).mpr (Or.inr ⟨rfl, hib0⟩))).symm) fun q haq hqb ↦ ?_
    rw [h_e1_eq] at haq
    rcases (E.adj_iff e₁'.1 q).mp haq with ⟨hq_tri, hqe⟩ | rfl
    · have htri_eq : E.triOf e₁'.1 = {e₁'.1, (φ (ia, j₀)).1.1, (φ (ib, j₀)).1.1} := by
        refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;>
            first | exact E.triOf_mem _ | exact h_tri_of_adj0 hia0 | exact h_tri_of_adj0 hib0
        · rw [(E.triOf_unit e₁'.1).1.2, Finset.card_insert_of_notMem, Finset.card_pair]
          · exact fun h ↦ hiab (congrArg Prod.fst (φ.injective (Subtype.ext (Subtype.ext h))))
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h ↦ (hne01 hia0).1
                (φ.injective (Subtype.ext (Subtype.ext (h_e1_eq.trans h).symm))),
              fun h ↦ (hne01 hib0).1
                (φ.injective (Subtype.ext (Subtype.ext (h_e1_eq.trans h).symm)))⟩
      rw [htri_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hq_tri
      rcases hq_tri with rfl | rfl | rfl
      · exact absurd rfl hqe
      · exact ha0_C
      · exact absurd rfl hqb
    · rw [he1_inv]; exact hb1_C
  have hforce_tri : ∀ {x y : Fin 3}, x ≠ i₀ → y ≠ i₀ → x ≠ y →
      (φ (x, j₀)).1.1 ∈ C → (φ (y, j₀)).1.1 ∈ C → (φ (x, j₁)).1.1 ∈ C := by
    intro x y hx0 hy0 hxy hxC hyC
    refine hforce_p (x, j₀) (x, j₁) (hne01 hx0).1 (hne01 hx0).2 hxC
      ((prism_adj_iff _ _).mpr (Or.inl ⟨rfl, hj_ne⟩)) fun s has hne ↦ ?_
    rcases prismC3K2_adj_cases i₀ x y hx0.symm hy0.symm hxy j₀ j₁ hj_ne has with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact h00_C
    · exact hyC
  have ha1_C : (φ (ia, j₁)).1.1 ∈ C := hforce_tri hia0 hib0 hiab ha0_C hb0_C
  have hb1'_C : (φ (ib, j₁)).1.1 ∈ C := hforce_tri hib0 hia0 hiab.symm hb0_C ha0_C
  have hd1_C : (φ (i₀, j₁)).1.1 ∈ C := by
    refine hforce_p (ia, j₁) (i₀, j₁) (hne01 hia0).1 (hne01 hia0).2 ha1_C
      ((prism_adj_iff _ _).mpr (Or.inr ⟨rfl, hia0⟩)) fun s has hne ↦ ?_
    rcases prismC3K2_adj_cases i₀ ia ib hia0.symm hib0.symm hiab j₁ j₀ hj_ne.symm has with
      rfl | rfl | rfl
    · exact ha0_C
    · exact absurd rfl hne
    · exact hb1'_C
  have hall_G1 : ∀ u : {u : {x : V // x ∉ R} // P u}, u.1.1 ∈ C := by
    intro u; rw [← congrArg (·.1.1) (φ.apply_symm_apply u)]
    rcases fin3_cases_of_distinct i₀ ia ib hia0.symm hib0.symm hiab (φ.symm u).1 with
      rfl | rfl | rfl <;>
      rcases fin2_cases_of_ne j₀ j₁ hj_ne (φ.symm u).2 with rfl | rfl <;> assumption
  have hc1_C : c₁ ∈ C := by
    refine mem_zeroForcingClosure_of_neighbors (h_d1_eq ▸ hd1_C)
      (hc1_inv ▸ E.extNbr_adj c₁).symm fun q haq hqc ↦ ?_
    rcases (E.adj_iff d₁'.1 q).mp haq with ⟨hq_tri, _⟩ | rfl
    · have hq_notR : q ∉ R := fun hqR ↦ d₁'.2 (hR_tri d₁'.1 q hqR hq_tri)
      exact hall_G1 ⟨⟨q, hq_notR⟩, hG_to_P q hq_notR haq⟩
    · rw [hd1_inv] at hqc; exact absurd rfl hqc
  have ha1_v : a₁ ∈ C := force_first_of_tri E hT₁ (by rw [hT₁]; simp) hab1.symm hb1_inv
    hb1_C hc1_C (h_e1_eq ▸ h00_C)
  exact ⟨hall_G1, hc1_C, ha1_v, force_ext_of_tri E hT₁ ha12 ha1_v hb1_C hc1_C⟩

private lemma prism_comp_forces_R {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V} (E :
    TriUnitEnv G) {R : Finset V} {x₁ y₁ z₁ x₂ y₂ z₂ we₁ wd₁ we₂ wd₂ : V} (hwe1 : we₁ ∉ R) (hwd1 :
    wd₁ ∉ R) (hwe2 : we₂ ∉ R) (hwd2 : wd₂ ∉ R) (hR_eq : R = {x₁, y₁, z₁, x₂, y₂, z₂}) (hTx₁ :
    E.triOf x₁ = {x₁, y₁, z₁}) (hTx₂ : E.triOf x₂ = {x₂, y₂, z₂}) (hxy1 : x₁ ≠ y₁) (hyz1 : y₁ ≠
    z₁) (hx12 : E.extNbr x₁ = x₂) (hy1e : E.extNbr y₁ = we₁) (hz1d : E.extNbr z₁ = wd₁) (hy2e :
    E.extNbr y₂ = we₂) (hz2d : E.extNbr z₂ = wd₂) (hnadj_1 : ¬ G.Adj we₁ wd₁) {G' : SimpleGraph {x
    : V // x ∉ R}} (hG'_adj : ∀ u v : {x : V // x ∉ R}, G'.Adj u v ↔ twoPairAdj G R we₁ wd₁ we₂
    wd₂ u v) {Q : {x : V // x ∉ R} → Prop} (hQ_closed : ∀ u v : {x : V // x ∉ R}, G'.Adj u v → (Q
    u ↔ Q v)) (hQe1 : Q ⟨we₁, hwe1⟩) (hQd1 : Q ⟨wd₁, hwd1⟩) (hnQe2 : ¬ Q ⟨we₂, hwe2⟩) (hnQd2 : ¬ Q
    ⟨wd₂, hwd2⟩) (φ : prismC3K2 ≃g G'.induce {u | Q u}) : ∃ S₁ : Finset {u : {x : V // x ∉ R} // Q
    u}, S₁.card ≤ 2 ∧ ∀ B : Set V, (∀ u ∈ S₁, u.1.1 ∈ B) → y₁ ∈ B → (∀ u : {u : {x : V // x ∉ R}
    // Q u}, u.1.1 ∈ G.zeroForcingClosure B) ∧ z₁ ∈ G.zeroForcingClosure B ∧ x₁ ∈
    G.zeroForcingClosure B ∧ x₂ ∈ G.zeroForcingClosure B := by
  have hx21 : E.extNbr x₂ = x₁ := by rw [← hx12, E.extNbr_invol]
  have he1y : E.extNbr we₁ = y₁ := by rw [← hy1e, E.extNbr_invol]
  have hd1z : E.extNbr wd₁ = z₁ := by rw [← hz1d, E.extNbr_invol]
  have hR_tris : R = E.triOf x₁ ∪ E.triOf x₂ := hR_eq ▸ union_two_tris_eq E hTx₁ hTx₂
  have hadj_ed : G'.Adj ⟨we₁, hwe1⟩ ⟨wd₁, hwd1⟩ := (hG'_adj _ _).mpr
    ⟨fun h ↦ hyz1 (by rw [← he1y, ← hd1z]; exact congrArg E.extNbr (congrArg Subtype.val h)),
     Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  refine prism_component_forces E (by rw [hR_eq]; simp) (by rw [hR_eq]; simp) hy1e hz1d
    hTx₁ hxy1 hx12 hnadj_1 hQe1 hQd1 hadj_ed
    (fun u hu_e hu_d w haw ↦ by
      have hw_notR : w ∉ R := fun hwR ↦ by
        have hu_eq : u.1.1 = E.extNbr w :=
          eq_extNbr_of_notMem_two_tris_of_adj E (hR_tris ▸ u.1.2) (hR_tris ▸ hwR) haw
        rw [hR_eq] at hwR; simp only [Finset.mem_insert, Finset.mem_singleton] at hwR
        rcases hwR with rfl | rfl | rfl | rfl | rfl | rfl
        · exact u.1.2 (by rw [hu_eq, hx12, hR_eq]; simp)
        · exact hu_e (Subtype.ext (Subtype.ext (hu_eq.trans hy1e)))
        · exact hu_d (Subtype.ext (Subtype.ext (hu_eq.trans hz1d)))
        · exact u.1.2 (by rw [hu_eq, hx21, hR_eq]; simp)
        · exact hnQe2 ((Subtype.ext (hu_eq.trans hy2e) : u.1 = ⟨we₂, hwe2⟩) ▸ u.2)
        · exact hnQd2 ((Subtype.ext (hu_eq.trans hz2d) : u.1 = ⟨wd₂, hwd2⟩) ▸ u.2)
      have hadjG' : G'.Adj u.1 ⟨w, hw_notR⟩ :=
        (hG'_adj _ _).mpr ⟨fun h ↦ G.ne_of_adj haw (congrArg Subtype.val h), Or.inl haw⟩
      exact ⟨hw_notR, (hQ_closed u.1 ⟨w, hw_notR⟩ hadjG').mp u.2, hadjG'⟩)
    (fun u v hu_e hu_d hadj1 ↦ by
      rcases (hG'_adj u.1 v.1).mp hadj1 with ⟨_, hG | h23 | h32 | h45 | h54⟩
      · exact hG
      · exact absurd (Subtype.ext (Subtype.ext h23.1)) hu_e
      · exact absurd (Subtype.ext (Subtype.ext h32.1)) hu_d
      · exact absurd ((Subtype.ext h45.1 : u.1 = ⟨we₂, hwe2⟩) ▸ u.2) hnQe2
      · exact absurd ((Subtype.ext h54.1 : u.1 = ⟨wd₂, hwd2⟩) ▸ u.2) hnQd2)
    (fun q hqR haq ↦ (hQ_closed ⟨wd₁, hwd1⟩ ⟨q, hqR⟩ ((hG'_adj _ _).mpr
      ⟨fun h ↦ G.ne_of_adj haq (congrArg Subtype.val h), Or.inl haq⟩)).mp hQd1)
    (fun u r hr hru ↦ mem_two_tris_of_mem_tri E hR_tris hr hru) φ

private lemma prism_one_big_lift.{u} {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (E : TriUnitEnv G) {R : Finset V} {x₁ y₁ z₁ x₂ y₂ z₂ we₁ wd₁ we₂ wd₂ : V} (hwe1 : we₁ ∉ R)
    (hwd1 : wd₁ ∉ R) (hwe2 : we₂ ∉ R) (hwd2 : wd₂ ∉ R) (hR_eq : R = {x₁, y₁, z₁, x₂, y₂, z₂})
    (hTx₁ : E.triOf x₁ = {x₁, y₁, z₁}) (hTx₂ : E.triOf x₂ = {x₂, y₂, z₂}) (hxy1 : x₁ ≠ y₁) (hyz1 :
    y₁ ≠ z₁) (hxz2 : x₂ ≠ z₂) (hx12 : E.extNbr x₁ = x₂) (hy1e : E.extNbr y₁ = we₁) (hz1d :
    E.extNbr z₁ = wd₁) (hy2e : E.extNbr y₂ = we₂) (hz2d : E.extNbr z₂ = wd₂) (hnadj_1 : ¬ G.Adj
    we₁ wd₁) {G' : SimpleGraph {x : V // x ∉ R}} (hG'_adj : ∀ u v : {x : V // x ∉ R}, G'.Adj u v ↔
    twoPairAdj G R we₁ wd₁ we₂ wd₂ u v) {Q : {x : V // x ∉ R} → Prop} [DecidablePred Q] (hQ_closed
    : ∀ u v : {x : V // x ∉ R}, G'.Adj u v → (Q u ↔ Q v)) (hQe1 : Q ⟨we₁, hwe1⟩)
    (hQd1 : Q ⟨wd₁, hwd1⟩) (hnQe2 : ¬ Q ⟨we₂, hwe2⟩) (hnQd2 : ¬ Q ⟨wd₂, hwd2⟩)
    (hQ2_props : let HQ2 := G'.induce {u | ¬ Q u}
      HQ2.Connected ∧ HQ2.IsClawFree ∧ IsDiamondFree HQ2 ∧
      (∀ [DecidableRel HQ2.Adj], HQ2.IsRegularOfDegree 3) ∧
      IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g HQ2))
    (hQ_cards : Fintype.card {u | Q u} + Fintype.card {u | ¬ Q u} = Fintype.card V - 6)
    (hcard18 : 18 ≤ Fintype.card V) (φ₁ : prismC3K2 ≃g G'.induce {u | Q u})
    (hnφ2 : ¬ Nonempty (prismC3K2 ≃g G'.induce {u | ¬ Q u}))
    (ih : ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj], H.Connected → H.IsClawFree → IsDiamondFree H →
      H.IsRegularOfDegree 3 → 12 ≤ Fintype.card W → Fintype.card W < Fintype.card V →
      H.zeroForcingNumber ≤ Fintype.card W / 3)
    : G.zeroForcingNumber ≤ Fintype.card V / 3 := by
  classical
  have hx21 : E.extNbr x₂ = x₁ := by rw [← hx12, E.extNbr_invol]
  let HQ2 := G'.induce {u | ¬ Q u}
  have hnQ_e1 : ∀ {u : {x : V // x ∉ R}}, ¬ Q u → u.1 ≠ we₁ := fun {u} hQ h ↦
    hQ ((Subtype.ext h.symm : (⟨we₁, hwe1⟩ : {x : V // x ∉ R}) = u) ▸ hQe1)
  have hnQ_d1 : ∀ {u : {x : V // x ∉ R}}, ¬ Q u → u.1 ≠ wd₁ := fun {u} hQ h ↦
    hQ ((Subtype.ext h.symm : (⟨wd₁, hwd1⟩ : {x : V // x ∉ R}) = u) ▸ hQd1)
  have hcard_Q1 : Fintype.card {u | Q u} = 6 := card_eq_six_of_prism_iso φ₁
  have hcard_Q2 : Fintype.card {u | ¬ Q u} = Fintype.card V - 12 := by omega
  have h12_Q2 := twelve_le_of_comp_props hQ2_props hnφ2
  have hQ2_zf : HQ2.zeroForcingNumber ≤ (Fintype.card V - 12) / 3 := hcard_Q2 ▸
    ih HQ2 hQ2_props.1 hQ2_props.2.1 hQ2_props.2.2.1 hQ2_props.2.2.2.1 h12_Q2 (by omega)
  obtain ⟨B₂, hB₂_zf, hB₂_card⟩ := HQ2.exists_isZeroForcingSet_ncard_eq
  obtain ⟨L₂, hL₂, _, _, huniv₂, _⟩ := HQ2.exists_isForcingSeq_of_isZeroForcingSet hB₂_zf
  have hR_tris : R = E.triOf x₁ ∪ E.triOf x₂ := hR_eq ▸ union_two_tris_eq E hTx₁ hTx₂
  obtain ⟨S₁, hS₁_card, hS₁_force⟩ := prism_comp_forces_R E
    hwe1 hwd1 hwe2 hwd2 hR_eq hTx₁ hTx₂ hxy1 hyz1 hx12
    hy1e hz1d hy2e hz2d hnadj_1 hG'_adj hQ_closed hQe1 hQd1 hnQe2 hnQd2 φ₁
  let f₂ : {u : {x : V // x ∉ R} // ¬ Q u} → V := fun u ↦ u.1.1
  let B : Set V := ((S₁.image (fun u ↦ u.1.1) : Finset V) : Set V) ∪
    (f₂ '' B₂) ∪ (({y₁, y₂} : Finset V) : Set V)
  have hB_le : B.ncard ≤ Fintype.card V / 3 := by
    have h1 : B.ncard ≤ S₁.card + (f₂ '' B₂).ncard + 2 :=
      ncard_image_union_pair_le _ S₁ (f₂ '' B₂) y₁ y₂
    have h2 : (f₂ '' B₂).ncard ≤ B₂.ncard := Set.ncard_image_le
    have h3 : B₂.ncard ≤ (Fintype.card V - 12) / 3 := hB₂_card ▸ hQ2_zf
    omega
  let C := G.zeroForcingClosure B
  obtain ⟨hall_Q1, hz1_C, hx1_C, hx2_C⟩ := hS₁_force B
    (fun u hu ↦ Or.inl (Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hu))))
    (Or.inr (by simp))
  have hy1_C : y₁ ∈ C := zfc_mem_union_inr (by simp)
  have hy2_C : y₂ ∈ C := zfc_mem_union_inr (by simp)
  have hz2_C : z₂ ∈ C := force_third_of_tri E (hTx₂.trans tri_swap23) hxz2 hx21 hx2_C hy2_C hx1_C
  have hwe2_C : we₂ ∈ C := force_ext_mid_of_tri E hTx₂ (by rw [hTx₂]; simp) hy2e hx2_C hy2_C hz2_C
  have hwd2_C : wd₂ ∈ C := force_ext_last_of_tri E hTx₂ (by rw [hTx₂]; simp) hz2d hx2_C hy2_C hz2_C
  have hall_Q2 : ∀ k ≤ L₂.length, ∀ u ∈ forcingPrefix B₂ L₂ k, f₂ u ∈ C := by
    refine prefix_image_mem_of_step f₂ C
      (fun u hu ↦ G.subset_zeroForcingClosure B (Or.inl (Or.inr ⟨u, hu, rfl⟩))) le_rfl
      fun k hk _ hprev ↦ ?_
    rcases (hG'_adj L₂[k].1.1 L₂[k].2.1).mp (hL₂ ⟨k, hk⟩).2.2.1 with
      ⟨_, hadjG | h23 | h32 | h45 | h54⟩
    · refine step_image_mem_of_forcingPrefix rfl hL₂ f₂ k hk hprev hadjG fun q haq _ hextra ↦ ?_
      by_cases hqR : q ∈ R
      · have hu_eq : L₂[k].1.1.1 = E.extNbr q :=
          eq_extNbr_of_notMem_two_tris_of_adj E (hR_tris ▸ L₂[k].1.1.2) (hR_tris ▸ hqR) haq
        rw [hR_eq] at hqR; simp only [Finset.mem_insert, Finset.mem_singleton] at hqR
        rcases hqR with rfl | rfl | rfl | rfl | rfl | rfl
        · exact False.elim (L₂[k].1.1.2 (by rw [hu_eq, hx12, hR_eq]; simp))
        · exact absurd (hu_eq.trans hy1e) (hnQ_e1 L₂[k].1.2)
        · exact absurd (hu_eq.trans hz1d) (hnQ_d1 L₂[k].1.2)
        · exact False.elim (L₂[k].1.1.2 (by rw [hu_eq, hx21, hR_eq]; simp))
        · exact hy2_C
        · exact hz2_C
      · by_cases hqQ : Q ⟨q, hqR⟩
        · exact hall_Q1 ⟨⟨q, hqR⟩, hqQ⟩
        · let q'' : {u : {x : V // x ∉ R} // ¬ Q u} := ⟨⟨q, hqR⟩, hqQ⟩
          have hadj2 : HQ2.Adj L₂[k].1 q'' :=
            (hG'_adj _ _).mpr ⟨fun h ↦ G.ne_of_adj haq (congrArg Subtype.val h), Or.inl haq⟩
          have hq''_eq : L₂[k].2 = q'' := by_contra fun hne ↦ hextra q'' hadj2 (Ne.symm hne) rfl
          exact False.elim (‹q ≠ L₂[k].2.1.1› (congrArg f₂ hq''_eq.symm))
    · exact absurd h23.1 (hnQ_e1 L₂[k].1.2)
    · exact absurd h32.1 (hnQ_d1 L₂[k].1.2)
    · change L₂[k].2.1.1 ∈ C; rw [h45.2]; exact hwd2_C
    · change L₂[k].2.1.1 ∈ C; rw [h54.2]; exact hwe2_C
  have hB_zf : G.IsZeroForcingSet B := by
    rw [isZeroForcingSet_iff]; ext v; simp only [Set.mem_univ, iff_true]
    by_cases hvR : v ∈ R
    · rw [hR_eq] at hvR; simp only [Finset.mem_insert, Finset.mem_singleton] at hvR
      rcases hvR with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · by_cases hvQ : Q ⟨v, hvR⟩
      · exact hall_Q1 ⟨⟨v, hvR⟩, hvQ⟩
      · exact hall_Q2 L₂.length le_rfl ⟨⟨v, hvR⟩, hvQ⟩
          (by rw [forcingPrefix_of_length_le B₂ L₂ le_rfl, huniv₂]; exact Set.mem_univ _)
  exact (G.zeroForcingNumber_le_of_isZeroForcingSet hB_zf).trans hB_le

private lemma finish_L'_of_R_sub {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V} (E :
    TriUnitEnv G) {R : Finset V} {x₁ x₂ we wd we2 wd2 : V} {G' : SimpleGraph {x : V // x ∉ R}} {B'
    : Set {x : V // x ∉ R}} {L' : List ({x : V // x ∉ R} × {x : V // x ∉ R})} {B : Set V} (hR_tris
    : R = E.triOf x₁ ∪ E.triOf x₂) (hG'_adj : ∀ u v : {x : V // x ∉ R}, G'.Adj u v ↔ twoPairAdj G
    R we wd we2 wd2 u v) (hL' : G'.IsForcingSeq B' L') (huniv' : B' ∪ {v | v ∈ L'.map Prod.snd} =
    Set.univ) (hB'_C : ∀ u' ∈ B', u'.1 ∈ G.zeroForcingClosure B) (hR_sub_C : ∀ r ∈ R, r ∈
    G.zeroForcingClosure B) (hwe_C : we ∈ G.zeroForcingClosure B) (hwd_C : wd ∈
    G.zeroForcingClosure B) (hwe2_C : we2 ∈ G.zeroForcingClosure B) (hwd2_C : wd2 ∈
    G.zeroForcingClosure B) : G.IsZeroForcingSet B := by
  have hall_L' : ∀ k ≤ L'.length, ∀ u' ∈ forcingPrefix B' L' k, u'.1 ∈ G.zeroForcingClosure B :=
    prefix_image_mem_of_step Subtype.val (G.zeroForcingClosure B) hB'_C le_rfl fun k hk _ hprev ↦
      (hG'_adj L'[k].1 L'[k].2).mp (hL' ⟨k, hk⟩).2.2.1 |>.2.elim
        (fun hadjG ↦ step_image_mem_of_notMem_R E hR_tris (fun u v huv ↦ (hG'_adj u v).mpr
          ⟨fun h ↦ G.ne_of_adj huv (congrArg Subtype.val h), Or.inl huv⟩)
          hL' k hk hprev hadjG fun r hr _ ↦ hR_sub_C r hr)
        (by rintro (⟨_, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩) <;>
          first | exact hv ▸ hwd_C | exact hv ▸ hwe_C | exact hv ▸ hwd2_C | exact hv ▸ hwe2_C)
  rw [isZeroForcingSet_iff]; ext v; simp only [Set.mem_univ, iff_true]
  exact if hvR : v ∈ R then hR_sub_C v hvR else hall_L' L'.length le_rfl ⟨v, hvR⟩
    (by rw [forcingPrefix_of_length_le B' L' le_rfl, huniv']; exact Set.mem_univ _)

private lemma configII_lift_of_trav {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (E
    : TriUnitEnv G) {R : Finset V} {x₁ y₁ z₁ x₂ y₂ z₂ we wd we2 wd2 : V} {G' : SimpleGraph {x : V
    // x ∉ R}} {B' : Set {x : V // x ∉ R}} {L' : List ({x : V // x ∉ R} × {x : V // x ∉ R})} (hwe
    : we ∉ R) (hwd : wd ∉ R) (hwe2 : we2 ∉ R) (hwd2 : wd2 ∉ R) (hR_eq : R = {x₁, y₁, z₁, x₂, y₂,
    z₂}) (hTx₁ : E.triOf x₁ = {x₁, y₁, z₁}) (hTx₂ : E.triOf x₂ = {x₂, y₂, z₂}) (hxy1 : x₁ ≠ y₁)
    (hyz1 : y₁ ≠ z₁) (hxy2 : x₂ ≠ y₂) (hxz2 : x₂ ≠ z₂) (hyz2 : y₂ ≠ z₂) (hx12 : E.extNbr x₁ = x₂)
    (hy1e : E.extNbr y₁ = we) (hz1d : E.extNbr z₁ = wd) (hy2e : E.extNbr y₂ = we2) (hz2d :
    E.extNbr z₂ = wd2) (hnadj_wed : ¬ G.Adj we wd) (hG'_adj : ∀ u v : {x : V // x ∉ R}, G'.Adj u v
    ↔ twoPairAdj G R we wd we2 wd2 u v) (hL' : G'.IsForcingSeq B' L') (huniv' : B' ∪ {v | v ∈
    L'.map Prod.snd} = Set.univ) (hcard6 : 6 ≤ Fintype.card V) (hB'_card : B'.ncard ≤
    (Fintype.card V - 6) / 3) (m : ℕ) (hm : m < L'.length) (hLm : L'[m] = (⟨we, hwe⟩, ⟨wd, hwd⟩))
    (hno_prev : ∀ (k : ℕ) (hk : k < m), let p := L'[k]'(hk.trans hm)
      p ≠ (⟨we, hwe⟩, ⟨wd, hwd⟩) ∧ p ≠ (⟨wd, hwd⟩, ⟨we, hwe⟩) ∧ p ≠ (⟨we2, hwe2⟩, ⟨wd2, hwd2⟩)
      ∧ p ≠ (⟨wd2, hwd2⟩, ⟨we2, hwe2⟩))
    : G.zeroForcingNumber ≤ Fintype.card V / 3 := by
  classical
  have hx21 : E.extNbr x₂ = x₁ := by rw [← hx12, E.extNbr_invol]
  have he1y : E.extNbr we = y₁ := by rw [← hy1e, E.extNbr_invol]
  have hd1z : E.extNbr wd = z₁ := by rw [← hz1d, E.extNbr_invol]
  have he2y : E.extNbr we2 = y₂ := by rw [← hy2e, E.extNbr_invol]
  have hd2z : E.extNbr wd2 = z₂ := by rw [← hz2d, E.extNbr_invol]
  let we' : {x : V // x ∉ R} := ⟨we, hwe⟩; let wd' : {x : V // x ∉ R} := ⟨wd, hwd⟩
  let we2' : {x : V // x ∉ R} := ⟨we2, hwe2⟩; let wd2' : {x : V // x ∉ R} := ⟨wd2, hwd2⟩
  have hR_tris : R = E.triOf x₁ ∪ E.triOf x₂ := hR_eq ▸ union_two_tris_eq E hTx₁ hTx₂
  have hR_tri : ∀ u r, r ∈ R → r ∈ E.triOf u → u ∈ R :=
    fun u r hr hru ↦ mem_two_tris_of_mem_tri E hR_tris hr hru
  have hzf_m : G'.ZeroForces (forcingPrefix B' L' m) L'[m].1 L'[m].2 := hL' ⟨m, hm⟩
  have hLm1 : L'[m].1 = we' := congrArg Prod.fst hLm
  have hLm2 : L'[m].2 = wd' := congrArg Prod.snd hLm
  have hwd'_not_m : wd' ∉ forcingPrefix B' L' m := hLm2 ▸ hzf_m.2.1
  have hadj_wed : G'.Adj we' wd' := (hG'_adj we' wd').mpr
    ⟨fun h ↦ hyz1 (by rw [← he1y, ← hd1z]; exact congrArg E.extNbr (congrArg Subtype.val h)),
     Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have hwe2_ne_d2 : we2' ≠ wd2' :=
    fun h ↦ hyz2 (by rw [← he2y, ← hd2z]; exact congrArg E.extNbr (congrArg Subtype.val h))
  have hne_we : ∀ (k : ℕ) (hk : k < m), (L'[k]'(hk.trans hm)).1 ≠ we' := fun k hk h1 ↦
    hwd'_not_m (forcingPrefix_mono B' L' hk.le (by_contra fun hnot ↦
      (hno_prev k hk).1 (Prod.ext h1 ((hL' ⟨k, hk.trans hm⟩).2.2.2 wd' (h1 ▸ hadj_wed) hnot).symm)))
  have hne_wd : ∀ (k : ℕ) (hk : k < m), (L'[k]'(hk.trans hm)).1 ≠ wd' := fun k hk h1 ↦
    hwd'_not_m (forcingPrefix_mono B' L' hk.le (h1 ▸ (hL' ⟨k, hk.trans hm⟩).1))
  have hR_nbr_common : ∀ (k : ℕ) (hk : k < m) (r : V), r ∈ R →
      (L'[k]'(hk.trans hm)).1.1 = E.extNbr r → r = y₂ ∨ r = z₂ := by
    intro k hk r hr hu_eq
    rw [hR_eq] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim ((L'[k]'(hk.trans hm)).1.2 (by rw [hu_eq, hx12, hR_eq]; simp))
    · exact False.elim (hne_we k hk (Subtype.ext (hu_eq.trans hy1e)))
    · exact False.elim (hne_wd k hk (Subtype.ext (hu_eq.trans hz1d)))
    · exact False.elim ((L'[k]'(hk.trans hm)).1.2 (by rw [hu_eq, hx21, hR_eq]; simp))
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hfinish_trav : ∀ (B : Set V), B.ncard ≤ B'.ncard + 2 →
      (∀ u' ∈ B', u'.1 ∈ G.zeroForcingClosure B) → z₁ ∈ G.zeroForcingClosure B →
      (y₂ ∈ G.zeroForcingClosure B ∨ z₂ ∈ G.zeroForcingClosure B) →
      (∀ (k : ℕ) (hk : k < m) (r : V), r ∈ R → (L'[k]'(hk.trans hm)).1.1 = E.extNbr r →
        r ∈ G.zeroForcingClosure B) → G.zeroForcingNumber ≤ Fintype.card V / 3 := by
    intro B hB_le hB'_C hz1_C hyz2_C hR_nbr_m
    let C := G.zeroForcingClosure B
    have hpref_m : ∀ k ≤ m, ∀ u' ∈ forcingPrefix B' L' k, u'.1 ∈ C := by
      refine prefix_image_mem_of_step Subtype.val C hB'_C hm.le fun k hk hkm hprev ↦ ?_
      have hadj_step : G.Adj L'[k].1.1 L'[k].2.1 := (hG'_adj _ _).mp (hL' ⟨k, hk⟩).2.2.1 |>.2.elim
        id (by
          rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact absurd (Subtype.ext h1) (hne_we k hkm)
          · exact absurd (Subtype.ext h1) (hne_wd k hkm)
          · exact absurd (Prod.ext (Subtype.ext h1) (Subtype.ext h2)) (hno_prev k hkm).2.2.1
          · exact absurd (Prod.ext (Subtype.ext h1) (Subtype.ext h2)) (hno_prev k hkm).2.2.2)
      exact step_image_mem_of_notMem_R E hR_tris (fun u v huv ↦ (hG'_adj u v).mpr
        ⟨fun h ↦ G.ne_of_adj huv (congrArg Subtype.val h), Or.inl huv⟩)
        hL' k hk hprev hadj_step (hR_nbr_m k hkm)
    have hwe_C : we ∈ C := hpref_m m le_rfl we' (hLm1 ▸ hzf_m.1)
    have hy1_C : y₁ ∈ C := by
      refine mem_zeroForcingClosure_of_neighbors hwe_C (he1y ▸ E.extNbr_adj we) fun q haq hqy ↦ ?_
      rcases (E.adj_iff we q).mp haq with ⟨hq_tri, hqwe⟩ | rfl
      · let q' : {x : V // x ∉ R} := ⟨q, notMem_two_tris_of_mem_tri E hR_tris hwe hq_tri⟩
        have haq' : G'.Adj we' q' :=
          (hG'_adj we' q').mpr ⟨fun h ↦ hqwe (congrArg Subtype.val h.symm), Or.inl haq⟩
        exact hpref_m m le_rfl q' (by_contra fun hnot ↦ hnadj_wed (by
          have hqw : q = wd := congrArg Subtype.val ((hLm1 ▸ hLm2 ▸ hzf_m).2.2.2 q' haq' hnot)
          rwa [← hqw]))
      · rw [he1y] at hqy; exact absurd rfl hqy
    have hx1_C : x₁ ∈ C :=
      force_first_of_tri E hTx₁ (by rw [hTx₁]; simp) hxy1.symm hy1e hy1_C hz1_C hwe_C
    have hwd_C : wd ∈ C := force_ext_last_of_tri E hTx₁ (by rw [hTx₁]; simp) hz1d hx1_C hy1_C hz1_C
    have hx2_C : x₂ ∈ C := force_ext_of_tri E hTx₁ hx12 hx1_C hy1_C hz1_C
    have hyz2_both : y₂ ∈ C ∧ z₂ ∈ C := hyz2_C.elim
      (fun h ↦ ⟨h, force_third_of_tri E (hTx₂.trans tri_swap23) hxz2 hx21 hx2_C h hx1_C⟩)
      (fun h ↦ ⟨force_third_of_tri E hTx₂ hxy2 hx21 hx2_C h hx1_C, h⟩)
    have hwe2_C : we2 ∈ C :=
      force_ext_mid_of_tri E hTx₂ (by rw [hTx₂]; simp) hy2e hx2_C hyz2_both.1 hyz2_both.2
    have hwd2_C : wd2 ∈ C :=
      force_ext_last_of_tri E hTx₂ (by rw [hTx₂]; simp) hz2d hx2_C hyz2_both.1 hyz2_both.2
    have hR_sub_C : ∀ r ∈ R, r ∈ C := fun r hr ↦ by
      rw [hR_eq] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | assumption | exact hyz2_both.1 | exact hyz2_both.2
    have := hB'_card; have := hcard6
    exact (G.zeroForcingNumber_le_of_isZeroForcingSet (finish_L'_of_R_sub E hR_tris hG'_adj hL'
      huniv' hB'_C hR_sub_C hwe_C hwd_C hwe2_C hwd2_C)).trans (by omega)
  by_cases hact_wd2 : ∃ (k : ℕ) (hk : k < m), (L'[k]'(hk.trans hm)).1 = wd2'
  · by_cases hact_we2 : ∃ (k : ℕ) (hk : k < m), (L'[k]'(hk.trans hm)).1 = we2'
    · have hdisj12 : Disjoint (E.triOf x₁) (E.triOf x₂) := E.disjoint_of_ne fun h ↦
        E.extNbr_notMem x₁ (by rw [hx12, h, hTx₂]; simp)
      have hact2 : ∀ {u' v' : {x : V // x ∉ R}} {ru : V}, ru ∈ E.triOf x₂ → E.extNbr u'.1 = ru →
          (u' = we2' ∧ v' = wd2') ∨ (u' = wd2' ∧ v' = we2') →
          (∃ (k : ℕ) (hk : k < m), (L'[k]'(hk.trans hm)).1 = u') → u' ∈ B' := by
        intro u' v' ru hru2 hext_u huv ⟨k, hk, hLk⟩
        refine mem_base_of_act_without_ext E hL' (d₁' := v')
          (hR_tris ▸ Finset.mem_union_right _ hru2) hext_u hR_tri (fun w' hw' ↦ ?_)
          (fun a b hab ↦ (hG'_adj a b).mpr
            ⟨fun h ↦ G.ne_of_adj hab (congrArg Subtype.val h), Or.inl hab⟩)
          (hk.trans hm) hLk fun j hj ↦ by
            have hjm := hj.trans_lt hk
            rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨(hno_prev j hjm).2.2.1, (hno_prev j hjm).2.2.2⟩
            · exact ⟨(hno_prev j hjm).2.2.2, (hno_prev j hjm).2.2.1⟩
        rcases (hG'_adj u' w').mp hw' with ⟨_, hG | h23 | h32 | h45 | h54⟩
        · exact Or.inr hG
        · exact absurd ((by rw [← hext_u, h23.1, he1y] : ru = y₁) ▸ hru2)
            (Finset.disjoint_left.mp hdisj12 (by rw [hTx₁]; simp))
        · exact absurd ((by rw [← hext_u, h32.1, hd1z] : ru = z₁) ▸ hru2)
            (Finset.disjoint_left.mp hdisj12 (by rw [hTx₁]; simp))
        · rcases huv with ⟨_, rfl⟩ | ⟨h, _⟩
          · exact Or.inl (Subtype.ext h45.2)
          · exact absurd ((Subtype.ext h45.1 : u' = we2').symm.trans h) hwe2_ne_d2
        · rcases huv with ⟨h, _⟩ | ⟨_, rfl⟩
          · exact absurd ((Subtype.ext h54.1 : u' = wd2').symm.trans h) hwe2_ne_d2.symm
          · exact Or.inl (Subtype.ext h54.2)
      have hwe2_B' : we2' ∈ B' := hact2 (by rw [hTx₂]; simp) he2y (Or.inl ⟨rfl, rfl⟩) hact_we2
      have hwd2_B' : wd2' ∈ B' := hact2 (by rw [hTx₂]; simp) hd2z (Or.inr ⟨rfl, rfl⟩) hact_wd2
      let B : Set V :=
        Subtype.val '' (B' \ {we2', wd2'}) ∪ (({z₁, x₂, y₂, z₂} : Finset V) : Set V)
      have hB_le := ncard_drop2_union_quad_le hwe2_ne_d2 hwe2_B' hwd2_B' z₁ x₂ y₂ z₂
      let C := G.zeroForcingClosure B
      have hz1_C : z₁ ∈ C := zfc_mem_union_inr (by simp)
      have hx2_C : x₂ ∈ C := zfc_mem_union_inr (by simp)
      have hy2_C : y₂ ∈ C := zfc_mem_union_inr (by simp)
      have hz2_C : z₂ ∈ C := zfc_mem_union_inr (by simp)
      have hwe2_C : we2 ∈ C :=
        force_ext_mid_of_tri E hTx₂ (by rw [hTx₂]; simp) hy2e hx2_C hy2_C hz2_C
      have hwd2_C : wd2 ∈ C :=
        force_ext_last_of_tri E hTx₂ (by rw [hTx₂]; simp) hz2d hx2_C hy2_C hz2_C
      refine hfinish_trav B hB_le (fun u' hu' ↦ if h1 : u' = we2' then h1 ▸ hwe2_C
        else if h2 : u' = wd2' then h2 ▸ hwd2_C
        else G.subset_zeroForcingClosure B (Or.inl ⟨u', ⟨hu', fun h ↦ h.elim h1 h2⟩, rfl⟩))
        hz1_C (Or.inl hy2_C) fun k hk r hr hu_eq ↦ by
        rcases hR_nbr_common k hk r hr hu_eq with rfl | rfl <;> assumption
    · let B : Set V := Subtype.val '' B' ∪ ({z₁, z₂} : Finset V)
      refine hfinish_trav B
        ((ncard_image_val_union_le B' _).trans (Nat.add_le_add_left Finset.card_le_two _))
        (fun u' hu' ↦ G.subset_zeroForcingClosure B (Or.inl ⟨u', hu', rfl⟩))
        (zfc_mem_union_inr (by simp)) (Or.inr (zfc_mem_union_inr (by simp)))
        fun k hk r hr hu_eq ↦ (hR_nbr_common k hk r hr hu_eq).elim
          (fun h ↦ False.elim (hact_we2 ⟨k, hk, Subtype.ext (hu_eq.trans (h ▸ hy2e))⟩))
          (fun h ↦ h ▸ zfc_mem_union_inr (by simp))
  · let B : Set V := Subtype.val '' B' ∪ ({z₁, y₂} : Finset V)
    refine hfinish_trav B
      ((ncard_image_val_union_le B' _).trans (Nat.add_le_add_left Finset.card_le_two _))
      (fun u' hu' ↦ G.subset_zeroForcingClosure B (Or.inl ⟨u', hu', rfl⟩))
      (zfc_mem_union_inr (by simp)) (Or.inl (zfc_mem_union_inr (by simp)))
      fun k hk r hr hu_eq ↦ (hR_nbr_common k hk r hr hu_eq).elim
        (fun h ↦ h ▸ zfc_mem_union_inr (by simp))
        (fun h ↦ False.elim (hact_wd2 ⟨k, hk, Subtype.ext (hu_eq.trans (h ▸ hz2d))⟩))

private lemma configII_lift_of_no_trav_pair {V : Type*} [Fintype V] [DecidableEq V] {G :
    SimpleGraph V} (E : TriUnitEnv G) {R : Finset V} {x₁ y₁ z₁ x₂ y₂ z₂ we₁ wd₁ we₂ wd₂ : V} {G' :
    SimpleGraph {x : V // x ∉ R}} {B' : Set {x : V // x ∉ R}} {L' : List ({x : V // x ∉ R} × {x :
    V // x ∉ R})} (hwe1 : we₁ ∉ R) (hwd1 : wd₁ ∉ R) (hwe2 : we₂ ∉ R) (hwd2 : wd₂ ∉ R) (hR_eq : R =
    {x₁, y₁, z₁, x₂, y₂, z₂}) (hTx₁ : E.triOf x₁ = {x₁, y₁, z₁}) (hTx₂ : E.triOf x₂ = {x₂, y₂,
    z₂}) (hyz1 : y₁ ≠ z₁) (hyz2 : y₂ ≠ z₂) (hx12 : E.extNbr x₁ = x₂) (hy1e : E.extNbr y₁ = we₁)
    (hz1d : E.extNbr z₁ = wd₁) (hy2e : E.extNbr y₂ = we₂) (hz2d : E.extNbr z₂ = wd₂) (hG'_adj : ∀
    u v : {x : V // x ∉ R}, G'.Adj u v ↔ twoPairAdj G R we₁ wd₁ we₂ wd₂ u v) (hL' :
    G'.IsForcingSeq B' L') (huniv' : B' ∪ {v | v ∈ L'.map Prod.snd} = Set.univ) (hcard6 : 6 ≤
    Fintype.card V) (hB'_card : B'.ncard ≤ (Fintype.card V - 6) / 3) (hnotrav : ∀ (k : ℕ) (hk : k
    < L'.length), L'[k] ≠ (⟨we₁, hwe1⟩, ⟨wd₁, hwd1⟩) ∧ L'[k] ≠ (⟨wd₁, hwd1⟩, ⟨we₁, hwe1⟩) ∧ L'[k]
    ≠ (⟨we₂, hwe2⟩, ⟨wd₂, hwd2⟩) ∧ L'[k] ≠ (⟨wd₂, hwd2⟩, ⟨we₂, hwe2⟩)) (hwe1_B' : ⟨we₁, hwe1⟩ ∈
    B') (hwd1_B' : ⟨wd₁, hwd1⟩ ∈ B') : G.zeroForcingNumber ≤ Fintype.card V / 3 := by
  classical
  have hx21 : E.extNbr x₂ = x₁ := by rw [← hx12, E.extNbr_invol]
  have he1y : E.extNbr we₁ = y₁ := by rw [← hy1e, E.extNbr_invol]
  have hd1z : E.extNbr wd₁ = z₁ := by rw [← hz1d, E.extNbr_invol]
  have he2y : E.extNbr we₂ = y₂ := by rw [← hy2e, E.extNbr_invol]
  have hd2z : E.extNbr wd₂ = z₂ := by rw [← hz2d, E.extNbr_invol]
  let we1' : {x : V // x ∉ R} := ⟨we₁, hwe1⟩; let wd1' : {x : V // x ∉ R} := ⟨wd₁, hwd1⟩
  let we2' : {x : V // x ∉ R} := ⟨we₂, hwe2⟩; let wd2' : {x : V // x ∉ R} := ⟨wd₂, hwd2⟩
  have hwe1_ne_d1 : we1' ≠ wd1' :=
    fun h ↦ hyz1 (by rw [← he1y, ← hd1z]; exact congrArg E.extNbr (congrArg Subtype.val h))
  have hR_tris : R = E.triOf x₁ ∪ E.triOf x₂ := hR_eq ▸ union_two_tris_eq E hTx₁ hTx₂
  have hadjG_step : ∀ (k : ℕ) (hk : k < L'.length), G.Adj L'[k].1.1 L'[k].2.1 := fun k hk ↦
    (hG'_adj _ _).mp (hL' ⟨k, hk⟩).2.2.1 |>.2.elim id (by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact absurd (Prod.ext (Subtype.ext h1) (Subtype.ext h2)) (hnotrav k hk).1
      · exact absurd (Prod.ext (Subtype.ext h1) (Subtype.ext h2)) (hnotrav k hk).2.1
      · exact absurd (Prod.ext (Subtype.ext h1) (Subtype.ext h2)) (hnotrav k hk).2.2.1
      · exact absurd (Prod.ext (Subtype.ext h1) (Subtype.ext h2)) (hnotrav k hk).2.2.2)
  let B : Set V := Subtype.val '' (B' \ {we1', wd1'}) ∪ (({x₁, y₁, z₁, y₂} : Finset V) : Set V)
  have hB_le : B.ncard ≤ B'.ncard + 2 :=
    ncard_drop2_union_quad_le hwe1_ne_d1 hwe1_B' hwd1_B' x₁ y₁ z₁ y₂
  let C := G.zeroForcingClosure B
  have hx1_C : x₁ ∈ C := zfc_mem_union_inr (by simp)
  have hy1_C : y₁ ∈ C := zfc_mem_union_inr (by simp)
  have hz1_C : z₁ ∈ C := zfc_mem_union_inr (by simp)
  have hy2_C : y₂ ∈ C := zfc_mem_union_inr (by simp)
  have hwe1_C : we₁ ∈ C := force_ext_mid_of_tri E hTx₁ (by rw [hTx₁]; simp) hy1e hx1_C hy1_C hz1_C
  have hwd1_C : wd₁ ∈ C := force_ext_last_of_tri E hTx₁ (by rw [hTx₁]; simp) hz1d hx1_C hy1_C hz1_C
  have hx2_C : x₂ ∈ C := force_ext_of_tri E hTx₁ hx12 hx1_C hy1_C hz1_C
  have hB'_C : ∀ u' ∈ B', u'.1 ∈ C := fun u' hu' ↦
    if h1 : u' = we1' then h1 ▸ hwe1_C else if h2 : u' = wd1' then h2 ▸ hwd1_C
    else G.subset_zeroForcingClosure B (Or.inl ⟨u', ⟨hu', fun h ↦ h.elim h1 h2⟩, rfl⟩)
  have hstep_no_wd2 : ∀ (k : ℕ) (hk : k < L'.length),
      (∀ x' ∈ forcingPrefix B' L' k, x'.1 ∈ C) → L'[k].1 ≠ wd2' → L'[k].2.1 ∈ C := by
    intro k hk hprev hne_wd2
    refine step_image_mem_of_notMem_R E hR_tris (fun u v huv ↦ (hG'_adj u v).mpr
      ⟨fun h ↦ G.ne_of_adj huv (congrArg Subtype.val h), Or.inl huv⟩)
      hL' k hk hprev (hadjG_step k hk) fun r hr hu_eq ↦ ?_
    rw [hR_eq] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim (L'[k].1.2 (by rw [hu_eq, hx12, hR_eq]; simp))
    · exact hy1_C
    · exact hz1_C
    · exact False.elim (L'[k].1.2 (by rw [hu_eq, hx21, hR_eq]; simp))
    · exact hy2_C
    · exact False.elim (hne_wd2 (Subtype.ext (hu_eq.trans hz2d)))
  have hwe2_C : we₂ ∈ C := by
    by_cases hact_wd2 : ∃ (k : ℕ) (hk : k < L'.length), L'[k].1 = wd2'
    · let m₂ := Nat.find hact_wd2
      obtain ⟨hm₂, hLm2⟩ := Nat.find_spec hact_wd2
      have hpref_m2 : ∀ k ≤ m₂, ∀ u' ∈ forcingPrefix B' L' k, u'.1 ∈ C :=
        prefix_image_mem_of_step Subtype.val C hB'_C hm₂.le fun k hk hkm hprev ↦
          hstep_no_wd2 k hk hprev fun h ↦
            have hnot := Nat.find_min hact_wd2 hkm; by push Not at hnot; exact hnot hk h
      have hadj_wd2_we2 : G'.Adj wd2' we2' := (hG'_adj wd2' we2').mpr ⟨fun h ↦ hyz2 (by
          rw [← hd2z, ← he2y]; exact congrArg E.extNbr (congrArg Subtype.val h.symm)),
        Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
      exact hpref_m2 m₂ le_rfl we2' (by_contra fun hnot ↦ (hnotrav m₂ hm₂).2.2.2
        (Prod.ext hLm2 ((hL' ⟨m₂, hm₂⟩).2.2.2 we2' (hLm2 ▸ hadj_wd2_we2) hnot).symm))
    · push Not at hact_wd2
      exact (prefix_image_mem_of_step Subtype.val C hB'_C le_rfl
        fun k hk _ hprev ↦ hstep_no_wd2 k hk hprev (hact_wd2 k hk)) L'.length le_rfl we2'
        (by rw [forcingPrefix_of_length_le B' L' le_rfl, huniv']; exact Set.mem_univ _)
  have hz2_C : z₂ ∈ C := force_mid_of_tri E hTx₂ (by rw [hTx₂]; simp) hyz2 hy2e hy2_C hx2_C hwe2_C
  have hwd2_C : wd₂ ∈ C := force_ext_last_of_tri E hTx₂ (by rw [hTx₂]; simp) hz2d hx2_C hy2_C hz2_C
  have hR_sub_C : ∀ r ∈ R, r ∈ C := fun r hr ↦ by
    rw [hR_eq] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have := hB'_card; have := hcard6
  exact (G.zeroForcingNumber_le_of_isZeroForcingSet (finish_L'_of_R_sub E hR_tris hG'_adj hL'
    huniv' hB'_C hR_sub_C hwe1_C hwd1_C hwe2_C hwd2_C)).trans (by omega)

private lemma configII_lift_of_no_wd {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (E : TriUnitEnv G) {R : Finset V} {a₁ y₁ z₁ we₁ a₂ y₂ z₂ we₂ : V} {G' : SimpleGraph {x : V //
    x ∉ R}} {B' : Set {x : V // x ∉ R}} {L' : List ({x : V // x ∉ R} × {x : V // x ∉ R})} (hwe1 :
    we₁ ∉ R) (hwe2 : we₂ ∉ R) (hR_eq : R = {a₁, y₁, z₁, a₂, y₂, z₂}) (hTa₁ : E.triOf a₁ = {a₁, y₁,
    z₁}) (hTa₂ : E.triOf a₂ = {a₂, y₂, z₂}) (hay1 : a₁ ≠ y₁) (ha12 : E.extNbr a₁ = a₂) (hy1e :
    E.extNbr y₁ = we₁) (hy2e : E.extNbr y₂ = we₂) (hL' : G'.IsForcingSeq B' L') (huniv' : B' ∪ {v
    | v ∈ L'.map Prod.snd} = Set.univ) (hcard6 : 6 ≤ Fintype.card V) (hB'_card : B'.ncard ≤
    (Fintype.card V - 6) / 3) (hadjG_step : ∀ (k : ℕ) (hk : k < L'.length), G.Adj L'[k].1.1
    L'[k].2.1) (hG_to_G' : ∀ u v : {x : V // x ∉ R}, G.Adj u.1 v.1 → G'.Adj u v) (hnact_e1 : ¬ ∃
    (k : ℕ) (hk : k < L'.length), L'[k].1 = ⟨we₁, hwe1⟩) (hnact_e2 : ¬ ∃ (k : ℕ) (hk : k <
    L'.length), L'[k].1 = ⟨we₂, hwe2⟩) : G.zeroForcingNumber ≤ Fintype.card V / 3 := by
  classical
  have ha21 : E.extNbr a₂ = a₁ := by rw [← ha12, E.extNbr_invol]
  have he1y : E.extNbr we₁ = y₁ := by rw [← hy1e, E.extNbr_invol]
  have he2y : E.extNbr we₂ = y₂ := by rw [← hy2e, E.extNbr_invol]
  have hR_tris : R = E.triOf a₁ ∪ E.triOf a₂ := hR_eq ▸ union_two_tris_eq E hTa₁ hTa₂
  let B : Set V := Subtype.val '' B' ∪ ({z₁, z₂} : Finset V)
  have hB_le : B.ncard ≤ B'.ncard + 2 :=
    (ncard_image_val_union_le B' _).trans (Nat.add_le_add_left Finset.card_le_two _)
  let C := G.zeroForcingClosure B
  have hz1_C : z₁ ∈ C := zfc_mem_union_inr (by simp)
  have hz2_C : z₂ ∈ C := zfc_mem_union_inr (by simp)
  have hall_V' : ∀ k ≤ L'.length, ∀ u' ∈ forcingPrefix B' L' k, u'.1 ∈ C := by
    refine prefix_image_mem_of_step Subtype.val C
      (fun u' hu' ↦ G.subset_zeroForcingClosure B (Or.inl ⟨u', hu', rfl⟩)) le_rfl
      fun k hk _ hprev ↦ ?_
    refine step_image_mem_of_notMem_R E hR_tris hG_to_G' hL' k hk hprev (hadjG_step k hk)
      fun r hr hu_eq ↦ ?_
    rw [hR_eq] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim (L'[k].1.2 (by rw [hu_eq, ha12, hR_eq]; simp))
    · exact False.elim (hnact_e1 ⟨k, hk, Subtype.ext (hu_eq.trans hy1e)⟩)
    · exact hz1_C
    · exact False.elim (L'[k].1.2 (by rw [hu_eq, ha21, hR_eq]; simp))
    · exact False.elim (hnact_e2 ⟨k, hk, Subtype.ext (hu_eq.trans hy2e)⟩)
    · exact hz2_C
  have hV'_C : ∀ u' : {x : V // x ∉ R}, u'.1 ∈ C := fun u' ↦ hall_V' L'.length le_rfl u'
      (by rw [forcingPrefix_of_length_le B' L' le_rfl, huniv']; exact Set.mem_univ _)
  have hforce_y_of_we : ∀ {y we : V} (hwe : we ∉ R), E.extNbr we = y → y ∈ C := fun hwe hwey ↦
    mem_zeroForcingClosure_of_neighbors (hV'_C ⟨_, hwe⟩) (hwey ▸ E.extNbr_adj _) fun q haq hqy ↦
      (E.adj_iff _ q).mp haq |>.elim
        (fun ⟨hq_tri, _⟩ ↦ hV'_C ⟨q, notMem_two_tris_of_mem_tri E hR_tris hwe hq_tri⟩)
        (fun hq ↦ absurd (hq ▸ hwey) hqy)
  have hy1_C : y₁ ∈ C := hforce_y_of_we hwe1 he1y; have hy2_C : y₂ ∈ C := hforce_y_of_we hwe2 he2y
  have ha1_C : a₁ ∈ C :=
    force_first_of_tri E hTa₁ (by rw [hTa₁]; simp) hay1.symm hy1e hy1_C hz1_C (hV'_C ⟨we₁, hwe1⟩)
  have ha2_C : a₂ ∈ C := force_ext_of_tri E hTa₁ ha12 ha1_C hy1_C hz1_C
  have hB_zf : G.IsZeroForcingSet B := by
    rw [isZeroForcingSet_iff]; ext v; simp only [Set.mem_univ, iff_true]
    by_cases hvR : v ∈ R
    · rw [hR_eq] at hvR; simp only [Finset.mem_insert, Finset.mem_singleton] at hvR
      rcases hvR with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · exact hV'_C ⟨v, hvR⟩
  have := hB'_card; have := hcard6
  exact (G.zeroForcingNumber_le_of_isZeroForcingSet hB_zf).trans (by omega)

private lemma configII_lift_of_zfs {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (E
    : TriUnitEnv G) {R : Finset V} {a₁ b₁ c₁ a₂ b₂ c₂ e₁ d₁ e₂ d₂ : V} (hR : R = {a₁, b₁, c₁, a₂,
    b₂, c₂}) (hT₁ : E.triOf a₁ = {a₁, b₁, c₁}) (hT₂ : E.triOf a₂ = {a₂, b₂, c₂}) (hne12 : E.triOf
    a₁ ≠ E.triOf a₂) (hab1 : a₁ ≠ b₁) (hac1 : a₁ ≠ c₁) (hbc1 : b₁ ≠ c₁) (hab2 : a₂ ≠ b₂) (hac2 :
    a₂ ≠ c₂) (hbc2 : b₂ ≠ c₂) (ha12 : E.extNbr a₁ = a₂) (he1 : e₁ = E.extNbr b₁) (hd1 : d₁ =
    E.extNbr c₁) (he2 : e₂ = E.extNbr b₂) (hd2 : d₂ = E.extNbr c₂) (hnadj_1 : ¬ G.Adj (E.extNbr
    b₁) (E.extNbr c₁)) (hnadj_2 : ¬ G.Adj (E.extNbr b₂) (E.extNbr c₂)) (he1_notR : e₁ ∉ R)
    (hd1_notR : d₁ ∉ R) (he2_notR : e₂ ∉ R) (hd2_notR : d₂ ∉ R) {B' : Set {x : V // x ∉ R}} {L' :
    List ({x : V // x ∉ R} × {x : V // x ∉ R})} (hL' : (configIIReduced G R e₁ d₁ e₂
    d₂).IsForcingSeq B' L') (huniv' : B' ∪ {v | v ∈ L'.map Prod.snd} = Set.univ) (hcard6 : 6 ≤
    Fintype.card V) (hB'_card : B'.ncard ≤ (Fintype.card V - 6) / 3) : G.zeroForcingNumber ≤
    Fintype.card V / 3 := by
  classical
  have hG'_iff : ∀ u v : {x : V // x ∉ R},
      (configIIReduced G R e₁ d₁ e₂ d₂).Adj u v ↔ twoPairAdj G R e₁ d₁ e₂ d₂ u v :=
        fun _ _ ↦ Iff.rfl
  have ha21 : E.extNbr a₂ = a₁ := by rw [← ha12, E.extNbr_invol]
  have hdisj : Disjoint (E.triOf a₁) (E.triOf a₂) := E.disjoint_of_ne hne12
  have he1_inv : E.extNbr e₁ = b₁ := by rw [he1, E.extNbr_invol]
  have hd1_inv : E.extNbr d₁ = c₁ := by rw [hd1, E.extNbr_invol]
  have he2_inv : E.extNbr e₂ = b₂ := by rw [he2, E.extNbr_invol]
  have hd2_inv : E.extNbr d₂ = c₂ := by rw [hd2, E.extNbr_invol]
  have hT₁_swap : E.triOf a₁ = {a₁, c₁, b₁} := hT₁.trans tri_swap23
  have hT₂_swap : E.triOf a₂ = {a₂, c₂, b₂} := hT₂.trans tri_swap23
  let e₁' : {x : V // x ∉ R} := ⟨e₁, he1_notR⟩; let d₁' : {x : V // x ∉ R} := ⟨d₁, hd1_notR⟩
  let e₂' : {x : V // x ∉ R} := ⟨e₂, he2_notR⟩; let d₂' : {x : V // x ∉ R} := ⟨d₂, hd2_notR⟩
  let isTrav (p : {x : V // x ∉ R} × {x : V // x ∉ R}) : Prop :=
    p = (e₁', d₁') ∨ p = (d₁', e₁') ∨ p = (e₂', d₂') ∨ p = (d₂', e₂')
  by_cases hex_trav : ∃ (k : ℕ) (hk : k < L'.length), isTrav (L'[k]'hk)
  · let m := Nat.find hex_trav
    obtain ⟨hm, hLm_trav⟩ := Nat.find_spec hex_trav
    have hno_prev : ∀ (k : ℕ) (hk : k < m), let p := L'[k]'(hk.trans hm)
        p ≠ (e₁', d₁') ∧ p ≠ (d₁', e₁') ∧ p ≠ (e₂', d₂') ∧ p ≠ (d₂', e₂') := fun k hk ↦ by
      have hnot := Nat.find_min hex_trav hk; push Not at hnot
      simpa only [isTrav, not_or] using hnot (hk.trans hm)
    rcases hLm_trav with h | h | h | h
    · exact configII_lift_of_trav E he1_notR hd1_notR he2_notR hd2_notR hR hT₁ hT₂
        hab1 hbc1 hab2 hac2 hbc2 ha12 he1.symm hd1.symm he2.symm hd2.symm (he1 ▸ hd1 ▸ hnadj_1)
        hG'_iff hL' huniv' hcard6 hB'_card m hm h hno_prev
    · exact configII_lift_of_trav E hd1_notR he1_notR he2_notR hd2_notR
        (hR.trans hex6_swap23_1) hT₁_swap hT₂
        hac1 hbc1.symm hab2 hac2 hbc2 ha12 hd1.symm he1.symm he2.symm hd2.symm
        (fun h' ↦ (he1 ▸ hd1 ▸ hnadj_1) h'.symm) (fun _ _ ↦ twoPairAdj_swapBC) hL' huniv' hcard6
        hB'_card m hm h fun k hk ↦ ⟨(hno_prev k hk).2.1, (hno_prev k hk).1,
          (hno_prev k hk).2.2.1, (hno_prev k hk).2.2.2⟩
    · exact configII_lift_of_trav E he2_notR hd2_notR he1_notR hd1_notR
        (hR.trans hex6_swap12) (hTx₁ := hT₂) (hTx₂ := hT₁)
        hab2 hbc2 hab1 hac1 hbc1 ha21 he2.symm hd2.symm he1.symm hd1.symm (he2 ▸ hd2 ▸ hnadj_2)
        (fun _ _ ↦ twoPairAdj_swap12) hL' huniv' hcard6 hB'_card m hm h
        fun k hk ↦ ⟨(hno_prev k hk).2.2.1, (hno_prev k hk).2.2.2,
          (hno_prev k hk).1, (hno_prev k hk).2.1⟩
    · exact configII_lift_of_trav E hd2_notR he2_notR hd1_notR he1_notR
        (((hR.trans hex6_swap12).trans hex6_swap23_1).trans hex6_swap23_2)
        (hTx₁ := hT₂_swap) (hTx₂ := hT₁_swap)
        hac2 hbc2.symm hac1 hab1 hbc1.symm ha21 hd2.symm he2.symm hd1.symm he1.symm
        (fun h' ↦ (he2 ▸ hd2 ▸ hnadj_2) h'.symm) (fun _ _ ↦ twoPairAdj_swapBoth) hL' huniv' hcard6
        hB'_card m hm h fun k hk ↦ ⟨(hno_prev k hk).2.2.2, (hno_prev k hk).2.2.1,
          (hno_prev k hk).2.1, (hno_prev k hk).1⟩
  · push Not at hex_trav; simp only [isTrav, not_or] at hex_trav
    have hR_tris : R = E.triOf a₁ ∪ E.triOf a₂ := hR ▸ union_two_tris_eq E hT₁ hT₂
    have hR_tri : ∀ u r, r ∈ R → r ∈ E.triOf u → u ∈ R :=
      fun u r hr hru ↦ mem_two_tris_of_mem_tri E hR_tris hr hru
    have hne_ext : ∀ {u v ru rv : V}, E.extNbr u = ru → E.extNbr v = rv → ru ≠ rv → u ≠ v :=
      fun hu hv hne h ↦ hne (by rw [← hu, ← hv, h])
    have hne_ext12 : ∀ {x y : V}, x ∈ E.triOf a₁ → y ∈ E.triOf a₂ → E.extNbr x ≠ E.extNbr y :=
      fun {x y} hx hy h ↦ Finset.disjoint_left.mp hdisj hx
        (by rw [← E.extNbr_invol x, h, E.extNbr_invol]; exact hy)
    have he1_d1 : e₁ ≠ d₁ := hne_ext he1_inv hd1_inv hbc1
    have he1_e2 : e₁ ≠ e₂ := he1 ▸ he2 ▸ hne_ext12 (by rw [hT₁]; simp) (by rw [hT₂]; simp)
    have he1_d2 : e₁ ≠ d₂ := he1 ▸ hd2 ▸ hne_ext12 (by rw [hT₁]; simp) (by rw [hT₂]; simp)
    have hd1_e2 : d₁ ≠ e₂ := hd1 ▸ he2 ▸ hne_ext12 (by rw [hT₁]; simp) (by rw [hT₂]; simp)
    have hd1_d2 : d₁ ≠ d₂ := hd1 ▸ hd2 ▸ hne_ext12 (by rw [hT₁]; simp) (by rw [hT₂]; simp)
    have he2_d2 : e₂ ≠ d₂ := hne_ext he2_inv hd2_inv hbc2
    let act (w' : {x : V // x ∉ R}) : Prop := ∃ (k : ℕ) (hk : k < L'.length), L'[k].1 = w'
    have hact_ed : ∀ {u' v' : {x : V // x ∉ R}} {ru : V}, ru ∈ R → E.extNbr u'.1 = ru →
        ((u' = e₁' ∧ v' = d₁') ∨ (u' = d₁' ∧ v' = e₁') ∨
          (u' = e₂' ∧ v' = d₂') ∨ (u' = d₂' ∧ v' = e₂')) → act u' → u' ∈ B' := by
      intro u' v' ru hru hext_u huv ⟨k, hk, hLk⟩
      refine mem_base_of_act_without_ext E hL' (d₁' := v') hru hext_u hR_tri (fun w' hw' ↦ ?_)
        (fun a b hab ↦ ⟨fun h ↦ G.ne_of_adj hab (congrArg Subtype.val h), Or.inl hab⟩)
        hk hLk fun j hj ↦ by
          have hjt := hex_trav j (hj.trans_lt hk)
          rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hjt.1, hjt.2.1⟩
          · exact ⟨hjt.2.1, hjt.1⟩
          · exact ⟨hjt.2.2.1, hjt.2.2.2⟩
          · exact ⟨hjt.2.2.2, hjt.2.2.1⟩
      rcases hw'.2 with hG | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr hG
      all_goals
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | exact Or.inl (Subtype.ext h2) | exact absurd h1 he1_d1 |
          exact absurd h1 he1_d1.symm | exact absurd h1 he1_e2 | exact absurd h1 he1_e2.symm |
          exact absurd h1 he1_d2 | exact absurd h1 he1_d2.symm | exact absurd h1 hd1_e2 |
          exact absurd h1 hd1_e2.symm | exact absurd h1 hd1_d2 | exact absurd h1 hd1_d2.symm |
          exact absurd h1 he2_d2 | exact absurd h1 he2_d2.symm
    by_cases h1 : act e₁' ∧ act d₁'
    · exact configII_lift_of_no_trav_pair E he1_notR hd1_notR he2_notR hd2_notR hR hT₁ hT₂
        hbc1 hbc2 ha12 he1.symm hd1.symm he2.symm hd2.symm hG'_iff hL' huniv' hcard6 hB'_card
        hex_trav (hact_ed (by rw [hR]; simp) he1_inv (Or.inl ⟨rfl, rfl⟩) h1.1)
        (hact_ed (by rw [hR]; simp) hd1_inv (Or.inr (Or.inl ⟨rfl, rfl⟩)) h1.2)
    · by_cases h2 : act e₂' ∧ act d₂'
      · exact configII_lift_of_no_trav_pair E he2_notR hd2_notR he1_notR hd1_notR
          (hR.trans hex6_swap12) (hTx₁ := hT₂) (hTx₂ := hT₁)
          hbc2 hbc1 ha21 he2.symm hd2.symm he1.symm hd1.symm
          (fun _ _ ↦ twoPairAdj_swap12) hL' huniv' hcard6 hB'_card
          (fun k hk ↦ ⟨(hex_trav k hk).2.2.1, (hex_trav k hk).2.2.2,
            (hex_trav k hk).1, (hex_trav k hk).2.1⟩)
          (hact_ed (by rw [hR]; simp) he2_inv (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) h2.1)
          (hact_ed (by rw [hR]; simp) hd2_inv (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) h2.2)
      · have hadjG_step : ∀ (k : ℕ) (hk : k < L'.length), G.Adj L'[k].1.1 L'[k].2.1 := fun k hk ↦
          (hL' ⟨k, hk⟩).2.2.1.2.elim id (by
            rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩)
            · exact absurd (Prod.ext (Subtype.ext h1') (Subtype.ext h2')) (hex_trav k hk).1
            · exact absurd (Prod.ext (Subtype.ext h1') (Subtype.ext h2')) (hex_trav k hk).2.1
            · exact absurd (Prod.ext (Subtype.ext h1') (Subtype.ext h2')) (hex_trav k hk).2.2.1
            · exact absurd (Prod.ext (Subtype.ext h1') (Subtype.ext h2')) (hex_trav k hk).2.2.2)
        have hG_to_G' : ∀ u v : {x : V // x ∉ R}, G.Adj u.1 v.1 →
            (configIIReduced G R e₁ d₁ e₂ d₂).Adj u v :=
          fun u v huv ↦ ⟨fun h ↦ G.ne_of_adj huv (congrArg Subtype.val h), Or.inl huv⟩
        by_cases hd1_act : act d₁'
        · have he1_nact : ¬ act e₁' := fun he1_act ↦ h1 ⟨he1_act, hd1_act⟩
          by_cases hd2_act : act d₂'
          · exact configII_lift_of_no_wd E he1_notR he2_notR hR hT₁ hT₂ hab1 ha12 he1.symm he2.symm
              hL' huniv' hcard6 hB'_card hadjG_step hG_to_G'
              he1_nact (fun he2_act ↦ h2 ⟨he2_act, hd2_act⟩)
          · exact configII_lift_of_no_wd E he1_notR hd2_notR (hR.trans hex6_swap23_2) hT₁ hT₂_swap
              hab1 ha12 he1.symm hd2.symm hL' huniv' hcard6 hB'_card hadjG_step hG_to_G'
              he1_nact hd2_act
        · by_cases hd2_act : act d₂'
          · exact configII_lift_of_no_wd E hd1_notR he2_notR (hR.trans hex6_swap23_1) hT₁_swap hT₂
              hac1 ha12 hd1.symm he2.symm hL' huniv' hcard6 hB'_card hadjG_step hG_to_G'
              hd1_act (fun he2_act ↦ h2 ⟨he2_act, hd2_act⟩)
          · exact configII_lift_of_no_wd E hd1_notR hd2_notR
              ((hR.trans hex6_swap23_1).trans hex6_swap23_2) hT₁_swap hT₂_swap
              hac1 ha12 hd1.symm hd2.symm hL' huniv' hcard6 hB'_card hadjG_step hG_to_G'
              hd1_act hd2_act

/-- Inductive bound $Z(G) \le \lfloor n / 3 \rfloor$ when $G$ contains Configuration II. -/
theorem zeroForcingNumber_le_of_configII.{u} {V : Type u} [Fintype V] [DecidableEq V] {G :
    SimpleGraph V} (hconn : G.Connected) (hcard : 18 ≤ Fintype.card V) (E : TriUnitEnv G) (hcfg :
    HasConfigII E) (ih : ∀ {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj], H.Connected → H.IsClawFree → IsDiamondFree H → H.IsRegularOfDegree 3 →
    12 ≤ Fintype.card W → Fintype.card W < Fintype.card V → H.zeroForcingNumber ≤ Fintype.card W /
    3) : G.zeroForcingNumber ≤ Fintype.card V / 3 := by
  classical
  obtain ⟨a₁, b₁, c₁, a₂, b₂, c₂, hT₁, hT₂, hne12, hab1, hac1, hbc1, hab2, hac2, hbc2, ha12,
    he1_not2, hd1_not2, he2_not1, hd2_not1, hnadj_1, hnadj_2⟩ := hcfg
  obtain ⟨R, hR⟩ : ∃ R : Finset V, R = {a₁, b₁, c₁, a₂, b₂, c₂} := ⟨_, rfl⟩
  obtain ⟨e₁, he1⟩ : ∃ x : V, x = E.extNbr b₁ := ⟨_, rfl⟩
  obtain ⟨d₁, hd1⟩ : ∃ x : V, x = E.extNbr c₁ := ⟨_, rfl⟩
  obtain ⟨e₂, he2⟩ : ∃ x : V, x = E.extNbr b₂ := ⟨_, rfl⟩
  obtain ⟨d₂, hd2⟩ : ∃ x : V, x = E.extNbr c₂ := ⟨_, rfl⟩
  obtain ⟨G', hG'⟩ : ∃ G' : SimpleGraph {x : V // x ∉ R},
      G' = configIIReduced G R e₁ d₁ e₂ d₂ := ⟨_, rfl⟩
  have hR_card : R.card = 6 :=
    hR ▸ card_six_of_two_tris (hT₁ ▸ hT₂ ▸ E.disjoint_of_ne hne12) hab1 hac1 hbc1 hab2 hac2 hbc2
  have hV'_card : Fintype.card {x : V // x ∉ R} = Fintype.card V - 6 := card_sub_six_eq hR_card
  have ha21 : E.extNbr a₂ = a₁ := by rw [← ha12, E.extNbr_invol]
  have he1_inv : E.extNbr e₁ = b₁ := by rw [he1, E.extNbr_invol]
  have hd1_inv : E.extNbr d₁ = c₁ := by rw [hd1, E.extNbr_invol]
  have he2_inv : E.extNbr e₂ = b₂ := by rw [he2, E.extNbr_invol]
  have hd2_inv : E.extNbr d₂ = c₂ := by rw [hd2, E.extNbr_invol]
  have he1_notR : e₁ ∉ R := he1 ▸ extNbr_notMem_two_tris E hR hT₁ hT₂ (by rw [hT₁]; simp) he1_not2
  have hd1_notR : d₁ ∉ R := hd1 ▸ extNbr_notMem_two_tris E hR hT₁ hT₂ (by rw [hT₁]; simp) hd1_not2
  have he2_notR : e₂ ∉ R :=
    he2 ▸ extNbr_notMem_two_tris E (hR.trans hex6_swap12) hT₂ hT₁ (by rw [hT₂]; simp) he2_not1
  have hd2_notR : d₂ ∉ R :=
    hd2 ▸ extNbr_notMem_two_tris E (hR.trans hex6_swap12) hT₂ hT₁ (by rw [hT₂]; simp) hd2_not1
  let e₁' : {x : V // x ∉ R} := ⟨e₁, he1_notR⟩; let d₁' : {x : V // x ∉ R} := ⟨d₁, hd1_notR⟩
  let e₂' : {x : V // x ∉ R} := ⟨e₂, he2_notR⟩; let d₂' : {x : V // x ∉ R} := ⟨d₂, hd2_notR⟩
  have hG'_iff : ∀ u v : {x : V // x ∉ R}, G'.Adj u v ↔ twoPairAdj G R e₁ d₁ e₂ d₂ u v :=
    fun _ _ ↦ by rw [hG']; exact Iff.rfl
  have hG'_12 : ∀ u v : {x : V // x ∉ R}, G'.Adj u v ↔ twoPairAdj G R e₂ d₂ e₁ d₁ u v :=
    fun u v ↦ (hG'_iff u v).trans twoPairAdj_swap12
  have hadj_ed1' : G'.Adj e₁' d₁' := (hG'_iff e₁' d₁').mpr
    ⟨fun h ↦ hbc1 (by rw [← he1_inv, ← hd1_inv]; exact congrArg E.extNbr (congrArg Subtype.val h)),
     Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have hadj_ed2' : G'.Adj e₂' d₂' := (hG'_iff e₂' d₂').mpr
    ⟨fun h ↦ hbc2 (by rw [← he2_inv, ← hd2_inv]; exact congrArg E.extNbr (congrArg Subtype.val h)),
     Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  have hreach_12 : ∀ u : {x : V // x ∉ R}, G'.Reachable d₁' u ∨ G'.Reachable d₂' u := by
    intro u; obtain ⟨p⟩ := hconn u.1 d₁
    rcases reachable_or_hit_of_walk R G' (fun {x y} hxy ↦ (hG'_iff _ _).mpr
        ⟨fun h ↦ G.ne_of_adj hxy (congrArg Subtype.val h), Or.inl hxy⟩)
      p u.2 with ⟨_, hreach⟩ | ⟨w, r, hr, hreach, hwr⟩
    · exact Or.inl hreach.symm
    · have hr_not_tri : r ∉ E.triOf w.1 := fun hm ↦
        notMem_two_tris_of_mem_tri E (a₁ := a₁) (a₂ := a₂)
          (hR ▸ union_two_tris_eq E hT₁ hT₂) w.2 hm hr
      have hw_eq : w.1 = E.extNbr r := by rw [E.extNbr_uniq hwr hr_not_tri, E.extNbr_invol]
      rw [hR] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim (w.2 (by rw [hw_eq, ha12, hR]; simp))
      · exact Or.inl (hadj_ed1'.symm.reachable.trans
          ((Subtype.ext (hw_eq.trans he1.symm) : w = e₁') ▸ hreach).symm)
      · exact Or.inl ((Subtype.ext (hw_eq.trans hd1.symm) : w = d₁') ▸ hreach).symm
      · exact False.elim (w.2 (by rw [hw_eq, ha21, hR]; simp))
      · exact Or.inr (hadj_ed2'.symm.reachable.trans
          ((Subtype.ext (hw_eq.trans he2.symm) : w = e₂') ▸ hreach).symm)
      · exact Or.inr ((Subtype.ext (hw_eq.trans hd2.symm) : w = d₂') ▸ hreach).symm
  have hprops := configIIReduced_props E hT₁ hT₂ hne12 hbc1 hbc2 ha12
    he1_not2 hd1_not2 he2_not1 hd2_not1 hnadj_1 hnadj_2
  dsimp only at hprops; rw [← hR, ← he1, ← hd1, ← he2, ← hd2, ← hG'] at hprops
  by_cases h12 : G'.Reachable d₁' d₂'
  · have : Nonempty {x : V // x ∉ R} := ⟨d₁'⟩
    have hG'_conn : G'.Connected := ⟨fun u v ↦
      ((hreach_12 u).elim id (h12.trans ·)).symm.trans ((hreach_12 v).elim id (h12.trans ·))⟩
    have hG'_zf : G'.zeroForcingNumber ≤ (Fintype.card V - 6) / 3 := hV'_card ▸
      ih G' hG'_conn hprops.1 hprops.2.1 hprops.2.2.1 (by omega) (by omega)
    obtain ⟨B', hB'_zf, hB'_card⟩ := G'.exists_isZeroForcingSet_ncard_eq
    obtain ⟨L', hL', _, _, huniv', _⟩ := G'.exists_isForcingSeq_of_isZeroForcingSet hB'_zf
    exact configII_lift_of_zfs E hR hT₁ hT₂ hne12 hab1 hac1 hbc1 hab2 hac2 hbc2 ha12 he1 hd1
      he2 hd2 hnadj_1 hnadj_2 he1_notR hd1_notR he2_notR hd2_notR
      (hG' ▸ hL') huniv' (by omega) (by omega)
  · let P : {x : V // x ∉ R} → Prop := fun u ↦ G'.Reachable d₁' u
    have hP_d1 : P d₁' := Reachable.refl d₁'; have hP_e1 : P e₁' := hadj_ed1'.symm.reachable
    have hnP_d2 : ¬ P d₂' := h12
    have hnP_e2 : ¬ P e₂' := fun h ↦ h12 (h.trans hadj_ed2'.reachable)
    have hclosed : ∀ u v : {x : V // x ∉ R}, G'.Adj u v → (P u ↔ P v) := fun u v huv ↦
      ⟨fun h ↦ h.trans huv.reachable, fun h ↦ h.trans huv.symm.reachable⟩
    have hnP_iff : ∀ u : {x : V // x ∉ R}, ¬ P u ↔ G'.Reachable d₂' u := fun u ↦
      ⟨fun h ↦ (hreach_12 u).resolve_left h, fun h hP ↦ h12 (hP.trans h.symm)⟩
    let G₁ := G'.induce {u | P u}; let G₂ := G'.induce {u | ¬ P u}
    have hG1_props := induce_reach_props hprops hP_d1 hclosed fun _ h ↦ h
    have hG2_props := induce_reach_props hprops hnP_d2
      (fun u v huv ↦ not_iff_not.mpr (hclosed u v huv)) fun u hu ↦ (hnP_iff u).mp hu
    have hsum_iso : (G₁ ⊕g G₂) ≃g G' :=
      { toEquiv := Equiv.sumCompl P
        map_rel_iff' := by
          rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩)
          · rfl
          · exact ⟨fun hab ↦ False.elim (hb ((hclosed a b hab).mp ha)), fun h ↦ by cases h⟩
          · exact ⟨fun hab ↦ False.elim (ha ((hclosed a b hab).mpr hb)), fun h ↦ by cases h⟩
          · rfl }
    have hcard_sum : Fintype.card {u | P u} + Fintype.card {u | ¬ P u} = Fintype.card V - 6 := by
      rw [← Fintype.card_sum, Fintype.card_congr hsum_iso.toEquiv, hV'_card]
    have hzf_sum : G'.zeroForcingNumber = G₁.zeroForcingNumber + G₂.zeroForcingNumber := by
      rw [← hsum_iso.zeroForcingNumber_eq, zeroForcingNumber_sum_eq_add]
    by_cases hφ1 : Nonempty (prismC3K2 ≃g G₁)
    · by_cases hφ2 : Nonempty (prismC3K2 ≃g G₂)
      · obtain ⟨φ₁⟩ := hφ1; obtain ⟨φ₂⟩ := hφ2
        have hcard1 := card_eq_six_of_prism_iso φ₁
        have hcard2 := card_eq_six_of_prism_iso φ₂
        have hcard18 : Fintype.card V = 18 := by omega
        obtain ⟨S₁, hS₁_card, hS₁_force⟩ := prism_comp_forces_R E
          he1_notR hd1_notR he2_notR hd2_notR hR hT₁ hT₂ hab1 hbc1 ha12
          he1.symm hd1.symm he2.symm hd2.symm (he1 ▸ hd1 ▸ hnadj_1) hG'_iff hclosed hP_e1 hP_d1
          hnP_e2 hnP_d2 φ₁
        obtain ⟨S₂, hS₂_card, hS₂_force⟩ := prism_comp_forces_R (G' := G') E
          he2_notR hd2_notR he1_notR hd1_notR (hR.trans hex6_swap12) hT₂ hT₁
          hab2 hbc2 ha21 he2.symm hd2.symm he1.symm hd1.symm (he2 ▸ hd2 ▸ hnadj_2)
          hG'_12 (fun u v huv ↦ not_iff_not.mpr (hclosed u v huv))
          hnP_e2 hnP_d2 (not_not.mpr hP_e1) (not_not.mpr hP_d1) φ₂
        let B : Set V := ((S₁.image (fun u ↦ u.1.1) : Finset V) : Set V) ∪
          ((S₂.image (fun u ↦ u.1.1) : Finset V) : Set V) ∪ (({b₁, b₂} : Finset V) : Set V)
        have hB_le : B.ncard ≤ Fintype.card V / 3 := by
          have h1 : B.ncard ≤ S₁.card + ((S₂.image (fun u ↦ u.1.1) : Finset V) : Set V).ncard + 2 :=
            ncard_image_union_pair_le _ S₁ _ b₁ b₂
          rw [Set.ncard_coe_finset] at h1
          have h2 : (S₂.image (fun u ↦ u.1.1)).card ≤ S₂.card := Finset.card_image_le
          omega
        obtain ⟨hall_G1, hc1_C, ha1_C, ha2_C⟩ := hS₁_force B
          (fun u hu ↦ Or.inl (Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hu))))
          (Or.inr (by simp))
        obtain ⟨hall_G2, hc2_C, _, _⟩ := hS₂_force B
          (fun u hu ↦ Or.inl (Or.inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hu))))
          (Or.inr (by simp))
        have hb1_C : b₁ ∈ G.zeroForcingClosure B := zfc_mem_union_inr (by simp)
        have hb2_C : b₂ ∈ G.zeroForcingClosure B := zfc_mem_union_inr (by simp)
        have hB_zf : G.IsZeroForcingSet B := by
          rw [isZeroForcingSet_iff]; ext v; simp only [Set.mem_univ, iff_true]
          by_cases hvR : v ∈ R
          · rw [hR] at hvR; simp only [Finset.mem_insert, Finset.mem_singleton] at hvR
            rcases hvR with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
          · exact if hvP : P ⟨v, hvR⟩ then hall_G1 ⟨⟨v, hvR⟩, hvP⟩ else hall_G2 ⟨⟨v, hvR⟩, hvP⟩
        exact (G.zeroForcingNumber_le_of_isZeroForcingSet hB_zf).trans hB_le
      · obtain ⟨φ₁⟩ := hφ1
        exact prism_one_big_lift E he1_notR hd1_notR he2_notR hd2_notR hR hT₁ hT₂
          hab1 hbc1 hac2 ha12 he1.symm hd1.symm he2.symm hd2.symm (he1 ▸ hd1 ▸ hnadj_1) hG'_iff
          hclosed hP_e1 hP_d1 hnP_e2 hnP_d2 hG2_props hcard_sum hcard φ₁ hφ2 ih
    · by_cases hφ2 : Nonempty (prismC3K2 ≃g G₂)
      · obtain ⟨φ₂⟩ := hφ2
        have : Nonempty {u | ¬ ¬ P u} := ⟨⟨d₁', not_not.mpr hP_d1⟩⟩
        have hnot_equiv : (G'.induce {u | ¬ ¬ P u}) ≃g G₁ :=
          { toEquiv := Equiv.subtypeEquivRight (fun _ ↦ not_not), map_rel_iff' := Iff.rfl }
        exact prism_one_big_lift (G' := G') (Q := fun u ↦ ¬ P u) E
          he2_notR hd2_notR he1_notR hd1_notR (hR.trans hex6_swap12) hT₂ hT₁
          hab2 hbc2 hac1 ha21 he2.symm hd2.symm he1.symm hd1.symm (he2 ▸ hd2 ▸ hnadj_2)
          hG'_12 (fun u v huv ↦ not_iff_not.mpr (hclosed u v huv))
          hnP_e2 hnP_d2 (not_not.mpr hP_e1) (not_not.mpr hP_d1)
          (comp_props_of_iso hnot_equiv hG1_props)
          (by rw [Fintype.card_congr hnot_equiv.toEquiv]; omega)
          hcard φ₂ (fun ⟨e⟩ ↦ hφ1 ⟨e.trans hnot_equiv⟩) ih
      · have := ih G₁ hG1_props.1 hG1_props.2.1 hG1_props.2.2.1 hG1_props.2.2.2.1
          (twelve_le_of_comp_props hG1_props hφ1) (by omega)
        have := ih G₂ hG2_props.1 hG2_props.2.1 hG2_props.2.2.1 hG2_props.2.2.2.1
          (twelve_le_of_comp_props hG2_props hφ2) (by omega)
        have hG'_zf : G'.zeroForcingNumber ≤ (Fintype.card V - 6) / 3 := by omega
        obtain ⟨B', hB'_zf, hB'_card⟩ := G'.exists_isZeroForcingSet_ncard_eq
        obtain ⟨L', hL', _, _, huniv', _⟩ := G'.exists_isForcingSeq_of_isZeroForcingSet hB'_zf
        exact configII_lift_of_zfs E hR hT₁ hT₂ hne12 hab1 hac1 hbc1 hab2 hac2 hbc2
          ha12 he1 hd1 he2 hd2 hnadj_1 hnadj_2 he1_notR hd1_notR he2_notR hd2_notR
          (hG' ▸ hL') huniv' (by omega) (by omega)

end ConfigIIInduction

end Papers.arxiv_2607_12890

end
