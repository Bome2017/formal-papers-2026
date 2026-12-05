/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Jankó, Attila Joó, "Well-order
   a flame", arXiv:2602.01184v1, https://arxiv.org/abs/2602.01184. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01184.Flames

/-!
# Balanced Finite Edge-Set Path Decomposition

Develops endpoint-edge uniqueness and finite-cardinality bijection helpers on systems of
pairwise edge-disjoint directed paths, together with signed vertex-incidence balance
(`edgeBal`) and the decomposition of finite Eulerian-balanced `(r, v)`-edge sets into pairwise
edge-disjoint simple `r`–`v` paths (`exists_paths_of_balanced_finset`).

## Main declarations

- **Endpoint-edge uniqueness and cardinality helpers**: `exists_src_eq_start`,
  `isPath_exists_unique_src_eq_start`, `isPath_exists_unique_tgt_eq_end`,
  `isPath_tgt_ne_start_of_mem_edgeSet`, `isPath_src_ne_end_of_mem_edgeSet`,
  `ncard_prop_edgeSet_sdiff_eq_one`.
- **Signed vertex balance and path decomposition**: `edgeBal`, `edgeBal_def`, `edgeBal_congr`,
  `edgeBal_swap`, `sum_edgeBal_eq_card_sub`, `sum_edgeBal_edgeFinset_of_isPath`,
  `exists_path_or_cycle_of_balanced`, `exists_paths_of_balanced_finset`.

## Source correspondence

`Well-order_a_flame.tex` (`arXiv:2602.01184v1`, Section 3,
lines 371–434):
- Symmetric-difference path decomposition in the proof of Lemma
  `\label{lem: Augmenting path lemma}` (lines 396–402): `edgeBal`,
  `exists_path_or_cycle_of_balanced`, `exists_paths_of_balanced_finset`.
- Endpoint-edge cardinality accounting for Lemma `\label{lem: Augmenting path lemma}` and
  Corollary `\label{cor: n more max}` (lines 375–382, 419–422):
  `isPath_exists_unique_src_eq_start`, `isPath_exists_unique_tgt_eq_end`,
  `ncard_prop_edgeSet_sdiff_eq_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_01184

open DirectedMultigraph TauCeti TauCeti.ArrowWalk

/-! ### 1. Endpoint-Edge Uniqueness and Finite Cardinality Helpers -/

section Helpers

variable {V E : Type*}

private lemma isPath_eq_nil_self_aux {G : DirectedMultigraph V E} {s : V}
    {p : ArrowWalk G.ArrowHom s s} (hp : p.IsPath) : p = nil s := by
  cases p with
  | nil => rfl
  | @cons u _ q _ =>
    exact (hp.target_notMem_vertices_of_cons
      (@Quiver.Path.start_mem_vertices V ⟨G.ArrowHom⟩ s u q)).elim

/-- Every directed walk between distinct vertices `s ≠ t` traverses at least one edge with source
`s`. -/
theorem exists_src_eq_start {G : DirectedMultigraph V E} {s t : V}
    (p : ArrowWalk G.ArrowHom s t) (hst : s ≠ t) :
    ∃ e ∈ edgeSet p, G.src e = s := by
  revert hst
  induction p with
  | nil => intro h; exact (h rfl).elim
  | @cons u c q a ih =>
    intro hsc
    by_cases hsu : s = u
    · subst hsu; exact ⟨a.1, by simp, a.2.1⟩
    · obtain ⟨e, he, hes⟩ := ih hsu; exact ⟨e, by simp [he], hes⟩

/-- Every simple directed path between distinct vertices `s ≠ t` traverses a unique edge with
source `s`. -/
theorem isPath_exists_unique_src_eq_start {G : DirectedMultigraph V E} {s t : V}
    {p : ArrowWalk G.ArrowHom s t} (hp : p.IsPath) (hst : s ≠ t) :
    ∃! e : E, e ∈ edgeSet p ∧ G.src e = s := by
  revert hp hst
  induction p with
  | nil => intro _ h; exact (h rfl).elim
  | @cons u c q a ih =>
    intro hp hsc
    by_cases hsu : s = u
    · subst hsu
      refine ⟨a.1, ⟨by simp, a.2.1⟩, fun e ⟨he, _⟩ ↦ ?_⟩
      rw [isPath_eq_nil_self_aux hp.of_cons] at he; simpa using he
    · obtain ⟨e₀, ⟨he₀, he₀s⟩, huniq⟩ := ih hp.of_cons hsu
      refine ⟨e₀, ⟨by simp [he₀], he₀s⟩, fun e ⟨he, hes⟩ ↦ ?_⟩
      rw [edgeSet_cons, Set.mem_insert_iff] at he
      exact he.elim (fun h ↦ (hsu (hes.symm.trans (h ▸ a.2.1))).elim) fun hq ↦ huniq e ⟨hq, hes⟩

/-- Every simple directed path between distinct vertices `s ≠ t` traverses a unique edge with
target `t`. -/
theorem isPath_exists_unique_tgt_eq_end {G : DirectedMultigraph V E} {s t : V}
    {p : ArrowWalk G.ArrowHom s t} (hp : p.IsPath) (hst : s ≠ t) :
    ∃! e : E, e ∈ edgeSet p ∧ G.tgt e = t :=
  ⟨lastEdge p hst, ⟨lastEdge_mem_edgeSet p hst, lastEdge_tgt p hst⟩, fun _ ⟨he, het⟩ ↦
    (isPath_mem_edgeSet_tgt_eq_iff_eq_lastEdge hst hp he).mp het⟩

/-- No edge traversed by a simple directed path `p` from `s` to `t` has target equal to `s`. -/
theorem isPath_tgt_ne_start_of_mem_edgeSet {G : DirectedMultigraph V E} {s t : V}
    {p : ArrowWalk G.ArrowHom s t} (hp : p.IsPath) {e : E} (he : e ∈ edgeSet p) :
    G.tgt e ≠ s := by
  intro hts
  rw [mem_edgeSet, walkEdges_def, List.mem_map] at he
  obtain ⟨a, ha, hae⟩ := he
  have hat : a.2.1 = s := a.2.2.2.2.symm.trans (hae.symm ▸ hts)
  have hnodup : (s :: p.arrows.map (fun b ↦ b.2.1)).Nodup := by
    rw [← vertices_eq_cons_map_target_arrows]
    exact (isPath_def p).mp hp
  exact (List.nodup_cons.mp hnodup).1 (List.mem_map.mpr ⟨a, ha, hat⟩)

/-- No edge traversed by a simple directed path `p` from `s` to `t` has source equal to `t`. -/
theorem isPath_src_ne_end_of_mem_edgeSet {G : DirectedMultigraph V E} {s t : V}
    {p : ArrowWalk G.ArrowHom s t} (hp : p.IsPath) {e : E} (he : e ∈ edgeSet p) :
    G.src e ≠ t := by
  rw [mem_edgeSet, ← mem_arrows_iff_mem_walkEdges (a := ⟨G.src e, G.tgt e, ⟨e, rfl, rfl⟩⟩)] at he
  exact hp.source_ne_target_of_mem_arrows he

private lemma finite_ncard_of_existsUnique_edge {G : DirectedMultigraph V E} {r v : V}
    {As Bs : Set (ArrowWalk G.ArrowHom r v)} (e₀ : E)
    (hBdisj : Bs.Pairwise (fun p₁ p₂ ↦ Disjoint (edgeSet p₁) (edgeSet p₂)))
    (hAB : As ⊆ Bs) (hAfin : As.Finite) (Φ : E → Prop)
    (huniq : ∀ p ∈ Bs, ∃! e : E, e ∈ edgeSet p ∧ Φ e) :
    let D : Set E := {e | Φ e ∧ e ∈ ⋃ p ∈ As, edgeSet p}
    D.Finite ∧ D.ncard = As.ncard := by
  classical
  intro D
  let φ : ArrowWalk G.ArrowHom r v → E :=
    fun p ↦ if hp : p ∈ Bs then (huniq p hp).choose else e₀
  have hbij : Set.BijOn φ As D := by
    refine ⟨fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ heq ↦ ?_, fun e he ↦ ?_⟩
    · have hspec := (huniq p (hAB hp)).choose_spec.1
      simp only [φ, dite_eq_left_of_eq_true (eq_true (hAB hp))]
      exact ⟨hspec.2, Set.mem_iUnion₂.mpr ⟨p, hp, hspec.1⟩⟩
    · simp only [φ, dite_eq_left_of_eq_true (eq_true (hAB hp₁)),
        dite_eq_left_of_eq_true (eq_true (hAB hp₂))] at heq
      by_contra hne
      exact Set.disjoint_left.mp (hBdisj (hAB hp₁) (hAB hp₂) hne)
        (huniq p₁ (hAB hp₁)).choose_spec.1.1 (heq ▸ (huniq p₂ (hAB hp₂)).choose_spec.1.1)
    · obtain ⟨hΦ, heU⟩ := he
      obtain ⟨p, hp, hep⟩ := Set.mem_iUnion₂.mp heU
      refine ⟨p, hp, ?_⟩
      simp only [φ, dite_eq_left_of_eq_true (eq_true (hAB hp))]
      exact ((huniq p (hAB hp)).choose_spec.2 e ⟨hep, hΦ⟩).symm
  exact ⟨hbij.image_eq ▸ hAfin.image φ, hbij.ncard_eq.symm⟩

/-- Given two pairwise edge-disjoint walk systems `Ps` and `Qs` with finite symmetric difference of
net size `(Qs \ Ps).ncard = (Ps \ Qs).ncard + 1`, if every walk in `Ps` and `Qs` contains a unique
`Φ`-edge and `Qs` covers all `Φ`-edges covered by `Ps`, then `Qs` covers exactly one additional
`Φ`-edge beyond `Ps`. -/
theorem ncard_prop_edgeSet_sdiff_eq_one {G : DirectedMultigraph V E} {r v : V}
    {Ps Qs : Set (ArrowWalk G.ArrowHom r v)}
    (hPdisj : Ps.Pairwise (fun p₁ p₂ ↦ Disjoint (edgeSet p₁) (edgeSet p₂)))
    (hQdisj : Qs.Pairwise (fun q₁ q₂ ↦ Disjoint (edgeSet q₁) (edgeSet q₂)))
    (hfinPQ : (Ps \ Qs).Finite) (hfinQP : (Qs \ Ps).Finite)
    (hcard : (Qs \ Ps).ncard = (Ps \ Qs).ncard + 1)
    (Φ : E → Prop)
    (huniqP : ∀ p ∈ Ps, ∃! e : E, e ∈ edgeSet p ∧ Φ e)
    (huniqQ : ∀ q ∈ Qs, ∃! e : E, e ∈ edgeSet q ∧ Φ e)
    (hcov : ∀ e, Φ e → e ∈ (⋃ p ∈ Ps, edgeSet p) → e ∈ (⋃ q ∈ Qs, edgeSet q)) :
    {e | Φ e ∧ e ∈ ⋃ p ∈ Ps, edgeSet p} ⊆ {e | Φ e ∧ e ∈ ⋃ q ∈ Qs, edgeSet q} ∧
      ({e | Φ e ∧ e ∈ ⋃ q ∈ Qs, edgeSet q} \
        {e | Φ e ∧ e ∈ ⋃ p ∈ Ps, edgeSet p}).Finite ∧
      ({e | Φ e ∧ e ∈ ⋃ q ∈ Qs, edgeSet q} \
        {e | Φ e ∧ e ∈ ⋃ p ∈ Ps, edgeSet p}).ncard = 1 := by
  classical
  let SP : Set E := {e | Φ e ∧ e ∈ ⋃ p ∈ Ps, edgeSet p}
  let SQ : Set E := {e | Φ e ∧ e ∈ ⋃ q ∈ Qs, edgeSet q}
  obtain ⟨q₀, hq₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (Qs \ Ps).ncard ≠ 0)
  let e₀ : E := (huniqQ q₀ hq₀.1).choose
  let DP : Set E := {e | Φ e ∧ e ∈ ⋃ p ∈ Ps \ Qs, edgeSet p}
  let DQ : Set E := {e | Φ e ∧ e ∈ ⋃ q ∈ Qs \ Ps, edgeSet q}
  have hDP_card := finite_ncard_of_existsUnique_edge e₀ hPdisj Set.sdiff_subset hfinPQ Φ huniqP
  have hDQ_card := finite_ncard_of_existsUnique_edge e₀ hQdisj Set.sdiff_subset hfinQP Φ huniqQ
  have hDP_sub_DQ : DP ⊆ DQ := by
    rintro e ⟨hΦ, heU⟩
    obtain ⟨p, hp, hep⟩ := Set.mem_iUnion₂.mp heU
    obtain ⟨q, hq, heq⟩ := Set.mem_iUnion₂.mp (hcov e hΦ (Set.mem_iUnion₂.mpr ⟨p, hp.1, hep⟩))
    refine ⟨hΦ, Set.mem_iUnion₂.mpr ⟨q, ⟨hq, fun hqP ↦ hp.2 ?_⟩, heq⟩⟩
    exact (by_contra fun hne ↦ Set.disjoint_left.mp (hPdisj hp.1 hqP hne) hep heq : p = q) ▸ hq
  have hsdiff_eq : DQ \ DP = SQ \ SP := by
    ext e
    refine ⟨fun ⟨⟨hΦ, heDQ⟩, heDP⟩ ↦ ?_, fun ⟨⟨hΦ, heSQ⟩, heSP⟩ ↦ ?_⟩
    · obtain ⟨q, hq, heq⟩ := Set.mem_iUnion₂.mp heDQ
      refine ⟨⟨hΦ, Set.mem_iUnion₂.mpr ⟨q, hq.1, heq⟩⟩, fun ⟨_, heP⟩ ↦ heDP ⟨hΦ, ?_⟩⟩
      obtain ⟨p, hp, hep⟩ := Set.mem_iUnion₂.mp heP
      refine Set.mem_iUnion₂.mpr ⟨p, ⟨hp, fun hpQ ↦ hq.2 ?_⟩, hep⟩
      exact (by_contra fun hne ↦ Set.disjoint_left.mp (hQdisj hq.1 hpQ hne) heq hep : q = p) ▸ hp
    · obtain ⟨q, hq, heq⟩ := Set.mem_iUnion₂.mp heSQ
      refine ⟨⟨hΦ, Set.mem_iUnion₂.mpr ⟨q, ⟨hq, fun hqP ↦ heSP ⟨hΦ, ?_⟩⟩, heq⟩⟩,
        fun ⟨_, heDP⟩ ↦ heSP ⟨hΦ, ?_⟩⟩
      · exact Set.mem_iUnion₂.mpr ⟨q, hqP, heq⟩
      · obtain ⟨p, hp, hep⟩ := Set.mem_iUnion₂.mp heDP
        exact Set.mem_iUnion₂.mpr ⟨p, hp.1, hep⟩
  have hsum := Set.ncard_sdiff_add_ncard_of_subset hDP_sub_DQ hDQ_card.1
  rw [hsdiff_eq, hDP_card.2, hDQ_card.2, hcard] at hsum
  change SP ⊆ SQ ∧ (SQ \ SP).Finite ∧ (SQ \ SP).ncard = 1
  exact ⟨fun e ⟨hΦ, heP⟩ ↦ ⟨hΦ, hcov e hΦ heP⟩, hsdiff_eq ▸ hDQ_card.1.sdiff, by omega⟩

end Helpers

/-! ### 2. Signed Vertex Balance and Finite Balanced Edge-Set Path Decomposition -/

section BalancedDecomposition

variable {V E : Type*}

/-- Signed incidence contribution of edge `e` at vertex `x`: `+1` if `e` leaves `x` and does not
enter `x`, `-1` if `e` enters `x` and does not leave `x`, and `0` otherwise. -/
noncomputable def edgeBal (G : DirectedMultigraph V E) (x : V) (e : E) : ℤ := by
  classical exact (if G.src e = x then 1 else 0) - (if G.tgt e = x then 1 else 0)

/-- Definitional expansion of `edgeBal`. -/
theorem edgeBal_def (G : DirectedMultigraph V E) (x : V) (e : E) :
    edgeBal G x e =
      (by classical exact (if G.src e = x then 1 else 0) - (if G.tgt e = x then 1 else 0)) :=
  rfl

/-- Two digraphs agreeing on the source and target of `e` assign the same `edgeBal` at `e`. -/
theorem edgeBal_congr {G₁ G₂ : DirectedMultigraph V E} (x : V) {e : E}
    (hs : G₁.src e = G₂.src e) (ht : G₁.tgt e = G₂.tgt e) :
    edgeBal G₁ x e = edgeBal G₂ x e := by
  classical simp only [edgeBal, hs, ht]

/-- Reversing the orientation of `e` negates its signed incidence `edgeBal` at every vertex. -/
theorem edgeBal_swap {G₁ G₂ : DirectedMultigraph V E} (x : V) {e : E}
    (hs : G₁.src e = G₂.tgt e) (ht : G₁.tgt e = G₂.src e) :
    edgeBal G₁ x e = -edgeBal G₂ x e := by
  classical simp only [edgeBal, hs, ht]; ring

/-- Summing `edgeBal G x` over a finite edge set `F` yields the out-degree minus the in-degree of
`x` within `F`. -/
theorem sum_edgeBal_eq_card_sub [DecidableEq V] (G : DirectedMultigraph V E)
    (F : Finset E) (x : V) :
    ∑ e ∈ F, edgeBal G x e =
      ((F.filter fun e ↦ G.src e = x).card : ℤ) - (F.filter fun e ↦ G.tgt e = x).card := by
  classical
  simp only [edgeBal, Finset.sum_sub_distrib, Finset.card_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  congr 1 <;> refine Finset.sum_congr rfl fun e _ ↦ ?_ <;> split_ifs <;> simp_all

/-- Summing `edgeBal G x` over `edgeFinset p` for a simple directed path `p` from `s` to `t`
telescopes to `(if s = x then 1 else 0) - (if t = x then 1 else 0)`. -/
theorem sum_edgeBal_edgeFinset_of_isPath [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) {s t : V} {p : ArrowWalk G.ArrowHom s t}
    (hp : p.IsPath) (x : V) :
    ∑ e ∈ edgeFinset p, edgeBal G x e =
      (if s = x then (1 : ℤ) else 0) - (if t = x then 1 else 0) := by
  classical
  have hwalk : ∀ {a b : V} (q : ArrowWalk G.ArrowHom a b),
      ((G.walkEdges q).map (edgeBal G x)).sum =
        (if a = x then (1 : ℤ) else 0) - (if b = x then 1 else 0) := by
    intro a b q
    induction q with
    | nil => simp
    | @cons u c q' e ih =>
      change ArrowWalk G.ArrowHom a u at q'; change G.ArrowHom u c at e
      rw [walkEdges_cons, List.map_append, List.sum_append, ih, List.map_singleton,
        List.sum_singleton]
      simp only [edgeBal, e.2.1, e.2.2]; split_ifs <;> ring
  have hsum_nodup : ∀ {l : List E}, l.Nodup →
      ∑ e ∈ l.toFinset, edgeBal G x e = (l.map (edgeBal G x)).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.nodup_cons] at hl
      rw [List.toFinset_cons, Finset.sum_insert (by simpa using hl.1), ih hl.2, List.map_cons,
        List.sum_cons]
  rw [edgeFinset_def, hsum_nodup (isPath_nodup_walkEdges hp), hwalk p]

private lemma exists_path_or_cycle_of_balanced_aux [DecidableEq V] [DecidableEq E]
    {G : DirectedMultigraph V E} {r v : V} (hv : v ≠ r) {F : Finset E}
    (hnoin : ∀ e ∈ F, G.tgt e ≠ r) (hnoout : ∀ e ∈ F, G.src e ≠ v)
    (hbal : ∀ x, x ≠ r → x ≠ v →
      (F.filter fun e ↦ G.src e = x).card = (F.filter fun e ↦ G.tgt e = x).card) :
    ∀ n : ℕ, ∀ {u : V} (p : ArrowWalk G.ArrowHom r u),
      (F \ edgeFinset p).card = n → p.IsPath → 0 < p.length → edgeSet p ⊆ (F : Set E) →
      (∃ q : ArrowWalk G.ArrowHom r v,
        q.IsPath ∧ 0 < q.length ∧ edgeSet q ⊆ (F : Set E)) ∨
      (∃ C : Finset E, C.Nonempty ∧ C ⊆ F ∧ (∀ e ∈ C, G.src e ≠ r) ∧
        (∀ e ∈ C, G.tgt e ≠ v) ∧
        (∀ x, (C.filter fun e ↦ G.src e = x).card = (C.filter fun e ↦ G.tgt e = x).card)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u p hn hp hlen hsub
    by_cases huv : u = v
    · subst huv; exact Or.inl ⟨p, hp, hlen, hsub⟩
    · have hp_sub_F : edgeFinset p ⊆ F := fun e he ↦ hsub (mem_edgeFinset.mp he)
      have hur : u ≠ r := by
        cases p with
        | nil => simp at hlen
        | @cons y _ _ a => exact a.2.2 ▸ hnoin a.1 (hsub (by simp))
      have hsum_F : ∑ e ∈ F, edgeBal G u e = 0 := by
        rw [sum_edgeBal_eq_card_sub, hbal u hur huv, sub_self]
      have hsum_p : ∑ e ∈ edgeFinset p, edgeBal G u e = -1 := by
        rw [sum_edgeBal_edgeFinset_of_isPath G hp u]; simp only [hur.symm, ↓reduceIte]; norm_num
      have hsum_sdiff : ∑ e ∈ F \ edgeFinset p, edgeBal G u e = 1 := by
        have hpart := Finset.sum_sdiff hp_sub_F (f := edgeBal G u); omega
      rw [sum_edgeBal_eq_card_sub] at hsum_sdiff
      obtain ⟨e_next, he_next⟩ := Finset.card_pos.mp (by omega :
        0 < ((F \ edgeFinset p).filter fun e ↦ G.src e = u).card)
      obtain ⟨he_sdiff, he_src⟩ := Finset.mem_filter.mp he_next
      obtain ⟨he_F, he_not_p⟩ := Finset.mem_sdiff.mp he_sdiff
      let w := G.tgt e_next
      by_cases hw : w ∈ p.vertices
      · obtain ⟨p₁, p₂, hpeq⟩ :=
          @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨G.ArrowHom⟩ r u p w hw
        change ArrowWalk G.ArrowHom r w at p₁
        change ArrowWalk G.ArrowHom w u at p₂
        have hpeq' : p = p₁.comp p₂ := hpeq
        have hp₂_sub : edgeFinset p₂ ⊆ edgeFinset p := fun a ha ↦ by
          rw [mem_edgeFinset] at ha ⊢
          rw [hpeq', edgeSet_comp]; exact Or.inr ha
        have hp_not_v : v ∉ p.vertices := by
          intro hvp
          obtain ⟨_, q₂, hqeq⟩ :=
            @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨G.ArrowHom⟩ r u p v hvp
          change ArrowWalk G.ArrowHom v u at q₂
          obtain ⟨e_v, he_v, he_v_src⟩ := exists_src_eq_start q₂ (Ne.symm huv)
          exact hnoout e_v (hsub <| by rw [hqeq, edgeSet_comp]; exact Or.inr he_v) he_v_src
        have hp₂_path : p₂.IsPath := by have := hp; rw [hpeq'] at this; exact this.of_comp_right
        have he_not_p₂ : e_next ∉ edgeFinset p₂ := fun h ↦ he_not_p (hp₂_sub h)
        let C : Finset E := insert e_next (edgeFinset p₂)
        refine Or.inr ⟨C, ⟨e_next, Finset.mem_insert_self _ _⟩,
          Finset.insert_subset he_F (hp₂_sub.trans hp_sub_F), ?_, ?_, fun x ↦ ?_⟩
        · intro e heC
          rw [Finset.mem_insert] at heC
          rcases heC with rfl | he_p₂
          · exact he_src ▸ hur
          · have hr_not_tail : r ∉ p₂.vertices.tail := by
              have hnodup : (p₁.vertices ++ p₂.vertices.tail).Nodup := by
                rw [← vertices_comp_tail, ← hpeq']
                exact (isPath_def p).mp hp
              exact fun hmem ↦ (List.nodup_append.mp hnodup).2.2 r
                (@Quiver.Path.start_mem_vertices V ⟨G.ArrowHom⟩ r w p₁) r hmem rfl
            have hr_not_p₂ : r ∉ p₂.vertices := by
              have hcons : p₂.vertices = w :: p₂.vertices.tail :=
                List.eq_cons_of_mem_head? (@Quiver.Path.vertices_head? V ⟨G.ArrowHom⟩ w u p₂)
              rw [hcons, List.mem_cons]
              exact fun h ↦ h.elim (fun hrw ↦ hnoin e_next he_F hrw.symm) hr_not_tail
            exact fun hsr ↦ hr_not_p₂ (hsr ▸ src_mem_vertices_of_mem_edgeSet
              (mem_edgeFinset.mp he_p₂))
        · intro e heC
          rw [Finset.mem_insert] at heC
          rcases heC with rfl | he_p₂
          · exact fun h ↦ hp_not_v (h ▸ hw)
          · have hp₂_v : p₂.vertices ⊆ p.vertices := fun z hz ↦ by
              rw [hpeq', mem_vertices_comp_iff]; exact Or.inr hz
            exact fun h ↦ hp_not_v (hp₂_v (h ▸ tgt_mem_vertices_of_mem_edgeSet
              (mem_edgeFinset.mp he_p₂)))
        · have hC_bal : ∑ e ∈ C, edgeBal G x e = 0 := by
            rw [Finset.sum_insert he_not_p₂, sum_edgeBal_edgeFinset_of_isPath G hp₂_path x]
            simp only [edgeBal, he_src]; dsimp only [w]
            by_cases hx1 : u = x <;> by_cases hx2 : G.tgt e_next = x <;> simp [hx1, hx2]
          rw [sum_edgeBal_eq_card_sub] at hC_bal; omega
      · let p' : ArrowWalk G.ArrowHom r w := p.cons ⟨e_next, he_src, rfl⟩
        have hp' : p'.IsPath := by
          rw [isPath_def, vertices_cons]
          exact ((isPath_def p).mp hp).concat hw
        have hp'_sub : edgeSet p' ⊆ (F : Set E) := fun e he ↦ by
          rw [edgeSet_cons, Set.mem_insert_iff] at he
          exact he.elim (fun h ↦ h ▸ he_F) fun h ↦ hsub h
        have hlt : (F \ edgeFinset p').card < n := by
          rw [← hn]
          refine Finset.card_lt_card ⟨fun a ha ↦ ?_, fun hsub' ↦ ?_⟩
          · obtain ⟨haF, hap'⟩ := Finset.mem_sdiff.mp ha
            refine Finset.mem_sdiff.mpr ⟨haF, fun hap ↦ hap' ?_⟩
            rw [mem_edgeFinset] at hap ⊢
            rw [edgeSet_cons]; exact Set.mem_insert_of_mem _ hap
          · exact (Finset.mem_sdiff.mp (hsub' he_sdiff)).2
              (mem_edgeFinset.mpr (by simp [p']))
        exact ih (F \ edgeFinset p').card hlt p' rfl hp' (by simp [p']) hp'_sub

/-- Given a finite edge set `F` with `v ≠ r`, no edge entering `r`, no edge leaving `v`, and equal
out-degree and in-degree within `F` at every vertex `x ∉ {r, v}`, any positive-length simple path
`p` from `r` inside `F` yields either a positive-length simple `r`–`v` path in `F` or a nonempty
Eulerian-balanced subset `C ⊆ F` avoiding `r`-outgoing and `v`-ingoing edges. -/
theorem exists_path_or_cycle_of_balanced [DecidableEq V]
    {G : DirectedMultigraph V E} {r v u : V} (hv : v ≠ r) {F : Finset E}
    (hnoin : ∀ e ∈ F, G.tgt e ≠ r) (hnoout : ∀ e ∈ F, G.src e ≠ v)
    (hbal : ∀ x, x ≠ r → x ≠ v →
      (F.filter fun e ↦ G.src e = x).card = (F.filter fun e ↦ G.tgt e = x).card)
    (p : ArrowWalk G.ArrowHom r u) (hp : p.IsPath) (hlen : 0 < p.length)
    (hsub : edgeSet p ⊆ (F : Set E)) :
    (∃ q : ArrowWalk G.ArrowHom r v,
      q.IsPath ∧ 0 < q.length ∧ edgeSet q ⊆ (F : Set E)) ∨
    (∃ C : Finset E, C.Nonempty ∧ C ⊆ F ∧ (∀ e ∈ C, G.src e ≠ r) ∧
      (∀ e ∈ C, G.tgt e ≠ v) ∧
      (∀ x, (C.filter fun e ↦ G.src e = x).card =
        (C.filter fun e ↦ G.tgt e = x).card)) := by
  classical
  exact exists_path_or_cycle_of_balanced_aux hv hnoin hnoout hbal (F \ edgeFinset p).card p rfl
    hp hlen hsub

private lemma exists_paths_of_balanced_finset_aux [DecidableEq V]
    {G : DirectedMultigraph V E} {r v : V} (hv : v ≠ r) :
    ∀ n : ℕ, ∀ (F : Finset E) (m : ℕ), F.card = n →
      (∀ e ∈ F, G.tgt e ≠ r) → (∀ e ∈ F, G.src e ≠ v) →
      (F.filter fun e ↦ G.src e = r).card = m →
      (F.filter fun e ↦ G.tgt e = v).card = m →
      (∀ x, x ≠ r → x ≠ v →
        (F.filter fun e ↦ G.src e = x).card = (F.filter fun e ↦ G.tgt e = x).card) →
      ∃ Q : Set (ArrowWalk G.ArrowHom r v),
        Q.Finite ∧ Q.ncard = m ∧ (∀ q ∈ Q, q.IsPath) ∧
        Q.Pairwise (fun q₁ q₂ ↦ Disjoint (edgeSet q₁) (edgeSet q₂)) ∧
        (∀ q ∈ Q, edgeSet q ⊆ (F : Set E)) ∧
        (∀ e ∈ F, G.src e = r → ∃ q ∈ Q, e ∈ edgeSet q) ∧
        (∀ e ∈ F, G.tgt e = v → ∃ q ∈ Q, e ∈ edgeSet q) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F m hn hnoin hnoout hr_out hv_in hbal
    cases m with
    | zero =>
      refine ⟨∅, Set.finite_empty, Set.ncard_empty _, fun _ h ↦ h.elim,
        Set.pairwise_empty _, fun _ h ↦ h.elim, fun e heF hsr ↦ ?_, fun e heF htv ↦ ?_⟩
      · have hmem : e ∈ F.filter (fun a ↦ G.src a = r) := Finset.mem_filter.mpr ⟨heF, hsr⟩
        rw [Finset.card_eq_zero.mp hr_out] at hmem; exact (Finset.notMem_empty _ hmem).elim
      · have hmem : e ∈ F.filter (fun a ↦ G.tgt a = v) := Finset.mem_filter.mpr ⟨heF, htv⟩
        rw [Finset.card_eq_zero.mp hv_in] at hmem; exact (Finset.notMem_empty _ hmem).elim
    | succ m' =>
      obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by rw [hr_out]; exact Nat.succ_pos m')
      obtain ⟨he₀_F, he₀_src⟩ := Finset.mem_filter.mp he₀
      let p₀ : ArrowWalk G.ArrowHom r (G.tgt e₀) := (nil r).cons ⟨e₀, he₀_src, rfl⟩
      have hp₀ : p₀.IsPath := by
        rw [isPath_def, vertices_cons, vertices_nil, List.concat_eq_append, List.singleton_append]
        exact List.nodup_cons.mpr ⟨by simpa [eq_comm] using hnoin e₀ he₀_F, List.nodup_singleton _⟩
      have hp₀_sub : edgeSet p₀ ⊆ (F : Set E) := fun e he ↦ by
        simp only [p₀, edgeSet_cons, edgeSet_nil, Set.mem_insert_iff, Set.mem_empty_iff_false,
          or_false] at he
        exact he ▸ he₀_F
      rcases exists_path_or_cycle_of_balanced hv hnoin hnoout hbal p₀ hp₀ (by simp [p₀])
          hp₀_sub with
        ⟨q, hq_path, _, hq_sub⟩ | ⟨C, hC_ne, hC_sub, hC_src, hC_tgt, hC_bal⟩
      · let F' := F \ edgeFinset q
        have hq_sub_F : edgeFinset q ⊆ F := fun e he ↦ hq_sub (mem_edgeFinset.mp he)
        have hq_ne : (edgeFinset q).Nonempty :=
          let ⟨e_r, he_r, _⟩ := exists_src_eq_start q hv.symm
          ⟨e_r, mem_edgeFinset.mpr he_r⟩
        have hlt : F'.card < n := by
          rw [← hn]; exact Finset.card_lt_card (Finset.sdiff_ssubset hq_sub_F hq_ne)
        have hnoin' : ∀ e ∈ F', G.tgt e ≠ r := fun e he ↦ hnoin e (Finset.sdiff_subset he)
        have hnoout' : ∀ e ∈ F', G.src e ≠ v := fun e he ↦ hnoout e (Finset.sdiff_subset he)
        have hbal_step : ∀ x,
            ∑ e ∈ F', edgeBal G x e =
              ∑ e ∈ F, edgeBal G x e - ∑ e ∈ edgeFinset q, edgeBal G x e :=
          fun x ↦ eq_sub_of_add_eq (Finset.sum_sdiff hq_sub_F)
        have hr_out' : (F'.filter fun e ↦ G.src e = r).card = m' := by
          have h1 := hbal_step r
          rw [sum_edgeBal_eq_card_sub, sum_edgeBal_eq_card_sub,
            sum_edgeBal_edgeFinset_of_isPath G hq_path r] at h1
          simp only [hv, ↓reduceIte] at h1
          have hzin_F : (F.filter fun e ↦ G.tgt e = r).card = 0 :=
            Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr hnoin)
          have hzin_F' : (F'.filter fun e ↦ G.tgt e = r).card = 0 :=
            Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr hnoin')
          rw [hzin_F, hzin_F', hr_out] at h1; omega
        have hv_in' : (F'.filter fun e ↦ G.tgt e = v).card = m' := by
          have h1 := hbal_step v
          rw [sum_edgeBal_eq_card_sub, sum_edgeBal_eq_card_sub,
            sum_edgeBal_edgeFinset_of_isPath G hq_path v] at h1
          simp only [hv.symm, ↓reduceIte] at h1
          have hzout_F : (F.filter fun e ↦ G.src e = v).card = 0 :=
            Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr hnoout)
          have hzout_F' : (F'.filter fun e ↦ G.src e = v).card = 0 :=
            Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr hnoout')
          rw [hzout_F, hzout_F', hv_in] at h1; omega
        have hbal' : ∀ x, x ≠ r → x ≠ v →
            (F'.filter fun e ↦ G.src e = x).card = (F'.filter fun e ↦ G.tgt e = x).card := by
          intro x hxr hxv
          have h1 := hbal_step x
          rw [sum_edgeBal_eq_card_sub, sum_edgeBal_eq_card_sub,
            sum_edgeBal_edgeFinset_of_isPath G hq_path x] at h1
          simp only [hxr.symm, hxv.symm, ↓reduceIte, hbal x hxr hxv] at h1; omega
        obtain ⟨Q', hQ'fin, hQ'card, hQ'path, hQ'disj, hQ'sub, hQ'r, hQ'v⟩ :=
          ih F'.card hlt F' m' rfl hnoin' hnoout' hr_out' hv_in' hbal'
        have hq_not_Q' : q ∉ Q' := fun hqQ' ↦
          let ⟨e_q, he_q⟩ := hq_ne
          (Finset.mem_sdiff.mp (hQ'sub q hqQ' (mem_edgeFinset.mp he_q))).2 he_q
        refine ⟨insert q Q', hQ'fin.insert q,
          by rw [Set.ncard_insert_of_notMem hq_not_Q' hQ'fin, hQ'card], ?_, ?_, ?_, ?_, ?_⟩
        · rintro q₁ (rfl | hq₁'); exacts [hq_path, hQ'path q₁ hq₁']
        · rintro q₁ (rfl | hq₁') q₂ (rfl | hq₂') hne
          · exact (hne rfl).elim
          · exact Set.disjoint_left.mpr fun e he₁ he₂ ↦
              (Finset.mem_sdiff.mp (hQ'sub q₂ hq₂' he₂)).2 (mem_edgeFinset.mpr he₁)
          · exact Set.disjoint_left.mpr fun e he₁ he₂ ↦
              (Finset.mem_sdiff.mp (hQ'sub q₁ hq₁' he₁)).2 (mem_edgeFinset.mpr he₂)
          · exact hQ'disj hq₁' hq₂' hne
        · rintro q₁ (rfl | hq₁')
          · exact hq_sub
          · exact (hQ'sub q₁ hq₁').trans (Finset.coe_subset.mpr Finset.sdiff_subset)
        · intro e heF hsr
          by_cases heq : e ∈ edgeFinset q
          · exact ⟨q, Set.mem_insert _ _, mem_edgeFinset.mp heq⟩
          · obtain ⟨q', hq', heq'⟩ := hQ'r e (Finset.mem_sdiff.mpr ⟨heF, heq⟩) hsr
            exact ⟨q', Set.mem_insert_of_mem _ hq', heq'⟩
        · intro e heF htv
          by_cases heq : e ∈ edgeFinset q
          · exact ⟨q, Set.mem_insert _ _, mem_edgeFinset.mp heq⟩
          · obtain ⟨q', hq', heq'⟩ := hQ'v e (Finset.mem_sdiff.mpr ⟨heF, heq⟩) htv
            exact ⟨q', Set.mem_insert_of_mem _ hq', heq'⟩
      · let F' := F \ C
        have hlt : F'.card < n := by
          rw [← hn]; exact Finset.card_lt_card (Finset.sdiff_ssubset hC_sub hC_ne)
        have hnoin' : ∀ e ∈ F', G.tgt e ≠ r := fun e he ↦ hnoin e (Finset.sdiff_subset he)
        have hnoout' : ∀ e ∈ F', G.src e ≠ v := fun e he ↦ hnoout e (Finset.sdiff_subset he)
        have hr_eq : F'.filter (fun e ↦ G.src e = r) = F.filter (fun e ↦ G.src e = r) := by
          ext e; simp only [F', Finset.mem_filter, Finset.mem_sdiff]
          exact ⟨fun ⟨⟨heF, _⟩, h⟩ ↦ ⟨heF, h⟩, fun ⟨heF, h⟩ ↦ ⟨⟨heF, fun heC ↦ hC_src e heC h⟩, h⟩⟩
        have hv_eq : F'.filter (fun e ↦ G.tgt e = v) = F.filter (fun e ↦ G.tgt e = v) := by
          ext e; simp only [F', Finset.mem_filter, Finset.mem_sdiff]
          exact ⟨fun ⟨⟨heF, _⟩, h⟩ ↦ ⟨heF, h⟩, fun ⟨heF, h⟩ ↦ ⟨⟨heF, fun heC ↦ hC_tgt e heC h⟩, h⟩⟩
        have hbal' : ∀ x, x ≠ r → x ≠ v →
            (F'.filter fun e ↦ G.src e = x).card = (F'.filter fun e ↦ G.tgt e = x).card := by
          intro x hxr hxv
          have h1 : ∑ e ∈ F', edgeBal G x e = ∑ e ∈ F, edgeBal G x e - ∑ e ∈ C, edgeBal G x e :=
            eq_sub_of_add_eq (Finset.sum_sdiff hC_sub)
          rw [sum_edgeBal_eq_card_sub, sum_edgeBal_eq_card_sub, sum_edgeBal_eq_card_sub,
            hbal x hxr hxv, hC_bal x] at h1; omega
        obtain ⟨Q, hQfin, hQcard, hQpath, hQdisj, hQsub, hQr, hQv⟩ :=
          ih F'.card hlt F' (m' + 1) rfl hnoin' hnoout' (hr_eq ▸ hr_out) (hv_eq ▸ hv_in) hbal'
        exact ⟨Q, hQfin, hQcard, hQpath, hQdisj,
          fun q hq ↦ (hQsub q hq).trans (Finset.coe_subset.mpr Finset.sdiff_subset),
          fun e heF hsr ↦ hQr e (Finset.mem_sdiff.mpr ⟨heF, fun heC ↦ hC_src e heC hsr⟩) hsr,
          fun e heF htv ↦ hQv e (Finset.mem_sdiff.mpr ⟨heF, fun heC ↦ hC_tgt e heC htv⟩) htv⟩

/-- Every finite edge set `F` with `v ≠ r`, no edge entering `r`, no edge leaving `v`, `m` edges
leaving `r`, `m` edges entering `v`, and equal out-degree and in-degree within `F` at every
intermediate vertex `x ∉ {r, v}` contains `m` pairwise edge-disjoint simple `r`–`v` paths covering
all `r`-outgoing and `v`-ingoing edges of `F`. -/
theorem exists_paths_of_balanced_finset [DecidableEq V]
    {G : DirectedMultigraph V E} {r v : V} (hv : v ≠ r) (F : Finset E) (m : ℕ)
    (hnoin : ∀ e ∈ F, G.tgt e ≠ r) (hnoout : ∀ e ∈ F, G.src e ≠ v)
    (hr_out : (F.filter fun e ↦ G.src e = r).card = m)
    (hv_in : (F.filter fun e ↦ G.tgt e = v).card = m)
    (hbal : ∀ x, x ≠ r → x ≠ v →
      (F.filter fun e ↦ G.src e = x).card = (F.filter fun e ↦ G.tgt e = x).card) :
    ∃ Q : Set (ArrowWalk G.ArrowHom r v),
      Q.Finite ∧ Q.ncard = m ∧ (∀ q ∈ Q, q.IsPath) ∧
      Q.Pairwise (fun q₁ q₂ ↦ Disjoint (edgeSet q₁) (edgeSet q₂)) ∧
      (∀ q ∈ Q, edgeSet q ⊆ (F : Set E)) ∧
      (∀ e ∈ F, G.src e = r → ∃ q ∈ Q, e ∈ edgeSet q) ∧
      (∀ e ∈ F, G.tgt e = v → ∃ q ∈ Q, e ∈ edgeSet q) :=
  exists_paths_of_balanced_finset_aux hv F.card F m rfl hnoin hnoout hr_out hv_in hbal

end BalancedDecomposition

end Papers.arxiv_2602_01184
