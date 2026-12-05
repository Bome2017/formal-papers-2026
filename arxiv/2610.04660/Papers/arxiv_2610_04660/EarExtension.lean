module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yaokun Feng, Hui Lei, Zijian
   Ren, "The asymptotic maximum oriented diameter of graphs", arXiv:2610.04660,
   https://arxiv.org/abs/2610.04660. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04660.Defs
public import PaperLib.Combinatorics.Digraph.OrientedDiameter

/-!
# Shortest-Ear Distance Profile and Orientation-Preserving Ear Extension

Formalization of Lemma `lem:ear-extension` (`new4__2_.tex`),
including existence of anchored ears through bridgeless edges, the shortest-ear distance profile
`eq:ear-profile`, single-round layered ear extension, and the multi-round orientation-preserving
subgraph extension bound, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_04660.exists_anchoredEar_of_adj`,
  `Papers.arxiv_2610_04660.minAnchoredEarLen_le_edgeMinCycleLen`,
  `Papers.arxiv_2610_04660.exists_minAnchoredEar`: existence and attainment of shortest
  `(A, av)`-ears.
- `Papers.arxiv_2610_04660.anchoredEar_profile`: exact vertex-to-set distance profile
  `G.edistToSet (p.getVert j) A = (min j (p.length - j) : ℕ)` along any shortest `(A, av)`-ear.
- `Papers.arxiv_2610_04660.minAnchoredEarLen_le_two_mul_add_one`,
  `Papers.arxiv_2610_04660.minAnchoredEarLen_le_etaParam`,
  `Papers.arxiv_2610_04660.anchoredEar_length_le_min`: length bounds
  `≤ min (2 * s + 1) (etaParam G)`.
- `Papers.arxiv_2610_04660.exists_round_ear_extension`: single-round distance-layer ear
  absorption preserving existing orientations and achieving reachability in at most
  `min (2 * s) (etaParam G - 1)` steps.
- `Papers.arxiv_2610_04660.ear_extension`: orientation-preserving strong extension from any
  `t`-step dominating subgraph (`lem:ear-extension`).

## Source correspondence

Corresponds to Section 2, Lemma `lem:ear-extension` and equation `eq:ear-profile`, of
`new4__2_.tex` (`arXiv:2610.04660`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04660

open SimpleGraph Finset

section AnchoredEarExistence

variable {V : Type*}

private lemma exists_prefix_first_mem {G : SimpleGraph V} {S : Set V} {u y : V}
    (P : G.Walk u y) (hP : P.IsPath) (hu : u ∉ S) (hy : y ∈ S) :
    ∃ (b : V) (_ : b ∈ S) (P₁ : G.Walk u b) (P₂ : G.Walk b y),
      P₁.append P₂ = P ∧ P₁.IsPath ∧ (∀ w ∈ P₁.support, w ∈ S → w = b) := by
  induction P with
  | nil => exact (hu hy).elim
  | @cons a b _ hadj P' ih =>
    have hnodup : (a :: P'.support).Nodup := by simpa using hP.support_nodup
    obtain ⟨ha_not, hP'_nodup⟩ := List.nodup_cons.mp hnodup
    by_cases hb : b ∈ S
    · refine ⟨b, hb, .cons hadj .nil, P', rfl, .mk' (by simp [hadj.ne]), fun w hw hwS ↦ ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hw
      exact hw.elim (fun hwa ↦ (hu (hwa ▸ hwS)).elim) id
    · obtain ⟨v', hv', P₁, P₂, happ, hP₁_path, honly⟩ := ih (.mk' hP'_nodup) hb hy
      have ha_not_P₁ : a ∉ P₁.support := fun hm ↦
        ha_not (by rw [← happ, Walk.support_append]; exact List.mem_append_left _ hm)
      refine ⟨v', hv', .cons hadj P₁, P₂, by simp [happ],
        .mk' (List.nodup_cons.mpr ⟨ha_not_P₁, hP₁_path.support_nodup⟩), fun w hw hwS ↦ ?_⟩
      simp only [Walk.support_cons, List.mem_cons] at hw
      exact hw.elim (fun hwa ↦ (hu (hwa ▸ hwS)).elim) fun hw' ↦ honly w hw' hwS

private lemma isAnchoredEar_cons_of_first_mem {G : SimpleGraph V} {A : Set V} {a v b : V}
    (ha : a ∈ A) (hv : v ∉ A) (hav : G.Adj a v) {q : G.Walk v b} (hb : b ∈ A)
    (hq_path : q.IsPath) (hav_not : s(a, v) ∉ q.edges)
    (hq_only : ∀ w ∈ q.support, w ∈ A → w = b) :
    IsAnchoredEar G A a v (Walk.cons hav q) := by
  rw [isAnchoredEar_iff, isSetEar_iff]
  refine ⟨⟨ha, hb, fun hab ↦ ?_, fun hab ↦ ?_, fun i hi0 hilt ↦ ?_⟩, hv, by simp⟩
  · subst hab
    rw [Walk.copy_rfl_rfl, Walk.cons_isCycle_iff]
    exact ⟨hq_path, hav_not⟩
  · rw [Walk.cons_isPath_iff]
    exact ⟨hq_path, fun ha_mem ↦ hab (hq_only a ha_mem ha)⟩
  · cases i with
    | zero => omega
    | succ k =>
      have hk_lt : k < q.length := by simpa [Walk.length_cons] using hilt
      intro hmem
      have hk_eq : k = q.length :=
        (hq_path.getVert_eq_end_iff hk_lt.le).mp (hq_only _ (Walk.getVert_mem_support q k) hmem)
      omega

private lemma exists_cycle_snd_eq_of_mem_edges {G : SimpleGraph V} {u a v : V}
    {c₀ : G.Walk u u} (hc₀ : c₀.IsCycle) (he₀ : s(a, v) ∈ c₀.edges) :
    ∃ c : G.Walk a a, c.IsCycle ∧ c.snd = v ∧ c.length = c₀.length := by
  classical
  have ha_supp : a ∈ c₀.support := c₀.fst_mem_support_of_mem_edges he₀
  let c₁ : G.Walk a a := c₀.rotate a ha_supp
  have hc₁ : c₁.IsCycle := hc₀.rotate ha_supp
  have he₁ : s(a, v) ∈ c₁.edges := (c₀.rotate_edges a ha_supp).perm.mem_iff.mpr he₀
  have hlen₁ : c₁.length = c₀.length := c₀.length_rotate a ha_supp
  rcases hc₁.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges he₁ with h_snd | h_pen
  · exact ⟨c₁, hc₁, h_snd.symm, hlen₁⟩
  · exact ⟨c₁.reverse, hc₁.reverse, by simp [h_pen], by simp [hlen₁]⟩

/-- For any `2`-edge-connected graph `G` and any edge `a ~ v` crossing out of `A` (`a ∈ A`,
`v ∉ A`), there exists an `(A, av)`-ear of length at most `edgeMinCycleLen G s(a, v)`. -/
theorem exists_anchoredEar_of_adj {G : SimpleGraph V} (hbr : G.IsEdgeConnected 2)
    {A : Set V} {a v : V} (ha : a ∈ A) (hv : v ∉ A) (hav : G.Adj a v) :
    ∃ (b : V) (p : G.Walk a b),
      IsAnchoredEar G A a v p ∧ (p.length : ℕ∞) ≤ edgeMinCycleLen G s(a, v) := by
  have he : s(a, v) ∈ G.edgeSet := G.mem_edgeSet.mpr hav
  have hnb : ¬ G.IsBridge s(a, v) :=
    isEdgeConnected_two_iff_forall_not_isBridge.mp hbr s(a, v)
  obtain ⟨u, c₀, hc₀, he₀, hlen₀⟩ := exists_isCycle_length_eq_edgeMinCycleLen he hnb
  obtain ⟨c, hc, hcsnd, hclen⟩ := exists_cycle_snd_eq_of_mem_edges hc₀ he₀
  cases c with
  | nil => exact absurd hc (by simp)
  | @cons _ w _ haw q =>
    have hwv : w = v := by simpa using hcsnd
    let q' : G.Walk v a := q.copy hwv rfl
    have hc' : (Walk.cons (hwv ▸ haw) q').IsCycle := by rcases hwv with rfl; exact hc
    obtain ⟨hq'_path, hav_not_q'⟩ := (Walk.cons_isCycle_iff q' (hwv ▸ haw)).mp hc'
    obtain ⟨b, hb, q₁, q₂, hq_app, hq₁_path, hq₁_only⟩ :=
      exists_prefix_first_mem q' hq'_path hv ha
    have hav_not_q₁ : s(a, v) ∉ q₁.edges := fun hm ↦
      hav_not_q' (hq_app ▸ Walk.edges_append q₁ q₂ ▸ List.mem_append_left _ hm)
    refine ⟨b, Walk.cons (hwv ▸ haw) q₁,
      isAnchoredEar_cons_of_first_mem ha hv (hwv ▸ haw) hb hq₁_path hav_not_q₁ hq₁_only, ?_⟩
    rw [← hlen₀, Nat.cast_le, ← hclen]
    have hq₁_le : q₁.length ≤ q.length := by
      have hlen := congrArg Walk.length hq_app
      rw [Walk.length_append, Walk.length_copy] at hlen
      omega
    simpa [Walk.length_cons] using Nat.add_le_add_right hq₁_le 1

/-- For any edge `a ~ v` with `a ∈ A` and `v ∉ A` in a `2`-edge-connected graph `G`,
`minAnchoredEarLen G A a v ≤ edgeMinCycleLen G s(a, v)`. -/
theorem minAnchoredEarLen_le_edgeMinCycleLen {G : SimpleGraph V} (hbr : G.IsEdgeConnected 2)
    {A : Set V} {a v : V} (ha : a ∈ A) (hv : v ∉ A) (hav : G.Adj a v) :
    minAnchoredEarLen G A a v ≤ edgeMinCycleLen G s(a, v) := by
  obtain ⟨b, p, hp, hle⟩ := exists_anchoredEar_of_adj hbr ha hv hav
  exact (minAnchoredEarLen_le hp).trans hle

/-- If `G` is `2`-edge-connected and `a ~ v` with `a ∈ A`, `v ∉ A`, then there exists a shortest
`(A, av)`-ear attaining `minAnchoredEarLen G A a v`. -/
theorem exists_minAnchoredEar {G : SimpleGraph V} (hbr : G.IsEdgeConnected 2)
    {A : Set V} {a v : V} (ha : a ∈ A) (hv : v ∉ A) (hav : G.Adj a v) :
    ∃ (b : V) (p : G.Walk a b),
      IsAnchoredEar G A a v p ∧ (p.length : ℕ∞) = minAnchoredEarLen G A a v := by
  classical
  let S : Set ℕ :=
    {k : ℕ | ∃ (b : V) (p : G.Walk a b), IsAnchoredEar G A a v p ∧ p.length = k}
  have hSne : S.Nonempty := by
    obtain ⟨b, p, hp, _⟩ := exists_anchoredEar_of_adj hbr ha hv hav
    exact ⟨p.length, b, p, hp, rfl⟩
  obtain ⟨b, p, hp, hplen⟩ := Nat.find_spec hSne
  refine ⟨b, p, hp, le_antisymm ?_ (minAnchoredEarLen_le hp)⟩
  rw [hplen, minAnchoredEarLen_def]
  exact le_iInf₂ fun b' p' ↦ le_iInf fun hp' ↦
    Nat.cast_le.mpr (Nat.find_min' hSne ⟨b', p', hp', rfl⟩)

end AnchoredEarExistence

section EarProfileAndLengthBounds

variable {V : Type*}

private lemma isSetEar_isPath_tail {G : SimpleGraph V} {A : Set V} {a b : V}
    {p : G.Walk a b} (hp : IsSetEar G A p) : p.tail.IsPath := by
  rw [isSetEar_iff] at hp
  rcases eq_or_ne a b with rfl | hab
  · simpa using (hp.2.2.1 rfl).isPath_tail
  · exact (hp.2.2.2.1 hab).tail

private lemma enat_cast_min (m n : ℕ) : ((min m n : ℕ) : ℕ∞) = min (m : ℕ∞) (n : ℕ∞) := by
  rcases le_total m n with h | h <;> simp [h]

/-- **Shortest-ear distance profile** (`eq:ear-profile`): along a shortest `(A, av)`-ear
`p : G.Walk a b`, every internal vertex `p.getVert j` (`1 ≤ j < p.length`) satisfies
`G.edistToSet (p.getVert j) A = (min j (p.length - j) : ℕ)`. -/
theorem anchoredEar_profile {G : SimpleGraph V} {A : Set V} {a v b : V} {p : G.Walk a b}
    (hp : IsAnchoredEar G A a v p) (hmin : (p.length : ℕ∞) = minAnchoredEarLen G A a v)
    {j : ℕ} (hj1 : 1 ≤ j) (hjlt : j < p.length) :
    G.edistToSet (p.getVert j) A = (min j (p.length - j) : ℕ) := by
  classical
  have hp_set := (isAnchoredEar_iff.mp hp).1
  have hp_vnot := (isAnchoredEar_iff.mp hp).2.1
  have hp_gv1 := (isAnchoredEar_iff.mp hp).2.2
  have ha : a ∈ A := (isSetEar_iff.mp hp_set).1
  have hb : b ∈ A := (isSetEar_iff.mp hp_set).2.1
  have hle_side : G.edistToSet (p.getVert j) A ≤ (min j (p.length - j) : ℕ) := by
    have hL : G.edistToSet (p.getVert j) A ≤ (j : ℕ∞) := by
      have hlen : ((p.take j).reverse).length = j := by
        simp [Walk.length_reverse, Walk.take_length, Nat.min_eq_left hjlt.le]
      exact (edistToSet_le_of_mem ha).trans
        (((p.take j).reverse).edist_le.trans_eq (by rw [hlen]))
    have hR : G.edistToSet (p.getVert j) A ≤ ((p.length - j : ℕ) : ℕ∞) := by
      have hlen : (p.drop j).length = p.length - j := Walk.drop_length p j
      exact (edistToSet_le_of_mem hb).trans ((p.drop j).edist_le.trans_eq (by rw [hlen]))
    rw [enat_cast_min]
    exact le_min hL hR
  refine le_antisymm hle_side ?_
  cases p with
  | nil => exact absurd hjlt (by simp)
  | @cons _ w _ haw q₀ =>
    have hwv : w = v := by simpa using hp_gv1
    let haw' : G.Adj a v := hwv ▸ haw
    let q : G.Walk v b := q₀.copy hwv rfl
    have hcons_eq : (Walk.cons haw' q : G.Walk a b) = Walk.cons haw q₀ := by
      cases hwv; rfl
    rw [← hcons_eq] at hp hmin hjlt ⊢
    have hp_trail : (Walk.cons haw' q).IsTrail := (isAnchoredEar_iff.mp hp).1.isTrail
    have hav_not_q : s(v, a) ∉ q.edges := by
      rw [Sym2.eq_swap]
      exact ((Walk.isTrail_cons haw' q).mp hp_trail).2
    have hq_edges : ∀ e ∈ q.edges, e ∉ ({s(v, a)} : Set (Sym2 V)) := fun e he hes ↦
      hav_not_q (Set.mem_singleton_iff.mp hes ▸ he)
    let Q : (G.deleteEdges {s(v, a)}).Walk v b := q.toDeleteEdges {s(v, a)} hq_edges
    have hQ_len : Q.length = q.length := by simp [Q]
    have hq_min : ∀ u ∈ A, (Q.length : ℕ∞) ≤ (G.deleteEdges {s(v, a)}).edist v u := by
      intro u hu
      refine le_iInf fun W ↦ ?_
      let W₀ := W.bypass
      obtain ⟨b', hb', W₁, _, hW_app, hW₁_path, hW₁_only⟩ :=
        exists_prefix_first_mem W₀ W.bypass_isPath hp_vnot hu
      let W₁G : G.Walk v b' := W₁.mapLe (G.deleteEdges_le {s(v, a)})
      have hW₁G_path : W₁G.IsPath := by
        rw [Walk.isPath_def, Walk.support_mapLe_eq_support]
        exact hW₁_path.support_nodup
      have hav_not_W₁G : s(a, v) ∉ W₁G.edges := by
        rw [Walk.edges_mapLe_eq_edges]
        intro hm
        exact (deleteEdges_adj.mp (W₁.adj_of_mem_edges hm)).2 Sym2.eq_swap
      have hW₁G_only : ∀ z ∈ W₁G.support, z ∈ A → z = b' := fun z hz ↦
        hW₁_only z (Walk.support_mapLe_eq_support (G.deleteEdges_le {s(v, a)}) W₁ ▸ hz)
      have hEar : IsAnchoredEar G A a v (Walk.cons haw' W₁G) :=
        isAnchoredEar_cons_of_first_mem ha hp_vnot haw' hb' hW₁G_path hav_not_W₁G hW₁G_only
      have hmin_le : (Walk.cons haw' q).length ≤ (Walk.cons haw' W₁G).length := by
        rw [← Nat.cast_le (α := ℕ∞), hmin]
        exact minAnchoredEarLen_le hEar
      have hW₁_len : W₁.length ≤ W.length := by
        have h1 : W₁.length ≤ W₀.length := by
          have := congrArg Walk.length hW_app
          rw [Walk.length_append] at this
          omega
        exact h1.trans W.length_bypass_le_length
      have hle_nat : Q.length ≤ W.length := by
        rw [hQ_len]
        have hcons : q.length + 1 ≤ W₁G.length + 1 := by simpa [Walk.length_cons] using hmin_le
        rw [Walk.length_mapLe] at hcons
        omega
      exact Nat.cast_le.mpr hle_nat
    let Q₁ := Q.take (j - 1)
    let Q₂ := Q.drop (j - 1)
    have hQ_app : Q₁.append Q₂ = Q := Q.append_take_drop_eq (j - 1)
    have hj_sub_le : j - 1 ≤ Q.length := by
      rw [hQ_len]
      have : j < q.length + 1 := by simpa [Walk.length_cons] using hjlt
      omega
    have hQ₁_len : Q₁.length = j - 1 := by simp [Q₁, Nat.min_eq_left hj_sub_le]
    have hQ₂_len : Q₂.length = q.length + 1 - j := by
      simp only [Q₂, Walk.drop_length, hQ_len]
      omega
    have hget : Q.getVert (j - 1) = (Walk.cons haw' q).getVert j := by
      have hj_pos : j ≠ 0 := by omega
      have hmap : Q.mapLe (G.deleteEdges_le {s(v, a)}) = q :=
        Walk.mapLe_toDeleteEdges_eq {s(v, a)} hq_edges
      have hg1 : Q.getVert (j - 1) = q.getVert (j - 1) := by
        rw [← hmap, Walk.getVert_map]
        rfl
      rw [hg1, Walk.getVert_cons q haw' hj_pos]
    let Hsub : G.Subgraph :=
      { verts := A
        Adj := fun _ _ ↦ False
        adj_sub := fun h ↦ h.elim
        edge_vert := fun h ↦ h.elim
        symm := ⟨fun _ _ h ↦ h.elim⟩ }
    have hcut := Subgraph.min_one_add_length_le_edistToSet (H := Hsub) hp_vnot ha hb Q₁ Q₂
      fun u hu ↦ by rw [hQ_app]; exact hq_min u hu
    have hlhs : ((min j ((Walk.cons haw' q).length - j) : ℕ) : ℕ∞) ≤
        min ((1 + Q₁.length : ℕ) : ℕ∞) (Q₂.length : ℕ∞) := by
      rw [le_min_iff, Nat.cast_le, Nat.cast_le, hQ₁_len, hQ₂_len, Walk.length_cons]
      exact ⟨(min_le_left _ _).trans (by omega), (min_le_right _ _).trans (by omega)⟩
    have hcut' : min ((1 + Q₁.length : ℕ) : ℕ∞) (Q₂.length : ℕ∞) ≤
        G.edistToSet ((Walk.cons haw' q).getVert j) A := by
      simpa [Hsub, hget] using hcut
    exact hlhs.trans hcut'

private lemma anchoredEar_length_le_two_mul_add_one {G : SimpleGraph V}
    {s : ℕ} {A : Set V} (hdom : G.IsStepDominatingSet s A) {a v b : V} {p : G.Walk a b}
    (hp : IsAnchoredEar G A a v p) (hmin : (p.length : ℕ∞) = minAnchoredEarLen G A a v) :
    p.length ≤ 2 * s + 1 := by
  by_contra! hgt
  have hprof := anchoredEar_profile hp hmin (Nat.succ_pos s) (by omega)
  rw [min_eq_left (by omega : s + 1 ≤ p.length - (s + 1))] at hprof
  have hdom_le : G.edistToSet (p.getVert (s + 1)) A ≤ (s : ℕ∞) := hdom _
  rw [hprof, Nat.cast_le] at hdom_le
  omega

/-- If `A` is `s`-step dominating in a `2`-edge-connected graph `G`, then every `(A, av)`-ear has
minimum length at most `2 * s + 1`. -/
theorem minAnchoredEarLen_le_two_mul_add_one {G : SimpleGraph V} (hbr : G.IsEdgeConnected 2)
    {s : ℕ} {A : Set V} (hdom : G.IsStepDominatingSet s A)
    {a v : V} (ha : a ∈ A) (hv : v ∉ A) (hav : G.Adj a v) :
    minAnchoredEarLen G A a v ≤ ((2 * s + 1 : ℕ) : ℕ∞) := by
  obtain ⟨b, p, hp, hmin⟩ := exists_minAnchoredEar hbr ha hv hav
  rw [← hmin, Nat.cast_le]
  exact anchoredEar_length_le_two_mul_add_one hdom hp hmin

/-- On a finite `2`-edge-connected graph `G`, `minAnchoredEarLen G A a v ≤ etaParam G`. -/
theorem minAnchoredEarLen_le_etaParam [Finite V] {G : SimpleGraph V} (hbr : G.IsEdgeConnected 2)
    {A : Set V} {a v : V} (ha : a ∈ A) (hv : v ∉ A) (hav : G.Adj a v) :
    minAnchoredEarLen G A a v ≤ (etaParam G : ℕ∞) :=
  (minAnchoredEarLen_le_edgeMinCycleLen hbr ha hv hav).trans
    (edgeMinCycleLen_le_etaParam hbr (G.mem_edgeSet.mpr hav))

/-- Any shortest `(A, av)`-ear in a finite `2`-edge-connected graph with `s`-step dominating `A`
has length at most `2 * s + 1`, at most `etaParam G`, and at most `min (2 * s + 1) (etaParam G)`.
-/
theorem anchoredEar_length_le_min [Finite V] {G : SimpleGraph V} (hbr : G.IsEdgeConnected 2)
    {s : ℕ} {A : Set V} (hdom : G.IsStepDominatingSet s A) {a v b : V} {p : G.Walk a b}
    (hp : IsAnchoredEar G A a v p) (hmin : (p.length : ℕ∞) = minAnchoredEarLen G A a v) :
    p.length ≤ 2 * s + 1 ∧ p.length ≤ etaParam G ∧ p.length ≤ min (2 * s + 1) (etaParam G) := by
  have ha : a ∈ A := (isSetEar_iff.mp (isAnchoredEar_iff.mp hp).1).1
  have hv : v ∉ A := (isAnchoredEar_iff.mp hp).2.1
  have h1 : p.length ≤ 2 * s + 1 := anchoredEar_length_le_two_mul_add_one hdom hp hmin
  have hav : G.Adj a v := by
    have hnot : ¬ p.Nil := (isAnchoredEar_iff.mp hp).1.not_nil
    have hgv : p.getVert 1 = v := (isAnchoredEar_iff.mp hp).2.2
    simpa [hgv] using p.adj_getVert_succ (Walk.not_nil_iff_lt_length.mp hnot)
  have h2 : p.length ≤ etaParam G := by
    rw [← Nat.cast_le (α := ℕ∞), hmin]
    exact minAnchoredEarLen_le_etaParam hbr ha hv hav
  exact ⟨h1, h2, le_min h1 h2⟩

end EarProfileAndLengthBounds

section RoundAndMultiRoundExtension

variable {V : Type*}

private def pushSubgraphDigraph {G : SimpleGraph V} (H : G.Subgraph) (D_H : Digraph H.verts) :
    Digraph V :=
  ⟨fun x y ↦ ∃ (hx : x ∈ H.verts) (hy : y ∈ H.verts), D_H.Adj ⟨x, hx⟩ ⟨y, hy⟩⟩

private lemma isOrientationOf_pushSubgraphDigraph {G : SimpleGraph V} (H : G.Subgraph)
    {D_H : Digraph H.verts} (hDH : D_H.IsOrientationOf H.coe) :
    (pushSubgraphDigraph H D_H).IsOrientationOf H.spanningCoe := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩ <;> ext x y
  · simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and,
      pushSubgraphDigraph]
    rintro ⟨_, _, h1⟩ ⟨_, _, h2⟩
    exact hDH.isOriented.not_adj_symm h1 h2
  · simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj, Subgraph.spanningCoe_adj,
      pushSubgraphDigraph]
    refine ⟨?_, fun hxy ↦ ?_⟩
    · rintro (⟨_, _, h1⟩ | ⟨_, _, h1⟩)
      exacts [by simpa using hDH.adj_of_adj h1, by simpa using (hDH.adj_of_adj h1).symm]
    · have hx : x ∈ H.verts := H.edge_vert hxy
      have hy : y ∈ H.verts := H.edge_vert hxy.symm
      rcases hDH.adj_or_adj_of_adj (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) (by simpa using hxy) with
          h1 | h1
      exacts [.inl ⟨hx, hy, h1⟩, .inr ⟨hy, hx, h1⟩]

private lemma isOrientationOf_induce_of_spanningCoe {G : SimpleGraph V} (H : G.Subgraph)
    {D : Digraph V} (hD : D.IsOrientationOf H.spanningCoe) :
    (D.induce H.verts).IsOrientationOf H.coe := by
  have hcoe : H.spanningCoe.induce H.verts = H.coe := by ext; simp
  exact hcoe ▸ hD.induce H.verts

private lemma edist_induce_eq_of_isOrientationOf_spanningCoe {G : SimpleGraph V} (H : G.Subgraph)
    {D : Digraph V} (hD : D.IsOrientationOf H.spanningCoe) (u v : H.verts) :
    (D.induce H.verts).edist u v = D.edist u.1 v.1 := by
  refine le_antisymm ?_ (Digraph.Hom.edist_le ⟨Subtype.val, fun h ↦ Digraph.induce_adj.mp h⟩ u v)
  rw [Digraph.edist_def]
  refine le_iInf fun p ↦ ?_
  suffices ∀ {a b : V} (ha : a ∈ H.verts) (hb : b ∈ H.verts)
      (q : TauCeti.ArrowWalk D.AdjHom a b),
      ∃ q' : TauCeti.ArrowWalk (D.induce H.verts).AdjHom ⟨a, ha⟩ ⟨b, hb⟩,
        q'.length = q.length by
    obtain ⟨q', hq'⟩ := this u.2 v.2 p
    exact hq' ▸ Digraph.edist_le_length q'
  intro a b ha hb q
  induction q with
  | nil => exact ⟨TauCeti.ArrowWalk.nil _, rfl⟩
  | @cons x y q' e ih =>
    obtain ⟨q₀, hq₀⟩ := ih (H.edge_vert (hD.adj_of_adj e.down))
    exact ⟨q₀.cons ⟨Digraph.induce_adj.mpr e.down⟩, congrArg (· + 1) hq₀⟩

private def trailDigraph {G : SimpleGraph V} {u v : V} (W : G.Walk u v) : Digraph V where
  Adj x y := ∃ h : G.Adj x y, (⟨(x, y), h⟩ : G.Dart) ∈ W.darts

private lemma isOrientationOf_trailDigraph {G : SimpleGraph V} {u v : V} {W : G.Walk u v}
    (hW : W.IsTrail) : (trailDigraph W).IsOrientationOf W.toSubgraph.spanningCoe := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩ <;> ext x y
  · simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and,
      trailDigraph]
    rintro ⟨hxy, hd₁⟩ ⟨hyx, hd₂⟩
    have hnodup_map : (W.darts.map Dart.edge).Nodup := by
      simpa only [Walk.edges] using hW.edges_nodup
    have hinj := (List.nodup_map_iff_inj_on (List.Nodup.of_map _ hnodup_map)).mp hnodup_map
    have heq : (⟨(x, y), hxy⟩ : G.Dart) = ⟨(y, x), hyx⟩ :=
      hinj ⟨(x, y), hxy⟩ hd₁ ⟨(y, x), hyx⟩ hd₂ Sym2.eq_swap
    exact hxy.ne (congrArg (fun d : G.Dart ↦ d.fst) heq)
  · simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj, Subgraph.spanningCoe_adj,
      Walk.adj_toSubgraph_iff_mem_edges, trailDigraph]
    refine ⟨?_, fun hmem ↦ ?_⟩
    · rintro (⟨hxy, hd⟩ | ⟨hyx, hd⟩) <;> rw [Walk.edges, List.mem_map]
      exacts [⟨⟨(x, y), hxy⟩, hd, rfl⟩, ⟨⟨(y, x), hyx⟩, hd, Sym2.eq_swap⟩]
    · rw [Walk.edges, List.mem_map] at hmem
      obtain ⟨⟨⟨a, b⟩, hab⟩, hd, hdedge⟩ := hmem
      rcases Sym2.eq_iff.mp hdedge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inl ⟨hab, hd⟩, .inr ⟨hab, hd⟩]

private lemma isOrientationOf_sup_of_disjoint {G₁ G₂ : SimpleGraph V} {D₁ D₂ : Digraph V}
    (hD₁ : D₁.IsOrientationOf G₁) (hD₂ : D₂.IsOrientationOf G₂)
    (hdisj : ∀ x y : V, G₁.Adj x y → ¬ G₂.Adj x y) :
    (D₁ ⊔ D₂).IsOrientationOf (G₁ ⊔ G₂) := by
  obtain ⟨_, hs₁⟩ := Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse.mp hD₁
  obtain ⟨_, hs₂⟩ := Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse.mp hD₂
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩
  · ext x y
    simp only [Digraph.inf_adj, Digraph.sup_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false,
      not_and]
    rintro (h1 | h2) (h1' | h2')
    exacts [hD₁.isOriented.not_adj_symm h1 h1',
      hdisj x y (hD₁.adj_of_adj h1) (hD₂.adj_of_adj h2').symm,
      hdisj x y (hD₁.adj_of_adj h1').symm (hD₂.adj_of_adj h2),
      hD₂.isOriented.not_adj_symm h2 h2']
  · rw [Digraph.reverse_sup, toDigraph_sup, ← hs₁, ← hs₂]
    ac_rfl

private lemma edist_le_walk_length {G : SimpleGraph V} {D : Digraph V} {u v : V}
    (W : G.Walk u v) (hW : ∀ d ∈ W.darts, D.Adj d.fst d.snd) :
    D.edist u v ≤ W.length := by
  induction W with
  | nil => simp
  | @cons x y z hadj q ih =>
    calc
      D.edist x z ≤ D.edist x y + D.edist y z := D.edist_triangle x y z
      _ ≤ 1 + q.length := add_le_add (Digraph.edist_le_of_adj (hW ⟨(x, y), hadj⟩ (by simp)))
          (ih fun d hd ↦ hW d (by simp [hd]))
      _ = ((Walk.cons hadj q).length : ℕ∞) := by simp [Nat.add_comm]

private lemma edist_le_reverse_walk_length {G : SimpleGraph V} {D : Digraph V} {u v : V}
    (W : G.Walk u v) (hW : ∀ d ∈ W.darts, D.Adj d.snd d.fst) :
    D.edist v u ≤ W.length := by
  simpa using edist_le_walk_length W.reverse fun d hd ↦
    hW d.symm ((Walk.mem_darts_reverse).mp hd)

private lemma notMem_support_tail_of_isPath {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hnp : ¬ p.Nil) : u ∉ p.support.tail := by
  have hnd := hp.support_nodup
  rw [← p.cons_support_tail hnp, List.nodup_cons, p.support_tail_of_not_nil hnp] at hnd
  exact hnd.1

private lemma exists_edge_getVert_of_mem_edges {G : SimpleGraph V} {u v : V} (W : G.Walk u v)
    {e : Sym2 V} (he : e ∈ W.edges) :
    ∃ i : ℕ, i < W.length ∧ e = s(W.getVert i, W.getVert (i + 1)) := by
  induction W with
  | nil => simp at he
  | @cons a b c hab q ih =>
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hq
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨i, hi, heq⟩ := ih hq
      exact ⟨i + 1, by simp [hi], by simpa using heq⟩

private lemma notMem_set_endpoint_of_mem_edges {G : SimpleGraph V} {S : Set V} {u v : V}
    {W : G.Walk u v} (hlen : 2 ≤ W.length)
    (hint : ∀ i : ℕ, 0 < i → i < W.length → W.getVert i ∉ S)
    {e : Sym2 V} (he : e ∈ W.edges) : ∃ z ∈ e, z ∉ S := by
  obtain ⟨i, hi, rfl⟩ := exists_edge_getVert_of_mem_edges W he
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · exact ⟨W.getVert 1, by simp, hint 1 (by omega) (by omega)⟩
  · exact ⟨W.getVert i, by simp, hint i hi_pos hi⟩

private lemma disjoint_spanningCoe_of_internal_notMem {G : SimpleGraph V} {H_cur : G.Subgraph}
    {u v : V} {W : G.Walk u v} (hlen : 2 ≤ W.length)
    (hint : ∀ i : ℕ, 0 < i → i < W.length → W.getVert i ∉ H_cur.verts) :
    ∀ x y : V, H_cur.spanningCoe.Adj x y → ¬ W.toSubgraph.spanningCoe.Adj x y := by
  intro x y hH hW
  rw [Subgraph.spanningCoe_adj] at hH hW
  rw [Walk.adj_toSubgraph_iff_mem_edges] at hW
  obtain ⟨z, hz, hz_not⟩ := notMem_set_endpoint_of_mem_edges hlen hint hW
  rcases Sym2.mem_iff.mp hz with rfl | rfl
  · exact hz_not (H_cur.edge_vert hH)
  · exact hz_not (H_cur.edge_vert hH.symm)

private def HasRecordedEar (G : SimpleGraph V) (A : Set V) (H_cur : G.Subgraph)
    (D_cur : Digraph V) (s : ℕ) (w : V) : Prop :=
  ∃ (a v b : V) (ear : G.Walk a b),
    IsAnchoredEar G A a v ear ∧
    (ear.length : ℕ∞) = minAnchoredEarLen G A a v ∧
    ear.length ≤ min (2 * s + 1) (etaParam G) ∧
    w ∈ ear.support ∧
    (∀ u ∈ ear.support, u ∈ H_cur.verts) ∧
    ((∀ d ∈ ear.darts, D_cur.Adj d.fst d.snd) ∨
      (∀ d ∈ ear.darts, D_cur.Adj d.snd d.fst))

private lemma hasRecordedEar_mono {G : SimpleGraph V} {A : Set V} {H₁ H₂ : G.Subgraph}
    {D₁ D₂ : Digraph V} {s : ℕ} {w : V} (hH : H₁ ≤ H₂) (hD : D₁ ≤ D₂)
    (hrec : HasRecordedEar G A H₁ D₁ s w) : HasRecordedEar G A H₂ D₂ s w := by
  obtain ⟨a, v, b, ear, h1, h2, h3, h4, h5, h6⟩ := hrec
  exact ⟨a, v, b, ear, h1, h2, h3, h4, fun u hu ↦ hH.1 (h5 u hu),
    h6.imp (fun hf d hd ↦ hD (hf d hd)) (fun hb d hd ↦ hD (hb d hd))⟩

private structure RoundState (G : SimpleGraph V) (H : G.Subgraph) (D₀ : Digraph V) (s : ℕ)
    (H_cur : G.Subgraph) (D_cur : Digraph V) : Prop where
  le_subgraph : H ≤ H_cur
  orient : D_cur.IsOrientationOf H_cur.spanningCoe
  le_digraph : D₀ ≤ D_cur
  covered_ears : ∀ w ∈ H_cur.verts, w ∉ H.verts → HasRecordedEar G H.verts H_cur D_cur s w

private lemma exists_shorter_side_of_recordedEar {G : SimpleGraph V} {A : Set V}
    {H_cur : G.Subgraph} {D_cur : Digraph V} {s : ℕ} {w : V}
    (hw_not : w ∉ A) (hrec : HasRecordedEar G A H_cur D_cur s w) :
    ∃ (c : V) (S_Q : G.Walk w c),
      c ∈ A ∧ 1 ≤ S_Q.length ∧ S_Q.IsPath ∧
      (S_Q.length : ℕ∞) = G.edistToSet w A ∧
      (∀ u ∈ S_Q.support, u ∈ H_cur.verts) ∧
      (∀ u ∈ S_Q.support, u ∈ A → u = c) ∧
      ((∀ d ∈ S_Q.darts, D_cur.Adj d.fst d.snd) ∨
        (∀ d ∈ S_Q.darts, D_cur.Adj d.snd d.fst)) := by
  obtain ⟨a_Q, v_Q, b_Q, Q, hQ, hQ_min, _, hwQ, hQ_sub, hQ_or⟩ := hrec
  obtain ⟨j, hQj, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hwQ
  have hQ_set := (isAnchoredEar_iff.mp hQ).1
  have ha_Q : a_Q ∈ A := (isSetEar_iff.mp hQ_set).1
  have hb_Q : b_Q ∈ A := (isSetEar_iff.mp hQ_set).2.1
  have hQ_int := (isSetEar_iff.mp hQ_set).2.2.2.2
  have hj1 : 1 ≤ j := by
    by_contra! hj0
    have : j = 0 := by omega
    subst this
    exact hw_not (by simpa [← hQj] using ha_Q)
  have hjlt : j < Q.length := by
    by_contra! hge
    have : j = Q.length := Nat.le_antisymm hj_le hge
    subst this
    exact hw_not (by simpa [← hQj] using hb_Q)
  have hprof := anchoredEar_profile hQ hQ_min hj1 hjlt
  rw [hQj] at hprof
  by_cases hside : j ≤ Q.length - j
  · let S_Q : G.Walk w a_Q := ((Q.take j).reverse).copy hQj rfl
    have hS_path : S_Q.IsPath := by
      rw [Walk.isPath_copy, Walk.isPath_reverse_iff]
      exact hQ_set.isPath_dropLast.take_of_take (by omega)
    have hS_len : S_Q.length = j := by
      simp [S_Q, Walk.length_reverse, Walk.take_length, Nat.min_eq_left hj_le]
    have hS_only : ∀ u ∈ S_Q.support, u ∈ A → u = a_Q := fun u hu huA ↦ by
      rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hu
      obtain ⟨m, hm_eq, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp hu
      have hm_le_j : m ≤ j := hm_le.trans (by simp [Walk.take_length, hj_le])
      rw [Walk.take_getVert Q j m, Nat.min_eq_right hm_le_j] at hm_eq
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simpa using hm_eq.symm
      · exact (hQ_int m hm_pos (by omega) (hm_eq ▸ huA)).elim
    have hS_or : (∀ d ∈ S_Q.darts, D_cur.Adj d.fst d.snd) ∨
        (∀ d ∈ S_Q.darts, D_cur.Adj d.snd d.fst) :=
      hQ_or.symm.imp
        (fun hb d hd ↦ hb d.symm ((Q.isSubwalk_take j).darts_subset (by simpa [S_Q] using hd)))
        (fun hf d hd ↦ hf d.symm ((Q.isSubwalk_take j).darts_subset (by simpa [S_Q] using hd)))
    exact ⟨a_Q, S_Q, ha_Q, by omega, hS_path, by rw [hprof, min_eq_left hside, hS_len],
      fun u hu ↦ hQ_sub u ((Q.isSubwalk_take j).support_subset (by simpa [S_Q] using hu)),
      hS_only, hS_or⟩
  · let S_Q : G.Walk w b_Q := (Q.drop j).copy hQj rfl
    have hS_path : S_Q.IsPath := by
      rw [Walk.isPath_copy]
      exact (isSetEar_isPath_tail hQ_set).drop_of_drop hj1
    have hS_len : S_Q.length = Q.length - j := by simp [S_Q, Walk.drop_length]
    have hS_only : ∀ u ∈ S_Q.support, u ∈ A → u = b_Q := fun u hu huA ↦ by
      rw [Walk.support_copy] at hu
      obtain ⟨m, hm_eq, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp hu
      have hm_le' : m ≤ Q.length - j := by simpa [Walk.drop_length] using hm_le
      rw [Walk.drop_getVert] at hm_eq
      rcases eq_or_lt_of_le (show j + m ≤ Q.length by omega) with hlen | hlt
      · simpa [hlen] using hm_eq.symm
      · exact (hQ_int (j + m) (by omega) hlt (hm_eq ▸ huA)).elim
    have hS_or : (∀ d ∈ S_Q.darts, D_cur.Adj d.fst d.snd) ∨
        (∀ d ∈ S_Q.darts, D_cur.Adj d.snd d.fst) :=
      hQ_or.imp
        (fun hf d hd ↦ hf d ((Q.isSubwalk_drop j).darts_subset (by simpa [S_Q] using hd)))
        (fun hb d hd ↦ hb d ((Q.isSubwalk_drop j).darts_subset (by simpa [S_Q] using hd)))
    exact ⟨b_Q, S_Q, hb_Q, by omega, hS_path,
      by rw [hprof, min_eq_right (le_of_not_ge hside), hS_len],
      fun u hu ↦ hQ_sub u ((Q.isSubwalk_drop j).support_subset (by simpa [S_Q] using hu)),
      hS_only, hS_or⟩

private lemma isAnchoredEar_append_prefix_shorterSide {G : SimpleGraph V} {A : Set V}
    {H_cur : G.Subgraph} {a v w c : V} (ha : a ∈ A) (hv : v ∉ A) (hc : c ∈ A) (hw : w ∉ A)
    {P₁ : G.Walk a w} (hP₁_path : P₁.IsPath) (hP₁_len : 2 ≤ P₁.length)
    (hP₁_gv1 : P₁.getVert 1 = v)
    (hP₁_intA : ∀ i : ℕ, 0 < i → i < P₁.length → P₁.getVert i ∉ A)
    (hP₁_intH : ∀ i : ℕ, 0 < i → i < P₁.length → P₁.getVert i ∉ H_cur.verts)
    {S_Q : G.Walk w c} (hSQ_path : S_Q.IsPath) (hSQ_len : 1 ≤ S_Q.length)
    (hSQ_sub : ∀ u ∈ S_Q.support, u ∈ H_cur.verts)
    (hSQ_only : ∀ u ∈ S_Q.support, u ∈ A → u = c) :
    IsAnchoredEar G A a v (P₁.append S_Q) := by
  have hP₁_not_nil : ¬ P₁.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have hSQ_not_nil : ¬ S_Q.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have hdisj_edges : P₁.edges.Disjoint S_Q.edges := by
    rw [List.disjoint_left]
    intro e heP heS
    obtain ⟨z, hz, hz_not⟩ := notMem_set_endpoint_of_mem_edges hP₁_len hP₁_intH heP
    exact hz_not (hSQ_sub z (S_Q.mem_support_of_mem_edges heS hz))
  have happ_trail : (P₁.append S_Q).IsTrail :=
    (Walk.isTrail_append P₁ S_Q).mpr ⟨hP₁_path.isTrail, hSQ_path.isTrail, hdisj_edges⟩
  have hdisj_tail : P₁.support.tail.Disjoint S_Q.support.tail := by
    rw [List.disjoint_left]
    intro z hzP hzS
    have hza : z ≠ a := fun heq ↦ notMem_support_tail_of_isPath hP₁_path hP₁_not_nil (heq ▸ hzP)
    obtain ⟨i, hi_eq, hi_le⟩ :=
      Walk.mem_support_iff_exists_getVert.mp (List.mem_of_mem_tail hzP)
    have hi_pos : 0 < i := by
      by_contra! hi0
      have : i = 0 := by omega
      subst this
      exact hza (by simpa using hi_eq.symm)
    rcases lt_or_eq_of_le hi_le with hilt | hieq
    · exact hP₁_intH i hi_pos hilt (hi_eq ▸ hSQ_sub z (List.mem_of_mem_tail hzS))
    · have hzw : z = w := by simpa [hieq] using hi_eq.symm
      exact notMem_support_tail_of_isPath hSQ_path hSQ_not_nil (hzw ▸ hzS)
  have htail_nodup : (P₁.append S_Q).support.tail.Nodup := by
    rw [Walk.tail_support_append, List.nodup_append']
    exact ⟨hP₁_path.support_nodup.tail, hSQ_path.support_nodup.tail, hdisj_tail⟩
  rw [isAnchoredEar_iff, isSetEar_iff]
  refine ⟨⟨ha, hc, fun hac ↦ ?_, fun hac ↦ ?_, fun i hi0 hilt ↦ ?_⟩, hv, ?_⟩
  · subst hac
    rw [Walk.copy_rfl_rfl, Walk.isCycle_def]
    refine ⟨happ_trail, fun heq ↦ ?_, htail_nodup⟩
    have hlen := congrArg Walk.length heq
    rw [Walk.length_append, Walk.length_nil] at hlen
    omega
  · rw [Walk.isPath_append]
    refine ⟨hP₁_path, hSQ_path.tail, List.disjoint_left.mpr fun z hzP hzS ↦ ?_⟩
    rcases eq_or_ne z a with rfl | hza
    · exact hac (hSQ_only z (List.mem_of_mem_tail hzS) ha)
    · rw [← P₁.cons_support_tail hP₁_not_nil, List.mem_cons] at hzP
      have hz_tail : z ∈ P₁.support.tail := by
        rw [← P₁.support_tail_of_not_nil hP₁_not_nil]
        exact hzP.resolve_left hza
      exact List.disjoint_left.mp hdisj_tail hz_tail hzS
  · rw [Walk.getVert_append]
    split_ifs with hiP
    · exact hP₁_intA i hi0 hiP
    · have hik : i - P₁.length < S_Q.length := by
        rw [Walk.length_append] at hilt
        omega
      rcases Nat.eq_zero_or_pos (i - P₁.length) with h0 | hpos
      · simpa [show i = P₁.length by omega] using hw
      · intro hmem
        have heqc : S_Q.getVert (i - P₁.length) = c :=
          hSQ_only _ (Walk.getVert_mem_support S_Q (i - P₁.length)) hmem
        have hlen_eq : i - P₁.length = S_Q.length :=
          (hSQ_path.getVert_eq_end_iff hik.le).mp heqc
        omega
  · rw [Walk.getVert_append, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 1 < P₁.length) h]
    exact hP₁_gv1

private lemma exists_round_step [Finite V] {G : SimpleGraph V} (hbr : G.IsEdgeConnected 2)
    {H : G.Subgraph} {D₀ : Digraph V} {s : ℕ} (hdom : G.IsStepDominatingSet s H.verts)
    {H_cur : G.Subgraph} {D_cur : Digraph V} (hst : RoundState G H D₀ s H_cur D_cur)
    {a v : V} (ha : a ∈ H.verts) (hav : G.Adj a v) (hv_not : v ∉ H_cur.verts) :
    ∃ (H_new : G.Subgraph) (D_new : Digraph V),
      H_cur.verts ⊆ H_new.verts ∧ v ∈ H_new.verts ∧ RoundState G H D₀ s H_new D_new := by
  classical
  have hv_not_H : v ∉ H.verts := fun hvH ↦ hv_not (hst.le_subgraph.1 hvH)
  obtain ⟨b, P, hP, hP_min⟩ := exists_minAnchoredEar hbr ha hv_not_H hav
  obtain ⟨_, _, hP_le_min⟩ := anchoredEar_length_le_min hbr hdom hP hP_min
  have hP_set := (isAnchoredEar_iff.mp hP).1
  have hP_2le : 2 ≤ P.length := hP.two_le_length
  have hP_gv1 : P.getVert 1 = v := (isAnchoredEar_iff.mp hP).2.2
  have hP_intA := (isSetEar_iff.mp hP_set).2.2.2.2
  by_cases hcov : ∃ i : ℕ, 0 < i ∧ i < P.length ∧ P.getVert i ∈ H_cur.verts
  · let k : ℕ := Nat.find hcov
    have hk_spec := Nat.find_spec hcov
    have hk_pos : 0 < k := hk_spec.1
    have hk_lt : k < P.length := hk_spec.2.1
    have hw_Hcur : P.getVert k ∈ H_cur.verts := hk_spec.2.2
    have hk_min : ∀ m : ℕ, 0 < m → m < k → P.getVert m ∉ H_cur.verts := fun m hm0 hmlt hm ↦
      Nat.find_min hcov hmlt ⟨hm0, hmlt.trans hk_lt, hm⟩
    have hk_ne1 : k ≠ 1 := fun h1 ↦ hv_not (hP_gv1 ▸ h1 ▸ hw_Hcur)
    let w : V := P.getVert k
    have hw_not_H : w ∉ H.verts := hP_intA k hk_pos hk_lt
    obtain ⟨c, S_Q, hc, hSQ_pos, hSQ_path, hSQ_ed, hSQ_sub, hSQ_only, hSQ_or⟩ :=
      exists_shorter_side_of_recordedEar hw_not_H (hst.covered_ears w hw_Hcur hw_not_H)
    let P₁ : G.Walk a w := P.take k
    have hP₁_len : P₁.length = k := by simp [P₁, Walk.take_length, Nat.min_eq_left hk_lt.le]
    have hP₁_path : P₁.IsPath := hP_set.isPath_dropLast.take_of_take (by omega)
    have hP₁_gv1 : P₁.getVert 1 = v := by
      simp [P₁, Walk.take_getVert, Nat.min_eq_right (by omega : 1 ≤ k), hP_gv1]
    have hP₁_intA : ∀ i : ℕ, 0 < i → i < P₁.length → P₁.getVert i ∉ H.verts :=
      fun i hi0 hilt ↦ by
        rw [hP₁_len] at hilt
        simpa [P₁, Walk.take_getVert, Nat.min_eq_right hilt.le] using
          hP_intA i hi0 (hilt.trans hk_lt)
    have hP₁_intH : ∀ i : ℕ, 0 < i → i < P₁.length → P₁.getVert i ∉ H_cur.verts :=
      fun i hi0 hilt ↦ by
        rw [hP₁_len] at hilt
        simpa [P₁, Walk.take_getVert, Nat.min_eq_right hilt.le] using hk_min i hi0 hilt
    let P' : G.Walk a c := P₁.append S_Q
    have hP'_ear : IsAnchoredEar G H.verts a v P' :=
      isAnchoredEar_append_prefix_shorterSide ha hv_not_H hc hw_not_H hP₁_path
        (by omega) hP₁_gv1 hP₁_intA hP₁_intH hSQ_path hSQ_pos hSQ_sub hSQ_only
    have hSQ_le_drop : S_Q.length ≤ (P.drop k).length := by
      have hb_H : b ∈ H.verts := (isSetEar_iff.mp hP_set).2.1
      have hed : (S_Q.length : ℕ∞) ≤ ((P.drop k).length : ℕ∞) :=
        hSQ_ed.le.trans ((edistToSet_le_of_mem hb_H).trans (P.drop k).edist_le)
      exact Nat.cast_le.mp hed
    have hP'_len_eq : P'.length = P.length := by
      have hdrop : (P.drop k).length = P.length - k := Walk.drop_length P k
      have hle : P'.length ≤ P.length := by rw [Walk.length_append, hP₁_len]; omega
      exact Nat.le_antisymm hle (Nat.cast_le.mp (hP_min ▸ minAnchoredEarLen_le hP'_ear))
    have hP'_min : (P'.length : ℕ∞) = minAnchoredEarLen G H.verts a v := hP'_len_eq ▸ hP_min
    have hP'_le_min : P'.length ≤ min (2 * s + 1) (etaParam G) := hP'_len_eq ▸ hP_le_min
    have hdisj : ∀ x y : V, H_cur.spanningCoe.Adj x y → ¬ P₁.toSubgraph.spanningCoe.Adj x y :=
      disjoint_spanningCoe_of_internal_notMem (by omega) hP₁_intH
    let H_new : G.Subgraph := H_cur ⊔ P₁.toSubgraph
    have hv_in_Hnew : v ∈ H_new.verts := Or.inr (P₁.mem_verts_toSubgraph.mpr
      (hP₁_gv1 ▸ Walk.getVert_mem_support P₁ 1))
    have hP'_supp : ∀ u ∈ P'.support, u ∈ H_new.verts := fun u hu ↦ by
      rw [Walk.mem_support_append_iff] at hu
      exact hu.elim (fun huP ↦ Or.inr (P₁.mem_verts_toSubgraph.mpr huP))
        (fun huS ↦ Or.inl (hSQ_sub u huS))
    have hex_D : ∃ D_new : Digraph V, D_new.IsOrientationOf H_new.spanningCoe ∧ D_cur ≤ D_new ∧
        ((∀ d ∈ P'.darts, D_new.Adj d.fst d.snd) ∨
          (∀ d ∈ P'.darts, D_new.Adj d.snd d.fst)) := by
      rcases hSQ_or with hf | hb_dir
      · refine ⟨D_cur ⊔ trailDigraph P₁, ?_, le_sup_left, .inl fun d hd ↦ ?_⟩
        · rw [Subgraph.sup_spanningCoe]
          exact isOrientationOf_sup_of_disjoint hst.orient
            (isOrientationOf_trailDigraph hP₁_path.isTrail) hdisj
        · rw [Walk.darts_append, List.mem_append] at hd
          exact hd.elim (fun hd1 ↦ Or.inr ⟨d.adj, hd1⟩) (fun hd2 ↦ Or.inl (hf d hd2))
      · refine ⟨D_cur ⊔ trailDigraph P₁.reverse, ?_, le_sup_left, .inr fun d hd ↦ ?_⟩
        · rw [Subgraph.sup_spanningCoe, ← Walk.toSubgraph_reverse P₁]
          exact isOrientationOf_sup_of_disjoint hst.orient
            (isOrientationOf_trailDigraph hP₁_path.isTrail.reverse)
            (by simpa [Walk.toSubgraph_reverse] using hdisj)
        · rw [Walk.darts_append, List.mem_append] at hd
          rcases hd with hd1 | hd2
          · exact Or.inr ⟨d.adj.symm, by rw [Walk.mem_darts_reverse]; simpa using hd1⟩
          · exact Or.inl (hb_dir d hd2)
    obtain ⟨D_new, hD_new_or, hD_le, hP'_dir⟩ := hex_D
    refine ⟨H_new, D_new, Set.subset_union_left, hv_in_Hnew,
      hst.le_subgraph.trans le_sup_left, hD_new_or, hst.le_digraph.trans hD_le, ?_⟩
    intro u hu_in hu_notH
    by_cases hu_Hcur : u ∈ H_cur.verts
    · exact hasRecordedEar_mono le_sup_left hD_le (hst.covered_ears u hu_Hcur hu_notH)
    · have hu_P₁ : u ∈ P₁.support := P₁.mem_verts_toSubgraph.mp (hu_in.resolve_left hu_Hcur)
      exact ⟨a, v, c, P', hP'_ear, hP'_min, hP'_le_min,
        Walk.support_subset_support_append_left P₁ S_Q hu_P₁, hP'_supp, hP'_dir⟩
  · push Not at hcov
    have hdisj : ∀ x y : V, H_cur.spanningCoe.Adj x y → ¬ P.toSubgraph.spanningCoe.Adj x y :=
      disjoint_spanningCoe_of_internal_notMem hP_2le hcov
    let H_new : G.Subgraph := H_cur ⊔ P.toSubgraph
    let D_new : Digraph V := D_cur ⊔ trailDigraph P
    have hD_new_or : D_new.IsOrientationOf H_new.spanningCoe := by
      rw [Subgraph.sup_spanningCoe]
      exact isOrientationOf_sup_of_disjoint hst.orient
        (isOrientationOf_trailDigraph hP_set.isTrail) hdisj
    have hv_in_Hnew : v ∈ H_new.verts := Or.inr (P.mem_verts_toSubgraph.mpr
      (hP_gv1 ▸ Walk.getVert_mem_support P 1))
    refine ⟨H_new, D_new, Set.subset_union_left, hv_in_Hnew,
      hst.le_subgraph.trans le_sup_left, hD_new_or, hst.le_digraph.trans le_sup_left, ?_⟩
    intro u hu_in hu_notH
    by_cases hu_Hcur : u ∈ H_cur.verts
    · exact hasRecordedEar_mono le_sup_left le_sup_left (hst.covered_ears u hu_Hcur hu_notH)
    · have hu_P : u ∈ P.support := P.mem_verts_toSubgraph.mp (hu_in.resolve_left hu_Hcur)
      exact ⟨a, v, b, P, hP, hP_min, hP_le_min, hu_P,
        fun z hz ↦ Or.inr (P.mem_verts_toSubgraph.mpr hz),
        .inl fun d hd ↦ Or.inr ⟨d.adj, hd⟩⟩

private lemma stepDominatingSet_sub_one_of_neighbors_mem {G : SimpleGraph V} {H H' : G.Subgraph}
    {s : ℕ} (hle : H ≤ H') (hdom : G.IsStepDominatingSet s H.verts)
    (hnb : ∀ v : V, (∃ a ∈ H.verts, G.Adj a v) → v ∈ H'.verts) :
    G.IsStepDominatingSet (s - 1) H'.verts := by
  rw [isStepDominatingSet_iff] at hdom ⊢
  intro z
  by_cases hzH : z ∈ H.verts
  · exact (edistToSet_le_of_mem (hle.1 hzH)).trans (by simp)
  · have hz_ne_top : G.edistToSet z H.verts ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top s) (hdom z)
    obtain ⟨h₀, hh₀, heq⟩ := exists_mem_edist_eq_edistToSet hz_ne_top
    have hz_le : G.edist z h₀ ≤ (s : ℕ∞) := heq.trans_le (hdom z)
    obtain ⟨k, hk⟩ :=
      ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top s) hz_le)
    have hks : k ≤ s := Nat.cast_le.mp (hk.trans_le hz_le)
    obtain ⟨W, hW_len⟩ := exists_walk_of_edist_eq_coe hk.symm
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact absurd ((edist_eq_zero_iff.mp hk.symm) ▸ hh₀) hzH
    · have hnp : ¬ W.Nil := Walk.not_nil_iff_lt_length.mpr (hW_len ▸ hk_pos)
      have hpen_mem : W.penultimate ∈ H'.verts :=
        hnb W.penultimate ⟨h₀, hh₀, (W.adj_penultimate hnp).symm⟩
      have hdl_len : W.dropLast.length ≤ s - 1 := by
        rw [Walk.length_dropLast, hW_len]
        omega
      exact (edistToSet_le_of_mem hpen_mem).trans
        (W.dropLast.edist_le.trans (Nat.cast_le.mpr hdl_len))

private lemma reach_bounds_of_hasRecordedEar {G : SimpleGraph V} {H H' : G.Subgraph}
    {D_end : Digraph V} (hle : H ≤ H') (hD_or : D_end.IsOrientationOf H'.spanningCoe)
    {s : ℕ} {w : H'.verts} (hwH : w.1 ∉ H.verts)
    (hrec : HasRecordedEar G H.verts H' D_end s w.1) :
    let D' := D_end.induce H'.verts
    (∃ a : H.verts, D'.edist ⟨a.1, hle.1 a.2⟩ w ≤ (min (2 * s) (etaParam G - 1) : ℕ)) ∧
    (∃ b : H.verts, D'.edist w ⟨b.1, hle.1 b.2⟩ ≤ (min (2 * s) (etaParam G - 1) : ℕ)) := by
  intro D'
  obtain ⟨a, v₀, b, Q, hQ, _, hQ_len, hwQ, _, hQ_or⟩ := hrec
  obtain ⟨j, hQj, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hwQ
  have hQ_set := (isAnchoredEar_iff.mp hQ).1
  have ha_H : a ∈ H.verts := (isSetEar_iff.mp hQ_set).1
  have hb_H : b ∈ H.verts := (isSetEar_iff.mp hQ_set).2.1
  have hj1 : 1 ≤ j := by
    by_contra! hj0
    have : j = 0 := by omega
    subst this
    exact hwH (by simpa [← hQj] using ha_H)
  have hjlt : j < Q.length := by
    by_contra! hge
    have : j = Q.length := Nat.le_antisymm hj_le hge
    subst this
    exact hwH (by simpa [← hQj] using hb_H)
  have hj_bound : j ≤ min (2 * s) (etaParam G - 1) := by
    have : j < min (2 * s + 1) (etaParam G) := lt_of_lt_of_le hjlt hQ_len
    exact le_min (by omega) (by omega)
  have hrem_bound : Q.length - j ≤ min (2 * s) (etaParam G - 1) := by
    have : Q.length - 1 ≤ min (2 * s) (etaParam G - 1) := by omega
    omega
  let Q₁ : G.Walk a w.1 := (Q.take j).copy rfl hQj
  let Q₂ : G.Walk w.1 b := (Q.drop j).copy hQj rfl
  have hQ₁_len : Q₁.length = j := by simp [Q₁, Walk.take_length, Nat.min_eq_left hj_le]
  have hQ₂_len : Q₂.length = Q.length - j := by simp [Q₂, Walk.drop_length]
  have hed_eq : ∀ x : H.verts,
      D'.edist ⟨x.1, hle.1 x.2⟩ w = D_end.edist x.1 w.1 ∧
      D'.edist w ⟨x.1, hle.1 x.2⟩ = D_end.edist w.1 x.1 := fun x ↦
    ⟨edist_induce_eq_of_isOrientationOf_spanningCoe H' hD_or ⟨x.1, hle.1 x.2⟩ w,
     edist_induce_eq_of_isOrientationOf_spanningCoe H' hD_or w ⟨x.1, hle.1 x.2⟩⟩
  rcases hQ_or with hfw | hbw
  · have haw : D_end.edist a w.1 ≤ j := by
      have h1 := edist_le_walk_length Q₁ fun d hd ↦
        hfw d ((Q.isSubwalk_take j).darts_subset (by simpa [Q₁] using hd))
      rwa [hQ₁_len] at h1
    have hwb : D_end.edist w.1 b ≤ Q.length - j := by
      have h2 := edist_le_walk_length Q₂ fun d hd ↦
        hfw d ((Q.isSubwalk_drop j).darts_subset (by simpa [Q₂] using hd))
      rwa [hQ₂_len] at h2
    exact ⟨⟨⟨a, ha_H⟩, (hed_eq ⟨a, ha_H⟩).1.symm ▸ haw.trans (Nat.cast_le.mpr hj_bound)⟩,
      ⟨⟨b, hb_H⟩, (hed_eq ⟨b, hb_H⟩).2.symm ▸ hwb.trans (Nat.cast_le.mpr hrem_bound)⟩⟩
  · have hbw' : D_end.edist b w.1 ≤ Q.length - j := by
      have h1 := edist_le_reverse_walk_length Q₂ fun d hd ↦
        hbw d ((Q.isSubwalk_drop j).darts_subset (by simpa [Q₂] using hd))
      rwa [hQ₂_len] at h1
    have hwa : D_end.edist w.1 a ≤ j := by
      have h2 := edist_le_reverse_walk_length Q₁ fun d hd ↦
        hbw d ((Q.isSubwalk_take j).darts_subset (by simpa [Q₁] using hd))
      rwa [hQ₁_len] at h2
    exact ⟨⟨⟨b, hb_H⟩, (hed_eq ⟨b, hb_H⟩).1.symm ▸ hbw'.trans (Nat.cast_le.mpr hrem_bound)⟩,
      ⟨⟨a, ha_H⟩, (hed_eq ⟨a, ha_H⟩).2.symm ▸ hwa.trans (Nat.cast_le.mpr hj_bound)⟩⟩

/-- **Single-round ear extension**: given a finite `2`-edge-connected graph `G`, an
`s`-step dominating subgraph `H`, and any orientation `D_H` of `H.coe`, we can extend `(H, D_H)`
to `(H', D')` so that `H'.verts` is `(s - 1)`-step dominating and every vertex of `H'` can reach
and be reached from `H.verts` in `D'` within `min (2 * s) (etaParam G - 1)` steps. -/
theorem exists_round_ear_extension [Finite V] {G : SimpleGraph V} (hbr : G.IsEdgeConnected 2)
    {H : G.Subgraph} (s : ℕ)
    (hH_dom : G.IsStepDominatingSet s H.verts)
    {D_H : Digraph H.verts} (hDH_or : D_H.IsOrientationOf H.coe) :
    ∃ (H' : G.Subgraph) (hle : H ≤ H') (D' : Digraph H'.verts),
      D'.IsOrientationOf H'.coe ∧
      (∀ ⦃u v : H.verts⦄, D_H.Adj u v → D'.Adj ⟨u.1, hle.1 u.2⟩ ⟨v.1, hle.1 v.2⟩) ∧
      G.IsStepDominatingSet (s - 1) H'.verts ∧
      ∀ w : H'.verts,
        (∃ a : H.verts,
          D'.edist ⟨a.1, hle.1 a.2⟩ w ≤ (min (2 * s) (etaParam G - 1) : ℕ)) ∧
        (∃ b : H.verts,
          D'.edist w ⟨b.1, hle.1 b.2⟩ ≤ (min (2 * s) (etaParam G - 1) : ℕ)) := by
  classical
  let D₀ : Digraph V := pushSubgraphDigraph H D_H
  have hD₀_or : D₀.IsOrientationOf H.spanningCoe := isOrientationOf_pushSubgraphDigraph H hDH_or
  have hst₀ : RoundState G H D₀ s H D₀ :=
    ⟨le_rfl, hD₀_or, le_rfl, fun w hw hw_not ↦ (hw_not hw).elim⟩
  have hloop : ∀ (m : ℕ) (H_cur : G.Subgraph) (D_cur : Digraph V),
      RoundState G H D₀ s H_cur D_cur → H_cur.vertsᶜ.ncard ≤ m →
      ∃ (H' : G.Subgraph) (D_end : Digraph V), RoundState G H D₀ s H' D_end ∧
        ∀ v : V, (∃ a ∈ H.verts, G.Adj a v) → v ∈ H'.verts := by
    intro m
    induction m with
    | zero =>
      intro H_cur D_cur hst hm
      have hemp : H_cur.vertsᶜ = ∅ :=
        (Set.ncard_eq_zero (s := H_cur.vertsᶜ) (Set.toFinite _)).mp (Nat.le_zero.mp hm)
      exact ⟨H_cur, D_cur, hst, fun v _ ↦ by
        by_contra hv
        exact (Set.ext_iff.mp hemp v).mp hv⟩
    | succ m ih =>
      intro H_cur D_cur hst hm
      by_cases hex : ∃ v : V, (∃ a ∈ H.verts, G.Adj a v) ∧ v ∉ H_cur.verts
      · obtain ⟨v, ⟨a, ha, hav⟩, hv_not⟩ := hex
        obtain ⟨H_new, D_new, hsub, hv_in, hst_new⟩ :=
          exists_round_step hbr hH_dom hst ha hav hv_not
        have hlt : H_new.vertsᶜ.ncard < H_cur.vertsᶜ.ncard := Set.ncard_lt_ncard
          ⟨Set.compl_subset_compl.mpr hsub, fun h ↦ (h hv_not) hv_in⟩ (Set.toFinite _)
        exact ih H_new D_new hst_new (by omega)
      · push Not at hex
        exact ⟨H_cur, D_cur, hst, hex⟩
  obtain ⟨H', D_end, hst_end, hnb⟩ := hloop H.vertsᶜ.ncard H D₀ hst₀ le_rfl
  let D' : Digraph H'.verts := D_end.induce H'.verts
  have hD'_or : D'.IsOrientationOf H'.coe :=
    isOrientationOf_induce_of_spanningCoe H' hst_end.orient
  have hle : H ≤ H' := hst_end.le_subgraph
  have hext : ∀ ⦃u v : H.verts⦄, D_H.Adj u v → D'.Adj ⟨u.1, hle.1 u.2⟩ ⟨v.1, hle.1 v.2⟩ :=
    fun _ _ hadj ↦ Digraph.induce_adj.mpr (hst_end.le_digraph ⟨_, _, hadj⟩)
  have hdom' : G.IsStepDominatingSet (s - 1) H'.verts :=
    stepDominatingSet_sub_one_of_neighbors_mem hle hH_dom hnb
  refine ⟨H', hle, D', hD'_or, hext, hdom', fun w ↦ ?_⟩
  by_cases hwH : w.1 ∈ H.verts
  · refine ⟨⟨⟨w.1, hwH⟩, ?_⟩, ⟨⟨w.1, hwH⟩, ?_⟩⟩ <;> simp
  · exact reach_bounds_of_hasRecordedEar hle hst_end.orient hwH
      (hst_end.covered_ears w.1 w.2 hwH)

private lemma exists_orientation_extends_reach_sum [Finite V] {G : SimpleGraph V}
    (hbr : G.IsEdgeConnected 2) (r : ℕ) :
    ∀ {H : G.Subgraph}, G.IsStepDominatingSet r H.verts →
      ∀ {D_H : Digraph H.verts}, D_H.IsOrientationOf H.coe →
      ∃ D : Digraph V, D.IsOrientationOf G ∧ D.ExtendsSubgraphOrientation H D_H ∧
        ∀ x : V,
          (∃ a : H.verts,
            D.edist a.1 x ≤ (∑ i ∈ Finset.Icc 1 r, min (2 * i) (etaParam G - 1) : ℕ)) ∧
          (∃ b : H.verts,
            D.edist x b.1 ≤ (∑ i ∈ Finset.Icc 1 r, min (2 * i) (etaParam G - 1) : ℕ)) := by
  induction r with
  | zero =>
    intro H hH_dom D_H hDH_or
    obtain ⟨D, hD_or, hext⟩ := H.exists_isOrientationOf_extends hDH_or
    have huniv : H.verts = Set.univ := (isStepDominatingSet_zero_iff G H.verts).mp hH_dom
    refine ⟨D, hD_or, hext, fun x ↦ ?_⟩
    have hx : x ∈ H.verts := huniv ▸ Set.mem_univ x
    exact ⟨⟨⟨x, hx⟩, by simp⟩, ⟨⟨x, hx⟩, by simp⟩⟩
  | succ r ih =>
    intro H hH_dom D_H hDH_or
    obtain ⟨H', hle, D', hD'_or, hext₁, hdom', hreach'⟩ :=
      exists_round_ear_extension hbr (r + 1) hH_dom hDH_or
    obtain ⟨D, hD_or, hext₂, hreach⟩ := ih (by simpa using hdom') hD'_or
    refine ⟨D, hD_or, hext₂.trans_inclusion hle hext₁, fun x ↦ ?_⟩
    obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := hreach x
    obtain ⟨⟨a, ha⟩, _⟩ := hreach' a'
    obtain ⟨_, ⟨b₂, hb₂⟩⟩ := hreach' b'
    have hsum :
        ∑ i ∈ Finset.Icc 1 (r + 1), min (2 * i) (etaParam G - 1) =
          (∑ i ∈ Finset.Icc 1 r, min (2 * i) (etaParam G - 1)) +
            min (2 * (r + 1)) (etaParam G - 1) := by
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos r)]
    refine ⟨⟨a, ?_⟩, ⟨b₂, ?_⟩⟩
    · calc
        D.edist a.1 x ≤ D.edist a.1 a'.1 + D.edist a'.1 x := D.edist_triangle a.1 a'.1 x
        _ ≤ D'.edist ⟨a.1, hle.1 a.2⟩ a' + D.edist a'.1 x :=
            add_le_add (hext₂.edist_le ⟨a.1, hle.1 a.2⟩ a') le_rfl
        _ ≤ (min (2 * (r + 1)) (etaParam G - 1) : ℕ) +
              (∑ i ∈ Finset.Icc 1 r, min (2 * i) (etaParam G - 1) : ℕ) := add_le_add ha ha'
        _ = (∑ i ∈ Finset.Icc 1 (r + 1), min (2 * i) (etaParam G - 1) : ℕ) := by
            rw [hsum, add_comm, ← Nat.cast_add]
    · calc
        D.edist x b₂.1 ≤ D.edist x b'.1 + D.edist b'.1 b₂.1 := D.edist_triangle x b'.1 b₂.1
        _ ≤ D.edist x b'.1 + D'.edist b' ⟨b₂.1, hle.1 b₂.2⟩ :=
            add_le_add le_rfl (hext₂.edist_le b' ⟨b₂.1, hle.1 b₂.2⟩)
        _ ≤ (∑ i ∈ Finset.Icc 1 r, min (2 * i) (etaParam G - 1) : ℕ) +
              (min (2 * (r + 1)) (etaParam G - 1) : ℕ) := add_le_add hb' hb₂
        _ = (∑ i ∈ Finset.Icc 1 (r + 1), min (2 * i) (etaParam G - 1) : ℕ) := by
            rw [hsum, ← Nat.cast_add]

/-- **Orientation-preserving ear extension** (`lem:ear-extension`): in a finite
`2`-edge-connected graph `G`, every strong orientation `D_H` of a `t`-step dominating subgraph `H`
extends to a strong orientation `D` of `G` with
`D.diam ≤ D_H.diam + 2 * ∑ i ∈ Icc 1 t, min (2 * i) (etaParam G - 1)` and
`D.diam ≤ D_H.diam + 2 * t * (t + 1)`.
-/
theorem ear_extension {V : Type*} [Finite V] {G : SimpleGraph V}
    (hbr : G.IsEdgeConnected 2) {H : G.Subgraph} (t : ℕ)
    (hH_dom : G.IsStepDominatingSet t H.verts)
    {D_H : Digraph H.verts} (hDH_or : D_H.IsOrientationOf H.coe)
    (hDH_sc : D_H.IsStronglyConnected) :
    ∃ D : Digraph V, D.IsOrientationOf G ∧ D.IsStronglyConnected ∧
      D.ExtendsSubgraphOrientation H D_H ∧
      D.diam ≤ D_H.diam + 2 * ∑ i ∈ Finset.Icc 1 t, min (2 * i) (etaParam G - 1) ∧
      D.diam ≤ D_H.diam + 2 * t * (t + 1) := by
  obtain ⟨D, hD_or, hext, hreach⟩ :=
    exists_orientation_extends_reach_sum hbr t hH_dom hDH_or
  let S : ℕ := ∑ i ∈ Finset.Icc 1 t, min (2 * i) (etaParam G - 1)
  have hediam : D.ediam ≤ ((D_H.diam + 2 * S : ℕ) : ℕ∞) := by
    rw [Digraph.ediam_le_iff]
    intro u v
    obtain ⟨_, ⟨b, hub⟩⟩ := hreach u
    obtain ⟨⟨a, hav⟩, _⟩ := hreach v
    have hba : D.edist b.1 a.1 ≤ (D_H.diam : ℕ∞) :=
      (hext.edist_le b a).trans
        (D_H.edist_le_ediam.trans_eq hDH_sc.natCast_diam_eq_ediam.symm)
    calc
      D.edist u v ≤ D.edist u b.1 + (D.edist b.1 a.1 + D.edist a.1 v) :=
        (D.edist_triangle u b.1 v).trans (add_le_add le_rfl (D.edist_triangle b.1 a.1 v))
      _ ≤ (S : ℕ∞) + ((D_H.diam : ℕ∞) + (S : ℕ∞)) :=
        add_le_add hub (add_le_add hba hav)
      _ = ((D_H.diam + 2 * S : ℕ) : ℕ∞) := by norm_cast; omega
  have hD_sc : D.IsStronglyConnected :=
    Digraph.isStronglyConnected_iff_ediam_ne_top.mpr
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hediam)
  have hD_diam : D.diam ≤ D_H.diam + 2 * S := by
    rw [← Nat.cast_le (α := ℕ∞), hD_sc.natCast_diam_eq_ediam]
    exact hediam
  have hquad : D.diam ≤ D_H.diam + 2 * t * (t + 1) :=
    hD_diam.trans (Nat.add_le_add_left (two_mul_sum_min_le t (etaParam G - 1)) D_H.diam)
  exact ⟨D, hD_or, hD_sc, hext, hD_diam, hquad⟩

end RoundAndMultiRoundExtension

end Papers.arxiv_2610_04660

end
