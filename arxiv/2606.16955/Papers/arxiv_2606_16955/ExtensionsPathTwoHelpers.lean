module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matías Azócar Carvajal, Ayush Basu,
   Christian Reiher, Vojtěch Rödl, Giovanne Santos, Mathias Schacht, "Canonical Ramsey theorem
   for graphs with clean intersections", arXiv:2606.16955, https://arxiv.org/abs/2606.16955.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16955.ExtensionsDistanceHelpers

/-!
# Odd-Cycle Reduction Helpers for `P₂`-Attached Extensions

Parity-labeling reduction for odd closed walks in `B ⊔ F'` when `V(B) ∩ V(F') = {x, y, z}`
induces a `2`-edge path `x - y - z`, supporting `isConform_extend_P2` (`lem:extend-family`) in
Section 3.1 of `arXiv:2606.16955`.
-/

@[expose] public section

namespace Papers.arxiv_2606_16955

open SimpleGraph

private lemma path_not_mem_inter_stays_outside_right {V : Type*}
    {B F' : Subgraph (⊤ : SimpleGraph V)} {u v : (B ⊔ F').verts}
    (p : (B ⊔ F').coe.Walk u v) (hu : u.1 ∉ F'.verts)
    (hno : ∀ z ∈ p.support, z.1 ∉ B.verts ∩ F'.verts) :
    (∀ z ∈ p.support, z.1 ∉ F'.verts) ∧ (∀ d ∈ p.darts, B.Adj d.fst.1 d.snd.1) := by
  induction p with
  | nil =>
    exact ⟨fun z hz => by simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hu,
      fun d hd => by simp at hd⟩
  | @cons a w c hadj q ih =>
    have hw_not_inter : w.1 ∉ B.verts ∩ F'.verts := hno w (by simp)
    have haB_w : B.Adj a.1 w.1 := hadj.resolve_right (fun h => hu h.fst_mem)
    have hwF' : w.1 ∉ F'.verts := fun hwF => hw_not_inter ⟨haB_w.snd_mem, hwF⟩
    have ih' := ih hwF' fun z hz => hno z (by simp [hz])
    refine ⟨fun z hz => ?_, fun d hd => ?_⟩
    · rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact hu
      · exact ih'.1 z hz'
    · rw [Walk.darts_cons, List.mem_cons] at hd
      rcases hd with rfl | hd'
      · exact haB_w
      · exact ih'.2 d hd'

private lemma path_not_mem_inter_stays_outside_left {V : Type*}
    {B F' : Subgraph (⊤ : SimpleGraph V)} {u v : (B ⊔ F').verts}
    (p : (B ⊔ F').coe.Walk u v) (hu : u.1 ∉ B.verts)
    (hno : ∀ z ∈ p.support, z.1 ∉ B.verts ∩ F'.verts) :
    (∀ z ∈ p.support, z.1 ∉ B.verts) ∧ (∀ d ∈ p.darts, F'.Adj d.fst.1 d.snd.1) := by
  induction p with
  | nil =>
    exact ⟨fun z hz => by simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hu,
      fun d hd => by simp at hd⟩
  | @cons a w c hadj q ih =>
    have hw_not_inter : w.1 ∉ B.verts ∩ F'.verts := hno w (by simp)
    have haF'_w : F'.Adj a.1 w.1 := hadj.resolve_left (fun h => hu h.fst_mem)
    have hwB : w.1 ∉ B.verts := fun hwB => hw_not_inter ⟨hwB, haF'_w.snd_mem⟩
    have ih' := ih hwB fun z hz => hno z (by simp [hz])
    refine ⟨fun z hz => ?_, fun d hd => ?_⟩
    · rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact hu
      · exact ih'.1 z hz'
    · rw [Walk.darts_cons, List.mem_cons] at hd
      rcases hd with rfl | hd'
      · exact haF'_w
      · exact ih'.2 d hd'

private def p2Tag {V : Type*} [DecidableEq V] (x y v : V) : ℕ :=
  if v = x then 0 else if v = y then 1 else 2

private lemma p2CanonWalk {V : Type*} [DecidableEq V] {B F' : Subgraph (⊤ : SimpleGraph V)}
    {x y z : V} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hxyB : B.Adj x y) (hyzB : B.Adj y z) (hxyF' : F'.Adj x y) (hyzF' : F'.Adj y z)
    {u v : (B ⊔ F').verts} (hu : u.1 ∈ ({x, y, z} : Set V)) (hv : v.1 ∈ ({x, y, z} : Set V)) :
    ∃ q : (B ⊔ F').coe.Walk u v,
      q.length = Int.natAbs ((p2Tag x y u.1 : ℤ) - p2Tag x y v.1) ∧
      (∀ d ∈ q.darts, B.Adj d.fst.1 d.snd.1) ∧
      (∀ d ∈ q.darts, F'.Adj d.fst.1 d.snd.1) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  let vx : (B ⊔ F').verts := ⟨x, Or.inl hxyB.fst_mem⟩
  let vy : (B ⊔ F').verts := ⟨y, Or.inl hxyB.snd_mem⟩
  let vz : (B ⊔ F').verts := ⟨z, Or.inl hyzB.snd_mem⟩
  let exy : (B ⊔ F').coe.Adj vx vy := Or.inl hxyB
  let eyz : (B ⊔ F').coe.Adj vy vz := Or.inl hyzB
  rcases hu with hux | huy | huz <;> rcases hv with hvx | hvy | hvz
  · have huv : u = v := Subtype.ext (hux.trans hvx.symm)
    refine ⟨Walk.nil.copy rfl huv, by simp [p2Tag, hux, hvx], fun d hd => by simp at hd,
      fun d hd => by simp at hd⟩
  · refine ⟨exy.toWalk.copy (Subtype.ext hux.symm) (Subtype.ext hvy.symm), ?_, ?_, ?_⟩
    · simp [p2Tag, hux, hvy, hxy.symm]
    · intro d hd
      simp only [Walk.darts_copy, SimpleGraph.Adj.toWalk, Walk.darts_cons, Walk.darts_nil,
        List.mem_singleton] at hd
      rcases hd with rfl
      exact hxyB
    · intro d hd
      simp only [Walk.darts_copy, SimpleGraph.Adj.toWalk, Walk.darts_cons, Walk.darts_nil,
        List.mem_singleton] at hd
      rcases hd with rfl
      exact hxyF'
  · refine ⟨(Walk.cons exy eyz.toWalk).copy (Subtype.ext hux.symm) (Subtype.ext hvz.symm),
        ?_, ?_, ?_⟩
    · simp [p2Tag, hux, hvz, hxz.symm, hyz.symm]
    · intro d hd
      simp only [Walk.darts_copy] at hd
      rw [Walk.darts_cons, List.mem_cons, SimpleGraph.Adj.toWalk, Walk.darts_cons,
        Walk.darts_nil, List.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact hxyB
      · exact hyzB
    · intro d hd
      simp only [Walk.darts_copy] at hd
      rw [Walk.darts_cons, List.mem_cons, SimpleGraph.Adj.toWalk, Walk.darts_cons,
        Walk.darts_nil, List.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact hxyF'
      · exact hyzF'
  · refine ⟨exy.symm.toWalk.copy (Subtype.ext huy.symm) (Subtype.ext hvx.symm), ?_, ?_, ?_⟩
    · simp [p2Tag, huy, hvx, hxy.symm]
    · intro d hd
      simp only [Walk.darts_copy, SimpleGraph.Adj.toWalk, Walk.darts_cons, Walk.darts_nil,
        List.mem_singleton] at hd
      rcases hd with rfl
      exact hxyB.symm
    · intro d hd
      simp only [Walk.darts_copy, SimpleGraph.Adj.toWalk, Walk.darts_cons, Walk.darts_nil,
        List.mem_singleton] at hd
      rcases hd with rfl
      exact hxyF'.symm
  · have huv : u = v := Subtype.ext (huy.trans hvy.symm)
    refine ⟨Walk.nil.copy rfl huv, by simp [p2Tag, huy, hvy], fun d hd => by simp at hd,
      fun d hd => by simp at hd⟩
  · refine ⟨eyz.toWalk.copy (Subtype.ext huy.symm) (Subtype.ext hvz.symm), ?_, ?_, ?_⟩
    · simp [p2Tag, huy, hvz, hxy.symm, hxz.symm, hyz.symm]
    · intro d hd
      simp only [Walk.darts_copy, SimpleGraph.Adj.toWalk, Walk.darts_cons, Walk.darts_nil,
        List.mem_singleton] at hd
      rcases hd with rfl
      exact hyzB
    · intro d hd
      simp only [Walk.darts_copy, SimpleGraph.Adj.toWalk, Walk.darts_cons, Walk.darts_nil,
        List.mem_singleton] at hd
      rcases hd with rfl
      exact hyzF'
  · refine ⟨(Walk.cons eyz.symm exy.symm.toWalk).copy (Subtype.ext huz.symm)
        (Subtype.ext hvx.symm), ?_, ?_, ?_⟩
    · simp [p2Tag, huz, hvx, hxz.symm, hyz.symm]
    · intro d hd
      simp only [Walk.darts_copy] at hd
      rw [Walk.darts_cons, List.mem_cons, SimpleGraph.Adj.toWalk, Walk.darts_cons,
        Walk.darts_nil, List.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact hyzB.symm
      · exact hxyB.symm
    · intro d hd
      simp only [Walk.darts_copy] at hd
      rw [Walk.darts_cons, List.mem_cons, SimpleGraph.Adj.toWalk, Walk.darts_cons,
        Walk.darts_nil, List.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact hyzF'.symm
      · exact hxyF'.symm
  · refine ⟨eyz.symm.toWalk.copy (Subtype.ext huz.symm) (Subtype.ext hvy.symm), ?_, ?_, ?_⟩
    · simp [p2Tag, huz, hvy, hxy.symm, hxz.symm, hyz.symm]
    · intro d hd
      simp only [Walk.darts_copy, SimpleGraph.Adj.toWalk, Walk.darts_cons, Walk.darts_nil,
        List.mem_singleton] at hd
      rcases hd with rfl
      exact hyzB.symm
    · intro d hd
      simp only [Walk.darts_copy, SimpleGraph.Adj.toWalk, Walk.darts_cons, Walk.darts_nil,
        List.mem_singleton] at hd
      rcases hd with rfl
      exact hyzF'.symm
  · have huv : u = v := Subtype.ext (huz.trans hvz.symm)
    refine ⟨Walk.nil.copy rfl huv, by simp [p2Tag, huz, hvz], fun d hd => by simp at hd,
      fun d hd => by simp at hd⟩

private lemma p2Tag_dist_le_walk_length {V : Type*} [DecidableEq V]
    {B F' : Subgraph (⊤ : SimpleGraph V)}
    {x y z : V} (hxy : x ≠ y) (hno_xz : ¬ (B ⊔ F').Adj x z)
    {u v : (B ⊔ F').verts} (hu : u.1 ∈ ({x, y, z} : Set V)) (hv : v.1 ∈ ({x, y, z} : Set V))
    (q : (B ⊔ F').coe.Walk u v) :
    Int.natAbs ((p2Tag x y u.1 : ℤ) - p2Tag x y v.1) ≤ q.length := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  have hbound : Int.natAbs ((p2Tag x y u.1 : ℤ) - p2Tag x y v.1) ≤ 2 := by
    simp only [p2Tag]
    split_ifs <;> omega
  cases q with
  | nil => simp [p2Tag]
  | @cons _ w _ hadj q' =>
    cases q' with
    | nil =>
      simp only [Walk.length_cons, Walk.length_nil]
      rcases hu with hux | huy | huz <;> rcases hv with hvx | hvy | hvz
      · simp [p2Tag, hux, hvx]
      · simp [p2Tag, hux, hvy, hxy.symm]
      · exact (hno_xz (hux ▸ hvz ▸ hadj)).elim
      · simp [p2Tag, huy, hvx, hxy.symm]
      · simp [p2Tag, huy, hvy]
      · simp [p2Tag, huy, hvz, hxy.symm]
        split_ifs <;> omega
      · exact (hno_xz (huz ▸ hvx ▸ hadj.symm)).elim
      · simp [p2Tag, huz, hvy, hxy.symm]
        split_ifs <;> omega
      · simp [p2Tag, huz, hvz]
    | cons _ _ =>
      simp only [Walk.length_cons]
      omega

private lemma p2_odd_walk_reduction {V : Type*} [DecidableEq V]
    {B F' : Subgraph (⊤ : SimpleGraph V)}
    {x y z : V} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hxyB : B.Adj x y) (hyzB : B.Adj y z) (hxyF' : F'.Adj x y) (hyzF' : F'.Adj y z)
    (hno_xzB : ¬ B.Adj x z) (hno_xzF' : ¬ F'.Adj x z)
    (hinter_verts : B.verts ∩ F'.verts = {x, y, z}) :
    ∀ k : ℕ, ∀ {u v : (B ⊔ F').verts},
      u.1 ∈ ({x, y, z} : Set V) → v.1 ∈ ({x, y, z} : Set V) →
      ∀ (q : (B ⊔ F').coe.Walk u v), q.length = k →
      q.length % 2 ≠ Int.natAbs ((p2Tag x y u.1 : ℤ) - p2Tag x y v.1) % 2 →
      ∃ (a : (B ⊔ F').verts) (c : (B ⊔ F').coe.Walk a a),
        Odd c.length ∧ c.length ≤ q.length + Int.natAbs ((p2Tag x y v.1 : ℤ) - p2Tag x y u.1) ∧
        ((∀ d ∈ c.darts, B.Adj d.fst.1 d.snd.1) ∨
          (∀ d ∈ c.darts, F'.Adj d.fst.1 d.snd.1)) := by
  have hno_xz : ¬ (B ⊔ F').Adj x z := fun h => h.elim hno_xzB hno_xzF'
  have hedge_both : ∀ {a b : (B ⊔ F').verts}, a.1 ∈ ({x, y, z} : Set V) →
      b.1 ∈ ({x, y, z} : Set V) → (B ⊔ F').coe.Adj a b →
      B.Adj a.1 b.1 ∧ F'.Adj a.1 b.1 := by
    intro a b ha hb hadj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    have hne : a.1 ≠ b.1 := fun h => (B ⊔ F').coe.ne_of_adj hadj (Subtype.ext h)
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
    · exact (hne (ha.trans hb.symm)).elim
    · exact ⟨ha ▸ hb ▸ hxyB, ha ▸ hb ▸ hxyF'⟩
    · exact (hno_xz (ha ▸ hb ▸ hadj)).elim
    · exact ⟨ha ▸ hb ▸ hxyB.symm, ha ▸ hb ▸ hxyF'.symm⟩
    · exact (hne (ha.trans hb.symm)).elim
    · exact ⟨ha ▸ hb ▸ hyzB, ha ▸ hb ▸ hyzF'⟩
    · exact (hno_xz (ha ▸ hb ▸ hadj.symm)).elim
    · exact ⟨ha ▸ hb ▸ hyzB.symm, ha ▸ hb ▸ hyzF'.symm⟩
    · exact (hne (ha.trans hb.symm)).elim
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro u v hu hv q hqk hpar
    cases q with
    | nil => simp at hpar
    | @cons _ w₀ _ hadj q' =>
      let T : Set (B ⊔ F').verts := { z' | z'.1 ∈ ({x, y, z} : Set V) }
      rcases findFirstMem T q' with hno | ⟨u', hu', qL, q_rem, hq', hL⟩
      · exact (hno v (Walk.end_mem_support q') hv).elim
      · let S := Walk.cons hadj qL
        have hq_eq : Walk.cons hadj q' = S.append q_rem := by
          simp only [S, Walk.cons_append, hq']
        have hS_pos : 1 ≤ S.length := by simp [S]
        have hlen_sum : S.length + q_rem.length = k := by
          have := congrArg Walk.length hq_eq
          simp only [Walk.length_append, hqk] at this
          exact this.symm
        have hrem_lt : q_rem.length < k := by omega
        have hS_pure : (∀ d ∈ S.darts, B.Adj d.fst.1 d.snd.1) ∨
            (∀ d ∈ S.darts, F'.Adj d.fst.1 d.snd.1) := by
          rcases hL with hlen | ⟨b', h2, q_mid, rfl, hq_mid⟩
          · cases qL with
            | nil =>
              have hb := hedge_both hu hu' hadj
              exact Or.inl fun d hd => by
                simp only [S, Walk.darts_cons, Walk.darts_nil, List.mem_singleton] at hd
                exact hd ▸ hb.1
            | cons _ _ => simp at hlen
          · have hw₀_notT : w₀ ∉ T := hq_mid w₀ (Walk.start_mem_support q_mid)
            have hw₀_not_inter : w₀.1 ∉ B.verts ∩ F'.verts := by
              rw [hinter_verts]; exact hw₀_notT
            have hno_mid : ∀ t ∈ q_mid.support, t.1 ∉ B.verts ∩ F'.verts := by
              intro t ht; rw [hinter_verts]; exact hq_mid t ht
            by_cases hw₀_F' : w₀.1 ∈ F'.verts
            · have hw₀_notB : w₀.1 ∉ B.verts := fun h => hw₀_not_inter ⟨h, hw₀_F'⟩
              obtain ⟨hq_notB, hq_darts⟩ :=
                path_not_mem_inter_stays_outside_left q_mid hw₀_notB hno_mid
              refine Or.inr fun d hd => ?_
              rw [Walk.darts_cons, List.mem_cons] at hd
              rcases hd with rfl | hd1
              · exact hadj.resolve_left (fun h => hw₀_notB h.snd_mem)
              · rw [Walk.darts_concat, List.concat_eq_append, List.mem_append,
                  List.mem_singleton] at hd1
                rcases hd1 with hdq | rfl
                · exact hq_darts d hdq
                · exact h2.resolve_left (fun h => hq_notB b' (Walk.end_mem_support q_mid) h.fst_mem)
            · obtain ⟨hq_notF', hq_darts⟩ :=
                path_not_mem_inter_stays_outside_right q_mid hw₀_F' hno_mid
              refine Or.inl fun d hd => ?_
              rw [Walk.darts_cons, List.mem_cons] at hd
              rcases hd with rfl | hd1
              · exact hadj.resolve_right (fun h => hw₀_F' h.snd_mem)
              · rw [Walk.darts_concat, List.concat_eq_append, List.mem_append,
                  List.mem_singleton] at hd1
                rcases hd1 with hdq | rfl
                · exact hq_darts d hdq
                · exact h2.resolve_right (fun h =>
                    hq_notF' b' (Walk.end_mem_support q_mid) h.fst_mem)
        by_cases hSpar : S.length % 2 = Int.natAbs ((p2Tag x y u.1 : ℤ) - p2Tag x y u'.1) % 2
        · have hrem_par : q_rem.length % 2 ≠
              Int.natAbs ((p2Tag x y u'.1 : ℤ) - p2Tag x y v.1) % 2 := by
            have := congrArg Walk.length hq_eq
            simp only [Walk.length_append] at this
            omega
          obtain ⟨a, c, hc_odd, hc_le, hc_pure⟩ :=
            ih q_rem.length hrem_lt hu' hv q_rem rfl hrem_par
          have htri : Int.natAbs ((p2Tag x y v.1 : ℤ) - p2Tag x y u'.1) ≤
              Int.natAbs ((p2Tag x y v.1 : ℤ) - p2Tag x y u.1) +
              Int.natAbs ((p2Tag x y u.1 : ℤ) - p2Tag x y u'.1) := by omega
          have hS_dist := p2Tag_dist_le_walk_length hxy hno_xz hu hu' S
          refine ⟨a, c, hc_odd, ?_, hc_pure⟩
          have := congrArg Walk.length hq_eq
          simp only [Walk.length_append] at this
          omega
        · obtain ⟨R, hRlen, hRB, hRF'⟩ := p2CanonWalk hxy hyz hxz hxyB hyzB hxyF' hyzF' hu' hu
          let c := S.append R
          have hc_odd : Odd c.length := by
            rw [Nat.odd_iff]
            simp only [c, Walk.length_append, hRlen]
            omega
          have htri : Int.natAbs ((p2Tag x y u'.1 : ℤ) - p2Tag x y u.1) ≤
              Int.natAbs ((p2Tag x y u'.1 : ℤ) - p2Tag x y v.1) +
              Int.natAbs ((p2Tag x y v.1 : ℤ) - p2Tag x y u.1) := by omega
          have hrem_dist := p2Tag_dist_le_walk_length hxy hno_xz hu' hv q_rem
          have hc_le : c.length ≤
              (Walk.cons hadj q').length + Int.natAbs ((p2Tag x y v.1 : ℤ) - p2Tag x y u.1) := by
            have := congrArg Walk.length hq_eq
            simp only [c, Walk.length_append, hRlen] at this ⊢
            omega
          refine ⟨u, c, hc_odd, hc_le, ?_⟩
          rcases hS_pure with hSB | hSF'
          · exact Or.inl fun d hd => by
              rw [Walk.darts_append, List.mem_append] at hd
              exact hd.elim (hSB d) (hRB d)
          · exact Or.inr fun d hd => by
              rw [Walk.darts_append, List.mem_append] at hd
              exact hd.elim (hSF' d) (hRF' d)

/-- Any odd closed walk in `B ⊔ F'` based at a vertex of `{x, y, z}` when `B ∩ F' = {x, y, z}`
induces `x - y - z` can be shortened to an odd closed walk supported entirely inside `B` or
entirely inside `F'`. -/
theorem p2_odd_closed_walk_reduction {V : Type*}
    {B F' : Subgraph (⊤ : SimpleGraph V)}
    {x y z : V} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hxyB : B.Adj x y) (hyzB : B.Adj y z) (hxyF' : F'.Adj x y) (hyzF' : F'.Adj y z)
    (hno_xzB : ¬ B.Adj x z) (hno_xzF' : ¬ F'.Adj x z)
    (hinter_verts : B.verts ∩ F'.verts = {x, y, z})
    {r₀ : (B ⊔ F').verts} (hr₀ : r₀.1 ∈ ({x, y, z} : Set V))
    (w : (B ⊔ F').coe.Walk r₀ r₀) (hw_odd : Odd w.length) :
    ∃ (a : (B ⊔ F').verts) (c : (B ⊔ F').coe.Walk a a),
      Odd c.length ∧ c.length ≤ w.length ∧
      ((∀ d ∈ c.darts, B.Adj d.fst.1 d.snd.1) ∨ (∀ d ∈ c.darts, F'.Adj d.fst.1 d.snd.1)) := by
  classical
  have hpar : w.length % 2 ≠ Int.natAbs ((p2Tag x y r₀.1 : ℤ) - p2Tag x y r₀.1) % 2 := by
    have := Nat.odd_iff.mp hw_odd
    simp [this]
  obtain ⟨a, c, hc_odd, hc_le, hc_pure⟩ :=
    p2_odd_walk_reduction hxy hyz hxz hxyB hyzB hxyF' hyzF' hno_xzB hno_xzF'
      hinter_verts w.length hr₀ hr₀ w rfl hpar
  have h0 : Int.natAbs ((p2Tag x y r₀.1 : ℤ) - p2Tag x y r₀.1) = 0 := by simp
  exact ⟨a, c, hc_odd, by simpa [h0] using hc_le, hc_pure⟩

end Papers.arxiv_2606_16955
