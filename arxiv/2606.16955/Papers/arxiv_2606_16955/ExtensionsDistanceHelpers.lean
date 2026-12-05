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

public import Papers.arxiv_2606_16955.SubgraphHelpers

/-!
# Walk, Excursion, and Clique Helpers for Conform Extensions

Shared walk-splitting, dart-pulling, excursion-isolation, and clique-bound lemmas for Section 3.1
of `arXiv:2606.16955`, used by `ExtensionsDisjoint` (`lem:extend-family-ve`,
`lem:extend-family-2m`) and `ExtensionsPathTwo` (`lem:extend-family`).
-/

@[expose] public section

namespace Papers.arxiv_2606_16955

open SimpleGraph

/-- Upper bound on the cardinality of a clique inside a subgraph `C` via `C.coe.cliqueNum =
F.cliqueNum`. -/
theorem clique_card_le_of_subgraph {W V : Type*}
    {B C : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W}
    [Finite C.verts] {t : Finset B.verts}
    (hsub : ∀ v ∈ t, v.1 ∈ C.verts)
    (hadj : ∀ u ∈ t, ∀ v ∈ t, u ≠ v → C.Adj u.1 v.1)
    (hω : C.coe.cliqueNum = F.cliqueNum) :
    t.card ≤ F.cliqueNum := by
  classical
  let t' : Finset C.verts := t.attach.map
    ⟨fun v : { x : B.verts // x ∈ t } => ⟨v.1.1, hsub v.1 v.2⟩, fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (fun x : C.verts => (x : V)) h))⟩
  have hclq : C.coe.IsClique (t' : Set C.verts) := by
    intro x hx y hy hne
    rw [Finset.coe_map, Set.mem_image] at hx hy
    obtain ⟨⟨vx, hvx⟩, _, rfl⟩ := hx
    obtain ⟨⟨vy, hvy⟩, _, rfl⟩ := hy
    have hvne : vx ≠ vy := fun h =>
      hne (Subtype.ext (congrArg (fun z : B.verts => (z : V)) h))
    exact hadj vx hvx vy hvy hvne
  have hcard : t'.card = t.card := by simp [t']
  exact hcard ▸ hω ▸ hclq.card_le_cliqueNum

/-- Split a walk `p` visiting a vertex in `S` at its first and last visits to `S`. -/
theorem splitFirstLastMem {α : Type*} {G : SimpleGraph α} (S : Set α)
    {u v : α} (p : G.Walk u v) {s₀ : α} (hs₀ : s₀ ∈ p.support) (hs₀S : s₀ ∈ S) :
    ∃ (b c : α) (_ : b ∈ S) (_ : c ∈ S)
      (pL : G.Walk u b) (mid : G.Walk b c) (pR : G.Walk c v),
      p = pL.append (mid.append pR) ∧
      (pL.length = 0 ∨ ∃ (b' : α) (h : G.Adj b' b) (qL : G.Walk u b'),
        pL = qL.concat h ∧ ∀ z ∈ qL.support, z ∉ S) ∧
      (pR.length = 0 ∨ ∃ (c' : α) (h : G.Adj c c') (qR : G.Walk c' v),
        pR = Walk.cons h qR ∧ ∀ z ∈ qR.support, z ∉ S) := by
  rcases findFirstMem S p with hno | ⟨b, hb, pL, q, hp, hL⟩
  · exact (hno s₀ hs₀ hs₀S).elim
  · rcases findLastMem S q with hno | ⟨c, hc, mid, pR, hq, hR⟩
    · exact (hno b (Walk.start_mem_support q) hb).elim
    · exact ⟨b, c, hb, hc, pL, mid, pR, by rw [hp, hq, Walk.append_assoc], hL, hR⟩

/-- A prefix walk in `(B₁ ⊔ B₂).coe` whose interior stays outside `B₂.verts` has all darts
in `B₁`. -/
theorem darts_in_left_of_prefix_not_right {V : Type*}
    {B₁ B₂ : Subgraph (⊤ : SimpleGraph V)} {u b : (B₁ ⊔ B₂).verts}
    {pL : (B₁ ⊔ B₂).coe.Walk u b}
    (hL : pL.length = 0 ∨ ∃ (b' : (B₁ ⊔ B₂).verts) (h : (B₁ ⊔ B₂).coe.Adj b' b)
      (qL : (B₁ ⊔ B₂).coe.Walk u b'),
      pL = qL.concat h ∧ ∀ z ∈ qL.support, z.1 ∉ B₂.verts) :
    ∀ d ∈ pL.darts, B₁.Adj d.fst.1 d.snd.1 := by
  rcases hL with hlen | ⟨b', h, qL, rfl, hqL⟩
  · cases pL with
    | nil => intro d hd; simp at hd
    | cons _ _ => simp at hlen
  · intro d hd
    rw [Walk.darts_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hd
    rcases hd with hdq | rfl
    · have hnotin := hqL d.fst (Walk.dart_fst_mem_support_of_mem_darts qL hdq)
      rcases d.adj with h1 | h2
      · exact h1
      · exact (hnotin h2.fst_mem).elim
    · have hnotin := hqL b' (Walk.end_mem_support qL)
      rcases h with h1 | h2
      · exact h1
      · exact (hnotin h2.fst_mem).elim

/-- A suffix walk in `(B₁ ⊔ B₂).coe` whose interior stays outside `B₂.verts` has all darts
in `B₁`. -/
theorem darts_in_left_of_suffix_not_right {V : Type*}
    {B₁ B₂ : Subgraph (⊤ : SimpleGraph V)} {c v : (B₁ ⊔ B₂).verts}
    {pR : (B₁ ⊔ B₂).coe.Walk c v}
    (hR : pR.length = 0 ∨ ∃ (c' : (B₁ ⊔ B₂).verts) (h : (B₁ ⊔ B₂).coe.Adj c c')
      (qR : (B₁ ⊔ B₂).coe.Walk c' v),
      pR = Walk.cons h qR ∧ ∀ z ∈ qR.support, z.1 ∉ B₂.verts) :
    ∀ d ∈ pR.darts, B₁.Adj d.fst.1 d.snd.1 := by
  rcases hR with hlen | ⟨c', h, qR, rfl, hqR⟩
  · cases pR with
    | nil => intro d hd; simp at hd
    | cons _ _ => simp at hlen
  · intro d hd
    rw [Walk.darts_cons, List.mem_cons] at hd
    rcases hd with rfl | hdq
    · have hnotin := hqR c' (Walk.start_mem_support qR)
      rcases h with h1 | h2
      · exact h1
      · exact (hnotin h2.snd_mem).elim
    · have hnotin := hqR d.fst (Walk.dart_fst_mem_support_of_mem_darts qR hdq)
      rcases d.adj with h1 | h2
      · exact h1
      · exact (hnotin h2.fst_mem).elim

/-- If a walk starts in `B₁.verts` and has all darts in `B₁`, then its endpoint lies in `B₁.verts`.
-/
theorem end_mem_left_of_walk_darts {V : Type*}
    {B₁ B₂ : Subgraph (⊤ : SimpleGraph V)} {u b : (B₁ ⊔ B₂).verts}
    (p : (B₁ ⊔ B₂).coe.Walk u b) (hu : u.1 ∈ B₁.verts)
    (hdarts : ∀ d ∈ p.darts, B₁.Adj d.fst.1 d.snd.1) : b.1 ∈ B₁.verts := by
  induction p with
  | nil => exact hu
  | cons hadj q ih =>
    have h1 : B₁.Adj _ _ := hdarts ⟨(_, _), hadj⟩ (by simp)
    exact ih h1.snd_mem fun d hd => hdarts d (by simp [hd])

/-- If a walk ends in `B₁.verts` and has all darts in `B₁`, then its start lies in `B₁.verts`. -/
theorem start_mem_left_of_walk_darts {V : Type*}
    {B₁ B₂ : Subgraph (⊤ : SimpleGraph V)} {c v : (B₁ ⊔ B₂).verts}
    (p : (B₁ ⊔ B₂).coe.Walk c v) (hv : v.1 ∈ B₁.verts)
    (hdarts : ∀ d ∈ p.darts, B₁.Adj d.fst.1 d.snd.1) : c.1 ∈ B₁.verts := by
  cases p with
  | nil => exact hv
  | cons hadj _ => exact (hdarts ⟨(_, _), hadj⟩ (by simp)).fst_mem

/-- Triangle inequality along a walk `w` passing through `m ∈ Y`: the sum of distances from `X`
and `Z` to `Y` in `B` is at most `w.length`. -/
theorem edist_sum_le_walk_through {V : Type*}
    {B : Subgraph (⊤ : SimpleGraph V)} {X Y Z : Set V}
    {u m v : B.verts} (hu : (u : V) ∈ X) (hm_set : (m : V) ∈ Y) (hv : (v : V) ∈ Z)
    (w : B.coe.Walk u v) (hm : m ∈ w.support) :
    subgraphEdistSet B X Y + subgraphEdistSet B Z Y ≤ w.length := by
  classical
  have h1 := subgraphEdistSet_le_length (B := B) hu hm_set (w.takeUntil m hm)
  have h2 := subgraphEdistSet_le_length (B := B) hv hm_set (w.dropUntil m hm).reverse
  have hsum : (w.takeUntil m hm).length + (w.dropUntil m hm).reverse.length = w.length := by
    rw [Walk.length_reverse, ← Walk.length_append, w.take_spec hm]
  have hadd := add_le_add h1 h2
  rw [← Nat.cast_add, hsum] at hadd
  exact hadd

/-- An excursion in `(B₁ ⊔ B₂).coe` whose interior stays outside `B₂.verts` has all darts in
`B₁` and both endpoints in `B₁.verts`. -/
theorem excursion_darts_in_left_of_sup {V : Type*}
    {B₁ B₂ : Subgraph (⊤ : SimpleGraph V)}
    {b c w₀ b₁ c₁ : (B₁ ⊔ B₂).verts}
    {h₁ : (B₁ ⊔ B₂).coe.Adj b b₁} {q₁ : (B₁ ⊔ B₂).coe.Walk b₁ w₀}
    {q₂ : (B₁ ⊔ B₂).coe.Walk w₀ c₁} {h₂ : (B₁ ⊔ B₂).coe.Adj c₁ c}
    (hq₁ : ∀ z ∈ q₁.support, z.1 ∉ B₂.verts)
    (hq₂ : ∀ z ∈ q₂.support, z.1 ∉ B₂.verts) :
    b.1 ∈ B₁.verts ∧ c.1 ∈ B₁.verts ∧
      ∀ d ∈ ((Walk.cons h₁ q₁).append (q₂.concat h₂)).darts, B₁.Adj d.fst.1 d.snd.1 := by
  have hb₁ : b₁.1 ∉ B₂.verts := hq₁ b₁ (Walk.start_mem_support _)
  have hc₁ : c₁.1 ∉ B₂.verts := hq₂ c₁ (Walk.end_mem_support _)
  have hhead : B₁.Adj b.1 b₁.1 := by
    rcases h₁ with h1 | h2
    · exact h1
    · exact (hb₁ h2.snd_mem).elim
  have hlast : B₁.Adj c₁.1 c.1 := by
    rcases h₂ with h1 | h2
    · exact h1
    · exact (hc₁ h2.fst_mem).elim
  refine ⟨hhead.fst_mem, hlast.snd_mem, ?_⟩
  intro d hd
  rw [Walk.darts_append, List.mem_append] at hd
  rcases hd with hd1 | hd2
  · rw [Walk.darts_cons, List.mem_cons] at hd1
    rcases hd1 with rfl | hdq1
    · exact hhead
    · have hnotin := hq₁ d.fst (Walk.dart_fst_mem_support_of_mem_darts q₁ hdq1)
      rcases d.adj with h1 | h2
      · exact h1
      · exact (hnotin h2.fst_mem).elim
  · rw [Walk.darts_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hd2
    rcases hd2 with hdq2 | rfl
    · have hnotin := hq₂ d.fst (Walk.dart_fst_mem_support_of_mem_darts q₂ hdq2)
      rcases d.adj with h1 | h2
      · exact h1
      · exact (hnotin h2.fst_mem).elim
    · exact hlast

end Papers.arxiv_2606_16955
