module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Guo, Tao Hu, Quanyu Tang, "The
   number of Laplacian eigenvalues of trees less than one", arXiv:2610.06899,
   https://arxiv.org/abs/2610.06899v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06899.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Elementary Exponential Lower Bound on Unlabeled Trees for `arXiv:2610.06899v1`

This module proves an unconditional exponential lower bound on the number of unlabeled trees
$|\mathcal{T}_n|$ (`unlabeledTreeCount n`) under standard Lean axioms, without relying on
Otter's asymptotic formula:
$$ \frac{1}{10}\left(\frac{21}{10}\right)^{n - 6} \le |\mathcal{T}_n| \qquad (n \ge 6). $$

Combined with the upper bound $|\mathcal{T}_n^*| \le (n + 2) 2^{n - 3}$ (Lemma 5.1), this yields
Theorem 1.5 (`thm:asymptotic-intro`) and Corollary 5.3 (`cor:almost-all-plus-one`)
unconditionally under standard Lean axioms.

The construction attaches a sequence `L : List SpineGadget` of depth-`≤ 2` rooted trees of
weights $1, 2, 3, 3, 4, 4, 4$ along the interior of a path with bare 3-vertex tails on both ends.
The bare tails make the two path endpoints the unique diametral pair, giving 2-to-1 isomorphism
rigidity (`L₁ = L₂ ∨ L₁ = L₂.reverse`), while the generating recurrence
$F(k) = F(k - 1) + F(k - 2) + 2 F(k - 3) + 3 F(k - 4)$ grows faster than $(21 / 10)^k$.
-/

public section

namespace Papers.arxiv_2610_06899

open SimpleGraph Finset

/-! ### 1. Seven Rooted Depth-`≤ 2` Spine Gadgets -/

/-- Seven pairwise non-isomorphic rooted trees of depth `≤ 2` and weights `1, 2, 3, 3, 4, 4, 4`. -/
private inductive SpineGadget
  | g1  -- weight 1, extra 0: bare spine vertex
  | g2  -- weight 2, extra 1: 1 pendant leaf
  | g3a -- weight 3, extra 2: 2 pendant leaves
  | g3b -- weight 3, extra 2: 1 pendant P_2
  | g4a -- weight 4, extra 3: 3 pendant leaves
  | g4b -- weight 4, extra 3: 1 leaf + 1 pendant P_2
  | g4c -- weight 4, extra 3: 1 pendant K_{1,2} attached at its center
  deriving DecidableEq, Repr

private def SpineGadget.extraCount : SpineGadget → ℕ
  | .g1 => 0
  | .g2 => 1
  | .g3a => 2
  | .g3b => 2
  | .g4a => 3
  | .g4b => 3
  | .g4c => 3

private def SpineGadget.weight (g : SpineGadget) : ℕ := g.extraCount + 1

private def SpineGadget.adjRoot : (g : SpineGadget) → Fin g.extraCount → Bool
  | .g1, a => Fin.elim0 a
  | .g2, _ => true
  | .g3a, _ => true
  | .g3b, a => decide (a.val = 0)
  | .g4a, _ => true
  | .g4b, a => decide (a.val = 0 ∨ a.val = 1)
  | .g4c, a => decide (a.val = 0)

private def SpineGadget.parentExtra : (g : SpineGadget) → Fin g.extraCount → Fin g.extraCount
  | .g1, a => a
  | .g2, a => a
  | .g3a, a => a
  | .g3b, _ => ⟨0, by decide⟩
  | .g4a, a => a
  | .g4b, _ => ⟨1, by decide⟩
  | .g4c, _ => ⟨0, by decide⟩

private lemma SpineGadget.adjRoot_parentExtra (g : SpineGadget) (a : Fin g.extraCount)
    (ha : g.adjRoot a = false) : g.adjRoot (g.parentExtra a) = true := by
  cases g <;> fin_cases a <;> simp_all [adjRoot, parentExtra]

/-- Number of depth-1 extra vertices of `g` that have total degree `d` in `spineTree` (namely `1`
for the edge to the spine vertex plus the number of depth-2 children attached to them). -/
private def SpineGadget.rootDegCount (g : SpineGadget) (d : ℕ) : ℕ :=
  (Finset.univ.filter fun a : Fin g.extraCount ↦
    g.adjRoot a = true ∧
      1 + (Finset.univ.filter fun b : Fin g.extraCount ↦
        g.adjRoot b = false ∧ g.parentExtra b = a).card = d).card

private lemma SpineGadget.eq_of_rootDegCount_eq {g₁ g₂ : SpineGadget}
    (h1 : g₁.rootDegCount 1 = g₂.rootDegCount 1)
    (h2 : g₁.rootDegCount 2 = g₂.rootDegCount 2)
    (h3 : g₁.rootDegCount 3 = g₂.rootDegCount 3) : g₁ = g₂ := by
  cases g₁ <;> cases g₂ <;> first | rfl | (exfalso; revert h1 h2 h3; decide)

private def listWeight (L : List SpineGadget) : ℕ := (L.map SpineGadget.weight).sum

private lemma listWeight_nil : listWeight [] = 0 := rfl

private lemma listWeight_cons (g : SpineGadget) (L : List SpineGadget) :
    listWeight (g :: L) = g.weight + listWeight L := rfl

/-! ### 2. Spine Tree Construction and Tree Property -/

private abbrev SpineVert (L : List SpineGadget) : Type :=
  Fin (L.length + 6) ⊕ Σ j : Fin L.length, Fin (L[j.val].extraCount)

private def spineRoot (L : List SpineGadget) : SpineVert L := .inl ⟨0, by omega⟩

private def spineEnd (L : List SpineGadget) : SpineVert L := .inl ⟨L.length + 5, by omega⟩

private def spineDepth {L : List SpineGadget} : SpineVert L → ℕ
  | .inl i => i.val
  | .inr ⟨j, a⟩ => if (L[j.val]).adjRoot a then j.val + 4 else j.val + 5

private def spineParent {L : List SpineGadget} : SpineVert L → SpineVert L
  | .inl i => if h : i.val = 0 then spineRoot L else .inl ⟨i.val - 1, by omega⟩
  | .inr ⟨j, a⟩ =>
    if (L[j.val]).adjRoot a then .inl ⟨j.val + 3, by omega⟩
    else .inr ⟨j, (L[j.val]).parentExtra a⟩

private lemma spineDepth_parent_lt {L : List SpineGadget} {v : SpineVert L}
    (hv : v ≠ spineRoot L) : spineDepth (spineParent v) < spineDepth v := by
  rcases v with i | ⟨j, a⟩
  · have hi : i.val ≠ 0 := fun h0 ↦ hv (congrArg Sum.inl (Fin.ext h0))
    simp only [spineParent, hi, ↓reduceDIte, spineDepth]; omega
  · cases ha : (L[j.val]).adjRoot a
    · have hp := SpineGadget.adjRoot_parentExtra (L[j.val]) a ha
      simp only [spineParent, spineDepth, ha, hp, Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [spineParent, spineDepth, ha, ↓reduceIte]; omega

/-- The tree obtained by taking `pathGraph (L.length + 6)` and attaching gadget `L[j]` at spine
vertex `j + 3` (`0 ≤ j < L.length`), defined via its rooted parent pointer `spineParent`. -/
private def spineTree (L : List SpineGadget) : SimpleGraph (SpineVert L) where
  Adj x y := (x ≠ spineRoot L ∧ spineParent x = y) ∨ (y ≠ spineRoot L ∧ spineParent y = x)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x hx ↦ by
    rcases hx with ⟨h, hp⟩ | ⟨h, hp⟩ <;>
      exact Nat.lt_irrefl _ (hp ▸ spineDepth_parent_lt h)⟩

private lemma spineTree_connected (L : List SpineGadget) : (spineTree L).Connected := by
  have hreach : ∀ (d : ℕ) (v : SpineVert L), spineDepth v ≤ d →
      (spineTree L).Reachable v (spineRoot L) := by
    intro d
    induction d with
    | zero =>
      intro v hv
      rcases v with i | ⟨j, a⟩
      · have hi : i = ⟨0, by omega⟩ := Fin.ext (by simpa [spineDepth] using hv)
        rw [hi]; exact Reachable.refl _
      · simp only [spineDepth] at hv; split_ifs at hv <;> omega
    | succ d ih =>
      intro v hv
      by_cases h0 : v = spineRoot L
      · rw [h0]
      · have hlt := spineDepth_parent_lt h0
        have hadj : (spineTree L).Adj v (spineParent v) := Or.inl ⟨h0, rfl⟩
        exact hadj.reachable.trans (ih (spineParent v) (by omega))
  exact Connected.mk fun u v ↦ (hreach (spineDepth u) u le_rfl).trans
    (hreach (spineDepth v) v le_rfl).symm

private lemma spineTree_isTree (L : List SpineGadget) : (spineTree L).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨spineTree_connected L, ?_⟩
  let f : {v : SpineVert L // v ≠ spineRoot L} → (spineTree L).edgeSet :=
    fun v ↦ ⟨s(v.1, spineParent v.1), Or.inl ⟨v.2, rfl⟩⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨v, hv⟩ ⟨w, hw⟩ heq
    have hsym := congrArg Subtype.val heq
    simp only [f, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsym
    rcases hsym with ⟨rfl, _⟩ | ⟨hvw, hwv⟩
    · rfl
    · have h1 := spineDepth_parent_lt hv
      have h2 := spineDepth_parent_lt hw
      rw [hwv] at h1; rw [← hvw] at h2; omega
  have hf_surj : Function.Surjective f := by
    rintro ⟨e, he⟩
    refine Sym2.ind (fun x y hxy ↦ ?_) e he
    rcases hxy with ⟨hx, hpx⟩ | ⟨hy, hpy⟩
    · exact ⟨⟨x, hx⟩, Subtype.ext (by simp [f, hpx])⟩
    · exact ⟨⟨y, hy⟩, Subtype.ext (by simp [f, hpy, Sym2.eq_swap])⟩
  have hcard_e : Nat.card (spineTree L).edgeSet = Nat.card {v : SpineVert L // v ≠ spineRoot L} :=
    (Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)).symm
  have hsub : Fintype.card {v : SpineVert L // v ≠ spineRoot L} =
      Fintype.card (SpineVert L) - 1 := by
    rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
  rw [hcard_e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hsub]
  have hpos : 1 ≤ Fintype.card (SpineVert L) :=
    Fintype.card_pos_iff.mpr ⟨spineRoot L⟩
  omega

private lemma card_spineVert (L : List SpineGadget) :
    Fintype.card (SpineVert L) = listWeight L + 6 := by
  have hsum : (∑ j : Fin L.length, L[j.val].extraCount) + L.length = listWeight L := by
    unfold listWeight
    calc (∑ j : Fin L.length, L[j.val].extraCount) + L.length
        = (∑ j : Fin L.length, L[j.val].extraCount) + ∑ _j : Fin L.length, 1 := by simp
      _ = ∑ j : Fin L.length, (L[j.val].extraCount + 1) := by rw [← Finset.sum_add_distrib]
      _ = (L.map SpineGadget.weight).sum := by
        rw [Fin.sum_univ_def]
        congr 1
        refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
        simp [SpineGadget.weight]
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  omega

/-! ### 3. Spine Path, Distances, and Unique Diametral Pair -/

private def spineCoord {L : List SpineGadget} : SpineVert L → ℕ
  | .inl i => i.val
  | .inr ⟨j, _⟩ => j.val + 3

private def spineEps {L : List SpineGadget} : SpineVert L → ℕ
  | .inl _ => 0
  | .inr ⟨j, a⟩ => if (L[j.val]).adjRoot a then 1 else 2

private lemma spineTree_adj_inl_succ (L : List SpineGadget) {n : ℕ} (hn : n + 1 < L.length + 6) :
    (spineTree L).Adj (.inl ⟨n, by omega⟩) (.inl ⟨n + 1, hn⟩) := by
  refine Or.inr ⟨(fun h ↦ by cases Fin.mk.inj (Sum.inl.inj h)), ?_⟩
  simp [spineParent]

/-- Canonical spine walk from `.inl 0` to `.inl ⟨n, hn⟩` of length `n`. -/
private def spinePrefixWalk (L : List SpineGadget) :
    ∀ (n : ℕ) (hn : n < L.length + 6), (spineTree L).Walk (spineRoot L) (.inl ⟨n, hn⟩)
  | 0, _ => .nil
  | n + 1, hn =>
    (spinePrefixWalk L n (by omega)).append
      (Walk.cons (spineTree_adj_inl_succ L hn) .nil)

private lemma spinePrefixWalk_length (L : List SpineGadget) (n : ℕ) (hn : n < L.length + 6) :
    (spinePrefixWalk L n hn).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [spinePrefixWalk, ih]

private lemma spinePrefixWalk_getVert (L : List SpineGadget) (n : ℕ) (hn : n < L.length + 6)
    (k : ℕ) (hk : k ≤ n) :
    (spinePrefixWalk L n hn).getVert k = .inl ⟨k, by omega⟩ := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ n ih =>
    rw [spinePrefixWalk, Walk.getVert_append, spinePrefixWalk_length]
    split_ifs with hlt
    · exact ih (by omega) (by omega)
    · rcases (by omega : k = n ∨ k = n + 1) with rfl | rfl
      · simp
      · simp

private lemma spinePrefixWalk_isPath (L : List SpineGadget) (n : ℕ) (hn : n < L.length + 6) :
    (spinePrefixWalk L n hn).IsPath := by
  rw [Walk.isPath_def, List.nodup_iff_injective_getElem]
  intro i j heq
  dsimp only at heq
  have hlen : (spinePrefixWalk L n hn).support.length = n + 1 := by
    rw [Walk.length_support, spinePrefixWalk_length]
  have hi : i.val ≤ n := by have := i.isLt; omega
  have hj : j.val ≤ n := by have := j.isLt; omega
  have h1 : (spinePrefixWalk L n hn).support[i.val] = .inl ⟨i.val, by omega⟩ := by
    rw [← Walk.getVert_eq_support_getElem _ (by rw [spinePrefixWalk_length]; exact hi),
      spinePrefixWalk_getVert L n hn i.val hi]
  have h2 : (spinePrefixWalk L n hn).support[j.val] = .inl ⟨j.val, by omega⟩ := by
    rw [← Walk.getVert_eq_support_getElem _ (by rw [spinePrefixWalk_length]; exact hj),
      spinePrefixWalk_getVert L n hn j.val hj]
  rw [h1, h2] at heq
  exact Fin.ext (Fin.mk.inj (Sum.inl.inj heq))

private lemma dist_triangle_conn {U : Type*} {G : SimpleGraph U} (hG : G.Connected)
    (a b c : U) : G.dist a c ≤ G.dist a b + G.dist b c := by
  obtain ⟨p, hp⟩ := (hG a b).exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := (hG b c).exists_walk_length_eq_dist
  rw [← hp, ← hq, ← Walk.length_append]; exact G.dist_le (p.append q)

private lemma spineTree_dist_le_absDiff (L : List SpineGadget) (x y : SpineVert L) :
    (spineTree L).dist x y ≤
      spineEps x + spineEps y + ((spineCoord x - spineCoord y) +
        (spineCoord y - spineCoord x)) := by
  have hconn := spineTree_connected L
  have hcoord_lt : ∀ z : SpineVert L, spineCoord z < L.length + 6 := by
    rintro (i | ⟨j, _⟩) <;> simp only [spineCoord] <;> omega
  have hinl : ∀ (a b : Fin (L.length + 6)),
      (spineTree L).dist (.inl a) (.inl b) ≤ (a.val - b.val) + (b.val - a.val) := by
    have haux : ∀ (d : ℕ) (a b : Fin (L.length + 6)), b.val = a.val + d →
        (spineTree L).dist (.inl a) (.inl b) ≤ d := by
      intro d
      induction d with
      | zero => intro a b hab; have : a = b := Fin.ext (by omega); subst this; simp
      | succ d ih =>
        intro a b hab
        let c : Fin (L.length + 6) := ⟨a.val + d, by omega⟩
        have h1 := ih a c rfl
        have h2 : (spineTree L).Adj (.inl c) (.inl b) := by
          have hb : b = ⟨a.val + d + 1, by omega⟩ := Fin.ext (by omega)
          rw [hb]; exact spineTree_adj_inl_succ L (by omega)
        have htri := dist_triangle_conn hconn (.inl a) (.inl c) (.inl b)
        have hcb : (spineTree L).dist (.inl c) (.inl b) = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr h2
        omega
    intro a b
    rcases le_total a.val b.val with h | h
    · have := haux (b.val - a.val) a b (by omega); omega
    · rw [SimpleGraph.dist_comm]; have := haux (a.val - b.val) b a (by omega); omega
  have hstep : ∀ z : SpineVert L, (spineTree L).dist z (.inl ⟨spineCoord z, hcoord_lt z⟩) ≤
      spineEps z := by
    rintro (i | ⟨j, a⟩)
    · simp [spineCoord, spineEps]
    · cases ha : (L[j.val]).adjRoot a
      · have h1 : (spineTree L).Adj (.inr ⟨j, a⟩) (.inr ⟨j, (L[j.val]).parentExtra a⟩) := by
          refine Or.inl ⟨by simp [spineRoot], ?_⟩; simp [spineParent, ha]
        have hp := SpineGadget.adjRoot_parentExtra (L[j.val]) a ha
        have h2 : (spineTree L).Adj (.inr ⟨j, (L[j.val]).parentExtra a⟩)
            (.inl ⟨j.val + 3, by omega⟩) := by
          refine Or.inl ⟨by simp [spineRoot], ?_⟩; simp [spineParent, hp]
        have htri := dist_triangle_conn hconn (.inr ⟨j, a⟩) (.inr ⟨j, (L[j.val]).parentExtra a⟩)
          (.inl ⟨j.val + 3, by omega⟩)
        have hd1 := SimpleGraph.dist_eq_one_iff_adj.mpr h1
        have hd2 := SimpleGraph.dist_eq_one_iff_adj.mpr h2
        simp only [spineCoord, spineEps, ha, Bool.false_eq_true, ↓reduceIte]; omega
      · have h1 : (spineTree L).Adj (.inr ⟨j, a⟩) (.inl ⟨j.val + 3, by omega⟩) := by
          refine Or.inl ⟨by simp [spineRoot], ?_⟩; simp [spineParent, ha]
        have hd1 := SimpleGraph.dist_eq_one_iff_adj.mpr h1
        simp only [spineCoord, spineEps, ha, ↓reduceIte]; omega
  have h1 := dist_triangle_conn hconn x (.inl ⟨spineCoord x, hcoord_lt x⟩) y
  have h2 := dist_triangle_conn hconn (.inl ⟨spineCoord x, hcoord_lt x⟩)
    (.inl ⟨spineCoord y, hcoord_lt y⟩) y
  have hx := hstep x
  have hy : (spineTree L).dist (.inl ⟨spineCoord y, hcoord_lt y⟩) y ≤ spineEps y := by
    rw [SimpleGraph.dist_comm]; exact hstep y
  have hmid := hinl ⟨spineCoord x, hcoord_lt x⟩ ⟨spineCoord y, hcoord_lt y⟩
  dsimp only at hmid; omega

private lemma spineTree_dist_le_max (L : List SpineGadget) (x y : SpineVert L) :
    (spineTree L).dist x y ≤ L.length + 5 := by
  have h := spineTree_dist_le_absDiff L x y
  have hbd : ∀ z : SpineVert L, spineEps z ≤ spineCoord z ∧
      spineCoord z + spineEps z ≤ L.length + 5 := by
    rintro (i | ⟨j, a⟩)
    · simp only [spineCoord, spineEps]; omega
    · simp only [spineCoord, spineEps]; split_ifs <;> omega
  have hx := hbd x; have hy := hbd y; omega

private lemma spineTree_dist_root_end (L : List SpineGadget) :
    (spineTree L).dist (spineRoot L) (spineEnd L) = L.length + 5 := by
  classical
  have hT := spineTree_isTree L
  let p := spinePrefixWalk L (L.length + 5) (by omega)
  have hp : p.IsPath := spinePrefixWalk_isPath L (L.length + 5) (by omega)
  have hplen : p.length = L.length + 5 := spinePrefixWalk_length L (L.length + 5) (by omega)
  obtain ⟨q, hq⟩ := (hT.connected (spineRoot L) (spineEnd L)).exists_walk_length_eq_dist
  have hqp : q.bypass = p :=
    (hT.existsUnique_path (spineRoot L) (spineEnd L)).unique q.bypass_isPath hp
  have hle : p.length ≤ q.length := hqp ▸ q.length_bypass_le_length
  have hge : (spineTree L).dist (spineRoot L) (spineEnd L) ≤ p.length := (spineTree L).dist_le p
  omega

private lemma spineTree_dist_eq_max_iff (L : List SpineGadget) (x y : SpineVert L) :
    (spineTree L).dist x y = L.length + 5 ↔
      (x = spineRoot L ∧ y = spineEnd L) ∨ (x = spineEnd L ∧ y = spineRoot L) := by
  constructor
  · intro hxy
    have h := spineTree_dist_le_absDiff L x y
    have hbd : ∀ z : SpineVert L, spineEps z ≤ spineCoord z ∧
        spineCoord z + spineEps z ≤ L.length + 5 := by
      rintro (i | ⟨j, a⟩)
      · simp only [spineCoord, spineEps]; omega
      · simp only [spineCoord, spineEps]; split_ifs <;> omega
    have hlow : ∀ z : SpineVert L, spineCoord z = spineEps z → z = spineRoot L := by
      rintro (i | ⟨j, a⟩) hz
      · exact congrArg Sum.inl (Fin.ext (by simpa [spineCoord, spineEps] using hz))
      · simp only [spineCoord, spineEps] at hz; split_ifs at hz <;> omega
    have hhigh : ∀ z : SpineVert L, spineCoord z + spineEps z = L.length + 5 → z = spineEnd L := by
      rintro (i | ⟨j, a⟩) hz
      · exact congrArg Sum.inl (Fin.ext (by simpa [spineCoord, spineEps] using hz))
      · simp only [spineCoord, spineEps] at hz; split_ifs at hz <;> omega
    have hx := hbd x; have hy := hbd y
    rcases le_total (spineCoord x) (spineCoord y) with hle | hge
    · exact Or.inl ⟨hlow x (by omega), hhigh y (by omega)⟩
    · exact Or.inr ⟨hhigh x (by omega), hlow y (by omega)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact spineTree_dist_root_end L
    · rw [SimpleGraph.dist_comm]; exact spineTree_dist_root_end L

/-! ### 4. 2-to-1 Isomorphism Rigidity -/

private lemma spineTree_degree_adjRoot (L : List SpineGadget) [DecidableRel (spineTree L).Adj]
    (j : Fin L.length) (a : Fin (L[j.val].extraCount)) (ha : (L[j.val]).adjRoot a = true) :
    (spineTree L).degree (.inr ⟨j, a⟩) =
      1 + (Finset.univ.filter fun b : Fin (L[j.val].extraCount) ↦
        (L[j.val]).adjRoot b = false ∧ (L[j.val]).parentExtra b = a).card := by
  classical
  rw [← card_neighborFinset_eq_degree]
  let S := Finset.univ.filter fun b : Fin (L[j.val].extraCount) ↦
    (L[j.val]).adjRoot b = false ∧ (L[j.val]).parentExtra b = a
  have hnb : (spineTree L).neighborFinset (.inr ⟨j, a⟩) =
      insert (.inl ⟨j.val + 3, by omega⟩) (S.image fun b ↦ (.inr ⟨j, b⟩ : SpineVert L)) := by
    ext z
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, S]
    constructor
    · rintro (⟨_, hp⟩ | ⟨hz, hp⟩)
      · left; simp only [spineParent, ha, ↓reduceIte] at hp; exact hp.symm
      · right
        rcases z with i | ⟨j', b⟩
        · exfalso; simp only [spineParent] at hp; split_ifs at hp; simp [spineRoot] at hp
        · cases hb : (L[j'.val]).adjRoot b
          · simp only [spineParent, hb, Bool.false_eq_true, ↓reduceIte] at hp
            have hsig := Sum.inr.inj hp
            have hjj : j' = j := congrArg Sigma.fst hsig
            subst hjj
            have hpb : (L[j'.val]).parentExtra b = a := eq_of_heq (Sigma.mk.inj hsig).2
            exact ⟨b, ⟨hb, hpb⟩, rfl⟩
          · simp only [spineParent, hb, ↓reduceIte] at hp; cases hp
    · rintro (rfl | ⟨b, ⟨hb, hpb⟩, rfl⟩)
      · exact Or.inl ⟨by simp [spineRoot], by simp [spineParent, ha]⟩
      · exact Or.inr ⟨by simp [spineRoot], by simp [spineParent, hb, hpb]⟩
  rw [hnb, Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective]
  · dsimp only [S]; omega
  · intro b₁ b₂ h; exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2

private lemma spineTree_outsideDegCount (L : List SpineGadget) [DecidableRel (spineTree L).Adj]
    (j : Fin L.length) (d : ℕ) :
    (Finset.univ.filter fun z : SpineVert L ↦
      (spineTree L).Adj (.inl ⟨j.val + 3, by omega⟩) z ∧
        (∀ i : Fin (L.length + 6), z ≠ .inl i) ∧
        (spineTree L).degree z = d).card = (L[j.val]).rootDegCount d := by
  classical
  unfold SpineGadget.rootDegCount
  let A := Finset.univ.filter fun a : Fin (L[j.val].extraCount) ↦
    (L[j.val]).adjRoot a = true ∧
      1 + (Finset.univ.filter fun b : Fin (L[j.val].extraCount) ↦
        (L[j.val]).adjRoot b = false ∧ (L[j.val]).parentExtra b = a).card = d
  let B := Finset.univ.filter fun z : SpineVert L ↦
    (spineTree L).Adj (.inl ⟨j.val + 3, by omega⟩) z ∧
      (∀ i : Fin (L.length + 6), z ≠ .inl i) ∧ (spineTree L).degree z = d
  have hB : B = A.image fun a ↦ (.inr ⟨j, a⟩ : SpineVert L) := by
    ext z
    simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hadj, hnot, hdeg⟩
      rcases z with i | ⟨j', a⟩
      · exact absurd rfl (hnot i)
      · rcases hadj with ⟨_, hp⟩ | ⟨_, hp⟩
        · simp only [spineParent] at hp; split_ifs at hp <;> simp [spineRoot] at hp
        · cases ha : (L[j'.val]).adjRoot a
          · simp only [spineParent, ha, Bool.false_eq_true, ↓reduceIte] at hp; cases hp
          · simp only [spineParent, ha, ↓reduceIte] at hp
            have hjj : j' = j := Fin.ext (by have := Fin.mk.inj (Sum.inl.inj hp); omega)
            subst hjj
            refine ⟨a, ⟨ha, ?_⟩, rfl⟩
            have hd := spineTree_degree_adjRoot L j' a ha
            convert hdeg using 1
            exact hd.symm
    · rintro ⟨a, ⟨ha, hdeg⟩, rfl⟩
      refine ⟨Or.inr ⟨by simp [spineRoot], by simp [spineParent, ha]⟩,
        (fun _ h ↦ by cases h), ?_⟩
      have hd := spineTree_degree_adjRoot L j a ha
      convert hdeg using 1
  change B.card = A.card
  rw [hB, Finset.card_image_of_injective]
  intro a₁ a₂ h; exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2

/-- **2-to-1 isomorphism rigidity**: two gadget sequences produce isomorphic spine trees only if
they are equal or reverses of each other. -/
private lemma spineTree_iso_imp_eq_or_reverse {L₁ L₂ : List SpineGadget}
    (e : spineTree L₁ ≃g spineTree L₂) : L₁ = L₂ ∨ L₁ = L₂.reverse := by
  classical
  have hlen : L₁.length = L₂.length := by
    have h1 : L₁.length + 5 ≤ L₂.length + 5 := by
      rw [← spineTree_dist_root_end L₁, ← e.dist_eq]
      exact spineTree_dist_le_max L₂ _ _
    have h2 : L₂.length + 5 ≤ L₁.length + 5 := by
      rw [← spineTree_dist_root_end L₂, ← e.symm.dist_eq]
      exact spineTree_dist_le_max L₁ _ _
    omega
  have hdist_ends : (spineTree L₂).dist (e (spineRoot L₁)) (e (spineEnd L₁)) = L₂.length + 5 := by
    rw [e.dist_eq, spineTree_dist_root_end L₁, hlen]
  have hT₂ := spineTree_isTree L₂
  let p₁ := spinePrefixWalk L₁ (L₁.length + 5) (by omega)
  let p₂ := spinePrefixWalk L₂ (L₂.length + 5) (by omega)
  have hp₁ : p₁.IsPath := spinePrefixWalk_isPath L₁ (L₁.length + 5) (by omega)
  have hp₂ : p₂.IsPath := spinePrefixWalk_isPath L₂ (L₂.length + 5) (by omega)
  have hdeg_transfer : ∀ (j₁ : Fin L₁.length) (j₂ : Fin L₂.length),
      e (.inl ⟨j₁.val + 3, by omega⟩) = .inl ⟨j₂.val + 3, by omega⟩ →
      (∀ z : SpineVert L₁, (∀ i, z ≠ .inl i) ↔ (∀ i, e z ≠ .inl i)) →
      L₁[j₁.val] = L₂[j₂.val] := by
    intro j₁ j₂ hj hnot
    have hcnt : ∀ d : ℕ, (L₁[j₁.val]).rootDegCount d = (L₂[j₂.val]).rootDegCount d := fun d ↦ by
      rw [← spineTree_outsideDegCount L₁ j₁ d, ← spineTree_outsideDegCount L₂ j₂ d]
      refine Finset.card_bij (fun z _ ↦ e z) (fun z hz ↦ ?_) (fun z₁ _ z₂ _ h ↦ e.injective h)
        (fun w hw ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        refine ⟨hj ▸ e.map_rel_iff.mpr hz.1, (hnot z).mp hz.2.1, ?_⟩
        rw [e.degree_eq z]; exact hz.2.2
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩,
          e.apply_symm_apply w⟩
        · exact e.map_rel_iff.mp (by rw [hj, e.apply_symm_apply]; exact hw.1)
        · exact (hnot (e.symm w)).mpr (by simpa using hw.2.1)
        · rw [← e.degree_eq (e.symm w), e.apply_symm_apply]; exact hw.2.2
    exact SpineGadget.eq_of_rootDegCount_eq (hcnt 1) (hcnt 2) (hcnt 3)
  rcases (spineTree_dist_eq_max_iff L₂ _ _).mp hdist_ends with ⟨h0, hend⟩ | ⟨h0, hend⟩
  · left
    have hmap_eq : ∀ k (hk : k < L₁.length + 6), e (.inl ⟨k, hk⟩) = .inl ⟨k, by omega⟩ := by
      intro k hk
      have h0' : e.toHom (spineRoot L₁) = spineRoot L₂ := h0
      have hend' : e.toHom (.inl ⟨L₁.length + 5, by omega⟩) = .inl ⟨L₂.length + 5, by omega⟩ := hend
      let q : (spineTree L₂).Walk (spineRoot L₂) (.inl ⟨L₂.length + 5, by omega⟩) :=
        (p₁.map e.toHom).copy h0' hend'
      have hq : q.IsPath := by
        simpa only [q, Walk.isPath_copy] using hp₁.map (f := e.toHom) e.injective
      have hqp : q = p₂ :=
        (hT₂.existsUnique_path (spineRoot L₂) (.inl ⟨L₂.length + 5, by omega⟩)).unique hq hp₂
      have hv := congrArg (fun w ↦ w.getVert k) hqp
      dsimp only [q, p₁, p₂] at hv
      rw [Walk.getVert_copy, Walk.getVert_map, spinePrefixWalk_getVert L₁ _ _ k (by omega),
        spinePrefixWalk_getVert L₂ _ _ k (by omega)] at hv
      exact hv
    have hnot : ∀ z : SpineVert L₁, (∀ i, z ≠ .inl i) ↔ (∀ i, e z ≠ .inl i) := by
      intro z
      constructor
      · intro hz i heq
        exact hz ⟨i.val, by omega⟩ (e.injective (heq.trans (hmap_eq i.val (by omega)).symm))
      · intro hz i heq; subst heq; exact hz ⟨i.val, by omega⟩ (hmap_eq i.val i.isLt)
    refine List.ext_getElem hlen fun j hj₁ hj₂ ↦
      hdeg_transfer ⟨j, hj₁⟩ ⟨j, hj₂⟩ (hmap_eq (j + 3) (by omega)) hnot
  · right
    have hmap_eq : ∀ k (hk : k < L₁.length + 6),
        e (.inl ⟨k, hk⟩) = .inl ⟨L₂.length + 5 - k, by omega⟩ := by
      intro k hk
      have h0' : e.toHom (spineRoot L₁) = .inl ⟨L₂.length + 5, by omega⟩ := h0
      have hend' : e.toHom (.inl ⟨L₁.length + 5, by omega⟩) = spineRoot L₂ := hend
      let q : (spineTree L₂).Walk (.inl ⟨L₂.length + 5, by omega⟩) (spineRoot L₂) :=
        (p₁.map e.toHom).copy h0' hend'
      have hq : q.IsPath := by
        simpa only [q, Walk.isPath_copy] using hp₁.map (f := e.toHom) e.injective
      have hqp : q = p₂.reverse :=
        (hT₂.existsUnique_path (.inl ⟨L₂.length + 5, by omega⟩) (spineRoot L₂)).unique hq
          hp₂.reverse
      have hv := congrArg (fun w ↦ w.getVert k) hqp
      dsimp only [q, p₁, p₂] at hv
      rw [Walk.getVert_copy, Walk.getVert_map, Walk.getVert_reverse, spinePrefixWalk_length,
        spinePrefixWalk_getVert L₁ _ _ k (by omega),
        spinePrefixWalk_getVert L₂ _ _ (L₂.length + 5 - k) (by omega)] at hv
      exact hv
    have hnot : ∀ z : SpineVert L₁, (∀ i, z ≠ .inl i) ↔ (∀ i, e z ≠ .inl i) := by
      intro z
      constructor
      · intro hz i heq
        have hback := hmap_eq (L₂.length + 5 - i.val) (by omega)
        have hfin : (⟨L₂.length + 5 - (L₂.length + 5 - i.val), by omega⟩ : Fin (L₂.length + 6)) =
            i := Fin.ext (by dsimp only; omega)
        rw [hfin] at hback
        exact hz ⟨L₂.length + 5 - i.val, by omega⟩ (e.injective (heq.trans hback.symm))
      · intro hz i heq; subst heq; exact hz ⟨L₂.length + 5 - i.val, by omega⟩ (hmap_eq i.val i.isLt)
    refine List.ext_getElem (by simp [hlen]) fun j hj₁ hj₂ ↦ ?_
    rw [List.getElem_reverse]
    have hidx : e (.inl ⟨j + 3, by omega⟩) = .inl ⟨(L₂.length - 1 - j) + 3, by omega⟩ := by
      rw [hmap_eq (j + 3) (by omega)]; congr 1; ext; dsimp only; omega
    exact hdeg_transfer ⟨j, hj₁⟩ ⟨L₂.length - 1 - j, by omega⟩ hidx hnot

/-! ### 5. Generating Recurrence and Exponential Lower Bound -/

/-- Explicit finite family of `SpineGadget` lists of total weight `k`. -/
private def gadgetLists : ℕ → Finset (List SpineGadget)
  | 0 => {[]}
  | 1 => {[.g1]}
  | 2 => {[.g1, .g1], [.g2]}
  | 3 => {[.g1, .g1, .g1], [.g1, .g2], [.g2, .g1], [.g3a], [.g3b]}
  | k + 4 =>
      ((gadgetLists (k + 3)).image (.g1 :: ·)) ∪
      ((gadgetLists (k + 2)).image (.g2 :: ·)) ∪
      ((gadgetLists (k + 1)).image (.g3a :: ·)) ∪
      ((gadgetLists (k + 1)).image (.g3b :: ·)) ∪
      ((gadgetLists k).image (.g4a :: ·)) ∪
      ((gadgetLists k).image (.g4b :: ·)) ∪
      ((gadgetLists k).image (.g4c :: ·))

private lemma listWeight_of_mem_gadgetLists :
    ∀ k L, L ∈ gadgetLists k → listWeight L = k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => intro L hL; simp only [gadgetLists, Finset.mem_singleton] at hL; subst hL; rfl
    | 1 => intro L hL; simp only [gadgetLists, Finset.mem_singleton] at hL; subst hL; rfl
    | 2 =>
      intro L hL; simp only [gadgetLists, Finset.mem_insert, Finset.mem_singleton] at hL
      rcases hL with rfl | rfl <;> rfl
    | 3 =>
      intro L hL; simp only [gadgetLists, Finset.mem_insert, Finset.mem_singleton] at hL
      rcases hL with rfl | rfl | rfl | rfl | rfl <;> rfl
    | k + 4 =>
      intro L hL
      simp only [gadgetLists, Finset.mem_union, Finset.mem_image] at hL
      rcases hL with (((((⟨L', h', rfl⟩ | ⟨L', h', rfl⟩) | ⟨L', h', rfl⟩) | ⟨L', h', rfl⟩) |
        ⟨L', h', rfl⟩) | ⟨L', h', rfl⟩) | ⟨L', h', rfl⟩ <;>
        (have hw := ih _ (by omega) L' h'; simp [listWeight_cons, SpineGadget.weight,
          SpineGadget.extraCount, hw]; omega)

private lemma card_gadgetLists_add_four (k : ℕ) :
    (gadgetLists (k + 4)).card =
      (gadgetLists (k + 3)).card + (gadgetLists (k + 2)).card +
        2 * (gadgetLists (k + 1)).card + 3 * (gadgetLists k).card := by
  have hdisj : ∀ (g₁ g₂ : SpineGadget) (S₁ S₂ : Finset (List SpineGadget)), g₁ ≠ g₂ →
      Disjoint (S₁.image (g₁ :: ·)) (S₂.image (g₂ :: ·)) := by
    intro g₁ g₂ S₁ S₂ hne
    rw [Finset.disjoint_left]
    intro L h1 h2
    obtain ⟨L₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨L₂, _, heq⟩ := Finset.mem_image.mp h2
    exact hne (List.cons.inj heq).1.symm
  have hcons : ∀ g : SpineGadget, Function.Injective (fun L : List SpineGadget ↦ g :: L) :=
    fun _ _ _ h ↦ (List.cons.inj h).2
  conv_lhs => rw [gadgetLists]
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · repeat rw [Finset.card_image_of_injective _ (hcons _)]
    omega
  all_goals
    repeat
      first | exact hdisj _ _ _ _ (by decide) | (rw [Finset.disjoint_union_left]; constructor)

private lemma card_gadgetLists_ge_exp (k : ℕ) :
    (1 / 5 : ℝ) * (21 / 10 : ℝ) ^ k ≤ ((gadgetLists k).card : ℝ) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 =>
      have hc : (gadgetLists 0).card = 1 := by decide
      rw [hc]; norm_num
    | 1 =>
      have hc : (gadgetLists 1).card = 1 := by decide
      rw [hc]; norm_num
    | 2 =>
      have hc : (gadgetLists 2).card = 2 := by decide
      rw [hc]; norm_num
    | 3 =>
      have hc : (gadgetLists 3).card = 5 := by decide
      rw [hc]; norm_num
    | k + 4 =>
      rw [card_gadgetLists_add_four k]
      push_cast
      have h0 := ih k (by omega)
      have h1 := ih (k + 1) (by omega)
      have h2 := ih (k + 2) (by omega)
      have h3 := ih (k + 3) (by omega)
      have hpow : (0 : ℝ) ≤ (21 / 10 : ℝ) ^ k := by positivity
      have hstep : (1 / 5 : ℝ) * (21 / 10 : ℝ) ^ (k + 4) ≤
          (1 / 5 : ℝ) * (21 / 10 : ℝ) ^ (k + 3) + (1 / 5 : ℝ) * (21 / 10 : ℝ) ^ (k + 2) +
            2 * ((1 / 5 : ℝ) * (21 / 10 : ℝ) ^ (k + 1)) +
              3 * ((1 / 5 : ℝ) * (21 / 10 : ℝ) ^ k) := by
        have hr : (21 / 10 : ℝ) ^ (k + 4) = (21 / 10 : ℝ) ^ k * (21 / 10 : ℝ) ^ 4 := by ring
        have hr3 : (21 / 10 : ℝ) ^ (k + 3) = (21 / 10 : ℝ) ^ k * (21 / 10 : ℝ) ^ 3 := by ring
        have hr2 : (21 / 10 : ℝ) ^ (k + 2) = (21 / 10 : ℝ) ^ k * (21 / 10 : ℝ) ^ 2 := by ring
        have hr1 : (21 / 10 : ℝ) ^ (k + 1) = (21 / 10 : ℝ) ^ k * (21 / 10 : ℝ) := by ring
        rw [hr, hr3, hr2, hr1]
        nlinarith
      linarith

/-! ### 6. Main Exponential Lower Bound on `unlabeledTreeCount` -/

/-- Transport `spineTree L` onto `Fin n` whenever `listWeight L + 6 = n`. -/
private noncomputable def spineTreeFin {n : ℕ} (L : List SpineGadget)
    (h : listWeight L + 6 = n) : SimpleGraph (Fin n) :=
  let e : SpineVert L ≃ Fin n := Fintype.equivFinOfCardEq ((card_spineVert L).trans h)
  { Adj := fun u v ↦ (spineTree L).Adj (e.symm u) (e.symm v)
    symm := ⟨fun _ _ h' ↦ h'.symm⟩
    loopless := ⟨fun u hu ↦ (spineTree L).loopless.irrefl (e.symm u) hu⟩ }

private noncomputable def spineTreeFinIso {n : ℕ} (L : List SpineGadget)
    (h : listWeight L + 6 = n) : spineTree L ≃g spineTreeFin L h where
  toEquiv := Fintype.equivFinOfCardEq ((card_spineVert L).trans h)
  map_rel_iff' := by
    intro a b
    dsimp only [spineTreeFin]
    simp

/-- **Elementary exponential lower bound on unlabeled trees** (replacing Otter's asymptotics in
the proof of Theorem 1.5 and Corollary 5.3): for every $n \ge 6$,
$$ \frac{1}{10}\left(\frac{21}{10}\right)^{n - 6} \le |\mathcal{T}_n|. $$ -/
theorem unlabeledTreeCount_ge_exp {n : ℕ} (hn : 6 ≤ n) :
    (1 / 10 : ℝ) * (21 / 10 : ℝ) ^ (n - 6) ≤ (unlabeledTreeCount n : ℝ) := by
  classical
  let φ : List SpineGadget → UnlabeledGraph n := fun L ↦
    if h : listWeight L + 6 = n then Quotient.mk (isoSetoid (Fin n)) (spineTreeFin L h)
    else default
  let trees : Finset (UnlabeledGraph n) := Finset.univ.filter fun C ↦ IsUnlabeledTree C
  have htrees_card : trees.card = unlabeledTreeCount n := by
    rw [unlabeledTreeCount_def, unlabeledCount_def, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have hmaps : ∀ L ∈ gadgetLists (n - 6), φ L ∈ trees := by
    intro L hL
    have hw : listWeight L + 6 = n := by
      have := listWeight_of_mem_gadgetLists (n - 6) L hL; omega
    simp only [trees, Finset.mem_filter, Finset.mem_univ, true_and, φ, hw, ↓reduceDIte,
      isUnlabeledTree_iff]
    exact ⟨spineTreeFin L hw, rfl, (spineTreeFinIso L hw).isTree_iff.mp (spineTree_isTree L)⟩
  have hfiber : ∀ C ∈ trees, ((gadgetLists (n - 6)).filter fun L ↦ φ L = C).card ≤ 2 := by
    intro C _
    by_cases hne : ((gadgetLists (n - 6)).filter fun L ↦ φ L = C).Nonempty
    · obtain ⟨L₀, hL₀⟩ := hne
      have hL₀_mem := (Finset.mem_filter.mp hL₀).1
      have hL₀_eq := (Finset.mem_filter.mp hL₀).2
      have hsub : ((gadgetLists (n - 6)).filter fun L ↦ φ L = C) ⊆ {L₀, L₀.reverse} := by
        intro L hL
        have hL_mem := (Finset.mem_filter.mp hL).1
        have hL_eq := (Finset.mem_filter.mp hL).2
        have hw : listWeight L + 6 = n := by
          have := listWeight_of_mem_gadgetLists (n - 6) L hL_mem; omega
        have hw₀ : listWeight L₀ + 6 = n := by
          have := listWeight_of_mem_gadgetLists (n - 6) L₀ hL₀_mem; omega
        have hq : Quotient.mk (isoSetoid (Fin n)) (spineTreeFin L hw) =
            Quotient.mk (isoSetoid (Fin n)) (spineTreeFin L₀ hw₀) := by
          have hφ : φ L = φ L₀ := hL_eq.trans hL₀_eq.symm
          simpa only [φ, hw, hw₀, ↓reduceDIte] using hφ
        obtain ⟨eFin⟩ := (isoSetoid_iff _ _).mp (Quotient.exact hq)
        have e : spineTree L ≃g spineTree L₀ :=
          ((spineTreeFinIso L hw).trans eFin).trans (spineTreeFinIso L₀ hw₀).symm
        rcases spineTree_iso_imp_eq_or_reverse e with rfl | rfl <;> simp
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hcount : (gadgetLists (n - 6)).card ≤ 2 * unlabeledTreeCount n := by
    rw [← htrees_card, Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ C ∈ trees, ((gadgetLists (n - 6)).filter fun L ↦ φ L = C).card
        ≤ ∑ _C ∈ trees, 2 := Finset.sum_le_sum hfiber
      _ = trees.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 * trees.card := Nat.mul_comm _ _
  have hcount_r : ((gadgetLists (n - 6)).card : ℝ) ≤ 2 * (unlabeledTreeCount n : ℝ) := by
    exact_mod_cast hcount
  have hexp := card_gadgetLists_ge_exp (n - 6)
  linarith

end Papers.arxiv_2610_06899
