module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ketan M. Patel, "Graph-theoretic
   determination of massless modes in latticized theory-space models", arXiv:2604.20138 (v2),
   https://arxiv.org/abs/2604.20138, DOI: https://doi.org/10.1007/JHEP10(2026)201. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20138.BipartiteMatching

/-!
# Alternating Paths and Symmetric-Difference Matching Augmentation

This module formalizes alternating paths, augmenting paths, and symmetric-difference matching
augmentation `(M \ P) ∪ (P \ M)` in Section 2 (`\label{sec:graph}`) of Ketan M. Patel,
*Graph-theoretic determination of massless modes in latticized theory-space models*
(`arXiv:2604.20138v2`), under standard Lean axioms:

1. **Alternating and augmenting paths** (`IsAltWalk`, `IsAugmentingWalk`, `IsSubgraphAltWalk`,
   `IsSubgraphAugmentingWalk`): simple paths alternating between unmatched and matched edges,
   joining two distinct exposed vertices.
2. **Symmetric-difference augmentation and even-path shifting** (`augmentAlongWalk`,
   `matchedOn_augmentAlongWalk`, `augmentAlongWalk_even`): flipping matched and unmatched edges
   along an augmenting path increases the matched vertex count by `2`, while flipping along an
   even-length alternating path from an exposed vertex preserves cardinality and shifts the
   exposed endpoint.
3. **Subgraph augmentation formula** (`augmentMatchingSubgraph`, `augmentMatchingSubgraph_spec`,
   `spanningCoe_edgeSet_augmentMatchingSubgraph`): switching a subgraph matching `M` along an
   `M`-augmenting path `P` produces a matching subgraph with edge set `(M \ P) ∪ (P \ M)` and
   cardinality `|M| + 1`.

## Main declarations

- `IsAltWalk`, `IsAugmentingWalk`, `IsSubgraphAltWalk`, `IsSubgraphAugmentingWalk`: alternating
  and augmenting simple walks for partial-involution and subgraph matchings.
- `augmentAlongWalk`, `matchedOn_augmentAlongWalk`, `augmentAlongWalk_even`: symmetric-difference
  augmentation along odd-length augmenting paths and even-length alternating paths.
- `isSubgraphAltWalk_iff_isAltWalk`, `isSubgraphAugmentingWalk_iff_isAugmentingWalk`: equivalence
  between subgraph and partial-involution alternating/augmenting walks.
- `augmentMatchingSubgraph`, `augmentMatchingSubgraph_spec`,
  `spanningCoe_edgeSet_augmentMatchingSubgraph`: subgraph augmentation `(M \ P) ∪ (P \ M)`.

## Source correspondence

Corresponds to `matching_v2.tex`, Section 2 (`\label{sec:graph}`),
formalized under standard Lean axioms:
- Section 2, alternating and augmenting paths: `IsAltWalk`, `IsAugmentingWalk`,
  `IsSubgraphAltWalk`, `IsSubgraphAugmentingWalk`.
- Section 2, symmetric-difference replacement `(M \ P) ∪ (P \ M)`: `augmentAlongWalk`,
  `matchedOn_augmentAlongWalk`, `augmentMatchingSubgraph`,
  `spanningCoe_edgeSet_augmentMatchingSubgraph`.
-/

public section

namespace Papers.arxiv_2604_20138

open Finset SimpleGraph

section AlternatingWalks

variable {V : Type*}

/-- Recursive predicate stating that a walk `p : G.Walk u v` alternates between edges outside `m`
(when `startMatched = false`) and edges inside `m` (when `startMatched = true`). -/
@[expose]
def IsAltWalk {G : SimpleGraph V} (m : V → Option V) :
    Bool → ∀ {u v : V}, G.Walk u v → Prop
  | _, _, _, .nil => True
  | false, u, _, Walk.cons (v := y) _ rest => m u ≠ some y ∧ IsAltWalk m true rest
  | true, u, _, Walk.cons (v := y) _ rest => m u = some y ∧ IsAltWalk m false rest

@[simp]
lemma isAltWalk_nil {G : SimpleGraph V} (m : V → Option V) (b : Bool) (u : V) :
    IsAltWalk (G := G) m b (.nil : G.Walk u u) :=
  trivial

@[simp]
lemma isAltWalk_false_cons {G : SimpleGraph V} (m : V → Option V) {u y v : V}
    (hadj : G.Adj u y) (rest : G.Walk y v) :
    IsAltWalk m false (.cons hadj rest) ↔ m u ≠ some y ∧ IsAltWalk m true rest :=
  Iff.rfl

@[simp]
lemma isAltWalk_true_cons {G : SimpleGraph V} (m : V → Option V) {u y v : V}
    (hadj : G.Adj u y) (rest : G.Walk y v) :
    IsAltWalk m true (.cons hadj rest) ↔ m u = some y ∧ IsAltWalk m false rest :=
  Iff.rfl

/-- An **`m`-augmenting path** between two distinct exposed vertices `u ≠ v` (`m u = none` and
`m v = none`) is a simple path `p : G.Walk u v` whose edges alternate between `E \ m` and `m`,
starting with an unmatched edge. -/
@[expose]
def IsAugmentingWalk {G : SimpleGraph V} (m : V → Option V) {u v : V} (p : G.Walk u v) : Prop :=
  u ≠ v ∧ m u = none ∧ m v = none ∧ p.IsPath ∧ IsAltWalk m false p

lemma isAugmentingWalk_def {G : SimpleGraph V} (m : V → Option V) {u v : V} (p : G.Walk u v) :
    IsAugmentingWalk m p ↔ u ≠ v ∧ m u = none ∧ m v = none ∧ p.IsPath ∧ IsAltWalk m false p :=
  Iff.rfl

@[simp, grind =]
lemma isAugmentingWalk_iff {G : SimpleGraph V} {m : V → Option V} {u v : V} {p : G.Walk u v} :
    IsAugmentingWalk m p ↔ u ≠ v ∧ m u = none ∧ m v = none ∧ p.IsPath ∧ IsAltWalk m false p :=
  Iff.rfl

/-- Symmetric-difference switching of a partial-involution matching `m` along a walk `p`:
recursively deletes each matched step `(w, y)` and inserts each unmatched step `(u, w)`. -/
noncomputable def augmentAlongWalk [DecidableEq V] {G : SimpleGraph V} (m : V → Option V) :
    ∀ {u v : V}, G.Walk u v → (V → Option V)
  | _, _, .nil => m
  | u, _, Walk.cons (v := w) _ .nil =>
      fun x ↦ if x = u then some w else if x = w then some u else m x
  | u, _, Walk.cons (v := w) _ (Walk.cons (v := y) _ rest) =>
      let m_del : V → Option V := fun x ↦ if x = w ∨ x = y then none else m x
      let m' := augmentAlongWalk m_del rest
      fun x ↦ if x = u then some w else if x = w then some u else m' x

@[simp]
lemma augmentAlongWalk_nil [DecidableEq V] {G : SimpleGraph V} (m : V → Option V) (u : V) :
    augmentAlongWalk m (.nil : G.Walk u u) = m := by
  rfl

@[simp]
lemma augmentAlongWalk_cons_nil [DecidableEq V] {G : SimpleGraph V} (m : V → Option V)
    {u w : V} (hadj : G.Adj u w) :
    augmentAlongWalk m (.cons hadj .nil) =
      fun x ↦ if x = u then some w else if x = w then some u else m x := by
  rfl

@[simp]
lemma augmentAlongWalk_cons_cons [DecidableEq V] {G : SimpleGraph V} (m : V → Option V)
    {u w y v : V} (hadj₁ : G.Adj u w) (hadj₂ : G.Adj w y) (rest : G.Walk y v) :
    augmentAlongWalk m (.cons hadj₁ (.cons hadj₂ rest)) =
      fun x ↦ if x = u then some w else if x = w then some u else
        augmentAlongWalk (fun t ↦ if t = w ∨ t = y then none else m t) rest x := by
  rfl

private lemma deletePair_isMatchOn [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {m : V → Option V} (hm : G.IsMatchOn S m) {w y : V} (hmwy : m w = some y) :
    let m_del : V → Option V := fun x ↦ if x = w ∨ x = y then none else m x
    G.IsMatchOn S m_del ∧ matchedOn S m = matchedOn S m_del + 2 := by
  rw [isMatchOn_def] at hm
  have hmyw : m y = some w := hm.2 w y hmwy
  have hwS : w ∈ S := (hm.1 w y hmwy).1
  have hyS : y ∈ S := (hm.1 w y hmwy).2.1
  have hwy : w ≠ y := G.ne_of_adj (hm.1 w y hmwy).2.2
  let m_del : V → Option V := fun x ↦ if x = w ∨ x = y then none else m x
  refine ⟨isMatchOn_def G S m_del |>.mpr ⟨fun x z hxz ↦ ?_, fun x z hxz ↦ ?_⟩, ?_⟩
  · simp only [m_del] at hxz
    split_ifs at hxz with h
    exact hm.1 x z hxz
  · simp only [m_del] at hxz ⊢
    split_ifs at hxz with h
    have hzw : z ≠ w := fun hzw ↦ by
      have := hm.2 x z hxz; rw [hzw, hmwy] at this
      exact h (Or.inr (Option.some.inj this).symm)
    have hzy : z ≠ y := fun hzy ↦ by
      have := hm.2 x z hxz; rw [hzy, hmyw] at this
      exact h (Or.inl (Option.some.inj this).symm)
    simp [hzw, hzy, hm.2 x z hxz]
  · have hfilt : (S.filter fun x ↦ (m x).isSome) =
        insert w (insert y (S.filter fun x ↦ (m_del x).isSome)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, m_del]
      by_cases hxw : x = w
      · subst hxw; simp [hwS, hmwy]
      · by_cases hxy : x = y
        · subst hxy; simp [hyS, hmyw]
        · simp [hxw, hxy]
    rw [matchedOn_def, matchedOn_def, hfilt,
      Finset.card_insert_of_notMem (by simp [hwy, m_del]),
      Finset.card_insert_of_notMem (by simp [m_del])]

private lemma isAltWalk_deletePair_tail [DecidableEq V] {G : SimpleGraph V} {m : V → Option V}
    {w y v : V} (rest : G.Walk y v) (hw_not : w ∉ rest.support) (hp : rest.IsPath)
    (halt : IsAltWalk m false rest) :
    IsAltWalk (fun x ↦ if x = w ∨ x = y then none else m x) false rest := by
  let m_del : V → Option V := fun x ↦ if x = w ∨ x = y then none else m x
  cases rest with
  | nil => trivial
  | @cons y z v hadj r =>
    refine ⟨by simp, ?_⟩
    have hy_not : y ∉ r.support := (Walk.cons_isPath_iff hadj r).mp hp |>.2
    have hw_not_r : w ∉ r.support := fun hw ↦ hw_not (by simp [Walk.support_cons, hw])
    suffices haux : ∀ {c d : V} (q : G.Walk c d) (fl : Bool),
        w ∉ q.support → y ∉ q.support → IsAltWalk m fl q → IsAltWalk m_del fl q from
      haux r true hw_not_r hy_not halt.2
    intro c d q
    induction q with
    | nil => intro _ _ _ _; trivial
    | @cons c e d hadjq q' ihq =>
      intro fl hwq hyq hq
      simp only [Walk.support_cons, List.mem_cons, not_or] at hwq hyq
      cases fl with
      | false =>
        exact ⟨by simp [m_del, Ne.symm hwq.1, Ne.symm hyq.1, hq.1], ihq true hwq.2 hyq.2 hq.2⟩
      | true =>
        exact ⟨by simp [m_del, Ne.symm hwq.1, Ne.symm hyq.1, hq.1], ihq false hwq.2 hyq.2 hq.2⟩

private lemma insertPair_isMatchOn [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {m' : V → Option V} (hm' : G.IsMatchOn S m') {u w : V} (huS : u ∈ S) (hwS : w ∈ S)
    (hadj : G.Adj u w) (hmu' : m' u = none) (hmw' : m' w = none) :
    let m_ins : V → Option V := fun x ↦ if x = u then some w else if x = w then some u else m' x
    G.IsMatchOn S m_ins ∧ matchedOn S m_ins = matchedOn S m' + 2 := by
  rw [isMatchOn_def] at hm'
  have huw : u ≠ w := G.ne_of_adj hadj
  let m_ins : V → Option V := fun x ↦ if x = u then some w else if x = w then some u else m' x
  refine ⟨isMatchOn_def G S m_ins |>.mpr ⟨fun x z hxz ↦ ?_, fun x z hxz ↦ ?_⟩, ?_⟩
  · simp only [m_ins] at hxz
    split_ifs at hxz with h1 h2
    · cases hxz; exact ⟨h1 ▸ huS, hwS, h1 ▸ hadj⟩
    · cases hxz; exact ⟨h2 ▸ hwS, huS, h2 ▸ hadj.symm⟩
    · exact hm'.1 x z hxz
  · simp only [m_ins] at hxz ⊢
    split_ifs at hxz with h1 h2
    · cases hxz; simp [huw.symm, h1]
    · cases hxz; simp [h2]
    · have hzu : z ≠ u := fun h ↦ by have := hm'.2 x z hxz; rw [h, hmu'] at this; cases this
      have hzw : z ≠ w := fun h ↦ by have := hm'.2 x z hxz; rw [h, hmw'] at this; cases this
      simp [hzu, hzw, hm'.2 x z hxz]
  · have hfilt : (S.filter fun x ↦ (m_ins x).isSome) =
        insert u (insert w (S.filter fun x ↦ (m' x).isSome)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, m_ins]
      by_cases hxu : x = u
      · subst hxu; simp [huS]
      · by_cases hxw : x = w
        · subst hxw; simp [hwS, huw.symm]
        · simp [hxu, hxw]
    rw [matchedOn_def, matchedOn_def, hfilt,
      Finset.card_insert_of_notMem (by simp [huw, hmu']),
      Finset.card_insert_of_notMem (by simp [hmw'])]

/-- Augmenting a matching `m` on `S` along an `m`-augmenting walk inside `S` yields a valid
matching on `S` covering `matchedOn S m + 2` vertices and agreeing with `m` off `p.support`. -/
theorem matchedOn_augmentAlongWalk [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {m : V → Option V} (hm : G.IsMatchOn S m) {u v : V} {p : G.Walk u v}
    (hsupp : ∀ z ∈ p.support, z ∈ S) (haug : IsAugmentingWalk m p) :
    G.IsMatchOn S (augmentAlongWalk m p) ∧
      matchedOn S (augmentAlongWalk m p) = matchedOn S m + 2 ∧
      (∀ z ∉ p.support, augmentAlongWalk m p z = m z) := by
  suffices haux : ∀ (k : ℕ) {m : V → Option V} (hm : G.IsMatchOn S m) {u v : V} (p : G.Walk u v),
      p.length = k → (∀ z ∈ p.support, z ∈ S) → IsAugmentingWalk m p →
      G.IsMatchOn S (augmentAlongWalk m p) ∧
        matchedOn S (augmentAlongWalk m p) = matchedOn S m + 2 ∧
        (∀ z ∉ p.support, augmentAlongWalk m p z = m z) from
    haux p.length hm p rfl hsupp haug
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm u v p hlen hsupp haug
    rcases haug with ⟨huv, hmu, hmv, hp, halt⟩
    cases p with
    | nil => exact False.elim (huv rfl)
    | @cons u w v hadj rest =>
      have huS : u ∈ S := hsupp u (by simp [Walk.support_cons])
      have hwS : w ∈ S := hsupp w (by simp [Walk.support_cons])
      cases rest with
      | nil =>
        obtain ⟨hins, hcard⟩ := insertPair_isMatchOn hm huS hwS hadj hmu hmv
        refine ⟨hins, hcard, fun z hz ↦ ?_⟩
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false, not_or] at hz
        simp [hz.1, hz.2]
      | @cons w y v hadj₂ rest₂ =>
        rcases halt with ⟨_, hmwy, halt₂⟩
        obtain ⟨hm_del, hcard_del⟩ := deletePair_isMatchOn hm hmwy
        have hmyw' : m y = some w := (isMatchOn_def G S m |>.mp hm).2 w y hmwy
        have hy_ne_v : y ≠ v := fun hyv ↦ by rw [hyv, hmv] at hmyw'; cases hmyw'
        have hdup := hp.support_nodup
        simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hdup
        have hu_not_w : u ≠ w := hdup.1.1
        have hu_not_r : u ∉ rest₂.support := hdup.1.2
        have hw_not_r : w ∉ rest₂.support := hdup.2.1
        have hp₂ : rest₂.IsPath := hp.of_cons.of_cons
        have halt₂' := isAltWalk_deletePair_tail rest₂ hw_not_r hp₂ halt₂
        have hvw : v ≠ w := fun hvw ↦ hw_not_r (hvw ▸ Walk.end_mem_support rest₂)
        let m_del : V → Option V := fun x ↦ if x = w ∨ x = y then none else m x
        have haug₂ : IsAugmentingWalk m_del rest₂ :=
          ⟨hy_ne_v, by simp [m_del], by simp [m_del, hvw, hy_ne_v.symm, hmv], hp₂, halt₂'⟩
        have hsupp₂ : ∀ z ∈ rest₂.support, z ∈ S := fun z hz ↦
          hsupp z (by simp [Walk.support_cons, hz])
        have hlen₂ : rest₂.length < k := by simp only [Walk.length_cons] at hlen; omega
        obtain ⟨hm'_match, hm'_card, hm'_out⟩ := ih rest₂.length hlen₂ hm_del rest₂ rfl hsupp₂ haug₂
        have huy : u ≠ y := fun huy ↦ hu_not_r (huy ▸ Walk.start_mem_support rest₂)
        have hmu' : augmentAlongWalk m_del rest₂ u = none := by
          rw [hm'_out u hu_not_r]; simp [hu_not_w, huy, hmu]
        have hmw' : augmentAlongWalk m_del rest₂ w = none := by
          rw [hm'_out w hw_not_r]; simp
        obtain ⟨hins, hcard_ins⟩ := insertPair_isMatchOn hm'_match huS hwS hadj hmu' hmw'
        refine ⟨hins, by rw [augmentAlongWalk_cons_cons]; omega, fun z hz ↦ ?_⟩
        simp only [Walk.support_cons, List.mem_cons, not_or] at hz
        have hzy : z ≠ y := fun hzy ↦ hz.2.2 (hzy ▸ Walk.start_mem_support rest₂)
        simp only [augmentAlongWalk_cons_cons, hz.1, ↓reduceIte, hz.2.1]
        rw [hm'_out z hz.2.2]
        simp [hz.2.1, hzy]

/-- Switching a matching `m` on `S` along an even-length `m`-alternating simple path `p` starting
at an exposed vertex `m u = none` yields a valid matching on `S` of the **same** cardinality that
leaves the endpoint `v` exposed (`augmentAlongWalk m p v = none`). -/
theorem augmentAlongWalk_even [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {m : V → Option V} (hm : G.IsMatchOn S m) {u v : V} {p : G.Walk u v}
    (hsupp : ∀ z ∈ p.support, z ∈ S) (hmu : m u = none) (hp : p.IsPath)
    (halt : IsAltWalk m false p) (heven : Even p.length) :
    G.IsMatchOn S (augmentAlongWalk m p) ∧
      matchedOn S (augmentAlongWalk m p) = matchedOn S m ∧
      augmentAlongWalk m p v = none := by
  suffices haux : ∀ (k : ℕ) {m : V → Option V} (hm : G.IsMatchOn S m) {u v : V} (p : G.Walk u v),
      p.length = k → (∀ z ∈ p.support, z ∈ S) → m u = none → p.IsPath →
      IsAltWalk m false p → Even p.length →
      G.IsMatchOn S (augmentAlongWalk m p) ∧
        matchedOn S (augmentAlongWalk m p) = matchedOn S m ∧
        augmentAlongWalk m p v = none ∧
        (∀ z ∉ p.support, augmentAlongWalk m p z = m z) by
    obtain ⟨h1, h2, h3, _⟩ := haux p.length hm p rfl hsupp hmu hp halt heven
    exact ⟨h1, h2, h3⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm u v p hlen hsupp hmu hp halt heven
    cases p with
    | nil => exact ⟨hm, rfl, hmu, fun _ _ ↦ rfl⟩
    | @cons u w v hadj rest =>
      cases rest with
      | nil =>
        simp only [Walk.length_cons, Walk.length_nil] at heven
        obtain ⟨r, hr⟩ := heven
        omega
      | @cons w y v hadj₂ rest₂ =>
        rcases halt with ⟨_, hmwy, halt₂⟩
        obtain ⟨hm_del, hcard_del⟩ := deletePair_isMatchOn hm hmwy
        have huS : u ∈ S := hsupp u (by simp [Walk.support_cons])
        have hwS : w ∈ S := hsupp w (by simp [Walk.support_cons])
        have hdup := hp.support_nodup
        simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hdup
        have hu_not_w : u ≠ w := hdup.1.1
        have hu_not_r : u ∉ rest₂.support := hdup.1.2
        have hw_not_r : w ∉ rest₂.support := hdup.2.1
        have hp₂ : rest₂.IsPath := hp.of_cons.of_cons
        have halt₂' := isAltWalk_deletePair_tail rest₂ hw_not_r hp₂ halt₂
        have heven₂ : Even rest₂.length := by
          simp only [Walk.length_cons] at heven
          obtain ⟨r, hr⟩ := heven
          exact ⟨r - 1, by omega⟩
        let m_del : V → Option V := fun x ↦ if x = w ∨ x = y then none else m x
        have hsupp₂ : ∀ z ∈ rest₂.support, z ∈ S := fun z hz ↦
          hsupp z (by simp [Walk.support_cons, hz])
        have hlen₂ : rest₂.length < k := by simp only [Walk.length_cons] at hlen; omega
        obtain ⟨hm'_match, hm'_card, hm'_v, hm'_out⟩ :=
          ih rest₂.length hlen₂ hm_del rest₂ rfl hsupp₂ (by simp) hp₂ halt₂' heven₂
        have huy : u ≠ y := fun huy ↦ hu_not_r (huy ▸ Walk.start_mem_support rest₂)
        have hmu' : augmentAlongWalk m_del rest₂ u = none := by
          rw [hm'_out u hu_not_r]; simp [hu_not_w, huy, hmu]
        have hmw' : augmentAlongWalk m_del rest₂ w = none := by
          rw [hm'_out w hw_not_r]; simp
        obtain ⟨hins, hcard_ins⟩ := insertPair_isMatchOn hm'_match huS hwS hadj hmu' hmw'
        have hvu : v ≠ u := fun hvu ↦ hu_not_r (hvu ▸ Walk.end_mem_support rest₂)
        have hvw : v ≠ w := fun hvw ↦ hw_not_r (hvw ▸ Walk.end_mem_support rest₂)
        refine ⟨hins, by rw [augmentAlongWalk_cons_cons]; omega, ?_, fun z hz ↦ ?_⟩
        · simp [augmentAlongWalk_cons_cons, hvu, hvw, hm'_v]
        · simp only [Walk.support_cons, List.mem_cons, not_or] at hz
          have hzy : z ≠ y := fun hzy ↦ hz.2.2 (hzy ▸ Walk.start_mem_support rest₂)
          simp only [augmentAlongWalk_cons_cons, hz.1, ↓reduceIte, hz.2.1]
          rw [hm'_out z hz.2.2]
          simp [hz.2.1, hzy]

end AlternatingWalks

section SubgraphAugmentation

variable {V : Type*}

/-- Recursive predicate stating that a walk `p : G.Walk u v` alternates between edges outside a
subgraph `M` (when `startMatched = false`) and edges inside `M` (when `startMatched = true`). -/
def IsSubgraphAltWalk {G : SimpleGraph V} (M : G.Subgraph) :
    Bool → ∀ {u v : V}, G.Walk u v → Prop
  | _, _, _, .nil => True
  | false, u, _, Walk.cons (v := y) _ rest => ¬ M.Adj u y ∧ IsSubgraphAltWalk M true rest
  | true, u, _, Walk.cons (v := y) _ rest => M.Adj u y ∧ IsSubgraphAltWalk M false rest

@[simp]
lemma isSubgraphAltWalk_nil {G : SimpleGraph V} (M : G.Subgraph) (b : Bool) (u : V) :
    IsSubgraphAltWalk M b (.nil : G.Walk u u) :=
  trivial

@[simp]
lemma isSubgraphAltWalk_false_cons {G : SimpleGraph V} (M : G.Subgraph) {u y v : V}
    (hadj : G.Adj u y) (rest : G.Walk y v) :
    IsSubgraphAltWalk M false (.cons hadj rest) ↔ ¬ M.Adj u y ∧ IsSubgraphAltWalk M true rest :=
  Iff.rfl

@[simp]
lemma isSubgraphAltWalk_true_cons {G : SimpleGraph V} (M : G.Subgraph) {u y v : V}
    (hadj : G.Adj u y) (rest : G.Walk y v) :
    IsSubgraphAltWalk M true (.cons hadj rest) ↔ M.Adj u y ∧ IsSubgraphAltWalk M false rest :=
  Iff.rfl

/-- An **`M`-augmenting path** for a subgraph `M` is a simple `M`-alternating path joining two
distinct `M`-exposed vertices `u ≠ v`. -/
def IsSubgraphAugmentingWalk {G : SimpleGraph V} (M : G.Subgraph) {u v : V}
    (p : G.Walk u v) : Prop :=
  u ≠ v ∧ IsExposed M u ∧ IsExposed M v ∧ p.IsPath ∧ IsSubgraphAltWalk M false p

@[simp, grind =]
lemma isSubgraphAugmentingWalk_iff {G : SimpleGraph V} {M : G.Subgraph} {u v : V}
    {p : G.Walk u v} :
    IsSubgraphAugmentingWalk M p ↔
      u ≠ v ∧ IsExposed M u ∧ IsExposed M v ∧ p.IsPath ∧ IsSubgraphAltWalk M false p :=
  Iff.rfl

/-- Equivalence between `IsSubgraphAltWalk` on `M` and `IsAltWalk` on `matchOnOfSubgraph hM`. -/
theorem isSubgraphAltWalk_iff_isAltWalk {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) (b : Bool) {u v : V} (p : G.Walk u v) :
    IsSubgraphAltWalk M b p ↔ IsAltWalk (matchOnOfSubgraph hM) b p := by
  induction p generalizing b with
  | nil => simp
  | @cons a c d hadj rest ih =>
    cases b with
    | false => simp [matchOnOfSubgraph_eq_some_iff hM, ih true]
    | true => simp [matchOnOfSubgraph_eq_some_iff hM, ih false]

/-- Equivalence between `IsSubgraphAugmentingWalk` on `M` and `IsAugmentingWalk` on
`matchOnOfSubgraph hM`. -/
theorem isSubgraphAugmentingWalk_iff_isAugmentingWalk {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) {u v : V} (p : G.Walk u v) :
    IsSubgraphAugmentingWalk M p ↔ IsAugmentingWalk (matchOnOfSubgraph hM) p := by
  rw [isSubgraphAugmentingWalk_iff, isAugmentingWalk_iff, isExposed_iff_notMem_verts hM,
    isExposed_iff_notMem_verts hM, ← matchOnOfSubgraph_eq_none_iff hM,
    ← matchOnOfSubgraph_eq_none_iff hM, isSubgraphAltWalk_iff_isAltWalk hM]

/-- Augmented matching subgraph `(M \ P) ∪ (P \ M)` obtained by flipping matched and unmatched
edges of `M` along an `M`-augmenting path `p`. -/
noncomputable def augmentMatchingSubgraph [Fintype V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) {u v : V} {p : G.Walk u v}
    (haug : IsSubgraphAugmentingWalk M p) : G.Subgraph := by
  classical
  have hm := isMatchOn_matchOnOfSubgraph hM
  have haug' := (isSubgraphAugmentingWalk_iff_isAugmentingWalk hM p).mp haug
  have hm' := (matchedOn_augmentAlongWalk hm (fun _ _ ↦ Finset.mem_univ _) haug').1
  rw [isMatchOn_def] at hm'
  exact subgraphOfMatchOn (augmentAlongWalk (matchOnOfSubgraph hM) p)
    (fun x y h ↦ (hm'.1 x y h).2.2) hm'.2

/-- `augmentMatchingSubgraph hM haug` is a valid matching subgraph with strictly one more edge
(`M.coe.edgeSet.ncard + 1`). -/
theorem augmentMatchingSubgraph_spec [Fintype V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) {u v : V} {p : G.Walk u v}
    (haug : IsSubgraphAugmentingWalk M p) :
    (augmentMatchingSubgraph hM haug).IsMatching ∧
      (augmentMatchingSubgraph hM haug).coe.edgeSet.ncard = M.coe.edgeSet.ncard + 1 := by
  classical
  have hm := isMatchOn_matchOnOfSubgraph hM
  have haug' := (isSubgraphAugmentingWalk_iff_isAugmentingWalk hM p).mp haug
  obtain ⟨hm', hcard', _⟩ := matchedOn_augmentAlongWalk hm (fun _ _ ↦ Finset.mem_univ _) haug'
  have hm'_d := isMatchOn_def G Finset.univ _ |>.mp hm'
  let M' := augmentMatchingSubgraph hM haug
  have hM' : M'.IsMatching := isMatching_subgraphOfMatchOn _ _ hm'_d.2
  refine ⟨hM', ?_⟩
  have hc1 := matchedOn_matchOnOfSubgraph hM
  have hc2 := matchedOn_matchOnOfSubgraph hM'
  have hsame : matchedOn Finset.univ (matchOnOfSubgraph hM') =
      matchedOn Finset.univ (augmentAlongWalk (matchOnOfSubgraph hM) p) := by
    rw [matchedOn_def, matchedOn_def]
    congr 1; ext x
    simp [Option.isSome_iff_ne_none, M', augmentMatchingSubgraph]
  change M'.coe.edgeSet.ncard = M.coe.edgeSet.ncard + 1
  omega

/-- Symmetric-difference formula `(M \ P) ∪ (P \ M)` for the edge set of
`augmentMatchingSubgraph hM haug`. -/
theorem spanningCoe_edgeSet_augmentMatchingSubgraph [Fintype V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) {u v : V} {p : G.Walk u v}
    (haug : IsSubgraphAugmentingWalk M p) :
    (augmentMatchingSubgraph hM haug).spanningCoe.edgeSet =
      (M.spanningCoe.edgeSet \ {e | e ∈ p.edges}) ∪
        ({e | e ∈ p.edges} \ M.spanningCoe.edgeSet) := by
  classical
  have hm := isMatchOn_matchOnOfSubgraph hM
  have haug' := (isSubgraphAugmentingWalk_iff_isAugmentingWalk hM p).mp haug
  suffices hadj_iff : ∀ (k : ℕ) {m : V → Option V} (hm : G.IsMatchOn Finset.univ m)
      {a b : V} (q : G.Walk a b),
      q.length = k → IsAugmentingWalk m q →
      ∀ x y : V, augmentAlongWalk m q x = some y ↔
        (m x = some y ∧ s(x, y) ∉ q.edges) ∨ (s(x, y) ∈ q.edges ∧ m x ≠ some y) by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_edgeSet, Subgraph.spanningCoe_adj, Set.mem_union, Set.mem_sdiff,
        Set.mem_ofPred_eq, augmentMatchingSubgraph, adj_subgraphOfMatchOn,
        hadj_iff p.length hm p rfl haug', ne_eq, matchOnOfSubgraph_eq_some_iff hM]
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm a b q hlen hq x y
    have hm_d := isMatchOn_def G Finset.univ m |>.mp hm
    rcases hq with ⟨hab, hma, hmb, hpq, halt⟩
    cases q with
    | nil => exact False.elim (hab rfl)
    | @cons a w b hadj rest =>
      have haw : a ≠ w := G.ne_of_adj hadj
      cases rest with
      | nil =>
        simp only [augmentAlongWalk_cons_nil, Walk.edges_cons, Walk.edges_nil, List.mem_singleton]
        split_ifs with hxa hxb
        · subst x
          simp only [Option.some.injEq, hma, ne_eq, reduceCtorEq, false_and, false_or,
            not_false_eq_true, and_true, Sym2.eq_iff, true_and]
          exact ⟨fun h ↦ Or.inl h.symm,
            fun h ↦ h.elim Eq.symm (fun h1 ↦ False.elim (haw h1.1))⟩
        · subst x
          simp only [Option.some.injEq, hmb, ne_eq, reduceCtorEq, false_and, false_or,
            not_false_eq_true, and_true, Sym2.eq_iff, true_and]
          exact ⟨fun h ↦ Or.inr h.symm,
            fun h ↦ h.elim (fun h1 ↦ False.elim (hxa h1.1)) Eq.symm⟩
        · have hne_ab : s(x, y) ≠ s(a, b) := by
            rw [ne_eq, Sym2.eq_iff]; push Not
            exact ⟨fun h _ ↦ hxa h, fun h _ ↦ hxb h⟩
          simp [hne_ab]
      | @cons w z b hadj₂ rest₂ =>
        rcases halt with ⟨_, hmwz, halt₂⟩
        have hmzw : m z = some w := hm_d.2 w z hmwz
        have hzb : z ≠ b := fun hzb ↦ by rw [hzb, hmb] at hmzw; cases hmzw
        obtain ⟨hm_del, _⟩ := deletePair_isMatchOn hm hmwz
        have hdup := hpq.support_nodup
        simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hdup
        have ha_not_r : a ∉ rest₂.support := hdup.1.2
        have hw_not_r : w ∉ rest₂.support := hdup.2.1
        have hp₂ : rest₂.IsPath := hpq.of_cons.of_cons
        have halt₂' := isAltWalk_deletePair_tail rest₂ hw_not_r hp₂ halt₂
        have hbw : b ≠ w := fun hbw ↦ hw_not_r (hbw ▸ Walk.end_mem_support rest₂)
        let m_del : V → Option V := fun t ↦ if t = w ∨ t = z then none else m t
        have haug₂ : IsAugmentingWalk m_del rest₂ :=
          ⟨hzb, by simp [m_del], by simp [m_del, hbw, hzb.symm, hmb], hp₂, halt₂'⟩
        have hlen₂ : rest₂.length < k := by simp only [Walk.length_cons] at hlen; omega
        have ih_step := ih rest₂.length hlen₂ hm_del rest₂ rfl haug₂ x y
        simp only [augmentAlongWalk_cons_cons, Walk.edges_cons, List.mem_cons]
        have ha_no_edge : s(x, y) ∈ rest₂.edges → x ≠ a ∧ y ≠ a ∧ x ≠ w ∧ y ≠ w := by
          intro hmem
          have hx_s : x ∈ rest₂.support := Walk.fst_mem_support_of_mem_edges rest₂ hmem
          have hy_s : y ∈ rest₂.support := Walk.snd_mem_support_of_mem_edges rest₂ hmem
          exact ⟨fun h ↦ ha_not_r (h ▸ hx_s), fun h ↦ ha_not_r (h ▸ hy_s),
            fun h ↦ hw_not_r (h ▸ hx_s), fun h ↦ hw_not_r (h ▸ hy_s)⟩
        have hza : z ≠ a := fun hza ↦ ha_not_r (hza.symm ▸ Walk.start_mem_support rest₂)
        have hwz : w ≠ z := G.ne_of_adj hadj₂
        split_ifs with hxa hxw
        · subst x
          have hnot_r : s(a, y) ∉ rest₂.edges := fun h ↦ (ha_no_edge h).1 rfl
          have hnot_wz : s(a, y) ≠ s(w, z) := by
            rw [ne_eq, Sym2.eq_iff]; push Not
            exact ⟨fun h _ ↦ haw h, fun h _ ↦ hza h.symm⟩
          simp only [Option.some.injEq, hma, ne_eq, reduceCtorEq, false_and, hnot_r, hnot_wz,
            or_false, false_or, not_false_eq_true, and_true, Sym2.eq_iff, true_and]
          exact ⟨fun h ↦ Or.inl h.symm,
            fun h ↦ h.elim Eq.symm (fun h1 ↦ False.elim (haw h1.1))⟩
        · subst x
          have hnot_r : s(w, y) ∉ rest₂.edges := fun h ↦ (ha_no_edge h).2.2.1 rfl
          simp only [Option.some.injEq, hmwz, hnot_r, or_false]
          constructor
          · rintro rfl
            refine Or.inr ⟨Or.inl (Sym2.eq_swap), ?_⟩
            simp [hza]
          · rintro (⟨hzy, hnot⟩ | ⟨hew | hewz, hzy⟩)
            · cases hzy
              exact False.elim (hnot (Or.inr rfl))
            · rcases Sym2.eq_iff.mp hew with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact False.elim (haw.symm h1)
              · exact h2.symm
            · rcases Sym2.eq_iff.mp hewz with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact False.elim (hzy (congrArg some h2.symm))
              · exact False.elim (hwz h1)
        · rw [ih_step]
          have hnot_aw : s(x, y) ≠ s(a, w) := by
            rw [ne_eq, Sym2.eq_iff]; push Not
            exact ⟨fun h _ ↦ hxa h, fun h _ ↦ hxw h⟩
          simp only [hnot_aw, false_or]
          split_ifs with hxz
          · rcases hxz with rfl | rfl
            · exact False.elim (hxw rfl)
            · by_cases hyw : y = w
              · subst y
                have hnot_r : s(x, w) ∉ rest₂.edges := fun h ↦ (ha_no_edge h).2.2.2 rfl
                have heq_wz : s(x, w) = s(w, x) := Sym2.eq_swap
                rw [heq_wz] at hnot_r
                simp [hmzw, hnot_r, heq_wz]
              · have hnot_wz : s(x, y) ≠ s(w, x) := by
                  rw [ne_eq, Sym2.eq_iff]; push Not
                  exact ⟨fun h _ ↦ hwz.symm h, fun _ h ↦ hyw h⟩
                have hmxy : m x ≠ some y := by rw [hmzw]; simp [Ne.symm hyw]
                simp [hnot_wz, hmxy]
          · push Not at hxz
            have hnot_wz : s(x, y) ≠ s(w, z) := by
              rw [ne_eq, Sym2.eq_iff]; push Not
              exact ⟨fun h _ ↦ hxz.1 h, fun h _ ↦ hxz.2 h⟩
            simp [hnot_wz]

end SubgraphAugmentation

end Papers.arxiv_2604_20138
