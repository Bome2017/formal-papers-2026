module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Beeley, "Lean-Certified Infinite
   Counterexamples to Written on the Wall II Conjecture 194", arXiv:2609.19195,
   https://arxiv.org/abs/2609.19195. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19195.Invariants
public import Papers.arxiv_2609_19195.Obstruction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Infinite Counterexamples and Disproof of Written on the Wall II Conjecture 194

This module assembles the invariant evaluations from `Invariants` and the end-block traceability
obstruction from `Obstruction` to establish all main results, corollaries, concrete certificates,
and concluding remarks of Cameron Beeley's paper *Lean-Certified Infinite Counterexamples to
Written on the Wall II Conjecture 194* (`arXiv:2609.19195`, version 1.2) in Lean with standard
axioms.

Specifically, we prove:
1. The full four-parameter counterexample theorem for $F^{(s)}_{m,r,t}$ above the clique-size
   threshold $m \geq M_s(r,t)$ (with equality $\alpha = 1 + \ell_{\mathrm{avg}}$ if and only if
   $m = M_s(r,t)$, and strict inequality $\alpha < 1 + \ell_{\mathrm{avg}}$ for $m > M_s(r,t)$).
2. The complete eight-part invariant and non-traceability characterization of the principal
   two-parameter equality subfamily $G_{s,t} = F^{(s)}_{(s+1)t(t-1)-1,\,t+1,\,t}$ for $s \geq 1$
   and $t \geq 3$, together with the seven-part parametric `family_certificate`.
3. Pairwise non-isomorphism of $G_{d,t}$ across $t \geq 2$, existence of infinitely many finite
   counterexample orders at every prescribed minimum degree $d \geq 1$ on the boundary
   $\alpha = 1 + \ell_{\mathrm{avg}}$, and the linear minimum-degree relation
   $\delta(G_{d,3}) = |V(G_{d,3})| / 9 - 1$ for $t = 3$.
4. Explicit verification of the $18$-vertex witness $G_{1,3}$, universe-polymorphic disproofs of
   Written on the Wall II Conjecture 194 and its equality-boundary variant, and certification of
   all six sample graphs in the paper's table.

## Main declarations

* `Papers.arxiv_2609_19195.card_familyVertex_ge_eighteen`,
  `Papers.arxiv_2609_19195.familyGraph_counterexample`,
  `Papers.arxiv_2609_19195.familyGraph_strict_counterexample`: vertex lower bound, main
  four-parameter counterexample theorem, and strict-inequality counterexample theorem for
  `familyGraph m r t s`.
* `Papers.arxiv_2609_19195.eighteen_le_card_equalityVertex`,
  `Papers.arxiv_2609_19195.equalityGraph_counterexample`,
  `Papers.arxiv_2609_19195.family_certificate`: vertex lower bound, complete eight-part
  characterization, and seven-part parametric certificate for `equalityGraph s t`.
* `Papers.arxiv_2609_19195.card_equalityVertex_three`,
  `Papers.arxiv_2609_19195.minDegree_equalityGraph_three`,
  `Papers.arxiv_2609_19195.equalityGraph_not_iso_of_ne`,
  `Papers.arxiv_2609_19195.exists_ge_counterexample_of_minDegree`,
  `Papers.arxiv_2609_19195.infinite_counterexamples_of_minDegree`: arbitrarily large
  minimum-degree counterexamples and the $t = 3$ linear minimum-degree relation.
* `Papers.arxiv_2609_19195.equalityGraph_one_three_counterexample`,
  `Papers.arxiv_2609_19195.not_wowIIConjecture194`,
  `Papers.arxiv_2609_19195.not_wowIIConjecture194_equality`: $18$-vertex witness $G_{1,3}$ and
  universe-polymorphic disproofs of Conjecture 194 and its equality variant.
* `Papers.arxiv_2609_19195.sample_equality_family_table`: verification of all six sample rows
  $(s,t) \in \{(1,3), (2,3), (3,3), (1,4), (2,4), (5,3)\}$.

## Source correspondence

Source file: `wowii194-counterexamples-v1.2.tex`
(`arXiv:2609.19195`, manuscript version 1.2):

* Abstract and Section 1 (Introduction): `card_familyVertex_ge_eighteen`,
  `eighteen_le_card_equalityVertex`, `equalityGraph_one_three_counterexample`,
  `not_wowIIConjecture194`.
* Section 2: `familyGraph_counterexample`.
* Section 2: `equalityGraph_counterexample`.
* Section 2: `card_equalityVertex_three`,
  `minDegree_equalityGraph_three`, `equalityGraph_not_iso_of_ne`,
  `exists_ge_counterexample_of_minDegree`, `infinite_counterexamples_of_minDegree`.
* Section 2: `sample_equality_family_table`.
* Section 3: `family_certificate`,
  `equalityGraph_one_three_counterexample`, `not_wowIIConjecture194`.
* Section 4 (Concluding remarks): `familyGraph_strict_counterexample`,
  `not_wowIIConjecture194_equality`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

universe u

namespace Papers.arxiv_2609_19195

/-! ### Four-Parameter Counterexample Family `F^(s)_{m,r,t}` -/

section FourParameterFamily

/-- Every counterexample graph `familyGraph m r t s` in the parameter regime `1 ≤ s`,
`3 ≤ t < r`, and `thresholdM s r t ≤ m` has at least `18` vertices. -/
theorem card_familyVertex_ge_eighteen {m r t s : ℕ} (hs : 1 ≤ s) (ht : 3 ≤ t) (htr : t < r)
    (hm : thresholdM s r t ≤ m) :
    18 ≤ Fintype.card (FamilyVertex m r t s) := by
  have h11 : 11 ≤ thresholdM s r t := eleven_le_thresholdM hs ht htr
  have hst : 3 ≤ s * t := by nlinarith
  rw [card_familyVertex]
  omega

/-- For `1 ≤ s`, `3 ≤ t < r`, and `thresholdM s r t ≤ m`, the four-parameter graph
`familyGraph m r t s` is connected, satisfies `α(G) ≤ 1 + ℓ_avg(G)`, has no Hamiltonian path, and
attains equality `α(G) = 1 + ℓ_avg(G)` if and only if `m = thresholdM s r t`. -/
theorem familyGraph_counterexample {m r t s : ℕ} (hs : 1 ≤ s) (ht : 3 ≤ t) (htr : t < r)
    (hm : thresholdM s r t ≤ m) :
    (familyGraph m r t s).Connected ∧
      ((familyGraph m r t s).indepNum : ℝ) ≤
        1 + avgNeighborIndepNum (familyGraph m r t s) ∧
      ¬ IsTraceable (familyGraph m r t s) ∧
      (((familyGraph m r t s).indepNum : ℝ) =
        1 + avgNeighborIndepNum (familyGraph m r t s) ↔ m = thresholdM s r t) := by
  have h11 : 11 ≤ thresholdM s r t := eleven_le_thresholdM hs ht htr
  exact ⟨connected_familyGraph_of_thresholdM_le hs ht htr hm,
    indepNum_le_one_add_avgNeighborIndepNum_familyGraph hs ht htr hm,
    not_isTraceable_familyGraph hs ht htr.le,
    indepNum_eq_one_add_avgNeighborIndepNum_familyGraph_iff (by omega) hs ht htr⟩

/-- Increasing `m` strictly beyond `thresholdM s r t` (for `1 ≤ s` and `3 ≤ t < r`) yields a
connected graph `familyGraph m r t s` satisfying the strict inequality `α(G) < 1 + ℓ_avg(G)` while
still admitting no Hamiltonian path. -/
theorem familyGraph_strict_counterexample {m r t s : ℕ} (hs : 1 ≤ s) (ht : 3 ≤ t) (htr : t < r)
    (hm : thresholdM s r t < m) :
    (familyGraph m r t s).Connected ∧
      ((familyGraph m r t s).indepNum : ℝ) <
        1 + avgNeighborIndepNum (familyGraph m r t s) ∧
      ¬ IsTraceable (familyGraph m r t s) :=
  ⟨connected_familyGraph_of_thresholdM_le hs ht htr hm.le,
    indepNum_lt_one_add_avgNeighborIndepNum_familyGraph hs ht htr hm,
    not_isTraceable_familyGraph hs ht htr.le⟩

end FourParameterFamily

/-! ### Principal Two-Parameter Equality Subfamily `G_{s,t}` -/

section EqualitySubfamily

/-- For `1 ≤ s` and `3 ≤ t`, the equality-subfamily graph `equalityGraph s t` has at least `18`
vertices. -/
theorem eighteen_le_card_equalityVertex {s t : ℕ} (hs : 1 ≤ s) (ht : 3 ≤ t) :
    18 ≤ Fintype.card (EqualityVertex s t) := by
  rw [card_equalityVertex (by omega)]
  nlinarith

/-- For `1 ≤ s` and `3 ≤ t`, the principal two-parameter graph `equalityGraph s t` has `(s + 1)t^2`
vertices, is connected, has independence number `t + 1`, neighborhood-independence sum
`(s + 1)t^3`, average neighborhood independence `t`, and minimum degree `s`, satisfies
`α(G_{s,t}) = 1 + ℓ_avg(G_{s,t})` with equality, and has no Hamiltonian path. -/
theorem equalityGraph_counterexample {s t : ℕ} (hs : 1 ≤ s) (ht : 3 ≤ t) :
    Fintype.card (EqualityVertex s t) = (s + 1) * t ^ 2 ∧
      (equalityGraph s t).Connected ∧
      (equalityGraph s t).indepNum = t + 1 ∧
      (∑ v : EqualityVertex s t, neighborIndepNum (equalityGraph s t) v) = (s + 1) * t ^ 3 ∧
      avgNeighborIndepNum (equalityGraph s t) = (t : ℝ) ∧
      (equalityGraph s t).minDegree = s ∧
      ((equalityGraph s t).indepNum : ℝ) = 1 + avgNeighborIndepNum (equalityGraph s t) ∧
      ¬ IsTraceable (equalityGraph s t) := by
  have ht2 : 2 ≤ t := by omega
  exact ⟨card_equalityVertex ht2,
    connected_equalityGraph ht2,
    indepNum_equalityGraph s t,
    sum_neighborIndepNum_equalityGraph hs ht2,
    avgNeighborIndepNum_equalityGraph hs ht2,
    minDegree_equalityGraph hs ht2,
    indepNum_eq_one_add_avgNeighborIndepNum_equalityGraph hs ht2,
    not_isTraceable_equalityGraph hs ht⟩

/-- Parametric certificate for the infinite two-parameter equality family `equalityGraph s t`: for
all `1 ≤ s` and `3 ≤ t`, `G_{s,t}` has `(s + 1)t^2` vertices, is connected, has independence
number `t + 1`, average neighborhood independence `t`, and minimum degree `s`, satisfies
`α(G_{s,t}) ≤ 1 + ℓ_avg(G_{s,t})`, and is not traceable. -/
theorem family_certificate (s t : ℕ) (hs : 1 ≤ s) (ht : 3 ≤ t) :
    Fintype.card (EqualityVertex s t) = (s + 1) * t ^ 2 ∧
      (equalityGraph s t).Connected ∧
      (equalityGraph s t).indepNum = t + 1 ∧
      avgNeighborIndepNum (equalityGraph s t) = (t : ℝ) ∧
      (equalityGraph s t).minDegree = s ∧
      ((equalityGraph s t).indepNum : ℝ) ≤ 1 + avgNeighborIndepNum (equalityGraph s t) ∧
      ¬ IsTraceable (equalityGraph s t) := by
  obtain ⟨hcard, hconn, hind, -, havg, hmin, heq, hnt⟩ := equalityGraph_counterexample hs ht
  exact ⟨hcard, hconn, hind, havg, hmin, heq.le, hnt⟩

end EqualitySubfamily

/-! ### Minimum-Degree Obstruction and Infinitely Many Counterexamples -/

section MinimumDegreeObstruction

private theorem connected_iff_of_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') : G.Connected ↔ G'.Connected := by
  constructor
  · intro h
    have : Nonempty W := h.nonempty.map e
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨p⟩ := h.preconnected (e.symm u) (e.symm v)
    exact ⟨(p.map e.toHom).copy (e.apply_symm_apply u) (e.apply_symm_apply v)⟩
  · intro h
    have : Nonempty V := h.nonempty.map e.symm
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨p⟩ := h.preconnected (e u) (e v)
    exact ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)⟩

private theorem indepNum_le_of_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    G.indepNum ≤ G'.indepNum := by
  cases nonempty_fintype V
  cases nonempty_fintype W
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  let s' : Finset W := s.map e.toEquiv.toEmbedding
  have hs' : G'.IsIndepSet (s' : Set W) := by
    intro x hx y hy hne
    rw [Finset.mem_coe, Finset.mem_map] at hx hy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    change ¬ G'.Adj (e a) (e b)
    rw [e.map_adj_iff]
    exact hs.isIndepSet ha hb (e.injective.ne_iff.mp hne)
  calc
    G.indepNum = #s := hs.card_eq.symm
    _ = #s' := (Finset.card_map _).symm
    _ ≤ G'.indepNum := hs'.card_le_indepNum

private theorem indepNum_eq_of_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    G.indepNum = G'.indepNum :=
  le_antisymm (indepNum_le_of_iso e) (indepNum_le_of_iso e.symm)

private theorem degree_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (e : G ≃g G') (v : V) : G.degree v = G'.degree (e v) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hmap : G'.neighborFinset (e v) = (G.neighborFinset v).map e.toEquiv.toEmbedding := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map_equiv]
    change G'.Adj (e v) w ↔ G.Adj v (e.symm w)
    rw [← e.map_adj_iff, e.apply_symm_apply]
  rw [hmap, Finset.card_map]

private theorem minDegree_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (e : G ≃g G') : G.minDegree = G'.minDegree := by
  cases isEmpty_or_nonempty V
  · have : IsEmpty W := e.toEquiv.symm.isEmpty
    simp
  · have : Nonempty W := ‹Nonempty V›.map e
    refine le_antisymm ?_ ?_
    · refine SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun w ↦ ?_
      have hdeg := degree_eq_of_iso e (e.symm w)
      rw [e.apply_symm_apply] at hdeg
      rw [← hdeg]
      exact SimpleGraph.minDegree_le_degree G (e.symm w)
    · refine SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun v ↦ ?_
      rw [degree_eq_of_iso e v]
      exact SimpleGraph.minDegree_le_degree G' (e v)

private theorem exists_fin_counterexample_of_minDegree_at {d t : ℕ} (hd : 1 ≤ d) (ht : 3 ≤ t) :
    ∃ (G : SimpleGraph (Fin ((d + 1) * t ^ 2))), ∃ _ : DecidableRel G.Adj,
      1 < (d + 1) * t ^ 2 ∧
        G.Connected ∧
        G.minDegree = d ∧
        (G.indepNum : ℝ) = 1 + avgNeighborIndepNum G ∧
        ¬ IsTraceable G := by
  have ht2 : 2 ≤ t := by omega
  have hcard : Fintype.card (EqualityVertex d t) = (d + 1) * t ^ 2 := card_equalityVertex ht2
  let e : EqualityVertex d t ≃ Fin ((d + 1) * t ^ 2) := Fintype.equivFinOfCardEq hcard
  let G : SimpleGraph (Fin ((d + 1) * t ^ 2)) := (equalityGraph d t).comap e.symm
  let hdec : DecidableRel G.Adj :=
    fun u v ↦ instDecidableRelEqualityGraphAdj d t (e.symm u) (e.symm v)
  let iso : G ≃g equalityGraph d t := SimpleGraph.Iso.comap e.symm (equalityGraph d t)
  have h18 : 18 ≤ Fintype.card (EqualityVertex d t) := eighteen_le_card_equalityVertex hd ht
  refine ⟨G, hdec, by omega, ?_, ?_, ?_, ?_⟩
  · exact (connected_iff_of_iso iso).mpr (connected_equalityGraph ht2)
  · exact (minDegree_eq_of_iso iso).trans (minDegree_equalityGraph hd ht2)
  · rw [indepNum_eq_of_iso iso, avgNeighborIndepNum_eq_of_iso iso]
    exact indepNum_eq_one_add_avgNeighborIndepNum_equalityGraph hd ht2
  · rw [isTraceable_iff_of_iso iso]
    exact not_isTraceable_equalityGraph hd ht

/-- For every `d`, the `t = 3` equality-family graph `equalityGraph d 3` has order `9 * (d + 1)`.
-/
theorem card_equalityVertex_three (d : ℕ) :
    Fintype.card (EqualityVertex d 3) = 9 * (d + 1) := by
  rw [card_equalityVertex (by omega)]
  ring

/-- For `1 ≤ d`, the minimum degree of `equalityGraph d 3` satisfies
`δ(G_{d,3}) = |V(G_{d,3})| / 9 - 1` with exact divisibility `9 ∣ |V(G_{d,3})|` and the matching
real-valued identity. -/
theorem minDegree_equalityGraph_three {d : ℕ} (hd : 1 ≤ d) :
    (equalityGraph d 3).minDegree = Fintype.card (EqualityVertex d 3) / 9 - 1 ∧
      9 ∣ Fintype.card (EqualityVertex d 3) ∧
      ((equalityGraph d 3).minDegree : ℝ) =
        (Fintype.card (EqualityVertex d 3) : ℝ) / 9 - 1 := by
  have hmin : (equalityGraph d 3).minDegree = d := minDegree_equalityGraph hd (by omega)
  have hcard : Fintype.card (EqualityVertex d 3) = 9 * (d + 1) := card_equalityVertex_three d
  refine ⟨?_, ?_, ?_⟩
  · rw [hmin, hcard]
    omega
  · rw [hcard]
    exact dvd_mul_right 9 (d + 1)
  · rw [hmin, hcard]
    push_cast
    ring

/-- For fixed `d` and distinct parameters `t₁, t₂ ≥ 2`, the equality-family graphs
`equalityGraph d t₁` and `equalityGraph d t₂` have distinct orders and are therefore
non-isomorphic. -/
theorem equalityGraph_not_iso_of_ne {d t₁ t₂ : ℕ} (ht₁ : 2 ≤ t₁) (ht₂ : 2 ≤ t₂)
    (hne : t₁ ≠ t₂) :
    IsEmpty (equalityGraph d t₁ ≃g equalityGraph d t₂) := by
  refine ⟨fun e ↦ hne ?_⟩
  have hcard : Fintype.card (EqualityVertex d t₁) = Fintype.card (EqualityVertex d t₂) :=
    Fintype.card_congr e.toEquiv
  rw [card_equalityVertex ht₁, card_equalityVertex ht₂] at hcard
  have hsq : t₁ ^ 2 = t₂ ^ 2 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d) hcard
  nlinarith

/-- For every `1 ≤ d` and every threshold `N`, there exists `n ≥ N` and a connected non-traceable
simple graph `G` on `Fin n` (`1 < n`) with minimum degree `d` and `α(G) = 1 + ℓ_avg(G)`. -/
theorem exists_ge_counterexample_of_minDegree {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    ∃ n ≥ N, ∃ (G : SimpleGraph (Fin n)), ∃ _ : DecidableRel G.Adj,
      1 < n ∧ G.Connected ∧ G.minDegree = d ∧
        (G.indepNum : ℝ) = 1 + avgNeighborIndepNum G ∧ ¬ IsTraceable G := by
  let t : ℕ := max 3 N
  have ht : 3 ≤ t := le_max_left 3 N
  have hNt : N ≤ t := le_max_right 3 N
  refine ⟨(d + 1) * t ^ 2, by nlinarith, exists_fin_counterexample_of_minDegree_at hd ht⟩

/-- For every prescribed minimum degree `d ≥ 1`, infinitely many vertex orders `n` admit a
connected non-traceable simple graph `G` on `Fin n` (`1 < n`) with `δ(G) = d` and
`α(G) = 1 + ℓ_avg(G)`. -/
theorem infinite_counterexamples_of_minDegree {d : ℕ} (hd : 1 ≤ d) :
    Set.Infinite {n : ℕ | ∃ (G : SimpleGraph (Fin n)), ∃ _ : DecidableRel G.Adj,
      1 < n ∧ G.Connected ∧ G.minDegree = d ∧
        (G.indepNum : ℝ) = 1 + avgNeighborIndepNum G ∧ ¬ IsTraceable G} := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ (d + 1) * (k + 3) ^ 2) ?_ ?_
  · intro k₁ k₂ h
    have hsq : (k₁ + 3) ^ 2 = (k₂ + 3) ^ 2 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d) h
    nlinarith
  · intro k
    exact exists_fin_counterexample_of_minDegree_at hd (by omega)

end MinimumDegreeObstruction

/-! ### The 18-Vertex Witness `G_{1,3}`, Disproof of Conjecture 194, and Sample Table -/

section DisproofAndTable

/-- Complete invariant and non-traceability certificate for the `18`-vertex graph `G_{1,3}`
(`|C| = 11`, `|V| = 18`, connected, `α = 4`, `ℓ_avg = 3`, `δ = 1`, `α = 1 + ℓ_avg`, and not
traceable). -/
theorem equalityGraph_one_three_counterexample :
    equalityCliqueSize 1 3 = 11 ∧
      Fintype.card (EqualityVertex 1 3) = 18 ∧
      (equalityGraph 1 3).Connected ∧
      (equalityGraph 1 3).indepNum = 4 ∧
      avgNeighborIndepNum (equalityGraph 1 3) = 3 ∧
      (equalityGraph 1 3).minDegree = 1 ∧
      ((equalityGraph 1 3).indepNum : ℝ) = 1 + avgNeighborIndepNum (equalityGraph 1 3) ∧
      ¬ IsTraceable (equalityGraph 1 3) := by
  obtain ⟨hcard, hconn, hind, -, havg, hmin, heq, hnt⟩ :=
    equalityGraph_counterexample (s := 1) (t := 3) (by omega) (by omega)
  refine ⟨by rw [equalityCliqueSize_def], by omega, hconn, by omega, ?_, hmin, heq, hnt⟩
  norm_num at havg
  exact havg

/-- Disproof of Written on the Wall II Conjecture 194 at every universe level `u`, witnessed by
transporting the `18`-vertex graph `equalityGraph 1 3` onto `Fin 18`. -/
theorem not_wowIIConjecture194 : ¬ WowIIConjecture194.{u} := by
  rw [wowIIConjecture194_iff_fin]
  intro hconj
  obtain ⟨G, _, hgt1, hconn, -, heq, hnt⟩ :=
    exists_fin_counterexample_of_minDegree_at (d := 1) (t := 3) (by omega) (by omega)
  exact hnt (hconj 18 G hgt1 hconn heq.le)

/-- Replacing the weak inequality `α(G) ≤ 1 + ℓ_avg(G)` in Written on the Wall II Conjecture 194
by the equality condition `α(G) = 1 + ℓ_avg(G)` still fails at every universe level `u`. -/
theorem not_wowIIConjecture194_equality :
    ¬ ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      1 < Fintype.card V → G.Connected →
        (G.indepNum : ℝ) = 1 + avgNeighborIndepNum G → IsTraceable G := by
  intro hconj
  obtain ⟨G₀, _, -, hconn₀, -, heq₀, hnt₀⟩ :=
    exists_fin_counterexample_of_minDegree_at (d := 1) (t := 3) (by omega) (by omega)
  let e : ULift.{u} (Fin 18) ≃ Fin 18 := Equiv.ulift
  let G : SimpleGraph (ULift.{u} (Fin 18)) := G₀.comap e
  let iso : G ≃g G₀ := SimpleGraph.Iso.comap e G₀
  have hcard : 1 < Fintype.card (ULift.{u} (Fin 18)) := by simp
  have hconn : G.Connected := (connected_iff_of_iso iso).mpr hconn₀
  have heq : (G.indepNum : ℝ) = 1 + avgNeighborIndepNum G := by
    rwa [indepNum_eq_of_iso iso, avgNeighborIndepNum_eq_of_iso iso]
  exact hnt₀ ((isTraceable_iff_of_iso iso).mp (hconj G hcard hconn heq))

private theorem equalityGraph_row_spec {s t c n a : ℕ} {l : ℝ}
    (hs : 1 ≤ s) (ht : 3 ≤ t)
    (hc : (s + 1) * t * (t - 1) - 1 = c)
    (hn : (s + 1) * t ^ 2 = n)
    (ha : t + 1 = a)
    (hl : (t : ℝ) = l) :
    equalityCliqueSize s t = c ∧
      Fintype.card (EqualityVertex s t) = n ∧
      (equalityGraph s t).minDegree = s ∧
      (equalityGraph s t).indepNum = a ∧
      avgNeighborIndepNum (equalityGraph s t) = l ∧
      (equalityGraph s t).Connected ∧
      ¬ IsTraceable (equalityGraph s t) := by
  obtain ⟨hcard, hconn, hind, -, havg, hmin, -, hnt⟩ := equalityGraph_counterexample hs ht
  exact ⟨equalityCliqueSize_def s t ▸ hc, hcard.trans hn, hmin, hind.trans ha,
    havg.trans hl, hconn, hnt⟩

/-- Verification of the invariants `(|C|, |V|, δ, α, ℓ_avg)`, connectivity, and non-traceability
for all six sample graphs `(s, t) ∈ {(1, 3), (2, 3), (3, 3), (1, 4), (2, 4), (5, 3)}` in the
two-parameter equality family `equalityGraph s t`. -/
theorem sample_equality_family_table :
    (equalityCliqueSize 1 3 = 11 ∧ Fintype.card (EqualityVertex 1 3) = 18 ∧
      (equalityGraph 1 3).minDegree = 1 ∧ (equalityGraph 1 3).indepNum = 4 ∧
      avgNeighborIndepNum (equalityGraph 1 3) = 3 ∧
      (equalityGraph 1 3).Connected ∧ ¬ IsTraceable (equalityGraph 1 3)) ∧
    (equalityCliqueSize 2 3 = 17 ∧ Fintype.card (EqualityVertex 2 3) = 27 ∧
      (equalityGraph 2 3).minDegree = 2 ∧ (equalityGraph 2 3).indepNum = 4 ∧
      avgNeighborIndepNum (equalityGraph 2 3) = 3 ∧
      (equalityGraph 2 3).Connected ∧ ¬ IsTraceable (equalityGraph 2 3)) ∧
    (equalityCliqueSize 3 3 = 23 ∧ Fintype.card (EqualityVertex 3 3) = 36 ∧
      (equalityGraph 3 3).minDegree = 3 ∧ (equalityGraph 3 3).indepNum = 4 ∧
      avgNeighborIndepNum (equalityGraph 3 3) = 3 ∧
      (equalityGraph 3 3).Connected ∧ ¬ IsTraceable (equalityGraph 3 3)) ∧
    (equalityCliqueSize 1 4 = 23 ∧ Fintype.card (EqualityVertex 1 4) = 32 ∧
      (equalityGraph 1 4).minDegree = 1 ∧ (equalityGraph 1 4).indepNum = 5 ∧
      avgNeighborIndepNum (equalityGraph 1 4) = 4 ∧
      (equalityGraph 1 4).Connected ∧ ¬ IsTraceable (equalityGraph 1 4)) ∧
    (equalityCliqueSize 2 4 = 35 ∧ Fintype.card (EqualityVertex 2 4) = 48 ∧
      (equalityGraph 2 4).minDegree = 2 ∧ (equalityGraph 2 4).indepNum = 5 ∧
      avgNeighborIndepNum (equalityGraph 2 4) = 4 ∧
      (equalityGraph 2 4).Connected ∧ ¬ IsTraceable (equalityGraph 2 4)) ∧
    (equalityCliqueSize 5 3 = 35 ∧ Fintype.card (EqualityVertex 5 3) = 54 ∧
      (equalityGraph 5 3).minDegree = 5 ∧ (equalityGraph 5 3).indepNum = 4 ∧
      avgNeighborIndepNum (equalityGraph 5 3) = 3 ∧
      (equalityGraph 5 3).Connected ∧ ¬ IsTraceable (equalityGraph 5 3)) :=
  ⟨equalityGraph_row_spec (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    equalityGraph_row_spec (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    equalityGraph_row_spec (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    equalityGraph_row_spec (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    equalityGraph_row_spec (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    equalityGraph_row_spec (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)⟩

end DisproofAndTable

end Papers.arxiv_2609_19195
