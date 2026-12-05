/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Bourneuf, Raphael Steiner, Stéphan
   Thomassé, Yuval Wigderson, "Asymmetric Homomorphism Thresholds for Graphs of Large Odd
   Girth", arXiv:2609.25390v1, https://arxiv.org/abs/2609.25390v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25390.Defs
public import Papers.arxiv_2609_25390.GeneralizedMycielskian
public import Papers.arxiv_2609_25390.RegularityPrep

/-!
# Iterative Neighborhood Refinement and Walk Lifting for the Regularity Upper Bound

This module provides the iterative neighborhood refinement partition $\mathcal{R}^1, \ldots,
\mathcal{R}^k$, quotient graph construction $G / \mathcal{R}^k$, walk-lifting lemmas
(Claims `cl:exists-walk-back` and `cl:exists-walk-between`), and uniform target-graph packing
used in the proof of Proposition `prop:proof-upper-bound` of Bourneuf, Steiner, Thomassé, and
Wigderson (*Asymmetric Homomorphism Thresholds for Graphs of Large Odd Girth*, `arXiv:2609.25390`).

## Main declarations

* `false_of_odd_walk_pair`: two walks between the same endpoints whose lengths sum to an odd
  number at most `2 * k + 1` contradict `FamilyFree (oddCycleFamily (2 * k + 1)) G`.
* `exists_uniform_target_of_bounded_target`: converts a per-graph bounded-size `ℱ`-free target
  into a single finite `ℱ`-free target graph `H : SimpleGraph (Fin N)` for `IsAsymHomAdmissible`.
* `towerBound`: tower function bounding the number of parts of the `k`-fold neighborhood
  refinement partition $\mathcal{R}^k$.
* `exists_quotient_hom_and_lifted_walks`: constructs a homomorphism from `G` to a bounded-size
  quotient graph $G / \mathcal{R}^k$ and shows that if $G / \mathcal{R}^k$ contains a pattern in
  $\{C_3, \ldots, C_{2k-3}, \Gamma_{k-2}^t\}$, then `G` admits the short walks of Claims
  `cl:exists-walk-back` and `cl:exists-walk-between` between vertices of the base profile classes.
-/

@[expose] public section

namespace Papers.arxiv_2609_25390

open SimpleGraph Finset

/-! ### 1. Odd Walk Pairs and Forbidden Pattern Walk Extraction -/

/-- Two walks in `G` with the same endpoints whose lengths sum to an odd number at most
`2 * k + 1` contradict `FamilyFree (oddCycleFamily (2 * k + 1)) G`. -/
theorem false_of_odd_walk_pair {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hfree : FamilyFree (oddCycleFamily (2 * k + 1)) G) {x y : V}
    (w₁ w₂ : G.Walk x y) (hodd : Odd (w₁.length + w₂.length))
    (hle : w₁.length + w₂.length ≤ 2 * k + 1) : False := by
  let w : G.Walk x x := w₁.append w₂.reverse
  have hwlen : w.length = w₁.length + w₂.length := by simp [w]
  obtain ⟨v, c, hc, hcodd, hcle, _⟩ := w.exists_isCycle_odd_length_le (hwlen ▸ hodd)
  have h3 : 3 ≤ c.length := hc.three_le_length
  obtain ⟨m, hm⟩ := hcodd
  have hm1 : 1 ≤ m := by omega
  have hmk : 2 * m + 1 ≤ 2 * k + 1 := by omega
  have hcopy : cycleGraph (2 * m + 1) ⊑ G :=
    (cycleGraph_isContained_iff (by omega)).mpr ⟨v, c, hc, hm⟩
  exact hfree _ ⟨m, hm1, hmk, rfl⟩ hcopy

private lemma eq_of_walk_length_eq_zero {V : Type*} {G : SimpleGraph V} {x y : V}
    (w : G.Walk x y) (h : w.length = 0) : x = y := by
  cases w with
  | nil => rfl
  | cons _ _ => simp at h

private lemma exists_walk_specs_of_not_free_pattern {V : Type*} {J : SimpleGraph V}
    {k t : ℕ} (hk : 2 ≤ k) (ht : 3 ≤ t)
    (hnot : ¬ FamilyFree
      (insert (toFinPattern (iteratedGenMycielski (k - 2) t)) (oddCycleFamily (2 * k - 3))) J) :
    ∃ R : Fin (Fintype.card (IteratedGenMycielskiVert (k - 2) t)) → V,
      (∀ i, ∃ w : J.Walk (R i) (R i), w.length = 2 * k - 1) ∧
      (∀ i j, i ≠ j →
        (∃ w : J.Walk (R i) (R j), Even w.length ∧ w.length ≤ 2 * k - 2) ∧
        (∃ w : J.Walk (R i) (R j), Odd w.length ∧ w.length ≤ 2 * k - 2)) := by
  classical
  rw [familyFree_insert_iff] at hnot
  by_cases hmyc : (toFinPattern (iteratedGenMycielski (k - 2) t)).2.Free J
  · have hcyc : ¬ FamilyFree (oddCycleFamily (2 * k - 3)) J := fun h ↦ hnot ⟨hmyc, h⟩
    simp only [familyFree_iff, mem_oddCycleFamily_iff, not_forall] at hcyc
    obtain ⟨_, ⟨m, hm1, hmk, rfl⟩, hcopy⟩ := hcyc
    have hcopy' : cycleGraph (2 * m + 1) ⊑ J := not_not.mp hcopy
    obtain ⟨v₀, c, hc, hclen⟩ := (cycleGraph_isContained_iff (by omega)).mp hcopy'
    cases c with
    | nil => simp at hclen
    | @cons _ v₁ _ hadj q =>
      have hex_back : ∃ w : J.Walk v₀ v₀, w.length = 2 * k - 1 := by
        let step2 : J.Walk v₀ v₀ := Walk.cons hadj (Walk.cons hadj.symm .nil)
        have hstep2 : step2.length = 2 := rfl
        have hloop : ∀ r : ℕ, ∃ w : J.Walk v₀ v₀, w.length = (Walk.cons hadj q).length + 2 * r := by
          intro r
          induction r with
          | zero => exact ⟨Walk.cons hadj q, by simp⟩
          | succ r ih =>
            obtain ⟨w', hw'⟩ := ih
            exact ⟨step2.append w', by simp only [Walk.length_append, hstep2, hw']; omega⟩
        obtain ⟨w', hw'⟩ := hloop ((k - 2) - m + 1)
        exact ⟨w', by omega⟩
      refine ⟨fun _ ↦ v₀, fun _ ↦ hex_back, fun _ _ _ ↦ ⟨⟨.nil, Even.zero, Nat.zero_le _⟩, ?_⟩⟩
      exact ⟨Walk.cons hadj q, hclen ▸ ⟨m, rfl⟩, by omega⟩
  · have hcopy_fin : (toFinPattern (iteratedGenMycielski (k - 2) t)).2 ⊑ J := not_not.mp hmyc
    let e : Fin (Fintype.card (IteratedGenMycielskiVert (k - 2) t)) ≃
        IteratedGenMycielskiVert (k - 2) t := (Fintype.equivFin _).symm
    obtain ⟨φ⟩ :=
      (isoToFinPattern (iteratedGenMycielski (k - 2) t)).symm.isContained.trans hcopy_fin
    refine ⟨fun i ↦ φ (e i), fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · obtain ⟨c, _, hclen, _⟩ := exists_cycle_iteratedGenMycielski (k - 2) t ht (e i) (e i)
      refine ⟨c.map φ.toHom, ?_⟩
      simp only [Walk.length_map, hclen]
      omega
    · have hne : e i ≠ e j := e.injective.ne hij
      obtain ⟨c, _, hclen, hymem⟩ := exists_cycle_iteratedGenMycielski (k - 2) t ht (e i) (e j)
      let q₁ := c.takeUntil (e j) hymem
      let q₂ := (c.dropUntil (e j) hymem).reverse
      have hq_sum : q₁.length + q₂.length = 2 * (k - 2) + 3 := by
        have hspec : (c.takeUntil (e j) hymem).append (c.dropUntil (e j) hymem) = c := by simp
        calc q₁.length + q₂.length
          _ = (c.takeUntil (e j) hymem).length + (c.dropUntil (e j) hymem).length := by
            simp [q₁, q₂]
          _ = ((c.takeUntil (e j) hymem).append (c.dropUntil (e j) hymem)).length :=
            (Walk.length_append _ _).symm
          _ = c.length := congrArg Walk.length hspec
          _ = 2 * (k - 2) + 3 := hclen
      have hq₁_pos : 0 < q₁.length :=
        Nat.pos_of_ne_zero fun h0 ↦ hne (eq_of_walk_length_eq_zero q₁ h0)
      have hq₂_pos : 0 < q₂.length :=
        Nat.pos_of_ne_zero fun h0 ↦ hne (eq_of_walk_length_eq_zero q₂ h0)
      have hpar : Odd q₁.length ∨ Odd q₂.length := by
        by_contra! hneven
        have hev := hneven.1.add hneven.2
        rw [hq_sum] at hev
        obtain ⟨r, hr⟩ := hev
        omega
      rcases hpar with hodd₁ | hodd₂
      · have hev₂ : Even q₂.length := by
          rw [Nat.odd_iff] at hodd₁
          exact Nat.even_iff.mpr (by omega)
        exact ⟨⟨q₂.map φ.toHom, by simpa using hev₂, by simp only [Walk.length_map]; omega⟩,
          ⟨q₁.map φ.toHom, by simpa using hodd₁, by simp only [Walk.length_map]; omega⟩⟩
      · have hev₁ : Even q₁.length := by
          rw [Nat.odd_iff] at hodd₂
          exact Nat.even_iff.mpr (by omega)
        exact ⟨⟨q₁.map φ.toHom, by simpa using hev₁, by simp only [Walk.length_map]; omega⟩,
          ⟨q₂.map φ.toHom, by simpa using hodd₂, by simp only [Walk.length_map]; omega⟩⟩

/-! ### 2. Uniform Target Graph Packing for `IsAsymHomAdmissible` -/

private lemma preconnected_iteratedGenMycielski (k t : ℕ) (ht : 3 ≤ t) :
    (iteratedGenMycielski k t).Preconnected := by
  have := Classical.decEq (IteratedGenMycielskiVert k t)
  intro x y
  obtain ⟨c, _, _, hymem⟩ := exists_cycle_iteratedGenMycielski k t ht x y
  exact (c.takeUntil y hymem).reachable

private lemma familyFree_pad_fin {ℱ : Set (Σ n : ℕ, SimpleGraph (Fin n))}
    (hconn : ∀ p ∈ ℱ, 0 < p.1 ∧ p.2.Preconnected ∧ ∀ v : Fin p.1, ∃ w : Fin p.1, p.2.Adj v w)
    {m N₀ : ℕ} (hm : m ≤ N₀) {J : SimpleGraph (Fin m)} (hJ : FamilyFree ℱ J) :
    let J' : SimpleGraph (Fin N₀) :=
      { Adj := fun a b ↦ ∃ (ha : a.val < m) (hb : b.val < m), J.Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩
        symm := ⟨fun _ _ ⟨ha, hb, hadj⟩ ↦ ⟨hb, ha, hadj.symm⟩⟩
        loopless := ⟨fun a ⟨ha, _, hadj⟩ ↦ J.loopless.irrefl ⟨a.val, ha⟩ hadj⟩ }
    FamilyFree ℱ J' ∧ Nonempty (J →g J') := by
  intro J'
  refine ⟨?_, ?_⟩
  · intro p hp ⟨φ⟩
    obtain ⟨_, _, hdeg_pos⟩ := hconn p hp
    have hall_lt : ∀ v : Fin p.1, (φ v).val < m := by
      intro v
      obtain ⟨w, hadj⟩ := hdeg_pos v
      obtain ⟨ha, _, _⟩ := φ.toHom.map_rel hadj
      exact ha
    let ψ : p.2.Copy J :=
      { toHom :=
          { toFun := fun v ↦ ⟨(φ v).val, hall_lt v⟩
            map_rel' := by
              intro u v hadj
              obtain ⟨_, _, hadj'⟩ := φ.toHom.map_rel hadj
              exact hadj' }
        injective' := fun u v huv ↦
          φ.injective (Fin.ext (congrArg (Fin.val : Fin m → ℕ) huv)) }
    exact hJ p hp ⟨ψ⟩
  · refine ⟨⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hm⟩, fun {i j} hadj ↦ ?_⟩⟩
    exact ⟨i.isLt, j.isLt, hadj⟩

/-- Converts a per-graph bounded-size `ℱ₂`-free target into a single finite `ℱ₂`-free target
graph `H : SimpleGraph (Fin N)` witnessing `IsAsymHomAdmissible ℱ₁ ℱ₂ c`. -/
theorem exists_uniform_target_of_bounded_target
    {ℱ₁ ℱ₂ : Set (Σ n : ℕ, SimpleGraph (Fin n))} {c : ℝ}
    (hconn : ∀ p ∈ ℱ₂, 0 < p.1 ∧ p.2.Preconnected ∧ ∀ v : Fin p.1, ∃ w : Fin p.1, p.2.Adj v w)
    (N₀ : ℕ)
    (hbound : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      FamilyFree ℱ₁ G → c * (n : ℝ) ≤ (G.minDegree : ℝ) →
      ∃ (m : ℕ) (J : SimpleGraph (Fin m)), m ≤ N₀ ∧ FamilyFree ℱ₂ J ∧ Nonempty (G →g J)) :
    IsAsymHomAdmissible ℱ₁ ℱ₂ c := by
  classical
  let Valid := {J : SimpleGraph (Fin N₀) // FamilyFree ℱ₂ J}
  let Hsum : SimpleGraph (Valid × Fin N₀) :=
    { Adj := fun a b ↦ a.1 = b.1 ∧ a.1.1.Adj a.2 b.2
      symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h1 ▸ h2.symm⟩⟩
      loopless := ⟨fun a ⟨_, h2⟩ ↦ a.1.1.loopless.irrefl a.2 h2⟩ }
  have hHsum_free : FamilyFree ℱ₂ Hsum := by
    intro p hp ⟨φ⟩
    obtain ⟨hp_pos, hp_conn, _⟩ := hconn p hp
    have hwalk_eq : ∀ {a b : Fin p.1}, p.2.Walk a b → (φ a).1 = (φ b).1 := by
      intro a b w
      induction w with
      | nil => rfl
      | @cons x y _ hadj _ ih => exact (φ.toHom.map_rel hadj).1.trans ih
    let J₀ : Valid := (φ ⟨0, hp_pos⟩).1
    have hcomp1 : ∀ v : Fin p.1, (φ v).1 = J₀ := by
      intro v
      obtain ⟨w⟩ := hp_conn v ⟨0, hp_pos⟩
      exact hwalk_eq w
    let ψ : p.2.Copy J₀.1 :=
      { toHom :=
          { toFun := fun v ↦ (φ v).2
            map_rel' := by
              intro u v hadj
              have hadj' : ((φ u).1).1.Adj (φ u).2 (φ v).2 := (φ.toHom.map_rel hadj).2
              rw [hcomp1 u] at hadj'
              exact hadj' }
        injective' := fun u v huv ↦
          φ.injective (Prod.ext ((hcomp1 u).trans (hcomp1 v).symm)
            (Fin.ext (congrArg (Fin.val : Fin N₀ → ℕ) huv))) }
    exact J₀.2 p hp ⟨ψ⟩
  let e : Fin (Fintype.card (Valid × Fin N₀)) ≃ Valid × Fin N₀ := (Fintype.equivFin _).symm
  let H : SimpleGraph (Fin (Fintype.card (Valid × Fin N₀))) := Hsum.comap e
  have hiso : H ≃g Hsum :=
    { toEquiv := e
      map_rel_iff' := Iff.rfl }
  refine ⟨Fintype.card (Valid × Fin N₀), H, (familyFree_congr hiso).mpr hHsum_free,
    fun n G _ hG hdeg ↦ ?_⟩
  obtain ⟨m, J, hm, hJ, ⟨f⟩⟩ := hbound n G hG hdeg
  obtain ⟨hJ'_free, ⟨g⟩⟩ := familyFree_pad_fin hconn hm hJ
  let J' : Valid := ⟨_, hJ'_free⟩
  let h : J'.1 →g Hsum :=
    { toFun := fun x ↦ (J', x)
      map_rel' := fun hadj ↦ ⟨rfl, hadj⟩ }
  exact ⟨hiso.symm.toHom.comp (h.comp (g.comp f))⟩

/-- Every pattern in `insert (toFinPattern (iteratedGenMycielski (k - 2) t))
(oddCycleFamily (2 * k - 3))` (`t ≥ 3`) is nonempty, preconnected, and has no isolated
vertices. -/
theorem pattern_nonempty_preconnected (k t : ℕ) (ht : 3 ≤ t) :
    ∀ p ∈ insert (toFinPattern (iteratedGenMycielski (k - 2) t))
      (oddCycleFamily (2 * k - 3)),
      0 < p.1 ∧ p.2.Preconnected ∧ ∀ v : Fin p.1, ∃ w : Fin p.1, p.2.Adj v w := by
  classical
  intro p hp
  rcases Set.mem_insert_iff.mp hp with rfl | hcyc
  · let e : Fin (Fintype.card (IteratedGenMycielskiVert (k - 2) t)) ≃
        IteratedGenMycielskiVert (k - 2) t := (Fintype.equivFin _).symm
    have hpos : 0 < Fintype.card (IteratedGenMycielskiVert (k - 2) t) := by
      rcases Nat.eq_zero_or_pos (Fintype.card (IteratedGenMycielskiVert (k - 2) t)) with h0 | hpos
      · exfalso
        have hne : Nonempty (IteratedGenMycielskiVert (k - 2) t) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
          have heq : 3 + m = (m + 1) + 2 := by omega
          rw [heq]
          exact ⟨Sum.inr ()⟩
        exact Fintype.card_ne_zero h0
      · exact hpos
    refine ⟨hpos, fun x y ↦ ?_, fun v ↦ ?_⟩
    · obtain ⟨w⟩ := preconnected_iteratedGenMycielski (k - 2) t ht (e x) (e y)
      let φ : iteratedGenMycielski (k - 2) t →g (toFinPattern (iteratedGenMycielski (k - 2) t)).2 :=
        { toFun := e.symm
          map_rel' := by
            intro a b hadj
            change (iteratedGenMycielski (k - 2) t).Adj (e (e.symm a)) (e (e.symm b))
            simpa using hadj }
      have hx : φ (e x) = x := e.symm_apply_apply x
      have hy : φ (e y) = y := e.symm_apply_apply y
      exact ⟨(w.map φ).copy hx hy⟩
    · obtain ⟨c, _, hclen, _⟩ := exists_cycle_iteratedGenMycielski (k - 2) t ht (e v) (e v)
      cases c with
      | nil => simp at hclen
      | @cons _ u _ hadj _ =>
        refine ⟨e.symm u, ?_⟩
        change (iteratedGenMycielski (k - 2) t).Adj (e v) (e (e.symm u))
        simpa using hadj
  · obtain ⟨m, hm1, _, rfl⟩ := hcyc
    dsimp only
    refine ⟨by omega, preconnected_cycleGraph, fun v ↦ ?_⟩
    refine ⟨v + 1, cycleGraph_adj'.mpr (Or.inr ?_)⟩
    have hsub : (v + 1) - v = 1 := add_sub_cancel_left v 1
    simp [hsub, Nat.mod_eq_of_lt (show 1 < 2 * m + 1 by omega)]

/-! ### 3. Iterative Neighborhood Refinement `ℛ¹, ..., ℛ^k` and Quotient Graph -/

/-- Tower function bounding the number of parts of the `k`-fold neighborhood refinement
partition $\mathcal{R}^k$ starting from `B` base profile classes. -/
def towerBound (B : ℕ) : ℕ → ℕ
  | 0 => B
  | d + 1 => towerBound B d * 2 ^ (towerBound B d)

private def RefCodeType (B : ℕ) : ℕ → Type
  | 0 => Fin B
  | d + 1 => RefCodeType B d × (RefCodeType B d → Bool)

private def refCodeTypeInstances (B : ℕ) :
    ∀ d : ℕ, Fintype (RefCodeType B d) × DecidableEq (RefCodeType B d)
  | 0 => ⟨inferInstanceAs (Fintype (Fin B)), inferInstanceAs (DecidableEq (Fin B))⟩
  | d + 1 =>
    let ih := refCodeTypeInstances B d
    ⟨@instFintypeProd _ _ ih.1 (@Pi.instFintype _ _ ih.2 ih.1 _),
     @instDecidableEqProd _ _ ih.2
       (@Fintype.decidablePiFintype _ _ (fun _ ↦ inferInstanceAs (DecidableEq Bool)) ih.1)⟩

private instance instFintypeRefCodeType (B d : ℕ) : Fintype (RefCodeType B d) :=
  (refCodeTypeInstances B d).1

private instance instDecidableEqRefCodeType (B d : ℕ) : DecidableEq (RefCodeType B d) :=
  (refCodeTypeInstances B d).2

private lemma card_refCodeType_le (B : ℕ) :
    ∀ d : ℕ, Fintype.card (RefCodeType B d) ≤ towerBound B d
  | 0 => by
    have h : Fintype.card (RefCodeType B 0) = B := Fintype.card_fin B
    exact h.le
  | d + 1 => by
    have ih := card_refCodeType_le B d
    have hprod : Fintype.card (RefCodeType B (d + 1)) =
        Fintype.card (RefCodeType B d) * 2 ^ Fintype.card (RefCodeType B d) := by
      refine (Fintype.card_prod (RefCodeType B d) (RefCodeType B d → Bool)).trans ?_
      rw [Fintype.card_fun, Fintype.card_bool]
    rw [hprod]
    exact Nat.mul_le_mul ih (Nat.pow_le_pow_right (by decide) ih)

private def refCode {n B : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (profile : Fin n → Fin B) : (d : ℕ) → Fin n → RefCodeType B d
  | 0, u => profile u
  | d + 1, u =>
    (refCode G profile d u, fun c ↦ decide (∃ u', G.Adj u u' ∧ refCode G profile d u' = c))

private lemma refCode_eq_of_succ_eq {n B : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (profile : Fin n → Fin B) {d : ℕ} {u v : Fin n}
    (h : refCode G profile (d + 1) u = refCode G profile (d + 1) v) :
    refCode G profile d u = refCode G profile d v :=
  (Prod.mk.inj h).1

private lemma refCode_le_of_eq {n B : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (profile : Fin n → Fin B) {r d : ℕ} (hr : r ≤ d) {u v : Fin n}
    (h : refCode G profile d u = refCode G profile d v) :
    refCode G profile r u = refCode G profile r v := by
  induction d with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0
    exact h
  | succ d ih =>
    rcases eq_or_lt_of_le hr with rfl | hlt
    · exact h
    · exact ih (by omega) (refCode_eq_of_succ_eq G profile h)

private lemma exists_adj_refCode_of_succ_eq {n B : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (profile : Fin n → Fin B) {d : ℕ} {u v u' : Fin n}
    (h : refCode G profile (d + 1) u = refCode G profile (d + 1) v) (hadj : G.Adj u u') :
    ∃ v', G.Adj v v' ∧ refCode G profile d v' = refCode G profile d u' := by
  have hfun := congrFun (Prod.mk.inj h).2 (refCode G profile d u')
  simp only [decide_eq_decide] at hfun
  exact hfun.mp ⟨u', hadj, rfl⟩

private lemma exists_walk_lift_of_le {n B : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (profile : Fin n → Fin B) {N_quot : ℕ} (quotProj : Fin n → Fin N_quot)
    (hproj_surj : Function.Surjective quotProj) {d : ℕ}
    (hproj_iff :
      ∀ u v : Fin n, quotProj u = quotProj v ↔ refCode G profile d u = refCode G profile d v)
    (quotGraph : SimpleGraph (Fin N_quot))
    (hadj_quot : ∀ a b : Fin N_quot, quotGraph.Adj a b →
      ∃ u v : Fin n, G.Adj u v ∧ quotProj u = a ∧ quotProj v = b) :
    ∀ {ℓ : ℕ}, ℓ ≤ 2 * d + 1 → ∀ {a b : Fin N_quot} (w : quotGraph.Walk a b), w.length = ℓ →
      ∃ (x y : Fin n) (wG : G.Walk x y),
        wG.length = ℓ ∧
        (∃ u, quotProj u = a ∧ profile x = profile u) ∧
        (∃ v, quotProj v = b ∧ profile y = profile v) := by
  have step_outward : ∀ (m rem r : ℕ) (hrem : m - r = rem) (hm : m ≤ d)
      {a b : Fin N_quot} (w : quotGraph.Walk a b),
      2 * m ≤ w.length → r ≤ m →
      ∀ (x y : Fin n) (wG : G.Walk x y),
        wG.length = 2 * r →
        (∃ u, quotProj u = w.getVert (m - r) ∧
          refCode G profile (d - r) x = refCode G profile (d - r) u) →
        (∃ v, quotProj v = w.getVert (m + r) ∧
          refCode G profile (d - r) y = refCode G profile (d - r) v) →
        ∃ (x' y' : Fin n) (wG' : G.Walk x' y'),
          wG'.length = 2 * m ∧
          (∃ u, quotProj u = w.getVert 0 ∧
            refCode G profile (d - m) x' = refCode G profile (d - m) u) ∧
          (∃ v, quotProj v = w.getVert (2 * m) ∧
            refCode G profile (d - m) y' = refCode G profile (d - m) v) := by
    intro m rem
    induction rem with
    | zero =>
      intro r hrem hm a b w hlen hrm x y wG hwG hx hy
      have hmr : m = r := by omega
      subst hmr
      simp only [Nat.sub_self, ← two_mul] at hx hy
      exact ⟨x, y, wG, hwG, hx, hy⟩
    | succ rem ih =>
      intro r hrem hm a b w hlen hrm x y wG hwG ⟨u, hu_proj, hu_code⟩ ⟨v, hv_proj, hv_code⟩
      have hr_lt_m : r < m := by omega
      have hlt_left : m - (r + 1) < w.length := by omega
      have hlt_right : m + r < w.length := by omega
      have hadj_l : quotGraph.Adj (w.getVert (m - (r + 1))) (w.getVert (m - r)) := by
        have hstep := w.adj_getVert_succ hlt_left
        have heq : m - (r + 1) + 1 = m - r := by omega
        rwa [heq] at hstep
      have hadj_r : quotGraph.Adj (w.getVert (m + r)) (w.getVert (m + (r + 1))) := by
        have hstep := w.adj_getVert_succ hlt_right
        have heq : m + r + 1 = m + (r + 1) := by omega
        rwa [heq] at hstep
      obtain ⟨u₀, u₁, hadj_u, hu₀_proj, hu₁_proj⟩ := hadj_quot _ _ hadj_l
      obtain ⟨v₀, v₁, hadj_v, hv₀_proj, hv₁_proj⟩ := hadj_quot _ _ hadj_r
      have hcode_u : refCode G profile (d - r) u₁ = refCode G profile (d - r) x :=
        (refCode_le_of_eq G profile (Nat.sub_le d r)
          ((hproj_iff u₁ u).mp (hu₁_proj.trans hu_proj.symm))).trans hu_code.symm
      have hcode_v : refCode G profile (d - r) v₀ = refCode G profile (d - r) y :=
        (refCode_le_of_eq G profile (Nat.sub_le d r)
          ((hproj_iff v₀ v).mp (hv₀_proj.trans hv_proj.symm))).trans hv_code.symm
      have hdr_eq : d - r = (d - (r + 1)) + 1 := by omega
      rw [hdr_eq] at hcode_u hcode_v
      obtain ⟨x₁, hx₁_adj, hx₁_code⟩ := exists_adj_refCode_of_succ_eq G profile hcode_u hadj_u.symm
      obtain ⟨y₁, hy₁_adj, hy₁_code⟩ := exists_adj_refCode_of_succ_eq G profile hcode_v hadj_v
      let wG₁ : G.Walk x₁ y₁ := Walk.cons hx₁_adj.symm (wG.append (Walk.cons hy₁_adj .nil))
      have hwG₁_len : wG₁.length = 2 * (r + 1) := by
        simp only [wG₁, Walk.length_cons, Walk.length_append, Walk.length_nil, hwG]
        omega
      exact ih (r + 1) (by omega) hm w hlen (by omega) x₁ y₁ wG₁ hwG₁_len
        ⟨u₀, hu₀_proj, hx₁_code⟩ ⟨v₁, hv₁_proj, hy₁_code⟩
  have step_outward_odd : ∀ (m rem r : ℕ) (hrem : m - r = rem) (hm : m ≤ d)
      {a b : Fin N_quot} (w : quotGraph.Walk a b),
      2 * m + 1 ≤ w.length → r ≤ m →
      ∀ (x y : Fin n) (wG : G.Walk x y),
        wG.length = 2 * r + 1 →
        (∃ u, quotProj u = w.getVert (m - r) ∧
          refCode G profile (d - r) x = refCode G profile (d - r) u) →
        (∃ v, quotProj v = w.getVert (m + 1 + r) ∧
          refCode G profile (d - r) y = refCode G profile (d - r) v) →
        ∃ (x' y' : Fin n) (wG' : G.Walk x' y'),
          wG'.length = 2 * m + 1 ∧
          (∃ u, quotProj u = w.getVert 0 ∧
            refCode G profile (d - m) x' = refCode G profile (d - m) u) ∧
          (∃ v, quotProj v = w.getVert (2 * m + 1) ∧
            refCode G profile (d - m) y' = refCode G profile (d - m) v) := by
    intro m rem
    induction rem with
    | zero =>
      intro r hrem hm a b w hlen hrm x y wG hwG hx hy
      have hmr : m = r := by omega
      subst hmr
      have h2m1 : m + 1 + m = 2 * m + 1 := by omega
      simp only [Nat.sub_self, h2m1] at hx hy
      exact ⟨x, y, wG, hwG, hx, hy⟩
    | succ rem ih =>
      intro r hrem hm a b w hlen hrm x y wG hwG ⟨u, hu_proj, hu_code⟩ ⟨v, hv_proj, hv_code⟩
      have hr_lt_m : r < m := by omega
      have hlt_left : m - (r + 1) < w.length := by omega
      have hlt_right : m + 1 + r < w.length := by omega
      have hadj_l : quotGraph.Adj (w.getVert (m - (r + 1))) (w.getVert (m - r)) := by
        have hstep := w.adj_getVert_succ hlt_left
        have heq : m - (r + 1) + 1 = m - r := by omega
        rwa [heq] at hstep
      have hadj_r : quotGraph.Adj (w.getVert (m + 1 + r)) (w.getVert (m + 1 + (r + 1))) := by
        have hstep := w.adj_getVert_succ hlt_right
        have heq : m + 1 + r + 1 = m + 1 + (r + 1) := by omega
        rwa [heq] at hstep
      obtain ⟨u₀, u₁, hadj_u, hu₀_proj, hu₁_proj⟩ := hadj_quot _ _ hadj_l
      obtain ⟨v₀, v₁, hadj_v, hv₀_proj, hv₁_proj⟩ := hadj_quot _ _ hadj_r
      have hcode_u : refCode G profile (d - r) u₁ = refCode G profile (d - r) x :=
        (refCode_le_of_eq G profile (Nat.sub_le d r)
          ((hproj_iff u₁ u).mp (hu₁_proj.trans hu_proj.symm))).trans hu_code.symm
      have hcode_v : refCode G profile (d - r) v₀ = refCode G profile (d - r) y :=
        (refCode_le_of_eq G profile (Nat.sub_le d r)
          ((hproj_iff v₀ v).mp (hv₀_proj.trans hv_proj.symm))).trans hv_code.symm
      have hdr_eq : d - r = (d - (r + 1)) + 1 := by omega
      rw [hdr_eq] at hcode_u hcode_v
      obtain ⟨x₁, hx₁_adj, hx₁_code⟩ := exists_adj_refCode_of_succ_eq G profile hcode_u hadj_u.symm
      obtain ⟨y₁, hy₁_adj, hy₁_code⟩ := exists_adj_refCode_of_succ_eq G profile hcode_v hadj_v
      let wG₁ : G.Walk x₁ y₁ := Walk.cons hx₁_adj.symm (wG.append (Walk.cons hy₁_adj .nil))
      have hwG₁_len : wG₁.length = 2 * (r + 1) + 1 := by
        simp only [wG₁, Walk.length_cons, Walk.length_append, Walk.length_nil, hwG]
        omega
      exact ih (r + 1) (by omega) hm w hlen (by omega) x₁ y₁ wG₁ hwG₁_len
        ⟨u₀, hu₀_proj, hx₁_code⟩ ⟨v₁, hv₁_proj, hy₁_code⟩
  intro ℓ hℓ a b w hwlen
  rcases Nat.even_or_odd ℓ with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : m ≤ d := by omega
    obtain ⟨x₀, hx₀⟩ := hproj_surj (w.getVert m)
    obtain ⟨x', y', wG', hwG'_len, ⟨u, hu_proj, hu_code⟩, ⟨v, hv_proj, hv_code⟩⟩ :=
      step_outward m (m - 0) 0 rfl hm w (by omega) (Nat.zero_le m) x₀ x₀ .nil rfl
        ⟨x₀, hx₀, rfl⟩ ⟨x₀, hx₀, rfl⟩
    have hu_a : quotProj u = a := hu_proj.trans w.getVert_zero
    have hv_b : quotProj v = b := hv_proj.trans (by rw [two_mul, ← hwlen]; exact w.getVert_length)
    exact ⟨x', y', wG', by omega,
      ⟨u, hu_a, refCode_le_of_eq G profile (Nat.zero_le _) hu_code⟩,
      ⟨v, hv_b, refCode_le_of_eq G profile (Nat.zero_le _) hv_code⟩⟩
  · have hm : m ≤ d := by omega
    have hlt_mid : m < w.length := by omega
    have hadj_mid : quotGraph.Adj (w.getVert m) (w.getVert (m + 1)) := w.adj_getVert_succ hlt_mid
    obtain ⟨x₀, y₀, hadj₀, hx₀, hy₀⟩ := hadj_quot _ _ hadj_mid
    obtain ⟨x', y', wG', hwG'_len, ⟨u, hu_proj, hu_code⟩, ⟨v, hv_proj, hv_code⟩⟩ :=
      step_outward_odd m (m - 0) 0 rfl hm w (by omega) (Nat.zero_le m)
        x₀ y₀ (Walk.cons hadj₀ .nil) rfl ⟨x₀, hx₀, rfl⟩ ⟨y₀, hy₀, rfl⟩
    have hu_a : quotProj u = a := hu_proj.trans w.getVert_zero
    have hv_b : quotProj v = b := hv_proj.trans (by rw [← hwlen]; exact w.getVert_length)
    exact ⟨x', y', wG', hwG'_len,
      ⟨u, hu_a, refCode_le_of_eq G profile (Nat.zero_le _) hu_code⟩,
      ⟨v, hv_b, refCode_le_of_eq G profile (Nat.zero_le _) hv_code⟩⟩

/-- Constructs the quotient graph $G / \mathcal{R}^k$ on at most `towerBound B (k - 1)` vertices
together with a homomorphism from `G`, and shows that if $G / \mathcal{R}^k$ fails to be
$\{C_3, \ldots, C_{2k-3}, \Gamma_{k-2}^t\}$-free, then `G` admits the short walks of Claims
`cl:exists-walk-back` and `cl:exists-walk-between` between vertices of the base profile classes. -/
theorem exists_quotient_hom_and_lifted_walks {n B k t : ℕ} (hk : 2 ≤ k) (ht : 3 ≤ t)
    (G : SimpleGraph (Fin n)) (profile : Fin n → Fin B)
    (hindep : ∀ u v : Fin n, profile u = profile v → ¬ G.Adj u v) :
    ∃ (N_quot : ℕ) (quotGraph : SimpleGraph (Fin N_quot)),
      N_quot ≤ towerBound B (k - 1) ∧
      Nonempty (G →g quotGraph) ∧
      (¬ FamilyFree
        (insert (toFinPattern (iteratedGenMycielski (k - 2) t)) (oddCycleFamily (2 * k - 3)))
        quotGraph →
        ∃ q_rep : Fin (Fintype.card (IteratedGenMycielskiVert (k - 2) t)) → Fin n,
          (∀ j, ∃ (x y : Fin n) (w : G.Walk x y),
            w.length = 2 * k - 1 ∧ profile x = profile (q_rep j) ∧ profile y = profile (q_rep j)) ∧
          (∀ j j', j ≠ j' →
            (∃ (x y : Fin n) (w : G.Walk x y),
              Even w.length ∧ w.length ≤ 2 * k - 2 ∧
              profile x = profile (q_rep j) ∧ profile y = profile (q_rep j')) ∧
            (∃ (x y : Fin n) (w : G.Walk x y),
              Odd w.length ∧ w.length ≤ 2 * k - 2 ∧
              profile x = profile (q_rep j) ∧ profile y = profile (q_rep j')))) := by
  classical
  let d := k - 1
  let codes : Finset (RefCodeType B d) := univ.image (refCode G profile d)
  let N_quot : ℕ := codes.card
  let eCodes : Fin N_quot ≃ codes := (codes.equivFin).symm
  let quotProj : Fin n → Fin N_quot := fun u ↦
    eCodes.symm ⟨refCode G profile d u, mem_image_of_mem _ (mem_univ u)⟩
  have hproj_iff : ∀ u v : Fin n,
      quotProj u = quotProj v ↔ refCode G profile d u = refCode G profile d v := by
    intro u v
    simp only [quotProj, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
  have hproj_surj : Function.Surjective quotProj := by
    intro a
    obtain ⟨u, _, hu⟩ := mem_image.mp (eCodes a).2
    refine ⟨u, ?_⟩
    apply eCodes.injective
    ext
    simpa [quotProj] using hu
  let quotGraph : SimpleGraph (Fin N_quot) :=
    { Adj := fun a b ↦ a ≠ b ∧ ∃ u v : Fin n, G.Adj u v ∧ quotProj u = a ∧ quotProj v = b
      symm := ⟨fun _ _ ⟨hne, u, v, hadj, hu, hv⟩ ↦ ⟨hne.symm, v, u, hadj.symm, hv, hu⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hhom : G →g quotGraph :=
    { toFun := quotProj
      map_rel' := by
        intro u v hadj
        refine ⟨fun heq ↦ ?_, u, v, hadj, rfl, rfl⟩
        exact hindep u v (refCode_le_of_eq G profile (Nat.zero_le _) ((hproj_iff u v).mp heq))
          hadj }
  have hN_le : N_quot ≤ towerBound B d :=
    (card_le_univ codes).trans (card_refCodeType_le B d)
  refine ⟨N_quot, quotGraph, hN_le, ⟨hhom⟩, fun hnot ↦ ?_⟩
  obtain ⟨R_vert, hback, hbetween⟩ := exists_walk_specs_of_not_free_pattern hk ht hnot
  let q_rep : Fin (Fintype.card (IteratedGenMycielskiVert (k - 2) t)) → Fin n :=
    fun j ↦ (hproj_surj (R_vert j)).choose
  have hq_rep : ∀ j, quotProj (q_rep j) = R_vert j :=
    fun j ↦ (hproj_surj (R_vert j)).choose_spec
  refine ⟨q_rep, fun j ↦ ?_, fun j j' hne ↦ ?_⟩
  · obtain ⟨w, hwlen⟩ := hback j
    obtain ⟨x, y, wG, hwGlen, ⟨u, hu, hxu⟩, ⟨v, hv, hyv⟩⟩ :=
      exists_walk_lift_of_le G profile quotProj hproj_surj hproj_iff quotGraph
        (fun _ _ h ↦ h.2) (by omega) w hwlen
    have hux : profile u = profile (q_rep j) :=
      refCode_le_of_eq G profile (Nat.zero_le _)
        ((hproj_iff u (q_rep j)).mp (hu.trans (hq_rep j).symm))
    have hvy : profile v = profile (q_rep j) :=
      refCode_le_of_eq G profile (Nat.zero_le _)
        ((hproj_iff v (q_rep j)).mp (hv.trans (hq_rep j).symm))
    exact ⟨x, y, wG, hwGlen, hxu.trans hux, hyv.trans hvy⟩
  · obtain ⟨⟨we, heven, helen⟩, ⟨wo, hodd, holen⟩⟩ := hbetween j j' hne
    obtain ⟨xe, ye, wGe, hwGe_len, ⟨ue, hue, hxeu⟩, ⟨ve, hve, hyev⟩⟩ :=
      exists_walk_lift_of_le G profile quotProj hproj_surj hproj_iff quotGraph
        (fun _ _ h ↦ h.2) (by omega) we rfl
    obtain ⟨xo, yo, wGo, hwGo_len, ⟨uo, huo, hxou⟩, ⟨vo, hvo, hyov⟩⟩ :=
      exists_walk_lift_of_le G profile quotProj hproj_surj hproj_iff quotGraph
        (fun _ _ h ↦ h.2) (by omega) wo rfl
    have hue' : profile ue = profile (q_rep j) :=
      refCode_le_of_eq G profile (Nat.zero_le _)
        ((hproj_iff ue (q_rep j)).mp (hue.trans (hq_rep j).symm))
    have hve' : profile ve = profile (q_rep j') :=
      refCode_le_of_eq G profile (Nat.zero_le _)
        ((hproj_iff ve (q_rep j')).mp (hve.trans (hq_rep j').symm))
    have huo' : profile uo = profile (q_rep j) :=
      refCode_le_of_eq G profile (Nat.zero_le _)
        ((hproj_iff uo (q_rep j)).mp (huo.trans (hq_rep j).symm))
    have hvo' : profile vo = profile (q_rep j') :=
      refCode_le_of_eq G profile (Nat.zero_le _)
        ((hproj_iff vo (q_rep j')).mp (hvo.trans (hq_rep j').symm))
    exact ⟨⟨xe, ye, wGe, hwGe_len ▸ heven, hwGe_len ▸ helen, hxeu.trans hue', hyev.trans hve'⟩,
      ⟨xo, yo, wGo, hwGo_len ▸ hodd, hwGo_len ▸ holen, hxou.trans huo', hyov.trans hvo'⟩⟩

end Papers.arxiv_2609_25390
