module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kleitos Papadopoulos, "An $O(n^5)$-Time
   Algorithm for Optimal Broadcast Domination", arXiv:2605.20526,
   https://arxiv.org/abs/2605.20526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2605_20526.StateDigraph
public import Papers.arxiv_2605_20526.WordRAM.APSP
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Tactic.Linarith

/-!
# Word-RAM residual component sweep (Phase 2) — program, realization, cost, and admissibility

Implements Phase 2 (`componentsProg`) of Algorithm 1 (`Fast-Path-Broadcast`, Section 4.5 of
`arXiv:2605.20526`) inside `PathCtx` with frontier-bounded accesses (`RealizesBounded .exact`),
`O(s^3)` amortized memory cost (`memoryCost_componentsProg_le`), and `ValidHistory`.

## Main definitions

* `inactiveCount`, `CompInv`: potential function and connected-component partition invariant.
* `componentsProg`: Phase 2 downward-radius component sweep.

## Main results

* `componentsProg_realizesBounded`, `memoryCost_componentsProg_le`, `validHistory_componentsProg`.
-/

public section

namespace Papers.arxiv_2605_20526

open SimpleGraph Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ## Section 1: Inactive-vertex potential and pure component-partition invariant -/

section PureComponents

/-- Number of inactive vertices `u < c.s` (those with `mem[c.curCompBase + u] = 0`). -/
def inactiveCount (c : PathCtx) (mem : ℕ → ℕ) : ℕ :=
  ((Finset.range c.s).filter fun u => mem (c.curCompBase + u) = 0).card

theorem inactiveCount_le (c : PathCtx) (mem : ℕ → ℕ) :
    inactiveCount c mem ≤ c.s := by
  unfold inactiveCount
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])

theorem inactiveCount_eq_of_eq_on {c : PathCtx} {m₁ m₂ : ℕ → ℕ}
    (h : ∀ u < c.s, m₁ (c.curCompBase + u) = m₂ (c.curCompBase + u)) :
    inactiveCount c m₁ = inactiveCount c m₂ := by
  unfold inactiveCount
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_right fun hu => by rw [h u hu]

theorem inactiveCount_zero_fill {c : PathCtx} {mem : ℕ → ℕ}
    (h : ∀ u < c.s, mem (c.curCompBase + u) = 0) :
    inactiveCount c mem = c.s := by
  unfold inactiveCount
  have : (Finset.range c.s).filter (fun u => mem (c.curCompBase + u) = 0) = Finset.range c.s := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
    exact h u
  rw [this, Finset.card_range]

theorem inactiveCount_activate {c : PathCtx} {mem : ℕ → ℕ} {u val : ℕ}
    (hu : u < c.s) (h0 : mem (c.curCompBase + u) = 0) (hval : val ≠ 0) :
    inactiveCount c (Function.update mem (c.curCompBase + u) val) + 1 =
      inactiveCount c mem := by
  unfold inactiveCount
  set S := (Finset.range c.s).filter fun x => mem (c.curCompBase + x) = 0
  have huS : u ∈ S := by simp [S, hu, h0]
  have hEq : (Finset.range c.s).filter
      (fun x => Function.update mem (c.curCompBase + u) val (c.curCompBase + x) = 0) =
      S.erase u := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, S]
    by_cases hxu : x = u
    · subst hxu; simp [hval]
    · have hne : c.curCompBase + x ≠ c.curCompBase + u := by omega
      rw [Function.update_of_ne hne]
      simp [hxu]
  rw [hEq, Finset.card_erase_add_one huS]

theorem inactiveCount_relabel_eq {c : PathCtx} {mem : ℕ → ℕ} {z val : ℕ}
    (hz : mem (c.curCompBase + z) ≠ 0) (hval : val ≠ 0) :
    inactiveCount c (Function.update mem (c.curCompBase + z) val) =
      inactiveCount c mem := by
  unfold inactiveCount
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun _ => ?_
  by_cases hxz : x = z
  · subst hxz; simp [hz, hval]
  · rw [Function.update_of_ne (by omega)]

/-- Exact connected-component partition invariant for an induced subgraph `H[A]` on `Fin s`,
represented by `lbl : Fin s → ℕ` and component count `nc`. -/
structure CompInv {s : ℕ} (H : SimpleGraph (Fin s)) (A : Finset (Fin s))
    (lbl : Fin s → ℕ) (nc : ℕ) : Prop where
  /-- Zero labels characterize vertices outside `A`. -/
  zero_iff : ∀ u, lbl u = 0 ↔ u ∉ A
  /-- All nonzero labels are of the form `r.1 + 1` for some `r ∈ A`. -/
  mem_range : ∀ u, lbl u ≠ 0 → ∃ r ∈ A, lbl u = r.1 + 1
  /-- Two vertices in `A` share a label iff they are reachable in `H[A]`. -/
  eq_iff_reachable : ∀ u (hu : u ∈ A) v (hv : v ∈ A),
    lbl u = lbl v ↔ (H.induce (A : Set (Fin s))).Reachable ⟨u, hu⟩ ⟨v, hv⟩
  /-- `nc` equals the exact number of distinct labels on `A`. -/
  card_eq : nc = (A.image lbl).card

theorem compInv_empty {s : ℕ} (H : SimpleGraph (Fin s)) :
    CompInv H ∅ (fun _ => 0) 0 where
  zero_iff _ := by simp
  mem_range _ h := absurd rfl h
  eq_iff_reachable _ hu := absurd hu (Finset.notMem_empty _)
  card_eq := by simp

theorem compInv_add_inactiveCount_le {c : PathCtx} {H : SimpleGraph (Fin c.s)}
    {A : Finset (Fin c.s)} {mem : ℕ → ℕ} {nc : ℕ}
    (hci : CompInv H A (fun x => mem (c.curCompBase + x.1)) nc) :
    nc + inactiveCount c mem ≤ c.s := by
  have h1 : inactiveCount c mem = Aᶜ.card := by
    unfold inactiveCount
    refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)⟩)
      (fun i hi => ?_) (fun _ _ _ _ h => congrArg Fin.val h) (fun x hx => ?_)
    · simp only [Finset.mem_filter, Finset.mem_range] at hi
      exact Finset.mem_compl.mpr ((hci.zero_iff ⟨i, hi.1⟩).mp hi.2)
    · exact ⟨x.1, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr x.2, (hci.zero_iff x).mpr (Finset.mem_compl.mp hx)⟩, rfl⟩
  have h2 : A.card + Aᶜ.card = c.s := by simp [Fintype.card_fin]
  have h3 : nc ≤ A.card := by rw [hci.card_eq]; exact Finset.card_image_le
  omega

/-- Partial-edge graph `partialInduce H A u k` on `insert u A`: all edges inside `A`, plus edges
between `u` and `{ y ∈ A | y.1 < k }`. -/
@[expose] def partialInduce {s : ℕ} (H : SimpleGraph (Fin s)) (A : Finset (Fin s))
    (u : Fin s) (k : ℕ) : SimpleGraph (insert u A : Set (Fin s)) where
  Adj x y :=
    H.Adj x.1 y.1 ∧
      ((x.1 ∈ A ∧ y.1 ∈ A) ∨ (x.1 = u ∧ y.1 ∈ A ∧ y.1.1 < k) ∨
        (y.1 = u ∧ x.1 ∈ A ∧ x.1.1 < k))
  symm := ⟨fun _ _ h => ⟨h.1.symm, by
    rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)⟩⟩
  loopless := ⟨fun x h => H.loopless.irrefl x.1 h.1⟩

theorem partialInduce_eq_induce {s : ℕ} (H : SimpleGraph (Fin s)) (A : Finset (Fin s))
    (u : Fin s) :
    partialInduce H A u s = H.induce (insert u A : Set (Fin s)) := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  simp only [partialInduce, SimpleGraph.induce_adj]
  rw [Set.mem_insert_iff, Finset.mem_coe] at hx hy
  constructor
  · exact fun h => h.1
  · intro hadj
    refine ⟨hadj, ?_⟩
    rcases hx with rfl | hxA <;> rcases hy with rfl | hyA
    · exact absurd hadj (H.loopless.irrefl _)
    · exact Or.inr (Or.inl ⟨rfl, hyA, y.2⟩)
    · exact Or.inr (Or.inr ⟨rfl, hxA, x.2⟩)
    · exact Or.inl ⟨hxA, hyA⟩

/-- Lifting reachability from `H[A]` into `partialInduce H A u 0`. -/
theorem reachable_partialInduce_zero_iff {s : ℕ} {H : SimpleGraph (Fin s)}
    {A : Finset (Fin s)} {u : Fin s} (_hu : u ∉ A)
    (a b : (insert u A : Set (Fin s))) :
    (partialInduce H A u 0).Reachable a b ↔
      a = b ∨ ∃ (ha : a.1 ∈ A) (hb : b.1 ∈ A),
        (H.induce (A : Set (Fin s))).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact Or.inl rfl
    | @cons x y z hadj tail ih =>
      have hxy : x.1 ∈ A ∧ y.1 ∈ A := by
        rcases hadj.2 with h | ⟨_, _, h0⟩ | ⟨_, _, h0⟩
        · exact h
        · exact absurd h0 (Nat.not_lt_zero _)
        · exact absurd h0 (Nat.not_lt_zero _)
      have hadjA : (H.induce (A : Set (Fin s))).Adj ⟨x.1, hxy.1⟩ ⟨y.1, hxy.2⟩ := hadj.1
      rcases ih with rfl | ⟨hyA, hzA, hr⟩
      · exact Or.inr ⟨hxy.1, hxy.2, Adj.reachable hadjA⟩
      · exact Or.inr ⟨hxy.1, hzA, (Adj.reachable hadjA).trans hr⟩
  · rintro (rfl | ⟨ha, hb, ⟨w⟩⟩)
    · exact Reachable.refl _
    · have hlift : ∀ {p q : (A : Set (Fin s))}, (H.induce (A : Set (Fin s))).Walk p q →
          (partialInduce H A u 0).Reachable
            ⟨p.1, Set.mem_insert_of_mem u p.2⟩
            ⟨q.1, Set.mem_insert_of_mem u q.2⟩ := by
        intro p q w'
        induction w' with
        | nil => exact Reachable.refl _
        | @cons x y z hadj tail ih =>
          have hstep : (partialInduce H A u 0).Adj
              ⟨x.1, Set.mem_insert_of_mem u x.2⟩
              ⟨y.1, Set.mem_insert_of_mem u y.2⟩ :=
            ⟨hadj, Or.inl ⟨Finset.mem_coe.mp x.2, Finset.mem_coe.mp y.2⟩⟩
          exact (Adj.reachable hstep).trans ih
      exact hlift w

/-- Adding one edge `{u, y}` (`y ∈ A`, `y.1 = k`) merges the components of `u` and `y` in
`partialInduce H A u (k + 1)`. -/
theorem reachable_partialInduce_succ_iff {s : ℕ} {H : SimpleGraph (Fin s)}
    {A : Finset (Fin s)} {u : Fin s} {k : ℕ} (hk : k < s)
    (a b : (insert u A : Set (Fin s))) :
    (partialInduce H A u (k + 1)).Reachable a b ↔
      (partialInduce H A u k).Reachable a b ∨
      ∃ (hy : (⟨k, hk⟩ : Fin s) ∈ A), H.Adj u ⟨k, hk⟩ ∧
        let u' : (insert u A : Set (Fin s)) := ⟨u, Set.mem_insert u (A : Set (Fin s))⟩
        let y' : (insert u A : Set (Fin s)) :=
          ⟨⟨k, hk⟩, Set.mem_insert_of_mem u (Finset.mem_coe.mpr hy)⟩
        (((partialInduce H A u k).Reachable a u' ∧ (partialInduce H A u k).Reachable y' b) ∨
         ((partialInduce H A u k).Reachable a y' ∧ (partialInduce H A u k).Reachable u' b)) := by
  let G0 := partialInduce H A u k
  let G1 := partialInduce H A u (k + 1)
  have hmono : ∀ x y, G0.Adj x y → G1.Adj x y := fun x y h => ⟨h.1, by
    rcases h.2 with h1 | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h1, h2, by omega⟩)
    · exact Or.inr (Or.inr ⟨h1, h2, by omega⟩)⟩
  have hmono_r : ∀ x y, G0.Reachable x y → G1.Reachable x y := fun x y ⟨w⟩ =>
    ⟨w.map { toFun := id, map_rel' := fun {p q} hpq => hmono p q hpq }⟩
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact Or.inl (Reachable.refl _)
    | @cons x y z hadj tail ih =>
      by_cases h0 : G0.Adj x y
      · rcases ih with hr | ⟨hyA, huy, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact Or.inl ((Adj.reachable h0).trans hr)
        · exact Or.inr ⟨hyA, huy, Or.inl ⟨(Adj.reachable h0).trans h1, h2⟩⟩
        · exact Or.inr ⟨hyA, huy, Or.inr ⟨(Adj.reachable h0).trans h1, h2⟩⟩
      · have hcase : (x.1 = u ∧ y.1 ∈ A ∧ y.1.1 = k) ∨ (y.1 = u ∧ x.1 ∈ A ∧ x.1.1 = k) := by
          rcases hadj.2 with hA | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · exact absurd ⟨hadj.1, Or.inl hA⟩ h0
          · by_cases hlt : y.1.1 < k
            · exact absurd ⟨hadj.1, Or.inr (Or.inl ⟨h1, h2, hlt⟩)⟩ h0
            · exact Or.inl ⟨h1, h2, by omega⟩
          · by_cases hlt : x.1.1 < k
            · exact absurd ⟨hadj.1, Or.inr (Or.inr ⟨h1, h2, hlt⟩)⟩ h0
            · exact Or.inr ⟨h1, h2, by omega⟩
        rcases hcase with ⟨hx, hyA, hyk⟩ | ⟨hy, hxA, hxk⟩
        · have hy_eq : y.1 = ⟨k, hk⟩ := Fin.ext hyk
          have hyA' : (⟨k, hk⟩ : Fin s) ∈ A := hy_eq ▸ hyA
          have huy : H.Adj u ⟨k, hk⟩ := by rw [← hx, ← hy_eq]; exact hadj.1
          have hx' : x = ⟨u, Set.mem_insert u (A : Set (Fin s))⟩ := Subtype.ext hx
          have hy' : y = ⟨⟨k, hk⟩, Set.mem_insert_of_mem u (Finset.mem_coe.mpr hyA')⟩ :=
            Subtype.ext hy_eq
          rcases ih with hr | ⟨_, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact Or.inr ⟨hyA', huy, Or.inl ⟨hx' ▸ Reachable.refl _, hy' ▸ hr⟩⟩
          · exact Or.inr ⟨hyA', huy, Or.inl ⟨hx' ▸ Reachable.refl _, h2⟩⟩
          · exact Or.inl (hx' ▸ h2)
        · have hx_eq : x.1 = ⟨k, hk⟩ := Fin.ext hxk
          have hxA' : (⟨k, hk⟩ : Fin s) ∈ A := hx_eq ▸ hxA
          have huy : H.Adj u ⟨k, hk⟩ := by rw [← hy, ← hx_eq]; exact hadj.1.symm
          have hy' : y = ⟨u, Set.mem_insert u (A : Set (Fin s))⟩ := Subtype.ext hy
          have hx' : x = ⟨⟨k, hk⟩, Set.mem_insert_of_mem u (Finset.mem_coe.mpr hxA')⟩ :=
            Subtype.ext hx_eq
          rcases ih with hr | ⟨_, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact Or.inr ⟨hxA', huy, Or.inr ⟨hx' ▸ Reachable.refl _, hy' ▸ hr⟩⟩
          · exact Or.inl (hx' ▸ h2)
          · exact Or.inr ⟨hxA', huy, Or.inr ⟨hx' ▸ Reachable.refl _, h2⟩⟩
  · rintro (hr | ⟨hyA, huy, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · exact hmono_r _ _ hr
    · have hadj1 : G1.Adj ⟨u, Set.mem_insert u (A : Set (Fin s))⟩
          ⟨⟨k, hk⟩, Set.mem_insert_of_mem u (Finset.mem_coe.mpr hyA)⟩ :=
        ⟨huy, Or.inr (Or.inl ⟨rfl, hyA, Nat.lt_succ_self k⟩)⟩
      exact (hmono_r _ _ h1).trans ((Adj.reachable hadj1).trans (hmono_r _ _ h2))
    · have hadj1 : G1.Adj ⟨⟨k, hk⟩, Set.mem_insert_of_mem u (Finset.mem_coe.mpr hyA)⟩
          ⟨u, Set.mem_insert u (A : Set (Fin s))⟩ :=
        ⟨huy.symm, Or.inr (Or.inr ⟨rfl, hyA, Nat.lt_succ_self k⟩)⟩
      exact (hmono_r _ _ h1).trans ((Adj.reachable hadj1).trans (hmono_r _ _ h2))

end PureComponents

/-! ## Section 2: Phase 2 (`componentsProg`) — Reverse-Radius Component Sweep -/

section ComponentsProg

/-- One step of `relabelProg`: replace `curComp[z] = oldLbl` with `newLbl`. -/
@[expose] def relabelStep (d : (PathCtx × ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let c := d.1.1
  let oldLbl := d.1.2.1
  let newLbl := d.1.2.2
  let z := d.2
  let cz ← Memory.read (c.curCompBase + z)
  if cz = oldLbl then
    Memory.write (c.curCompBase + z) newLbl
  else
    pure ()
  pure (z + 1)

/-- Relabel all cells `curComp[0..c.s-1]` equal to `oldLbl` with `newLbl`. -/
@[expose] def relabelProg (d : PathCtx × ℕ × ℕ) : Memory.Prog Unit := do
  let _ ← iterate relabelStep d d.1.s 0
  pure ()

/-- One step of neighbor-merging for newly activated vertex `u`: if `adj[u, y] = 1` and `y` is in
a different active component (`cu ≠ 0 ∧ cy ≠ 0 ∧ cy ≠ cu ∧ 1 ≤ nc`), relabel `cy → cu` and
decrement `nc`. State is `(y, nc)`. -/
@[expose] def mergeNbrStep (d : (PathCtx × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let c := d.1.1
  let u := d.1.2
  let y := d.2.1
  let nc := d.2.2
  let a ← Memory.read (c.adjBase + u * c.s + y)
  if a = 1 then
    let cu ← Memory.read (c.curCompBase + u)
    let cy ← Memory.read (c.curCompBase + y)
    if cu ≠ 0 ∧ cy ≠ 0 ∧ cy ≠ cu ∧ 1 ≤ nc then
      relabelProg (c, cy, cu)
      pure (y + 1, nc - 1)
    else
      pure (y + 1, nc)
  else
    pure (y + 1, nc)

/-- One step of activating layer `p + 1` for center `v`: check `dist[v, u] = p + 1` and
`curComp[u] = 0`; if so, activate `curComp[u] := u + 1`, increment `nc`, and merge active
neighbors. State is `(u, nc)`. -/
@[expose] def activateUStep (d : (PathCtx × ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let c := d.1.1
  let v := d.1.2.1
  let p := d.1.2.2
  let u := d.2.1
  let nc := d.2.2
  let dv ← Memory.read (c.distBase + v * c.s + u)
  let cu ← Memory.read (c.curCompBase + u)
  if dv = p + 1 ∧ cu = 0 then
    Memory.write (c.curCompBase + u) (u + 1)
    let res ← iterate mergeNbrStep (c, u) c.s (0, nc + 1)
    pure (u + 1, res.2)
  else
    pure (u + 1, nc)

/-- One step of snapshotting canonical labels `Comp(v, p, u) ∈ {0, 1, 2}` and component sizes
`sz0, sz1` when `nc ≤ 2`. State is `(u, lbl1, sz0, sz1)`. -/
@[expose] def snapshotUStep (d : (PathCtx × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) :
    Memory.Prog (ℕ × ℕ × ℕ × ℕ) := do
  let c := d.1.1
  let v := d.1.2.1
  let p := d.1.2.2
  let u := d.2.1
  let lbl1 := d.2.2.1
  let sz0 := d.2.2.2.1
  let sz1 := d.2.2.2.2
  let cu ← Memory.read (c.curCompBase + u)
  if cu = 0 then
    Memory.write (c.compLblBase + (v * c.s + p) * c.s + u) 0
    pure (u + 1, lbl1, sz0, sz1)
  else if lbl1 = 0 then
    Memory.write (c.compLblBase + (v * c.s + p) * c.s + u) 1
    pure (u + 1, cu, sz0 + 1, sz1)
  else if cu = lbl1 then
    Memory.write (c.compLblBase + (v * c.s + p) * c.s + u) 1
    pure (u + 1, lbl1, sz0 + 1, sz1)
  else
    Memory.write (c.compLblBase + (v * c.s + p) * c.s + u) 2
    pure (u + 1, lbl1, sz0, sz1 + 1)

/-- One downward radius step for center `v`: activate layer `p + 1`, record `kappa[v, p]`, and if
`nc ≤ 2` snapshot `compLbl[v, p, *]` and `compSz[v, p, 0..1]`. State is `(p, nc)`. -/
@[expose] def sweepPStep (d : (PathCtx × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let c := d.1.1
  let v := d.1.2
  let p := d.2.1
  let nc := d.2.2
  let resA ← iterate activateUStep (c, v, p) c.s (0, nc)
  let nc' := resA.2
  Memory.write (c.kappaBase + v * c.s + p) nc'
  if nc' ≤ 2 then
    let resS ← iterate snapshotUStep (c, v, p) c.s (0, 0, 0, 0)
    Memory.write (c.compSzBase + (v * c.s + p) * 2) resS.2.2.1
    Memory.write (c.compSzBase + (v * c.s + p) * 2 + 1) resS.2.2.2
  else
    pure ()
  pure (p - 1, nc')

/-- Sweep all radii `p = s - 1, ..., 1` for one center `v`. -/
@[expose] def sweepCenterStep (d : PathCtx × ℕ) : Memory.Prog ℕ := do
  let c := d.1
  let v := d.2
  fillRangeProg ((c.curCompBase, 0), c.s)
  let _ ← iterate sweepPStep (c, v) (c.s - 1) (c.s - 1, 0)
  pure (v + 1)

/-- **Phase 2 (`componentsProg`)**: compute `kappa`, `compLbl`, and `compSz` for all centers
`v < c.s` and radii `1 ≤ p < c.s` in `O(s^3)` memory operations and `O(s^3)` space. -/
@[expose] def componentsProg (c : PathCtx) : Memory.Prog Unit := do
  let _ ← iterate sweepCenterStep c c.s 0
  pure ()

/-! ### Exact single-step evaluations and bounds for Phase 2 helpers -/

theorem relabelStep_eval (c : PathCtx) (oldLbl newLbl z : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (relabelStep ((c, oldLbl, newLbl), z)) = z + 1 ∧
      (Memory.spec 0).clientState s (relabelStep ((c, oldLbl, newLbl), z)) =
        if s.mem (c.curCompBase + z) = oldLbl then
          Memory.State.mk (Function.update s.mem (c.curCompBase + z) newLbl) s.frontier
        else s := by
  unfold relabelStep
  dsimp only
  rw [clientResult_bind_read, clientState_bind_read]
  split_ifs
  · rw [clientResult_bind_write, clientResult_pure, clientState_bind_write, clientState_pure]
    exact ⟨rfl, rfl⟩
  · rw [clientResult_pure, clientState_pure]
    exact ⟨rfl, rfl⟩

theorem relabelProg_spec (c : PathCtx) (oldLbl newLbl : ℕ) (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s (relabelProg (c, oldLbl, newLbl))
    s'.frontier = s.frontier ∧
      (∀ z < c.s, s'.mem (c.curCompBase + z) =
        if s.mem (c.curCompBase + z) = oldLbl then newLbl else s.mem (c.curCompBase + z)) ∧
      (∀ a, (a < c.curCompBase ∨ c.curCompBase + c.s ≤ a) → s'.mem a = s.mem a) := by
  have hinv := iterate_invariant_of relabelStep (c, oldLbl, newLbl)
    (fun rem (z : ℕ) t => z + rem = c.s ∧ t.frontier = s.frontier ∧
      (∀ i < z, t.mem (c.curCompBase + i) =
        if s.mem (c.curCompBase + i) = oldLbl then newLbl else s.mem (c.curCompBase + i)) ∧
      (∀ a, (a < c.curCompBase ∨ c.curCompBase + z ≤ a) → t.mem a = s.mem a))
    (fun rem z t ⟨hsum, hfr, hdone, hframe⟩ => by
      obtain ⟨hres, hst⟩ := relabelStep_eval c oldLbl newLbl z t
      have hz_eq : t.mem (c.curCompBase + z) = s.mem (c.curCompBase + z) :=
        hframe _ (Or.inr (by omega))
      rw [hres, hst, hz_eq]
      split_ifs with heq
      · dsimp only
        refine ⟨by omega, hfr, fun i hi => ?_, fun a ha => ?_⟩
        · rcases eq_or_ne i z with rfl | hne
          · rw [Function.update_self]; simp [heq]
          · rw [Function.update_of_ne (by omega)]; exact hdone i (by omega)
        · rw [Function.update_of_ne (by omega)]; exact hframe a (by omega)
      · refine ⟨by omega, hfr, fun i hi => ?_, fun a ha => hframe a (by omega)⟩
        rcases eq_or_ne i z with rfl | hne
        · rw [hz_eq]; simp [heq]
        · exact hdone i (by omega))
    (n := c.s) (a := 0) (s := s)
    ⟨Nat.zero_add _, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  dsimp only [relabelProg]
  rw [clientState_bind, clientState_pure]
  exact ⟨hinv.2.1, fun z hz => hinv.2.2.1 z (by omega), fun a ha => hinv.2.2.2 a (by omega)⟩

theorem relabelProg_inactiveCount {c : PathCtx} {oldLbl newLbl : ℕ}
    (hold : oldLbl ≠ 0) (hnew : newLbl ≠ 0) (s : Memory.State) :
    inactiveCount c ((Memory.spec 0).clientState s (relabelProg (c, oldLbl, newLbl))).mem =
      inactiveCount c s.mem := by
  have hsp := relabelProg_spec c oldLbl newLbl s
  unfold inactiveCount
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun hu => ?_
  rw [hsp.2.1 u hu]
  split_ifs with heq
  · simp [hnew, heq, hold]
  · rfl

private theorem memoryCost_relabelProg_le (c : PathCtx) (oldLbl newLbl : ℕ) (s : Memory.State) :
    memoryCost (relabelProg (c, oldLbl, newLbl)) s ≤ 2 * c.s := by
  have hst : ∀ (z : ℕ) t, memoryCost (relabelStep ((c, oldLbl, newLbl), z)) t ≤ 2 := fun _ _ => by
    unfold relabelStep
    refine (memoryCost_read_bind_le fun _ _ =>
      memoryCost_ite_le (k := 1)
        (memoryCost_write_bind_le fun _ _ => (memoryCost_pure _ _).le)
        ((memoryCost_pure _ _).le.trans (Nat.zero_le 1))).trans (by omega)
  unfold relabelProg
  exact (memoryCost_bind_le (memoryCost_iterate_le_of relabelStep 2 (c, oldLbl, newLbl) hst c.s 0 s)
    fun _ _ => (memoryCost_pure _ _).le).trans (by omega)

theorem relabelStep_realizesBounded :
    RealizesBounded .exact relabelStep (WordEncoding.encode (α := (PathCtx × ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => PathCtxFits w d.1.1 ∧ d.2 < d.1.1.s) (fun _ _ => 0) := by
  unfold relabelStep
  realize
  all_goals
    obtain ⟨⟨_, hfit⟩, hz⟩ := h
    apply hfit.of_le
    have := d.1.1.layout_spec
    nlinarith

theorem relabelProg_realizesBounded :
    RealizesBounded .exact relabelProg (WordEncoding.encode (α := PathCtx × ℕ × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => PathCtxFits w d.1) (fun _ _ => 0) := by
  unfold relabelProg
  realize [relabelStep_realizesBounded]
  refine iterationSafe_of_stepInv _ _ w d
    (fun rem (z : ℕ) _ => z + rem = d.1.s ∧ PathCtxFits w d.1) ?_ ⟨Nat.zero_add _, h⟩
  intro rem z t ⟨hsum, hfit⟩
  refine ⟨⟨hfit, by dsimp only; omega⟩, ?_⟩
  rw [(relabelStep_eval d.1 d.2.1 d.2.2 z t).1]
  exact ⟨by omega, hfit⟩

theorem mergeNbrStep_eval (c : PathCtx) (u y nc : ℕ) (s : Memory.State) :
    let a := s.mem (c.adjBase + u * c.s + y)
    let cu := s.mem (c.curCompBase + u)
    let cy := s.mem (c.curCompBase + y)
    if a = 1 ∧ cu ≠ 0 ∧ cy ≠ 0 ∧ cy ≠ cu ∧ 1 ≤ nc then
      (Memory.spec 0).clientResult s (mergeNbrStep ((c, u), (y, nc))) = (y + 1, nc - 1) ∧
      (Memory.spec 0).clientState s (mergeNbrStep ((c, u), (y, nc))) =
        (Memory.spec 0).clientState s (relabelProg (c, cy, cu))
    else
      (Memory.spec 0).clientResult s (mergeNbrStep ((c, u), (y, nc))) = (y + 1, nc) ∧
      (Memory.spec 0).clientState s (mergeNbrStep ((c, u), (y, nc))) = s := by
  unfold mergeNbrStep
  dsimp only
  rw [clientResult_bind_read, clientState_bind_read]
  by_cases ha : s.mem (c.adjBase + u * c.s + y) = 1
  · simp only [ha, true_and, ↓reduceIte]
    rw [clientResult_bind_read, clientResult_bind_read,
      clientState_bind_read, clientState_bind_read]
    split_ifs with hm
    · rw [clientResult_bind, clientResult_pure, clientState_bind, clientState_pure]
      exact ⟨rfl, rfl⟩
    · rw [clientResult_pure, clientState_pure]
      exact ⟨rfl, rfl⟩
  · simp only [ha, false_and, ↓reduceIte]
    rw [clientResult_pure, clientState_pure]
    exact ⟨rfl, rfl⟩

theorem mergeNbrStep_realizesBounded :
    RealizesBounded .exact mergeNbrStep (WordEncoding.encode (α := (PathCtx × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => PathCtxFits w d.1.1 ∧ d.1.2 < d.1.1.s ∧ d.2.1 < d.1.1.s) (fun _ _ => 0) := by
  unfold mergeNbrStep
  realize [relabelProg_realizesBounded]
  all_goals
    obtain ⟨⟨hdisj, hfit⟩, hu, hy⟩ := h
    first
    | exact ⟨hdisj, hfit⟩
    | omega
    | (apply hfit.of_le; have := d.1.1.layout_spec; nlinarith)

theorem mergeNbrStep_preserves {c : PathCtx} {u y nc : ℕ} {s : Memory.State}
    (hinv : nc + inactiveCount c s.mem ≤ c.s) :
    let res := (Memory.spec 0).clientResult s (mergeNbrStep ((c, u), (y, nc)))
    let s' := (Memory.spec 0).clientState s (mergeNbrStep ((c, u), (y, nc)))
    res.1 = y + 1 ∧ res.2 ≤ nc ∧ s'.frontier = s.frontier ∧
      inactiveCount c s'.mem = inactiveCount c s.mem ∧
      res.2 + inactiveCount c s'.mem ≤ c.s ∧
      (∀ a, (a < c.curCompBase ∨ c.curCompBase + c.s ≤ a) → s'.mem a = s.mem a) := by
  have hev := mergeNbrStep_eval c u y nc s
  dsimp only at hev ⊢
  split_ifs at hev with hm
  · obtain ⟨hres, hst⟩ := hev
    have hsp := relabelProg_spec c (s.mem (c.curCompBase + y)) (s.mem (c.curCompBase + u)) s
    have hic := relabelProg_inactiveCount (c := c) hm.2.2.1 hm.2.1 s
    rw [hres, hst]
    exact ⟨rfl, by omega, hsp.1, hic, by omega, hsp.2.2⟩
  · obtain ⟨hres, hst⟩ := hev
    rw [hres, hst]
    exact ⟨rfl, le_rfl, rfl, rfl, hinv, fun _ _ => rfl⟩

private theorem mergeNbr_cost_potential (c : PathCtx) (u nc : ℕ) (s : Memory.State) :
    let res := (Memory.spec 0).clientResult s (iterate mergeNbrStep (c, u) c.s (0, nc))
    memoryCost (iterate mergeNbrStep (c, u) c.s (0, nc)) s + 2 * c.s * res.2 ≤
      3 * c.s + 2 * c.s * nc := by
  suffices h : ∀ (rem y cur : ℕ) (t : Memory.State),
      memoryCost (iterate mergeNbrStep (c, u) rem (y, cur)) t +
        2 * c.s * ((Memory.spec 0).clientResult t (iterate mergeNbrStep (c, u) rem (y, cur))).2 ≤
        3 * rem + 2 * c.s * cur by
    exact h c.s 0 nc s
  intro rem
  induction rem with
  | zero => intro y cur t; simp [iterate, memoryCost_pure, clientResult_pure]
  | succ r ih =>
    intro y cur t
    rw [show iterate mergeNbrStep (c, u) (r + 1) (y, cur) =
        mergeNbrStep ((c, u), (y, cur)) >>= iterate mergeNbrStep (c, u) r from rfl]
    rw [memoryCost_bind', clientResult_bind]
    have hstep_cost : memoryCost (mergeNbrStep ((c, u), (y, cur))) t +
        2 * c.s * ((Memory.spec 0).clientResult t (mergeNbrStep ((c, u), (y, cur)))).2 ≤
        3 + 2 * c.s * cur := by
      have hev := mergeNbrStep_eval c u y cur t
      dsimp only at hev
      have hmc : memoryCost (mergeNbrStep ((c, u), (y, cur))) t ≤
          if t.mem (c.adjBase + u * c.s + y) = 1 ∧ t.mem (c.curCompBase + u) ≠ 0 ∧
              t.mem (c.curCompBase + y) ≠ 0 ∧
              t.mem (c.curCompBase + y) ≠ t.mem (c.curCompBase + u) ∧ 1 ≤ cur
          then 3 + 2 * c.s else 3 := by
        unfold mergeNbrStep
        dsimp only
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
        by_cases ha : t.mem (c.adjBase + u * c.s + y) = 1
        · simp only [ha, ↓reduceIte, true_and]
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
          split_ifs with hm
          · rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
            have hrc := memoryCost_relabelProg_le c (t.mem (c.curCompBase + y))
              (t.mem (c.curCompBase + u)) t
            omega
          · rw [memoryCost_pure]
        · simp only [ha, ↓reduceIte, false_and, memoryCost_pure]
          omega
      split_ifs at hev hmc with hm
      · rw [hev.1]; dsimp only
        have h1 : 2 * c.s * (cur - 1) + 2 * c.s = 2 * c.s * cur := by
          have : cur = (cur - 1) + 1 := by omega
          conv_rhs => rw [this, Nat.mul_add, Nat.mul_one]
        omega
      · rw [hev.1]; dsimp only; omega
    set r1 := (Memory.spec 0).clientResult t (mergeNbrStep ((c, u), (y, cur)))
    set t1 := (Memory.spec 0).clientState t (mergeNbrStep ((c, u), (y, cur)))
    have hrec := ih r1.1 r1.2 t1
    have hprod : (r1.1, r1.2) = r1 := Prod.mk.eta
    rw [hprod] at hrec
    omega

theorem activateUStep_realizesBounded :
    RealizesBounded .exact activateUStep (WordEncoding.encode (α := (PathCtx × ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => PathCtxFits w d.1.1 ∧ d.1.2.1 < d.1.1.s ∧ d.1.2.2 < d.1.1.s ∧
        d.2.1 < d.1.1.s ∧ d.2.2 + inactiveCount d.1.1 s.mem ≤ d.1.1.s)
      (fun _ _ => 0) := by
  unfold activateUStep
  realize [mergeNbrStep_realizesBounded]
  all_goals
    obtain ⟨⟨hdisj, hfit⟩, hv, hp, hu, hinv⟩ := h
    first
    | (apply hfit.of_le; have := d.1.1.layout_spec; nlinarith)
    | (refine iterationSafe_of_stepInv _ _ w _
        (fun rem (q : ℕ × ℕ) _ => q.1 + rem = d.1.1.s ∧ PathCtxFits w d.1.1 ∧ d.2.1 < d.1.1.s)
        ?_ ⟨by dsimp only; omega, ⟨hdisj, hfit⟩, hu⟩
       intro rem q t ⟨hsum, hfit', hu'⟩
       refine ⟨⟨hfit', hu', by dsimp only; omega⟩, ?_⟩
       have hpr := mergeNbrStep_eval d.1.1 d.2.1 q.1 q.2 t
       dsimp only at hpr
       split_ifs at hpr <;> (rw [hpr.1]; exact ⟨by omega, hfit', hu'⟩))

theorem activateUStep_preserves {c : PathCtx} {v p u nc : ℕ} (hu : u < c.s)
    {s : Memory.State} (hinv : nc + inactiveCount c s.mem ≤ c.s) :
    let res := (Memory.spec 0).clientResult s (activateUStep ((c, v, p), (u, nc)))
    let s' := (Memory.spec 0).clientState s (activateUStep ((c, v, p), (u, nc)))
    res.1 = u + 1 ∧ s'.frontier = s.frontier ∧
      res.2 + inactiveCount c s'.mem ≤ c.s ∧
      (∀ a, (a < c.curCompBase ∨ c.curCompBase + c.s ≤ a) → s'.mem a = s.mem a) ∧
      memoryCost (activateUStep ((c, v, p), (u, nc))) s +
          (6 * c.s + 3) * inactiveCount c s'.mem + 2 * c.s * res.2 ≤
        2 + (6 * c.s + 3) * inactiveCount c s.mem + 2 * c.s * nc := by
  unfold activateUStep
  dsimp only
  rw [clientResult_bind_read, clientResult_bind_read, clientState_bind_read, clientState_bind_read,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
  split_ifs with hact
  · rw [clientResult_bind_write, clientState_bind_write, memoryCost_bind', memoryCost_write,
      clientState_write]
    set s1 : Memory.State := ⟨Function.update s.mem (c.curCompBase + u) (u + 1), s.frontier⟩
    have hic1 : inactiveCount c s1.mem + 1 = inactiveCount c s.mem :=
      inactiveCount_activate hu hact.2 (Nat.succ_ne_zero u)
    have hinv1 : (nc + 1) + inactiveCount c s1.mem ≤ c.s := by omega
    have hloop := iterate_invariant_of mergeNbrStep (c, u)
      (fun _ (q : ℕ × ℕ) t => t.frontier = s1.frontier ∧
        inactiveCount c t.mem = inactiveCount c s1.mem ∧
        q.2 + inactiveCount c t.mem ≤ c.s ∧
        (∀ a, (a < c.curCompBase ∨ c.curCompBase + c.s ≤ a) → t.mem a = s1.mem a))
      (fun _ q t ⟨hfr, hic, hq, hframe⟩ => by
        have hp := mergeNbrStep_preserves (u := u) (y := q.1) hq
        exact ⟨hp.2.2.1.trans hfr, hp.2.2.2.1.trans hic, hp.2.2.2.2.1,
          fun a ha => (hp.2.2.2.2.2 a ha).trans (hframe a ha)⟩)
      (n := c.s) (a := (0, nc + 1)) (s := s1) ⟨rfl, rfl, hinv1, fun _ _ => rfl⟩
    have hcost := mergeNbr_cost_potential c u (nc + 1) s1
    rw [clientResult_bind, clientResult_pure, clientState_bind, clientState_pure,
      memoryCost_bind', memoryCost_pure, Nat.add_zero]
    refine ⟨rfl, hloop.1, hloop.2.2.1, fun a ha => ?_, ?_⟩
    · rw [hloop.2.2.2 a ha]
      exact Function.update_of_ne (by omega) _ _
    · dsimp only at hcost ⊢
      rw [hloop.2.1]
      have h1 : (6 * c.s + 3) * inactiveCount c s1.mem + (6 * c.s + 3) =
          (6 * c.s + 3) * inactiveCount c s.mem := by
        rw [← hic1, Nat.mul_add, Nat.mul_one]
      have h2 : 2 * c.s * (nc + 1) = 2 * c.s * nc + 2 * c.s := by
        rw [Nat.mul_add, Nat.mul_one]
      omega
  · rw [clientResult_pure, clientState_pure, memoryCost_pure]
    dsimp only
    exact ⟨rfl, rfl, hinv, fun _ _ => rfl, by omega⟩

theorem snapshotUStep_eval (c : PathCtx) (v p u lbl1 sz0 sz1 : ℕ) (s : Memory.State) :
    let cu := s.mem (c.curCompBase + u)
    let addr := c.compLblBase + (v * c.s + p) * c.s + u
    let res := (Memory.spec 0).clientResult s (snapshotUStep ((c, v, p), (u, lbl1, sz0, sz1)))
    let s' := (Memory.spec 0).clientState s (snapshotUStep ((c, v, p), (u, lbl1, sz0, sz1)))
    if cu = 0 then
      res = (u + 1, lbl1, sz0, sz1) ∧ s' = ⟨Function.update s.mem addr 0, s.frontier⟩
    else if lbl1 = 0 then
      res = (u + 1, cu, sz0 + 1, sz1) ∧ s' = ⟨Function.update s.mem addr 1, s.frontier⟩
    else if cu = lbl1 then
      res = (u + 1, lbl1, sz0 + 1, sz1) ∧ s' = ⟨Function.update s.mem addr 1, s.frontier⟩
    else
      res = (u + 1, lbl1, sz0, sz1 + 1) ∧ s' = ⟨Function.update s.mem addr 2, s.frontier⟩ := by
  unfold snapshotUStep
  dsimp only
  rw [clientResult_bind_read, clientState_bind_read]
  split_ifs <;>
    (rw [clientResult_bind_write, clientResult_pure, clientState_bind_write, clientState_pure];
     exact ⟨rfl, rfl⟩)

theorem snapshotUStep_realizesBounded :
    RealizesBounded .exact snapshotUStep
      (WordEncoding.encode (α := (PathCtx × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ × ℕ))
      (fun w d _ => PathCtxFits w d.1.1 ∧ d.1.2.1 < d.1.1.s ∧ d.1.2.2 < d.1.1.s ∧
        d.2.1 < d.1.1.s ∧ d.2.2.2.1 ≤ d.2.1 ∧ d.2.2.2.2 ≤ d.2.1)
      (fun _ _ => 0) := by
  unfold snapshotUStep
  realize
  all_goals
    obtain ⟨⟨_, hfit⟩, hv, hp, hu, hs0, hs1⟩ := h
    apply hfit.of_le
    have h1 : d.1.2.1 * d.1.1.s + d.1.2.2 < d.1.1.s * d.1.1.s := List.mul_add_lt_sq hv hp
    have h2 : (d.1.2.1 * d.1.1.s + d.1.2.2) * d.1.1.s + d.2.1 < d.1.1.s * d.1.1.s * d.1.1.s := by
      have := Nat.mul_le_mul_right d.1.1.s h1
      rw [Nat.succ_mul] at this; omega
    have := d.1.1.layout_spec
    omega

theorem sweepPStep_realizesBounded :
    RealizesBounded .exact sweepPStep (WordEncoding.encode (α := (PathCtx × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => PathCtxFits w d.1.1 ∧ d.1.2 < d.1.1.s ∧ 1 ≤ d.2.1 ∧ d.2.1 < d.1.1.s ∧
        d.2.2 + inactiveCount d.1.1 s.mem ≤ d.1.1.s)
      (fun _ _ => 0) := by
  unfold sweepPStep
  realize [activateUStep_realizesBounded, snapshotUStep_realizesBounded]
  all_goals
    obtain ⟨⟨hdisj, hfit⟩, hv, hp1, hp2, hinv⟩ := h
    first
    | exact hp1
    | (apply hfit.of_le; have := PathCtx.kappa_lt_fr (c := d.1.1) le_rfl hv hp2; omega)
    | (apply hfit.of_le
       have := PathCtx.compSz_lt_fr (c := d.1.1) le_rfl hv hp2 (b := 1) (by omega); omega)
    | (refine iterationSafe_of_stepInv _ _ w _
        (fun rem (q : ℕ × ℕ) t => q.1 + rem = d.1.1.s ∧ PathCtxFits w d.1.1 ∧
          d.1.2 < d.1.1.s ∧ d.2.1 < d.1.1.s ∧ q.2 + inactiveCount d.1.1 t.mem ≤ d.1.1.s)
        ?_ ⟨by dsimp only; omega, ⟨hdisj, hfit⟩, hv, hp2, hinv⟩
       intro rem q t ⟨hsum, hfit', hv', hp', hq⟩
       have hu : q.1 < d.1.1.s := by omega
       have hpr := activateUStep_preserves (v := d.1.2) (p := d.2.1) hu hq
       refine ⟨⟨hfit', hv', hp', hu, hq⟩, ?_⟩
       exact ⟨by rw [hpr.1]; omega, hfit', hv', hp', hpr.2.2.1⟩)
    | (refine iterationSafe_of_stepInv _ _ w _
        (fun rem (q : ℕ × ℕ × ℕ × ℕ) _ => q.1 + rem = d.1.1.s ∧ PathCtxFits w d.1.1 ∧
          d.1.2 < d.1.1.s ∧ d.2.1 < d.1.1.s ∧ q.2.2.1 ≤ q.1 ∧ q.2.2.2 ≤ q.1)
        ?_ ⟨by dsimp only; omega, ⟨hdisj, hfit⟩, hv, hp2, le_rfl, le_rfl⟩
       intro rem q t ⟨hsum, hfit', hv', hp', hs0, hs1⟩
       have hu : q.1 < d.1.1.s := by omega
       have hev := snapshotUStep_eval d.1.1 d.1.2 d.2.1 q.1 q.2.1 q.2.2.1 q.2.2.2 t
       dsimp only at hev
       refine ⟨⟨hfit', hv', hp', hu, hs0, hs1⟩, ?_⟩
       split_ifs at hev <;>
         (rw [hev.1]; dsimp only; exact ⟨by omega, hfit', hv', hp', by omega, by omega⟩))

theorem sweepPStep_preserves {c : PathCtx} {v p nc : ℕ} (hv : v < c.s) (hp1 : 1 ≤ p)
    (hp2 : p < c.s) {s : Memory.State} (hinv : nc + inactiveCount c s.mem ≤ c.s) :
    let res := (Memory.spec 0).clientResult s (sweepPStep ((c, v), (p, nc)))
    let s' := (Memory.spec 0).clientState s (sweepPStep ((c, v), (p, nc)))
    res.1 = p - 1 ∧ s'.frontier = s.frontier ∧
      res.2 + inactiveCount c s'.mem ≤ c.s ∧
      (∀ a, (a < c.curCompBase ∨ c.reqBase ≤ a) → s'.mem a = s.mem a) ∧
      memoryCost (sweepPStep ((c, v), (p, nc))) s +
          (6 * c.s + 3) * inactiveCount c s'.mem + 2 * c.s * res.2 ≤
        (4 * c.s + 3) + (6 * c.s + 3) * inactiveCount c s.mem + 2 * c.s * nc := by
  have hact_inv : ∀ (rem u cur : ℕ) (t : Memory.State), u + rem = c.s →
      cur + inactiveCount c t.mem ≤ c.s →
      let res := (Memory.spec 0).clientResult t (iterate activateUStep (c, v, p) rem (u, cur))
      let t' := (Memory.spec 0).clientState t (iterate activateUStep (c, v, p) rem (u, cur))
      t'.frontier = t.frontier ∧ res.2 + inactiveCount c t'.mem ≤ c.s ∧
        (∀ a, (a < c.curCompBase ∨ c.curCompBase + c.s ≤ a) → t'.mem a = t.mem a) ∧
        memoryCost (iterate activateUStep (c, v, p) rem (u, cur)) t +
            (6 * c.s + 3) * inactiveCount c t'.mem + 2 * c.s * res.2 ≤
          2 * rem + (6 * c.s + 3) * inactiveCount c t.mem + 2 * c.s * cur := by
    intro rem
    induction rem with
    | zero =>
      intro u cur t _ hq
      dsimp only [iterate]
      rw [clientResult_pure, clientState_pure, memoryCost_pure]
      dsimp only
      exact ⟨rfl, hq, fun _ _ => rfl, by omega⟩
    | succ r ih =>
      intro u cur t hsum hq
      have hu : u < c.s := by omega
      have hst := activateUStep_preserves (v := v) (p := p) hu hq
      set r1 := (Memory.spec 0).clientResult t (activateUStep ((c, v, p), (u, cur)))
      set t1 := (Memory.spec 0).clientState t (activateUStep ((c, v, p), (u, cur)))
      have hrec := ih r1.1 r1.2 t1 (by rw [hst.1]; omega) hst.2.2.1
      have hprod : (r1.1, r1.2) = r1 := Prod.mk.eta
      change _ ∧ _ ∧ _ ∧ _
      rw [show iterate activateUStep (c, v, p) (r + 1) (u, cur) =
          activateUStep ((c, v, p), (u, cur)) >>= iterate activateUStep (c, v, p) r from rfl]
      rw [clientResult_bind, clientState_bind, memoryCost_bind']
      rw [hprod] at hrec
      dsimp only [r1, t1] at hrec hst
      exact ⟨hrec.1.trans hst.2.1, hrec.2.1,
        fun a ha => (hrec.2.2.1 a ha).trans (hst.2.2.2.1 a ha), by omega⟩
  have hsnap_frame : ∀ (t : Memory.State),
      let t' := (Memory.spec 0).clientState t (iterate snapshotUStep (c, v, p) c.s (0, 0, 0, 0))
      t'.frontier = t.frontier ∧
        (∀ a, (a < c.compLblBase ∨ c.compSzBase ≤ a) → t'.mem a = t.mem a) ∧
        memoryCost (iterate snapshotUStep (c, v, p) c.s (0, 0, 0, 0)) t ≤ 2 * c.s := by
    intro t
    have hinvS := iterate_invariant_of snapshotUStep (c, v, p)
      (fun rem (q : ℕ × ℕ × ℕ × ℕ) u => q.1 + rem = c.s ∧ u.frontier = t.frontier ∧
        (∀ a, (a < c.compLblBase ∨ c.compSzBase ≤ a) → u.mem a = t.mem a))
      (fun rem q u ⟨hsum, hfr, hframe⟩ => by
        have hu : q.1 < c.s := by omega
        have hev := snapshotUStep_eval c v p q.1 q.2.1 q.2.2.1 q.2.2.2 u
        have haddr1 : c.compLblBase ≤ c.compLblBase + (v * c.s + p) * c.s + q.1 := by omega
        have haddr2 : c.compLblBase + (v * c.s + p) * c.s + q.1 < c.compSzBase := by
          have h1 : v * c.s + p < c.s * c.s := List.mul_add_lt_sq hv hp2
          have h2 : (v * c.s + p + 1) * c.s ≤ c.s * c.s * c.s := Nat.mul_le_mul_right c.s h1
          rw [Nat.add_mul, Nat.one_mul] at h2
          have := c.layout_spec; omega
        dsimp only at hev
        split_ifs at hev <;>
          (rw [hev.1, hev.2];
           exact ⟨by omega, hfr, fun a ha => by
             dsimp only; rw [Function.update_of_ne (by omega)]; exact hframe a ha⟩))
      (n := c.s) (a := (0, 0, 0, 0)) (s := t) ⟨Nat.zero_add _, rfl, fun _ _ => rfl⟩
    have hcs : memoryCost (iterate snapshotUStep (c, v, p) c.s (0, 0, 0, 0)) t ≤ 2 * c.s := by
      have h1 : ∀ (q : ℕ × ℕ × ℕ × ℕ) u, memoryCost (snapshotUStep ((c, v, p), q)) u ≤ 2 :=
        fun _ _ => by
          unfold snapshotUStep
          refine (memoryCost_read_bind_le (k := 1) fun _ _ => ?_).trans (by omega)
          exact memoryCost_ite_le (k := 1)
            (memoryCost_write_bind_le fun _ _ => (memoryCost_pure _ _).le)
            (memoryCost_ite_le (k := 1)
              (memoryCost_write_bind_le fun _ _ => (memoryCost_pure _ _).le)
              (memoryCost_ite_le (k := 1)
                (memoryCost_write_bind_le fun _ _ => (memoryCost_pure _ _).le)
                (memoryCost_write_bind_le fun _ _ => (memoryCost_pure _ _).le)))
      exact (memoryCost_iterate_le_of snapshotUStep 2 (c, v, p) h1 c.s (0, 0, 0, 0) t).trans
        (by omega)
    exact ⟨hinvS.2.1, hinvS.2.2, hcs⟩
  have ha_all := hact_inv c.s 0 nc s (Nat.zero_add _) hinv
  unfold sweepPStep
  dsimp only
  rw [clientResult_bind, clientState_bind, memoryCost_bind']
  set rA := (Memory.spec 0).clientResult s (iterate activateUStep (c, v, p) c.s (0, nc))
  set sA := (Memory.spec 0).clientState s (iterate activateUStep (c, v, p) c.s (0, nc))
  rw [clientResult_bind_write, clientState_bind_write, memoryCost_bind', memoryCost_write,
    clientState_write]
  set sK : Memory.State := ⟨Function.update sA.mem (c.kappaBase + v * c.s + p) rA.2, sA.frontier⟩
  have hkap_ge : c.curCompBase + c.s ≤ c.kappaBase + v * c.s + p := by
    have := c.layout_spec; omega
  have hkap_lt : c.kappaBase + v * c.s + p < c.reqBase := by
    have h1 : v * c.s + p < c.s * c.s := List.mul_add_lt_sq hv hp2
    have := c.layout_spec; omega
  have hicK : inactiveCount c sK.mem = inactiveCount c sA.mem :=
    inactiveCount_eq_of_eq_on fun u hu => Function.update_of_ne (by omega) _ _
  split_ifs with hle2
  · rw [clientResult_bind, clientState_bind, memoryCost_bind']
    have hsF := hsnap_frame sK
    set rS := (Memory.spec 0).clientResult sK (iterate snapshotUStep (c, v, p) c.s (0, 0, 0, 0))
    set sS := (Memory.spec 0).clientState sK (iterate snapshotUStep (c, v, p) c.s (0, 0, 0, 0))
    rw [clientResult_bind_write, clientResult_bind_write, clientResult_pure,
      clientState_bind_write, clientState_bind_write, clientState_pure,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_pure]
    have hsz0_ge : c.curCompBase + c.s ≤ c.compSzBase + (v * c.s + p) * 2 := by
      have := c.layout_spec; omega
    have hsz1_lt : c.compSzBase + (v * c.s + p) * 2 + 1 < c.reqBase := by
      have h1 : v * c.s + p < c.s * c.s := List.mul_add_lt_sq hv hp2
      have := c.layout_spec; omega
    have hic_end : inactiveCount c
        (Function.update (Function.update sS.mem (c.compSzBase + (v * c.s + p) * 2) rS.2.2.1)
          (c.compSzBase + (v * c.s + p) * 2 + 1) rS.2.2.2) = inactiveCount c sA.mem := by
      rw [← hicK]
      refine inactiveCount_eq_of_eq_on fun u hu => ?_
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hsF.2.1 _ (Or.inl (by have := c.layout_spec; omega))
    refine ⟨rfl, hsF.1.trans ha_all.1, by rw [hic_end]; exact ha_all.2.1, fun a ha => ?_, ?_⟩
    · dsimp only
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      have haS : a < c.compLblBase ∨ c.compSzBase ≤ a := by
        rcases ha with h1 | h2
        · exact Or.inl (by have := c.layout_spec; omega)
        · exact Or.inr (by have := c.layout_spec; omega)
      rw [hsF.2.1 a haS]
      change Function.update sA.mem (c.kappaBase + v * c.s + p) rA.2 a = s.mem a
      rw [Function.update_of_ne (by omega)]
      have haA : a < c.curCompBase ∨ c.curCompBase + c.s ≤ a := by
        rcases ha with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (by have := c.layout_spec; omega)
      exact ha_all.2.2.1 a haA
    · rw [hic_end]; dsimp only at ha_all hsF ⊢; omega
  · rw [clientResult_pure, clientState_pure, memoryCost_pure]
    refine ⟨rfl, ha_all.1, by rw [hicK]; exact ha_all.2.1, fun a ha => ?_, ?_⟩
    · dsimp only [sK]
      rw [Function.update_of_ne (by omega)]
      have haA : a < c.curCompBase ∨ c.curCompBase + c.s ≤ a := by
        rcases ha with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (by have := c.layout_spec; omega)
      exact ha_all.2.2.1 a haA
    · rw [hicK]; dsimp only at ha_all ⊢; omega

theorem sweepCenterStep_realizesBounded :
    RealizesBounded .exact sweepCenterStep (WordEncoding.encode (α := PathCtx × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => PathCtxFits w d.1 ∧ d.2 < d.1.s)
      (fun d _ => d.1.s) := by
  unfold sweepCenterStep
  realize [fillRangeProg_realizesBounded, sweepPStep_realizesBounded]
  all_goals
    obtain ⟨⟨hdisj, hfit⟩, hv⟩ := h
    first
    | omega
    | (simp only [iterationWork_zero]; omega)
    | (apply hfit.of_le; have := d.1.layout_spec; nlinarith)
    | (have hfill := fillRangeProg_spec d.1.curCompBase 0 d.1.s s
       have hic0 : inactiveCount d.1
           ((Memory.spec 0).clientState s (fillRangeProg ((d.1.curCompBase, 0), d.1.s))).mem =
           d.1.s := inactiveCount_zero_fill hfill.2.1
       refine iterationSafe_of_stepInv _ _ w _
         (fun rem (q : ℕ × ℕ) t => q.1 = rem ∧ PathCtxFits w d.1 ∧ d.2 < d.1.s ∧
           rem < d.1.s ∧ q.2 + inactiveCount d.1 t.mem ≤ d.1.s)
         ?_ ⟨rfl, ⟨hdisj, hfit⟩, hv, by omega, by dsimp only; omega⟩
       intro rem q t ⟨hq1, hfit', hv', hrem, hq2⟩
       have hpr := sweepPStep_preserves (p := q.1) hv' (by omega) (by omega) hq2
       dsimp only
       refine ⟨⟨hfit', hv', by omega, by omega, hq2⟩, ?_⟩
       exact ⟨by rw [hpr.1]; omega, hfit', hv', by omega, hpr.2.2.1⟩)

/-- `componentsProg` compiles to `Basis.exact` with frontier-bounded accesses and `O(s^2)` local
work. -/
theorem componentsProg_realizesBounded :
    RealizesBounded .exact componentsProg (WordEncoding.encode (α := PathCtx))
      (WordEncoding.encode (α := Unit))
      (fun w c _ => PathCtxFits w c)
      (fun c _ => c.s * (c.s + 1)) := by
  unfold componentsProg
  realize [sweepCenterStep_realizesBounded]
  · refine iterationSafe_of_stepInv _ _ w d
      (fun rem (v : ℕ) _ => v + rem = d.s ∧ PathCtxFits w d) ?_ ⟨Nat.zero_add _, h⟩
    intro rem v t ⟨hsum, hfit⟩
    refine ⟨⟨hfit, by dsimp only; omega⟩, ?_⟩
    have hres : (Memory.spec 0).clientResult t (sweepCenterStep (d, v)) = v + 1 := by
      unfold sweepCenterStep; rw [clientResult_bind, clientResult_bind, clientResult_pure]
    rw [hres]
    exact ⟨by omega, hfit⟩
  · exact iterationWork_le_of _ _ d.s _ (fun _ _ => le_rfl) _ _ _

/-- **O(s^3) memory cost of Phase 2 (`componentsProg`)** — proved unconditionally for every
`PathCtx` and every `Memory.State` via potential amortization. -/
theorem memoryCost_componentsProg_le (c : PathCtx) (s : Memory.State) :
    memoryCost (componentsProg c) s ≤ 10 * (c.s * c.s * c.s) + 7 * (c.s * c.s) := by
  have hcenter : ∀ (v : ℕ) (hv : v < c.s) (t : Memory.State),
      memoryCost (sweepCenterStep (c, v)) t ≤ 10 * (c.s * c.s) + 7 * c.s := by
    intro v hv t
    unfold sweepCenterStep
    dsimp only
    rw [memoryCost_bind', memoryCost_bind', memoryCost_pure, Nat.add_zero]
    have hfill_cost := memoryCost_fillRangeProg_le c.curCompBase 0 c.s t
    set t0 := (Memory.spec 0).clientState t (fillRangeProg ((c.curCompBase, 0), c.s))
    have hfill_sp := fillRangeProg_spec c.curCompBase 0 c.s t
    have hic0 : inactiveCount c t0.mem = c.s := inactiveCount_zero_fill hfill_sp.2.1
    have hpot := memoryCost_iterate_le_potential sweepPStep (c, v)
      (fun rem (q : ℕ × ℕ) u => q.1 = rem ∧ rem < c.s ∧ q.2 + inactiveCount c u.mem ≤ c.s)
      (fun q u => (6 * c.s + 3) * inactiveCount c u.mem + 2 * c.s * q.2)
      (4 * c.s + 3)
      (fun j q u ⟨hq1, hrem, hq2⟩ => by
        rcases q with ⟨p, nc⟩
        dsimp only at hq1 hq2
        have hpr := sweepPStep_preserves (p := p) hv (by omega) (by omega) hq2
        refine ⟨⟨by rw [hpr.1]; omega, by omega, hpr.2.2.1⟩, ?_⟩
        have h5 := hpr.2.2.2.2
        dsimp only
        omega)
      (c.s - 1) (c.s - 1, 0) t0 ⟨rfl, by omega, by dsimp only; omega⟩
    dsimp only at hpot
    rw [hic0] at hpot
    have hsub : c.s - 1 ≤ c.s := Nat.sub_le c.s 1
    nlinarith
  -- Note `iterate sweepCenterStep c c.s 0` only calls `v < c.s`.
  have hiter : ∀ (rem v : ℕ) (t : Memory.State), v + rem = c.s →
      memoryCost (iterate sweepCenterStep c rem v) t ≤ rem * (10 * (c.s * c.s) + 7 * c.s) := by
    intro rem
    induction rem with
    | zero => intro _ _ _; simp [iterate]
    | succ r ih =>
      intro v t hsum
      change memoryCost (sweepCenterStep (c, v) >>= iterate sweepCenterStep c r) t ≤ _
      rw [memoryCost_bind']
      have h1 := hcenter v (by omega) t
      have hres : (Memory.spec 0).clientResult t (sweepCenterStep (c, v)) = v + 1 := by
        unfold sweepCenterStep; rw [clientResult_bind, clientResult_bind, clientResult_pure]
      rw [hres]
      have h2 := ih (v + 1) ((Memory.spec 0).clientState t (sweepCenterStep (c, v))) (by omega)
      rw [Nat.succ_mul]
      omega
  unfold componentsProg
  rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
  have hall := hiter c.s 0 s (Nat.zero_add _)
  nlinarith

/-- Valid history for `componentsProg`. -/
theorem validHistory_componentsProg {w : ℕ} {c : PathCtx} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hfit : PathCtxFits w c)
    (hfr : c.wsBase + pathScratch c.s ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (componentsProg c)) := by
  have hfit_s : Fits w c.s := hfit.2.of_le (by have := c.layout_spec; omega)
  have hfit_2 : Fits w 2 := hfit.2.of_le (by omega)
  have hfit_1 : Fits w 1 := hfit.2.of_le (by omega)
  have hvh_relabel : ∀ (oldLbl newLbl : ℕ) (t : Memory.State),
      Memory.WellFormed w t → c.wsBase + pathScratch c.s ≤ t.frontier → Fits w newLbl →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (relabelProg (c, oldLbl, newLbl))) := by
    intro oldLbl newLbl t hwft hfrt hnew
    unfold relabelProg
    refine validHistory_bind_step
      (validHistory_iterate_nat
        (Inv := fun u => Memory.WellFormed w u ∧ c.wsBase + pathScratch c.s ≤ u.frontier)
        c.s 0 (fun z hz u hu => ⟨?_, ?_⟩) ⟨hwft, hfrt⟩)
      (validHistory_pure _ _ _)
    · unfold relabelStep; dsimp only
      refine validHistory_read_bind (c.curComp_lt_fr hu.2 (by omega)) ?_
      split_ifs
      · exact validHistory_write_bind (c.curComp_lt_fr hu.2 (by omega)) hnew
          (validHistory_pure _ _ _)
      · exact validHistory_pure _ _ _
    · exact (relabelStep_eval c oldLbl newLbl z u).1
  have hvh_merge : ∀ (u rem y nc : ℕ) (t : Memory.State), u < c.s → y + rem = c.s →
      Memory.WellFormed w t → c.wsBase + pathScratch c.s ≤ t.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate mergeNbrStep (c, u) rem (y, nc))) := by
    intro u rem
    induction rem with
    | zero => intro _ _ _ _ _ _ _; exact validHistory_pure _ _ _
    | succ r ih =>
      intro y nc t hu hsum hwft hfrt
      have hy : y < c.s := by omega
      have hst : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (mergeNbrStep ((c, u), (y, nc)))) := by
        unfold mergeNbrStep; dsimp only
        refine validHistory_read_bind (c.adj_lt_fr hfit.1 hfrt hu hy) ?_
        split_ifs
        · refine validHistory_read_bind (c.curComp_lt_fr hfrt hu) ?_
          refine validHistory_read_bind (c.curComp_lt_fr hfrt hy) ?_
          split_ifs
          · exact validHistory_bind_step (hvh_relabel _ _ t hwft hfrt (hwft.2 _))
              (validHistory_pure _ _ _)
          · exact validHistory_pure _ _ _
        · exact validHistory_pure _ _ _
      have hev := mergeNbrStep_eval c u y nc t
      dsimp only at hev
      refine validHistory_bind_step hst ?_
      rw [clientResult_width, clientState_width]
      split_ifs at hev with hm
      · rw [hev.1, hev.2]
        have hsp := relabelProg_spec c (t.mem (c.curCompBase + y)) (t.mem (c.curCompBase + u)) t
        exact ih (y + 1) (nc - 1) _ hu (by omega)
          (by
            have hwf' := wellFormed_clientState hwft hst
            rwa [hev.2] at hwf')
          (by rw [hsp.1]; exact hfrt)
      · rw [hev.1, hev.2]
        exact ih (y + 1) nc t hu (by omega) hwft hfrt
  have hvh_act : ∀ (v p rem u nc : ℕ) (t : Memory.State), v < c.s → p < c.s → u + rem = c.s →
      Memory.WellFormed w t → c.wsBase + pathScratch c.s ≤ t.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate activateUStep (c, v, p) rem (u, nc))) := by
    intro v p rem
    induction rem with
    | zero => intro _ _ _ _ _ _ _ _; exact validHistory_pure _ _ _
    | succ r ih =>
      intro u nc t hv hp hsum hwft hfrt
      have hu : u < c.s := by omega
      have hst : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (activateUStep ((c, v, p), (u, nc)))) := by
        unfold activateUStep; dsimp only
        refine validHistory_read_bind (c.dist_lt_fr hfrt hv hu) ?_
        refine validHistory_read_bind (c.curComp_lt_fr hfrt hu) ?_
        split_ifs
        · refine validHistory_write_bind (c.curComp_lt_fr hfrt hu) (hfit_s.of_le (by omega)) ?_
          set t1 : Memory.State := ⟨Function.update t.mem (c.curCompBase + u) (u + 1), t.frontier⟩
          have hwft1 : Memory.WellFormed w t1 :=
            ⟨hwft.1, fun a => by
              dsimp only [t1]
              by_cases ha : a = c.curCompBase + u
              · rw [ha, Function.update_self]; exact hfit_s.of_le (by omega)
              · rw [Function.update_of_ne ha]; exact hwft.2 a⟩
          exact validHistory_bind_step
            (hvh_merge u c.s 0 (nc + 1) t1 hu (Nat.zero_add _) hwft1 hfrt)
            (validHistory_pure _ _ _)
        · exact validHistory_pure _ _ _
      have hres1 :
          ((Memory.spec 0).clientResult t (activateUStep ((c, v, p), (u, nc)))).1 = u + 1 := by
        unfold activateUStep; dsimp only
        rw [clientResult_bind_read, clientResult_bind_read]
        split_ifs
        · rw [clientResult_bind_write, clientResult_bind, clientResult_pure]
        · rw [clientResult_pure]
      have hfr1 : ((Memory.spec 0).clientState t (activateUStep ((c, v, p), (u, nc)))).frontier =
          t.frontier := by
        unfold activateUStep; dsimp only
        rw [clientState_bind_read, clientState_bind_read]
        split_ifs
        · rw [clientState_bind_write, clientState_bind, clientState_pure]
          have hloop := iterate_invariant_of mergeNbrStep (c, u)
            (fun _ (_ : ℕ × ℕ) x => x.frontier = t.frontier)
            (fun _ q x hx => by
              have hev := mergeNbrStep_eval c u q.1 q.2 x
              dsimp only at hev
              split_ifs at hev
              · rw [hev.2]; exact (relabelProg_spec c _ _ x).1.trans hx
              · rw [hev.2]; exact hx)
            (n := c.s) (a := (0, nc + 1))
            (s := ⟨Function.update t.mem (c.curCompBase + u) (u + 1), t.frontier⟩) rfl
          exact hloop
        · rw [clientState_pure]
      refine validHistory_bind_step hst ?_
      rw [clientResult_width, clientState_width]
      set r1 := (Memory.spec 0).clientResult t (activateUStep ((c, v, p), (u, nc)))
      have hprod : (r1.1, r1.2) = r1 := Prod.mk.eta
      rw [← hprod]
      exact ih r1.1 r1.2 _ hv hp (by rw [hres1]; omega)
        (wellFormed_clientState hwft hst) (by rw [hfr1]; exact hfrt)
  have hvh_snap : ∀ (v p rem u lbl1 sz0 sz1 : ℕ) (t : Memory.State),
      v < c.s → p < c.s → u + rem = c.s →
      Memory.WellFormed w t → c.wsBase + pathScratch c.s ≤ t.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t
          (iterate snapshotUStep (c, v, p) rem (u, lbl1, sz0, sz1))) := by
    intro v p rem
    induction rem with
    | zero => intro _ _ _ _ _ _ _ _ _ _; exact validHistory_pure _ _ _
    | succ r ih =>
      intro u lbl1 sz0 sz1 t hv hp hsum hwft hfrt
      have hu : u < c.s := by omega
      have hst : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (snapshotUStep ((c, v, p), (u, lbl1, sz0, sz1)))) := by
        unfold snapshotUStep; dsimp only
        refine validHistory_read_bind (c.curComp_lt_fr hfrt hu) ?_
        split_ifs
        · exact validHistory_write_bind (c.compLbl_lt_fr hfrt hv hp hu) (fits_zero w)
            (validHistory_pure _ _ _)
        · exact validHistory_write_bind (c.compLbl_lt_fr hfrt hv hp hu) hfit_1
            (validHistory_pure _ _ _)
        · exact validHistory_write_bind (c.compLbl_lt_fr hfrt hv hp hu) hfit_1
            (validHistory_pure _ _ _)
        · exact validHistory_write_bind (c.compLbl_lt_fr hfrt hv hp hu) hfit_2
            (validHistory_pure _ _ _)
      have hev := snapshotUStep_eval c v p u lbl1 sz0 sz1 t
      dsimp only at hev
      refine validHistory_bind_step hst ?_
      rw [clientResult_width, clientState_width]
      split_ifs at hev <;>
        (rw [hev.1];
         exact ih (u + 1) _ _ _ _ hv hp (by omega)
           (wellFormed_clientState hwft hst) (by rw [hev.2]; exact hfrt))
  have hvh_sweepP : ∀ (v rem p nc : ℕ) (t : Memory.State),
      v < c.s → p = rem → rem < c.s → nc + inactiveCount c t.mem ≤ c.s →
      Memory.WellFormed w t → c.wsBase + pathScratch c.s ≤ t.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate sweepPStep (c, v) rem (p, nc))) := by
    intro v rem
    induction rem with
    | zero => intro _ _ _ _ _ _ _ _ _; exact validHistory_pure _ _ _
    | succ r ih =>
      intro p nc t hv hp hrem hq hwft hfrt
      have hp1 : 1 ≤ p := by omega
      have hp2 : p < c.s := by omega
      have hst : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (sweepPStep ((c, v), (p, nc)))) := by
        unfold sweepPStep; dsimp only
        have hvA := hvh_act v p c.s 0 nc t hv hp2 (Nat.zero_add _) hwft hfrt
        refine validHistory_bind_step hvA ?_
        rw [clientResult_width, clientState_width]
        set rA := (Memory.spec 0).clientResult t (iterate activateUStep (c, v, p) c.s (0, nc))
        set tA := (Memory.spec 0).clientState t (iterate activateUStep (c, v, p) c.s (0, nc))
        have hact_le := iterate_invariant_of activateUStep (c, v, p)
          (fun remA (qA : ℕ × ℕ) uA => qA.1 + remA = c.s ∧ uA.frontier = t.frontier ∧
            qA.2 + inactiveCount c uA.mem ≤ c.s)
          (fun remA qA uA ⟨hsA, hfrA, hqA⟩ => by
            have hpr := activateUStep_preserves (v := v) (p := p) (by omega : qA.1 < c.s) hqA
            exact ⟨by rw [hpr.1]; omega, hpr.2.1.trans hfrA, hpr.2.2.1⟩)
          (n := c.s) (a := (0, nc)) (s := t) ⟨Nat.zero_add _, rfl, hq⟩
        have hwftA : Memory.WellFormed w tA := wellFormed_clientState hwft hvA
        have hfrA : c.wsBase + pathScratch c.s ≤ tA.frontier := by rw [hact_le.2.1]; exact hfrt
        have hfit_nc : Fits w rA.2 := hfit_s.of_le (by have := hact_le.2.2; dsimp only [rA]; omega)
        refine validHistory_write_bind (c.kappa_lt_fr hfrA hv hp2) hfit_nc ?_
        set tK : Memory.State :=
          ⟨Function.update tA.mem (c.kappaBase + v * c.s + p) rA.2, tA.frontier⟩
        have hwftK : Memory.WellFormed w tK :=
          ⟨hwftA.1, fun a => by
            dsimp only [tK]
            by_cases ha : a = c.kappaBase + v * c.s + p
            · rw [ha, Function.update_self]; exact hfit_nc
            · rw [Function.update_of_ne ha]; exact hwftA.2 a⟩
        split_ifs
        · have hvS := hvh_snap v p c.s 0 0 0 0 tK hv hp2 (Nat.zero_add _) hwftK hfrA
          refine validHistory_bind_step hvS ?_
          rw [clientResult_width, clientState_width]
          have hsz_bd := iterate_invariant_of snapshotUStep (c, v, p)
            (fun remS (qS : ℕ × ℕ × ℕ × ℕ) uS => qS.1 + remS = c.s ∧ uS.frontier = tK.frontier ∧
              qS.2.2.1 ≤ qS.1 ∧ qS.2.2.2 ≤ qS.1)
            (fun remS qS uS ⟨hsS, hfrS, h0S, h1S⟩ => by
              have hev := snapshotUStep_eval c v p qS.1 qS.2.1 qS.2.2.1 qS.2.2.2 uS
              dsimp only at hev
              split_ifs at hev <;>
                (rw [hev.1, hev.2]; dsimp only; exact ⟨by omega, hfrS, by omega, by omega⟩))
            (n := c.s) (a := (0, 0, 0, 0)) (s := tK) ⟨Nat.zero_add _, rfl, le_rfl, le_rfl⟩
          have hfrS : c.wsBase + pathScratch c.s ≤
              ((Memory.spec 0).clientState tK
                (iterate snapshotUStep (c, v, p) c.s (0, 0, 0, 0))).frontier := by
            rw [hsz_bd.2.1]; exact hfrA
          have hsz0_le : ((Memory.spec 0).clientResult tK
              (iterate snapshotUStep (c, v, p) c.s (0, 0, 0, 0))).2.2.1 ≤ c.s := by
            have := hsz_bd.1; have := hsz_bd.2.2.1; omega
          have hsz1_le : ((Memory.spec 0).clientResult tK
              (iterate snapshotUStep (c, v, p) c.s (0, 0, 0, 0))).2.2.2 ≤ c.s := by
            have := hsz_bd.1; have := hsz_bd.2.2.2; omega
          refine validHistory_write_bind (c.compSz_lt_fr hfrS hv hp2 (b := 0) (by omega))
            (hfit_s.of_le hsz0_le) ?_
          exact validHistory_write_bind (c.compSz_lt_fr hfrS hv hp2 (b := 1) (by omega))
            (hfit_s.of_le hsz1_le) (validHistory_pure _ _ _)
        · exact validHistory_pure _ _ _
      have hpr := sweepPStep_preserves hv hp1 hp2 hq
      refine validHistory_bind_step hst ?_
      rw [clientResult_width, clientState_width]
      set r1 := (Memory.spec 0).clientResult t (sweepPStep ((c, v), (p, nc)))
      have hprod : (r1.1, r1.2) = r1 := Prod.mk.eta
      rw [← hprod]
      exact ih r1.1 r1.2 _ hv (by rw [hpr.1]; omega) (by omega) hpr.2.2.1
        (wellFormed_clientState hwft hst) (by rw [hpr.2.1]; exact hfrt)
  unfold componentsProg
  refine validHistory_bind_step
    (validHistory_iterate_nat
      (Inv := fun t => Memory.WellFormed w t ∧ c.wsBase + pathScratch c.s ≤ t.frontier)
      c.s 0 (fun v hv t ht => ⟨?_, ?_⟩) ⟨hwf, hfr⟩)
    (validHistory_pure _ _ _)
  · unfold sweepCenterStep; dsimp only
    have hvfill := validHistory_fillRangeProg (base := c.curCompBase) (val := 0) (len := c.s)
      ht.1 (by have := ht.2; have := c.layout_spec; omega) (fits_zero w)
    refine validHistory_bind_step hvfill ?_
    rw [clientState_width]
    set t0 := (Memory.spec 0).clientState t (fillRangeProg ((c.curCompBase, 0), c.s))
    have hsp := fillRangeProg_spec c.curCompBase 0 c.s t
    have hic0 : inactiveCount c t0.mem = c.s := inactiveCount_zero_fill hsp.2.1
    exact validHistory_bind_step
      (hvh_sweepP v (c.s - 1) (c.s - 1) 0 t0 (by omega) rfl (by omega) (by omega)
        (wellFormed_clientState ht.1 hvfill) (by rw [hsp.1]; exact ht.2))
      (validHistory_pure _ _ _)
  · unfold sweepCenterStep; rw [clientResult_bind, clientResult_bind, clientResult_pure]

/-- Semantic single-step evaluation of `activateUStep`. -/
theorem activateUStep_eval (c : PathCtx) (v p u nc : ℕ) (s : Memory.State) :
    let dv := s.mem (c.distBase + v * c.s + u)
    let cu := s.mem (c.curCompBase + u)
    let s1 : Memory.State := ⟨Function.update s.mem (c.curCompBase + u) (u + 1), s.frontier⟩
    if dv = p + 1 ∧ cu = 0 then
      (Memory.spec 0).clientResult s (activateUStep ((c, v, p), (u, nc))) =
        (u + 1, ((Memory.spec 0).clientResult s1 (iterate mergeNbrStep (c, u) c.s (0, nc + 1))).2) ∧
      (Memory.spec 0).clientState s (activateUStep ((c, v, p), (u, nc))) =
        (Memory.spec 0).clientState s1 (iterate mergeNbrStep (c, u) c.s (0, nc + 1))
    else
      (Memory.spec 0).clientResult s (activateUStep ((c, v, p), (u, nc))) = (u + 1, nc) ∧
      (Memory.spec 0).clientState s (activateUStep ((c, v, p), (u, nc))) = s := by
  unfold activateUStep; dsimp only
  rw [clientResult_bind_read, clientResult_bind_read,
    clientState_bind_read, clientState_bind_read]
  split_ifs
  · rw [clientResult_bind_write, clientResult_bind, clientResult_pure,
      clientState_bind_write, clientState_bind, clientState_pure]
    exact ⟨rfl, rfl⟩
  · rw [clientResult_pure, clientState_pure]
    exact ⟨rfl, rfl⟩

/-- Semantic single-step evaluation of `sweepPStep`. -/
theorem sweepPStep_eval (c : PathCtx) (v p nc : ℕ) (s : Memory.State) :
    let rA := (Memory.spec 0).clientResult s (iterate activateUStep (c, v, p) c.s (0, nc))
    let mA := (Memory.spec 0).clientState s (iterate activateUStep (c, v, p) c.s (0, nc))
    let mK : Memory.State := ⟨Function.update mA.mem (c.kappaBase + v * c.s + p) rA.2, mA.frontier⟩
    let rS := (Memory.spec 0).clientResult mK (iterate snapshotUStep (c, v, p) c.s (0, 0, 0, 0))
    let mS := (Memory.spec 0).clientState mK (iterate snapshotUStep (c, v, p) c.s (0, 0, 0, 0))
    (Memory.spec 0).clientResult s (sweepPStep ((c, v), (p, nc))) = (p - 1, rA.2) ∧
    (Memory.spec 0).clientState s (sweepPStep ((c, v), (p, nc))) =
      if rA.2 ≤ 2 then
        ⟨Function.update (Function.update mS.mem (c.compSzBase + (v * c.s + p) * 2) rS.2.2.1)
          (c.compSzBase + (v * c.s + p) * 2 + 1) rS.2.2.2, mS.frontier⟩
      else mK := by
  unfold sweepPStep; dsimp only
  rw [clientResult_bind, clientResult_bind_write, clientState_bind, clientState_bind_write]
  split_ifs
  · rw [clientResult_bind, clientResult_bind_write, clientResult_bind_write, clientResult_pure,
      clientState_bind, clientState_bind_write, clientState_bind_write, clientState_pure]
    exact ⟨rfl, rfl⟩
  · rw [clientResult_pure, clientState_pure]
    exact ⟨rfl, rfl⟩

/-- Semantic single-step evaluation of `sweepCenterStep`. -/
theorem sweepCenterStep_eval (c : PathCtx) (v : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (sweepCenterStep (c, v)) = v + 1 ∧
    (Memory.spec 0).clientState s (sweepCenterStep (c, v)) =
      (Memory.spec 0).clientState
        ((Memory.spec 0).clientState s (fillRangeProg ((c.curCompBase, 0), c.s)))
        (iterate sweepPStep (c, v) (c.s - 1) (c.s - 1, 0)) := by
  unfold sweepCenterStep; dsimp only
  rw [clientResult_bind, clientResult_bind, clientResult_pure,
    clientState_bind, clientState_bind, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Semantic evaluation of `componentsProg`. -/
theorem componentsProg_eval (c : PathCtx) (s : Memory.State) :
    (Memory.spec 0).clientState s (componentsProg c) =
      (Memory.spec 0).clientState s (iterate sweepCenterStep c c.s 0) := by
  unfold componentsProg; dsimp only
  rw [clientState_bind, clientState_pure]

end ComponentsProg

end Papers.arxiv_2605_20526
