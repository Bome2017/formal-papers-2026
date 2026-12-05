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

public import Papers.arxiv_2605_20526.WordRAM.Layout
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Tactic.Linarith

/-!
# Word-RAM all-pairs shortest paths, eccentricities, and graph radius

`O(s^3)` Floyd–Warshall all-pairs shortest-path routine (`floydWarshallProg`) and `O(s^2)`
eccentricity / radius routine (`eccRadProg`) operating inside `PathCtx` with frontier-bounded
accesses (`RealizesBounded .exact`).

## Main definitions

* `floydWarshallProg`: `O(s^3)` Floyd–Warshall all-pairs shortest paths inside `PathCtx`.
* `eccRadProg`: `O(s^2)` vertex eccentricities and graph radius / center computation.

## Main results

* `floydWarshallProg_realizesBounded`, `memoryCost_floydWarshallProg_le`,
  `validHistory_floydWarshallProg`, `floydWarshallProg_spec`: exact connectivity and distance
  matrix correctness in `O(s^3)` time.
* `eccRadProg_realizesBounded`, `memoryCost_eccRadProg_le`, `validHistory_eccRadProg`,
  `eccRadProg_spec`: exact vertex eccentricities, graph radius, and center in `O(s^2)` time.
-/

public section

namespace Papers.arxiv_2605_20526

open SimpleGraph Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.WordRAM.Karger
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

section FloydWarshallAndRadius

/-- Initialize one entry `dist[i, j]` from `adj[i, j]`. -/
private def fwInitInner (d : (PathCtx × ℕ) × ℕ) : Memory.Prog ℕ := do
  let c := d.1.1
  let i := d.1.2
  let j := d.2
  let a ← Memory.read (c.adjBase + i * c.s + j)
  let v := if i = j then 0 else if a = 1 then 1 else c.s
  Memory.write (c.distBase + i * c.s + j) v
  pure (j + 1)

private def fwInitOuter (d : PathCtx × ℕ) : Memory.Prog ℕ := do
  let _ ← iterate fwInitInner d d.1.s 0
  pure (d.2 + 1)

/-- Innermost relaxation step of Floyd–Warshall: relax `(i, j)` through intermediate vertex `k`. -/
private def fwRelaxJ (d : ((PathCtx × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let c := d.1.1.1
  let k := d.1.1.2
  let i := d.1.2
  let j := d.2
  let dik ← Memory.read (c.distBase + i * c.s + k)
  let dkj ← Memory.read (c.distBase + k * c.s + j)
  let dij ← Memory.read (c.distBase + i * c.s + j)
  if dik + dkj < dij then
    Memory.write (c.distBase + i * c.s + j) (dik + dkj)
  else
    pure ()
  pure (j + 1)

private def fwRelaxI (d : (PathCtx × ℕ) × ℕ) : Memory.Prog ℕ := do
  let _ ← iterate fwRelaxJ d d.1.1.s 0
  pure (d.2 + 1)

private def fwRelaxK (d : PathCtx × ℕ) : Memory.Prog ℕ := do
  let _ ← iterate fwRelaxI d d.1.s 0
  pure (d.2 + 1)

/-- All-pairs shortest paths via Floyd–Warshall on `[c.adjBase, ...)` writing into `[c.distBase,
c.distBase + c.s * c.s)`. -/
def floydWarshallProg (c : PathCtx) : Memory.Prog Unit := do
  let _ ← iterate fwInitOuter c c.s 0
  let _ ← iterate fwRelaxK c c.s 0
  pure ()

private theorem fwInitInner_realizesBounded :
    RealizesBounded .exact fwInitInner (WordEncoding.encode (α := (PathCtx × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => PathCtxFits w d.1.1 ∧ d.1.2 < d.1.1.s ∧ d.2 < d.1.1.s) (fun _ _ => 0) := by
  unfold fwInitInner
  realize
  all_goals
    obtain ⟨⟨hdisj, hfit⟩, hi, hj⟩ := h
    have hmul : d.1.2 * d.1.1.s + d.2 < d.1.1.s * d.1.1.s := by nlinarith
    apply hfit.of_le
    have := d.1.1.layout_spec
    nlinarith

private theorem fwInitOuter_realizesBounded :
    RealizesBounded .exact fwInitOuter (WordEncoding.encode (α := PathCtx × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => PathCtxFits w d.1 ∧ d.2 < d.1.s) (fun _ _ => 0) := by
  unfold fwInitOuter
  realize [fwInitInner_realizesBounded]
  · refine iterationSafe_of_stepInv _ _ w d
      (fun rem (j : ℕ) _ => j + rem = d.1.s ∧ PathCtxFits w d.1 ∧ d.2 < d.1.s) ?_
      ⟨Nat.zero_add _, h.1, h.2⟩
    intro rem j _ ⟨hsum, hfit, hi⟩
    refine ⟨⟨hfit, hi, by dsimp only; omega⟩, ?_⟩
    dsimp only [fwInitInner]
    simp only [client_simps]
    exact ⟨by omega, hfit, hi⟩
  · obtain ⟨⟨_, hfit⟩, hi⟩ := h
    apply hfit.of_le
    have := d.1.layout_spec
    nlinarith

private theorem fwRelaxJ_realizesBounded :
    RealizesBounded .exact fwRelaxJ (WordEncoding.encode (α := ((PathCtx × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => PathCtxFits w d.1.1.1 ∧ d.1.1.2 < d.1.1.1.s ∧ d.1.2 < d.1.1.1.s ∧
        d.2 < d.1.1.1.s ∧
        s.mem (d.1.1.1.distBase + d.1.2 * d.1.1.1.s + d.1.1.2) ≤ d.1.1.1.s ∧
        s.mem (d.1.1.1.distBase + d.1.1.2 * d.1.1.1.s + d.2) ≤ d.1.1.1.s)
      (fun _ _ => 0) := by
  unfold fwRelaxJ
  realize
  all_goals
    obtain ⟨⟨hdisj, hfit⟩, hk, hi, hj, hdik, hdkj⟩ := h
    apply hfit.of_le
    have := d.1.1.1.layout_spec
    nlinarith

/-- Exact single-step state and result of `fwRelaxJ`. -/
private theorem fwRelaxJ_eval (c : PathCtx) (k i j : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (fwRelaxJ (((c, k), i), j)) = j + 1 ∧
      (Memory.spec 0).clientState s (fwRelaxJ (((c, k), i), j)) =
        if s.mem (c.distBase + i * c.s + k) + s.mem (c.distBase + k * c.s + j) <
            s.mem (c.distBase + i * c.s + j) then
          Memory.State.mk
            (Function.update s.mem (c.distBase + i * c.s + j)
              (s.mem (c.distBase + i * c.s + k) + s.mem (c.distBase + k * c.s + j)))
            s.frontier
        else s := by
  unfold fwRelaxJ
  dsimp only
  rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
    clientState_bind_read, clientState_bind_read, clientState_bind_read]
  split_ifs with hlt
  · rw [clientResult_bind_write, clientResult_pure, clientState_bind_write, clientState_pure]
    exact ⟨rfl, rfl⟩
  · rw [clientResult_pure, clientState_pure]
    exact ⟨rfl, rfl⟩

private theorem fwRelaxJ_bound {c : PathCtx} {k i j : ℕ} (_hk : k < c.s) (hi : i < c.s)
    (hj : j < c.s) {s : Memory.State}
    (hb : ∀ a < c.s, ∀ b < c.s, s.mem (c.distBase + a * c.s + b) ≤ c.s) :
    let s' := (Memory.spec 0).clientState s (fwRelaxJ (((c, k), i), j))
    s'.frontier = s.frontier ∧
      ((Memory.spec 0).clientResult s (fwRelaxJ (((c, k), i), j)) = j + 1) ∧
      (∀ a < c.s, ∀ b < c.s, s'.mem (c.distBase + a * c.s + b) ≤ c.s) ∧
      (∀ a, (a < c.distBase ∨ c.distBase + c.s * c.s ≤ a) → s'.mem a = s.mem a) := by
  obtain ⟨hres, hst⟩ := fwRelaxJ_eval c k i j s
  have hij_lt : i * c.s + j < c.s * c.s := List.mul_add_lt_sq hi hj
  dsimp only
  rw [hst, hres]
  split_ifs with hlt
  · dsimp only
    refine ⟨rfl, rfl, fun a ha b hb' => ?_, fun a ha => ?_⟩
    · by_cases heq : c.distBase + a * c.s + b = c.distBase + i * c.s + j
      · rw [heq, Function.update_self]
        have hle := hb i hi j hj
        omega
      · rw [Function.update_of_ne heq]
        exact hb a ha b hb'
    · rw [Function.update_of_ne (by omega)]
  · exact ⟨rfl, rfl, hb, fun _ _ => rfl⟩

private theorem fwRelaxI_realizesBounded :
    RealizesBounded .exact fwRelaxI (WordEncoding.encode (α := (PathCtx × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => PathCtxFits w d.1.1 ∧ d.1.2 < d.1.1.s ∧ d.2 < d.1.1.s ∧
        ∀ a < d.1.1.s, ∀ b < d.1.1.s, s.mem (d.1.1.distBase + a * d.1.1.s + b) ≤ d.1.1.s)
      (fun _ _ => 0) := by
  unfold fwRelaxI
  realize [fwRelaxJ_realizesBounded]
  · refine iterationSafe_of_stepInv _ _ w d
      (fun rem (j : ℕ) t => j + rem = d.1.1.s ∧ PathCtxFits w d.1.1 ∧ d.1.2 < d.1.1.s ∧
        d.2 < d.1.1.s ∧
        ∀ a < d.1.1.s, ∀ b < d.1.1.s, t.mem (d.1.1.distBase + a * d.1.1.s + b) ≤ d.1.1.s)
      ?_ ⟨Nat.zero_add _, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    intro rem j t ⟨hsum, hfit, hk, hi, hb⟩
    have hj : j < d.1.1.s := by omega
    have hstep := fwRelaxJ_bound hk hi hj hb
    refine ⟨⟨hfit, hk, hi, hj, hb d.2 hi d.1.2 hk, hb d.1.2 hk j hj⟩, ?_⟩
    rw [hstep.2.1]
    exact ⟨by omega, hfit, hk, hi, hstep.2.2.1⟩
  · obtain ⟨⟨_, hfit⟩, _, hi, _⟩ := h
    apply hfit.of_le
    have := d.1.1.layout_spec
    nlinarith

private theorem fwRelaxI_bound {c : PathCtx} {k i : ℕ} (hk : k < c.s) (hi : i < c.s)
    {s : Memory.State}
    (hb : ∀ a < c.s, ∀ b < c.s, s.mem (c.distBase + a * c.s + b) ≤ c.s) :
    let s' := (Memory.spec 0).clientState s (fwRelaxI ((c, k), i))
    s'.frontier = s.frontier ∧
      ((Memory.spec 0).clientResult s (fwRelaxI ((c, k), i)) = i + 1) ∧
      (∀ a < c.s, ∀ b < c.s, s'.mem (c.distBase + a * c.s + b) ≤ c.s) ∧
      (∀ a, (a < c.distBase ∨ c.distBase + c.s * c.s ≤ a) → s'.mem a = s.mem a) := by
  have hinv := iterate_invariant_of fwRelaxJ ((c, k), i)
    (fun rem (j : ℕ) t => j + rem = c.s ∧ t.frontier = s.frontier ∧
      (∀ a < c.s, ∀ b < c.s, t.mem (c.distBase + a * c.s + b) ≤ c.s) ∧
      (∀ a, (a < c.distBase ∨ c.distBase + c.s * c.s ≤ a) → t.mem a = s.mem a))
    (fun rem j t ⟨hsum, hfr, hbt, hframe⟩ => by
      have hst := fwRelaxJ_bound hk hi (by omega : j < c.s) hbt
      rw [hst.2.1]
      exact ⟨by omega, hst.1.trans hfr, hst.2.2.1,
        fun a ha => (hst.2.2.2 a ha).trans (hframe a ha)⟩)
    (n := c.s) (a := 0) (s := s) ⟨Nat.zero_add _, rfl, hb, fun _ _ => rfl⟩
  dsimp only [fwRelaxI]
  rw [clientState_bind, clientState_pure, clientResult_bind, clientResult_pure]
  exact ⟨hinv.2.1, rfl, hinv.2.2.1, hinv.2.2.2⟩

private theorem fwRelaxK_realizesBounded :
    RealizesBounded .exact fwRelaxK (WordEncoding.encode (α := PathCtx × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => PathCtxFits w d.1 ∧ d.2 < d.1.s ∧
        ∀ a < d.1.s, ∀ b < d.1.s, s.mem (d.1.distBase + a * d.1.s + b) ≤ d.1.s)
      (fun d _ => d.1.s) := by
  unfold fwRelaxK
  realize [fwRelaxI_realizesBounded]
  · refine iterationSafe_of_stepInv _ _ w d
      (fun rem (i : ℕ) t => i + rem = d.1.s ∧ PathCtxFits w d.1 ∧ d.2 < d.1.s ∧
        ∀ a < d.1.s, ∀ b < d.1.s, t.mem (d.1.distBase + a * d.1.s + b) ≤ d.1.s)
      ?_ ⟨Nat.zero_add _, h.1, h.2.1, h.2.2⟩
    intro rem i t ⟨hsum, hfit, hk, hb⟩
    have hi : i < d.1.s := by omega
    have hst := fwRelaxI_bound hk hi hb
    refine ⟨⟨hfit, hk, hi, hb⟩, ?_⟩
    rw [hst.2.1]
    exact ⟨by omega, hfit, hk, hst.2.2.1⟩
  · obtain ⟨⟨_, hfit⟩, hk, _⟩ := h
    apply hfit.of_le
    have := d.1.layout_spec
    nlinarith
  · simp [iterationWork_zero]

private theorem fwRelaxK_bound {c : PathCtx} {k : ℕ} (hk : k < c.s) {s : Memory.State}
    (hb : ∀ a < c.s, ∀ b < c.s, s.mem (c.distBase + a * c.s + b) ≤ c.s) :
    let s' := (Memory.spec 0).clientState s (fwRelaxK (c, k))
    s'.frontier = s.frontier ∧
      ((Memory.spec 0).clientResult s (fwRelaxK (c, k)) = k + 1) ∧
      (∀ a < c.s, ∀ b < c.s, s'.mem (c.distBase + a * c.s + b) ≤ c.s) ∧
      (∀ a, (a < c.distBase ∨ c.distBase + c.s * c.s ≤ a) → s'.mem a = s.mem a) := by
  have hinv := iterate_invariant_of fwRelaxI (c, k)
    (fun rem (i : ℕ) t => i + rem = c.s ∧ t.frontier = s.frontier ∧
      (∀ a < c.s, ∀ b < c.s, t.mem (c.distBase + a * c.s + b) ≤ c.s) ∧
      (∀ a, (a < c.distBase ∨ c.distBase + c.s * c.s ≤ a) → t.mem a = s.mem a))
    (fun rem i t ⟨hsum, hfr, hbt, hframe⟩ => by
      have hst := fwRelaxI_bound hk (by omega : i < c.s) hbt
      rw [hst.2.1]
      exact ⟨by omega, hst.1.trans hfr, hst.2.2.1,
        fun a ha => (hst.2.2.2 a ha).trans (hframe a ha)⟩)
    (n := c.s) (a := 0) (s := s) ⟨Nat.zero_add _, rfl, hb, fun _ _ => rfl⟩
  dsimp only [fwRelaxK]
  rw [clientState_bind, clientState_pure, clientResult_bind, clientResult_pure]
  exact ⟨hinv.2.1, rfl, hinv.2.2.1, hinv.2.2.2⟩

/-- Helper: state after `fwInitOuter` iteration sets `dist[a, b]` to `0` if `a = b`, `1` if
`adj[a, b] = 1`, else `c.s`. -/
private theorem fwInit_spec {c : PathCtx} (hdisj : c.adjBase + c.s * c.s ≤ c.wsBase)
    (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s (iterate fwInitOuter c c.s 0)
    s'.frontier = s.frontier ∧
      (∀ a < c.s, ∀ b < c.s,
        s'.mem (c.distBase + a * c.s + b) =
          if a = b then 0 else if s.mem (c.adjBase + a * c.s + b) = 1 then 1 else c.s) ∧
      (∀ a, (a < c.distBase ∨ c.distBase + c.s * c.s ≤ a) → s'.mem a = s.mem a) := by
  have hinner : ∀ (i : ℕ) (hi : i < c.s) (t : Memory.State),
      (∀ a < c.s, ∀ b < c.s, t.mem (c.adjBase + a * c.s + b) = s.mem (c.adjBase + a * c.s + b)) →
      let t' := (Memory.spec 0).clientState t (fwInitOuter (c, i))
      t'.frontier = t.frontier ∧
        (Memory.spec 0).clientResult t (fwInitOuter (c, i)) = i + 1 ∧
        (∀ j < c.s, t'.mem (c.distBase + i * c.s + j) =
          if i = j then 0 else if s.mem (c.adjBase + i * c.s + j) = 1 then 1 else c.s) ∧
        (∀ a, (a < c.distBase + i * c.s ∨ c.distBase + i * c.s + c.s ≤ a) →
          t'.mem a = t.mem a) := by
    intro i hi t hadj_t
    have hinv := iterate_invariant_of fwInitInner (c, i)
      (fun rem (j : ℕ) u => j + rem = c.s ∧ u.frontier = t.frontier ∧
        (∀ b < j, u.mem (c.distBase + i * c.s + b) =
          if i = b then 0 else if s.mem (c.adjBase + i * c.s + b) = 1 then 1 else c.s) ∧
        (∀ a, (a < c.distBase + i * c.s ∨ c.distBase + i * c.s + j ≤ a) → u.mem a = t.mem a))
      (fun rem j u ⟨hsum, hfr, hrow, hframe⟩ => by
        dsimp only [fwInitInner]
        simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, client_simps]
        have hj : j < c.s := by omega
        have hlt : i * c.s + j < c.s * c.s := by nlinarith
        have hread : u.mem (c.adjBase + i * c.s + j) = s.mem (c.adjBase + i * c.s + j) := by
          rw [hframe (c.adjBase + i * c.s + j) (Or.inl (by
            have := c.layout_spec; nlinarith)), hadj_t i hi j hj]
        refine ⟨by omega, hfr, fun b hb => ?_, fun a ha => ?_⟩
        · rcases eq_or_ne b j with rfl | hne
          · simp [hread]
          · rw [Function.update_of_ne (by omega)]
            exact hrow b (by omega)
        · rw [Function.update_of_ne (by omega)]
          exact hframe a (by omega))
      (n := c.s) (a := 0) (s := t)
      ⟨Nat.zero_add _, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
    dsimp only [fwInitOuter]
    rw [clientState_bind, clientState_pure, clientResult_bind, clientResult_pure]
    exact ⟨hinv.2.1, rfl, fun j hj => hinv.2.2.1 j (by omega), fun a ha => hinv.2.2.2 a (by omega)⟩
  have houter := iterate_invariant_of fwInitOuter c
    (fun rem (i : ℕ) t => i + rem = c.s ∧ t.frontier = s.frontier ∧
      (∀ a < i, ∀ b < c.s, t.mem (c.distBase + a * c.s + b) =
        if a = b then 0 else if s.mem (c.adjBase + a * c.s + b) = 1 then 1 else c.s) ∧
      (∀ a, (a < c.distBase ∨ c.distBase + i * c.s ≤ a) → t.mem a = s.mem a))
    (fun rem i t ⟨hsum, hfr, hrows, hframe⟩ => by
      have hi : i < c.s := by omega
      have hadj_t : ∀ a < c.s, ∀ b < c.s,
          t.mem (c.adjBase + a * c.s + b) = s.mem (c.adjBase + a * c.s + b) := fun a ha b hb =>
        hframe _ (Or.inl (by have := c.layout_spec; nlinarith))
      have hst := hinner i hi t hadj_t
      rw [hst.2.1]
      refine ⟨by omega, hst.1.trans hfr, fun a ha b hb => ?_, fun a ha => ?_⟩
      · rcases eq_or_ne a i with rfl | hne
        · exact hst.2.2.1 b hb
        · have ha_lt : a < i := by omega
          have h1 : a * c.s + b < i * c.s := by
            have : (a + 1) * c.s ≤ i * c.s := Nat.mul_le_mul_right c.s ha_lt
            rw [Nat.add_mul, Nat.one_mul] at this
            omega
          rw [hst.2.2.2 _ (Or.inl (by omega))]
          exact hrows a ha_lt b hb
      · have ha' : a < c.distBase + i * c.s ∨ c.distBase + i * c.s + c.s ≤ a := by
          rcases ha with h1 | h2
          · exact Or.inl (by omega)
          · exact Or.inr (by rw [Nat.add_mul, Nat.one_mul] at h2; omega)
        have ha'' : a < c.distBase ∨ c.distBase + i * c.s ≤ a := by
          rcases ha with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (by rw [Nat.add_mul, Nat.one_mul] at h2; omega)
        rw [hst.2.2.2 a ha']
        exact hframe a ha'')
    (n := c.s) (a := 0) (s := s)
    ⟨Nat.zero_add _, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  exact ⟨houter.2.1, fun a ha b hb => houter.2.2.1 a (by omega) b hb,
    fun a ha => houter.2.2.2 a (by
      rcases ha with h1 | h2
      · exact Or.inl h1
      · right; have hres : (Memory.spec 0).clientResult s (iterate fwInitOuter c c.s 0) = c.s := by
          have := houter.1; omega
        rw [hres]; exact h2)⟩

/-- `floydWarshallProg` compiles to `Basis.exact` with frontier-bounded accesses. -/
theorem floydWarshallProg_realizesBounded :
    RealizesBounded .exact floydWarshallProg (WordEncoding.encode (α := PathCtx))
      (WordEncoding.encode (α := Unit))
      (fun w c _ => PathCtxFits w c) (fun c _ => c.s + c.s * (c.s + 1)) := by
  unfold floydWarshallProg
  realize [fwInitOuter_realizesBounded, fwRelaxK_realizesBounded]
  · refine iterationSafe_of_stepInv _ _ w d
      (fun rem (i : ℕ) _ => i + rem = d.s ∧ PathCtxFits w d) ?_ ⟨Nat.zero_add _, h⟩
    intro rem i t ⟨hsum, hfit⟩
    have hi : i < d.s := by omega
    refine ⟨⟨hfit, hi⟩, ?_⟩
    have : (Memory.spec 0).clientResult t (fwInitOuter (d, i)) = i + 1 := by
      dsimp only [fwInitOuter]; rw [clientResult_bind, clientResult_pure]
    rw [this]
    exact ⟨by omega, hfit⟩
  · have hinit := fwInit_spec h.1 s
    have hbd : ∀ a < d.s, ∀ b < d.s,
        ((Memory.spec 0).clientState s (iterate fwInitOuter d d.s 0)).mem
          (d.distBase + a * d.s + b) ≤ d.s := fun a ha b hb => by
      rw [hinit.2.1 a ha b hb]
      split_ifs <;> omega
    refine iterationSafe_of_stepInv _ _ w
      (d, (Memory.spec 0).clientResult s (iterate fwInitOuter d d.s 0))
      (fun rem (k : ℕ) t => k + rem = d.s ∧ PathCtxFits w d ∧
        ∀ a < d.s, ∀ b < d.s, t.mem (d.distBase + a * d.s + b) ≤ d.s)
      ?_ ⟨Nat.zero_add _, h, hbd⟩
    intro rem k t ⟨hsum, hfit, hb⟩
    have hk : k < d.s := by omega
    have hst := fwRelaxK_bound hk hb
    refine ⟨⟨hfit, hk, hb⟩, ?_⟩
    dsimp only
    rw [hst.2.1]
    exact ⟨by omega, hfit, hst.2.2.1⟩
  · simp only [iterationWork_zero]
    exact Nat.add_le_add_left (iterationWork_le_of _ _ d.s _ (fun _ _ => le_rfl) _ _ _) d.s

/-- Memory cost of `floydWarshallProg`: at most `4 * c.s^3 + 2 * c.s^2`. -/
theorem memoryCost_floydWarshallProg_le (c : PathCtx) (s : Memory.State) :
    memoryCost (floydWarshallProg c) s ≤ 4 * (c.s * c.s * c.s) + 2 * (c.s * c.s) := by
  have hin : ∀ (i j : ℕ) u, memoryCost (fwInitInner ((c, i), j)) u ≤ 2 := fun _ _ _ => by
    unfold fwInitInner
    exact (memoryCost_read_bind_le fun _ _ =>
      memoryCost_write_bind_le fun _ _ => (memoryCost_pure _ _).le).trans (by omega)
  have h1 : ∀ (i : ℕ) t, memoryCost (fwInitOuter (c, i)) t ≤ 2 * c.s := fun i t => by
    unfold fwInitOuter
    exact (memoryCost_bind_le (memoryCost_iterate_le_of fwInitInner 2 (c, i) (hin i) c.s 0 t)
      fun _ _ => (memoryCost_pure _ _).le).trans (by omega)
  have hj : ∀ (k i j : ℕ) v, memoryCost (fwRelaxJ (((c, k), i), j)) v ≤ 4 := fun _ _ _ _ => by
    unfold fwRelaxJ
    refine (memoryCost_read_bind_le fun _ _ =>
      memoryCost_read_bind_le fun _ _ =>
      memoryCost_read_bind_le fun _ _ =>
      memoryCost_ite_le (k := 1)
        (memoryCost_write_bind_le fun _ _ => (memoryCost_pure _ _).le)
        ((memoryCost_pure _ _).le.trans (Nat.zero_le 1))).trans (by omega)
  have hi : ∀ (k i : ℕ) u, memoryCost (fwRelaxI ((c, k), i)) u ≤ 4 * c.s := fun k i u => by
    unfold fwRelaxI
    exact (memoryCost_bind_le (memoryCost_iterate_le_of fwRelaxJ 4 ((c, k), i) (hj k i) c.s 0 u)
      fun _ _ => (memoryCost_pure _ _).le).trans (by omega)
  have h2 : ∀ (k : ℕ) t, memoryCost (fwRelaxK (c, k)) t ≤ 4 * (c.s * c.s) := fun k t => by
    unfold fwRelaxK
    exact (memoryCost_bind_le (memoryCost_iterate_le_of fwRelaxI (4 * c.s) (c, k) (hi k) c.s 0 t)
      fun _ _ => (memoryCost_pure _ _).le).trans (by nlinarith)
  unfold floydWarshallProg
  refine (memoryCost_bind_le (memoryCost_iterate_le_of fwInitOuter (2 * c.s) c h1 c.s 0 s)
    fun _ t => memoryCost_bind_le
      (memoryCost_iterate_le_of fwRelaxK (4 * (c.s * c.s)) c h2 c.s 0 t)
      fun _ _ => (memoryCost_pure _ _).le).trans ?_
  nlinarith

/-- Valid history for `floydWarshallProg`. -/
theorem validHistory_floydWarshallProg {w : ℕ} {c : PathCtx} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hfit : PathCtxFits w c)
    (hfr : c.wsBase + pathScratch c.s ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (floydWarshallProg c)) := by
  have hfit_s : Fits w c.s := hfit.2.of_le (by have := c.layout_spec; omega)
  have hfit_2s : Fits w (2 * c.s) := hfit.2.of_le (by have := c.layout_spec; omega)
  have hinit_vh : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (iterate fwInitOuter c c.s 0)) := by
    refine validHistory_iterate_nat
      (Inv := fun t => Memory.WellFormed w t ∧ c.wsBase + pathScratch c.s ≤ t.frontier)
      c.s 0 (fun i hi t ht => ⟨?_, ?_⟩) ⟨hwf, hfr⟩
    · unfold fwInitOuter
      refine validHistory_bind_step
        (validHistory_iterate_nat
          (Inv := fun u => Memory.WellFormed w u ∧ c.wsBase + pathScratch c.s ≤ u.frontier)
          c.s 0 (fun j hj u hu => ⟨?_, ?_⟩) ht)
        (validHistory_pure _ _ _)
      · unfold fwInitInner
        dsimp only
        refine validHistory_read_bind (c.adj_lt_fr hfit.1 hu.2 (by omega) (by omega)) ?_
        refine validHistory_write_bind (c.dist_lt_fr hu.2 (by omega) (by omega)) ?_
          (validHistory_pure _ _ _)
        split_ifs
        · exact fits_zero w
        · exact hfit_s.of_le (by omega)
        · exact hfit_s
      · unfold fwInitInner; simp only [client_simps]
    · unfold fwInitOuter; rw [clientResult_bind, clientResult_pure]
  unfold floydWarshallProg
  refine validHistory_bind_step hinit_vh ?_
  set s1 := (Memory.spec 0).clientState s (iterate fwInitOuter c c.s 0)
  have hwf1 : Memory.WellFormed w s1 := wellFormed_clientState hwf hinit_vh
  have hinit := fwInit_spec hfit.1 s
  have hfr1 : c.wsBase + pathScratch c.s ≤ s1.frontier := by rw [hinit.1]; exact hfr
  have hbd1 : ∀ a < c.s, ∀ b < c.s, s1.mem (c.distBase + a * c.s + b) ≤ c.s := fun a ha b hb => by
    rw [hinit.2.1 a ha b hb]; split_ifs <;> omega
  have hvhJ : ∀ (k i remJ j : ℕ) (v : Memory.State), k < c.s → i < c.s → j + remJ = c.s →
      Memory.WellFormed w v → c.wsBase + pathScratch c.s ≤ v.frontier →
      (∀ a < c.s, ∀ b < c.s, v.mem (c.distBase + a * c.s + b) ≤ c.s) →
      (Memory.spec w).ValidHistory v
        ((Memory.spec w).clientHistory v (iterate fwRelaxJ ((c, k), i) remJ j)) := by
    intro k i remJ
    induction remJ with
    | zero => intro _ _ _ _ _ _ _ _; exact validHistory_pure _ _ _
    | succ rJ ihJ =>
      intro j v hk hi hsumJ hwfv hfrv hbv
      have hj : j < c.s := by omega
      have hstepJ : (Memory.spec w).ValidHistory v
          ((Memory.spec w).clientHistory v (fwRelaxJ (((c, k), i), j))) := by
        unfold fwRelaxJ
        dsimp only
        refine validHistory_read_bind (c.dist_lt_fr hfrv hi hk) ?_
        refine validHistory_read_bind (c.dist_lt_fr hfrv hk hj) ?_
        refine validHistory_read_bind (c.dist_lt_fr hfrv hi hj) ?_
        split_ifs
        · refine validHistory_bind_step (validHistory_write (c.dist_lt_fr hfrv hi hj) ?_)
            (validHistory_pure _ _ (j + 1))
          exact hfit_2s.of_le (by have := hbv i hi k hk; have := hbv k hk j hj; omega)
        · exact validHistory_bind_step (q := fun _ => pure (j + 1))
            (validHistory_pure _ _ ()) (validHistory_pure _ _ (j + 1))
      have hstJ := fwRelaxJ_bound hk hi hj hbv
      refine validHistory_bind_step hstepJ ?_
      rw [clientResult_width, clientState_width, hstJ.2.1]
      exact ihJ (j + 1) _ hk hi (by omega) (wellFormed_clientState hwfv hstepJ)
        (by rw [hstJ.1]; exact hfrv) hstJ.2.2.1
  have hvhI : ∀ (k remI i : ℕ) (u : Memory.State), k < c.s → i + remI = c.s →
      Memory.WellFormed w u → c.wsBase + pathScratch c.s ≤ u.frontier →
      (∀ a < c.s, ∀ b < c.s, u.mem (c.distBase + a * c.s + b) ≤ c.s) →
      (Memory.spec w).ValidHistory u
        ((Memory.spec w).clientHistory u (iterate fwRelaxI (c, k) remI i)) := by
    intro k remI
    induction remI with
    | zero => intro _ _ _ _ _ _ _; exact validHistory_pure _ _ _
    | succ rI ihI =>
      intro i u hk hsumI hwfu hfru hbu
      have hi : i < c.s := by omega
      have hstepI : (Memory.spec w).ValidHistory u
          ((Memory.spec w).clientHistory u (fwRelaxI ((c, k), i))) := by
        unfold fwRelaxI
        exact validHistory_bind_step (hvhJ k i c.s 0 u hk hi (Nat.zero_add _) hwfu hfru hbu)
          (validHistory_pure _ _ _)
      have hstI := fwRelaxI_bound hk hi hbu
      refine validHistory_bind_step hstepI ?_
      rw [clientResult_width, clientState_width, hstI.2.1]
      exact ihI (i + 1) _ hk (by omega) (wellFormed_clientState hwfu hstepI)
        (by rw [hstI.1]; exact hfru) hstI.2.2.1
  have hvhK : ∀ (remK k : ℕ) (t : Memory.State), k + remK = c.s →
      Memory.WellFormed w t → c.wsBase + pathScratch c.s ≤ t.frontier →
      (∀ a < c.s, ∀ b < c.s, t.mem (c.distBase + a * c.s + b) ≤ c.s) →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate fwRelaxK c remK k)) := by
    intro remK
    induction remK with
    | zero => intro _ _ _ _ _ _; exact validHistory_pure _ _ _
    | succ rK ihK =>
      intro k t hsumK hwft hfrt hbt
      have hk : k < c.s := by omega
      have hstepK : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (fwRelaxK (c, k))) := by
        unfold fwRelaxK
        exact validHistory_bind_step (hvhI k c.s 0 t hk (Nat.zero_add _) hwft hfrt hbt)
          (validHistory_pure _ _ _)
      have hstK := fwRelaxK_bound hk hbt
      refine validHistory_bind_step hstepK ?_
      rw [clientResult_width, clientState_width, hstK.2.1]
      exact ihK (k + 1) _ (by omega) (wellFormed_clientState hwft hstepK)
        (by rw [hstK.1]; exact hfrt) hstK.2.2.1
  exact validHistory_bind_step (hvhK c.s 0 s1 (Nat.zero_add _) hwf1 hfr1 hbd1)
    (validHistory_pure _ _ _)

/-- Mathematical specification of Floyd–Warshall: after `k` outer steps, `dist[i, j]` equals the
minimum of `s` and the minimum length of a walk from `i` to `j` whose internal vertices are `< k`.
In particular, after `s` steps, `H.Connected ↔ ∀ i j, dist[i, j] < s`, and when `H.Connected`,
`dist[i, j] = H.dist i j` for all `i, j : Fin s`. -/
theorem floydWarshallProg_spec {c : PathCtx} (H : SimpleGraph (Fin c.s)) [DecidableRel H.Adj]
    (hdisj : c.adjBase + c.s * c.s ≤ c.wsBase) {s : Memory.State}
    (hadj : HoldsAdj H c.adjBase s.mem) :
    let s' := (Memory.spec 0).clientState s (floydWarshallProg c)
    s'.frontier = s.frontier ∧
      (∀ a, (a < c.distBase ∨ c.distBase + c.s * c.s ≤ a) → s'.mem a = s.mem a) ∧
      (∀ i j : Fin c.s,
        s'.mem (c.distBase + i.1 * c.s + j.1) ≤ c.s ∧
        (s'.mem (c.distBase + i.1 * c.s + j.1) < c.s ↔ H.Reachable i j) ∧
        (H.Reachable i j → s'.mem (c.distBase + i.1 * c.s + j.1) = H.dist i j)) := by
  -- Define bounded-intermediate walk predicate: internal vertices strictly `< k`.
  let KWalk (k : ℕ) (u v : Fin c.s) (len : ℕ) : Prop :=
    ∃ w : H.Walk u v, w.length = len ∧
      ∀ m : ℕ, 0 < m → m < w.length → (w.getVert m).1 < k
  have hKWalk_mono : ∀ {k u v len}, KWalk k u v len → KWalk (k + 1) u v len := by
    rintro k u v len ⟨w, hw, hint⟩
    exact ⟨w, hw, fun m hm1 hm2 => Nat.lt_succ_of_lt (hint m hm1 hm2)⟩
  have hKWalk_append : ∀ {k u mid v l₁ l₂} (hmid : mid.1 < k + 1),
      KWalk k u mid l₁ → KWalk k mid v l₂ → KWalk (k + 1) u v (l₁ + l₂) := by
    rintro k u mid v l₁ l₂ hmid ⟨w₁, hw₁, h1⟩ ⟨w₂, hw₂, h2⟩
    refine ⟨w₁.append w₂, by simp [hw₁, hw₂], fun m hm1 hm2 => ?_⟩
    rw [Walk.getVert_append]
    split_ifs with hlt
    · exact Nat.lt_succ_of_lt (h1 m hm1 hlt)
    · by_cases heq : m = w₁.length
      · rw [heq, Nat.sub_self, Walk.getVert_zero]
        exact hmid
      · have hpos : 0 < m - w₁.length := by omega
        have hlt2 : m - w₁.length < w₂.length := by
          rw [Walk.length_append] at hm2; omega
        exact Nat.lt_succ_of_lt (h2 (m - w₁.length) hpos hlt2)
  -- Exact DP invariant after `k` outer steps.
  let FWInv (k : ℕ) (t : Memory.State) : Prop :=
    ∀ i j : Fin c.s,
      let d := t.mem (c.distBase + i.1 * c.s + j.1)
      d ≤ c.s ∧
      (d < c.s → KWalk k i j d) ∧
      (∀ len, KWalk k i j len → d ≤ len)
  -- Base case `k = 0` from `fwInit_spec`.
  have hinit := fwInit_spec hdisj s
  set s1 := (Memory.spec 0).clientState s (iterate fwInitOuter c c.s 0)
  have hinv0 : FWInv 0 s1 := by
    intro i j
    have hval : s1.mem (c.distBase + i.1 * c.s + j.1) =
        if i.1 = j.1 then 0 else if H.Adj i j then 1 else c.s := by
      rw [hinit.2.1 i.1 i.2 j.1 j.2, hadj i j]
      by_cases hij : i.1 = j.1
      · simp [hij]
      · by_cases ha : H.Adj i j <;> simp [hij, ha]
    dsimp only
    rw [hval]
    refine ⟨by split_ifs <;> omega, fun hlt => ?_, fun len ⟨w, hw, hint⟩ => ?_⟩
    · split_ifs at hlt ⊢ with hij hadj_ij
      · have heq : i = j := Fin.ext hij
        subst heq
        exact ⟨.nil, rfl, fun _ h1 h2 => by simp at h2⟩
      · exact ⟨.cons hadj_ij .nil, rfl, fun m h1 h2 => by simp at h2; omega⟩
      · omega
    · cases w with
      | nil => simp [← hw]
      | cons hadj_ib tail =>
        cases tail with
        | nil =>
          have hne : i.1 ≠ j.1 := fun h => hadj_ib.ne (Fin.ext h)
          simp [hne, hadj_ib, ← hw]
        | cons _ tail' =>
          have hbad := hint 1 Nat.zero_lt_one (by simp)
          exact absurd hbad (Nat.not_lt_zero _)
  -- Step `k → k + 1` via `fwRelaxK`.
  have hstep : ∀ (k : ℕ) (hk : k < c.s) (t : Memory.State),
      FWInv k t → FWInv (k + 1) ((Memory.spec 0).clientState t (fwRelaxK (c, k))) := by
    intro k hk t hinv
    let kf : Fin c.s := ⟨k, hk⟩
    have hkk : t.mem (c.distBase + k * c.s + k) = 0 := by
      have h0 := (hinv kf kf).2.2 0 ⟨.nil, rfl, fun _ _ h => by simp at h⟩
      dsimp only [kf] at h0
      omega
    have hinv_step : ∀ (i : ℕ) (hi : i < c.s) (j : ℕ) (hj : j < c.s) (u : Memory.State),
        u.mem (c.distBase + i * c.s + k) = t.mem (c.distBase + i * c.s + k) →
        u.mem (c.distBase + k * c.s + j) = t.mem (c.distBase + k * c.s + j) →
        u.mem (c.distBase + i * c.s + j) = t.mem (c.distBase + i * c.s + j) →
        let u' := (Memory.spec 0).clientState u (fwRelaxJ (((c, k), i), j))
        u'.mem (c.distBase + i * c.s + j) =
          min (t.mem (c.distBase + i * c.s + j))
            (t.mem (c.distBase + i * c.s + k) + t.mem (c.distBase + k * c.s + j)) ∧
        ∀ a, a ≠ c.distBase + i * c.s + j → u'.mem a = u.mem a := by
      intro i hi j hj u h1 h2 h3
      have hst := (fwRelaxJ_eval c k i j u).2
      dsimp only
      rw [hst, h1, h2, h3]
      split_ifs with hlt
      · dsimp only
        exact ⟨by rw [Function.update_self]; exact (min_eq_right (Nat.le_of_lt hlt)).symm,
          fun a ha => Function.update_of_ne ha _ _⟩
      · exact ⟨by rw [h3]; exact (min_eq_left (Nat.le_of_not_lt hlt)).symm,
          fun _ _ => rfl⟩
    -- Prove by induction on `(i, j)` that every cell `(a, b)` becomes
    -- `min (t(a, b)) (t(a, k) + t(k, b))`.
    have hmin_eq : ∀ (a b : Fin c.s),
        ((Memory.spec 0).clientState t (fwRelaxK (c, k))).mem (c.distBase + a.1 * c.s + b.1) =
          min (t.mem (c.distBase + a.1 * c.s + b.1))
            (t.mem (c.distBase + a.1 * c.s + k) + t.mem (c.distBase + k * c.s + b.1)) := by
      have hrow_col_unchanged : ∀ (i : ℕ) (hi : i < c.s) (j : ℕ) (hj : j < c.s),
          let v := min (t.mem (c.distBase + i * c.s + j))
            (t.mem (c.distBase + i * c.s + k) + t.mem (c.distBase + k * c.s + j))
          (i = k → v = t.mem (c.distBase + k * c.s + j)) ∧
          (j = k → v = t.mem (c.distBase + i * c.s + k)) := by
        intro i hi j hj
        refine ⟨fun heq => by subst heq; rw [hkk, Nat.zero_add]; exact min_self _,
          fun heq => by subst heq; rw [hkk, Nat.add_zero]; exact min_self _⟩
      -- Invariant over outer `i` loop.
      have hI := iterate_invariant_of fwRelaxI (c, k)
        (fun rem (i : ℕ) u => i + rem = c.s ∧
          (∀ a < i, ∀ b < c.s, u.mem (c.distBase + a * c.s + b) =
            min (t.mem (c.distBase + a * c.s + b))
              (t.mem (c.distBase + a * c.s + k) + t.mem (c.distBase + k * c.s + b))) ∧
          (∀ a, i ≤ a → a < c.s → ∀ b < c.s,
            u.mem (c.distBase + a * c.s + b) = t.mem (c.distBase + a * c.s + b)))
        (fun rem i u ⟨hsum, hdone, htodo⟩ => by
          have hi : i < c.s := by omega
          have hJ := iterate_invariant_of fwRelaxJ ((c, k), i)
            (fun remJ (j : ℕ) v => j + remJ = c.s ∧
              (∀ a < i, ∀ b < c.s, v.mem (c.distBase + a * c.s + b) =
                min (t.mem (c.distBase + a * c.s + b))
                  (t.mem (c.distBase + a * c.s + k) + t.mem (c.distBase + k * c.s + b))) ∧
              (∀ b < j, v.mem (c.distBase + i * c.s + b) =
                min (t.mem (c.distBase + i * c.s + b))
                  (t.mem (c.distBase + i * c.s + k) + t.mem (c.distBase + k * c.s + b))) ∧
              (∀ b, j ≤ b → b < c.s →
                v.mem (c.distBase + i * c.s + b) = t.mem (c.distBase + i * c.s + b)) ∧
              (∀ a, i < a → a < c.s → ∀ b < c.s,
                v.mem (c.distBase + a * c.s + b) = t.mem (c.distBase + a * c.s + b)))
            (fun remJ j v ⟨hsumJ, hd1, hd2, ht1, ht2⟩ => by
              have hj : j < c.s := by omega
              have hvik : v.mem (c.distBase + i * c.s + k) = t.mem (c.distBase + i * c.s + k) := by
                by_cases hkj : k < j
                · rw [hd2 k hkj]; exact (hrow_col_unchanged i hi k hk).2 rfl
                · exact ht1 k (by omega) hk
              have hvkj : v.mem (c.distBase + k * c.s + j) = t.mem (c.distBase + k * c.s + j) := by
                rcases lt_trichotomy k i with hki | rfl | hik
                · rw [hd1 k hki j hj]; exact (hrow_col_unchanged k hk j hj).1 rfl
                · exact ht1 j le_rfl hj
                · exact ht2 k hik hk j hj
              have hvij : v.mem (c.distBase + i * c.s + j) = t.mem (c.distBase + i * c.s + j) :=
                ht1 j le_rfl hj
              have hst := hinv_step i hi j hj v hvik hvkj hvij
              have hres : (Memory.spec 0).clientResult v (fwRelaxJ (((c, k), i), j)) = j + 1 :=
                (fwRelaxJ_eval c k i j v).1
              rw [hres]
              refine ⟨by omega, fun a ha b hb => ?_, fun b hb => ?_, fun b hb1 hb2 => ?_,
                fun a ha1 ha2 b hb => ?_⟩
              · rw [hst.2 _ (by nlinarith)]; exact hd1 a ha b hb
              · rcases eq_or_ne b j with rfl | hne
                · exact hst.1
                · rw [hst.2 _ (by omega)]; exact hd2 b (by omega)
              · rw [hst.2 _ (by omega)]; exact ht1 b (by omega) hb2
              · rw [hst.2 _ (by nlinarith)]; exact ht2 a ha1 ha2 b hb)
            (n := c.s) (a := 0) (s := u)
            ⟨Nat.zero_add _, hdone, fun _ h => absurd h (Nat.not_lt_zero _),
              fun b _ hb => htodo i le_rfl hi b hb,
              fun a ha1 ha2 b hb => htodo a (by omega) ha2 b hb⟩
          dsimp only [fwRelaxI]
          rw [clientState_bind, clientState_pure, clientResult_bind, clientResult_pure]
          refine ⟨by omega, fun a ha b hb => ?_,
            fun a ha1 ha2 b hb => hJ.2.2.2.2 a (by omega) ha2 b hb⟩
          rcases eq_or_ne a i with rfl | hne
          · exact hJ.2.2.1 b (by omega)
          · exact hJ.2.1 a (by omega) b hb)
        (n := c.s) (a := 0) (s := t)
        ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _), fun a _ ha b hb => rfl⟩
      intro a b
      dsimp only [fwRelaxK]
      rw [clientState_bind, clientState_pure]
      exact hI.2.1 a.1 (by omega) b.1 b.2
    -- Deduce `FWInv (k + 1)` from `hmin_eq`.
    intro i j
    dsimp only
    rw [hmin_eq i j]
    obtain ⟨hd_ij, hkw_ij, hmin_ij⟩ := hinv i j
    obtain ⟨hd_ik, hkw_ik, hmin_ik⟩ := hinv i kf
    obtain ⟨hd_kj, hkw_kj, hmin_kj⟩ := hinv kf j
    refine ⟨(min_le_left _ _).trans hd_ij, fun hlt => ?_, fun len ⟨w, hw, hint⟩ => ?_⟩
    · by_cases hle : t.mem (c.distBase + i.1 * c.s + j.1) ≤
          t.mem (c.distBase + i.1 * c.s + k) + t.mem (c.distBase + k * c.s + j.1)
      · rw [min_eq_left hle] at hlt ⊢
        exact hKWalk_mono (hkw_ij hlt)
      · rw [min_eq_right (Nat.le_of_not_le hle)] at hlt ⊢
        have hik_lt : t.mem (c.distBase + i.1 * c.s + kf.1) < c.s := by dsimp only [kf]; omega
        have hkj_lt : t.mem (c.distBase + kf.1 * c.s + j.1) < c.s := by dsimp only [kf]; omega
        exact hKWalk_append (Nat.lt_succ_self k) (hkw_ik hik_lt) (hkw_kj hkj_lt)
    · have hdecomp : ∀ (m : ℕ) (w : H.Walk i j), w.length = m →
          (∀ t, 0 < t → t < w.length → (w.getVert t).1 < k + 1) →
          min (t.mem (c.distBase + i.1 * c.s + j.1))
            (t.mem (c.distBase + i.1 * c.s + k) + t.mem (c.distBase + k * c.s + j.1)) ≤ m := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          intro w hw hint
          by_cases hno : ∀ r, 0 < r → r < w.length → (w.getVert r).1 < k
          · exact (min_le_left _ _).trans (hmin_ij m ⟨w, hw, hno⟩)
          · push Not at hno
            obtain ⟨r, hr1, hr2, hrk⟩ := hno
            have hr_eq : w.getVert r = kf := Fin.ext (by
              have := hint r hr1 hr2; dsimp only [kf]; omega)
            -- Take FIRST index `r₁` with `0 < r₁ < w.length` and `w.getVert r₁ = kf`,
            -- and LAST index `r₂` with `0 < r₂ < w.length` and `w.getVert r₂ = kf`.
            have hwalk_sub : ∀ {a b : Fin c.s} (q : H.Walk a b) (idx : ℕ), idx ≤ q.length →
                (∃ q₁ : H.Walk a (q.getVert idx), q₁.length = idx ∧
                  ∀ t ≤ idx, q₁.getVert t = q.getVert t) ∧
                (∃ q₂ : H.Walk (q.getVert idx) b, q₂.length = q.length - idx ∧
                  ∀ t ≤ q.length - idx, q₂.getVert t = q.getVert (idx + t)) := by
              intro a b q
              induction q with
              | nil =>
                intro idx hidx
                have h0 : idx = 0 := Nat.eq_zero_of_le_zero hidx
                subst h0
                exact ⟨⟨.nil, rfl, fun _ ht => by rw [Nat.eq_zero_of_le_zero ht]; rfl⟩,
                  ⟨.nil, rfl, fun _ ht => by rw [Nat.eq_zero_of_le_zero ht]; rfl⟩⟩
              | @cons x y z hadj tail ihq =>
                intro idx hidx
                cases idx with
                | zero =>
                  exact ⟨⟨.nil, rfl, fun _ ht => by rw [Nat.eq_zero_of_le_zero ht]; rfl⟩,
                    ⟨.cons hadj tail, rfl, fun t _ => congrArg _ (Nat.zero_add t).symm⟩⟩
                | succ idx' =>
                  obtain ⟨⟨q₁, hq₁, hg₁⟩, ⟨q₂, hq₂, hg₂⟩⟩ := ihq idx' (by simpa using hidx)
                  refine ⟨⟨.cons hadj q₁, by simp [hq₁], fun t ht => ?_⟩,
                    ⟨q₂, by simpa using hq₂, fun t ht => ?_⟩⟩
                  · cases t with
                    | zero => rfl
                    | succ t' => simpa [Walk.getVert_cons_succ] using hg₁ t' (by omega)
                  · simpa [Walk.getVert_cons_succ, Nat.succ_add] using hg₂ t (by simpa using ht)
            -- Find minimum `r₁` in `(0, w.length)` hitting `kf`.
            let S_hit := (Finset.range w.length).filter fun idx => 0 < idx ∧ w.getVert idx = kf
            have hr_mem : r ∈ S_hit := by
              simp only [S_hit, Finset.mem_filter, Finset.mem_range]
              exact ⟨hr2, hr1, hr_eq⟩
            let r₁ := S_hit.min' ⟨r, hr_mem⟩
            let r₂ := S_hit.max' ⟨r, hr_mem⟩
            have hr₁_mem := Finset.min'_mem S_hit ⟨r, hr_mem⟩
            have hr₂_mem := Finset.max'_mem S_hit ⟨r, hr_mem⟩
            simp only [S_hit, Finset.mem_filter, Finset.mem_range] at hr₁_mem hr₂_mem
            have hr₁_lt : r₁ < w.length := hr₁_mem.1
            have hr₂_lt : r₂ < w.length := hr₂_mem.1
            have hr₁_le_r₂ : r₁ ≤ r₂ := Finset.min'_le S_hit r₂ (Finset.max'_mem S_hit ⟨r, hr_mem⟩)
            obtain ⟨⟨q₁, hq₁, hg₁⟩, _⟩ := hwalk_sub w r₁ (Nat.le_of_lt hr₁_lt)
            obtain ⟨_, ⟨q₂, hq₂, hg₂⟩⟩ := hwalk_sub w r₂ (Nat.le_of_lt hr₂_lt)
            have hq₁_kw : KWalk k i kf r₁ := by
              refine ⟨q₁.copy rfl hr₁_mem.2.2, by simp [hq₁], fun t ht1 ht2 => ?_⟩
              have ht2' : t < r₁ := by simpa [hq₁] using ht2
              rw [Walk.getVert_copy, hg₁ t (Nat.le_of_lt ht2')]
              have hlt_k1 := hint t ht1 (lt_trans ht2' hr₁_lt)
              have hne_kf : w.getVert t ≠ kf := by
                intro heq
                have hmem : t ∈ S_hit := by
                  simp only [S_hit, Finset.mem_filter, Finset.mem_range]
                  exact ⟨lt_trans ht2' hr₁_lt, ht1, heq⟩
                have := Finset.min'_le S_hit t hmem
                omega
              have : (w.getVert t).1 ≠ k := fun h => hne_kf (Fin.ext h)
              omega
            have hq₂_kw : KWalk k kf j (w.length - r₂) := by
              refine ⟨q₂.copy hr₂_mem.2.2 rfl, by simp [hq₂], fun t ht1 ht2 => ?_⟩
              have ht2' : t < w.length - r₂ := by simpa [hq₂] using ht2
              rw [Walk.getVert_copy, hg₂ t (Nat.le_of_lt ht2')]
              have hlt_k1 := hint (r₂ + t) (by omega) (by omega)
              have hne_kf : w.getVert (r₂ + t) ≠ kf := by
                intro heq
                have hmem : r₂ + t ∈ S_hit := by
                  simp only [S_hit, Finset.mem_filter, Finset.mem_range]
                  exact ⟨by omega, by omega, heq⟩
                have := Finset.le_max' S_hit (r₂ + t) hmem
                omega
              have : (w.getVert (r₂ + t)).1 ≠ k := fun h => hne_kf (Fin.ext h)
              omega
            have h1 := hmin_ik r₁ hq₁_kw
            have h2 := hmin_kj (w.length - r₂) hq₂_kw
            have hsum_le : r₁ + (w.length - r₂) ≤ m := by omega
            exact (min_le_right _ _).trans (le_trans (Nat.add_le_add h1 h2) hsum_le)
      exact hdecomp len w hw hint
  -- Induct `k` from `0` to `c.s`.
  have hall := iterate_invariant_of fwRelaxK c
    (fun rem (k : ℕ) t => k + rem = c.s ∧ t.frontier = s1.frontier ∧ FWInv k t ∧
      (∀ a, (a < c.distBase ∨ c.distBase + c.s * c.s ≤ a) → t.mem a = s1.mem a))
    (fun rem k t ⟨hsum, hfr, hinvk, hframe⟩ => by
      have hk : k < c.s := by omega
      have hbt : ∀ a < c.s, ∀ b < c.s, t.mem (c.distBase + a * c.s + b) ≤ c.s :=
        fun a ha b hb => (hinvk ⟨a, ha⟩ ⟨b, hb⟩).1
      have hbd := fwRelaxK_bound hk hbt
      rw [hbd.2.1]
      exact ⟨by omega, hbd.1.trans hfr, hstep k hk t hinvk,
        fun a ha => (hbd.2.2.2 a ha).trans (hframe a ha)⟩)
    (n := c.s) (a := 0) (s := s1) ⟨Nat.zero_add _, rfl, hinv0, fun _ _ => rfl⟩
  dsimp only [floydWarshallProg]
  rw [clientState_bind, clientState_bind, clientState_pure]
  change let s' := (Memory.spec 0).clientState s1 (iterate fwRelaxK c c.s 0)
    s'.frontier = s.frontier ∧
      (∀ a, (a < c.distBase ∨ c.distBase + c.s * c.s ≤ a) → s'.mem a = s.mem a) ∧
      (∀ i j : Fin c.s,
        s'.mem (c.distBase + i.1 * c.s + j.1) ≤ c.s ∧
        (s'.mem (c.distBase + i.1 * c.s + j.1) < c.s ↔ H.Reachable i j) ∧
        (H.Reachable i j → s'.mem (c.distBase + i.1 * c.s + j.1) = H.dist i j))
  dsimp only
  have hfinal_inv : FWInv c.s ((Memory.spec 0).clientState s1 (iterate fwRelaxK c c.s 0)) := by
    have h0 := hall.2.2.1
    have hk : ((Memory.spec 0).clientResult s1 (iterate fwRelaxK c c.s 0)) = c.s := by
      have := hall.1; omega
    rwa [hk] at h0
  refine ⟨hall.2.1.trans hinit.1,
    fun a ha => (hall.2.2.2 a ha).trans (hinit.2.2 a ha), fun i j => ?_⟩
  obtain ⟨hle, hkw, hmin⟩ := hfinal_inv i j
  refine ⟨hle, ?_, ?_⟩
  · constructor
    · intro hlt
      obtain ⟨w, _, _⟩ := hkw hlt
      exact w.reachable
    · intro hr
      obtain ⟨p, hp, hlen⟩ := hr.exists_path_of_dist
      have hp_lt : p.length < c.s := by
        have hnodup := hp.support_nodup.length_le_card
        rw [Walk.length_support, Fintype.card_fin] at hnodup
        omega
      have hle_p := hmin p.length ⟨p, rfl, fun m _ _ => (p.getVert m).2⟩
      omega
  · intro hr
    obtain ⟨p, hp, hlen⟩ := hr.exists_path_of_dist
    have hp_lt : p.length < c.s := by
      have hnodup := hp.support_nodup.length_le_card
      rw [Walk.length_support, Fintype.card_fin] at hnodup
      omega
    have hle1 : ((Memory.spec 0).clientState s1 (iterate fwRelaxK c c.s 0)).mem
        (c.distBase + i.1 * c.s + j.1) ≤ H.dist i j := by
      rw [← hlen]
      exact hmin p.length ⟨p, rfl, fun m _ _ => (p.getVert m).2⟩
    rw [hlen] at hp_lt
    obtain ⟨w, hw, _⟩ := hkw (lt_of_le_of_lt hle1 hp_lt)
    have hle2 : H.dist i j ≤ w.length := SimpleGraph.dist_le w
    omega

/-- Compute eccentricity of vertex `v` from `dist[v, 0..s-1]`. -/
private def eccInner (d : (PathCtx × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let c := d.1.1
  let v := d.1.2
  let u := d.2.1
  let cur := d.2.2
  let dvu ← Memory.read (c.distBase + v * c.s + u)
  if cur < dvu then pure (u + 1, dvu) else pure (u + 1, cur)

/-- Outer loop computing `ecc[v]` for all `v`, tracking `(v, bestRad, bestCenter)`. -/
private def eccOuter (d : PathCtx × (ℕ × ℕ × ℕ)) : Memory.Prog (ℕ × ℕ × ℕ) := do
  let c := d.1
  let v := d.2.1
  let bestRad := d.2.2.1
  let bestCenter := d.2.2.2
  let res ← iterate eccInner (c, v) c.s (0, 0)
  let ev := res.2
  Memory.write (c.eccBase + v) ev
  if ev < bestRad then pure (v + 1, ev, v) else pure (v + 1, bestRad, bestCenter)

/-- Compute eccentricities `ecc[0..s-1]`, radius `ρ`, and a center `c₀` (returning `(ρ, c₀)`). -/
def eccRadProg (c : PathCtx) : Memory.Prog (ℕ × ℕ) := do
  let res ← iterate eccOuter c c.s (0, c.s, 0)
  pure (res.2.1, res.2.2)

private theorem eccInner_realizesBounded :
    RealizesBounded .exact eccInner (WordEncoding.encode (α := (PathCtx × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => PathCtxFits w d.1.1 ∧ d.1.2 < d.1.1.s ∧ d.2.1 < d.1.1.s) (fun _ _ => 0) := by
  unfold eccInner
  realize
  all_goals
    obtain ⟨⟨_, hfit⟩, hv, hu⟩ := h
    apply hfit.of_le
    have := d.1.1.layout_spec
    nlinarith

private theorem eccOuter_realizesBounded :
    RealizesBounded .exact eccOuter (WordEncoding.encode (α := PathCtx × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ))
      (fun w d _ => PathCtxFits w d.1 ∧ d.2.1 < d.1.s) (fun _ _ => 0) := by
  unfold eccOuter
  realize [eccInner_realizesBounded]
  · refine iterationSafe_of_stepInv _ _ w d
      (fun rem (p : ℕ × ℕ) _ => p.1 + rem = d.1.s ∧ PathCtxFits w d.1 ∧ d.2.1 < d.1.s)
      ?_ ⟨Nat.zero_add _, h.1, h.2⟩
    intro rem p _ ⟨hsum, hfit, hv⟩
    refine ⟨⟨hfit, hv, by dsimp only; omega⟩, ?_⟩
    dsimp only [eccInner]
    simp only [client_simps]
    split_ifs <;> simp only [client_simps] <;> exact ⟨by omega, hfit, hv⟩
  all_goals
    obtain ⟨⟨_, hfit⟩, hv⟩ := h
    apply hfit.of_le
    have := d.1.layout_spec
    nlinarith

/-- `eccRadProg` compiles to `Basis.exact` with frontier-bounded accesses. -/
theorem eccRadProg_realizesBounded :
    RealizesBounded .exact eccRadProg (WordEncoding.encode (α := PathCtx))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w c _ => PathCtxFits w c) (fun c _ => c.s) := by
  unfold eccRadProg
  realize [eccOuter_realizesBounded]
  · refine iterationSafe_of_stepInv _ _ w d
      (fun rem (p : ℕ × ℕ × ℕ) _ => p.1 + rem = d.s ∧ PathCtxFits w d) ?_ ⟨Nat.zero_add _, h⟩
    intro rem p t ⟨hsum, hfit⟩
    have hv : p.1 < d.s := by omega
    refine ⟨⟨hfit, hv⟩, ?_⟩
    have h1 : ((Memory.spec 0).clientResult t (eccOuter (d, p))).1 = p.1 + 1 := by
      dsimp only [eccOuter]
      rw [clientResult_bind, clientResult_bind]
      split_ifs <;> simp [client_simps]
    rw [h1]
    exact ⟨by omega, hfit⟩
  · simp [iterationWork_zero]

/-- Memory cost of `eccRadProg`: at most `c.s * c.s + c.s`. -/
theorem memoryCost_eccRadProg_le (c : PathCtx) (s : Memory.State) :
    memoryCost (eccRadProg c) s ≤ c.s * c.s + c.s := by
  have hin : ∀ (p : ℕ × ℕ) (v : ℕ) t, memoryCost (eccInner ((c, v), p)) t ≤ 1 := fun _ _ _ => by
    unfold eccInner
    refine memoryCost_read_bind_le fun _ _ => ?_
    split_ifs <;> exact (memoryCost_pure _ _).le
  have hout : ∀ (p : ℕ × ℕ × ℕ) t, memoryCost (eccOuter (c, p)) t ≤ c.s + 1 := fun p t => by
    unfold eccOuter
    refine (memoryCost_bind_le
      (memoryCost_iterate_le_of eccInner 1 (c, p.1) (fun a u => hin a p.1 u) c.s (0, 0) t)
      fun _ u => memoryCost_write_bind_le fun _ _ => by
        split_ifs <;> exact (memoryCost_pure _ _).le).trans ?_
    omega
  unfold eccRadProg
  exact (memoryCost_bind_le (memoryCost_iterate_le_of eccOuter (c.s + 1) c hout c.s (0, c.s, 0) s)
    fun _ t => (memoryCost_pure _ t).le).trans (by nlinarith)

/-- Valid history for `eccRadProg`. -/
theorem validHistory_eccRadProg {w : ℕ} {c : PathCtx} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hfr : c.wsBase + pathScratch c.s ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (eccRadProg c)) := by
  unfold eccRadProg
  refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
  refine validHistory_iterate_fst
    (Inv := fun t => Memory.WellFormed w t ∧ c.wsBase + pathScratch c.s ≤ t.frontier)
    c.s 0 (c.s, 0) (fun v hv p t ht => ⟨?_, ?_⟩) ⟨hwf, hfr⟩
  · unfold eccOuter
    have hinner_vh : (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate eccInner (c, v) c.s (0, 0))) := by
      refine validHistory_iterate_fst
        (Inv := fun u => Memory.WellFormed w u ∧ c.wsBase + pathScratch c.s ≤ u.frontier)
        c.s 0 0 (fun u hu cur st hst => ⟨?_, ?_⟩) ht
      · unfold eccInner
        dsimp only
        refine validHistory_read_bind (c.dist_lt_fr hst.2 (by omega) (by omega)) ?_
        exact validHistory_ite (fun _ => validHistory_pure _ _ _) (fun _ => validHistory_pure _ _ _)
      · unfold eccInner; rw [clientResult_bind_read]; split_ifs <;> rfl
    have hinner_st : (Memory.spec 0).clientState t (iterate eccInner (c, v) c.s (0, 0)) = t :=
      clientState_iterate_eq_of eccInner (c, v) (fun _ u => by
        unfold eccInner; rw [clientState_bind_read]; split_ifs <;> rfl) c.s (0, 0) t
    have hres_fit :
        Fits w ((Memory.spec 0).clientResult t (iterate eccInner (c, v) c.s (0, 0))).2 := by
      have hinv := iterate_invariant_of eccInner (c, v)
        (fun _ (q : ℕ × ℕ) u => u = t ∧ Fits w q.2)
        (fun _ q u ⟨hu, hq⟩ => by
          subst hu
          unfold eccInner
          dsimp only
          rw [clientState_bind_read, clientResult_bind_read]
          split_ifs
          · rw [clientState_pure, clientResult_pure]; exact ⟨rfl, ht.1.2 _⟩
          · rw [clientState_pure, clientResult_pure]; exact ⟨rfl, hq⟩)
        (n := c.s) (a := (0, 0)) (s := t) ⟨rfl, fits_zero w⟩
      exact hinv.2
    refine validHistory_bind_step hinner_vh ?_
    rw [clientState_width, clientResult_width, hinner_st]
    dsimp only
    refine validHistory_write_bind (c.ecc_lt_fr ht.2 (by omega)) hres_fit ?_
    exact validHistory_ite (fun _ => validHistory_pure _ _ _) (fun _ => validHistory_pure _ _ _)
  · unfold eccOuter
    rw [clientResult_bind, clientResult_bind]
    split_ifs <;> rfl

/-- Exact specification of `eccRadProg`: on a connected graph `H` whose distances sit in
`c.distBase`, `eccRadProg` writes `ecc[v] = graphEccent H v` at `c.eccBase + v` and returns
`(graphRadius H, c₀)` with `graphEccent H c₀ = graphRadius H`, preserving all cells outside
`[c.eccBase, c.eccBase + c.s)`. -/
theorem eccRadProg_spec {c : PathCtx} (H : SimpleGraph (Fin c.s)) (hH : H.Connected)
    {s : Memory.State}
    (hdist : ∀ u v : Fin c.s, s.mem (c.distBase + u.1 * c.s + v.1) = H.dist u v) :
    let s' := (Memory.spec 0).clientState s (eccRadProg c)
    let res := (Memory.spec 0).clientResult s (eccRadProg c)
    s'.frontier = s.frontier ∧
      (∀ v : Fin c.s, s'.mem (c.eccBase + v.1) = graphEccent H v) ∧
      res.1 = graphRadius H ∧
      ∃ hc₀ : res.2 < c.s, graphEccent H ⟨res.2, hc₀⟩ = graphRadius H ∧
      (∀ a, (a < c.eccBase ∨ c.eccBase + c.s ≤ a) → s'.mem a = s.mem a) := by
  have hs_pos : 0 < c.s := by
    obtain ⟨v₀⟩ := hH.nonempty
    exact Nat.pos_of_ne_zero fun h => Fin.elim0 (h ▸ v₀)
  have hinner_spec : ∀ (v : Fin c.s) (t : Memory.State),
      (∀ a b : Fin c.s, t.mem (c.distBase + a.1 * c.s + b.1) = H.dist a b) →
      (Memory.spec 0).clientState t (iterate eccInner (c, v.1) c.s (0, 0)) = t ∧
      ((Memory.spec 0).clientResult t (iterate eccInner (c, v.1) c.s (0, 0))).2 =
        graphEccent H v := by
    intro v t hdt
    have hst := clientState_iterate_eq_of eccInner (c, v.1) (fun _ u => by
      unfold eccInner; rw [clientState_bind_read]; split_ifs <;> rfl) c.s (0, 0) t
    have hinv := iterate_invariant_of eccInner (c, v.1)
      (fun rem (q : ℕ × ℕ) u => u = t ∧ q.1 + rem = c.s ∧
        (∀ x : Fin c.s, x.1 < q.1 → H.dist v x ≤ q.2) ∧
        (q.2 = 0 ∨ ∃ x : Fin c.s, x.1 < q.1 ∧ H.dist v x = q.2))
      (fun rem q u ⟨hu, hsum, hle, hex⟩ => by
        subst hu
        have hq : q.1 < c.s := by omega
        dsimp only [eccInner]
        simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
          client_simps, hdt v ⟨q.1, hq⟩]
        split_ifs with hlt <;> simp only [StateTransitionSpec.runClient_pure']
        · refine ⟨trivial, by omega, fun x hx => ?_, Or.inr ⟨⟨q.1, hq⟩, by simp, rfl⟩⟩
          rcases eq_or_ne x.1 q.1 with heq | hne
          · have : x = ⟨q.1, hq⟩ := Fin.ext heq; rw [this]
          · exact (hle x (by omega)).trans (Nat.le_of_lt hlt)
        · refine ⟨trivial, by omega, fun x hx => ?_, ?_⟩
          · rcases eq_or_ne x.1 q.1 with heq | hne
            · have : x = ⟨q.1, hq⟩ := Fin.ext heq; rw [this]; omega
            · exact hle x (by omega)
          · rcases hex with h0 | ⟨x, hx1, hx2⟩
            · exact Or.inl h0
            · exact Or.inr ⟨x, by omega, hx2⟩)
      (n := c.s) (a := (0, 0)) (s := t)
      ⟨rfl, Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _), Or.inl rfl⟩
    refine ⟨hst, ?_⟩
    set e := ((Memory.spec 0).clientResult t (iterate eccInner (c, v.1) c.s (0, 0))).2
    have hle_all : ∀ x : Fin c.s, H.dist v x ≤ e := fun x => hinv.2.2.1 x (by omega)
    have he_le_ecc : e ≤ graphEccent H v := by
      rcases hinv.2.2.2 with h0 | ⟨x, _, hx⟩
      · omega
      · rw [← hx]; exact dist_le_graphEccent hH v x
    have hecc_le_e : graphEccent H v ≤ e := by
      have h1 : (graphEccent H v : ℕ∞) ≤ (e : ℕ∞) := by
        rw [coe_graphEccent hH v, SimpleGraph.eccent]
        refine iSup_le fun x => ?_
        rw [← (hH v x).coe_dist_eq_edist]
        exact Nat.cast_le.mpr (hle_all x)
      exact Nat.cast_le.mp h1
    omega
  have houter := iterate_invariant_of eccOuter c
    (fun rem (p : ℕ × ℕ × ℕ) t => p.1 + rem = c.s ∧ t.frontier = s.frontier ∧
      (∀ v : Fin c.s, v.1 < p.1 → t.mem (c.eccBase + v.1) = graphEccent H v) ∧
      (∀ v : Fin c.s, v.1 < p.1 → p.2.1 ≤ graphEccent H v) ∧
      (p.1 = 0 ∧ p.2.1 = c.s ∨ (∃ hc : p.2.2 < c.s, p.2.1 = graphEccent H ⟨p.2.2, hc⟩)) ∧
      (∀ a, (a < c.eccBase ∨ c.eccBase + p.1 ≤ a) → t.mem a = s.mem a))
    (fun rem p t ⟨hsum, hfr, hecc, hmin, hex, hframe⟩ => by
      have hv : p.1 < c.s := by omega
      have hdt : ∀ a b : Fin c.s, t.mem (c.distBase + a.1 * c.s + b.1) = H.dist a b := fun a b => by
        have hlt : a.1 * c.s + b.1 < c.s * c.s := List.mul_add_lt_sq a.2 b.2
        rw [hframe _ (Or.inl (by have := c.layout_spec; omega))]
        exact hdist a b
      obtain ⟨hst, hres⟩ := hinner_spec ⟨p.1, hv⟩ t hdt
      dsimp only [eccOuter]
      rw [clientState_bind, clientResult_bind, hst, hres, clientState_bind_write,
        clientResult_bind_write]
      have hlt_s : graphEccent H ⟨p.1, hv⟩ < c.s :=
        lt_of_le_of_lt (graphEccent_le_diam hH _) (by simpa using diam_lt_card hH)
      split_ifs with hlt
      · simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
          StateTransitionSpec.runClient_pure']
        refine ⟨by omega, hfr, fun u hu => ?_, fun u hu => ?_, Or.inr ⟨hv, trivial⟩, fun a ha => ?_⟩
        · rcases eq_or_ne u.1 p.1 with heq | hne
          · rw [heq, Function.update_self]; congr 1; exact Fin.ext heq.symm
          · rw [Function.update_of_ne (by omega)]; exact hecc u (by omega)
        · rcases eq_or_ne u.1 p.1 with heq | hne
          · have : u = ⟨p.1, hv⟩ := Fin.ext heq; rw [this]
          · exact le_trans (Nat.le_of_lt hlt) (hmin u (by omega))
        · rw [Function.update_of_ne (by omega)]; exact hframe a (by omega)
      · simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
          StateTransitionSpec.runClient_pure']
        have hex' : ∃ hc : p.2.2 < c.s, p.2.1 = graphEccent H ⟨p.2.2, hc⟩ := by
          rcases hex with ⟨_, hp2⟩ | h
          · omega
          · exact h
        refine ⟨by omega, hfr, fun u hu => ?_, fun u hu => ?_, Or.inr hex', fun a ha => ?_⟩
        · rcases eq_or_ne u.1 p.1 with heq | hne
          · rw [heq, Function.update_self]; congr 1; exact Fin.ext heq.symm
          · rw [Function.update_of_ne (by omega)]; exact hecc u (by omega)
        · rcases eq_or_ne u.1 p.1 with heq | hne
          · have : u = ⟨p.1, hv⟩ := Fin.ext heq; rw [this]; omega
          · exact hmin u (by omega)
        · rw [Function.update_of_ne (by omega)]; exact hframe a (by omega))
    (n := c.s) (a := (0, c.s, 0)) (s := s)
    ⟨Nat.zero_add _, rfl, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _), Or.inl ⟨rfl, rfl⟩, fun _ _ => rfl⟩
  dsimp only [eccRadProg]
  rw [clientState_bind, clientState_pure, clientResult_bind, clientResult_pure]
  obtain ⟨hsum, hfr, hecc, hmin, hex, hframe⟩ := houter
  have hhex :
      ∃ hc : ((Memory.spec 0).clientResult s (iterate eccOuter c c.s (0, c.s, 0))).2.2 < c.s,
      ((Memory.spec 0).clientResult s (iterate eccOuter c c.s (0, c.s, 0))).2.1 =
        graphEccent H ⟨_, hc⟩ := by
    rcases hex with ⟨h0, _⟩ | h
    · omega
    · exact h
  obtain ⟨hc₀, heq₀⟩ := hhex
  obtain ⟨c_opt, hc_opt⟩ := exists_center_graphEccent_eq_radius hH
  have hle1 : ((Memory.spec 0).clientResult s (iterate eccOuter c c.s (0, c.s, 0))).2.1 ≤
      graphRadius H := by
    rw [← hc_opt]
    exact hmin c_opt (by omega)
  have hle2 : graphRadius H ≤
      ((Memory.spec 0).clientResult s (iterate eccOuter c c.s (0, c.s, 0))).2.1 := by
    rw [heq₀]
    exact graphRadius_le_graphEccent hH ⟨_, hc₀⟩
  have hrad_eq : ((Memory.spec 0).clientResult s (iterate eccOuter c c.s (0, c.s, 0))).2.1 =
      graphRadius H := by omega
  refine ⟨hfr, fun v => hecc v (by omega), hrad_eq, hc₀, heq₀.symm.trans hrad_eq,
    fun a ha => hframe a (by omega)⟩

end FloydWarshallAndRadius

end Papers.arxiv_2605_20526
