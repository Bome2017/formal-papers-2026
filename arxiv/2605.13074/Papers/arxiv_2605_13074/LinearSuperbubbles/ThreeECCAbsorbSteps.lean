module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Schmidt, Juha Harviainen,
   Corentin Moumard, Aleksandr Politov, Francisco Sena, Alexandru I. Tomescu, "Computing
   Ultrabubbles in Linear Time by Reduction to Weak Superbubbles in the Double Covering Graph",
   arXiv:2605.13074, https://arxiv.org/abs/2605.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13074.LinearSuperbubbles.ThreeECCListSteps
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Inner-Loop Word-RAM Subprograms for Tsin's 3-ECC Pass

Implements and certifies the first three inner-loop `Memory.Prog` subprograms used by each
reverse-preorder
vertex step of Tsin's 3-edge-connected components algorithm (`ThreeECCProg.lean`):

1. `absorbListProg`: absorbs an entire linked list `Q` into `w` in `≤ 3 * Q.length` ops.
2. `absorbPrefixProg`: absorbs the maximal prefix `pref` of `P` whose subtrees contain `x` in
   `≤ 5 * pref.length + 2` ops.
3. `tsinUpBackProg`: scans `upBack w` to compute `low1` in `≤ 2 * |upBack w|` ops.

## Main definitions

* `Papers.«arxiv-2605.13074».absorbListProg`, `Papers.«arxiv-2605.13074».absorbPrefixProg`:
  linked-list absorption subprograms.
* `Papers.«arxiv-2605.13074».tsinUpBackProg`: upward back-edge lowpoint scan.

## Main results

* `Papers.«arxiv-2605.13074».absorbList_spec`, `Papers.«arxiv-2605.13074».absorbPrefix_spec`,
  `Papers.«arxiv-2605.13074».tsinUpBack_spec`: exact functional, framing, amortized-cost, and
  `ValidHistory` certificates.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

/-! ### Subprogram 1: `absorbListProg` (`O(|Q|)`) -/

/-- Single linked-list step absorbing a vertex into the current 3-ECC list. -/
def absorbListStep : ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (((curDegB, dsuParB), (nextB, w, _n)), (cur, deg)) => do
    let d ← Memory.read (curDegB + cur)
    Memory.write (dsuParB + cur) w
    let nxt ← Memory.read (nextB + cur)
    pure (nxt, deg + d - 2)

/-- Realization precondition for `absorbListStep`. -/
@[expose] def absorbListSafe (wBit : ℕ)
    (d : ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let (((curDegB, dsuParB), (nextB, _w, _n)), (cur, deg)) := d
  let dc := s.mem (curDegB + cur)
  Fits wBit (curDegB + cur) ∧ Fits wBit (dsuParB + cur) ∧ Fits wBit (nextB + cur) ∧
  Fits wBit (deg + dc) ∧ 2 ≤ deg + dc

theorem absorbListStep_realizes :
    Realizes .exact absorbListStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) absorbListSafe (fun _ _ => 0) := by
  unfold absorbListStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨cdB, dpB⟩, ⟨nxB, wv, n⟩⟩, ⟨cur, deg⟩⟩
    dsimp only [absorbListSafe] at h ⊢
    first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2.1 | exact h.2.2.2.2)

theorem memoryCost_absorbListStep_le (x : ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) (s : Memory.State) :
    1 ≤ memoryCost (absorbListStep x) s ∧ memoryCost (absorbListStep x) s ≤ 3 := by
  rcases x with ⟨⟨⟨cdB, dpB⟩, ⟨nxB, wv, n⟩⟩, ⟨cur, deg⟩⟩
  unfold absorbListStep
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_write, clientState_write,
    memoryCost_bind', memoryCost_read, memoryCost_pure]; omega

/-- Iterated pass absorbing all vertices of a 3-ECC linked list. -/
@[expose] def absorbListProg : ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (env, st0) =>
    boundedWhile (fun e (p : ℕ × ℕ) => p.1 < e.2.2.2) absorbListStep env env.2.2.2 st0

theorem absorbListProg_realizes :
    Realizes .exact absorbListProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun wBit d s =>
        whileSafe (fun e (p : ℕ × ℕ) => p.1 < e.2.2.2) absorbListStep absorbListSafe
          wBit d.1 d.1.2.2.2 d.2 s)
      (fun _ _ => 0) := by
  unfold absorbListProg
  have hpos : ∀ x s, 1 ≤ memoryCost (absorbListStep x) s := fun x s =>
    (memoryCost_absorbListStep_le x s).1
  realize [absorbListStep_realizes, hpos]
  intro _
  rcases d with ⟨⟨⟨a, b⟩, ⟨c, d1, d2⟩⟩, st0⟩
  exact whileSafe_mono (s₁ := absorbListSafe)
    (fun _ _ hs => by dsimp only at hs ⊢; exact hs) h

theorem absorbList_spec {U : MultiGraph} {wBit curDegB dsuParB nextB : ℕ}
    (hdc : curDegB + U.n ≤ dsuParB ∨ dsuParB + U.n ≤ curDegB)
    (hdn : nextB + U.n ≤ dsuParB ∨ dsuParB + U.n ≤ nextB)
    (hfit_arr : Fits wBit (max (max (curDegB + U.n) (dsuParB + U.n)) (nextB + U.n) + 1))
    {s : Memory.State}
    (hfr_c : curDegB + U.n ≤ s.frontier) (hfr_d : dsuParB + U.n ≤ s.frontier)
    (hfr_n : nextB + U.n ≤ s.frontier)
    {w : Fin U.n} {curDeg : Fin U.n → ℕ} {deg : ℕ} {par : Fin U.n → Fin U.n}
    {head : ℕ} {Q : List (Fin U.n)}
    (hQ_nd : Q.Nodup) (hQ_ge : ∀ v ∈ Q, 2 ≤ curDeg v)
    (hfit_deg : Fits wBit (deg + (Q.map curDeg).sum + 2))
    (hcd : ∀ v ∈ Q, s.mem (curDegB + v.val) = curDeg v)
    (hlist : ListAt s.mem nextB U.n head Q)
    (hdsu : ∀ x : Fin U.n, s.mem (dsuParB + x.val) = (par x).val) :
    let env := ((curDegB, dsuParB), (nextB, w.val, U.n))
    let prog := absorbListProg (env, (head, deg))
    let res := tsinAbsorbList w curDeg (deg, par) Q
    let tEnd := (Memory.spec 0).clientState s prog
    whileSafe (fun e (p : ℕ × ℕ) => p.1 < e.2.2.2) absorbListStep absorbListSafe
      wBit env U.n (head, deg) s ∧
    (Memory.spec wBit).ValidHistory s ((Memory.spec wBit).clientHistory s prog) ∧
    memoryCost prog s ≤ 3 * Q.length ∧
    (Memory.spec 0).clientResult s prog = (U.n, res.1) ∧
    tEnd.frontier = s.frontier ∧
    (∀ x : Fin U.n, tEnd.mem (dsuParB + x.val) = (res.2 x).val) ∧
    (∀ a, a < dsuParB ∨ dsuParB + U.n ≤ a → tEnd.mem a = s.mem a) := by
  let env := ((curDegB, dsuParB), (nextB, w.val, U.n))
  have hQ_len : Q.length ≤ U.n := by
    have := List.toFinset_card_of_nodup hQ_nd
    have h2 : Q.toFinset.card ≤ U.n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ Q.toFinset
    omega
  have hgo : ∀ (fuel : ℕ) (L : List (Fin U.n)) (hd dg : ℕ) (pr : Fin U.n → Fin U.n)
      (t : Memory.State),
      L.length ≤ fuel → t.frontier = s.frontier →
      (∀ v ∈ L, 2 ≤ curDeg v) →
      Fits wBit (dg + (L.map curDeg).sum + 2) →
      (∀ v ∈ L, t.mem (curDegB + v.val) = curDeg v) →
      ListAt t.mem nextB U.n hd L →
      (∀ x : Fin U.n, t.mem (dsuParB + x.val) = (pr x).val) →
      (∀ a, a < dsuParB ∨ dsuParB + U.n ≤ a → t.mem a = s.mem a) →
      let prog := boundedWhile (fun e (p : ℕ × ℕ) => p.1 < e.2.2.2) absorbListStep env fuel (hd, dg)
      let res := tsinAbsorbList w curDeg (dg, pr) L
      let tEnd := (Memory.spec 0).clientState t prog
      whileSafe (fun e (p : ℕ × ℕ) => p.1 < e.2.2.2) absorbListStep absorbListSafe
        wBit env fuel (hd, dg) t ∧
      (Memory.spec wBit).ValidHistory t ((Memory.spec wBit).clientHistory t prog) ∧
      memoryCost prog t ≤ 3 * L.length ∧
      (Memory.spec 0).clientResult t prog = (U.n, res.1) ∧
      tEnd.frontier = s.frontier ∧
      (∀ x : Fin U.n, tEnd.mem (dsuParB + x.val) = (res.2 x).val) ∧
      (∀ a, a < dsuParB ∨ dsuParB + U.n ≤ a → tEnd.mem a = s.mem a) := by
    intro fuel
    induction fuel with
    | zero =>
      intro L hd dg pr t hlen hfr_t _ _ _ hls hdsu_t hout_t
      cases L with
      | nil =>
        have hhd : hd = U.n := hls
        subst hhd
        refine ⟨by unfold whileSafe; dsimp only [env]; omega,
          by unfold boundedWhile; exact validHistory_pure _ _ _,
          by unfold boundedWhile; simp [memoryCost_pure],
          by unfold boundedWhile; rw [clientResult_pure]; rfl,
          by unfold boundedWhile; rw [clientState_pure]; exact hfr_t,
          fun x => by unfold boundedWhile; rw [clientState_pure]; exact hdsu_t x,
          fun a ha => by unfold boundedWhile; rw [clientState_pure]; exact hout_t a ha⟩
      | cons _ _ => simp at hlen
    | succ fuel ih =>
      intro L hd dg pr t hlen hfr_t hge hfd hcd_t hls hdsu_t hout_t
      cases L with
      | nil =>
        have hhd : hd = U.n := hls
        subst hhd
        have hlt_f : ¬U.n < U.n := Nat.lt_irrefl _
        have hpeq : boundedWhile (fun e (p : ℕ × ℕ) => p.1 < e.2.2.2) absorbListStep env
            (fuel + 1) (U.n, dg) = pure (U.n, dg) := by
          unfold boundedWhile; exact ite_eq_right hlt_f
        refine ⟨by unfold whileSafe; dsimp only [env]; rw [ite_eq_right hlt_f]; trivial,
          by rw [hpeq]; exact validHistory_pure _ _ _,
          by rw [hpeq, memoryCost_pure]; omega,
          by rw [hpeq, clientResult_pure]; rfl,
          by rw [hpeq, clientState_pure]; exact hfr_t,
          fun x => by rw [hpeq, clientState_pure]; exact hdsu_t x,
          fun a ha => by rw [hpeq, clientState_pure]; exact hout_t a ha⟩
      | cons v rest =>
        obtain ⟨rfl, hls_rest⟩ := hls
        have hv_lt : v.val < U.n := v.isLt
        have hv_ge : 2 ≤ curDeg v := hge v List.mem_cons_self
        have hcd_v : t.mem (curDegB + v.val) = curDeg v := hcd_t v List.mem_cons_self
        set nxt := t.mem (nextB + v.val)
        set t1 : Memory.State := ⟨Function.update t.mem (dsuParB + v.val) w.val, t.frontier⟩
        have hnx_eq : t1.mem (nextB + v.val) = nxt := by
          dsimp only [t1, nxt]; rw [Function.update_of_ne (by rcases hdn with h | h <;> omega)]
        have hres1 : (Memory.spec 0).clientResult t (absorbListStep (env, (v.val, dg))) =
            (nxt, dg + curDeg v - 2) := by
          unfold absorbListStep
          rw [clientResult_bind_read, hcd_v, clientResult_bind_write, clientResult_bind_read]
          dsimp only; rw [Function.update_of_ne (by rcases hdn with h | h <;> omega),
            clientResult_pure]
        have hst1 : (Memory.spec 0).clientState t (absorbListStep (env, (v.val, dg))) = t1 := by
          unfold absorbListStep
          rw [clientState_bind_read, hcd_v, clientState_bind_write, clientState_bind_read,
            clientState_pure]
        have hvh1 : (Memory.spec wBit).ValidHistory t
            ((Memory.spec wBit).clientHistory t (absorbListStep (env, (v.val, dg)))) := by
          unfold absorbListStep
          refine validHistory_read_bind (by omega) ?_
          rw [hcd_v]
          refine validHistory_write_bind (by omega)
            (hfit_arr.of_le (by have := w.isLt; omega)) ?_
          refine validHistory_read_bind (by dsimp only; omega) ?_
          exact validHistory_pure _ _ _
        have hmc1 : memoryCost (absorbListStep (env, (v.val, dg))) t ≤ 3 :=
          (memoryCost_absorbListStep_le _ _).2
        have hsafe1 : absorbListSafe wBit (env, (v.val, dg)) t := by
          dsimp only [absorbListSafe, env]; rw [hcd_v]
          exact ⟨hfit_arr.of_le (by omega), hfit_arr.of_le (by omega), hfit_arr.of_le (by omega),
            hfd.of_le (by simp; omega), by omega⟩
        have hfd1 : Fits wBit (dg + curDeg v - 2 + (rest.map curDeg).sum + 2) :=
          hfd.of_le (by simp; omega)
        have hcd1 : ∀ u ∈ rest, t1.mem (curDegB + u.val) = curDeg u := fun u hu => by
          dsimp only [t1]
          rw [Function.update_of_ne (by have := u.isLt; rcases hdc with h | h <;> omega)]
          exact hcd_t u (List.mem_cons_of_mem _ hu)
        have hls1 : ListAt t1.mem nextB U.n nxt rest :=
          (listAt_congr fun u _ => by
            dsimp only [t1]
            rw [Function.update_of_ne (by have := u.isLt; rcases hdn with h | h <;> omega)]).mpr
            hls_rest
        have hdsu1 : ∀ x : Fin U.n, t1.mem (dsuParB + x.val) = (Function.update pr v w x).val := by
          intro x; dsimp only [t1]
          by_cases hxv : x = v
          · subst hxv; rw [Function.update_self, Function.update_self]
          · rw [Function.update_of_ne (fun h => hxv (Fin.ext (by omega))),
              Function.update_of_ne hxv]; exact hdsu_t x
        have hout1 : ∀ a, a < dsuParB ∨ dsuParB + U.n ≤ a → t1.mem a = s.mem a := fun a ha => by
          dsimp only [t1]
          rw [Function.update_of_ne (by rcases ha with h | h <;> omega)]
          exact hout_t a ha
        have hbw := boundedWhile_succ_true (cond := fun e (p : ℕ × ℕ) => p.1 < e.2.2.2)
          (body := absorbListStep) (g := env) (n := fuel) (a := (v.val, dg)) hv_lt
        have hih := ih rest nxt (dg + curDeg v - 2) (Function.update pr v w) t1
          (by simp at hlen; omega) hfr_t (fun u hu => hge u (List.mem_cons_of_mem _ hu))
          hfd1 hcd1 hls1 hdsu1 hout1
        refine ⟨by unfold whileSafe; dsimp only [env]; rw [ite_eq_left hv_lt]
                   exact ⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
          by rw [hbw]; exact validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
          by rw [hbw, memoryCost_bind', hres1, hst1]; have := hih.2.2.1; simp; omega,
          by rw [hbw, clientResult_bind, hres1, hst1]
             simpa [tsinAbsorbList_eq, List.foldl_cons] using hih.2.2.2.1,
          by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
          fun x => by rw [hbw, clientState_bind, hres1, hst1]
                      simpa [tsinAbsorbList_eq, List.foldl_cons] using hih.2.2.2.2.2.1 x,
          fun a ha => by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.2 a ha⟩
  exact hgo U.n Q head deg par s hQ_len rfl hQ_ge hfit_deg hcd hlist hdsu (fun _ _ => rfl)

/-! ### Subprogram 2: `absorbPrefixProg` (`O(|pref| + 1)`) -/

/-- Single step absorbing path-prefix nodes along Tsin's absorb-eject path. -/
def absorbPrefixStep :
    (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ × ℕ) → Memory.Prog (ℕ × ℕ × ℕ)
  | ((((tinB, toutB), (curDegB, dsuParB)), ((nextB, w), (tx, n))), (cur, deg, _go)) => do
    let tc ← Memory.read (tinB + cur)
    let toc ← Memory.read (toutB + cur)
    if tc ≤ tx then
      if tx < toc then
        let d ← Memory.read (curDegB + cur)
        Memory.write (dsuParB + cur) w
        let nxt ← Memory.read (nextB + cur)
        if nxt < n then
          pure (nxt, deg + d - 2, 1)
        else
          pure (nxt, deg + d - 2, 0)
      else
        pure (cur, deg, 0)
    else
      pure (cur, deg, 0)

/-- Realization precondition for `absorbPrefixStep`. -/
@[expose] def absorbPrefixSafe (wBit : ℕ)
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ × ℕ)) (s : Memory.State) : Prop :=
  let ((((tinB, toutB), (curDegB, dsuParB)), ((nextB, _w), (_tx, _n))), (cur, deg, _go)) := d
  let dc := s.mem (curDegB + cur)
  Fits wBit (tinB + cur) ∧ Fits wBit (toutB + cur) ∧ Fits wBit (curDegB + cur) ∧
  Fits wBit (dsuParB + cur) ∧ Fits wBit (nextB + cur) ∧ Fits wBit (deg + dc) ∧ 2 ≤ deg + dc

theorem absorbPrefixStep_realizes :
    Realizes .exact absorbPrefixStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ)) absorbPrefixSafe (fun _ _ => 0) := by
  unfold absorbPrefixStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨⟨tiB, toB⟩, ⟨cdB, dpB⟩⟩, ⟨⟨nxB, wv⟩, ⟨tx, n⟩⟩⟩, ⟨cur, deg, go⟩⟩
    dsimp only [absorbPrefixSafe] at h ⊢
    first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2.1
          | exact h.2.2.2.2.1 | exact h.2.2.2.2.2.1
          | exact h.2.2.2.2.2.1.of_le (by have := h.2.2.2.2.2.2; omega)
          | exact h.2.2.2.2.2.2)

theorem memoryCost_absorbPrefixStep_le
    (x : (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ × ℕ)) (s : Memory.State) :
    2 ≤ memoryCost (absorbPrefixStep x) s ∧ memoryCost (absorbPrefixStep x) s ≤ 5 := by
  rcases x with ⟨⟨⟨⟨tiB, toB⟩, ⟨cdB, dpB⟩⟩, ⟨⟨nxB, wv⟩, ⟨tx, n⟩⟩⟩, ⟨cur, deg, go⟩⟩
  unfold absorbPrefixStep
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
  split_ifs
  · rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
    split_ifs <;> (rw [memoryCost_pure]; omega)
  · rw [memoryCost_pure]; omega
  · rw [memoryCost_pure]; omega

/-- Iterated pass absorbing a prefix of Tsin's active path. -/
@[expose] def absorbPrefixProg :
    (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (env, (head, deg)) => do
    if head < env.2.2.2 then
      let r ← boundedWhile (fun _ (p : ℕ × ℕ × ℕ) => p.2.2 = 1) absorbPrefixStep
        env env.2.2.2 (head, deg, 1)
      pure (r.1, r.2.1)
    else
      pure (head, deg)

/-- Realization precondition for `absorbPrefixProg`. -/
@[expose] def absorbPrefixProgSafe (wBit : ℕ)
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  d.2.1 < d.1.2.2.2 →
    Fits wBit 1 ∧
    whileSafe (fun _ (p : ℕ × ℕ × ℕ) => p.2.2 = 1) absorbPrefixStep absorbPrefixSafe
      wBit d.1 d.1.2.2.2 (d.2.1, d.2.2, 1) s

theorem absorbPrefixProg_realizes :
    Realizes .exact absorbPrefixProg
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) absorbPrefixProgSafe (fun _ _ => 0) := by
  unfold absorbPrefixProg
  have hpos : ∀ x s, 1 ≤ memoryCost (absorbPrefixStep x) s := fun x s =>
    le_trans (by omega) (memoryCost_absorbPrefixStep_le x s).1
  realize [absorbPrefixStep_realizes, hpos]
  · rcases d with ⟨⟨⟨⟨tiB, toB⟩, ⟨cdB, dpB⟩⟩, ⟨⟨nxB, wv⟩, ⟨tx, n⟩⟩⟩, ⟨hd, dg⟩⟩
    dsimp only [absorbPrefixProgSafe] at h hc ⊢
    exact (h hc).1
  · intro _
    rcases d with ⟨⟨⟨⟨tiB, toB⟩, ⟨cdB, dpB⟩⟩, ⟨⟨nxB, wv⟩, ⟨tx, n⟩⟩⟩, ⟨hd, dg⟩⟩
    dsimp only [absorbPrefixProgSafe] at h hc ⊢
    exact whileSafe_mono (s₁ := absorbPrefixSafe)
      (fun _ _ hs => by dsimp only at hs ⊢; exact hs) (h hc).2

theorem absorbPrefix_spec {U : MultiGraph} {T : DFSTree U}
    {wBit tinB toutB curDegB dsuParB nextB : ℕ}
    (hdti : tinB + U.n ≤ dsuParB ∨ dsuParB + U.n ≤ tinB)
    (hdto : toutB + U.n ≤ dsuParB ∨ dsuParB + U.n ≤ toutB)
    (hdc : curDegB + U.n ≤ dsuParB ∨ dsuParB + U.n ≤ curDegB)
    (hdn : nextB + U.n ≤ dsuParB ∨ dsuParB + U.n ≤ nextB)
    (hfit_arr : Fits wBit (max (max (max (tinB + U.n) (toutB + U.n))
      (max (curDegB + U.n) (dsuParB + U.n))) (nextB + U.n) + 1))
    {s : Memory.State}
    (hfr_ti : tinB + U.n ≤ s.frontier) (hfr_to : toutB + U.n ≤ s.frontier)
    (hfr_c : curDegB + U.n ≤ s.frontier) (hfr_d : dsuParB + U.n ≤ s.frontier)
    (hfr_n : nextB + U.n ≤ s.frontier)
    {w x : Fin U.n} {curDeg : Fin U.n → ℕ} {deg : ℕ} {par : Fin U.n → Fin U.n}
    {head : ℕ} {P : List (Fin U.n)}
    (hP_nd : P.Nodup) (hP_ge : ∀ v ∈ P, 2 ≤ curDeg v)
    (hfit_deg : Fits wBit (deg + (P.map curDeg).sum + 2))
    (htin : ∀ v : Fin U.n, s.mem (tinB + v.val) = T.tin v)
    (htout : ∀ v : Fin U.n, s.mem (toutB + v.val) = T.tout v)
    (hcd : ∀ v ∈ P, s.mem (curDegB + v.val) = curDeg v)
    (hlist : ListAt s.mem nextB U.n head P)
    (hdsu : ∀ y : Fin U.n, s.mem (dsuParB + y.val) = (par y).val) :
    let env := (((tinB, toutB), (curDegB, dsuParB)), ((nextB, w.val), (T.tin x, U.n)))
    let prog := absorbPrefixProg (env, (head, deg))
    let res := tsinAbsorbPrefix T w x curDeg deg P par
    let head' := match res.2.1 with | [] => U.n | v :: _ => v.val
    let tEnd := (Memory.spec 0).clientState s prog
    absorbPrefixProgSafe wBit (env, (head, deg)) s ∧
    (Memory.spec wBit).ValidHistory s ((Memory.spec wBit).clientHistory s prog) ∧
    memoryCost prog s ≤ 5 * (P.length - res.2.1.length) + 2 ∧
    (Memory.spec 0).clientResult s prog = (head', res.1) ∧
    tEnd.frontier = s.frontier ∧
    ListAt tEnd.mem nextB U.n head' res.2.1 ∧
    (∀ y : Fin U.n, tEnd.mem (dsuParB + y.val) = (res.2.2 y).val) ∧
    (∀ a, a < dsuParB ∨ dsuParB + U.n ≤ a → tEnd.mem a = s.mem a) := by
  let env := (((tinB, toutB), (curDegB, dsuParB)), ((nextB, w.val), (T.tin x, U.n)))
  have hP_len : P.length ≤ U.n := by
    have := List.toFinset_card_of_nodup hP_nd
    have h2 : P.toFinset.card ≤ U.n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ P.toFinset
    omega
  have hrem_le : ∀ (L : List (Fin U.n)) (dg : ℕ) (pr : Fin U.n → Fin U.n),
      (tsinAbsorbPrefix T w x curDeg dg L pr).2.1.length ≤ L.length := by
    intro L
    induction L with
    | nil => intro _ _; simp [tsinAbsorbPrefix_nil]
    | cons v rest ih =>
      intro dg pr; rw [tsinAbsorbPrefix_cons]
      split_ifs
      · exact le_trans (ih _ _) (Nat.le_succ _)
      · exact le_rfl
  have hgo : ∀ (fuel : ℕ) (L : List (Fin U.n)) (hd dg : ℕ) (pr : Fin U.n → Fin U.n)
      (t : Memory.State),
      L ≠ [] → L.length ≤ fuel → t.frontier = s.frontier →
      (∀ v ∈ L, 2 ≤ curDeg v) →
      Fits wBit (dg + (L.map curDeg).sum + 2) →
      (∀ v : Fin U.n, t.mem (tinB + v.val) = T.tin v) →
      (∀ v : Fin U.n, t.mem (toutB + v.val) = T.tout v) →
      (∀ v ∈ L, t.mem (curDegB + v.val) = curDeg v) →
      ListAt t.mem nextB U.n hd L →
      (∀ y : Fin U.n, t.mem (dsuParB + y.val) = (pr y).val) →
      (∀ a, a < dsuParB ∨ dsuParB + U.n ≤ a → t.mem a = s.mem a) →
      let prog := boundedWhile (fun _ (p : ℕ × ℕ × ℕ) => p.2.2 = 1) absorbPrefixStep
        env fuel (hd, dg, 1)
      let res := tsinAbsorbPrefix T w x curDeg dg L pr
      let head' := match res.2.1 with | [] => U.n | v :: _ => v.val
      let tEnd := (Memory.spec 0).clientState t prog
      whileSafe (fun _ (p : ℕ × ℕ × ℕ) => p.2.2 = 1) absorbPrefixStep absorbPrefixSafe
        wBit env fuel (hd, dg, 1) t ∧
      (Memory.spec wBit).ValidHistory t ((Memory.spec wBit).clientHistory t prog) ∧
      memoryCost prog t ≤ 5 * (L.length - res.2.1.length) + 2 ∧
      (Memory.spec 0).clientResult t prog = (head', res.1, 0) ∧
      tEnd.frontier = s.frontier ∧
      ListAt tEnd.mem nextB U.n head' res.2.1 ∧
      (∀ y : Fin U.n, tEnd.mem (dsuParB + y.val) = (res.2.2 y).val) ∧
      (∀ a, a < dsuParB ∨ dsuParB + U.n ≤ a → tEnd.mem a = s.mem a) := by
    intro fuel
    induction fuel with
    | zero =>
      intro L _ _ _ _ hne hlen
      cases L with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at hlen
    | succ fuel ih =>
      intro L hd dg pr t hne hlen hfr_t hge hfd hti_t hto_t hcd_t hls hdsu_t hout_t
      cases L with
      | nil => exact absurd rfl hne
      | cons v rest =>
        obtain ⟨rfl, hls_rest⟩ := hls
        have hv_lt : v.val < U.n := v.isLt
        have hv_ge : 2 ≤ curDeg v := hge v List.mem_cons_self
        have hti_v : t.mem (tinB + v.val) = T.tin v := hti_t v
        have hto_v : t.mem (toutB + v.val) = T.tout v := hto_t v
        have hcd_v : t.mem (curDegB + v.val) = curDeg v := hcd_t v List.mem_cons_self
        have hsafe1 : absorbPrefixSafe wBit (env, (v.val, dg, 1)) t := by
          dsimp only [absorbPrefixSafe, env]; rw [hcd_v]
          exact ⟨hfit_arr.of_le (by omega), hfit_arr.of_le (by omega), hfit_arr.of_le (by omega),
            hfit_arr.of_le (by omega), hfit_arr.of_le (by omega),
            hfd.of_le (by simp; omega), by omega⟩
        have hbw := boundedWhile_succ_true (cond := fun _ (p : ℕ × ℕ × ℕ) => p.2.2 = 1)
          (body := absorbPrefixStep) (g := env) (n := fuel) (a := (v.val, dg, 1)) rfl
        have hstop_ws : ∀ (p0 p1 : ℕ) (t0 : Memory.State),
            whileSafe (fun _ (p : ℕ × ℕ × ℕ) => p.2.2 = 1) absorbPrefixStep absorbPrefixSafe
              wBit env fuel (p0, p1, 0) t0 := by
          intro p0 p1 t0; cases fuel <;> (unfold whileSafe; simp)
        have hstop_bw : ∀ (p0 p1 : ℕ),
            boundedWhile (fun _ (p : ℕ × ℕ × ℕ) => p.2.2 = 1) absorbPrefixStep
              env fuel (p0, p1, 0) = pure (p0, p1, 0) := by
          intro p0 p1; cases fuel <;> (unfold boundedWhile; simp)
        by_cases hin : T.InSubtree v x
        · have hin1 : T.tin v ≤ T.tin x := hin.1
          have hin2 : T.tin x < T.tout v := hin.2
          set nxt := t.mem (nextB + v.val)
          set t1 : Memory.State := ⟨Function.update t.mem (dsuParB + v.val) w.val, t.frontier⟩
          have hnx_eq : t1.mem (nextB + v.val) = nxt := by
            dsimp only [t1, nxt]; rw [Function.update_of_ne (by rcases hdn with h | h <;> omega)]
          have hvh1 : (Memory.spec wBit).ValidHistory t
              ((Memory.spec wBit).clientHistory t (absorbPrefixStep (env, (v.val, dg, 1)))) := by
            unfold absorbPrefixStep
            refine validHistory_read_bind (by omega) ?_; rw [hti_v]
            refine validHistory_read_bind (by omega) ?_; rw [hto_v]
            rw [ite_eq_left hin1, ite_eq_left hin2]
            refine validHistory_read_bind (by omega) ?_; rw [hcd_v]
            refine validHistory_write_bind (by omega)
              (hfit_arr.of_le (by have := w.isLt; omega)) ?_
            refine validHistory_read_bind (by dsimp only; omega) ?_
            split_ifs <;> exact validHistory_pure _ _ _
          have hmc1 : memoryCost (absorbPrefixStep (env, (v.val, dg, 1))) t ≤ 5 :=
            (memoryCost_absorbPrefixStep_le _ _).2
          have hti1 : ∀ y : Fin U.n, t1.mem (tinB + y.val) = T.tin y := fun y => by
            dsimp only [t1]
            rw [Function.update_of_ne (by have := y.isLt; rcases hdti with h | h <;> omega)]
            exact hti_t y
          have hto1 : ∀ y : Fin U.n, t1.mem (toutB + y.val) = T.tout y := fun y => by
            dsimp only [t1]
            rw [Function.update_of_ne (by have := y.isLt; rcases hdto with h | h <;> omega)]
            exact hto_t y
          have hcd1 : ∀ u ∈ rest, t1.mem (curDegB + u.val) = curDeg u := fun u hu => by
            dsimp only [t1]
            rw [Function.update_of_ne (by have := u.isLt; rcases hdc with h | h <;> omega)]
            exact hcd_t u (List.mem_cons_of_mem _ hu)
          have hls1 : ListAt t1.mem nextB U.n nxt rest :=
            (listAt_congr fun u _ => by
              dsimp only [t1]
              rw [Function.update_of_ne (by have := u.isLt; rcases hdn with h | h <;> omega)]).mpr
              hls_rest
          have hdsu1 : ∀ y : Fin U.n,
              t1.mem (dsuParB + y.val) = (Function.update pr v w y).val := fun y => by
            dsimp only [t1]
            by_cases hyv : y = v
            · subst hyv; rw [Function.update_self, Function.update_self]
            · rw [Function.update_of_ne (fun h => hyv (Fin.ext (by omega))),
                Function.update_of_ne hyv]; exact hdsu_t y
          have hout1 : ∀ a, a < dsuParB ∨ dsuParB + U.n ≤ a → t1.mem a = s.mem a := fun a ha => by
            dsimp only [t1]
            rw [Function.update_of_ne (by rcases ha with h | h <;> omega)]; exact hout_t a ha
          have hres_unfold : tsinAbsorbPrefix T w x curDeg dg (v :: rest) pr =
              tsinAbsorbPrefix T w x curDeg (dg + curDeg v - 2) rest
                (Function.update pr v w) := by
            conv_lhs => rw [tsinAbsorbPrefix_cons]
            rw [ite_eq_left hin]
          cases rest with
          | nil =>
            have hnxt : nxt = U.n := hls_rest
            have hres1 : (Memory.spec 0).clientResult t (absorbPrefixStep (env, (v.val, dg, 1))) =
                (U.n, dg + curDeg v - 2, 0) := by
              unfold absorbPrefixStep
              rw [clientResult_bind_read, hti_v, clientResult_bind_read, hto_v,
                ite_eq_left hin1, ite_eq_left hin2, clientResult_bind_read, hcd_v,
                clientResult_bind_write, clientResult_bind_read]
              have hnx1 : t1.mem (nextB + v.val) = U.n := hnx_eq.trans hnxt
              change (Memory.spec 0).clientResult t1 (if t1.mem (nextB + v.val) < U.n then _
                else _) = _
              rw [hnx1, ite_eq_right (Nat.lt_irrefl _), clientResult_pure]
            have hst1 : (Memory.spec 0).clientState t (absorbPrefixStep (env, (v.val, dg, 1))) =
                t1 := by
              unfold absorbPrefixStep
              rw [clientState_bind_read, hti_v, clientState_bind_read, hto_v,
                ite_eq_left hin1, ite_eq_left hin2, clientState_bind_read, hcd_v,
                clientState_bind_write, clientState_bind_read]
              have hnx1 : t1.mem (nextB + v.val) = U.n := hnx_eq.trans hnxt
              change (Memory.spec 0).clientState t1 (if t1.mem (nextB + v.val) < U.n then _
                else _) = _
              rw [hnx1, ite_eq_right (Nat.lt_irrefl _), clientState_pure]
            refine ⟨by unfold whileSafe; dsimp only [env]; rw [ite_eq_left rfl]
                       exact ⟨hsafe1, by rw [hres1, hst1]; exact hstop_ws _ _ _⟩,
              by rw [hbw]; exact validHistory_bind_step hvh1
                   (by rw [hres1, hst1, hstop_bw]; exact validHistory_pure _ _ _),
              by rw [hbw, memoryCost_bind', hres1, hst1, hstop_bw, memoryCost_pure, hres_unfold]
                 simp [tsinAbsorbPrefix_nil]; omega,
              by rw [hbw, clientResult_bind, hres1, hst1, hstop_bw, clientResult_pure, hres_unfold]
                 rfl,
              by rw [hbw, clientState_bind, hres1, hst1, hstop_bw, clientState_pure]; exact hfr_t,
              by rw [hbw, clientState_bind, hres1, hst1, hstop_bw, clientState_pure, hres_unfold]
                 rfl,
              fun y => by rw [hbw, clientState_bind, hres1, hst1, hstop_bw, clientState_pure,
                hres_unfold]; exact hdsu1 y,
              fun a ha => by rw [hbw, clientState_bind, hres1, hst1, hstop_bw, clientState_pure]
                             exact hout1 a ha⟩
          | cons u rest' =>
            have hnxt : nxt = u.val := hls_rest.1
            have hu_lt : u.val < U.n := u.isLt
            have hres1 : (Memory.spec 0).clientResult t (absorbPrefixStep (env, (v.val, dg, 1))) =
                (u.val, dg + curDeg v - 2, 1) := by
              unfold absorbPrefixStep
              rw [clientResult_bind_read, hti_v, clientResult_bind_read, hto_v,
                ite_eq_left hin1, ite_eq_left hin2, clientResult_bind_read, hcd_v,
                clientResult_bind_write, clientResult_bind_read]
              have hnx1 : t1.mem (nextB + v.val) = u.val := hnx_eq.trans hnxt
              change (Memory.spec 0).clientResult t1 (if t1.mem (nextB + v.val) < U.n then _
                else _) = _
              rw [hnx1, ite_eq_left hu_lt, clientResult_pure]
            have hst1 : (Memory.spec 0).clientState t (absorbPrefixStep (env, (v.val, dg, 1))) =
                t1 := by
              unfold absorbPrefixStep
              rw [clientState_bind_read, hti_v, clientState_bind_read, hto_v,
                ite_eq_left hin1, ite_eq_left hin2, clientState_bind_read, hcd_v,
                clientState_bind_write, clientState_bind_read]
              have hnx1 : t1.mem (nextB + v.val) = u.val := hnx_eq.trans hnxt
              change (Memory.spec 0).clientState t1 (if t1.mem (nextB + v.val) < U.n then _
                else _) = _
              rw [hnx1, ite_eq_left hu_lt, clientState_pure]
            have hfd1 : Fits wBit (dg + curDeg v - 2 + ((u :: rest').map curDeg).sum + 2) :=
              hfd.of_le (by simp; omega)
            have hih := ih (u :: rest') u.val (dg + curDeg v - 2) (Function.update pr v w) t1
              (List.cons_ne_nil _ _) (by simp only [List.length_cons] at hlen ⊢; omega) hfr_t
              (fun z hz => hge z (List.mem_cons_of_mem _ hz)) hfd1 hti1 hto1 hcd1
              (by rwa [← hnxt]) hdsu1 hout1
            have hrl := hrem_le (u :: rest') (dg + curDeg v - 2) (Function.update pr v w)
            refine ⟨by unfold whileSafe; dsimp only [env]; rw [ite_eq_left rfl]
                       exact ⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
              by rw [hbw]; exact validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
              by rw [hbw, memoryCost_bind', hres1, hst1, hres_unfold]
                 have hmc_ih := hih.2.2.1; simp only [List.length_cons] at hrl hmc_ih ⊢; omega,
              by rw [hbw, clientResult_bind, hres1, hst1, hres_unfold]; exact hih.2.2.2.1,
              by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
              by rw [hbw, clientState_bind, hres1, hst1, hres_unfold]; exact hih.2.2.2.2.2.1,
              fun y => by rw [hbw, clientState_bind, hres1, hst1, hres_unfold]
                          exact hih.2.2.2.2.2.2.1 y,
              fun a ha => by rw [hbw, clientState_bind, hres1, hst1]
                             exact hih.2.2.2.2.2.2.2 a ha⟩
        · have hres_eq : tsinAbsorbPrefix T w x curDeg dg (v :: rest) pr = (dg, v :: rest, pr) := by
            rw [tsinAbsorbPrefix_cons, ite_eq_right hin]
          have hstep_r : (Memory.spec 0).clientResult t (absorbPrefixStep (env, (v.val, dg, 1))) =
              (v.val, dg, 0) := by
            unfold absorbPrefixStep
            rw [clientResult_bind_read, hti_v, clientResult_bind_read, hto_v]
            by_cases h1 : T.tin v ≤ T.tin x
            · have h2 : ¬T.tin x < T.tout v := fun h2 => hin ⟨h1, h2⟩
              rw [ite_eq_left h1, ite_eq_right h2, clientResult_pure]
            · rw [ite_eq_right h1, clientResult_pure]
          have hstep_s : (Memory.spec 0).clientState t (absorbPrefixStep (env, (v.val, dg, 1))) =
              t := by
            unfold absorbPrefixStep
            rw [clientState_bind_read, hti_v, clientState_bind_read, hto_v]
            by_cases h1 : T.tin v ≤ T.tin x
            · have h2 : ¬T.tin x < T.tout v := fun h2 => hin ⟨h1, h2⟩
              rw [ite_eq_left h1, ite_eq_right h2, clientState_pure]
            · rw [ite_eq_right h1, clientState_pure]
          have hstep_v : (Memory.spec wBit).ValidHistory t
              ((Memory.spec wBit).clientHistory t (absorbPrefixStep (env, (v.val, dg, 1)))) := by
            unfold absorbPrefixStep
            refine validHistory_read_bind (by omega) ?_; rw [hti_v]
            refine validHistory_read_bind (by omega) ?_; rw [hto_v]
            by_cases h1 : T.tin v ≤ T.tin x
            · have h2 : ¬T.tin x < T.tout v := fun h2 => hin ⟨h1, h2⟩
              rw [ite_eq_left h1, ite_eq_right h2]; exact validHistory_pure _ _ _
            · rw [ite_eq_right h1]; exact validHistory_pure _ _ _
          have hstep_m : memoryCost (absorbPrefixStep (env, (v.val, dg, 1))) t ≤ 2 := by
            unfold absorbPrefixStep
            rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hti_v,
              memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hto_v]
            by_cases h1 : T.tin v ≤ T.tin x
            · have h2 : ¬T.tin x < T.tout v := fun h2 => hin ⟨h1, h2⟩
              rw [ite_eq_left h1, ite_eq_right h2, memoryCost_pure]
            · rw [ite_eq_right h1, memoryCost_pure]
          refine ⟨by unfold whileSafe; dsimp only [env]; rw [ite_eq_left rfl]
                     exact ⟨hsafe1, by rw [hstep_r, hstep_s]; exact hstop_ws _ _ _⟩,
            by rw [hbw]; exact validHistory_bind_step hstep_v
                 (by rw [hstep_r, hstep_s, hstop_bw]; exact validHistory_pure _ _ _),
            by rw [hbw, memoryCost_bind', hstep_r, hstep_s, hstop_bw, memoryCost_pure, hres_eq]
               omega,
            by rw [hbw, clientResult_bind, hstep_r, hstep_s, hstop_bw, clientResult_pure, hres_eq],
            by rw [hbw, clientState_bind, hstep_r, hstep_s, hstop_bw, clientState_pure]
               exact hfr_t,
            by rw [hbw, clientState_bind, hstep_r, hstep_s, hstop_bw, clientState_pure, hres_eq]
               exact ⟨rfl, hls_rest⟩,
            fun y => by rw [hbw, clientState_bind, hstep_r, hstep_s, hstop_bw, clientState_pure,
              hres_eq]; exact hdsu_t y,
            fun a ha => by rw [hbw, clientState_bind, hstep_r, hstep_s, hstop_bw, clientState_pure]
                           exact hout_t a ha⟩
  cases P with
  | nil =>
    have hhd : head = U.n := hlist
    subst hhd
    have hlt_f : ¬U.n < U.n := Nat.lt_irrefl _
    have hpeq : absorbPrefixProg (env, (U.n, deg)) = pure (U.n, deg) := by
      unfold absorbPrefixProg; dsimp only [env]; exact ite_eq_right hlt_f
    refine ⟨fun h => absurd h hlt_f,
      by rw [hpeq]; exact validHistory_pure _ _ _,
      by rw [hpeq, memoryCost_pure]; omega,
      by rw [hpeq, clientResult_pure]; rfl,
      by rw [hpeq, clientState_pure],
      by rw [hpeq, clientState_pure]; rfl,
      fun y => by rw [hpeq, clientState_pure]; exact hdsu y,
      fun _ _ => by rw [hpeq, clientState_pure]⟩
  | cons v rest =>
    have hhd : head = v.val := hlist.1
    have hv_lt : v.val < U.n := v.isLt
    have hpeq : absorbPrefixProg (env, (head, deg)) =
        (do let r ← boundedWhile (fun _ (p : ℕ × ℕ × ℕ) => p.2.2 = 1) absorbPrefixStep
              env U.n (head, deg, 1)
            pure (r.1, r.2.1)) := by
      unfold absorbPrefixProg; dsimp only [env]; rw [hhd, ite_eq_left hv_lt]
    have h0 := hgo U.n (v :: rest) head deg par s (List.cons_ne_nil _ _) hP_len rfl hP_ge
      hfit_deg htin htout hcd hlist hdsu (fun _ _ => rfl)
    refine ⟨fun _ => ⟨hfit_arr.of_le (by omega), h0.1⟩,
      by rw [hpeq]; exact validHistory_bind_step h0.2.1 (validHistory_pure _ _ _),
      by rw [hpeq, memoryCost_bind', memoryCost_pure]; have := h0.2.2.1; omega,
      by rw [hpeq, clientResult_bind, h0.2.2.2.1, clientResult_pure],
      by rw [hpeq, clientState_bind, clientState_pure]; exact h0.2.2.2.2.1,
      by rw [hpeq, clientState_bind, clientState_pure]; exact h0.2.2.2.2.2.1,
      fun y => by rw [hpeq, clientState_bind, clientState_pure]; exact h0.2.2.2.2.2.2.1 y,
      fun a ha => by rw [hpeq, clientState_bind, clientState_pure]; exact h0.2.2.2.2.2.2.2 a ha⟩

/-! ### Subprogram 3: `tsinUpBackProg` (`O(|upBack w|)`) -/

/-- Single outgoing back-edge step updating `lowpt` and absorbing Tsin path nodes. -/
def tsinUpBackStepProg : (ℕ × ℕ) × (ℕ × ℕ × ℕ) → Memory.Prog (ℕ × ℕ × ℕ)
  | ((upEdgeB, tinB), (j, j1, low)) => do
    let h ← Memory.read (upEdgeB + j)
    let th ← Memory.read (tinB + h)
    if th < low then pure (j + 1, j1, th) else pure (j + 1, j1, low)

/-- Realization precondition for `tsinUpBackStepProg`. -/
@[expose] def tsinUpBackSafe (wBit : ℕ) (d : (ℕ × ℕ) × (ℕ × ℕ × ℕ)) (s : Memory.State) : Prop :=
  let ((upEdgeB, tinB), (j, _j1, _low)) := d
  let h := s.mem (upEdgeB + j)
  Fits wBit (upEdgeB + j) ∧ Fits wBit (tinB + h) ∧ Fits wBit (j + 1)

theorem tsinUpBackStepProg_realizes :
    Realizes .exact tsinUpBackStepProg
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ)) tsinUpBackSafe (fun _ _ => 0) := by
  unfold tsinUpBackStepProg
  realize
  all_goals (
    rcases d with ⟨⟨ueB, tiB⟩, ⟨j, j1, low⟩⟩
    dsimp only [tsinUpBackSafe] at h ⊢
    first | exact h.1 | exact h.2.1 | exact h.2.2)

theorem memoryCost_tsinUpBackStepProg_eq (x : (ℕ × ℕ) × (ℕ × ℕ × ℕ)) (s : Memory.State) :
    memoryCost (tsinUpBackStepProg x) s = 2 := by
  rcases x with ⟨⟨ueB, tiB⟩, ⟨j, j1, low⟩⟩
  unfold tsinUpBackStepProg
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
  split_ifs <;> rw [memoryCost_pure]

/-- Iterated pass processing all outgoing back-edges of a DFS vertex in Tsin's algorithm. -/
@[expose] def tsinUpBackProg : (ℕ × ℕ) × (ℕ × ℕ × ℕ) → Memory.Prog (ℕ × ℕ × ℕ)
  | (env, (j0, j1, low0)) =>
    boundedWhile (fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1) tsinUpBackStepProg env (j1 - j0)
      (j0, j1, low0)

/-- Realization precondition for `tsinUpBackProg`. -/
@[expose] def tsinUpBackProgSafe (wBit : ℕ) (d : (ℕ × ℕ) × (ℕ × ℕ × ℕ)) (s : Memory.State) : Prop :=
  d.2.1 ≤ d.2.2.1 ∧
  whileSafe (fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1) tsinUpBackStepProg tsinUpBackSafe
    wBit d.1 (d.2.2.1 - d.2.1) d.2 s

theorem tsinUpBackProg_realizes :
    Realizes .exact tsinUpBackProg
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ)) tsinUpBackProgSafe (fun _ _ => 0) := by
  unfold tsinUpBackProg
  have hpos : ∀ x s, 1 ≤ memoryCost (tsinUpBackStepProg x) s := fun x s => by
    rw [memoryCost_tsinUpBackStepProg_eq]; omega
  realize [tsinUpBackStepProg_realizes, hpos]
  rcases d with ⟨⟨a, b⟩, ⟨j0, j1, low0⟩⟩
  dsimp only [tsinUpBackProgSafe] at h ⊢
  exact fun _ => whileSafe_mono (s₁ := tsinUpBackSafe)
    (fun _ _ hs => by dsimp only at hs ⊢; exact hs) h.2

theorem tsinUpBack_spec {U : MultiGraph} {hn : 0 < U.n} {T : DFSTree U}
    (hroot : T.root = ⟨0, hn⟩) {order : List (Fin U.n)} (hlen : order.length = U.n)
    (htin_ord : ∀ (t : ℕ) (ht : t < order.length), T.tin (order[t]'ht) = t)
    {wBit upOffB upEdgeB tinB : ℕ}
    (hfit_arr : Fits wBit (max (upEdgeB + (upBackPairsOf T).length) (tinB + U.n) + 1))
    {s : Memory.State}
    (hfr_e : upEdgeB + (upBackPairsOf T).length ≤ s.frontier)
    (hfr_t : tinB + U.n ≤ s.frontier)
    (hcsr : CSRAt (adjFromPairs U.n (upBackPairsOf T)) upOffB upEdgeB s.mem)
    (htin : ∀ v : Fin U.n, s.mem (tinB + v.val) = T.tin v)
    (w : Fin U.n) (low0 : ℕ) :
    let L := tsinListsOfTree T hroot order hlen htin_ord
    let adjUp := adjFromPairs U.n (upBackPairsOf T)
    let j0 := csrOffset adjUp w.val
    let j1 := csrOffset adjUp (w.val + 1)
    let prog := tsinUpBackProg ((upEdgeB, tinB), (j0, j1, low0))
    tsinUpBackProgSafe wBit ((upEdgeB, tinB), (j0, j1, low0)) s ∧
    (Memory.spec wBit).ValidHistory s ((Memory.spec wBit).clientHistory s prog) ∧
    memoryCost prog s ≤ 2 * (L.upBack w).length ∧
    (Memory.spec 0).clientResult s prog = (j1, j1, (L.upBack w).foldl (tsinUpBackStep T) low0) ∧
    (Memory.spec 0).clientState s prog = s := by
  let L := tsinListsOfTree T hroot order hlen htin_ord
  let adjUp : Fin U.n → List (Fin U.n) := adjFromPairs U.n (upBackPairsOf T)
  have hmap : (L.upBack w).map T.hiEp = adjUp w := map_hiEp_upBack_eq T hroot order hlen htin_ord w
  have hfold_eq : (L.upBack w).foldl (tsinUpBackStep T) low0 =
      (adjUp w).foldl (fun l h => min l (T.tin h)) low0 := by
    rw [← hmap, List.foldl_map]; rfl
  have hm_eq : csrOffset adjUp U.n = (upBackPairsOf T).length :=
    csrOffset_adjFromPairs_full (upBackPairsOf T)
  have hoff : csrOffset adjUp (w.val + 1) = csrOffset adjUp w.val + (adjUp w).length :=
    csrOffset_succ_fin' adjUp w
  have hj1_le : csrOffset adjUp (w.val + 1) ≤ (upBackPairsOf T).length :=
    hm_eq ▸ csrOffset_mono adjUp (Nat.succ_le_of_lt w.isLt)
  have hgo : ∀ (rem idx low : ℕ), idx + rem = (adjUp w).length →
      let prog := boundedWhile (fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1) tsinUpBackStepProg
        (upEdgeB, tinB) rem (csrOffset adjUp w.val + idx, csrOffset adjUp (w.val + 1), low)
      whileSafe (fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1) tsinUpBackStepProg tsinUpBackSafe
        wBit (upEdgeB, tinB) rem (csrOffset adjUp w.val + idx, csrOffset adjUp (w.val + 1), low) s ∧
      (Memory.spec wBit).ValidHistory s ((Memory.spec wBit).clientHistory s prog) ∧
      memoryCost prog s ≤ 2 * rem ∧
      (Memory.spec 0).clientResult s prog =
        (csrOffset adjUp (w.val + 1), csrOffset adjUp (w.val + 1),
          ((adjUp w).drop idx).foldl (fun l h => min l (T.tin h)) low) ∧
      (Memory.spec 0).clientState s prog = s := by
    intro rem
    induction rem with
    | zero =>
      intro idx low hsum
      have hidx : idx = (adjUp w).length := by omega
      subst hidx
      refine ⟨by unfold whileSafe; dsimp only; omega,
        by unfold boundedWhile; exact validHistory_pure _ _ _,
        by unfold boundedWhile; simp [memoryCost_pure],
        by unfold boundedWhile; rw [clientResult_pure, List.drop_length]; simp [hoff],
        by unfold boundedWhile; exact clientState_pure _ _⟩
    | succ rem ih =>
      intro idx low hsum
      have hidx_lt : idx < (adjUp w).length := by omega
      have hlt_j : csrOffset adjUp w.val + idx < csrOffset adjUp (w.val + 1) := by omega
      set hF : Fin U.n := (adjUp w)[idx]'hidx_lt
      have hh_mem : s.mem (upEdgeB + (csrOffset adjUp w.val + idx)) = hF.val := by
        have := hcsr.2 w idx hidx_lt; simpa [Nat.add_assoc] using this
      have hth_mem : s.mem (tinB + hF.val) = T.tin hF := htin hF
      set low' := min low (T.tin hF)
      have hstep_r : (Memory.spec 0).clientResult s
          (tsinUpBackStepProg ((upEdgeB, tinB),
            (csrOffset adjUp w.val + idx, csrOffset adjUp (w.val + 1), low))) =
          (csrOffset adjUp w.val + (idx + 1), csrOffset adjUp (w.val + 1), low') := by
        unfold tsinUpBackStepProg
        rw [clientResult_bind_read, hh_mem, clientResult_bind_read, hth_mem]
        by_cases hlt : T.tin hF < low
        · rw [ite_eq_left hlt, clientResult_pure, Nat.add_assoc]; simp [low', Nat.le_of_lt hlt]
        · rw [ite_eq_right hlt, clientResult_pure, Nat.add_assoc]; simp [low', Nat.le_of_not_lt hlt]
      have hstep_s : (Memory.spec 0).clientState s
          (tsinUpBackStepProg ((upEdgeB, tinB),
            (csrOffset adjUp w.val + idx, csrOffset adjUp (w.val + 1), low))) = s := by
        unfold tsinUpBackStepProg
        rw [clientState_bind_read, hh_mem, clientState_bind_read, hth_mem]
        split_ifs <;> exact clientState_pure _ _
      have hstep_v : (Memory.spec wBit).ValidHistory s
          ((Memory.spec wBit).clientHistory s (tsinUpBackStepProg ((upEdgeB, tinB),
            (csrOffset adjUp w.val + idx, csrOffset adjUp (w.val + 1), low)))) := by
        unfold tsinUpBackStepProg
        refine validHistory_read_bind (by omega) ?_; rw [hh_mem]
        refine validHistory_read_bind (by have := hF.isLt; omega) ?_; rw [hth_mem]
        split_ifs <;> exact validHistory_pure _ _ _
      have hstep_m : memoryCost (tsinUpBackStepProg ((upEdgeB, tinB),
          (csrOffset adjUp w.val + idx, csrOffset adjUp (w.val + 1), low))) s = 2 :=
        memoryCost_tsinUpBackStepProg_eq _ _
      have hsafe1 : tsinUpBackSafe wBit ((upEdgeB, tinB),
          (csrOffset adjUp w.val + idx, csrOffset adjUp (w.val + 1), low)) s := by
        dsimp only [tsinUpBackSafe]; rw [hh_mem]
        exact ⟨hfit_arr.of_le (by omega), hfit_arr.of_le (by have := hF.isLt; omega),
          hfit_arr.of_le (by omega)⟩
      have hbw := boundedWhile_succ_true (cond := fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1)
        (body := tsinUpBackStepProg) (g := (upEdgeB, tinB)) (n := rem)
        (a := (csrOffset adjUp w.val + idx, csrOffset adjUp (w.val + 1), low)) hlt_j
      have hih := ih (idx + 1) low' (by omega)
      have hdrop : (adjUp w).drop idx = hF :: (adjUp w).drop (idx + 1) :=
        List.drop_eq_getElem_cons hidx_lt
      refine ⟨by unfold whileSafe; dsimp only; rw [ite_eq_left hlt_j]
                 exact ⟨hsafe1, by rw [hstep_r, hstep_s]; exact hih.1⟩,
        by rw [hbw]; exact validHistory_bind_step hstep_v (by rw [hstep_r, hstep_s]; exact hih.2.1),
        by rw [hbw, memoryCost_bind', hstep_r, hstep_s, hstep_m]; have := hih.2.2.1; omega,
        by rw [hbw, clientResult_bind, hstep_r, hstep_s, hdrop, List.foldl_cons]
           exact hih.2.2.2.1,
        by rw [hbw, clientState_bind, hstep_r, hstep_s]; exact hih.2.2.2.2⟩
  have h0 := hgo (adjUp w).length 0 low0 (Nat.zero_add _)
  have hdiff : csrOffset adjUp (w.val + 1) - csrOffset adjUp w.val = (adjUp w).length := by omega
  have hlen_up : (adjUp w).length = (L.upBack w).length := by rw [← hmap, List.length_map]
  dsimp only [tsinUpBackProgSafe, tsinUpBackProg, adjUp] at hdiff hoff h0 ⊢
  refine ⟨⟨by omega, by rw [hdiff]; simpa using h0.1⟩,
    by rw [hdiff]; simpa using h0.2.1,
    by rw [← hlen_up, hdiff]; simpa using h0.2.2.1,
    by rw [hfold_eq, hdiff]; simpa using h0.2.2.2.1,
    by rw [hdiff]; simpa using h0.2.2.2.2⟩

end Papers.arxiv_2605_13074
