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

public import Papers.arxiv_2605_13074.LinearSuperbubbles.TsinSpec
public import Papers.arxiv_2605_13074.LinearSuperbubbles.SCCExtractSteps
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Undirected Multigraph Incidence CSR Construction (`buildUndirIncProg`)

Constructs in `O(n + m)` Word-RAM time the symmetric incidence CSR `(incOffB, incNbrB, incEidB)`
and exact vertex degree array `degB[u] = U.cutDeg {u}` from a flat edge-pair buffer
`pairB[0..2m-1]` encoding a loopless undirected `MultiGraph U`.

Reused by both Engine 3a (`ThreeECCProg`) and Step 3 of Engine 3c (`IsolatedSCCProg`).

## Main definitions

* `Papers.«arxiv-2605.13074».UndirPairsAt`: flat edge-pair encoding of `MultiGraph U`.
* `Papers.«arxiv-2605.13074».halfEdges`, `Papers.«arxiv-2605.13074».undirAdj`: symmetric
  half-edge list and per-vertex `(neighbor, edgeId)` incidence list.
* `Papers.«arxiv-2605.13074».UndirIncAt`: memory layout predicate for the incidence CSR.
* `Papers.«arxiv-2605.13074».buildUndirIncProg`: `O(n + m)` incidence CSR builder.

## Main results

* `Papers.«arxiv-2605.13074».mem_undirAdj_iff`: `(v, e) ∈ undirAdj U u ↔ U.Joins e u v`.
* `Papers.«arxiv-2605.13074».length_undirAdj_eq_cutDeg`: `(undirAdj U u).length = U.cutDeg {u}`.
* `Papers.«arxiv-2605.13074».buildUndirIncProg_spec`,
  `Papers.«arxiv-2605.13074».buildUndirIncProg_realizes`.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

/-- Flat edge-pair encoding of an undirected `MultiGraph U`: edge `e` is stored as
`(U.ep1 e, U.ep2 e)` at addresses `pairB + 2 * e` and `pairB + 2 * e + 1`. -/
@[expose] def UndirPairsAt (U : MultiGraph) (pairB : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ e : Fin U.m, mem (pairB + e.val + e.val) = (U.ep1 e).val ∧
    mem (pairB + e.val + e.val + 1) = (U.ep2 e).val

/-- Flat symmetric half-edge list of length `2 * U.m`. -/
@[expose] def halfEdges (U : MultiGraph) : List (Fin U.n × Fin U.n × Fin U.m) :=
  (List.finRange U.m).flatMap fun e => [(U.ep1 e, U.ep2 e, e), (U.ep2 e, U.ep1 e, e)]

/-- Per-vertex `(neighbor, edgeId)` incidence list of `U` built from a prefix of edges. -/
@[expose] def undirAdjTake (U : MultiGraph) (k : ℕ) (u : Fin U.n) : List (Fin U.n × Fin U.m) :=
  ((((List.finRange U.m).take k).flatMap fun e =>
      [(U.ep1 e, U.ep2 e, e), (U.ep2 e, U.ep1 e, e)]).filter (fun t => t.1 == u)).map Prod.snd

/-- Full per-vertex `(neighbor, edgeId)` incidence list of `U`. -/
@[expose] def undirAdj (U : MultiGraph) (u : Fin U.n) : List (Fin U.n × Fin U.m) :=
  ((halfEdges U).filter (fun t => t.1 == u)).map Prod.snd

theorem undirAdjTake_zero (U : MultiGraph) (u : Fin U.n) : undirAdjTake U 0 u = [] := by
  simp [undirAdjTake]

theorem undirAdjTake_full (U : MultiGraph) (u : Fin U.n) : undirAdjTake U U.m u = undirAdj U u := by
  unfold undirAdjTake undirAdj halfEdges
  rw [List.take_of_length_le (by simp)]

theorem undirAdjTake_succ (U : MultiGraph) {k : ℕ} (hk : k < U.m) (u : Fin U.n) :
    undirAdjTake U (k + 1) u = undirAdjTake U k u ++
      (if U.ep1 ⟨k, hk⟩ = u then [(U.ep2 ⟨k, hk⟩, ⟨k, hk⟩)] else []) ++
      (if U.ep2 ⟨k, hk⟩ = u then [(U.ep1 ⟨k, hk⟩, ⟨k, hk⟩)] else []) := by
  have hlt : k < (List.finRange U.m).length := by simp [hk]
  unfold undirAdjTake
  rw [List.take_succ_eq_append_getElem hlt, List.flatMap_append, List.flatMap_singleton,
    List.getElem_finRange, List.filter_append, List.map_append]
  have hfin : (Fin.cast (List.length_finRange) ⟨k, hlt⟩ : Fin U.m) = ⟨k, hk⟩ := rfl
  rw [List.append_assoc]
  congr 1
  simp only [List.filter_cons, List.filter_nil, beq_iff_eq]
  by_cases h1 : U.ep1 ⟨k, hk⟩ = u <;> by_cases h2 : U.ep2 ⟨k, hk⟩ = u <;> simp [h1, h2]

theorem mem_undirAdj_iff (U : MultiGraph) (u v : Fin U.n) (e : Fin U.m) :
    (v, e) ∈ undirAdj U u ↔ U.Joins e u v := by
  simp only [undirAdj, halfEdges, List.mem_map, List.mem_filter, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq,
    MultiGraph.joins_iff]
  constructor
  · rintro ⟨⟨a, b, e'⟩, ⟨⟨e0, he0⟩, rfl⟩, hpr⟩
    rcases Prod.mk.inj hpr with ⟨rfl, rfl⟩
    rcases he0 with he0 | he0
    · simp only [Prod.mk.injEq] at he0; rcases he0 with ⟨rfl, rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
    · simp only [Prod.mk.injEq] at he0; rcases he0 with ⟨rfl, rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨(u, v, e), ⟨⟨e, Or.inl (by simp [h1, h2])⟩, rfl⟩, rfl⟩
    · exact ⟨(u, v, e), ⟨⟨e, Or.inr (by simp [h1, h2])⟩, rfl⟩, rfl⟩

theorem length_undirAdj_eq_cutDeg (U : MultiGraph) (u : Fin U.n) :
    (undirAdj U u).length = U.cutDeg {u} := by
  classical
  have htake : ∀ k ≤ U.m, (undirAdjTake U k u).length =
      (((List.finRange U.m).take k).filter
        fun e => decide (U.ep1 e = u ∨ U.ep2 e = u)).length := by
    intro k
    induction k with
    | zero => intro _; simp [undirAdjTake]
    | succ k ih =>
      intro hk
      have hlt : k < (List.finRange U.m).length := by simp; omega
      let eF : Fin U.m := ⟨k, by omega⟩
      rw [undirAdjTake_succ U (by omega), List.length_append, List.length_append, ih (by omega),
        List.take_succ_eq_append_getElem hlt, List.filter_append, List.length_append,
        List.filter_cons, List.filter_nil, List.getElem_finRange]
      have hne := U.no_loop eF
      by_cases h1 : U.ep1 eF = u
      · have h2 : U.ep2 eF ≠ u := fun h => hne (h1.trans h.symm)
        simp [eF, h1, h2]
      · by_cases h2 : U.ep2 eF = u
        · simp [eF, h1, h2]
        · simp [eF, h1, h2]
  have hfull := htake U.m le_rfl
  rw [undirAdjTake_full, List.take_of_length_le (by simp)] at hfull
  rw [hfull, U.cutDeg_singleton u]
  have hnd : ((List.finRange U.m).filter fun e => decide (U.ep1 e = u ∨ U.ep2 e = u)).Nodup :=
    (List.nodup_finRange U.m).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext e; simp

/-- Exclusive prefix sum of `undirAdj U` lengths:
`undirOffset U i = ∑_{j < i} (undirAdj U j).length`. -/
@[expose] def undirOffset (U : MultiGraph) (i : ℕ) : ℕ :=
  (((List.finRange U.n).take i).map fun u => (undirAdj U u).length).sum

theorem undirOffset_eq (U : MultiGraph) (i : ℕ) :
    undirOffset U i = (((List.finRange U.n).take i).map fun u => (undirAdj U u).length).sum := rfl

theorem undirOffset_zero (U : MultiGraph) : undirOffset U 0 = 0 := by simp [undirOffset]

theorem undirOffset_succ (U : MultiGraph) (u : Fin U.n) :
    undirOffset U (u.val + 1) = undirOffset U u.val + (undirAdj U u).length := by
  have hlt : u.val < (List.finRange U.n).length := by simp [u.isLt]
  simp only [undirOffset, List.take_succ_eq_append_getElem hlt, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton, List.getElem_finRange]
  rfl

theorem undirOffset_mono (U : MultiGraph) {i j : ℕ} (hij : i ≤ j) :
    undirOffset U i ≤ undirOffset U j := by
  have hsp : (List.finRange U.n).take j =
      (List.finRange U.n).take i ++ ((List.finRange U.n).take j).drop i := by
    conv_lhs => rw [← List.take_append_drop i ((List.finRange U.n).take j)]
    rw [List.take_take, Nat.min_eq_left hij]
  unfold undirOffset; conv_rhs => rw [hsp]
  rw [List.map_append, List.sum_append]; omega

theorem undirOffset_full (U : MultiGraph) : undirOffset U U.n = 2 * U.m := by
  have hgo : ∀ k ≤ U.m,
      ((List.finRange U.n).map fun u => (undirAdjTake U k u).length).sum = 2 * k := by
    intro k
    induction k with
    | zero => intro _; simp [undirAdjTake]
    | succ k ih =>
      intro hk
      let eF : Fin U.m := ⟨k, by omega⟩
      have h1 : ∀ u : Fin U.n, (undirAdjTake U (k + 1) u).length =
          (undirAdjTake U k u).length + (if U.ep1 eF = u then 1 else 0) +
            (if U.ep2 eF = u then 1 else 0) := fun u => by
        rw [undirAdjTake_succ U (by omega), List.length_append, List.length_append]
        by_cases a : U.ep1 eF = u <;> by_cases b : U.ep2 eF = u <;> simp [eF, a, b]
      have hsum_add : ∀ (l : List (Fin U.n)) (f g : Fin U.n → ℕ),
          (l.map fun u => f u + g u).sum = (l.map f).sum + (l.map g).sum := by
        intro l f g; induction l with
        | nil => simp
        | cons a l ihl => simp [ihl]; omega
      have hsum_ind : ∀ x : Fin U.n,
          ((List.finRange U.n).map fun u => if x = u then 1 else 0).sum = 1 := by
        intro x
        have hgo' : ∀ l : List (Fin U.n), l.Nodup → x ∈ l →
            (l.map fun u => if x = u then 1 else 0).sum = 1 := by
          intro l hnd hmem; induction l with
          | nil => simp at hmem
          | cons a l ihl =>
            rw [List.nodup_cons] at hnd
            simp only [List.map_cons, List.sum_cons]
            by_cases hxa : x = a
            · subst hxa
              have hz : (l.map fun u => if x = u then 1 else 0).sum = 0 := by
                rw [List.sum_eq_zero_iff]; intro y hy
                obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
                exact ite_eq_right fun (heq : x = b) => hnd.1 (heq.symm ▸ hb)
              rw [ite_eq_left rfl, hz]
            · rw [ite_eq_right hxa, Nat.zero_add]
              exact ihl hnd.2 ((List.mem_cons.mp hmem).resolve_left hxa)
        exact hgo' _ (List.nodup_finRange U.n) (List.mem_finRange x)
      have hmap_eq : ((List.finRange U.n).map fun u => (undirAdjTake U (k + 1) u).length) =
          ((List.finRange U.n).map fun u => (undirAdjTake U k u).length +
            (if U.ep1 eF = u then 1 else 0) + (if U.ep2 eF = u then 1 else 0)) :=
        List.map_congr_left fun u _ => h1 u
      rw [hmap_eq, hsum_add, hsum_add, ih (by omega), hsum_ind (U.ep1 eF), hsum_ind (U.ep2 eF)]
      omega
  have hfull := hgo U.m le_rfl
  unfold undirOffset
  rw [List.take_of_length_le (by simp)]
  simpa [undirAdjTake_full] using hfull

/-- Memory layout predicate for the symmetric incidence CSR of `U`:
`incOffB[0..n]` stores `undirOffset U`, and for each `u` and `k < (undirAdj U u).length`,
`(incNbrB[undirOffset U u + k], incEidB[undirOffset U u + k]) = (undirAdj U u)[k]`. -/
@[expose] def UndirIncAt (U : MultiGraph) (incOffB incNbrB incEidB : ℕ) (mem : ℕ → ℕ) : Prop :=
  (∀ i ≤ U.n, mem (incOffB + i) = undirOffset U i) ∧
  (∀ (u : Fin U.n) (k : ℕ) (hk : k < (undirAdj U u).length),
    mem (incNbrB + (undirOffset U u.val + k)) = ((undirAdj U u)[k]'hk).1.val ∧
    mem (incEidB + (undirOffset U u.val + k)) = ((undirAdj U u)[k]'hk).2.val)

theorem undirIncAt_of_eqOn {U : MultiGraph} {incOffB incNbrB incEidB : ℕ} {m₁ m₂ : ℕ → ℕ}
    (h : UndirIncAt U incOffB incNbrB incEidB m₁)
    (ho : ∀ a, incOffB ≤ a → a ≤ incOffB + U.n → m₂ a = m₁ a)
    (hn : ∀ a, incNbrB ≤ a → a < incNbrB + 2 * U.m → m₂ a = m₁ a)
    (he : ∀ a, incEidB ≤ a → a < incEidB + 2 * U.m → m₂ a = m₁ a) :
    UndirIncAt U incOffB incNbrB incEidB m₂ := by
  refine ⟨fun i hi => (ho _ (by omega) (by omega)).trans (h.1 i hi), fun u k hk => ?_⟩
  have hlt : undirOffset U u.val + k < 2 * U.m := by
    have h1 := undirOffset_mono U (Nat.succ_le_of_lt u.isLt)
    rw [undirOffset_succ U u, undirOffset_full U] at h1; omega
  exact ⟨(hn _ (by omega) (by omega)).trans (h.2 u k hk).1,
    (he _ (by omega) (by omega)).trans (h.2 u k hk).2⟩

/-! ### Step 1: Count undirected vertex degrees into `degB` -/

/-- Single edge step counting undirected incident degrees for both endpoints. -/
def countUndirDegStep : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((pairB, degB), e) => do
    let u ← Memory.read (pairB + e + e)
    let du ← Memory.read (degB + u)
    Memory.write (degB + u) (du + 1)
    let v ← Memory.read (pairB + e + e + 1)
    let dv ← Memory.read (degB + v)
    Memory.write (degB + v) (dv + 1)
    pure (e + 1)

/-- Realization precondition for `countUndirDegStep`. -/
@[expose] def countUndirDegSafe (w : ℕ) (d : (ℕ × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let ((pairB, degB), e) := d
  let u := s.mem (pairB + e + e)
  let v := s.mem (pairB + e + e + 1)
  Fits w (pairB + e + e + 1) ∧ Fits w (degB + u) ∧ Fits w (s.mem (degB + u) + 1) ∧
  Fits w (degB + v) ∧ Fits w (s.mem (degB + v) + 2) ∧ Fits w (e + 1) ∧
  pairB + e + e + 1 ≠ degB + u

theorem countUndirDegStep_realizes :
    Realizes .exact countUndirDegStep (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ)) countUndirDegSafe (fun _ _ => 0) := by
  unfold countUndirDegStep
  realize
  all_goals (
    rcases d with ⟨⟨pB, dB⟩, e⟩
    dsimp only [countUndirDegSafe] at h ⊢
    obtain ⟨hp, hdu, hdu1, hdv, hdv2, he1, hne⟩ := h
    first
    | exact hp.of_le (by omega) | exact hdu | exact hdu1
    | (rw [Function.update_of_ne hne]; exact hdv)
    | ( rw [Function.update_of_ne hne]
        by_cases huv : dB + s.mem (pB + e + e + 1) = dB + s.mem (pB + e + e)
        · rw [huv, Function.update_self]
          have hval : s.mem (dB + s.mem (pB + e + e + 1)) = s.mem (dB + s.mem (pB + e + e)) :=
            congrArg s.mem huv
          rw [hval] at hdv2; exact hdv2.of_le (by omega)
        · rw [Function.update_of_ne huv]; exact hdv2.of_le (by omega)))

/-- Iterated pass computing undirected vertex degrees from edge endpoint pairs. -/
@[expose] def countUndirDegProg : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | (env, m) => iterate countUndirDegStep env m 0

theorem countUndirDegProg_realizes :
    Realizes .exact countUndirDegProg (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => iterationSafe countUndirDegStep countUndirDegSafe w d.1 d.2 0 s)
      (fun _ _ => 0) := by
  unfold countUndirDegProg
  realize [countUndirDegStep_realizes]
  rcases d with ⟨env, m⟩
  refine iterationSafe_map (step := countUndirDegStep) (safe := countUndirDegSafe) ?_ ?_ _ _ _ h
  · intro _; rfl
  · intro _ _ hx; exact hx

theorem countUndirDeg_spec (U : MultiGraph) {w pairB degB : ℕ}
    (hdp : pairB + 2 * U.m ≤ degB)
    (hfit : Fits w (degB + U.n + 2 * U.m + 2))
    {s : Memory.State} (hfr : degB + U.n ≤ s.frontier)
    (hpairs : UndirPairsAt U pairB s.mem)
    (hd0 : ∀ u : Fin U.n, s.mem (degB + u.val) = 0) :
    let prog := countUndirDegProg ((pairB, degB), U.m)
    let t := (Memory.spec 0).clientState s prog
    iterationSafe countUndirDegStep countUndirDegSafe w (pairB, degB) U.m 0 s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 6 * U.m ∧
    t.frontier = s.frontier ∧
    (∀ u : Fin U.n, t.mem (degB + u.val) = (undirAdj U u).length) ∧
    (∀ a, a < degB ∨ degB + U.n ≤ a → t.mem a = s.mem a) := by
  have hgo : ∀ (rem e : ℕ) (t : Memory.State),
      e + rem = U.m → t.frontier = s.frontier →
      (∀ u : Fin U.n, t.mem (degB + u.val) = (undirAdjTake U e u).length) →
      (∀ a, a < degB ∨ degB + U.n ≤ a → t.mem a = s.mem a) →
      let prog := iterate countUndirDegStep (pairB, degB) rem e
      let tEnd := (Memory.spec 0).clientState t prog
      iterationSafe countUndirDegStep countUndirDegSafe w (pairB, degB) rem e t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 6 * rem ∧
      tEnd.frontier = s.frontier ∧
      (∀ u : Fin U.n, tEnd.mem (degB + u.val) = (undirAdj U u).length) ∧
      (∀ a, a < degB ∨ degB + U.n ≤ a → tEnd.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro e t hsum hfr_t hdeg hout
      have he : e = U.m := by omega
      subst he
      refine ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure],
        by unfold iterate; rw [clientState_pure, hfr_t],
        fun u => by unfold iterate; rw [clientState_pure, hdeg u, undirAdjTake_full],
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout a ha⟩
    | succ rem ih =>
      intro e t hsum hfr_t hdeg hout
      have he_lt : e < U.m := by omega
      let eF : Fin U.m := ⟨e, he_lt⟩
      let uF := U.ep1 eF; let vF := U.ep2 eF
      have huv : uF ≠ vF := U.no_loop eF
      have hu_mem : t.mem (pairB + e + e) = uF.val :=
        (hout _ (Or.inl (by omega))).trans (hpairs eF).1
      have hv_mem : t.mem (pairB + e + e + 1) = vF.val :=
        (hout _ (Or.inl (by omega))).trans (hpairs eF).2
      have hlen_le : ∀ x : Fin U.n, (undirAdjTake U e x).length ≤ 2 * e := fun x => by
        unfold undirAdjTake; rw [List.length_map]
        refine le_trans (List.length_filter_le _ _) ?_
        have hfl : ∀ l : List (Fin U.m),
            (l.flatMap fun e => [(U.ep1 e, U.ep2 e, e), (U.ep2 e, U.ep1 e, e)]).length =
              2 * l.length := by
          intro l; induction l with | nil => simp | cons _ _ ihl => simp [ihl]; omega
        rw [hfl, List.length_take, List.length_finRange]; omega
      have hdu_le := hlen_le uF; have hdv_le := hlen_le vF
      have hne_p : pairB + e + e + 1 ≠ degB + uF.val := by omega
      have hne_uv : degB + vF.val ≠ degB + uF.val := fun h => huv (Fin.ext (by omega)).symm
      set m1 := Function.update t.mem (degB + uF.val) (t.mem (degB + uF.val) + 1)
      set t1 : Memory.State := ⟨Function.update m1 (degB + vF.val) (t.mem (degB + vF.val) + 1),
        t.frontier⟩
      have hv_m1 : m1 (pairB + e + e + 1) = vF.val := by
        dsimp only [m1]; rw [Function.update_of_ne hne_p, hv_mem]
      have hdv_m1 : m1 (degB + vF.val) = t.mem (degB + vF.val) := by
        dsimp only [m1]; rw [Function.update_of_ne hne_uv]
      have hres1 : (Memory.spec 0).clientResult t
          (countUndirDegStep ((pairB, degB), e)) = e + 1 := by
        unfold countUndirDegStep
        rw [clientResult_bind_read, hu_mem, clientResult_bind_read, clientResult_bind_write,
          clientResult_bind_read]
        change ((Memory.spec 0).clientResult ⟨m1, t.frontier⟩ (do
          let dv ← Memory.read (degB + m1 (pairB + e + e + 1))
          Memory.write (degB + m1 (pairB + e + e + 1)) (dv + 1)
          pure (e + 1))) = e + 1
        rw [hv_m1, clientResult_bind_read, clientResult_bind_write, clientResult_pure]
      have hst1 : (Memory.spec 0).clientState t (countUndirDegStep ((pairB, degB), e)) = t1 := by
        unfold countUndirDegStep
        rw [clientState_bind_read, hu_mem, clientState_bind_read, clientState_bind_write,
          clientState_bind_read]
        change ((Memory.spec 0).clientState ⟨m1, t.frontier⟩ (do
          let dv ← Memory.read (degB + m1 (pairB + e + e + 1))
          Memory.write (degB + m1 (pairB + e + e + 1)) (dv + 1)
          pure (e + 1))) = t1
        rw [hv_m1, clientState_bind_read]; dsimp only
        rw [hdv_m1, clientState_bind_write, clientState_pure]
      have hvh1 : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (countUndirDegStep ((pairB, degB), e))) := by
        unfold countUndirDegStep
        refine validHistory_read_bind (by omega) ?_
        rw [hu_mem]
        refine validHistory_read_bind (by have := uF.isLt; omega) ?_
        refine validHistory_write_bind (by have := uF.isLt; omega)
          (hfit.of_le (by rw [hdeg uF]; omega)) ?_
        refine validHistory_read_bind (by dsimp only; omega) ?_
        change (Memory.spec w).ValidHistory ⟨m1, t.frontier⟩ ((Memory.spec w).clientHistory
          ⟨m1, t.frontier⟩ (do
            let dv ← Memory.read (degB + m1 (pairB + e + e + 1))
            Memory.write (degB + m1 (pairB + e + e + 1)) (dv + 1)
            pure (e + 1)))
        rw [hv_m1]
        refine validHistory_read_bind (by dsimp only; have := vF.isLt; omega) ?_
        dsimp only; rw [hdv_m1]
        exact validHistory_write_bind (by dsimp only; have := vF.isLt; omega)
          (hfit.of_le (by rw [hdeg vF]; omega)) (validHistory_pure _ _ _)
      have hmc1 : memoryCost (countUndirDegStep ((pairB, degB), e)) t ≤ 6 := by
        unfold countUndirDegStep
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_write, clientState_write,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_write, memoryCost_pure]
      have hsafe1 : countUndirDegSafe w ((pairB, degB), e) t := by
        dsimp only [countUndirDegSafe]; rw [hu_mem, hv_mem]
        exact ⟨hfit.of_le (by omega), hfit.of_le (by have := uF.isLt; omega),
          hfit.of_le (by rw [hdeg uF]; omega), hfit.of_le (by have := vF.isLt; omega),
          hfit.of_le (by rw [hdeg vF]; omega), hfit.of_le (by omega), hne_p⟩
      have hdeg1 : ∀ x : Fin U.n, t1.mem (degB + x.val) = (undirAdjTake U (e + 1) x).length := by
        intro x
        rw [undirAdjTake_succ U he_lt, List.length_append, List.length_append]
        dsimp only [t1, m1]
        by_cases hxu : x = uF
        · subst hxu
          rw [Function.update_of_ne (Ne.symm hne_uv), Function.update_self, hdeg uF,
            ite_eq_left rfl, ite_eq_right huv.symm]; simp
        · by_cases hxv : x = vF
          · subst hxv
            rw [Function.update_self, hdeg vF, ite_eq_right huv, ite_eq_left rfl]; simp
          · rw [Function.update_of_ne (fun h => hxv (Fin.ext (by omega))),
              Function.update_of_ne (fun h => hxu (Fin.ext (by omega))), hdeg x,
              ite_eq_right (Ne.symm hxu), ite_eq_right (Ne.symm hxv)]; simp
      have hout1 : ∀ a, a < degB ∨ degB + U.n ≤ a → t1.mem a = s.mem a := fun a ha => by
        dsimp only [t1, m1]
        rw [Function.update_of_ne (by have := vF.isLt; rcases ha with h | h <;> omega),
          Function.update_of_ne (by have := uF.isLt; rcases ha with h | h <;> omega)]
        exact hout a ha
      have hih := ih (e + 1) t1 (by omega) hfr_t hdeg1 hout1
      refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
        validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
        by unfold iterate; rw [memoryCost_bind', hres1, hst1]; have := hih.2.2.1; omega,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2⟩
  exact hgo U.m 0 s (Nat.zero_add _) rfl (fun u => by simpa [undirAdjTake] using hd0 u)
    (fun _ _ => rfl)

/-! ### Step 2: Scatter undirected half-edges into `(incNbrB, incEidB)` -/

/-- Single edge step scattering undirected incident entries into CSR arrays. -/
def scatterUndirStep : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog ℕ
  | (((pairB, curB), (incNbrB, incEidB)), e) => do
    let u ← Memory.read (pairB + e + e)
    let v ← Memory.read (pairB + e + e + 1)
    let pu ← Memory.read (curB + u)
    Memory.write (incNbrB + pu) v
    Memory.write (incEidB + pu) e
    Memory.write (curB + u) (pu + 1)
    let pv ← Memory.read (curB + v)
    Memory.write (incNbrB + pv) u
    Memory.write (incEidB + pv) e
    Memory.write (curB + v) (pv + 1)
    pure (e + 1)

/-- Realization precondition for `scatterUndirStep`. -/
@[expose] def scatterUndirSafe (w : ℕ) (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) (s : Memory.State) : Prop :=
  let (((pairB, curB), (incNbrB, incEidB)), e) := d
  let u := s.mem (pairB + e + e)
  let v := s.mem (pairB + e + e + 1)
  let pu := s.mem (curB + u)
  let pv := s.mem (curB + v)
  u ≠ v ∧ Fits w (pairB + e + e + 1) ∧ Fits w (curB + u) ∧ Fits w (curB + v) ∧
  Fits w (incNbrB + pu) ∧ Fits w (incEidB + pu) ∧ Fits w (pu + 1) ∧
  Fits w (incNbrB + pv) ∧ Fits w (incEidB + pv) ∧ Fits w (pv + 1) ∧ Fits w (e + 1) ∧
  curB + v ≠ incNbrB + pu ∧ curB + v ≠ incEidB + pu

theorem scatterUndirStep_realizes :
    Realizes .exact scatterUndirStep (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ)) scatterUndirSafe (fun _ _ => 0) := by
  unfold scatterUndirStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨pB, cB⟩, ⟨inB, ieB⟩⟩, e⟩
    dsimp only [scatterUndirSafe] at h ⊢
    obtain ⟨huv, hp, hcu, hcv, hnpu, hepu, hpu1, hnpv, hepv, hpv1, he1, hne1, hne2⟩ := h
    have hne3 : cB + s.mem (pB + e + e + 1) ≠ cB + s.mem (pB + e + e) := by omega
    first
    | exact hp.of_le (by omega) | exact hcu | exact hcv
    | exact hnpu | exact hepu | exact hpu1
    | ( rw [Function.update_of_ne hne3, Function.update_of_ne hne2, Function.update_of_ne hne1]
        first | exact hnpv | exact hepv | exact hpv1))

/-- Iterated pass scattering all undirected edge incidences into CSR arrays. -/
@[expose] def scatterUndirProg : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) → Memory.Prog ℕ
  | (env, m) => iterate scatterUndirStep env m 0

theorem scatterUndirProg_realizes :
    Realizes .exact scatterUndirProg (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => iterationSafe scatterUndirStep scatterUndirSafe w d.1 d.2 0 s)
      (fun _ _ => 0) := by
  unfold scatterUndirProg
  realize [scatterUndirStep_realizes]
  rcases d with ⟨env, m⟩
  refine iterationSafe_map (step := scatterUndirStep) (safe := scatterUndirSafe) ?_ ?_ _ _ _ h
  · intro _; rfl
  · intro _ _ hx; exact hx

theorem scatterUndir_spec (U : MultiGraph) {w pairB curB incNbrB incEidB : ℕ}
    (hdp : pairB + 2 * U.m ≤ curB) (hdc : curB + U.n ≤ incNbrB)
    (hdn : incNbrB + 2 * U.m ≤ incEidB)
    (hfit : Fits w (incEidB + 2 * U.m + 1))
    {s : Memory.State} (hfr : incEidB + 2 * U.m ≤ s.frontier)
    (hpairs : UndirPairsAt U pairB s.mem)
    (hcur0 : ∀ u : Fin U.n, s.mem (curB + u.val) = undirOffset U u.val) :
    let env := ((pairB, curB), (incNbrB, incEidB))
    let prog := scatterUndirProg (env, U.m)
    let t := (Memory.spec 0).clientState s prog
    iterationSafe scatterUndirStep scatterUndirSafe w env U.m 0 s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 10 * U.m ∧
    t.frontier = s.frontier ∧
    (∀ (u : Fin U.n) (k : ℕ) (hk : k < (undirAdj U u).length),
      t.mem (incNbrB + (undirOffset U u.val + k)) = ((undirAdj U u)[k]'hk).1.val ∧
      t.mem (incEidB + (undirOffset U u.val + k)) = ((undirAdj U u)[k]'hk).2.val) ∧
    (∀ a, a < curB ∨ incEidB + 2 * U.m ≤ a → t.mem a = s.mem a) := by
  let env := ((pairB, curB), (incNbrB, incEidB))
  have hgo : ∀ (rem e : ℕ) (t : Memory.State),
      e + rem = U.m → t.frontier = s.frontier →
      (∀ u : Fin U.n, t.mem (curB + u.val) = undirOffset U u.val + (undirAdjTake U e u).length) →
      (∀ (u : Fin U.n) (k : ℕ) (hk : k < (undirAdjTake U e u).length),
        t.mem (incNbrB + (undirOffset U u.val + k)) = ((undirAdjTake U e u)[k]'hk).1.val ∧
        t.mem (incEidB + (undirOffset U u.val + k)) = ((undirAdjTake U e u)[k]'hk).2.val) →
      (∀ a, a < curB ∨ incEidB + 2 * U.m ≤ a → t.mem a = s.mem a) →
      let prog := iterate scatterUndirStep env rem e
      let tEnd := (Memory.spec 0).clientState t prog
      iterationSafe scatterUndirStep scatterUndirSafe w env rem e t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 10 * rem ∧
      tEnd.frontier = s.frontier ∧
      (∀ (u : Fin U.n) (k : ℕ) (hk : k < (undirAdj U u).length),
        tEnd.mem (incNbrB + (undirOffset U u.val + k)) = ((undirAdj U u)[k]'hk).1.val ∧
        tEnd.mem (incEidB + (undirOffset U u.val + k)) = ((undirAdj U u)[k]'hk).2.val) ∧
      (∀ a, a < curB ∨ incEidB + 2 * U.m ≤ a → tEnd.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro e t hsum hfr_t _ hinc hout
      have he : e = U.m := by omega
      subst he
      refine ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure],
        by unfold iterate; rw [clientState_pure, hfr_t], fun u k hk => ?_,
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout a ha⟩
      unfold iterate; rw [clientState_pure]
      have hk' : k < (undirAdjTake U U.m u).length := by rwa [undirAdjTake_full]
      simpa [undirAdjTake_full] using hinc u k hk'
    | succ rem ih =>
      intro e t hsum hfr_t hcur hinc hout
      have he_lt : e < U.m := by omega
      let eF : Fin U.m := ⟨e, he_lt⟩
      let uF := U.ep1 eF; let vF := U.ep2 eF
      have huv : uF ≠ vF := U.no_loop eF
      have hu_mem : t.mem (pairB + e + e) = uF.val :=
        (hout _ (Or.inl (by omega))).trans (hpairs eF).1
      have hv_mem : t.mem (pairB + e + e + 1) = vF.val :=
        (hout _ (Or.inl (by omega))).trans (hpairs eF).2
      have hlen_lt : ∀ x : Fin U.n, (x = uF ∨ x = vF) →
          (undirAdjTake U e x).length < (undirAdj U x).length := fun x hx => by
        have h1 : (undirAdjTake U (e + 1) x).length ≤ (undirAdj U x).length := by
          rw [← undirAdjTake_full]
          have hsub : ((List.finRange U.m).take (e + 1)).Sublist
              ((List.finRange U.m).take U.m) := by
            rw [List.take_of_length_le (by simp : (List.finRange U.m).length ≤ U.m)]
            exact List.take_sublist _ _
          unfold undirAdjTake
          exact ((hsub.flatMap _).filter _ |>.map _).length_le
        rw [undirAdjTake_succ U he_lt, List.length_append, List.length_append] at h1
        rcases hx with rfl | rfl
        · rw [ite_eq_left rfl, ite_eq_right huv.symm] at h1; simp at h1; omega
        · rw [ite_eq_right huv, ite_eq_left rfl] at h1; simp at h1; omega
      have hpu_val : t.mem (curB + uF.val) = undirOffset U uF.val + (undirAdjTake U e uF).length :=
        hcur uF
      have hpv_val : t.mem (curB + vF.val) = undirOffset U vF.val + (undirAdjTake U e vF).length :=
        hcur vF
      set pu := undirOffset U uF.val + (undirAdjTake U e uF).length
      set pv := undirOffset U vF.val + (undirAdjTake U e vF).length
      have hpu_lt : pu < 2 * U.m := by
        have h1 := undirOffset_mono U (Nat.succ_le_of_lt uF.isLt)
        rw [undirOffset_succ U uF, undirOffset_full U] at h1
        have := hlen_lt uF (Or.inl rfl); omega
      have hpv_lt : pv < 2 * U.m := by
        have h1 := undirOffset_mono U (Nat.succ_le_of_lt vF.isLt)
        rw [undirOffset_succ U vF, undirOffset_full U] at h1
        have := hlen_lt vF (Or.inr rfl); omega
      have hpu_ne_pv : pu ≠ pv := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hgt
        · have h1 := undirOffset_mono U (Nat.succ_le_of_lt hlt)
          rw [undirOffset_succ U uF] at h1
          have := hlen_lt uF (Or.inl rfl); omega
        · have h1 := undirOffset_mono U (Nat.succ_le_of_lt hgt)
          rw [undirOffset_succ U vF] at h1
          have := hlen_lt vF (Or.inr rfl); omega
      set m1 := Function.update t.mem (incNbrB + pu) vF.val
      set m2 := Function.update m1 (incEidB + pu) e
      set m3 := Function.update m2 (curB + uF.val) (pu + 1)
      set m4 := Function.update m3 (incNbrB + pv) uF.val
      set m5 := Function.update m4 (incEidB + pv) e
      set t1 : Memory.State := ⟨Function.update m5 (curB + vF.val) (pv + 1), t.frontier⟩
      have hne_c : curB + vF.val ≠ curB + uF.val := fun h => huv (Fin.ext (by omega)).symm
      have hpv_m3 : m3 (curB + vF.val) = pv := by
        dsimp only [m3, m2, m1]
        rw [Function.update_of_ne hne_c, Function.update_of_ne (by have := vF.isLt; omega),
          Function.update_of_ne (by have := vF.isLt; omega), hpv_val]
      have hres1 : (Memory.spec 0).clientResult t (scatterUndirStep (env, e)) = e + 1 := by
        unfold scatterUndirStep
        rw [clientResult_bind_read, hu_mem, clientResult_bind_read, hv_mem,
          clientResult_bind_read, hpu_val, clientResult_bind_write, clientResult_bind_write,
          clientResult_bind_write, clientResult_bind_read]
        change ((Memory.spec 0).clientResult ⟨m3, t.frontier⟩ (do
          Memory.write (incNbrB + m3 (curB + vF.val)) uF.val
          Memory.write (incEidB + m3 (curB + vF.val)) e
          Memory.write (curB + vF.val) (m3 (curB + vF.val) + 1)
          pure (e + 1))) = e + 1
        rw [hpv_m3, clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
          clientResult_pure]
      have hst1 : (Memory.spec 0).clientState t (scatterUndirStep (env, e)) = t1 := by
        unfold scatterUndirStep
        rw [clientState_bind_read, hu_mem, clientState_bind_read, hv_mem,
          clientState_bind_read, hpu_val, clientState_bind_write, clientState_bind_write,
          clientState_bind_write, clientState_bind_read]
        change ((Memory.spec 0).clientState ⟨m3, t.frontier⟩ (do
          Memory.write (incNbrB + m3 (curB + vF.val)) uF.val
          Memory.write (incEidB + m3 (curB + vF.val)) e
          Memory.write (curB + vF.val) (m3 (curB + vF.val) + 1)
          pure (e + 1))) = t1
        rw [hpv_m3, clientState_bind_write, clientState_bind_write, clientState_bind_write,
          clientState_pure]
      have hvh1 : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (scatterUndirStep (env, e))) := by
        unfold scatterUndirStep
        refine validHistory_read_bind (by omega) ?_; rw [hu_mem]
        refine validHistory_read_bind (by omega) ?_; rw [hv_mem]
        refine validHistory_read_bind (by have := uF.isLt; omega) ?_; rw [hpu_val]
        refine validHistory_write_bind (by omega) (hfit.of_le (by have := vF.isLt; omega)) ?_
        refine validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega)) ?_
        refine validHistory_write_bind (by dsimp only; have := uF.isLt; omega)
          (hfit.of_le (by omega)) ?_
        refine validHistory_read_bind (by dsimp only; have := vF.isLt; omega) ?_
        change (Memory.spec w).ValidHistory ⟨m3, t.frontier⟩ ((Memory.spec w).clientHistory
          ⟨m3, t.frontier⟩ (do
            Memory.write (incNbrB + m3 (curB + vF.val)) uF.val
            Memory.write (incEidB + m3 (curB + vF.val)) e
            Memory.write (curB + vF.val) (m3 (curB + vF.val) + 1)
            pure (e + 1)))
        rw [hpv_m3]
        refine validHistory_write_bind (by dsimp only; omega)
          (hfit.of_le (by have := uF.isLt; omega)) ?_
        refine validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega)) ?_
        exact validHistory_write_bind (by dsimp only; have := vF.isLt; omega)
          (hfit.of_le (by omega)) (validHistory_pure _ _ _)
      have hmc1 : memoryCost (scatterUndirStep (env, e)) t ≤ 10 := by
        unfold scatterUndirStep
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_write, clientState_write,
          memoryCost_bind', memoryCost_write, clientState_write,
          memoryCost_bind', memoryCost_write, clientState_write,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_write, clientState_write,
          memoryCost_bind', memoryCost_write, clientState_write,
          memoryCost_bind', memoryCost_write, memoryCost_pure]
      have hsafe1 : scatterUndirSafe w (env, e) t := by
        dsimp only [scatterUndirSafe, env]; rw [hu_mem, hv_mem, hpu_val, hpv_val]
        exact ⟨Fin.val_ne_of_ne huv, hfit.of_le (by omega),
          hfit.of_le (by have := uF.isLt; omega), hfit.of_le (by have := vF.isLt; omega),
          hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega), by have := vF.isLt; omega, by have := vF.isLt; omega⟩
      have hcur1 : ∀ x : Fin U.n,
          t1.mem (curB + x.val) = undirOffset U x.val + (undirAdjTake U (e + 1) x).length := by
        intro x; rw [undirAdjTake_succ U he_lt, List.length_append, List.length_append]
        dsimp only [t1, m5, m4, m3, m2, m1]
        by_cases hxv : x = vF
        · subst hxv
          rw [Function.update_self, ite_eq_right huv, ite_eq_left rfl]; dsimp only [pv]; simp; omega
        · rw [Function.update_of_ne (fun h => hxv (Fin.ext (by omega))),
            Function.update_of_ne (by have := x.isLt; omega),
            Function.update_of_ne (by have := x.isLt; omega)]
          by_cases hxu : x = uF
          · subst hxu
            rw [Function.update_self, ite_eq_left rfl, ite_eq_right huv.symm]
            dsimp only [pu]; simp; omega
          · rw [Function.update_of_ne (fun h => hxu (Fin.ext (by omega))),
              Function.update_of_ne (by have := x.isLt; omega),
              Function.update_of_ne (by have := x.isLt; omega), hcur x,
              ite_eq_right (Ne.symm hxu), ite_eq_right (Ne.symm hxv)]; simp
      have hinc1 : ∀ (x : Fin U.n) (k : ℕ) (hk : k < (undirAdjTake U (e + 1) x).length),
          t1.mem (incNbrB + (undirOffset U x.val + k)) =
            ((undirAdjTake U (e + 1) x)[k]'hk).1.val ∧
          t1.mem (incEidB + (undirOffset U x.val + k)) =
            ((undirAdjTake U (e + 1) x)[k]'hk).2.val := by
        intro x k hk
        have hpos_ne : ∀ (y : Fin U.n), y ≠ x → ∀ k' < (undirAdj U y).length,
            k < (undirAdj U x).length → undirOffset U x.val + k ≠ undirOffset U y.val + k' := by
          intro y hy k' hk' hkx
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hy) with hlt | hgt
          · have h1 := undirOffset_mono U (Nat.succ_le_of_lt hlt)
            rw [undirOffset_succ U y] at h1; omega
          · have h1 := undirOffset_mono U (Nat.succ_le_of_lt hgt)
            rw [undirOffset_succ U x] at h1; omega
        have hk_full : k < (undirAdj U x).length := by
          have hsub : ((List.finRange U.m).take (e + 1)).Sublist
              ((List.finRange U.m).take U.m) := by
            rw [List.take_of_length_le (by simp : (List.finRange U.m).length ≤ U.m)]
            exact List.take_sublist _ _
          have hle : (undirAdjTake U (e + 1) x).length ≤ (undirAdj U x).length := by
            rw [← undirAdjTake_full]; unfold undirAdjTake
            exact ((hsub.flatMap _).filter _ |>.map _).length_le
          omega
        have hsucc_eq : undirAdjTake U (e + 1) x = undirAdjTake U e x ++
            (if uF = x then [(vF, eF)] else []) ++ (if vF = x then [(uF, eF)] else []) :=
          undirAdjTake_succ U he_lt x
        by_cases hxu : x = uF
        · subst hxu
          have hlist : undirAdjTake U (e + 1) uF = undirAdjTake U e uF ++ [(vF, eF)] := by
            rw [hsucc_eq, ite_eq_left rfl, ite_eq_right huv.symm, List.append_nil]
          have hk' : k < (undirAdjTake U e uF ++ [(vF, eF)]).length := by rwa [← hlist]
          have hget : (undirAdjTake U (e + 1) uF)[k]'hk =
              (undirAdjTake U e uF ++ [(vF, eF)])[k]'hk' := by simp [hlist]
          rw [hget]; rw [List.length_append, List.length_singleton] at hk'
          have hne_pv : undirOffset U uF.val + k ≠ pv :=
            hpos_ne vF huv.symm _ (hlen_lt vF (Or.inr rfl)) hk_full
          by_cases hkl : k < (undirAdjTake U e uF).length
          · rw [List.getElem_append_left hkl]; dsimp only [t1, m5, m4, m3, m2, m1]
            exact ⟨by
                rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                exact (hinc uF k hkl).1,
              by
                rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                exact (hinc uF k hkl).2⟩
          · have hke : k = (undirAdjTake U e uF).length := by omega
            subst hke
            simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
            dsimp only [t1, m5, m4, m3, m2, m1, pu]
            exact ⟨by
                rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega), Function.update_self],
              by
                rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_self]⟩
        · by_cases hxv : x = vF
          · subst hxv
            have hlist : undirAdjTake U (e + 1) vF = undirAdjTake U e vF ++ [(uF, eF)] := by
              rw [hsucc_eq, ite_eq_right huv, List.append_nil, ite_eq_left rfl]
            have hk' : k < (undirAdjTake U e vF ++ [(uF, eF)]).length := by rwa [← hlist]
            have hget : (undirAdjTake U (e + 1) vF)[k]'hk =
                (undirAdjTake U e vF ++ [(uF, eF)])[k]'hk' := by simp [hlist]
            rw [hget]; rw [List.length_append, List.length_singleton] at hk'
            have hne_pu : undirOffset U vF.val + k ≠ pu :=
              hpos_ne uF huv _ (hlen_lt uF (Or.inl rfl)) hk_full
            by_cases hkl : k < (undirAdjTake U e vF).length
            · rw [List.getElem_append_left hkl]; dsimp only [t1, m5, m4, m3, m2, m1]
              exact ⟨by
                  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                    Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                    Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                  exact (hinc vF k hkl).1,
                by
                  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                    Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                    Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                  exact (hinc vF k hkl).2⟩
            · have hke : k = (undirAdjTake U e vF).length := by omega
              subst hke
              simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
              dsimp only [t1, m5, m4, m3, m2, m1, pv]
              exact ⟨by
                  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                    Function.update_self],
                by rw [Function.update_of_ne (by omega), Function.update_self]⟩
          · have hlist : undirAdjTake U (e + 1) x = undirAdjTake U e x := by
              rw [hsucc_eq, ite_eq_right (Ne.symm hxu), ite_eq_right (Ne.symm hxv),
                List.append_nil, List.append_nil]
            have hk' : k < (undirAdjTake U e x).length := by rwa [← hlist]
            have hget : (undirAdjTake U (e + 1) x)[k]'hk = (undirAdjTake U e x)[k]'hk' := by
              simp [hlist]
            rw [hget]
            have hne_pu : undirOffset U x.val + k ≠ pu :=
              hpos_ne uF (Ne.symm hxu) _ (hlen_lt uF (Or.inl rfl)) hk_full
            have hne_pv : undirOffset U x.val + k ≠ pv :=
              hpos_ne vF (Ne.symm hxv) _ (hlen_lt vF (Or.inr rfl)) hk_full
            have hx_lt : undirOffset U x.val + k < 2 * U.m := by
              have h1 := undirOffset_mono U (Nat.succ_le_of_lt x.isLt)
              rw [undirOffset_succ U x, undirOffset_full U] at h1; omega
            dsimp only [t1, m5, m4, m3, m2, m1]
            exact ⟨by
                rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                exact (hinc x k hk').1,
              by
                rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                exact (hinc x k hk').2⟩
      have hout1 : ∀ a, a < curB ∨ incEidB + 2 * U.m ≤ a → t1.mem a = s.mem a := fun a ha => by
        dsimp only [t1, m5, m4, m3, m2, m1]
        rw [Function.update_of_ne (by have := vF.isLt; rcases ha with h | h <;> omega),
          Function.update_of_ne (by rcases ha with h | h <;> omega),
          Function.update_of_ne (by rcases ha with h | h <;> omega),
          Function.update_of_ne (by have := uF.isLt; rcases ha with h | h <;> omega),
          Function.update_of_ne (by rcases ha with h | h <;> omega),
          Function.update_of_ne (by rcases ha with h | h <;> omega)]
        exact hout a ha
      have hih := ih (e + 1) t1 (by omega) hfr_t hcur1 hinc1 hout1
      refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
        validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
        by unfold iterate; rw [memoryCost_bind', hres1, hst1]; have := hih.2.2.1; omega,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2⟩
  exact hgo U.m 0 s (Nat.zero_add _) rfl (fun u => by simpa [undirAdjTake] using hcur0 u)
    (fun _ _ h => by simp [undirAdjTake] at h) (fun _ _ => rfl)

/-! ### Top-level `buildUndirIncProg` -/

/-- Build symmetric incidence CSR `(incOffB, incNbrB, incEidB)` and exact vertex degree array
`degB` (preserving `degB`, using `curB` as scratch cursor) in `O(n + m)`. -/
def buildUndirIncProg : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog Unit
  | ((((pairB, degB), (curB, incOffB)), (incNbrB, incEidB)), (n, m)) => do
    let _ ← fillRange ((degB, 0), n)
    let _ ← countUndirDegProg ((pairB, degB), m)
    let _ ← prefixSum ((degB, incOffB), n)
    let _ ← copyRange ((incOffB, curB), n)
    let _ ← scatterUndirProg (((pairB, curB), (incNbrB, incEidB)), m)
    pure ()

/-- Realization precondition for `buildUndirIncProg`. -/
@[expose] def buildUndirIncSafe (w : ℕ)
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let ((((pairB, degB), (curB, incOffB)), (incNbrB, incEidB)), (n, m)) := d
  pairB + 2 * m ≤ degB ∧ degB + n ≤ incOffB ∧ incOffB + n + 1 ≤ curB ∧
  curB + n ≤ incNbrB ∧ incNbrB + 2 * m ≤ incEidB ∧ incEidB + 2 * m ≤ s.frontier ∧
  Memory.WellFormed w s ∧ Fits w (incEidB + 2 * m + 2) ∧
  ∃ U : MultiGraph, U.n = n ∧ U.m = m ∧ UndirPairsAt U pairB s.mem

private theorem buildUndirInc_internal (U : MultiGraph)
    {w pairB degB curB incOffB incNbrB incEidB : ℕ}
    (hdp : pairB + 2 * U.m ≤ degB) (hdo : degB + U.n ≤ incOffB)
    (hdc : incOffB + U.n + 1 ≤ curB) (hdn : curB + U.n ≤ incNbrB)
    (hde : incNbrB + 2 * U.m ≤ incEidB)
    {s : Memory.State} (hwf : Memory.WellFormed w s)
    (hfr : incEidB + 2 * U.m ≤ s.frontier)
    (hfit : Fits w (incEidB + 2 * U.m + 2))
    (hpairs : UndirPairsAt U pairB s.mem) :
    let s1 := (Memory.spec 0).clientState s (fillRange ((degB, 0), U.n))
    let s2 := (Memory.spec 0).clientState s1 (countUndirDegProg ((pairB, degB), U.m))
    let s3 := (Memory.spec 0).clientState s2 (prefixSum ((degB, incOffB), U.n))
    let s4 := (Memory.spec 0).clientState s3 (copyRange ((incOffB, curB), U.n))
    let prog := buildUndirIncProg ((((pairB, degB), (curB, incOffB)), (incNbrB, incEidB)),
      (U.n, U.m))
    let t := (Memory.spec 0).clientState s prog
    iterationSafe countUndirDegStep countUndirDegSafe w (pairB, degB) U.m 0 s1 ∧
    Fits w (((List.range U.n).map fun i => s2.mem (degB + i)).sum) ∧
    iterationSafe scatterUndirStep scatterUndirSafe w ((pairB, curB), (incNbrB, incEidB)) U.m 0 s4 ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 5 * U.n + 16 * U.m + 1 ∧
    t.frontier = s.frontier ∧
    UndirIncAt U incOffB incNbrB incEidB t.mem ∧
    (∀ u : Fin U.n, t.mem (degB + u.val) = U.cutDeg {u}) ∧
    (∀ a, a < degB ∨ incEidB + 2 * U.m ≤ a → t.mem a = s.mem a) := by
  set s1 := (Memory.spec 0).clientState s (fillRange ((degB, 0), U.n))
  have hf1 := fillRange_mem (base := degB) (val := 0) (len := U.n) s
  have hvh1 : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
      (fillRange ((degB, 0), U.n))) := validHistory_fillRange (by omega) (fits_zero w)
  have hmc1 := memoryCost_fillRange degB 0 U.n s
  have hpairs1 : UndirPairsAt U pairB s1.mem := fun e => by
    rw [hf1.2.2 _ (Or.inl (by have := e.isLt; omega)),
      hf1.2.2 _ (Or.inl (by have := e.isLt; omega))]; exact hpairs e
  set s2 := (Memory.spec 0).clientState s1 (countUndirDegProg ((pairB, degB), U.m))
  have h2 := countUndirDeg_spec U (w := w) (pairB := pairB) (degB := degB) hdp
    (hfit.of_le (by omega)) (by rw [hf1.1]; omega) hpairs1 (fun u => hf1.2.1 u.val u.isLt)
  have hsum_eq : ∀ i ≤ U.n,
      ((List.range i).map fun j => s2.mem (degB + j)).sum = undirOffset U i := by
    intro i hi
    have hlt_i : ∀ j ∈ List.range i, j < U.n := fun j hj => by
      simp only [List.mem_range] at hj; omega
    have htake : (List.finRange U.n).take i =
        (List.range i).pmap (fun j hj => (⟨j, hj⟩ : Fin U.n)) hlt_i := by
      refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => by simp
    unfold undirOffset; rw [htake]
    have hgo : ∀ (l : List ℕ) (hl : ∀ j ∈ l, j < U.n),
        (l.map fun j => s2.mem (degB + j)) =
          (l.pmap (fun j hj => (⟨j, hj⟩ : Fin U.n)) hl).map fun u => (undirAdj U u).length := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons a l ihl =>
        intro hl; simp only [List.map_cons, List.pmap_cons]
        exact congrArg₂ List.cons (h2.2.2.2.2.1 ⟨a, hl a List.mem_cons_self⟩)
          (ihl fun j hj => hl j (List.mem_cons_of_mem _ hj))
    rw [hgo (List.range i) hlt_i]
  have htot_sum : ((List.range U.n).map fun j => s2.mem (degB + j)).sum = 2 * U.m := by
    rw [hsum_eq U.n le_rfl, undirOffset_full]
  set s3 := (Memory.spec 0).clientState s2 (prefixSum ((degB, incOffB), U.n))
  have h3_mem := prefixSum_spec (cntBase := degB) (offBase := incOffB) (n := U.n) (Or.inl hdo) s2
  have h3_vh := validHistory_prefixSum (w := w) (s := s2) (Or.inl hdo)
    (by rw [h2.2.2.2.1, hf1.1]; omega) (by rw [h2.2.2.2.1, hf1.1]; omega)
    (by rw [htot_sum]; exact hfit.of_le (by omega))
  have h3_mc := memoryCost_prefixSum degB incOffB U.n s2
  have hwf3 : Memory.WellFormed w s3 :=
    wellFormed_clientState (wellFormed_clientState (wellFormed_clientState hwf hvh1) h2.2.1) h3_vh
  set s4 := (Memory.spec 0).clientState s3 (copyRange ((incOffB, curB), U.n))
  have h4_mem := copyRange_mem (src := incOffB) (dst := curB) (len := U.n) (Or.inl (by omega)) s3
  have h4_vh := validHistory_copyRange (w := w) (src := incOffB) (dst := curB) (len := U.n)
    (s := s3) hwf3 (by rw [h3_mem.1, h2.2.2.2.1, hf1.1]; omega)
    (by rw [h3_mem.1, h2.2.2.2.1, hf1.1]; omega)
  have h4_mc := memoryCost_copyRange incOffB curB U.n s3
  have hpairs4 : UndirPairsAt U pairB s4.mem := fun e => by
    rw [h4_mem.2.2 _ (Or.inl (by have := e.isLt; omega)),
      h3_mem.2.2.2 _ (Or.inl (by have := e.isLt; omega)),
      h2.2.2.2.2.2 _ (Or.inl (by have := e.isLt; omega)),
      h4_mem.2.2 _ (Or.inl (by have := e.isLt; omega)),
      h3_mem.2.2.2 _ (Or.inl (by have := e.isLt; omega)),
      h2.2.2.2.2.2 _ (Or.inl (by have := e.isLt; omega))]
    exact hpairs1 e
  have hcur4 : ∀ u : Fin U.n, s4.mem (curB + u.val) = undirOffset U u.val := fun u => by
    rw [h4_mem.2.1 u.val u.isLt, h3_mem.2.2.1 u.val (le_of_lt u.isLt),
      hsum_eq u.val (le_of_lt u.isLt)]
  have h5 := scatterUndir_spec U (w := w) (pairB := pairB) (curB := curB)
    (incNbrB := incNbrB) (incEidB := incEidB) (by omega) hdn hde (hfit.of_le (by omega))
    (by rw [h4_mem.1, h3_mem.1, h2.2.2.2.1, hf1.1]; omega) hpairs4 hcur4
  have hst_eq : (Memory.spec 0).clientState s
      (buildUndirIncProg ((((pairB, degB), (curB, incOffB)), (incNbrB, incEidB)), (U.n, U.m))) =
      (Memory.spec 0).clientState s4
        (scatterUndirProg (((pairB, curB), (incNbrB, incEidB)), U.m)) := by
    unfold buildUndirIncProg
    rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind, clientState_bind,
      clientState_pure]
  refine ⟨h2.1, by rw [htot_sum]; exact hfit.of_le (by omega), h5.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold buildUndirIncProg
    exact validHistory_bind_step hvh1 (validHistory_bind_step h2.2.1 (validHistory_bind_step h3_vh
      (validHistory_bind_step h4_vh (validHistory_bind_step h5.2.1 (validHistory_pure _ _ _)))))
  · unfold buildUndirIncProg
    rw [memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind',
      memoryCost_pure]
    have mc2 := h2.2.2.1; have mc5 := h5.2.2.1
    dsimp only [s1, s2, s3, s4] at mc2 h3_mc h4_mc mc5; omega
  · rw [hst_eq, h5.2.2.2.1, h4_mem.1, h3_mem.1, h2.2.2.2.1, hf1.1]
  · rw [hst_eq]
    refine ⟨fun i hi => ?_, h5.2.2.2.2.1⟩
    rw [h5.2.2.2.2.2 _ (Or.inl (by omega)), h4_mem.2.2 _ (Or.inl (by omega)),
      h3_mem.2.2.1 i hi, hsum_eq i hi]
  · intro u; rw [hst_eq, h5.2.2.2.2.2 _ (Or.inl (by have := u.isLt; omega)),
      h4_mem.2.2 _ (Or.inl (by have := u.isLt; omega)),
      h3_mem.2.2.2 _ (Or.inl (by have := u.isLt; omega)),
      h2.2.2.2.2.1 u, length_undirAdj_eq_cutDeg]
  · intro a ha; rw [hst_eq]
    rcases ha with hlt | hge
    · rw [h5.2.2.2.2.2 a (Or.inl (by omega)), h4_mem.2.2 a (Or.inl (by omega)),
        h3_mem.2.2.2 a (Or.inl (by omega)), h2.2.2.2.2.2 a (Or.inl hlt), hf1.2.2 a (Or.inl hlt)]
    · rw [h5.2.2.2.2.2 a (Or.inr hge), h4_mem.2.2 a (Or.inr (by omega)),
        h3_mem.2.2.2 a (Or.inr (by omega)), h2.2.2.2.2.2 a (Or.inr (by omega)),
        hf1.2.2 a (Or.inr (by omega))]

theorem buildUndirIncProg_realizes :
    Realizes .exact buildUndirIncProg
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit)) buildUndirIncSafe (fun _ _ => 0) := by
  unfold buildUndirIncProg
  realize [fillRange_realizes, countUndirDegProg_realizes, prefixSum_realizes,
    copyRange_realizes, scatterUndirProg_realizes]
  all_goals (
    rcases d with ⟨⟨⟨⟨pB, dB⟩, ⟨cB, ioB⟩⟩, ⟨inB, ieB⟩⟩, ⟨n, m⟩⟩
    dsimp only [buildUndirIncSafe] at h ⊢
    obtain ⟨hdp, hdo, hdc, hdn, hde, hfr, hwf, hfit, U, rfl, rfl, hpairs⟩ := h
    have hi := buildUndirInc_internal U hdp hdo hdc hdn hde hwf hfr hfit hpairs
    first
    | exact hfit.of_le (by omega)
    | exact Or.inl hdo
    | exact hi.1
    | exact hi.2.1
    | exact hi.2.2.1)

theorem buildUndirIncProg_spec (U : MultiGraph)
    {w pairB degB curB incOffB incNbrB incEidB : ℕ}
    (hdp : pairB + 2 * U.m ≤ degB) (hdo : degB + U.n ≤ incOffB)
    (hdc : incOffB + U.n + 1 ≤ curB) (hdn : curB + U.n ≤ incNbrB)
    (hde : incNbrB + 2 * U.m ≤ incEidB)
    {s : Memory.State} (hwf : Memory.WellFormed w s)
    (hfr : incEidB + 2 * U.m ≤ s.frontier)
    (hfit : Fits w (incEidB + 2 * U.m + 2))
    (hpairs : UndirPairsAt U pairB s.mem) :
    let prog := buildUndirIncProg ((((pairB, degB), (curB, incOffB)), (incNbrB, incEidB)),
      (U.n, U.m))
    let t := (Memory.spec 0).clientState s prog
    buildUndirIncSafe w ((((pairB, degB), (curB, incOffB)), (incNbrB, incEidB)), (U.n, U.m)) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 5 * U.n + 16 * U.m + 1 ∧
    t.frontier = s.frontier ∧
    UndirIncAt U incOffB incNbrB incEidB t.mem ∧
    (∀ u : Fin U.n, t.mem (degB + u.val) = U.cutDeg {u}) ∧
    (∀ a, a < degB ∨ incEidB + 2 * U.m ≤ a → t.mem a = s.mem a) := by
  have hi := buildUndirInc_internal U hdp hdo hdc hdn hde hwf hfr hfit hpairs
  exact ⟨⟨hdp, hdo, hdc, hdn, hde, hfr, hwf, hfit, U, rfl, rfl, hpairs⟩,
    hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1,
    hi.2.2.2.2.2.2.2.2⟩

end Papers.arxiv_2605_13074
