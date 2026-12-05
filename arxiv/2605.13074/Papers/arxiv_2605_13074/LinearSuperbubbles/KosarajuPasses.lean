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

public import Papers.arxiv_2605_13074.LinearSuperbubbles.DFSProg
public import Papers.arxiv_2605_13074.LinearSuperbubbles.SCCSpec
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Engine 2 (Word-RAM): Kosaraju Passes 1 & 2 and Transpose CSR Helpers

Pure lemmas, workspace layout, and Word-RAM passes 1–2 for Kosaraju's SCC algorithm:

1. Exact correspondence between `revPairs G` and `transposeAdj G.adj (List.finRange G.n)`
   (`adjFromPairs_revPairs`) and `IsSCCCondensation G.adj (kosarajuComps G)`.
2. Pass 1 (`kDfs1Step`, `revCopyStep`): forward CSR DFS across `0 .. n - 1` and reverse copy
   producing `topologicalSort G.adj (List.finRange G.n)` in `kOrdB`.
3. Pass 2 (`emitRevRowStep`): emits `revPairs G` into `kRevPairB` in `O(n + m)` for
   `buildCSRFromPairs` to construct the exact transpose CSR.

## Main definitions

* `Papers.«arxiv-2605.13074».fwdPairs`, `Papers.«arxiv-2605.13074».revPairs`: flat forward and
  reversed arc lists.
* `Papers.«arxiv-2605.13074».kosarajuComps`, `Papers.«arxiv-2605.13074».compPrefixLen`: SCC list
  in Pass-3 output order and cumulative component offset prefix.
* `Papers.«arxiv-2605.13074».kosarajuSpace`, `Papers.«arxiv-2605.13074».kVisB`, ...,
  `Papers.«arxiv-2605.13074».kRevCurB`: Kosaraju workspace address map.

## Main results

* `Papers.«arxiv-2605.13074».isSCCCondensation_kosarajuComps`: `IsSCCCondensation` for
  `kosarajuComps G`.
* `Papers.«arxiv-2605.13074».adjFromPairs_revPairs`: literal equality with `transposeAdj`.
* `Papers.«arxiv-2605.13074».kDfs1_spec`, `Papers.«arxiv-2605.13074».revCopy_spec`,
  `Papers.«arxiv-2605.13074».emitRevRows_spec`: Pass 1–2 functional, framing, and cost specs.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.Lean.DFS Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

/-! ### Pure lemmas connecting `fwdPairs`/`revPairs`, `transposeAdj`, and `kosarajuComps` -/

/-- Flat forward arc list `(u, v)` in CSR row order. -/
@[expose] def fwdPairs (G : Graph) : List (Fin G.n × Fin G.n) :=
  (List.finRange G.n).flatMap fun u => (G.adj u).map fun v => (u, v)

/-- Flat reversed arc list whose `adjFromPairs` equals `transposeAdj G.adj (List.finRange G.n)`. -/
@[expose] def revPairs (G : Graph) : List (Fin G.n × Fin G.n) :=
  (fwdPairs G).reverse.map Prod.swap

/-- SCC list matching `dfsVisitProg` output order (`List.reverse` of each `sccs` component). -/
@[expose] def kosarajuComps (G : Graph) : List (List (Fin G.n)) :=
  (sccs G.adj (List.finRange G.n)).map List.reverse

theorem kosarajuComps_eq (G : Graph) :
    kosarajuComps G = (sccs G.adj (List.finRange G.n)).map List.reverse := rfl

/-- Cumulative vertex count prefix `((comps.take c).map List.length).sum`. -/
@[expose] def compPrefixLen {α : Type*} (comps : List (List α)) (c : ℕ) : ℕ :=
  ((comps.take c).map List.length).sum

theorem compPrefixLen_eq {α : Type*} (comps : List (List α)) (c : ℕ) :
    compPrefixLen comps c = ((comps.take c).map List.length).sum := rfl

theorem isSCCCondensation_kosarajuComps (G : Graph) :
    IsSCCCondensation G.adj (kosarajuComps G) := by
  have h := isSCCCondensation_sccs (adj := G.adj) (vs := List.finRange G.n)
    (fun v => List.mem_finRange v)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨c₀, hc0, rfl⟩ := List.mem_map.mp hc
    exact List.reverse_ne_nil_iff.mpr (h.ne_nil c₀ hc0)
  · have hnd : ∀ l : List (List (Fin G.n)),
        l.flatten.Nodup → (l.map List.reverse).flatten.Nodup := by
      intro l
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a r ih =>
        intro h1
        rw [List.flatten_cons, List.nodup_append] at h1
        rw [List.map_cons, List.flatten_cons, List.nodup_append]
        refine ⟨List.nodup_reverse.mpr h1.1, ih h1.2.1, fun x hx y hy hxy => ?_⟩
        have hy' : y ∈ r.flatten := by
          obtain ⟨c, hc, hyc⟩ := List.mem_flatten.mp hy
          obtain ⟨c₀, hc0, rfl⟩ := List.mem_map.mp hc
          exact List.mem_flatten.mpr ⟨c₀, hc0, List.mem_reverse.mp hyc⟩
        exact h1.2.2 x (List.mem_reverse.mp hx) y hy' hxy
    exact hnd _ h.nodup_flatten
  · intro v
    obtain ⟨c₀, hc0, hvc⟩ := List.mem_flatten.mp (h.mem_flatten v)
    exact List.mem_flatten.mpr ⟨c₀.reverse, List.mem_map_of_mem hc0, List.mem_reverse.mpr hvc⟩
  · intro u v
    rw [← h.same_comp_iff u v]
    constructor
    · rintro ⟨c, hc, hu, hv⟩
      obtain ⟨c₀, hc0, rfl⟩ := List.mem_map.mp hc
      exact ⟨c₀, hc0, List.mem_reverse.mp hu, List.mem_reverse.mp hv⟩
    · rintro ⟨c₀, hc0, hu, hv⟩
      exact ⟨c₀.reverse, List.mem_map_of_mem hc0,
        List.mem_reverse.mpr hu, List.mem_reverse.mpr hv⟩
  · intro i j hi hj u v hu hv huv
    simp only [kosarajuComps, List.length_map] at hi hj
    simp only [kosarajuComps, List.getElem_map, List.mem_reverse] at hu hv
    exact h.condensation_le hi hj hu hv huv

private theorem adjFromPairs_append {n : ℕ} (l₁ l₂ : List (Fin n × Fin n)) (w : Fin n) :
    adjFromPairs n (l₁ ++ l₂) w = adjFromPairs n l₁ w ++ adjFromPairs n l₂ w := by
  simp [adjFromPairs_eq, List.filter_append, List.map_append]

private theorem adjFromPairs_revPairs_gen {n : ℕ} (adj : Fin n → List (Fin n)) :
    ∀ (vs : List (Fin n)) (w : Fin n),
      adjFromPairs n ((vs.flatMap fun u => (adj u).map fun v => (u, v)).reverse.map Prod.swap) w =
        transposeAdj adj vs w := by
  have hrow : ∀ (u : Fin n) (l : List (Fin n)) (rev : Fin n → List (Fin n)) (w : Fin n),
      (l.foldl (fun rev v => Function.update rev v (u :: rev v)) rev) w =
        adjFromPairs n ((l.map fun v => (u, v)).reverse.map Prod.swap) w ++ rev w := by
    intro u l
    induction l with
    | nil => intro rev w; simp [adjFromPairs_eq]
    | cons v l ih =>
      intro rev w
      rw [List.foldl_cons, ih, List.map_cons, List.reverse_cons, List.map_append,
        adjFromPairs_append, List.append_assoc]
      congr 1
      by_cases hwv : w = v
      · subst hwv; simp [adjFromPairs_eq]
      · simp [adjFromPairs_eq, Ne.symm hwv, Function.update_of_ne hwv]
  have hgo : ∀ (vs : List (Fin n)) (rev : Fin n → List (Fin n)) (w : Fin n),
      (vs.foldl (fun rev u =>
          (adj u).foldl (fun rev v => Function.update rev v (u :: rev v)) rev) rev) w =
        adjFromPairs n
          ((vs.flatMap fun u => (adj u).map fun v => (u, v)).reverse.map Prod.swap) w ++
          rev w := by
    intro vs
    induction vs with
    | nil => intro rev w; simp [adjFromPairs_eq]
    | cons u vs ih =>
      intro rev w
      rw [List.foldl_cons, ih, hrow, List.flatMap_cons, List.reverse_append, List.map_append,
        adjFromPairs_append, List.append_assoc]
  intro vs w
  simpa [transposeAdj] using (hgo vs (fun _ => []) w).symm

theorem adjFromPairs_revPairs (G : Graph) :
    adjFromPairs G.n (revPairs G) = transposeAdj G.adj (List.finRange G.n) :=
  funext (adjFromPairs_revPairs_gen G.adj (List.finRange G.n))

private theorem csrOffset_succ_fin' {n : ℕ} (adj : Fin n → List (Fin n)) (u : Fin n) :
    csrOffset adj (u.val + 1) = csrOffset adj u.val + (adj u).length := by
  have hlt : u.val < (List.finRange n).length := by simp [u.isLt]
  simp only [csrOffset, List.take_succ_eq_append_getElem hlt, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton, List.getElem_finRange]
  rfl

private theorem length_fwdPairs_take (G : Graph) : ∀ k ≤ G.n,
    (((List.finRange G.n).take k).flatMap fun u => (G.adj u).map fun v => (u, v)).length =
      csrOffset G.adj k := by
  intro k
  induction k with
  | zero => intro _; simp [csrOffset]
  | succ k ih =>
    intro hk
    have hlt : k < (List.finRange G.n).length := by simp; omega
    rw [List.take_succ_eq_append_getElem hlt, List.flatMap_append, List.length_append,
      ih (by omega), List.flatMap_singleton, List.length_map, List.getElem_finRange]
    exact (csrOffset_succ_fin' G.adj ⟨k, by omega⟩).symm

theorem length_fwdPairs (G : Graph) : (fwdPairs G).length = csrOffset G.adj G.n := by
  have h := length_fwdPairs_take G G.n le_rfl
  rwa [List.take_of_length_le (by simp)] at h

theorem length_revPairs (G : Graph) : (revPairs G).length = csrOffset G.adj G.n := by
  simp [revPairs, length_fwdPairs]

private theorem getElem_fwdPairs (G : Graph) (u : Fin G.n) (idx : ℕ)
    (hidx : idx < (G.adj u).length) :
    (fwdPairs G)[csrOffset G.adj u.val + idx]'(by
      rw [length_fwdPairs]
      have h1 := csrOffset_succ_fin' G.adj u
      have h2 := csrOffset_mono G.adj (by have := u.isLt; omega : u.val + 1 ≤ G.n)
      omega) = (u, (G.adj u)[idx]'hidx) := by
  have hsplit : List.finRange G.n =
      (List.finRange G.n).take u.val ++ [u] ++ (List.finRange G.n).drop (u.val + 1) := by
    have hlt : u.val < (List.finRange G.n).length := by simp [u.isLt]
    have h1 := List.take_append_drop u.val (List.finRange G.n)
    rw [List.drop_eq_getElem_cons hlt] at h1
    simpa [List.getElem_finRange, List.append_assoc] using h1.symm
  have hlen1 := length_fwdPairs_take G u.val (le_of_lt u.isLt)
  have hflat : fwdPairs G =
      (((List.finRange G.n).take u.val).flatMap fun a => (G.adj a).map fun b => (a, b)) ++
      ((G.adj u).map fun b => (u, b)) ++
      (((List.finRange G.n).drop (u.val + 1)).flatMap fun a => (G.adj a).map fun b => (a, b)) := by
    dsimp only [fwdPairs]; conv_lhs => rw [hsplit]
    simp [List.flatMap_append]
  have hl1 : (((List.finRange G.n).take u.val).flatMap
      fun a => (G.adj a).map fun b => (a, b)).length = csrOffset G.adj u.val := hlen1
  have hl2 : (((G.adj u).map fun b => (u, b))).length = (G.adj u).length := List.length_map _
  have hlt12 : csrOffset G.adj u.val + idx <
      ((((List.finRange G.n).take u.val).flatMap fun a => (G.adj a).map fun b => (a, b)) ++
        ((G.adj u).map fun b => (u, b))).length := by
    rw [List.length_append, hl1, hl2]; omega
  simp only [hflat]
  rw [List.getElem_append_left hlt12, List.getElem_append_right (by rw [hl1]; omega)]
  simp [hl1]

private theorem getElem_revPairs (G : Graph) (u : Fin G.n) (idx : ℕ)
    (hidx : idx < (G.adj u).length) :
    let j := csrOffset G.adj u.val + idx
    let m := csrOffset G.adj G.n
    (revPairs G)[m - 1 - j]'(by
      rw [length_revPairs]
      have h1 := csrOffset_succ_fin' G.adj u
      have h2 := csrOffset_mono G.adj (by have := u.isLt; omega : u.val + 1 ≤ G.n)
      omega) = ((G.adj u)[idx]'hidx, u) := by
  dsimp only
  have h1 := csrOffset_succ_fin' G.adj u
  have h2 := csrOffset_mono G.adj (by have := u.isLt; omega : u.val + 1 ≤ G.n)
  have hj_lt : csrOffset G.adj u.val + idx < (fwdPairs G).length := by rw [length_fwdPairs]; omega
  simp only [revPairs, List.getElem_map, List.getElem_reverse]
  have hidx_eq :
      (fwdPairs G).length - 1 - (csrOffset G.adj G.n - 1 - (csrOffset G.adj u.val + idx)) =
      csrOffset G.adj u.val + idx := by rw [length_fwdPairs]; omega
  simp only [hidx_eq, getElem_fwdPairs G u idx hidx, Prod.swap]

/-! ### Workspace address map for `kosarajuProg` -/

/-- Workspace size required by `kosarajuProg`: `10 * n + 3 * m + 2`. -/
@[expose] def kosarajuSpace (n m : ℕ) : ℕ := 10 * n + 3 * m + 2

/-- Visited-bit buffer (`n` cells). -/
@[expose] def kVisB (base _n : ℕ) : ℕ := base
/-- Component vertex list buffer (`n` cells, also used as Pass-1 finishing buffer). -/
@[expose] def kCompVertsB (base n : ℕ) : ℕ := base + n
/-- DFS explicit stack buffer (`3 * n` cells). -/
@[expose] def kStkB (base n : ℕ) : ℕ := base + 2 * n
/-- Pass-1 reverse-finishing order buffer (`n` cells). -/
@[expose] def kOrdB (base n : ℕ) : ℕ := base + 5 * n
/-- Component ID per vertex (`n` cells). -/
@[expose] def kCompOfB (base n : ℕ) : ℕ := base + 6 * n
/-- Component slice offsets (`n + 1` cells). -/
@[expose] def kCompOffB (base n : ℕ) : ℕ := base + 7 * n
/-- Transpose CSR offsets (`n + 1` cells). -/
@[expose] def kRevOffB (base n : ℕ) : ℕ := base + 8 * n + 1
/-- Transpose CSR edges (`m` cells). -/
@[expose] def kRevEdgeB (base n : ℕ) : ℕ := base + 9 * n + 2
/-- Temporary reversed edge-pair buffer (`2 * m` cells). -/
@[expose] def kRevPairB (base n m : ℕ) : ℕ := base + 9 * n + 2 + m
/-- Temporary CSR scatter cursor buffer (`n` cells). -/
@[expose] def kRevCurB (base n m : ℕ) : ℕ := base + 9 * n + 2 + 3 * m

theorem kosarajuSpace_eq (n m : ℕ) : kosarajuSpace n m = 10 * n + 3 * m + 2 := rfl
theorem kVisB_eq (base n : ℕ) : kVisB base n = base := rfl
theorem kCompVertsB_eq (base n : ℕ) : kCompVertsB base n = base + n := rfl
theorem kStkB_eq (base n : ℕ) : kStkB base n = base + 2 * n := rfl
theorem kOrdB_eq (base n : ℕ) : kOrdB base n = base + 5 * n := rfl
theorem kCompOfB_eq (base n : ℕ) : kCompOfB base n = base + 6 * n := rfl
theorem kCompOffB_eq (base n : ℕ) : kCompOffB base n = base + 7 * n := rfl
theorem kRevOffB_eq (base n : ℕ) : kRevOffB base n = base + 8 * n + 1 := rfl
theorem kRevEdgeB_eq (base n : ℕ) : kRevEdgeB base n = base + 9 * n + 2 := rfl
theorem kRevPairB_eq (base n m : ℕ) : kRevPairB base n m = base + 9 * n + 2 + m := rfl
theorem kRevCurB_eq (base n m : ℕ) : kRevCurB base n m = base + 9 * n + 2 + 3 * m := rfl

/-! ### Pass 1: Forward DFS across `0 .. n - 1` and reverse into `ordB` -/

/-- One step of Pass-1 forward DFS across `r = 0 .. n - 1`. -/
def kDfs1Step : (((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((((offB, edgeB), (visB, finB, stkB)), (n, m)), (r, fc)) => do
    let fc' ← dfsVisitProg (((offB, edgeB), (visB, finB, stkB)), ((n, m), (r, fc)))
    pure (r + 1, fc')

/-- Realization domain for `kDfs1Step`. -/
@[expose] def kDfs1Safe (w : ℕ)
    (d : (((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let ((((offB, edgeB), (visB, finB, stkB)), (n, m)), (r, fc)) := d
  DFSLayout offB edgeB visB finB stkB n m ∧
  r < n ∧ Fits w 1 ∧ Fits w (offB + n + 1) ∧ Fits w (edgeB + m) ∧
  Fits w (stkB + 3 * n + m + 4) ∧ Fits w (r + 1) ∧
  offB + n + 1 ≤ s.frontier ∧ edgeB + m ≤ s.frontier ∧ stkB + 3 * n ≤ s.frontier ∧
  ∃ (adj : Fin n → List (Fin n)) (vis : Finset (Fin n)),
    csrOffset adj n ≤ m ∧ fc + (n - vis.card) ≤ n ∧
    CSRAt adj offB edgeB s.mem ∧ VisAt vis visB s.mem

theorem kDfs1Step_realizes :
    Realizes .exact kDfs1Step
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) kDfs1Safe (fun _ _ => 0) := by
  unfold kDfs1Step
  realize [dfsVisitProg_realizes]
  all_goals (
    rcases d with ⟨⟨⟨⟨oB, eB⟩, ⟨vB, fB, sB⟩⟩, ⟨n, m⟩⟩, ⟨r, fc⟩⟩
    dsimp only [kDfs1Safe] at h
    try dsimp only
    obtain ⟨hlay, hrn, hf1, hfo, hfe, hfs, hfr1, hfro, hfre, hfrs, adj, vis, hmc, hcons,
      hcsr, hvis⟩ := h
    first
    | exact hlay
    | exact hrn
    | exact hf1
    | exact hfo
    | exact hfe
    | exact hfs
    | exact hfr1
    | exact hfro
    | exact hfre
    | exact hfrs
    | exact ⟨adj, vis, hmc, hcons, hcsr, hvis⟩)

theorem dfs_card_eq_len {V : Type*} [DecidableEq V] (adj : V → List V) (k : ℕ)
    (rs : List V) :
    (dfs adj k rs).finished.Nodup ∧
    (∀ x, x ∈ (dfs adj k rs).visited ↔ x ∈ (dfs adj k rs).finished) ∧
    (dfs adj k rs).visited.card = (dfs adj k rs).finished.length := by
  suffices hgo : ∀ (rs : List V) (st : Cslib.Algorithms.Lean.DFS.State V),
      st.finished.Nodup → (∀ x, x ∈ st.visited ↔ x ∈ st.finished) →
      let t := rs.foldl (fun acc r => visit adj k r acc) st
      t.finished.Nodup ∧ (∀ x, x ∈ t.visited ↔ x ∈ t.finished) ∧
      t.visited.card = t.finished.length from
    hgo rs ⟨∅, []⟩ List.nodup_nil (by simp)
  intro rs
  induction rs with
  | nil =>
    intro st hnd heq
    dsimp only [List.foldl_nil]
    refine ⟨hnd, heq, ?_⟩
    have hset : st.visited = st.finished.toFinset := by ext x; simp [heq]
    rw [hset, List.toFinset_card_of_nodup hnd]
  | cons r rs ih =>
    intro st hnd heq
    dsimp only [List.foldl_cons]
    have hstep : visit adj k r st =
        ⟨(visit adj k r ⟨st.visited, []⟩).visited,
          (visit adj k r ⟨st.visited, []⟩).finished ++ st.finished⟩ := by
      cases st; exact visit_eq_of_nil k r _ _
    obtain ⟨hnd1, hdis1, hvis1⟩ := visit_nil_struct adj k r st.visited
    rw [hstep]
    refine ih _ ?_ ?_
    · rw [List.nodup_append]
      exact ⟨hnd1, hnd, fun x hx1 y hy hxy => by subst hxy; exact hdis1 x hx1 ((heq x).mpr hy)⟩
    · intro x; rw [hvis1 x, heq x, List.mem_append]; tauto

theorem kDfs1_spec (G : Graph) {w offB edgeB visB finB stkB : ℕ}
    (hlay : DFSLayout offB edgeB visB finB stkB G.n G.m)
    (hfit1 : Fits w 1) (hfo : Fits w (offB + G.n + 1)) (hfe : Fits w (edgeB + G.m))
    (hfs : Fits w (stkB + 3 * G.n + G.m + 4))
    {s : Memory.State} (hfro : offB + G.n + 1 ≤ s.frontier) (hfre : edgeB + G.m ≤ s.frontier)
    (hfrs : stkB + 3 * G.n ≤ s.frontier)
    (hcsr : CSRAt G.adj offB edgeB s.mem) (hvis0 : VisAt (∅ : Finset (Fin G.n)) visB s.mem) :
    let env := (((offB, edgeB), (visB, finB, stkB)), (G.n, G.m))
    let prog := iterate kDfs1Step env G.n (0, 0)
    let t := (Memory.spec 0).clientState s prog
    iterationSafe kDfs1Step kDfs1Safe w env G.n (0, 0) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 29 * G.n + 12 * G.m ∧
    (Memory.spec 0).clientResult s prog = (G.n, G.n) ∧
    t.frontier = s.frontier ∧
    FinAt (topologicalSort G.adj (List.finRange G.n)).reverse finB t.mem ∧
    (∀ a, a < visB ∨ stkB + 3 * G.n ≤ a → t.mem a = s.mem a) := by
  have hm_eq : G.m = csrOffset G.adj G.n := rfl
  have htopo_eq : topologicalSort G.adj (List.finRange G.n) =
      (dfs G.adj G.n (List.finRange G.n)).finished := by
    simp [topologicalSort]
  set env := (((offB, edgeB), (visB, finB, stkB)), (G.n, G.m))
  have hgo : ∀ (rem r : ℕ) (t : Memory.State),
      r + rem = G.n → t.frontier = s.frontier →
      CSRAt G.adj offB edgeB t.mem →
      VisAt (dfs G.adj G.n ((List.finRange G.n).take r)).visited visB t.mem →
      FinAt (dfs G.adj G.n ((List.finRange G.n).take r)).finished.reverse finB t.mem →
      (∀ a, a < visB ∨ stkB + 3 * G.n ≤ a → t.mem a = s.mem a) →
      let st := dfs G.adj G.n ((List.finRange G.n).take r)
      let stEnd := dfs G.adj G.n (List.finRange G.n)
      let prog := iterate kDfs1Step env rem (r, st.finished.length)
      let tEnd := (Memory.spec 0).clientState t prog
      iterationSafe kDfs1Step kDfs1Safe w env rem (r, st.finished.length) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 16 * rem + 13 * (stEnd.finished.length - st.finished.length) +
        12 * (outDegreeSum G.adj stEnd.finished - outDegreeSum G.adj st.finished) ∧
      (Memory.spec 0).clientResult t prog = (G.n, stEnd.finished.length) ∧
      tEnd.frontier = s.frontier ∧
      FinAt stEnd.finished.reverse finB tEnd.mem ∧
      (∀ a, a < visB ∨ stkB + 3 * G.n ≤ a → tEnd.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro r t hsum hfr _ _ hfin hout
      have hrn : r = G.n := by omega
      subst hrn
      have htake : (List.finRange G.n).take G.n = List.finRange G.n :=
        List.take_of_length_le (by simp)
      refine ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure]; omega,
        by unfold iterate; rw [clientResult_pure, htake],
        by unfold iterate; rw [clientState_pure, hfr],
        by unfold iterate; rw [clientState_pure]; simpa [htake] using hfin,
        by unfold iterate; rw [clientState_pure]; exact hout⟩
    | succ rem ih =>
      intro r t hsum hfr hcsr_t hvis_t hfin_t hout_t
      have hr_lt : r < G.n := by omega
      let rF : Fin G.n := ⟨r, hr_lt⟩
      set st := dfs G.adj G.n ((List.finRange G.n).take r)
      set sNew := visit G.adj G.n rF ⟨st.visited, []⟩
      have htake_succ : (List.finRange G.n).take (r + 1) =
          (List.finRange G.n).take r ++ [rF] := by
        rw [List.take_succ_eq_append_getElem (by simp [hr_lt]), List.getElem_finRange]; rfl
      have hst_succ : dfs G.adj G.n ((List.finRange G.n).take (r + 1)) =
          ⟨sNew.visited, sNew.finished ++ st.finished⟩ := by
        dsimp only [dfs]; rw [htake_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        change visit G.adj G.n rF st = _
        have hst_eq := visit_eq_of_nil (adj := G.adj) G.n rF st.visited st.finished
        simpa [sNew] using hst_eq
      have hst_card : st.visited.card = st.finished.length :=
        (dfs_card_eq_len G.adj G.n ((List.finRange G.n).take r)).2.2
      have hcard_le : st.visited.card ≤ G.n := by simpa using Finset.card_le_univ st.visited
      have hvis_spec := dfsVisitProg_spec G.adj offB edgeB visB finB stkB
        hlay (le_of_eq hm_eq.symm) hfo hfe hfs hfit1 rF st.finished.length st.visited
        (by omega) (by omega) (by omega) (by omega) hcsr_t hvis_t
      have hstep_safe : kDfs1Safe w (env, (r, st.finished.length)) t :=
        ⟨hlay, hr_lt, hfit1, hfo, hfe, hfs, hfs.of_le (by omega), by omega, by omega, by omega,
          G.adj, st.visited, le_of_eq hm_eq.symm, by omega, hcsr_t, hvis_t⟩
      set t1 := (Memory.spec 0).clientState t
        (dfsVisitProg (((offB, edgeB), (visB, finB, stkB)), ((G.n, G.m), (r, st.finished.length))))
      have hstep_res : (Memory.spec 0).clientResult t
          (kDfs1Step (env, (r, st.finished.length))) =
          (r + 1, (sNew.finished ++ st.finished).length) := by
        unfold kDfs1Step
        rw [clientResult_bind, hvis_spec.2.2.1, clientResult_pure]
        simp [sNew]; omega
      have hstep_st : (Memory.spec 0).clientState t
          (kDfs1Step (env, (r, st.finished.length))) = t1 := by
        unfold kDfs1Step; rw [clientState_bind, clientState_pure]
      have hstep_vh : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (kDfs1Step (env, (r, st.finished.length)))) := by
        unfold kDfs1Step; exact validHistory_bind_step hvis_spec.1 (validHistory_pure _ _ _)
      have hstep_mc : memoryCost (kDfs1Step (env, (r, st.finished.length))) t ≤
          12 * sNew.finished.length + 12 * outDegreeSum G.adj sNew.finished + 16 := by
        unfold kDfs1Step
        rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
        exact hvis_spec.2.1
      have hfin1 : FinAt (sNew.finished ++ st.finished).reverse finB t1.mem := by
        rw [List.reverse_append]
        refine finAt_append ?_ (by simpa [List.length_reverse] using hvis_spec.2.2.2.2.2.2.1)
        intro q hq
        rw [List.length_reverse] at hq
        have hkeep := hvis_spec.2.2.2.2.2.2.2 (finB + q) (by
          simp only [dfsLayout_iff] at hlay; obtain ⟨_, _, hlv, hlf⟩ := hlay; omega)
        rw [hkeep]; exact hfin_t q (by rwa [List.length_reverse])
      have htot_len : st.finished.length + sNew.finished.length ≤ G.n := by
        have hcard1 := (dfs_card_eq_len G.adj G.n ((List.finRange G.n).take (r + 1))).2.2
        have hle1 : (dfs G.adj G.n ((List.finRange G.n).take (r + 1))).visited.card ≤ G.n := by
          simpa using Finset.card_le_univ
            (dfs G.adj G.n ((List.finRange G.n).take (r + 1))).visited
        rw [hst_succ] at hcard1 hle1
        dsimp only at hcard1 hle1
        rw [List.length_append] at hcard1; omega
      have hout1 : ∀ a, a < visB ∨ stkB + 3 * G.n ≤ a → t1.mem a = s.mem a := fun a ha =>
        (hvis_spec.2.2.2.2.2.2.2 a (by
          simp only [dfsLayout_iff] at hlay; obtain ⟨_, _, hlv, hlf⟩ := hlay
          dsimp only [sNew] at htot_len
          rcases ha with h | h <;> omega)).trans (hout_t a ha)
      have hih := ih (r + 1) t1 (by omega) (hvis_spec.2.2.2.1.trans hfr) hvis_spec.2.2.2.2.1
        (hst_succ ▸ hvis_spec.2.2.2.2.2.1) (hst_succ ▸ hfin1) hout1
      rw [hst_succ] at hih; dsimp only at hih
      have hsub_len : (sNew.finished ++ st.finished).length ≤
          (dfs G.adj G.n (List.finRange G.n)).finished.length := by
        have hlen_end : (dfs G.adj G.n (List.finRange G.n)).finished.length = G.n := by
          rw [← htopo_eq]; exact length_topologicalSort_finRange G.adj
        rw [List.length_append]; omega
      have hsub_out : outDegreeSum G.adj (sNew.finished ++ st.finished) ≤
          outDegreeSum G.adj (dfs G.adj G.n (List.finRange G.n)).finished := by
        have hnd_end : (dfs G.adj G.n (List.finRange G.n)).finished.Nodup := by
          rw [← htopo_eq]; exact nodup_topologicalSort (fun v => List.mem_finRange v)
        have hmem_end : ∀ v : Fin G.n, v ∈ (dfs G.adj G.n (List.finRange G.n)).finished := by
          intro v; rw [← htopo_eq]; exact mem_topologicalSort (fun w => List.mem_finRange w) v
        have hnd1 := (dfs_card_eq_len G.adj G.n ((List.finRange G.n).take (r + 1))).1
        rw [hst_succ] at hnd1; dsimp only at hnd1
        dsimp only [outDegreeSum]
        rw [← List.sum_toFinset _ hnd1, ← List.sum_toFinset _ hnd_end]
        exact Finset.sum_le_sum_of_subset (fun x _ => List.mem_toFinset.mpr (hmem_end x))
      have hlen_app : (sNew.finished ++ st.finished).length =
          sNew.finished.length + st.finished.length := List.length_append
      have hout_app : outDegreeSum G.adj (sNew.finished ++ st.finished) =
          outDegreeSum G.adj sNew.finished + outDegreeSum G.adj st.finished :=
        outDegreeSum_append G.adj sNew.finished st.finished
      refine ⟨⟨hstep_safe, by rw [hstep_res, hstep_st]; exact hih.1⟩,
        validHistory_bind_step hstep_vh (by rw [hstep_res, hstep_st]; exact hih.2.1),
        ?_,
        by unfold iterate; rw [clientResult_bind, hstep_res, hstep_st]; exact hih.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.2.2⟩
      unfold iterate
      rw [memoryCost_bind', hstep_res, hstep_st]
      have hmc2 := hih.2.2.1
      omega
  have hres := hgo G.n 0 s (Nat.zero_add _) rfl hcsr hvis0
    (fun _ hq => by simp [dfs] at hq) (fun _ _ => rfl)
  have hlen_end : (dfs G.adj G.n (List.finRange G.n)).finished.length = G.n := by
    rw [← htopo_eq]; exact length_topologicalSort_finRange G.adj
  have hout_end : outDegreeSum G.adj (dfs G.adj G.n (List.finRange G.n)).finished ≤ G.m := by
    rw [← htopo_eq, hm_eq]
    exact outDegreeSum_le_csrOffset G.adj (nodup_topologicalSort (fun v => List.mem_finRange v))
  have h0_len : (dfs G.adj G.n ((List.finRange G.n).take 0)).finished.length = 0 := by
    simp [dfs]
  simp only [h0_len] at hres
  refine ⟨hres.1, hres.2.1, ?_, ?_, hres.2.2.2.2.1,
    by rw [htopo_eq]; exact hres.2.2.2.2.2.1, hres.2.2.2.2.2.2⟩
  · have hmc := hres.2.2.1
    simp only [List.take_zero, dfs, List.foldl_nil, outDegreeSum, List.map_nil,
      List.sum_nil, Nat.sub_zero] at hmc
    omega
  · simpa [hlen_end] using hres.2.2.2.1

/-- One step reversing an `n`-element array from `srcB` into `dstB`. -/
def revCopyStep : ((ℕ × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((srcB, dstB), n), k) => do
    let v ← Memory.read (srcB + (n - 1 - k))
    Memory.write (dstB + k) v
    pure (k + 1)

theorem revCopyStep_realizes :
    Realizes .exact revCopyStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => let (((srcB, dstB), n), k) := d
        k < n ∧ Fits w 1 ∧ Fits w (srcB + n) ∧ Fits w (dstB + n))
      (fun _ _ => 0) := by
  unfold revCopyStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨sB, dB⟩, n⟩, k⟩
    dsimp only at *
    first | omega | exact h.2.2.1.of_le (by omega) | exact h.2.2.2.of_le (by omega))

theorem revCopy_spec {w n srcB dstB : ℕ} {l : List (Fin n)} (hlen : l.length = n)
    (hdisj : srcB + n ≤ dstB ∨ dstB + n ≤ srcB) (hfit1 : Fits w 1)
    (hfs : Fits w (srcB + n)) (hfd : Fits w (dstB + n))
    {s : Memory.State} (hfrs : srcB + n ≤ s.frontier) (hfrd : dstB + n ≤ s.frontier)
    (hfin : FinAt l.reverse srcB s.mem) :
    let prog := iterate revCopyStep ((srcB, dstB), n) n 0
    let t := (Memory.spec 0).clientState s prog
    iterationSafe revCopyStep
      (fun w d _ => let (((srcB, dstB), n), k) := d
        k < n ∧ Fits w 1 ∧ Fits w (srcB + n) ∧ Fits w (dstB + n))
      w ((srcB, dstB), n) n 0 s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 2 * n ∧
    t.frontier = s.frontier ∧
    FinAt l dstB t.mem ∧
    (∀ a, a < dstB ∨ dstB + n ≤ a → t.mem a = s.mem a) := by
  have hgo : ∀ (rem k : ℕ) (t : Memory.State),
      (hsum : k + rem = n) → t.frontier = s.frontier →
      (∀ i (hi : i < k), t.mem (dstB + i) = (l[i]'(by omega)).val) →
      (∀ a, a < dstB ∨ dstB + n ≤ a → t.mem a = s.mem a) →
      let prog := iterate revCopyStep ((srcB, dstB), n) rem k
      let tEnd := (Memory.spec 0).clientState t prog
      iterationSafe revCopyStep
        (fun w d _ => let (((srcB, dstB), n), k) := d
          k < n ∧ Fits w 1 ∧ Fits w (srcB + n) ∧ Fits w (dstB + n))
        w ((srcB, dstB), n) rem k t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 2 * rem ∧
      tEnd.frontier = s.frontier ∧
      FinAt l dstB tEnd.mem ∧
      (∀ a, a < dstB ∨ dstB + n ≤ a → tEnd.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro k t hsum hfr hdst hout
      have hkn : k = n := by omega
      subst hkn
      refine ⟨trivial, validHistory_pure _ _ _, by simp [iterate], hfr,
        fun q hq => hdst q (by omega), hout⟩
    | succ rem ih =>
      intro k t hsum hfr hdst hout
      have hk : k < n := by omega
      have hsrc_v : t.mem (srcB + (n - 1 - k)) = (l[k]'(by omega)).val := by
        rw [hout _ (by rcases hdisj with h | h <;> omega)]
        have h1 := hfin (n - 1 - k) (by rw [List.length_reverse]; omega)
        simp only [List.getElem_reverse] at h1
        have hidx : l.length - 1 - (n - 1 - k) = k := by omega
        simpa [hidx] using h1
      set t1 : Memory.State := ⟨Function.update t.mem (dstB + k) (t.mem (srcB + (n - 1 - k))),
        t.frontier⟩
      have hstep_res : (Memory.spec 0).clientResult t (revCopyStep (((srcB, dstB), n), k)) =
          k + 1 := by
        unfold revCopyStep
        rw [clientResult_bind_read, clientResult_bind_write, clientResult_pure]
      have hstep_st : (Memory.spec 0).clientState t (revCopyStep (((srcB, dstB), n), k)) = t1 := by
        unfold revCopyStep
        rw [clientState_bind_read, clientState_bind_write, clientState_pure]
      have hstep_vh : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (revCopyStep (((srcB, dstB), n), k))) := by
        unfold revCopyStep
        refine validHistory_read_bind (by omega)
          (validHistory_write_bind (by omega)
            (hfd.of_le (by rw [hsrc_v]; have := (l[k]'(by omega)).isLt; omega))
            (validHistory_pure _ _ _))
      have hstep_mc : memoryCost (revCopyStep (((srcB, dstB), n), k)) t = 2 := by
        unfold revCopyStep
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_write, clientState_write, memoryCost_pure]
      have hih := ih (k + 1) t1 (by omega) hfr (fun i hi => by
        dsimp only [t1]
        by_cases hik : i = k
        · subst hik; rw [Function.update_self, hsrc_v]
        · rw [Function.update_of_ne (by omega)]; exact hdst i (by omega))
        (fun a ha => by
          dsimp only [t1]
          rw [Function.update_of_ne (by omega)]; exact hout a ha)
      refine ⟨⟨⟨hk, hfit1, hfs, hfd⟩, by rw [hstep_res, hstep_st]; exact hih.1⟩,
        validHistory_bind_step hstep_vh (by rw [hstep_res, hstep_st]; exact hih.2.1),
        by unfold iterate; rw [memoryCost_bind', hstep_mc, hstep_res, hstep_st]
           have := hih.2.2.1; omega,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.2⟩
  exact hgo n 0 s (Nat.zero_add _) rfl (fun _ hi => by omega) (fun _ _ => rfl)

/-! ### Pass 2: Emit reversed edge pairs into `revPairB` -/

private def emitRevArcStep : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (((edgeB, revPairB), (u, m)), (j, jEnd)) => do
    let v ← Memory.read (edgeB + j)
    let idx := m - 1 - j
    Memory.write (revPairB + idx + idx) v
    Memory.write (revPairB + idx + idx + 1) u
    pure (j + 1, jEnd)

private def emitRevArcSafe (w : ℕ) (d : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ))
    (_s : Memory.State) : Prop :=
  let (((edgeB, revPairB), (_u, m)), (j, _jEnd)) := d
  j < m ∧ Fits w 1 ∧ Fits w (edgeB + m) ∧ Fits w (revPairB + 2 * m)

private theorem emitRevArcStep_realizes :
    Realizes .exact emitRevArcStep (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) emitRevArcSafe (fun _ _ => 0) := by
  unfold emitRevArcStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨eB, rpB⟩, ⟨u, m⟩⟩, ⟨j, jEnd⟩⟩
    dsimp only [emitRevArcSafe] at *
    first | omega | exact h.2.2.1.of_le (by omega) | exact h.2.2.2.of_le (by omega))

private theorem memoryCost_emitRevArcStep (x : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (emitRevArcStep x) s = 3 := by
  rcases x with ⟨⟨⟨eB, rpB⟩, ⟨u, m⟩⟩, ⟨j, jEnd⟩⟩
  unfold emitRevArcStep
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_write, clientState_write,
    memoryCost_bind', memoryCost_write, clientState_write, memoryCost_pure]

/-- Emit reversed pairs for all outgoing CSR arcs of vertex `u`. -/
def emitRevRowStep : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog ℕ
  | (((offB, edgeB), (revPairB, m)), u) => do
    let j0 ← Memory.read (offB + u)
    let j1 ← Memory.read (offB + u + 1)
    let _ ← boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) emitRevArcStep
      ((edgeB, revPairB), (u, m)) (j1 - j0) (j0, j1)
    pure (u + 1)

/-- Realization domain for `emitRevRowStep`. -/
@[expose] def emitRevRowSafe (w : ℕ) (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) (s : Memory.State) : Prop :=
  let (((offB, edgeB), (revPairB, m)), u) := d
  let j0 := s.mem (offB + u)
  let j1 := s.mem (offB + u + 1)
  j0 ≤ j1 ∧ j1 ≤ m ∧ Fits w 1 ∧ Fits w (offB + u + 1) ∧ Fits w (edgeB + m) ∧
  Fits w (revPairB + 2 * m)

theorem emitRevRowStep_realizes :
    Realizes .exact emitRevRowStep (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ)) emitRevRowSafe (fun _ _ => 0) := by
  unfold emitRevRowStep
  have hpos : ∀ x s, 1 ≤ memoryCost (emitRevArcStep x) s := fun x s => by
    rw [memoryCost_emitRevArcStep]; omega
  realize [emitRevArcStep_realizes, hpos]
  all_goals (
    rcases d with ⟨⟨⟨oB, eB⟩, ⟨rpB, m⟩⟩, u⟩
    dsimp only [emitRevRowSafe] at h ⊢
    obtain ⟨hj01, hj1m, hf1, hfo, hfe, hfrp⟩ := h
    first
    | exact hfo.of_le (by omega)
    | ( intro _
        have hgo : ∀ (rem j : ℕ) (t : Memory.State),
            j + rem = s.mem (oB + u + 1) →
            whileSafe (fun _ (p : ℕ × ℕ) => p.1 < p.2) emitRevArcStep emitRevArcSafe w
              ((eB, rpB), (u, m)) rem (j, s.mem (oB + u + 1)) t := by
          intro rem
          induction rem with
          | zero => intro j t hsum; unfold whileSafe; dsimp only; omega
          | succ rem ih =>
            intro j t hsum
            unfold whileSafe
            have hlt : j < s.mem (oB + u + 1) := by omega
            rw [ite_eq_left hlt]
            refine ⟨⟨by omega, hf1, hfe, hfrp⟩, ?_⟩
            have hres : (Memory.spec 0).clientResult t
                (emitRevArcStep (((eB, rpB), (u, m)), (j, s.mem (oB + u + 1)))) =
                (j + 1, s.mem (oB + u + 1)) := by
              unfold emitRevArcStep
              rw [clientResult_bind_read, clientResult_bind_write, clientResult_bind_write,
                clientResult_pure]
            rw [hres]; exact ih (j + 1) _ (by omega)
        exact whileSafe_mono (s₁ := emitRevArcSafe)
          (s₂ := fun w x s => emitRevArcSafe w (((eB, rpB), (u, m)), x.2.1, x.2.2) s)
          (fun _ _ hs => hs)
          (hgo (s.mem (oB + u + 1) - s.mem (oB + u)) (s.mem (oB + u)) s (by omega))))

theorem emitRevRows_spec (G : Graph) {w offB edgeB revPairB : ℕ}
    (hdo : offB + G.n + 1 ≤ revPairB) (hde : edgeB + G.m ≤ revPairB)
    (hfit1 : Fits w 1) (hfo : Fits w (offB + G.n + 1)) (hfe : Fits w (edgeB + G.m))
    (hfrp : Fits w (revPairB + 2 * G.m + G.n))
    {s : Memory.State} (hfr : revPairB + 2 * G.m ≤ s.frontier)
    (hcsr : CSRAt G.adj offB edgeB s.mem) :
    let env := ((offB, edgeB), (revPairB, G.m))
    let prog := iterate emitRevRowStep env G.n 0
    let t := (Memory.spec 0).clientState s prog
    iterationSafe emitRevRowStep emitRevRowSafe w env G.n 0 s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 2 * G.n + 3 * G.m ∧
    t.frontier = s.frontier ∧
    PairsAt (revPairs G) revPairB t.mem ∧
    (∀ a, a < revPairB ∨ revPairB + 2 * G.m ≤ a → t.mem a = s.mem a) := by
  have hm_eq : G.m = csrOffset G.adj G.n := rfl
  have hrow_spec : ∀ (u : Fin G.n) (t : Memory.State), t.frontier = s.frontier →
      CSRAt G.adj offB edgeB t.mem →
      let j0 := csrOffset G.adj u.val
      let j1 := csrOffset G.adj (u.val + 1)
      let prog := boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) emitRevArcStep
        ((edgeB, revPairB), (u.val, G.m)) (j1 - j0) (j0, j1)
      let t1 := (Memory.spec 0).clientState t prog
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 3 * (G.adj u).length ∧
      t1.frontier = s.frontier ∧
      (∀ idx (hidx : idx < (G.adj u).length),
        let p := G.m - 1 - (j0 + idx)
        t1.mem (revPairB + p + p) = ((G.adj u)[idx]'hidx).val ∧
        t1.mem (revPairB + p + p + 1) = u.val) ∧
      (∀ a, (∀ idx < (G.adj u).length,
          let p := G.m - 1 - (j0 + idx)
          a ≠ revPairB + p + p ∧ a ≠ revPairB + p + p + 1) → t1.mem a = t.mem a) := by
    intro u t hfr_t hcsr_t
    have hoff := csrOffset_succ_fin' G.adj u
    have hj1_le : csrOffset G.adj (u.val + 1) ≤ G.m :=
      hm_eq ▸ csrOffset_mono G.adj (by have := u.isLt; omega : u.val + 1 ≤ G.n)
    have hgo_arc : ∀ (rem idx : ℕ) (t' : Memory.State),
        (hsum : idx + rem = (G.adj u).length) → t'.frontier = s.frontier →
        CSRAt G.adj offB edgeB t'.mem →
        (∀ q (hq : q < idx),
          let p := G.m - 1 - (csrOffset G.adj u.val + q)
          t'.mem (revPairB + p + p) = ((G.adj u)[q]'(by omega)).val ∧
          t'.mem (revPairB + p + p + 1) = u.val) →
        (∀ a, (∀ q < idx,
            let p := G.m - 1 - (csrOffset G.adj u.val + q)
            a ≠ revPairB + p + p ∧ a ≠ revPairB + p + p + 1) → t'.mem a = t.mem a) →
        let prog := boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) emitRevArcStep
          ((edgeB, revPairB), (u.val, G.m)) rem
          (csrOffset G.adj u.val + idx, csrOffset G.adj (u.val + 1))
        let tEnd := (Memory.spec 0).clientState t' prog
        (Memory.spec w).ValidHistory t' ((Memory.spec w).clientHistory t' prog) ∧
        memoryCost prog t' ≤ 3 * rem ∧
        tEnd.frontier = s.frontier ∧
        (∀ q (hq : q < (G.adj u).length),
          let p := G.m - 1 - (csrOffset G.adj u.val + q)
          tEnd.mem (revPairB + p + p) = ((G.adj u)[q]'hq).val ∧
          tEnd.mem (revPairB + p + p + 1) = u.val) ∧
        (∀ a, (∀ q < (G.adj u).length,
            let p := G.m - 1 - (csrOffset G.adj u.val + q)
            a ≠ revPairB + p + p ∧ a ≠ revPairB + p + p + 1) → tEnd.mem a = t.mem a) := by
      intro rem
      induction rem with
      | zero =>
        intro idx t' hsum hfr' _ hdone hout
        have hidx : idx = (G.adj u).length := by omega
        subst hidx
        exact ⟨validHistory_pure _ _ _, by simp [boundedWhile, memoryCost_pure], hfr', hdone, hout⟩
      | succ rem ih =>
        intro idx t' hsum hfr' hcsr' hdone hout
        have hidx_lt : idx < (G.adj u).length := by omega
        have hlt_j : csrOffset G.adj u.val + idx < csrOffset G.adj (u.val + 1) := by omega
        set j := csrOffset G.adj u.val + idx
        set p := G.m - 1 - j
        have hv_mem : t'.mem (edgeB + j) = ((G.adj u)[idx]'hidx_lt).val := by
          have := hcsr'.2 u idx hidx_lt; simpa [j, Nat.add_assoc] using this
        set t2 : Memory.State := ⟨Function.update (Function.update t'.mem (revPairB + p + p)
            (t'.mem (edgeB + j))) (revPairB + p + p + 1) u.val, t'.frontier⟩
        have hstep_res : (Memory.spec 0).clientResult t'
            (emitRevArcStep (((edgeB, revPairB), (u.val, G.m)), (j, csrOffset G.adj (u.val + 1)))) =
            (j + 1, csrOffset G.adj (u.val + 1)) := by
          unfold emitRevArcStep
          rw [clientResult_bind_read, clientResult_bind_write, clientResult_bind_write,
            clientResult_pure]
        have hstep_st : (Memory.spec 0).clientState t'
            (emitRevArcStep (((edgeB, revPairB), (u.val, G.m)), (j, csrOffset G.adj (u.val + 1)))) =
            t2 := by
          unfold emitRevArcStep
          rw [clientState_bind_read, clientState_bind_write, clientState_bind_write,
            clientState_pure]
        have hstep_vh : (Memory.spec w).ValidHistory t'
            ((Memory.spec w).clientHistory t'
              (emitRevArcStep
                (((edgeB, revPairB), (u.val, G.m)), (j, csrOffset G.adj (u.val + 1))))) := by
          unfold emitRevArcStep
          refine validHistory_read_bind (by omega)
            (validHistory_write_bind (by omega)
              (hfrp.of_le (by rw [hv_mem]; have := ((G.adj u)[idx]'hidx_lt).isLt; omega))
              (validHistory_write_bind (by dsimp only; omega)
                (hfrp.of_le (by have := u.isLt; omega))
                (validHistory_pure _ _ _)))
        have hcsr2 : CSRAt G.adj offB edgeB t2.mem := csrAt_of_eqOn hcsr' (le_of_eq hm_eq.symm)
          (fun a _ ha2 => by
            dsimp only [t2]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
          (fun a _ ha2 => by
            dsimp only [t2]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
        have hih := ih (idx + 1) t2 (by omega) hfr' hcsr2 (fun q hq => by
          dsimp only [t2]
          by_cases hqi : q = idx
          · subst hqi
            rw [Function.update_of_ne (by omega), Function.update_self, Function.update_self,
              hv_mem]
            exact ⟨rfl, rfl⟩
          · have hp_ne : G.m - 1 - (csrOffset G.adj u.val + q) ≠ p := by omega
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hdone q (by omega))
          (fun a ha => by
            dsimp only [t2]
            have ha_i := ha idx (by omega)
            rw [Function.update_of_ne ha_i.2, Function.update_of_ne ha_i.1]
            exact hout a (fun q hq => ha q (by omega)))
        have hbw_eq : boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) emitRevArcStep
              ((edgeB, revPairB), (u.val, G.m)) (rem + 1) (j, csrOffset G.adj (u.val + 1)) =
            (do
              let a' ← emitRevArcStep
                (((edgeB, revPairB), (u.val, G.m)), (j, csrOffset G.adj (u.val + 1)))
              boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) emitRevArcStep
                ((edgeB, revPairB), (u.val, G.m)) rem a') := by
          conv_lhs => unfold boundedWhile
          rw [ite_eq_left hlt_j]
        have hst_bw : (Memory.spec 0).clientState t'
            (boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) emitRevArcStep
              ((edgeB, revPairB), (u.val, G.m)) (rem + 1) (j, csrOffset G.adj (u.val + 1))) =
            (Memory.spec 0).clientState t2
              (boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) emitRevArcStep
                ((edgeB, revPairB), (u.val, G.m)) rem (csrOffset G.adj u.val + (idx + 1),
                  csrOffset G.adj (u.val + 1))) := by
          rw [hbw_eq, clientState_bind, hstep_res, hstep_st]
          simp [j, Nat.add_assoc]
        refine ⟨?_, ?_, by rw [hst_bw]; exact hih.2.2.1,
          fun q hq => by rw [hst_bw]; exact hih.2.2.2.1 q hq,
          fun a ha => by rw [hst_bw]; exact hih.2.2.2.2 a ha⟩
        · rw [hbw_eq]
          exact validHistory_bind_step hstep_vh (by
            rw [hstep_res, hstep_st]; simpa [j, Nat.add_assoc] using hih.1)
        · rw [hbw_eq, memoryCost_bind', memoryCost_emitRevArcStep, hstep_res, hstep_st]
          have := hih.2.1; simp only [j, Nat.add_assoc] at this ⊢; omega
    have h0 := hgo_arc (G.adj u).length 0 t (Nat.zero_add _) hfr_t hcsr_t
      (fun _ hq => by omega) (fun _ _ => rfl)
    simpa [hoff] using h0
  have hgo : ∀ (rem u : ℕ) (t : Memory.State),
      u + rem = G.n → t.frontier = s.frontier → CSRAt G.adj offB edgeB t.mem →
      (∀ (v : Fin G.n), v.val < u → ∀ idx (hidx : idx < (G.adj v).length),
        let p := G.m - 1 - (csrOffset G.adj v.val + idx)
        t.mem (revPairB + p + p) = ((G.adj v)[idx]'hidx).val ∧
        t.mem (revPairB + p + p + 1) = v.val) →
      (∀ a, a < revPairB ∨ revPairB + 2 * G.m ≤ a → t.mem a = s.mem a) →
      let env := ((offB, edgeB), (revPairB, G.m))
      let prog := iterate emitRevRowStep env rem u
      let tEnd := (Memory.spec 0).clientState t prog
      iterationSafe emitRevRowStep emitRevRowSafe w env rem u t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 2 * rem + 3 * (G.m - csrOffset G.adj u) ∧
      tEnd.frontier = s.frontier ∧
      (∀ (v : Fin G.n) idx (hidx : idx < (G.adj v).length),
        let p := G.m - 1 - (csrOffset G.adj v.val + idx)
        tEnd.mem (revPairB + p + p) = ((G.adj v)[idx]'hidx).val ∧
        tEnd.mem (revPairB + p + p + 1) = v.val) ∧
      (∀ a, a < revPairB ∨ revPairB + 2 * G.m ≤ a → tEnd.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro u t hsum hfr_t _ hdone hout
      have hun : u = G.n := by omega
      subst hun
      exact ⟨trivial, validHistory_pure _ _ _, by simp [iterate], hfr_t,
        fun v idx hidx => hdone v v.isLt idx hidx, hout⟩
    | succ rem ih =>
      intro u t hsum hfr_t hcsr_t hdone hout
      have hu_lt : u < G.n := by omega
      let uF : Fin G.n := ⟨u, hu_lt⟩
      have hj0 : t.mem (offB + u) = csrOffset G.adj u := hcsr_t.1 u (by omega)
      have hj1 : t.mem (offB + u + 1) = csrOffset G.adj (u + 1) := by
        simpa [Nat.add_assoc] using hcsr_t.1 (u + 1) (by omega)
      have hoff : csrOffset G.adj (u + 1) = csrOffset G.adj u + (G.adj ⟨u, hu_lt⟩).length :=
        csrOffset_succ_fin' G.adj uF
      have hj1_le : csrOffset G.adj (u + 1) ≤ G.m := hm_eq ▸ csrOffset_mono G.adj (by omega)
      have hrs := hrow_spec uF t hfr_t hcsr_t
      dsimp only [uF] at hrs
      set bw := boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) emitRevArcStep
        ((edgeB, revPairB), (u, G.m)) (csrOffset G.adj (u + 1) - csrOffset G.adj u)
        (csrOffset G.adj u, csrOffset G.adj (u + 1))
      set t1 := (Memory.spec 0).clientState t bw
      have hstep_res : (Memory.spec 0).clientResult t
          (emitRevRowStep (((offB, edgeB), (revPairB, G.m)), u)) = u + 1 := by
        unfold emitRevRowStep
        rw [clientResult_bind_read, clientResult_bind_read, hj0, hj1, clientResult_bind,
          clientResult_pure]
      have hstep_st : (Memory.spec 0).clientState t
          (emitRevRowStep (((offB, edgeB), (revPairB, G.m)), u)) = t1 := by
        unfold emitRevRowStep
        rw [clientState_bind_read, clientState_bind_read, hj0, hj1, clientState_bind,
          clientState_pure]
      have hstep_vh : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t
            (emitRevRowStep (((offB, edgeB), (revPairB, G.m)), u))) := by
        unfold emitRevRowStep
        refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
        rw [hj0, hj1]
        exact validHistory_bind_step hrs.1 (validHistory_pure _ _ _)
      have hstep_mc : memoryCost (emitRevRowStep (((offB, edgeB), (revPairB, G.m)), u)) t ≤
          2 + 3 * (G.adj ⟨u, hu_lt⟩).length := by
        unfold emitRevRowStep
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          hj0, hj1, memoryCost_bind', memoryCost_pure]
        have := hrs.2.1; dsimp only [bw] at this; omega
      have hstep_safe : emitRevRowSafe w (((offB, edgeB), (revPairB, G.m)), u) t := by
        dsimp only [emitRevRowSafe]; rw [hj0, hj1]
        exact ⟨by omega, hj1_le, hfit1, hfo.of_le (by omega), hfe, hfrp.of_le (by omega)⟩
      have hout1 : ∀ a, a < revPairB ∨ revPairB + 2 * G.m ≤ a → t1.mem a = s.mem a := fun a ha => by
        have hkeep := hrs.2.2.2.2 a (fun idx hidx => by
          have : csrOffset G.adj u + idx < G.m := by omega
          rcases ha with h | h <;> exact ⟨by omega, by omega⟩)
        exact hkeep.trans (hout a ha)
      have hcsr1 : CSRAt G.adj offB edgeB t1.mem := csrAt_of_eqOn hcsr_t (le_of_eq hm_eq.symm)
        (fun a _ ha2 => hrs.2.2.2.2 a (fun _ _ => ⟨by omega, by omega⟩))
        (fun a _ ha2 => hrs.2.2.2.2 a (fun _ _ => ⟨by omega, by omega⟩))
      have hdone1 : ∀ (v : Fin G.n), v.val < u + 1 → ∀ idx (hidx : idx < (G.adj v).length),
          let p := G.m - 1 - (csrOffset G.adj v.val + idx)
          t1.mem (revPairB + p + p) = ((G.adj v)[idx]'hidx).val ∧
          t1.mem (revPairB + p + p + 1) = v.val := by
        intro v hv idx hidx
        by_cases hvu : v.val = u
        · have hv_eq : v = uF := Fin.ext hvu; subst hv_eq
          exact hrs.2.2.2.1 idx hidx
        · have hv_lt : v.val < u := by omega
          have hv_end : csrOffset G.adj (v.val + 1) ≤ csrOffset G.adj u :=
            csrOffset_mono G.adj (by omega)
          have hv_off := csrOffset_succ_fin' G.adj v
          have hkeep1 : t1.mem (revPairB + (G.m - 1 - (csrOffset G.adj v.val + idx)) +
              (G.m - 1 - (csrOffset G.adj v.val + idx))) =
              t.mem (revPairB + (G.m - 1 - (csrOffset G.adj v.val + idx)) +
              (G.m - 1 - (csrOffset G.adj v.val + idx))) :=
            hrs.2.2.2.2 _ (fun q hq => by
              have hlt1 : csrOffset G.adj v.val + idx < csrOffset G.adj u := by omega
              have hlt2 : csrOffset G.adj u + q < G.m := by omega
              exact ⟨by omega, by omega⟩)
          have hkeep2 : t1.mem (revPairB + (G.m - 1 - (csrOffset G.adj v.val + idx)) +
              (G.m - 1 - (csrOffset G.adj v.val + idx)) + 1) =
              t.mem (revPairB + (G.m - 1 - (csrOffset G.adj v.val + idx)) +
              (G.m - 1 - (csrOffset G.adj v.val + idx)) + 1) :=
            hrs.2.2.2.2 _ (fun q hq => by
              have hlt1 : csrOffset G.adj v.val + idx < csrOffset G.adj u := by omega
              have hlt2 : csrOffset G.adj u + q < G.m := by omega
              exact ⟨by omega, by omega⟩)
          dsimp only; rw [hkeep1, hkeep2]; exact hdone v hv_lt idx hidx
      have hih := ih (u + 1) t1 (by omega) hrs.2.2.1 hcsr1 hdone1 hout1
      refine ⟨⟨hstep_safe, by rw [hstep_res, hstep_st]; exact hih.1⟩,
        validHistory_bind_step hstep_vh (by rw [hstep_res, hstep_st]; exact hih.2.1),
        ?_,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.2⟩
      unfold iterate
      rw [memoryCost_bind', hstep_res, hstep_st]
      have := hih.2.2.1; omega
  have hres := hgo G.n 0 s (Nat.zero_add _) rfl hcsr (fun _ hv => by omega) (fun _ _ => rfl)
  refine ⟨hres.1, hres.2.1, by simpa [csrOffset] using hres.2.2.1, hres.2.2.2.1, ?_,
    hres.2.2.2.2.2⟩
  intro k hk
  have hk_m : k < csrOffset G.adj G.n := by rwa [length_revPairs] at hk
  set j := G.m - 1 - k
  have hj_lt : j < csrOffset G.adj G.n := by omega
  have hfind : ∀ n' ≤ G.n, j < csrOffset G.adj n' →
      ∃ u : Fin G.n, u.val < n' ∧ csrOffset G.adj u.val ≤ j ∧
        j < csrOffset G.adj (u.val + 1) := by
    intro n'
    induction n' with
    | zero => intro _ h; simp [csrOffset] at h
    | succ n' ih =>
      intro hn' hlt
      by_cases hlt' : j < csrOffset G.adj n'
      · obtain ⟨u, hu, h1, h2⟩ := ih (by omega) hlt'
        exact ⟨u, by omega, h1, h2⟩
      · exact ⟨⟨n', by omega⟩, by simp, by simp; omega, by simp; omega⟩
  obtain ⟨u, _, h1, h2⟩ := hfind G.n le_rfl hj_lt
  have hoff := csrOffset_succ_fin' G.adj u
  set idx := j - csrOffset G.adj u.val
  have hidx : idx < (G.adj u).length := by omega
  have hk_eq : G.m - 1 - (csrOffset G.adj u.val + idx) = k := by omega
  have hget := getElem_revPairs G u idx hidx
  have hget_k : (revPairs G)[k]'hk = ((G.adj u)[idx]'hidx, u) := by
    dsimp only at hget; convert hget using 2; omega
  have hmem := hres.2.2.2.2.1 u idx hidx
  dsimp only at hmem
  rw [hk_eq] at hmem
  rw [hget_k]
  exact hmem

theorem memoryCost_kDfs1Step_pos
    (x : (((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)) (s : Memory.State) :
    1 ≤ memoryCost (kDfs1Step x) s := by
  rcases x with ⟨⟨⟨⟨oB, eB⟩, ⟨vB, fB, sB⟩⟩, ⟨n, m⟩⟩, ⟨r, fc⟩⟩
  unfold kDfs1Step
  rw [memoryCost_bind']
  have := memoryCost_dfsVisitProg_pos (((oB, eB), (vB, fB, sB)), ((n, m), (r, fc))) s
  omega

theorem memoryCost_revCopyStep_pos
    (x : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (revCopyStep x) s := by
  rcases x with ⟨⟨⟨sB, dB⟩, n⟩, k⟩
  unfold revCopyStep
  rw [memoryCost_bind', memoryCost_read]
  omega

theorem memoryCost_emitRevRowStep_pos
    (x : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (emitRevRowStep x) s := by
  rcases x with ⟨⟨⟨oB, eB⟩, ⟨rpB, m⟩⟩, u⟩
  unfold emitRevRowStep
  rw [memoryCost_bind', memoryCost_read]
  omega

/-- Standalone Pass-1 forward DFS loop wrapper for zero-work `realize` composition. -/
@[expose] def kDfs1Prog : (((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | env => iterate kDfs1Step env env.2.1 (0, 0)

theorem kDfs1Prog_realizes :
    Realizes .exact kDfs1Prog
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => iterationSafe kDfs1Step kDfs1Safe w d d.2.1 (0, 0) s)
      (fun _ _ => 0) := by
  have h0 : Realizes .exact kDfs1Prog
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => iterationSafe kDfs1Step kDfs1Safe w d d.2.1 (0, 0) s)
      (fun d s => iterationWork kDfs1Step (fun _ _ => 0) d d.2.1 (0, 0) s) := by
    unfold kDfs1Prog
    realize [kDfs1Step_realizes]
    exact h
  exact h0.mono_mul 1 fun d s => by
    have := iterationWork_zero_le kDfs1Step memoryCost_kDfs1Step_pos d d.2.1 (0, 0) s
    dsimp only [kDfs1Prog]; omega

/-- Standalone reverse-copy loop wrapper for zero-work `realize` composition. -/
@[expose] def revCopyProg : ((ℕ × ℕ) × ℕ) → Memory.Prog ℕ
  | env => iterate revCopyStep env env.2 0

theorem revCopyProg_realizes :
    Realizes .exact revCopyProg
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => iterationSafe revCopyStep
        (fun w x _ => let (((srcB, dstB), n), k) := x
          k < n ∧ Fits w 1 ∧ Fits w (srcB + n) ∧ Fits w (dstB + n))
        w d d.2 0 s)
      (fun _ _ => 0) := by
  unfold revCopyProg
  realize [revCopyStep_realizes]
  exact h

/-- Standalone Pass-2 reversed-edge emission loop wrapper for zero-work `realize` composition. -/
@[expose] def emitRevRowsProg : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) → Memory.Prog ℕ
  | (env, n) => iterate emitRevRowStep env n 0

theorem emitRevRowsProg_realizes :
    Realizes .exact emitRevRowsProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => iterationSafe emitRevRowStep emitRevRowSafe w d.1 d.2 0 s)
      (fun _ _ => 0) := by
  unfold emitRevRowsProg
  realize [emitRevRowStep_realizes]
  rcases d with ⟨⟨⟨oB, eB⟩, ⟨rpB, m⟩⟩, n⟩
  refine iterationSafe_map (step := emitRevRowStep) (safe := emitRevRowSafe)
    ?_ ?_ _ _ _ h <;> intros <;> first | rfl | assumption

theorem kDfs1Prog_eq_iterate (env : ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) :
    kDfs1Prog env = iterate kDfs1Step env env.2.1 (0, 0) := rfl

theorem revCopyProg_eq_iterate (env : (ℕ × ℕ) × ℕ) :
    revCopyProg env = iterate revCopyStep env env.2 0 := rfl

theorem emitRevRowsProg_eq_iterate (env : (ℕ × ℕ) × (ℕ × ℕ)) (n : ℕ) :
    emitRevRowsProg (env, n) = iterate emitRevRowStep env n 0 := rfl

end Papers.arxiv_2605_13074
