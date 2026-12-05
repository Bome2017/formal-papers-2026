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

public import Papers.arxiv_2605_13074.LinearSuperbubbles.KosarajuProg
public import Papers.arxiv_2605_13074.LinearSuperbubbles.SungSpec
public import Papers.arxiv_2605_13074.LinearSuperbubbles.FeedbackArcSpec
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Engine 2c-i (Steps): Induced Subgraph, External-Arc Flags, and Boundary Witness Loops

Pure specifications and certified Word-RAM loop passes for extracting the induced subgraph
`indGraph G C` / `indMultiDigraph G C`, external-arc flags `extInB`/`extOutB`, and boundary index
`findBdIdx G C` of a single SCC slice `C` in `O(|C| + deg^+(C) + deg^-(C))` time.

## Main definitions

* `Papers.«arxiv-2605.13074».locIdx`, `Papers.«arxiv-2605.13074».indRowPairs`,
  `Papers.«arxiv-2605.13074».indPairs`, `Papers.«arxiv-2605.13074».indGraph`,
  `Papers.«arxiv-2605.13074».indMultiDigraph`: canonical induced subgraph and `MultiDigraph`.
* `Papers.«arxiv-2605.13074».hasExtOutB`, `Papers.«arxiv-2605.13074».hasExtInB`,
  `Papers.«arxiv-2605.13074».findBdIdx`: computable boundary detection specification.
* `Papers.«arxiv-2605.13074».initLocDegProg`, `Papers.«arxiv-2605.13074».scanFwdSCCProg`,
  `Papers.«arxiv-2605.13074».scanRevSCCProg`, `Papers.«arxiv-2605.13074».findBdProg`:
  standalone zero-work loop wrappers for `extractSCCProg`.

## Main results

* `Papers.«arxiv-2605.13074».isInducedSubgraph_indGraph`,
  `Papers.«arxiv-2605.13074».indMultiDigraph_edgeAll_iff`,
  `Papers.«arxiv-2605.13074».findBdIdx_spec`.
* `Papers.«arxiv-2605.13074».initLocDeg_spec`, `Papers.«arxiv-2605.13074».scanFwdSCC_spec`,
  `Papers.«arxiv-2605.13074».scanRevSCC_spec`, `Papers.«arxiv-2605.13074».findBd_spec`.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.Lean.DFS Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

theorem boundedWhile_succ_true {γ α : Type} {cond : γ → α → Prop} [∀ g a, Decidable (cond g a)]
    {body : γ × α → Memory.Prog α} {g : γ} {n : ℕ} {a : α} (h : cond g a) :
    boundedWhile cond body g (n + 1) a = (do
      let a' ← body (g, a)
      boundedWhile cond body g n a') := by
  conv_lhs => unfold boundedWhile; rw [ite_eq_left h]

/-! ### Pure induced subgraph & boundary specifications -/

/-- Local index of vertex `v` in `C` when `v ∈ C`. -/
@[expose] def locIdx {n : ℕ} (C : List (Fin n)) (v : Fin n) : Option (Fin C.length) :=
  if h : v ∈ C then some ⟨C.idxOf v, List.idxOf_lt_length_of_mem h⟩ else none

theorem locIdx_getElem {n : ℕ} {C : List (Fin n)} (hnd : C.Nodup) (a : Fin C.length) :
    locIdx C C[a] = some a := by
  have hmem : C[a] ∈ C := List.getElem_mem a.isLt
  simp only [locIdx, hmem, ↓reduceDIte, Option.some.injEq]
  exact Fin.ext (List.Nodup.idxOf_getElem hnd a.val a.isLt)

/-- Induced arc pairs emitted from local vertex `a` in `C`. -/
@[expose] def indRowPairs (G : Graph) (C : List (Fin G.n)) (a : Fin C.length) :
    List (Fin C.length × Fin C.length) :=
  (G.adj C[a]).filterMap fun v => (locIdx C v).map fun b => (a, b)

/-- Full induced arc pair list of `G[C]`. -/
@[expose] def indPairs (G : Graph) (C : List (Fin G.n)) : List (Fin C.length × Fin C.length) :=
  (List.finRange C.length).flatMap (indRowPairs G C)

theorem length_indRowPairs_le (G : Graph) (C : List (Fin G.n)) (a : Fin C.length) :
    (indRowPairs G C a).length ≤ (G.adj C[a]).length :=
  List.length_filterMap_le _ _

theorem length_indPairs_le (G : Graph) (C : List (Fin G.n)) :
    (indPairs G C).length ≤ outDegreeSum G.adj C := by
  have htake : ∀ k ≤ C.length,
      (((List.finRange C.length).take k).flatMap (indRowPairs G C)).length ≤
        outDegreeSum G.adj (C.take k) := by
    intro k
    induction k with
    | zero => intro _; simp [outDegreeSum]
    | succ k ih =>
      intro hk
      have hlt : k < (List.finRange C.length).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hlt, List.flatMap_append, List.length_append,
        List.flatMap_singleton, List.getElem_finRange]
      rw [List.take_succ_eq_append_getElem (by omega : k < C.length), outDegreeSum_append]
      have h1 := ih (by omega)
      let kF : Fin C.length := ⟨k, by omega⟩
      have h2 := length_indRowPairs_le G C kF
      simp only [outDegreeSum, List.map_singleton, List.sum_singleton] at h2 ⊢
      change (((List.finRange C.length).take k).flatMap (indRowPairs G C)).length +
          (indRowPairs G C kF).length ≤ outDegreeSum G.adj (C.take k) + (G.adj C[kF]).length
      omega
  have hfull := htake C.length le_rfl
  rwa [List.take_of_length_le (by simp), List.take_length] at hfull

/-- Induced `Graph` on `Fin C.length` built from `indPairs G C`. -/
@[expose] def indGraph (G : Graph) (C : List (Fin G.n)) : Graph :=
  ⟨C.length, adjFromPairs C.length (indPairs G C)⟩

theorem isInducedSubgraph_indGraph (G : Graph) {C : List (Fin G.n)} (hnd : C.Nodup) :
    IsInducedSubgraph G C (indGraph G C).adj := by
  intro a b
  change b ∈ adjFromPairs C.length (indPairs G C) a ↔ Edge G.adj C[a] C[b]
  rw [mem_adjFromPairs_iff]
  simp only [indPairs, indRowPairs, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_filterMap]
  constructor
  · rintro ⟨a', v, hv, hopt⟩
    simp only [locIdx] at hopt
    split_ifs at hopt with hvC
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hopt
      rcases hopt with ⟨rfl, rfl⟩
      have hget : C[C.idxOf v]'(List.idxOf_lt_length_of_mem hvC) = v :=
        List.getElem_idxOf (List.idxOf_lt_length_of_mem hvC)
      simpa [Edge, hget] using hv
    · simp at hopt
  · intro hab
    refine ⟨a, C[b], hab, ?_⟩
    rw [locIdx_getElem hnd b]; rfl

/-- Induced `MultiDigraph` on `Fin C.length` whose `m` arcs are indexed by `indPairs G C`. -/
@[expose] def indMultiDigraph (G : Graph) (C : List (Fin G.n)) : MultiDigraph where
  n := C.length
  m := (indPairs G C).length
  src e := ((indPairs G C)[e.val]'e.isLt).1
  dst e := ((indPairs G C)[e.val]'e.isLt).2

theorem indMultiDigraph_edgeAll_iff (G : Graph) {C : List (Fin G.n)} (hnd : C.Nodup)
    (a b : Fin C.length) :
    (indMultiDigraph G C).EdgeAll a b ↔ Edge G.adj C[a] C[b] := by
  rw [← isInducedSubgraph_indGraph G hnd a b]
  change (∃ e : Fin (indPairs G C).length,
      ((indPairs G C)[e.val]).1 = a ∧ ((indPairs G C)[e.val]).2 = b) ↔
    b ∈ adjFromPairs C.length (indPairs G C) a
  rw [mem_adjFromPairs_iff]
  constructor
  · rintro ⟨e, hs, hd⟩
    have hmem := List.getElem_mem e.isLt
    have hpair : (indPairs G C)[e.val] = (a, b) := Prod.ext hs hd
    rwa [hpair] at hmem
  · intro hmem
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    exact ⟨⟨i, hi⟩, congrArg Prod.fst hget, congrArg Prod.snd hget⟩

/-- Computable Boolean indicator of `hasExtOut G C C[a]`. -/
@[expose] def hasExtOutB (G : Graph) (C : List (Fin G.n)) (a : Fin C.length) : Bool :=
  decide (∃ v ∈ G.adj C[a], v ∉ C)

/-- Computable Boolean indicator of `hasExtIn G C C[a]`. -/
@[expose] def hasExtInB (G : Graph) (C : List (Fin G.n)) (a : Fin C.length) : Bool :=
  decide (∃ u ∈ transposeAdj G.adj (List.finRange G.n) C[a], u ∉ C)

theorem hasExtOutB_eq_true_iff (G : Graph) (C : List (Fin G.n)) (a : Fin C.length) :
    hasExtOutB G C a = true ↔ hasExtOut G C C[a] := by
  simp only [hasExtOutB, decide_eq_true_eq, hasExtOut_iff, Edge]
  exact ⟨fun ⟨v, h1, h2⟩ => ⟨v, h2, h1⟩, fun ⟨v, h1, h2⟩ => ⟨v, h2, h1⟩⟩

theorem hasExtInB_eq_true_iff (G : Graph) (C : List (Fin G.n)) (a : Fin C.length) :
    hasExtInB G C a = true ↔ hasExtIn G C C[a] := by
  simp only [hasExtInB, decide_eq_true_eq, hasExtIn_iff, mem_transposeAdj, List.mem_finRange,
    true_and,
    Edge]
  exact ⟨fun ⟨u, h1, h2⟩ => ⟨u, h2, h1⟩, fun ⟨u, h1, h2⟩ => ⟨u, h2, h1⟩⟩

/-- Boundary index selected by scanning `0 .. C.length - 1`: last index with external arc, or
`C.length` if `C` is isolated. -/
@[expose] def findBdIdx (G : Graph) (C : List (Fin G.n)) : ℕ :=
  (List.finRange C.length).foldl
    (fun acc a => if hasExtInB G C a || hasExtOutB G C a then a.val else acc) C.length

theorem findBdIdx_spec (G : Graph) (C : List (Fin G.n)) :
    findBdIdx G C ≤ C.length ∧
    (∀ hlt : findBdIdx G C < C.length,
      hasExtIn G C C[findBdIdx G C] ∨ hasExtOut G C C[findBdIdx G C]) ∧
    (findBdIdx G C = C.length →
      ∀ a : Fin C.length, ¬hasExtIn G C C[a] ∧ ¬hasExtOut G C C[a]) := by
  have hgo : ∀ (l : List (Fin C.length)) (init : ℕ),
      init ≤ C.length →
      (∀ h : init < C.length, hasExtIn G C C[init] ∨ hasExtOut G C C[init]) →
      let res := l.foldl
        (fun acc a => if hasExtInB G C a || hasExtOutB G C a then a.val else acc) init
      res ≤ C.length ∧
      (∀ h : res < C.length, hasExtIn G C C[res] ∨ hasExtOut G C C[res]) ∧
      (res = C.length → init = C.length ∧ ∀ a ∈ l, ¬hasExtIn G C C[a] ∧ ¬hasExtOut G C C[a]) := by
    intro l
    induction l with
    | nil =>
      intro init hle hbd
      exact ⟨hle, hbd, fun heq => ⟨heq, by simp⟩⟩
    | cons a r ih =>
      intro init hle hbd
      rw [List.foldl_cons]
      by_cases hex : (hasExtInB G C a || hasExtOutB G C a) = true
      · rw [ite_eq_left hex]
        have hbd_a : hasExtIn G C C[a.val] ∨ hasExtOut G C C[a.val] := by
          rcases Bool.or_eq_true_iff.mp hex with h1 | h2
          · exact Or.inl ((hasExtInB_eq_true_iff G C a).mp h1)
          · exact Or.inr ((hasExtOutB_eq_true_iff G C a).mp h2)
        have hih := ih a.val (le_of_lt a.isLt) (fun _ => hbd_a)
        refine ⟨hih.1, hih.2.1, fun heq => absurd (hih.2.2 heq).1 (Nat.ne_of_lt a.isLt)⟩
      · have hnot : ¬((hasExtInB G C a || hasExtOutB G C a) = true) := hex
        rw [ite_eq_right hnot]
        have hna : ¬hasExtIn G C C[a] ∧ ¬hasExtOut G C C[a] := by
          constructor
          · intro h
            exact hnot (Bool.or_eq_true_iff.mpr (Or.inl ((hasExtInB_eq_true_iff G C a).mpr h)))
          · intro h
            exact hnot (Bool.or_eq_true_iff.mpr (Or.inr ((hasExtOutB_eq_true_iff G C a).mpr h)))
        have hih := ih init hle hbd
        refine ⟨hih.1, hih.2.1, fun heq => ?_⟩
        obtain ⟨hinit, hr⟩ := hih.2.2 heq
        exact ⟨hinit, fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hxr
          · exact hna
          · exact hr x hxr⟩
  have hres := hgo (List.finRange C.length) C.length le_rfl (fun h => absurd h (Nat.lt_irrefl _))
  exact ⟨hres.1, hres.2.1, fun heq a => (hres.2.2 heq).2 a (List.mem_finRange a)⟩

/-! ### Step 1: Local ID assignment and out-degree sum -/

/-- Assign `locIdB[u] := a` and accumulate `deg^+(u)` across `a = 0 .. k - 1`. -/
def initLocDegStep : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (((compVertsB, locIdB), (offB, cStart)), (a, degSum)) => do
    let u ← Memory.read (compVertsB + cStart + a)
    Memory.write (locIdB + u) a
    let j0 ← Memory.read (offB + u)
    let j1 ← Memory.read (offB + u + 1)
    pure (a + 1, degSum + (j1 - j0))

/-- Realization precondition for `initLocDegStep`. -/
@[expose] def initLocDegSafe (w : ℕ) (d : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ))
    (s : Memory.State) : Prop :=
  let (((compVertsB, locIdB), (offB, cStart)), (a, degSum)) := d
  let u := s.mem (compVertsB + cStart + a)
  let j0 := s.mem (offB + u)
  let j1 := s.mem (offB + u + 1)
  locIdB + u ≠ offB + u ∧ locIdB + u ≠ offB + u + 1 ∧
  j0 ≤ j1 ∧ Fits w (compVertsB + cStart + a) ∧ Fits w (locIdB + u) ∧ Fits w (offB + u + 1) ∧
  Fits w (a + 1) ∧ Fits w (degSum + (j1 - j0))

theorem initLocDegStep_realizes :
    Realizes .exact initLocDegStep (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) initLocDegSafe (fun _ _ => 0) := by
  unfold initLocDegStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨cvB, lB⟩, ⟨oB, cSt⟩⟩, ⟨a, dSum⟩⟩
    dsimp only [initLocDegSafe] at h ⊢
    obtain ⟨hne0, hne1, hj01, h1, h2, h3, h4, h5⟩ := h
    try rw [Function.update_of_ne hne0.symm]
    try rw [Function.update_of_ne hne1.symm]
    first
    | exact hj01
    | exact h1.of_le (by omega)
    | exact h2
    | exact h3.of_le (by omega)
    | exact h4
    | exact h5)

/-- Standalone loop wrapper for `initLocDegStep`. -/
@[expose] def initLocDegProg : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) → Memory.Prog (ℕ × ℕ)
  | (env, k) => iterate initLocDegStep env k (0, 0)

theorem initLocDegProg_realizes :
    Realizes .exact initLocDegProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => iterationSafe initLocDegStep initLocDegSafe w d.1 d.2 (0, 0) s)
      (fun _ _ => 0) := by
  unfold initLocDegProg
  realize [initLocDegStep_realizes]
  rcases d with ⟨⟨⟨cvB, lB⟩, ⟨oB, cSt⟩⟩, k⟩
  refine iterationSafe_map (step := initLocDegStep) (safe := initLocDegSafe)
    ?_ ?_ _ _ _ h <;> intros <;> first | rfl | assumption

theorem initLocDeg_spec (G : Graph) {C : List (Fin G.n)} (hnd : C.Nodup)
    {w offB compVertsB locIdB cStart : ℕ}
    (hdisj_o : offB + G.n + 1 ≤ locIdB ∨ locIdB + G.n ≤ offB)
    (hdisj_cv : compVertsB + cStart + C.length ≤ locIdB ∨ locIdB + G.n ≤ compVertsB)
    (hfit : Fits w (max (max (offB + G.n + 1) (locIdB + G.n))
      (max (compVertsB + cStart + C.length) (G.m + C.length))))
    {s : Memory.State} (hfr_o : offB + G.n + 1 ≤ s.frontier)
    (hfr_cv : compVertsB + cStart + C.length ≤ s.frontier)
    (hfr_l : locIdB + G.n ≤ s.frontier)
    (hoff : ∀ u ≤ G.n, s.mem (offB + u) = csrOffset G.adj u)
    (hcv : FinAt C (compVertsB + cStart) s.mem) :
    let env := ((compVertsB, locIdB), (offB, cStart))
    let prog := iterate initLocDegStep env C.length (0, 0)
    let t := (Memory.spec 0).clientState s prog
    iterationSafe initLocDegStep initLocDegSafe w env C.length (0, 0) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 4 * C.length ∧
    (Memory.spec 0).clientResult s prog = (C.length, outDegreeSum G.adj C) ∧
    t.frontier = s.frontier ∧
    (∀ a : Fin C.length, t.mem (locIdB + C[a].val) = a.val) ∧
    (∀ a, a < locIdB ∨ locIdB + G.n ≤ a → t.mem a = s.mem a) := by
  have hm_eq : G.m = csrOffset G.adj G.n := rfl
  have hgo : ∀ (rem a : ℕ) (t : Memory.State),
      (hsum : a + rem = C.length) → t.frontier = s.frontier →
      (∀ i (hi : i < a), t.mem (locIdB + (C[i]'(by omega)).val) = i) →
      (∀ addr, addr < locIdB ∨ locIdB + G.n ≤ addr → t.mem addr = s.mem addr) →
      let env := ((compVertsB, locIdB), (offB, cStart))
      let prog := iterate initLocDegStep env rem (a, outDegreeSum G.adj (C.take a))
      let tEnd := (Memory.spec 0).clientState t prog
      iterationSafe initLocDegStep initLocDegSafe w env rem (a, outDegreeSum G.adj (C.take a)) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 4 * rem ∧
      (Memory.spec 0).clientResult t prog = (C.length, outDegreeSum G.adj C) ∧
      tEnd.frontier = s.frontier ∧
      (∀ i : Fin C.length, tEnd.mem (locIdB + C[i].val) = i.val) ∧
      (∀ addr, addr < locIdB ∨ locIdB + G.n ≤ addr → tEnd.mem addr = s.mem addr) := by
    intro rem
    induction rem with
    | zero =>
      intro a t hsum hfr_t hloc hout
      have ha : a = C.length := by omega
      subst ha
      refine ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure],
        by unfold iterate; rw [clientResult_pure, List.take_length],
        by unfold iterate; rw [clientState_pure, hfr_t],
        fun i => by unfold iterate; rw [clientState_pure]; exact hloc i.val i.isLt,
        fun addr haddr => by unfold iterate; rw [clientState_pure]; exact hout addr haddr⟩
    | succ rem ih =>
      intro a t hsum hfr_t hloc hout
      have ha_lt : a < C.length := by omega
      set uF : Fin G.n := C[a]'ha_lt
      have hu_mem : t.mem (compVertsB + cStart + a) = uF.val := by
        rw [hout _ (by
          rcases hdisj_cv with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
        exact hcv a ha_lt
      have hj0 : t.mem (offB + uF.val) = csrOffset G.adj uF.val :=
        (hout _ (by rcases hdisj_o with h | h <;> have := uF.isLt <;> omega)).trans
          (hoff uF.val (le_of_lt uF.isLt))
      have hj1 : t.mem (offB + uF.val + 1) = csrOffset G.adj (uF.val + 1) := by
        have h1 := hout (offB + uF.val + 1)
          (by rcases hdisj_o with h | h <;> have := uF.isLt <;> omega)
        have h2 := hoff (uF.val + 1) (Nat.succ_le_of_lt uF.isLt)
        rw [h1]; simpa [Nat.add_assoc] using h2
      have hoff_u : csrOffset G.adj (uF.val + 1) =
          csrOffset G.adj uF.val + (G.adj uF).length := by
        have hlt : uF.val < (List.finRange G.n).length := by simp [uF.isLt]
        simp [csrOffset, List.take_succ_eq_append_getElem hlt, List.getElem_finRange]
      have htake_s : outDegreeSum G.adj (C.take (a + 1)) =
          outDegreeSum G.adj (C.take a) + (G.adj uF).length := by
        rw [List.take_succ_eq_append_getElem ha_lt, outDegreeSum_append]
        simp [outDegreeSum, uF]
      have htake_le : outDegreeSum G.adj (C.take (a + 1)) ≤ G.m := by
        have hsub : List.Sublist (C.take (a + 1)) C := List.take_sublist _ C
        have hnd' : (C.take (a + 1)).Nodup := hnd.sublist hsub
        have hle := outDegreeSum_le_csrOffset G.adj hnd'
        omega
      have hne0 : offB + uF.val ≠ locIdB + uF.val := by
        rcases hdisj_o with h | h <;> have := uF.isLt <;> omega
      have hne1 : offB + uF.val + 1 ≠ locIdB + uF.val := by
        rcases hdisj_o with h | h <;> have := uF.isLt <;> omega
      set t1 : Memory.State := ⟨Function.update t.mem (locIdB + uF.val) a, t.frontier⟩
      have hstep_res : (Memory.spec 0).clientResult t
          (initLocDegStep (((compVertsB, locIdB), (offB, cStart)),
            (a, outDegreeSum G.adj (C.take a)))) =
          (a + 1, outDegreeSum G.adj (C.take (a + 1))) := by
        unfold initLocDegStep
        rw [clientResult_bind_read, hu_mem, clientResult_bind_write, clientResult_bind_read]
        dsimp only
        rw [Function.update_of_ne hne0, hj0, clientResult_bind_read]
        dsimp only
        rw [Function.update_of_ne hne1, hj1, clientResult_pure, htake_s, hoff_u,
          Nat.add_sub_cancel_left]
      have hstep_st : (Memory.spec 0).clientState t
          (initLocDegStep (((compVertsB, locIdB), (offB, cStart)),
            (a, outDegreeSum G.adj (C.take a)))) = t1 := by
        unfold initLocDegStep
        rw [clientState_bind_read, hu_mem, clientState_bind_write, clientState_bind_read,
          clientState_bind_read, clientState_pure]
      have hstep_vh : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (initLocDegStep
            (((compVertsB, locIdB), (offB, cStart)), (a, outDegreeSum G.adj (C.take a))))) := by
        unfold initLocDegStep
        refine validHistory_read_bind (by omega) ?_
        rw [hu_mem]
        refine validHistory_write_bind (by have := uF.isLt; omega)
          (hfit.of_le (by omega)) (validHistory_read_bind (by dsimp only; have := uF.isLt; omega)
            (validHistory_read_bind (by dsimp only; have := uF.isLt; omega)
              (validHistory_pure _ _ _)))
      have hstep_mc : memoryCost (initLocDegStep (((compVertsB, locIdB), (offB, cStart)),
          (a, outDegreeSum G.adj (C.take a)))) t = 4 := by
        unfold initLocDegStep
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_write, clientState_write,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, memoryCost_pure]
      have hstep_safe : initLocDegSafe w
          (((compVertsB, locIdB), (offB, cStart)), (a, outDegreeSum G.adj (C.take a))) t := by
        dsimp only [initLocDegSafe]; rw [hu_mem, hj0, hj1]
        exact ⟨hne0.symm, hne1.symm, by omega, hfit.of_le (by omega),
          hfit.of_le (by have := uF.isLt; omega), hfit.of_le (by have := uF.isLt; omega),
          hfit.of_le (by omega), hfit.of_le (by omega)⟩
      have hih := ih (a + 1) t1 (by omega) hfr_t (fun i hi => by
        dsimp only [t1]
        by_cases hia : i = a
        · subst hia; rw [Function.update_self]
        · have hne_u : (C[i]'(by omega)).val ≠ uF.val := fun heq => hia (by
            have h1 := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i, by omega⟩)
              (a₂ := ⟨a, ha_lt⟩) (Fin.ext heq)
            exact congrArg Fin.val h1)
          rw [Function.update_of_ne (by omega)]; exact hloc i (by omega))
        (fun addr haddr => by
          dsimp only [t1]
          rw [Function.update_of_ne (by have := uF.isLt; omega)]
          exact hout addr haddr)
      refine ⟨⟨hstep_safe, by rw [hstep_res, hstep_st]; exact hih.1⟩,
        validHistory_bind_step hstep_vh (by rw [hstep_res, hstep_st]; exact hih.2.1),
        by unfold iterate; rw [memoryCost_bind', hstep_mc, hstep_res, hstep_st]
           have := hih.2.2.1; omega,
        by unfold iterate; rw [clientResult_bind, hstep_res, hstep_st]; exact hih.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.2.2⟩
  simpa [outDegreeSum] using hgo C.length 0 s (Nat.zero_add _) rfl (fun _ h => by omega)
    (fun _ _ => rfl)

/-! ### Step 2: Forward scan emitting `indPairs G C` and setting `extOutB` -/

private def scanFwdSCCArcStep :
    (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ × ℕ) → Memory.Prog (ℕ × ℕ × ℕ)
  | ((((edgeB, compOfB), (locIdB, extOutB)), ((indPairB, cId), a)), (j, jEnd, mC)) => do
    let v ← Memory.read (edgeB + j)
    let cv ← Memory.read (compOfB + v)
    if cv = cId then
      let b ← Memory.read (locIdB + v)
      Memory.write (indPairB + mC + mC) a
      Memory.write (indPairB + mC + mC + 1) b
      pure (j + 1, jEnd, mC + 1)
    else
      Memory.write (extOutB + a) 1
      pure (j + 1, jEnd, mC)

private def scanFwdSCCArcSafe (w : ℕ)
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ × ℕ)) (s : Memory.State) : Prop :=
  let ((((edgeB, compOfB), (locIdB, extOutB)), ((indPairB, _cId), a)), (j, _jEnd, mC)) := d
  let v := s.mem (edgeB + j)
  Fits w 1 ∧ Fits w (edgeB + j) ∧ Fits w (compOfB + v) ∧ Fits w (locIdB + v) ∧
  Fits w (indPairB + 2 * mC + 1) ∧ Fits w (extOutB + a) ∧ Fits w (j + 1) ∧ Fits w (mC + 1)

private theorem scanFwdSCCArcStep_realizes :
    Realizes .exact scanFwdSCCArcStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ)) scanFwdSCCArcSafe (fun _ _ => 0) := by
  unfold scanFwdSCCArcStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨⟨eB, coB⟩, ⟨lB, eoB⟩⟩, ⟨⟨ipB, cId⟩, a⟩⟩, ⟨j, jEnd, mC⟩⟩
    dsimp only [scanFwdSCCArcSafe] at h ⊢
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
    first
    | exact h0 | exact h1 | exact h2 | exact h3
    | exact h4.of_le (by omega) | exact h5 | exact h6)

private theorem memoryCost_scanFwdSCCArcStep_le
    (x : (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ × ℕ)) (s : Memory.State) :
    1 ≤ memoryCost (scanFwdSCCArcStep x) s ∧ memoryCost (scanFwdSCCArcStep x) s ≤ 5 := by
  rcases x with ⟨⟨⟨⟨eB, coB⟩, ⟨lB, eoB⟩⟩, ⟨⟨ipB, cId⟩, a⟩⟩, ⟨j, jEnd, mC⟩⟩
  unfold scanFwdSCCArcStep
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
  split_ifs
  · rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, memoryCost_pure]; omega
  · rw [memoryCost_bind', memoryCost_write, memoryCost_pure]; omega

/-- Scan all outgoing arcs of `C[a]`, emitting induced pairs and marking `extOutB[a]`. -/
def scanFwdSCCRowStep :
    (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ × ℕ))) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((((offB, edgeB), (compOfB, compVertsB)), ((locIdB, extOutB), (indPairB, cStart, cId))),
      (a, mC)) => do
    let u ← Memory.read (compVertsB + cStart + a)
    let j0 ← Memory.read (offB + u)
    let j1 ← Memory.read (offB + u + 1)
    let (_, _, mC') ← boundedWhile (fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1) scanFwdSCCArcStep
      (((edgeB, compOfB), (locIdB, extOutB)), ((indPairB, cId), a)) (j1 - j0) (j0, j1, mC)
    pure (a + 1, mC')

/-- Realization precondition for `scanFwdSCCRowStep`. -/
@[expose] def scanFwdSCCRowSafe (w : ℕ)
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ × ℕ))) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let ((((offB, edgeB), (compOfB, compVertsB)), ((locIdB, extOutB), (indPairB, cStart, _cId))),
      (a, mC)) := d
  let u := s.mem (compVertsB + cStart + a)
  let j0 := s.mem (offB + u)
  let j1 := s.mem (offB + u + 1)
  ∃ n : ℕ, j0 ≤ j1 ∧ Fits w 1 ∧ Fits w (compVertsB + cStart + a) ∧ Fits w (offB + u + 1) ∧
    Fits w (edgeB + j1) ∧ Fits w (compOfB + n) ∧ Fits w (locIdB + n) ∧
    Fits w (indPairB + 2 * (mC + (j1 - j0)) + 1) ∧ Fits w (extOutB + a + 1) ∧
    (∀ j, j0 ≤ j → j < j1 → s.mem (edgeB + j) < n) ∧
    edgeB + j1 ≤ extOutB ∧ extOutB + a < indPairB

theorem scanFwdSCCRowStep_realizes :
    Realizes .exact scanFwdSCCRowStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ × ℕ))) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) scanFwdSCCRowSafe (fun _ _ => 0) := by
  unfold scanFwdSCCRowStep
  have hpos : ∀ x s, 1 ≤ memoryCost (scanFwdSCCArcStep x) s := fun x s =>
    (memoryCost_scanFwdSCCArcStep_le x s).1
  realize [scanFwdSCCArcStep_realizes, hpos]
  all_goals (
    rcases d with ⟨⟨⟨⟨oB, eB⟩, ⟨coB, cvB⟩⟩, ⟨⟨lB, eoB⟩, ⟨ipB, cSt, cId⟩⟩⟩, ⟨a, mC⟩⟩
    dsimp only [scanFwdSCCRowSafe] at h ⊢
    obtain ⟨n, hj01, hf1, hfcv, hfo, hfe, hfco, hfl, hfip, hfeo, hedge_lt, hd1, hd2⟩ := h
    first
    | exact hfcv.of_le (by omega)
    | exact hfo.of_le (by omega)
    | exact hfeo.of_le (by omega)
    | ( intro _
        set u := s.mem (cvB + cSt + a)
        have hgo : ∀ (rem j mc : ℕ) (t : Memory.State),
            j + rem = s.mem (oB + u + 1) →
            mc + rem ≤ mC + (s.mem (oB + u + 1) - s.mem (oB + u)) →
            (∀ k, j ≤ k → k < s.mem (oB + u + 1) → t.mem (eB + k) < n) →
            whileSafe (fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1) scanFwdSCCArcStep scanFwdSCCArcSafe w
              (((eB, coB), (lB, eoB)), ((ipB, cId), a)) rem (j, s.mem (oB + u + 1), mc) t := by
          intro rem
          induction rem with
          | zero => intro j mc t hsum _ _; unfold whileSafe; dsimp only; omega
          | succ rem ih =>
            intro j mc t hsum hmc hlt_e
            unfold whileSafe
            have hlt : j < s.mem (oB + u + 1) := by omega
            rw [ite_eq_left hlt]
            have hve : t.mem (eB + j) < n := hlt_e j le_rfl hlt
            refine ⟨⟨hf1, hfe.of_le (by omega), hfco.of_le (by omega), hfl.of_le (by omega),
              hfip.of_le (by omega), hfeo.of_le (by omega), hfe.of_le (by omega),
              hfip.of_le (by omega)⟩, ?_⟩
            unfold scanFwdSCCArcStep
            rw [clientResult_bind_read, clientState_bind_read,
              clientResult_bind_read, clientState_bind_read]
            split_ifs
            · rw [clientResult_bind_read, clientState_bind_read,
                clientResult_bind_write, clientState_bind_write,
                clientResult_bind_write, clientState_bind_write,
                clientResult_pure, clientState_pure]
              exact ih (j + 1) (mc + 1) _ (by omega) (by omega) (fun k hk1 hk2 => by
                dsimp only
                rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                exact hlt_e k (by omega) hk2)
            · rw [clientResult_bind_write, clientState_bind_write,
                clientResult_pure, clientState_pure]
              exact ih (j + 1) mc _ (by omega) (by omega) (fun k hk1 hk2 => by
                dsimp only
                rw [Function.update_of_ne (by omega)]
                exact hlt_e k (by omega) hk2)
        exact whileSafe_mono (s₁ := scanFwdSCCArcSafe)
          (s₂ := fun w x s => scanFwdSCCArcSafe w
            ((((eB, coB), (lB, eoB)), ((ipB, cId), a)), x.2.1, x.2.2.1, x.2.2.2) s)
          (fun _ _ hs => hs)
          (hgo (s.mem (oB + u + 1) - s.mem (oB + u)) (s.mem (oB + u)) mC s
            (by omega) (by omega) hedge_lt)))

/-- Standalone loop wrapper for `scanFwdSCCRowStep`. -/
@[expose] def scanFwdSCCProg :
    ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ × ℕ))) × ℕ) → Memory.Prog (ℕ × ℕ)
  | (env, k) => iterate scanFwdSCCRowStep env k (0, 0)

theorem scanFwdSCCProg_realizes :
    Realizes .exact scanFwdSCCProg
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ × ℕ))) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => iterationSafe scanFwdSCCRowStep scanFwdSCCRowSafe w d.1 d.2 (0, 0) s)
      (fun _ _ => 0) := by
  unfold scanFwdSCCProg
  realize [scanFwdSCCRowStep_realizes]
  rcases d with ⟨⟨⟨⟨oB, eB⟩, ⟨coB, cvB⟩⟩, ⟨⟨lB, eoB⟩, ⟨ipB, cSt, cId⟩⟩⟩, k⟩
  refine iterationSafe_map (step := scanFwdSCCRowStep) (safe := scanFwdSCCRowSafe)
    ?_ ?_ _ _ _ h <;> intros <;> first | rfl | assumption

theorem csrOffset_succ_fin' {n : ℕ} (adj : Fin n → List (Fin n)) (u : Fin n) :
    csrOffset adj (u.val + 1) = csrOffset adj u.val + (adj u).length := by
  have hlt : u.val < (List.finRange n).length := by simp [u.isLt]
  simp [csrOffset, List.take_succ_eq_append_getElem hlt, List.getElem_finRange]

theorem scanFwdSCC_spec (G : Graph) {C : List (Fin G.n)} (_hnd : C.Nodup)
    {w offB edgeB compOfB compVertsB locIdB extOutB indPairB cStart cId : ℕ}
    (hdo : offB + G.n + 1 ≤ extOutB) (hde : edgeB + G.m ≤ extOutB)
    (hdco : compOfB + G.n ≤ extOutB) (hdcv : compVertsB + cStart + C.length ≤ extOutB)
    (hdl : locIdB + G.n ≤ extOutB) (hdeo : extOutB + C.length ≤ indPairB)
    (hfit : Fits w (indPairB + 2 * outDegreeSum G.adj C + 1))
    {s : Memory.State} (hfr : indPairB + 2 * outDegreeSum G.adj C ≤ s.frontier)
    (hcsr : CSRAt G.adj offB edgeB s.mem)
    (hco : ∀ v : Fin G.n, s.mem (compOfB + v.val) = cId ↔ v ∈ C)
    (hcv : FinAt C (compVertsB + cStart) s.mem)
    (hloc : ∀ a : Fin C.length, s.mem (locIdB + C[a].val) = a.val)
    (heo0 : ∀ a < C.length, s.mem (extOutB + a) = 0) :
    let env := (((offB, edgeB), (compOfB, compVertsB)),
      ((locIdB, extOutB), (indPairB, cStart, cId)))
    let prog := iterate scanFwdSCCRowStep env C.length (0, 0)
    let t := (Memory.spec 0).clientState s prog
    iterationSafe scanFwdSCCRowStep scanFwdSCCRowSafe w env C.length (0, 0) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 3 * C.length + 5 * outDegreeSum G.adj C ∧
    (Memory.spec 0).clientResult s prog = (C.length, (indPairs G C).length) ∧
    t.frontier = s.frontier ∧
    PairsAt (indPairs G C) indPairB t.mem ∧
    (∀ a : Fin C.length, t.mem (extOutB + a.val) = (hasExtOutB G C a).toNat) ∧
    (∀ addr, (addr < extOutB ∨ extOutB + C.length ≤ addr) →
      (addr < indPairB ∨ indPairB + 2 * (indPairs G C).length ≤ addr) →
      t.mem addr = s.mem addr) := by
  have hm_eq : G.m = csrOffset G.adj G.n := rfl
  have hf1 : Fits w 1 := hfit.of_le (by omega)
  have hrow : ∀ (a : Fin C.length) (mc0 : ℕ) (t : Memory.State),
      mc0 + (G.adj C[a]).length ≤ outDegreeSum G.adj C →
      t.frontier = s.frontier →
      CSRAt G.adj offB edgeB t.mem →
      (∀ v : Fin G.n, t.mem (compOfB + v.val) = cId ↔ v ∈ C) →
      (∀ b : Fin C.length, t.mem (locIdB + C[b].val) = b.val) →
      t.mem (extOutB + a.val) = 0 →
      let j0 := csrOffset G.adj C[a].val
      let j1 := csrOffset G.adj (C[a].val + 1)
      let prog := boundedWhile (fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1) scanFwdSCCArcStep
        (((edgeB, compOfB), (locIdB, extOutB)), ((indPairB, cId), a.val)) (j1 - j0) (j0, j1, mc0)
      let tEnd := (Memory.spec 0).clientState t prog
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 5 * (G.adj C[a]).length ∧
      (Memory.spec 0).clientResult t prog = (j1, j1, mc0 + (indRowPairs G C a).length) ∧
      tEnd.frontier = s.frontier ∧
      PairsAt (indRowPairs G C a) (indPairB + 2 * mc0) tEnd.mem ∧
      tEnd.mem (extOutB + a.val) = (hasExtOutB G C a).toNat ∧
      (∀ addr, addr ≠ extOutB + a.val →
        (addr < indPairB + 2 * mc0 ∨
          indPairB + 2 * (mc0 + (indRowPairs G C a).length) ≤ addr) →
        tEnd.mem addr = t.mem addr) := by
    intro a mc0 t hmc0 hfr_t hcsr_t hco_t hloc_t heo_a
    set uF := C[a]
    have hoff := csrOffset_succ_fin' G.adj uF
    have hj1_le : csrOffset G.adj (uF.val + 1) ≤ G.m :=
      hm_eq ▸ csrOffset_mono G.adj (Nat.succ_le_of_lt uF.isLt)
    let fArc : Fin G.n → Option (Fin C.length × Fin C.length) :=
      fun v => (locIdx C v).map fun b => (a, b)
    have hgo_arc : ∀ (rem idx mc : ℕ) (t' : Memory.State),
        (hsum : idx + rem = (G.adj uF).length) →
        mc + rem ≤ outDegreeSum G.adj C →
        t'.frontier = s.frontier →
        CSRAt G.adj offB edgeB t'.mem →
        (∀ v : Fin G.n, t'.mem (compOfB + v.val) = cId ↔ v ∈ C) →
        (∀ b : Fin C.length, t'.mem (locIdB + C[b].val) = b.val) →
        mc = mc0 + (((G.adj uF).take idx).filterMap fArc).length →
        PairsAt (((G.adj uF).take idx).filterMap fArc) (indPairB + 2 * mc0) t'.mem →
        t'.mem (extOutB + a.val) = (decide (∃ v ∈ (G.adj uF).take idx, v ∉ C)).toNat →
        (∀ addr, addr ≠ extOutB + a.val →
          (addr < indPairB + 2 * mc0 ∨ indPairB + 2 * mc ≤ addr) → t'.mem addr = t.mem addr) →
        let prog := boundedWhile (fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1) scanFwdSCCArcStep
          (((edgeB, compOfB), (locIdB, extOutB)), ((indPairB, cId), a.val)) rem
          (csrOffset G.adj uF.val + idx, csrOffset G.adj (uF.val + 1), mc)
        let tEnd := (Memory.spec 0).clientState t' prog
        (Memory.spec w).ValidHistory t' ((Memory.spec w).clientHistory t' prog) ∧
        memoryCost prog t' ≤ 5 * rem ∧
        (Memory.spec 0).clientResult t' prog =
          (csrOffset G.adj (uF.val + 1), csrOffset G.adj (uF.val + 1),
            mc0 + (indRowPairs G C a).length) ∧
        tEnd.frontier = s.frontier ∧
        PairsAt (indRowPairs G C a) (indPairB + 2 * mc0) tEnd.mem ∧
        tEnd.mem (extOutB + a.val) = (hasExtOutB G C a).toNat ∧
        (∀ addr, addr ≠ extOutB + a.val →
          (addr < indPairB + 2 * mc0 ∨
            indPairB + 2 * (mc0 + (indRowPairs G C a).length) ≤ addr) →
          tEnd.mem addr = t.mem addr) := by
      intro rem
      induction rem with
      | zero =>
        intro idx mc t' hsum _ hfr' _ _ _ hmc_eq hpairs' heo' hout'
        have hidx : idx = (G.adj uF).length := by omega
        subst hidx
        have htake_eq : (G.adj uF).take (G.adj uF).length = G.adj uF := List.take_length
        rw [htake_eq] at hmc_eq hpairs' heo'
        subst hmc_eq
        refine ⟨validHistory_pure _ _ _, by unfold boundedWhile; simp [memoryCost_pure],
          by
            unfold boundedWhile; rw [clientResult_pure]
            refine Prod.ext hoff.symm (Prod.ext rfl ?_)
            simp [indRowPairs, fArc, uF],
          by unfold boundedWhile; rw [clientState_pure]; exact hfr',
          by unfold boundedWhile; rw [clientState_pure]; exact hpairs',
          by unfold boundedWhile; rw [clientState_pure]; exact heo',
          fun addr hne hrange => by
            unfold boundedWhile; rw [clientState_pure]
            exact hout' addr hne (by simpa [indRowPairs, fArc, uF] using hrange)⟩
      | succ rem ih =>
        intro idx mc t' hsum hmc_rem hfr' hcsr' hco' hloc' hmc_eq hpairs' heo' hout'
        have hidx_lt : idx < (G.adj uF).length := by omega
        have hlt_j : csrOffset G.adj uF.val + idx < csrOffset G.adj (uF.val + 1) := by omega
        set vF : Fin G.n := (G.adj uF)[idx]'hidx_lt
        have hv_mem : t'.mem (edgeB + (csrOffset G.adj uF.val + idx)) = vF.val := by
          have h1 := hcsr'.2 uF idx hidx_lt
          simpa [Nat.add_assoc] using h1
        have htake_s : (G.adj uF).take (idx + 1) = (G.adj uF).take idx ++ [vF] :=
          List.take_succ_eq_append_getElem hidx_lt
        set envA := (((edgeB, compOfB), (locIdB, extOutB)), ((indPairB, cId), a.val))
        set stA := (csrOffset G.adj uF.val + idx, csrOffset G.adj (uF.val + 1), mc)
        by_cases hvC : vF ∈ C
        · have hcv_eq : t'.mem (compOfB + vF.val) = cId := (hco' vF).mpr hvC
          set bF : Fin C.length := ⟨C.idxOf vF, List.idxOf_lt_length_of_mem hvC⟩
          have hCb : C[bF] = vF := List.getElem_idxOf (List.idxOf_lt_length_of_mem hvC)
          have hloc_v : t'.mem (locIdB + vF.val) = bF.val := by
            have := hloc' bF; rwa [hCb] at this
          have hf_v : fArc vF = some (a, bF) := by
            simp [fArc, locIdx, hvC, bF]
          have hfm_s : (((G.adj uF).take (idx + 1)).filterMap fArc) =
              (((G.adj uF).take idx).filterMap fArc) ++ [(a, bF)] := by
            rw [htake_s, List.filterMap_append, List.filterMap_cons, hf_v, List.filterMap_nil]
          set t1 : Memory.State :=
            ⟨Function.update (Function.update t'.mem (indPairB + mc + mc) a.val)
              (indPairB + mc + mc + 1) bF.val, t'.frontier⟩
          have hres1 : (Memory.spec 0).clientResult t' (scanFwdSCCArcStep (envA, stA)) =
              (csrOffset G.adj uF.val + (idx + 1), csrOffset G.adj (uF.val + 1), mc + 1) := by
            unfold scanFwdSCCArcStep
            rw [clientResult_bind_read, hv_mem, clientResult_bind_read, hcv_eq, ite_eq_left rfl,
              clientResult_bind_read, hloc_v, clientResult_bind_write, clientResult_bind_write,
              clientResult_pure, Nat.add_assoc]
          have hst1 : (Memory.spec 0).clientState t' (scanFwdSCCArcStep (envA, stA)) = t1 := by
            unfold scanFwdSCCArcStep
            rw [clientState_bind_read, hv_mem, clientState_bind_read, hcv_eq, ite_eq_left rfl,
              clientState_bind_read, hloc_v, clientState_bind_write, clientState_bind_write,
              clientState_pure]
          have hvh1 : (Memory.spec w).ValidHistory t'
              ((Memory.spec w).clientHistory t' (scanFwdSCCArcStep (envA, stA))) := by
            unfold scanFwdSCCArcStep
            refine validHistory_read_bind (by omega) ?_
            rw [hv_mem]
            refine validHistory_read_bind (by have := vF.isLt; omega) ?_
            rw [hcv_eq, ite_eq_left rfl]
            refine validHistory_read_bind (by have := vF.isLt; omega) ?_
            rw [hloc_v]
            refine validHistory_write_bind (by omega) (hfit.of_le (by have := a.isLt; omega)) ?_
            refine validHistory_write_bind (by dsimp only; omega)
              (hfit.of_le (by have := bF.isLt; omega)) (validHistory_pure _ _ _)
          have hmc1 : memoryCost (scanFwdSCCArcStep (envA, stA)) t' ≤ 5 :=
            (memoryCost_scanFwdSCCArcStep_le _ _).2
          have ht1_out : ∀ addr, addr ≠ indPairB + mc + mc → addr ≠ indPairB + mc + mc + 1 →
              t1.mem addr = t'.mem addr := fun addr h1 h2 => by
            dsimp only [t1]; rw [Function.update_of_ne h2, Function.update_of_ne h1]
          have hcsr1 : CSRAt G.adj offB edgeB t1.mem := csrAt_of_eqOn hcsr' (le_of_eq hm_eq.symm)
            (fun addr _ ha2 => ht1_out addr (by omega) (by omega))
            (fun addr _ ha2 => ht1_out addr (by omega) (by omega))
          have hco1 : ∀ v : Fin G.n, t1.mem (compOfB + v.val) = cId ↔ v ∈ C := fun v => by
            rw [ht1_out _ (by have := v.isLt; omega) (by have := v.isLt; omega)]; exact hco' v
          have hloc1 : ∀ b : Fin C.length, t1.mem (locIdB + C[b].val) = b.val := fun b => by
            rw [ht1_out _ (by have := C[b].isLt; omega) (by have := C[b].isLt; omega)]
            exact hloc' b
          have hpairs1 : PairsAt (((G.adj uF).take (idx + 1)).filterMap fArc)
              (indPairB + 2 * mc0) t1.mem := by
            intro q hq
            have hq' : q < ((((G.adj uF).take idx).filterMap fArc) ++ [(a, bF)]).length := by
              rwa [← hfm_s]
            have hget : (((G.adj uF).take (idx + 1)).filterMap fArc)[q]'hq =
                ((((G.adj uF).take idx).filterMap fArc) ++ [(a, bF)])[q]'hq' := by
              simp [hfm_s]
            rw [hget]
            rw [List.length_append, List.length_singleton] at hq'
            by_cases hql : q < (((G.adj uF).take idx).filterMap fArc).length
            · rw [List.getElem_append_left hql,
                ht1_out _ (by omega) (by omega), ht1_out _ (by omega) (by omega)]
              exact hpairs' q hql
            · have hqeq : q = (((G.adj uF).take idx).filterMap fArc).length := by omega
              subst hqeq
              rw [List.getElem_append_right le_rfl]
              have h0 : indPairB + 2 * mc0 + (((G.adj uF).take idx).filterMap fArc).length +
                  (((G.adj uF).take idx).filterMap fArc).length = indPairB + mc + mc := by omega
              simp only [Nat.sub_self, List.getElem_cons_zero, h0, t1]
              exact ⟨by rw [Function.update_of_ne (by omega), Function.update_self],
                by rw [Function.update_self]⟩
          have heo1 : t1.mem (extOutB + a.val) =
              (decide (∃ v ∈ (G.adj uF).take (idx + 1), v ∉ C)).toNat := by
            rw [ht1_out _ (by have := a.isLt; omega) (by have := a.isLt; omega), heo']
            congr 1; rw [decide_eq_decide]
            simp only [htake_s, List.mem_append, List.mem_singleton]
            exact ⟨fun ⟨v, hv, hvn⟩ => ⟨v, Or.inl hv, hvn⟩,
              fun ⟨v, hv, hvn⟩ => hv.elim (fun h => ⟨v, h, hvn⟩) (fun h => absurd (h ▸ hvC) hvn)⟩
          have hih := ih (idx + 1) (mc + 1) t1 (by omega) (by omega) hfr' hcsr1 hco1 hloc1
            (by rw [hfm_s, List.length_append, List.length_singleton]; omega) hpairs1 heo1
            (fun addr hne hr => (ht1_out addr (by omega) (by omega)).trans
              (hout' addr hne (by omega)))
          have hbw := boundedWhile_succ_true (cond := fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1)
            (body := scanFwdSCCArcStep) (g := envA) (n := rem) (a := stA) hlt_j
          refine ⟨by rw [hbw]; exact validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.1),
            by rw [hbw, memoryCost_bind', hres1, hst1]; have := hih.2.1; omega,
            by rw [hbw, clientResult_bind, hres1, hst1]; exact hih.2.2.1,
            by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
            by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
            by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.1,
            by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.2⟩
        · have hcv_ne : t'.mem (compOfB + vF.val) ≠ cId := fun h => hvC ((hco' vF).mp h)
          have hf_v : fArc vF = none := by simp [fArc, locIdx, hvC]
          have hfm_s : (((G.adj uF).take (idx + 1)).filterMap fArc) =
              (((G.adj uF).take idx).filterMap fArc) := by
            rw [htake_s, List.filterMap_append, List.filterMap_cons, hf_v, List.filterMap_nil,
              List.append_nil]
          set t1 : Memory.State := ⟨Function.update t'.mem (extOutB + a.val) 1, t'.frontier⟩
          have hres1 : (Memory.spec 0).clientResult t' (scanFwdSCCArcStep (envA, stA)) =
              (csrOffset G.adj uF.val + (idx + 1), csrOffset G.adj (uF.val + 1), mc) := by
            unfold scanFwdSCCArcStep
            rw [clientResult_bind_read, hv_mem, clientResult_bind_read, ite_eq_right hcv_ne,
              clientResult_bind_write, clientResult_pure, Nat.add_assoc]
          have hst1 : (Memory.spec 0).clientState t' (scanFwdSCCArcStep (envA, stA)) = t1 := by
            unfold scanFwdSCCArcStep
            rw [clientState_bind_read, hv_mem, clientState_bind_read, ite_eq_right hcv_ne,
              clientState_bind_write, clientState_pure]
          have hvh1 : (Memory.spec w).ValidHistory t'
              ((Memory.spec w).clientHistory t' (scanFwdSCCArcStep (envA, stA))) := by
            unfold scanFwdSCCArcStep
            refine validHistory_read_bind (by omega) ?_
            rw [hv_mem]
            refine validHistory_read_bind (by have := vF.isLt; omega) ?_
            rw [ite_eq_right hcv_ne]
            exact validHistory_write_bind (by have := a.isLt; omega) hf1 (validHistory_pure _ _ _)
          have hmc1 : memoryCost (scanFwdSCCArcStep (envA, stA)) t' ≤ 5 :=
            (memoryCost_scanFwdSCCArcStep_le _ _).2
          have ht1_out : ∀ addr, addr ≠ extOutB + a.val → t1.mem addr = t'.mem addr :=
            fun addr h1 => by dsimp only [t1]; exact Function.update_of_ne h1 _ _
          have hcsr1 : CSRAt G.adj offB edgeB t1.mem := csrAt_of_eqOn hcsr' (le_of_eq hm_eq.symm)
            (fun addr _ ha2 => ht1_out addr (by omega))
            (fun addr _ ha2 => ht1_out addr (by omega))
          have hco1 : ∀ v : Fin G.n, t1.mem (compOfB + v.val) = cId ↔ v ∈ C := fun v => by
            rw [ht1_out _ (by have := v.isLt; omega)]; exact hco' v
          have hloc1 : ∀ b : Fin C.length, t1.mem (locIdB + C[b].val) = b.val := fun b => by
            rw [ht1_out _ (by have := C[b].isLt; omega)]; exact hloc' b
          have hpairs1 : PairsAt (((G.adj uF).take (idx + 1)).filterMap fArc)
              (indPairB + 2 * mc0) t1.mem := by
            rw [hfm_s]; intro q hq
            rw [ht1_out _ (by have := a.isLt; omega), ht1_out _ (by have := a.isLt; omega)]
            exact hpairs' q hq
          have heo1 : t1.mem (extOutB + a.val) =
              (decide (∃ v ∈ (G.adj uF).take (idx + 1), v ∉ C)).toNat := by
            have hex : ∃ v ∈ (G.adj uF).take (idx + 1), v ∉ C :=
              ⟨vF, by simp [htake_s], hvC⟩
            simp [t1, hex]
          have hih := ih (idx + 1) mc t1 (by omega) (by omega) hfr' hcsr1 hco1 hloc1
            (by rw [hfm_s]; exact hmc_eq) hpairs1 heo1
            (fun addr hne hr => (ht1_out addr hne).trans (hout' addr hne hr))
          have hbw := boundedWhile_succ_true (cond := fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1)
            (body := scanFwdSCCArcStep) (g := envA) (n := rem) (a := stA) hlt_j
          refine ⟨by rw [hbw]; exact validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.1),
            by rw [hbw, memoryCost_bind', hres1, hst1]; have := hih.2.1; omega,
            by rw [hbw, clientResult_bind, hres1, hst1]; exact hih.2.2.1,
            by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
            by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
            by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.1,
            by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.2⟩
    have h0 := hgo_arc (G.adj uF).length 0 mc0 t (Nat.zero_add _) hmc0 hfr_t hcsr_t hco_t hloc_t
      (by simp) (fun _ h => by simp at h) (by simpa using heo_a) (fun _ _ _ => rfl)
    have hdiff : csrOffset G.adj (uF.val + 1) - csrOffset G.adj uF.val = (G.adj uF).length := by
      omega
    simpa [hdiff] using h0
  have hgo : ∀ (rem a : ℕ) (t : Memory.State),
      (hsum : a + rem = C.length) → t.frontier = s.frontier →
      CSRAt G.adj offB edgeB t.mem →
      (∀ v : Fin G.n, t.mem (compOfB + v.val) = cId ↔ v ∈ C) →
      FinAt C (compVertsB + cStart) t.mem →
      (∀ b : Fin C.length, t.mem (locIdB + C[b].val) = b.val) →
      (∀ b, a ≤ b → b < C.length → t.mem (extOutB + b) = 0) →
      (∀ b (hb : b < a), t.mem (extOutB + b) = (hasExtOutB G C ⟨b, by omega⟩).toNat) →
      PairsAt (((List.finRange C.length).take a).flatMap (indRowPairs G C)) indPairB t.mem →
      (∀ addr, (addr < extOutB ∨ extOutB + C.length ≤ addr) →
        (addr < indPairB ∨
          indPairB + 2 * (((List.finRange C.length).take a).flatMap (indRowPairs G C)).length ≤
            addr) →
        t.mem addr = s.mem addr) →
      let env := (((offB, edgeB), (compOfB, compVertsB)),
        ((locIdB, extOutB), (indPairB, cStart, cId)))
      let pref := ((List.finRange C.length).take a).flatMap (indRowPairs G C)
      let prog := iterate scanFwdSCCRowStep env rem (a, pref.length)
      let tEnd := (Memory.spec 0).clientState t prog
      iterationSafe scanFwdSCCRowStep scanFwdSCCRowSafe w env rem (a, pref.length) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 3 * rem + 5 * (outDegreeSum G.adj C - outDegreeSum G.adj (C.take a)) ∧
      (Memory.spec 0).clientResult t prog = (C.length, (indPairs G C).length) ∧
      tEnd.frontier = s.frontier ∧
      PairsAt (indPairs G C) indPairB tEnd.mem ∧
      (∀ b : Fin C.length, tEnd.mem (extOutB + b.val) = (hasExtOutB G C b).toNat) ∧
      (∀ addr, (addr < extOutB ∨ extOutB + C.length ≤ addr) →
        (addr < indPairB ∨ indPairB + 2 * (indPairs G C).length ≤ addr) →
        tEnd.mem addr = s.mem addr) := by
    intro rem
    induction rem with
    | zero =>
      intro a t hsum hfr_t _ _ _ _ _ heo_done hpairs_t hout_t
      have ha : a = C.length := by omega
      subst ha
      have htake : ((List.finRange C.length).take C.length).flatMap (indRowPairs G C) =
          indPairs G C := by rw [List.take_of_length_le (by simp)]; rfl
      refine ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure]; omega,
        by unfold iterate; rw [clientResult_pure, htake],
        by unfold iterate; rw [clientState_pure, hfr_t],
        by unfold iterate; rw [clientState_pure]; rwa [← htake],
        fun b => by unfold iterate; rw [clientState_pure]; exact heo_done b.val b.isLt,
        fun addr h1 h2 => by
          unfold iterate; rw [clientState_pure]
          exact hout_t addr h1 (by rwa [htake])⟩
    | succ rem ih =>
      intro a t hsum hfr_t hcsr_t hco_t hcv_t hloc_t heo_rem heo_done hpairs_t hout_t
      have ha_lt : a < C.length := by omega
      let aF : Fin C.length := ⟨a, ha_lt⟩
      set uF : Fin G.n := C[aF]
      set pref := ((List.finRange C.length).take a).flatMap (indRowPairs G C)
      set pref' := ((List.finRange C.length).take (a + 1)).flatMap (indRowPairs G C)
      have hpref'_eq : pref' = pref ++ indRowPairs G C aF := by
        have hlt : a < (List.finRange C.length).length := by simp [ha_lt]
        simp only [pref', pref, List.take_succ_eq_append_getElem hlt, List.flatMap_append,
          List.flatMap_singleton, List.getElem_finRange]; rfl
      have hpref_le : pref.length ≤ outDegreeSum G.adj (C.take a) := by
        have htk : ∀ k ≤ C.length,
            (((List.finRange C.length).take k).flatMap (indRowPairs G C)).length ≤
              outDegreeSum G.adj (C.take k) := by
          intro k
          induction k with
          | zero => intro _; simp [outDegreeSum]
          | succ k ihk =>
            intro hk
            have hlt : k < (List.finRange C.length).length := by simp; omega
            rw [List.take_succ_eq_append_getElem hlt, List.flatMap_append, List.length_append,
              List.flatMap_singleton, List.getElem_finRange]
            rw [List.take_succ_eq_append_getElem (by omega : k < C.length), outDegreeSum_append]
            have h1 := ihk (by omega)
            let kF : Fin C.length := ⟨k, by omega⟩
            have h2 := length_indRowPairs_le G C kF
            simp only [outDegreeSum, List.map_singleton, List.sum_singleton] at h2 ⊢
            change (((List.finRange C.length).take k).flatMap (indRowPairs G C)).length +
                (indRowPairs G C kF).length ≤
                outDegreeSum G.adj (C.take k) + (G.adj C[kF]).length
            omega
        exact htk a (le_of_lt ha_lt)
      have hdeg_s : outDegreeSum G.adj (C.take (a + 1)) =
          outDegreeSum G.adj (C.take a) + (G.adj uF).length := by
        rw [List.take_succ_eq_append_getElem ha_lt, outDegreeSum_append]
        simp [outDegreeSum, uF, aF]
      have hdeg_le : outDegreeSum G.adj (C.take (a + 1)) ≤ outDegreeSum G.adj C := by
        have hsp : C = C.take (a + 1) ++ C.drop (a + 1) := (List.take_append_drop _ _).symm
        conv_rhs => rw [hsp]
        rw [outDegreeSum_append]; omega
      have hu_mem : t.mem (compVertsB + cStart + a) = uF.val := hcv_t a ha_lt
      have hj0 : t.mem (offB + uF.val) = csrOffset G.adj uF.val :=
        hcsr_t.1 uF.val (le_of_lt uF.isLt)
      have hj1 : t.mem (offB + uF.val + 1) = csrOffset G.adj (uF.val + 1) := by
        have := hcsr_t.1 (uF.val + 1) (Nat.succ_le_of_lt uF.isLt)
        simpa [Nat.add_assoc] using this
      have hoff := csrOffset_succ_fin' G.adj uF
      have hj1_le : csrOffset G.adj (uF.val + 1) ≤ G.m :=
        hm_eq ▸ csrOffset_mono G.adj (Nat.succ_le_of_lt uF.isLt)
      have hpref_row : pref.length + (G.adj C[aF]).length ≤ outDegreeSum G.adj C := by
        change pref.length + (G.adj uF).length ≤ outDegreeSum G.adj C; omega
      have hrs := hrow aF pref.length t hpref_row hfr_t hcsr_t hco_t hloc_t
        (heo_rem a le_rfl ha_lt)
      set bw := boundedWhile (fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1) scanFwdSCCArcStep
        (((edgeB, compOfB), (locIdB, extOutB)), ((indPairB, cId), a))
        (csrOffset G.adj (uF.val + 1) - csrOffset G.adj uF.val)
        (csrOffset G.adj uF.val, csrOffset G.adj (uF.val + 1), pref.length)
      set t1 := (Memory.spec 0).clientState t bw
      set env := (((offB, edgeB), (compOfB, compVertsB)),
        ((locIdB, extOutB), (indPairB, cStart, cId)))
      have hstep_res : (Memory.spec 0).clientResult t
          (scanFwdSCCRowStep (env, (a, pref.length))) = (a + 1, pref'.length) := by
        unfold scanFwdSCCRowStep
        rw [clientResult_bind_read, hu_mem, clientResult_bind_read, hj0,
          clientResult_bind_read, hj1, clientResult_bind, hrs.2.2.1, clientResult_pure,
          hpref'_eq, List.length_append]
      have hstep_st : (Memory.spec 0).clientState t
          (scanFwdSCCRowStep (env, (a, pref.length))) = t1 := by
        unfold scanFwdSCCRowStep
        rw [clientState_bind_read, hu_mem, clientState_bind_read, hj0,
          clientState_bind_read, hj1, clientState_bind, clientState_pure]
      have hstep_vh : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (scanFwdSCCRowStep (env, (a, pref.length)))) := by
        unfold scanFwdSCCRowStep
        refine validHistory_read_bind (by omega) ?_
        rw [hu_mem]
        refine validHistory_read_bind (by have := uF.isLt; omega) ?_
        rw [hj0]
        refine validHistory_read_bind (by have := uF.isLt; omega) ?_
        rw [hj1]
        exact validHistory_bind_step hrs.1 (validHistory_pure _ _ _)
      have hstep_mc : memoryCost (scanFwdSCCRowStep (env, (a, pref.length))) t ≤
          3 + 5 * (G.adj uF).length := by
        unfold scanFwdSCCRowStep
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hu_mem,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hj0,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hj1,
          memoryCost_bind', memoryCost_pure]
        have h2 : memoryCost bw t ≤ 5 * (G.adj uF).length := hrs.2.1
        dsimp only [bw] at h2; omega
      have hstep_safe : scanFwdSCCRowSafe w (env, (a, pref.length)) t := by
        dsimp only [scanFwdSCCRowSafe, env]; rw [hu_mem, hj0, hj1]
        refine ⟨G.n, by omega, hf1, hfit.of_le (by omega), hfit.of_le (by have := uF.isLt; omega),
          hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega), hfit.of_le (by omega), fun j hj1' hj2' => ?_,
          by omega, by omega⟩
        have hidx_lt : j - csrOffset G.adj uF.val < (G.adj uF).length := by omega
        have heq := hcsr_t.2 uF (j - csrOffset G.adj uF.val) hidx_lt
        have hj_eq : edgeB + csrOffset G.adj uF.val + (j - csrOffset G.adj uF.val) =
            edgeB + j := by omega
        rw [hj_eq] at heq; rw [heq]; exact ((G.adj uF)[j - csrOffset G.adj uF.val]'hidx_lt).isLt
      have hcsr1 : CSRAt G.adj offB edgeB t1.mem := csrAt_of_eqOn hcsr_t (le_of_eq hm_eq.symm)
        (fun addr _ ha2 => hrs.2.2.2.2.2.2 addr (by omega) (Or.inl (by omega)))
        (fun addr _ ha2 => hrs.2.2.2.2.2.2 addr (by omega) (Or.inl (by omega)))
      have hco1 : ∀ v : Fin G.n, t1.mem (compOfB + v.val) = cId ↔ v ∈ C := fun v => by
        rw [hrs.2.2.2.2.2.2 _ (by have := v.isLt; omega) (Or.inl (by have := v.isLt; omega))]
        exact hco_t v
      have hcv1 : FinAt C (compVertsB + cStart) t1.mem := fun q hq => by
        rw [hrs.2.2.2.2.2.2 _ (by omega) (Or.inl (by omega))]; exact hcv_t q hq
      have hloc1 : ∀ b : Fin C.length, t1.mem (locIdB + C[b].val) = b.val := fun b => by
        rw [hrs.2.2.2.2.2.2 _ (by have := C[b].isLt; omega) (Or.inl (by have := C[b].isLt; omega))]
        exact hloc_t b
      have heo_rem1 : ∀ b, a + 1 ≤ b → b < C.length → t1.mem (extOutB + b) = 0 :=
        fun b hb1 hb2 => by
        rw [hrs.2.2.2.2.2.2 _ (by dsimp only [aF]; omega) (Or.inl (by omega))]
        exact heo_rem b (by omega) hb2
      have heo_done1 : ∀ b (hb : b < a + 1),
          t1.mem (extOutB + b) = (hasExtOutB G C ⟨b, by omega⟩).toNat := fun b hb => by
        by_cases hba : b = a
        · subst hba; exact hrs.2.2.2.2.2.1
        · rw [hrs.2.2.2.2.2.2 _ (by dsimp only [aF]; omega) (Or.inl (by omega))]
          exact heo_done b (by omega)
      have hpairs1 : PairsAt pref' indPairB t1.mem := by
        intro q hq
        have hq' : q < (pref ++ indRowPairs G C aF).length := by rwa [← hpref'_eq]
        have hget : pref'[q]'hq = (pref ++ indRowPairs G C aF)[q]'hq' := by simp [hpref'_eq]
        rw [hget]
        rw [List.length_append] at hq'
        by_cases hql : q < pref.length
        · rw [List.getElem_append_left hql,
            hrs.2.2.2.2.2.2 _ (by omega) (Or.inl (by omega)),
            hrs.2.2.2.2.2.2 _ (by omega) (Or.inl (by omega))]
          exact hpairs_t q hql
        · rw [List.getElem_append_right (by omega)]
          have h1 := hrs.2.2.2.2.1 (q - pref.length) (by omega)
          have ha1 : indPairB + 2 * pref.length + (q - pref.length) + (q - pref.length) =
              indPairB + q + q := by omega
          rw [ha1] at h1; exact h1
      have hout1 : ∀ addr, (addr < extOutB ∨ extOutB + C.length ≤ addr) →
          (addr < indPairB ∨ indPairB + 2 * pref'.length ≤ addr) → t1.mem addr = s.mem addr := by
        intro addr h1 h2
        rw [hpref'_eq, List.length_append] at h2
        exact (hrs.2.2.2.2.2.2 addr (by rcases h1 with h | h <;> omega)
          (by rcases h2 with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])).trans
          (hout_t addr h1 (by rcases h2 with h | h <;> [exact Or.inl h; exact Or.inr (by omega)]))
      have hih := ih (a + 1) t1 (by omega) hrs.2.2.2.1 hcsr1 hco1 hcv1 hloc1 heo_rem1 heo_done1
        hpairs1 hout1
      refine ⟨⟨hstep_safe, by rw [hstep_res, hstep_st]; exact hih.1⟩,
        validHistory_bind_step hstep_vh (by rw [hstep_res, hstep_st]; exact hih.2.1),
        by unfold iterate; rw [memoryCost_bind', hstep_res, hstep_st]
           have h2 : memoryCost (iterate scanFwdSCCRowStep env rem (a + 1, pref'.length)) t1 ≤
             3 * rem + 5 * (outDegreeSum G.adj C - outDegreeSum G.adj (C.take (a + 1))) :=
             hih.2.2.1
           omega,
        by unfold iterate; rw [clientResult_bind, hstep_res, hstep_st]; exact hih.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.2.2.2⟩
  have hres := hgo C.length 0 s (Nat.zero_add _) rfl hcsr hco hcv hloc
    (fun b _ hb => heo0 b hb) (fun _ h => by omega) (fun _ h => by simp at h) (fun _ _ _ => rfl)
  simpa [outDegreeSum] using hres

/-! ### Step 3: Reverse scan setting `extInB` -/

private def scanRevSCCArcStep : ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (((revEdgeB, compOfB), (extInB, cId, a)), (j, jEnd)) => do
    let u ← Memory.read (revEdgeB + j)
    let cu ← Memory.read (compOfB + u)
    if cu = cId then
      pure (j + 1, jEnd)
    else
      Memory.write (extInB + a) 1
      pure (j + 1, jEnd)

private def scanRevSCCArcSafe (w : ℕ) (d : ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ))
    (s : Memory.State) : Prop :=
  let (((revEdgeB, compOfB), (extInB, _cId, a)), (j, _jEnd)) := d
  Fits w 1 ∧ Fits w (revEdgeB + j) ∧ Fits w (compOfB + s.mem (revEdgeB + j)) ∧
  Fits w (extInB + a) ∧ Fits w (j + 1)

private theorem scanRevSCCArcStep_realizes :
    Realizes .exact scanRevSCCArcStep (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) scanRevSCCArcSafe (fun _ _ => 0) := by
  unfold scanRevSCCArcStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨reB, coB⟩, ⟨eiB, cId, a⟩⟩, ⟨j, jEnd⟩⟩
    dsimp only [scanRevSCCArcSafe] at h ⊢
    obtain ⟨h0, h1, h2, h3, h4⟩ := h
    first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4)

private theorem memoryCost_scanRevSCCArcStep_le (x : ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ))
    (s : Memory.State) :
    1 ≤ memoryCost (scanRevSCCArcStep x) s ∧ memoryCost (scanRevSCCArcStep x) s ≤ 3 := by
  rcases x with ⟨⟨⟨reB, coB⟩, ⟨eiB, cId, a⟩⟩, ⟨j, jEnd⟩⟩
  unfold scanRevSCCArcStep
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
  split_ifs
  · rw [memoryCost_pure]; omega
  · rw [memoryCost_bind', memoryCost_write, memoryCost_pure]; omega

/-- Scan all incoming arcs of `C[a]` via transpose CSR, setting `extInB[a]`. -/
def scanRevSCCRowStep : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ × ℕ)) × ℕ → Memory.Prog ℕ
  | ((((revOffB, revEdgeB), (compOfB, compVertsB)), (extInB, cStart, cId)), a) => do
    let v ← Memory.read (compVertsB + cStart + a)
    let j0 ← Memory.read (revOffB + v)
    let j1 ← Memory.read (revOffB + v + 1)
    let _ ← boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) scanRevSCCArcStep
      ((revEdgeB, compOfB), (extInB, cId, a)) (j1 - j0) (j0, j1)
    pure (a + 1)

/-- Realization precondition for `scanRevSCCRowStep`. -/
@[expose] def scanRevSCCRowSafe (w : ℕ) (d : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ × ℕ)) × ℕ)
    (s : Memory.State) : Prop :=
  let ((((revOffB, revEdgeB), (compOfB, compVertsB)), (extInB, cStart, _cId)), a) := d
  let v := s.mem (compVertsB + cStart + a)
  let j0 := s.mem (revOffB + v)
  let j1 := s.mem (revOffB + v + 1)
  ∃ n : ℕ, j0 ≤ j1 ∧ Fits w 1 ∧ Fits w (compVertsB + cStart + a) ∧ Fits w (revOffB + v + 1) ∧
    Fits w (revEdgeB + j1) ∧ Fits w (compOfB + n) ∧ Fits w (extInB + a + 1) ∧
    (∀ j, j0 ≤ j → j < j1 → s.mem (revEdgeB + j) < n) ∧ revEdgeB + j1 ≤ extInB

theorem scanRevSCCRowStep_realizes :
    Realizes .exact scanRevSCCRowStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ)) scanRevSCCRowSafe (fun _ _ => 0) := by
  unfold scanRevSCCRowStep
  have hpos : ∀ x s, 1 ≤ memoryCost (scanRevSCCArcStep x) s := fun x s =>
    (memoryCost_scanRevSCCArcStep_le x s).1
  realize [scanRevSCCArcStep_realizes, hpos]
  all_goals (
    rcases d with ⟨⟨⟨⟨roB, reB⟩, ⟨coB, cvB⟩⟩, ⟨eiB, cSt, cId⟩⟩, a⟩
    dsimp only [scanRevSCCRowSafe] at h ⊢
    obtain ⟨n, hj01, hf1, hfcv, hfo, hfe, hfco, hfei, hedge_lt, hd1⟩ := h
    first
    | exact hfcv.of_le (by omega)
    | exact hfo.of_le (by omega)
    | exact hfei.of_le (by omega)
    | ( intro _
        set v := s.mem (cvB + cSt + a)
        have hgo : ∀ (rem j : ℕ) (t : Memory.State),
            j + rem = s.mem (roB + v + 1) →
            (∀ k, j ≤ k → k < s.mem (roB + v + 1) → t.mem (reB + k) < n) →
            whileSafe (fun _ (p : ℕ × ℕ) => p.1 < p.2) scanRevSCCArcStep scanRevSCCArcSafe w
              ((reB, coB), (eiB, cId, a)) rem (j, s.mem (roB + v + 1)) t := by
          intro rem
          induction rem with
          | zero => intro j t hsum _; unfold whileSafe; dsimp only; omega
          | succ rem ih =>
            intro j t hsum hlt_e
            unfold whileSafe
            have hlt : j < s.mem (roB + v + 1) := by omega
            rw [ite_eq_left hlt]
            have hve : t.mem (reB + j) < n := hlt_e j le_rfl hlt
            refine ⟨⟨hf1, hfe.of_le (by omega), hfco.of_le (by omega), hfei.of_le (by omega),
              hfe.of_le (by omega)⟩, ?_⟩
            unfold scanRevSCCArcStep
            rw [clientResult_bind_read, clientState_bind_read,
              clientResult_bind_read, clientState_bind_read]
            split_ifs
            · rw [clientResult_pure, clientState_pure]
              exact ih (j + 1) t (by omega) (fun k hk1 hk2 => hlt_e k (by omega) hk2)
            · rw [clientResult_bind_write, clientState_bind_write,
                clientResult_pure, clientState_pure]
              exact ih (j + 1) _ (by omega) (fun k hk1 hk2 => by
                dsimp only; rw [Function.update_of_ne (by omega)]; exact hlt_e k (by omega) hk2)
        exact whileSafe_mono (s₁ := scanRevSCCArcSafe)
          (s₂ := fun w x s => scanRevSCCArcSafe w (((reB, coB), (eiB, cId, a)), x.2.1, x.2.2) s)
          (fun _ _ hs => hs)
          (hgo (s.mem (roB + v + 1) - s.mem (roB + v)) (s.mem (roB + v)) s (by omega) hedge_lt)))

/-- Standalone loop wrapper for `scanRevSCCRowStep`. -/
@[expose] def scanRevSCCProg :
    ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ × ℕ)) × ℕ) → Memory.Prog ℕ
  | (env, k) => iterate scanRevSCCRowStep env k 0

theorem scanRevSCCProg_realizes :
    Realizes .exact scanRevSCCProg
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => iterationSafe scanRevSCCRowStep scanRevSCCRowSafe w d.1 d.2 0 s)
      (fun _ _ => 0) := by
  unfold scanRevSCCProg
  realize [scanRevSCCRowStep_realizes]
  rcases d with ⟨⟨⟨⟨roB, reB⟩, ⟨coB, cvB⟩⟩, ⟨eiB, cSt, cId⟩⟩, k⟩
  refine iterationSafe_map (step := scanRevSCCRowStep) (safe := scanRevSCCRowSafe)
    ?_ ?_ _ _ _ h <;> intros <;> first | rfl | assumption

theorem scanRevSCC_spec (G : Graph) {C : List (Fin G.n)}
    {w revOffB revEdgeB compOfB compVertsB extInB cStart cId : ℕ}
    (hdro : revOffB + G.n + 1 ≤ extInB) (hdre : revEdgeB + G.m ≤ extInB)
    (hdco : compOfB + G.n ≤ extInB) (hdcv : compVertsB + cStart + C.length ≤ extInB)
    (hfit : Fits w (extInB + C.length + 1))
    {s : Memory.State} (hfr : extInB + C.length ≤ s.frontier)
    (hrcsr : CSRAt (transposeAdj G.adj (List.finRange G.n)) revOffB revEdgeB s.mem)
    (hco : ∀ v : Fin G.n, s.mem (compOfB + v.val) = cId ↔ v ∈ C)
    (hcv : FinAt C (compVertsB + cStart) s.mem)
    (hei0 : ∀ a < C.length, s.mem (extInB + a) = 0) :
    let revAdj := transposeAdj G.adj (List.finRange G.n)
    let env := (((revOffB, revEdgeB), (compOfB, compVertsB)), (extInB, cStart, cId))
    let prog := iterate scanRevSCCRowStep env C.length 0
    let t := (Memory.spec 0).clientState s prog
    iterationSafe scanRevSCCRowStep scanRevSCCRowSafe w env C.length 0 s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 3 * C.length + 3 * outDegreeSum revAdj C ∧
    t.frontier = s.frontier ∧
    (∀ a : Fin C.length, t.mem (extInB + a.val) = (hasExtInB G C a).toNat) ∧
    (∀ addr, addr < extInB ∨ extInB + C.length ≤ addr → t.mem addr = s.mem addr) := by
  set revAdj := transposeAdj G.adj (List.finRange G.n)
  have hm_rev : csrOffset revAdj G.n = G.m := by
    rw [show revAdj = adjFromPairs G.n (revPairs G) from (adjFromPairs_revPairs G).symm,
      csrOffset_adjFromPairs_full, length_revPairs]; rfl
  have hf1 : Fits w 1 := hfit.of_le (by omega)
  have hrow : ∀ (a : Fin C.length) (t : Memory.State),
      t.frontier = s.frontier →
      CSRAt revAdj revOffB revEdgeB t.mem →
      (∀ u : Fin G.n, t.mem (compOfB + u.val) = cId ↔ u ∈ C) →
      t.mem (extInB + a.val) = 0 →
      let j0 := csrOffset revAdj C[a].val
      let j1 := csrOffset revAdj (C[a].val + 1)
      let prog := boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) scanRevSCCArcStep
        ((revEdgeB, compOfB), (extInB, cId, a.val)) (j1 - j0) (j0, j1)
      let tEnd := (Memory.spec 0).clientState t prog
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 3 * (revAdj C[a]).length ∧
      tEnd.frontier = s.frontier ∧
      tEnd.mem (extInB + a.val) = (hasExtInB G C a).toNat ∧
      (∀ addr, addr ≠ extInB + a.val → tEnd.mem addr = t.mem addr) := by
    intro a t hfr_t hrcsr_t hco_t hei_a
    set vF := C[a]
    have hoff := csrOffset_succ_fin' revAdj vF
    have hj1_le : csrOffset revAdj (vF.val + 1) ≤ G.m :=
      hm_rev ▸ csrOffset_mono revAdj (Nat.succ_le_of_lt vF.isLt)
    have hgo_arc : ∀ (rem idx : ℕ) (t' : Memory.State),
        (hsum : idx + rem = (revAdj vF).length) →
        t'.frontier = s.frontier →
        CSRAt revAdj revOffB revEdgeB t'.mem →
        (∀ u : Fin G.n, t'.mem (compOfB + u.val) = cId ↔ u ∈ C) →
        t'.mem (extInB + a.val) = (decide (∃ u ∈ (revAdj vF).take idx, u ∉ C)).toNat →
        (∀ addr, addr ≠ extInB + a.val → t'.mem addr = t.mem addr) →
        let prog := boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) scanRevSCCArcStep
          ((revEdgeB, compOfB), (extInB, cId, a.val)) rem
          (csrOffset revAdj vF.val + idx, csrOffset revAdj (vF.val + 1))
        let tEnd := (Memory.spec 0).clientState t' prog
        (Memory.spec w).ValidHistory t' ((Memory.spec w).clientHistory t' prog) ∧
        memoryCost prog t' ≤ 3 * rem ∧
        tEnd.frontier = s.frontier ∧
        tEnd.mem (extInB + a.val) = (hasExtInB G C a).toNat ∧
        (∀ addr, addr ≠ extInB + a.val → tEnd.mem addr = t.mem addr) := by
      intro rem
      induction rem with
      | zero =>
        intro idx t' hsum hfr' _ _ hei' hout'
        have hidx : idx = (revAdj vF).length := by omega
        subst hidx
        rw [List.take_length] at hei'
        refine ⟨validHistory_pure _ _ _, by unfold boundedWhile; simp [memoryCost_pure],
          by unfold boundedWhile; rw [clientState_pure]; exact hfr',
          by
            unfold boundedWhile; rw [clientState_pure, hei', hasExtInB],
          fun addr hne => by unfold boundedWhile; rw [clientState_pure]; exact hout' addr hne⟩
      | succ rem ih =>
        intro idx t' hsum hfr' hrcsr' hco' hei' hout'
        have hidx_lt : idx < (revAdj vF).length := by omega
        have hlt_j : csrOffset revAdj vF.val + idx < csrOffset revAdj (vF.val + 1) := by omega
        set uF : Fin G.n := (revAdj vF)[idx]'hidx_lt
        have hu_mem : t'.mem (revEdgeB + (csrOffset revAdj vF.val + idx)) = uF.val := by
          have h1 := hrcsr'.2 vF idx hidx_lt; simpa [Nat.add_assoc] using h1
        have htake_s : (revAdj vF).take (idx + 1) = (revAdj vF).take idx ++ [uF] :=
          List.take_succ_eq_append_getElem hidx_lt
        set envA := ((revEdgeB, compOfB), (extInB, cId, a.val))
        set stA := (csrOffset revAdj vF.val + idx, csrOffset revAdj (vF.val + 1))
        by_cases huC : uF ∈ C
        · have hcu_eq : t'.mem (compOfB + uF.val) = cId := (hco' uF).mpr huC
          have hres1 : (Memory.spec 0).clientResult t' (scanRevSCCArcStep (envA, stA)) =
              (csrOffset revAdj vF.val + (idx + 1), csrOffset revAdj (vF.val + 1)) := by
            unfold scanRevSCCArcStep
            rw [clientResult_bind_read, hu_mem, clientResult_bind_read, hcu_eq, ite_eq_left rfl,
              clientResult_pure, Nat.add_assoc]
          have hst1 : (Memory.spec 0).clientState t' (scanRevSCCArcStep (envA, stA)) = t' := by
            unfold scanRevSCCArcStep
            rw [clientState_bind_read, hu_mem, clientState_bind_read, hcu_eq, ite_eq_left rfl,
              clientState_pure]
          have hvh1 : (Memory.spec w).ValidHistory t'
              ((Memory.spec w).clientHistory t' (scanRevSCCArcStep (envA, stA))) := by
            unfold scanRevSCCArcStep
            refine validHistory_read_bind (by omega) ?_
            rw [hu_mem]
            refine validHistory_read_bind (by have := uF.isLt; omega) ?_
            rw [hcu_eq, ite_eq_left rfl]; exact validHistory_pure _ _ _
          have hmc1 : memoryCost (scanRevSCCArcStep (envA, stA)) t' ≤ 3 :=
            (memoryCost_scanRevSCCArcStep_le _ _).2
          have hei1 : t'.mem (extInB + a.val) =
              (decide (∃ u ∈ (revAdj vF).take (idx + 1), u ∉ C)).toNat := by
            rw [hei']; congr 1; rw [decide_eq_decide]
            simp only [htake_s, List.mem_append, List.mem_singleton]
            exact ⟨fun ⟨u, hu, hun⟩ => ⟨u, Or.inl hu, hun⟩,
              fun ⟨u, hu, hun⟩ => hu.elim (fun h => ⟨u, h, hun⟩) (fun h => absurd (h ▸ huC) hun)⟩
          have hih := ih (idx + 1) t' (by omega) hfr' hrcsr' hco' hei1 hout'
          have hbw := boundedWhile_succ_true (cond := fun _ (p : ℕ × ℕ) => p.1 < p.2)
            (body := scanRevSCCArcStep) (g := envA) (n := rem) (a := stA) hlt_j
          refine ⟨by rw [hbw]; exact validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.1),
            by rw [hbw, memoryCost_bind', hres1, hst1]; have := hih.2.1; omega,
            by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.1,
            by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
            by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.2⟩
        · have hcu_ne : t'.mem (compOfB + uF.val) ≠ cId := fun h => huC ((hco' uF).mp h)
          set t1 : Memory.State := ⟨Function.update t'.mem (extInB + a.val) 1, t'.frontier⟩
          have hres1 : (Memory.spec 0).clientResult t' (scanRevSCCArcStep (envA, stA)) =
              (csrOffset revAdj vF.val + (idx + 1), csrOffset revAdj (vF.val + 1)) := by
            unfold scanRevSCCArcStep
            rw [clientResult_bind_read, hu_mem, clientResult_bind_read, ite_eq_right hcu_ne,
              clientResult_bind_write, clientResult_pure, Nat.add_assoc]
          have hst1 : (Memory.spec 0).clientState t' (scanRevSCCArcStep (envA, stA)) = t1 := by
            unfold scanRevSCCArcStep
            rw [clientState_bind_read, hu_mem, clientState_bind_read, ite_eq_right hcu_ne,
              clientState_bind_write, clientState_pure]
          have hvh1 : (Memory.spec w).ValidHistory t'
              ((Memory.spec w).clientHistory t' (scanRevSCCArcStep (envA, stA))) := by
            unfold scanRevSCCArcStep
            refine validHistory_read_bind (by omega) ?_
            rw [hu_mem]
            refine validHistory_read_bind (by have := uF.isLt; omega) ?_
            rw [ite_eq_right hcu_ne]
            exact validHistory_write_bind (by have := a.isLt; omega) hf1 (validHistory_pure _ _ _)
          have hmc1 : memoryCost (scanRevSCCArcStep (envA, stA)) t' ≤ 3 :=
            (memoryCost_scanRevSCCArcStep_le _ _).2
          have ht1_out : ∀ addr, addr ≠ extInB + a.val → t1.mem addr = t'.mem addr :=
            fun addr h1 => by dsimp only [t1]; exact Function.update_of_ne h1 _ _
          have hrcsr1 : CSRAt revAdj revOffB revEdgeB t1.mem :=
            csrAt_of_eqOn hrcsr' (le_of_eq hm_rev)
              (fun addr _ ha2 => ht1_out addr (by omega))
              (fun addr _ ha2 => ht1_out addr (by omega))
          have hco1 : ∀ u : Fin G.n, t1.mem (compOfB + u.val) = cId ↔ u ∈ C := fun u => by
            rw [ht1_out _ (by have := u.isLt; omega)]; exact hco' u
          have hei1 : t1.mem (extInB + a.val) =
              (decide (∃ u ∈ (revAdj vF).take (idx + 1), u ∉ C)).toNat := by
            have hex : ∃ u ∈ (revAdj vF).take (idx + 1), u ∉ C :=
              ⟨uF, by simp [htake_s], huC⟩
            simp [t1, hex]
          have hih := ih (idx + 1) t1 (by omega) hfr' hrcsr1 hco1 hei1
            (fun addr hne => (ht1_out addr hne).trans (hout' addr hne))
          have hbw := boundedWhile_succ_true (cond := fun _ (p : ℕ × ℕ) => p.1 < p.2)
            (body := scanRevSCCArcStep) (g := envA) (n := rem) (a := stA) hlt_j
          refine ⟨by rw [hbw]; exact validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.1),
            by rw [hbw, memoryCost_bind', hres1, hst1]; have := hih.2.1; omega,
            by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.1,
            by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
            by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.2⟩
    have h0 := hgo_arc (revAdj vF).length 0 t (Nat.zero_add _) hfr_t hrcsr_t hco_t
      (by simpa using hei_a) (fun _ _ => rfl)
    have hdiff : csrOffset revAdj (vF.val + 1) - csrOffset revAdj vF.val = (revAdj vF).length := by
      omega
    simpa [hdiff] using h0
  have hgo : ∀ (rem a : ℕ) (t : Memory.State),
      (hsum : a + rem = C.length) → t.frontier = s.frontier →
      CSRAt revAdj revOffB revEdgeB t.mem →
      (∀ u : Fin G.n, t.mem (compOfB + u.val) = cId ↔ u ∈ C) →
      FinAt C (compVertsB + cStart) t.mem →
      (∀ b, a ≤ b → b < C.length → t.mem (extInB + b) = 0) →
      (∀ b (hb : b < a), t.mem (extInB + b) = (hasExtInB G C ⟨b, by omega⟩).toNat) →
      (∀ addr, addr < extInB ∨ extInB + C.length ≤ addr → t.mem addr = s.mem addr) →
      let env := (((revOffB, revEdgeB), (compOfB, compVertsB)), (extInB, cStart, cId))
      let prog := iterate scanRevSCCRowStep env rem a
      let tEnd := (Memory.spec 0).clientState t prog
      iterationSafe scanRevSCCRowStep scanRevSCCRowSafe w env rem a t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 3 * rem + 3 * (outDegreeSum revAdj C - outDegreeSum revAdj (C.take a)) ∧
      tEnd.frontier = s.frontier ∧
      (∀ b : Fin C.length, tEnd.mem (extInB + b.val) = (hasExtInB G C b).toNat) ∧
      (∀ addr, addr < extInB ∨ extInB + C.length ≤ addr → tEnd.mem addr = s.mem addr) := by
    intro rem
    induction rem with
    | zero =>
      intro a t hsum hfr_t _ _ _ _ hei_done hout_t
      have ha : a = C.length := by omega
      subst ha
      refine ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure]; omega,
        by unfold iterate; rw [clientState_pure, hfr_t],
        fun b => by unfold iterate; rw [clientState_pure]; exact hei_done b.val b.isLt,
        fun addr ha' => by unfold iterate; rw [clientState_pure]; exact hout_t addr ha'⟩
    | succ rem ih =>
      intro a t hsum hfr_t hrcsr_t hco_t hcv_t hei_rem hei_done hout_t
      have ha_lt : a < C.length := by omega
      let aF : Fin C.length := ⟨a, ha_lt⟩
      set vF : Fin G.n := C[aF]
      have hdeg_s : outDegreeSum revAdj (C.take (a + 1)) =
          outDegreeSum revAdj (C.take a) + (revAdj vF).length := by
        rw [List.take_succ_eq_append_getElem ha_lt, outDegreeSum_append]
        simp [outDegreeSum, vF, aF]
      have hdeg_le : outDegreeSum revAdj (C.take (a + 1)) ≤ outDegreeSum revAdj C := by
        have hsp : C = C.take (a + 1) ++ C.drop (a + 1) := (List.take_append_drop _ _).symm
        conv_rhs => rw [hsp]
        rw [outDegreeSum_append]; omega
      have hv_mem : t.mem (compVertsB + cStart + a) = vF.val := hcv_t a ha_lt
      have hj0 : t.mem (revOffB + vF.val) = csrOffset revAdj vF.val :=
        hrcsr_t.1 vF.val (le_of_lt vF.isLt)
      have hj1 : t.mem (revOffB + vF.val + 1) = csrOffset revAdj (vF.val + 1) := by
        have := hrcsr_t.1 (vF.val + 1) (Nat.succ_le_of_lt vF.isLt)
        simpa [Nat.add_assoc] using this
      have hoff := csrOffset_succ_fin' revAdj vF
      have hj1_le : csrOffset revAdj (vF.val + 1) ≤ G.m :=
        hm_rev ▸ csrOffset_mono revAdj (Nat.succ_le_of_lt vF.isLt)
      have hrs := hrow aF t hfr_t hrcsr_t hco_t (hei_rem a le_rfl ha_lt)
      set bw := boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) scanRevSCCArcStep
        ((revEdgeB, compOfB), (extInB, cId, a))
        (csrOffset revAdj (vF.val + 1) - csrOffset revAdj vF.val)
        (csrOffset revAdj vF.val, csrOffset revAdj (vF.val + 1))
      set t1 := (Memory.spec 0).clientState t bw
      set env := (((revOffB, revEdgeB), (compOfB, compVertsB)), (extInB, cStart, cId))
      have hstep_res : (Memory.spec 0).clientResult t (scanRevSCCRowStep (env, a)) = a + 1 := by
        unfold scanRevSCCRowStep
        rw [clientResult_bind_read, hv_mem, clientResult_bind_read, hj0,
          clientResult_bind_read, hj1, clientResult_bind, clientResult_pure]
      have hstep_st : (Memory.spec 0).clientState t (scanRevSCCRowStep (env, a)) = t1 := by
        unfold scanRevSCCRowStep
        rw [clientState_bind_read, hv_mem, clientState_bind_read, hj0,
          clientState_bind_read, hj1, clientState_bind, clientState_pure]
      have hstep_vh : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (scanRevSCCRowStep (env, a))) := by
        unfold scanRevSCCRowStep
        refine validHistory_read_bind (by omega) ?_; rw [hv_mem]
        refine validHistory_read_bind (by have := vF.isLt; omega) ?_; rw [hj0]
        refine validHistory_read_bind (by have := vF.isLt; omega) ?_; rw [hj1]
        exact validHistory_bind_step hrs.1 (validHistory_pure _ _ _)
      have hstep_mc : memoryCost (scanRevSCCRowStep (env, a)) t ≤ 3 + 3 * (revAdj vF).length := by
        unfold scanRevSCCRowStep
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_mem,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hj0,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hj1,
          memoryCost_bind', memoryCost_pure]
        have h2 : memoryCost bw t ≤ 3 * (revAdj vF).length := hrs.2.1
        dsimp only [bw] at h2; omega
      have hstep_safe : scanRevSCCRowSafe w (env, a) t := by
        dsimp only [scanRevSCCRowSafe, env]; rw [hv_mem, hj0, hj1]
        refine ⟨G.n, by omega, hf1, hfit.of_le (by omega), hfit.of_le (by have := vF.isLt; omega),
          hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          fun j hj1' hj2' => ?_, by omega⟩
        have hidx_lt : j - csrOffset revAdj vF.val < (revAdj vF).length := by omega
        have heq := hrcsr_t.2 vF (j - csrOffset revAdj vF.val) hidx_lt
        have hj_eq : revEdgeB + csrOffset revAdj vF.val + (j - csrOffset revAdj vF.val) =
            revEdgeB + j := by omega
        rw [hj_eq] at heq; rw [heq]; exact ((revAdj vF)[j - csrOffset revAdj vF.val]'hidx_lt).isLt
      have hrcsr1 : CSRAt revAdj revOffB revEdgeB t1.mem :=
        csrAt_of_eqOn hrcsr_t (le_of_eq hm_rev)
          (fun addr _ ha2 => hrs.2.2.2.2 addr (by dsimp only [aF]; omega))
          (fun addr _ ha2 => hrs.2.2.2.2 addr (by dsimp only [aF]; omega))
      have hco1 : ∀ u : Fin G.n, t1.mem (compOfB + u.val) = cId ↔ u ∈ C := fun u => by
        rw [hrs.2.2.2.2 _ (by dsimp only [aF]; have := u.isLt; omega)]; exact hco_t u
      have hcv1 : FinAt C (compVertsB + cStart) t1.mem := fun q hq => by
        rw [hrs.2.2.2.2 _ (by dsimp only [aF]; omega)]; exact hcv_t q hq
      have hei_rem1 : ∀ b, a + 1 ≤ b → b < C.length → t1.mem (extInB + b) = 0 := fun b hb1 hb2 => by
        rw [hrs.2.2.2.2 _ (by dsimp only [aF]; omega)]; exact hei_rem b (by omega) hb2
      have hei_done1 : ∀ b (hb : b < a + 1),
          t1.mem (extInB + b) = (hasExtInB G C ⟨b, by omega⟩).toNat := fun b hb => by
        by_cases hba : b = a
        · subst hba; exact hrs.2.2.2.1
        · rw [hrs.2.2.2.2 _ (by dsimp only [aF]; omega)]; exact hei_done b (by omega)
      have hout1 : ∀ addr, addr < extInB ∨ extInB + C.length ≤ addr → t1.mem addr = s.mem addr :=
        fun addr haddr => (hrs.2.2.2.2 addr
          (by dsimp only [aF]; rcases haddr with h | h <;> omega)).trans (hout_t addr haddr)
      have hih := ih (a + 1) t1 (by omega) hrs.2.2.1 hrcsr1 hco1 hcv1 hei_rem1 hei_done1 hout1
      refine ⟨⟨hstep_safe, by rw [hstep_res, hstep_st]; exact hih.1⟩,
        validHistory_bind_step hstep_vh (by rw [hstep_res, hstep_st]; exact hih.2.1),
        by unfold iterate; rw [memoryCost_bind', hstep_res, hstep_st]; have := hih.2.2.1; omega,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.2⟩
  have hres := hgo C.length 0 s (Nat.zero_add _) rfl hrcsr hco hcv
    (fun b _ hb => hei0 b hb) (fun _ h => by omega) (fun _ _ => rfl)
  simpa [outDegreeSum] using hres

theorem initLocDegProg_eq_iterate (env : (ℕ × ℕ) × (ℕ × ℕ)) (k : ℕ) :
    initLocDegProg (env, k) = iterate initLocDegStep env k (0, 0) := rfl

theorem scanFwdSCCProg_eq_iterate
    (env : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ × ℕ))) (k : ℕ) :
    scanFwdSCCProg (env, k) = iterate scanFwdSCCRowStep env k (0, 0) := rfl

theorem scanRevSCCProg_eq_iterate
    (env : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ × ℕ)) (k : ℕ) :
    scanRevSCCProg (env, k) = iterate scanRevSCCRowStep env k 0 := rfl

end Papers.arxiv_2605_13074
