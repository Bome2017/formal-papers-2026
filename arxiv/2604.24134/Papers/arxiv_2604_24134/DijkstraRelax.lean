module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, John Iacono, Eva
   Rotenberg, Daniel Rutschmann, "Near-Optimal Working-Set Heaps and Dijkstra on Pointer
   Machines", arXiv:2604.24134, https://arxiv.org/abs/2604.24134. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24134.DijkstraLowerBound
public import Papers.arxiv_2604_24134.WorkingSetHeap
import Mathlib.Tactic.Linarith

/-!
# Pointer-Machine Dijkstra Execution Trace and Edge-Relaxation Step

Defines the concrete pointer-machine Dijkstra trace `DijkstraTrace` and complete execution
predicate `DijkstraExec` backed by `wsExec` (`WorkingSetHeap`), and proves the inner
adjacency-list edge-relaxation loop invariant (`dijkstra_relax_list`) used in
`DijkstraUniversal` to establish Corollary 4 (`cor:dijkstra`, `main.tex:263-269`).

## Main definitions

* `Papers.arxiv_2604_24134.DijkstraTrace`: step-by-step pointer-machine Dijkstra trace backed
  by `wsExec` (`MakeHeap`, `Push`, `Pop`, `DecreaseKey`).
* `Papers.arxiv_2604_24134.DijkstraExec`: complete pointer-machine Dijkstra execution on
  `(G, w)` producing a distance-sorted permutation `ord` in `totalTime` steps.

## Main results

* `Papers.arxiv_2604_24134.nextHandle_le_n`: total allocated heap handles are at most `G.n`.
* `Papers.arxiv_2604_24134.dijkstra_relax_list`: inner adjacency-list relaxation invariant
  and amortized potential accounting for `Push` and `DecreaseKey` steps.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.Algorithms.Dijkstra TreeEntropy

/-- Exact concrete execution trace of Dijkstra's algorithm on `(G, w)` equipped with the
pointer-machine working-set heap `wsExec` (`theorem_main`): tracks the concrete pointer-machine
heap state `c`, settled vertex set `S`, tentative distances `D`, settled list, and cumulative step
count (pointer-machine instructions + edge scans). -/
inductive DijkstraTrace (G : DiGraphTop) (w : PosWeight G) :
    PMHeapState ℕ → Finset (Fin G.n) → (Fin G.n → ℕ∞) → List (Fin G.n) → ℕ → Prop where
  /-- Initialize via pointer-machine `MakeHeap` followed by `Push 0` for `G.source`. -/
  | init {c0 c1 : PMHeapState ℕ} {t0 t1 : ℕ}
      (he0 : wsExec PMHeapState.init .makeHeap () c0 t0)
      (he1 : wsExec c0 (.push 0) (0 : ℕ) c1 t1) :
      DijkstraTrace G w c1 ∅ (Function.update (fun _ => ⊤) G.source 0) [] (t0 + t1)
  /-- Pop the minimum-distance vertex `u` via pointer-machine `Pop`, then relax its outgoing
  edges using pointer-machine `Push` / `DecreaseKey` steps. -/
  | popStep {c c' c'' : PMHeapState ℕ} {S : Finset (Fin G.n)} {D D' : Fin G.n → ℕ∞}
      {settled : List (Fin G.n)} {tPrev tPop tRelax : ℕ}
      {j d : ℕ} {u : Fin G.n}
      (hprev : DijkstraTrace G w c S D settled tPrev)
      (hpop : wsExec c .pop (some (j, d)) c' tPop)
      (hrelax :
        ∃ (steps : List (PMHeapState ℕ × ℕ)) (hlen : steps.length = (G.adj u).length + 1),
          steps.head? = some (c', 0) ∧
          steps.getLast? = some (c'', tRelax) ∧
          ∀ (idx : ℕ) (hidx : idx < (G.adj u).length),
            let prev := steps[idx]'(by omega)
            let next := steps[idx + 1]'(by omega)
            (next.1 = prev.1 ∧ next.2 = prev.2 + 1) ∨
            (∃ (vKey hNew tOp : ℕ),
              wsExec prev.1 (.push vKey) hNew next.1 tOp ∧ next.2 = prev.2 + tOp + 1) ∨
            (∃ (hOld vKey tOp : ℕ),
              wsExec prev.1 (.decreaseKey hOld vKey) () next.1 tOp ∧ next.2 = prev.2 + tOp + 1)) :
      DijkstraTrace G w c'' (insert u S) D' (settled ++ [u]) (tPrev + tPop + tRelax)

/-- Complete execution of Dijkstra's algorithm on `(G, w)` equipped with the pointer-machine
working-set heap `wsExec`, producing vertex ordering `ord` in `totalTime` steps (all
pointer-machine heap instructions, edge inspections, and `G.n` steps to emit `ord`). -/
@[expose] def DijkstraExec (G : DiGraphTop) (w : PosWeight G)
    (ord : Fin G.n ≃ Fin G.n) (totalTime : ℕ) : Prop :=
  ∃ (c : PMHeapState ℕ) (S : Finset (Fin G.n)) (D : Fin G.n → ℕ∞)
    (settled : List (Fin G.n)) (tLoop : ℕ),
    DijkstraTrace G w c S D settled tLoop ∧
    (∀ v, D v = (G.withWeights w).dist G.source v) ∧
    (∀ (i : Fin G.n), i.val < settled.length →
      ∃ hi : i.val < settled.length, ord i = settled[i.val]'hi) ∧
    totalTime = tLoop + G.n


theorem nextHandle_le_n {G : DiGraphTop}
    {H : AbstractHeap ℕ} {handle : Fin G.n → Option ℕ}
    (hsurj : ∀ j, j < H.nextHandle → ∃ v, handle v = some j) :
    H.nextHandle ≤ G.n := by
  classical
  let f : Fin H.nextHandle → Fin G.n := fun j => Classical.choose (hsurj j.val j.isLt)
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ hEq
    have h1 := Classical.choose_spec (hsurj j₁.val j₁.isLt)
    have h2 := Classical.choose_spec (hsurj j₂.val j₂.isLt)
    change handle (f j₁) = some j₁.val at h1
    change handle (f j₂) = some j₂.val at h2
    rw [hEq] at h1
    exact Fin.ext (Option.some.inj (h1.symm.trans h2))
  simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hf_inj


/-- Inner edge-relaxation loop after popping vertex `u` with exact distance `du`. -/
theorem dijkstra_relax_list {G : DiGraphTop}
    {u : Fin G.n} {du : ℕ} {S : Finset (Fin G.n)} {settled : List (Fin G.n)}
    {pushBeforePop : List ℕ}
    (ht0 : settled.length < pushBeforePop.length)
    (rem : List (Fin G.n × ℕ))
    (hrem : ∀ e ∈ rem, e.1 ∈ G.adj u ∧ 0 < e.2)
    (cStart : PMHeapState ℕ) (HStart : AbstractHeap ℕ)
    (DStart : Fin G.n → ℕ∞) (handleStart : Fin G.n → Option ℕ)
    (discParentStart : Fin G.n → Option (Fin G.n)) (discStepStart : Fin G.n → ℕ)
    (hrep : wsImpl.rep HStart cStart)
    (hpushCount : HStart.pushCount = HStart.nextHandle)
    (hbirth : ∀ j ∈ HStart.live, HStart.birth j = j + 1)
    (hDu : DStart u = du)
    (hS_le_u : ∀ a ∈ insert u S, DStart a ≤ du)
    (hS_le_unS : ∀ a ∈ insert u S, ∀ v ∉ insert u S, DStart a ≤ DStart v)
    (hpush_le_nh : pushBeforePop[settled.length]'ht0 ≤ HStart.nextHandle)
    (h_isSome : ∀ v, (handleStart v).isSome ↔ DStart v ≠ ⊤)
    (h_lt : ∀ v j, handleStart v = some j → j < HStart.nextHandle)
    (h_inj : ∀ v₁ v₂ j, handleStart v₁ = some j → handleStart v₂ = some j → v₁ = v₂)
    (h_surj : ∀ j, j < HStart.nextHandle → ∃ v, handleStart v = some j)
    (h_live : ∀ v j, handleStart v = some j → (j ∈ HStart.live ↔ v ∉ insert u S))
    (h_key : ∀ v j, handleStart v = some j → v ∉ insert u S →
      ∃ d : ℕ, DStart v = d ∧ HStart.key j = some d)
    (h_src : handleStart G.source = some 0)
    (h_disc : ∀ v, DStart v ≠ ⊤ → v ≠ G.source →
      ∃ a, discParentStart v = some a ∧ v ∈ G.adj a ∧
        ∃ ht : discStepStart v < (settled ++ [u]).length,
          (settled ++ [u])[discStepStart v]'ht = a)
    (h_ge_pb : ∀ v j, handleStart v = some j → v ≠ G.source →
      ∃ ht : discStepStart v < pushBeforePop.length, pushBeforePop[discStepStart v]'ht ≤ j)
    (h_lt_step : ∀ v, DStart v ≠ ⊤ → v ≠ G.source → discStepStart v ≤ settled.length) :
    ∃ (cEnd : PMHeapState ℕ) (HEnd : AbstractHeap ℕ) (tRelax : ℕ)
      (DEnd : Fin G.n → ℕ∞) (handleEnd : Fin G.n → Option ℕ)
      (discParentEnd : Fin G.n → Option (Fin G.n)) (discStepEnd : Fin G.n → ℕ)
      (steps : List (PMHeapState ℕ × ℕ)) (hlen : steps.length = rem.length + 1),
      steps.head? = some (cStart, 0) ∧
      steps.getLast? = some (cEnd, tRelax) ∧
      (∀ (idx : ℕ) (hidx : idx < rem.length),
        let prev := steps[idx]'(by omega)
        let next := steps[idx + 1]'(by omega)
        (next.1 = prev.1 ∧ next.2 = prev.2 + 1) ∨
        (∃ (vKey hNew tOp : ℕ),
          wsExec prev.1 (.push vKey) hNew next.1 tOp ∧ next.2 = prev.2 + tOp + 1) ∨
        (∃ (hOld vKey tOp : ℕ),
          wsExec prev.1 (.decreaseKey hOld vKey) () next.1 tOp ∧ next.2 = prev.2 + tOp + 1)) ∧
      wsImpl.rep HEnd cEnd ∧
      HEnd.pushCount = HEnd.nextHandle ∧
      (∀ j ∈ HEnd.live, HEnd.birth j = j + 1) ∧
      (∀ v, DEnd v = ListInstance.relaxEdges (du : ℕ∞) rem v (DStart v)) ∧
      HStart.nextHandle ≤ HEnd.nextHandle ∧
      (∀ a ∈ insert u S, ∀ v ∉ insert u S, DEnd a ≤ DEnd v) ∧
      (∀ v, (handleEnd v).isSome ↔ DEnd v ≠ ⊤) ∧
      (∀ v j, handleEnd v = some j → j < HEnd.nextHandle) ∧
      (∀ v₁ v₂ j, handleEnd v₁ = some j → handleEnd v₂ = some j → v₁ = v₂) ∧
      (∀ j, j < HEnd.nextHandle → ∃ v, handleEnd v = some j) ∧
      (∀ v j, handleEnd v = some j → (j ∈ HEnd.live ↔ v ∉ insert u S)) ∧
      (∀ v j, handleEnd v = some j → v ∉ insert u S →
        ∃ d : ℕ, DEnd v = d ∧ HEnd.key j = some d) ∧
      handleEnd G.source = some 0 ∧
      (∀ v, DEnd v ≠ ⊤ → v ≠ G.source →
        ∃ a, discParentEnd v = some a ∧ v ∈ G.adj a ∧
          ∃ ht : discStepEnd v < (settled ++ [u]).length,
            (settled ++ [u])[discStepEnd v]'ht = a) ∧
      (∀ v j, handleEnd v = some j → v ≠ G.source →
        ∃ ht : discStepEnd v < pushBeforePop.length, pushBeforePop[discStepEnd v]'ht ≤ j) ∧
      (∀ v, DStart v ≠ ⊤ → DEnd v ≠ ⊤ ∧ discStepEnd v = discStepStart v) ∧
      (∀ v, DStart v = ⊤ → DEnd v ≠ ⊤ → discStepEnd v = settled.length) ∧
      tRelax + wsPotential HEnd cEnd + HStart.nextHandle * (cWsReb + 477031) ≤
        wsPotential HStart cStart + HEnd.nextHandle * (cWsReb + 477031) +
          rem.length * (86 * Nat.inverseAckermann G.n + 1002) := by
  classical
  induction rem generalizing cStart HStart DStart handleStart discParentStart discStepStart with
  | nil =>
    refine ⟨cStart, HStart, 0, DStart, handleStart, discParentStart, discStepStart, [(cStart, 0)],
      rfl, rfl, rfl, fun _ hidx => by simp at hidx, hrep, hpushCount, hbirth, fun _ => rfl, le_rfl,
      hS_le_unS, h_isSome, h_lt, h_inj, h_surj, h_live, h_key, h_src, h_disc, h_ge_pb,
      fun _ h => ⟨h, rfl⟩, fun _ h1 h2 => absurd h1 h2, by simp⟩
  | cons e rest ih =>
    rcases e with ⟨v, ce⟩
    have hv_adj : v ∈ G.adj u := (hrem (v, ce) (List.mem_cons_self ..)).1
    have hce_pos : 0 < ce := (hrem (v, ce) (List.mem_cons_self ..)).2
    have hrest : ∀ e' ∈ rest, e'.1 ∈ G.adj u ∧ 0 < e'.2 :=
      fun e' he' => hrem e' (List.mem_cons_of_mem _ he')
    let D1 : Fin G.n → ℕ∞ :=
      Function.update DStart v (min (DStart v) ((du : ℕ∞) + ce))
    have hD1_eq : ∀ z, D1 z = (if v = z then min (DStart z) ((du : ℕ∞) + ce) else DStart z) := by
      intro z
      by_cases hzv : z = v
      · subst hzv; simp [D1]
      · simp [D1, hzv, Ne.symm hzv]
    have hstep1 :
        ∃ (c1 : PMHeapState ℕ) (H1 : AbstractHeap ℕ) (t1 : ℕ)
          (handle1 : Fin G.n → Option ℕ) (discP1 : Fin G.n → Option (Fin G.n))
          (discS1 : Fin G.n → ℕ),
          ((c1 = cStart ∧ t1 = 1) ∨
            (∃ vKey hNew tOp, wsExec cStart (.push vKey) hNew c1 tOp ∧ t1 = tOp + 1) ∨
            (∃ hOld vKey tOp,
              wsExec cStart (.decreaseKey hOld vKey) () c1 tOp ∧ t1 = tOp + 1)) ∧
          wsImpl.rep H1 c1 ∧
          H1.pushCount = H1.nextHandle ∧
          (∀ j ∈ H1.live, H1.birth j = j + 1) ∧
          HStart.nextHandle ≤ H1.nextHandle ∧
          D1 u = du ∧
          (∀ a ∈ insert u S, D1 a ≤ du) ∧
          (∀ a ∈ insert u S, ∀ z ∉ insert u S, D1 a ≤ D1 z) ∧
          (∀ z, (handle1 z).isSome ↔ D1 z ≠ ⊤) ∧
          (∀ z j, handle1 z = some j → j < H1.nextHandle) ∧
          (∀ z₁ z₂ j, handle1 z₁ = some j → handle1 z₂ = some j → z₁ = z₂) ∧
          (∀ j, j < H1.nextHandle → ∃ z, handle1 z = some j) ∧
          (∀ z j, handle1 z = some j → (j ∈ H1.live ↔ z ∉ insert u S)) ∧
          (∀ z j, handle1 z = some j → z ∉ insert u S →
            ∃ d : ℕ, D1 z = d ∧ H1.key j = some d) ∧
          handle1 G.source = some 0 ∧
          (∀ z, D1 z ≠ ⊤ → z ≠ G.source →
            ∃ a, discP1 z = some a ∧ z ∈ G.adj a ∧
              ∃ ht : discS1 z < (settled ++ [u]).length,
                (settled ++ [u])[discS1 z]'ht = a) ∧
          (∀ z j, handle1 z = some j → z ≠ G.source →
            ∃ ht : discS1 z < pushBeforePop.length, pushBeforePop[discS1 z]'ht ≤ j) ∧
          (∀ z, D1 z ≠ ⊤ → z ≠ G.source → discS1 z ≤ settled.length) ∧
          (∀ z, DStart z ≠ ⊤ → D1 z ≠ ⊤ ∧ discS1 z = discStepStart z) ∧
          (∀ z, DStart z = ⊤ → D1 z ≠ ⊤ → discS1 z = settled.length) ∧
          t1 + wsPotential H1 c1 + HStart.nextHandle * (cWsReb + 477031) ≤
            wsPotential HStart cStart + H1.nextHandle * (cWsReb + 477031) +
              (86 * Nat.inverseAckermann G.n + 1002) := by
      cases hDv : DStart v with
      | top =>
        have hv_not_in : v ∉ insert u S := by
          intro hvmem
          have hle := hS_le_u v hvmem
          rw [hDv] at hle
          exact absurd (top_unique hle) (ENat.natCast_ne_top du)
        have hv_ne_src : v ≠ G.source := by
          intro hvs
          subst hvs
          have hsome : (handleStart G.source).isSome := by simp [h_src]
          exact (h_isSome G.source).mp hsome hDv
        have hv_none : handleStart v = none := by
          cases hh : handleStart v with
          | none => rfl
          | some j =>
            have : DStart v ≠ ⊤ := (h_isSome v).mp (by simp [hh])
            exact absurd hDv this
        obtain ⟨hNew, c1, tOp, heOp⟩ := wsImpl.total (.push (du + ce)) hrep trivial
        obtain ⟨H1, ⟨rfl, hhNew⟩, hr1, hpot1, _⟩ :=
          workingSet_zeroPotential_unified.step (o := .push (du + ce)) hrep trivial heOp
        have hnh : (HStart.push (du + ce)).nextHandle = HStart.nextHandle + 1 := rfl
        let handle1 : Fin G.n → Option ℕ := Function.update handleStart v (some HStart.nextHandle)
        let discP1 : Fin G.n → Option (Fin G.n) := Function.update discParentStart v (some u)
        let discS1 : Fin G.n → ℕ := Function.update discStepStart v settled.length
        have hD1_v : D1 v = ((du + ce : ℕ) : ℕ∞) := by simp [D1, hDv, Nat.cast_add]
        have hD1_ne : ∀ z, z ≠ v → D1 z = DStart z := fun z hzv => Function.update_of_ne hzv _ _
        refine ⟨c1, HStart.push (du + ce), tOp + 1, handle1, discP1, discS1,
          Or.inr (Or.inl ⟨du + ce, hNew, tOp, heOp, rfl⟩), hr1,
          by simp [hpushCount], ?_,
          by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro j hj
          simp only [AbstractHeap.push_live, Finset.mem_insert] at hj
          rcases hj with rfl | hj'
          · simp [hpushCount]
          · have hne : j ≠ HStart.nextHandle := Nat.ne_of_lt (HStart.live_lt j hj')
            simp only [AbstractHeap.push_birth, Function.update_of_ne hne]
            exact hbirth j hj'
        · rw [hD1_ne u (fun h => hv_not_in (h ▸ Finset.mem_insert_self u S))]; exact hDu
        · intro a ha
          have hav : a ≠ v := fun h => hv_not_in (h ▸ ha)
          rw [hD1_ne a hav]; exact hS_le_u a ha
        · intro a ha z hz
          have hav : a ≠ v := fun h => hv_not_in (h ▸ ha)
          rw [hD1_ne a hav]
          by_cases hzv : z = v
          · subst hzv; rw [hD1_v]
            exact le_trans (hS_le_u a ha) (by exact_mod_cast Nat.le_add_right du ce)
          · rw [hD1_ne z hzv]; exact hS_le_unS a ha z hz
        · intro z
          by_cases hzv : z = v
          · subst hzv; simp [handle1, hD1_v]
          · simp only [handle1, Function.update_of_ne hzv, hD1_ne z hzv]; exact h_isSome z
        · intro z j hzj
          by_cases hzv : z = v
          · subst hzv
            simp only [handle1, Function.update_self, Option.some.injEq] at hzj
            subst hzj; simp
          · simp only [handle1, Function.update_of_ne hzv] at hzj
            exact Nat.lt_succ_of_lt (h_lt z j hzj)
        · intro z₁ z₂ j h1 h2
          by_cases hz1 : z₁ = v <;> by_cases hz2 : z₂ = v
          · exact hz1.trans hz2.symm
          · subst hz1
            simp only [handle1, Function.update_self, Option.some.injEq] at h1
            simp only [handle1, Function.update_of_ne hz2] at h2
            have := h_lt z₂ j h2; omega
          · subst hz2
            simp only [handle1, Function.update_of_ne hz1] at h1
            simp only [handle1, Function.update_self, Option.some.injEq] at h2
            have := h_lt z₁ j h1; omega
          · simp only [handle1, Function.update_of_ne hz1] at h1
            simp only [handle1, Function.update_of_ne hz2] at h2
            exact h_inj z₁ z₂ j h1 h2
        · intro j hj
          rw [hnh] at hj
          by_cases hjeq : j = HStart.nextHandle
          · subst hjeq; exact ⟨v, by simp [handle1]⟩
          · obtain ⟨z, hz⟩ := h_surj j (by omega)
            have hzv : z ≠ v := fun h => by rw [h, hv_none] at hz; cases hz
            exact ⟨z, by simp [handle1, hzv, hz]⟩
        · intro z j hzj
          by_cases hzv : z = v
          · subst hzv
            simp only [handle1, Function.update_self, Option.some.injEq] at hzj
            subst hzj
            simp [hv_not_in]
          · simp only [handle1, Function.update_of_ne hzv] at hzj
            have hltj := h_lt z j hzj
            change j ∈ insert HStart.nextHandle HStart.live ↔ z ∉ insert u S
            rw [Finset.mem_insert, eq_false (ne_of_lt hltj), false_or]
            exact h_live z j hzj
        · intro z j hzj hz_not
          by_cases hzv : z = v
          · subst hzv
            simp only [handle1, Function.update_self, Option.some.injEq] at hzj
            subst hzj
            exact ⟨du + ce, hD1_v, by simp⟩
          · simp only [handle1, Function.update_of_ne hzv] at hzj
            have hltj := h_lt z j hzj
            obtain ⟨d, hd, hkey⟩ := h_key z j hzj hz_not
            exact ⟨d, by rw [hD1_ne z hzv]; exact hd,
              by simp [ne_of_lt hltj, hkey]⟩
        · simp [handle1, Ne.symm hv_ne_src, h_src]
        · intro z hz_ne hz_src
          by_cases hzv : z = v
          · subst hzv
            refine ⟨u, by simp [discP1], hv_adj, by simp [discS1], by simp [discS1]⟩
          · rw [hD1_ne z hzv] at hz_ne
            simp only [discP1, discS1, Function.update_of_ne hzv]
            exact h_disc z hz_ne hz_src
        · intro z j hzj hz_src
          by_cases hzv : z = v
          · subst hzv
            simp only [handle1, Function.update_self, Option.some.injEq] at hzj
            subst hzj
            exact ⟨by simp only [discS1, Function.update_self]; exact ht0,
              by simpa only [discS1, Function.update_self] using hpush_le_nh⟩
          · simp only [handle1, discS1, Function.update_of_ne hzv] at hzj ⊢
            exact h_ge_pb z j hzj hz_src
        · intro z hz_ne hz_src
          by_cases hzv : z = v
          · subst hzv; simp [discS1]
          · rw [hD1_ne z hzv] at hz_ne
            simp only [discS1, Function.update_of_ne hzv]
            exact h_lt_step z hz_ne hz_src
        · intro z hz_ne
          have hzv : z ≠ v := fun h => hz_ne (h ▸ hDv)
          exact ⟨by rw [hD1_ne z hzv]; exact hz_ne, by simp [discS1, hzv]⟩
        · intro z hz_top hz_ne
          have hzv : z = v := by
            by_contra hne
            rw [hD1_ne z hne] at hz_ne
            exact hz_ne hz_top
          subst hzv; simp [discS1]
        · have hchg : wsChargeUnified HStart (.push (du + ce)) hNew = cWsReb + 477031 :=
            wsChargeUnified_push HStart (du + ce) hNew
          rw [hchg] at hpot1
          simp only [id_eq] at hpot1
          rw [hnh]
          have hmul : (HStart.nextHandle + 1) * (cWsReb + 477031) =
              HStart.nextHandle * (cWsReb + 477031) + (cWsReb + 477031) := by ring
          linarith
      | coe dv =>
        by_cases himp : du + ce < dv
        · have hv_not_in : v ∉ insert u S := by
            intro hvmem
            have hle := hS_le_u v hvmem
            rw [hDv] at hle
            have hdv_le : dv ≤ du := by exact_mod_cast hle
            omega
          have hv_some : (handleStart v).isSome :=
            (h_isSome v).mpr (by rw [hDv]; exact ENat.natCast_ne_top dv)
          cases hhOld : handleStart v with
          | none => simp [hhOld] at hv_some
          | some hOld =>
            obtain ⟨d0, hd0, hkey0⟩ := h_key v hOld hhOld hv_not_in
            rw [hDv] at hd0
            have hd0_eq : dv = d0 := by exact_mod_cast hd0
            subst hd0_eq
            have hdk_valid : (heapSpec ℕ).valid HStart (.decreaseKey hOld (du + ce)) :=
              ⟨dv, hkey0, le_of_lt himp⟩
            obtain ⟨⟨⟩, c1, tOp, heOp⟩ :=
              wsImpl.total (.decreaseKey hOld (du + ce)) hrep hdk_valid
            obtain ⟨H1, ⟨hhOld_live, rfl⟩, hr1, hpot1, _⟩ :=
              workingSet_zeroPotential_unified.step (o := .decreaseKey hOld (du + ce))
                hrep hdk_valid heOp
            have hD1_v : D1 v = ((du + ce : ℕ) : ℕ∞) := by
              have hmin : min (dv : ℕ∞) ((du : ℕ∞) + ce) = ((du + ce : ℕ) : ℕ∞) := by
                rw [← Nat.cast_add, min_eq_right (by exact_mod_cast le_of_lt himp)]
              simp [D1, hDv, hmin]
            have hD1_ne : ∀ z, z ≠ v → D1 z = DStart z :=
              fun z hzv => Function.update_of_ne hzv _ _
            have hHsize_le_n : HStart.size ≤ G.n := by
              have h1 : HStart.size ≤ HStart.nextHandle := by
                have hsub : HStart.live ⊆ Finset.range HStart.nextHandle := fun j hj =>
                  Finset.mem_range.mpr (HStart.live_lt j hj)
                simpa [AbstractHeap.size_eq_card, Finset.card_range] using Finset.card_le_card hsub
              exact le_trans h1 (nextHandle_le_n h_surj)
            have hα_le : Nat.inverseAckermann (min (HStart.age hOld) HStart.size) ≤
                Nat.inverseAckermann G.n :=
              Nat.inverseAckermann_mono (le_trans (Nat.min_le_right _ _) hHsize_le_n)
            refine ⟨c1, HStart.decreaseKey hOld hhOld_live (du + ce), tOp + 1,
              handleStart, discParentStart, discStepStart,
              Or.inr (Or.inr ⟨hOld, du + ce, tOp, heOp, rfl⟩), hr1,
              hpushCount, hbirth,
              le_rfl, ?_, ?_, ?_, ?_, ?_, h_inj, h_surj, ?_, ?_, h_src, ?_, h_ge_pb, ?_, ?_, ?_, ?_⟩
            · rw [hD1_ne u (fun h => hv_not_in (h ▸ Finset.mem_insert_self u S))]; exact hDu
            · intro a ha
              have hav : a ≠ v := fun h => hv_not_in (h ▸ ha)
              rw [hD1_ne a hav]; exact hS_le_u a ha
            · intro a ha z hz
              have hav : a ≠ v := fun h => hv_not_in (h ▸ ha)
              rw [hD1_ne a hav]
              by_cases hzv : z = v
              · subst hzv; rw [hD1_v]
                exact le_trans (hS_le_u a ha) (by exact_mod_cast Nat.le_add_right du ce)
              · rw [hD1_ne z hzv]; exact hS_le_unS a ha z hz
            · intro z
              by_cases hzv : z = v
              · subst hzv; simp [hD1_v, hhOld]
              · rw [hD1_ne z hzv]; exact h_isSome z
            · intro z j hzj; exact h_lt z j hzj
            · intro z j hzj; exact h_live z j hzj
            · intro z j hzj hz_not
              by_cases hzv : z = v
              · subst hzv
                have hj_eq : j = hOld := Option.some.inj (hzj.symm.trans hhOld)
                subst hj_eq
                exact ⟨du + ce, hD1_v, by simp⟩
              · have hj_ne : j ≠ hOld := fun h => hzv (h_inj z v j hzj (h ▸ hhOld))
                obtain ⟨d, hd, hkey⟩ := h_key z j hzj hz_not
                exact ⟨d, by rw [hD1_ne z hzv]; exact hd,
                  by simp [hj_ne, hkey]⟩
            · intro z hz_ne hz_src
              have hz_start : DStart z ≠ ⊤ := by
                by_cases hzv : z = v
                · subst hzv; rw [hDv]; exact ENat.natCast_ne_top dv
                · rw [hD1_ne z hzv] at hz_ne; exact hz_ne
              exact h_disc z hz_start hz_src
            · intro z hz_ne hz_src
              have hz_start : DStart z ≠ ⊤ := by
                by_cases hzv : z = v
                · subst hzv; rw [hDv]; exact ENat.natCast_ne_top dv
                · rw [hD1_ne z hzv] at hz_ne; exact hz_ne
              exact h_lt_step z hz_start hz_src
            · intro z hz_ne
              refine ⟨?_, rfl⟩
              by_cases hzv : z = v
              · subst hzv; rw [hD1_v]; exact ENat.natCast_ne_top _
              · rw [hD1_ne z hzv]; exact hz_ne
            · intro z hz_top hz_ne
              have hzv : z ≠ v := fun h => by
                rw [h, hDv] at hz_top; exact ENat.natCast_ne_top dv hz_top
              rw [hD1_ne z hzv] at hz_ne
              exact absurd hz_top hz_ne
            · simp only [id_eq, wsChargeUnified_decreaseKey,
                AbstractHeap.decreaseKey_nextHandle] at hpot1 ⊢
              linarith
        · have hD1_eq_start : D1 = DStart := by
            ext z
            by_cases hzv : z = v
            · subst hzv
              have hmin : min (dv : ℕ∞) ((du : ℕ∞) + ce) = (dv : ℕ∞) := by
                rw [← Nat.cast_add, min_eq_left (by exact_mod_cast (by omega : dv ≤ du + ce))]
              simp [D1, hDv, hmin]
            · simp [D1, hzv]
          refine ⟨cStart, HStart, 1, handleStart, discParentStart, discStepStart,
            Or.inl ⟨rfl, rfl⟩, hrep, hpushCount, hbirth, le_rfl,
            by rw [hD1_eq_start]; exact hDu,
            by rw [hD1_eq_start]; exact hS_le_u,
            by rw [hD1_eq_start]; exact hS_le_unS,
            by rw [hD1_eq_start]; exact h_isSome,
            h_lt, h_inj, h_surj, h_live,
            by rw [hD1_eq_start]; exact h_key,
            h_src,
            by rw [hD1_eq_start]; exact h_disc,
            h_ge_pb,
            by rw [hD1_eq_start]; exact h_lt_step,
            fun z h => ⟨by rw [hD1_eq_start]; exact h, rfl⟩,
            fun z h1 h2 => absurd h1 (by rw [hD1_eq_start] at h2; exact h2),
            by linarith⟩
    obtain ⟨c1, H1, t1, handle1, discP1, discS1, hstep_case, hrep1, hpc1, hb1, hnh1, hDu1,
      hS_le_u1, hS_le_unS1, h_isSome1, h_lt1, h_inj1, h_surj1, h_live1, h_key1, h_src1, h_disc1,
      h_ge_pb1, h_lt_step1, h_pres1, h_new1, hpot1⟩ := hstep1
    obtain ⟨cEnd, HEnd, tRest, DEnd, handleEnd, discPEnd, discSEnd, stepsRest, hlenR, hheadR,
      hlastR, hstepsR, hrepE, hpcE, hbE, hDEnd, hnhE, hS_le_unSE, h_isSomeE, h_ltE, h_injE,
      h_surjE, h_liveE, h_keyE, h_srcE, h_discE, h_ge_pbE, h_presE, h_newE, hpotE⟩ :=
      ih hrest c1 H1 D1 handle1 discP1 discS1 hrep1 hpc1 hb1 hDu1 hS_le_u1 hS_le_unS1
        (le_trans hpush_le_nh hnh1) h_isSome1 h_lt1 h_inj1 h_surj1 h_live1 h_key1 h_src1
        h_disc1 h_ge_pb1 h_lt_step1
    let stepsAll : List (PMHeapState ℕ × ℕ) :=
      (cStart, 0) :: stepsRest.map (fun p => (p.1, t1 + p.2))
    refine ⟨cEnd, HEnd, t1 + tRest, DEnd, handleEnd, discPEnd, discSEnd, stepsAll,
      by simp [stepsAll, hlenR], by simp [stepsAll], ?_, ?_, hrepE, hpcE, hbE, ?_,
      le_trans hnh1 hnhE, hS_le_unSE, h_isSomeE, h_ltE, h_injE, h_surjE, h_liveE, h_keyE,
      h_srcE, h_discE, h_ge_pbE, ?_, ?_, ?_⟩
    · simp only [stepsAll]
      have hneR : stepsRest ≠ [] := by intro h; simp [h] at hlenR
      rw [List.getLast?_cons_of_ne_nil (by simp [hneR]), List.getLast?_map, hlastR]
      rfl
    · intro idx hidx
      rcases idx with _ | idx'
      · have h0 : stepsAll[0]'(by simp [stepsAll, hlenR]) = (cStart, 0) := rfl
        have h1 : stepsAll[1]'(by simp [stepsAll, hlenR]) = (c1, t1) := by
          cases stepsRest with
          | nil => simp at hlenR
          | cons p ps =>
            simp only [List.head?_cons, Option.some.injEq] at hheadR
            subst hheadR
            simp [stepsAll]
        dsimp only
        rw [h0, h1]
        rcases hstep_case with ⟨rfl, rfl⟩ | ⟨vKey, hNew, tOp, heOp, rfl⟩ |
            ⟨hOld, vKey, tOp, heOp, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨vKey, hNew, tOp, heOp, by omega⟩)
        · exact Or.inr (Or.inr ⟨hOld, vKey, tOp, heOp, by omega⟩)
      · have hidx' : idx' < rest.length := by simp at hidx; omega
        have hstep := hstepsR idx' hidx'
        dsimp only at hstep ⊢
        simp only [stepsAll, List.getElem_cons_succ, List.getElem_map]
        rcases hstep with ⟨h1, h2⟩ | ⟨vKey, hNew, tOp, heOp, h2⟩ | ⟨hOld, vKey, tOp, heOp, h2⟩
        · exact Or.inl ⟨h1, by omega⟩
        · exact Or.inr (Or.inl ⟨vKey, hNew, tOp, heOp, by omega⟩)
        · exact Or.inr (Or.inr ⟨hOld, vKey, tOp, heOp, by omega⟩)
    · intro z
      rw [hDEnd z]
      unfold ListInstance.relaxEdges
      rw [List.foldl_cons, hD1_eq z]
    · intro z hz
      have ⟨hz1, hds1⟩ := h_pres1 z hz
      have ⟨hzE, hdsE⟩ := h_presE z hz1
      exact ⟨hzE, hdsE.trans hds1⟩
    · intro z hz_top hz_ne
      by_cases hz1 : D1 z = ⊤
      · exact h_newE z hz1 hz_ne
      · have hds1 := h_new1 z hz_top hz1
        have ⟨_, hdsE⟩ := h_presE z hz1
        exact hdsE.trans hds1
    · simp only [List.length_cons]
      have hmul_len : (rest.length + 1) * (86 * Nat.inverseAckermann G.n + 1002) =
          rest.length * (86 * Nat.inverseAckermann G.n + 1002) +
            (86 * Nat.inverseAckermann G.n + 1002) := by ring
      linarith


end Papers.arxiv_2604_24134
