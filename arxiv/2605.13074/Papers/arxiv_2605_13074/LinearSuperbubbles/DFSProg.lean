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

public import Papers.arxiv_2605_13074.MemUtils
public import CslibFrontier.Algorithms.Lean.DFS.Basic
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Shared Linear-Time Explicit-Stack Iterative CSR DFS (`Memory.Prog`)

Reusable `Memory.Prog` explicit-stack iterative depth-first search over CSR adjacency lists
(`Cslib.Algorithms.WordRAM.DFS.CSRAt`), certified over `Basis.exact` via `realize`, matching
`Cslib.Algorithms.Lean.DFS.visit` verbatim in exact amortized `O(|new| + outDegreeSum new)`
memory operations.

Used by Engine 1 (`DAGProg`), Engine 2 (`SCCProg`: Kosaraju Pass 1, Pass 2, and Sung DAG DFS),
and Engine 3 (`IsolatedSCC`).

## Main definitions

* `Papers.«arxiv-2605.13074».VisAt`, `Papers.«arxiv-2605.13074».FinAt`,
  `Papers.«arxiv-2605.13074».DFSLayout`: memory layout predicates for CSR DFS.
* `Papers.«arxiv-2605.13074».foldEmpty`: pure DFS fold over a successor list from a visited set.
* `Papers.«arxiv-2605.13074».dfsVisitProg`: single-root explicit-stack iterative DFS `Memory.Prog`.

## Main results

* `Papers.«arxiv-2605.13074».dfsVisitProg_realizes`: `Basis.exact` realization certificate.
* `Papers.«arxiv-2605.13074».dfsVisitProg_spec`: exact functional equivalence with
  `Cslib.Algorithms.Lean.DFS.visit`, memory framing, `ValidHistory`, and amortized
  `memoryCost ≤ 12 * s.finished.length + 12 * outDegreeSum adj s.finished + 16`.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.Lean.DFS Cslib.Algorithms.WordRAM.DFS
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Generic `boundedWhile` prefix-splitting lemmas -/

/-- Guard holds on the first `k` iterations of `boundedWhile`. -/
def whilePrefixOk {δ σ : Type} (g : δ → σ → Prop) [∀ d a, Decidable (g d a)]
    (body : δ × σ → Memory.Prog σ) (d : δ) : ℕ → σ → Memory.State → Prop
  | 0, _, _ => True
  | k + 1, a, s =>
    g d a ∧ whilePrefixOk g body d k
      ((Memory.spec 0).clientResult s (body (d, a)))
      ((Memory.spec 0).clientState s (body (d, a)))

/-- Body safety on the first `k` iterations of `boundedWhile` (without requiring exit at `k`). -/
def whileSafePrefix {δ σ : Type} (g : δ → σ → Prop) [∀ d a, Decidable (g d a)]
    (body : δ × σ → Memory.Prog σ) (safe : ℕ → δ × σ → Memory.State → Prop)
    (w : ℕ) (d : δ) : ℕ → σ → Memory.State → Prop
  | 0, _, _ => True
  | k + 1, a, s =>
    if g d a then
      safe w (d, a) s ∧ whileSafePrefix g body safe w d k
        ((Memory.spec 0).clientResult s (body (d, a)))
        ((Memory.spec 0).clientState s (body (d, a)))
    else True

private theorem boundedWhile_zero_result {δ σ : Type} (g : δ → σ → Prop)
    [∀ d a, Decidable (g d a)] (body : δ × σ → Memory.Prog σ) (d : δ) (a : σ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (boundedWhile g body d 0 a) = a := by
  unfold boundedWhile
  rw [clientResult_pure]

private theorem boundedWhile_zero_state {δ σ : Type} (g : δ → σ → Prop)
    [∀ d a, Decidable (g d a)] (body : δ × σ → Memory.Prog σ) (d : δ) (a : σ) (s : Memory.State) :
    (Memory.spec 0).clientState s (boundedWhile g body d 0 a) = s := by
  unfold boundedWhile
  rw [clientState_pure]

private theorem boundedWhile_zero_mc {δ σ : Type} (g : δ → σ → Prop)
    [∀ d a, Decidable (g d a)] (body : δ × σ → Memory.Prog σ) (d : δ) (a : σ) (s : Memory.State) :
    memoryCost (boundedWhile g body d 0 a) s = 0 := by
  unfold boundedWhile
  exact memoryCost_pure a s

private theorem boundedWhile_zero_vh {δ σ : Type} (g : δ → σ → Prop)
    [∀ d a, Decidable (g d a)] (body : δ × σ → Memory.Prog σ) (d : δ) (w : ℕ) (a : σ)
    (s : Memory.State) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (boundedWhile g body d 0 a)) := by
  unfold boundedWhile
  exact validHistory_pure w s a

private theorem boundedWhile_succ_result {δ σ : Type} (g : δ → σ → Prop)
    [∀ d a, Decidable (g d a)] {body : δ × σ → Memory.Prog σ} {d : δ} {k : ℕ} {a : σ}
    {s : Memory.State} (hg : g d a) :
    (Memory.spec 0).clientResult s (boundedWhile g body d (k + 1) a) =
      (Memory.spec 0).clientResult ((Memory.spec 0).clientState s (body (d, a)))
        (boundedWhile g body d k ((Memory.spec 0).clientResult s (body (d, a)))) := by
  conv_lhs => unfold boundedWhile
  rw [ite_eq_left hg, clientResult_bind]

private theorem boundedWhile_succ_state {δ σ : Type} (g : δ → σ → Prop)
    [∀ d a, Decidable (g d a)] {body : δ × σ → Memory.Prog σ} {d : δ} {k : ℕ} {a : σ}
    {s : Memory.State} (hg : g d a) :
    (Memory.spec 0).clientState s (boundedWhile g body d (k + 1) a) =
      (Memory.spec 0).clientState ((Memory.spec 0).clientState s (body (d, a)))
        (boundedWhile g body d k ((Memory.spec 0).clientResult s (body (d, a)))) := by
  conv_lhs => unfold boundedWhile
  rw [ite_eq_left hg, clientState_bind]

private theorem boundedWhile_succ_mc {δ σ : Type} (g : δ → σ → Prop)
    [∀ d a, Decidable (g d a)] {body : δ × σ → Memory.Prog σ} {d : δ} {k : ℕ} {a : σ}
    {s : Memory.State} (hg : g d a) :
    memoryCost (boundedWhile g body d (k + 1) a) s =
      memoryCost (body (d, a)) s +
      memoryCost (boundedWhile g body d k ((Memory.spec 0).clientResult s (body (d, a))))
        ((Memory.spec 0).clientState s (body (d, a))) := by
  conv_lhs => unfold boundedWhile
  rw [ite_eq_left hg, memoryCost_bind']

theorem whilePrefixOk_add {δ σ : Type} {g : δ → σ → Prop} [∀ d a, Decidable (g d a)]
    {body : δ × σ → Memory.Prog σ} {d : δ} {k₁ k₂ : ℕ} {a : σ} {s : Memory.State}
    (h1 : whilePrefixOk g body d k₁ a s)
    (h2 : whilePrefixOk g body d k₂
      ((Memory.spec 0).clientResult s (boundedWhile g body d k₁ a))
      ((Memory.spec 0).clientState s (boundedWhile g body d k₁ a))) :
    whilePrefixOk g body d (k₁ + k₂) a s := by
  induction k₁ generalizing a s with
  | zero =>
    rw [Nat.zero_add]
    rwa [boundedWhile_zero_result, boundedWhile_zero_state] at h2
  | succ k₁ ih =>
    rw [Nat.succ_add]
    obtain ⟨hg, h1'⟩ := h1
    rw [boundedWhile_succ_result g hg, boundedWhile_succ_state g hg] at h2
    exact ⟨hg, ih h1' h2⟩

theorem boundedWhile_add_of_prefix {δ σ : Type} {g : δ → σ → Prop} [∀ d a, Decidable (g d a)]
    {body : δ × σ → Memory.Prog σ} {d : δ} {k₁ k₂ : ℕ} {a : σ} {s : Memory.State}
    (h1 : whilePrefixOk g body d k₁ a s) :
    let a₁ := (Memory.spec 0).clientResult s (boundedWhile g body d k₁ a)
    let s₁ := (Memory.spec 0).clientState s (boundedWhile g body d k₁ a)
    (Memory.spec 0).clientResult s (boundedWhile g body d (k₁ + k₂) a) =
      (Memory.spec 0).clientResult s₁ (boundedWhile g body d k₂ a₁) ∧
    (Memory.spec 0).clientState s (boundedWhile g body d (k₁ + k₂) a) =
      (Memory.spec 0).clientState s₁ (boundedWhile g body d k₂ a₁) ∧
    memoryCost (boundedWhile g body d (k₁ + k₂) a) s =
      memoryCost (boundedWhile g body d k₁ a) s +
      memoryCost (boundedWhile g body d k₂ a₁) s₁ := by
  induction k₁ generalizing a s with
  | zero =>
    dsimp only
    rw [Nat.zero_add, boundedWhile_zero_result, boundedWhile_zero_state, boundedWhile_zero_mc,
      Nat.zero_add]
    exact ⟨rfl, rfl, rfl⟩
  | succ k₁ ih =>
    obtain ⟨hg, h1'⟩ := h1
    dsimp only
    rw [Nat.succ_add, boundedWhile_succ_result g hg, boundedWhile_succ_state g hg,
      boundedWhile_succ_mc g hg, boundedWhile_succ_result g hg, boundedWhile_succ_state g hg,
      boundedWhile_succ_mc g hg]
    obtain ⟨hr, hs, hmc⟩ := ih h1'
    exact ⟨hr, hs, by omega⟩

theorem validHistory_boundedWhile_add {δ σ : Type} {g : δ → σ → Prop} [∀ d a, Decidable (g d a)]
    {body : δ × σ → Memory.Prog σ} {d : δ} {w k₁ k₂ : ℕ} {a : σ} {s : Memory.State}
    (h1 : whilePrefixOk g body d k₁ a s)
    (hv1 : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (boundedWhile g body d k₁ a)))
    (hv2 : (Memory.spec w).ValidHistory
      ((Memory.spec 0).clientState s (boundedWhile g body d k₁ a))
      ((Memory.spec w).clientHistory
        ((Memory.spec 0).clientState s (boundedWhile g body d k₁ a))
        (boundedWhile g body d k₂
          ((Memory.spec 0).clientResult s (boundedWhile g body d k₁ a))))) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (boundedWhile g body d (k₁ + k₂) a)) := by
  induction k₁ generalizing a s with
  | zero =>
    rw [Nat.zero_add]
    rwa [boundedWhile_zero_result, boundedWhile_zero_state] at hv2
  | succ k₁ ih =>
    obtain ⟨hg, h1'⟩ := h1
    rw [Nat.succ_add]
    rw [boundedWhile_succ_result g hg, boundedWhile_succ_state g hg] at hv2
    have hv1' : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
        (body (d, a) >>= fun a' => boundedWhile g body d k₁ a')) := by
      simpa only [boundedWhile, hg, ↓reduceIte] using hv1
    have hsplit := (validHistory_bind' w (body (d, a))
      (fun a' => boundedWhile g body d k₁ a') s).mp hv1'
    have hres := validHistory_bind_step hsplit.1 (ih h1' hsplit.2 hv2)
    simpa only [boundedWhile, hg, ↓reduceIte] using hres

theorem whileSafePrefix_add {δ σ : Type} {g : δ → σ → Prop} [∀ d a, Decidable (g d a)]
    {body : δ × σ → Memory.Prog σ} {safe : ℕ → δ × σ → Memory.State → Prop}
    {w : ℕ} {d : δ} {k₁ k₂ : ℕ} {a : σ} {s : Memory.State}
    (h1 : whilePrefixOk g body d k₁ a s)
    (hs1 : whileSafePrefix g body safe w d k₁ a s)
    (hs2 : whileSafePrefix g body safe w d k₂
      ((Memory.spec 0).clientResult s (boundedWhile g body d k₁ a))
      ((Memory.spec 0).clientState s (boundedWhile g body d k₁ a))) :
    whileSafePrefix g body safe w d (k₁ + k₂) a s := by
  induction k₁ generalizing a s with
  | zero =>
    rw [Nat.zero_add]
    rwa [boundedWhile_zero_result, boundedWhile_zero_state] at hs2
  | succ k₁ ih =>
    obtain ⟨hg, h1'⟩ := h1
    rw [Nat.succ_add]
    rw [boundedWhile_succ_result g hg, boundedWhile_succ_state g hg] at hs2
    unfold whileSafePrefix at hs1 ⊢
    rw [ite_eq_left hg] at hs1 ⊢
    exact ⟨hs1.1, ih h1' hs1.2 hs2⟩

theorem whileSafe_add_of_stop {δ σ : Type} {g : δ → σ → Prop} [∀ d a, Decidable (g d a)]
    {body : δ × σ → Memory.Prog σ} {safe : ℕ → δ × σ → Memory.State → Prop}
    {w : ℕ} {d : δ} {k₁ k₂ : ℕ} {a : σ} {s : Memory.State}
    (h1 : whilePrefixOk g body d k₁ a s)
    (hs1 : whileSafePrefix g body safe w d k₁ a s)
    (hstop : ¬g d ((Memory.spec 0).clientResult s (boundedWhile g body d k₁ a))) :
    whileSafe g body safe w d (k₁ + k₂) a s := by
  induction k₁ generalizing a s with
  | zero =>
    rw [Nat.zero_add]
    rw [boundedWhile_zero_result] at hstop
    cases k₂ <;> simp [whileSafe, hstop]
  | succ k₁ ih =>
    obtain ⟨hg, h1'⟩ := h1
    rw [Nat.succ_add]
    rw [boundedWhile_succ_result g hg] at hstop
    unfold whileSafePrefix at hs1
    rw [ite_eq_left hg] at hs1
    unfold whileSafe
    rw [ite_eq_left hg]
    exact ⟨hs1.1, ih h1' hs1.2 hstop⟩

theorem whileSafe_mono {δ σ : Type} {g : δ → σ → Prop} [∀ d a, Decidable (g d a)]
    {body : δ × σ → Memory.Prog σ} {s₁ s₂ : ℕ → δ × σ → Memory.State → Prop}
    {w : ℕ} {d : δ} (himp : ∀ a s, s₁ w (d, a) s → s₂ w (d, a) s) :
    ∀ {k : ℕ} {a : σ} {s : Memory.State},
      whileSafe g body s₁ w d k a s → whileSafe g body s₂ w d k a s
  | 0, _, _, h => h
  | k + 1, a, s, h => by
    unfold whileSafe at h ⊢
    split_ifs at h ⊢ with hg
    exact ⟨himp a s h.1, whileSafe_mono himp h.2⟩

/-! ### Pure `foldEmpty` DFS helpers -/

/-- Pure DFS fold over a successor list `es` starting from `vis` with an empty finishing list. -/
@[expose] def foldEmpty {V : Type*} [DecidableEq V] (adj : V → List V) (k : ℕ)
    (es : List V) (vis : Finset V) : Cslib.Algorithms.Lean.DFS.State V :=
  es.foldl (fun t v => visit adj k v t) ⟨vis, []⟩

theorem foldl_visit_append {V : Type*} [DecidableEq V] (adj : V → List V) (k : ℕ) :
    ∀ (es : List V) (vis : Finset V) (fin : List V),
      es.foldl (fun t v => visit adj k v t) ⟨vis, fin⟩ =
        ⟨(foldEmpty adj k es vis).visited, (foldEmpty adj k es vis).finished ++ fin⟩
  | [], _, _ => rfl
  | v :: es, vis, fin => by
    dsimp only [foldEmpty, List.foldl_cons]
    rw [visit_eq_of_nil k v vis fin, foldl_visit_append adj k es _ _,
      foldl_visit_append adj k es _ _, List.append_assoc]

theorem foldEmpty_cons {V : Type*} [DecidableEq V] (adj : V → List V) (k : ℕ)
    (v : V) (es : List V) (vis : Finset V) :
    foldEmpty adj k (v :: es) vis =
      let s₁ := visit adj k v ⟨vis, []⟩
      let s₂ := foldEmpty adj k es s₁.visited
      ⟨s₂.visited, s₂.finished ++ s₁.finished⟩ := by
  dsimp only [foldEmpty, List.foldl_cons]
  exact foldl_visit_append adj k es (visit adj k v ⟨vis, []⟩).visited
    (visit adj k v ⟨vis, []⟩).finished

theorem visit_eq_foldEmpty {V : Type*} [DecidableEq V] {adj : V → List V} {k : ℕ}
    {u : V} {vis : Finset V} (hu : u ∉ vis) :
    visit adj (k + 1) u ⟨vis, []⟩ =
      let s := foldEmpty adj k (adj u) (insert u vis)
      ⟨s.visited, u :: s.finished⟩ := by
  simp [visit, hu, foldEmpty]

private theorem visit_of_mem_pos {V : Type*} [DecidableEq V] {adj : V → List V} {k : ℕ}
    (hk : 0 < k) {u : V} {st : Cslib.Algorithms.Lean.DFS.State V} (hu : u ∈ st.visited) :
    visit adj k u st = st := by
  cases k with
  | zero => omega
  | succ k' => exact visit_of_mem hu

private theorem visit_eq_foldEmpty_pos {V : Type*} [DecidableEq V] {adj : V → List V} {k : ℕ}
    (hk : 0 < k) {u : V} {vis : Finset V} (hu : u ∉ vis) :
    visit adj k u ⟨vis, []⟩ =
      let s := foldEmpty adj (k - 1) (adj u) (insert u vis)
      ⟨s.visited, u :: s.finished⟩ := by
  cases k with
  | zero => omega
  | succ k' => exact visit_eq_foldEmpty hu

theorem visit_nil_struct {V : Type*} [DecidableEq V] (adj : V → List V) :
    ∀ (k : ℕ) (u : V) (vis : Finset V),
      let s := visit adj k u ⟨vis, []⟩
      s.finished.Nodup ∧ (∀ x ∈ s.finished, x ∉ vis) ∧
        (∀ x, x ∈ s.visited ↔ x ∈ vis ∨ x ∈ s.finished)
  | 0, _, vis => ⟨List.nodup_nil, by simp [visit], by simp [visit]⟩
  | k + 1, u, vis => by
    by_cases hu : u ∈ vis
    · simp [visit, hu]
    · have hfold : ∀ (es : List V) (v₀ : Finset V),
          let t := foldEmpty adj k es v₀
          t.finished.Nodup ∧ (∀ x ∈ t.finished, x ∉ v₀) ∧
            (∀ x, x ∈ t.visited ↔ x ∈ v₀ ∨ x ∈ t.finished) := by
        intro es
        induction es with
        | nil => intro v₀; exact ⟨List.nodup_nil, by simp [foldEmpty], by simp [foldEmpty]⟩
        | cons w es ih =>
          intro v₀
          obtain ⟨hnd₁, hdis₁, hvis₁⟩ := visit_nil_struct adj k w v₀
          obtain ⟨hnd₂, hdis₂, hvis₂⟩ := ih (visit adj k w ⟨v₀, []⟩).visited
          rw [foldEmpty_cons]
          dsimp only
          refine ⟨List.nodup_append.2 ⟨hnd₂, hnd₁, fun x hx₂ y hx₁ hxy => ?_⟩,
            fun x hx => ?_, fun x => ?_⟩
          · subst hxy; exact hdis₂ x hx₂ ((hvis₁ x).2 (.inr hx₁))
          · rcases List.mem_append.1 hx with hx₂ | hx₁
            · exact fun hv => hdis₂ x hx₂ ((hvis₁ x).2 (.inl hv))
            · exact hdis₁ x hx₁
          · rw [hvis₂ x, hvis₁ x, List.mem_append]; tauto
      obtain ⟨hnd, hdis, hvis⟩ := hfold (adj u) (insert u vis)
      rw [visit_eq_foldEmpty hu]
      dsimp only
      refine ⟨List.nodup_cons.2 ⟨fun hmem => hdis u hmem (Finset.mem_insert_self u vis), hnd⟩,
        fun x hx => ?_, fun x => ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact hu
        · exact fun hv => hdis x hx (Finset.mem_insert_of_mem hv)
      · rw [hvis x, Finset.mem_insert, List.mem_cons]; tauto

theorem card_visit_nil {V : Type*} [DecidableEq V] (adj : V → List V)
    (k : ℕ) (u : V) (vis : Finset V) :
    (visit adj k u ⟨vis, []⟩).visited.card =
      vis.card + (visit adj k u ⟨vis, []⟩).finished.length := by
  obtain ⟨hnd, hdis, hvis⟩ := visit_nil_struct adj k u vis
  have hdisj : Disjoint vis (visit adj k u ⟨vis, []⟩).finished.toFinset :=
    Finset.disjoint_right.2 fun x hx => hdis x (List.mem_toFinset.1 hx)
  have hunion : (visit adj k u ⟨vis, []⟩).visited =
      vis ∪ (visit adj k u ⟨vis, []⟩).finished.toFinset := by
    ext x; simp [hvis x]
  rw [hunion, Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hnd]

theorem outDegreeSum_le_csrOffset {n : ℕ} (adj : Fin n → List (Fin n))
    {l : List (Fin n)} (hnd : l.Nodup) :
    outDegreeSum adj l ≤ csrOffset adj n := by
  have hsum_fin : outDegreeSum adj l = ∑ v ∈ l.toFinset, (adj v).length := by
    rw [outDegreeSum, List.sum_toFinset _ hnd]
  have hle : ∑ v ∈ l.toFinset, (adj v).length ≤ ∑ v : Fin n, (adj v).length :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hcsr : ∑ v : Fin n, (adj v).length = csrOffset adj n := by
    have ht : (List.finRange n).take n = List.finRange n := List.take_of_length_le (by simp)
    rw [csrOffset, ht]
    rw [← List.sum_toFinset (fun v => (adj v).length) (List.nodup_finRange n)]
    congr 1; ext v; simp
  omega

private theorem csrOffset_succ_fin {n : ℕ} (adj : Fin n → List (Fin n)) (u : Fin n) :
    csrOffset adj (u.val + 1) = csrOffset adj u.val + (adj u).length := by
  have hlt : u.val < (List.finRange n).length := by simp [u.isLt]
  simp only [csrOffset, List.take_succ_eq_append_getElem hlt, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton, List.getElem_finRange]
  rfl

theorem csrAt_of_eqOn {n m : ℕ} {adj : Fin n → List (Fin n)} {offB edgeB : ℕ}
    {mem₁ mem₂ : ℕ → ℕ} (h : CSRAt adj offB edgeB mem₁) (hmc : csrOffset adj n ≤ m)
    (hoff : ∀ a, offB ≤ a → a ≤ offB + n → mem₂ a = mem₁ a)
    (hedge : ∀ a, edgeB ≤ a → a < edgeB + m → mem₂ a = mem₁ a) :
    CSRAt adj offB edgeB mem₂ :=
  ⟨fun u hu => (hoff _ (by omega) (by omega)).trans (h.1 u hu),
   fun u k hk => by
     have hlt : csrOffset adj u.val + k < csrOffset adj n := by
       have h1 := csrOffset_succ_fin adj u
       have h2 := csrOffset_mono adj (by have := u.isLt; omega : u.val + 1 ≤ n)
       omega
     exact (hedge _ (by omega) (by omega)).trans (h.2 u k hk)⟩

/-! ### Memory layout predicates for CSR DFS -/

/-- Visited-bit array at `visBase` encoding `vis : Finset (Fin n)`. -/
@[expose] def VisAt {n : ℕ} (vis : Finset (Fin n)) (visBase : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ w : Fin n, mem (visBase + w.val) = (decide (w ∈ vis)).toNat

theorem visAt_iff {n : ℕ} {vis : Finset (Fin n)} {visBase : ℕ} {mem : ℕ → ℕ} :
    VisAt vis visBase mem ↔ ∀ w : Fin n, mem (visBase + w.val) = (decide (w ∈ vis)).toNat :=
  Iff.rfl

/-- Finishing-order array at `base` holding the vertices of `l : List (Fin n)`. -/
@[expose] def FinAt {n : ℕ} (l : List (Fin n)) (base : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ q (hq : q < l.length), mem (base + q) = (l[q]).val

theorem visAt_insert {n : ℕ} {vis : Finset (Fin n)} {visBase : ℕ} {mem : ℕ → ℕ}
    (h : VisAt vis visBase mem) (v : Fin n) :
    VisAt (insert v vis) visBase (Function.update mem (visBase + v.val) 1) := by
  intro w
  by_cases hw : w = v
  · subst hw; simp
  · have hne : visBase + w.val ≠ visBase + v.val := fun heq => hw (Fin.ext (by omega))
    rw [Function.update_of_ne hne, h w]; simp [hw]

theorem finAt_append {n : ℕ} {l₁ l₂ : List (Fin n)} {base : ℕ} {mem : ℕ → ℕ}
    (h1 : FinAt l₁ base mem) (h2 : FinAt l₂ (base + l₁.length) mem) :
    FinAt (l₁ ++ l₂) base mem := by
  intro q hq
  by_cases hq1 : q < l₁.length
  · rw [List.getElem_append_left hq1]; exact h1 q hq1
  · rw [List.getElem_append_right (by omega)]
    have hq2 : q - l₁.length < l₂.length := by rw [List.length_append] at hq; omega
    have had : base + q = base + l₁.length + (q - l₁.length) := by omega
    rw [had]; exact h2 (q - l₁.length) hq2

/-- Disjointness layout for CSR DFS arrays: `(offBase, edgeBase)` disjoint from `(vis, fin, stk)`
and `vis < fin < stk`. -/
@[expose] def DFSLayout (offBase edgeBase visBase finBase stkBase n m : ℕ) : Prop :=
  (offBase + n + 1 ≤ visBase ∨ stkBase + 3 * n ≤ offBase) ∧
  (edgeBase + m ≤ visBase ∨ stkBase + 3 * n ≤ edgeBase) ∧
  visBase + n ≤ finBase ∧ finBase + n ≤ stkBase

theorem dfsLayout_iff {offBase edgeBase visBase finBase stkBase n m : ℕ} :
    DFSLayout offBase edgeBase visBase finBase stkBase n m ↔
      (offBase + n + 1 ≤ visBase ∨ stkBase + 3 * n ≤ offBase) ∧
      (edgeBase + m ≤ visBase ∨ stkBase + 3 * n ≤ edgeBase) ∧
      visBase + n ≤ finBase ∧ finBase + n ≤ stkBase := Iff.rfl

/-! ### Explicit-stack iterative DFS step and root visitor (all reads before writes) -/

/-- One step of explicit-stack iterative DFS on a CSR graph. Performs all reads before writes so
realization domains depend solely on the entry memory `s.mem`, and begins with `Memory.read` so
`realize` absorbs its while-loop control work via `Realizes.while₀`. -/
def dfsStep : ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (((offBase, edgeBase), (visBase, finBase, stkBase)), (sp, fc)) => do
    let top := sp - 1
    let base := stkBase + top + top + top
    let u ← Memory.read base
    let j ← Memory.read (base + 1)
    let jEnd ← Memory.read (base + 2)
    if j < jEnd then do
      let v ← Memory.read (edgeBase + j)
      let vv ← Memory.read (visBase + v)
      if vv = 0 then do
        let vj ← Memory.read (offBase + v)
        let vjEnd ← Memory.read (offBase + v + 1)
        Memory.write (base + 1) (j + 1)
        Memory.write (visBase + v) 1
        let nb := stkBase + sp + sp + sp
        Memory.write nb v
        Memory.write (nb + 1) vj
        Memory.write (nb + 2) vjEnd
        pure (sp + 1, fc)
      else do
        Memory.write (base + 1) (j + 1)
        pure (sp, fc)
    else do
      Memory.write (finBase + fc) u
      pure (top, fc + 1)

private theorem memoryCost_dfsStep_pos (x : ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) (s : Memory.State) :
    1 ≤ memoryCost (dfsStep x) s := by
  rcases x with ⟨⟨⟨oB, eB⟩, ⟨vB, fB, sB⟩⟩, ⟨sp, fc⟩⟩
  unfold dfsStep
  rw [memoryCost_bind', memoryCost_read]
  omega

/-- Step safety domain for `dfsStep`. -/
private def dfsStepSafe (w : ℕ) (d : ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let (((offB, edgeB), (visB, finB, stkB)), (sp, fc)) := d
  let top := sp - 1
  let base := stkB + top + top + top
  let j := s.mem (base + 1)
  let jEnd := s.mem (base + 2)
  1 ≤ sp ∧ Fits w (base + 2) ∧
  (j < jEnd →
    Fits w (j + 1) ∧ Fits w (edgeB + j) ∧
    let v := s.mem (edgeB + j)
    Fits w (visB + v) ∧
    (s.mem (visB + v) = 0 →
      Fits w 1 ∧ Fits w (offB + v + 1) ∧ Fits w (stkB + sp + sp + sp + 2))) ∧
  (¬(j < jEnd) → Fits w (finB + fc) ∧ Fits w (fc + 1))

private theorem dfsStep_realizes :
    Realizes .exact dfsStep (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) dfsStepSafe (fun _ _ => 0) := by
  unfold dfsStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨oB, eB⟩, ⟨vB, fB, sB⟩⟩, ⟨sp, fc⟩⟩
    dsimp only [dfsStepSafe] at *
    first
    | exact h.1
    | exact h.2.1.of_le (by omega)
    | exact (h.2.2.1 ‹_›).1
    | exact (h.2.2.1 ‹_›).2.1
    | exact (h.2.2.1 ‹_›).2.2.1
    | exact ((h.2.2.1 ‹_›).2.2.2 ‹_›).2.1.of_le (by omega)
    | exact ((h.2.2.1 ‹_›).2.2.2 ‹_›).2.2.of_le (by omega)
    | exact (h.2.2.2 ‹_›).1
    | exact (h.2.2.2 ‹_›).2)

/-- Single-root iterative CSR DFS: if `vis[r] = 0`, reads `off[r], off[r+1]`, marks `r` visited,
pushes its frame, runs `dfsStep` until the stack is empty, and returns the updated finished count.
-/
def dfsVisitProg : ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.Prog ℕ
  | (((offBase, edgeBase), (visBase, finBase, stkBase)), ((n, m), (r, fc))) => do
    let vr ← Memory.read (visBase + r)
    if vr = 0 then do
      let rj ← Memory.read (offBase + r)
      let rjEnd ← Memory.read (offBase + r + 1)
      Memory.write (visBase + r) 1
      Memory.write stkBase r
      Memory.write (stkBase + 1) rj
      Memory.write (stkBase + 2) rjEnd
      let res ← boundedWhile (fun _ p => 0 < p.1) dfsStep
        ((offBase, edgeBase), (visBase, finBase, stkBase)) (n + n + m + 1) (1, fc)
      pure res.2
    else
      pure fc

/-! ### Exact step count & frame specification for `boundedWhile` over `dfsStep` -/

/-- Exact iteration count of `dfsStep` to drain one DFS frame with remaining successors `es` that
finishes `new` vertices inside recursive calls. -/
private def frameSteps {n : ℕ} (adj : Fin n → List (Fin n)) (es new : List (Fin n)) : ℕ :=
  1 + es.length + new.length + outDegreeSum adj new

private theorem dfsWhile_frame_spec {n m w : ℕ} (adj : Fin n → List (Fin n))
    (offB edgeB visB finB stkB : ℕ)
    (hlay : DFSLayout offB edgeB visB finB stkB n m)
    (hmc : csrOffset adj n ≤ m)
    (hfit_o : Fits w (offB + n + 1)) (hfit_e : Fits w (edgeB + m))
    (hfit_s : Fits w (stkB + 3 * n + m + 4))
    (hfit_1 : Fits w 1) :
    ∀ (k : ℕ) (u : Fin n) (es : List (Fin n)) (idx d F₀ : ℕ) (vis : Finset (Fin n))
      (s : Memory.State),
      (hidx : idx + es.length = (adj u).length) →
      (∀ q (hq : q < es.length), es[q] = (adj u)[idx + q]'(by omega)) →
      n - vis.card ≤ k →
      F₀ + d + 1 + (n - vis.card) ≤ n →
      offB + n + 1 ≤ s.frontier → edgeB + m ≤ s.frontier →
      stkB + 3 * n ≤ s.frontier →
      CSRAt adj offB edgeB s.mem →
      VisAt vis visB s.mem →
      s.mem (stkB + d + d + d) = u.val →
      s.mem (stkB + d + d + d + 1) = csrOffset adj u.val + idx →
      s.mem (stkB + d + d + d + 2) = csrOffset adj (u.val + 1) →
      let res_s := foldEmpty adj k es vis
      let steps := frameSteps adj es res_s.finished
      let prog := boundedWhile (fun _ p => 0 < p.1) dfsStep
        ((offB, edgeB), (visB, finB, stkB)) steps (d + 1, F₀)
      let a' := (Memory.spec 0).clientResult s prog
      let t := (Memory.spec 0).clientState s prog
      whilePrefixOk (fun _ p => 0 < p.1) dfsStep
        ((offB, edgeB), (visB, finB, stkB)) steps (d + 1, F₀) s ∧
      whileSafePrefix (fun _ p => 0 < p.1) dfsStep dfsStepSafe
        w ((offB, edgeB), (visB, finB, stkB)) steps (d + 1, F₀) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
      memoryCost prog s ≤ 4 + 6 * es.length + 12 * res_s.finished.length +
        12 * outDegreeSum adj res_s.finished ∧
      a' = (d, F₀ + res_s.finished.length + 1) ∧
      t.frontier = s.frontier ∧
      CSRAt adj offB edgeB t.mem ∧
      VisAt res_s.visited visB t.mem ∧
      FinAt (u :: res_s.finished).reverse (finB + F₀) t.mem ∧
      (∀ a, ¬((visB ≤ a ∧ a < visB + n) ∨
        (finB + F₀ ≤ a ∧ a < finB + F₀ + res_s.finished.length + 1) ∨
        (stkB + 3 * d ≤ a ∧ a < stkB + 3 * n)) → t.mem a = s.mem a) := by
  obtain ⟨hlo, hle, hlv, hlf⟩ := hlay
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih_k =>
    intro u es
    induction es with
    | nil =>
      intro idx d F₀ vis s hidx _ _ hcons hfro hfre hfrs hcsr hvis hs0 hs1 hs2
      dsimp only [foldEmpty, List.foldl_nil, frameSteps, List.length_nil, outDegreeSum,
        List.map_nil, List.sum_nil]
      have h1 : 1 + 0 + 0 + 0 = 1 := rfl
      rw [h1]
      have hidx0 : idx = (adj u).length := by
        simp only [List.length_nil, Nat.add_zero] at hidx; exact hidx
      have hvis_le : vis.card ≤ n := by simpa using Finset.card_le_univ vis
      have hoff_u := csrOffset_succ_fin adj u
      have hj_eq : csrOffset adj u.val + idx = csrOffset adj (u.val + 1) := by omega
      have hnotlt : ¬(s.mem (stkB + d + d + d + 1) < s.mem (stkB + d + d + d + 2)) := by omega
      have hstep_res : (Memory.spec 0).clientResult s
          (dfsStep (((offB, edgeB), (visB, finB, stkB)), (d + 1, F₀))) = (d, F₀ + 1) := by
        unfold dfsStep
        rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read]
        dsimp only
        rw [Nat.add_sub_cancel, ite_eq_right hnotlt, clientResult_bind_write, clientResult_pure]
      have hstep_st : (Memory.spec 0).clientState s
          (dfsStep (((offB, edgeB), (visB, finB, stkB)), (d + 1, F₀))) =
          ⟨Function.update s.mem (finB + F₀) u.val, s.frontier⟩ := by
        unfold dfsStep
        rw [clientState_bind_read, clientState_bind_read, clientState_bind_read]
        dsimp only
        rw [Nat.add_sub_cancel, ite_eq_right hnotlt, clientState_bind_write, clientState_pure, hs0]
      have hstep_vh : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
          (dfsStep (((offB, edgeB), (visB, finB, stkB)), (d + 1, F₀)))) := by
        unfold dfsStep
        refine validHistory_read_bind (by omega)
          (validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_))
        dsimp only
        rw [Nat.add_sub_cancel, ite_eq_right hnotlt]
        exact validHistory_write_bind (by omega)
          (hfit_s.of_le (by rw [hs0]; have := u.isLt; omega))
          (validHistory_pure _ _ _)
      have hstep_mc : memoryCost
          (dfsStep (((offB, edgeB), (visB, finB, stkB)), (d + 1, F₀))) s ≤ 4 := by
        unfold dfsStep
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
        dsimp only
        rw [Nat.add_sub_cancel, ite_eq_right hnotlt, memoryCost_bind', memoryCost_write,
          memoryCost_pure]
      have hstep_safe : dfsStepSafe w (((offB, edgeB), (visB, finB, stkB)), (d + 1, F₀)) s := by
        dsimp only [dfsStepSafe]
        rw [Nat.add_sub_cancel]
        exact ⟨Nat.succ_le_succ (Nat.zero_le _), hfit_s.of_le (by omega),
          fun h => absurd h hnotlt, fun _ => ⟨hfit_s.of_le (by omega), hfit_s.of_le (by omega)⟩⟩
      have hgt0 : (fun (_ : (ℕ × ℕ) × (ℕ × ℕ × ℕ)) (p : ℕ × ℕ) => 0 < p.1)
          ((offB, edgeB), (visB, finB, stkB)) (d + 1, F₀) := Nat.zero_lt_succ d
      have hbw_res : (Memory.spec 0).clientResult s
          (boundedWhile (fun _ p => 0 < p.1) dfsStep
            ((offB, edgeB), (visB, finB, stkB)) 1 (d + 1, F₀)) = (d, F₀ + 1) := by
        rw [boundedWhile_succ_result (fun _ (p : ℕ × ℕ) => 0 < p.1) hgt0,
          boundedWhile_zero_result, hstep_res]
      have hbw_st : (Memory.spec 0).clientState s
          (boundedWhile (fun _ p => 0 < p.1) dfsStep
            ((offB, edgeB), (visB, finB, stkB)) 1 (d + 1, F₀)) =
          ⟨Function.update s.mem (finB + F₀) u.val, s.frontier⟩ := by
        rw [boundedWhile_succ_state (fun _ (p : ℕ × ℕ) => 0 < p.1) hgt0,
          boundedWhile_zero_state, hstep_st]
      simp only [List.map_nil, List.sum_nil, Nat.add_zero]
      refine ⟨⟨Nat.zero_lt_succ d, trivial⟩,
        by unfold whileSafePrefix; rw [ite_eq_left hgt0]; exact ⟨hstep_safe, trivial⟩,
        ?_, ?_, hbw_res, by rw [hbw_st], ?_, ?_, ?_, ?_⟩
      · have hvh1 : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
            (dfsStep (((offB, edgeB), (visB, finB, stkB)), (d + 1, F₀)) >>= fun a' =>
              boundedWhile (fun _ p => 0 < p.1) dfsStep
                ((offB, edgeB), (visB, finB, stkB)) 0 a')) :=
          validHistory_bind_step hstep_vh (boundedWhile_zero_vh _ _ _ w _ _)
        simpa only [boundedWhile, hgt0, ↓reduceIte] using hvh1
      · rw [boundedWhile_succ_mc (fun _ (p : ℕ × ℕ) => 0 < p.1) hgt0, boundedWhile_zero_mc]; omega
      · rw [hbw_st]; dsimp only
        exact csrAt_of_eqOn hcsr hmc
          (fun a ha1 ha2 => Function.update_of_ne (by rcases hlo with h | h <;> omega) _ _)
          (fun a ha1 ha2 => Function.update_of_ne (by rcases hle with h | h <;> omega) _ _)
      · rw [hbw_st]; intro w_v; dsimp only
        rw [Function.update_of_ne (by have := w_v.isLt; omega)]; exact hvis w_v
      · rw [hbw_st]; intro q hq
        have hq0 : q = 0 := by simp at hq; omega
        subst hq0; simp [Function.update_self]
      · rw [hbw_st]; intro a ha; dsimp only
        rw [Function.update_of_ne (by omega)]
    | cons v es' ih_es =>
      intro idx d F₀ vis s hidx hes hk hcons hfro hfre hfrs hcsr hvis hs0 hs1 hs2
      have hvis_le : vis.card ≤ n := by simpa using Finset.card_le_univ vis
      have hidx_lt : idx < (adj u).length := by simp at hidx; omega
      have hv_eq : (adj u)[idx]'hidx_lt = v := (hes 0 (Nat.zero_lt_succ _)).symm
      have hes' : ∀ q (hq : q < es'.length),
          es'[q] = (adj u)[idx + 1 + q]'(by simp at hidx; omega) := fun q hq => by
        simpa [Nat.add_assoc, Nat.add_comm 1 q] using hes (q + 1) (Nat.succ_lt_succ hq)
      have hoff_u := csrOffset_succ_fin adj u
      set j := csrOffset adj u.val + idx
      have hj_lt_end : j < csrOffset adj (u.val + 1) := by omega
      have hj_lt_N : j < csrOffset adj n :=
        lt_of_lt_of_le hj_lt_end (csrOffset_mono adj (by have := u.isLt; omega))
      have hedge_j : s.mem (edgeB + j) = v.val := by
        rw [show edgeB + j = edgeB + csrOffset adj u.val + idx by dsimp only [j]; omega,
          hcsr.2 u idx hidx_lt, hv_eq]
      have hlt_mem : s.mem (stkB + d + d + d + 1) < s.mem (stkB + d + d + d + 2) := by
        rw [hs1, hs2]; exact hj_lt_end
      have hfit_base : Fits w (stkB + d + d + d + 2) := hfit_s.of_le (by omega)
      have hfit_j1 : Fits w (s.mem (stkB + d + d + d + 1) + 1) := hfit_s.of_le (by rw [hs1]; omega)
      have hfit_ej : Fits w (edgeB + s.mem (stkB + d + d + d + 1)) :=
        hfit_e.of_le (by rw [hs1]; omega)
      have hfit_vv : Fits w (visB + s.mem (edgeB + s.mem (stkB + d + d + d + 1))) :=
        hfit_s.of_le (by rw [hs1, hedge_j]; have := v.isLt; omega)
      have hgt0 : (fun (_ : (ℕ × ℕ) × (ℕ × ℕ × ℕ)) (p : ℕ × ℕ) => 0 < p.1)
          ((offB, edgeB), (visB, finB, stkB)) (d + 1, F₀) := Nat.zero_lt_succ d
      by_cases hmem : v ∈ vis
      · -- Case 1: `v ∈ vis` — skip in 1 step, recurse on `es'`.
        have hvis_1 : s.mem (visB + v.val) = 1 := by simpa [hmem] using hvis v
        have hvisit_skip : visit adj k v ⟨vis, []⟩ = ⟨vis, []⟩ := by
          cases k with
          | zero => rfl
          | succ k' => exact visit_of_mem hmem
        have hfold_eq : foldEmpty adj k (v :: es') vis = foldEmpty adj k es' vis := by
          rw [foldEmpty_cons, hvisit_skip]; simp
        have hsteps_eq : frameSteps adj (v :: es') (foldEmpty adj k (v :: es') vis).finished =
            1 + frameSteps adj es' (foldEmpty adj k es' vis).finished := by
          rw [hfold_eq]; simp only [frameSteps, List.length_cons]; omega
        have hne0 : ¬(s.mem (visB + v.val) = 0) := by omega
        have hstep_res : (Memory.spec 0).clientResult s
            (dfsStep (((offB, edgeB), (visB, finB, stkB)), (d + 1, F₀))) = (d + 1, F₀) := by
          unfold dfsStep
          rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read]
          dsimp only
          rw [Nat.add_sub_cancel, ite_eq_left hlt_mem, clientResult_bind_read,
            clientResult_bind_read, hs1, hedge_j, ite_eq_right hne0, clientResult_bind_write,
            clientResult_pure]
        set s₁ : Memory.State := ⟨Function.update s.mem (stkB + d + d + d + 1) (j + 1), s.frontier⟩
        have hstep_st : (Memory.spec 0).clientState s
            (dfsStep (((offB, edgeB), (visB, finB, stkB)), (d + 1, F₀))) = s₁ := by
          unfold dfsStep
          rw [clientState_bind_read, clientState_bind_read, clientState_bind_read]
          dsimp only
          rw [Nat.add_sub_cancel, ite_eq_left hlt_mem, clientState_bind_read,
            clientState_bind_read, hs1, hedge_j, ite_eq_right hne0, clientState_bind_write,
            clientState_pure]
        have hstep_vh : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
            (dfsStep (((offB, edgeB), (visB, finB, stkB)), (d + 1, F₀)))) := by
          unfold dfsStep
          refine validHistory_read_bind (by omega)
            (validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_))
          dsimp only
          rw [Nat.add_sub_cancel, ite_eq_left hlt_mem]
          refine validHistory_read_bind (by rw [hs1]; omega) (validHistory_read_bind ?_ ?_)
          · rw [hs1, hedge_j]; have := v.isLt; omega
          · rw [hs1, hedge_j, ite_eq_right hne0]
            exact validHistory_write_bind (by omega) (hfit_s.of_le (by omega))
              (validHistory_pure _ _ _)
        have hstep_mc : memoryCost
            (dfsStep (((offB, edgeB), (visB, finB, stkB)), (d + 1, F₀))) s ≤ 6 := by
          unfold dfsStep
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
          dsimp only
          rw [Nat.add_sub_cancel, ite_eq_left hlt_mem, memoryCost_bind', memoryCost_read,
            clientResult_read, clientState_read, memoryCost_bind', memoryCost_read,
            clientResult_read, clientState_read, hs1, hedge_j, ite_eq_right hne0,
            memoryCost_bind', memoryCost_write, memoryCost_pure]
        have hs₁_csr : CSRAt adj offB edgeB s₁.mem := csrAt_of_eqOn hcsr hmc
          (fun a ha1 ha2 => Function.update_of_ne (by rcases hlo with h | h <;> omega) _ _)
          (fun a ha1 ha2 => Function.update_of_ne (by rcases hle with h | h <;> omega) _ _)
        have hs₁_vis : VisAt vis visB s₁.mem := fun w_v => by
          dsimp only [s₁]; rw [Function.update_of_ne (by have := w_v.isLt; omega)]; exact hvis w_v
        have hrec := ih_es (idx + 1) d F₀ vis s₁ (by simp at hidx; omega) hes' hk hcons hfro hfre
          hfrs hs₁_csr hs₁_vis
          (by dsimp only [s₁]; rw [Function.update_of_ne (by omega)]; exact hs0)
          (by dsimp only [s₁]; rw [Function.update_self]; dsimp only [j]; omega)
          (by dsimp only [s₁]; rw [Function.update_of_ne (by omega)]; exact hs2)
        have hstep_safe : dfsStepSafe w (((offB, edgeB), (visB, finB, stkB)), (d + 1, F₀)) s := by
          dsimp only [dfsStepSafe]; rw [Nat.add_sub_cancel]
          refine ⟨Nat.succ_le_succ (Nat.zero_le _), hfit_base, fun _ =>
            ⟨hfit_j1, hfit_ej, hfit_vv, fun hz => by rw [hs1, hedge_j] at hz; exact absurd hz hne0⟩,
            fun h => absurd hlt_mem h⟩
        have hpref1 : whilePrefixOk (fun _ p => 0 < p.1) dfsStep
            ((offB, edgeB), (visB, finB, stkB)) 1 (d + 1, F₀) s := ⟨Nat.zero_lt_succ d, trivial⟩
        have hbw1_res : (Memory.spec 0).clientResult s
            (boundedWhile (fun _ p => 0 < p.1) dfsStep
              ((offB, edgeB), (visB, finB, stkB)) 1 (d + 1, F₀)) = (d + 1, F₀) := by
          rw [boundedWhile_succ_result (fun _ (p : ℕ × ℕ) => 0 < p.1) hgt0,
            boundedWhile_zero_result, hstep_res]
        have hbw1_st : (Memory.spec 0).clientState s
            (boundedWhile (fun _ p => 0 < p.1) dfsStep
              ((offB, edgeB), (visB, finB, stkB)) 1 (d + 1, F₀)) = s₁ := by
          rw [boundedWhile_succ_state (fun _ (p : ℕ × ℕ) => 0 < p.1) hgt0,
          boundedWhile_zero_state, hstep_st]
        have hbw1_mc : memoryCost (boundedWhile (fun _ p => 0 < p.1) dfsStep
            ((offB, edgeB), (visB, finB, stkB)) 1 (d + 1, F₀)) s ≤ 6 := by
          rw [boundedWhile_succ_mc (fun _ (p : ℕ × ℕ) => 0 < p.1) hgt0, boundedWhile_zero_mc]; omega
        have hbw1_vh : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
            (boundedWhile (fun _ p => 0 < p.1) dfsStep
              ((offB, edgeB), (visB, finB, stkB)) 1 (d + 1, F₀))) := by
          have hvh1 : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
              (dfsStep (((offB, edgeB), (visB, finB, stkB)), (d + 1, F₀)) >>= fun a' =>
                boundedWhile (fun _ p => 0 < p.1) dfsStep
                  ((offB, edgeB), (visB, finB, stkB)) 0 a')) :=
            validHistory_bind_step hstep_vh (boundedWhile_zero_vh _ _ _ w _ _)
          simpa only [boundedWhile, hgt0, ↓reduceIte] using hvh1
        have hbw1_safe : whileSafePrefix (fun _ p => 0 < p.1) dfsStep dfsStepSafe w
            ((offB, edgeB), (visB, finB, stkB)) 1 (d + 1, F₀) s := by
          unfold whileSafePrefix; rw [ite_eq_left hgt0]; exact ⟨hstep_safe, trivial⟩
        dsimp only
        rw [hsteps_eq]
        have hsplit := boundedWhile_add_of_prefix
          (k₂ := frameSteps adj es' (foldEmpty adj k es' vis).finished) hpref1
        rw [hbw1_res, hbw1_st] at hsplit
        refine ⟨whilePrefixOk_add hpref1 (by rw [hbw1_res, hbw1_st]; exact hrec.1),
          whileSafePrefix_add hpref1 hbw1_safe (by rw [hbw1_res, hbw1_st]; exact hrec.2.1),
          validHistory_boundedWhile_add hpref1 hbw1_vh
            (by rw [hbw1_res, hbw1_st]; exact hrec.2.2.1),
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hsplit.2.2, hfold_eq]
          have hrmc := hrec.2.2.2.1
          simp only [List.length_cons]; omega
        · rw [hsplit.1, hfold_eq]; exact hrec.2.2.2.2.1
        · rw [hsplit.2.1]; exact hrec.2.2.2.2.2.1
        · rw [hsplit.2.1]; exact hrec.2.2.2.2.2.2.1
        · rw [hsplit.2.1, hfold_eq]; exact hrec.2.2.2.2.2.2.2.1
        · rw [hsplit.2.1, hfold_eq]; exact hrec.2.2.2.2.2.2.2.2.1
        · intro a ha
          rw [hsplit.2.1]
          rw [hfold_eq] at ha
          exact (hrec.2.2.2.2.2.2.2.2.2 a ha).trans
            (by dsimp only [s₁]; exact Function.update_of_ne (by omega) _ _)
      · -- Case 2: `v ∉ vis` — push frame `v`, drain `v` via `ih_k`, then drain `es'` via `ih_es`.
        have hcard_lt : vis.card < n := by simpa using Finset.card_lt_univ_of_notMem hmem
        rcases k with _ | k'
        · omega
        set vis₁ := insert v vis
        have hcard_vis₁ : vis₁.card = vis.card + 1 := Finset.card_insert_of_notMem hmem
        have hcard_vis₁_le : vis₁.card ≤ n := by simpa using Finset.card_le_univ vis₁
        have hk' : n - vis₁.card ≤ k' := by omega
        have hcons_child : F₀ + (d + 1) + 1 + (n - vis₁.card) ≤ n := by omega
        have hvis_0 : s.mem (visB + v.val) = 0 := by simpa [hmem] using hvis v
        have hoff_v0 : s.mem (offB + v.val) = csrOffset adj v.val := hcsr.1 v.val (by omega)
        have hoff_v1 : s.mem (offB + v.val + 1) = csrOffset adj (v.val + 1) := by
          simpa [Nat.add_assoc] using hcsr.1 (v.val + 1) (by omega)
        set mem1 := Function.update s.mem (stkB + d + d + d + 1) (j + 1)
        set mem2 := Function.update mem1 (visB + v.val) 1
        set mem3 := Function.update mem2 (stkB + (d + 1) + (d + 1) + (d + 1)) v.val
        set mem4 := Function.update mem3 (stkB + (d + 1) + (d + 1) + (d + 1) + 1)
          (csrOffset adj v.val)
        set mem5 := Function.update mem4 (stkB + (d + 1) + (d + 1) + (d + 1) + 2)
          (csrOffset adj (v.val + 1))
        set s₁ : Memory.State := ⟨mem5, s.frontier⟩
        have hstep_res : (Memory.spec 0).clientResult s
            (dfsStep (((offB, edgeB), (visB, finB, stkB)), (d + 1, F₀))) = (d + 2, F₀) := by
          unfold dfsStep
          rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read]
          dsimp only
          rw [Nat.add_sub_cancel, ite_eq_left hlt_mem, clientResult_bind_read,
            clientResult_bind_read, hs1, hedge_j, hvis_0, ite_eq_left rfl, clientResult_bind_read,
            clientResult_bind_read, clientResult_bind_write, clientResult_bind_write,
            clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
            clientResult_pure]
        have hstep_st : (Memory.spec 0).clientState s
            (dfsStep (((offB, edgeB), (visB, finB, stkB)), (d + 1, F₀))) = s₁ := by
          unfold dfsStep
          rw [clientState_bind_read, clientState_bind_read, clientState_bind_read]
          dsimp only
          rw [Nat.add_sub_cancel, ite_eq_left hlt_mem, clientState_bind_read,
            clientState_bind_read, hs1, hedge_j, hvis_0, ite_eq_left rfl, clientState_bind_read,
            clientState_bind_read, hoff_v0, hoff_v1, clientState_bind_write,
            clientState_bind_write, clientState_bind_write, clientState_bind_write,
            clientState_bind_write, clientState_pure]
        have hstep_vh : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
            (dfsStep (((offB, edgeB), (visB, finB, stkB)), (d + 1, F₀)))) := by
          unfold dfsStep
          refine validHistory_read_bind (by omega)
            (validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_))
          dsimp only
          rw [Nat.add_sub_cancel, ite_eq_left hlt_mem]
          refine validHistory_read_bind (by rw [hs1]; omega)
            (validHistory_read_bind (by rw [hs1, hedge_j]; have := v.isLt; omega) ?_)
          rw [hs1, hedge_j, hvis_0, ite_eq_left rfl]
          refine validHistory_read_bind (by have := v.isLt; omega)
            (validHistory_read_bind (by have := v.isLt; omega) ?_)
          rw [hoff_v0, hoff_v1]
          exact validHistory_write_bind (by omega) (hfit_s.of_le (by omega))
            (validHistory_write_bind (by dsimp only; have := v.isLt; omega) hfit_1
              (validHistory_write_bind (by dsimp only; omega)
                (hfit_s.of_le (by have := v.isLt; omega))
                (validHistory_write_bind (by dsimp only; omega)
                  (hfit_s.of_le (by have := csrOffset_mono adj (le_of_lt v.isLt); omega))
                  (validHistory_write_bind (by dsimp only; omega)
                    (hfit_s.of_le (by
                      have := csrOffset_mono adj (by omega : v.val + 1 ≤ n); omega))
                    (validHistory_pure _ _ _)))))
        have hstep_mc : memoryCost
            (dfsStep (((offB, edgeB), (visB, finB, stkB)), (d + 1, F₀))) s ≤ 12 := by
          unfold dfsStep
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
          dsimp only
          rw [Nat.add_sub_cancel, ite_eq_left hlt_mem, memoryCost_bind', memoryCost_read,
            clientResult_read, clientState_read, memoryCost_bind', memoryCost_read,
            clientResult_read, clientState_read, hs1, hedge_j, hvis_0, ite_eq_left rfl,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            memoryCost_bind', memoryCost_write, clientState_write,
            memoryCost_bind', memoryCost_write, clientState_write,
            memoryCost_bind', memoryCost_write, clientState_write,
            memoryCost_bind', memoryCost_write, clientState_write,
            memoryCost_bind', memoryCost_write, memoryCost_pure]
        have hstep_safe : dfsStepSafe w (((offB, edgeB), (visB, finB, stkB)), (d + 1, F₀)) s := by
          dsimp only [dfsStepSafe]; rw [Nat.add_sub_cancel]
          refine ⟨Nat.succ_le_succ (Nat.zero_le _), hfit_base, fun _ =>
            ⟨hfit_j1, hfit_ej, hfit_vv, fun _ =>
              ⟨hfit_1, hfit_o.of_le (by rw [hs1, hedge_j]; have := v.isLt; omega),
                hfit_s.of_le (by omega)⟩⟩,
            fun h => absurd hlt_mem h⟩
        have hs₁_out : ∀ a, ¬((visB ≤ a ∧ a < visB + n) ∨
            (stkB + 3 * d ≤ a ∧ a < stkB + 3 * n)) → s₁.mem a = s.mem a := fun a ha => by
          dsimp only [s₁, mem5, mem4, mem3, mem2, mem1]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega),
            Function.update_of_ne (by have := v.isLt; omega),
            Function.update_of_ne (by omega)]
        have hs₁_csr : CSRAt adj offB edgeB s₁.mem := csrAt_of_eqOn hcsr hmc
          (fun a ha1 ha2 => hs₁_out a (by rcases hlo with h | h <;> omega))
          (fun a ha1 ha2 => hs₁_out a (by rcases hle with h | h <;> omega))
        have hs₁_vis : VisAt vis₁ visB s₁.mem := fun w_v => by
          dsimp only [s₁, mem5, mem4, mem3, mem2, mem1]
          rw [Function.update_of_ne (by have := w_v.isLt; omega),
            Function.update_of_ne (by have := w_v.isLt; omega),
            Function.update_of_ne (by have := w_v.isLt; omega)]
          by_cases hwv : w_v = v
          · subst hwv; rw [Function.update_self]; simp [vis₁]
          · rw [Function.update_of_ne (by intro h; exact hwv (Fin.ext (by omega))),
              Function.update_of_ne (by have := w_v.isLt; omega), hvis w_v]
            simp [vis₁, hwv]
        have hs₁_c0 : s₁.mem (stkB + (d + 1) + (d + 1) + (d + 1)) = v.val := by
          dsimp only [s₁, mem5, mem4, mem3]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_self]
        have hs₁_c1 : s₁.mem (stkB + (d + 1) + (d + 1) + (d + 1) + 1) =
            csrOffset adj v.val + 0 := by
          dsimp only [s₁, mem5, mem4]
          rw [Function.update_of_ne (by omega), Function.update_self, Nat.add_zero]
        have hs₁_c2 : s₁.mem (stkB + (d + 1) + (d + 1) + (d + 1) + 2) =
            csrOffset adj (v.val + 1) := by
          dsimp only [s₁, mem5]; exact Function.update_self _ _ _
        have hs₁_d0 : s₁.mem (stkB + d + d + d) = u.val := by
          dsimp only [s₁, mem5, mem4, mem3, mem2, mem1]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by have := v.isLt; omega),
            Function.update_of_ne (by omega), hs0]
        have hs₁_d1 : s₁.mem (stkB + d + d + d + 1) = csrOffset adj u.val + (idx + 1) := by
          dsimp only [s₁, mem5, mem4, mem3, mem2, mem1]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by have := v.isLt; omega),
            Function.update_self]
          dsimp only [j]; omega
        have hs₁_d2 : s₁.mem (stkB + d + d + d + 2) = csrOffset adj (u.val + 1) := by
          dsimp only [s₁, mem5, mem4, mem3, mem2, mem1]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by have := v.isLt; omega),
            Function.update_of_ne (by omega), hs2]
        have hchild := ih_k k' (Nat.lt_succ_self k') v (adj v) 0 (d + 1) F₀ vis₁ s₁
          (Nat.zero_add _) (fun q _ => by simp only [Nat.zero_add]) hk' hcons_child hfro hfre hfrs
          hs₁_csr hs₁_vis hs₁_c0 hs₁_c1 hs₁_c2
        set s_child := foldEmpty adj k' (adj v) vis₁
        set steps_c := frameSteps adj (adj v) s_child.finished
        set s₂ := (Memory.spec 0).clientState s₁
          (boundedWhile (fun _ p => 0 < p.1) dfsStep
            ((offB, edgeB), (visB, finB, stkB)) steps_c (d + 2, F₀))
        set s1_visit := visit adj (k' + 1) v ⟨vis, []⟩
        have hs1_eq : s1_visit = ⟨s_child.visited, v :: s_child.finished⟩ := visit_eq_foldEmpty hmem
        have hcard_s1 : s1_visit.visited.card = vis.card + s1_visit.finished.length :=
          card_visit_nil adj (k' + 1) v vis
        have hcard_s1_le : s1_visit.visited.card ≤ n := by
          simpa using Finset.card_le_univ s1_visit.visited
        have hlen_s1 : s1_visit.finished.length = s_child.finished.length + 1 := by
          rw [hs1_eq]; rfl
        have hk_s1 : n - s1_visit.visited.card ≤ k' + 1 := by omega
        have hcons_after : (F₀ + s1_visit.finished.length) + d + 1 +
            (n - s1_visit.visited.card) ≤ n := by omega
        have hs2_vis : VisAt s1_visit.visited visB s₂.mem := by
          rw [hs1_eq]; exact hchild.2.2.2.2.2.2.2.1
        have hrest := ih_es (idx + 1) d (F₀ + s1_visit.finished.length) s1_visit.visited s₂
          (by simp at hidx; omega) hes' hk_s1 hcons_after
          (by rw [hchild.2.2.2.2.2.1]; exact hfro)
          (by rw [hchild.2.2.2.2.2.1]; exact hfre)
          (by rw [hchild.2.2.2.2.2.1]; exact hfrs)
          hchild.2.2.2.2.2.2.1 hs2_vis
          ((hchild.2.2.2.2.2.2.2.2.2 _ (by omega)).trans hs₁_d0)
          ((hchild.2.2.2.2.2.2.2.2.2 _ (by omega)).trans hs₁_d1)
          ((hchild.2.2.2.2.2.2.2.2.2 _ (by omega)).trans hs₁_d2)
        set s_rest := foldEmpty adj (k' + 1) es' s1_visit.visited
        set steps_r := frameSteps adj es' s_rest.finished
        have hfold_eq : foldEmpty adj (k' + 1) (v :: es') vis =
            ⟨s_rest.visited, s_rest.finished ++ s1_visit.finished⟩ :=
          foldEmpty_cons adj (k' + 1) v es' vis
        have hsteps_eq : frameSteps adj (v :: es')
            (foldEmpty adj (k' + 1) (v :: es') vis).finished = 1 + steps_c + steps_r := by
          rw [hfold_eq]
          dsimp only [steps_c, steps_r, frameSteps]
          rw [List.length_cons, List.length_append, outDegreeSum_append, hs1_eq]
          simp only [outDegreeSum, List.length_cons, List.map_cons, List.sum_cons]
          omega
        have hpref1 : whilePrefixOk (fun _ p => 0 < p.1) dfsStep
            ((offB, edgeB), (visB, finB, stkB)) 1 (d + 1, F₀) s := ⟨Nat.zero_lt_succ d, trivial⟩
        have hbw1_res : (Memory.spec 0).clientResult s
            (boundedWhile (fun _ p => 0 < p.1) dfsStep
              ((offB, edgeB), (visB, finB, stkB)) 1 (d + 1, F₀)) = (d + 2, F₀) := by
          rw [boundedWhile_succ_result (fun _ (p : ℕ × ℕ) => 0 < p.1) hgt0,
            boundedWhile_zero_result, hstep_res]
        have hbw1_st : (Memory.spec 0).clientState s
            (boundedWhile (fun _ p => 0 < p.1) dfsStep
              ((offB, edgeB), (visB, finB, stkB)) 1 (d + 1, F₀)) = s₁ := by
          rw [boundedWhile_succ_state (fun _ (p : ℕ × ℕ) => 0 < p.1) hgt0,
          boundedWhile_zero_state, hstep_st]
        have hbw1_mc : memoryCost (boundedWhile (fun _ p => 0 < p.1) dfsStep
            ((offB, edgeB), (visB, finB, stkB)) 1 (d + 1, F₀)) s ≤ 12 := by
          rw [boundedWhile_succ_mc (fun _ (p : ℕ × ℕ) => 0 < p.1) hgt0, boundedWhile_zero_mc]; omega
        have hbw1_vh : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
            (boundedWhile (fun _ p => 0 < p.1) dfsStep
              ((offB, edgeB), (visB, finB, stkB)) 1 (d + 1, F₀))) := by
          have hvh1 : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
              (dfsStep (((offB, edgeB), (visB, finB, stkB)), (d + 1, F₀)) >>= fun a' =>
                boundedWhile (fun _ p => 0 < p.1) dfsStep
                  ((offB, edgeB), (visB, finB, stkB)) 0 a')) :=
            validHistory_bind_step hstep_vh (boundedWhile_zero_vh _ _ _ w _ _)
          simpa only [boundedWhile, hgt0, ↓reduceIte] using hvh1
        have hbw1_safe : whileSafePrefix (fun _ p => 0 < p.1) dfsStep dfsStepSafe w
            ((offB, edgeB), (visB, finB, stkB)) 1 (d + 1, F₀) s := by
          unfold whileSafePrefix; rw [ite_eq_left hgt0]; exact ⟨hstep_safe, trivial⟩
        have hpref12 : whilePrefixOk (fun _ p => 0 < p.1) dfsStep
            ((offB, edgeB), (visB, finB, stkB)) (1 + steps_c) (d + 1, F₀) s :=
          whilePrefixOk_add hpref1 (by rw [hbw1_res, hbw1_st]; exact hchild.1)
        have hsplit12 := boundedWhile_add_of_prefix (k₂ := steps_c) hpref1
        rw [hbw1_res, hbw1_st] at hsplit12
        have hbw12_res : (Memory.spec 0).clientResult s
            (boundedWhile (fun _ p => 0 < p.1) dfsStep
              ((offB, edgeB), (visB, finB, stkB)) (1 + steps_c) (d + 1, F₀)) =
            (d + 1, F₀ + s1_visit.finished.length) := by
          rw [hsplit12.1, hchild.2.2.2.2.1, hlen_s1, Nat.add_assoc]
        have hbw12_st : (Memory.spec 0).clientState s
            (boundedWhile (fun _ p => 0 < p.1) dfsStep
              ((offB, edgeB), (visB, finB, stkB)) (1 + steps_c) (d + 1, F₀)) = s₂ :=
          hsplit12.2.1
        have hbw12_vh : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
            (boundedWhile (fun _ p => 0 < p.1) dfsStep
              ((offB, edgeB), (visB, finB, stkB)) (1 + steps_c) (d + 1, F₀))) :=
          validHistory_boundedWhile_add hpref1 hbw1_vh
            (by rw [hbw1_res, hbw1_st]; exact hchild.2.2.1)
        have hbw12_safe : whileSafePrefix (fun _ p => 0 < p.1) dfsStep dfsStepSafe w
            ((offB, edgeB), (visB, finB, stkB)) (1 + steps_c) (d + 1, F₀) s :=
          whileSafePrefix_add hpref1 hbw1_safe (by rw [hbw1_res, hbw1_st]; exact hchild.2.1)
        have hsplit123 := boundedWhile_add_of_prefix (k₂ := steps_r) hpref12
        rw [hbw12_res, hbw12_st] at hsplit123
        dsimp only
        rw [hsteps_eq]
        refine ⟨whilePrefixOk_add hpref12 (by rw [hbw12_res, hbw12_st]; exact hrest.1),
          whileSafePrefix_add hpref12 hbw12_safe (by rw [hbw12_res, hbw12_st]; exact hrest.2.1),
          validHistory_boundedWhile_add hpref12 hbw12_vh
            (by rw [hbw12_res, hbw12_st]; exact hrest.2.2.1),
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hsplit123.2.2, hsplit12.2.2, hfold_eq]
          dsimp only
          refine le_trans (Nat.add_le_add (Nat.add_le_add hbw1_mc hchild.2.2.2.1) hrest.2.2.2.1) ?_
          rw [List.length_cons, List.length_append, outDegreeSum_append, hs1_eq]
          simp only [outDegreeSum, List.length_cons, List.map_cons, List.sum_cons]
          omega
        · rw [hsplit123.1, hrest.2.2.2.2.1, hfold_eq]
          dsimp only; rw [List.length_append]; congr 1; omega
        · rw [hsplit123.2.1, hrest.2.2.2.2.2.1, hchild.2.2.2.2.2.1]
        · rw [hsplit123.2.1]; exact hrest.2.2.2.2.2.2.1
        · rw [hsplit123.2.1, hfold_eq]; exact hrest.2.2.2.2.2.2.2.1
        · rw [hsplit123.2.1, hfold_eq]
          dsimp only
          rw [List.reverse_cons, List.reverse_append, List.append_assoc]
          refine finAt_append ?_ ?_
          · intro q hq
            have hq_len : q < (v :: s_child.finished).reverse.length := by
              rw [hs1_eq] at hq; exact hq
            have hout_r := hrest.2.2.2.2.2.2.2.2.2 (finB + F₀ + q) (by
              simp only [List.length_reverse, List.length_cons] at hq_len; omega)
            rw [hout_r]
            simpa [hs1_eq] using hchild.2.2.2.2.2.2.2.2.1 q hq_len
          · rw [List.length_reverse, Nat.add_assoc]
            simpa [List.reverse_cons] using hrest.2.2.2.2.2.2.2.2.1
        · intro a ha
          rw [hsplit123.2.1]
          rw [hfold_eq] at ha; dsimp only at ha; rw [List.length_append] at ha
          exact (hrest.2.2.2.2.2.2.2.2.2 a (by omega)).trans
            ((hchild.2.2.2.2.2.2.2.2.2 a (by omega)).trans (hs₁_out a (by omega)))

/-! ### Top-level `dfsVisitProg` specification and `realize` certificate -/

/-- Full specification of `dfsVisitProg` matching `Cslib.Algorithms.Lean.DFS.visit` verbatim in
exact amortized `O(|new| + outDegreeSum new)` memory operations. -/
theorem dfsVisitProg_spec {n m w : ℕ} (adj : Fin n → List (Fin n))
    (offB edgeB visB finB stkB : ℕ)
    (hlay : DFSLayout offB edgeB visB finB stkB n m)
    (hmc : csrOffset adj n ≤ m)
    (hfit_o : Fits w (offB + n + 1)) (hfit_e : Fits w (edgeB + m))
    (hfit_s : Fits w (stkB + 3 * n + m + 4)) (hfit_1 : Fits w 1)
    (r : Fin n) (F₀ : ℕ) (vis : Finset (Fin n))
    (hcons : F₀ + (n - vis.card) ≤ n)
    {s : Memory.State}
    (hfro : offB + n + 1 ≤ s.frontier) (hfre : edgeB + m ≤ s.frontier)
    (hfrs : stkB + 3 * n ≤ s.frontier)
    (hcsr : CSRAt adj offB edgeB s.mem) (hvis : VisAt vis visB s.mem) :
    let res_s := visit adj n r ⟨vis, []⟩
    let prog := dfsVisitProg (((offB, edgeB), (visB, finB, stkB)), ((n, m), (r.val, F₀)))
    let res := (Memory.spec 0).clientResult s prog
    let t := (Memory.spec 0).clientState s prog
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 12 * res_s.finished.length + 12 * outDegreeSum adj res_s.finished + 16 ∧
    res = F₀ + res_s.finished.length ∧
    t.frontier = s.frontier ∧
    CSRAt adj offB edgeB t.mem ∧
    VisAt res_s.visited visB t.mem ∧
    FinAt res_s.finished.reverse (finB + F₀) t.mem ∧
    (∀ a, ¬((visB ≤ a ∧ a < visB + n) ∨
      (finB + F₀ ≤ a ∧ a < finB + F₀ + res_s.finished.length) ∨
      (stkB ≤ a ∧ a < stkB + 3 * n)) → t.mem a = s.mem a) := by
  obtain ⟨hlo, hle, hlv, hlf⟩ := hlay
  dsimp only
  have hr_lt := r.isLt
  have hvis_le : vis.card ≤ n := by simpa using Finset.card_le_univ vis
  have hnpos : 0 < n := by omega
  by_cases hmem : r ∈ vis
  · have hvis_1 : s.mem (visB + r.val) = 1 := by simpa [hmem] using hvis r
    have hne0 : ¬(s.mem (visB + r.val) = 0) := by omega
    have hs_eq : visit adj n r ⟨vis, []⟩ = ⟨vis, []⟩ :=
      visit_of_mem_pos hnpos hmem
    unfold dfsVisitProg
    rw [hs_eq]
    refine ⟨validHistory_read_bind (by omega)
        (by rw [ite_eq_right hne0]; exact validHistory_pure _ _ _),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        ite_eq_right hne0, memoryCost_pure]
      omega
    · rw [clientResult_bind_read, ite_eq_right hne0, clientResult_pure]; simp
    · rw [clientState_bind_read, ite_eq_right hne0, clientState_pure]
    · rw [clientState_bind_read, ite_eq_right hne0, clientState_pure]; exact hcsr
    · rw [clientState_bind_read, ite_eq_right hne0, clientState_pure]; exact hvis
    · intro q hq; simp at hq
    · rw [clientState_bind_read, ite_eq_right hne0, clientState_pure]; intro _ _; rfl
  · have hvis_0 : s.mem (visB + r.val) = 0 := by simpa [hmem] using hvis r
    set vis₁ := insert r vis
    have hcard_vis₁ : vis₁.card = vis.card + 1 := Finset.card_insert_of_notMem hmem
    have hcard_vis₁_le : vis₁.card ≤ n := by simpa using Finset.card_le_univ vis₁
    have hk' : n - vis₁.card ≤ n - 1 := by omega
    have hcons_r : F₀ + 0 + 1 + (n - vis₁.card) ≤ n := by omega
    have hoff_r0 : s.mem (offB + r.val) = csrOffset adj r.val := hcsr.1 r.val (by omega)
    have hoff_r1 : s.mem (offB + r.val + 1) = csrOffset adj (r.val + 1) := by
      simpa [Nat.add_assoc] using hcsr.1 (r.val + 1) (by omega)
    set m1 := Function.update s.mem (visB + r.val) 1
    set m2 := Function.update m1 stkB r.val
    set m3 := Function.update m2 (stkB + 1) (csrOffset adj r.val)
    set m4 := Function.update m3 (stkB + 2) (csrOffset adj (r.val + 1))
    set s₁ : Memory.State := ⟨m4, s.frontier⟩
    have hs₁_out : ∀ a, ¬((visB ≤ a ∧ a < visB + n) ∨ (stkB ≤ a ∧ a < stkB + 3 * n)) →
        s₁.mem a = s.mem a := fun a ha => by
      dsimp only [s₁, m4, m3, m2, m1]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    have hs₁_csr : CSRAt adj offB edgeB s₁.mem := csrAt_of_eqOn hcsr hmc
      (fun a ha1 ha2 => hs₁_out a (by rcases hlo with h | h <;> omega))
      (fun a ha1 ha2 => hs₁_out a (by rcases hle with h | h <;> omega))
    have hs₁_vis : VisAt vis₁ visB s₁.mem := fun w_v => by
      dsimp only [s₁, m4, m3, m2, m1]
      rw [Function.update_of_ne (by have := w_v.isLt; omega),
        Function.update_of_ne (by have := w_v.isLt; omega),
        Function.update_of_ne (by have := w_v.isLt; omega)]
      exact visAt_insert hvis r w_v
    have hfr := dfsWhile_frame_spec adj offB edgeB visB finB stkB ⟨hlo, hle, hlv, hlf⟩ hmc
      hfit_o hfit_e hfit_s hfit_1 (n - 1) r (adj r) 0 0 F₀ vis₁ s₁ (Nat.zero_add _)
      (fun _ _ => by simp only [Nat.zero_add]) hk' hcons_r hfro hfre hfrs hs₁_csr hs₁_vis
      (by
        dsimp only [s₁, m4, m3, m2]
        simp only [Nat.add_zero]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self])
      (by
        dsimp only [s₁, m4, m3]
        simp only [Nat.add_zero]
        rw [Function.update_of_ne (by omega), Function.update_self])
      (by
        dsimp only [s₁, m4]
        simp only [Nat.add_zero]
        exact Function.update_self _ _ _)
    set s_child := foldEmpty adj (n - 1) (adj r) vis₁
    have hs_eq : visit adj n r ⟨vis, []⟩ = ⟨s_child.visited, r :: s_child.finished⟩ :=
      visit_eq_foldEmpty_pos hnpos hmem
    have hnd_s : (r :: s_child.finished).Nodup := by
      have hstruct := (visit_nil_struct adj n r vis).1
      rwa [hs_eq] at hstruct
    have hlen_le : (r :: s_child.finished).length ≤ n := by
      have h1 := List.toFinset_card_of_nodup hnd_s
      have h2 := Finset.card_le_univ (r :: s_child.finished).toFinset
      simp only [Fintype.card_fin] at h2; omega
    have hout_le : outDegreeSum adj (r :: s_child.finished) ≤ m :=
      le_trans (outDegreeSum_le_csrOffset adj hnd_s) hmc
    set steps := frameSteps adj (adj r) s_child.finished
    have hsteps_le : steps ≤ n + n + m + 1 := by
      dsimp only [steps, frameSteps]
      dsimp only [outDegreeSum] at hout_le ⊢
      simp only [List.map_cons, List.sum_cons, List.length_cons] at hlen_le hout_le
      omega
    have hfuel : n + n + m + 1 = steps + (n + n + m + 1 - steps) := by omega
    have hsplit := boundedWhile_add_of_prefix (k₂ := n + n + m + 1 - steps) hfr.1
    have hstop0 : ¬(fun (_ : (ℕ × ℕ) × (ℕ × ℕ × ℕ)) (p : ℕ × ℕ) => 0 < p.1)
        ((offB, edgeB), (visB, finB, stkB)) (0, F₀ + s_child.finished.length + 1) := by omega
    have hbw_rem_pure : boundedWhile (fun _ p => 0 < p.1) dfsStep
        ((offB, edgeB), (visB, finB, stkB)) (n + n + m + 1 - steps)
        (0, F₀ + s_child.finished.length + 1) =
        pure (0, F₀ + s_child.finished.length + 1) :=
      boundedWhile_of_not (fun _ (p : ℕ × ℕ) => 0 < p.1) dfsStep _ _ _ hstop0
    have hres_s1 : (Memory.spec 0).clientResult s₁
        (boundedWhile (fun _ p => 0 < p.1) dfsStep
          ((offB, edgeB), (visB, finB, stkB)) (n + n + m + 1) (1, F₀)) =
        (0, F₀ + s_child.finished.length + 1) := by
      rw [hfuel, hsplit.1, hfr.2.2.2.2.1, hbw_rem_pure, clientResult_pure]
    have hst_s1 : (Memory.spec 0).clientState s₁
        (boundedWhile (fun _ p => 0 < p.1) dfsStep
          ((offB, edgeB), (visB, finB, stkB)) (n + n + m + 1) (1, F₀)) =
        (Memory.spec 0).clientState s₁
          (boundedWhile (fun _ p => 0 < p.1) dfsStep
            ((offB, edgeB), (visB, finB, stkB)) steps (1, F₀)) := by
      rw [hfuel, hsplit.2.1, hfr.2.2.2.2.1, hbw_rem_pure, clientState_pure]
    have hmc_s1 : memoryCost (boundedWhile (fun _ p => 0 < p.1) dfsStep
        ((offB, edgeB), (visB, finB, stkB)) (n + n + m + 1) (1, F₀)) s₁ ≤
        4 + 6 * (adj r).length + 12 * s_child.finished.length +
          12 * outDegreeSum adj s_child.finished := by
      rw [hfuel, hsplit.2.2, hfr.2.2.2.2.1, hbw_rem_pure, memoryCost_pure, Nat.add_zero]
      exact hfr.2.2.2.1
    have hvh_s1 : (Memory.spec w).ValidHistory s₁ ((Memory.spec w).clientHistory s₁
        (boundedWhile (fun _ p => 0 < p.1) dfsStep
          ((offB, edgeB), (visB, finB, stkB)) (n + n + m + 1) (1, F₀))) := by
      rw [hfuel]
      exact validHistory_boundedWhile_add hfr.1 hfr.2.2.1 (by
        rw [hfr.2.2.2.2.1, hbw_rem_pure]
        exact validHistory_pure _ _ _)
    have hres_all : (Memory.spec 0).clientResult s
        (dfsVisitProg (((offB, edgeB), (visB, finB, stkB)), ((n, m), (r.val, F₀)))) =
        F₀ + (r :: s_child.finished).length := by
      unfold dfsVisitProg
      rw [clientResult_bind_read, hvis_0, ite_eq_left rfl, clientResult_bind_read,
        clientResult_bind_read, hoff_r0, hoff_r1, clientResult_bind_write,
        clientResult_bind_write, clientResult_bind_write, clientResult_bind_write]
      change (Memory.spec 0).clientResult s₁ (do
        let res ← boundedWhile (fun _ p => 0 < p.1) dfsStep
          ((offB, edgeB), (visB, finB, stkB)) (n + n + m + 1) (1, F₀)
        pure res.2) = _
      rw [clientResult_bind, hres_s1, clientResult_pure]
      simp; omega
    have hst_all : (Memory.spec 0).clientState s
        (dfsVisitProg (((offB, edgeB), (visB, finB, stkB)), ((n, m), (r.val, F₀)))) =
        (Memory.spec 0).clientState s₁
          (boundedWhile (fun _ p => 0 < p.1) dfsStep
            ((offB, edgeB), (visB, finB, stkB)) steps (1, F₀)) := by
      unfold dfsVisitProg
      rw [clientState_bind_read, hvis_0, ite_eq_left rfl, clientState_bind_read,
        clientState_bind_read, hoff_r0, hoff_r1, clientState_bind_write,
        clientState_bind_write, clientState_bind_write, clientState_bind_write]
      change (Memory.spec 0).clientState s₁ (do
        let res ← boundedWhile (fun _ p => 0 < p.1) dfsStep
          ((offB, edgeB), (visB, finB, stkB)) (n + n + m + 1) (1, F₀)
        pure res.2) = _
      rw [clientState_bind, hst_s1, clientState_pure]
    rw [hs_eq]
    refine ⟨?_, ?_, hres_all, by rw [hst_all]; exact hfr.2.2.2.2.2.1,
      by rw [hst_all]; exact hfr.2.2.2.2.2.2.1, by rw [hst_all]; exact hfr.2.2.2.2.2.2.2.1,
      by rw [hst_all]; exact hfr.2.2.2.2.2.2.2.2.1, fun a ha => ?_⟩
    · unfold dfsVisitProg
      refine validHistory_read_bind (by omega) ?_
      rw [hvis_0, ite_eq_left rfl]
      refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
      rw [hoff_r0, hoff_r1]
      refine validHistory_write_bind (by omega) hfit_1
        (validHistory_write_bind (by dsimp only; omega) (hfit_s.of_le (by omega))
          (validHistory_write_bind (by dsimp only; omega)
            (hfit_s.of_le (by have := csrOffset_mono adj (le_of_lt hr_lt); omega))
            (validHistory_write_bind (by dsimp only; omega)
              (hfit_s.of_le (by
                have := csrOffset_mono adj (by omega : r.val + 1 ≤ n); omega)) ?_)))
      exact validHistory_bind_step hvh_s1 (validHistory_pure _ _ _)
    · unfold dfsVisitProg
      rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        hvis_0, ite_eq_left rfl,
        memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        hoff_r0, hoff_r1,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_write, clientState_write]
      change 1 + (1 + (1 + (1 + (1 + (1 + (1 + memoryCost (do
        let res ← boundedWhile (fun _ p => 0 < p.1) dfsStep
          ((offB, edgeB), (visB, finB, stkB)) (n + n + m + 1) (1, F₀)
        pure res.2) s₁)))))) ≤ _
      rw [memoryCost_bind', memoryCost_pure]
      dsimp only [outDegreeSum] at hmc_s1 ⊢
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
    · rw [hst_all]
      exact (hfr.2.2.2.2.2.2.2.2.2 a (by simp only [List.length_cons] at ha; omega)).trans
        (hs₁_out a (by omega))

/-- Exact-basis realization certificate for `dfsVisitProg` with zero absorbed local work. -/
theorem dfsVisitProg_realizes :
    Realizes .exact dfsVisitProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ))
      (fun w d s =>
        let (((offB, edgeB), (visB, finB, stkB)), ((n, m), (r, fc))) := d
        DFSLayout offB edgeB visB finB stkB n m ∧
        r < n ∧ Fits w 1 ∧
        Fits w (offB + n + 1) ∧ Fits w (edgeB + m) ∧ Fits w (stkB + 3 * n + m + 4) ∧
        offB + n + 1 ≤ s.frontier ∧ edgeB + m ≤ s.frontier ∧ stkB + 3 * n ≤ s.frontier ∧
        ∃ (adj : Fin n → List (Fin n)) (vis : Finset (Fin n)),
          csrOffset adj n ≤ m ∧ fc + (n - vis.card) ≤ n ∧
          CSRAt adj offB edgeB s.mem ∧ VisAt vis visB s.mem)
      (fun _ _ => 0) := by
  unfold dfsVisitProg
  have hq : ∀ x s, 1 ≤ memoryCost (dfsStep x) s := memoryCost_dfsStep_pos
  realize [dfsStep_realizes, hq]
  all_goals (
    rcases d with ⟨⟨⟨oB, eB⟩, ⟨vB, fB, sB⟩⟩, ⟨⟨n, m⟩, ⟨r, fc⟩⟩⟩
    dsimp only at *
    obtain ⟨⟨hlo, hle, hlv, hlf⟩, hrn, hf1, hfo, hfe, hfs, hfro, hfre, hfrs,
      adj, vis, hmc, hcons, hcsr, hvis⟩ := h
    try exact hf1
    try exact hfo.of_le (by omega)
    try exact hfs.of_le (by omega))
  · -- Remaining goal: `whileSafe` for the `boundedWhile` loop when `s.mem (vB + r) = 0`.
    rename_i hvr0
    intro _
    have hr_not : (⟨r, hrn⟩ : Fin n) ∉ vis := by
      intro hmem
      have h1 := hvis ⟨r, hrn⟩
      simp [hmem] at h1
      omega
    set rF : Fin n := ⟨r, hrn⟩
    set vis₁ := insert rF vis
    have hcard_vis₁ : vis₁.card = vis.card + 1 := Finset.card_insert_of_notMem hr_not
    have hcard_vis₁_le : vis₁.card ≤ n := by simpa using Finset.card_le_univ vis₁
    have hoff_r0 : s.mem (oB + r) = csrOffset adj r := hcsr.1 r (by omega)
    have hoff_r1 : s.mem (oB + r + 1) = csrOffset adj (r + 1) := by
      simpa [Nat.add_assoc] using hcsr.1 (r + 1) (by omega)
    set m1 := Function.update s.mem (vB + r) 1
    set s₁ : Memory.State :=
      ⟨Function.update (Function.update (Function.update m1 sB r) (sB + 1) (csrOffset adj r))
        (sB + 2) (csrOffset adj (r + 1)), s.frontier⟩
    have hs₁_out : ∀ a, ¬((vB ≤ a ∧ a < vB + n) ∨ (sB ≤ a ∧ a < sB + 3 * n)) →
        s₁.mem a = s.mem a := fun a ha => by
      dsimp only [s₁, m1]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    have hs₁_csr : CSRAt adj oB eB s₁.mem := csrAt_of_eqOn hcsr hmc
      (fun a ha1 ha2 => hs₁_out a (by rcases hlo with h | h <;> omega))
      (fun a ha1 ha2 => hs₁_out a (by rcases hle with h | h <;> omega))
    have hs₁_vis : VisAt vis₁ vB s₁.mem := fun w_v => by
      dsimp only [s₁, m1]
      rw [Function.update_of_ne (by have := w_v.isLt; omega),
        Function.update_of_ne (by have := w_v.isLt; omega),
        Function.update_of_ne (by have := w_v.isLt; omega)]
      exact visAt_insert hvis rF w_v
    have hfr := dfsWhile_frame_spec adj oB eB vB fB sB ⟨hlo, hle, hlv, hlf⟩ hmc hfo hfe hfs hf1
      (n - 1) rF (adj rF) 0 0 fc vis₁ s₁ (Nat.zero_add _) (fun _ _ => by simp only [Nat.zero_add])
      (by omega) (by omega) hfro hfre hfrs hs₁_csr hs₁_vis
      (by
        dsimp only [s₁]
        simp only [Nat.add_zero]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self])
      (by
        dsimp only [s₁]
        simp only [Nat.add_zero]
        rw [Function.update_of_ne (by omega), Function.update_self])
      (by
        dsimp only [s₁]
        simp only [Nat.add_zero]
        exact Function.update_self _ _ _)
    set s_child := foldEmpty adj (n - 1) (adj rF) vis₁
    have hs_eq : visit adj n rF ⟨vis, []⟩ = ⟨s_child.visited, rF :: s_child.finished⟩ :=
      visit_eq_foldEmpty_pos (by omega) hr_not
    have hnd_s : (rF :: s_child.finished).Nodup := by
      have hstruct := (visit_nil_struct adj n rF vis).1
      rwa [hs_eq] at hstruct
    have hlen_le : (rF :: s_child.finished).length ≤ n := by
      have h1 := List.toFinset_card_of_nodup hnd_s
      have h2 := Finset.card_le_univ (rF :: s_child.finished).toFinset
      simp only [Fintype.card_fin] at h2; omega
    have hout_le : outDegreeSum adj (rF :: s_child.finished) ≤ m :=
      le_trans (outDegreeSum_le_csrOffset adj hnd_s) hmc
    set steps := frameSteps adj (adj rF) s_child.finished
    have hsteps_le : steps ≤ n + n + m + 1 := by
      dsimp only [steps, frameSteps]
      dsimp only [outDegreeSum] at hout_le ⊢
      simp only [List.map_cons, List.sum_cons, List.length_cons] at hlen_le hout_le
      omega
    have hfuel : n + n + m + 1 = steps + (n + n + m + 1 - steps) := by omega
    rw [hoff_r0, hoff_r1, hfuel]
    have hws := whileSafe_add_of_stop (k₂ := n + n + m + 1 - steps) hfr.1 hfr.2.1
      (by rw [hfr.2.2.2.2.1]; omega)
    exact whileSafe_mono (s₁ := dfsStepSafe)
      (s₂ := fun w x s => dfsStepSafe w (((oB, eB), (vB, fB, sB)), x.2.1, x.2.2) s)
      (fun _ _ hs => hs) hws

/-- `dfsVisitProg` always executes at least its initial visited-flag read. -/
theorem memoryCost_dfsVisitProg_pos
    (x : ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) (s : Memory.State) :
    1 ≤ memoryCost (dfsVisitProg x) s := by
  rcases x with ⟨⟨⟨oB, eB⟩, ⟨vB, fB, sB⟩⟩, ⟨⟨n, m⟩, ⟨r, fc⟩⟩⟩
  unfold dfsVisitProg
  rw [memoryCost_bind', memoryCost_read]
  omega

/-- Transport `iterationSafe` across environment re-packing (e.g. `realize` `let`-lifting). -/
theorem iterationSafe_map {δ δ' σ : Type}
    {step : δ × σ → Memory.Prog σ} {step' : δ' × σ → Memory.Prog σ}
    {safe : ℕ → δ × σ → Memory.State → Prop} {safe' : ℕ → δ' × σ → Memory.State → Prop}
    {w : ℕ} {d : δ} {d' : δ'} (hstep : ∀ a, step (d, a) = step' (d', a))
    (hsafe : ∀ a t, safe w (d, a) t → safe' w (d', a) t) :
    ∀ k a t, iterationSafe step safe w d k a t → iterationSafe step' safe' w d' k a t := by
  intro k
  induction k with
  | zero => intro _ _ _; trivial
  | succ k ih =>
    intro a t ⟨h1, h2⟩
    refine ⟨hsafe a t h1, ?_⟩
    rw [← hstep a]
    exact ih _ _ h2

end Papers.arxiv_2605_13074
