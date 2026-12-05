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

public import CslibFrontier.Algorithms.WordRAM.DFS.CSR
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
public import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
public import CslibFrontier.Computability.WordRAM.Realization.WhileAbsorb
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Word-RAM Array and CSR Construction Primitives

Reusable `Memory.Prog` routines certified over `Basis.exact` (and lowered to uniform width-blind
`Program .standard r` via `Realizes.exists_standard_basis_init_program_state_from_words` and
`stripRand`): contiguous range fill, range copy, exclusive prefix sums, and linear-time CSR
construction from flat edge-pair arrays.

## Main definitions

* `Papers.«arxiv-2605.13074».MemRange`: contiguous memory slice predicate `MemRange base len f mem`.
* `Papers.«arxiv-2605.13074».PairsAt`: flat pair-array memory layout for `List (Fin n × Fin n)`.
* `Papers.«arxiv-2605.13074».adjFromPairs`: successor lists extracted from `List (Fin n × Fin n)`.
* `Papers.«arxiv-2605.13074».fillRange`, `copyRange`, `prefixSum`, `buildCSRFromPairs`:
  `Memory.Prog` primitives running in `O(n + m)` memory operations.

## Main results

* `Papers.«arxiv-2605.13074».fillRange_realizes`, `copyRange_realizes`, `prefixSum_realizes`,
  `buildCSRFromPairs_realizes`: `Basis.exact` realization certificates.
* `Papers.«arxiv-2605.13074».buildCSRFromPairs_spec`: builds exact `CSRAt (adjFromPairs n edges)`
  in `O(n + m)` memory cost while preserving all memory outside its output and scratch buffers.
* `Papers.«arxiv-2605.13074».exists_standard_list_program`: packages a `Unit → Memory.Prog ℕ`
  realization into a uniform, width-blind, rand-free `Program .standard r` with `ExecutesList`.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.WordRAM.DFS
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write runClient_allocDirty
  StateTransitionSpec.clientState_map StateTransitionSpec.clientResult_map

/-! ### Generic list-output packaging to `Program .standard` -/

/-- Package an exact-basis `Unit → Memory.Prog ℕ` realization returning an output list header
address into a uniform, width-blind, rand-free `Program .standard r` with `ExecutesList`. -/
theorem exists_standard_list_program
    {p : Unit → Memory.Prog ℕ} {safe : ℕ → Unit → Memory.State → Prop}
    (hreal : Realizes .exact p (WordEncoding.encode (α := Unit))
      (WordEncoding.encode (α := ℕ)) safe (fun _ _ => 0)) :
    ∃ r C : ℕ, 0 < C ∧ ∃ prog : Program .standard r,
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ w words outWords,
        Fits w (words.length + 1) → InputFits w words →
        safe w () (Memory.State.init words) →
        (Memory.spec w).ValidHistory (Memory.State.init words)
          ((Memory.spec w).clientHistory (Memory.State.init words) (p ())) →
        let res := (Memory.spec 0).clientResult (Memory.State.init words) (p ())
        let st := (Memory.spec 0).clientState (Memory.State.init words) (p ())
        outputList st.mem res = outWords →
        Fits w (res + outWords.length) →
        ∃ steps, ExecutesList w prog (State.init words) outWords steps ∧
          steps ≤ C * (memoryCost (p ()) (Memory.State.init words) + 1) := by
  obtain ⟨r, C₀, pc, prog₀, hnw, frontier, _, hprog⟩ :=
    hreal.exists_standard_basis_init_program_state_from_words 0
  refine ⟨r, C₀ + 1, by omega, stripRand prog₀, not_readsWidth_stripRand hnw,
    isRandFree_stripRand prog₀, ?_⟩
  intro w words outWords hlen hin hsafe hv
  dsimp only
  set res := (Memory.spec 0).clientResult (Memory.State.init words) (p ())
  set st := (Memory.spec 0).clientState (Memory.State.init words) (p ())
  intro hout hfit_out
  obtain ⟨y, n, hruns, hhalt, hmem, -, hbound⟩ :=
    hprog w () words (fun j => Fin.elim0 j) (Nat.zero_le _) hlen hin hsafe hv
  rw [clientResult_width w (p ())] at hhalt
  rw [clientState_width w (p ())] at hmem
  have hout_res : WordEncoding.encode (α := ℕ) res 0 = res := rfl
  rw [hout_res] at hhalt
  have hymem : y.mem = st.mem := congrArg Memory.State.mem hmem
  refine ⟨n + 1, ⟨⟨pc, y⟩, n, res, runs_stripRand hruns, step_stripRand_of_halt hhalt,
    hymem.symm ▸ hout, hfit_out, rfl⟩, ?_⟩
  have hmc : memoryCost (p ()) (Memory.State.init words) + 0 + 1 =
      memoryCost (p ()) (Memory.State.init words) + 1 := by omega
  rw [hmc] at hbound
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Generic `memoryCost` bound for a `boundedWhile` loop with constant per-step cost `c`. -/
theorem memoryCost_boundedWhile_le_of {δ σ : Type}
    (guard : δ → σ → Prop) [∀ d a, Decidable (guard d a)]
    (body : δ × σ → Memory.Prog σ) (c : ℕ) (d : δ)
    (hstep : ∀ a s, guard d a → memoryCost (body (d, a)) s ≤ c)
    (m : ℕ) (a : σ) (s : Memory.State) :
    memoryCost (boundedWhile guard body d m a) s ≤ c * m := by
  induction m generalizing a s with
  | zero => simp [boundedWhile]
  | succ m ih =>
    unfold boundedWhile
    by_cases hg : guard d a
    · rw [ite_eq_left hg, memoryCost_bind']
      have h1 := hstep a s hg
      have h2 := ih ((Memory.spec 0).clientResult s (body (d, a)))
        ((Memory.spec 0).clientState s (body (d, a)))
      rw [Nat.mul_succ]
      omega
    · rw [ite_eq_right hg]; simp

/-- Amortized `memoryCost` bound for a `boundedWhile` loop with invariant `I` and potential `Φ`. -/
theorem memoryCost_boundedWhile_le_potential {δ σ : Type}
    (guard : δ → σ → Prop) [∀ d a, Decidable (guard d a)]
    (body : δ × σ → Memory.Prog σ) (d : δ)
    (I : σ → Memory.State → Prop) (Φ : σ → Memory.State → ℕ)
    (hstep : ∀ a s, I a s → guard d a →
      I ((Memory.spec 0).clientResult s (body (d, a)))
          ((Memory.spec 0).clientState s (body (d, a))) ∧
        memoryCost (body (d, a)) s +
            Φ ((Memory.spec 0).clientResult s (body (d, a)))
              ((Memory.spec 0).clientState s (body (d, a))) ≤
          Φ a s)
    (m : ℕ) (a : σ) (s : Memory.State) (hi : I a s) :
    memoryCost (boundedWhile guard body d m a) s +
        Φ ((Memory.spec 0).clientResult s (boundedWhile guard body d m a))
          ((Memory.spec 0).clientState s (boundedWhile guard body d m a)) ≤
      Φ a s := by
  induction m generalizing a s with
  | zero =>
    unfold boundedWhile
    change memoryCost (Pure.pure a) s +
      Φ ((Memory.spec 0).clientResult s (Pure.pure a))
        ((Memory.spec 0).clientState s (Pure.pure a)) ≤ Φ a s
    rw [memoryCost_pure, clientResult_pure, clientState_pure, Nat.zero_add]
  | succ m ih =>
    unfold boundedWhile
    by_cases hg : guard d a
    · rw [ite_eq_left hg, memoryCost_bind', clientResult_bind, clientState_bind]
      obtain ⟨hi', h1⟩ := hstep a s hi hg
      have h2 := ih _ _ hi'
      omega
    · rw [ite_eq_right hg]
      change memoryCost (Pure.pure a) s +
        Φ ((Memory.spec 0).clientResult s (Pure.pure a))
          ((Memory.spec 0).clientState s (Pure.pure a)) ≤ Φ a s
      rw [memoryCost_pure, clientResult_pure, clientState_pure, Nat.zero_add]

/-! ### Memory slice predicates and `adjFromPairs` -/

/-- Memory holds `f i` at address `base + i` for every `i < len`. -/
@[expose] def MemRange (base len : ℕ) (f : ℕ → ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ i, i < len → mem (base + i) = f i

/-- Flat memory layout of `edges : List (Fin n × Fin n)` at `pairBase`:
`mem (pairBase + k + k) = (edges[k]).1.val` and `mem (pairBase + k + k + 1) = (edges[k]).2.val`. -/
@[expose] def PairsAt {n : ℕ} (edges : List (Fin n × Fin n)) (pairBase : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ k (hk : k < edges.length),
    mem (pairBase + k + k) = (edges[k]).1.val ∧
    mem (pairBase + k + k + 1) = (edges[k]).2.val

/-- Successor lists extracted from a flat list of directed arcs `edges : List (Fin n × Fin n)`. -/
@[expose] def adjFromPairs (n : ℕ) (edges : List (Fin n × Fin n)) (u : Fin n) : List (Fin n) :=
  (edges.filter fun e => decide (e.1 = u)).map Prod.snd

theorem adjFromPairs_eq (n : ℕ) (edges : List (Fin n × Fin n)) (u : Fin n) :
    adjFromPairs n edges u = (edges.filter fun e => decide (e.1 = u)).map Prod.snd := rfl

theorem mem_adjFromPairs_iff {n : ℕ} (edges : List (Fin n × Fin n)) (u v : Fin n) :
    v ∈ adjFromPairs n edges u ↔ (u, v) ∈ edges := by
  simp only [adjFromPairs, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨hmem, rfl⟩, rfl⟩; exact hmem
  · intro hmem; exact ⟨(u, v), ⟨hmem, rfl⟩, rfl⟩

theorem adjFromPairs_nil (n : ℕ) (u : Fin n) : adjFromPairs n [] u = [] := by
  simp [adjFromPairs]

theorem adjFromPairs_concat {n : ℕ} (edges : List (Fin n × Fin n)) (e : Fin n × Fin n) (u : Fin n) :
    adjFromPairs n (edges ++ [e]) u =
      adjFromPairs n edges u ++ if e.1 = u then [e.2] else [] := by
  simp only [adjFromPairs, List.filter_append, List.map_append, List.filter_cons, List.filter_nil]
  by_cases h : e.1 = u <;> simp [h]

theorem length_adjFromPairs_concat {n : ℕ} (edges : List (Fin n × Fin n)) (e : Fin n × Fin n)
    (u : Fin n) :
    (adjFromPairs n (edges ++ [e]) u).length =
      (adjFromPairs n edges u).length + if e.1 = u then 1 else 0 := by
  rw [adjFromPairs_concat, List.length_append]
  split_ifs <;> simp

private theorem length_adjFromPairs_take_le {n : ℕ} (edges : List (Fin n × Fin n)) (k : ℕ)
    (u : Fin n) :
    (adjFromPairs n (edges.take k) u).length ≤ (adjFromPairs n edges u).length := by
  have hsub : edges = edges.take k ++ edges.drop k := (List.take_append_drop k edges).symm
  dsimp only [adjFromPairs]
  conv_rhs => rw [hsub]
  rw [List.filter_append, List.map_append, List.length_append]
  omega

private theorem csrOffset_zero {n : ℕ} (adj : Fin n → List (Fin n)) :
    csrOffset adj 0 = 0 := by
  simp [csrOffset]

private theorem csrOffset_succ {n : ℕ} (adj : Fin n → List (Fin n)) {i : ℕ} (hi : i < n) :
    csrOffset adj (i + 1) = csrOffset adj i + (adj ⟨i, hi⟩).length := by
  have hlt : i < (List.finRange n).length := by simp [hi]
  simp only [csrOffset, List.take_succ_eq_append_getElem hlt,
    List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
    List.getElem_finRange]
  rfl

theorem csrOffset_adjFromPairs_full {n : ℕ} (edges : List (Fin n × Fin n)) :
    csrOffset (adjFromPairs n edges) n = edges.length := by
  induction edges using List.reverseRecOn with
  | nil =>
    have h0 : ∀ k ≤ n, csrOffset (adjFromPairs n []) k = 0 := by
      intro k hk
      induction k with
      | zero => exact csrOffset_zero _
      | succ k ih =>
        rw [csrOffset_succ _ (by omega), ih (by omega), adjFromPairs_nil]; simp
    exact h0 n le_rfl
  | append_singleton l e ih =>
    rcases e with ⟨a, b⟩
    have hstep : ∀ k ≤ n, csrOffset (adjFromPairs n (l ++ [(a, b)])) k =
        csrOffset (adjFromPairs n l) k + if a.val < k then 1 else 0 := by
      intro k hk
      induction k with
      | zero => exact csrOffset_zero _
      | succ k ihk =>
        rw [csrOffset_succ _ (by omega), csrOffset_succ _ (by omega), ihk (by omega),
          length_adjFromPairs_concat]
        dsimp only
        by_cases hlt : a.val < k
        · have hne : a ≠ ⟨k, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have hlt1 : a.val < k + 1 := by omega
          rw [ite_eq_left hlt, ite_eq_right hne, ite_eq_left hlt1]; omega
        · by_cases heq : a.val = k
          · have hfin : a = ⟨k, by omega⟩ := Fin.ext heq
            have hlt1 : a.val < k + 1 := by omega
            rw [ite_eq_right hlt, ite_eq_left hfin, ite_eq_left hlt1]; omega
          · have hne : a ≠ ⟨k, by omega⟩ := fun h => heq (congrArg Fin.val h)
            have hnot1 : ¬(a.val < k + 1) := by omega
            rw [ite_eq_right hlt, ite_eq_right hne, ite_eq_right hnot1]; omega
    rw [hstep n le_rfl, ih, ite_eq_left a.isLt, List.length_append, List.length_singleton]

/-! ### `fillRange` -/

private def fillStep : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((base, val), idx) => do
    Memory.write (base + idx) val
    pure (idx + 1)

/-- Fill `len` contiguous cells starting at `base` with `val`, for `d = ((base, val), len)`. -/
def fillRange (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let _ ← iterate fillStep d.1 d.2 0
  pure ()

private theorem fillStep_realizes :
    Realizes .exact fillStep (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (d.1.1 + d.2) ∧ Fits w (d.2 + 1)) (fun _ _ => 0) := by
  unfold fillStep
  realize
  · exact h.1
  · exact h.2

/-- Exact-basis realization certificate for `fillRange`. -/
theorem fillRange_realizes :
    Realizes .exact fillRange (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => let ((base, _), len) := d; Fits w (base + len)) (fun _ _ => 0) := by
  unfold fillRange
  realize [fillStep_realizes]
  refine iterationSafe_of_stepInv _ _ w d
    (fun rem (idx : ℕ) _ => idx + rem = d.2 ∧ Fits w (d.1.1 + d.2)) ?_ ⟨Nat.zero_add _, h⟩
  intro rem idx t ⟨hsum, hfit⟩
  unfold fillStep
  rw [clientResult_bind_write, clientResult_pure]
  dsimp only
  exact ⟨⟨hfit.of_le (by omega), hfit.of_le (by omega)⟩, by omega, hfit⟩

theorem preservesAt_fillRange {a : ℕ} {base val len : ℕ}
    (hout : a < base ∨ base + len ≤ a) :
    PreservesAt a (fillRange ((base, val), len)) := fun s => by
  unfold fillRange
  rw [clientState_bind]
  refine (iterate_invariant_of fillStep (base, val)
    (fun rem (idx : ℕ) t => idx + rem = len ∧ t.mem a = s.mem a)
    (fun rem idx t ⟨hsum, hmem⟩ => by
      unfold fillStep
      rw [clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
      exact ⟨by omega, (Function.update_of_ne (by omega) _ t.mem).trans hmem⟩)
    ⟨Nat.zero_add _, rfl⟩).2

theorem fillRange_mem {base val len : ℕ} (s : Memory.State) :
    let t := (Memory.spec 0).clientState s (fillRange ((base, val), len))
    t.frontier = s.frontier ∧
    (∀ i, i < len → t.mem (base + i) = val) ∧
    (∀ a, a < base ∨ base + len ≤ a → t.mem a = s.mem a) := by
  unfold fillRange
  dsimp only
  rw [clientState_bind, clientState_pure]
  have hinv := iterate_invariant_of fillStep (base, val)
    (fun rem (idx : ℕ) t => idx + rem = len ∧ t.frontier = s.frontier ∧
      (∀ i, i < idx → t.mem (base + i) = val) ∧
      (∀ a, a < base ∨ base + idx ≤ a → t.mem a = s.mem a))
    (fun rem idx t ⟨hsum, hfr, hfill, hout⟩ => by
      unfold fillStep
      rw [clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
      dsimp only
      refine ⟨by omega, hfr, fun i hi => ?_, fun a ha => ?_⟩
      · rcases eq_or_ne i idx with rfl | hne
        · exact Function.update_self _ _ _
        · rw [Function.update_of_ne (by omega)]; exact hfill i (by omega)
      · rw [Function.update_of_ne (by omega)]; exact hout a (by omega))
    (n := len) (a := 0) (s := s)
    ⟨Nat.zero_add _, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl⟩
  exact ⟨hinv.2.1, fun i hi => hinv.2.2.1 i (by omega), fun a ha => hinv.2.2.2 a (by omega)⟩

theorem validHistory_fillRange {w base val len : ℕ} {s : Memory.State}
    (hfr : base + len ≤ s.frontier) (hval : Fits w val) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (fillRange ((base, val), len))) := by
  unfold fillRange
  refine validHistory_bind_step (validHistory_iterate_nat (Inv := fun t => base + len ≤ t.frontier)
    len 0 (fun i hi t ht => ⟨validHistory_write_bind (by omega) hval (validHistory_pure _ _ _),
      by unfold fillStep; simp only [client_simps]⟩) hfr) (validHistory_pure _ _ _)

theorem memoryCost_fillRange (base val len : ℕ) (s : Memory.State) :
    memoryCost (fillRange ((base, val), len)) s ≤ len := by
  unfold fillRange
  have hit := memoryCost_iterate_le_of fillStep 1 (base, val)
    (fun _ _ => by
      unfold fillStep
      exact le_trans (memoryCost_write_bind_le fun _ t => (memoryCost_pure _ t).le) (by omega))
    len 0 s
  exact le_trans (memoryCost_bind_le hit fun _ t => (memoryCost_pure () t).le) (by omega)

/-! ### `copyRange` -/

private def copyStep : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((src, dst), idx) => do
    let v ← Memory.read (src + idx)
    Memory.write (dst + idx) v
    pure (idx + 1)

/-- Copy `len` contiguous words from `src` to `dst`, for `d = ((src, dst), len)`. -/
def copyRange (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let _ ← iterate copyStep d.1 d.2 0
  pure ()

private theorem copyStep_realizes :
    Realizes .exact copyStep (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (d.1.1 + d.2) ∧ Fits w (d.1.2 + d.2) ∧ Fits w (d.2 + 1))
      (fun _ _ => 0) := by
  unfold copyStep
  realize
  · exact h.1
  · exact h.2.1
  · exact h.2.2

/-- Exact-basis realization certificate for `copyRange`. -/
theorem copyRange_realizes :
    Realizes .exact copyRange (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => let ((src, dst), len) := d; Fits w (src + len) ∧ Fits w (dst + len))
      (fun _ _ => 0) := by
  unfold copyRange
  realize [copyStep_realizes]
  refine iterationSafe_of_stepInv _ _ w d
    (fun rem (idx : ℕ) _ => idx + rem = d.2 ∧ Fits w (d.1.1 + d.2) ∧ Fits w (d.1.2 + d.2))
    ?_ ⟨Nat.zero_add _, h.1, h.2⟩
  intro rem idx t ⟨hsum, h1, h2⟩
  unfold copyStep
  rw [clientResult_bind_read, clientResult_bind_write, clientResult_pure]
  dsimp only
  exact ⟨⟨h1.of_le (by omega), h2.of_le (by omega), h1.of_le (by omega)⟩, by omega, h1, h2⟩

theorem copyRange_mem {src dst len : ℕ} (hdisj : src + len ≤ dst ∨ dst + len ≤ src)
    (s : Memory.State) :
    let t := (Memory.spec 0).clientState s (copyRange ((src, dst), len))
    t.frontier = s.frontier ∧
    (∀ i, i < len → t.mem (dst + i) = s.mem (src + i)) ∧
    (∀ a, a < dst ∨ dst + len ≤ a → t.mem a = s.mem a) := by
  unfold copyRange
  dsimp only
  rw [clientState_bind, clientState_pure]
  have hinv := iterate_invariant_of copyStep (src, dst)
    (fun rem (idx : ℕ) t => idx + rem = len ∧ t.frontier = s.frontier ∧
      (∀ i, i < idx → t.mem (dst + i) = s.mem (src + i)) ∧
      (∀ a, a < dst ∨ dst + idx ≤ a → t.mem a = s.mem a))
    (fun rem idx t ⟨hsum, hfr, hcp, hout⟩ => by
      unfold copyStep
      rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_write,
        clientState_bind_write, clientResult_pure, clientState_pure]
      dsimp only
      have hsrc_eq : t.mem (src + idx) = s.mem (src + idx) := hout (src + idx) (by omega)
      refine ⟨by omega, hfr, fun i hi => ?_, fun a ha => ?_⟩
      · rcases eq_or_ne i idx with rfl | hne
        · rw [Function.update_self, hsrc_eq]
        · rw [Function.update_of_ne (by omega)]; exact hcp i (by omega)
      · rw [Function.update_of_ne (by omega)]; exact hout a (by omega))
    (n := len) (a := 0) (s := s)
    ⟨Nat.zero_add _, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl⟩
  exact ⟨hinv.2.1, fun i hi => hinv.2.2.1 i (by omega), fun a ha => hinv.2.2.2 a (by omega)⟩

theorem validHistory_copyRange {w src dst len : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hsrc : src + len ≤ s.frontier) (hdst : dst + len ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (copyRange ((src, dst), len))) := by
  unfold copyRange
  refine validHistory_bind_step (validHistory_iterate_nat
    (Inv := fun t => Memory.WellFormed w t ∧ src + len ≤ t.frontier ∧ dst + len ≤ t.frontier)
    len 0 (fun i hi t ⟨htwf, ht1, ht2⟩ => by
      refine ⟨validHistory_read_bind (by omega)
        (validHistory_write_bind (by omega) (htwf.mem_fits _) (validHistory_pure _ _ _)),
        by unfold copyStep; simp only [client_simps]⟩)
    ⟨hwf, hsrc, hdst⟩) (validHistory_pure _ _ _)

theorem memoryCost_copyRange (src dst len : ℕ) (s : Memory.State) :
    memoryCost (copyRange ((src, dst), len)) s ≤ 2 * len := by
  unfold copyRange
  have hit := memoryCost_iterate_le_of copyStep 2 (src, dst)
    (fun _ _ => by
      unfold copyStep
      exact le_trans (memoryCost_read_bind_le fun _ _ =>
        memoryCost_write_bind_le fun _ t => (memoryCost_pure _ t).le) (by omega))
    len 0 s
  exact le_trans (memoryCost_bind_le hit fun _ t => (memoryCost_pure () t).le) (by omega)

/-! ### `prefixSum`: exclusive prefix sum `off[0] = 0`, `off[i+1] = off[i] + cnt[i]` -/

private def prefixSumStep : (ℕ × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((cntBase, offBase), (idx, acc)) => do
    let c ← Memory.read (cntBase + idx)
    let acc' := acc + c
    Memory.write (offBase + idx + 1) acc'
    pure (idx + 1, acc')

/-- Compute exclusive prefix sums of `cnt[0..n-1]` into `off[0..n]`, returning `off[n]`,
for `d = ((cntBase, offBase), n)`. -/
def prefixSum (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  Memory.write d.1.2 0
  let res ← iterate prefixSumStep d.1 d.2 (0, 0)
  pure res.2

private theorem prefixSumStep_realizes :
    Realizes .exact prefixSumStep (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s =>
        Fits w (d.1.1 + d.2.1) ∧
        Fits w (d.1.2 + d.2.1 + 1) ∧
        Fits w (d.2.2 + s.mem (d.1.1 + d.2.1)) ∧
        Fits w (d.2.1 + 1))
      (fun _ _ => 0) := by
  unfold prefixSumStep
  realize
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

theorem prefixSum_realizes :
    Realizes .exact prefixSum (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s =>
        let ((cntBase, offBase), n) := d
        (cntBase + n ≤ offBase ∨ offBase + n + 1 ≤ cntBase) ∧
        Fits w (cntBase + n) ∧ Fits w (offBase + n + 1) ∧
        Fits w (((List.range n).map fun i => s.mem (cntBase + i)).sum))
      (fun _ _ => 0) := by
  unfold prefixSum
  realize [prefixSumStep_realizes]
  rcases d with ⟨⟨cntBase, offBase⟩, n⟩
  dsimp only at h ⊢
  obtain ⟨hdisj, hfc, hfo, hfs⟩ := h
  set s1 : Memory.State := ⟨Function.update s.mem offBase 0, s.frontier⟩
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem (st : ℕ × ℕ) t =>
      st.1 + rem = n ∧
      st.2 = ((List.range st.1).map fun i => s.mem (cntBase + i)).sum ∧
      (∀ i, i < n → t.mem (cntBase + i) = s.mem (cntBase + i)))
    ?_ (n := n) (a := (0, 0)) (s := s1)
    ⟨Nat.zero_add _, rfl, fun i hi => Function.update_of_ne (by omega) _ _⟩
  intro rem ⟨idx, acc⟩ t ⟨hsum, hacc, hcnt⟩
  unfold prefixSumStep
  rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_write,
    clientState_bind_write, clientResult_pure, clientState_pure]
  dsimp only at hsum hacc ⊢
  have hle_sum : acc + t.mem (cntBase + idx) ≤
      ((List.range n).map fun i => s.mem (cntBase + i)).sum := by
    rw [hacc, hcnt idx (by omega)]
    have hsplit : List.range n = List.range (idx + 1) ++
        (List.range (n - (idx + 1))).map ((idx + 1) + ·) := by
      conv_lhs => rw [show n = (idx + 1) + (n - (idx + 1)) by omega]
      exact List.range_add
    rw [hsplit, List.map_append, List.sum_append, List.range_succ, List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton]
    omega
  refine ⟨⟨hfc.of_le (by omega), hfo.of_le (by omega), hfs.of_le hle_sum, hfc.of_le (by omega)⟩,
    by omega, ?_, fun i hi => ?_⟩
  · rw [hacc, hcnt idx (by omega), List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]
  · rw [Function.update_of_ne (by omega)]; exact hcnt i hi

theorem prefixSum_spec {cntBase offBase n : ℕ}
    (hdisj : cntBase + n ≤ offBase ∨ offBase + n + 1 ≤ cntBase) (s : Memory.State) :
    let t := (Memory.spec 0).clientState s (prefixSum ((cntBase, offBase), n))
    let tot := (Memory.spec 0).clientResult s (prefixSum ((cntBase, offBase), n))
    t.frontier = s.frontier ∧
    tot = ((List.range n).map fun i => s.mem (cntBase + i)).sum ∧
    (∀ i, i ≤ n → t.mem (offBase + i) =
      ((List.range i).map fun j => s.mem (cntBase + j)).sum) ∧
    (∀ a, a < offBase ∨ offBase + n + 1 ≤ a → t.mem a = s.mem a) := by
  unfold prefixSum
  dsimp only
  rw [clientState_bind_write, clientResult_bind_write, clientState_bind, clientResult_bind,
    clientState_pure, clientResult_pure]
  set s1 : Memory.State := ⟨Function.update s.mem offBase 0, s.frontier⟩
  have hinv := iterate_invariant_of prefixSumStep (cntBase, offBase)
    (fun rem (st : ℕ × ℕ) t =>
      st.1 + rem = n ∧ t.frontier = s.frontier ∧
      st.2 = ((List.range st.1).map fun j => s.mem (cntBase + j)).sum ∧
      (∀ i, i ≤ st.1 → t.mem (offBase + i) =
        ((List.range i).map fun j => s.mem (cntBase + j)).sum) ∧
      (∀ a, a < offBase ∨ offBase + st.1 + 1 ≤ a → t.mem a = s.mem a))
    (fun rem ⟨idx, acc⟩ t ⟨hsum, hfr, hacc, hoff, hout⟩ => by
      unfold prefixSumStep
      rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_write,
        clientState_bind_write, clientResult_pure, clientState_pure]
      dsimp only at hsum hacc hoff hout ⊢
      have hcnt : t.mem (cntBase + idx) = s.mem (cntBase + idx) := hout (cntBase + idx) (by omega)
      have hacc' : acc + t.mem (cntBase + idx) =
          ((List.range (idx + 1)).map fun j => s.mem (cntBase + j)).sum := by
        rw [hacc, hcnt, List.range_succ, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton]
      refine ⟨by omega, hfr, hacc', fun i hi => ?_, fun a ha => ?_⟩
      · rcases eq_or_ne i (idx + 1) with rfl | hne
        · rw [← Nat.add_assoc, Function.update_self, hacc']
        · rw [Function.update_of_ne (by omega)]; exact hoff i (by omega)
      · rw [Function.update_of_ne (by omega)]; exact hout a (by omega))
    (n := n) (a := (0, 0)) (s := s1)
    ⟨Nat.zero_add _, rfl, rfl,
      fun i hi => by
        have hi0 : i = 0 := by omega
        subst hi0; simp [s1],
      fun a ha => Function.update_of_ne (by omega) _ _⟩
  have hidx : ((Memory.spec 0).clientResult s1
      (iterate prefixSumStep (cntBase, offBase) n (0, 0))).1 = n := by omega
  refine ⟨hinv.2.1, ?_, ?_, ?_⟩
  · rw [hinv.2.2.1, hidx]
  · intro i hi; exact hinv.2.2.2.1 i (by omega)
  · intro a ha; exact hinv.2.2.2.2 a (by omega)

theorem validHistory_prefixSum {w cntBase offBase n : ℕ} {s : Memory.State}
    (hdisj : cntBase + n ≤ offBase ∨ offBase + n + 1 ≤ cntBase)
    (hcnt : cntBase + n ≤ s.frontier) (hoff : offBase + n + 1 ≤ s.frontier)
    (hfs : Fits w (((List.range n).map fun i => s.mem (cntBase + i)).sum)) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (prefixSum ((cntBase, offBase), n))) := by
  unfold prefixSum
  dsimp only
  refine validHistory_write_bind (by omega) (fits_zero w) ?_
  set s1 : Memory.State := ⟨Function.update s.mem offBase 0, s.frontier⟩
  have hiter : (Memory.spec w).ValidHistory s1
      ((Memory.spec w).clientHistory s1 (iterate prefixSumStep (cntBase, offBase) n (0, 0))) := by
    have hgo : ∀ (rem idx acc : ℕ) (t : Memory.State),
        idx + rem = n → t.frontier = s.frontier →
        acc = ((List.range idx).map fun j => s.mem (cntBase + j)).sum →
        (∀ i, i < n → t.mem (cntBase + i) = s.mem (cntBase + i)) →
        (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t
            (iterate prefixSumStep (cntBase, offBase) rem (idx, acc))) := by
      intro rem
      induction rem with
      | zero => intro _ _ _ _ _ _ _; exact validHistory_pure _ _ _
      | succ rem ih =>
        intro idx acc t hsum hfr hacc hcm
        have hle : acc + t.mem (cntBase + idx) ≤
            ((List.range n).map fun i => s.mem (cntBase + i)).sum := by
          rw [hacc, hcm idx (by omega)]
          have hsplit : List.range n = List.range (idx + 1) ++
              (List.range (n - (idx + 1))).map ((idx + 1) + ·) := by
            conv_lhs => rw [show n = (idx + 1) + (n - (idx + 1)) by omega]
            exact List.range_add
          rw [hsplit, List.map_append, List.sum_append, List.range_succ, List.map_append,
            List.sum_append, List.map_singleton, List.sum_singleton]
          omega
        refine validHistory_bind_step ?_ ?_
        · exact validHistory_read_bind (by omega)
            (validHistory_write_bind (by omega) (hfs.of_le hle) (validHistory_pure _ _ _))
        · unfold prefixSumStep
          rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_write,
            clientState_bind_write, clientResult_pure, clientState_pure]
          exact ih (idx + 1) (acc + t.mem (cntBase + idx)) _ (by omega) hfr
            (by rw [hacc, hcm idx (by omega), List.range_succ, List.map_append, List.sum_append,
              List.map_singleton, List.sum_singleton])
            (fun i hi => by dsimp only; rw [Function.update_of_ne (by omega)]; exact hcm i hi)
    exact hgo n 0 0 s1 (Nat.zero_add _) rfl rfl (fun i hi => Function.update_of_ne (by omega) _ _)
  exact validHistory_bind_step hiter (validHistory_pure _ _ _)

theorem memoryCost_prefixSum (cntBase offBase n : ℕ) (s : Memory.State) :
    memoryCost (prefixSum ((cntBase, offBase), n)) s ≤ 2 * n + 1 := by
  unfold prefixSum
  refine memoryCost_write_bind_le fun _ t1 => ?_
  have hit := memoryCost_iterate_le_of prefixSumStep 2 (cntBase, offBase)
    (fun _ _ => by
      unfold prefixSumStep
      exact le_trans (memoryCost_read_bind_le fun _ _ =>
        memoryCost_write_bind_le fun _ t => (memoryCost_pure _ t).le) (by omega))
    n (0, 0) t1
  exact le_trans (memoryCost_bind_le hit fun _ t => (memoryCost_pure _ t).le) (by omega)

/-! ### `buildCSRFromPairs`: linear-time counting-sort CSR builder -/

private def countPairsStep : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((pairBase, cntBase), k) => do
    let u ← Memory.read (pairBase + k + k)
    let c ← Memory.read (cntBase + u)
    Memory.write (cntBase + u) (c + 1)
    pure (k + 1)

private def scatterPairsStep : ((ℕ × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((pairBase, curBase), edgeBase), k) => do
    let u ← Memory.read (pairBase + k + k)
    let v ← Memory.read (pairBase + k + k + 1)
    let pos ← Memory.read (curBase + u)
    Memory.write (edgeBase + pos) v
    Memory.write (curBase + u) (pos + 1)
    pure (k + 1)

/-- Build a CSR representation `(offBase, edgeBase)` of `adjFromPairs n edges` from `m` flat pairs
at `pairBase`, using scratch array `cntBase` of size `n`:
argument `d = (((pairBase, cntBase), (offBase, edgeBase)), (n, m))`. -/
def buildCSRFromPairs (d : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) : Memory.Prog Unit := do
  let (((pairBase, cntBase), (offBase, edgeBase)), (n, m)) := d
  fillRange ((cntBase, 0), n)
  let _ ← iterate countPairsStep (pairBase, cntBase) m 0
  let _ ← prefixSum ((cntBase, offBase), n)
  copyRange ((offBase, cntBase), n)
  let _ ← iterate scatterPairsStep ((pairBase, cntBase), edgeBase) m 0
  pure ()

private theorem countPairsStep_realizes :
    Realizes .exact countPairsStep (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s =>
        Fits w (d.1.1 + d.2 + d.2) ∧
        Fits w (d.1.2 + s.mem (d.1.1 + d.2 + d.2)) ∧
        Fits w (s.mem (d.1.2 + s.mem (d.1.1 + d.2 + d.2)) + 1) ∧
        Fits w (d.2 + 1))
      (fun _ _ => 0) := by
  unfold countPairsStep
  realize
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

private theorem scatterPairsStep_realizes :
    Realizes .exact scatterPairsStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s =>
        let u := s.mem (d.1.1.1 + d.2 + d.2)
        let pos := s.mem (d.1.1.2 + u)
        Fits w (d.1.1.1 + d.2 + d.2 + 1) ∧
        Fits w (d.1.1.2 + u) ∧
        Fits w (d.1.2 + pos) ∧
        Fits w (pos + 1) ∧
        Fits w (d.2 + 1))
      (fun _ _ => 0) := by
  unfold scatterPairsStep
  realize
  · rcases d with ⟨⟨⟨pB, cB⟩, eB⟩, k⟩; dsimp only at h ⊢; exact h.1.of_le (by omega)
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2

/-- Disjointness of the four buffers used by `buildCSRFromPairs`. -/
@[expose] def BuildCSRLayout (pairBase cntBase offBase edgeBase n m : ℕ) : Prop :=
  (pairBase + 2 * m ≤ cntBase ∨ cntBase + n ≤ pairBase) ∧
  (pairBase + 2 * m ≤ offBase ∨ offBase + n + 1 ≤ pairBase) ∧
  (pairBase + 2 * m ≤ edgeBase ∨ edgeBase + m ≤ pairBase) ∧
  (cntBase + n ≤ offBase ∨ offBase + n + 1 ≤ cntBase) ∧
  (cntBase + n ≤ edgeBase ∨ edgeBase + m ≤ cntBase) ∧
  (offBase + n + 1 ≤ edgeBase ∨ edgeBase + m ≤ offBase)

private theorem countPairs_spec {n : ℕ} (edges : List (Fin n × Fin n))
    {pairBase cntBase : ℕ} (hdisj : pairBase + 2 * edges.length ≤ cntBase ∨ cntBase + n ≤ pairBase)
    {s : Memory.State} (hpairs : PairsAt edges pairBase s.mem)
    (hzero : ∀ i, i < n → s.mem (cntBase + i) = 0) :
    let t := (Memory.spec 0).clientState s
      (iterate countPairsStep (pairBase, cntBase) edges.length 0)
    t.frontier = s.frontier ∧
    (∀ u : Fin n, t.mem (cntBase + u.val) = (adjFromPairs n edges u).length) ∧
    (∀ a, a < cntBase ∨ cntBase + n ≤ a → t.mem a = s.mem a) := by
  have hinv := iterate_invariant_of countPairsStep (pairBase, cntBase)
    (fun rem (k : ℕ) t =>
      k + rem = edges.length ∧ t.frontier = s.frontier ∧
      (∀ u : Fin n, t.mem (cntBase + u.val) = (adjFromPairs n (edges.take k) u).length) ∧
      (∀ a, a < cntBase ∨ cntBase + n ≤ a → t.mem a = s.mem a))
    (fun rem k t ⟨hsum, hfr, hcnt, hout⟩ => by
      unfold countPairsStep
      rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
        clientState_bind_read, clientResult_bind_write, clientState_bind_write,
        clientResult_pure, clientState_pure]
      dsimp only
      have hk : k < edges.length := by omega
      have hu_mem : t.mem (pairBase + k + k) = (edges[k]).1.val :=
        (hout _ (by omega)).trans (hpairs k hk).1
      set ek := edges[k]
      have htake : edges.take (k + 1) = edges.take k ++ [ek] := List.take_succ_eq_append_getElem hk
      refine ⟨by omega, hfr, fun u => ?_, fun a ha => ?_⟩
      · rw [htake, length_adjFromPairs_concat, hu_mem]
        rcases eq_or_ne ek.1 u with heq | hne
        · rw [heq, Function.update_self, hcnt u, ite_eq_left rfl]
        · have hval : cntBase + u.val ≠ cntBase + ek.1.val := fun h => hne (Fin.ext (by omega))
          rw [Function.update_of_ne hval, hcnt u, ite_eq_right hne, Nat.add_zero]
      · rw [hu_mem, Function.update_of_ne (by have := ek.1.isLt; omega)]
        exact hout a ha)
    (n := edges.length) (a := 0) (s := s)
    ⟨Nat.zero_add _, rfl, fun u => by simp [adjFromPairs_nil, hzero u.val u.isLt], fun _ _ => rfl⟩
  have hk_end : ((Memory.spec 0).clientResult s
      (iterate countPairsStep (pairBase, cntBase) edges.length 0)) = edges.length := by omega
  refine ⟨hinv.2.1, fun u => ?_, hinv.2.2.2⟩
  have h := hinv.2.2.1 u
  rwa [hk_end, List.take_length] at h

private theorem list_sum_adjFromPairs {n : ℕ} (edges : List (Fin n × Fin n)) (i : ℕ) (hi : i ≤ n) :
    ((List.range i).map fun j =>
      if h : j < n then (adjFromPairs n edges ⟨j, h⟩).length else 0).sum =
      csrOffset (adjFromPairs n edges) i := by
  induction i with
  | zero => exact (csrOffset_zero _).symm
  | succ i ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih (by omega), csrOffset_succ _ (by omega), dite_eq_left (by omega)]

private theorem sum_range_mem_eq_csrOffset {n cntBase : ℕ} {mem : ℕ → ℕ}
    (edges : List (Fin n × Fin n))
    (hcnt : ∀ u : Fin n, mem (cntBase + u.val) = (adjFromPairs n edges u).length)
    (i : ℕ) (hi : i ≤ n) :
    ((List.range i).map fun j => mem (cntBase + j)).sum =
      csrOffset (adjFromPairs n edges) i := by
  rw [← list_sum_adjFromPairs edges i hi]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  have hjlt : j < n := by simp only [List.mem_range] at hj; omega
  rw [dite_eq_left hjlt]
  exact hcnt ⟨j, hjlt⟩

private theorem scatter_cursor_lt {n : ℕ} (edges : List (Fin n × Fin n))
    {k : ℕ} (hk : k < edges.length) :
    let adj := adjFromPairs n edges
    let ek := edges[k]'hk
    (adjFromPairs n (edges.take k) ek.1).length < (adj ek.1).length ∧
    csrOffset adj ek.1.val + (adjFromPairs n (edges.take k) ek.1).length < edges.length := by
  dsimp only
  set adj := adjFromPairs n edges
  set ek := edges[k]'hk
  have htot : csrOffset adj n = edges.length := csrOffset_adjFromPairs_full edges
  have hlen_le : (adjFromPairs n (edges.take k) ek.1).length < (adj ek.1).length := by
    have hdrop : edges = edges.take k ++ ek :: edges.drop (k + 1) := by
      conv_lhs => rw [← List.take_append_drop k edges]
      rw [List.drop_eq_getElem_cons hk]
    have hlen : (adj ek.1).length =
        (adjFromPairs n (edges.take k) ek.1).length + 1 +
          (adjFromPairs n (edges.drop (k + 1)) ek.1).length := by
      dsimp only [adj, adjFromPairs]; conv_lhs => rw [hdrop]
      simp [List.filter_append, List.map_append]; omega
    omega
  refine ⟨hlen_le, ?_⟩
  have h1 := csrOffset_mono adj (by omega : ek.1.val + 1 ≤ n)
  rw [csrOffset_succ adj ek.1.isLt, Fin.eta, htot] at h1; omega

private theorem scatterPairs_spec {n : ℕ} (edges : List (Fin n × Fin n))
    {pairBase curBase edgeBase : ℕ}
    (hdp : pairBase + 2 * edges.length ≤ curBase ∨ curBase + n ≤ pairBase)
    (hde : pairBase + 2 * edges.length ≤ edgeBase ∨ edgeBase + edges.length ≤ pairBase)
    (hce : curBase + n ≤ edgeBase ∨ edgeBase + edges.length ≤ curBase)
    {s : Memory.State} (hpairs : PairsAt edges pairBase s.mem)
    (hcur : ∀ u : Fin n, s.mem (curBase + u.val) = csrOffset (adjFromPairs n edges) u.val) :
    let t := (Memory.spec 0).clientState s
      (iterate scatterPairsStep ((pairBase, curBase), edgeBase) edges.length 0)
    t.frontier = s.frontier ∧
    (∀ u : Fin n, ∀ j (hj : j < (adjFromPairs n edges u).length),
      t.mem (edgeBase + csrOffset (adjFromPairs n edges) u.val + j) =
        ((adjFromPairs n edges u)[j]).val) ∧
    (∀ a, (a < curBase ∨ curBase + n ≤ a) → (a < edgeBase ∨ edgeBase + edges.length ≤ a) →
      t.mem a = s.mem a) := by
  set adj := adjFromPairs n edges
  have htot : csrOffset adj n = edges.length := csrOffset_adjFromPairs_full edges
  have hinv := iterate_invariant_of scatterPairsStep ((pairBase, curBase), edgeBase)
    (fun rem (k : ℕ) t =>
      k + rem = edges.length ∧ t.frontier = s.frontier ∧
      (∀ u : Fin n, t.mem (curBase + u.val) =
        csrOffset adj u.val + (adjFromPairs n (edges.take k) u).length) ∧
      (∀ u : Fin n, ∀ j (hj : j < (adjFromPairs n (edges.take k) u).length),
        t.mem (edgeBase + csrOffset adj u.val + j) =
          ((adjFromPairs n (edges.take k) u)[j]).val) ∧
      (∀ a, (a < curBase ∨ curBase + n ≤ a) → (a < edgeBase ∨ edgeBase + edges.length ≤ a) →
        t.mem a = s.mem a))
    (fun rem k t ⟨hsum, hfr, hcur_k, hedge_k, hout⟩ => by
      unfold scatterPairsStep
      rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
        clientState_bind_read, clientResult_bind_read, clientState_bind_read,
        clientResult_bind_write, clientState_bind_write, clientResult_bind_write,
        clientState_bind_write, clientResult_pure, clientState_pure]
      dsimp only
      have hk : k < edges.length := by omega
      have hu_mem : t.mem (pairBase + k + k) = (edges[k]).1.val :=
        (hout _ (by omega) (by omega)).trans (hpairs k hk).1
      have hv_mem : t.mem (pairBase + k + k + 1) = (edges[k]).2.val :=
        (hout _ (by omega) (by omega)).trans (hpairs k hk).2
      set ek := edges[k]
      have htake : edges.take (k + 1) = edges.take k ++ [ek] := List.take_succ_eq_append_getElem hk
      have hpos : t.mem (curBase + ek.1.val) =
          csrOffset adj ek.1.val + (adjFromPairs n (edges.take k) ek.1).length := hcur_k ek.1
      obtain ⟨hlen_le, hpos_lt⟩ := scatter_cursor_lt edges hk
      change (adjFromPairs n (edges.take k) ek.1).length < (adj ek.1).length at hlen_le
      change csrOffset adj ek.1.val + (adjFromPairs n (edges.take k) ek.1).length < edges.length
        at hpos_lt
      refine ⟨by omega, hfr, fun u => ?_, fun u j hj => ?_, fun a hac hae => ?_⟩
      · rw [htake, length_adjFromPairs_concat, hu_mem, hpos]
        rcases eq_or_ne ek.1 u with heq | hne
        · rw [heq, Function.update_self, ite_eq_left rfl]; omega
        · have hne1 : curBase + u.val ≠ curBase + ek.1.val := fun h => hne (Fin.ext (by omega))
          have hne2 : curBase + u.val ≠ edgeBase +
              (csrOffset adj ek.1.val + (adjFromPairs n (edges.take k) ek.1).length) := by
            have := u.isLt; omega
          rw [Function.update_of_ne hne1, Function.update_of_ne hne2, hcur_k u,
            ite_eq_right hne, Nat.add_zero]
      · rw [hu_mem, hv_mem, hpos]
        have hne_cur : edgeBase + csrOffset adj u.val + j ≠ curBase + ek.1.val := by
          have h1 : csrOffset adj (u.val + 1) ≤ edges.length := by
            rw [← htot]; exact csrOffset_mono adj (by omega)
          rw [csrOffset_succ adj u.isLt, Fin.eta] at h1
          have hle_u : (adjFromPairs n (edges.take (k + 1)) u).length ≤ (adj u).length :=
            length_adjFromPairs_take_le edges (k + 1) u
          have := ek.1.isLt; omega
        rw [Function.update_of_ne hne_cur]
        rcases eq_or_ne ek.1 u with heq | hne
        · subst heq
          have hj_len : j < (adjFromPairs n (edges.take k) ek.1).length + 1 := by
            rwa [htake, length_adjFromPairs_concat, ite_eq_left rfl] at hj
          rcases eq_or_ne j (adjFromPairs n (edges.take k) ek.1).length with hjeq | hjne
          · subst hjeq
            have haddr : edgeBase + csrOffset adj ek.1.val +
                (adjFromPairs n (edges.take k) ek.1).length =
                edgeBase + (csrOffset adj ek.1.val +
                  (adjFromPairs n (edges.take k) ek.1).length) := by omega
            rw [haddr, Function.update_self]
            have hget : ((adjFromPairs n (edges.take (k + 1)) ek.1)[
                (adjFromPairs n (edges.take k) ek.1).length]'hj) = ek.2 := by
              simp [htake, adjFromPairs_concat]
            rw [hget]
          · rw [Function.update_of_ne (by omega)]
            have hget : (adjFromPairs n (edges.take (k + 1)) ek.1)[j] =
                (adjFromPairs n (edges.take k) ek.1)[j]'(by omega) := by
              simp only [htake, adjFromPairs_concat, ↓reduceIte]
              rw [List.getElem_append_left (by omega)]
            rw [hget]
            exact hedge_k ek.1 j (by omega)
        · have hj' : j < (adjFromPairs n (edges.take k) u).length := by
            rwa [htake, length_adjFromPairs_concat, ite_eq_right hne, Nat.add_zero] at hj
          have hne_addr : edgeBase + csrOffset adj u.val + j ≠
              edgeBase + (csrOffset adj ek.1.val +
                (adjFromPairs n (edges.take k) ek.1).length) := by
            rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
            · have hle_m := csrOffset_mono adj (by omega : ek.1.val + 1 ≤ u.val)
              rw [csrOffset_succ adj ek.1.isLt, Fin.eta] at hle_m; omega
            · have hle_m := csrOffset_mono adj (by omega : u.val + 1 ≤ ek.1.val)
              rw [csrOffset_succ adj u.isLt, Fin.eta] at hle_m
              have hle_u : (adjFromPairs n (edges.take k) u).length ≤ (adj u).length :=
                length_adjFromPairs_take_le edges k u
              omega
          rw [Function.update_of_ne hne_addr]
          have hget : (adjFromPairs n (edges.take (k + 1)) u)[j] =
              (adjFromPairs n (edges.take k) u)[j]'hj' := by
            simp only [htake, adjFromPairs_concat, ite_eq_right hne, List.append_nil]
          rw [hget]
          exact hedge_k u j hj'
      · rw [hu_mem, hpos, Function.update_of_ne (by have := ek.1.isLt; omega),
          Function.update_of_ne (by omega)]
        exact hout a hac hae)
    (n := edges.length) (a := 0) (s := s)
    ⟨Nat.zero_add _, rfl,
      fun u => by simp [adjFromPairs_nil, hcur u],
      fun u j hj => by simp [adjFromPairs_nil] at hj,
      fun _ _ _ => rfl⟩
  have hk_end : ((Memory.spec 0).clientResult s
      (iterate scatterPairsStep ((pairBase, curBase), edgeBase) edges.length 0)) =
      edges.length := by omega
  refine ⟨hinv.2.1, fun u j hj => ?_, hinv.2.2.2.2⟩
  have h := hinv.2.2.2.1 u j (by rwa [hk_end, List.take_length])
  simpa [hk_end, List.take_length] using h

/-- Exact-basis realization certificate for `buildCSRFromPairs`. -/
theorem buildCSRFromPairs_realizes :
    Realizes .exact buildCSRFromPairs
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w d s =>
        let (((pairBase, cntBase), (offBase, edgeBase)), (n, m)) := d
        BuildCSRLayout pairBase cntBase offBase edgeBase n m ∧
        Fits w (pairBase + 2 * m + 1) ∧ Fits w (cntBase + n) ∧
        Fits w (offBase + n + 1) ∧ Fits w (edgeBase + m) ∧
        (∃ edges : List (Fin n × Fin n), edges.length = m ∧ PairsAt edges pairBase s.mem))
      (fun _ _ => 0) := by
  unfold buildCSRFromPairs
  realize [fillRange_realizes, countPairsStep_realizes, prefixSum_realizes, copyRange_realizes,
    scatterPairsStep_realizes]
  · exact h.2.2.1
  · rcases d with ⟨⟨⟨pairBase, cntBase⟩, ⟨offBase, edgeBase⟩⟩, ⟨n, m⟩⟩
    dsimp only at h ⊢
    obtain ⟨hlay, hfp, hfc, hfo, hfe, edges, hm, hpairs⟩ := h
    subst hm
    obtain ⟨hdp, -, -, -, -, -⟩ := hlay
    set s1 := (Memory.spec 0).clientState s (fillRange ((cntBase, 0), n))
    have hs1 := fillRange_mem (base := cntBase) (val := 0) (len := n) s
    have hpairs1 : PairsAt edges pairBase s1.mem := fun k hk => by
      rw [hs1.2.2 (pairBase + k + k) (by omega), hs1.2.2 (pairBase + k + k + 1) (by omega)]
      exact hpairs k hk
    refine iterationSafe_of_stepInv _ _ w _
      (fun rem (k : ℕ) t =>
        k + rem = edges.length ∧
        (∀ u : Fin n, t.mem (cntBase + u.val) = (adjFromPairs n (edges.take k) u).length) ∧
        (∀ a, a < cntBase ∨ cntBase + n ≤ a → t.mem a = s1.mem a))
      ?_ (n := edges.length) (a := 0) (s := s1)
      ⟨Nat.zero_add _, fun u => by
        rw [List.take_zero, adjFromPairs_nil, List.length_nil]; exact hs1.2.1 u.val u.isLt,
        fun _ _ => rfl⟩
    intro rem k t ⟨hsum, hcnt, hout⟩
    dsimp only
    unfold countPairsStep
    rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
      clientState_bind_read, clientResult_bind_write, clientState_bind_write,
      clientResult_pure, clientState_pure]
    dsimp only
    have hk : k < edges.length := by omega
    have hu_mem : t.mem (pairBase + k + k) = (edges[k]).1.val :=
      (hout _ (by omega)).trans (hpairs1 k hk).1
    set ek := edges[k]
    have htake : edges.take (k + 1) = edges.take k ++ [ek] := List.take_succ_eq_append_getElem hk
    have hcnt_le : (adjFromPairs n (edges.take k) ek.1).length ≤ k := by
      have : (adjFromPairs n (edges.take k) ek.1).length ≤ (edges.take k).length := by
        dsimp only [adjFromPairs]; rw [List.length_map]; exact List.length_filter_le _ _
      simp [List.length_take] at this; omega
    refine ⟨⟨hfp.of_le (by omega), hfc.of_le (by rw [hu_mem]; have := ek.1.isLt; omega),
        hfe.of_le (by rw [hu_mem, hcnt ek.1]; omega), hfp.of_le (by omega)⟩,
      by omega, fun u => ?_, fun a ha => ?_⟩
    · rw [htake, length_adjFromPairs_concat, hu_mem]
      rcases eq_or_ne ek.1 u with heq | hne
      · rw [heq, Function.update_self, hcnt u, ite_eq_left rfl]
      · rw [Function.update_of_ne (fun h => hne (Fin.ext (by omega))), hcnt u,
          ite_eq_right hne, Nat.add_zero]
    · rw [hu_mem, Function.update_of_ne (by have := ek.1.isLt; omega)]; exact hout a ha
  · exact h.1.2.2.2.1
  · exact h.2.2.2.1
  · rcases d with ⟨⟨⟨pairBase, cntBase⟩, ⟨offBase, edgeBase⟩⟩, ⟨n, m⟩⟩
    dsimp only at h ⊢
    obtain ⟨hlay, -, -, -, hfe, edges, hm, hpairs⟩ := h
    subst hm
    obtain ⟨hdp, -, -, -, -, -⟩ := hlay
    set s1 := (Memory.spec 0).clientState s (fillRange ((cntBase, 0), n))
    have hs1 := fillRange_mem (base := cntBase) (val := 0) (len := n) s
    have hpairs1 : PairsAt edges pairBase s1.mem := fun k hk => by
      rw [hs1.2.2 (pairBase + k + k) (by omega), hs1.2.2 (pairBase + k + k + 1) (by omega)]
      exact hpairs k hk
    set s2 := (Memory.spec 0).clientState s1
      (iterate countPairsStep (pairBase, cntBase) edges.length 0)
    have hs2 := countPairs_spec edges hdp hpairs1 hs1.2.1
    have hsum : ((List.range n).map fun j => s2.mem (cntBase + j)).sum =
        csrOffset (adjFromPairs n edges) n := by
      rw [← list_sum_adjFromPairs edges n le_rfl]
      congr 1
      refine List.map_congr_left fun j hj => ?_
      have hjlt : j < n := by simp only [List.mem_range] at hj; omega
      rw [dite_eq_left hjlt]
      exact hs2.2.1 ⟨j, hjlt⟩
    change Fits w (((List.range n).map fun j => s2.mem (cntBase + j)).sum)
    rw [hsum, csrOffset_adjFromPairs_full]
    exact hfe.of_le (by omega)
  · rcases d with ⟨⟨⟨_, _⟩, ⟨offBase, _⟩⟩, ⟨n, _⟩⟩
    dsimp only at h ⊢
    exact h.2.2.2.1.of_le (by omega)
  · rcases d with ⟨⟨⟨pairBase, cntBase⟩, ⟨offBase, edgeBase⟩⟩, ⟨n, m⟩⟩
    dsimp only at h ⊢
    obtain ⟨hlay, hfp, hfc, hfo, hfe, edges, hm, hpairs⟩ := h
    subst hm
    obtain ⟨hdp, hdo, hde, hco, hce, hoe⟩ := hlay
    set s1 := (Memory.spec 0).clientState s (fillRange ((cntBase, 0), n))
    have hs1 := fillRange_mem (base := cntBase) (val := 0) (len := n) s
    have hpairs1 : PairsAt edges pairBase s1.mem := fun k hk => by
      rw [hs1.2.2 (pairBase + k + k) (by omega), hs1.2.2 (pairBase + k + k + 1) (by omega)]
      exact hpairs k hk
    set s2 := (Memory.spec 0).clientState s1
      (iterate countPairsStep (pairBase, cntBase) edges.length 0)
    have hs2 := countPairs_spec edges hdp hpairs1 hs1.2.1
    have hsum_eq : ∀ i ≤ n,
        ((List.range i).map fun j => s2.mem (cntBase + j)).sum =
          csrOffset (adjFromPairs n edges) i :=
      sum_range_mem_eq_csrOffset edges hs2.2.1
    set s3 := (Memory.spec 0).clientState s2 (prefixSum ((cntBase, offBase), n))
    have hs3 := prefixSum_spec hco s2
    set s4 := (Memory.spec 0).clientState s3 (copyRange ((offBase, cntBase), n))
    have hs4 := copyRange_mem (by omega : offBase + n ≤ cntBase ∨ cntBase + n ≤ offBase) s3
    have hpairs4 : PairsAt edges pairBase s4.mem := fun k hk => by
      have f1 := (hs4.2.2 (pairBase + k + k) (by omega)).trans
        ((hs3.2.2.2 (pairBase + k + k) (by omega)).trans (hs2.2.2 (pairBase + k + k) (by omega)))
      have f2 := (hs4.2.2 (pairBase + k + k + 1) (by omega)).trans
        ((hs3.2.2.2 (pairBase + k + k + 1) (by omega)).trans
          (hs2.2.2 (pairBase + k + k + 1) (by omega)))
      rw [f1, f2]; exact hpairs1 k hk
    have hcur4 : ∀ u : Fin n, s4.mem (cntBase + u.val) =
        csrOffset (adjFromPairs n edges) u.val := fun u => by
      rw [hs4.2.1 u.val u.isLt, hs3.2.2.1 u.val (by omega), hsum_eq u.val (by omega)]
    set adj := adjFromPairs n edges
    have htot := csrOffset_adjFromPairs_full edges
    refine iterationSafe_of_stepInv _ _ w _
      (fun rem (k : ℕ) t =>
        k + rem = edges.length ∧
        (∀ u : Fin n, t.mem (cntBase + u.val) =
          csrOffset adj u.val + (adjFromPairs n (edges.take k) u).length) ∧
        (∀ a, (a < cntBase ∨ cntBase + n ≤ a) →
          (a < edgeBase ∨ edgeBase + edges.length ≤ a) → t.mem a = s4.mem a))
      ?_ (n := edges.length) (a := 0) (s := s4)
      ⟨Nat.zero_add _, fun u => by simp [adjFromPairs_nil, hcur4 u], fun _ _ _ => rfl⟩
    intro rem k t ⟨hsum, hcur_k, hout⟩
    dsimp only
    unfold scatterPairsStep
    rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
      clientState_bind_read, clientResult_bind_read, clientState_bind_read,
      clientResult_bind_write, clientState_bind_write, clientResult_bind_write,
      clientState_bind_write, clientResult_pure, clientState_pure]
    dsimp only
    have hk : k < edges.length := by omega
    have hu_mem : t.mem (pairBase + k + k) = (edges[k]).1.val :=
      (hout _ (by omega) (by omega)).trans (hpairs4 k hk).1
    set ek := edges[k]
    have htake : edges.take (k + 1) = edges.take k ++ [ek] := List.take_succ_eq_append_getElem hk
    have hpos : t.mem (cntBase + ek.1.val) =
        csrOffset adj ek.1.val + (adjFromPairs n (edges.take k) ek.1).length := hcur_k ek.1
    obtain ⟨hlen_le, hpos_lt⟩ := scatter_cursor_lt edges hk
    change (adjFromPairs n (edges.take k) ek.1).length < (adj ek.1).length at hlen_le
    change csrOffset adj ek.1.val + (adjFromPairs n (edges.take k) ek.1).length < edges.length
      at hpos_lt
    refine ⟨⟨hfp.of_le (by omega), hfc.of_le (by rw [hu_mem]; have := ek.1.isLt; omega),
        hfe.of_le (by rw [hu_mem, hpos]; omega), hfe.of_le (by rw [hu_mem, hpos]; omega),
        hfp.of_le (by omega)⟩,
      by omega, fun u => ?_, fun a hac hae => ?_⟩
    · rw [htake, length_adjFromPairs_concat, hu_mem, hpos]
      rcases eq_or_ne ek.1 u with heq | hne
      · rw [heq, Function.update_self, ite_eq_left rfl]; omega
      · rw [Function.update_of_ne (fun h => hne (Fin.ext (by omega))),
          Function.update_of_ne (by have := u.isLt; omega), hcur_k u,
          ite_eq_right hne, Nat.add_zero]
    · rw [hu_mem, hpos, Function.update_of_ne (by have := ek.1.isLt; omega),
        Function.update_of_ne (by omega)]
      exact hout a hac hae

/-- Full functional specification of `buildCSRFromPairs`: constructs `CSRAt (adjFromPairs n edges)`
at `(offBase, edgeBase)` while preserving frontier and all cells outside `cntBase`, `offBase`,
and `edgeBase`. -/
theorem buildCSRFromPairs_spec {n : ℕ} (edges : List (Fin n × Fin n))
    {pairBase cntBase offBase edgeBase : ℕ}
    (hlay : BuildCSRLayout pairBase cntBase offBase edgeBase n edges.length)
    {s : Memory.State} (hpairs : PairsAt edges pairBase s.mem) :
    let t := (Memory.spec 0).clientState s
      (buildCSRFromPairs (((pairBase, cntBase), (offBase, edgeBase)), (n, edges.length)))
    t.frontier = s.frontier ∧
    CSRAt (adjFromPairs n edges) offBase edgeBase t.mem ∧
    (∀ a, (a < cntBase ∨ cntBase + n ≤ a) → (a < offBase ∨ offBase + n + 1 ≤ a) →
      (a < edgeBase ∨ edgeBase + edges.length ≤ a) → t.mem a = s.mem a) := by
  obtain ⟨hdp, hdo, hde, hco, hce, hoe⟩ := hlay
  unfold buildCSRFromPairs
  dsimp only
  simp only [client_simps]
  set s1 := (Memory.spec 0).clientState s (fillRange ((cntBase, 0), n))
  have hs1 := fillRange_mem (base := cntBase) (val := 0) (len := n) s
  have hpairs1 : PairsAt edges pairBase s1.mem := fun k hk => by
    rw [hs1.2.2 (pairBase + k + k) (by omega), hs1.2.2 (pairBase + k + k + 1) (by omega)]
    exact hpairs k hk
  set s2 := (Memory.spec 0).clientState s1
    (iterate countPairsStep (pairBase, cntBase) edges.length 0)
  have hs2 := countPairs_spec edges hdp hpairs1 hs1.2.1
  have hsum_eq : ∀ i ≤ n,
      ((List.range i).map fun j => s2.mem (cntBase + j)).sum =
        csrOffset (adjFromPairs n edges) i :=
    sum_range_mem_eq_csrOffset edges hs2.2.1
  set s3 := (Memory.spec 0).clientState s2 (prefixSum ((cntBase, offBase), n))
  have hs3 := prefixSum_spec hco s2
  set s4 := (Memory.spec 0).clientState s3 (copyRange ((offBase, cntBase), n))
  have hs4 := copyRange_mem (by omega : offBase + n ≤ cntBase ∨ cntBase + n ≤ offBase) s3
  have hpairs4 : PairsAt edges pairBase s4.mem := fun k hk => by
    rw [hs4.2.2 _ (by omega), hs3.2.2.2 _ (by omega), hs2.2.2 _ (by omega),
      hs4.2.2 _ (by omega), hs3.2.2.2 _ (by omega), hs2.2.2 _ (by omega)]
    exact hpairs1 k hk
  have hcur4 : ∀ u : Fin n, s4.mem (cntBase + u.val) =
      csrOffset (adjFromPairs n edges) u.val := fun u => by
    rw [hs4.2.1 u.val u.isLt, hs3.2.2.1 u.val (by omega), hsum_eq u.val (by omega)]
  set s5 := (Memory.spec 0).clientState s4
    (iterate scatterPairsStep ((pairBase, cntBase), edgeBase) edges.length 0)
  have hs5 := scatterPairs_spec edges hdp hde hce hpairs4 hcur4
  refine ⟨hs5.1.trans (hs4.1.trans (hs3.1.trans (hs2.1.trans hs1.1))), ⟨fun u hu => ?_, hs5.2.1⟩,
    fun a hac hao hae => ?_⟩
  · rw [hs5.2.2 (offBase + u) (by omega) (by omega), hs4.2.2 (offBase + u) (by omega),
      hs3.2.2.1 u hu, hsum_eq u hu]
  · rw [hs5.2.2 a hac hae, hs4.2.2 a hac, hs3.2.2.2 a hao, hs2.2.2 a hac, hs1.2.2 a hac]

theorem validHistory_buildCSRFromPairs {w n : ℕ} (edges : List (Fin n × Fin n))
    {pairBase cntBase offBase edgeBase : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hlay : BuildCSRLayout pairBase cntBase offBase edgeBase n edges.length)
    (hpairs : PairsAt edges pairBase s.mem)
    (hfrp : pairBase + 2 * edges.length ≤ s.frontier)
    (hfrc : cntBase + n ≤ s.frontier) (hfro : offBase + n + 1 ≤ s.frontier)
    (hfre : edgeBase + edges.length ≤ s.frontier)
    (hfn : Fits w n) (hfm : Fits w edges.length) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s
        (buildCSRFromPairs (((pairBase, cntBase), (offBase, edgeBase)), (n, edges.length)))) := by
  obtain ⟨hdp, hdo, hde, hco, hce, hoe⟩ := hlay
  unfold buildCSRFromPairs
  dsimp only
  have hv1 := validHistory_fillRange (w := w) (val := 0) hfrc (fits_zero w)
  refine validHistory_bind_step hv1 ?_
  set s1 := (Memory.spec 0).clientState s (fillRange ((cntBase, 0), n))
  have hs1 := fillRange_mem (base := cntBase) (val := 0) (len := n) s
  have hwf1 : Memory.WellFormed w s1 := wellFormed_clientState hwf hv1
  have hpairs1 : PairsAt edges pairBase s1.mem := fun k hk => by
    rw [hs1.2.2 (pairBase + k + k) (by omega), hs1.2.2 (pairBase + k + k + 1) (by omega)]
    exact hpairs k hk
  have hv2 : (Memory.spec w).ValidHistory s1
      ((Memory.spec w).clientHistory s1
        (iterate countPairsStep (pairBase, cntBase) edges.length 0)) := by
    have hgo : ∀ (rem k : ℕ) (t : Memory.State),
        k + rem = edges.length → t.frontier = s.frontier →
        (∀ u : Fin n, t.mem (cntBase + u.val) = (adjFromPairs n (edges.take k) u).length) →
        (∀ a, a < cntBase ∨ cntBase + n ≤ a → t.mem a = s1.mem a) →
        (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (iterate countPairsStep (pairBase, cntBase) rem k)) := by
      intro rem
      induction rem with
      | zero => intro _ _ _ _ _ _; exact validHistory_pure _ _ _
      | succ rem ih =>
        intro k t hsum hfr hcnt hout
        have hk : k < edges.length := by omega
        have hu_mem : t.mem (pairBase + k + k) = (edges[k]).1.val :=
          (hout _ (by omega)).trans (hpairs1 k hk).1
        set ek := edges[k]
        have hcnt_le : (adjFromPairs n (edges.take k) ek.1).length ≤ k := by
          have : (adjFromPairs n (edges.take k) ek.1).length ≤ (edges.take k).length := by
            dsimp only [adjFromPairs]; rw [List.length_map]; exact List.length_filter_le _ _
          simp [List.length_take] at this; omega
        refine validHistory_bind_step ?_ ?_
        · exact validHistory_read_bind (by omega)
            (validHistory_read_bind (by rw [hu_mem]; have := ek.1.isLt; omega)
              (validHistory_write_bind (by rw [hu_mem]; have := ek.1.isLt; omega)
                (hfm.of_le (by rw [hu_mem, hcnt ek.1]; omega)) (validHistory_pure _ _ _)))
        · unfold countPairsStep
          rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
            clientState_bind_read, clientResult_bind_write, clientState_bind_write,
            clientResult_pure, clientState_pure]
          refine ih (k + 1) _ (by omega) hfr (fun u => ?_) (fun a ha => ?_)
          · dsimp only
            rw [List.take_succ_eq_append_getElem hk, length_adjFromPairs_concat, hu_mem]
            rcases eq_or_ne ek.1 u with heq | hne
            · rw [heq, Function.update_self, hcnt u, ite_eq_left rfl]
            · rw [Function.update_of_ne (fun h => hne (Fin.ext (by omega))), hcnt u,
                ite_eq_right hne, Nat.add_zero]
          · dsimp only
            rw [hu_mem, Function.update_of_ne (by have := ek.1.isLt; omega)]; exact hout a ha
    exact hgo edges.length 0 s1 (Nat.zero_add _) hs1.1
      (fun u => by
        rw [List.take_zero, adjFromPairs_nil, List.length_nil]; exact hs1.2.1 u.val u.isLt)
      (fun _ _ => rfl)
  refine validHistory_bind_step hv2 ?_
  set s2 := (Memory.spec 0).clientState s1
    (iterate countPairsStep (pairBase, cntBase) edges.length 0)
  have hs2 := countPairs_spec edges hdp hpairs1 hs1.2.1
  have hwf2 : Memory.WellFormed w s2 := wellFormed_clientState hwf1 hv2
  have hsum_eq : ∀ i ≤ n,
      ((List.range i).map fun j => s2.mem (cntBase + j)).sum =
        csrOffset (adjFromPairs n edges) i :=
    sum_range_mem_eq_csrOffset edges hs2.2.1
  have hv3 := validHistory_prefixSum (w := w) (s := s2) hco
    (by rw [hs2.1, hs1.1]; exact hfrc) (by rw [hs2.1, hs1.1]; exact hfro)
    (by rw [hsum_eq n le_rfl, csrOffset_adjFromPairs_full]; exact hfm)
  refine validHistory_bind_step hv3 ?_
  set s3 := (Memory.spec 0).clientState s2 (prefixSum ((cntBase, offBase), n))
  have hs3 := prefixSum_spec hco s2
  have hwf3 : Memory.WellFormed w s3 := wellFormed_clientState hwf2 hv3
  have hv4 := validHistory_copyRange (w := w) (src := offBase) (dst := cntBase) (len := n)
    (s := s3) hwf3
    (by rw [hs3.1, hs2.1, hs1.1]; omega) (by rw [hs3.1, hs2.1, hs1.1]; exact hfrc)
  refine validHistory_bind_step hv4 ?_
  set s4 := (Memory.spec 0).clientState s3 (copyRange ((offBase, cntBase), n))
  have hs4 := copyRange_mem (by omega : offBase + n ≤ cntBase ∨ cntBase + n ≤ offBase) s3
  have hpairs4 : PairsAt edges pairBase s4.mem := fun k hk => by
    rw [hs4.2.2 _ (by omega), hs3.2.2.2 _ (by omega), hs2.2.2 _ (by omega),
      hs4.2.2 _ (by omega), hs3.2.2.2 _ (by omega), hs2.2.2 _ (by omega)]
    exact hpairs1 k hk
  have hcur4 : ∀ u : Fin n, s4.mem (cntBase + u.val) =
      csrOffset (adjFromPairs n edges) u.val := fun u => by
    rw [hs4.2.1 u.val u.isLt, hs3.2.2.1 u.val (by omega), hsum_eq u.val (by omega)]
  set adj := adjFromPairs n edges
  have htot := csrOffset_adjFromPairs_full edges
  have hv5 : (Memory.spec w).ValidHistory s4
      ((Memory.spec w).clientHistory s4
        (iterate scatterPairsStep ((pairBase, cntBase), edgeBase) edges.length 0)) := by
    have hgo : ∀ (rem k : ℕ) (t : Memory.State),
        k + rem = edges.length → t.frontier = s.frontier →
        (∀ u : Fin n, t.mem (cntBase + u.val) =
          csrOffset adj u.val + (adjFromPairs n (edges.take k) u).length) →
        (∀ a, (a < cntBase ∨ cntBase + n ≤ a) →
          (a < edgeBase ∨ edgeBase + edges.length ≤ a) → t.mem a = s4.mem a) →
        (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t
            (iterate scatterPairsStep ((pairBase, cntBase), edgeBase) rem k)) := by
      intro rem
      induction rem with
      | zero => intro _ _ _ _ _ _; exact validHistory_pure _ _ _
      | succ rem ih =>
        intro k t hsum hfr hcur_k hout
        have hk : k < edges.length := by omega
        have hu_mem : t.mem (pairBase + k + k) = (edges[k]).1.val :=
          (hout _ (by omega) (by omega)).trans (hpairs4 k hk).1
        have hv_mem : t.mem (pairBase + k + k + 1) = (edges[k]).2.val :=
          (hout _ (by omega) (by omega)).trans (hpairs4 k hk).2
        set ek := edges[k]
        have hpos : t.mem (cntBase + ek.1.val) =
            csrOffset adj ek.1.val + (adjFromPairs n (edges.take k) ek.1).length := hcur_k ek.1
        obtain ⟨hlen_le, hpos_lt⟩ := scatter_cursor_lt edges hk
        change (adjFromPairs n (edges.take k) ek.1).length < (adj ek.1).length at hlen_le
        change csrOffset adj ek.1.val + (adjFromPairs n (edges.take k) ek.1).length < edges.length
          at hpos_lt
        refine validHistory_bind_step ?_ ?_
        · exact validHistory_read_bind (by omega)
            (validHistory_read_bind (by omega)
              (validHistory_read_bind (by rw [hu_mem]; have := ek.1.isLt; omega)
                (validHistory_write_bind (by rw [hu_mem, hpos]; omega)
                  (hfn.of_le (by rw [hv_mem]; have := ek.2.isLt; omega))
                  (validHistory_write_bind
                    (by dsimp only; rw [hu_mem]; have := ek.1.isLt; omega)
                    (hfm.of_le (by rw [hu_mem, hpos]; omega))
                    (validHistory_pure _ _ _)))))
        · unfold scatterPairsStep
          rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_read,
            clientState_bind_read, clientResult_bind_read, clientState_bind_read,
            clientResult_bind_write, clientState_bind_write, clientResult_bind_write,
            clientState_bind_write, clientResult_pure, clientState_pure]
          refine ih (k + 1) _ (by omega) hfr (fun u => ?_) (fun a hac hae => ?_)
          · dsimp only
            rw [List.take_succ_eq_append_getElem hk, length_adjFromPairs_concat, hu_mem, hpos]
            rcases eq_or_ne ek.1 u with heq | hne
            · rw [heq, Function.update_self, ite_eq_left rfl]; omega
            · rw [Function.update_of_ne (fun h => hne (Fin.ext (by omega))),
                Function.update_of_ne (by have := u.isLt; omega), hcur_k u,
                ite_eq_right hne, Nat.add_zero]
          · dsimp only
            rw [hu_mem, hpos, Function.update_of_ne (by have := ek.1.isLt; omega),
              Function.update_of_ne (by omega)]
            exact hout a hac hae
    exact hgo edges.length 0 s4 (Nat.zero_add _)
      (hs4.1.trans (hs3.1.trans (hs2.1.trans hs1.1)))
      (fun u => by simp [adjFromPairs_nil, hcur4 u]) (fun _ _ _ => rfl)
  exact validHistory_bind_step hv5 (validHistory_pure _ _ _)

theorem memoryCost_buildCSRFromPairs (pairBase cntBase offBase edgeBase n m : ℕ)
    (s : Memory.State) :
    memoryCost (buildCSRFromPairs (((pairBase, cntBase), (offBase, edgeBase)), (n, m))) s ≤
      5 * n + 8 * m + 1 := by
  unfold buildCSRFromPairs
  dsimp only
  rw [memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind']
  have h1 := memoryCost_fillRange cntBase 0 n s
  have h2 := memoryCost_iterate_le_of countPairsStep 3 (pairBase, cntBase)
    (fun _ _ => by
      unfold countPairsStep
      exact le_trans (memoryCost_read_bind_le fun _ _ =>
        memoryCost_read_bind_le fun _ _ =>
          memoryCost_write_bind_le fun _ t => (memoryCost_pure _ t).le) (by omega))
    m 0 ((Memory.spec 0).clientState s (fillRange ((cntBase, 0), n)))
  have h3 := memoryCost_prefixSum cntBase offBase n
    ((Memory.spec 0).clientState ((Memory.spec 0).clientState s (fillRange ((cntBase, 0), n)))
      (iterate countPairsStep (pairBase, cntBase) m 0))
  have h4 := memoryCost_copyRange offBase cntBase n
    ((Memory.spec 0).clientState
      ((Memory.spec 0).clientState ((Memory.spec 0).clientState s (fillRange ((cntBase, 0), n)))
        (iterate countPairsStep (pairBase, cntBase) m 0))
      (prefixSum ((cntBase, offBase), n)))
  have h5 := memoryCost_iterate_le_of scatterPairsStep 5 ((pairBase, cntBase), edgeBase)
    (fun _ _ => by
      unfold scatterPairsStep
      exact le_trans (memoryCost_read_bind_le fun _ _ =>
        memoryCost_read_bind_le fun _ _ =>
          memoryCost_read_bind_le fun _ _ =>
            memoryCost_write_bind_le fun _ _ =>
              memoryCost_write_bind_le fun _ t => (memoryCost_pure _ t).le) (by omega))
    m 0
    ((Memory.spec 0).clientState
      ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState ((Memory.spec 0).clientState s (fillRange ((cntBase, 0), n)))
          (iterate countPairsStep (pairBase, cntBase) m 0))
        (prefixSum ((cntBase, offBase), n)))
      (copyRange ((offBase, cntBase), n)))
  have h6 : memoryCost (do
      let _ ← iterate scatterPairsStep ((pairBase, cntBase), edgeBase) m 0
      pure ())
      ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState
          ((Memory.spec 0).clientState ((Memory.spec 0).clientState s (fillRange ((cntBase, 0), n)))
            (iterate countPairsStep (pairBase, cntBase) m 0))
          (prefixSum ((cntBase, offBase), n)))
        (copyRange ((offBase, cntBase), n))) ≤ 5 * m :=
    le_trans (memoryCost_bind_le h5 fun _ t => (memoryCost_pure () t).le) (by omega)
  omega

end Papers.arxiv_2605_13074
