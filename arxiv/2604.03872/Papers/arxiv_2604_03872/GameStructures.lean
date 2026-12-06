module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Gierasimczuk, Katrine B. P. Thoft,
   "Strategies in Sabotage Games: Temporal and Epistemic Perspectives", arXiv:2604.03872,
   https://arxiv.org/abs/2604.03872. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2604_03872.Defs
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Push

/-!
# Sabotage Game Structures, Plays, and Structural Labeling

Formalization of the turn-based (`S^tb`), concurrent (`S^con`), and general (`S^gen`) sabotage
game structures, maximal plays, structural labeling `L`, and Appendix Propositions 3.5 and 3.7
from *Strategies in Sabotage Games: Temporal and Epistemic Perspectives* (`arXiv:2604.03872`).

## Main definitions

- `Agent`, `ActSkip`, `TBState`: agents `{r, d}`, actions with `skip`, and turn-based states.
- `GameStructure`, `GameStructure.toLTS`: two-player concurrent game structures and their induced
  deterministic `Cslib.LTS`.
- `StateSeq`, `GameStructure.IsPlay`, `GameStructure.Plays`, `GameStructure.PlaysFrom`: finite
  and infinite maximal plays.
- `tbStruct`, `conStruct`, `genStruct`: the turn-based, concurrent, and general sabotage game
  structures `S^tb(G)`, `S^con(G)`, and `S^gen(G)`.
- `StructAtom`, `structLabel`, `reachLabel`, `tbStructLabel`, `tbReachLabel`: structural and
  reachability labelings.

## Main results

- `prop_3_5_part1`: `Plays(S^tb(G))` is a finite set of plays of finite length.
- `prop_3_5_part2`: every play of `S^con(G)` is a prefix of a play of `S^gen(G)`.
- `prop_3_5_part3_con_has_infinite`, `prop_3_5_part3_gen`,
  `prop_3_5_part3_con_infinite_of_two_edges`, `prop_3_5_part3_con_finite_counterexample`:
  infinity and infinite-play results for `S^con(G)` and `S^gen(G)`, including the sharp `|E| ≥ 2`
  condition for `Plays(S^con(G))` to be infinite and the `|E| = 1` counterexample.
- `prop_3_7_part1`, `prop_3_7_part2`: structural labeling separation at demon turns and
  label-preserving embedding of `S^tb(G)` plays into `S^gen(G)`.
-/

public section

namespace Papers.arxiv_2604_03872

/-! ### Agents, actions with skip, and turn-based states -/

/-- The two players `AG = {r, d}` in a sabotage game. -/
inductive Agent : Type
  /-- Runner `r`, attempting to traverse edges of the graph. -/
  | runner
  /-- Demon (blocker) `d`, deleting edges from the graph. -/
  | demon
  deriving DecidableEq

/-- The other agent (`r ↔ d`). -/
def Agent.other : Agent → Agent
  | .runner => .demon
  | .demon => .runner

/-- `Agent.other` on `runner`. -/
@[simp]
theorem Agent.other_runner : Agent.runner.other = .demon := by
  rw [Agent.other]

/-- `Agent.other` on `demon`. -/
@[simp]
theorem Agent.other_demon : Agent.demon.other = .runner := by
  rw [Agent.other]

/-- `Agent.other` is involutive. -/
@[simp]
theorem Agent.other_other (a : Agent) : a.other.other = a := by
  cases a <;> simp

/-- `Agent` is finite. -/
instance Agent.instFinite : Finite Agent :=
  Finite.of_equiv Bool
    { toFun := fun | false => .runner | true => .demon
      invFun := fun | .runner => false | .demon => true
      left_inv := fun | false => rfl | true => rfl
      right_inv := fun | .runner => rfl | .demon => rfl }

/-- Actions with `skip`: `Act^skip = E ∪ {skip}` over directed pairs in `V × V`. -/
inductive ActSkip (V : Type*) : Type _
  /-- The idle `skip` action. -/
  | skip : ActSkip V
  /-- An edge action `e ∈ V × V`. -/
  | edge (e : V × V) : ActSkip V
  deriving DecidableEq

/-- A turn-based sabotage game state `((E', v), a) ∈ S^tb` recording the game-state `(E', v)` and
the active agent `a ∈ {r, d}`. -/
@[ext]
structure TBState {V : Type*} (G : Digraph V) where
  /-- Underlying sabotage game-state `(E', v)`. -/
  state : GameState G
  /-- Agent whose turn it is to move. -/
  turn : Agent

/-- `TBState G` is finite whenever `V` is finite. -/
instance TBState.instFinite {V : Type*} [Finite V] {G : Digraph V} : Finite (TBState G) := by
  refine Finite.of_injective (fun t : TBState G => (t.state, t.turn)) ?_
  intro t₁ t₂ h
  rcases Prod.mk.inj h with ⟨hs, ht⟩
  exact TBState.ext hs ht

/-! ### Non-empty finite or infinite state sequences -/

/-- A non-empty finite or infinite sequence of states `λ = s⁰, s¹, ...`. -/
inductive StateSeq (S : Type*) : Type _
  /-- A finite non-empty sequence `[s⁰, ..., sⁿ]`. -/
  | fin (states : List S) (hne : states ≠ []) : StateSeq S
  /-- An infinite sequence `s⁰, s¹, s², ...`. -/
  | inf (states : ℕ → S) : StateSeq S

/-- Initial state `λ[0]` of a state sequence. -/
def StateSeq.head {S : Type*} : StateSeq S → S
  | .fin l hne => l.head hne
  | .inf f => f 0

/-- Initial state of a finite sequence. -/
@[simp]
theorem StateSeq.head_fin {S : Type*} (l : List S) (hne : l ≠ []) :
    (StateSeq.fin l hne).head = l.head hne := by
  rw [StateSeq.head]

/-- Initial state of an infinite sequence. -/
@[simp]
theorem StateSeq.head_inf {S : Type*} (f : ℕ → S) :
    (StateSeq.inf f).head = f 0 := by
  rw [StateSeq.head]

/-- Partial lookup `λ[i]` returning `some s` when `i` is in bounds and `none` otherwise. -/
def StateSeq.get? {S : Type*} : StateSeq S → ℕ → Option S
  | .fin l _, i => l[i]?
  | .inf f, i => some (f i)

/-- Lookup in a finite sequence. -/
@[simp]
theorem StateSeq.get?_fin {S : Type*} (l : List S) (hne : l ≠ []) (i : ℕ) :
    (StateSeq.fin l hne).get? i = l[i]? := by
  rw [StateSeq.get?]

/-- Lookup in an infinite sequence. -/
@[simp]
theorem StateSeq.get?_inf {S : Type*} (f : ℕ → S) (i : ℕ) :
    (StateSeq.inf f).get? i = some (f i) := by
  rw [StateSeq.get?]

/-- Index `0` is always defined and equals `some λ.head`. -/
@[simp]
theorem StateSeq.get?_zero {S : Type*} (seq : StateSeq S) :
    seq.get? 0 = some seq.head := by
  cases seq with
  | fin l hne =>
    rw [StateSeq.get?_fin, StateSeq.head_fin]
    match l, hne with
    | s :: _, _ => rfl
  | inf f =>
    rw [StateSeq.get?_inf, StateSeq.head_inf]

/-- Transition length of a state sequence in `ℕ∞` (`n` for `[s⁰, ..., sⁿ]`, `⊤` for infinite). -/
def StateSeq.len {S : Type*} : StateSeq S → ℕ∞
  | .fin l _ => ((l.length - 1 : ℕ) : ℕ∞)
  | .inf _ => ⊤

/-- Length of a finite sequence. -/
@[simp]
theorem StateSeq.len_fin {S : Type*} (l : List S) (hne : l ≠ []) :
    (StateSeq.fin l hne).len = ((l.length - 1 : ℕ) : ℕ∞) := by
  rw [StateSeq.len]

/-- Length of an infinite sequence is `⊤`. -/
@[simp]
theorem StateSeq.len_inf {S : Type*} (f : ℕ → S) :
    (StateSeq.inf f).len = ⊤ := by
  rw [StateSeq.len]

/-- A state sequence is finite. -/
def StateSeq.IsFinite {S : Type*} (seq : StateSeq S) : Prop :=
  ∃ (l : List S) (hne : l ≠ []), seq = .fin l hne

/-- A state sequence is infinite. -/
def StateSeq.IsInfinite {S : Type*} (seq : StateSeq S) : Prop :=
  ∃ f : ℕ → S, seq = .inf f

/-- Finite sequences satisfy `IsFinite`. -/
@[simp]
theorem StateSeq.isFinite_fin {S : Type*} (l : List S) (hne : l ≠ []) :
    (StateSeq.fin l hne).IsFinite :=
  ⟨l, hne, rfl⟩

/-- Infinite sequences satisfy `IsInfinite`. -/
@[simp]
theorem StateSeq.isInfinite_inf {S : Type*} (f : ℕ → S) :
    (StateSeq.inf f).IsInfinite :=
  ⟨f, rfl⟩

/-- `seq.get? i` is `some` if and only if `i ≤ seq.len`. -/
theorem StateSeq.isSome_get?_iff_le_len {S : Type*} (seq : StateSeq S) (i : ℕ) :
    (seq.get? i).isSome ↔ (i : ℕ∞) ≤ seq.len := by
  cases seq with
  | fin l hne =>
    have hpos : 0 < l.length := List.length_pos_of_ne_nil hne
    rw [StateSeq.get?_fin, StateSeq.len_fin, Nat.cast_le]
    by_cases h : i < l.length
    · simp [List.getElem?_eq_getElem h]; omega
    · simp [List.getElem?_eq_none (Nat.le_of_not_lt h)]; omega
  | inf f =>
    simp

/-- Downward closure of defined indices along a state sequence. -/
theorem StateSeq.isSome_of_isSome_le {S : Type*} (seq : StateSeq S) {i j : ℕ}
    (hij : i ≤ j) (hj : (seq.get? j).isSome) : (seq.get? i).isSome := by
  rw [StateSeq.isSome_get?_iff_le_len] at hj ⊢
  exact le_trans (Nat.cast_le.mpr hij) hj

/-- Extensionality for `StateSeq`: two sequences with identical `get?` at all indices are equal. -/
theorem StateSeq.ext_get? {S : Type*} {seq₁ seq₂ : StateSeq S}
    (h : ∀ i : ℕ, seq₁.get? i = seq₂.get? i) : seq₁ = seq₂ := by
  cases seq₁ with
  | fin l₁ hne₁ =>
    cases seq₂ with
    | fin l₂ hne₂ =>
      congr 1
      exact List.ext_getElem? (fun i => by simpa using h i)
    | inf f₂ =>
      exfalso
      have hnone := h l₁.length
      simp at hnone
  | inf f₁ =>
    cases seq₂ with
    | fin l₂ hne₂ =>
      exfalso
      have hnone := h l₂.length
      simp at hnone
    | inf f₂ =>
      congr 1
      funext i
      have hi := h i
      simp only [StateSeq.get?_inf, Option.some.injEq] at hi
      exact hi

/-- Extend a finite state sequence to an infinite sequence by repeating its last state, leaving
infinite sequences unchanged. -/
def StateSeq.extendConst {S : Type*} : StateSeq S → StateSeq S
  | .fin l hne => .inf (fun i => (l[i]?).getD (l.getLast hne))
  | .inf f => .inf f

/-- `extendConst` agrees with the original sequence at every defined index `i ≤ seq.len`. -/
theorem StateSeq.extendConst_get?_of_le {S : Type*} (seq : StateSeq S) {i : ℕ}
    (hi : (i : ℕ∞) ≤ seq.len) : seq.extendConst.get? i = seq.get? i := by
  cases seq with
  | fin l hne =>
    have hpos : 0 < l.length := List.length_pos_of_ne_nil hne
    rw [StateSeq.len_fin, Nat.cast_le] at hi
    have hlt : i < l.length := by omega
    rw [StateSeq.extendConst, StateSeq.get?_inf, StateSeq.get?_fin, List.getElem?_eq_getElem hlt]
    rfl
  | inf f =>
    rw [StateSeq.extendConst]

/-- Map a function over all states in a `StateSeq`. -/
def StateSeq.map {S T : Type*} (f : S → T) : StateSeq S → StateSeq T
  | .fin l hne => .fin (l.map f) (by simp [hne])
  | .inf g => .inf (fun i => f (g i))

/-- Lookup in a mapped sequence. -/
@[simp]
theorem StateSeq.get?_map {S T : Type*} (f : S → T) (seq : StateSeq S) (i : ℕ) :
    (seq.map f).get? i = (seq.get? i).map f := by
  cases seq with
  | fin l hne =>
    rw [StateSeq.map, StateSeq.get?_fin, StateSeq.get?_fin, List.getElem?_map]
  | inf g =>
    rw [StateSeq.map, StateSeq.get?_inf, StateSeq.get?_inf, Option.map_some]

/-- Length is preserved under `StateSeq.map`. -/
@[simp]
theorem StateSeq.len_map {S T : Type*} (f : S → T) (seq : StateSeq S) :
    (seq.map f).len = seq.len := by
  cases seq with
  | fin l hne =>
    simp [StateSeq.map]
  | inf g =>
    simp [StateSeq.map]

/-- Build a maximal state sequence starting from `s₀` along any step relation `R : S → S → Prop`. -/
theorem exists_maximal_stateSeq {S : Type*} (R : S → S → Prop) (s₀ : S) :
    ∃ seq : StateSeq S, seq.head = s₀ ∧
      (∀ i s s', seq.get? i = some s → seq.get? (i + 1) = some s' → R s s') ∧
      (∀ i s, seq.get? i = some s → seq.get? (i + 1) = none → ¬ ∃ s', R s s') := by
  classical
  let stepOpt : Option S → Option S
    | none => none
    | some u => if h : ∃ v, R u v then some h.choose else none
  let f : ℕ → Option S := Nat.rec (some s₀) (fun _ acc => stepOpt acc)
  have hf_zero : f 0 = some s₀ := rfl
  have hf_succ : ∀ n, f (n + 1) = stepOpt (f n) := fun _ => rfl
  have hf_step : ∀ n s s', f n = some s → f (n + 1) = some s' → R s s' := by
    intro n s s' hn hns
    rw [hf_succ, hn] at hns
    dsimp only [stepOpt] at hns
    split_ifs at hns with hex
    · cases hns
      exact hex.choose_spec
  have hf_stop : ∀ n s, f n = some s → f (n + 1) = none → ¬ ∃ s', R s s' := by
    intro n s hn hns
    rw [hf_succ, hn] at hns
    dsimp only [stepOpt] at hns
    split_ifs at hns with hex
    exact hex
  rcases Classical.em (∃ n, f n = none) with hfin | hfin
  · obtain ⟨m, hm_mem, hm_min⟩ := WellFounded.has_min Nat.lt_wfRel.wf { n | f n = none } hfin
    have hm_none : f m = none := hm_mem
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, hf_zero] at hm_none
      cases hm_none
    have hm_some : ∀ i < m, (f i).isSome := by
      intro i hi
      have hne : f i ≠ none := fun h => hm_min i h hi
      exact Option.isSome_iff_ne_none.mpr hne
    let l : List S := (List.range m).attach.map fun ⟨i, hi⟩ =>
      (f i).get (hm_some i (List.mem_range.mp hi))
    have hl_len : l.length = m := by simp [l]
    have hl_ne : l ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      rw [hl_len, List.length_nil] at this
      omega
    have hl_get? : ∀ i, l[i]? = if i < m then f i else none := by
      intro i
      by_cases hi : i < m
      · simp only [hi, ↓reduceIte]
        rw [List.getElem?_eq_getElem (by rw [hl_len]; exact hi)]
        simp only [l, List.getElem_map, List.getElem_attach, List.getElem_range]
        exact Option.some_get (hm_some i hi)
      · simp only [hi, ↓reduceIte]
        exact List.getElem?_eq_none (by rw [hl_len]; omega)
    refine ⟨StateSeq.fin l hl_ne, ?_, ?_, ?_⟩
    · have h0 : (StateSeq.fin l hl_ne).get? 0 = some s₀ := by
        rw [StateSeq.get?_fin, hl_get?]
        simp only [hm_pos, ↓reduceIte, hf_zero]
      rw [StateSeq.get?_zero] at h0
      exact Option.some.inj h0
    · intro i s s' hi his
      rw [StateSeq.get?_fin, hl_get?] at hi his
      split_ifs at hi with him
      split_ifs at his with hism
      exact hf_step i s s' hi his
    · intro i s hi his
      rw [StateSeq.get?_fin, hl_get?] at hi his
      split_ifs at hi with him
      split_ifs at his with hism
      · exact hf_stop i s hi his
      · have heq : i + 1 = m := by omega
        exact hf_stop i s hi (heq ▸ hm_none)
  · push Not at hfin
    have hsome : ∀ n, (f n).isSome := fun n => Option.isSome_iff_ne_none.mpr (hfin n)
    refine ⟨StateSeq.inf (fun n => (f n).get (hsome n)), ?_, ?_, ?_⟩
    · rw [StateSeq.head_inf]
      have h0 : some ((f 0).get (hsome 0)) = some s₀ := by
        rw [Option.some_get, hf_zero]
      exact Option.some.inj h0
    · intro i s s' hi his
      rw [StateSeq.get?_inf, Option.some.injEq] at hi his
      exact hf_step i s s' (by rw [← hi, Option.some_get]) (by rw [← his, Option.some_get])
    · intro i s _ his
      rw [StateSeq.get?_inf] at his
      cases his

/-! ### Concurrent game structures and `Cslib.LTS` bridge -/

/-- A two-player concurrent game structure with state space `S` and action type `Act`. -/
structure GameStructure (S : Type*) (Act : Type*) where
  /-- Available actions `act(a, s) ⊆ Act` for agent `a` at state `s`. -/
  act : Agent → S → Set Act
  /-- Deterministic transition function `δ(s, α)` on action profiles `α : Agent → Act`. -/
  step : S → (Agent → Act) → S

/-- An action profile `α : Agent → Act` is legal at state `s` if `α a ∈ act a s` for every `a`. -/
def GameStructure.IsLegalProfile {S Act : Type*} (GS : GameStructure S Act)
    (s : S) (α : Agent → Act) : Prop :=
  ∀ a : Agent, α a ∈ GS.act a s

/-- Semantic characterization of `IsLegalProfile`. -/
theorem GameStructure.isLegalProfile_iff {S Act : Type*} (GS : GameStructure S Act)
    (s : S) (α : Agent → Act) :
    GS.IsLegalProfile s α ↔ ∀ a : Agent, α a ∈ GS.act a s := by
  cases GS
  exact Iff.rfl

/-- State `s` admits at least one legal action profile. -/
def GameStructure.HasLegalMove {S Act : Type*} (GS : GameStructure S Act) (s : S) : Prop :=
  ∃ α : Agent → Act, GS.IsLegalProfile s α

/-- Semantic characterization of `HasLegalMove`. -/
theorem GameStructure.hasLegalMove_iff {S Act : Type*} (GS : GameStructure S Act) (s : S) :
    GS.HasLegalMove s ↔ ∃ α : Agent → Act, GS.IsLegalProfile s α := by
  cases GS
  exact Iff.rfl

/-- Build an action profile from runner and demon actions. -/
def mkProfile {Act : Type*} (a_r a_d : Act) : Agent → Act
  | .runner => a_r
  | .demon => a_d

/-- Runner action of `mkProfile`. -/
@[simp]
theorem mkProfile_runner {Act : Type*} (a_r a_d : Act) : mkProfile a_r a_d .runner = a_r := by
  rw [mkProfile]

/-- Demon action of `mkProfile`. -/
@[simp]
theorem mkProfile_demon {Act : Type*} (a_r a_d : Act) : mkProfile a_r a_d .demon = a_d := by
  rw [mkProfile]

/-- Induced `Cslib.LTS` of a game structure with action profiles as transition labels. -/
def GameStructure.toLTS {S Act : Type*} (GS : GameStructure S Act) :
    Cslib.LTS S (Agent → Act) where
  Tr s α s' := GS.IsLegalProfile s α ∧ GS.step s α = s'

/-- Transition characterization of `GameStructure.toLTS`. -/
theorem GameStructure.toLTS_tr_iff {S Act : Type*} (GS : GameStructure S Act)
    (s : S) (α : Agent → Act) (s' : S) :
    GS.toLTS.Tr s α s' ↔ GS.IsLegalProfile s α ∧ GS.step s α = s' := by
  cases GS
  rw [GameStructure.toLTS]

/-- The labeled transition system induced by a `GameStructure` is deterministic. -/
instance GameStructure.toLTS_deterministic {S Act : Type*} (GS : GameStructure S Act) :
    GS.toLTS.Deterministic where
  deterministic s α s₁ s₂ h₁ h₂ := by
    rw [GameStructure.toLTS_tr_iff] at h₁ h₂
    exact h₁.2.symm.trans h₂.2

/-- A maximal play `λ` in a game structure: every consecutive pair is a legal transition, and
if `λ` ends at state `s`, then `s` has no legal action profile. -/
def GameStructure.IsPlay {S Act : Type*} (GS : GameStructure S Act) (seq : StateSeq S) : Prop :=
  (∀ i s s', seq.get? i = some s → seq.get? (i + 1) = some s' →
    ∃ α, GS.IsLegalProfile s α ∧ GS.step s α = s') ∧
  (∀ i s, seq.get? i = some s → seq.get? (i + 1) = none → ¬ GS.HasLegalMove s)

/-- Semantic characterization of `GameStructure.IsPlay`. -/
theorem GameStructure.isPlay_iff {S Act : Type*} (GS : GameStructure S Act) (seq : StateSeq S) :
    GS.IsPlay seq ↔
      (∀ i s s', seq.get? i = some s → seq.get? (i + 1) = some s' →
        ∃ α, GS.IsLegalProfile s α ∧ GS.step s α = s') ∧
      (∀ i s, seq.get? i = some s → seq.get? (i + 1) = none → ¬ GS.HasLegalMove s) := by
  cases GS
  exact Iff.rfl

/-- The set `Plays(S)` of all maximal plays of a game structure. -/
def GameStructure.Plays {S Act : Type*} (GS : GameStructure S Act) : Set (StateSeq S) :=
  { seq | GS.IsPlay seq }

/-- Membership in `GS.Plays`. -/
@[simp]
theorem GameStructure.mem_plays {S Act : Type*} (GS : GameStructure S Act) (seq : StateSeq S) :
    seq ∈ GS.Plays ↔ GS.IsPlay seq := by
  cases GS
  exact Iff.rfl

/-- The set `Plays(S, s)` of all maximal plays starting at state `s`. -/
def GameStructure.PlaysFrom {S Act : Type*} (GS : GameStructure S Act) (s : S) :
    Set (StateSeq S) :=
  { seq | GS.IsPlay seq ∧ seq.head = s }

/-- Membership in `GS.PlaysFrom s`. -/
theorem GameStructure.mem_playsFrom_iff {S Act : Type*} (GS : GameStructure S Act)
    (s : S) (seq : StateSeq S) :
    seq ∈ GS.PlaysFrom s ↔ GS.IsPlay seq ∧ seq.head = s := by
  cases GS
  exact Iff.rfl

/-- Every state in a game structure admits at least one maximal play. -/
theorem GameStructure.exists_playFrom {S Act : Type*} (GS : GameStructure S Act) (s : S) :
    ∃ seq, seq ∈ GS.PlaysFrom s := by
  obtain ⟨seq, hhead, hstep, hstop⟩ :=
    exists_maximal_stateSeq (fun u v => ∃ α, GS.IsLegalProfile u α ∧ GS.step u α = v) s
  refine ⟨seq, (GS.mem_playsFrom_iff s seq).mpr ⟨(GS.isPlay_iff seq).mpr ⟨hstep, ?_⟩, hhead⟩⟩
  intro i u hu hnone hmove
  rcases (GS.hasLegalMove_iff u).mp hmove with ⟨α, hα⟩
  exact hstop i u hu hnone ⟨GS.step u α, α, hα, rfl⟩

/-! ### The three sabotage game structures: `S^tb(G)`, `S^con(G)`, and `S^gen(G)` -/

/-- Turn-based sabotage game structure `S^tb(G)` (Section 3 & Appendix Propositions 3.5, 3.7,
3.13, 3.15, 3.16). -/
def tbStruct {V : Type*} (G : Digraph V) : GameStructure (TBState G) (ActSkip V) where
  act a t :=
    match a, t.turn with
    | .runner, .runner => { x | ∃ e ∈ outEdges t.state.edges t.state.pos, x = .edge e }
    | .demon, .runner => { .skip }
    | .runner, .demon => { .skip }
    | .demon, .demon => { x | ∃ e ∈ t.state.edges, x = .edge e }
  step t α :=
    match t.turn with
    | .runner =>
      match α .runner with
      | .edge e => ⟨t.state.moveTo e.2, .demon⟩
      | .skip => ⟨t.state, .demon⟩
    | .demon =>
      match α .demon with
      | .edge e => ⟨t.state.deleteEdge e, .runner⟩
      | .skip => ⟨t.state, .runner⟩

/-- Available runner actions at a runner-turn state in `tbStruct G`. -/
theorem tbStruct_act_runner_runner_iff {V : Type*} (G : Digraph V) (s : GameState G)
    (x : ActSkip V) :
    x ∈ (tbStruct G).act .runner ⟨s, .runner⟩ ↔ ∃ e ∈ outEdges s.edges s.pos, x = .edge e := by
  cases s
  rw [tbStruct]
  rfl

/-- Available demon actions at a runner-turn state in `tbStruct G`. -/
@[simp]
theorem tbStruct_act_demon_runner_iff {V : Type*} (G : Digraph V) (s : GameState G)
    (x : ActSkip V) :
    x ∈ (tbStruct G).act .demon ⟨s, .runner⟩ ↔ x = .skip := by
  cases s
  rw [tbStruct]
  rfl

/-- Available runner actions at a demon-turn state in `tbStruct G`. -/
@[simp]
theorem tbStruct_act_runner_demon_iff {V : Type*} (G : Digraph V) (s : GameState G)
    (x : ActSkip V) :
    x ∈ (tbStruct G).act .runner ⟨s, .demon⟩ ↔ x = .skip := by
  cases s
  rw [tbStruct]
  rfl

/-- Available demon actions at a demon-turn state in `tbStruct G`. -/
theorem tbStruct_act_demon_demon_iff {V : Type*} (G : Digraph V) (s : GameState G)
    (x : ActSkip V) :
    x ∈ (tbStruct G).act .demon ⟨s, .demon⟩ ↔ ∃ e ∈ s.edges, x = .edge e := by
  cases s
  rw [tbStruct]
  rfl

/-- Legal action profiles at a runner-turn state in `tbStruct G`. -/
theorem tbStruct_isLegalProfile_runner_iff {V : Type*} (G : Digraph V)
    (s : GameState G) (α : Agent → ActSkip V) :
    (tbStruct G).IsLegalProfile ⟨s, .runner⟩ α ↔
      (∃ e ∈ outEdges s.edges s.pos, α .runner = .edge e) ∧ α .demon = .skip := by
  rw [GameStructure.isLegalProfile_iff]
  constructor
  · intro h
    exact ⟨h .runner, h .demon⟩
  · rintro ⟨hr, hd⟩ a
    cases a
    · exact hr
    · exact hd

/-- Legal action profiles at a demon-turn state in `tbStruct G`. -/
theorem tbStruct_isLegalProfile_demon_iff {V : Type*} (G : Digraph V)
    (s : GameState G) (α : Agent → ActSkip V) :
    (tbStruct G).IsLegalProfile ⟨s, .demon⟩ α ↔
      α .runner = .skip ∧ ∃ e ∈ s.edges, α .demon = .edge e := by
  rw [GameStructure.isLegalProfile_iff]
  constructor
  · intro h
    exact ⟨h .runner, h .demon⟩
  · rintro ⟨hr, hd⟩ a
    cases a
    · exact hr
    · exact hd

/-- Step of `tbStruct G` on a runner edge action. -/
@[simp]
theorem tbStruct_step_runner_edge {V : Type*} (G : Digraph V) (s : GameState G)
    (α : Agent → ActSkip V) {e : V × V} (h : α .runner = .edge e) :
    (tbStruct G).step ⟨s, .runner⟩ α = ⟨s.moveTo e.2, .demon⟩ := by
  cases s
  rw [tbStruct]
  dsimp only
  rw [h]

/-- Step of `tbStruct G` on a demon edge action. -/
@[simp]
theorem tbStruct_step_demon_edge {V : Type*} (G : Digraph V) (s : GameState G)
    (α : Agent → ActSkip V) {e : V × V} (h : α .demon = .edge e) :
    (tbStruct G).step ⟨s, .demon⟩ α = ⟨s.deleteEdge e, .runner⟩ := by
  cases s
  rw [tbStruct]
  dsimp only
  rw [h]

/-- Existence of a legal move in `tbStruct G` at a runner-turn state. -/
theorem tbStruct_hasLegalMove_runner_iff {V : Type*} (G : Digraph V) (s : GameState G) :
    (tbStruct G).HasLegalMove ⟨s, .runner⟩ ↔ HasOutgoing s.edges s.pos := by
  rw [GameStructure.hasLegalMove_iff, hasOutgoing_iff_outEdges_nonempty]
  constructor
  · rintro ⟨α, hα⟩
    rcases (tbStruct_isLegalProfile_runner_iff G s α).mp hα with ⟨⟨e, he, _⟩, _⟩
    exact ⟨e, he⟩
  · rintro ⟨e, he⟩
    refine ⟨mkProfile (.edge e) .skip, (tbStruct_isLegalProfile_runner_iff G s _).mpr ?_⟩
    exact ⟨⟨e, he, rfl⟩, rfl⟩

/-- Existence of a legal move in `tbStruct G` at a demon-turn state. -/
theorem tbStruct_hasLegalMove_demon_iff {V : Type*} (G : Digraph V) (s : GameState G) :
    (tbStruct G).HasLegalMove ⟨s, .demon⟩ ↔ s.edges.Nonempty := by
  rw [GameStructure.hasLegalMove_iff]
  constructor
  · rintro ⟨α, hα⟩
    rcases (tbStruct_isLegalProfile_demon_iff G s α).mp hα with ⟨_, e, he, _⟩
    exact ⟨e, he⟩
  · rintro ⟨e, he⟩
    refine ⟨mkProfile .skip (.edge e), (tbStruct_isLegalProfile_demon_iff G s _).mpr ?_⟩
    exact ⟨rfl, e, he, rfl⟩

/-- Concurrent sabotage game structure `S^con(G)` (Section 3 & Appendix Propositions 3.5, 3.15):
runner chooses an outgoing edge `e_r ∈ E'(v)` and demon simultaneously chooses `e_d ∈ E'`; if
`e_r = e_d`, the joint move cancels and the state is unchanged. -/
noncomputable def conStruct {V : Type*} (G : Digraph V) : GameStructure (GameState G) (V × V) where
  act a s :=
    match a with
    | .runner => outEdges s.edges s.pos
    | .demon => s.edges
  step s α := by
    classical
    exact if α .runner = α .demon then s else (s.deleteEdge (α .demon)).moveTo (α .runner).2

/-- Runner actions in `conStruct G`. -/
@[simp]
theorem conStruct_act_runner {V : Type*} (G : Digraph V) (s : GameState G) :
    (conStruct G).act .runner s = outEdges s.edges s.pos := by
  cases s
  rw [conStruct]

/-- Demon actions in `conStruct G`. -/
@[simp]
theorem conStruct_act_demon {V : Type*} (G : Digraph V) (s : GameState G) :
    (conStruct G).act .demon s = s.edges := by
  cases s
  rw [conStruct]

/-- Legal action profiles in `conStruct G`. -/
theorem conStruct_isLegalProfile_iff {V : Type*} (G : Digraph V)
    (s : GameState G) (α : Agent → V × V) :
    (conStruct G).IsLegalProfile s α ↔
      α .runner ∈ outEdges s.edges s.pos ∧ α .demon ∈ s.edges := by
  rw [GameStructure.isLegalProfile_iff]
  constructor
  · intro h
    exact ⟨h .runner, h .demon⟩
  · rintro ⟨hr, hd⟩ a
    cases a
    · exact hr
    · exact hd

/-- Step of `conStruct G` when both agents pick the same edge (canceled move). -/
@[simp]
theorem conStruct_step_eq {V : Type*} (G : Digraph V) (s : GameState G)
    (α : Agent → V × V) (heq : α .runner = α .demon) :
    (conStruct G).step s α = s := by
  cases s
  rw [conStruct]
  dsimp only
  simp only [heq, ↓reduceIte]

/-- Step of `conStruct G` when agents pick distinct edges. -/
theorem conStruct_step_ne {V : Type*} (G : Digraph V) (s : GameState G)
    (α : Agent → V × V) (hne : α .runner ≠ α .demon) :
    (conStruct G).step s α = (s.deleteEdge (α .demon)).moveTo (α .runner).2 := by
  cases s
  rw [conStruct]
  dsimp only
  simp only [hne, ↓reduceIte]

/-- Existence of a legal move in `conStruct G` is equivalent to `HasOutgoing s.edges s.pos`. -/
theorem conStruct_hasLegalMove_iff {V : Type*} (G : Digraph V) (s : GameState G) :
    (conStruct G).HasLegalMove s ↔ HasOutgoing s.edges s.pos := by
  rw [GameStructure.hasLegalMove_iff, hasOutgoing_iff_outEdges_nonempty]
  constructor
  · rintro ⟨α, hα⟩
    exact ⟨α .runner, ((conStruct_isLegalProfile_iff G s α).mp hα).1⟩
  · rintro ⟨e, he⟩
    refine ⟨mkProfile e e, (conStruct_isLegalProfile_iff G s _).mpr ?_⟩
    exact ⟨he, ((mem_outEdges _ _ _).mp he).1⟩

/-- General sabotage game structure `S^gen(G)` (Section 3 & Appendix Propositions 3.5, 3.7):
either player may choose an edge action or `skip` at every state. -/
noncomputable def genStruct {V : Type*} (G : Digraph V) :
    GameStructure (GameState G) (ActSkip V) where
  act a s :=
    match a with
    | .runner => { .skip } ∪ { x | ∃ e ∈ outEdges s.edges s.pos, x = .edge e }
    | .demon => { .skip } ∪ { x | ∃ e ∈ s.edges, x = .edge e }
  step s α := by
    classical
    exact match α .runner, α .demon with
    | .skip, .skip => s
    | .edge er, .skip => s.moveTo er.2
    | .skip, .edge ed => s.deleteEdge ed
    | .edge er, .edge ed => if er = ed then s else (s.deleteEdge ed).moveTo er.2

/-- The `(skip, skip)` profile is always legal in `genStruct G` and fixes the state. -/
theorem genStruct_skip_legal {V : Type*} (G : Digraph V) (s : GameState G) :
    (genStruct G).IsLegalProfile s (mkProfile .skip .skip) := by
  cases s
  rw [GameStructure.isLegalProfile_iff]
  intro a
  cases a <;> exact Or.inl rfl

/-- Step of `genStruct G` under `(skip, skip)`. -/
@[simp]
theorem genStruct_step_skip_skip {V : Type*} (G : Digraph V) (s : GameState G) :
    (genStruct G).step s (mkProfile .skip .skip) = s := by
  cases s
  rw [genStruct]
  rfl

/-- Every legal action profile in `conStruct G` lifts to a legal profile in `genStruct G` with
the same transition outcome. -/
theorem conStruct_embed_genStruct {V : Type*} (G : Digraph V)
    (s : GameState G) (α : Agent → V × V) (hα : (conStruct G).IsLegalProfile s α) :
    (genStruct G).IsLegalProfile s (fun a => .edge (α a)) ∧
      (genStruct G).step s (fun a => .edge (α a)) = (conStruct G).step s α := by
  rcases (conStruct_isLegalProfile_iff G s α).mp hα with ⟨hr, hd⟩
  constructor
  · rw [GameStructure.isLegalProfile_iff]
    intro a
    cases a
    · exact Or.inr ⟨α .runner, hr, rfl⟩
    · exact Or.inr ⟨α .demon, hd, rfl⟩
  · by_cases heq : α .runner = α .demon
    · rw [conStruct_step_eq G s α heq, genStruct]
      dsimp only
      simp only [heq, ↓reduceIte]
    · rw [conStruct_step_ne G s α heq, genStruct]
      dsimp only
      simp only [heq, ↓reduceIte]

/-- Every legal action profile in `tbStruct G` is also legal in `genStruct G` at the projected
state, with matching state transition. -/
theorem tbStruct_embed_genStruct {V : Type*} (G : Digraph V)
    (t : TBState G) (α : Agent → ActSkip V) (hα : (tbStruct G).IsLegalProfile t α) :
    (genStruct G).IsLegalProfile t.state α ∧
      (genStruct G).step t.state α = ((tbStruct G).step t α).state := by
  cases t with
  | mk s turn =>
    cases turn
    · rcases (tbStruct_isLegalProfile_runner_iff G s α).mp hα with ⟨⟨e, he, hr⟩, hd⟩
      constructor
      · rw [GameStructure.isLegalProfile_iff]
        intro a
        cases a
        · exact Or.inr ⟨e, he, hr⟩
        · exact Or.inl hd
      · rw [tbStruct_step_runner_edge G s α hr, genStruct]
        dsimp only
        rw [hr, hd]
    · rcases (tbStruct_isLegalProfile_demon_iff G s α).mp hα with ⟨hr, e, he, hd⟩
      constructor
      · rw [GameStructure.isLegalProfile_iff]
        intro a
        cases a
        · exact Or.inl hr
        · exact Or.inr ⟨e, he, hd⟩
      · rw [tbStruct_step_demon_edge G s α hd, genStruct]
        dsimp only
        rw [hr, hd]

/-! ### Proposition 3.5 (Appendix, L442-458) -/

/-- Turn alternation and edge-count bound along every play in `tbStruct G`. -/
theorem tbStruct_play_len_le {V : Type*} [Finite V] (G : Digraph V)
    {seq : StateSeq (TBState G)} (hplay : (tbStruct G).IsPlay seq) :
    seq.len ≤ ((2 * (edgeSet G).ncard : ℕ) : ℕ∞) := by
  have hinv : ∀ (k : ℕ) (t : TBState G), seq.get? k = some t →
      2 * t.state.edges.ncard + k ≤
        2 * (edgeSet G).ncard + (if t.turn = .demon then 1 else 0) := by
    intro k
    induction k with
    | zero =>
      intro t ht
      have hle : t.state.edges.ncard ≤ (edgeSet G).ncard :=
        Set.ncard_le_ncard t.state.edges_subset (Set.toFinite _)
      split_ifs <;> omega
    | succ m ih =>
      intro t' ht'
      have hmsome : (seq.get? m).isSome :=
        seq.isSome_of_isSome_le (Nat.le_succ m) (by simp [ht'])
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hmsome
      have ihm := ih t ht
      obtain ⟨α, hα, hstep⟩ := ((tbStruct G).isPlay_iff seq).mp hplay |>.1 m t t' ht ht'
      cases t with
      | mk s turn =>
        cases turn
        · rcases (tbStruct_isLegalProfile_runner_iff G s α).mp hα with ⟨⟨e, _, hr⟩, _⟩
          rw [tbStruct_step_runner_edge G s α hr] at hstep
          subst hstep
          simp only [reduceCtorEq, ↓reduceIte, GameState.moveTo_edges] at ihm ⊢
          omega
        · rcases (tbStruct_isLegalProfile_demon_iff G s α).mp hα with ⟨_, e, he, hd⟩
          rw [tbStruct_step_demon_edge G s α hd] at hstep
          subst hstep
          have hcard : (s.edges \ {e}).ncard + 1 = s.edges.ncard :=
            Set.ncard_sdiff_singleton_add_one he (Set.toFinite _)
          simp only [reduceCtorEq, ↓reduceIte, GameState.deleteEdge_edges] at ihm ⊢
          omega
  by_contra hgt
  push Not at hgt
  have hidx_le : ((2 * (edgeSet G).ncard + 1 : ℕ) : ℕ∞) ≤ seq.len := by
    cases hlen : seq.len with
    | top => exact le_top
    | coe n =>
      rw [hlen, Nat.cast_lt] at hgt
      rw [Nat.cast_le]
      omega
  have hsome : (seq.get? (2 * (edgeSet G).ncard + 1)).isSome :=
    (seq.isSome_get?_iff_le_len _).mpr hidx_le
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hsome
  have hb := hinv (2 * (edgeSet G).ncard + 1) t ht
  have hzero : t.state.edges.ncard = 0 := by split_ifs at hb <;> omega
  have hempty : t.state.edges = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hzero
  have hturn : t.turn = .demon := by
    by_contra hne
    have hrun : t.turn = .runner := by cases t.turn <;> simp_all
    rw [hrun] at hb
    simp only [reduceCtorEq, ↓reduceIte, Nat.add_zero] at hb
    omega
  have hprev_some : (seq.get? (2 * (edgeSet G).ncard)).isSome :=
    seq.isSome_of_isSome_le (Nat.le_succ _) (by simp [ht])
  obtain ⟨t₀, ht₀⟩ := Option.isSome_iff_exists.mp hprev_some
  obtain ⟨α, hα, hstep⟩ := ((tbStruct G).isPlay_iff seq).mp hplay |>.1 _ t₀ t ht₀ ht
  cases t₀ with
  | mk s₀ turn₀ =>
    cases turn₀
    · rcases (tbStruct_isLegalProfile_runner_iff G s₀ α).mp hα with ⟨⟨e, he, hr⟩, _⟩
      rw [tbStruct_step_runner_edge G s₀ α hr] at hstep
      have he_mem : e ∈ t.state.edges := by
        rw [← hstep, GameState.moveTo_edges]
        exact ((mem_outEdges _ _ _).mp he).1
      rw [hempty] at he_mem
      exact he_mem
    · rcases (tbStruct_isLegalProfile_demon_iff G s₀ α).mp hα with ⟨_, e, _, hd⟩
      rw [tbStruct_step_demon_edge G s₀ α hd] at hstep
      rw [← hstep] at hturn
      cases hturn

private theorem finite_lists_length_le {α : Type*} [Finite α] (n : ℕ) :
    ({ l : List α | l.length ≤ n }).Finite := by
  induction n with
  | zero =>
    have heq : { l : List α | l.length ≤ 0 } = {[]} := by
      ext l
      simp [List.length_eq_zero_iff]
    rw [heq]
    exact Set.finite_singleton []
  | succ k ih =>
    have hsub : { l : List α | l.length ≤ k + 1 } ⊆
        {[]} ∪ (fun p : α × List α => p.1 :: p.2) ''
          ((Set.univ : Set α) ×ˢ { l : List α | l.length ≤ k }) := by
      intro l hl
      cases l with
      | nil => exact Or.inl rfl
      | cons a rest =>
        right
        refine ⟨(a, rest), ⟨trivial, ?_⟩, rfl⟩
        simp only [Set.mem_ofPred_eq, List.length_cons] at hl ⊢
        omega
    exact ((Set.finite_singleton []).union ((Set.finite_univ.prod ih).image _)).subset hsub

/-- Proposition 3.5(1) (Appendix, L444):
For a finite directed graph `G`, `Plays(S^tb(G))` is a finite set of plays of finite length. -/
theorem prop_3_5_part1 {V : Type*} [Finite V] (G : Digraph V) :
    (tbStruct G).Plays.Finite ∧ ∀ seq ∈ (tbStruct G).Plays, seq.IsFinite := by
  have hall_fin : ∀ seq ∈ (tbStruct G).Plays, seq.IsFinite := by
    intro seq hplay
    have hle := tbStruct_play_len_le G hplay
    cases seq with
    | fin l hne => exact ⟨l, hne, rfl⟩
    | inf f =>
      rw [StateSeq.len_inf, top_le_iff] at hle
      exact absurd hle (ENat.natCast_ne_top _)
  refine ⟨?_, hall_fin⟩
  let N := 2 * (edgeSet G).ncard + 1
  have hfin_lists : ({ l : List (TBState G) | l.length ≤ N }).Finite :=
    finite_lists_length_le N
  by_cases hV : Nonempty V
  · rcases hV with ⟨v₀⟩
    have hsub : (tbStruct G).Plays ⊆
        (fun l : List (TBState G) =>
          if h : l ≠ [] then StateSeq.fin l h
          else StateSeq.inf (fun _ => ⟨initState G v₀, .runner⟩)) ''
          { l : List (TBState G) | l.length ≤ N } := by
      intro seq hplay
      rcases hall_fin seq hplay with ⟨l, hne, rfl⟩
      have hle := tbStruct_play_len_le G hplay
      rw [StateSeq.len_fin, Nat.cast_le] at hle
      have hpos : 0 < l.length := List.length_pos_of_ne_nil hne
      refine ⟨l, by dsimp [N]; omega, ?_⟩
      simp [hne]
    exact (hfin_lists.image _).subset hsub
  · have hempty_tb : IsEmpty (TBState G) := ⟨fun t => hV ⟨t.state.pos⟩⟩
    have hempty_plays : (tbStruct G).Plays = ∅ := by
      ext seq
      simp only [Set.mem_empty_iff_false, iff_false]
      exact (hempty_tb.false seq.head).elim
    rw [hempty_plays]
    exact Set.finite_empty

/-- Proposition 3.5(2) (Appendix, L449):
For every play `λ ∈ Plays(S^con(G))`, there exists `λ' ∈ Plays(S^gen(G))` agreeing with `λ` at
every index `i ≤ length(λ)`. -/
theorem prop_3_5_part2 {V : Type*} (G : Digraph V) {seq : StateSeq (GameState G)}
    (hseq : seq ∈ (conStruct G).Plays) :
    ∃ seq' ∈ (genStruct G).Plays,
      ∀ i : ℕ, (i : ℕ∞) ≤ seq.len → seq.get? i = seq'.get? i := by
  refine ⟨seq.extendConst, ?_, fun i hi => (seq.extendConst_get?_of_le hi).symm⟩
  rw [GameStructure.mem_plays, GameStructure.isPlay_iff]
  constructor
  · intro i s s' hi his
    cases seq with
    | inf f =>
      rw [StateSeq.extendConst, StateSeq.get?_inf] at hi his
      obtain ⟨α, hα, hstep⟩ := ((conStruct G).isPlay_iff _).mp hseq |>.1 i s s' hi his
      obtain ⟨hα', hstep'⟩ := conStruct_embed_genStruct G s α hα
      exact ⟨fun a => .edge (α a), hα', hstep'.trans hstep⟩
    | fin l hne =>
      rw [StateSeq.extendConst, StateSeq.get?_inf, Option.some.injEq] at hi his
      by_cases hlt : i + 1 < l.length
      · have hlti : i < l.length := Nat.lt_of_succ_lt hlt
        have hgi : (StateSeq.fin l hne).get? i = some s := by
          rw [StateSeq.get?_fin, List.getElem?_eq_getElem hlti]
          rw [List.getElem?_eq_getElem hlti, Option.getD_some] at hi
          exact congrArg some hi
        have hgis : (StateSeq.fin l hne).get? (i + 1) = some s' := by
          rw [StateSeq.get?_fin, List.getElem?_eq_getElem hlt]
          rw [List.getElem?_eq_getElem hlt, Option.getD_some] at his
          exact congrArg some his
        obtain ⟨α, hα, hstep⟩ := ((conStruct G).isPlay_iff _).mp hseq |>.1 i s s' hgi hgis
        obtain ⟨hα', hstep'⟩ := conStruct_embed_genStruct G s α hα
        exact ⟨fun a => .edge (α a), hα', hstep'.trans hstep⟩
      · have hs' : s' = l.getLast hne := by
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none] at his
          exact his.symm
        have hs : s = l.getLast hne := by
          by_cases hlti : i < l.length
          · have heq : i = l.length - 1 := by omega
            rw [List.getElem?_eq_getElem hlti, Option.getD_some] at hi
            rw [← hi, List.getLast_eq_getElem]
            congr 1
          · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlti), Option.getD_none] at hi
            exact hi.symm
        refine ⟨mkProfile .skip .skip, genStruct_skip_legal G s, ?_⟩
        rw [genStruct_step_skip_skip, hs, hs']
  · intro i s _ hnone
    cases seq <;> simp [StateSeq.extendConst] at hnone

/-- Proposition 3.5(3), infinite play in `S^con(G)` (Appendix, L454):
Whenever `E ≠ ∅`, `Plays(S^con(G))` contains an infinite play (repeating `(e, e)`). -/
theorem prop_3_5_part3_con_has_infinite {V : Type*} (G : Digraph V)
    (hne : (edgeSet G).Nonempty) :
    ∃ seq ∈ (conStruct G).Plays, seq.IsInfinite := by
  rcases hne with ⟨e, he⟩
  let s₀ : GameState G := initState G e.1
  have he_s₀ : e ∈ s₀.edges := by simpa [s₀] using he
  have he_out : e ∈ outEdges s₀.edges s₀.pos := by
    rw [mem_outEdges]
    exact ⟨he_s₀, (initState_pos G e.1).symm⟩
  refine ⟨StateSeq.inf (fun _ => s₀), ?_, ⟨fun _ => s₀, rfl⟩⟩
  rw [GameStructure.mem_plays, GameStructure.isPlay_iff]
  constructor
  · intro i s s' hi his
    rw [StateSeq.get?_inf, Option.some.injEq] at hi his
    subst hi; subst his
    refine ⟨mkProfile e e, (conStruct_isLegalProfile_iff G s₀ _).mpr ?_,
      conStruct_step_eq G s₀ _ rfl⟩
    exact ⟨he_out, he_s₀⟩
  · intro i s _ hnone
    simp at hnone

/-- Proposition 3.5(3), `S^gen(G)` (Appendix, L454):
Whenever `E ≠ ∅`, `Plays(S^gen(G))` is an infinite set and contains an infinite play. -/
theorem prop_3_5_part3_gen {V : Type*} (G : Digraph V) (hne : (edgeSet G).Nonempty) :
    (genStruct G).Plays.Infinite ∧ ∃ seq ∈ (genStruct G).Plays, seq.IsInfinite := by
  rcases hne with ⟨e, he⟩
  let s₀ : GameState G := initState G e.1
  let s₁ : GameState G := s₀.deleteEdge e
  have he_s₀ : e ∈ s₀.edges := by simpa [s₀] using he
  have hs_ne : s₀ ≠ s₁ := by
    intro h
    have heq := congrArg GameState.edges h
    have hmem : e ∈ s₁.edges := heq ▸ he_s₀
    rw [GameState.deleteEdge_edges, Set.mem_sdiff] at hmem
    exact hmem.2 rfl
  let f : ℕ → StateSeq (GameState G) :=
    fun k => StateSeq.inf (fun i => if i ≤ k then s₀ else s₁)
  have hf_mem : ∀ k, f k ∈ (genStruct G).Plays := by
    intro k
    rw [GameStructure.mem_plays, GameStructure.isPlay_iff]
    constructor
    · intro i s s' hi his
      rw [StateSeq.get?_inf, Option.some.injEq] at hi his
      subst hi; subst his
      by_cases h1 : i < k
      · have hle1 : i ≤ k := Nat.le_of_lt h1
        have hle2 : i + 1 ≤ k := h1
        simp only [hle1, hle2, ↓reduceIte]
        exact ⟨mkProfile .skip .skip, genStruct_skip_legal G s₀, genStruct_step_skip_skip G s₀⟩
      · by_cases h2 : i = k
        · subst h2
          simp only [le_refl, ↓reduceIte, show ¬ (i + 1 ≤ i) by omega]
          refine ⟨mkProfile .skip (.edge e), ?_, ?_⟩
          · rw [GameStructure.isLegalProfile_iff]
            intro a
            cases a
            · exact Or.inl rfl
            · exact Or.inr ⟨e, he_s₀, rfl⟩
          · rw [genStruct]
            rfl
        · have hgt1 : ¬ i ≤ k := by omega
          have hgt2 : ¬ i + 1 ≤ k := by omega
          simp only [hgt1, hgt2, ↓reduceIte]
          exact ⟨mkProfile .skip .skip, genStruct_skip_legal G s₁, genStruct_step_skip_skip G s₁⟩
    · intro i s _ hnone
      simp [f] at hnone
  have hf_lt_ne : ∀ a b : ℕ, a < b → f a ≠ f b := by
    intro a b hlt heq
    have hget := congrArg (fun seq => seq.get? (a + 1)) heq
    have h1 : ¬ (a + 1 ≤ a) := by omega
    have h2 : a + 1 ≤ b := hlt
    simp only [f, StateSeq.get?_inf, Option.some.injEq, h1, h2, ↓reduceIte] at hget
    exact hs_ne hget.symm
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ heq
    by_contra hne_k
    rcases lt_or_gt_of_ne hne_k with hlt | hlt
    · exact hf_lt_ne k₁ k₂ hlt heq
    · exact hf_lt_ne k₂ k₁ hlt heq.symm
  exact ⟨Set.infinite_of_injective_forall_mem hf_inj hf_mem, f 0, hf_mem 0, ⟨_, rfl⟩⟩

/-- Proposition 3.5(3), sharp repair for `S^con(G)`:
Whenever `G` has at least two distinct edges (`|E| ≥ 2`), `Plays(S^con(G))` is an infinite set. -/
theorem prop_3_5_part3_con_infinite_of_two_edges {V : Type*} (G : Digraph V)
    {e₁ e₂ : V × V} (he₁ : e₁ ∈ edgeSet G) (he₂ : e₂ ∈ edgeSet G) (hne : e₁ ≠ e₂) :
    (conStruct G).Plays.Infinite := by
  let s₀ : GameState G := initState G e₁.1
  let s₁ : GameState G := (s₀.deleteEdge e₂).moveTo e₁.2
  have he₁_s₀ : e₁ ∈ s₀.edges := by simpa [s₀] using he₁
  have he₂_s₀ : e₂ ∈ s₀.edges := by simpa [s₀] using he₂
  have he₁_out : e₁ ∈ outEdges s₀.edges s₀.pos :=
    (mem_outEdges _ _ _).mpr ⟨he₁_s₀, (initState_pos G e₁.1).symm⟩
  have hs_ne : s₀ ≠ s₁ := by
    intro h
    have heq := congrArg GameState.edges h
    have hmem : e₂ ∈ s₁.edges := heq ▸ he₂_s₀
    rw [GameState.moveTo_edges, GameState.deleteEdge_edges, Set.mem_sdiff] at hmem
    exact hmem.2 rfl
  obtain ⟨tail, htail_mem⟩ := (conStruct G).exists_playFrom s₁
  rcases ((conStruct G).mem_playsFrom_iff s₁ tail).mp htail_mem with ⟨htail_play, htail_head⟩
  let prependK : ℕ → StateSeq (GameState G) := fun k =>
    match tail with
    | .fin l hne_l =>
      StateSeq.fin (List.replicate (k + 1) s₀ ++ l) (by simp)
    | .inf g =>
      StateSeq.inf (fun i => if i ≤ k then s₀ else g (i - (k + 1)))
  have hget_prepend : ∀ k i,
      (prependK k).get? i = if i ≤ k then some s₀ else tail.get? (i - (k + 1)) := by
    intro k i
    cases tail with
    | fin l hne_l =>
      simp only [prependK, StateSeq.get?_fin]
      by_cases hi : i ≤ k
      · simp only [hi, ↓reduceIte]
        rw [List.getElem?_append_left (by simp; omega),
          List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate]
      · simp only [hi, ↓reduceIte]
        rw [List.getElem?_append_right (by simp; omega), List.length_replicate]
    | inf g =>
      simp only [prependK, StateSeq.get?_inf]
      split_ifs <;> rfl
  have hmem : ∀ k, prependK k ∈ (conStruct G).Plays := by
    intro k
    rw [GameStructure.mem_plays, GameStructure.isPlay_iff]
    constructor
    · intro i s s' hi his
      rw [hget_prepend] at hi his
      by_cases h1 : i < k
      · have hle1 : i ≤ k := Nat.le_of_lt h1
        have hle2 : i + 1 ≤ k := h1
        simp only [hle1, hle2, ↓reduceIte, Option.some.injEq] at hi his
        subst hi; subst his
        refine ⟨mkProfile e₁ e₁, (conStruct_isLegalProfile_iff G s₀ _).mpr ⟨he₁_out, he₁_s₀⟩,
          conStruct_step_eq G s₀ _ rfl⟩
      · by_cases h2 : i = k
        · subst h2
          have hgt : ¬ (i + 1 ≤ i) := by omega
          simp only [le_refl, ↓reduceIte, Option.some.injEq] at hi
          simp only [hgt, ↓reduceIte, Nat.sub_self, StateSeq.get?_zero, htail_head,
            Option.some.injEq] at his
          subst hi; subst his
          refine ⟨mkProfile e₁ e₂, (conStruct_isLegalProfile_iff G s₀ _).mpr ⟨he₁_out, he₂_s₀⟩,
            conStruct_step_ne G s₀ _ hne⟩
        · have hgt1 : ¬ i ≤ k := by omega
          have hgt2 : ¬ i + 1 ≤ k := by omega
          simp only [hgt1, ↓reduceIte] at hi
          simp only [hgt2, ↓reduceIte, show i + 1 - (k + 1) = (i - (k + 1)) + 1 by omega] at his
          exact ((conStruct G).isPlay_iff tail).mp htail_play |>.1 _ s s' hi his
    · intro i s hi hnone
      rw [hget_prepend] at hi hnone
      by_cases h1 : i + 1 ≤ k
      · simp only [h1, ↓reduceIte] at hnone
        cases hnone
      · by_cases h2 : i = k
        · subst h2
          have hgt : ¬ (i + 1 ≤ i) := by omega
          simp only [hgt, ↓reduceIte, Nat.sub_self, StateSeq.get?_zero] at hnone
          cases hnone
        · have hgt1 : ¬ i ≤ k := by omega
          have hgt2 : ¬ i + 1 ≤ k := by omega
          simp only [hgt1, ↓reduceIte] at hi
          simp only [hgt2, ↓reduceIte, show i + 1 - (k + 1) = (i - (k + 1)) + 1 by omega] at hnone
          exact ((conStruct G).isPlay_iff tail).mp htail_play |>.2 _ s hi hnone
  have hlt_ne : ∀ a b : ℕ, a < b → prependK a ≠ prependK b := by
    intro a b hlt heq
    have hget := congrArg (fun seq => seq.get? (a + 1)) heq
    have h1 : ¬ (a + 1 ≤ a) := by omega
    have h2 : a + 1 ≤ b := hlt
    rw [hget_prepend, hget_prepend] at hget
    simp only [h1, h2, ↓reduceIte, Nat.sub_self, StateSeq.get?_zero, htail_head,
      Option.some.injEq] at hget
    exact hs_ne hget.symm
  have hinj : Function.Injective prependK := by
    intro k₁ k₂ heq
    by_contra hne_k
    rcases lt_or_gt_of_ne hne_k with hlt | hlt
    · exact hlt_ne k₁ k₂ hlt heq
    · exact hlt_ne k₂ k₁ hlt heq.symm
  exact Set.infinite_of_injective_forall_mem hinj hmem

/-- The two-vertex, single-edge directed graph `0 → 1` on `Fin 2`. -/
def singleEdgeGraph : Digraph (Fin 2) where
  Adj u v := u = 0 ∧ v = 1

/-- Adjacency characterization of `singleEdgeGraph`. -/
theorem singleEdgeGraph_adj_iff (u v : Fin 2) :
    singleEdgeGraph.Adj u v ↔ u = 0 ∧ v = 1 := by
  rw [singleEdgeGraph]

/-- Formalization Note witness for Proposition 3.5(3):
On `singleEdgeGraph` (`0 → 1` on `Fin 2`, where `V` and `E` are nonempty and `|E| = 1`),
`Plays(S^con(G))` is finite (every maximal play is uniquely determined by its initial state,
because the unique non-deadlock state `(E, 0)` has only the canceled profile `((0, 1), (0, 1))`). -/
theorem prop_3_5_part3_con_finite_counterexample :
    (edgeSet singleEdgeGraph).Nonempty ∧
      (edgeSet singleEdgeGraph).ncard = 1 ∧
      (conStruct singleEdgeGraph).Plays.Finite := by
  have h01 : ((0 : Fin 2), (1 : Fin 2)) ∈ edgeSet singleEdgeGraph := by
    rw [mem_edgeSet, singleEdgeGraph_adj_iff]
    exact ⟨rfl, rfl⟩
  have hedges_eq : edgeSet singleEdgeGraph = {((0 : Fin 2), (1 : Fin 2))} := by
    ext ⟨u, v⟩
    simp [mem_edgeSet, singleEdgeGraph_adj_iff]
  have hcard : (edgeSet singleEdgeGraph).ncard = 1 := by
    rw [hedges_eq, Set.ncard_singleton]
  refine ⟨⟨(0, 1), h01⟩, hcard, ?_⟩
  have hinj : Set.InjOn StateSeq.head (conStruct singleEdgeGraph).Plays := by
    intro seq₁ h₁ seq₂ h₂ hhead
    have hconst : ∀ seq ∈ (conStruct singleEdgeGraph).Plays,
        (seq.head = initState singleEdgeGraph 0 → seq = StateSeq.inf (fun _ => seq.head)) ∧
        (seq.head ≠ initState singleEdgeGraph 0 → seq = StateSeq.fin [seq.head] (by simp)) := by
      intro seq hplay
      have hstep_self : ∀ s s', (∃ α, (conStruct singleEdgeGraph).IsLegalProfile s α ∧
          (conStruct singleEdgeGraph).step s α = s') →
          s = initState singleEdgeGraph 0 ∧ s' = s := by
        rintro s s' ⟨α, hα, hstep⟩
        rcases (conStruct_isLegalProfile_iff singleEdgeGraph s α).mp hα with ⟨hr, hd⟩
        have hr_mem : α .runner ∈ edgeSet singleEdgeGraph :=
          s.edges_subset ((mem_outEdges _ _ _).mp hr).1
        have hd_mem : α .demon ∈ edgeSet singleEdgeGraph := s.edges_subset hd
        rw [hedges_eq, Set.mem_singleton_iff] at hr_mem hd_mem
        have hs_edges : s.edges = (initState singleEdgeGraph 0).edges := by
          rw [initState_edges]
          apply Set.Subset.antisymm s.edges_subset
          rw [hedges_eq, Set.singleton_subset_iff, ← hd_mem]
          exact hd
        have hs_pos : s.pos = (initState singleEdgeGraph 0).pos := by
          rw [initState_pos]
          have hfst := ((mem_outEdges _ _ _).mp hr).2
          rw [hr_mem] at hfst
          exact hfst.symm
        have hs_eq : s = initState singleEdgeGraph 0 := GameState.ext hs_edges hs_pos
        have hα_eq : α .runner = α .demon := hr_mem.trans hd_mem.symm
        rw [conStruct_step_eq singleEdgeGraph s α hα_eq] at hstep
        exact ⟨hs_eq, hstep.symm⟩
      constructor
      · intro hinit
        apply StateSeq.ext_get?
        intro i
        induction i with
        | zero => simp
        | succ k ih =>
          rw [StateSeq.get?_inf] at ih ⊢
          cases hnext : seq.get? (k + 1) with
          | none =>
            exfalso
            have hno :=
              ((conStruct singleEdgeGraph).isPlay_iff seq).mp hplay |>.2 k seq.head ih hnext
            apply hno
            rw [conStruct_hasLegalMove_iff, hinit, initState_edges, initState_pos, hasOutgoing_iff]
            exact ⟨1, h01⟩
          | some s' =>
            have hs' := (hstep_self seq.head s'
              (((conStruct singleEdgeGraph).isPlay_iff seq).mp hplay |>.1 k seq.head s'
                ih hnext)).2
            rw [hs']
      · intro hne
        apply StateSeq.ext_get?
        intro i
        cases i with
        | zero => simp
        | succ k =>
          rw [StateSeq.get?_fin, List.getElem?_eq_none (by simp)]
          cases hnext : seq.get? (k + 1) with
          | none => rfl
          | some s' =>
            exfalso
            have hsome1 : (seq.get? 1).isSome :=
              seq.isSome_of_isSome_le (Nat.succ_le_succ (Nat.zero_le k)) (by simp [hnext])
            obtain ⟨s₁, hs₁⟩ := Option.isSome_iff_exists.mp hsome1
            have h0 := seq.get?_zero
            have hs0 := (hstep_self seq.head s₁
              (((conStruct singleEdgeGraph).isPlay_iff seq).mp hplay |>.1 0 seq.head s₁ h0 hs₁)).1
            exact hne hs0
    by_cases hinit : seq₁.head = initState singleEdgeGraph 0
    · rw [(hconst seq₁ h₁).1 hinit, (hconst seq₂ h₂).1 (hhead ▸ hinit), hhead]
    · rw [(hconst seq₁ h₁).2 hinit, (hconst seq₂ h₂).2 (hhead ▸ hinit), hhead]
  exact Set.Finite.of_finite_image (Set.toFinite _) hinj

/-! ### Structural labeling `L` and Proposition 3.7 (Appendix, L464-476) -/

/-- Structural and goal atomic propositions used in sabotage game models `M^{Rx}` and `M^{Lx}`
(Proposition 3.7 & Proposition 3.13): vertex atoms `p_v`, edge atoms `q_e`, and goal atom `g`. -/
inductive StructAtom (V : Type*) : Type _
  /-- Runner-position atom `p_v`. -/
  | atVertex (v : V) : StructAtom V
  /-- Edge-presence atom `q_e`. -/
  | hasEdge (e : V × V) : StructAtom V
  /-- Goal-vertex atom `g`. -/
  | goal : StructAtom V
  deriving DecidableEq

/-- Structural labeling `L((E', v))` recording runner's position `p_v` and remaining edges `q_e`
(Proposition 3.7). -/
def structLabel {V : Type*} {G : Digraph V} (s : GameState G) : Set (StructAtom V) :=
  { p | match p with
        | .atVertex v => s.pos = v
        | .hasEdge e => e ∈ s.edges
        | .goal => False }

/-- Reachability labeling `L_R((E', v))` extending `structLabel` with `g ∈ L` iff `v = v_g`
(Proposition 3.13). -/
def reachLabel {V : Type*} {G : Digraph V} (v_g : V) (s : GameState G) : Set (StructAtom V) :=
  { p | match p with
        | .atVertex v => s.pos = v
        | .hasEdge e => e ∈ s.edges
        | .goal => s.pos = v_g }

/-- Structural labeling on turn-based states `L(((E', v), a)) = L((E', v))` (Proposition 3.7). -/
def tbStructLabel {V : Type*} {G : Digraph V} (t : TBState G) : Set (StructAtom V) :=
  structLabel t.state

/-- Reachability labeling on turn-based states `L_R(((E', v), a)) = L_R((E', v))`. -/
def tbReachLabel {V : Type*} {G : Digraph V} (v_g : V) (t : TBState G) : Set (StructAtom V) :=
  reachLabel v_g t.state

/-- Edge-atom membership in `structLabel`. -/
@[simp]
theorem mem_structLabel_hasEdge {V : Type*} {G : Digraph V} (s : GameState G) (e : V × V) :
    StructAtom.hasEdge e ∈ structLabel s ↔ e ∈ s.edges := by
  cases s
  rw [structLabel]
  rfl

/-- Goal-atom membership in `reachLabel`. -/
@[simp]
theorem mem_reachLabel_goal {V : Type*} {G : Digraph V} (v_g : V) (s : GameState G) :
    StructAtom.goal ∈ reachLabel v_g s ↔ s.pos = v_g := by
  cases s
  rw [reachLabel]
  rfl

/-- Goal-atom membership in `tbReachLabel`. -/
@[simp]
theorem mem_tbReachLabel_goal {V : Type*} {G : Digraph V} (v_g : V) (t : TBState G) :
    StructAtom.goal ∈ tbReachLabel v_g t ↔ t.state.pos = v_g := by
  cases t
  rw [tbReachLabel, mem_reachLabel_goal]

/-- Turn parity along any play in `tbStruct G` starting at a runner-turn state. -/
theorem tbStruct_play_turn_parity {V : Type*} (G : Digraph V) {s₀ : GameState G}
    {seq : StateSeq (TBState G)} (hseq : seq ∈ (tbStruct G).PlaysFrom ⟨s₀, .runner⟩)
    (i : ℕ) (t : TBState G) (hi : seq.get? i = some t) :
    t.turn = if Even i then .runner else .demon := by
  rcases ((tbStruct G).mem_playsFrom_iff _ _).mp hseq with ⟨hplay, hhead⟩
  induction i generalizing t with
  | zero =>
    rw [StateSeq.get?_zero, hhead, Option.some.injEq] at hi
    subst hi
    simp
  | succ k ih =>
    have hksome : (seq.get? k).isSome := seq.isSome_of_isSome_le (Nat.le_succ k) (by simp [hi])
    obtain ⟨t₀, ht₀⟩ := Option.isSome_iff_exists.mp hksome
    have hturn₀ := ih t₀ ht₀
    obtain ⟨α, hα, hstep⟩ := ((tbStruct G).isPlay_iff seq).mp hplay |>.1 k t₀ t ht₀ hi
    cases t₀ with
    | mk s turn₀ =>
      dsimp only at hturn₀
      by_cases hev : Even k
      · simp only [hev, ↓reduceIte] at hturn₀
        subst hturn₀
        rcases (tbStruct_isLegalProfile_runner_iff G s α).mp hα with ⟨⟨e, _, hr⟩, _⟩
        rw [tbStruct_step_runner_edge G s α hr] at hstep
        subst hstep
        have hneven : ¬ Even (k + 1) := by
          obtain ⟨r, hr'⟩ := hev
          intro ⟨r', hr''⟩
          omega
        simp [hneven]
      · simp only [hev, ↓reduceIte] at hturn₀
        subst hturn₀
        rcases (tbStruct_isLegalProfile_demon_iff G s α).mp hα with ⟨_, e, _, hd⟩
        rw [tbStruct_step_demon_edge G s α hd] at hstep
        subst hstep
        have hev' : Even (k + 1) := by
          obtain ⟨r, hr'⟩ := Nat.not_even_iff_odd.mp hev
          exact ⟨r + 1, by omega⟩
        simp [hev']

/-- Proposition 3.7(1) (Appendix, L466):
For any play `λ ∈ Plays(S^tb(G), ((E, v), r))` and any odd index `i < length(λ)`, the structural
labels at `λ[i]` and `λ[i + 1]` differ (precisely by the deleted edge proposition `q_e`). -/
theorem prop_3_7_part1 {V : Type*} (G : Digraph V) (v : V)
    {seq : StateSeq (TBState G)} (hseq : seq ∈ (tbStruct G).PlaysFrom ⟨initState G v, .runner⟩)
    {i : ℕ} (hodd : Odd i) (hi : ((i + 1 : ℕ) : ℕ∞) ≤ seq.len) :
    ∃ (t t' : TBState G) (e : V × V),
      seq.get? i = some t ∧ seq.get? (i + 1) = some t' ∧
        tbStructLabel t \ tbStructLabel t' = {.hasEdge e} ∧
        tbStructLabel t ≠ tbStructLabel t' := by
  have hsome_next : (seq.get? (i + 1)).isSome := (seq.isSome_get?_iff_le_len _).mpr hi
  have hsome_curr : (seq.get? i).isSome := seq.isSome_of_isSome_le (Nat.le_succ i) hsome_next
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hsome_curr
  obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp hsome_next
  have hturn : t.turn = .demon := by
    have hp := tbStruct_play_turn_parity G hseq i t ht
    have hne : ¬ Even i := Nat.not_even_iff_odd.mpr hodd
    simp only [hne, ↓reduceIte] at hp
    exact hp
  rcases ((tbStruct G).mem_playsFrom_iff _ _).mp hseq with ⟨hplay, _⟩
  obtain ⟨α, hα, hstep⟩ := ((tbStruct G).isPlay_iff seq).mp hplay |>.1 i t t' ht ht'
  cases t with
  | mk s turn =>
    dsimp only at hturn
    subst hturn
    rcases (tbStruct_isLegalProfile_demon_iff G s α).mp hα with ⟨_, e, he, hd⟩
    rw [tbStruct_step_demon_edge G s α hd] at hstep
    subst hstep
    have hdiff : tbStructLabel ⟨s, .demon⟩ \ tbStructLabel ⟨s.deleteEdge e, .runner⟩ =
        {.hasEdge e} := by
      ext p
      cases p with
      | atVertex w =>
        simp [tbStructLabel, structLabel]
      | hasEdge e' =>
        simp only [Set.mem_sdiff, tbStructLabel, mem_structLabel_hasEdge,
          GameState.deleteEdge_edges, Set.mem_singleton_iff, StructAtom.hasEdge.injEq]
        constructor
        · rintro ⟨hmem, hnot⟩
          by_contra hne
          exact hnot ⟨hmem, hne⟩
        · rintro rfl
          exact ⟨he, fun h => h.2 rfl⟩
      | goal =>
        simp [tbStructLabel, structLabel]
    have hne : tbStructLabel ⟨s, .demon⟩ ≠ tbStructLabel ⟨s.deleteEdge e, .runner⟩ := by
      intro heq
      have hmem : StructAtom.hasEdge e ∈
          tbStructLabel ⟨s, .demon⟩ \ tbStructLabel ⟨s.deleteEdge e, .runner⟩ := by
        rw [hdiff]
        exact Set.mem_singleton _
      rw [heq, Set.sdiff_self] at hmem
      exact hmem
    exact ⟨⟨s, .demon⟩, ⟨s.deleteEdge e, .runner⟩, e, ht, ht', hdiff, hne⟩

/-- Proposition 3.7(2) (Appendix, L473):
For every play `λ ∈ Plays(S^tb(G))`, there exists `λ' ∈ Plays(S^gen(G))` such that for all
`i ≤ length(λ)`, `L(λ[i]) = L(λ'[i])` (and similarly for reachability labeling `L_R`). -/
theorem prop_3_7_part2 {V : Type*} (G : Digraph V) {seq : StateSeq (TBState G)}
    (hseq : seq ∈ (tbStruct G).Plays) :
    ∃ seq' ∈ (genStruct G).Plays,
      ∀ i : ℕ, (i : ℕ∞) ≤ seq.len →
        (seq.get? i).map tbStructLabel = (seq'.get? i).map structLabel ∧
        ∀ v_g : V, (seq.get? i).map (tbReachLabel v_g) = (seq'.get? i).map (reachLabel v_g) := by
  let proj : StateSeq (GameState G) := seq.map TBState.state
  refine ⟨proj.extendConst, ?_, ?_⟩
  · rw [GameStructure.mem_plays, GameStructure.isPlay_iff]
    constructor
    · intro i s s' hi his
      cases seq with
      | inf f =>
        simp only [proj, StateSeq.map, StateSeq.extendConst, StateSeq.get?_inf,
          Option.some.injEq] at hi his
        obtain ⟨α, hα, hstep⟩ :=
          ((tbStruct G).isPlay_iff _).mp hseq |>.1 i (f i) (f (i + 1))
            (StateSeq.get?_inf f i) (StateSeq.get?_inf f (i + 1))
        obtain ⟨hα', hstep'⟩ := tbStruct_embed_genStruct G (f i) α hα
        rw [← hi, ← his]
        exact ⟨α, hα', hstep'.trans (congrArg TBState.state hstep)⟩
      | fin l hne =>
        have hmap_ne : l.map TBState.state ≠ [] := by simp [hne]
        simp only [proj, StateSeq.map, StateSeq.extendConst, StateSeq.get?_inf,
          Option.some.injEq] at hi his
        by_cases hlt : i + 1 < l.length
        · have hlti : i < l.length := Nat.lt_of_succ_lt hlt
          have hgi : (StateSeq.fin l hne).get? i = some (l[i]'hlti) := by
            rw [StateSeq.get?_fin, List.getElem?_eq_getElem hlti]
          have hgis : (StateSeq.fin l hne).get? (i + 1) = some (l[i + 1]'hlt) := by
            rw [StateSeq.get?_fin, List.getElem?_eq_getElem hlt]
          have hs_eq : s = (l[i]'hlti).state := by
            rw [List.getElem?_map, List.getElem?_eq_getElem hlti, Option.map_some,
              Option.getD_some] at hi
            exact hi.symm
          have hs'_eq : s' = (l[i + 1]'hlt).state := by
            rw [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some,
              Option.getD_some] at his
            exact his.symm
          obtain ⟨α, hα, hstep⟩ := ((tbStruct G).isPlay_iff _).mp hseq |>.1 i _ _ hgi hgis
          obtain ⟨hα', hstep'⟩ := tbStruct_embed_genStruct G (l[i]'hlti) α hα
          rw [hs_eq, hs'_eq]
          exact ⟨α, hα', hstep'.trans (congrArg TBState.state hstep)⟩
        · have hs' : s' = (l.map TBState.state).getLast hmap_ne := by
            rw [List.getElem?_eq_none (by simp; omega), Option.getD_none] at his
            exact his.symm
          have hs : s = (l.map TBState.state).getLast hmap_ne := by
            by_cases hlti : i < l.length
            · have heq : i = l.length - 1 := by omega
              rw [List.getElem?_map, List.getElem?_eq_getElem hlti, Option.map_some,
                Option.getD_some] at hi
              rw [← hi, List.getLast_map, List.getLast_eq_getElem]
              congr 2
            · rw [List.getElem?_eq_none (by simp; omega), Option.getD_none] at hi
              exact hi.symm
          refine ⟨mkProfile .skip .skip, genStruct_skip_legal G s, ?_⟩
          rw [genStruct_step_skip_skip, hs, hs']
    · intro i s _ hnone
      cases seq <;> simp [proj, StateSeq.map, StateSeq.extendConst] at hnone
  · intro i hi
    have hlen : (i : ℕ∞) ≤ proj.len := by simpa [proj] using hi
    rw [proj.extendConst_get?_of_le hlen]
    simp only [proj, StateSeq.get?_map, Option.map_map]
    exact ⟨rfl, fun _ => rfl⟩

end Papers.arxiv_2604_03872
