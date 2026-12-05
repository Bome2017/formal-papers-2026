module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jana Schulz, "Parallel Communicating Finite
   Automata: The Non-Forgetting Model", arXiv:2606.26684, https://arxiv.org/abs/2606.26684, DOI:
   https://doi.org/10.4204/EPTCS.446.6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26684.WitnessLanguages

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Lower-Bound Machinery for `k-DFA` and `nfDCPCFA(k)`

Reusable combinatorial counting primitives, deterministic run representations, segment-pasting
theorems, non-querying component stuckness, and unary-block rational-speed periodicity used to
establish the separation lower bounds in `LowerBounds.lean`.

## Main definitions

* `MultiHeadRun`: step-indexed accepting run of a `MultiHeadFA`.
* `NfPCFA.mkInnateCfg`, `NfPCFA.MacroStep`, `NfDcpcfaRun`: macro-step accepting runs of
  centralized non-returning `nfPCFA(k)` systems.
* `NfPCFA.compNext`, `NfPCFA.compTrace`: independent deterministic trajectory of a non-querying
  component `j ≠ c₀`.

## Main results

* `exists_nat_ge_mul_pow_lt_two_pow`: exponential `2^n` eventually dominates `C * (n + 1)^d`.
* `exists_ne_of_card_lt`: finite-domain Pigeonhole collision helper.
* `exists_fiber_split`: 2D bipartition fiber-size lower bound.
* `MultiHeadRun.transfer_segment`, `NfDcpcfaRun.transfer_segment`: crossing-sequence pasting.
* `NfDcpcfaRun.stuck_of_bounded`, `NfDcpcfaRun.stuck_transfer`: Pigeonhole stuckness and
  cross-run transfer for non-querying components.
* `NfPCFA.compTrace_unary_block_speed`: rational-speed traversal bounds across a unary `c^N` block.
-/

public section

namespace Papers.arxiv_2606_26684

universe u v

/-! ### Elementary counting, Pigeonhole, and tape-indexing primitives -/

/-- For any `N₀, C, d : ℕ`, there exists `n ≥ N₀` with `C * (n + 1) ^ d < 2 ^ n`. -/
theorem exists_nat_ge_mul_pow_lt_two_pow (N₀ C d : ℕ) :
    ∃ n : ℕ, N₀ ≤ n ∧ C * (n + 1) ^ d < 2 ^ n := by
  let m : ℕ := max (max N₀ (C + 1)) (2 * d + 3)
  have hm_N0 : N₀ ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have hm_C : C + 1 ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have hm_d : 2 * d + 3 ≤ m := le_max_right _ _
  have hm_pos : 1 ≤ m := by omega
  refine ⟨(2 * d + 2) * m, ?_, ?_⟩
  · calc N₀ ≤ m := hm_N0
      _ = 1 * m := (one_mul m).symm
      _ ≤ (2 * d + 2) * m := Nat.mul_le_mul_right m (by omega)
  · have hstep1 : (2 * d + 2) * m + 1 ≤ m ^ 2 := by
      calc (2 * d + 2) * m + 1 ≤ (2 * d + 2) * m + m := Nat.add_le_add_left hm_pos _
        _ = (2 * d + 3) * m := by ring
        _ ≤ m * m := Nat.mul_le_mul_right m hm_d
        _ = m ^ 2 := (sq m).symm
    have hpow : ((2 * d + 2) * m + 1) ^ d ≤ m ^ (2 * d) := by
      calc ((2 * d + 2) * m + 1) ^ d ≤ (m ^ 2) ^ d := Nat.pow_le_pow_left hstep1 d
        _ = m ^ (2 * d) := (Nat.pow_mul m 2 d).symm
    have hpow_pos : 0 < ((2 * d + 2) * m + 1) ^ d := Nat.pos_of_ne_zero (by positivity)
    have h1 : C * ((2 * d + 2) * m + 1) ^ d < m * m ^ (2 * d) :=
      calc C * ((2 * d + 2) * m + 1) ^ d
          < (C + 1) * ((2 * d + 2) * m + 1) ^ d :=
            Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self C) hpow_pos
        _ ≤ m * ((2 * d + 2) * m + 1) ^ d := Nat.mul_le_mul_right _ hm_C
        _ ≤ m * m ^ (2 * d) := Nat.mul_le_mul_left m hpow
    have h2 : m * m ^ (2 * d) = m ^ (2 * d + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have h3 : m ^ (2 * d + 1) ≤ (2 ^ m) ^ (2 * d + 1) :=
      Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := m)).le _
    have h4 : (2 ^ m) ^ (2 * d + 1) ≤ 2 ^ ((2 * d + 2) * m) := by
      rw [← Nat.pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      calc m * (2 * d + 1) = (2 * d + 1) * m := Nat.mul_comm _ _
        _ ≤ (2 * d + 2) * m := Nat.mul_le_mul_right m (by omega)
    exact lt_of_lt_of_le (h2 ▸ h1) (le_trans h3 h4)

/-- Any bipartition of a square finite grid `α × β` (`|α| = |β| > 0`) admits either a column `b`
with at least half of `α` satisfying `P · b` or a row `a` with at least half of `β` satisfying
`¬ P a ·`. -/
theorem exists_fiber_split {α β : Type*} [Fintype α] [Fintype β]
    (hcard : Fintype.card α = Fintype.card β) (hpos : 0 < Fintype.card α)
    (P : α → β → Prop) [DecidableRel P] :
    (∃ b : β, Fintype.card α ≤ 2 * (Finset.univ.filter fun a => P a b).card) ∨
    (∃ a : α, Fintype.card β ≤ 2 * (Finset.univ.filter fun b => ¬ P a b).card) := by
  classical
  let X : ℕ := ∑ b : β, (Finset.univ.filter fun a => P a b).card
  let Y : ℕ := ∑ a : α, (Finset.univ.filter fun b => ¬ P a b).card
  have hX : X = ∑ a : α, ∑ b : β, if P a b then 1 else 0 := by
    dsimp only [X]
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hY : Y = ∑ a : α, ∑ b : β, if ¬ P a b then 1 else 0 := by
    dsimp only [Y]
    simp_rw [Finset.card_filter]
  have hXY : X + Y = Fintype.card α * Fintype.card β := by
    rw [hX, hY, ← Finset.sum_add_distrib]
    calc ∑ a : α, ((∑ b : β, if P a b then 1 else 0) + (∑ b : β, if ¬ P a b then 1 else 0))
        = ∑ a : α, ∑ b : β, ((if P a b then 1 else 0) + (if ¬ P a b then 1 else 0)) := by
          refine Finset.sum_congr rfl fun a _ => (Finset.sum_add_distrib).symm
      _ = ∑ _a : α, ∑ _b : β, 1 := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          by_cases h : P a b <;> simp [h]
      _ = Fintype.card α * Fintype.card β := by
          simp
  have hle : Fintype.card α * Fintype.card β ≤ 2 * X ∨
      Fintype.card α * Fintype.card β ≤ 2 * Y := by omega
  rcases hle with hXbig | hYbig
  · left
    by_contra hall
    push Not at hall
    have hlt : 2 * X < Fintype.card α * Fintype.card β := by
      calc 2 * X = ∑ b : β, 2 * (Finset.univ.filter fun a => P a b).card := by
            dsimp only [X]; rw [Finset.mul_sum]
        _ < ∑ _b : β, Fintype.card α := by
            have hne : (Finset.univ : Finset β).Nonempty := by
              rw [Finset.univ_nonempty_iff]
              exact Fintype.card_pos_iff.1 (hcard ▸ hpos)
            exact Finset.sum_lt_sum_of_nonempty hne fun b _ => hall b
        _ = Fintype.card β * Fintype.card α := by simp
        _ = Fintype.card α * Fintype.card β := Nat.mul_comm _ _
    omega
  · right
    by_contra hall
    push Not at hall
    have hlt : 2 * Y < Fintype.card α * Fintype.card β := by
      calc 2 * Y = ∑ a : α, 2 * (Finset.univ.filter fun b => ¬ P a b).card := by
            dsimp only [Y]; rw [Finset.mul_sum]
        _ < ∑ _a : α, Fintype.card β := by
            have hne : (Finset.univ : Finset α).Nonempty := by
              rw [Finset.univ_nonempty_iff]
              exact Fintype.card_pos_iff.1 hpos
            exact Finset.sum_lt_sum_of_nonempty hne fun a _ => hall a
        _ = Fintype.card α * Fintype.card β := by simp
    omega

/-- Finite Pigeonhole principle on a `Finset`: if `|β| < s.card`, some two distinct elements of `s`
have the same image under `f : α → β`. -/
theorem exists_ne_of_card_lt {α β : Type*} [Fintype β] {s : Finset α}
    (f : α → β) (h : Fintype.card β < s.card) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ f x = f y :=
  Finset.exists_ne_map_eq_of_card_lt_of_maps_to (t := Finset.univ)
    (by simpa using h) (fun _ _ => Finset.mem_univ _)

/-- Convert `b : Fin n → Bool` into an `{a, b}`-word of length `n`. -/
@[expose]
def ofFnBoolWord {n : ℕ} (b : Fin n → Bool) : List Sym5 :=
  ofBoolWord (List.ofFn b)

theorem isABWord_ofFnBoolWord {n : ℕ} (b : Fin n → Bool) : IsABWord (ofFnBoolWord b) :=
  isABWord_ofBoolWord _

theorem length_ofFnBoolWord {n : ℕ} (b : Fin n → Bool) : (ofFnBoolWord b).length = n := by
  rw [ofFnBoolWord, length_ofBoolWord, List.length_ofFn]

theorem ofFnBoolWord_injective {n : ℕ} : Function.Injective (@ofFnBoolWord n) := by
  intro b₁ b₂ h
  have hlist : List.ofFn b₁ = List.ofFn b₂ := ofBoolWord_injective h
  funext i
  have hget := congrArg (fun l => l[i.val]?) hlist
  simpa using hget

theorem exists_ne_boolFn {n : ℕ} (hn : 1 ≤ n) (b : Fin n → Bool) :
    ∃ b' : Fin n → Bool, b' ≠ b := by
  refine ⟨fun i => if i = ⟨0, hn⟩ then !b i else b i, fun h => ?_⟩
  have h0 := congrFun h ⟨0, hn⟩
  simp at h0

/-- Characterize `headSym (w.drop p)` when `p < w.length`. -/
theorem headSym_drop_of_lt {α : Type*} {w : List α} {p : ℕ} (hp : p < w.length) :
    headSym (w.drop p) = .sym (w[p]'hp) := by
  have hdrop : w.drop p = w[p]'hp :: w.drop (p + 1) := List.drop_eq_getElem_cons hp
  rw [hdrop, headSym_cons]

/-- Characterize `headSym (w.drop p)` when `w.length ≤ p`. -/
theorem headSym_drop_of_le {α : Type*} {w : List α} {p : ℕ} (hp : w.length ≤ p) :
    headSym (w.drop p) = .eoi := by
  rw [List.drop_eq_nil_of_le hp, headSym_nil]

/-- Two equal-length words yield the same `headSym` at position `p` if they agree at index `p`
whenever `p < w₁.length`. -/
theorem headSym_drop_eq_of_getElem_eq {α : Type*} {w₁ w₂ : List α} {p : ℕ}
    (hlen : w₁.length = w₂.length)
    (heq : ∀ h : p < w₁.length, w₁[p]'h = w₂[p]'(hlen ▸ h)) :
    headSym (w₁.drop p) = headSym (w₂.drop p) := by
  by_cases hp : p < w₁.length
  · rw [headSym_drop_of_lt hp, headSym_drop_of_lt (hlen ▸ hp), heq hp]
  · rw [headSym_drop_of_le (Nat.le_of_not_lt hp),
      headSym_drop_of_le (hlen ▸ Nat.le_of_not_lt hp)]

/-- Drop-index injectivity on valid positions `p, q ≤ w.length`. -/
theorem eq_of_drop_eq {α : Type*} {w : List α} {p q : ℕ}
    (hp : p ≤ w.length) (hq : q ≤ w.length) (h : w.drop p = w.drop q) : p = q := by
  have hlen := congrArg List.length h
  simp only [List.length_drop] at hlen
  omega

/-- If `stepPos L p d = p` and `p < L`, then `d = .stay`. -/
theorem move_eq_stay_of_stepPos_eq {L p : ℕ} {d : Move} (hp : p < L) (h : stepPos L p d = p) :
    d = .stay := by
  cases d with
  | stay => rfl
  | right =>
    simp only [stepPos_right] at h
    omega

/-- Monotone `≤ +1` integer sequences satisfy a discrete intermediate-value property: if
`target ≤ f T`, there is a first time `t ≤ T` where `f t = target`. -/
theorem first_reach_nat {f : ℕ → ℕ} {T target : ℕ}
    (h0 : f 0 = 0) (hstep : ∀ t < T, f t ≤ f (t + 1) ∧ f (t + 1) ≤ f t + 1)
    (hT : target ≤ f T) :
    ∃ t ≤ T, f t = target ∧ (∀ s < t, f s < target) ∧ target ≤ t := by
  classical
  have hex : ∃ t, target ≤ f t := ⟨T, hT⟩
  let t := Nat.find hex
  have ht_spec : target ≤ f t := Nat.find_spec hex
  have ht_min : ∀ s < t, f s < target := fun s hs => Nat.lt_of_not_ge (Nat.find_min hex hs)
  have ht_le_T : t ≤ T := Nat.find_min' hex hT
  have hle_id : ∀ s ≤ T, f s ≤ s := by
    intro s
    induction s with
    | zero => intro _; rw [h0]
    | succ s ih =>
      intro hs
      have h1 := (hstep s (by omega)).2
      have h2 := ih (by omega)
      omega
  have hft : f t = target := by
    cases ht : t with
    | zero =>
      rw [ht, h0] at ht_spec
      rw [h0]
      omega
    | succ s =>
      have hs_lt : s < t := by omega
      have hfs : f s < target := ht_min s hs_lt
      have hsucc : f (s + 1) ≤ f s + 1 := (hstep s (by omega)).2
      rw [ht] at ht_spec
      omega
  exact ⟨t, ht_le_T, hft, ht_min, le_trans (hft ▸ le_rfl) (hle_id t ht_le_T)⟩

/-- Multi-head version of `first_reach_nat`: first time any head `i : Fin k` reaches `target`. -/
theorem first_reach_any {k : ℕ} {pos : ℕ → Fin k → ℕ} {T target : ℕ}
    (h0 : ∀ i, pos 0 i = 0)
    (hstep : ∀ t < T, ∀ i, pos t i ≤ pos (t + 1) i ∧ pos (t + 1) i ≤ pos t i + 1)
    (hT : ∃ i, target ≤ pos T i) :
    ∃ t ≤ T, (∃ i, pos t i = target) ∧ (∀ s < t, ∀ i, pos s i < target) ∧ target ≤ t := by
  classical
  have hex : ∃ t, ∃ i, target ≤ pos t i := ⟨T, hT⟩
  let t := Nat.find hex
  have ht_spec : ∃ i, target ≤ pos t i := Nat.find_spec hex
  have ht_min : ∀ s < t, ∀ i, pos s i < target := by
    intro s hs i
    have hnot := Nat.find_min hex hs
    push Not at hnot
    exact hnot i
  have ht_le_T : t ≤ T := Nat.find_min' hex hT
  have hle_id : ∀ s ≤ T, ∀ i, pos s i ≤ s := by
    intro s
    induction s with
    | zero => intro _ i; rw [h0 i]
    | succ s ih =>
      intro hs i
      have h1 := (hstep s (by omega) i).2
      have h2 := ih (by omega) i
      omega
  rcases ht_spec with ⟨i₀, hi₀⟩
  have heq : pos t i₀ = target := by
    cases ht : t with
    | zero =>
      rw [ht, h0 i₀] at hi₀
      rw [h0 i₀]
      omega
    | succ s =>
      have hfs : pos s i₀ < target := ht_min s (by omega) i₀
      have hsucc : pos (s + 1) i₀ ≤ pos s i₀ + 1 := (hstep s (by omega) i₀).2
      rw [ht] at hi₀
      omega
  exact ⟨t, ht_le_T, ⟨i₀, heq⟩, ht_min, le_trans (heq ▸ le_rfl) (hle_id t ht_le_T i₀)⟩

/-! ### Step-indexed runs and segment pasting for `MultiHeadFA` (`k-DFA`) -/

/-- A step-indexed accepting run of a `MultiHeadFA` on input `w`, tracking state and head
positions `pos t i ≤ w.length`. -/
structure MultiHeadRun {k : ℕ} {α : Type u} {S : Type v}
    (M : MultiHeadFA k α S) (w : List α) where
  /-- Number of transitions to acceptance. -/
  T : ℕ
  /-- Control state at each step `t ≤ T`. -/
  st : ℕ → S
  /-- Head positions at each step `t ≤ T`. -/
  pos : ℕ → Fin k → ℕ
  /-- Initial state matches `M.init`. -/
  st_zero : st 0 = M.init
  /-- Initial head positions are all `0`. -/
  pos_zero : ∀ i, pos 0 i = 0
  /-- Head positions stay within `0 .. w.length`. -/
  pos_le : ∀ t ≤ T, ∀ i, pos t i ≤ w.length
  /-- Each step `t < T` is a valid transition of `M`. -/
  step_spec : ∀ t < T, ∃ d : Fin k → Move,
    (st (t + 1), d) ∈ M.δ (st t) (fun i => headSym (w.drop (pos t i))) ∧
    ∀ i, pos (t + 1) i = stepPos w.length (pos t i) (d i)
  /-- Final configuration at time `T` is accepting. -/
  accepting : M.IsAcceptingConfig ⟨st T, fun i => w.drop (pos T i)⟩

theorem MultiHeadRun.pos_step_bounds {k : ℕ} {α : Type u} {S : Type v}
    {M : MultiHeadFA k α S} {w : List α} (r : MultiHeadRun M w)
    {t : ℕ} (ht : t < r.T) (i : Fin k) :
    r.pos t i ≤ r.pos (t + 1) i ∧ r.pos (t + 1) i ≤ r.pos t i + 1 := by
  rcases r.step_spec t ht with ⟨d, _, hd⟩
  rw [hd i]
  exact ⟨le_stepPos w.length (r.pos t i) (d i) (r.pos_le t (Nat.le_of_lt ht) i),
    stepPos_le_succ w.length (r.pos t i) (d i)⟩

theorem MultiHeadRun.pos_mono {k : ℕ} {α : Type u} {S : Type v}
    {M : MultiHeadFA k α S} {w : List α} (r : MultiHeadRun M w)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ r.T) (i : Fin k) :
    r.pos a i ≤ r.pos b i := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact le_rfl
  | succ b ih =>
    by_cases h : a ≤ b
    · exact le_trans (ih h (by omega)) (r.pos_step_bounds (by omega) i).1
    · have ha : a = b + 1 := by omega
      subst ha; exact le_rfl

/-- Every accepted word of a `MultiHeadFA` admits a step-indexed `MultiHeadRun`. -/
theorem MultiHeadFA.exists_run_of_accepts {k : ℕ} {α : Type u} {S : Type v}
    {M : MultiHeadFA k α S} {w : List α} (hacc : M.Accepts w) :
    Nonempty (MultiHeadRun M w) := by
  rw [MultiHeadFA.accepts_iff] at hacc
  rcases hacc with ⟨cEnd, hreach, hcEnd⟩
  have hbuild : ∀ c, Relation.ReflTransGen M.Step (M.initConfig w) c →
      ∃ (T : ℕ) (st : ℕ → S) (pos : ℕ → Fin k → ℕ),
        st 0 = M.init ∧ (∀ i, pos 0 i = 0) ∧
        (∀ t ≤ T, ∀ i, pos t i ≤ w.length) ∧
        (∀ t < T, ∃ d : Fin k → Move,
          (st (t + 1), d) ∈ M.δ (st t) (fun i => headSym (w.drop (pos t i))) ∧
          ∀ i, pos (t + 1) i = stepPos w.length (pos t i) (d i)) ∧
        c = ⟨st T, fun i => w.drop (pos T i)⟩ := by
    intro c hr
    induction hr with
    | refl =>
      refine ⟨0, fun _ => M.init, fun _ _ => 0, rfl, fun _ => rfl,
        fun _ _ _ => Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _), ?_⟩
      apply MultiHeadFAConfig.ext <;> rfl
    | @tail cm cn _ hstep ih =>
      rcases ih with ⟨T, st, pos, hst0, hpos0, hposle, hsp, hcm⟩
      rw [MultiHeadFA.step_iff] at hstep
      rcases hstep with ⟨d, hmem, htape⟩
      rw [hcm] at hmem htape
      let st' : ℕ → S := fun t => if t ≤ T then st t else cn.state
      let pos' : ℕ → Fin k → ℕ := fun t i =>
        if t ≤ T then pos t i else stepPos w.length (pos T i) (d i)
      refine ⟨T + 1, st', pos', by simp [st', hst0], by intro i; simp [pos', hpos0 i],
        ?_, ?_, ?_⟩
      · intro t ht i
        by_cases htT : t ≤ T
        · simp only [pos', htT, ↓reduceIte]; exact hposle t htT i
        · simp only [pos', htT, ↓reduceIte]; exact stepPos_le w.length _ (d i) (hposle T le_rfl i)
      · intro t ht
        by_cases htT : t < T
        · have ht1 : t + 1 ≤ T := htT
          simp only [st', pos', Nat.le_of_lt htT, ht1, ↓reduceIte]
          exact hsp t htT
        · have heq : t = T := by omega
          subst heq
          refine ⟨d, ?_, ?_⟩
          · simp only [st', pos', le_rfl, Nat.not_succ_le_self, ↓reduceIte]
            exact hmem
          · intro i
            simp only [pos', le_rfl, Nat.not_succ_le_self, ↓reduceIte]
      · apply MultiHeadFAConfig.ext
        · simp [st']
        · funext i
          simp only [pos', Nat.not_succ_le_self, ↓reduceIte]
          rw [htape i, advanceTape_drop_eq_stepPos]
  rcases hbuild cEnd hreach with ⟨T, st, pos, hst0, hpos0, hposle, hsp, hcEndEq⟩
  exact ⟨⟨T, st, pos, hst0, hpos0, hposle, hsp, hcEndEq ▸ hcEnd⟩⟩

/-- Segment transfer for `MultiHeadFA`: if `w₁` and `w₂` have the same length and agree at every
position read during `[a, b)`, the run segment transfers verbatim from `w₁` to `w₂`. -/
theorem MultiHeadRun.transfer_segment {k : ℕ} {α : Type u} {S : Type v}
    {M : MultiHeadFA k α S} {w₁ w₂ : List α} (r : MultiHeadRun M w₁)
    (hlen : w₁.length = w₂.length) {a b : ℕ} (hab : a ≤ b) (hbT : b ≤ r.T)
    (hagree : ∀ t, a ≤ t → t < b → ∀ i,
      headSym (w₂.drop (r.pos t i)) = headSym (w₁.drop (r.pos t i))) :
    Relation.ReflTransGen M.Step
      ⟨r.st a, fun i => w₂.drop (r.pos a i)⟩
      ⟨r.st b, fun i => w₂.drop (r.pos b i)⟩ := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact .refl
  | succ b ih =>
    by_cases h : a ≤ b
    · have hr1 := ih h (by omega) (fun t hat htb => hagree t hat (by omega))
      rcases r.step_spec b (by omega) with ⟨d, hmem, hpos⟩
      have hsym : (fun i => headSym (w₂.drop (r.pos b i))) =
          (fun i => headSym (w₁.drop (r.pos b i))) :=
        funext fun i => hagree b h (Nat.lt_succ_self b) i
      have hstep : M.Step ⟨r.st b, fun i => w₂.drop (r.pos b i)⟩
          ⟨r.st (b + 1), fun i => w₂.drop (r.pos (b + 1) i)⟩ := by
        rw [MultiHeadFA.step_iff]
        refine ⟨d, hsym ▸ hmem, fun i => ?_⟩
        dsimp only
        rw [hpos i, hlen, advanceTape_drop_eq_stepPos]
      exact hr1.tail hstep
    · have ha : a = b + 1 := by omega
      subst ha; exact .refl

/-- Accepting-configuration transfer for `MultiHeadFA`. -/
theorem MultiHeadRun.transfer_accepting {k : ℕ} {α : Type u} {S : Type v}
    {M : MultiHeadFA k α S} {w₁ w₂ : List α} (r : MultiHeadRun M w₁)
    (hagree : ∀ i, headSym (w₂.drop (r.pos r.T i)) = headSym (w₁.drop (r.pos r.T i))) :
    M.IsAcceptingConfig ⟨r.st r.T, fun i => w₂.drop (r.pos r.T i)⟩ := by
  have hacc := r.accepting
  rw [MultiHeadFA.isAcceptingConfig_iff] at hacc ⊢
  have hsym : (fun i => headSym (w₂.drop (r.pos r.T i))) =
      (fun i => headSym (w₁.drop (r.pos r.T i))) := funext hagree
  exact ⟨hacc.1, hsym ▸ hacc.2⟩

/-! ### Macro-step engine for centralized non-returning `nfPCFA(k)` -/

/-- Build an `AllInnate` configuration of `NfPCFA` from innate states and head positions on `w`. -/
@[expose]
def NfPCFA.mkInnateCfg {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (w : List α) (st : (i : Fin k) → S i) (pos : Fin k → ℕ) : NfPCFAConfig k α S where
  state := fun i => .innate (st i)
  tape := fun i => w.drop (pos i)

theorem NfPCFA.mkInnateCfg_init {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (A : NfPCFA k α S) (w : List α) :
    NfPCFA.mkInnateCfg (S := S) w A.init (fun _ => 0) = A.initConfig w := by
  apply NfPCFAConfig.ext <;> rfl

/-- One macro-step of a centralized non-returning `nfPCFA(k)` (querying component `c₀`):
one ordinary step, followed immediately by a non-returning communication step if `c₀` entered
a query state. -/
def NfPCFA.MacroStep {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (A : NfPCFA k α S) (c₀ : Fin k) (w : List α)
    (st : (i : Fin k) → S i) (pos : Fin k → ℕ)
    (st' : (i : Fin k) → S i) (pos' : Fin k → ℕ) : Prop :=
  (∀ i, i ≠ c₀ → ∃ d : Move,
    (.innate (st' i), d) ∈ A.δ i (st i) (headSym (w.drop (pos i))) ∧
    pos' i = stepPos w.length (pos i) d) ∧
  ∃ (st₀ : CompState k (S c₀) c₀) (d₀ : Move),
    (st₀, d₀) ∈ A.δ c₀ (st c₀) (headSym (w.drop (pos c₀))) ∧
    pos' c₀ = stepPos w.length (pos c₀) d₀ ∧
    (st₀ = .innate (st' c₀) ∨
      ∃ (t : S c₀) (j : Fin k) (hne : j ≠ c₀),
        st₀ = .query t j hne ∧ st' c₀ ∈ A.κ c₀ t j (st' j))

theorem NfPCFA.macroStep_iff {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (A : NfPCFA k α S) (c₀ : Fin k) (w : List α)
    (st : (i : Fin k) → S i) (pos : Fin k → ℕ)
    (st' : (i : Fin k) → S i) (pos' : Fin k → ℕ) :
    A.MacroStep c₀ w st pos st' pos' ↔
      (∀ i, i ≠ c₀ → ∃ d : Move,
        (.innate (st' i), d) ∈ A.δ i (st i) (headSym (w.drop (pos i))) ∧
        pos' i = stepPos w.length (pos i) d) ∧
      ∃ (st₀ : CompState k (S c₀) c₀) (d₀ : Move),
        (st₀, d₀) ∈ A.δ c₀ (st c₀) (headSym (w.drop (pos c₀))) ∧
        pos' c₀ = stepPos w.length (pos c₀) d₀ ∧
        (st₀ = .innate (st' c₀) ∨
          ∃ (t : S c₀) (j : Fin k) (hne : j ≠ c₀),
            st₀ = .query t j hne ∧ st' c₀ ∈ A.κ c₀ t j (st' j)) := Iff.rfl

/-- Every `MacroStep` induces 1 or 2 `A.Step false` steps between `mkInnateCfg` configurations. -/
theorem NfPCFA.MacroStep.to_steps {k : ℕ} {α : Type u} {S : Fin k → Type v}
    {A : NfPCFA k α S} {c₀ : Fin k} {w : List α}
    {st st' : (i : Fin k) → S i} {pos pos' : Fin k → ℕ}
    (hm : A.MacroStep c₀ w st pos st' pos') :
    Relation.ReflTransGen (A.Step false)
      (NfPCFA.mkInnateCfg w st pos) (NfPCFA.mkInnateCfg w st' pos') := by
  classical
  rcases hm with ⟨hother, st₀, d₀, hδ0, hpos0, hres0⟩
  rcases hres0 with rfl | ⟨t, j, hne, rfl, hκ⟩
  · refine .head ?_ .refl
    refine NfPCFA.Step.ordinary ((NfPCFAConfig.allInnate_iff _).2 fun _ => rfl) fun i => ?_
    by_cases hi : i = c₀
    · subst hi
      exact ⟨d₀, hδ0, by simp [NfPCFA.mkInnateCfg, hpos0, advanceTape_drop_eq_stepPos]⟩
    · rcases hother i hi with ⟨d, hδ, hp⟩
      exact ⟨d, hδ, by simp [NfPCFA.mkInnateCfg, hp, advanceTape_drop_eq_stepPos]⟩
  · let cMid : NfPCFAConfig k α S :=
      { state := fun i => if h : i = c₀ then h ▸ .query t j hne else .innate (st' i)
        tape := fun i => w.drop (pos' i) }
    have hs1 : A.Step false (NfPCFA.mkInnateCfg w st pos) cMid := by
      refine NfPCFA.Step.ordinary ((NfPCFAConfig.allInnate_iff _).2 fun _ => rfl) fun i => ?_
      by_cases hi : i = c₀
      · subst hi
        refine ⟨d₀, ?_, by simp [cMid, NfPCFA.mkInnateCfg, hpos0, advanceTape_drop_eq_stepPos]⟩
        dsimp only [cMid, NfPCFA.mkInnateCfg]
        simp only [↓reduceDIte]
        exact hδ0
      · rcases hother i hi with ⟨d, hδ, hp⟩
        refine ⟨d, ?_, by simp [cMid, NfPCFA.mkInnateCfg, hp, advanceTape_drop_eq_stepPos]⟩
        dsimp only [cMid, NfPCFA.mkInnateCfg]
        simp only [hi, ↓reduceDIte]
        exact hδ
    have hs2 : A.Step false cMid (NfPCFA.mkInnateCfg w st' pos') := by
      refine NfPCFA.Step.comm ⟨c₀, by simp [cMid]⟩ rfl fun i => ?_
      refine ⟨st' i, rfl, fun h => Bool.noConfusion h.1, fun _ => ?_⟩
      by_cases hi : i = c₀
      · subst hi
        dsimp only [cMid]
        simp only [↓reduceDIte, hne, CompState.innateState_innate]
        exact hκ
      · dsimp only [cMid]
        simp only [hi, ↓reduceDIte]
    exact .head hs1 (.head hs2 .refl)

/-- A macro-step accepting run of a centralized non-returning `nfPCFA(k)` on word `w`. -/
structure NfDcpcfaRun {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (A : NfPCFA k α S) (c₀ : Fin k) (w : List α) where
  /-- Number of macro-steps to acceptance. -/
  T : ℕ
  /-- Innate states of all components at each macro-step `t ≤ T`. -/
  st : ℕ → (i : Fin k) → S i
  /-- Head positions of all components at each macro-step `t ≤ T`. -/
  pos : ℕ → Fin k → ℕ
  /-- Initial states match `A.init`. -/
  st_zero : st 0 = A.init
  /-- Initial head positions are all `0`. -/
  pos_zero : ∀ i, pos 0 i = 0
  /-- Head positions stay within `0 .. w.length`. -/
  pos_le : ∀ t ≤ T, ∀ i, pos t i ≤ w.length
  /-- Each macro-step `t < T` satisfies `A.MacroStep`. -/
  step_spec : ∀ t < T, A.MacroStep c₀ w (st t) (pos t) (st (t + 1)) (pos (t + 1))
  /-- Final configuration at time `T` is accepting. -/
  accepting : A.IsAcceptingConfig (NfPCFA.mkInnateCfg w (st T) (pos T))

theorem NfDcpcfaRun.pos_step_bounds {k : ℕ} {α : Type u} {S : Fin k → Type v}
    {A : NfPCFA k α S} {c₀ : Fin k} {w : List α} (r : NfDcpcfaRun A c₀ w)
    {t : ℕ} (ht : t < r.T) (i : Fin k) :
    r.pos t i ≤ r.pos (t + 1) i ∧ r.pos (t + 1) i ≤ r.pos t i + 1 := by
  rcases r.step_spec t ht with ⟨hother, _, d₀, _, hp0, _⟩
  by_cases hi : i = c₀
  · subst hi
    rw [hp0]
    exact ⟨le_stepPos w.length (r.pos t i) d₀ (r.pos_le t (Nat.le_of_lt ht) i),
      stepPos_le_succ w.length (r.pos t i) d₀⟩
  · rcases hother i hi with ⟨d, _, hp⟩
    rw [hp]
    exact ⟨le_stepPos w.length (r.pos t i) d (r.pos_le t (Nat.le_of_lt ht) i),
      stepPos_le_succ w.length (r.pos t i) d⟩

theorem NfDcpcfaRun.pos_mono {k : ℕ} {α : Type u} {S : Fin k → Type v}
    {A : NfPCFA k α S} {c₀ : Fin k} {w : List α} (r : NfDcpcfaRun A c₀ w)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ r.T) (i : Fin k) :
    r.pos a i ≤ r.pos b i := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact le_rfl
  | succ b ih =>
    by_cases h : a ≤ b
    · exact le_trans (ih h (by omega)) (r.pos_step_bounds (by omega) i).1
    · have ha : a = b + 1 := by omega
      subst ha; exact le_rfl

/-- Convert an accepting run of a centralized non-returning `nfPCFA(k)` into a macro-step
`NfDcpcfaRun`. -/
theorem NfPCFA.exists_dcpcfaRun_of_accepts {k : ℕ} {α : Type u} {S : Fin k → Type v}
    {A : NfPCFA k α S} {c₀ : Fin k} (hcent : A.IsCentralizedAt c₀)
    {w : List α} (hacc : A.Accepts false w) :
    Nonempty (NfDcpcfaRun A c₀ w) := by
  rw [NfPCFA.accepts_iff] at hacc
  rcases hacc with ⟨cEnd, hreach, hcEnd⟩
  -- First convert `ReflTransGen` into a length-indexed micro-step path.
  have hpath : ∀ c₁ c₂, Relation.ReflTransGen (A.Step false) c₁ c₂ →
      ∃ (m : ℕ) (f : ℕ → NfPCFAConfig k α S),
        f 0 = c₁ ∧ f m = c₂ ∧ ∀ t < m, A.Step false (f t) (f (t + 1)) := by
    intro c₁ c₂ hr
    induction hr with
    | refl => exact ⟨0, fun _ => c₁, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | @tail cm cn _ hstep ih =>
      rcases ih with ⟨m, f, hf0, hfm, hsteps⟩
      refine ⟨m + 1, fun t => if t ≤ m then f t else cn, by simp [hf0], by simp, fun t ht => ?_⟩
      by_cases htm : t < m
      · have ht1 : t + 1 ≤ m := htm
        simp only [Nat.le_of_lt htm, ht1, ↓reduceIte]
        exact hsteps t htm
      · have heq : t = m := by omega
        subst heq
        simp only [le_rfl, Nat.not_succ_le_self, ↓reduceIte]
        exact hfm ▸ hstep
  rcases hpath _ _ hreach with ⟨m, f, hf0, hfm, hsteps⟩
  -- Strong induction on remaining micro-steps from any `AllInnate` configuration `mkInnateCfg`.
  have hind : ∀ (n : ℕ) (g : ℕ → NfPCFAConfig k α S)
      (st₀ : (i : Fin k) → S i) (pos₀ : Fin k → ℕ),
      (∀ i, pos₀ i ≤ w.length) →
      g 0 = NfPCFA.mkInnateCfg w st₀ pos₀ →
      A.IsAcceptingConfig (g n) →
      (∀ t < n, A.Step false (g t) (g (t + 1))) →
      ∃ (T : ℕ) (st : ℕ → (i : Fin k) → S i) (pos : ℕ → Fin k → ℕ),
        st 0 = st₀ ∧ pos 0 = pos₀ ∧
        (∀ t ≤ T, ∀ i, pos t i ≤ w.length) ∧
        (∀ t < T, A.MacroStep c₀ w (st t) (pos t) (st (t + 1)) (pos (t + 1))) ∧
        A.IsAcceptingConfig (NfPCFA.mkInnateCfg w (st T) (pos T)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro g st₀ pos₀ hpos0 hg0 hgn hgstep
      cases n with
      | zero =>
        exact ⟨0, fun _ => st₀, fun _ => pos₀, rfl, rfl, fun _ _ => hpos0,
          fun _ h => absurd h (Nat.not_lt_zero _), hg0 ▸ hgn⟩
      | succ n' =>
        have hstep0 : A.Step false (NfPCFA.mkInnateCfg w st₀ pos₀) (g 1) :=
          hg0 ▸ hgstep 0 (Nat.zero_lt_succ n')
        cases hstep0 with
        | comm hq _ _ =>
          rcases hq with ⟨i, hi⟩
          simp [NfPCFA.mkInnateCfg] at hi
        | ordinary _ hord =>
          -- Every `i ≠ c₀` stays innate in `g 1`.
          have hnonq : ∀ i, i ≠ c₀ → ((g 1).state i).isQuery = false := by
            intro i hi
            rcases hord i with ⟨d, hmem, _⟩
            exact (NfPCFA.isCentralizedAt_iff _ _).1 hcent i hi _ _ _ _ hmem
          have hpos1_ex : ∀ i, ∃ d : Move,
              ((g 1).state i, d) ∈ A.δ i (st₀ i) (headSym (w.drop (pos₀ i))) ∧
              (g 1).tape i = w.drop (stepPos w.length (pos₀ i) d) := by
            intro i
            rcases hord i with ⟨d, hmem, htape⟩
            exact ⟨d, hmem, htape.trans (advanceTape_drop_eq_stepPos w (pos₀ i) d)⟩
          choose d1 hd1 htp1 using hpos1_ex
          let pos₁ : Fin k → ℕ := fun i => stepPos w.length (pos₀ i) (d1 i)
          have hpos1_le : ∀ i, pos₁ i ≤ w.length := fun i => stepPos_le w.length _ _ (hpos0 i)
          cases hst0' : (g 1).state c₀ with
          | innate s0' =>
            let st₁ : (i : Fin k) → S i := fun i => ((g 1).state i).innateState
            have hg1 : g 1 = NfPCFA.mkInnateCfg w st₁ pos₁ := by
              apply NfPCFAConfig.ext <;> funext i
              · by_cases hi : i = c₀
                · subst hi; simp [NfPCFA.mkInnateCfg, st₁, hst0']
                · exact CompState.eq_innate_of_isQuery_false (hnonq i hi)
              · exact htp1 i
            have hmacro : A.MacroStep c₀ w st₀ pos₀ st₁ pos₁ := by
              refine ⟨fun i hi => ?_, .innate s0', d1 c₀, ?_, rfl, Or.inl ?_⟩
              · refine ⟨d1 i, ?_, rfl⟩
                have heq := CompState.eq_innate_of_isQuery_false (hnonq i hi)
                simpa [st₁, ← heq] using hd1 i
              · simpa [hst0'] using hd1 c₀
              · simp [st₁, hst0']
            rcases ih n' (Nat.lt_succ_self n') (fun t => g (t + 1)) st₁ pos₁ hpos1_le hg1 hgn
                (fun t ht => hgstep (t + 1) (Nat.succ_lt_succ ht)) with
              ⟨T, st, pos, hstz, hposz, hple, hsp, haccT⟩
            refine ⟨T + 1, fun t => match t with | 0 => st₀ | t + 1 => st t,
              fun t => match t with | 0 => pos₀ | t + 1 => pos t, rfl, rfl, ?_, ?_, haccT⟩
            · intro t ht i
              cases t with
              | zero => exact hpos0 i
              | succ t => exact hple t (by omega) i
            · intro t ht
              cases t with
              | zero => simpa [hstz, hposz] using hmacro
              | succ t => exact hsp t (by omega)
          | query tq jq hne =>
            -- `g 1` is not `AllInnate`, hence `g 1 ≠ g (n' + 1)` so `n' ≥ 1`.
            cases n' with
            | zero =>
              have hall :=
                (NfPCFAConfig.allInnate_iff _).1 ((NfPCFA.isAcceptingConfig_iff _ _).1 hgn).1 c₀
              rw [hst0'] at hall
              exact Bool.noConfusion hall
            | succ n'' =>
              have hstep1 : A.Step false (g 1) (g 2) :=
                hgstep 1 (Nat.succ_lt_succ (Nat.zero_lt_succ n''))
              cases hstep1 with
              | ordinary hinn _ =>
                have hall := (NfPCFAConfig.allInnate_iff _).1 hinn c₀
                rw [hst0'] at hall
                exact Bool.noConfusion hall
              | comm _ htp2 hst2 =>
                let st₂ : (i : Fin k) → S i := fun i => ((g 2).state i).innateState
                have hst2_eq : ∀ i, (g 2).state i = .innate (st₂ i) := by
                  intro i
                  rcases hst2 i with ⟨p, hp, _, _⟩
                  simp [st₂, hp]
                have hst2_other : ∀ i, i ≠ c₀ → st₂ i = ((g 1).state i).innateState := by
                  intro i hi
                  rcases hst2 i with ⟨p, hp, _, hnot⟩
                  have hn := hnot (fun h => Bool.noConfusion h.1)
                  have heq1 := CompState.eq_innate_of_isQuery_false (hnonq i hi)
                  rw [heq1] at hn
                  simp only [st₂, hp, CompState.innateState_innate]
                  exact hn
                have hst2_c0 : st₂ c₀ ∈ A.κ c₀ tq jq (st₂ jq) := by
                  rcases hst2 c₀ with ⟨p, hp, _, hnot⟩
                  have hn := hnot (fun h => Bool.noConfusion h.1)
                  rw [hst0'] at hn
                  have h1 : st₂ c₀ = p := by simp [st₂, hp]
                  rw [h1, hst2_other jq hne]
                  exact hn
                have hg2 : g 2 = NfPCFA.mkInnateCfg w st₂ pos₁ := by
                  apply NfPCFAConfig.ext <;> funext i
                  · exact hst2_eq i
                  · dsimp only [NfPCFA.mkInnateCfg]
                    rw [congrFun htp2 i, htp1 i]
                have hmacro : A.MacroStep c₀ w st₀ pos₀ st₂ pos₁ := by
                  refine ⟨fun i hi => ?_, .query tq jq hne, d1 c₀, ?_, rfl,
                    Or.inr ⟨tq, jq, hne, rfl, hst2_c0⟩⟩
                  · refine ⟨d1 i, ?_, rfl⟩
                    have heq1 := CompState.eq_innate_of_isQuery_false (hnonq i hi)
                    rw [hst2_other i hi, ← heq1]
                    exact hd1 i
                  · simpa [hst0'] using hd1 c₀
                rcases ih n'' (by omega) (fun t => g (t + 2)) st₂ pos₁ hpos1_le hg2 hgn
                    (fun t ht => hgstep (t + 2) (by omega)) with
                  ⟨T, st, pos, hstz, hposz, hple, hsp, haccT⟩
                refine ⟨T + 1, fun t => match t with | 0 => st₀ | t + 1 => st t,
                  fun t => match t with | 0 => pos₀ | t + 1 => pos t, rfl, rfl, ?_, ?_, haccT⟩
                · intro t ht i
                  cases t with
                  | zero => exact hpos0 i
                  | succ t => exact hple t (by omega) i
                · intro t ht
                  cases t with
                  | zero => simpa [hstz, hposz] using hmacro
                  | succ t => exact hsp t (by omega)
  rcases hind m f A.init (fun _ => 0) (fun _ => Nat.zero_le _)
      (hf0.trans (NfPCFA.mkInnateCfg_init A w).symm) (hfm.symm ▸ hcEnd) hsteps with
    ⟨T, st, pos, hst0, hpos0, hple, hsp, haccT⟩
  exact ⟨⟨T, st, pos, hst0, fun i => congrFun hpos0 i, hple, hsp, haccT⟩⟩

/-- Segment transfer for centralized non-returning `nfPCFA(k)`: if `w₁` and `w₂` have the same
length and agree on all symbols read during `[a, b)`, the macro-step run segment transfers
verbatim from `w₁` to `w₂`. -/
theorem NfDcpcfaRun.transfer_segment {k : ℕ} {α : Type u} {S : Fin k → Type v}
    {A : NfPCFA k α S} {c₀ : Fin k} {w₁ w₂ : List α} (r : NfDcpcfaRun A c₀ w₁)
    (hlen : w₁.length = w₂.length) {a b : ℕ} (hab : a ≤ b) (hbT : b ≤ r.T)
    (hagree : ∀ t, a ≤ t → t < b → ∀ i,
      headSym (w₂.drop (r.pos t i)) = headSym (w₁.drop (r.pos t i))) :
    Relation.ReflTransGen (A.Step false)
      (NfPCFA.mkInnateCfg w₂ (r.st a) (r.pos a))
      (NfPCFA.mkInnateCfg w₂ (r.st b) (r.pos b)) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact .refl
  | succ b ih =>
    by_cases h : a ≤ b
    · have hr1 := ih h (by omega) (fun t hat htb => hagree t hat (by omega))
      rcases r.step_spec b (by omega) with ⟨hother, st₀, d₀, hδ0, hpos0, hres0⟩
      have hm2 : A.MacroStep c₀ w₂ (r.st b) (r.pos b) (r.st (b + 1)) (r.pos (b + 1)) := by
        refine ⟨fun i hi => ?_, st₀, d₀, ?_, hlen ▸ hpos0, hres0⟩
        · rcases hother i hi with ⟨d, hδ, hp⟩
          exact ⟨d, (hagree b h (Nat.lt_succ_self b) i).symm ▸ hδ, hlen ▸ hp⟩
        · exact (hagree b h (Nat.lt_succ_self b) c₀).symm ▸ hδ0
      exact hr1.trans hm2.to_steps
    · have ha : a = b + 1 := by omega
      subst ha; exact .refl

/-- Accepting-configuration transfer for `NfDcpcfaRun`. -/
theorem NfDcpcfaRun.transfer_accepting {k : ℕ} {α : Type u} {S : Fin k → Type v}
    {A : NfPCFA k α S} {c₀ : Fin k} {w₁ w₂ : List α} (r : NfDcpcfaRun A c₀ w₁)
    (hagree : ∀ i, headSym (w₂.drop (r.pos r.T i)) = headSym (w₁.drop (r.pos r.T i))) :
    A.IsAcceptingConfig (NfPCFA.mkInnateCfg w₂ (r.st r.T) (r.pos r.T)) := by
  have hacc := r.accepting
  rw [NfPCFA.isAcceptingConfig_iff] at hacc ⊢
  refine ⟨(NfPCFAConfig.allInnate_iff _).2 fun _ => rfl, ?_⟩
  rcases hacc.2 with ⟨i, hi, hδ⟩
  exact ⟨i, hi, by simpa [NfPCFA.mkInnateCfg, hagree i] using hδ⟩

/-! ### Independent deterministic trajectories of non-querying components `j ≠ c₀` -/

/-- Single deterministic transition of component `j` on innate state `s` and tape symbol `a`
(picks the unique element of `A.δ j s a` when nonempty). -/
noncomputable def NfPCFA.compNext {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (A : NfPCFA k α S) (j : Fin k) (s : S j) (a : TapeSymbol α) : Option (S j × Move) :=
  have := Classical.propDecidable
  if h : (A.δ j s a).Nonempty then
    some ((Classical.choose h).1.innateState, (Classical.choose h).2)
  else none

/-- Independent deterministic trajectory of component `j` on word `w`, returning
`some (state, pos)` at macro-step `t` (or `none` if component `j` already halted). -/
noncomputable def NfPCFA.compTrace {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (A : NfPCFA k α S) (j : Fin k) (w : List α) : ℕ → Option (S j × ℕ)
  | 0 => some (A.init j, 0)
  | t + 1 =>
    (A.compTrace j w t).bind fun p =>
      (A.compNext j p.1 (headSym (w.drop p.2))).map fun q =>
        (q.1, stepPos w.length p.2 q.2)

theorem NfPCFA.compNext_eq_of_mem {k : ℕ} {α : Type u} {S : Fin k → Type v}
    {A : NfPCFA k α S} (hdet : A.IsDeterministic) {j : Fin k} {s s' : S j}
    {a : TapeSymbol α} {d : Move} (hmem : (.innate s', d) ∈ A.δ j s a) :
    A.compNext j s a = some (s', d) := by
  classical
  have hne : (A.δ j s a).Nonempty := ⟨(.innate s', d), hmem⟩
  simp only [NfPCFA.compNext, hne, ↓reduceDIte]
  have hspec := Classical.choose_spec hne
  have heq := ((NfPCFA.isDeterministic_iff _).1 hdet).1 j s a hspec hmem
  rw [heq]
  rfl

/-- Along any `NfDcpcfaRun` of a deterministic centralized `nfPCFA(k)`, every non-querying
component `j ≠ c₀` follows `A.compTrace j w` exactly. -/
theorem NfDcpcfaRun.compTrace_eq {k : ℕ} {α : Type u} {S : Fin k → Type v}
    {A : NfPCFA k α S} {c₀ : Fin k} {w : List α} (hdet : A.IsDeterministic)
    (r : NfDcpcfaRun A c₀ w) {j : Fin k} (hj : j ≠ c₀) {t : ℕ} (ht : t ≤ r.T) :
    A.compTrace j w t = some (r.st t j, r.pos t j) := by
  induction t with
  | zero =>
    simp [NfPCFA.compTrace, r.st_zero, r.pos_zero]
  | succ t ih =>
    simp only [NfPCFA.compTrace, ih (by omega), Option.bind_some]
    rcases (r.step_spec t (by omega)).1 j hj with ⟨d, hmem, hpos⟩
    rw [NfPCFA.compNext_eq_of_mem hdet hmem]
    simp [hpos]

/-- Prefix-independence of `compTrace`: if `w₁` and `w₂` have the same length and agree at every
index `< P`, then while `compTrace` stays strictly below `P`, both words produce identical
traces. -/
theorem NfPCFA.compTrace_eq_of_prefix_agree {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (A : NfPCFA k α S) (j : Fin k) {w₁ w₂ : List α} (hlen : w₁.length = w₂.length)
    {P : ℕ} (hagree : ∀ p < P, headSym (w₁.drop p) = headSym (w₂.drop p)) :
    ∀ t, (∀ t' < t, ∀ s p, A.compTrace j w₁ t' = some (s, p) → p < P) →
      A.compTrace j w₁ t = A.compTrace j w₂ t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro hlt
    have ht_eq := ih fun t' ht' => hlt t' (Nat.lt_succ_of_lt ht')
    simp only [NfPCFA.compTrace, ← ht_eq]
    cases htr : A.compTrace j w₁ t with
    | none => rfl
    | some sp =>
      have hp : sp.2 < P := hlt t (Nat.lt_succ_self t) sp.1 sp.2 htr
      simp only [Option.bind_some, hagree sp.2 hp, hlen]

/-- If `compTrace` is `some (s, p)` at `t + 1`, then it was `some (s₀, p₀)` at `t` with
`p₀ ≤ p ≤ p₀ + 1` and `p ≤ w.length`. -/
theorem NfPCFA.compTrace_pred {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (A : NfPCFA k α S) (j : Fin k) (w : List α) {t : ℕ} {s : S j} {p : ℕ}
    (h : A.compTrace j w (t + 1) = some (s, p)) :
    ∃ s₀ p₀ d, A.compTrace j w t = some (s₀, p₀) ∧
      A.compNext j s₀ (headSym (w.drop p₀)) = some (s, d) ∧
      p = stepPos w.length p₀ d := by
  simp only [NfPCFA.compTrace] at h
  cases hprev : A.compTrace j w t with
  | none => simp [hprev] at h
  | some sp₀ =>
    simp only [hprev, Option.bind_some] at h
    cases hnx : A.compNext j sp₀.1 (headSym (w.drop sp₀.2)) with
    | none => simp [hnx] at h
    | some q =>
      simp only [hnx, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨sp₀.1, sp₀.2, q.2, rfl, h.1 ▸ hnx, h.2.symm⟩

/-- Every defined step of `compTrace` has position `≤ w.length`. -/
theorem NfPCFA.compTrace_pos_le {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (A : NfPCFA k α S) (j : Fin k) (w : List α) :
    ∀ t s p, A.compTrace j w t = some (s, p) → p ≤ w.length := by
  intro t
  induction t with
  | zero =>
    intro s p h
    simp only [NfPCFA.compTrace, Option.some.injEq, Prod.mk.injEq] at h
    exact h.2 ▸ Nat.zero_le _
  | succ t ih =>
    intro s p h
    rcases A.compTrace_pred j w h with ⟨s₀, p₀, d, hp0, _, rfl⟩
    exact stepPos_le w.length p₀ d (ih s₀ p₀ hp0)

/-- If `compTrace` is defined at `T`, it is defined at every `t ≤ T`. -/
theorem NfPCFA.compTrace_defined_of_le {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (A : NfPCFA k α S) (j : Fin k) (w : List α) {T : ℕ}
    (hT : (A.compTrace j w T).isSome) :
    ∀ t ≤ T, (A.compTrace j w t).isSome := by
  induction T with
  | zero =>
    intro t ht
    have h0 : t = 0 := by omega
    subst h0; exact hT
  | succ T ih =>
    intro t ht
    by_cases hle : t ≤ T
    · have hprev : (A.compTrace j w T).isSome := by
        rcases Option.isSome_iff_exists.1 hT with ⟨⟨s, p⟩, hsp⟩
        rcases A.compTrace_pred j w hsp with ⟨s₀, p₀, _, hp0, _, _⟩
        rw [hp0]; rfl
      exact ih hprev t hle
    · have heq : t = T + 1 := by omega
      subst heq; exact hT

/-- Stationary-cycle invariance: if `compTrace` on `w` repeats a state while staying at the same
position `p < w.length` from `t₁` to `t₂` (`t₁ < t₂`), then `compTrace` stays at `p` forever
and depends only on `(s, headSym (w.drop p))` — so ANY word `w'` with the same symbol at `p`
starting from any state in the cycle also stays at `p` forever! -/
theorem NfPCFA.compTrace_stuck_cycle {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (A : NfPCFA k α S) (j : Fin k) {w : List α} {t₁ t₂ : ℕ} {s₁ : S j} {p : ℕ}
    (hlt : t₁ < t₂) (hp : p < w.length)
    (h1 : A.compTrace j w t₁ = some (s₁, p))
    (h2 : A.compTrace j w t₂ = some (s₁, p)) :
    ∀ m : ℕ, ∃ s : S j,
      A.compTrace j w (t₁ + m) = some (s, p) ∧
      A.compNext j s (headSym (w.drop p)) =
        some ((Option.getD (A.compTrace j w (t₁ + m + 1)) (s, p)).1, .stay) := by
  let q := t₂ - t₁
  have hq : 0 < q := by omega
  -- First show `compTrace` stays at `p` with `.stay` moves throughout `[t₁, t₂)`.
  have hpos_mono : ∀ a b sa pa sb pb, a ≤ b →
      A.compTrace j w a = some (sa, pa) → A.compTrace j w b = some (sb, pb) → pa ≤ pb := by
    intro a b
    induction b with
    | zero =>
      intro sa pa sb pb hab ha hb
      have h0 : a = 0 := by omega
      subst h0; rw [ha] at hb; cases hb; exact le_rfl
    | succ b ih =>
      intro sa pa sb pb hab ha hb
      by_cases h : a ≤ b
      · rcases A.compTrace_pred j w hb with ⟨s₀, p₀, d, hp0, _, rfl⟩
        exact le_trans (ih sa pa s₀ p₀ h ha hp0)
          (le_stepPos w.length p₀ d (A.compTrace_pos_le j w b s₀ p₀ hp0))
      · have heq : a = b + 1 := by omega
        subst heq; rw [ha] at hb; cases hb; exact le_rfl
  have hseg : ∀ r < q, ∃ s s', A.compTrace j w (t₁ + r) = some (s, p) ∧
      A.compTrace j w (t₁ + r + 1) = some (s', p) ∧
      A.compNext j s (headSym (w.drop p)) = some (s', .stay) := by
    intro r hr
    have hdef2 : (A.compTrace j w t₂).isSome := by rw [h2]; rfl
    rcases Option.isSome_iff_exists.1 (A.compTrace_defined_of_le j w hdef2 (t₁ + r) (by omega))
      with ⟨⟨s, pr⟩, hsr⟩
    rcases Option.isSome_iff_exists.1
      (A.compTrace_defined_of_le j w hdef2 (t₁ + r + 1) (by omega)) with ⟨⟨s', pr'⟩, hsr'⟩
    have hpr_eq : pr = p :=
      le_antisymm (hpos_mono (t₁ + r) t₂ s pr s₁ p (by omega) hsr h2)
        (hpos_mono t₁ (t₁ + r) s₁ p s pr (by omega) h1 hsr)
    have hpr'_eq : pr' = p :=
      le_antisymm (hpos_mono (t₁ + r + 1) t₂ s' pr' s₁ p (by omega) hsr' h2)
        (hpos_mono t₁ (t₁ + r + 1) s₁ p s' pr' (by omega) h1 hsr')
    subst hpr_eq; subst hpr'_eq
    rcases A.compTrace_pred j w hsr' with ⟨s₀, p₀, d, hp0, hnx, hsp⟩
    rw [hsr] at hp0
    rcases Prod.mk.inj (Option.some.inj hp0) with ⟨rfl, rfl⟩
    have hd : d = .stay := move_eq_stay_of_stepPos_eq hp hsp.symm
    subst hd
    exact ⟨s, s', hsr, hsr', hnx⟩
  -- Periodic extension to all `m : ℕ`.
  have hper : ∀ m : ℕ, A.compTrace j w (t₁ + m) = A.compTrace j w (t₁ + m % q) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hr : m % q < q := Nat.mod_lt m hq
      rcases hseg (m % q) hr with ⟨s, s', hsr, hsr', hnx⟩
      have hstep_m : A.compTrace j w (t₁ + m + 1) = some (s', p) := by
        simp only [NfPCFA.compTrace, ih, hsr, Option.bind_some, hnx, Option.map_some, stepPos_stay]
      have hmod : (m + 1) % q = if m % q + 1 < q then m % q + 1 else 0 := by
        by_cases hlt' : m % q + 1 < q
        · simp only [hlt', ↓reduceIte]
          rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < q by omega), Nat.mod_eq_of_lt hlt']
        · have heq : m % q + 1 = q := by omega
          simp only [hlt', ↓reduceIte]
          have hdvd : q ∣ m + 1 := by
            have hdm := Nat.div_add_mod m q
            refine ⟨m / q + 1, ?_⟩
            have hmul : q * (m / q + 1) = q * (m / q) + q := Nat.mul_succ q (m / q)
            omega
          exact Nat.mod_eq_zero_of_dvd hdvd
      rw [← Nat.add_assoc, hstep_m, hmod]
      split_ifs with hlt'
      · exact hsr'.symm
      · have heq : m % q + 1 = q := by omega
        have ht2eq : t₁ + (m % q) + 1 = t₂ := by
          have : t₁ + q = t₂ := by dsimp only [q]; omega
          omega
        rw [ht2eq] at hsr'
        rw [h2] at hsr'
        cases Option.some.inj hsr'
        simpa using h1.symm
  intro m
  have hr : m % q < q := Nat.mod_lt m hq
  rcases hseg (m % q) hr with ⟨s, s', hsr, hsr', hnx⟩
  refine ⟨s, (hper m).trans hsr, ?_⟩
  have hnext : A.compTrace j w (t₁ + m + 1) = some (s', p) := by
    simp only [NfPCFA.compTrace, hper m, hsr, Option.bind_some, hnx, Option.map_some, stepPos_stay]
  rw [hnext]
  exact hnx

/-- Pigeonhole stuckness lemma: if component `j ≠ c₀` stays inside fewer than `m` cells during
`[t_a, t_b]` with `t_b - t_a ≥ |S j| * m` and `pos t_b j < w.length`, then `j` is permanently
stuck at `pos t_b j` from `t_b` onward — AND any deterministic run `r'` on another word `w'`
agreeing on `(st, pos, headSym)` at any time `t_b'` also stays stuck at `pos t_b j` forever! -/
theorem NfDcpcfaRun.stuck_of_bounded {k : ℕ} {α : Type u} {S : Fin k → Type v}
    {A : NfPCFA k α S} {c₀ : Fin k} {w : List α} (hdet : A.IsDeterministic)
    {j : Fin k} (hj : j ≠ c₀) [Fintype (S j)]
    (r : NfDcpcfaRun A c₀ w) {t_a t_b m : ℕ}
    (hab : t_a ≤ t_b) (hbT : t_b ≤ r.T)
    (hplt : r.pos t_b j < w.length)
    (hspan : r.pos t_b j - r.pos t_a j < m)
    (hsteps : Fintype.card (S j) * m ≤ t_b - t_a) :
    (∀ t, t_b ≤ t → t ≤ r.T → r.pos t j = r.pos t_b j) ∧
    (∀ {w' : List α} (r' : NfDcpcfaRun A c₀ w') {t_b' : ℕ}, t_b' ≤ r'.T →
      r'.pos t_b' j = r.pos t_b j →
      r'.st t_b' j = r.st t_b j →
      headSym (w'.drop (r.pos t_b j)) = headSym (w.drop (r.pos t_b j)) →
      ∀ t, t_b' ≤ t → t ≤ r'.T → r'.pos t j = r.pos t_b j) := by
  let Mj := Fintype.card (S j)
  let N := Mj * m
  have hfin : Fintype.card (S j × Fin m) < (Finset.univ : Finset (Fin (N + 1))).card := by
    simp [N, Mj]
  let f : Fin (N + 1) → S j × Fin m := fun idx =>
    (r.st (t_a + idx.val) j,
      ⟨r.pos (t_a + idx.val) j - r.pos t_a j, by
        have hidx : idx.val ≤ N := Nat.lt_succ_iff.1 idx.isLt
        have hle : r.pos (t_a + idx.val) j ≤ r.pos t_b j :=
          r.pos_mono (by dsimp only [N, Mj] at hidx; omega) hbT j
        omega⟩)
  rcases exists_ne_of_card_lt f hfin with ⟨i₁, _, i₂, _, hne, heq⟩
  have hi₁_le : i₁.val ≤ t_b - t_a := by
    have := Nat.lt_succ_iff.1 i₁.isLt; dsimp only [N, Mj] at this; omega
  have hi₂_le : i₂.val ≤ t_b - t_a := by
    have := Nat.lt_succ_iff.1 i₂.isLt; dsimp only [N, Mj] at this; omega
  -- WLOG `i₁ < i₂`.
  have hex : ∃ t₁ t₂, t_a ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ t_b ∧
      r.st t₁ j = r.st t₂ j ∧ r.pos t₁ j = r.pos t₂ j := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · refine ⟨t_a + i₁.val, t_a + i₂.val, by omega, by omega, by omega,
        congrArg Prod.fst heq, ?_⟩
      have hsub := congrArg (fun x => x.2.val) heq
      dsimp only [f] at hsub
      have h1 := r.pos_mono (a := t_a) (b := t_a + i₁.val) (by omega) (by omega) j
      have h2 := r.pos_mono (a := t_a) (b := t_a + i₂.val) (by omega) (by omega) j
      omega
    · refine ⟨t_a + i₂.val, t_a + i₁.val, by omega, by omega, by omega,
        (congrArg Prod.fst heq).symm, ?_⟩
      have hsub := (congrArg (fun x => x.2.val) heq).symm
      dsimp only [f] at hsub
      have h1 := r.pos_mono (a := t_a) (b := t_a + i₁.val) (by omega) (by omega) j
      have h2 := r.pos_mono (a := t_a) (b := t_a + i₂.val) (by omega) (by omega) j
      omega
  rcases hex with ⟨t₁, t₂, _, ht12, ht2b, hst12, hpos12⟩
  have hp1_lt : r.pos t₁ j < w.length :=
    lt_of_le_of_lt (r.pos_mono (by omega) hbT j) hplt
  have hcyc := A.compTrace_stuck_cycle j ht12 hp1_lt
    (r.compTrace_eq hdet hj (by omega))
    (hst12 ▸ hpos12 ▸ r.compTrace_eq hdet hj (by omega))
  have hpos_tb : r.pos t_b j = r.pos t₁ j := by
    rcases hcyc (t_b - t₁) with ⟨s, htr, _⟩
    rw [show t₁ + (t_b - t₁) = t_b by omega, r.compTrace_eq hdet hj hbT] at htr
    exact (Prod.mk.inj (Option.some.inj htr)).2
  -- Show any run matching `(r.st (t₁ + u) j, r.pos t₁ j, headSym)` at `t_b'` stays at `r.pos t₁ j`.
  have htransfer : ∀ {w' : List α} (r' : NfDcpcfaRun A c₀ w') {t_b' : ℕ} (hb' : t_b' ≤ r'.T),
      r'.pos t_b' j = r.pos t_b j →
      r'.st t_b' j = r.st t_b j →
      headSym (w'.drop (r.pos t_b j)) = headSym (w.drop (r.pos t_b j)) →
      ∀ m', t_b' + m' ≤ r'.T →
        r'.pos (t_b' + m') j = r.pos t₁ j ∧
        A.compTrace j w (t₁ + (t_b - t₁ + m')) = some (r'.st (t_b' + m') j, r.pos t₁ j) := by
    intro w' r' t_b' hb' hpos' hst' hsym' m'
    induction m' with
    | zero =>
      intro _
      refine ⟨hpos'.trans hpos_tb, ?_⟩
      rw [Nat.add_zero, Nat.add_zero, show t₁ + (t_b - t₁) = t_b by omega,
        r.compTrace_eq hdet hj hbT, hst', hpos_tb]
    | succ m' ih =>
      intro hle'
      rcases ih (by omega) with ⟨hp_m, htr_m⟩
      rcases hcyc (t_b - t₁ + m') with ⟨sc, htr_c, hnx_c⟩
      rw [htr_m] at htr_c
      have hsc : sc = r'.st (t_b' + m') j := (Prod.mk.inj (Option.some.inj htr_c)).1.symm
      subst hsc
      rcases (r'.step_spec (t_b' + m') (by omega)).1 j hj with ⟨d', hmem', hpos_next'⟩
      have hnx' := NfPCFA.compNext_eq_of_mem hdet hmem'
      rw [hp_m, ← hpos_tb, hsym', hpos_tb, hnx_c] at hnx'
      rcases Prod.mk.inj (Option.some.inj hnx') with ⟨hst_eq, hd_stay⟩
      have hpos_eq : r'.pos (t_b' + (m' + 1)) j = r.pos t₁ j := by
        rw [← Nat.add_assoc, hpos_next', hp_m, ← hd_stay]; rfl
      refine ⟨hpos_eq, ?_⟩
      have htr_next : A.compTrace j w (t₁ + (t_b - t₁ + m') + 1) =
          some (r'.st (t_b' + (m' + 1)) j, r.pos t₁ j) := by
        rw [NfPCFA.compTrace, htr_m, Option.bind_some, hnx_c, Option.map_some, stepPos_stay]
        rw [show t_b' + (m' + 1) = t_b' + m' + 1 by omega, hst_eq]
      rw [show t₁ + (t_b - t₁ + (m' + 1)) = t₁ + (t_b - t₁ + m') + 1 by omega]
      exact htr_next
  refine ⟨fun t ht htT => ?_, fun {w'} r' {t_b'} hb' hp' hs' hsym' t ht htT => ?_⟩
  · have h := (htransfer r hbT rfl rfl rfl (t - t_b) (by omega)).1
    rw [show t_b + (t - t_b) = t by omega] at h
    exact h.trans hpos_tb.symm
  · have h := (htransfer r' hb' hp' hs' hsym' (t - t_b') (by omega)).1
    rw [show t_b' + (t - t_b') = t by omega] at h
    exact h.trans hpos_tb.symm

/-- Rational-speed traversal bounds across a contiguous unary block `[P₀, P₀ + N)` of symbol
`a_blk`: if a non-querying component `j` with `M_j = |S j|` reaches `P₀ + N` at first time
`T_out`, then `j` has an integer period `p_j ∈ [1, M_j]` and displacement `d_j ∈ [1, p_j]` with
`p_j * N ≤ d_j * T_out + 2 * M_j ^ 2` and `d_j * T_out ≤ p_j * N + M_j ^ 2 * (P₀ + 2)`. -/
theorem NfPCFA.compTrace_unary_block_speed {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (A : NfPCFA k α S) (j : Fin k) [Fintype (S j)]
    {w : List α} {a_blk : α} {P₀ N T_out : ℕ} {s_out : S j}
    (hPN : P₀ + N ≤ w.length)
    (hN : Fintype.card (S j) + 1 ≤ N)
    (hblk : ∀ p, P₀ ≤ p → p < P₀ + N → headSym (w.drop p) = .sym a_blk)
    (hreach : A.compTrace j w T_out = some (s_out, P₀ + N))
    (hfirst : ∀ t < T_out, ∃ s p, A.compTrace j w t = some (s, p) ∧ p < P₀ + N) :
    ∃ p_j d_j : ℕ,
      1 ≤ p_j ∧ p_j ≤ Fintype.card (S j) ∧
      1 ≤ d_j ∧ d_j ≤ p_j ∧
      p_j * N ≤ d_j * T_out + 2 * (Fintype.card (S j)) ^ 2 ∧
      d_j * T_out ≤ p_j * N + (Fintype.card (S j)) ^ 2 * (P₀ + 2) := by
  classical
  let Mj := Fintype.card (S j)
  have hMj_pos : 1 ≤ Mj := Fintype.card_pos_iff.2 ⟨A.init j⟩
  -- Extract state/pos functions on `t ≤ T_out`.
  have hdef : ∀ t ≤ T_out, (A.compTrace j w t).isSome :=
    A.compTrace_defined_of_le j w (by rw [hreach]; rfl)
  let stF : ℕ → S j := fun t => (Option.getD (A.compTrace j w t) (A.init j, 0)).1
  let posF : ℕ → ℕ := fun t => (Option.getD (A.compTrace j w t) (A.init j, 0)).2
  have htr_eq : ∀ t ≤ T_out, A.compTrace j w t = some (stF t, posF t) := by
    intro t ht
    rcases Option.isSome_iff_exists.1 (hdef t ht) with ⟨⟨s, p⟩, hsp⟩
    simp [stF, posF, hsp]
  have hpos_step : ∀ t < T_out, posF t ≤ posF (t + 1) ∧ posF (t + 1) ≤ posF t + 1 := by
    intro t ht
    rcases A.compTrace_pred j w (htr_eq (t + 1) (by omega)) with ⟨s₀, p₀, d, hp0, _, hsp⟩
    rw [htr_eq t (by omega)] at hp0
    rcases Prod.mk.inj (Option.some.inj hp0) with ⟨rfl, rfl⟩
    rw [hsp]
    exact ⟨le_stepPos w.length (posF t) d (A.compTrace_pos_le j w t _ _ (htr_eq t (by omega))),
      stepPos_le_succ w.length (posF t) d⟩
  have hpos_mono : ∀ a b, a ≤ b → b ≤ T_out → posF a ≤ posF b := by
    intro a b hab hb
    induction b with
    | zero =>
      have h0 : a = 0 := by omega
      subst h0; exact le_rfl
    | succ b ih =>
      by_cases h : a ≤ b
      · exact le_trans (ih h (by omega)) (hpos_step b (by omega)).1
      · have heq : a = b + 1 := by omega
        subst heq; exact le_rfl
  have hpos0 : posF 0 = 0 := by simp [posF, NfPCFA.compTrace]
  have hposT : posF T_out = P₀ + N := by
    have h := htr_eq T_out le_rfl
    rw [hreach] at h
    exact (Prod.mk.inj (Option.some.inj h)).2.symm
  -- First time `τ₀` reaching `P₀`.
  rcases first_reach_nat hpos0 hpos_step (show P₀ ≤ posF T_out by omega) with
    ⟨τ₀, hτ₀_le, hpos_τ₀, hlt_τ₀, _⟩
  -- Bound `τ₀ ≤ Mj * P₀` (otherwise Pigeonhole in `[0, P₀)` traps `compTrace` below `P₀`).
  have hτ₀_bound : τ₀ ≤ Mj * P₀ := by
    by_contra hgt
    push Not at hgt
    have hfin : Fintype.card (S j × Fin P₀) < (Finset.univ : Finset (Fin (Mj * P₀ + 1))).card := by
      simp [Mj]
    let f : Fin (Mj * P₀ + 1) → S j × Fin P₀ := fun idx =>
      (stF idx.val, ⟨posF idx.val, hlt_τ₀ idx.val (by omega)⟩)
    rcases exists_ne_of_card_lt f hfin with ⟨i₁, _, i₂, _, hne, heq⟩
    have hex : ∃ a b, a < b ∧ b ≤ Mj * P₀ ∧ stF a = stF b ∧ posF a = posF b := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt'
      · exact ⟨i₁.val, i₂.val, hlt, by omega, congrArg (fun x => x.1) heq,
          congrArg (fun x => x.2.val) heq⟩
      · exact ⟨i₂.val, i₁.val, hgt', by omega, (congrArg (fun x => x.1) heq).symm,
          (congrArg (fun x => x.2.val) heq).symm⟩
    rcases hex with ⟨a, b, hab, hb_le, hstab, hposab⟩
    have hpa_lt : posF a < w.length := lt_of_lt_of_le (hlt_τ₀ a (by omega)) (by omega)
    have hcyc := A.compTrace_stuck_cycle j hab hpa_lt (htr_eq a (by omega))
      (hstab ▸ hposab ▸ htr_eq b (by omega))
    rcases hcyc (T_out - a) with ⟨sc, htrc, _⟩
    rw [show a + (T_out - a) = T_out by omega, hreach] at htrc
    have hcontra : posF a = P₀ + N := (Prod.mk.inj (Option.some.inj htrc)).2.symm
    have := hlt_τ₀ a (by omega)
    omega
  -- Check `τ₀ + Mj < T_out` (since `posF (τ₀ + Mj) ≤ P₀ + Mj < P₀ + N = posF T_out`).
  have hpos_add : ∀ t u, t + u ≤ T_out → posF (t + u) ≤ posF t + u := by
    intro t u
    induction u with
    | zero => intro _; simp
    | succ u ih =>
      intro hle
      have h1 := (hpos_step (t + u) (by omega)).2
      have h2 := ih (by omega)
      rw [← Nat.add_assoc]
      omega
  have hτ₀_Mj_lt : τ₀ + Mj < T_out := by
    by_contra hge
    push Not at hge
    have h1 := hpos_add τ₀ (T_out - τ₀) (by omega)
    rw [show τ₀ + (T_out - τ₀) = T_out by omega, hposT, hpos_τ₀] at h1
    dsimp only [Mj] at hge h1 ⊢
    omega
  -- Pigeonhole on `stF (τ₀ + idx)` for `idx : Fin (Mj + 1)`.
  have hfin2 : Fintype.card (S j) < (Finset.univ : Finset (Fin (Mj + 1))).card := by
    simp [Mj]
  rcases exists_ne_of_card_lt (fun idx : Fin (Mj + 1) => stF (τ₀ + idx.val)) hfin2 with
    ⟨i₁, _, i₂, _, hne, heq⟩
  have hex2 : ∃ τ₁ τ₂, τ₀ ≤ τ₁ ∧ τ₁ < τ₂ ∧ τ₂ ≤ τ₀ + Mj ∧ stF τ₁ = stF τ₂ := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt'
    · exact ⟨τ₀ + i₁.val, τ₀ + i₂.val, by omega, by omega, by omega, heq⟩
    · exact ⟨τ₀ + i₂.val, τ₀ + i₁.val, by omega, by omega, by omega, heq.symm⟩
  rcases hex2 with ⟨τ₁, τ₂, hτ₀₁, hτ₁₂, hτ₂_le, hst₁₂⟩
  let p_j := τ₂ - τ₁
  let d_j := posF τ₂ - posF τ₁
  have hp_pos : 1 ≤ p_j := by omega
  have hp_le : p_j ≤ Mj := by omega
  have hpos₁₂_le : posF τ₁ ≤ posF τ₂ := hpos_mono τ₁ τ₂ (by omega) (by omega)
  have hd_le : d_j ≤ p_j := by
    have := hpos_add τ₁ p_j (by omega)
    rw [show τ₁ + p_j = τ₂ by omega] at this
    omega
  have hpos₁_ge : P₀ ≤ posF τ₁ := hpos_τ₀ ▸ hpos_mono τ₀ τ₁ hτ₀₁ (by omega)
  have hpos₁_le : posF τ₁ ≤ P₀ + Mj := by
    have := hpos_add τ₀ (τ₁ - τ₀) (by omega)
    rw [show τ₀ + (τ₁ - τ₀) = τ₁ by omega, hpos_τ₀] at this
    omega
  have hpos₂_lt : posF τ₂ < P₀ + N := by
    have := hpos_add τ₀ (τ₂ - τ₀) (by omega)
    rw [show τ₀ + (τ₂ - τ₀) = τ₂ by omega, hpos_τ₀] at this
    omega
  -- `d_j ≥ 1` (otherwise `posF τ₁ = posF τ₂ < P₀ + N` traps `compTrace` forever).
  have hd_pos : 1 ≤ d_j := by
    by_contra h0
    have hpeq : posF τ₁ = posF τ₂ := by omega
    have hcyc := A.compTrace_stuck_cycle j hτ₁₂ (lt_of_lt_of_le (by omega) hPN)
      (htr_eq τ₁ (by omega)) (hst₁₂ ▸ hpeq ▸ htr_eq τ₂ (by omega))
    rcases hcyc (T_out - τ₁) with ⟨sc, htrc, _⟩
    rw [show τ₁ + (T_out - τ₁) = T_out by omega, hreach] at htrc
    have : posF τ₁ = P₀ + N := (Prod.mk.inj (Option.some.inj htrc)).2.symm
    omega
  -- Periodic traversal formula for all `m ≤ T_out - τ₁`.
  have hper : ∀ m, τ₁ + m ≤ T_out →
      stF (τ₁ + m) = stF (τ₁ + m % p_j) ∧
      posF (τ₁ + m) = posF τ₁ + (m / p_j) * d_j + (posF (τ₁ + m % p_j) - posF τ₁) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hle
      rcases ih (by omega) with ⟨hst_m, hpos_m⟩
      let r := m % p_j
      have hr_lt : r < p_j := Nat.mod_lt m (by omega)
      -- Both `τ₁ + m` and `τ₁ + r` are inside the unary block `[P₀, P₀ + N)`.
      have hlt_m : posF (τ₁ + m) < P₀ + N := by
        rcases hfirst (τ₁ + m) (by omega) with ⟨s', p', hsp', hp'⟩
        rw [htr_eq (τ₁ + m) (by omega)] at hsp'
        exact (Prod.mk.inj (Option.some.inj hsp')).2 ▸ hp'
      have hge_m : P₀ ≤ posF (τ₁ + m) :=
        le_trans hpos₁_ge (hpos_mono τ₁ (τ₁ + m) (by omega) (by omega))
      have hlt_r : posF (τ₁ + r) < P₀ + N :=
        lt_of_le_of_lt (hpos_mono (τ₁ + r) τ₂ (by omega) (by omega)) hpos₂_lt
      have hge_r : P₀ ≤ posF (τ₁ + r) :=
        le_trans hpos₁_ge (hpos_mono τ₁ (τ₁ + r) (by omega) (by omega))
      -- Compare the transitions from `τ₁ + m` and `τ₁ + r`.
      rcases A.compTrace_pred j w (htr_eq (τ₁ + m + 1) (by omega)) with
        ⟨s_m, p_m, dm, htrm, hnxm, hspm⟩
      rw [htr_eq (τ₁ + m) (by omega)] at htrm
      rcases Prod.mk.inj (Option.some.inj htrm) with ⟨rfl, rfl⟩
      rcases A.compTrace_pred j w (htr_eq (τ₁ + r + 1) (by omega)) with
        ⟨s_r, p_r, dr, htrr, hnxr, hspr⟩
      rw [htr_eq (τ₁ + r) (by omega)] at htrr
      rcases Prod.mk.inj (Option.some.inj htrr) with ⟨rfl, rfl⟩
      rw [hblk _ hge_m hlt_m, hst_m] at hnxm
      rw [hblk _ hge_r hlt_r] at hnxr
      rw [hnxr] at hnxm
      rcases Prod.mk.inj (Option.some.inj hnxm) with ⟨hst_next, hd_eq⟩
      subst hd_eq
      have hinc_eq : posF (τ₁ + m + 1) - posF (τ₁ + m) = posF (τ₁ + r + 1) - posF (τ₁ + r) := by
        rw [hspm, hspr]
        cases dr with
        | stay => simp
        | right =>
          have h1 : posF (τ₁ + m) < w.length := lt_of_lt_of_le hlt_m hPN
          have h2 : posF (τ₁ + r) < w.length := lt_of_lt_of_le hlt_r hPN
          simp only [stepPos_right]
          omega
      have hpos_r_ge : posF τ₁ ≤ posF (τ₁ + r) := hpos_mono τ₁ (τ₁ + r) (by omega) (by omega)
      have hpos_r_step : posF (τ₁ + r) ≤ posF (τ₁ + r + 1) := (hpos_step (τ₁ + r) (by omega)).1
      have hpos_m_step : posF (τ₁ + m) ≤ posF (τ₁ + m + 1) := (hpos_step (τ₁ + m) (by omega)).1
      have hpos_succ : posF (τ₁ + (m + 1)) =
          posF τ₁ + (m / p_j) * d_j + (posF (τ₁ + r + 1) - posF τ₁) := by
        rw [← Nat.add_assoc]
        dsimp only [r] at hpos_m hpos_r_ge hpos_r_step hinc_eq ⊢
        omega
      by_cases hwrap : r + 1 < p_j
      · have hdiv : (m + 1) / p_j = m / p_j := by
          have := Nat.div_add_mod m p_j
          have h1 : m + 1 = p_j * (m / p_j) + (r + 1) := by dsimp only [r]; omega
          rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hwrap, Nat.add_zero]
        have hmod : (m + 1) % p_j = r + 1 := by
          have := Nat.div_add_mod m p_j
          have h1 : m + 1 = p_j * (m / p_j) + (r + 1) := by dsimp only [r]; omega
          rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
        rw [hdiv, hmod, ← Nat.add_assoc]
        exact ⟨hst_next.symm, by simpa [Nat.add_assoc] using hpos_succ⟩
      · have hr_eq : r + 1 = p_j := by omega
        have hmul1 : m + 1 = p_j * (m / p_j + 1) := by
          have hdm := Nat.div_add_mod m p_j
          have hms : p_j * (m / p_j + 1) = p_j * (m / p_j) + p_j := Nat.mul_succ _ _
          dsimp only [r] at hr_eq
          omega
        have hdiv : (m + 1) / p_j = m / p_j + 1 := by
          rw [hmul1, Nat.mul_div_cancel_left _ (by omega)]
        have hmod : (m + 1) % p_j = 0 := by
          rw [hmul1, Nat.mul_mod_right]
        have hτ2eq : τ₁ + r + 1 = τ₂ := by omega
        simp only [hdiv, hmod, Nat.add_zero, Nat.sub_self]
        refine ⟨?_, ?_⟩
        · rw [← Nat.add_assoc]
          exact hst_next.symm.trans (by rw [hτ2eq, ← hst₁₂])
        · rw [hpos_succ, hτ2eq]
          have hsm : (m / p_j + 1) * d_j = (m / p_j) * d_j + d_j := Nat.succ_mul _ _
          dsimp only [d_j] at hsm ⊢
          omega
  -- Instantiate at `m = T_out - τ₁` and read off both linear inequalities.
  let m := T_out - τ₁
  have hm_eq : τ₁ + m = T_out := by omega
  have hpos_end := (hper m (by omega)).2
  rw [hm_eq, hposT] at hpos_end
  let q := m / p_j
  let r := m % p_j
  have hm_decomp : m = q * p_j + r := by
    have := Nat.div_add_mod m p_j
    dsimp only [q, r]; nlinarith
  have hr_lt : r < p_j := Nat.mod_lt m (by omega)
  have hδ_le : posF (τ₁ + r) - posF τ₁ ≤ d_j := by
    have := hpos_mono (τ₁ + r) τ₂ (by omega) (by omega)
    omega
  have hΔ_le : posF τ₁ - P₀ ≤ Mj := by omega
  have hN_eq : N = (posF τ₁ - P₀) + q * d_j + (posF (τ₁ + r) - posF τ₁) := by
    dsimp only [q, r] at hpos_end ⊢
    omega
  have hτ₁_le : τ₁ ≤ Mj * P₀ + Mj := by omega
  refine ⟨p_j, d_j, hp_pos, hp_le, hd_pos, hd_le, ?_, ?_⟩
  · -- Lower bound: `p_j * N ≤ d_j * T_out + 2 * Mj ^ 2`.
    have h1 : p_j * N = p_j * (q * d_j) + p_j * ((posF τ₁ - P₀) + (posF (τ₁ + r) - posF τ₁)) := by
      rw [hN_eq]; ring
    have h2 : d_j * T_out = p_j * (q * d_j) + d_j * (τ₁ + r) := by
      have hT : T_out = τ₁ + q * p_j + r := by omega
      rw [hT]; ring
    have h3 : p_j * ((posF τ₁ - P₀) + (posF (τ₁ + r) - posF τ₁)) ≤
      2 * (Fintype.card (S j)) ^ 2 := by
      calc p_j * ((posF τ₁ - P₀) + (posF (τ₁ + r) - posF τ₁))
          ≤ Mj * (Mj + Mj) := Nat.mul_le_mul hp_le (by omega)
        _ = 2 * (Fintype.card (S j)) ^ 2 := by dsimp only [Mj]; ring
    omega
  · -- Upper bound: `d_j * T_out ≤ p_j * N + Mj ^ 2 * (P₀ + 2)`.
    have h1 : p_j * (q * d_j) ≤ p_j * N :=
      Nat.mul_le_mul_left p_j (by omega)
    have h2 : d_j * T_out = p_j * (q * d_j) + d_j * (τ₁ + r) := by
      have hT : T_out = τ₁ + q * p_j + r := by omega
      rw [hT]; ring
    have h3 : d_j * (τ₁ + r) ≤ (Fintype.card (S j)) ^ 2 * (P₀ + 2) := by
      have hd_le_M : d_j ≤ Mj := le_trans hd_le hp_le
      calc d_j * (τ₁ + r) ≤ Mj * (Mj * P₀ + Mj + Mj) := Nat.mul_le_mul hd_le_M (by omega)
        _ = (Fintype.card (S j)) ^ 2 * (P₀ + 2) := by dsimp only [Mj]; ring
    omega

end Papers.arxiv_2606_26684
