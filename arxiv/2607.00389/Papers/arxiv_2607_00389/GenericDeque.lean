module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshiharu Minematsu, Shunsuke Inenaga,
   "Efficient LCE Queries and Lexicographic Minimizers on Sliding Suffix Trees",
   arXiv:2607.00389, https://arxiv.org/abs/2607.00389. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.StateTransition.Refinement
public import Papers.arxiv_2607_00389.Defs

/-!
# Generic Monotone Deque Layer for Sliding Minimizers

Formalization of Section 4.2 (Lemma 4, `lem:generic-deque`) from Minematsu and Inenaga,
*Efficient LCE Queries and Lexicographic Minimizers on Sliding Suffix Trees* (`arXiv:2607.00389`).

Given any data structure maintaining an active key `key(p)` for every active valid `k`-mer
position `p` such that active `k`-mers can be compared lexicographically in constant time via
their keys (`main.tex:344-347`), the monotone deque layer maintains the leftmost lexicographic
minimizer in `O(d)` space with amortized `O(1)` time per slide and worst-case `O(1)` query time.

## Main definitions

* `popExpired`, `popLargerBack`, `dequeSlide`, `dequeQuery`: pure monotone-deque operations
  retaining equal keys to preserve leftmost tie-breaking (`main.tex:357-365`).
* `DequeInv`: the five-part monotone-deque invariant (active positions, matching keys, strictly
  increasing positions, non-decreasing `k`-mers, and strict dominance of omitted positions).
* `SlidingMinOp`, `slidingMinimizerSpec`: streaming leftmost lexicographic `k`-mer minimizer
  specification.
* `KeyedWindowState`, `KeyedWindowOp`, `keyedWindowSpec`: abstract key-comparison oracle
  interface matching Section 4.2 (`main.tex:344-347`).
* `DequeOp`, `dequeSpec`, `keyedDequeLower`: doubly-ended queue specification paired with a key
  oracle.
* `genericDequeRefinement`: `Cslib.DataStructure.Refinement` implementing `slidingMinimizerSpec`
  over `keyedDequeLower`.
* `refinementProdLeft`: functorial lifting of a key-oracle refinement into the left factor of
  `product · (dequeSpec _)`, shared by Corollary 1 (`LCEMinimizer.lean`) and Theorem 2
  (`TokenLifecycle.lean`).

## Main results

* `dequeInv_empty`, `dequeInv_slide`: invariant preservation across sliding-window shifts.
* `DequeInv.query_eq_leftmostMinimizerAbs`: exact leftmost lexicographic minimizer correctness.
* `DequeInv.length_le`: linear space bound `D.length ≤ d`.
* `dequeSlide_amortized_work`: potential bound `work + D'.length ≤ 3 + D.length`.
* `genericDequeRefinement_amortized`, `lem_generic_deque_realized`: Lemma 4
  (`lem:generic-deque`, `main.tex:349-354`).
* `refinementProdLeft_amortized`: lifting amortized cost certificates into a product factor.
-/

public section

namespace Papers.arxiv_2607_00389

open Cslib.DataStructure

universe u v

/-! ## Pure monotone-deque combinatorics, correctness, space, and amortized work -/

section PureDeque

variable {α : Type u} {Key : Type v}

/-- Length bound for any strictly increasing list of natural numbers in `[a, b)`. -/
theorem length_le_of_pairwise_lt_bounds :
    ∀ {l : List ℕ} {a b : ℕ}, l.Pairwise (· < ·) → (∀ x ∈ l, a ≤ x ∧ x < b) →
      l.length ≤ b - a
  | [], _, _, _, _ => Nat.zero_le _
  | x :: xs, a, b, hp, hb => by
    rw [List.pairwise_cons] at hp
    have hx := hb x (by simp)
    have hxs : ∀ y ∈ xs, x + 1 ≤ y ∧ y < b := fun y hy =>
      ⟨Nat.succ_le_of_lt (hp.1 y hy), (hb y (List.mem_cons_of_mem x hy)).2⟩
    have ih := length_le_of_pairwise_lt_bounds hp.2 hxs
    simp only [List.length_cons]
    omega

/-- Removing expired entries (`p < w₀`) from the front of the deque, returning the updated deque
and the count of popped front entries. -/
def popExpired (w₀ : ℕ) : List (ℕ × Key) → List (ℕ × Key) × ℕ
  | [] => ([], 0)
  | e :: rest =>
    if e.1 < w₀ then
      let r := popExpired w₀ rest
      (r.1, r.2 + 1)
    else
      (e :: rest, 0)

/-- Structural helper popping strictly larger keys from a reversed deque (`back` at the head). -/
def popLargerBackRev (cmp : Key → Key → Ordering) (newKey : Key) :
    List (ℕ × Key) → List (ℕ × Key) × ℕ
  | [] => ([], 0)
  | back :: rest =>
    if cmp newKey back.2 = .lt then
      let r := popLargerBackRev cmp newKey rest
      (r.1, r.2 + 1)
    else
      (back :: rest, 0)

/-- Removing strictly larger keys from the back of the deque (`cmp newKey back.2 = .lt`); equal
keys are kept to preserve leftmost tie-breaking (`main.tex:360-362`). Returns the updated deque
and the count of popped back entries. -/
def popLargerBack (cmp : Key → Key → Ordering) (newKey : Key) (D : List (ℕ × Key)) :
    List (ℕ × Key) × ℕ :=
  let r := popLargerBackRev cmp newKey D.reverse
  (r.1.reverse, r.2)

/-- Query the leftmost minimizer position from the front of the deque. -/
@[expose] def dequeQuery (D : List (ℕ × Key)) : Option ℕ :=
  D.head?.map Prod.fst

/-- One slide step of the monotone deque, returning the updated deque and exact operation count
(`2 + poppedFront + poppedBack`). -/
def dequeSlide (w₀ : ℕ) (cmp : Key → Key → Ordering) (newEntry : Option (ℕ × Key))
    (D : List (ℕ × Key)) : List (ℕ × Key) × ℕ :=
  let (D₁, cFront) := popExpired w₀ D
  match newEntry with
  | none => (D₁, 1 + cFront)
  | some (p, kp) =>
    let (D₂, cBack) := popLargerBack cmp kp D₁
    (D₂ ++ [(p, kp)], 2 + cFront + cBack)

/-- `popExpired` length accounting: remaining entries plus popped count equals initial length. -/
theorem popExpired_length (w₀ : ℕ) (D : List (ℕ × Key)) :
    (popExpired w₀ D).1.length + (popExpired w₀ D).2 = D.length := by
  induction D with
  | nil => simp [popExpired]
  | cons e rest ih =>
    unfold popExpired
    split_ifs
    · simp only [List.length_cons]; omega
    · simp

private theorem popLargerBackRev_length (cmp : Key → Key → Ordering) (newKey : Key)
    (R : List (ℕ × Key)) :
    (popLargerBackRev cmp newKey R).1.length + (popLargerBackRev cmp newKey R).2 = R.length := by
  induction R with
  | nil => simp [popLargerBackRev]
  | cons back rest ih =>
    unfold popLargerBackRev
    split_ifs
    · simp only [List.length_cons]; omega
    · simp

/-- `popLargerBack` length accounting: remaining entries plus popped count equals initial length. -/
theorem popLargerBack_length (cmp : Key → Key → Ordering) (newKey : Key) (D : List (ℕ × Key)) :
    (popLargerBack cmp newKey D).1.length + (popLargerBack cmp newKey D).2 = D.length := by
  unfold popLargerBack
  simpa only [List.length_reverse] using popLargerBackRev_length cmp newKey D.reverse

/-- **Amortized step bound for the monotone deque** (`main.tex:364-365`):
with potential `Φ(D) = D.length`, every slide satisfies
`work + D'.length ≤ 3 + D.length`. -/
theorem dequeSlide_amortized_work (w₀ : ℕ) (cmp : Key → Key → Ordering)
    (newEntry : Option (ℕ × Key)) (D : List (ℕ × Key)) :
    (dequeSlide w₀ cmp newEntry D).2 + (dequeSlide w₀ cmp newEntry D).1.length ≤
      3 + D.length := by
  unfold dequeSlide
  have hf := popExpired_length w₀ D
  cases newEntry with
  | none =>
    dsimp only
    omega
  | some entry =>
    rcases entry with ⟨p, kp⟩
    dsimp only
    have hb := popLargerBack_length cmp kp (popExpired w₀ D).1
    simp only [List.length_append, List.length_singleton]
    omega

/-- `popExpired` produces a suffix of `D`. -/
private theorem popExpired_suffix (w₀ : ℕ) (D : List (ℕ × Key)) :
    (popExpired w₀ D).1 <:+ D := by
  induction D with
  | nil => simp [popExpired]
  | cons e rest ih =>
    unfold popExpired
    split_ifs
    · exact ih.trans (List.suffix_cons e rest)
    · exact List.suffix_rfl

/-- Every entry remaining after `popExpired w₀ D` has position `≥ w₀` when positions are strictly
increasing. -/
private theorem popExpired_all_ge {w₀ : ℕ} :
    ∀ {D : List (ℕ × Key)}, (D.map Prod.fst).Pairwise (· < ·) →
      ∀ e ∈ (popExpired w₀ D).1, w₀ ≤ e.1
  | [], _, _, hmem => by simp [popExpired] at hmem
  | a :: rest, hp, e, hmem => by
    simp only [List.map_cons, List.pairwise_cons] at hp
    unfold popExpired at hmem
    split_ifs at hmem with hlt
    · exact popExpired_all_ge hp.2 e hmem
    · rcases List.mem_cons.mp hmem with rfl | hmem'
      · omega
      · have := hp.1 e.1 (List.mem_map.mpr ⟨e, hmem', rfl⟩)
        omega

/-- Every entry of `D` with position `≥ w₀` survives `popExpired w₀ D`. -/
private theorem mem_popExpired_of_ge {w₀ : ℕ} :
    ∀ {D : List (ℕ × Key)} {e : ℕ × Key}, e ∈ D → w₀ ≤ e.1 → e ∈ (popExpired w₀ D).1
  | [], _, hmem, _ => by simp at hmem
  | a :: rest, e, hmem, hge => by
    unfold popExpired
    split_ifs with hlt
    · rcases List.mem_cons.mp hmem with rfl | hmem'
      · omega
      · exact mem_popExpired_of_ge hmem' hge
    · exact hmem

private theorem popLargerBackRev_spec (cmp : Key → Key → Ordering) (newKey : Key)
    (R : List (ℕ × Key)) :
    ∃ popped : List (ℕ × Key),
      R = popped ++ (popLargerBackRev cmp newKey R).1 ∧
      (∀ e ∈ popped, cmp newKey e.2 = .lt) ∧
      (∀ e, (popLargerBackRev cmp newKey R).1.head? = some e → cmp newKey e.2 ≠ .lt) := by
  induction R with
  | nil => exact ⟨[], rfl, by simp, fun e he => by simp [popLargerBackRev] at he⟩
  | cons back rest ih =>
    unfold popLargerBackRev
    split_ifs with hlt
    · obtain ⟨popped, heq, hpop, hhead⟩ := ih
      refine ⟨back :: popped, by simp only [List.cons_append, ← heq], ?_, hhead⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact hlt
      · exact hpop e he'
    · refine ⟨[], rfl, by simp, ?_⟩
      intro e he
      simp only [List.head?_cons, Option.some.injEq] at he
      subst he
      exact hlt

/-- `popLargerBack` produces a prefix of `D`, removes only entries with `cmp newKey e.2 = .lt`,
and leaves a list whose last element (if any) satisfies `cmp newKey last.2 ≠ .lt`. -/
private theorem popLargerBack_spec (cmp : Key → Key → Ordering) (newKey : Key)
    (D : List (ℕ × Key)) :
    ∃ popped : List (ℕ × Key),
      D = (popLargerBack cmp newKey D).1 ++ popped ∧
      (∀ e ∈ popped, cmp newKey e.2 = .lt) ∧
      (∀ e, (popLargerBack cmp newKey D).1.getLast? = some e → cmp newKey e.2 ≠ .lt) := by
  obtain ⟨popRev, hrev, hpopRev, hheadRev⟩ := popLargerBackRev_spec cmp newKey D.reverse
  refine ⟨popRev.reverse, ?_, ?_, ?_⟩
  · unfold popLargerBack
    have h := congrArg List.reverse hrev
    simpa only [List.reverse_reverse, List.reverse_append] using h
  · intro e he
    exact hpopRev e (List.mem_reverse.mp he)
  · intro e he
    unfold popLargerBack at he
    rw [List.getLast?_reverse] at he
    exact hheadRev e he

/-- The five-part monotone-deque invariant (`main.tex:357-364`) on stream `T` with window size `d`,
`k`-mer length `k`, and active-key map `keyOf`. -/
structure DequeInv [LinearOrder α] (d k : ℕ) (T : List α) (keyOf : ℕ → Key)
    (D : List (ℕ × Key)) : Prop where
  /-- Every deque entry holds an active valid `k`-mer position. -/
  all_active : ∀ e ∈ D, IsActiveKmerPos d k T e.1
  /-- Every deque entry's stored key matches the active key of its position. -/
  keys_match : ∀ e ∈ D, e.2 = keyOf e.1
  /-- Positions in the deque are strictly increasing from front to back. -/
  pos_strict_mono : (D.map Prod.fst).Pairwise (· < ·)
  /-- Corresponding `k`-mers are lexicographically non-decreasing from front to back. -/
  kmer_mono : (D.map fun e => kmer T k e.1).Pairwise (· ≤ ·)
  /-- Every active `k`-mer position is either in the deque or dominated by a later deque entry
  with a strictly smaller `k`-mer. -/
  dominance : ∀ q, IsActiveKmerPos d k T q →
    (∃ e ∈ D, e.1 = q) ∨ (∃ e ∈ D, q < e.1 ∧ kmer T k e.1 < kmer T k q)

/-- The empty deque satisfies `DequeInv` on the empty stream. -/
theorem dequeInv_empty [LinearOrder α] (d k : ℕ) (keyOf : ℕ → Key) :
    DequeInv d k ([] : List α) keyOf [] where
  all_active _ h := by simp at h
  keys_match _ h := by simp at h
  pos_strict_mono := List.Pairwise.nil
  kmer_mono := List.Pairwise.nil
  dominance q hq := by
    have := hq.1
    have := hq.2.2
    simp only [List.length_nil] at *
    omega

/-- **Space bound** (`main.tex:352`): under `DequeInv`, the deque holds at most `d` entries. -/
theorem DequeInv.length_le [LinearOrder α] {d k : ℕ} {T : List α} {keyOf : ℕ → Key}
    {D : List (ℕ × Key)} (hinv : DequeInv d k T keyOf D) :
    D.length ≤ d := by
  cases D with
  | nil => exact Nat.zero_le d
  | cons e rest =>
    have he := hinv.all_active e (by simp)
    have hlen : (e :: rest).length = ((e :: rest).map Prod.fst).length := by simp
    rw [hlen]
    have hbd := length_le_of_pairwise_lt_bounds (a := winStart d T) (b := T.length - k + 1)
      hinv.pos_strict_mono fun x hx => by
        rcases List.mem_map.mp hx with ⟨entry, hentry, rfl⟩
        have ha := hinv.all_active entry hentry
        exact ⟨ha.2.1, by have := ha.1; have := ha.2.2; omega⟩
    have := he.1
    have := he.2.1
    have := he.2.2
    simp only [winStart_eq_sub] at hbd ⊢
    omega

/-- **Correctness of `dequeQuery`** (`main.tex:362-364`): under `DequeInv`, the front of the deque
is exactly `leftmostMinimizerAbs d k T`. -/
theorem DequeInv.query_eq_leftmostMinimizerAbs [LinearOrder α] {d k : ℕ} {T : List α}
    {keyOf : ℕ → Key} {D : List (ℕ × Key)} (hinv : DequeInv d k T keyOf D) :
    dequeQuery D = leftmostMinimizerAbs d k T := by
  cases D with
  | nil =>
    symm
    simp only [dequeQuery, List.head?_nil, Option.map_none]
    rw [leftmostMinimizerAbs_eq_none_iff]
    rintro ⟨q, hq⟩
    rcases hinv.dominance q hq with ⟨e, he, _⟩ | ⟨e, he, _⟩ <;> simp at he
  | cons head rest =>
    symm
    simp only [dequeQuery, List.head?_cons, Option.map_some]
    rw [leftmostMinimizerAbs_eq_some_iff]
    have hhead_act := hinv.all_active head (by simp)
    have hpos := hinv.pos_strict_mono
    have hkmer := hinv.kmer_mono
    simp only [List.map_cons, List.pairwise_cons] at hpos hkmer
    have hhead_le_mem : ∀ e ∈ head :: rest, kmer T k head.1 ≤ kmer T k e.1 := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact le_rfl
      · exact hkmer.1 (kmer T k e.1) (List.mem_map.mpr ⟨e, he', rfl⟩)
    have hhead_pos_le : ∀ e ∈ head :: rest, head.1 ≤ e.1 := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact le_rfl
      · exact Nat.le_of_lt (hpos.1 e.1 (List.mem_map.mpr ⟨e, he', rfl⟩))
    refine ⟨hhead_act, ?_, ?_⟩
    · intro q hq
      rcases hinv.dominance q hq with ⟨e, he, rfl⟩ | ⟨e, he, _, hlt⟩
      · exact hhead_le_mem e he
      · exact (hhead_le_mem e he).trans (le_of_lt hlt)
    · intro q hq heq
      rcases hinv.dominance q hq with ⟨e, he, rfl⟩ | ⟨e, he, _, hlt⟩
      · exact hhead_pos_le e he
      · have hle := hhead_le_mem e he
        rw [heq] at hlt
        exact (not_lt_of_ge hle hlt).elim

/-- Appending a character at the end of `T` does not change `k`-mers that already fit inside `T`. -/
private theorem kmer_append_singleton_of_le {T : List α} {k p : ℕ} (c : α)
    (hp : p + k ≤ T.length) :
    kmer (T ++ [c]) k p = kmer T k p := by
  simp only [kmer_eq_take_drop]
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
  simp only [List.length_drop]
  omega

/-- Every element in a non-decreasing list is at most its last element. -/
private theorem le_last_of_pairwise_le [LinearOrder α] {l : List (List α)} {b : List α}
    (hp : l.Pairwise (· ≤ ·)) (hlast : l.getLast? = some b) :
    ∀ x ∈ l, x ≤ b := by
  induction l with
  | nil => simp at hlast
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact le_rfl
    | cons a' rest' =>
      rw [List.getLast?_cons_cons] at hlast
      rw [List.pairwise_cons] at hp
      have hb_mem : b ∈ a' :: rest' := List.mem_of_getLast? hlast
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hp.1 b hb_mem
      · exact ih hp.2 hlast x hx'

/-- **Invariant preservation across a single-character window slide** (`main.tex:358-364`):
if `keyOf'` preserves active keys from `keyOf` and `cmp'` decides `k`-mer order on active keys in
`T ++ [c]`, then `dequeSlide` preserves `DequeInv`. -/
theorem dequeInv_slide [LinearOrder α] {d k : ℕ} {T : List α} {c : α}
    {keyOf keyOf' : ℕ → Key} {cmp' : Key → Key → Ordering} {D : List (ℕ × Key)}
    (hinv : DequeInv d k T keyOf D)
    (hpersist : ∀ p, IsActiveKmerPos d k T p → IsActiveKmerPos d k (T ++ [c]) p →
      keyOf' p = keyOf p)
    (hcmp : ∀ p q, IsActiveKmerPos d k (T ++ [c]) p → IsActiveKmerPos d k (T ++ [c]) q →
      cmp' (keyOf' p) (keyOf' q) = compareOfLessAndEq (kmer (T ++ [c]) k p) (kmer (T ++ [c]) k q))
    {newEntry : Option (ℕ × Key)}
    (hnew : newEntry =
      if IsActiveKmerPos d k (T ++ [c]) (T.length + 1 - k) then
        some (T.length + 1 - k, keyOf' (T.length + 1 - k))
      else none) :
    DequeInv d k (T ++ [c]) keyOf' (dequeSlide (winStart d (T ++ [c])) cmp' newEntry D).1 := by
  set T' := T ++ [c] with hT'
  set w₀' := winStart d T' with hw₀'
  set D₁ := (popExpired w₀' D).1 with hD₁
  have hsuf : D₁ <:+ D := popExpired_suffix w₀' D
  have hD₁_mem : ∀ e ∈ D₁, e ∈ D := fun e he => hsuf.subset he
  have hD₁_active : ∀ e ∈ D₁, IsActiveKmerPos d k T' e.1 := by
    intro e he
    have hact := hinv.all_active e (hD₁_mem e he)
    have hge := popExpired_all_ge hinv.pos_strict_mono e he
    exact ⟨hact.1, hge, by
      simp only [hT', List.length_append, List.length_singleton]; have := hact.2.2; omega⟩
  have hD₁_keys : ∀ e ∈ D₁, e.2 = keyOf' e.1 := by
    intro e he
    have hactT := hinv.all_active e (hD₁_mem e he)
    have hactT' := hD₁_active e he
    rw [hinv.keys_match e (hD₁_mem e he), hpersist e.1 hactT hactT']
  have hD₁_pos : (D₁.map Prod.fst).Pairwise (· < ·) :=
    hinv.pos_strict_mono.sublist (hsuf.sublist.map Prod.fst)
  have hD₁_kmer_eq : D₁.map (fun e => kmer T' k e.1) = D₁.map (fun e => kmer T k e.1) := by
    apply List.map_congr_left
    intro e he
    exact kmer_append_singleton_of_le c (hinv.all_active e (hD₁_mem e he)).2.2
  have hD₁_kmer : (D₁.map fun e => kmer T' k e.1).Pairwise (· ≤ ·) := by
    rw [hD₁_kmer_eq]
    exact hinv.kmer_mono.sublist (hsuf.sublist.map _)
  have hD₁_dom_old : ∀ q, IsActiveKmerPos d k T' q → q + k ≤ T.length →
      (∃ e ∈ D₁, e.1 = q) ∨ (∃ e ∈ D₁, q < e.1 ∧ kmer T' k e.1 < kmer T' k q) := by
    intro q hqT' hqle
    have hwle : winStart d T ≤ w₀' := by
      simp only [hw₀', winStart_eq_sub, hT', List.length_append, List.length_singleton]; omega
    have hqT : IsActiveKmerPos d k T q := ⟨hqT'.1, le_trans hwle hqT'.2.1, hqle⟩
    rcases hinv.dominance q hqT with ⟨e, heD, heq⟩ | ⟨e, heD, hlt_pos, hlt_kmer⟩
    · refine Or.inl ⟨e, mem_popExpired_of_ge heD (heq ▸ hqT'.2.1), heq⟩
    · have he_actT := hinv.all_active e heD
      have heD₁ : e ∈ D₁ := mem_popExpired_of_ge heD (le_trans hqT'.2.1 (Nat.le_of_lt hlt_pos))
      refine Or.inr ⟨e, heD₁, hlt_pos, ?_⟩
      rw [kmer_append_singleton_of_le c he_actT.2.2, kmer_append_singleton_of_le c hqle]
      exact hlt_kmer
  unfold dequeSlide
  rw [hnew]
  split_ifs with hactNew
  · dsimp only
    set p := T.length + 1 - k with hp
    set kp := keyOf' p with hkp
    set D₂ := (popLargerBack cmp' kp D₁).1 with hD₂
    obtain ⟨popped, hsplit, hpop, hlast⟩ := popLargerBack_spec cmp' kp D₁
    have hD₂_sub : List.Sublist D₂ D₁ := by rw [hsplit]; exact List.sublist_append_left D₂ popped
    have hD₂_lt_p : ∀ e ∈ D₂, e.1 < p := by
      intro e he
      have hact := hinv.all_active e (hD₁_mem e (hD₂_sub.subset he))
      have := hact.1; have := hact.2.2; omega
    have hcmp_lt_iff : ∀ e ∈ D₁, cmp' kp e.2 = .lt ↔ kmer T' k p < kmer T' k e.1 := by
      intro e he
      rw [hkp, hD₁_keys e he, hcmp p e.1 hactNew (hD₁_active e he)]
      simp only [compareOfLessAndEq]
      split_ifs with h1 h2 <;> simp [h1]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with he2 | henew
      · exact hD₁_active e (hD₂_sub.subset he2)
      · simp only [List.mem_singleton] at henew; subst henew; exact hactNew
    · intro e he
      rcases List.mem_append.mp he with he2 | henew
      · exact hD₁_keys e (hD₂_sub.subset he2)
      · simp only [List.mem_singleton] at henew; subst henew; rfl
    · rw [List.map_append, List.map_singleton, List.pairwise_append]
      refine ⟨hD₁_pos.sublist (hD₂_sub.map Prod.fst), List.pairwise_singleton _ _, ?_⟩
      intro x hx y hy
      simp only [List.mem_singleton] at hy; subst hy
      rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
      exact hD₂_lt_p e he
    · rw [List.map_append, List.map_singleton, List.pairwise_append]
      refine ⟨hD₁_kmer.sublist (hD₂_sub.map _), List.pairwise_singleton _ _, ?_⟩
      intro x hx y hy
      simp only [List.mem_singleton] at hy; subst hy
      rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
      cases hgl : D₂.getLast? with
      | none =>
        have hnil : D₂ = [] := List.getLast?_eq_none_iff.mp hgl
        rw [hnil] at he; simp at he
      | some b =>
        have hbD₂ : b ∈ D₂ := List.mem_of_getLast? hgl
        have hb_not_lt : ¬ (kmer T' k p < kmer T' k b.1) := by
          rw [← hcmp_lt_iff b (hD₂_sub.subset hbD₂)]
          exact hlast b hgl
        have hb_le : kmer T' k b.1 ≤ kmer T' k p := le_of_not_gt hb_not_lt
        have he_le_b : kmer T' k e.1 ≤ kmer T' k b.1 := by
          have hgl_map : (D₂.map fun z => kmer T' k z.1).getLast? = some (kmer T' k b.1) := by
            rw [List.getLast?_map, hgl]; rfl
          exact le_last_of_pairwise_le (hD₁_kmer.sublist (hD₂_sub.map _)) hgl_map
            (kmer T' k e.1) (List.mem_map.mpr ⟨e, he, rfl⟩)
        exact he_le_b.trans hb_le
    · intro q hq
      have hqlen : q + k ≤ T.length + 1 := by
        simpa only [hT', List.length_append, List.length_singleton] using hq.2.2
      by_cases hqp : q = p
      · exact Or.inl ⟨(p, kp), List.mem_append_right _ (by simp), hqp.symm⟩
      · have hqle : q + k ≤ T.length := by have := hq.1; omega
        have hq_lt_p : q < p := by have := hq.1; omega
        rcases hD₁_dom_old q hq hqle with ⟨e, heD₁, rfl⟩ | ⟨e, heD₁, hlt_pos, hlt_kmer⟩
        · rw [hsplit] at heD₁
          rcases List.mem_append.mp heD₁ with heD₂ | hePop
          · exact Or.inl ⟨e, List.mem_append_left _ heD₂, rfl⟩
          · have hlt_p : kmer T' k p < kmer T' k e.1 :=
              (hcmp_lt_iff e (by rw [hsplit]; exact List.mem_append_right _ hePop)).mp
                (hpop e hePop)
            exact Or.inr ⟨(p, kp), List.mem_append_right _ (by simp), hq_lt_p, hlt_p⟩
        · rw [hsplit] at heD₁
          rcases List.mem_append.mp heD₁ with heD₂ | hePop
          · exact Or.inr ⟨e, List.mem_append_left _ heD₂, hlt_pos, hlt_kmer⟩
          · have hlt_p : kmer T' k p < kmer T' k e.1 :=
              (hcmp_lt_iff e (by rw [hsplit]; exact List.mem_append_right _ hePop)).mp
                (hpop e hePop)
            exact Or.inr ⟨(p, kp), List.mem_append_right _ (by simp), hq_lt_p,
              hlt_p.trans hlt_kmer⟩
  · dsimp only
    refine ⟨hD₁_active, hD₁_keys, hD₁_pos, hD₁_kmer, ?_⟩
    intro q hq
    have hqlen : q + k ≤ T.length + 1 := by
      simpa only [hT', List.length_append, List.length_singleton] using hq.2.2
    have hqle : q + k ≤ T.length := by
      by_contra hgt
      have heq : q = T.length + 1 - k := by have := hq.1; omega
      exact hactNew (heq ▸ hq)
    exact hD₁_dom_old q hq hqle

end PureDeque

/-! ## Lemma 4 (`lem:generic-deque`): Modular `StateTransitionSpec` & `Refinement` -/

/-- Operations of the streaming sliding-window lexicographic `k`-mer minimizer. -/
inductive SlidingMinOp (α : Type) : Type where
  /-- Append character `c` to the stream, sliding the window by one position. -/
  | shift (c : α)
  /-- Query the absolute stream position of the leftmost lexicographic `k`-mer minimizer in the
  current window (`none` iff no valid `k`-mer exists). -/
  | queryMin
  deriving DecidableEq

/-- Result types of `SlidingMinOp`. -/
abbrev SlidingMinOp.Result {α : Type} : SlidingMinOp α → Type
  | .shift _ => Unit
  | .queryMin => Option ℕ

/-- Abstract specification of a streaming sliding-window leftmost lexicographic `k`-mer minimizer
of window size `d` (`main.tex:192-197, 349-354`). -/
abbrev slidingMinimizerSpec {α : Type} [LinearOrder α] (d k : ℕ) :
    StateTransitionSpec.{0, 0, 0} where
  State := List α
  Op := SlidingMinOp α
  Result := SlidingMinOp.Result
  step T o T' a :=
    match o with
    | .shift c => T' = T ++ [c] ∧ a = ()
    | .queryMin => T' = T ∧ a = leftmostMinimizerAbs d k T
  valid _ _ := True

/-- State of an abstract active-`k`-mer key oracle (`main.tex:344-347`). -/
@[ext] structure KeyedWindowState (α Key : Type) where
  /-- Full stream seen so far; the current window is `currentWindow d stream`. -/
  stream : List α
  /-- Active key assigned to each valid `k`-mer position. -/
  keyOf : ℕ → Key
  /-- Constant-time comparison predicate on active keys. -/
  cmpKey : Key → Key → Ordering

/-- Key-oracle soundness invariant on `KeyedWindowState`: comparing active keys decides
lexicographic `k`-mer order (`main.tex:345-347`). -/
@[expose] def KeyedWindowState.Valid {α Key : Type} [LinearOrder α] (d k : ℕ)
    (s : KeyedWindowState α Key) : Prop :=
  ∀ p q, IsActiveKmerPos d k s.stream p → IsActiveKmerPos d k s.stream q →
    s.cmpKey (s.keyOf p) (s.keyOf q) = compareOfLessAndEq (kmer s.stream k p) (kmer s.stream k q)

/-- Operations of the key-comparison oracle interface (`main.tex:344-347`). -/
inductive KeyedWindowOp (α Key : Type) : Type where
  /-- Shift the underlying window by character `c` and maintain active keys. -/
  | shift (c : α)
  /-- Query the current window start position `winStart d stream`. -/
  | windowStart
  /-- Query the newly valid `k`-mer position and its key, if one exists after the shift. -/
  | newestValidKey
  /-- Compare two active keys in constant time. -/
  | cmpKeys (k₁ k₂ : Key)
  deriving DecidableEq

/-- Result types of `KeyedWindowOp`. -/
abbrev KeyedWindowOp.Result {α Key : Type} : KeyedWindowOp α Key → Type
  | .shift _ => Unit
  | .windowStart => ℕ
  | .newestValidKey => Option (ℕ × Key)
  | .cmpKeys _ _ => Ordering

/-- Abstract specification of a data structure maintaining active `k`-mer keys with constant-time
comparisons (`main.tex:344-347`). Non-deterministically permits any valid key assignment that
preserves keys of surviving active positions across shifts. -/
abbrev keyedWindowSpec (α Key : Type) [LinearOrder α] (d k : ℕ) :
    StateTransitionSpec.{0, 0, 0} where
  State := KeyedWindowState α Key
  Op := KeyedWindowOp α Key
  Result := KeyedWindowOp.Result
  step s o s' a :=
    match o with
    | .shift c =>
      s'.stream = s.stream ++ [c] ∧
        s'.Valid d k ∧
        (∀ p, IsActiveKmerPos d k s.stream p → IsActiveKmerPos d k s'.stream p →
          s'.keyOf p = s.keyOf p) ∧
        a = ()
    | .windowStart => s' = s ∧ a = winStart d s.stream
    | .newestValidKey =>
      s' = s ∧
        a = if IsActiveKmerPos d k s.stream (s.stream.length - k) then
              some (s.stream.length - k, s.keyOf (s.stream.length - k))
            else none
    | .cmpKeys k₁ k₂ => s' = s ∧ a = s.cmpKey k₁ k₂
  valid s o :=
    s.Valid d k ∧
      match o with
      | .shift _ => True
      | .windowStart => True
      | .newestValidKey => True
      | .cmpKeys k₁ k₂ =>
        (∃ p, IsActiveKmerPos d k s.stream p ∧ s.keyOf p = k₁) ∧
        (∃ q, IsActiveKmerPos d k s.stream q ∧ s.keyOf q = k₂)

/-- Operations of a doubly-ended queue (`main.tex:357-364`). -/
inductive DequeOp (E : Type) : Type where
  /-- Inspect the front element without removing it. -/
  | peekFront
  /-- Remove the front element. -/
  | popFront
  /-- Inspect the back element without removing it. -/
  | peekBack
  /-- Remove the back element. -/
  | popBack
  /-- Append an element at the back. -/
  | pushBack (e : E)
  /-- Query the current deque size (used as termination fuel). -/
  | size
  deriving DecidableEq

/-- Result types of `DequeOp`. -/
abbrev DequeOp.Result {E : Type} : DequeOp E → Type
  | .peekFront => Option E
  | .popFront => Unit
  | .peekBack => Option E
  | .popBack => Unit
  | .pushBack _ => Unit
  | .size => ℕ

/-- Total specification of a doubly-ended queue backed by `List E`. -/
abbrev dequeSpec (E : Type) : StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn (State := List E) (Op := DequeOp E) (Result := DequeOp.Result)
    fun D o => match o with
      | .peekFront => (D, D.head?)
      | .popFront => (D.tail, ())
      | .peekBack => (D, D.getLast?)
      | .popBack => (D.dropLast, ())
      | .pushBack e => (D ++ [e], ())
      | .size => (D, D.length)

/-- Combined lower specification for the generic deque layer: key oracle + doubly-ended queue. -/
abbrev keyedDequeLower (α Key : Type) [LinearOrder α] (d k : ℕ) :
    StateTransitionSpec.{0, 0, 0} :=
  product (keyedWindowSpec α Key d k) (dequeSpec (ℕ × Key))

/-- Free-monad loop expiring front entries `< w₀` from the deque. -/
def popExpiredClient {α Key : Type} [LinearOrder α] {d k : ℕ} (w₀ : ℕ) :
    ℕ → (keyedDequeLower α Key d k).Client Unit
  | 0 => .pure ()
  | fuel + 1 =>
    .liftBind (.inr .peekFront) fun
      | none => .pure ()
      | some e =>
        if e.1 < w₀ then
          .liftBind (.inr .popFront) fun _ => popExpiredClient w₀ fuel
        else
          .pure ()

/-- Free-monad loop deleting back entries whose keys are strictly larger than `newKey`. -/
def popLargerBackClient {α Key : Type} [LinearOrder α] {d k : ℕ} (newKey : Key) :
    ℕ → (keyedDequeLower α Key d k).Client Unit
  | 0 => .pure ()
  | fuel + 1 =>
    .liftBind (.inr .peekBack) fun
      | none => .pure ()
      | some back =>
        .liftBind (.inl (.cmpKeys newKey back.2)) fun
          | .lt => .liftBind (.inr .popBack) fun _ => popLargerBackClient newKey fuel
          | _ => .pure ()

/-- Methods of the generic deque layer (`lem:generic-deque`, `main.tex:349-367`). -/
def genericDequeMethods {α Key : Type} [LinearOrder α] (d k : ℕ) :
    Methods (slidingMinimizerSpec (α := α) d k) (keyedDequeLower α Key d k)
  | .queryMin =>
    .liftBind (.inr .peekFront) fun opt => .pure (opt.map Prod.fst)
  | .shift c =>
    .liftBind (.inl (.shift c)) fun _ =>
    .liftBind (.inl .windowStart) fun w₀ =>
    .liftBind (.inr .size) fun n₁ =>
    (popExpiredClient w₀ n₁).bind fun _ =>
    .liftBind (.inl .newestValidKey) fun
      | none => .pure ()
      | some (p, kp) =>
        .liftBind (.inr .size) fun n₂ =>
        (popLargerBackClient kp n₂).bind fun _ =>
        .liftBind (.inr (.pushBack (p, kp))) fun _ => .pure ()

/-- Per-operation cost profile on `keyedDequeLower`: `cShift` for key-oracle shift, `cKeyQ` for
key-oracle metadata queries, `cCmp` for key comparison, and `cDeq` for deque operations. -/
@[expose] def keyedDequeLowerCharge {α Key : Type} [LinearOrder α]
    (d k cShift cKeyQ cCmp cDeq : ℕ)
    (_ : (keyedDequeLower α Key d k).State) : (keyedDequeLower α Key d k).Op → ℕ
  | .inl (.shift _) => cShift
  | .inl .windowStart => cKeyQ
  | .inl .newestValidKey => cKeyQ
  | .inl (.cmpKeys _ _) => cCmp
  | .inr _ => cDeq

/-- Cost of `.inl (.shift c)` under `keyedDequeLowerCharge`. -/
@[simp] theorem keyedDequeLowerCharge_inl_shift {α Key : Type} [LinearOrder α]
    (d k cShift cKeyQ cCmp cDeq : ℕ) (s : (keyedDequeLower α Key d k).State) (c : α) :
    keyedDequeLowerCharge d k cShift cKeyQ cCmp cDeq s (.inl (.shift c)) = cShift := by
  rfl

/-- Cost of `.inl .windowStart` under `keyedDequeLowerCharge`. -/
@[simp] theorem keyedDequeLowerCharge_inl_windowStart {α Key : Type} [LinearOrder α]
    (d k cShift cKeyQ cCmp cDeq : ℕ) (s : (keyedDequeLower α Key d k).State) :
    keyedDequeLowerCharge d k cShift cKeyQ cCmp cDeq s (.inl .windowStart) = cKeyQ := by
  rfl

/-- Cost of `.inl .newestValidKey` under `keyedDequeLowerCharge`. -/
@[simp] theorem keyedDequeLowerCharge_inl_newestValidKey {α Key : Type} [LinearOrder α]
    (d k cShift cKeyQ cCmp cDeq : ℕ) (s : (keyedDequeLower α Key d k).State) :
    keyedDequeLowerCharge d k cShift cKeyQ cCmp cDeq s (.inl .newestValidKey) = cKeyQ := by
  rfl

/-- Cost of `.inl (.cmpKeys k₁ k₂)` under `keyedDequeLowerCharge`. -/
@[simp] theorem keyedDequeLowerCharge_inl_cmpKeys {α Key : Type} [LinearOrder α]
    (d k cShift cKeyQ cCmp cDeq : ℕ) (s : (keyedDequeLower α Key d k).State) (k₁ k₂ : Key) :
    keyedDequeLowerCharge d k cShift cKeyQ cCmp cDeq s (.inl (.cmpKeys k₁ k₂)) = cCmp := by
  rfl

/-- Cost of `.inr o` (deque operation) under `keyedDequeLowerCharge`. -/
@[simp] theorem keyedDequeLowerCharge_inr {α Key : Type} [LinearOrder α]
    (d k cShift cKeyQ cCmp cDeq : ℕ) (s : (keyedDequeLower α Key d k).State)
    (o : DequeOp (ℕ × Key)) :
    keyedDequeLowerCharge d k cShift cKeyQ cCmp cDeq s (.inr o) = cDeq := by
  rfl

/-- Upper amortized charge profile for `slidingMinimizerSpec`:
`cShift + 2 * cKeyQ + 2 * cCmp + 7 * cDeq` per slide (amortized `O(1)` apart from `cShift`) and
`cDeq` worst-case per `queryMin` (`O(1)`). -/
@[expose] def genericDequeUpperCharge {α : Type} [LinearOrder α]
    (d k cShift cKeyQ cCmp cDeq : ℕ)
    (_ : (slidingMinimizerSpec (α := α) d k).State) :
    (slidingMinimizerSpec (α := α) d k).Op → ℕ
  | .shift _ => cShift + 2 * cKeyQ + 2 * cCmp + 7 * cDeq
  | .queryMin => cDeq

/-- Potential function for the generic deque layer: `(2 * cDeq + cCmp) * D.length`. -/
@[expose] def genericDequePotential {α Key : Type} (cCmp cDeq : ℕ)
    (e : KeyedWindowState α Key × List (ℕ × Key)) : ℕ :=
  (2 * cDeq + cCmp) * e.2.length

/-- Formula for `genericDequePotential`. -/
theorem genericDequePotential_eq {α Key : Type} (cCmp cDeq : ℕ)
    (e : KeyedWindowState α Key × List (ℕ × Key)) :
    genericDequePotential cCmp cDeq e = (2 * cDeq + cCmp) * e.2.length := by
  rfl

private theorem demonicValid_bind {D : StateTransitionSpec.{0, 0, 0}} {α β : Type}
    {s : D.State} {p : D.Client α} {k : α → D.Client β}
    (hp : D.DemonicValid s p) (hk : ∀ a s' tr, D.ClientRun s p a s' tr → D.DemonicValid s' (k a)) :
    D.DemonicValid s (p.bind k) := by
  induction hp with
  | pure s a => exact hk a s [] (.pure s a)
  | liftBind o f hvo _ ih =>
    dsimp only [PFunctor.FreeM.bind]
    rw [StateTransitionSpec.demonicValid_liftBind_iff]
    exact ⟨hvo, fun s₁ r hstep => ih s₁ r hstep fun a s' tr hr =>
      hk a s' _ (.liftBind o f r hvo hstep hr)⟩

private theorem popExpiredClient_valid {α Key : Type} [LinearOrder α] {d k : ℕ}
    (w₀ : ℕ) (fuel : ℕ) (s : KeyedWindowState α Key) (D : List (ℕ × Key)) :
    (keyedDequeLower α Key d k).DemonicValid (s, D) (popExpiredClient w₀ fuel) := by
  induction fuel generalizing D with
  | zero => exact .pure _ _
  | succ fuel ih =>
    simp only [popExpiredClient]
    rw [StateTransitionSpec.demonicValid_liftBind_iff]
    refine ⟨trivial, fun e₁ opt h1 => ?_⟩
    rcases e₁ with ⟨s₁, D₁⟩
    rcases h1 with ⟨rfl, hstep⟩
    cases opt with
    | none => exact .pure _ _
    | some entry =>
      dsimp only
      split_ifs with hlt
      · rw [StateTransitionSpec.demonicValid_liftBind_iff]
        refine ⟨trivial, fun e₂ _ h2 => ?_⟩
        rcases e₂ with ⟨s₂, D₂⟩
        rcases h2 with ⟨rfl, _⟩
        exact ih _
      · exact .pure _ _

private theorem popExpiredClient_run {α Key : Type} [LinearOrder α]
    {d k cShift cKeyQ cCmp cDeq : ℕ} (w₀ : ℕ) :
    ∀ (fuel : ℕ) {s : KeyedWindowState α Key} {D : List (ℕ × Key)} {a : Unit}
      {e' : KeyedWindowState α Key × List (ℕ × Key)} {tr : (keyedDequeLower α Key d k).Transcript},
      D.length ≤ fuel →
      (keyedDequeLower α Key d k).ClientRun (s, D) (popExpiredClient w₀ fuel) a e' tr →
      e' = (s, (popExpired w₀ D).1) ∧
        (keyedDequeLower α Key d k).totalCostTranscript
          (keyedDequeLowerCharge d k cShift cKeyQ cCmp cDeq) (s, D) tr +
          genericDequePotential cCmp cDeq e' ≤
        cDeq + genericDequePotential cCmp cDeq (s, D)
  | 0, s, D, a, e', tr, hle, hrun => by
    have hD : D = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hD
    obtain ⟨_, rfl, rfl⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun
    simp [popExpired, genericDequePotential]
  | fuel + 1, s, D, a, e', tr, hle, hrun => by
    simp only [popExpiredClient] at hrun
    obtain ⟨_, opt, e₁, tr₁, h1, hrun1, rfl⟩ :=
      (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun
    rcases e₁ with ⟨s₁, D₁⟩
    rcases h1 with ⟨rfl, h1d⟩
    dsimp only [dequeSpec, StateTransitionSpec.ofFn] at h1d
    rcases h1d with ⟨rfl, rfl⟩
    cases D with
    | nil =>
      simp only [List.head?_nil] at hrun1
      obtain ⟨_, rfl, rfl⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun1
      refine ⟨by simp [popExpired], ?_⟩
      simp only [StateTransitionSpec.totalCostTranscript_cons,
        StateTransitionSpec.totalCostTranscript_nil, keyedDequeLowerCharge,
        genericDequePotential, List.length_nil]
      omega
    | cons head rest =>
      simp only [List.head?_cons] at hrun1
      split_ifs at hrun1 with hlt
      · obtain ⟨_, _, e₂, tr₂, h2, hrun2, rfl⟩ :=
          (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun1
        rcases e₂ with ⟨s₂, D₂⟩
        rcases h2 with ⟨rfl, h2d⟩
        dsimp only [dequeSpec, StateTransitionSpec.ofFn] at h2d
        rcases h2d with ⟨rfl, _⟩
        simp only [List.tail_cons] at hrun2
        have hle' : rest.length ≤ fuel := by simp only [List.length_cons] at hle; omega
        obtain ⟨he', hcost⟩ := popExpiredClient_run (cShift := cShift) (cKeyQ := cKeyQ)
          (cCmp := cCmp) (cDeq := cDeq) w₀ fuel hle' hrun2
        refine ⟨?_, ?_⟩
        · simp only [popExpired, hlt, ↓reduceIte, he']
        · simp only [StateTransitionSpec.totalCostTranscript_cons, keyedDequeLowerCharge,
            genericDequePotential, List.tail_cons, List.length_cons, Nat.mul_add,
            Nat.mul_one] at hcost ⊢
          omega
      · obtain ⟨_, rfl, rfl⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun1
        refine ⟨by simp [popExpired, hlt], ?_⟩
        simp only [StateTransitionSpec.totalCostTranscript_cons,
          StateTransitionSpec.totalCostTranscript_nil, keyedDequeLowerCharge,
          genericDequePotential]
        omega

private theorem popLargerBackClient_valid {α Key : Type} [LinearOrder α] {d k : ℕ}
    {s : KeyedWindowState α Key} (hs : s.Valid d k)
    {p : ℕ} (hp : IsActiveKmerPos d k s.stream p) :
    ∀ (fuel : ℕ) (D : List (ℕ × Key)),
      (∀ e ∈ D, IsActiveKmerPos d k s.stream e.1 ∧ e.2 = s.keyOf e.1) →
      (keyedDequeLower α Key d k).DemonicValid (s, D) (popLargerBackClient (s.keyOf p) fuel)
  | 0, _, _ => .pure _ _
  | fuel + 1, D, hD => by
    simp only [popLargerBackClient]
    rw [StateTransitionSpec.demonicValid_liftBind_iff]
    refine ⟨trivial, fun e₁ opt h1 => ?_⟩
    rcases e₁ with ⟨s₁, D₁⟩
    rcases h1 with ⟨rfl, h1d⟩
    dsimp only [dequeSpec, StateTransitionSpec.ofFn] at h1d
    rcases h1d with ⟨rfl, rfl⟩
    cases hgl : D.getLast? with
    | none => exact .pure _ _
    | some back =>
      have hb_mem : back ∈ D := List.mem_of_getLast? hgl
      have hb := hD back hb_mem
      dsimp only
      rw [StateTransitionSpec.demonicValid_liftBind_iff]
      refine ⟨⟨hs, ⟨p, hp, rfl⟩, ⟨back.1, hb.1, hb.2.symm⟩⟩, fun e₂ ord h2 => ?_⟩
      rcases e₂ with ⟨s₂, D₂⟩
      rcases h2 with ⟨⟨rfl, rfl⟩, rfl⟩
      cases s₂.cmpKey (s₂.keyOf p) back.2 with
      | lt =>
        dsimp only
        rw [StateTransitionSpec.demonicValid_liftBind_iff]
        refine ⟨trivial, fun e₃ _ h3 => ?_⟩
        rcases e₃ with ⟨s₃, D₃⟩
        rcases h3 with ⟨rfl, h3d⟩
        dsimp only [dequeSpec, StateTransitionSpec.ofFn] at h3d
        rcases h3d with ⟨rfl, _⟩
        exact popLargerBackClient_valid hs hp fuel D₂.dropLast fun e he =>
          hD e ((List.dropLast_prefix D₂).subset he)
      | eq => exact .pure _ _
      | gt => exact .pure _ _

private theorem popLargerBackClient_run {α Key : Type} [LinearOrder α]
    {d k cShift cKeyQ cCmp cDeq : ℕ} (newKey : Key) :
    ∀ (fuel : ℕ) {s : KeyedWindowState α Key} {D : List (ℕ × Key)} {a : Unit}
      {e' : KeyedWindowState α Key × List (ℕ × Key)} {tr : (keyedDequeLower α Key d k).Transcript},
      D.length ≤ fuel →
      (keyedDequeLower α Key d k).ClientRun (s, D) (popLargerBackClient newKey fuel) a e' tr →
      e' = (s, (popLargerBack s.cmpKey newKey D).1) ∧
        (keyedDequeLower α Key d k).totalCostTranscript
          (keyedDequeLowerCharge d k cShift cKeyQ cCmp cDeq) (s, D) tr +
          genericDequePotential cCmp cDeq e' ≤
        cDeq + cCmp + genericDequePotential cCmp cDeq (s, D)
  | 0, s, D, a, e', tr, hle, hrun => by
    have hD : D = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hD
    obtain ⟨_, rfl, rfl⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun
    refine ⟨by simp [popLargerBack, popLargerBackRev], ?_⟩
    simp only [StateTransitionSpec.totalCostTranscript_nil, genericDequePotential, List.length_nil]
    omega
  | fuel + 1, s, D, a, e', tr, hle, hrun => by
    simp only [popLargerBackClient] at hrun
    obtain ⟨_, opt, e₁, tr₁, h1, hrun1, rfl⟩ :=
      (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun
    rcases e₁ with ⟨s₁, D₁⟩
    rcases h1 with ⟨rfl, h1d⟩
    dsimp only [dequeSpec, StateTransitionSpec.ofFn] at h1d
    rcases h1d with ⟨rfl, rfl⟩
    cases hrev : D.reverse with
    | nil =>
      have hD : D = [] := List.reverse_eq_nil_iff.mp hrev
      subst hD
      simp only [List.getLast?_nil] at hrun1
      obtain ⟨_, rfl, rfl⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun1
      refine ⟨by simp [popLargerBack, popLargerBackRev], ?_⟩
      simp only [StateTransitionSpec.totalCostTranscript_cons,
        StateTransitionSpec.totalCostTranscript_nil, keyedDequeLowerCharge,
        genericDequePotential]
      omega
    | cons back revInit =>
      have hD : D = revInit.reverse ++ [back] := by
        have := congrArg List.reverse hrev
        simpa only [List.reverse_reverse, List.reverse_cons] using this
      have hgl : D.getLast? = some back := by
        rw [hD, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        simp
      rw [hgl] at hrun1
      dsimp only at hrun1
      obtain ⟨_, ord, e₂, tr₂, h2, hrun2, rfl⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun1
      rcases e₂ with ⟨s₂, D₂⟩
      rcases h2 with ⟨⟨rfl, rfl⟩, rfl⟩
      cases hcmp : s₂.cmpKey newKey back.2 with
      | lt =>
        rw [hcmp] at hrun2
        dsimp only at hrun2
        obtain ⟨_, _, e₃, tr₃, h3, hrun3, rfl⟩ :=
          (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun2
        rcases e₃ with ⟨s₃, D₃⟩
        rcases h3 with ⟨rfl, h3d⟩
        dsimp only [dequeSpec, StateTransitionSpec.ofFn] at h3d
        rcases h3d with ⟨rfl, _⟩
        dsimp only at hD hrev hgl hle hcmp
        have hdrop : D₂.dropLast = revInit.reverse := by
          rw [hD, List.dropLast_concat]
        rw [hdrop] at hrun3
        have hlenD : D₂.length = revInit.reverse.length + 1 := by
          rw [hD, List.length_append, List.length_singleton]
        have hle' : revInit.reverse.length ≤ fuel := by omega
        obtain ⟨he', hcost⟩ := popLargerBackClient_run (cShift := cShift) (cKeyQ := cKeyQ)
          (cCmp := cCmp) (cDeq := cDeq) newKey fuel hle' hrun3
        refine ⟨?_, ?_⟩
        · rw [he']
          dsimp only
          simp only [popLargerBack, hrev, popLargerBackRev, hcmp, ↓reduceIte,
            List.reverse_reverse]
        · simp only [StateTransitionSpec.totalCostTranscript_cons, keyedDequeLowerCharge,
            genericDequePotential, hlenD, hdrop, Nat.mul_add, Nat.mul_one] at hcost ⊢
          omega
      | eq =>
        rw [hcmp] at hrun2
        obtain ⟨_, rfl, rfl⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun2
        refine ⟨?_, ?_⟩
        · dsimp only
          simp only [popLargerBack, hrev, popLargerBackRev, hcmp, reduceCtorEq, ↓reduceIte,
            List.reverse_cons]
          exact Prod.ext rfl hD
        · simp only [StateTransitionSpec.totalCostTranscript_cons,
            StateTransitionSpec.totalCostTranscript_nil, keyedDequeLowerCharge,
            genericDequePotential]
          omega
      | gt =>
        rw [hcmp] at hrun2
        obtain ⟨_, rfl, rfl⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun2
        refine ⟨?_, ?_⟩
        · dsimp only
          simp only [popLargerBack, hrev, popLargerBackRev, hcmp, reduceCtorEq, ↓reduceIte,
            List.reverse_cons]
          exact Prod.ext rfl hD
        · simp only [StateTransitionSpec.totalCostTranscript_cons,
            StateTransitionSpec.totalCostTranscript_nil, keyedDequeLowerCharge,
            genericDequePotential]
          omega

/-- **Lemma 4 — Refinement (`lem:generic-deque`, `main.tex:349-367`)**:
the generic monotone deque layer implements `slidingMinimizerSpec d k` over any valid key oracle
and doubly-ended queue, preserving `DequeInv` (hence linear space `D.length ≤ d`). -/
def genericDequeRefinement {α Key : Type} [LinearOrder α] (d k : ℕ) :
    Refinement (slidingMinimizerSpec (α := α) d k) (keyedDequeLower α Key d k) where
  methods := genericDequeMethods d k
  inv e := e.1.Valid d k ∧ DequeInv d k e.1.stream e.1.keyOf e.2
  abs e := e.1.stream
  valid {e} o hinv _ := by
    rcases e with ⟨s, D⟩
    dsimp only at hinv
    rcases hinv with ⟨hs, hD⟩
    cases o with
    | queryMin =>
      simp only [genericDequeMethods]
      rw [StateTransitionSpec.demonicValid_liftBind_iff]
      exact ⟨trivial, fun _ _ _ => .pure _ _⟩
    | shift c =>
      simp only [genericDequeMethods]
      rw [StateTransitionSpec.demonicValid_liftBind_iff]
      refine ⟨⟨hs, trivial⟩, fun e₁ _ h1 => ?_⟩
      rcases e₁ with ⟨s₁, D₁⟩
      dsimp only at h1
      rcases h1 with ⟨⟨hstream1, hs₁, hpersist1, _⟩, rfl⟩
      rw [StateTransitionSpec.demonicValid_liftBind_iff]
      refine ⟨⟨hs₁, trivial⟩, fun e₂ w₀ h2 => ?_⟩
      rcases e₂ with ⟨s₂, D₂⟩
      dsimp only at h2
      rcases h2 with ⟨⟨rfl, rfl⟩, rfl⟩
      rw [StateTransitionSpec.demonicValid_liftBind_iff]
      refine ⟨trivial, fun e₃ n₁ h3 => ?_⟩
      rcases e₃ with ⟨s₃, D₃⟩
      dsimp only [dequeSpec, StateTransitionSpec.ofFn] at h3
      rcases h3 with ⟨rfl, rfl, rfl⟩
      refine demonicValid_bind (popExpiredClient_valid _ _ _ _) fun _ e₄ tr₄ hrun4 => ?_
      have he4 := (popExpiredClient_run (cShift := 0) (cKeyQ := 0) (cCmp := 0) (cDeq := 0)
        (winStart d s₃.stream) _ le_rfl hrun4).1
      subst he4
      rw [StateTransitionSpec.demonicValid_liftBind_iff]
      refine ⟨⟨hs₁, trivial⟩, fun e₅ opt h5 => ?_⟩
      rcases e₅ with ⟨s₅, D₅⟩
      dsimp only at h5
      rcases h5 with ⟨⟨rfl, rfl⟩, rfl⟩
      dsimp only
      split_ifs with hactNew
      · rw [StateTransitionSpec.demonicValid_liftBind_iff]
        refine ⟨trivial, fun e₆ n₂ h6 => ?_⟩
        rcases e₆ with ⟨s₆, D₆⟩
        dsimp only [dequeSpec, StateTransitionSpec.ofFn] at h6
        rcases h6 with ⟨rfl, rfl, rfl⟩
        have hD_act : ∀ x ∈ (popExpired (winStart d s₆.stream) D₂).1,
            IsActiveKmerPos d k s₆.stream x.1 ∧ x.2 = s₆.keyOf x.1 := by
          intro x hx
          have hxD : x ∈ D₂ := (popExpired_suffix _ D₂).subset hx
          have hact_old := hD.all_active x hxD
          have hge := popExpired_all_ge hD.pos_strict_mono x hx
          have hact_new : IsActiveKmerPos d k s₆.stream x.1 :=
            ⟨hact_old.1, hge, by
              rw [hstream1, List.length_append, List.length_singleton]
              have := hact_old.2.2; omega⟩
          exact ⟨hact_new, by rw [hD.keys_match x hxD, hpersist1 x.1 hact_old hact_new]⟩
        refine demonicValid_bind (popLargerBackClient_valid hs₁ hactNew _ _ hD_act)
          fun _ e₇ _ _ => ?_
        rw [StateTransitionSpec.demonicValid_liftBind_iff]
        exact ⟨trivial, fun _ _ _ => .pure _ _⟩
      · exact .pure _ _
  correct {e} o {ans e' tr} hinv _ hrun := by
    rcases e with ⟨s, D⟩
    dsimp only at hinv
    rcases hinv with ⟨hs, hD⟩
    cases o with
    | queryMin =>
      dsimp only [genericDequeMethods] at hrun
      obtain ⟨_, opt, e₁, tr₁, h1, hrest, _⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun
      rcases e₁ with ⟨s₁, D₁⟩
      dsimp only [dequeSpec, StateTransitionSpec.ofFn] at h1
      rcases h1 with ⟨rfl, rfl, rfl⟩
      obtain ⟨rfl, rfl, _⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrest
      exact ⟨⟨rfl, hD.query_eq_leftmostMinimizerAbs⟩, ⟨hs, hD⟩⟩
    | shift c =>
      dsimp only [genericDequeMethods] at hrun
      obtain ⟨_, _, e₁, tr₁, h1, hrun1, _⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun
      rcases e₁ with ⟨s₁, D₁⟩
      dsimp only at h1
      rcases h1 with ⟨⟨hstream1, hs₁, hpersist1, _⟩, rfl⟩
      obtain ⟨_, w₀, e₂, tr₂, h2, hrun2, _⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun1
      rcases e₂ with ⟨s₂, D₂⟩
      dsimp only at h2
      rcases h2 with ⟨⟨rfl, rfl⟩, rfl⟩
      obtain ⟨_, n₁, e₃, tr₃, h3, hrun3, _⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun2
      rcases e₃ with ⟨s₃, D₃⟩
      dsimp only [dequeSpec, StateTransitionSpec.ofFn] at h3
      rcases h3 with ⟨rfl, rfl, rfl⟩
      obtain ⟨_, e₄, tr₄, tr₅, hrun4, hrun5, _⟩ :=
        StateTransitionSpec.clientRun_bind_iff.mp hrun3
      have he4 := (popExpiredClient_run (cShift := 0) (cKeyQ := 0) (cCmp := 0) (cDeq := 0)
        (winStart d s₃.stream) _ le_rfl hrun4).1
      subst he4
      obtain ⟨_, opt, e₅, tr₅', h5, hrun5', _⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun5
      rcases e₅ with ⟨s₅, D₅⟩
      dsimp only at h5
      rcases h5 with ⟨⟨rfl, hopt⟩, rfl⟩
      have hslide := dequeInv_slide (c := c) (keyOf' := s₅.keyOf) (cmp' := s₅.cmpKey) hD
        (fun p hp hp' => hpersist1 p hp (hstream1.symm ▸ hp'))
        (fun p q hp hq => by
          have h := hs₁ p q (hstream1.symm ▸ hp) (hstream1.symm ▸ hq)
          rwa [hstream1] at h)
        (newEntry := opt)
        (by rw [hopt, hstream1, List.length_append, List.length_singleton])
      rw [hopt] at hrun5' hslide
      dsimp only at hrun5' hslide
      split_ifs at hrun5' hslide with hactNew
      · obtain ⟨_, n₂, e₆, tr₆, h6, hrun6, _⟩ :=
          (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun5'
        rcases e₆ with ⟨s₆, D₆⟩
        dsimp only [dequeSpec, StateTransitionSpec.ofFn] at h6
        rcases h6 with ⟨rfl, rfl, rfl⟩
        obtain ⟨_, e₇, tr₇, tr₈, hrun7, hrun8, _⟩ :=
          StateTransitionSpec.clientRun_bind_iff.mp hrun6
        have he7 := (popLargerBackClient_run (cShift := 0) (cKeyQ := 0) (cCmp := 0)
          (cDeq := 0) _ _ le_rfl hrun7).1
        subst he7
        obtain ⟨_, _, e₈, tr₉, h8, hrun9, _⟩ :=
          (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun8
        rcases e₈ with ⟨s₈, D₈⟩
        dsimp only [dequeSpec, StateTransitionSpec.ofFn] at h8
        rcases h8 with ⟨rfl, rfl, _⟩
        obtain ⟨rfl, rfl, _⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun9
        refine ⟨⟨hstream1, rfl⟩, hs₁, ?_⟩
        rw [hstream1]
        simpa only [dequeSlide, hstream1] using hslide
      · obtain ⟨rfl, rfl, _⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun5'
        refine ⟨⟨hstream1, rfl⟩, hs₁, ?_⟩
        rw [hstream1]
        simpa only [dequeSlide, hstream1] using hslide

/-- Characterization of the invariant of `genericDequeRefinement`. -/
theorem genericDequeRefinement_inv {α Key : Type} [LinearOrder α] (d k : ℕ)
    (e : KeyedWindowState α Key × List (ℕ × Key)) :
    (genericDequeRefinement (α := α) (Key := Key) d k).inv e ↔
      e.1.Valid d k ∧ DequeInv d k e.1.stream e.1.keyOf e.2 := by
  rfl

/-- **Lemma 4 — Amortized cost refinement (`lem:generic-deque`, `main.tex:349-367`)**:
each slide takes amortized `cShift + 2 * cKeyQ + 2 * cCmp + 7 * cDeq` (amortized `O(1)` beyond
the key-oracle shift cost `cShift`), and each `queryMin` takes worst-case `cDeq` (`O(1)`). -/
theorem genericDequeRefinement_amortized {α Key : Type} [LinearOrder α]
    (d k cShift cKeyQ cCmp cDeq : ℕ) :
    (genericDequeRefinement (α := α) (Key := Key) d k).Amortized
      (keyedDequeLowerCharge d k cShift cKeyQ cCmp cDeq)
      (genericDequeUpperCharge d k cShift cKeyQ cCmp cDeq)
      (genericDequePotential cCmp cDeq) := by
  refine ⟨fun {e} o {ans e' tr} _ _ hrun => ?_⟩
  rcases e with ⟨s, D⟩
  cases o with
  | queryMin =>
    dsimp only [genericDequeRefinement, genericDequeMethods] at hrun
    obtain ⟨_, opt, e₁, tr₁, h1, hrest, rfl⟩ :=
      (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun
    rcases e₁ with ⟨s₁, D₁⟩
    dsimp only [dequeSpec, StateTransitionSpec.ofFn] at h1
    rcases h1 with ⟨rfl, rfl, rfl⟩
    obtain ⟨_, rfl, rfl⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrest
    simp only [StateTransitionSpec.totalCostTranscript_cons,
      StateTransitionSpec.totalCostTranscript_nil, keyedDequeLowerCharge,
      genericDequeUpperCharge, genericDequePotential]
    omega
  | shift c =>
    dsimp only [genericDequeRefinement, genericDequeMethods] at hrun
    obtain ⟨_, _, e₁, tr₁, h1, hrun1, rfl⟩ :=
      (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun
    rcases e₁ with ⟨s₁, D₁⟩
    dsimp only at h1
    rcases h1 with ⟨_, rfl⟩
    obtain ⟨_, w₀, e₂, tr₂, h2, hrun2, rfl⟩ :=
      (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun1
    rcases e₂ with ⟨s₂, D₂⟩
    dsimp only at h2
    rcases h2 with ⟨⟨rfl, rfl⟩, rfl⟩
    obtain ⟨_, n₁, e₃, tr₃, h3, hrun3, rfl⟩ :=
      (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun2
    rcases e₃ with ⟨s₃, D₃⟩
    dsimp only [dequeSpec, StateTransitionSpec.ofFn] at h3
    rcases h3 with ⟨rfl, rfl, rfl⟩
    obtain ⟨_, e₄, tr₄, tr₅, hrun4, hrun5, rfl⟩ :=
      StateTransitionSpec.clientRun_bind_iff.mp hrun3
    obtain ⟨he4, hcost4⟩ :=
      popExpiredClient_run (cShift := cShift) (cKeyQ := cKeyQ) (cCmp := cCmp) (cDeq := cDeq)
        (winStart d s₃.stream) _ le_rfl hrun4
    have hsplit4 := StateTransitionSpec.totalCostTranscript_append
      (keyedDequeLowerCharge d k cShift cKeyQ cCmp cDeq) hrun4.validTranscript tr₅
    subst he4
    obtain ⟨_, opt, e₅, tr₅', h5, hrun5', rfl⟩ :=
      (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun5
    rcases e₅ with ⟨s₅, D₅⟩
    dsimp only at h5
    rcases h5 with ⟨⟨rfl, hopt⟩, rfl⟩
    rw [hopt] at hrun5'
    dsimp only at hrun5'
    split_ifs at hrun5' with hactNew
    · obtain ⟨_, n₂, e₆, tr₆, h6, hrun6, rfl⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun5'
      rcases e₆ with ⟨s₆, D₆⟩
      dsimp only [dequeSpec, StateTransitionSpec.ofFn] at h6
      rcases h6 with ⟨rfl, rfl, rfl⟩
      obtain ⟨_, e₇, tr₇, tr₈, hrun7, hrun8, rfl⟩ :=
        StateTransitionSpec.clientRun_bind_iff.mp hrun6
      obtain ⟨he7, hcost7⟩ :=
        popLargerBackClient_run (cShift := cShift) (cKeyQ := cKeyQ) (cCmp := cCmp)
          (cDeq := cDeq) _ _ le_rfl hrun7
      have hsplit7 := StateTransitionSpec.totalCostTranscript_append
        (keyedDequeLowerCharge d k cShift cKeyQ cCmp cDeq) hrun7.validTranscript tr₈
      subst he7
      obtain ⟨_, _, e₈, tr₉, h8, hrun9, rfl⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun8
      rcases e₈ with ⟨s₈, D₈⟩
      dsimp only [dequeSpec, StateTransitionSpec.ofFn] at h8
      rcases h8 with ⟨rfl, rfl, _⟩
      obtain ⟨_, rfl, rfl⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun9
      simp only [StateTransitionSpec.totalCostTranscript_cons, keyedDequeLowerCharge]
      rw [hsplit4]
      simp only [StateTransitionSpec.totalCostTranscript_cons, keyedDequeLowerCharge]
      rw [hsplit7]
      simp only [StateTransitionSpec.totalCostTranscript_cons,
        StateTransitionSpec.totalCostTranscript_nil, keyedDequeLowerCharge,
        genericDequeUpperCharge, genericDequePotential, List.length_append,
        List.length_singleton, Nat.mul_add, Nat.mul_one] at hcost4 hcost7 ⊢
      omega
    · obtain ⟨_, rfl, rfl⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrun5'
      simp only [StateTransitionSpec.totalCostTranscript_cons, keyedDequeLowerCharge]
      rw [hsplit4]
      simp only [StateTransitionSpec.totalCostTranscript_cons,
        StateTransitionSpec.totalCostTranscript_nil, keyedDequeLowerCharge,
        genericDequeUpperCharge, genericDequePotential] at hcost4 ⊢
      omega

/-- **Lemma 4 — Realized client certificate (`lem:generic-deque`, `main.tex:349-354`)**:
for any native realization `R` of `keyedDequeLower α Key d k` with amortized shift cost `cShift`
and constant query/comparison/deque costs, the realized minimizer structure maintains the leftmost
lexicographic minimizer in amortized `cShift + O(1)` per shift and worst-case `O(1)` per query. -/
theorem lem_generic_deque_realized {α Key : Type} [LinearOrder α]
    {d k cShift cKeyQ cCmp cDeq : ℕ}
    {C τ : Type v} {exec : Execution (keyedDequeLower α Key d k) C τ}
    (R : StateTransitionImpl (keyedDequeLower α Key d k) exec)
    {weight : τ → ℕ} {ψ : (keyedDequeLower α Key d k).State → C → ℕ}
    (hB : Amortized R weight ψ (keyedDequeLowerCharge d k cShift cKeyQ cCmp cDeq))
    (absR : C → (keyedDequeLower α Key d k).State) (hR : ∀ {e c}, R.rep e c → e = absR c) :
    Amortized ((genericDequeRefinement (α := α) (Key := Key) d k).toModule.realize R)
      (total weight)
      (fun _ c => genericDequePotential cCmp cDeq (absR c) + ψ (absR c) c)
      (genericDequeUpperCharge d k cShift cKeyQ cCmp cDeq) :=
  (genericDequeRefinement_amortized d k cShift cKeyQ cCmp cDeq).realize hB absR hR

/-! ## Product lifting helper for composing key-oracle refinements with the deque layer -/

/-- Lift an `E`-client into the left factor of `product E F`. -/
def liftLeftClient {E F : StateTransitionSpec.{0, 0, 0}} {β : Type} :
    E.Client β → (product E F).Client β
  | .pure a => .pure a
  | .liftBind o k => .liftBind (.inl o) fun r => liftLeftClient (k r)

/-- Lifting a refinement `M : Refinement D E` to the left factor of `product D F → product E F`. -/
def refinementProdLeft {D E F : StateTransitionSpec.{0, 0, 0}} (M : Refinement D E) :
    Refinement (product D F) (product E F) where
  methods
    | .inl o => liftLeftClient (M.methods o)
    | .inr o => .liftBind (.inr o) fun r => .pure r
  inv p := M.inv p.1
  abs p := (M.abs p.1, p.2)
  valid {p} o hinv hv := by
    rcases p with ⟨e, f⟩
    cases o with
    | inl o =>
      have hvM := M.valid o hinv hv
      have liftValid : ∀ {β : Type} {c : E.Client β} {e₀ : E.State},
          E.DemonicValid e₀ c → (product E F).DemonicValid (e₀, f) (liftLeftClient c) := by
        intro β c e₀ h
        induction h with
        | pure s a => exact .pure _ _
        | liftBind op k hvo _ ih =>
          simp only [liftLeftClient]
          rw [StateTransitionSpec.demonicValid_liftBind_iff]
          exact ⟨hvo, fun p' r ⟨hstep, hf⟩ => by
            rcases p' with ⟨e', f'⟩; dsimp only at hf; subst hf; exact ih e' r hstep⟩
      exact liftValid hvM
    | inr o =>
      rw [StateTransitionSpec.demonicValid_liftBind_iff]
      exact ⟨hv, fun _ _ _ => .pure _ _⟩
  correct {p} o {ans p' tr} hinv hv hrun := by
    rcases p with ⟨e, f⟩
    cases o with
    | inl o =>
      have extract : ∀ {β : Type} {c : E.Client β} {e₀ : E.State} {f₀ : F.State}
          {a : β} {p₁ : E.State × F.State} {tr₁ : (product E F).Transcript},
          (product E F).ClientRun (e₀, f₀) (liftLeftClient c) a p₁ tr₁ →
          p₁.2 = f₀ ∧ ∃ trE, E.ClientRun e₀ c a p₁.1 trE := by
        intro β c
        induction c with
        | pure x =>
          intro e₀ f₀ a p₁ tr₁ h
          obtain ⟨rfl, rfl, _⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp h
          exact ⟨rfl, [], .pure _ _⟩
        | liftBind op k ih =>
          intro e₀ f₀ a p₁ tr₁ h
          simp only [liftLeftClient] at h
          obtain ⟨hvo, r, q₁, tr', hstep, hrest, _⟩ :=
            (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp h
          rcases q₁ with ⟨e₁, f₁⟩
          rcases hstep with ⟨hstepE, hf⟩
          dsimp only at hf
          subst hf
          obtain ⟨hf', trE, hrunE⟩ := ih r hrest
          exact ⟨hf', _, .liftBind op k r hvo hstepE hrunE⟩
      obtain ⟨hf', trE, hrunE⟩ := extract hrun
      obtain ⟨hstepD, hinv'⟩ := M.correct o hinv hv hrunE
      exact ⟨⟨hstepD, hf'⟩, hinv'⟩
    | inr o =>
      dsimp only at hrun
      obtain ⟨_, r, q₁, tr', hstep, hrest, _⟩ :=
        (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun
      obtain ⟨rfl, rfl, _⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrest
      rcases hstep with ⟨he, hf⟩
      exact ⟨⟨congrArg M.abs he, hf⟩, he ▸ hinv⟩

/-- The state abstraction of `refinementProdLeft M` applies `M.abs` to the left component and leaves
the right component unchanged. -/
@[simp] theorem refinementProdLeft_abs {D E F : StateTransitionSpec.{0, 0, 0}}
    (M : Refinement D E) (p : E.State × F.State) :
    (refinementProdLeft (F := F) M).abs p = (M.abs p.1, p.2) := by
  rfl

/-- The invariant of `refinementProdLeft M` checks `M.inv` on the left component. -/
@[simp] theorem refinementProdLeft_inv {D E F : StateTransitionSpec.{0, 0, 0}}
    (M : Refinement D E) (p : E.State × F.State) :
    (refinementProdLeft (F := F) M).inv p = M.inv p.1 := by
  rfl

/-- Lifting an amortized refinement across `refinementProdLeft`. -/
theorem refinementProdLeft_amortized {D E F : StateTransitionSpec.{0, 0, 0}}
    {M : Refinement D E} {lower : E.State → E.Op → ℕ} {upper : D.State → D.Op → ℕ}
    {chargeF : F.State → F.Op → ℕ} {Φ : E.State → ℕ}
    (hA : M.Amortized lower upper Φ) :
    (refinementProdLeft (F := F) M).Amortized
      (productCharge lower chargeF) (productCharge upper chargeF) (fun p => Φ p.1) := by
  refine ⟨fun {p} o {ans p' tr} hinv hv hrun => ?_⟩
  rcases p with ⟨e, f⟩
  cases o with
  | inl o =>
    dsimp only [refinementProdLeft] at hrun
    have extractCost : ∀ {β : Type} {c : E.Client β} {e₀ : E.State} {f₀ : F.State}
        {a : β} {p₁ : E.State × F.State} {tr₁ : (product E F).Transcript},
        (product E F).ClientRun (e₀, f₀) (liftLeftClient c) a p₁ tr₁ →
        ∃ trE, E.ClientRun e₀ c a p₁.1 trE ∧
          (product E F).totalCostTranscript (productCharge lower chargeF) (e₀, f₀) tr₁ =
            E.totalCostTranscript lower e₀ trE := by
      intro β c
      induction c with
      | pure x =>
        intro e₀ f₀ a p₁ tr₁ h
        obtain ⟨rfl, rfl, rfl⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp h
        exact ⟨[], .pure _ _, rfl⟩
      | liftBind op k ih =>
        intro e₀ f₀ a p₁ tr₁ h
        simp only [liftLeftClient] at h
        obtain ⟨hvo, r, q₁, tr', hstep, hrest, rfl⟩ :=
          (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp h
        rcases q₁ with ⟨e₁, f₁⟩
        rcases hstep with ⟨hstepE, hf⟩
        dsimp only at hf
        subst hf
        obtain ⟨trE, hrunE, hcost⟩ := ih r hrest
        exact ⟨_, .liftBind op k r hvo hstepE hrunE, by simp [productCharge, hcost]⟩
    obtain ⟨trE, hrunE, hcost⟩ := extractCost hrun
    rw [hcost]
    exact hA.step o hinv hv hrunE
  | inr o =>
    dsimp only [refinementProdLeft] at hrun
    obtain ⟨_, r, q₁, tr', hstep, hrest, rfl⟩ :=
      (StateTransitionSpec.clientRun_liftBind_iff _ _ _ _ _ _).mp hrun
    obtain ⟨_, rfl, rfl⟩ := (StateTransitionSpec.clientRun_pure_iff _ _ _ _ _).mp hrest
    rcases hstep with ⟨he, _⟩
    simp only [StateTransitionSpec.totalCostTranscript_cons,
      StateTransitionSpec.totalCostTranscript_nil, productCharge, refinementProdLeft, he]
    omega

end Papers.arxiv_2607_00389
