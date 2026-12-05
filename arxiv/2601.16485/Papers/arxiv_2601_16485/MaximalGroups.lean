module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Mitsuru Funakoshi, Takuya
   Mieno, Masakazu Ishihata, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, Masayuki Takeda,
   "Online Computation of Palindromes and Suffix Trees on Tries", arXiv:2601.16485,
   https://arxiv.org/abs/2601.16485. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16485.Palindromes
public import Papers.arxiv_2601_16485.TriePalindromes

/-!
# Arithmetic-Progression Group Operations for Maximal Palindromes in a Trie (Section 3)

This module formalizes the combinatorial and algebraic core of Section 3 of `arXiv:2601.16485`:

- **Fine–Wilf periodicity lemma** (`isPeriod_gcd`, `isPeriod_mul`).
- **Maximal palindromes ending at a trie node** (`Trie.maxPalEndsAt`): exact characterization of
  the non-empty maximal palindromes of `T` ending at `v ∈ T.nodes`, leaf-insertion recurrence,
  and proof that `groupByDiff (T.maxPalEndsAt v)` has `≤ 4 * Nat.log 2 v.length + 4` groups.
- **`O(1)`-per-group operations** (`consGroup`, `normalizeGroups`, `splitGroup`, `splitGroups`,
  `insertGroupsStep`, `unshiftGroup`, `unshiftGroups`, `mergeDisjointGroups`, `deleteGroupsStep`)
  implementing Cases 1–4 (`main.tex:671-693`), merging (`main.tex:715-721`), and reverse merging
  on leaf deletion (`main.tex:744-746`), together with the **No-Interleaving Theorem**
  (`no_interleave_shifted_group`) proved via Fine–Wilf.
-/

public section

namespace Papers.arxiv_2601_16485

open Cslib.Algorithms.Lean.KMP

section FineWilfAndNodeEnds

variable {α : Type*}

/-- Fine–Wilf periodicity lemma (weak form): if `p` and `q` are positive periods of `w` with
`p + q ≤ w.length`, then `Nat.gcd p q` is also a period of `w`. -/
theorem isPeriod_gcd {w : List α} {p q : ℕ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hp : IsPeriod w p) (hq : IsPeriod w q) (hlen : p + q ≤ w.length) :
    IsPeriod w (Nat.gcd p q) := by
  have hdiff_of_lt : ∀ {a b : ℕ}, 0 < a → a < b → IsPeriod w a → IsPeriod w b →
      a + b ≤ w.length → IsPeriod w (b - a) := by
    intro a b ha hab hpa hpb hlen' i hi
    by_cases hlt : i + b < w.length
    · have h1 := hpb i hlt
      have h2 := hpa (i + (b - a)) (by omega)
      have hidx : i + (b - a) + a = i + b := by omega
      simp only [hidx] at h2
      exact h1.trans h2.symm
    · have hia : a ≤ i := by omega
      have h1 := hpa (i - a) (by omega)
      have h2 := hpb (i - a) (by omega)
      have hidx1 : i - a + a = i := by omega
      have hidx2 : i - a + b = i + (b - a) := by omega
      simp only [hidx1] at h1
      simp only [hidx2] at h2
      exact h1.symm.trans h2
  induction hs : p + q using Nat.strong_induction_on generalizing p q with
  | _ s ih =>
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · have hdiff := hdiff_of_lt hp0 hpq hp hq hlen
      have hgcd : Nat.gcd p q = Nat.gcd p (q - p) := by
        rw [Nat.gcd_comm p q, ← Nat.gcd_sub_self_left (le_of_lt hpq), Nat.gcd_comm]
      rw [hgcd]
      exact ih (p + (q - p)) (by omega) hp0 (by omega) hp hdiff (by omega) rfl
    · simpa [Nat.gcd_self] using hp
    · have hdiff := hdiff_of_lt hq0 hqp hq hp (by omega)
      have hgcd : Nat.gcd p q = Nat.gcd q (p - q) := by
        rw [← Nat.gcd_sub_self_left (le_of_lt hqp), Nat.gcd_comm]
      rw [hgcd]
      exact ih (q + (p - q)) (by omega) hq0 (by omega) hq hdiff (by omega) rfl

/-- Multiples of a period are also periods. -/
theorem isPeriod_mul {w : List α} {d : ℕ} (hd : IsPeriod w d) (k : ℕ) :
    IsPeriod w (k * d) := by
  induction k with
  | zero =>
    intro i hi
    simp
  | succ k ih =>
    intro i hi
    have h1 := ih i (by rw [Nat.succ_mul] at hi; omega)
    have h2 := hd (i + k * d) (by rw [Nat.succ_mul] at hi; omega)
    have hidx : i + k * d + d = i + (k + 1) * d := by rw [Nat.succ_mul]; omega
    simp only [hidx] at h2
    exact h1.trans h2

/-- The sorted list of lengths of non-empty maximal palindromes of trie `T` ending at node `v`. -/
@[expose] def Trie.maxPalEndsAt [DecidableEq α] (T : Trie α) (v : List α) : List ℕ :=
  (maxPalEndLengths v v.length).filter fun l ↦
    match precChar v v.length l with
    | none => true
    | some c => decide (v ++ [c] ∉ T.nodes)

/-- Membership in `T.maxPalEndsAt v`. -/
theorem Trie.mem_maxPalEndsAt_iff [DecidableEq α] {T : Trie α} {v : List α} {l : ℕ} :
    l ∈ T.maxPalEndsAt v ↔
      IsMaxPalEnd v v.length l ∧
      ∀ c : α, precChar v v.length l = some c → v ++ [c] ∉ T.nodes := by
  simp only [Trie.maxPalEndsAt, List.mem_filter, mem_maxPalEndLengths_iff]
  constructor
  · rintro ⟨hmp, hf⟩
    refine ⟨hmp, fun c hc ↦ ?_⟩
    rw [hc] at hf
    simpa using hf
  · rintro ⟨hmp, hall⟩
    refine ⟨hmp, ?_⟩
    cases hc : precChar v v.length l with
    | none => rfl
    | some c => simp [hall c hc]

/-- At the root `[]`, `T.maxPalEndsAt []` is empty. -/
@[simp] theorem Trie.maxPalEndsAt_nil [DecidableEq α] (T : Trie α) : T.maxPalEndsAt [] = [] := by
  simp [Trie.maxPalEndsAt]

/-- `T.maxPalEndsAt v` is strictly increasing. -/
theorem Trie.pairwise_lt_maxPalEndsAt [DecidableEq α] (T : Trie α) (v : List α) :
    (T.maxPalEndsAt v).Pairwise (· < ·) :=
  List.Pairwise.filter _ (pairwise_lt_maxPalEndLengths v v.length)

/-- At a leaf `v` of `T`, `T.maxPalEndsAt v` equals all non-empty palindromic suffixes of `v`. -/
theorem Trie.maxPalEndsAt_of_isLeaf [DecidableEq α] {T : Trie α} {v : List α} (hv : T.IsLeaf v) :
    T.maxPalEndsAt v = maxPalEndLengths v v.length := by
  rw [Trie.maxPalEndsAt]
  apply List.filter_eq_self.mpr
  intro l _
  cases precChar v v.length l with
  | none => rfl
  | some c => simp [hv.2.2 c]

/-- Exact equivalence between `l ∈ T.maxPalEndsAt v` and non-empty maximal palindrome occurrences
`(v.take (v.length - l), v) ∈ T.maximalPalindromes`. -/
theorem Trie.isMaxPalOcc_take_iff_mem_maxPalEndsAt [DecidableEq α] {T : Trie α}
    {v : List α} (hv : v ∈ T.nodes) {l : ℕ} :
    (1 ≤ l ∧ l ≤ v.length ∧ T.IsMaxPalOcc (v.take (v.length - l)) v) ↔
      l ∈ T.maxPalEndsAt v := by
  rw [Trie.mem_maxPalEndsAt_iff, isMaxPalEnd_length_iff]
  constructor
  · rintro ⟨hl1, hle, hocc⟩
    have hdrop_len : (v.take (v.length - l)).length = v.length - l :=
      List.length_take_of_le (by omega)
    have hpal : (v.drop (v.length - l)).Palindrome := by
      have h := hocc.2.2.2.1; rwa [hdrop_len] at h
    refine ⟨⟨hl1, hle, hpal⟩, fun c hc ↦ ?_⟩
    have hlt : l < v.length := by
      by_contra hge
      rw [precChar_of_le (Nat.not_lt.mp hge)] at hc; cases hc
    have hc_eq : v[v.length - l - 1]'(by omega) = c := by
      rw [precChar_of_lt hlt, List.getElem?_eq_getElem (by omega)] at hc
      exact Option.some.inj hc
    intro hch
    rcases hocc.2.2.2.2 with ⟨_, hnil⟩ | ⟨_, hleaf⟩ | ⟨_, _, hnoext⟩
    · have := congrArg List.length hnil
      rw [hdrop_len, List.length_nil] at this; omega
    · exact hleaf.2.2 c hch
    · apply hnoext c hch
      rw [hdrop_len]
      have hdrop_ext : (v ++ [c]).drop (v.length - l - 1) =
          c :: ((v.drop (v.length - l)) ++ [c]) := by
        rw [List.drop_append_of_le_length (by omega),
          List.drop_eq_getElem_cons (by omega), hc_eq, List.cons_append]
        have h1 : v.length - l - 1 + 1 = v.length - l := by omega
        rw [h1]
      rw [hdrop_ext]
      exact List.Palindrome.cons_concat c hpal
  · rintro ⟨⟨hl1, hle, hpal⟩, hall⟩
    have hdrop_len : (v.take (v.length - l)).length = v.length - l :=
      List.length_take_of_le (by omega)
    refine ⟨hl1, hle, T.prefix_closed (List.take_prefix _ v) hv, hv, List.take_prefix _ v,
      by rwa [hdrop_len], ?_⟩
    have hne_uv : v.take (v.length - l) ≠ v := by
      intro heq
      have := congrArg List.length heq
      rw [hdrop_len] at this; omega
    by_cases hfull : l = v.length
    · left
      exact ⟨hne_uv, by rw [hfull, Nat.sub_self, List.take_zero]⟩
    · by_cases hch : ∃ d : α, v ++ [d] ∈ T.nodes
      · right; right
        have hne_u : v.take (v.length - l) ≠ [] := by
          intro h0
          have := congrArg List.length h0
          rw [hdrop_len, List.length_nil] at this; omega
        refine ⟨hne_u, hch, fun d hd hpald ↦ ?_⟩
        rw [hdrop_len] at hpald
        have hdrop_ext : (v ++ [d]).drop (v.length - l - 1) =
            v[v.length - l - 1]'(by omega) :: ((v.drop (v.length - l)) ++ [d]) := by
          rw [List.drop_append_of_le_length (by omega),
            List.drop_eq_getElem_cons (by omega), List.cons_append]
          have h1 : v.length - l - 1 + 1 = v.length - l := by omega
          rw [h1]
        rw [hdrop_ext] at hpald
        have hr := hpald.reverse_eq
        simp only [List.reverse_cons, List.reverse_append, List.reverse_nil, List.nil_append,
          List.singleton_append] at hr
        have hdeq : d = v[v.length - l - 1]'(by omega) := (List.cons.inj hr).1
        have hpc : precChar v v.length l = some d := by
          rw [precChar_of_lt (by omega), List.getElem?_eq_getElem (by omega), hdeq]
        exact hall d hpc hd
      · push Not at hch
        right; left
        refine ⟨hne_uv, hv, ?_, hch⟩
        intro hv0; subst hv0; simp at hle; omega

/-- Helper: inserting a fresh leaf `u ++ [a]` updates `maxPalEndsAt` at `u` by removing precisely
those lengths whose preceding character is `a`. -/
theorem Trie.maxPalEndsAt_insertLeaf_parent [DecidableEq α] (T : Trie α)
    {u : List α} {a : α} (hu : u ∈ T.nodes) :
    (T.insertLeaf u a hu).maxPalEndsAt u =
      (T.maxPalEndsAt u).filter (fun l ↦ decide (precChar u u.length l ≠ some a)) := by
  simp only [Trie.maxPalEndsAt, List.filter_filter]
  apply List.filter_congr
  intro l _
  simp only [Trie.insertLeaf_nodes, Finset.mem_insert]
  cases hc : precChar u u.length l with
  | none => simp
  | some c =>
    by_cases hca : c = a
    · subst hca; simp
    · have hne : u ++ [c] ≠ u ++ [a] := by
        intro h; exact hca (List.singleton_injective (List.append_cancel_left h))
      simp [hne, hca]

/-- Helper: inserting a fresh leaf `u ++ [a]` leaves `maxPalEndsAt` unchanged at all nodes
`v ≠ u` already in `T.nodes`. -/
theorem Trie.maxPalEndsAt_insertLeaf_other [DecidableEq α] (T : Trie α)
    {u v : List α} {a : α} (hu : u ∈ T.nodes) (hvu : v ≠ u) :
    (T.insertLeaf u a hu).maxPalEndsAt v = T.maxPalEndsAt v := by
  simp only [Trie.maxPalEndsAt]
  apply List.filter_congr
  intro l _
  simp only [Trie.insertLeaf_nodes, Finset.mem_insert]
  cases hc : precChar v v.length l with
  | none => simp
  | some c =>
    have hne : v ++ [c] ≠ u ++ [a] := by
      intro h
      have h1 := congrArg List.dropLast h
      simp only [List.dropLast_concat] at h1
      exact hvu h1
    simp [hne]

/-- Helper: palindromic suffixes of `u ++ [a]` of length `≥ 3` are precisely `l + 2` for
palindromic suffixes `l` of `u` preceded by `a`. -/
theorem isMaxPalEnd_append_ge_three_iff {u : List α} {a : α} {m : ℕ} (hm : 3 ≤ m) :
    IsMaxPalEnd (u ++ [a]) (u ++ [a]).length m ↔
      IsMaxPalEnd u u.length (m - 2) ∧ precChar u u.length (m - 2) = some a := by
  rw [isMaxPalEnd_length_iff, isMaxPalEnd_length_iff]
  simp only [List.length_append, List.length_singleton]
  constructor
  · rintro ⟨_, hle, hpal⟩
    have hlt : m - 2 < u.length := by omega
    have hidx1 : u.length + 1 - m = u.length - (m - 2) - 1 := by omega
    have hidx2 : u.length - (m - 2) - 1 + 1 = u.length - (m - 2) := by omega
    have hdrop : (u ++ [a]).drop (u.length + 1 - m) =
        u[u.length - (m - 2) - 1]'(by omega) :: (u.drop (u.length - (m - 2)) ++ [a]) := by
      rw [hidx1, List.drop_append_of_le_length (by omega),
        List.drop_eq_getElem_cons (by omega), hidx2, List.cons_append]
    rw [hdrop] at hpal
    have hrev := hpal.reverse_eq
    simp only [List.reverse_cons, List.reverse_append, List.reverse_nil, List.nil_append,
      List.singleton_append] at hrev
    have hchar : u[u.length - (m - 2) - 1]'(by omega) = a := (List.cons.inj hrev).1.symm
    have hmid_rev : (u.drop (u.length - (m - 2))).reverse = u.drop (u.length - (m - 2)) := by
      have htail := (List.cons.inj hrev).2
      rw [List.append_eq, hchar] at htail
      exact List.append_cancel_right htail
    have hmid_pal : (u.drop (u.length - (m - 2))).Palindrome := by
      rw [List.Palindrome.iff_getElem?]
      intro k hk
      have h1 := List.getElem?_reverse hk
      rwa [hmid_rev] at h1
    refine ⟨⟨by omega, by omega, hmid_pal⟩, ?_⟩
    rw [precChar_of_lt hlt, List.getElem?_eq_getElem (by omega), hchar]
  · rintro ⟨⟨_, hle, hpal⟩, hpc⟩
    have hlt : m - 2 < u.length := by
      by_contra hge
      rw [precChar_of_le (Nat.not_lt.mp hge)] at hpc; cases hpc
    have hchar : u[u.length - (m - 2) - 1]'(by omega) = a := by
      rw [precChar_of_lt hlt, List.getElem?_eq_getElem (by omega)] at hpc
      exact Option.some.inj hpc
    refine ⟨by omega, by omega, ?_⟩
    have hidx1 : u.length + 1 - m = u.length - (m - 2) - 1 := by omega
    have hidx2 : u.length - (m - 2) - 1 + 1 = u.length - (m - 2) := by omega
    have hdrop : (u ++ [a]).drop (u.length + 1 - m) =
        a :: (u.drop (u.length - (m - 2)) ++ [a]) := by
      rw [hidx1, List.drop_append_of_le_length (by omega),
        List.drop_eq_getElem_cons (by omega), hidx2, hchar, List.cons_append]
    rw [hdrop]
    exact List.Palindrome.cons_concat a hpal

/-- Length `1` is always a palindromic suffix of `u ++ [a]`. -/
theorem isMaxPalEnd_append_one (u : List α) (a : α) :
    IsMaxPalEnd (u ++ [a]) (u ++ [a]).length 1 := by
  rw [isMaxPalEnd_length_iff]
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
  refine ⟨le_refl 1, by omega, ?_⟩
  rw [List.drop_left]
  exact List.Palindrome.singleton a

/-- Length `2` is a palindromic suffix of `u ++ [a]` iff `u.getLast? = some a`. -/
theorem isMaxPalEnd_append_two_iff (u : List α) (a : α) :
    IsMaxPalEnd (u ++ [a]) (u ++ [a]).length 2 ↔ u.getLast? = some a := by
  rw [isMaxPalEnd_length_iff]
  simp only [List.length_append, List.length_singleton]
  cases hu : u.reverse with
  | nil =>
    have hu0 : u = [] := List.reverse_eq_nil_iff.mp hu
    subst hu0
    simp
  | cons b rev_rest =>
    have hu_eq : u = rev_rest.reverse ++ [b] := by
      have := congrArg List.reverse hu
      simpa using this
    rw [hu_eq]
    simp only [List.length_append, List.length_singleton, List.getLast?_concat, Option.some.injEq]
    constructor
    · rintro ⟨_, _, hpal⟩
      have hdrop : (rev_rest.reverse ++ [b] ++ [a]).drop
          (rev_rest.reverse.length + 1 + 1 - 2) = [b, a] := by
        rw [List.append_assoc,
          show rev_rest.reverse.length + 1 + 1 - 2 = rev_rest.reverse.length by omega,
          List.drop_left]
        rfl
      rw [hdrop] at hpal
      have hr := hpal.reverse_eq
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append] at hr
      exact (List.cons.inj hr).1.symm
    · rintro rfl
      refine ⟨by omega, by omega, ?_⟩
      have hdrop : (rev_rest.reverse ++ [b] ++ [b]).drop
          (rev_rest.reverse.length + 1 + 1 - 2) = [b, b] := by
        rw [List.append_assoc,
          show rev_rest.reverse.length + 1 + 1 - 2 = rev_rest.reverse.length by omega,
          List.drop_left]
        rfl
      rw [hdrop]
      exact List.Palindrome.cons_concat b List.Palindrome.nil

/-- Exact decomposition of `maxPalEndLengths (u ++ [a])` from `T.maxPalEndsAt u` whenever
`u ++ [a] ∉ T.nodes`: all palindromic suffixes of `u` preceded by `a` are still present in
`T.maxPalEndsAt u`. -/
theorem mem_maxPalEndLengths_append_iff [DecidableEq α] {T : Trie α} {u : List α} {a : α}
    (hfresh : u ++ [a] ∉ T.nodes) {m : ℕ} :
    m ∈ maxPalEndLengths (u ++ [a]) (u ++ [a]).length ↔
      m = 1 ∨ (m = 2 ∧ u.getLast? = some a) ∨
      (3 ≤ m ∧ (m - 2) ∈ T.maxPalEndsAt u ∧ precChar u u.length (m - 2) = some a) := by
  rw [mem_maxPalEndLengths_iff]
  by_cases hm0 : m = 0
  · subst hm0; simp
  by_cases hm1 : m = 1
  · subst hm1
    simp only [true_or, iff_true]
    exact isMaxPalEnd_append_one u a
  by_cases hm2 : m = 2
  · subst hm2
    simp only [show ¬(2 = 1) by omega, true_and, false_or, show ¬(3 ≤ 2) by omega, false_and,
      or_false]
    exact isMaxPalEnd_append_two_iff u a
  have hm3 : 3 ≤ m := by omega
  rw [isMaxPalEnd_append_ge_three_iff hm3, Trie.mem_maxPalEndsAt_iff]
  constructor
  · rintro ⟨hmp, hpc⟩
    right; right
    refine ⟨hm3, ⟨hmp, fun c hc ↦ ?_⟩, hpc⟩
    rw [hpc] at hc
    cases Option.some.inj hc
    exact hfresh
  · rintro (rfl | ⟨rfl, _⟩ | ⟨_, ⟨hmp, _⟩, hpc⟩)
    · omega
    · omega
    · exact ⟨hmp, hpc⟩

end FineWilfAndNodeEnds

section GroupOperations

variable {α : Type*}

/-- Push a single `(start, diff, count)` AP run onto the front of an already-normalized list of
consecutive-difference AP groups, merging in `O(1)` time if differences and endpoints match. -/
@[expose] def consGroup (s d t : ℕ) (acc : List APGroup) : List APGroup :=
  match acc with
  | g :: gs =>
    if g.diff = d ∧ s + t * d = g.start then
      ⟨s, d, t + g.count⟩ :: gs
    else
      ⟨s, d, t⟩ :: g :: gs
  | [] => [⟨s, d, t⟩]

/-- Exact `O(1)`-per-group normalization of a strictly-increasing list of AP groups. -/
@[expose] def normalizeGroupsAux (prev : ℕ) : List APGroup → List APGroup
  | [] => []
  | g :: rest =>
    let tail := normalizeGroupsAux g.last rest
    let tail' :=
      if g.count ≥ 2 then consGroup (g.start + g.diff) g.diff (g.count - 1) tail else tail
    consGroup g.start (g.start - prev) 1 tail'

/-- Normalize a list of non-overlapping strictly-increasing AP groups in `O(gs.length)` time. -/
@[expose] def normalizeGroups (gs : List APGroup) : List APGroup :=
  normalizeGroupsAux 0 gs

private theorem consGroup_flatten (s d t : ℕ) (acc : List APGroup) :
    ((consGroup s d t acc).map APGroup.toList).flatten =
      (⟨s, d, t⟩ : APGroup).toList ++ (acc.map APGroup.toList).flatten := by
  cases acc with
  | nil => simp [consGroup]
  | cons g gs =>
    simp only [consGroup]
    split_ifs with hcond
    · rcases hcond with ⟨hd, hst⟩
      simp only [List.map_cons, List.flatten_cons, ← List.append_assoc]
      congr 1
      simp only [APGroup.toList_eq_map, List.range_add, List.map_append, List.map_map,
        Function.comp_def]
      congr 1
      apply List.map_congr_left
      intro k _; rw [← hst, Nat.add_mul, hd]; omega
    · simp

private theorem length_consGroup_le (s d t : ℕ) (acc : List APGroup) :
    (consGroup s d t acc).length ≤ acc.length + 1 := by
  cases acc with
  | nil => simp [consGroup]
  | cons g gs => simp only [consGroup]; split_ifs <;> simp

/-- `normalizeGroupsAux` produces at most `2 * gs.length` groups. -/
theorem length_normalizeGroupsAux_le (prev : ℕ) (gs : List APGroup) :
    (normalizeGroupsAux prev gs).length ≤ 2 * gs.length := by
  induction gs generalizing prev with
  | nil => simp [normalizeGroupsAux]
  | cons g rest ih =>
    simp only [normalizeGroupsAux, List.length_cons]
    have h1 := length_consGroup_le g.start (g.start - prev) 1
      (if g.count ≥ 2 then consGroup (g.start + g.diff) g.diff (g.count - 1)
        (normalizeGroupsAux g.last rest) else normalizeGroupsAux g.last rest)
    have h2 : (if g.count ≥ 2 then consGroup (g.start + g.diff) g.diff (g.count - 1)
        (normalizeGroupsAux g.last rest) else normalizeGroupsAux g.last rest).length ≤
        (normalizeGroupsAux g.last rest).length + 1 := by
      split_ifs
      · exact length_consGroup_le _ _ _ _
      · omega
    have h3 := ih g.last; omega

/-- Helper: relation between `consGroup` and `groupRunsAux` on a repeated-diff block. -/
private theorem consGroup_eq_groupRunsAux (s d t : ℕ) (ht : 1 ≤ t) (rest : List (ℕ × ℕ)) :
    consGroup s d t (groupRunsAux rest) =
      groupRunsAux (((List.range t).map (fun k ↦ (s + k * d, d))) ++ rest) := by
  induction t generalizing s with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero =>
      rw [show (0 + 1 : ℕ) = 1 by rfl, List.range_one, List.map_singleton, Nat.zero_mul,
        Nat.add_zero, List.singleton_append, groupRunsAux_cons]
      cases hr : groupRunsAux rest with
      | nil => rfl
      | cons g gs =>
        simp only [consGroup, Nat.one_mul]
        split_ifs
        · congr 1; simp [Nat.add_comm]
        · rfl
    | succ t' =>
      have hrec := ih (s + d) (by omega)
      have hrange : (List.range (t' + 2)).map (fun k ↦ (s + k * d, d)) =
          (s, d) :: (List.range (t' + 1)).map (fun k ↦ (s + d + k * d, d)) := by
        rw [List.range_succ_eq_map, List.map_cons, Nat.zero_mul, Nat.add_zero, List.map_map]
        congr 1
        apply List.map_congr_left
        intro k _
        simp only [Function.comp_def, Prod.mk.injEq, and_true]
        rw [Nat.succ_mul]
        omega
      rw [hrange, List.cons_append, groupRunsAux_cons, ← hrec]
      cases hacc : groupRunsAux rest with
      | nil =>
        simp [consGroup, Nat.add_assoc]
      | cons g gs =>
        simp only [consGroup]
        by_cases hcond : g.diff = d ∧ s + d + (t' + 1) * d = g.start
        · have hcond' : g.diff = d ∧ s + (t' + 2) * d = g.start := by
            refine ⟨hcond.1, ?_⟩
            rw [← hcond.2, show (t' + 2) * d = d + (t' + 1) * d by
              rw [show t' + 2 = 1 + (t' + 1) by omega, Nat.add_mul, Nat.one_mul]]
            omega
          rw [ite_eq_left hcond, ite_eq_left hcond']
          dsimp only
          have hm : d = d ∧ s + d = s + d := ⟨rfl, rfl⟩
          rw [ite_eq_left hm]
          congr 1; congr 1; omega
        · have hcond' : ¬ (g.diff = d ∧ s + (t' + 2) * d = g.start) := by
            intro ⟨h1, h2⟩
            apply hcond
            refine ⟨h1, ?_⟩
            rw [← h2, show (t' + 2) * d = d + (t' + 1) * d by
              rw [show t' + 2 = 1 + (t' + 1) by omega, Nat.add_mul, Nat.one_mul]]
            omega
          rw [ite_eq_right hcond, ite_eq_right hcond']
          dsimp only
          have hm : d = d ∧ s + d = s + d := ⟨rfl, rfl⟩
          rw [ite_eq_left hm]

/-- Helper: `progDiffsAux` distributes over appending a non-empty `APGroup.toList`. -/
private theorem zip_progDiffsAux_apGroup_append (prev : ℕ) (g : APGroup) (hg : 1 ≤ g.count)
    (rest : List ℕ) :
    (g.toList ++ rest).zip (progDiffsAux prev (g.toList ++ rest)) =
      (g.start, g.start - prev) ::
        (((List.range (g.count - 1)).map (fun k ↦ (g.start + g.diff + k * g.diff, g.diff))) ++
          rest.zip (progDiffsAux g.last rest)) := by
  have haux : ∀ (p s d m : ℕ) (r : List ℕ),
      ((List.range (m + 1)).map (fun k ↦ s + k * d) ++ r).zip
        (progDiffsAux p ((List.range (m + 1)).map (fun k ↦ s + k * d) ++ r)) =
      (s, s - p) ::
        (((List.range m).map (fun k ↦ (s + d + k * d, d))) ++
          r.zip (progDiffsAux (s + m * d) r)) := by
    intro p s d m r
    induction m generalizing p s with
    | zero => simp
    | succ m ih =>
      have h1 : (List.range (m + 2)).map (fun k ↦ s + k * d) =
          s :: (List.range (m + 1)).map (fun k ↦ s + d + k * d) := by
        rw [List.range_succ_eq_map, List.map_cons, Nat.zero_mul, Nat.add_zero, List.map_map]
        congr 1; apply List.map_congr_left; intro k _
        simp only [Function.comp_def]; rw [Nat.succ_mul]; omega
      rw [h1, List.cons_append, progDiffsAux_cons, List.zip_cons_cons, ih s (s + d)]
      congr 1
      have h2 : (List.range (m + 1)).map (fun k ↦ (s + d + k * d, d)) =
          (s + d, d) :: (List.range m).map (fun k ↦ (s + d + d + k * d, d)) := by
        rw [List.range_succ_eq_map, List.map_cons, Nat.zero_mul, Nat.add_zero, List.map_map]
        congr 1; apply List.map_congr_left; intro k _
        simp only [Function.comp_def, Prod.mk.injEq, and_true]; rw [Nat.succ_mul]; omega
      rw [h2, List.cons_append]
      congr 1
      · simp
      · congr 1; congr 2; rw [Nat.succ_mul]; omega
  rcases g with ⟨s, d, c⟩
  dsimp only at hg
  obtain ⟨m, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
  simpa [APGroup.toList_eq_map, APGroup.last_eq_add] using haux prev s d m rest

/-- **Exact Equivalence Theorem**: `normalizeGroupsAux prev gs` produces the exact same output as
`groupRunsAux (S.zip (progDiffsAux prev S))` where `S = (gs.map APGroup.toList).flatten`, in
`O(gs.length)` time rather than `O(S.length)` time! -/
theorem normalizeGroupsAux_eq_groupRunsAux (prev : ℕ) (gs : List APGroup)
    (hpos : ∀ g ∈ gs, 1 ≤ g.count) :
    normalizeGroupsAux prev gs =
      groupRunsAux (((gs.map APGroup.toList).flatten).zip
        (progDiffsAux prev ((gs.map APGroup.toList).flatten))) := by
  induction gs generalizing prev with
  | nil => simp [normalizeGroupsAux]
  | cons g rest ih =>
    have hg : 1 ≤ g.count := hpos g List.mem_cons_self
    have hrest : ∀ g' ∈ rest, 1 ≤ g'.count := fun g' hg' ↦ hpos g' (List.mem_cons_of_mem _ hg')
    simp only [normalizeGroupsAux, List.map_cons, List.flatten_cons]
    rw [ih g.last hrest, zip_progDiffsAux_apGroup_append prev g hg]
    by_cases h2 : g.count ≥ 2
    · rw [ite_eq_left h2]
      rw [consGroup_eq_groupRunsAux (g.start + g.diff) g.diff (g.count - 1) (by omega)]
      have h1 := consGroup_eq_groupRunsAux g.start (g.start - prev) 1 (le_refl 1)
        (((List.range (g.count - 1)).map (fun k ↦ (g.start + g.diff + k * g.diff, g.diff))) ++
          ((rest.map APGroup.toList).flatten).zip
            (progDiffsAux g.last ((rest.map APGroup.toList).flatten)))
      simpa using h1
    · rw [ite_eq_right h2]
      have hc1 : g.count - 1 = 0 := by omega
      rw [hc1, List.range_zero, List.map_nil, List.nil_append]
      have h1 := consGroup_eq_groupRunsAux g.start (g.start - prev) 1 (le_refl 1)
        (((rest.map APGroup.toList).flatten).zip
          (progDiffsAux g.last ((rest.map APGroup.toList).flatten)))
      simpa using h1

/-- **Corollary**: `normalizeGroups gs = groupByDiff ((gs.map APGroup.toList).flatten)` whenever
every group in `gs` is non-empty! -/
theorem normalizeGroups_eq_groupByDiff (gs : List APGroup) (hpos : ∀ g ∈ gs, 1 ≤ g.count) :
    normalizeGroups gs = groupByDiff ((gs.map APGroup.toList).flatten) :=
  normalizeGroupsAux_eq_groupRunsAux 0 gs hpos

/-- Cases 1–4 of Section 3 (`main.tex:671-693`): given a group `g = ⟨s, d, t⟩` ending at `u` and
character `a`, perform at most 2 character comparisons (`precChar u u.length g.start` and
`precChar u u.length g.last`) and return `(extendedOpt, remainingOpt)` where `extendedOpt` has
its start shifted by `+ 2`. -/
@[expose] def splitGroup [DecidableEq α] (u : List α) (a : α) (g : APGroup) :
    Option APGroup × Option APGroup :=
  if g.count ≤ 1 then
    if precChar u u.length g.start = some a then
      (some ⟨g.start + 2, g.diff, g.count⟩, none)
    else
      (none, some g)
  else
    let bMatch := decide (precChar u u.length g.start = some a)
    let cMatch := decide (precChar u u.length g.last = some a)
    match bMatch, cMatch with
    | true, true =>
      (some ⟨g.start + 2, g.diff, g.count⟩, none)
    | true, false =>
      (some ⟨g.start + 2, g.diff, g.count - 1⟩, some ⟨g.last, g.diff, 1⟩)
    | false, true =>
      (some ⟨g.last + 2, g.diff, 1⟩, some ⟨g.start, g.diff, g.count - 1⟩)
    | false, false =>
      (none, some g)

/-- Apply Cases 1–4 across a list of AP groups in one linear pass, returning
`(extendedGroups, remainingGroups)`. -/
@[expose] def splitGroups [DecidableEq α] (u : List α) (a : α) :
    List APGroup → List APGroup × List APGroup
  | [] => ([], [])
  | g :: rest =>
    let (eOpt, rOpt) := splitGroup u a g
    let (es, rs) := splitGroups u a rest
    (eOpt.toList ++ es, rOpt.toList ++ rs)

/-- Length bounds for `splitGroups`: each input group contributes at most 1 extended group and
at most 1 remaining group. -/
theorem length_splitGroups_le [DecidableEq α] (u : List α) (a : α) (gs : List APGroup) :
    (splitGroups u a gs).1.length ≤ gs.length ∧ (splitGroups u a gs).2.length ≤ gs.length := by
  induction gs with
  | nil => simp [splitGroups]
  | cons g rest ih =>
    simp only [splitGroups, List.length_append, List.length_cons]
    have h1 : (splitGroup u a g).1.toList.length ≤ 1 := by
      cases (splitGroup u a g).1 <;> simp
    have h2 : (splitGroup u a g).2.toList.length ≤ 1 := by
      cases (splitGroup u a g).2 <;> simp
    omega

/-- Non-emptiness preservation of `splitGroups`. -/
theorem splitGroups_count_pos [DecidableEq α] (u : List α) (a : α) (gs : List APGroup)
    (hpos : ∀ g ∈ gs, 1 ≤ g.count) :
    (∀ g ∈ (splitGroups u a gs).1, 1 ≤ g.count) ∧
    (∀ g ∈ (splitGroups u a gs).2, 1 ≤ g.count) := by
  induction gs with
  | nil => simp [splitGroups]
  | cons g rest ih =>
    have hg : 1 ≤ g.count := hpos g List.mem_cons_self
    have hih := ih (fun g' hg' ↦ hpos g' (List.mem_cons_of_mem _ hg'))
    have hsingle : (∀ g' ∈ (splitGroup u a g).1.toList, 1 ≤ g'.count) ∧
        (∀ g' ∈ (splitGroup u a g).2.toList, 1 ≤ g'.count) := by
      unfold splitGroup
      by_cases hle1 : g.count ≤ 1
      · simp only [hle1, ↓reduceIte]
        split_ifs <;> simp [hg]
      · simp only [hle1, ↓reduceIte]
        cases decide (precChar u u.length g.start = some a) <;>
          cases decide (precChar u u.length g.last = some a) <;>
          simp <;> omega
    simp only [splitGroups, List.mem_append]
    exact ⟨fun g' h ↦ h.elim (hsingle.1 g') (hih.1 g'),
      fun g' h ↦ h.elim (hsingle.2 g') (hih.2 g')⟩

/-- Any AP group of palindromic suffixes of `u` (with `2 ≤ g.count` and `0 < g.diff`) has
constant preceding character on all non-longest members. -/
theorem precChar_const_of_ap_pal_suffixes {u : List α} {g : APGroup}
    (hd : 0 < g.diff) (hsub : ∀ l ∈ g.toList, IsMaxPalEnd u u.length l)
    {k : ℕ} (hk : k + 1 < g.count) :
    precChar u u.length (g.start + k * g.diff) = precChar u u.length g.start := by
  have ht2 : 2 ≤ g.count := by omega
  have hlast_mem : g.last ∈ g.toList :=
    APGroup.mem_toList_iff.mpr ⟨g.count - 1, by omega, rfl⟩
  have hprev_mem : g.start + (g.count - 2) * g.diff ∈ g.toList :=
    APGroup.mem_toList_iff.mpr ⟨g.count - 2, by omega, rfl⟩
  have hmp_last := hsub g.last hlast_mem
  have hmp_prev := hsub _ hprev_mem
  have hstep_eq : g.last - (g.start + (g.count - 2) * g.diff) = g.diff := by
    rw [APGroup.last_eq_add]
    have hc : g.count - 1 = (g.count - 2) + 1 := by omega
    rw [hc, Nat.add_mul, Nat.one_mul]; omega
  have hper : IsPeriod (u.extract (u.length - g.last) u.length) g.diff := by
    rw [← hstep_eq]
    exact palindrome_suffix_isPeriod (by omega) hmp_last.2.1 (le_refl _)
      hmp_prev.2.2.2.1 hmp_last.2.2.2.1
  have hlen_last : (u.extract (u.length - g.last) u.length).length = g.last := by
    simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]
    have := hmp_last.2.1; omega
  have hper_step : ∀ m : ℕ, m + 2 < g.count →
      precChar u u.length (g.start + (m + 1) * g.diff) =
        precChar u u.length (g.start + m * g.diff) := by
    intro m hm
    have hlt1 : g.start + (m + 1) * g.diff < g.last := by
      rw [APGroup.last_eq_add]
      have hmul := Nat.mul_lt_mul_of_pos_right (show m + 1 < g.count - 1 by omega) hd
      omega
    have hlt2 : g.start + m * g.diff < g.last := by
      rw [Nat.add_mul, Nat.one_mul] at hlt1; omega
    have hlast_le : g.last ≤ u.length := hmp_last.2.1
    have hst_pos : 1 ≤ g.start :=
      (hsub g.start (APGroup.mem_toList_iff.mpr ⟨0, by omega, by simp⟩)).1
    rw [precChar_of_lt (by omega), precChar_of_lt (by omega)]
    have hpos_idx : g.last - (g.start + (m + 1) * g.diff) - 1 + g.diff < g.last := by
      rw [Nat.add_mul, Nat.one_mul] at hlt1 ⊢; omega
    have hp := hper (g.last - (g.start + (m + 1) * g.diff) - 1) (by rw [hlen_last]; exact hpos_idx)
    have hget : ∀ idx (hidx : idx < g.last),
        (u.extract (u.length - g.last) u.length)[idx]'(by rw [hlen_last]; exact hidx) =
          u[u.length - g.last + idx]'(by omega) := by
      intro idx hidx
      have hq : (u.extract (u.length - g.last) u.length)[idx]? = u[u.length - g.last + idx]? := by
        rw [List.extract_eq_take_drop, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
      rw [List.getElem?_eq_getElem (by rw [hlen_last]; exact hidx),
        List.getElem?_eq_getElem (by omega)] at hq
      exact Option.some.inj hq
    rw [hget _ (by omega), hget _ hpos_idx] at hp
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
    congr 1
    have hidx1 : u.length - (g.start + (m + 1) * g.diff) - 1 =
        u.length - g.last + (g.last - (g.start + (m + 1) * g.diff) - 1) := by omega
    have hidx2 : u.length - (g.start + m * g.diff) - 1 =
        u.length - g.last + (g.last - (g.start + (m + 1) * g.diff) - 1 + g.diff) := by
      rw [Nat.add_mul, Nat.one_mul] at hlt1 ⊢; omega
    simp only [hidx1, hidx2]
    exact hp
  induction k with
  | zero => simp
  | succ k ih => rw [hper_step k (by omega), ih (by omega)]

/-- Exactness of `splitGroup` (Cases 1–4): the flattened elements of `extendedOpt` are precisely
`(g.toList.filter (prec = a)).map (· + 2)`, and the flattened elements of `remainingOpt` are
precisely `g.toList.filter (prec ≠ a)`. -/
theorem splitGroup_exact [DecidableEq α] {u : List α} {a : α} {g : APGroup}
    (hc : 1 ≤ g.count) (hd : 0 < g.diff)
    (hsub : ∀ l ∈ g.toList, IsMaxPalEnd u u.length l) :
    ((splitGroup u a g).1.toList.map APGroup.toList).flatten =
      (g.toList.filter (fun l ↦ decide (precChar u u.length l = some a))).map (· + 2) ∧
    ((splitGroup u a g).2.toList.map APGroup.toList).flatten =
      g.toList.filter (fun l ↦ decide (precChar u u.length l ≠ some a)) := by
  have hconst : ∀ k (hk : k + 1 < g.count),
      precChar u u.length (g.start + k * g.diff) = precChar u u.length g.start :=
    fun k hk ↦ precChar_const_of_ap_pal_suffixes hd hsub hk
  unfold splitGroup
  by_cases hle1 : g.count ≤ 1
  · have hc1 : g.count = 1 := by omega
    simp only [hle1, ↓reduceIte]
    split_ifs with hm <;> simp [APGroup.toList_eq_map, hc1, hm]
  · simp only [hle1, ↓reduceIte]
    have hge2 : 2 ≤ g.count := by omega
    have hsplit_toList : g.toList =
        (⟨g.start, g.diff, g.count - 1⟩ : APGroup).toList ++ [g.last] := by
      simp only [APGroup.toList_eq_map, APGroup.last_eq_add]
      conv_lhs => rw [show g.count = (g.count - 1) + 1 by omega]
      rw [List.range_succ, List.map_append, List.map_singleton]
    have hfilt_pre : ∀ (P : Option α → Bool),
        ((⟨g.start, g.diff, g.count - 1⟩ : APGroup).toList).filter
          (fun l ↦ P (precChar u u.length l)) =
        if P (precChar u u.length g.start) then
          (⟨g.start, g.diff, g.count - 1⟩ : APGroup).toList
        else [] := by
      intro P; split_ifs with hP
      · refine List.filter_eq_self.mpr fun l hl ↦ ?_
        obtain ⟨k, hk, rfl⟩ := APGroup.mem_toList_iff.mp hl
        rw [hconst k (by dsimp only at hk; omega)]; exact hP
      · refine List.filter_eq_nil_iff.mpr fun l hl ↦ ?_
        obtain ⟨k, hk, rfl⟩ := APGroup.mem_toList_iff.mp hl
        rw [hconst k (by dsimp only at hk; omega)]; exact hP
    have hmap2 : ∀ s d t, (⟨s + 2, d, t⟩ : APGroup).toList =
        (⟨s, d, t⟩ : APGroup).toList.map (· + 2) := by
      intro s d t; simp only [APGroup.toList_eq_map, List.map_map, Function.comp_def]
      exact List.map_congr_left fun k _ ↦ by omega
    by_cases hb : precChar u u.length g.start = some a <;>
      by_cases hc' : precChar u u.length g.last = some a
    · simp only [hb, hc', decide_true]
      rw [hsplit_toList, List.filter_append, List.filter_append,
        hfilt_pre (fun o ↦ decide (o = some a)), hfilt_pre (fun o ↦ decide (o ≠ some a))]
      simp only [hb, hc', ne_eq, not_true_eq_false, decide_true, decide_false, Bool.false_eq_true,
        ↓reduceIte, Option.toList_some, Option.toList_none, List.map_singleton,
        List.flatten_singleton, List.map_nil, List.flatten_nil, List.filter_cons, List.filter_nil,
        List.append_nil, List.map_append]
      rw [hmap2, hsplit_toList, List.map_append, List.map_singleton]; exact ⟨rfl, trivial⟩
    · simp only [hb, hc', decide_true, decide_false]
      rw [hsplit_toList, List.filter_append, List.filter_append,
        hfilt_pre (fun o ↦ decide (o = some a)), hfilt_pre (fun o ↦ decide (o ≠ some a))]
      simp only [hb, hc', ne_eq, not_true_eq_false, not_false_eq_true, decide_true, decide_false,
        Bool.false_eq_true, ↓reduceIte, Option.toList_some, List.map_singleton,
        List.flatten_singleton, List.filter_cons, List.filter_nil, List.append_nil, List.nil_append]
      exact ⟨hmap2 g.start g.diff (g.count - 1), by simp⟩
    · simp only [hb, hc', decide_true, decide_false]
      rw [hsplit_toList, List.filter_append, List.filter_append,
        hfilt_pre (fun o ↦ decide (o = some a)), hfilt_pre (fun o ↦ decide (o ≠ some a))]
      simp only [hb, hc', ne_eq, not_true_eq_false, not_false_eq_true, decide_true, decide_false,
        Bool.false_eq_true, ↓reduceIte, Option.toList_some, List.map_singleton,
        List.flatten_singleton, List.filter_cons, List.filter_nil, List.append_nil, List.nil_append]
      exact ⟨by simp, trivial⟩
    · simp only [hb, hc', decide_false]
      rw [hsplit_toList, List.filter_append, List.filter_append,
        hfilt_pre (fun o ↦ decide (o = some a)), hfilt_pre (fun o ↦ decide (o ≠ some a))]
      simp only [hb, hc', ne_eq, not_false_eq_true, decide_true, decide_false, Bool.false_eq_true,
        ↓reduceIte, Option.toList_some, Option.toList_none, List.map_singleton,
        List.flatten_singleton, List.map_nil, List.flatten_nil, List.filter_cons, List.filter_nil,
        List.append_nil]
      exact ⟨trivial, hsplit_toList⟩

/-- Exactness of `splitGroups` across a list of valid AP groups. -/
theorem splitGroups_exact [DecidableEq α] {u : List α} {a : α} {gs : List APGroup}
    (hvalid : ∀ g ∈ gs, 1 ≤ g.count ∧ 0 < g.diff ∧ ∀ l ∈ g.toList, IsMaxPalEnd u u.length l) :
    (((splitGroups u a gs).1).map APGroup.toList).flatten =
      (((gs.map APGroup.toList).flatten).filter
        (fun l ↦ decide (precChar u u.length l = some a))).map (· + 2) ∧
    (((splitGroups u a gs).2).map APGroup.toList).flatten =
      ((gs.map APGroup.toList).flatten).filter
        (fun l ↦ decide (precChar u u.length l ≠ some a)) := by
  induction gs with
  | nil => simp [splitGroups]
  | cons g rest ih =>
    have hg := hvalid g List.mem_cons_self
    have hih := ih (fun g' hg' ↦ hvalid g' (List.mem_cons_of_mem _ hg'))
    have hsp := splitGroup_exact (a := a) hg.1 hg.2.1 hg.2.2
    simp only [splitGroups, List.map_append, List.flatten_append, List.map_cons, List.flatten_cons,
      List.filter_append, List.map_append]
    rw [hsp.1, hsp.2, hih.1, hih.2]
    exact ⟨rfl, rfl⟩

/-- **Online insertion step for AP groups** (`main.tex:655-740`):
given parent `u`, edge label `a`, and canonical AP groups `gs_u = groupByDiff (T.maxPalEndsAt u)`,
computes `(newGroupsAtParent, newGroupsAtLeaf, cost)` in `O(gs_u.length)` group operations! -/
@[expose] def insertGroupsStep [DecidableEq α] (u : List α) (a : α) (gs_u : List APGroup) :
    List APGroup × List APGroup × ℕ :=
  let (extRaw, remRaw) := splitGroups u a gs_u
  let prefixGroups : List APGroup :=
    if u.getLast? = some a then [⟨1, 1, 2⟩] else [⟨1, 1, 1⟩]
  let newLeaf := normalizeGroups (prefixGroups ++ extRaw)
  let newParent := normalizeGroups remRaw
  (newParent, newLeaf, gs_u.length + extRaw.length + remRaw.length + 2)

/-- Updated parent groups returned by `insertGroupsStep`. -/
@[simp] theorem insertGroupsStep_fst [DecidableEq α] (u : List α) (a : α) (gs_u : List APGroup) :
    (insertGroupsStep u a gs_u).1 = normalizeGroups (splitGroups u a gs_u).2 := rfl

/-- Updated leaf groups returned by `insertGroupsStep`. -/
@[simp] theorem insertGroupsStep_snd_fst [DecidableEq α] (u : List α) (a : α)
    (gs_u : List APGroup) :
    (insertGroupsStep u a gs_u).2.1 =
      normalizeGroups ((if u.getLast? = some a then [⟨1, 1, 2⟩] else [⟨1, 1, 1⟩]) ++
        (splitGroups u a gs_u).1) := rfl

/-- Operation cost returned by `insertGroupsStep`. -/
@[simp] theorem insertGroupsStep_snd_snd [DecidableEq α] (u : List α) (a : α)
    (gs_u : List APGroup) :
    (insertGroupsStep u a gs_u).2.2 =
      gs_u.length + (splitGroups u a gs_u).1.length + (splitGroups u a gs_u).2.length + 2 := rfl

/-- Shift an AP group of `u ++ [a]` backward by `- 2`, dropping lengths `≤ 2` in `O(1)` time. -/
@[expose] def unshiftGroup (g : APGroup) : Option APGroup :=
  if g.count = 0 then none
  else if g.start ≥ 3 then some ⟨g.start - 2, g.diff, g.count⟩
  else if g.count ≥ 2 ∧ g.start + g.diff ≥ 3 then
    some ⟨g.start + g.diff - 2, g.diff, g.count - 1⟩
  else if g.count ≥ 3 ∧ g.start + 2 * g.diff ≥ 3 then
    some ⟨g.start + 2 * g.diff - 2, g.diff, g.count - 2⟩
  else none

/-- Every group produced by `unshiftGroup` has positive count and preserves `diff`. -/
theorem unshiftGroup_count_pos_and_diff {g0 g : APGroup} (h : unshiftGroup g0 = some g) :
    1 ≤ g.count ∧ g.diff = g0.diff := by
  unfold unshiftGroup at h; split_ifs at h <;> cases h <;> exact ⟨by dsimp only; omega, rfl⟩

/-- Exact flattening identity for `unshiftGroup` when `1 ≤ g.start` and `1 ≤ g.diff`. -/
theorem unshiftGroup_exact {g : APGroup} (hs : 1 ≤ g.start) (hd : 1 ≤ g.diff) :
    ((unshiftGroup g).toList.map APGroup.toList).flatten =
      (g.toList.filter (fun m ↦ decide (3 ≤ m))).map (· - 2) := by
  unfold unshiftGroup
  by_cases hc0 : g.count = 0
  · simp [hc0, APGroup.toList_eq_map]
  rw [ite_eq_right hc0]
  by_cases hs3 : g.start ≥ 3
  · rw [ite_eq_left hs3]
    have hfilt : g.toList.filter (fun m ↦ decide (3 ≤ m)) = g.toList :=
      List.filter_eq_self.mpr fun m hm ↦ by
        obtain ⟨k, _, rfl⟩ := APGroup.mem_toList_iff.mp hm; simp; omega
    rw [hfilt]
    simp only [Option.toList_some, List.map_singleton, List.flatten_singleton,
      APGroup.toList_eq_map, List.map_map, Function.comp_def]
    exact List.map_congr_left fun k _ ↦ by omega
  rw [ite_eq_right hs3]
  by_cases hc2 : g.count ≥ 2 ∧ g.start + g.diff ≥ 3
  · rw [ite_eq_left hc2]
    have hdecomp : g.toList = g.start ::
        (⟨g.start + g.diff, g.diff, g.count - 1⟩ : APGroup).toList := by
      simp only [APGroup.toList_eq_map]
      rw [show g.count = (g.count - 1) + 1 by omega, List.range_succ_eq_map, List.map_cons,
        Nat.zero_mul, Nat.add_zero, List.map_map]
      congr 1; refine List.map_congr_left fun k _ ↦ ?_
      simp only [Function.comp_def]; rw [Nat.succ_mul]; omega
    rw [hdecomp, List.filter_cons]
    have hf0 : decide (3 ≤ g.start) = false := by simp; omega
    have hfilt : (⟨g.start + g.diff, g.diff, g.count - 1⟩ : APGroup).toList.filter
        (fun m ↦ decide (3 ≤ m)) = (⟨g.start + g.diff, g.diff, g.count - 1⟩ : APGroup).toList :=
      List.filter_eq_self.mpr fun m hm ↦ by
        obtain ⟨k, _, rfl⟩ := APGroup.mem_toList_iff.mp hm; simp; omega
    rw [hf0, hfilt]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.toList_some, List.map_singleton,
      List.flatten_singleton, APGroup.toList_eq_map, List.map_map, Function.comp_def]
    exact List.map_congr_left fun k _ ↦ by omega
  rw [ite_eq_right hc2]
  by_cases hc3 : g.count ≥ 3 ∧ g.start + 2 * g.diff ≥ 3
  · rw [ite_eq_left hc3]
    have h1 : g.start = 1 ∧ g.diff = 1 := by omega
    have hdecomp : g.toList = 1 :: 2 ::
        (⟨3, 1, g.count - 2⟩ : APGroup).toList := by
      simp only [APGroup.toList_eq_map, h1.1, h1.2]
      rw [show g.count = (g.count - 2) + 2 by omega, List.range_succ_eq_map, List.map_cons,
        List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, List.map_map]
      simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul, Nat.reduceAdd, List.cons.injEq, true_and]
      exact List.map_congr_left fun k _ ↦ by simp only [Function.comp_def]; omega
    rw [hdecomp, List.filter_cons, List.filter_cons]
    have hfilt : (⟨3, 1, g.count - 2⟩ : APGroup).toList.filter (fun m ↦ decide (3 ≤ m)) =
        (⟨3, 1, g.count - 2⟩ : APGroup).toList :=
      List.filter_eq_self.mpr fun m hm ↦ by
        obtain ⟨k, _, rfl⟩ := APGroup.mem_toList_iff.mp hm; simp
    rw [hfilt, show decide (3 ≤ 1) = false by decide, show decide (3 ≤ 2) = false by decide]
    simp only [h1.1, h1.2, Nat.mul_one, Nat.reduceAdd, Nat.reduceSub, Bool.false_eq_true,
      ↓reduceIte, Option.toList_some, List.map_singleton, List.flatten_singleton,
      APGroup.toList_eq_map, List.map_map, Function.comp_def]
    exact List.map_congr_left fun k _ ↦ by omega
  rw [ite_eq_right hc3]
  have hall_lt : g.toList.filter (fun m ↦ decide (3 ≤ m)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro m hm
    obtain ⟨k, hk, rfl⟩ := APGroup.mem_toList_iff.mp hm
    simp only [decide_eq_true_eq, not_le]
    by_cases hk0 : k = 0
    · subst hk0; omega
    · by_cases hk1 : k = 1
      · subst hk1; omega
      · have : 2 ≤ k := by omega
        have : 3 ≤ g.count := by omega
        have : g.start + 2 * g.diff ≥ 3 := by omega
        omega
  simp [hall_lt]

/-- Shift all AP groups of a leaf back by `- 2`, dropping lengths `≤ 2`. -/
@[expose] def unshiftGroups (gs : List APGroup) : List APGroup :=
  gs.filterMap unshiftGroup

/-- Membership characterization for `unshiftGroups`. -/
theorem mem_unshiftGroups_iff {gs : List APGroup} {g : APGroup} :
    g ∈ unshiftGroups gs ↔ ∃ g0 ∈ gs, unshiftGroup g0 = some g := by
  rw [unshiftGroups, List.mem_filterMap]

/-- Length bound for `unshiftGroups`. -/
theorem length_unshiftGroups_le (gs : List APGroup) : (unshiftGroups gs).length ≤ gs.length :=
  List.length_filterMap_le unshiftGroup gs

/-- Exact flattening of `unshiftGroups`. -/
theorem unshiftGroups_exact {gs : List APGroup}
    (hvalid : ∀ g ∈ gs, 1 ≤ g.start ∧ 1 ≤ g.diff) :
    ((unshiftGroups gs).map APGroup.toList).flatten =
      (((gs.map APGroup.toList).flatten).filter (fun m ↦ decide (3 ≤ m))).map (· - 2) := by
  induction gs with
  | nil => simp [unshiftGroups]
  | cons g rest ih =>
    have hg := hvalid g List.mem_cons_self
    have hih := ih (fun g' hg' ↦ hvalid g' (List.mem_cons_of_mem _ hg'))
    simp only [unshiftGroups] at hih
    simp only [unshiftGroups, List.filterMap_cons, List.map_cons, List.flatten_cons,
      List.filter_append, List.map_append]
    have hu := unshiftGroup_exact hg.1 hg.2
    cases h : unshiftGroup g with
    | none =>
      rw [h] at hu
      simp only [Option.toList_none, List.map_nil, List.flatten_nil] at hu
      rw [← hu, List.nil_append]
      exact hih
    | some g' =>
      rw [h] at hu
      simp only [Option.toList_some, List.map_singleton, List.flatten_singleton] at hu
      rw [List.map_cons, List.flatten_cons, hu, hih]

/-- Two-pointer merge of two disjoint sorted AP-group lists ordered by `.start`. -/
@[expose] def mergeDisjointGroups : List APGroup → List APGroup → List APGroup
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x.start ≤ y.start then x :: mergeDisjointGroups xs (y :: ys)
    else y :: mergeDisjointGroups (x :: xs) ys
termination_by xs ys => xs.length + ys.length

/-- Length of `mergeDisjointGroups` is exact sum of lengths. -/
theorem length_mergeDisjointGroups (xs ys : List APGroup) :
    (mergeDisjointGroups xs ys).length = xs.length + ys.length := by
  induction xs, ys using mergeDisjointGroups.induct with
  | case1 ys => simp [mergeDisjointGroups]
  | case2 x xs => simp [mergeDisjointGroups]
  | case3 x xs y ys hle ih =>
    simp only [mergeDisjointGroups, hle, ↓reduceIte, List.length_cons, ih]; omega
  | case4 x xs y ys hgt ih =>
    simp only [mergeDisjointGroups, hgt, ↓reduceIte, List.length_cons, ih]; omega

/-- Membership in `mergeDisjointGroups`. -/
theorem mem_mergeDisjointGroups_iff {xs ys : List APGroup} {g : APGroup} :
    g ∈ mergeDisjointGroups xs ys ↔ g ∈ xs ∨ g ∈ ys := by
  induction xs, ys using mergeDisjointGroups.induct with
  | case1 ys => simp [mergeDisjointGroups]
  | case2 x xs => simp [mergeDisjointGroups]
  | case3 x xs y ys hle ih =>
    simp only [mergeDisjointGroups, hle, ↓reduceIte, List.mem_cons, ih]; tauto
  | case4 x xs y ys hgt ih =>
    simp only [mergeDisjointGroups, hgt, ↓reduceIte, List.mem_cons, ih]; tauto

/-- Helper: every element `v ∈ grp.toList` of a group `grp ∈ groupRunsAux xs` appears as
`(v, grp.diff)` in `xs`. -/
private theorem pair_mem_of_mem_groupRunsAux {xs : List (ℕ × ℕ)} {grp : APGroup}
    (hgrp : grp ∈ groupRunsAux xs) {v : ℕ} (hv : v ∈ grp.toList) : (v, grp.diff) ∈ xs := by
  induction xs generalizing grp with
  | nil => simp at hgrp
  | cons hd rest ih =>
    rcases hd with ⟨s0, d0⟩
    rw [groupRunsAux_cons] at hgrp
    cases hr : groupRunsAux rest with
    | nil =>
      rw [hr, List.mem_singleton] at hgrp; subst hgrp
      simp only [APGroup.toList_count_one, List.mem_singleton] at hv
      subst hv; exact List.mem_cons_self
    | cons g0 gs0 =>
      rw [hr] at hgrp; dsimp only at hgrp
      split_ifs at hgrp with hcond
      · rcases hcond with ⟨hd0, hst0⟩
        rcases List.mem_cons.mp hgrp with rfl | htail
        · obtain ⟨m, hm, rfl⟩ := APGroup.mem_toList_iff.mp hv
          dsimp only at hm
          cases m with
          | zero => simp
          | succ m' =>
            apply List.mem_cons_of_mem
            have hv0 : s0 + (m' + 1) * d0 ∈ g0.toList := by
              rw [APGroup.mem_toList_iff]
              exact ⟨m', by omega, by rw [← hst0, Nat.succ_mul, hd0]; omega⟩
            have hrec := ih (by rw [hr]; exact List.mem_cons_self) hv0
            rwa [hd0] at hrec
        · exact List.mem_cons_of_mem _ (ih (by rw [hr]; exact List.mem_cons_of_mem _ htail) hv)
      · rcases List.mem_cons.mp hgrp with rfl | htail
        · simp only [APGroup.toList_count_one, List.mem_singleton] at hv
          subst hv; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih (by rw [hr]; exact htail) hv)

/-- **No-Interleaving Theorem** (via Fine–Wilf):
if `g ∈ maxPalGroups (u ++ [a]) (u.length + 1)` unshifts to `g'` and `y` is a palindromic suffix
of `u` strictly inside `(g'.start, g'.last)`, then `precChar u u.length y = some a`. Thus no
remaining palindrome at `u` can lie strictly inside `[g'.start, g'.last]`. -/
theorem no_interleave_shifted_group [DecidableEq α] {u : List α} {a : α}
    {g : APGroup} (hg : g ∈ maxPalGroups (u ++ [a]) (u.length + 1))
    {g' : APGroup} (hun : unshiftGroup g = some g')
    {y : ℕ} (hy : IsMaxPalEnd u u.length y) (hlo : g'.start < y) (hhi : y < g'.last) :
    precChar u u.length y = some a := by
  have hdiff_pos : 0 < g.diff := diff_pos_of_mem_maxPalGroups hg
  have hg'_spec : 1 ≤ g'.start ∧ 2 ≤ g'.count ∧ g'.diff = g.diff ∧
      ∀ k < g'.count, (g'.start + k * g.diff + 2) ∈ g.toList := by
    unfold unshiftGroup at hun
    split_ifs at hun with hc0 hs3 hc2 hc3
    · cases hun; simp only [APGroup.last_mk] at hhi; dsimp only at hlo ⊢
      refine ⟨by omega, ?_, rfl, fun k hk ↦ APGroup.mem_toList_iff.mpr ⟨k, hk, by omega⟩⟩
      by_contra hle; have : g.count - 1 = 0 := by omega
      simp [this] at hhi; omega
    · cases hun; simp only [APGroup.last_mk] at hhi; dsimp only at hlo ⊢
      refine ⟨by omega, ?_, rfl, fun k hk ↦ APGroup.mem_toList_iff.mpr ⟨k + 1, by omega, ?_⟩⟩
      · by_contra hle; have : g.count - 1 - 1 = 0 := by omega
        simp [this] at hhi; omega
      · rw [Nat.add_mul, Nat.one_mul]; omega
    · cases hun; simp only [APGroup.last_mk] at hhi; dsimp only at hlo ⊢
      refine ⟨by omega, ?_, rfl, fun k hk ↦ APGroup.mem_toList_iff.mpr ⟨k + 2, by omega, ?_⟩⟩
      · by_contra hle; have : g.count - 2 - 1 = 0 := by omega
        simp [this] at hhi; omega
      · rw [Nat.add_mul]; omega
  obtain ⟨hst1, hc2, hdg, hshift_mem⟩ := hg'_spec
  set d := g.diff
  let k := (y - g'.start) / d
  have hk_lt : k + 1 < g'.count := by
    rw [APGroup.last_eq_add, hdg] at hhi
    have hdiv : k < g'.count - 1 := by
      change (y - g'.start) / d < g'.count - 1
      rw [Nat.div_lt_iff_lt_mul hdiff_pos]
      omega
    omega
  let x := g'.start + k * d
  let z := g'.start + (k + 1) * d
  have hx_le : x ≤ y := by
    change g'.start + ((y - g'.start) / d) * d ≤ y
    have := Nat.div_mul_le_self (y - g'.start) d
    omega
  have hy_lt_z : y < z := by
    change y < g'.start + ((y - g'.start) / d + 1) * d
    have hmod : (y - g'.start) % d < d := Nat.mod_lt _ hdiff_pos
    have hdiv := Nat.div_add_mod (y - g'.start) d
    rw [Nat.mul_comm] at hdiv
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hx1 : 1 ≤ x := by dsimp only [x]; omega
  have hx_mem : x + 2 ∈ maxPalEndLengths (u ++ [a]) (u ++ [a]).length := by
    simpa [List.length_append] using mem_maxPalEndLengths_of_mem_group hg (hshift_mem k (by omega))
  have hz_mem : z + 2 ∈ maxPalEndLengths (u ++ [a]) (u ++ [a]).length := by
    simpa [List.length_append] using mem_maxPalEndLengths_of_mem_group hg (hshift_mem (k + 1) hk_lt)
  have hx_spec := (isMaxPalEnd_append_ge_three_iff (u := u) (a := a) (by omega)).mp
    (mem_maxPalEndLengths_iff.mp hx_mem)
  have hz_spec := (isMaxPalEnd_append_ge_three_iff (u := u) (a := a) (by omega)).mp
    (mem_maxPalEndLengths_iff.mp hz_mem)
  have hx_sub : x + 2 - 2 = x := by omega
  have hz_sub : z + 2 - 2 = z := by omega
  rw [hx_sub] at hx_spec
  rw [hz_sub] at hz_spec
  by_cases hxy : x = y
  · rw [← hxy]; exact hx_spec.2
  have hx_lt_y : x < y := lt_of_le_of_ne hx_le hxy
  have h1_mem : 1 ∈ maxPalEndLengths (u ++ [a]) (u ++ [a]).length :=
    mem_maxPalEndLengths_iff.mpr (isMaxPalEnd_append_one u a)
  have hd_le_x_add_one : d ≤ x + 1 := by
    set S := maxPalEndLengths (u ++ [a]) (u ++ [a]).length
    obtain ⟨idx, hidx, hSidx⟩ := List.getElem_of_mem hx_mem
    have hpw : S.Pairwise (· < ·) := pairwise_lt_maxPalEndLengths (u ++ [a]) (u ++ [a]).length
    have hidx_pos : 0 < idx := by
      by_contra h0
      have h0' : idx = 0 := by omega
      subst h0'
      obtain ⟨j, hj, hj1⟩ := List.getElem_of_mem h1_mem
      cases j with
      | zero => omega
      | succ j' =>
        have := List.pairwise_iff_getElem.mp hpw 0 (j' + 1) hidx hj (by omega)
        omega
    have hprev_pos : 1 ≤ S[idx - 1]'(by omega) :=
      (mem_maxPalEndLengths_iff.mp (List.getElem_mem _)).1
    have hdiff_at_x : (progDiffs S)[idx]'(by rw [length_progDiffs]; exact hidx) = d := by
      have hg' : g ∈ groupRunsAux (S.zip (progDiffs S)) := by
        simpa [S, maxPalGroups_eq_groupByDiff, groupByDiff_eq_runs, List.length_append] using hg
      have hmem_zip : (x + 2, d) ∈ S.zip (progDiffs S) :=
        pair_mem_of_mem_groupRunsAux hg' (hshift_mem k (by omega))
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hmem_zip
      have hjS : j < S.length := by
        simp only [List.length_zip, length_progDiffs, min_self] at hj; exact hj
      rw [List.getElem_zip] at hj_eq
      have hfst : S[j]'hjS = x + 2 := congrArg Prod.fst hj_eq
      have hsnd : (progDiffs S)[j]'(by rw [length_progDiffs]; exact hjS) = d :=
        congrArg Prod.snd hj_eq
      have hjeq : j = idx := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := List.pairwise_iff_getElem.mp hpw j idx hjS hidx hlt; omega
        · have := List.pairwise_iff_getElem.mp hpw idx j hidx hjS hgt; omega
      subst hjeq
      exact hsnd
    rw [getElem_progDiffs S idx hidx] at hdiff_at_x
    simp only [show idx ≠ 0 by omega, ↓reduceDIte] at hdiff_at_x
    omega
  set r := z - y
  have hr_pos : 0 < r := by omega
  have hz_eq_xd : z = x + d := by dsimp only [x, z]; rw [Nat.add_mul, Nat.one_mul]; omega
  have hr_lt_d : r < d := by omega
  have hz_le_u : z ≤ u.length := hz_spec.1.2.1
  have hper_d : IsPeriod (u.extract (u.length - z) u.length) d := by
    rw [show d = z - x by omega]
    exact palindrome_suffix_isPeriod (by omega) hz_le_u (le_refl _)
      hx_spec.1.2.2.2.1 hz_spec.1.2.2.2.1
  have hper_r : IsPeriod (u.extract (u.length - z) u.length) r := by
    exact palindrome_suffix_isPeriod (by omega) hz_le_u (le_refl _)
      hy.2.2.2.1 hz_spec.1.2.2.2.1
  have hlen_z : (u.extract (u.length - z) u.length).length = z := by
    simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
  have hper_g : IsPeriod (u.extract (u.length - z) u.length) (Nat.gcd d r) :=
    isPeriod_gcd hdiff_pos hr_pos hper_d hper_r (by rw [hlen_z]; omega)
  have hdvd : Nat.gcd d r ∣ d - r :=
    Nat.dvd_sub (Nat.gcd_dvd_left d r) (Nat.gcd_dvd_right d r)
  obtain ⟨q, hq⟩ := hdvd
  have hper_dr : IsPeriod (u.extract (u.length - z) u.length) (d - r) := by
    rw [hq, Nat.mul_comm]
    exact isPeriod_mul hper_g q
  have hstep := hper_dr (r - 1) (by rw [hlen_z]; omega)
  have hget : ∀ idx (hidx : idx < z),
      (u.extract (u.length - z) u.length)[idx]'(by rw [hlen_z]; exact hidx) =
        u[u.length - z + idx]'(by omega) := by
    intro idx hidx
    have hq' : (u.extract (u.length - z) u.length)[idx]? = u[u.length - z + idx]? := by
      rw [List.extract_eq_take_drop, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    rw [List.getElem?_eq_getElem (by rw [hlen_z]; exact hidx),
      List.getElem?_eq_getElem (by omega)] at hq'
    exact Option.some.inj hq'
  rw [hget (r - 1) (by omega), hget (r - 1 + (d - r)) (by omega)] at hstep
  have hylt : y < u.length := by omega
  have hxlt : x < u.length := by omega
  have hpc_x := hx_spec.2
  rw [precChar_of_lt hxlt] at hpc_x
  rw [precChar_of_lt hylt]
  rw [List.getElem?_eq_getElem (by omega)] at hpc_x ⊢
  rw [← hpc_x]
  congr 1
  have h1 : u.length - y - 1 = u.length - z + (r - 1) := by omega
  have h2 : u.length - x - 1 = u.length - z + (r - 1 + (d - r)) := by omega
  simp only [h1, h2]
  exact hstep

/-- **Online leaf-deletion step for AP groups** (`main.tex:744-746`):
given parent groups `gs_u` and leaf groups `gs_l`, unshifts `gs_l` by `- 2`, merges with `gs_u`,
and normalizes in `O(gs_u.length + gs_l.length)` group operations! -/
@[expose] def deleteGroupsStep (gs_u gs_l : List APGroup) : List APGroup × ℕ :=
  let restored := unshiftGroups gs_l
  let merged := mergeDisjointGroups gs_u restored
  let normalized := normalizeGroups merged
  (normalized, gs_u.length + gs_l.length + merged.length + 1)

/-- Updated parent groups returned by `deleteGroupsStep`. -/
@[simp] theorem deleteGroupsStep_fst (gs_u gs_l : List APGroup) :
    (deleteGroupsStep gs_u gs_l).1 =
      normalizeGroups (mergeDisjointGroups gs_u (unshiftGroups gs_l)) := rfl

/-- Operation cost returned by `deleteGroupsStep`. -/
@[simp] theorem deleteGroupsStep_snd (gs_u gs_l : List APGroup) :
    (deleteGroupsStep gs_u gs_l).2 =
      gs_u.length + gs_l.length + (mergeDisjointGroups gs_u (unshiftGroups gs_l)).length + 1 := rfl

/-- Every group in `groupByDiff (T.maxPalEndsAt v)` has `1 ≤ g.count`, `0 < g.diff`,
and all its elements lie in `maxPalEndLengths v v.length`. -/
theorem groupByDiff_maxPalEndsAt_valid [DecidableEq α] (T : Trie α) (v : List α)
    {g : APGroup} (hg : g ∈ groupByDiff (T.maxPalEndsAt v)) :
    1 ≤ g.count ∧ 0 < g.diff ∧ ∀ l ∈ g.toList, IsMaxPalEnd v v.length l := by
  have hc : 1 ≤ g.count := groupRunsAux_count_pos hg
  have hsub : ∀ l ∈ g.toList, l ∈ T.maxPalEndsAt v := by
    intro l hl
    rw [← groupByDiff_flatten (T.maxPalEndsAt v), List.mem_flatten]
    exact ⟨g.toList, List.mem_map.mpr ⟨g, hg, rfl⟩, hl⟩
  have hmp : ∀ l ∈ g.toList, IsMaxPalEnd v v.length l := fun l hl ↦
    (Trie.mem_maxPalEndsAt_iff.mp (hsub l hl)).1
  have hpw := T.pairwise_lt_maxPalEndsAt v
  have hdiff_pos : 0 < g.diff := by
    have hmem_zip := pair_mem_of_mem_groupRunsAux hg
      (v := g.start) (APGroup.mem_toList_iff.mpr ⟨0, hc, by simp⟩)
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem_zip
    have hkS : k < (T.maxPalEndsAt v).length := by
      simp only [List.length_zip, length_progDiffs, min_self] at hk; exact hk
    rw [List.getElem_zip] at hkeq
    have hb : g.diff =
        (progDiffs (T.maxPalEndsAt v))[k]'(by rw [length_progDiffs]; exact hkS) :=
      (congrArg Prod.snd hkeq).symm
    rw [hb, getElem_progDiffs _ k hkS]
    split_ifs with h0
    · exact (Trie.mem_maxPalEndsAt_iff.mp (List.getElem_mem _)).1.1
    · have := List.pairwise_iff_getElem.mp hpw (k - 1) k (by omega) hkS (by omega)
      omega
  exact ⟨hc, hdiff_pos, hmp⟩

/-- **Node Group-Count Bound**: for any trie `T` and node `v`,
`(groupByDiff (T.maxPalEndsAt v)).length ≤ 4 * Nat.log 2 v.length + 4`. -/
theorem length_groupByDiff_maxPalEndsAt_le [DecidableEq α] (T : Trie α) (v : List α) :
    (groupByDiff (T.maxPalEndsAt v)).length ≤ 4 * Nat.log 2 v.length + 4 := by
  let keepGroup (g : APGroup) : Option APGroup :=
    if g.count ≤ 1 then
      if ∀ c, precChar v v.length g.start = some c → v ++ [c] ∉ T.nodes then some g else none
    else
      let bKeep := decide (∀ c, precChar v v.length g.start = some c → v ++ [c] ∉ T.nodes)
      let cKeep := decide (∀ c, precChar v v.length g.last = some c → v ++ [c] ∉ T.nodes)
      match bKeep, cKeep with
      | true, true => some g
      | true, false => some ⟨g.start, g.diff, g.count - 1⟩
      | false, true => some ⟨g.last, g.diff, 1⟩
      | false, false => none
  let raw := (maxPalGroups v v.length).filterMap keepGroup
  have hraw_len : raw.length ≤ (maxPalGroups v v.length).length :=
    List.length_filterMap_le keepGroup _
  have hraw_pos : ∀ g ∈ raw, 1 ≤ g.count := by
    intro g hg
    obtain ⟨g0, hg0, hkeq⟩ := List.mem_filterMap.mp hg
    have hc0 : 1 ≤ g0.count := groupRunsAux_count_pos hg0
    dsimp only [keepGroup] at hkeq
    by_cases hle1 : g0.count ≤ 1
    · rw [ite_eq_left hle1] at hkeq
      split_ifs at hkeq
      cases hkeq; exact hc0
    · rw [ite_eq_right hle1] at hkeq
      cases hb : decide (∀ c, precChar v v.length g0.start = some c → v ++ [c] ∉ T.nodes) <;>
        cases hc : decide (∀ c, precChar v v.length g0.last = some c → v ++ [c] ∉ T.nodes) <;>
        simp only [hb, hc] at hkeq <;> cases hkeq <;> (try dsimp only) <;> omega
  have hraw_flat : (raw.map APGroup.toList).flatten = T.maxPalEndsAt v := by
    rw [Trie.maxPalEndsAt, ← maxPalGroups_flatten v v.length]
    let pred : ℕ → Bool := fun l ↦
      match precChar v v.length l with | none => true | some c => decide (v ++ [c] ∉ T.nodes)
    have hpred_iff : ∀ l, pred l = true ↔
        ∀ c, precChar v v.length l = some c → v ++ [c] ∉ T.nodes := by
      intro l; simp only [pred]; cases precChar v v.length l <;> simp
    have hsingle : ∀ g0 ∈ maxPalGroups v v.length,
        ((keepGroup g0).toList.map APGroup.toList).flatten = g0.toList.filter pred := by
      intro g0 hg0
      have hc0 : 1 ≤ g0.count := groupRunsAux_count_pos hg0
      dsimp only [keepGroup]
      by_cases hle1 : g0.count ≤ 1
      · have hc1 : g0.count = 1 := by omega
        rw [ite_eq_left hle1]
        have hlist : g0.toList = [g0.start] := by simp [APGroup.toList_eq_map, hc1]
        rw [hlist, List.filter_cons, List.filter_nil]
        by_cases h1 : ∀ c, precChar v v.length g0.start = some c → v ++ [c] ∉ T.nodes
        · have hp1 : pred g0.start = true := (hpred_iff _).mpr h1
          rw [ite_eq_left h1]; simp [hp1, hlist]
        · have hp1 : pred g0.start = false :=
            Bool.eq_false_iff.mpr (fun h ↦ h1 ((hpred_iff _).mp h))
          rw [ite_eq_right h1]; simp [hp1]
      · rw [ite_eq_right hle1]
        have hge2 : 2 ≤ g0.count := by omega
        have hsplit : g0.toList =
            (⟨g0.start, g0.diff, g0.count - 1⟩ : APGroup).toList ++ [g0.last] := by
          simp only [APGroup.toList_eq_map, APGroup.last_eq_add]
          conv_lhs => rw [show g0.count = (g0.count - 1) + 1 by omega]
          rw [List.range_succ, List.map_append, List.map_singleton]
        rw [hsplit, List.filter_append, List.filter_cons, List.filter_nil]
        have hpre : ((⟨g0.start, g0.diff, g0.count - 1⟩ : APGroup).toList).filter pred =
            if pred g0.start then (⟨g0.start, g0.diff, g0.count - 1⟩ : APGroup).toList else [] := by
          split_ifs with hp
          · refine List.filter_eq_self.mpr fun l hl ↦ ?_
            obtain ⟨k, hk, rfl⟩ := APGroup.mem_toList_iff.mp hl
            rw [hpred_iff, precChar_eq_of_mem_group_nonlast hg0 (by dsimp only at hk; omega),
              ← hpred_iff]; exact hp
          · refine List.filter_eq_nil_iff.mpr fun l hl ↦ ?_
            obtain ⟨k, hk, rfl⟩ := APGroup.mem_toList_iff.mp hl
            rw [hpred_iff, precChar_eq_of_mem_group_nonlast hg0 (by dsimp only at hk; omega),
              ← hpred_iff]; exact hp
        rw [hpre]
        by_cases hb : ∀ c, precChar v v.length g0.start = some c → v ++ [c] ∉ T.nodes <;>
          by_cases hc : ∀ c, precChar v v.length g0.last = some c → v ++ [c] ∉ T.nodes
        · have hpb : pred g0.start = true := (hpred_iff _).mpr hb
          have hpc : pred g0.last = true := (hpred_iff _).mpr hc
          rw [decide_eq_true hb, decide_eq_true hc]; simp [hpb, hpc, hsplit]
        · have hpb : pred g0.start = true := (hpred_iff _).mpr hb
          have hpc : pred g0.last = false := Bool.eq_false_iff.mpr (fun h ↦ hc ((hpred_iff _).mp h))
          rw [decide_eq_true hb, decide_eq_false hc]; simp [hpb, hpc]
        · have hpb : pred g0.start = false :=
            Bool.eq_false_iff.mpr (fun h ↦ hb ((hpred_iff _).mp h))
          have hpc : pred g0.last = true := (hpred_iff _).mpr hc
          rw [decide_eq_false hb, decide_eq_true hc]; simp [hpb, hpc]
        · have hpb : pred g0.start = false :=
            Bool.eq_false_iff.mpr (fun h ↦ hb ((hpred_iff _).mp h))
          have hpc : pred g0.last = false := Bool.eq_false_iff.mpr (fun h ↦ hc ((hpred_iff _).mp h))
          rw [decide_eq_false hb, decide_eq_false hc]; simp [hpb, hpc]
    have hfold : ∀ gs : List APGroup, (∀ g0 ∈ gs, g0 ∈ maxPalGroups v v.length) →
        ((gs.filterMap keepGroup).map APGroup.toList).flatten =
          ((gs.map APGroup.toList).flatten).filter pred := by
      intro gs hgs
      induction gs with
      | nil => simp
      | cons g0 rest ih =>
        simp only [List.filterMap_cons, List.map_cons, List.flatten_cons, List.filter_append]
        have hs := hsingle g0 (hgs g0 List.mem_cons_self)
        have hr := ih (fun x hx ↦ hgs x (List.mem_cons_of_mem _ hx))
        cases hk : keepGroup g0 with
        | none =>
          rw [hk] at hs; simp only [Option.toList_none, List.map_nil, List.flatten_nil] at hs
          rw [← hs, List.nil_append, hr]
        | some g' =>
          rw [hk] at hs
          simp only [Option.toList_some, List.map_singleton, List.flatten_singleton] at hs
          rw [List.map_cons, List.flatten_cons, hs, hr]
    exact hfold (maxPalGroups v v.length) (fun _ h ↦ h)
  have heq : groupByDiff (T.maxPalEndsAt v) = normalizeGroups raw := by
    rw [normalizeGroups_eq_groupByDiff raw hraw_pos, hraw_flat]
  rw [heq, normalizeGroups]
  have hnorm := length_normalizeGroupsAux_le 0 raw
  have hlog := lemma1_iii_num_groups_le_log v v.length
  omega

/-- Two strictly increasing lists with identical elements are equal. -/
theorem list_eq_of_pairwise_lt_mem_iff {xs ys : List ℕ}
    (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·))
    (hmem : ∀ a, a ∈ xs ↔ a ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y _ => exact absurd ((hmem y).mpr List.mem_cons_self) (by simp)
  | cons x xs' ih =>
    cases ys with
    | nil => exact absurd ((hmem x).mp List.mem_cons_self) (by simp)
    | cons y ys' =>
      rw [List.pairwise_cons] at hx hy
      have hxy : x = y := by
        rcases List.mem_cons.mp ((hmem x).mp List.mem_cons_self) with rfl | hx'
        · rfl
        · rcases List.mem_cons.mp ((hmem y).mpr List.mem_cons_self) with rfl | hy'
          · rfl
          · have h1 := hy.1 x hx'; have h2 := hx.1 y hy'; omega
      subst hxy
      congr 1
      apply ih hx.2 hy.2
      intro a
      have ha := hmem a
      simp only [List.mem_cons] at ha
      constructor
      · intro h
        rcases ha.mp (Or.inr h) with rfl | h'
        · exact absurd (hx.1 a h) (lt_irrefl a)
        · exact h'
      · intro h
        rcases ha.mpr (Or.inr h) with rfl | h'
        · exact absurd (hy.1 a h) (lt_irrefl a)
        · exact h'

/-- Flattening `mergeDisjointGroups xs ys` is strictly increasing whenever `xs` and `ys`
are sorted lists of valid AP groups whose intervals do not interleave. -/
theorem pairwise_lt_mergeDisjointGroups {xs ys : List APGroup}
    (hxs : ((xs.map APGroup.toList).flatten).Pairwise (· < ·))
    (hys : ((ys.map APGroup.toList).flatten).Pairwise (· < ·))
    (hpos_x : ∀ g ∈ xs, 1 ≤ g.count ∧ 0 < g.diff)
    (hpos_y : ∀ g ∈ ys, 1 ≤ g.count ∧ 0 < g.diff)
    (hdisj : ∀ gx ∈ xs, ∀ gy ∈ ys, gx.last < gy.start ∨ gy.last < gx.start) :
    (((mergeDisjointGroups xs ys).map APGroup.toList).flatten).Pairwise (· < ·) := by
  have hmem_bounds : ∀ g : APGroup, 1 ≤ g.count → 0 < g.diff → ∀ a ∈ g.toList,
      g.start ≤ a ∧ a ≤ g.last := by
    intro g hc _ a ha
    obtain ⟨k, hk, rfl⟩ := APGroup.mem_toList_iff.mp ha
    rw [APGroup.last_eq_add]
    exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _⟩
  induction xs, ys using mergeDisjointGroups.induct with
  | case1 ys => simpa [mergeDisjointGroups] using hys
  | case2 x xs => simpa [mergeDisjointGroups] using hxs
  | case3 x xs y ys hle ih =>
    simp only [mergeDisjointGroups, hle, ↓reduceIte, List.map_cons, List.flatten_cons]
    simp only [List.map_cons, List.flatten_cons, List.pairwise_append] at hxs hys
    rw [List.pairwise_append]
    refine ⟨hxs.1,
      ih hxs.2.1 (by simp only [List.map_cons, List.flatten_cons, List.pairwise_append]; exact hys)
      (fun g hg ↦ hpos_x g (List.mem_cons_of_mem _ hg)) hpos_y
      (fun gx hgx gy hgy ↦ hdisj gx (List.mem_cons_of_mem _ hgx) gy hgy), ?_⟩
    intro a ha b hb
    rw [List.mem_flatten] at hb
    obtain ⟨ls, hls, hbl⟩ := hb
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hls
    rw [mem_mergeDisjointGroups_iff] at hg
    rcases hg with hg_xs | hg_ys
    · exact hxs.2.2 a ha b
        (List.mem_flatten.mpr ⟨g.toList, List.mem_map.mpr ⟨g, hg_xs, rfl⟩, hbl⟩)
    · have hx_b := hmem_bounds x (hpos_x x List.mem_cons_self).1
        (hpos_x x List.mem_cons_self).2 a ha
      have hg_b := hmem_bounds g (hpos_y g hg_ys).1 (hpos_y g hg_ys).2 b hbl
      have hxy_d := hdisj x List.mem_cons_self y List.mem_cons_self
      have hx_lt_y : x.last < y.start := by
        rcases hxy_d with h | h
        · exact h
        · have hy0 := y.start_le_last
          omega
      rcases List.mem_cons.mp hg_ys with rfl | hg_tail
      · omega
      · have hy_mem : y.start ∈ y.toList :=
          APGroup.mem_toList_iff.mpr ⟨0, (hpos_y y List.mem_cons_self).1, by simp⟩
        have hy_lt_b : y.start < b :=
          hys.2.2 y.start hy_mem b
            (List.mem_flatten.mpr ⟨g.toList, List.mem_map.mpr ⟨g, hg_tail, rfl⟩, hbl⟩)
        omega
  | case4 x xs y ys hgt ih =>
    simp only [mergeDisjointGroups, hgt, ↓reduceIte, List.map_cons, List.flatten_cons]
    simp only [List.map_cons, List.flatten_cons, List.pairwise_append] at hxs hys
    rw [List.pairwise_append]
    refine ⟨hys.1,
      ih (by simp only [List.map_cons, List.flatten_cons, List.pairwise_append]; exact hxs) hys.2.1
      hpos_x (fun g hg ↦ hpos_y g (List.mem_cons_of_mem _ hg))
      (fun gx hgx gy hgy ↦ hdisj gx hgx gy (List.mem_cons_of_mem _ hgy)), ?_⟩
    intro a ha b hb
    rw [List.mem_flatten] at hb
    obtain ⟨ls, hls, hbl⟩ := hb
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hls
    rw [mem_mergeDisjointGroups_iff] at hg
    rcases hg with hg_xs | hg_ys
    · have hy_b := hmem_bounds y (hpos_y y List.mem_cons_self).1
        (hpos_y y List.mem_cons_self).2 a ha
      have hg_b := hmem_bounds g (hpos_x g hg_xs).1 (hpos_x g hg_xs).2 b hbl
      have hxy_d := hdisj x List.mem_cons_self y List.mem_cons_self
      have hy_lt_x : y.last < x.start := by
        rcases hxy_d with h | h
        · have hx0 := x.start_le_last
          omega
        · exact h
      rcases List.mem_cons.mp hg_xs with rfl | hg_tail
      · omega
      · have hx_mem : x.start ∈ x.toList :=
          APGroup.mem_toList_iff.mpr ⟨0, (hpos_x x List.mem_cons_self).1, by simp⟩
        have hx_lt_b : x.start < b :=
          hxs.2.2 x.start hx_mem b
            (List.mem_flatten.mpr ⟨g.toList, List.mem_map.mpr ⟨g, hg_tail, rfl⟩, hbl⟩)
        omega
    · exact hys.2.2 a ha b
        (List.mem_flatten.mpr ⟨g.toList, List.mem_map.mpr ⟨g, hg_ys, rfl⟩, hbl⟩)

end GroupOperations

end Papers.arxiv_2601_16485
