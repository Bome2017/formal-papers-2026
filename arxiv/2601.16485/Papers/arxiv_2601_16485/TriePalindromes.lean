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

public import Papers.arxiv_2601_16485.Defs

/-!
# Combinatorial Bounds for Palindromes in a Trie (Lemmas 3 & 4)

This module formalizes Section 2.2 of `arXiv:2601.16485`:

- **Lemma 3** (`lem:num_maximal_pal_trie`, `main.tex:496-499`): every trie `T` with `N` edges and
  `L` leaves contains exactly `2 * N - L` maximal palindromes (`Trie.card_maximalPalindromes`),
  established by an explicit bijection between `T.maximalPalindromes` and
  `T.nonRootNodes ⊕ T.internals` (odd centers at edges and even centers at internal non-root nodes).
- **Lemma 4** (`lem:num_distinct_pal_trie`, `main.tex:533-536`): every trie `T` with `N` edges
  contains at most `N + 1` distinct palindromes including `ε` (`Trie.card_distinctPalindromes_le`),
  proved via the exact leaf-insertion identity
  `Trie.distinctPalindromes_insertLeaf`: inserting leaf `u ++ [c]` adds at most one new distinct
  palindrome, namely `lps (u ++ [c])`.
-/

public section

namespace Papers.arxiv_2601_16485

section Lemma3

variable {α : Type*}

/-- Greedy outward extension of a palindromic occurrence `(u, v)` in trie `T`: while `u ≠ []` and
`v` has a child labeled by the last character of `u`, step outward to `(u.dropLast, v ++ [c])`. -/
@[expose] def Trie.extendPal [DecidableEq α] (T : Trie α) (u v : List α) : List α × List α :=
  if h : u ≠ [] then
    let c := u.getLast h
    if v ++ [c] ∈ T.nodes then
      T.extendPal u.dropLast (v ++ [c])
    else
      (u, v)
  else
    (u, v)
termination_by u.length
decreasing_by
  simp only [List.length_dropLast]
  have := List.length_pos_of_ne_nil h
  omega

/-- Helper: extending a palindromic path occurrence `(u, v)` by one matching character on both
sides produces a palindrome. -/
private theorem palindrome_extend_step {u v : List α} {c : α}
    (hu : u ≠ []) (huv : u <+: v) (hc : u.getLast hu = c)
    (hpal : (v.drop u.length).Palindrome) :
    ((v ++ [c]).drop u.dropLast.length).Palindrome := by
  have hu_eq : u = u.dropLast ++ [c] := by
    rw [← hc]
    exact (List.dropLast_append_getLast hu).symm
  obtain ⟨t, rfl⟩ := huv
  have hdrop1 : (u ++ t).drop u.length = t := by simp
  rw [hdrop1] at hpal
  have hdrop2 : ((u ++ t) ++ [c]).drop u.dropLast.length = c :: (t ++ [c]) := by
    conv_lhs =>
      arg 2
      rw [hu_eq]
    rw [List.append_assoc, List.append_assoc, List.drop_left]
    simp
  rw [hdrop2]
  exact List.Palindrome.cons_concat c hpal

/-- Helper: if `((v ++ [c]).drop (u.length - 1)).Palindrome` with `u ≠ []` and `u <+: v`, then
`c` must equal `u.getLast hu`. -/
private theorem eq_getLast_of_palindrome_extend {u v : List α} {c : α}
    (hu : u ≠ []) (huv : u <+: v)
    (hpal : ((v ++ [c]).drop (u.length - 1)).Palindrome) :
    c = u.getLast hu := by
  obtain ⟨t, rfl⟩ := huv
  set d := u.getLast hu
  have hu_eq : u = u.dropLast ++ [d] := (List.dropLast_append_getLast hu).symm
  have hdrop : ((u ++ t) ++ [c]).drop (u.length - 1) = d :: (t ++ [c]) := by
    have hlen : u.length - 1 = u.dropLast.length := by simp [List.length_dropLast]
    rw [hlen]
    conv_lhs =>
      arg 2
      rw [hu_eq]
    rw [List.append_assoc, List.append_assoc, List.drop_left]
    simp
  rw [hdrop] at hpal
  have hr := hpal.reverse_eq
  simp only [List.reverse_cons, List.reverse_append, List.reverse_nil, List.nil_append,
    List.singleton_append] at hr
  exact (List.cons.inj hr).1

/-- Invariants of `Trie.extendPal`: preserves membership, prefix relation, palindromicity,
center index `u.length + v.length`, center prefix, and outputs a maximal palindrome occurrence
(provided the initial `(u, v)` is either a non-empty odd edge or an internal even node). -/
private theorem Trie.extendPal_spec [DecidableEq α] (T : Trie α) (u v : List α)
    (hu : u ∈ T.nodes) (hv : v ∈ T.nodes) (huv : u <+: v)
    (hpal : (v.drop u.length).Palindrome)
    (hinit : (u ≠ v) ∨ (u ≠ [] ∧ ∃ c : α, v ++ [c] ∈ T.nodes)) :
    let res := T.extendPal u v
    T.IsMaxPalOcc res.1 res.2 ∧
    res.1.length + res.2.length = u.length + v.length ∧
    (v.length - u.length) % 2 = (res.2.length - res.1.length) % 2 ∧
    v <+: res.2 := by
  induction hn : u.length using Nat.strong_induction_on generalizing u v with
  | _ n ih =>
    dsimp only
    rw [Trie.extendPal.eq_def]
    by_cases hne : u ≠ []
    · rw [dite_eq_left hne]
      dsimp only
      set c := u.getLast hne
      by_cases hch : v ++ [c] ∈ T.nodes
      · rw [ite_eq_left hch]
        have hu' : u.dropLast ∈ T.nodes := T.prefix_closed (List.dropLast_prefix u) hu
        have huv' : u.dropLast <+: v ++ [c] :=
          (List.dropLast_prefix u).trans (huv.trans (List.prefix_append v [c]))
        have hpal' : ((v ++ [c]).drop u.dropLast.length).Palindrome :=
          palindrome_extend_step hne huv rfl hpal
        have hlen' : u.dropLast.length < n := by
          rw [← hn, List.length_dropLast]
          exact Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one
        have hne' : u.dropLast ≠ v ++ [c] := by
          intro heq
          have h1 := congrArg List.length heq
          have h2 := huv.length_le
          simp only [List.length_dropLast, List.length_append, List.length_singleton] at h1
          omega
        have hrec := ih u.dropLast.length hlen' u.dropLast (v ++ [c]) hu' hch huv' hpal'
          (Or.inl hne') rfl
        refine ⟨hrec.1, ?_, ?_, (List.prefix_append v [c]).trans hrec.2.2.2⟩
        · have hpos : 0 < u.length := List.length_pos_of_ne_nil hne
          have h1 := hrec.2.1
          simp only [List.length_dropLast, List.length_append, List.length_singleton] at h1
          omega
        · have hpos : 0 < u.length := List.length_pos_of_ne_nil hne
          have hle := huv.length_le
          have h1 := hrec.2.2.1
          simp only [List.length_dropLast, List.length_append, List.length_singleton] at h1
          omega
      · rw [ite_eq_right hch]
        refine ⟨⟨hu, hv, huv, hpal, ?_⟩, by rw [hn], by rw [hn], List.prefix_refl v⟩
        by_cases hleaf : ∃ d : α, v ++ [d] ∈ T.nodes
        · right; right
          refine ⟨hne, hleaf, ?_⟩
          intro d hd hpald
          have hdeq : d = c := eq_getLast_of_palindrome_extend hne huv hpald
          exact hch (hdeq ▸ hd)
        · push Not at hleaf
          rcases hinit with huv_ne | ⟨_, d, hd⟩
          · right; left
            refine ⟨huv_ne, hv, ?_, hleaf⟩
            intro hv0
            subst hv0
            exact huv_ne (List.prefix_nil.mp huv)
          · exact absurd hd (hleaf d)
    · rw [dite_eq_right hne]
      push Not at hne
      subst hne
      subst hn
      rcases hinit with huv_ne | ⟨habs, _⟩
      · exact ⟨⟨hu, hv, huv, hpal, Or.inl ⟨huv_ne, rfl⟩⟩, rfl, rfl, List.prefix_refl v⟩
      · exact absurd rfl habs

/-- Uniqueness of maximal palindrome extension: if `(u', v')` is a maximal palindrome occurrence
with `u' <+: u`, `v <+: v'`, and the same center (`u'.length + v'.length = u.length + v.length`),
then `T.extendPal u v = (u', v')`. -/
private theorem Trie.extendPal_eq_of_isMaxPalOcc [DecidableEq α] {T : Trie α}
    {u v u' v' : List α}
    (hmax : T.IsMaxPalOcc u' v')
    (huu' : u' <+: u) (huv : u <+: v) (hvv' : v <+: v')
    (hcenter : u'.length + v'.length = u.length + v.length) :
    T.extendPal u v = (u', v') := by
  induction hn : u.length using Nat.strong_induction_on generalizing u v with
  | _ n ih =>
    rw [Trie.extendPal.eq_def]
    have hle_u : u'.length ≤ u.length := huu'.length_le
    have hle_v : v.length ≤ v'.length := hvv'.length_le
    have hle_uv : u.length ≤ v.length := huv.length_le
    by_cases hdone : u'.length = u.length
    · have hu_eq : u' = u := by
        have ht := List.prefix_iff_eq_take.mp huu'
        rw [hdone, List.take_length] at ht; exact ht
      have hv_eq : v = v' := by
        have ht := List.prefix_iff_eq_take.mp hvv'
        rw [show v.length = v'.length by omega, List.take_length] at ht; exact ht
      subst hu_eq; subst hv_eq
      by_cases hne : u' ≠ []
      · rw [dite_eq_left hne]
        dsimp only
        have hnot : v ++ [u'.getLast hne] ∉ T.nodes := by
          intro hmem
          rcases hmax.2.2.2.2 with ⟨_, rfl⟩ | ⟨_, hleaf⟩ | ⟨_, _, hnoext⟩
          · exact hne rfl
          · exact hleaf.2.2 _ hmem
          · have hpal_ext := palindrome_extend_step hne huv rfl hmax.2.2.2.1
            rw [List.length_dropLast] at hpal_ext
            exact hnoext _ hmem hpal_ext
        rw [ite_eq_right hnot]
      · rw [dite_eq_right hne]
    · have hlt_u : u'.length < u.length := Nat.lt_of_le_of_ne hle_u hdone
      have hne : u ≠ [] := fun h0 ↦ by simp [h0] at hlt_u
      rw [dite_eq_left hne]
      dsimp only
      have hlt_v : v.length < v'.length := by omega
      have hchar : v'[v.length]'hlt_v = u.getLast hne := by
        have hpal_iff := (List.Palindrome.iff_getElem?).mp hmax.2.2.2.1
        have hdrop_len : (v'.drop u'.length).length = v'.length - u'.length := List.length_drop
        have hidx : u.length - 1 - u'.length < (v'.drop u'.length).length := by
          rw [hdrop_len]; omega
        have hsym := hpal_iff (u.length - 1 - u'.length) hidx
        rw [List.getElem?_drop, List.getElem?_drop, hdrop_len] at hsym
        have h1 : u'.length + (u.length - 1 - u'.length) = u.length - 1 := by omega
        have h2 : u'.length + (v'.length - u'.length - 1 - (u.length - 1 - u'.length)) =
            v.length := by omega
        rw [h1, h2, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hlt_v] at hsym
        have huv' : u <+: v' := huv.trans hvv'
        have hu_get : v'[u.length - 1]'(by omega) = u[u.length - 1]'(by
            exact Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one) := by
          obtain ⟨t, ht⟩ := huv'
          conv_lhs => simp only [← ht]
          exact List.getElem_append_left (by omega)
        rw [List.getLast_eq_getElem hne, ← hu_get]
        exact (Option.some.inj hsym).symm
      have hstep_pref : v ++ [u.getLast hne] <+: v' := by
        have htake : v'.take (v.length + 1) = v ++ [v'[v.length]'hlt_v] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hlt_v, Option.toList_some,
            ← List.prefix_iff_eq_take.mp hvv']
        rw [hchar] at htake
        rw [← htake]
        exact List.take_prefix _ v'
      have hch : v ++ [u.getLast hne] ∈ T.nodes := T.prefix_closed hstep_pref hmax.2.1
      rw [ite_eq_left hch]
      have hu'_pref : u' <+: u.dropLast := by
        rw [List.prefix_iff_eq_take] at huu' ⊢
        rw [List.dropLast_eq_take, List.take_take, Nat.min_eq_left (by omega)]
        exact huu'
      have huv' : u.dropLast <+: v ++ [u.getLast hne] :=
        (List.dropLast_prefix u).trans (huv.trans (List.prefix_append v _))
      have hlen' : u.dropLast.length < n := by
        rw [← hn, List.length_dropLast]
        exact Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one
      have hcenter' :
          u'.length + v'.length = u.dropLast.length + (v ++ [u.getLast hne]).length := by
        simp only [List.length_dropLast, List.length_append, List.length_singleton]
        have := List.length_pos_of_ne_nil hne
        omega
      exact ih u.dropLast.length hlen' hu'_pref huv' hstep_pref hcenter' rfl

/-- Map a center `Sum.inl w` (edge with child `w ∈ T.nonRootNodes`) or `Sum.inr w` (internal
non-root node `w ∈ T.internals`) to its unique maximal palindrome occurrence in `T`. -/
@[expose] def Trie.maxPalOfCenter [DecidableEq α] (T : Trie α) :
    List α ⊕ List α → List α × List α
  | Sum.inl w => T.extendPal w.dropLast w
  | Sum.inr w => T.extendPal w w

/-- Map a maximal palindrome occurrence `(u, v)` back to its unique center in
`T.nonRootNodes ⊕ T.internals`. -/
@[expose] def Trie.centerOfMaxPal (p : List α × List α) : List α ⊕ List α :=
  if (p.2.length - p.1.length) % 2 = 1 then
    Sum.inl (p.2.take ((p.1.length + p.2.length) / 2 + 1))
  else
    Sum.inr (p.2.take ((p.1.length + p.2.length) / 2))

/-- **Lemma 3** (`lem:num_maximal_pal_trie`, `main.tex:496-499`):
there are exactly `2 * N - L` maximal palindromes in any trie `T` with `N` edges and `L` leaves. -/
theorem Trie.card_maximalPalindromes [DecidableEq α] (T : Trie α) :
    T.maximalPalindromes.card = 2 * T.numEdges - T.numLeaves := by
  have hpart := T.card_leaves_add_internals
  have htarget : 2 * T.numEdges - T.numLeaves = (T.nonRootNodes.disjSum T.internals).card := by
    rw [Finset.card_disjSum, T.card_nonRootNodes]
    omega
  rw [htarget]
  refine Finset.card_bij (fun p _ ↦ Trie.centerOfMaxPal p) ?_ ?_ ?_
  · intro ⟨u, v⟩ hp
    rw [Trie.mem_maximalPalindromes_iff] at hp
    obtain ⟨hu, hv, huv, _, hcond⟩ := hp
    have hle : u.length ≤ v.length := huv.length_le
    unfold Trie.centerOfMaxPal
    dsimp only
    split_ifs with hodd
    · rw [Finset.inl_mem_disjSum, Trie.mem_nonRootNodes_iff]
      refine ⟨?_, T.prefix_closed (List.take_prefix _ v) hv⟩
      intro hnil
      have h1 := congrArg List.length hnil
      simp only [List.length_take, List.length_nil] at h1
      omega
    · rw [Finset.inr_mem_disjSum, Trie.mem_internals_iff]
      refine ⟨T.prefix_closed (List.take_prefix _ v) hv, ?_, ?_⟩
      · intro hnil
        have h1 := congrArg List.length hnil
        simp only [List.length_take, List.length_nil] at h1
        have hpos : 0 < (u.length + v.length) / 2 := by
          rcases hcond with ⟨hne, rfl⟩ | ⟨hne, _⟩ | ⟨hne, _, _⟩
          · have : 0 < v.length := List.length_pos_of_ne_nil hne.symm
            omega
          · have : u.length < v.length := Nat.lt_of_le_of_ne hle (fun heq ↦ by
              have ht := List.prefix_iff_eq_take.mp huv
              rw [heq, List.take_length] at ht; exact hne ht)
            omega
          · have : 0 < u.length := List.length_pos_of_ne_nil hne
            omega
        omega
      · by_cases heq : u.length = v.length
        · have huv_eq : u = v := by
            have ht := List.prefix_iff_eq_take.mp huv
            rw [heq, List.take_length] at ht; exact ht
          subst huv_eq
          have htake : u.take ((u.length + u.length) / 2) = u := by
            rw [show (u.length + u.length) / 2 = u.length by omega, List.take_length]
          rw [htake]
          rcases hcond with ⟨hne, _⟩ | ⟨hne, _⟩ | ⟨_, hch, _⟩
          · exact absurd rfl hne
          · exact absurd rfl hne
          · exact hch
        · have hlt : (u.length + v.length) / 2 < v.length := by omega
          refine ⟨v[(u.length + v.length) / 2]'hlt, ?_⟩
          have hstep : v.take ((u.length + v.length) / 2) ++
              [v[(u.length + v.length) / 2]'hlt] = v.take ((u.length + v.length) / 2 + 1) := by
            rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
          rw [hstep]
          exact T.prefix_closed (List.take_prefix _ v) hv
  · intro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq
    have hleft : ∀ p, p ∈ T.maximalPalindromes →
        T.maxPalOfCenter (Trie.centerOfMaxPal p) = p := by
      intro ⟨u, v⟩ hp
      rw [Trie.mem_maximalPalindromes_iff] at hp
      have hle : u.length ≤ v.length := hp.2.2.1.length_le
      unfold Trie.centerOfMaxPal Trie.maxPalOfCenter
      dsimp only
      split_ifs with hodd
      · set w := v.take ((u.length + v.length) / 2 + 1)
        have hwlen : w.length = (u.length + v.length) / 2 + 1 := by
          simp only [w, List.length_take]; omega
        have huw : u <+: w.dropLast := by
          rw [List.dropLast_eq_take, List.prefix_iff_eq_take]
          rw [List.take_take, Nat.min_eq_left (by rw [hwlen]; omega)]
          have hu_eq := List.prefix_iff_eq_take.mp hp.2.2.1
          rw [show w = v.take ((u.length + v.length) / 2 + 1) from rfl, List.take_take,
            Nat.min_eq_left (by omega)]
          exact hu_eq
        exact T.extendPal_eq_of_isMaxPalOcc hp huw (List.dropLast_prefix w)
          (List.take_prefix _ v) (by rw [List.length_dropLast, hwlen]; omega)
      · set w := v.take ((u.length + v.length) / 2)
        have hwlen : w.length = (u.length + v.length) / 2 := by
          simp only [w, List.length_take]; omega
        have huw : u <+: w := by
          rw [List.prefix_iff_eq_take, show w = v.take ((u.length + v.length) / 2) from rfl,
            List.take_take, Nat.min_eq_left (by omega)]
          exact List.prefix_iff_eq_take.mp hp.2.2.1
        exact T.extendPal_eq_of_isMaxPalOcc hp huw (List.prefix_refl w)
          (List.take_prefix _ v) (by rw [hwlen]; omega)
    rw [← hleft (u₁, v₁) hp₁, ← hleft (u₂, v₂) hp₂, heq]
  · intro c hc
    rw [Finset.mem_disjSum] at hc
    rcases hc with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · rw [Trie.mem_nonRootNodes_iff] at hw
      have hpos : 0 < w.length := List.length_pos_of_ne_nil hw.1
      have hpal1 : (w.drop w.dropLast.length).Palindrome := by
        have hlen : (w.drop w.dropLast.length).length = 1 := by
          simp [List.length_drop, List.length_dropLast]; omega
        obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
        rw [ha]; exact List.Palindrome.singleton a
      have hne1 : w.dropLast ≠ w := by
        intro h; have := congrArg List.length h; simp [List.length_dropLast] at this; omega
      have hspec := T.extendPal_spec w.dropLast w
        (T.prefix_closed (List.dropLast_prefix w) hw.2) hw.2 (List.dropLast_prefix w)
        hpal1 (Or.inl hne1)
      refine ⟨T.extendPal w.dropLast w, Trie.mem_maximalPalindromes_iff.mpr hspec.1, ?_⟩
      unfold Trie.centerOfMaxPal
      have hodd : ((T.extendPal w.dropLast w).2.length -
          (T.extendPal w.dropLast w).1.length) % 2 = 1 := by
        rw [← hspec.2.2.1, List.length_dropLast]; omega
      simp only [hodd, ↓reduceIte]
      congr 1
      have hidx : ((T.extendPal w.dropLast w).1.length +
          (T.extendPal w.dropLast w).2.length) / 2 + 1 = w.length := by
        rw [hspec.2.1, List.length_dropLast]; omega
      rw [hidx]
      exact (List.prefix_iff_eq_take.mp hspec.2.2.2).symm
    · rw [Trie.mem_internals_iff] at hw
      have hpal0 : (w.drop w.length).Palindrome := by simp [List.Palindrome.nil]
      have hspec := T.extendPal_spec w w hw.1 hw.1 (List.prefix_refl w) hpal0
        (Or.inr ⟨hw.2.1, hw.2.2⟩)
      refine ⟨T.extendPal w w, Trie.mem_maximalPalindromes_iff.mpr hspec.1, ?_⟩
      unfold Trie.centerOfMaxPal
      have heven : ¬ ((T.extendPal w w).2.length - (T.extendPal w w).1.length) % 2 = 1 := by
        rw [← hspec.2.2.1]; simp
      simp only [heven, ↓reduceIte]
      congr 1
      have hidx : ((T.extendPal w w).1.length + (T.extendPal w w).2.length) / 2 = w.length := by
        rw [hspec.2.1]; omega
      rw [hidx]
      exact (List.prefix_iff_eq_take.mp hspec.2.2.2).symm

end Lemma3

section Lemma4

variable {α : Type*}

/-- Key online palindrome-insertion identity (`main.tex:553-563`):
inserting a leaf `u ++ [c]` into trie `T` creates at most one new distinct palindrome,
namely `lps (u ++ [c])`. -/
theorem Trie.distinctPalindromes_insertLeaf [DecidableEq α] (T : Trie α)
    {u : List α} {c : α} (hu : u ∈ T.nodes) :
    (T.insertLeaf u c hu).distinctPalindromes =
      insert (lps (u ++ [c])) T.distinctPalindromes := by
  ext p
  rw [Finset.mem_insert, Trie.mem_distinctPalindromes_iff_suffix,
    Trie.mem_distinctPalindromes_iff_suffix]
  constructor
  · rintro ⟨hpal, v, hv, hpv⟩
    simp only [Trie.insertLeaf_nodes, Finset.mem_insert] at hv
    rcases hv with rfl | hvT
    · by_cases heq : p = lps (u ++ [c])
      · exact Or.inl heq
      · right
        refine ⟨hpal, ?_⟩
        have hle := length_le_lps_of_isSuffix hpv hpal
        have hlt : p.length < (lps (u ++ [c])).length := by
          rcases eq_or_lt_of_le hle with hlen | hlt
          · exfalso
            apply heq
            rw [List.suffix_iff_eq_drop.mp hpv, List.suffix_iff_eq_drop.mp (lps_isSuffix _), hlen]
          · exact hlt
        have hp_suf_lps : p <:+ lps (u ++ [c]) := by
          rw [List.suffix_iff_eq_drop] at hpv ⊢
          set L := lps (u ++ [c])
          have hLlen : L.length ≤ (u ++ [c]).length := (lps_isSuffix (u ++ [c])).length_le
          have hLeq : L = (u ++ [c]).drop ((u ++ [c]).length - L.length) :=
            List.suffix_iff_eq_drop.mp (lps_isSuffix (u ++ [c]))
          conv_rhs => arg 2; rw [hLeq]
          rw [List.drop_drop, show (u ++ [c]).length - L.length + (L.length - p.length) =
            (u ++ [c]).length - p.length by omega]
          exact hpv
        have hp_pref_lps : p <+: lps (u ++ [c]) := by
          rw [← hpal.reverse_eq, ← (palindrome_lps (u ++ [c])).reverse_eq]
          exact List.reverse_prefix.mpr (by simpa using hp_suf_lps)
        obtain ⟨pre, hpre⟩ := lps_isSuffix (u ++ [c])
        obtain ⟨suf, hsuf⟩ := hp_pref_lps
        have hlen_lps : p.length + suf.length = (lps (u ++ [c])).length := by
          have := congrArg List.length hsuf; simpa using this
        have hlen_tot : pre.length + (lps (u ++ [c])).length = u.length + 1 := by
          have := congrArg List.length hpre; simpa using this
        have hcomb : (pre ++ p) ++ suf = u ++ [c] := by
          rw [List.append_assoc, hsuf, hpre]
        have hlen_le : (pre ++ p).length ≤ u.length := by
          simp only [List.length_append]
          omega
        have hpref_u : pre ++ p <+: u := by
          have h1 : pre ++ p <+: u ++ [c] := ⟨suf, hcomb⟩
          have h2 := List.prefix_iff_eq_take.mp h1
          rw [List.take_append_of_le_length hlen_le] at h2
          rw [h2]
          exact List.take_prefix _ u
        exact ⟨pre ++ p, T.prefix_closed hpref_u hu, List.suffix_append pre p⟩
    · exact Or.inr ⟨hpal, v, hvT, hpv⟩
  · rintro (rfl | ⟨hpal, v, hvT, hpv⟩)
    · exact ⟨palindrome_lps _, u ++ [c], Finset.mem_insert_self _ _, lps_isSuffix _⟩
    · exact ⟨hpal, v, Finset.mem_insert_of_mem hvT, hpv⟩

/-- Every non-empty trie (`T.numEdges > 0`) has at least one leaf (specifically, any node of
maximum length). -/
theorem Trie.exists_leaf_of_numEdges_pos {T : Trie α} (hpos : 0 < T.numEdges) :
    ∃ v, T.IsLeaf v := by
  classical
  have hne : T.nonRootNodes.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have := T.card_nonRootNodes
    rw [hemp, Finset.card_empty] at this
    omega
  obtain ⟨v, hv_mem, hv_max⟩ := Finset.exists_max_image T.nonRootNodes List.length hne
  rw [Trie.mem_nonRootNodes_iff] at hv_mem
  refine ⟨v, hv_mem.2, hv_mem.1, ?_⟩
  intro c hc
  have hc_nr : v ++ [c] ∈ T.nonRootNodes := by
    rw [Trie.mem_nonRootNodes_iff]
    exact ⟨by simp, hc⟩
  have hle := hv_max (v ++ [c]) hc_nr
  simp only [List.length_append, List.length_singleton] at hle
  omega

/-- Reconstructing `T` by re-inserting a deleted leaf `v`. -/
theorem Trie.insertLeaf_deleteLeaf [DecidableEq α] (T : Trie α) {v : List α} (hv : T.IsLeaf v) :
    (T.deleteLeaf v hv).insertLeaf v.dropLast (v.getLast hv.2.1)
      (by
        rw [Trie.deleteLeaf_nodes, Finset.mem_erase]
        refine ⟨?_, T.prefix_closed (List.dropLast_prefix v) hv.1⟩
        intro heq
        have h1 := congrArg List.length heq
        rw [List.length_dropLast] at h1
        have := List.length_pos_of_ne_nil hv.2.1
        omega) = T := by
  ext x
  simp only [Trie.insertLeaf_nodes, Trie.deleteLeaf_nodes, List.dropLast_append_getLast hv.2.1,
    Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro (rfl | ⟨_, hx⟩)
    · exact hv.1
    · exact hx
  · intro hx
    by_cases hxv : x = v
    · exact Or.inl hxv
    · exact Or.inr ⟨hxv, hx⟩

/-- **Lemma 4** (`lem:num_distinct_pal_trie`, `main.tex:533-536`):
there are at most `N + 1` distinct palindromes (including `ε`) in any trie `T` with `N` edges. -/
theorem Trie.card_distinctPalindromes_le [DecidableEq α] (T : Trie α) :
    T.distinctPalindromes.card ≤ T.numEdges + 1 := by
  induction hn : T.numEdges generalizing T with
  | zero =>
    have hcard1 : T.nodes.card = 1 := by have := T.numEdges_add_one; omega
    have hT : T.nodes = {[]} := by
      ext x
      rw [Finset.mem_singleton]
      constructor
      · intro hx
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
        have h0 : [] = y := Finset.mem_singleton.mp (hy ▸ T.root_mem)
        have h1 : x = y := Finset.mem_singleton.mp (hy ▸ hx)
        exact h1.trans h0.symm
      · rintro rfl; exact T.root_mem
    have hdp : T.distinctPalindromes = {[]} := by
      ext p
      rw [Finset.mem_singleton, Trie.mem_distinctPalindromes_iff_suffix, hT]
      constructor
      · rintro ⟨_, v, hv, hpv⟩
        rw [Finset.mem_singleton] at hv; subst hv
        exact List.suffix_nil.mp hpv
      · rintro rfl
        exact ⟨List.Palindrome.nil, [], Finset.mem_singleton_self [], List.nil_suffix⟩
    rw [hdp, Finset.card_singleton]
  | succ m ih =>
    obtain ⟨v, hv⟩ := T.exists_leaf_of_numEdges_pos (by omega)
    have hm : (T.deleteLeaf v hv).numEdges = m := by have := T.numEdges_deleteLeaf hv; omega
    have hrec := ih (T.deleteLeaf v hv) hm
    have hEq := T.insertLeaf_deleteLeaf hv
    rw [← hEq, Trie.distinctPalindromes_insertLeaf]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hrec)

/-- Non-vacuity witness for Lemmas 3 & 4 on a concrete branching trie with `N = 5` edges and
`L = 2` leaves (`a`, `ab`, `aba`, `abac`, `abaa`), having `2 * 5 - 2 = 8` maximal palindromes
and `≤ 6` distinct palindromes. -/
theorem lemmas_3_and_4_nonvacuity_witness :
    ∃ T : Trie (Fin 3),
      T.numEdges = 5 ∧ T.numLeaves = 2 ∧
      T.maximalPalindromes.card = 8 ∧
      T.distinctPalindromes.card ≤ 6 := by
  let t0 : Trie (Fin 3) := Trie.rootOnly
  let t1 := t0.insertLeaf [] 0 (by decide)
  let t2 := t1.insertLeaf [0] 1 (by decide)
  let t3 := t2.insertLeaf [0, 1] 0 (by decide)
  let t4 := t3.insertLeaf [0, 1, 0] 2 (by decide)
  let t5 := t4.insertLeaf [0, 1, 0] 0 (by decide)
  refine ⟨t5, ?_, ?_, ?_, t5.card_distinctPalindromes_le⟩
  · decide
  · decide
  · rw [t5.card_maximalPalindromes]; decide

end Lemma4

end Papers.arxiv_2601_16485
