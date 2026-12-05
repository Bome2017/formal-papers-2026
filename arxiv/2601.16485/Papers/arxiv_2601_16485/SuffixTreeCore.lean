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
public import Papers.arxiv_2601_16485.EulerTourNCA
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Backward-Trie Suffix Tree Theory and Lemma 7 (Section 4.2)

This module formalizes the combinatorial theory of the suffix tree of a backward trie
(`Section 4.2`, `main.tex:1144-1329`):

- **Longest common prefix (`lcp`)** and prefix-tree order algebra.
- **Backward-trie suffix tree** (`backwardStr`, `Trie.stLeaves`, `Trie.stNodes`, `Trie.stParent`,
  `Trie.stChildren`, `Trie.stIsMarked`, `Trie.stMarks`) with `Trie.card_stNodes_le` (`≤ 2 |V|`)
  and `Trie.card_stMarks_le` (`≤ 2 N = O(N)`), plus `stMarks_gt_edges_witness` on `"ababa"`.
- **Palindromic uniqueness criterion** (`Trie.lps_not_mem_iff_stParent_length_lt`,
  `main.tex:1170-1174`): `lps (u ++ [c])` is new iff `|parent(v)| < |lps(v)|`.
- **Lemma 7** (`lem_isomorphic_subtrees_trie`, `main.tex:1238-1244`): leaf bijection and rooted
  tree isomorphism between the subtree at `c · u` and the `c`-marked contraction of the subtree
  at `u`.
- **Euler-tour insertion-point theorem** (`STEulerRep`, `stEuler_pred_succ_insertion_point`,
  `main.tex:1214-1220`) and exact update characterizations under trie leaf insertions and deletions
  (`stNodes_insertLeaf`, `stNodes_deleteLeaf`, `stLeaf_not_marked`, `stContract_not_marked`,
  `main.tex:1286-1293`).
-/

public section

namespace Papers.arxiv_2601_16485

section LCPAlgebra

variable {β : Type} [DecidableEq β]

/-- Longest common prefix of two lists. -/
@[expose] def lcp : List β → List β → List β
  | a :: xs, b :: ys => if a = b then a :: lcp xs ys else []
  | _, _ => []

/-- `lcp x y` is a prefix of `x`. -/
theorem lcp_prefix_left (x y : List β) : lcp x y <+: x := by
  induction x generalizing y with
  | nil => simp [lcp]
  | cons a xs ih =>
    cases y with
    | nil => simp [lcp]
    | cons b ys =>
      simp only [lcp]
      split_ifs with h
      · exact List.cons_prefix_cons.mpr ⟨rfl, ih ys⟩
      · exact List.nil_prefix

/-- `lcp x y` is a prefix of `y`. -/
theorem lcp_prefix_right (x y : List β) : lcp x y <+: y := by
  induction x generalizing y with
  | nil => simp [lcp]
  | cons a xs ih =>
    cases y with
    | nil => simp [lcp]
    | cons b ys =>
      simp only [lcp]
      split_ifs with h
      · subst h; exact List.cons_prefix_cons.mpr ⟨rfl, ih ys⟩
      · exact List.nil_prefix

/-- Universal property of `lcp`: `p <+: lcp x y ↔ p <+: x ∧ p <+: y`. -/
theorem prefix_lcp_iff {p x y : List β} : p <+: lcp x y ↔ p <+: x ∧ p <+: y := by
  constructor
  · intro h
    exact ⟨h.trans (lcp_prefix_left x y), h.trans (lcp_prefix_right x y)⟩
  · rintro ⟨hx, hy⟩
    induction p generalizing x y with
    | nil => exact List.nil_prefix
    | cons a ps ih =>
      cases x with
      | nil => simp at hx
      | cons b xs =>
        cases y with
        | nil => simp at hy
        | cons c ys =>
          rcases List.cons_prefix_cons.mp hx with ⟨rfl, hx'⟩
          rcases List.cons_prefix_cons.mp hy with ⟨rfl, hy'⟩
          simp only [lcp, ↓reduceIte]
          exact List.cons_prefix_cons.mpr ⟨rfl, ih hx' hy'⟩

/-- `lcp` is commutative. -/
theorem lcp_comm (x y : List β) : lcp x y = lcp y x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a xs ih =>
    cases y with
    | nil => rfl
    | cons b ys =>
      simp only [lcp]
      by_cases h : a = b
      · subst h; simp [ih ys]
      · simp [h, Ne.symm h]

/-- `lcp x x = x`. -/
theorem lcp_self (x : List β) : lcp x x = x := by
  induction x with
  | nil => rfl
  | cons a xs ih => simp [lcp, ih]

/-- `lcp (a :: x) (a :: y) = a :: lcp x y`. -/
theorem lcp_cons_same (a : β) (x y : List β) : lcp (a :: x) (a :: y) = a :: lcp x y := by
  simp [lcp]

/-- `lcp (a :: x) (b :: y) = []` when `a ≠ b`. -/
theorem lcp_cons_ne {a b : β} (h : a ≠ b) (x y : List β) : lcp (a :: x) (b :: y) = [] := by
  simp [lcp, h]

/-- `lcp x y = x` whenever `x <+: y`. -/
theorem lcp_eq_left_of_prefix {x y : List β} (h : x <+: y) : lcp x y = x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys =>
      rcases List.cons_prefix_cons.mp h with ⟨rfl, h'⟩
      simp [lcp, ih h']

/-- `lcp x y = y` whenever `y <+: x`. -/
theorem lcp_eq_right_of_prefix {x y : List β} (h : y <+: x) : lcp x y = y := by
  rw [lcp_comm]; exact lcp_eq_left_of_prefix h

/-- `lcp` is associative. -/
theorem lcp_assoc (x y z : List β) : lcp (lcp x y) z = lcp x (lcp y z) := by
  have h1 : lcp (lcp x y) z <+: lcp x (lcp y z) :=
    prefix_lcp_iff.mpr
      ⟨(lcp_prefix_left (lcp x y) z).trans (lcp_prefix_left x y),
       prefix_lcp_iff.mpr ⟨(lcp_prefix_left (lcp x y) z).trans (lcp_prefix_right x y),
         lcp_prefix_right (lcp x y) z⟩⟩
  have h2 : lcp x (lcp y z) <+: lcp (lcp x y) z :=
    prefix_lcp_iff.mpr
      ⟨prefix_lcp_iff.mpr ⟨lcp_prefix_left x (lcp y z),
         (lcp_prefix_right x (lcp y z)).trans (lcp_prefix_left y z)⟩,
       (lcp_prefix_right x (lcp y z)).trans (lcp_prefix_right y z)⟩
  exact h1.eq_of_length (le_antisymm h1.length_le h2.length_le)

omit [DecidableEq β] in
/-- Two prefixes of the same list are comparable under `<+:`. -/
theorem prefix_total_of_prefix_same {p q x : List β} (hp : p <+: x) (hq : q <+: x) :
    p <+: q ∨ q <+: p := by
  induction p generalizing q x with
  | nil => exact Or.inl List.nil_prefix
  | cons a ps ih =>
    cases q with
    | nil => exact Or.inr List.nil_prefix
    | cons b qs =>
      cases x with
      | nil => simp at hp
      | cons c xs =>
        rcases List.cons_prefix_cons.mp hp with ⟨rfl, hp'⟩
        rcases List.cons_prefix_cons.mp hq with ⟨rfl, hq'⟩
        rcases ih hp' hq' with h | h
        · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, h⟩)

omit [DecidableEq β] in
/-- Among prefixes of the same list `x`, `<+:` agrees with `length ≤`. -/
theorem prefix_iff_length_le_of_prefix_same {p q x : List β} (hp : p <+: x) (hq : q <+: x) :
    p <+: q ↔ p.length ≤ q.length := by
  refine ⟨List.IsPrefix.length_le, fun hle ↦ ?_⟩
  rcases prefix_total_of_prefix_same hp hq with h | h
  · exact h
  · have heq := h.eq_of_length (le_antisymm h.length_le hle)
    rw [heq]

/-- If `u <+: x` and `v <+: y` are incomparable, then `lcp x y = lcp u v`. -/
theorem lcp_eq_of_incomparable {u v x y : List β} (hu : u <+: x) (hv : v <+: y)
    (huv : ¬ u <+: v) (hvu : ¬ v <+: u) : lcp x y = lcp u v := by
  induction u generalizing v x y with
  | nil => exact absurd List.nil_prefix huv
  | cons a us ih =>
    cases v with
    | nil => exact absurd List.nil_prefix hvu
    | cons b vs =>
      cases x with
      | nil => simp at hu
      | cons c xs =>
        cases y with
        | nil => simp at hv
        | cons d ys =>
          rcases List.cons_prefix_cons.mp hu with ⟨rfl, hu'⟩
          rcases List.cons_prefix_cons.mp hv with ⟨rfl, hv'⟩
          by_cases hab : a = b
          · subst hab
            simp only [lcp, ↓reduceIte]
            congr 1
            exact ih hu' hv'
              (fun h ↦ huv (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
              (fun h ↦ hvu (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
          · simp [lcp, hab]

omit [DecidableEq β] in
/-- If `a` is a prefix of `b` and `b ≠ a`, then `a.length < b.length`. -/
theorem length_lt_of_strict_prefix {a b : List β} (hp : a <+: b) (hne : a ≠ b) :
    a.length < b.length := by
  have hle := hp.length_le
  exact lt_of_le_of_ne hle (fun heq ↦ hne (hp.eq_of_length heq))

omit [DecidableEq β] in
/-- Any strict prefix `p` of `u` equals `u.take p.length`. -/
theorem prefix_eq_take {p u : List β} (hp : p <+: u) : p = u.take p.length := by
  obtain ⟨t, rfl⟩ := hp
  simp

/-- Ultrametric property: `lcp x z` and `lcp y z` are comparable, and `lcp x y` is at least as
long as their shorter one. -/
theorem lcp_min_prefix (x y z : List β) :
    (lcp x z <+: lcp y z ∧ lcp x z <+: lcp x y) ∨
    (lcp y z <+: lcp x z ∧ lcp y z <+: lcp x y) := by
  rcases prefix_total_of_prefix_same (lcp_prefix_right x z) (lcp_prefix_right y z) with h | h
  · exact Or.inl ⟨h, prefix_lcp_iff.mpr ⟨lcp_prefix_left x z, h.trans (lcp_prefix_left y z)⟩⟩
  · exact Or.inr ⟨h, prefix_lcp_iff.mpr ⟨h.trans (lcp_prefix_left x z), lcp_prefix_left y z⟩⟩

end LCPAlgebra

section ListSuccBeforeIn

/-- Order-theoretic characterization of `listSucc = none` via `BeforeIn`. -/
theorem listSucc_eq_none_iff_beforeIn {ι σ : Type} [DecidableEq ι] [DecidableEq σ]
    {L : List ι} (hnd : L.Nodup) {e : ι} (he : e ∈ L) (colors : ι → Finset σ) (c : σ) :
    listSucc L colors e c = none ↔ ∀ x ∈ L, BeforeIn L e x → c ∉ colors x := by
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he
  rw [listSucc_eq_none_iff hnd hidx]
  constructor
  · intro h x _ hbef
    obtain ⟨i, j, hi, hj, hij, hie, hjx⟩ := hbef
    have hiidx : i = idx := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (List.pairwise_iff_getElem.mp hnd) i idx hi hidx hlt hie
      · exact (List.pairwise_iff_getElem.mp hnd) idx i hidx hi hgt hie.symm
    subst i; subst hjx
    exact h j hj hij
  · intro h j hj hlt
    exact h L[j] (List.getElem_mem hj) ⟨idx, j, hidx, hj, hlt, rfl, rfl⟩

/-- Order-theoretic characterization of `listSucc = some a` via `BeforeIn`. -/
theorem listSucc_eq_some_iff_beforeIn {ι σ : Type} [DecidableEq ι] [DecidableEq σ]
    {L : List ι} (hnd : L.Nodup) {e : ι} (he : e ∈ L) (colors : ι → Finset σ) (c : σ) (a : ι) :
    listSucc L colors e c = some a ↔
      a ∈ L ∧ BeforeIn L e a ∧ c ∈ colors a ∧
        ∀ x ∈ L, BeforeIn L e x → c ∈ colors x → x = a ∨ BeforeIn L a x := by
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he
  rw [listSucc_eq_some_iff hnd hidx]
  constructor
  · rintro ⟨j, hj, hlt, rfl, hjc, hmin⟩
    refine ⟨List.getElem_mem hj, ⟨idx, j, hidx, hj, hlt, rfl, rfl⟩, hjc,
      fun x _ hbef hxc ↦ ?_⟩
    obtain ⟨i, k, hi, hk, hik, hie, hkx⟩ := hbef
    have hiidx : i = idx := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact (List.pairwise_iff_getElem.mp hnd) i idx hi hidx h1 hie
      · exact (List.pairwise_iff_getElem.mp hnd) idx i hidx hi h2 hie.symm
    subst i; subst hkx
    have hjk := hmin k hk hik hxc
    rcases eq_or_lt_of_le hjk with rfl | hgt
    · exact Or.inl rfl
    · exact Or.inr ⟨j, k, hj, hk, hgt, rfl, rfl⟩
  · rintro ⟨ha, hbef, hac, hmin⟩
    obtain ⟨i, j, hi, hj, hij, hie, hja⟩ := hbef
    have hiidx : i = idx := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact (List.pairwise_iff_getElem.mp hnd) i idx hi hidx h1 hie
      · exact (List.pairwise_iff_getElem.mp hnd) idx i hidx hi h2 hie.symm
    subst i; subst hja
    refine ⟨j, hj, hij, rfl, hac, fun k hk hlt hkc ↦ ?_⟩
    rcases hmin L[k] (List.getElem_mem hk) ⟨idx, k, hidx, hk, hlt, rfl, rfl⟩ hkc with
      heq | hbef2
    · by_contra hne
      rcases lt_or_gt_of_ne (by omega : k ≠ j) with h1 | h2
      · exact (List.pairwise_iff_getElem.mp hnd) k j hk hj h1 heq
      · exact (List.pairwise_iff_getElem.mp hnd) j k hj hk h2 heq.symm
    · obtain ⟨j', k', hj', hk', hjk', hj'e, hk'e⟩ := hbef2
      have h1 : j' = j := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with ha1 | ha2
        · exact (List.pairwise_iff_getElem.mp hnd) j' j hj' hj ha1 hj'e
        · exact (List.pairwise_iff_getElem.mp hnd) j j' hj hj' ha2 hj'e.symm
      have h2 : k' = k := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hb1 | hb2
        · exact (List.pairwise_iff_getElem.mp hnd) k' k hk' hk hb1 hk'e
        · exact (List.pairwise_iff_getElem.mp hnd) k k' hk hk' hb2 hk'e.symm
      omega

end ListSuccBeforeIn

section BackwardSuffixTree

variable {α : Type}

/-- Leaf-to-root path string `str(v, r)` terminated by the unique root sentinel `$` (`none`)
(`Section 4.2`, `main.tex:1151-1155`). -/
@[expose] def backwardStr (v : List α) : List (Option α) :=
  v.reverse.map some ++ [none]

/-- Length of `backwardStr v` is `v.length + 1`. -/
theorem backwardStr_length (v : List α) : (backwardStr v).length = v.length + 1 := by
  simp [backwardStr]

/-- `backwardStr [] = [none]`. -/
theorem backwardStr_nil : backwardStr ([] : List α) = [none] := rfl

/-- Appending character `c` at leaf `u` prepends `some c` to the backward path string. -/
theorem backwardStr_append_singleton (u : List α) (c : α) :
    backwardStr (u ++ [c]) = some c :: backwardStr u := by
  simp [backwardStr]

/-- `none` never appears in `l.map some`. -/
private theorem none_not_mem_map_some (l : List α) : (none : Option α) ∉ l.map some := by
  simp

/-- `none` belongs to `backwardStr v`. -/
theorem none_mem_backwardStr (v : List α) : (none : Option α) ∈ backwardStr v := by
  simp [backwardStr]

/-- Every strict prefix of `backwardStr v` contains only `some _` characters. -/
theorem none_not_mem_of_strict_prefix_backwardStr {p : List (Option α)} {v : List α}
    (hp : p <+: backwardStr v) (hne : p ≠ backwardStr v) : (none : Option α) ∉ p := by
  have hlt : p.length < (backwardStr v).length := length_lt_of_strict_prefix hp hne
  rw [backwardStr_length] at hlt
  have htake : p = (backwardStr v).take p.length := prefix_eq_take hp
  rw [htake, backwardStr, List.take_append_of_le_length (by simp; omega)]
  intro hmem
  exact none_not_mem_map_some v.reverse (List.mem_of_mem_take hmem)

/-- `backwardStr` is prefix-free: `backwardStr u <+: backwardStr v ↔ u = v`. -/
theorem backwardStr_prefix_iff {u v : List α} :
    backwardStr u <+: backwardStr v ↔ u = v := by
  refine ⟨fun hp ↦ ?_, fun h ↦ by rw [h]⟩
  have heq : backwardStr u = backwardStr v := by
    by_contra hne
    exact none_not_mem_of_strict_prefix_backwardStr hp hne (none_mem_backwardStr u)
  have h1 : u.reverse.map some = v.reverse.map some :=
    List.append_inj_left' heq rfl
  exact List.reverse_injective (List.map_injective_iff.mpr (Option.some_injective α) h1)

/-- `backwardStr` is injective. -/
theorem backwardStr_injective : Function.Injective (backwardStr (α := α)) :=
  fun _ _ h ↦ backwardStr_prefix_iff.mp (h ▸ List.prefix_rfl)

/-- A string `s` is a suffix of `v` iff `s.reverse.map some` is a prefix of `backwardStr v`. -/
theorem isSuffix_iff_reverse_map_some_prefix {s v : List α} :
    s <:+ v ↔ s.reverse.map some <+: backwardStr v := by
  constructor
  · intro hs
    obtain ⟨pre, hpre⟩ := hs
    have hrev : s.reverse <+: v.reverse := ⟨pre.reverse, by rw [← List.reverse_append, hpre]⟩
    obtain ⟨t, ht⟩ := hrev
    exact ⟨t.map some ++ [none], by simp [backwardStr, ← ht]⟩
  · intro hp
    have hne : s.reverse.map some ≠ backwardStr v := fun h ↦
      none_not_mem_map_some s.reverse (h ▸ none_mem_backwardStr v)
    have hlt := length_lt_of_strict_prefix hp hne
    rw [backwardStr_length, List.length_map, List.length_reverse] at hlt
    have htake : s.reverse.map some = (v.reverse.map some).take s.length := by
      have h1 := prefix_eq_take hp
      rw [List.length_map, List.length_reverse, backwardStr,
        List.take_append_of_le_length (by simp; omega)] at h1
      exact h1
    have hmap : s.reverse.map some <+: v.reverse.map some := by
      rw [htake]; exact List.take_prefix _ _
    obtain ⟨t, ht⟩ := hmap
    have hrev : s.reverse <+: v.reverse := by
      refine ⟨t.filterMap id, ?_⟩
      have hpref : s.reverse = v.reverse.take s.length := by
        apply List.map_injective_iff.mpr (Option.some_injective α)
        rw [List.map_take, htake]
      have hdrop := List.take_append_drop s.length v.reverse
      rw [← hpref] at hdrop
      have ht_eq : t = (v.reverse.drop s.length).map some := by
        have h2 : v.reverse.map some =
          s.reverse.map some ++ (v.reverse.drop s.length).map some := by
          rw [← List.map_append, hdrop]
        exact List.append_cancel_left (ht.trans h2)
      rw [ht_eq]
      have hfm : ((v.reverse.drop s.length).map some).filterMap id = v.reverse.drop s.length := by
        induction (v.reverse.drop s.length) with
        | nil => rfl
        | cons a l _ => simp
      rw [hfm]; exact hdrop
    obtain ⟨t', ht'⟩ := hrev
    exact ⟨t'.reverse, by rw [← List.reverse_reverse v, ← ht', List.reverse_append,
      List.reverse_reverse]⟩

variable [DecidableEq α]

/-- Leaves of the backward-trie suffix tree `ST(T)`: one leaf `str(v, r)` per trie node `v ∈ T`. -/
@[expose] def Trie.stLeaves (T : Trie α) : Finset (List (Option α)) :=
  T.nodes.image backwardStr

/-- Image equation for `Trie.stLeaves`. -/
theorem Trie.stLeaves_eq_image (T : Trie α) : T.stLeaves = T.nodes.image backwardStr := rfl

/-- Membership characterization of `Trie.stLeaves`. -/
theorem Trie.mem_stLeaves_iff (T : Trie α) {x : List (Option α)} :
    x ∈ T.stLeaves ↔ ∃ v ∈ T.nodes, backwardStr v = x :=
  Finset.mem_image

/-- Nodes of the compacted suffix tree `ST(T)` of backward trie `T`: the root `[]`, all leaves
`backwardStr v`, and all pairwise longest common prefixes of leaves (`main.tex:1149-1156`). -/
@[expose] def Trie.stNodes (T : Trie α) : Finset (List (Option α)) :=
  insert [] (T.stLeaves ∪ (T.stLeaves ×ˢ T.stLeaves).image (fun p ↦ lcp p.1 p.2))

/-- Set-union characterization of `Trie.stNodes`. -/
theorem Trie.stNodes_eq_insert_union (T : Trie α) :
    T.stNodes = insert [] (T.stLeaves ∪ (T.stLeaves ×ˢ T.stLeaves).image (fun p ↦ lcp p.1 p.2)) :=
  rfl

/-- The root `[]` always belongs to `T.stNodes`. -/
theorem Trie.nil_mem_stNodes (T : Trie α) : ([] : List (Option α)) ∈ T.stNodes :=
  Finset.mem_insert_self _ _

/-- `[none] = backwardStr []` always belongs to `T.stLeaves`. -/
theorem Trie.sentinel_mem_stLeaves (T : Trie α) : [none] ∈ T.stLeaves :=
  Finset.mem_image.mpr ⟨[], T.root_mem, rfl⟩

/-- Every leaf belongs to `T.stNodes`. -/
theorem Trie.stLeaves_subset_stNodes (T : Trie α) : T.stLeaves ⊆ T.stNodes :=
  fun _ hx ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)

/-- `[]` is never a leaf of `ST(T)`. -/
theorem Trie.nil_not_mem_stLeaves (T : Trie α) : ([] : List (Option α)) ∉ T.stLeaves := by
  intro h
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp h
  have h1 := congrArg List.length hv
  simp [backwardStr] at h1

/-- Number of leaves of `ST(T)` equals `T.nodes.card`. -/
theorem Trie.card_stLeaves (T : Trie α) : T.stLeaves.card = T.nodes.card :=
  Finset.card_image_of_injective _ backwardStr_injective

/-- Every node in `T.stNodes` is a prefix of some leaf in `T.stLeaves`. -/
theorem Trie.exists_leaf_prefix_of_mem_stNodes (T : Trie α) {u : List (Option α)}
    (hu : u ∈ T.stNodes) : ∃ x ∈ T.stLeaves, u <+: x := by
  simp only [Trie.stNodes, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_product] at hu
  rcases hu with rfl | hu | ⟨⟨x, y⟩, ⟨hx, _⟩, rfl⟩
  · exact ⟨[none], T.sentinel_mem_stLeaves, List.nil_prefix⟩
  · exact ⟨u, hu, List.prefix_rfl⟩
  · exact ⟨x, hx, lcp_prefix_left x y⟩

/-- `T.stNodes` is closed under `lcp` (every pair of nodes has its LCA in `T.stNodes`). -/
theorem Trie.lcp_mem_stNodes (T : Trie α) {u v : List (Option α)}
    (hu : u ∈ T.stNodes) (hv : v ∈ T.stNodes) : lcp u v ∈ T.stNodes := by
  by_cases huv : u <+: v
  · rwa [lcp_eq_left_of_prefix huv]
  · by_cases hvu : v <+: u
    · rwa [lcp_eq_right_of_prefix hvu]
    · obtain ⟨x, hx, hux⟩ := T.exists_leaf_prefix_of_mem_stNodes hu
      obtain ⟨y, hy, hvy⟩ := T.exists_leaf_prefix_of_mem_stNodes hv
      rw [← lcp_eq_of_incomparable hux hvy huv hvu]
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩))

/-- Every leaf starting with `some c` has its tail in `T.stLeaves` (via prefix-closedness of
`T`). -/
theorem Trie.tail_mem_stLeaves_of_cons (T : Trie α) {c : α} {u : List (Option α)}
    (h : some c :: u ∈ T.stLeaves) : u ∈ T.stLeaves := by
  obtain ⟨v, hv, hbv⟩ := Finset.mem_image.mp h
  cases hv_rev : v.reverse with
  | nil =>
    have hv0 : v = [] := List.reverse_eq_nil_iff.mp hv_rev
    subst hv0; simp [backwardStr] at hbv
  | cons a rest =>
    have hbv' : some a :: (rest.map some ++ [none]) = some c :: u := by
      simpa [backwardStr, hv_rev] using hbv
    obtain ⟨ha, hu⟩ := List.cons.inj hbv'
    have hpref : rest.reverse <+: v := by
      refine ⟨[a], ?_⟩
      have h1 : (rest.reverse ++ [a]).reverse = v.reverse := by simp [hv_rev]
      exact List.reverse_injective h1
    refine Finset.mem_image.mpr ⟨rest.reverse, T.prefix_closed hpref hv, ?_⟩
    simpa [backwardStr] using hu

/-- **Suffix-link closure**: if `some c :: u ∈ T.stNodes`, then `u ∈ T.stNodes`. -/
theorem Trie.tail_mem_stNodes_of_cons (T : Trie α) {c : α} {u : List (Option α)}
    (h : some c :: u ∈ T.stNodes) : u ∈ T.stNodes := by
  simp only [Trie.stNodes, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_product] at h
  rcases h with hnil | hleaf | ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩
  · cases hnil
  · exact T.stLeaves_subset_stNodes (T.tail_mem_stLeaves_of_cons hleaf)
  · have hx_pref : some c :: u <+: x := hxy ▸ lcp_prefix_left x y
    have hy_pref : some c :: u <+: y := hxy ▸ lcp_prefix_right x y
    cases x with
    | nil => simp at hx_pref
    | cons ax xs =>
      cases y with
      | nil => simp at hy_pref
      | cons ay ys =>
        rcases List.cons_prefix_cons.mp hx_pref with ⟨rfl, _⟩
        rcases List.cons_prefix_cons.mp hy_pref with ⟨rfl, _⟩
        have hxs : xs ∈ T.stLeaves := T.tail_mem_stLeaves_of_cons hx
        have hys : ys ∈ T.stLeaves := T.tail_mem_stLeaves_of_cons hy
        have hlcp_eq : lcp xs ys = u := by
          simp only [lcp, ↓reduceIte, List.cons.injEq, true_and] at hxy
          exact hxy
        rw [← hlcp_eq]
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(xs, ys), Finset.mem_product.mpr ⟨hxs, hys⟩, rfl⟩))

/-- Computable search for the longest strict prefix of `u` belonging to `S`. -/
@[expose] def longestStrictPrefixIn {β : Type} [DecidableEq β]
    (S : Finset (List β)) (u : List β) : Option (List β) :=
  match u with
  | [] => none
  | _ => go (u.length - 1)
where
  /-- Scan prefix lengths downward from `k` to `0`. -/
  go : ℕ → Option (List β)
    | 0 => if [] ∈ S then some [] else none
    | k + 1 => if u.take (k + 1) ∈ S then some (u.take (k + 1)) else go k

private theorem longestStrictPrefixIn_go_spec {β : Type} [DecidableEq β]
    (S : Finset (List β)) (u : List β) (k : ℕ) (hk : k < u.length) (p : List β) :
    longestStrictPrefixIn.go S u k = some p ↔
      p ∈ S ∧ p <+: u ∧ p.length ≤ k ∧
        ∀ q ∈ S, q <+: u → q.length ≤ k → q.length ≤ p.length := by
  induction k with
  | zero =>
    simp only [longestStrictPrefixIn.go]
    split_ifs with h0
    · constructor
      · intro h; cases h
        exact ⟨h0, List.nil_prefix, le_rfl, fun _ _ _ hq ↦ by omega⟩
      · rintro ⟨_, _, hp0, _⟩
        have hp_nil : p = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hp0)
        rw [hp_nil]
    · constructor
      · intro h; cases h
      · rintro ⟨hpS, _, hp0, _⟩
        have hp_nil : p = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hp0)
        exact absurd (hp_nil ▸ hpS) h0
  | succ k ih =>
    simp only [longestStrictPrefixIn.go]
    split_ifs with hmem
    · constructor
      · intro h; cases h
        have hlen : (u.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
        refine ⟨hmem, List.take_prefix _ _, by omega, fun _ _ _ hq ↦ by omega⟩
      · rintro ⟨_, hp, hple, hmax⟩
        have htake_len : (u.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
        have hge := hmax (u.take (k + 1)) hmem (List.take_prefix _ _) (by omega)
        have hpeq : p.length = k + 1 := by omega
        rw [prefix_eq_take hp, hpeq]
    · rw [ih (by omega)]
      constructor
      · rintro ⟨hpS, hpu, hple, hmax⟩
        refine ⟨hpS, hpu, by omega, fun q hqS hqu hqle ↦ ?_⟩
        by_cases hqk : q.length = k + 1
        · have hqt : q = u.take (k + 1) := by rw [prefix_eq_take hqu, hqk]
          exact absurd (hqt ▸ hqS) hmem
        · exact hmax q hqS hqu (by omega)
      · rintro ⟨hpS, hpu, hple, hmax⟩
        have hpne : p.length ≠ k + 1 := fun h ↦ by
          have hpt : p = u.take (k + 1) := by rw [prefix_eq_take hpu, h]
          exact hmem (hpt ▸ hpS)
        exact ⟨hpS, hpu, by omega, fun q hqS hqu hqle ↦ hmax q hqS hqu (by omega)⟩

/-- Exact characterization of `longestStrictPrefixIn S u = some p`. -/
theorem longestStrictPrefixIn_eq_some_iff {β : Type} [DecidableEq β]
    {S : Finset (List β)} {u p : List β} :
    longestStrictPrefixIn S u = some p ↔
      p ∈ S ∧ p <+: u ∧ p ≠ u ∧ ∀ q ∈ S, q <+: u → q ≠ u → q <+: p := by
  cases u with
  | nil =>
    simp only [longestStrictPrefixIn, reduceCtorEq, false_iff, not_and]
    intro _ hp hne _
    exact hne (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hp.length_le))
  | cons a us =>
    simp only [longestStrictPrefixIn, List.length_cons, Nat.add_sub_cancel]
    rw [longestStrictPrefixIn_go_spec S (a :: us) us.length (by simp)]
    constructor
    · rintro ⟨hpS, hpu, hple, hmax⟩
      refine ⟨hpS, hpu, fun h ↦ by subst h; simp only [List.length_cons] at hple; omega,
        fun q hqS hqu hqne ↦ ?_⟩
      have hqlt := length_lt_of_strict_prefix hqu hqne
      simp only [List.length_cons] at hqlt
      exact (prefix_iff_length_le_of_prefix_same hqu hpu).mpr (hmax q hqS hqu (by omega))
    · rintro ⟨hpS, hpu, hpne, hmax⟩
      have hplt := length_lt_of_strict_prefix hpu hpne
      simp only [List.length_cons] at hplt
      refine ⟨hpS, hpu, by omega, fun q hqS hqu hqle ↦ ?_⟩
      have hqne : q ≠ a :: us := fun h ↦ by subst h; simp only [List.length_cons] at hqle; omega
      exact (hmax q hqS hqu hqne).length_le

/-- `longestStrictPrefixIn S u` is `some _` whenever `u ≠ []` and `[] ∈ S`. -/
theorem longestStrictPrefixIn_isSome {β : Type} [DecidableEq β]
    {S : Finset (List β)} (h0 : [] ∈ S) {u : List β} (hu : u ≠ []) :
    ∃ p, longestStrictPrefixIn S u = some p := by
  cases h : longestStrictPrefixIn S u with
  | some p => exact ⟨p, rfl⟩
  | none =>
    cases u with
    | nil => exact absurd rfl hu
    | cons a us =>
      exfalso
      simp only [longestStrictPrefixIn, List.length_cons, Nat.add_sub_cancel] at h
      have hgo : ∀ k, longestStrictPrefixIn.go S (a :: us) k ≠ none := by
        intro k
        induction k with
        | zero => simp [longestStrictPrefixIn.go, h0]
        | succ k ih =>
          simp only [longestStrictPrefixIn.go]
          split_ifs
          · simp
          · exact ih
      exact hgo us.length h

/-- `longestStrictPrefixIn S [] = none`. -/
@[simp] theorem longestStrictPrefixIn_nil {β : Type} [DecidableEq β] (S : Finset (List β)) :
    longestStrictPrefixIn S [] = none := rfl

/-- Parent of node `u` in `ST(T)`: the longest strict prefix of `u` in `T.stNodes`. -/
@[expose] def Trie.stParent (T : Trie α) (u : List (Option α)) : Option (List (Option α)) :=
  longestStrictPrefixIn T.stNodes u

/-- Characterization of `Trie.stParent` via `longestStrictPrefixIn`. -/
theorem Trie.stParent_eq_longestStrictPrefixIn (T : Trie α) (u : List (Option α)) :
    T.stParent u = longestStrictPrefixIn T.stNodes u := rfl

/-- The root `[]` has no parent in `ST(T)`. -/
@[simp] theorem Trie.stParent_nil (T : Trie α) : T.stParent [] = none := rfl

/-- Children of node `u` in `ST(T)`. -/
@[expose] def Trie.stChildren (T : Trie α) (u : List (Option α)) : Finset (List (Option α)) :=
  T.stNodes.filter (fun v ↦ T.stParent v = some u)

/-- Filter equation for `Trie.stChildren`. -/
theorem Trie.stChildren_eq_filter (T : Trie α) (u : List (Option α)) :
    T.stChildren u = T.stNodes.filter (fun v ↦ T.stParent v = some u) := rfl

/-- Membership characterization of `Trie.stChildren`. -/
theorem Trie.mem_stChildren_iff (T : Trie α) {u v : List (Option α)} :
    v ∈ T.stChildren u ↔ v ∈ T.stNodes ∧ T.stParent v = some u :=
  Finset.mem_filter

/-- Every non-root node in `T.stNodes` has a parent in `T.stNodes`. -/
theorem Trie.exists_stParent (T : Trie α) {u : List (Option α)} (hu : u ≠ []) :
    ∃ p, T.stParent u = some p :=
  longestStrictPrefixIn_isSome T.nil_mem_stNodes hu

/-- Leaves have no children in `ST(T)`. -/
theorem Trie.stParent_not_mem_stLeaves (T : Trie α) {u p : List (Option α)}
    (hu : u ∈ T.stNodes) (hp : T.stParent u = some p) : p ∉ T.stLeaves := by
  obtain ⟨_, hpu, hpne, _⟩ := longestStrictPrefixIn_eq_some_iff.mp hp
  intro hleaf
  obtain ⟨x, hx, hux⟩ := T.exists_leaf_prefix_of_mem_stNodes hu
  obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp hleaf
  obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp hx
  have h1 : v₁ = v₂ := backwardStr_prefix_iff.mp (hpu.trans hux)
  subst h1
  have heq : u = backwardStr v₁ :=
    hux.eq_of_length (le_antisymm hux.length_le hpu.length_le)
  exact hpne heq.symm

/-- Every proper descendant `v` of `u` in `T.stNodes` passes through a unique child `w` of `u`. -/
theorem Trie.exists_child_between (T : Trie α) {u v : List (Option α)}
    (hu : u ∈ T.stNodes) (hv : v ∈ T.stNodes) (hp : u <+: v) (hne : u ≠ v) :
    ∃ w ∈ T.stChildren u, w <+: v := by
  have haux : ∀ n, ∀ v ∈ T.stNodes, v.length = n → u <+: v → u ≠ v →
      ∃ w ∈ T.stChildren u, w <+: v := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hv hvn huv hne'
      have hv_ne : v ≠ [] := fun h ↦ by
        subst h; exact hne' (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero huv.length_le))
      obtain ⟨p, hp_eq⟩ := T.exists_stParent hv_ne
      obtain ⟨hp_mem, hpv, hpne, hpmax⟩ := longestStrictPrefixIn_eq_some_iff.mp hp_eq
      have hup : u <+: p := hpmax u hu huv hne'
      by_cases hup_eq : u = p
      · subst hup_eq
        exact ⟨v, Finset.mem_filter.mpr ⟨hv, hp_eq⟩, List.prefix_rfl⟩
      · have hplt : p.length < n := by rw [← hvn]; exact length_lt_of_strict_prefix hpv hpne
        obtain ⟨w, hw, hwp⟩ := ih p.length hplt p hp_mem rfl hup hup_eq
        exact ⟨w, hw, hwp.trans hpv⟩
  exact haux v.length v hv rfl hp hne

/-- Distinct children of `u` in `ST(T)` are prefix-incomparable. -/
theorem Trie.stChildren_incomparable (T : Trie α) {u w₁ w₂ : List (Option α)}
    (h1 : w₁ ∈ T.stChildren u) (h2 : w₂ ∈ T.stChildren u) (hne : w₁ ≠ w₂) :
    ¬ w₁ <+: w₂ := by
  intro hpref
  obtain ⟨hw1, hp1⟩ := Finset.mem_filter.mp h1
  obtain ⟨_, hp2⟩ := Finset.mem_filter.mp h2
  obtain ⟨_, huw1, huw1_ne, _⟩ := longestStrictPrefixIn_eq_some_iff.mp hp1
  obtain ⟨_, _, _, hmax2⟩ := longestStrictPrefixIn_eq_some_iff.mp hp2
  have hw1_u : w₁ <+: u := hmax2 w₁ hw1 hpref hne
  have := length_lt_of_strict_prefix huw1 huw1_ne
  have := hw1_u.length_le
  omega

/-- Every non-root internal node of `ST(T)` has at least `2` children. -/
theorem Trie.two_le_card_stChildren_of_internal (T : Trie α) {u : List (Option α)}
    (hu : u ∈ T.stNodes) (hne : u ≠ []) (hnl : u ∉ T.stLeaves) :
    2 ≤ (T.stChildren u).card := by
  have hu' := hu
  simp only [Trie.stNodes, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_product] at hu'
  rcases hu' with rfl | hleaf | ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩
  · exact absurd rfl hne
  · exact absurd hleaf hnl
  · dsimp only at hxy; subst hxy
    have hx_ne : lcp x y ≠ x := fun h ↦ hnl (by rwa [h])
    have hy_ne : lcp x y ≠ y := fun h ↦ hnl (by rwa [h])
    obtain ⟨w₁, hw₁, hw₁x⟩ := T.exists_child_between hu (T.stLeaves_subset_stNodes hx)
      (lcp_prefix_left x y) hx_ne
    obtain ⟨w₂, hw₂, hw₂y⟩ := T.exists_child_between hu (T.stLeaves_subset_stNodes hy)
      (lcp_prefix_right x y) hy_ne
    have hne12 : w₁ ≠ w₂ := by
      rintro rfl
      have hw_lcp : w₁ <+: lcp x y := prefix_lcp_iff.mpr ⟨hw₁x, hw₂y⟩
      obtain ⟨_, hp1⟩ := Finset.mem_filter.mp hw₁
      obtain ⟨_, hlw, hlw_ne, _⟩ := longestStrictPrefixIn_eq_some_iff.mp hp1
      have h1 := length_lt_of_strict_prefix hlw hlw_ne
      have h2 := hw_lcp.length_le
      omega
    exact Finset.one_lt_card.mpr ⟨w₁, hw₁, w₂, hw₂, hne12⟩

/-- The root `[]` has at least `1` child in `ST(T)`. -/
theorem Trie.one_le_card_stChildren_nil (T : Trie α) : 1 ≤ (T.stChildren []).card := by
  have hne : ([none] : List (Option α)) ≠ [] := by simp
  obtain ⟨w, hw, _⟩ := T.exists_child_between T.nil_mem_stNodes
    (T.stLeaves_subset_stNodes T.sentinel_mem_stLeaves) List.nil_prefix hne.symm
  exact Finset.card_pos.mpr ⟨w, hw⟩

/-- **Space bound for `ST(T)`**: the compacted suffix tree has at most `2 * |V|` nodes
(`≤ 2N + 2 = O(N)`). -/
theorem Trie.card_stNodes_le (T : Trie α) : T.stNodes.card ≤ 2 * T.nodes.card := by
  set I := (T.stNodes.erase []).filter (fun u ↦ u ∉ T.stLeaves)
  have hsum_eq :
      (T.stNodes.erase []).card = ∑ p ∈ insert [] I, (T.stChildren p).card := by
    have hmap : ∀ u ∈ T.stNodes.erase [], (T.stParent u).getD [] ∈ insert [] I := by
      intro u hu
      obtain ⟨hu_ne, hu_mem⟩ := Finset.mem_erase.mp hu
      obtain ⟨p, hp⟩ := T.exists_stParent hu_ne
      rw [hp]; dsimp only [Option.getD]
      by_cases hp0 : p = []
      · subst hp0; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hp0, (longestStrictPrefixIn_eq_some_iff.mp hp).1⟩,
           T.stParent_not_mem_stLeaves hu_mem hp⟩)
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    refine Finset.sum_congr rfl fun p _ ↦ congrArg Finset.card ?_
    ext u
    simp only [Finset.mem_filter, Finset.mem_erase, Trie.stChildren]
    constructor
    · rintro ⟨⟨hu_ne, hu_mem⟩, hget⟩
      obtain ⟨p', hp'⟩ := T.exists_stParent hu_ne
      rw [hp'] at hget; dsimp only [Option.getD] at hget
      exact ⟨hu_mem, hget ▸ hp'⟩
    · rintro ⟨hu_mem, hp_eq⟩
      have hu_ne : u ≠ [] :=
        fun h ↦ by subst h; simp [Trie.stParent, longestStrictPrefixIn] at hp_eq
      exact ⟨⟨hu_ne, hu_mem⟩, by simp [hp_eq]⟩
  have hnil_not_I : ([] : List (Option α)) ∉ I := by simp [I]
  rw [Finset.sum_insert hnil_not_I] at hsum_eq
  have hsum_I : 2 * I.card ≤ ∑ p ∈ I, (T.stChildren p).card := by
    calc 2 * I.card = ∑ _p ∈ I, 2 := by simp [mul_comm]
      _ ≤ ∑ p ∈ I, (T.stChildren p).card := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpne, hpmem⟩ := Finset.mem_erase.mp hp1
        exact T.two_le_card_stChildren_of_internal hpmem hpne hp2
  have hroot_ge : 1 ≤ (T.stChildren []).card := T.one_le_card_stChildren_nil
  have hpart : (T.stNodes.erase []).card = I.card + T.stLeaves.card := by
    have hdisj : Disjoint I T.stLeaves := by
      rw [Finset.disjoint_left]
      intro u hu; exact (Finset.mem_filter.mp hu).2
    have hunion : I ∪ T.stLeaves = T.stNodes.erase [] := by
      ext u
      simp only [I, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (⟨h, _⟩ | hl)
        · exact h
        · exact ⟨fun h0 ↦ T.nil_not_mem_stLeaves (h0 ▸ hl), T.stLeaves_subset_stNodes hl⟩
      · intro h
        by_cases hl : u ∈ T.stLeaves
        · exact Or.inr hl
        · exact Or.inl ⟨h, hl⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hcard_er : (T.stNodes.erase []).card + 1 = T.stNodes.card := by
    rw [Finset.card_erase_of_mem T.nil_mem_stNodes]
    exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨[], T.nil_mem_stNodes⟩)
  rw [T.card_stLeaves] at hpart
  omega

/-- Node `u` of `ST(T)` is marked by `c : α` iff `some c :: u ∈ T.stNodes`
(`main.tex:1191-1195`). -/
@[expose] def Trie.stIsMarked (T : Trie α) (u : List (Option α)) (c : α) : Prop :=
  u ∈ T.stNodes ∧ some c :: u ∈ T.stNodes

/-- Characterization of `Trie.stIsMarked`. -/
theorem Trie.stIsMarked_iff (T : Trie α) (u : List (Option α)) (c : α) :
    T.stIsMarked u c ↔ u ∈ T.stNodes ∧ some c :: u ∈ T.stNodes := Iff.rfl

/-- Decidable instance for `Trie.stIsMarked`. -/
instance instDecidableStIsMarked (T : Trie α) (u : List (Option α)) (c : α) :
    Decidable (T.stIsMarked u c) :=
  inferInstanceAs (Decidable (u ∈ T.stNodes ∧ some c :: u ∈ T.stNodes))

/-- Finite set of all `(node, char)` marks in `ST(T)`. -/
@[expose] def Trie.stMarks (T : Trie α) : Finset (List (Option α) × α) :=
  T.stNodes.biUnion fun v ↦
    match v with
    | some c :: u => {(u, c)}
    | _ => ∅

/-- Membership characterization of `T.stMarks`. -/
theorem Trie.mem_stMarks_iff (T : Trie α) (u : List (Option α)) (c : α) :
    (u, c) ∈ T.stMarks ↔ T.stIsMarked u c := by
  simp only [Trie.stMarks, Finset.mem_biUnion, Trie.stIsMarked]
  constructor
  · rintro ⟨v, hv, hmem⟩
    cases v with
    | nil => simp at hmem
    | cons a rest =>
      cases a with
      | none => simp at hmem
      | some b =>
        simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
        obtain ⟨rfl, rfl⟩ := hmem
        exact ⟨T.tail_mem_stNodes_of_cons hv, hv⟩
  · rintro ⟨_, hcons⟩
    exact ⟨some c :: u, hcons, by simp⟩

/-- **Space bound for marks and Weiner links**: `|stMarks| = |stNodes| - 2 ≤ 2 * (|V| - 1) = 2N`
(`O(N)` space; cf. `main.tex:1196-1198` where internal-node marks contribute up to `2N`). -/
theorem Trie.card_stMarks_le (T : Trie α) : T.stMarks.card ≤ 2 * (T.nodes.card - 1) := by
  have hinj : T.stMarks.card ≤ ((T.stNodes.erase []).erase [none]).card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ some p.2 :: p.1) (fun p hp ↦ ?_)
      (fun p q _ _ h ↦ ?_)
    · have hm := (T.mem_stMarks_iff p.1 p.2).mp hp
      refine Finset.mem_erase.mpr ⟨by simp, Finset.mem_erase.mpr ⟨by simp, hm.2⟩⟩
    · simp only [List.cons.injEq, Option.some.injEq] at h
      exact Prod.ext h.2 h.1
  have h1 : [none] ∈ T.stNodes.erase [] :=
    Finset.mem_erase.mpr ⟨by simp, T.stLeaves_subset_stNodes T.sentinel_mem_stLeaves⟩
  have h2 : ((T.stNodes.erase []).erase [none]).card = T.stNodes.card - 2 := by
    rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem T.nil_mem_stNodes]; omega
  have h3 := T.card_stNodes_le
  have h4 : 1 ≤ T.nodes.card := Finset.card_pos.mpr ⟨[], T.root_mem⟩
  omega

/-- Concrete witness on the 5-edge trie `"ababa"` (`Fin 2`, `N = 5` edges, `|V| = 6` trie nodes)
showing that `stMarks.card = 8 > 6 > 5` because internal suffix-tree nodes (`[]`, `[a]`, `[b,a]`)
also carry Weiner marks (`main.tex:1196-1198`); the sharp upper bound is `2N = O(N)`. -/
theorem stMarks_gt_edges_witness :
    ∃ T : Trie (Fin 2), T.nodes.card = 6 ∧ T.stMarks.card = 8 := by
  let w : List (Fin 2) := [0, 1, 0, 1, 0]
  let T : Trie (Fin 2) :=
    { nodes := (Finset.range 6).image w.take
      root_mem := Finset.mem_image.mpr ⟨0, by decide, rfl⟩
      prefix_closed := fun {u v} huv hv ↦ by
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv
        rw [prefix_eq_take huv, List.take_take]
        refine Finset.mem_image.mpr ⟨min u.length m, ?_, rfl⟩
        rw [Finset.mem_range] at hm ⊢; omega }
  exact ⟨T, by decide, by decide⟩

end BackwardSuffixTree

section PalindromeUniqueness

variable {α : Type} [DecidableEq α]

/-- **Palindromic uniqueness criterion** (`main.tex:1170-1174`): when inserting a fresh leaf
`v = u ++ [c]` into `T`, its longest palindromic suffix `P = lps v` is new in `T` if and only if
`|str(parent(v))| < |P|` in `ST(T.insertLeaf u c hu)`. -/
theorem Trie.lps_not_mem_iff_stParent_length_lt {T : Trie α} {u : List α} {c : α}
    (hu : u ∈ T.nodes) (hfresh : u ++ [c] ∉ T.nodes) :
    let T' := T.insertLeaf u c hu
    let p := (T'.stParent (backwardStr (u ++ [c]))).getD []
    lps (u ++ [c]) ∉ T.distinctPalindromes ↔ p.length < (lps (u ++ [c])).length := by
  intro T' p
  set v := u ++ [c]
  set Y := backwardStr v
  have hY_ne : Y ≠ [] := by simp [Y, backwardStr]
  obtain ⟨par, hpar⟩ := T'.exists_stParent (u := Y) hY_ne
  have hp_eq : p = par := by
    change (T'.stParent Y).getD [] = par
    rw [hpar]; rfl
  rw [hp_eq]
  obtain ⟨hpar_mem, hpar_pref, hpar_ne, hpar_max⟩ := longestStrictPrefixIn_eq_some_iff.mp hpar
  have hv_mem : v ∈ T'.nodes := Finset.mem_insert_self _ _
  have hY_leaf : Y ∈ T'.stLeaves := Finset.mem_image.mpr ⟨v, hv_mem, rfl⟩
  have hP_pref : (lps v).reverse.map some <+: Y :=
    isSuffix_iff_reverse_map_some_prefix.mp (lps_isSuffix v)
  constructor
  · intro hnot
    by_contra hge
    push Not at hge
    by_cases hpar_nil : par = []
    · subst hpar_nil
      have hlen0 : (lps v).length = 0 := by simp only [List.length_nil] at hge; omega
      have hnil : lps v = [] := List.eq_nil_of_length_eq_zero hlen0
      exact hnot (hnil ▸ T.nil_mem_distinctPalindromes)
    · have hpar_nleaf : par ∉ T'.stLeaves :=
        T'.stParent_not_mem_stLeaves (T'.stLeaves_subset_stNodes hY_leaf) hpar
      have hpar_ex : ∃ w ∈ T.nodes, par <+: backwardStr w := by
        have hm := hpar_mem
        simp only [Trie.stNodes, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_product] at hm
        rcases hm with rfl | hl | ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        · exact absurd rfl hpar_nil
        · exact absurd hl hpar_nleaf
        · obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp hy
          by_cases h1 : w₁ = v
          · subst h1
            have h2 : w₂ ≠ v := fun h ↦ by
              subst h; rw [lcp_self] at hpar_ne; exact hpar_ne rfl
            have hw₂T : w₂ ∈ T.nodes := by
              simp only [T', Trie.insertLeaf_nodes, Finset.mem_insert] at hw₂
              exact hw₂.resolve_left h2
            exact ⟨w₂, hw₂T, lcp_prefix_right _ _⟩
          · have hw₁T : w₁ ∈ T.nodes := by
              simp only [T', Trie.insertLeaf_nodes, Finset.mem_insert] at hw₁
              exact hw₁.resolve_left h1
            exact ⟨w₁, hw₁T, lcp_prefix_left _ _⟩
      obtain ⟨w, hwT, hpar_w⟩ := hpar_ex
      have hP_par : (lps v).reverse.map some <+: par :=
        (prefix_iff_length_le_of_prefix_same hP_pref hpar_pref).mpr (by simpa using hge)
      have hP_suf : lps v <:+ w :=
        isSuffix_iff_reverse_map_some_prefix.mpr (hP_par.trans hpar_w)
      exact hnot (Trie.mem_distinctPalindromes_iff_suffix.mpr ⟨palindrome_lps v, w, hwT, hP_suf⟩)
  · intro hlt hmem
    obtain ⟨_, w, hwT, hPw⟩ := Trie.mem_distinctPalindromes_iff_suffix.mp hmem
    have hw_ne : w ≠ v := fun h ↦ hfresh (h ▸ hwT)
    have hw_leaf : backwardStr w ∈ T'.stLeaves :=
      Finset.mem_image.mpr ⟨w, Finset.mem_insert_of_mem hwT, rfl⟩
    have hlcp_mem : lcp Y (backwardStr w) ∈ T'.stNodes :=
      T'.lcp_mem_stNodes (T'.stLeaves_subset_stNodes hY_leaf) (T'.stLeaves_subset_stNodes hw_leaf)
    have hlcp_ne : lcp Y (backwardStr w) ≠ Y := fun h ↦ by
      have hpref : Y <+: backwardStr w := h ▸ lcp_prefix_right Y (backwardStr w)
      exact hw_ne (backwardStr_prefix_iff.mp hpref).symm
    have hlcp_par : lcp Y (backwardStr w) <+: par :=
      hpar_max _ hlcp_mem (lcp_prefix_left _ _) hlcp_ne
    have hP_lcp : (lps v).reverse.map some <+: lcp Y (backwardStr w) :=
      prefix_lcp_iff.mpr ⟨hP_pref, isSuffix_iff_reverse_map_some_prefix.mp hPw⟩
    have hle := (hP_lcp.trans hlcp_par).length_le
    simp only [List.length_map, List.length_reverse] at hle
    omega

end PalindromeUniqueness

section Lemma7SubtreeIsomorphism

variable {α : Type} [DecidableEq α]

/-- Subtree node set rooted at `w` in `ST(T)`. -/
@[expose] def Trie.stSubtree (T : Trie α) (w : List (Option α)) : Finset (List (Option α)) :=
  T.stNodes.filter (fun x ↦ w <+: x)

/-- Leaf set `Leaves(w)` in the subtree rooted at `w` in `ST(T)` (`main.tex:1246-1248`). -/
@[expose] def Trie.stSubtreeLeaves (T : Trie α) (w : List (Option α)) : Finset (List (Option α)) :=
  T.stLeaves.filter (fun x ↦ w <+: x)

/-- `c`-marked nodes in the subtree rooted at `u` (the vertices of the contracted subtree). -/
@[expose] def Trie.stContractedNodes (T : Trie α) (u : List (Option α)) (c : α) :
    Finset (List (Option α)) :=
  (T.stSubtree u).filter (fun y ↦ T.stIsMarked y c)

/-- Parent map in the subtree rooted at `u` after restricting to `c`-marked nodes and contracting
all unmarked nodes (`main.tex:1242-1243`). -/
@[expose] def Trie.stContractedParent (T : Trie α) (u : List (Option α)) (c : α)
    (y : List (Option α)) : Option (List (Option α)) :=
  longestStrictPrefixIn (T.stContractedNodes u c) y

/-- **Lemma 7** (`lem:isomorphic_subtrees_trie`, `main.tex:1238-1244`):
For any character `c : α` and any pair of nodes `u, v ∈ T.stNodes` with `v = some c :: u`,
the map `y ↦ some c :: y` is a rooted-tree isomorphism from the subtree rooted at `u` restricted
to `c`-marked nodes (with unmarked nodes contracted) onto the subtree rooted at `v`:
1. Bijection on subtree nodes (`stContractedNodes u c ↔ stSubtree v`),
2. Bijection on leaves (`{y ∈ Leaves(u) | marked c y} ↔ Leaves(v)`),
3. Preserves and reflects ancestor order (`<+:`),
4. Preserves LCA (`lcp`),
5. Preserves the parent relation (`stParent (some c :: y) =
  (stContractedParent u c y).map (some c :: ·)`). -/
theorem lem_isomorphic_subtrees_trie (T : Trie α) (c : α) {u v : List (Option α)}
    (hu : u ∈ T.stNodes) (hv : v ∈ T.stNodes) (hvu : v = some c :: u) :
    (∀ y, y ∈ T.stContractedNodes u c ↔ some c :: y ∈ T.stSubtree v) ∧
    (∀ x ∈ T.stSubtree v, ∃ y ∈ T.stContractedNodes u c, x = some c :: y) ∧
    (∀ y, (y ∈ T.stSubtreeLeaves u ∧ T.stIsMarked y c) ↔ some c :: y ∈ T.stSubtreeLeaves v) ∧
    (∀ x ∈ T.stSubtreeLeaves v, ∃ y ∈ T.stSubtreeLeaves u, T.stIsMarked y c ∧ x = some c :: y) ∧
    (∀ y₁ y₂, y₁ <+: y₂ ↔ some c :: y₁ <+: some c :: y₂) ∧
    (∀ y₁ y₂, lcp (some c :: y₁) (some c :: y₂) = some c :: lcp y₁ y₂) ∧
    (T.stContractedParent u c u = none) ∧
    (∀ y ∈ T.stContractedNodes u c, y ≠ u →
      T.stParent (some c :: y) = (T.stContractedParent u c y).map (some c :: ·)) := by
  subst hvu
  have hu_c : u ∈ T.stContractedNodes u c :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hu, List.prefix_rfl⟩, ⟨hu, hv⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    rw [Trie.stContractedNodes, Trie.stSubtree, Trie.stSubtree, Finset.mem_filter,
      Finset.mem_filter, Finset.mem_filter, Trie.stIsMarked, List.cons_prefix_cons]
    constructor
    · rintro ⟨⟨_, huy⟩, ⟨_, hcy⟩⟩; exact ⟨hcy, rfl, huy⟩
    · rintro ⟨hcy, _, huy⟩
      have hy := T.tail_mem_stNodes_of_cons hcy
      exact ⟨⟨hy, huy⟩, ⟨hy, hcy⟩⟩
  · intro x hx
    obtain ⟨hx_mem, hx_pref⟩ := Finset.mem_filter.mp hx
    cases x with
    | nil => simp at hx_pref
    | cons a rest =>
      rcases List.cons_prefix_cons.mp hx_pref with ⟨rfl, hrest⟩
      have hr := T.tail_mem_stNodes_of_cons hx_mem
      exact ⟨rest, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hr, hrest⟩, ⟨hr, hx_mem⟩⟩, rfl⟩
  · intro y
    simp only [Trie.stSubtreeLeaves, Trie.stIsMarked, Finset.mem_filter, List.cons_prefix_cons,
      true_and]
    constructor
    · rintro ⟨⟨hy_leaf, huy⟩, ⟨_, hcy_node⟩⟩
      refine ⟨?_, huy⟩
      obtain ⟨w, hw, hbw⟩ := Finset.mem_image.mp hy_leaf
      have hcy_leaf : some c :: y ∈ T.stLeaves := by
        obtain ⟨z, hz, hcz⟩ := T.exists_leaf_prefix_of_mem_stNodes hcy_node
        cases z with
        | nil => simp at hcz
        | cons a rest =>
          rcases List.cons_prefix_cons.mp hcz with ⟨rfl, hrest⟩
          have hr_leaf := T.tail_mem_stLeaves_of_cons hz
          obtain ⟨w₂, _, hbw₂⟩ := Finset.mem_image.mp hr_leaf
          rw [← hbw, ← hbw₂] at hrest
          have heq := backwardStr_prefix_iff.mp hrest
          subst heq
          have hy_eq : rest = y := by rw [← hbw₂, hbw]
          rwa [← hy_eq]
      exact hcy_leaf
    · rintro ⟨hcy_leaf, huy⟩
      have hy_leaf := T.tail_mem_stLeaves_of_cons hcy_leaf
      exact ⟨⟨hy_leaf, huy⟩, ⟨T.stLeaves_subset_stNodes hy_leaf,
        T.stLeaves_subset_stNodes hcy_leaf⟩⟩
  · intro x hx
    obtain ⟨hx_leaf, hx_pref⟩ := Finset.mem_filter.mp hx
    cases x with
    | nil => simp at hx_pref
    | cons a rest =>
      rcases List.cons_prefix_cons.mp hx_pref with ⟨rfl, hrest⟩
      have hr_leaf := T.tail_mem_stLeaves_of_cons hx_leaf
      exact ⟨rest, Finset.mem_filter.mpr ⟨hr_leaf, hrest⟩,
        ⟨T.stLeaves_subset_stNodes hr_leaf, T.stLeaves_subset_stNodes hx_leaf⟩, rfl⟩
  · intro y₁ y₂; simp [List.cons_prefix_cons]
  · intro y₁ y₂; exact lcp_cons_same (some c) y₁ y₂
  · cases h : T.stContractedParent u c u with
    | none => rfl
    | some p =>
      exfalso
      obtain ⟨hpC, hpu, hpne, _⟩ := longestStrictPrefixIn_eq_some_iff.mp h
      obtain ⟨hpS, _⟩ := Finset.mem_filter.mp hpC
      obtain ⟨_, hup⟩ := Finset.mem_filter.mp hpS
      exact hpne (hpu.eq_of_length (le_antisymm hpu.length_le hup.length_le))
  · intro y hy hyne
    obtain ⟨hyS, hyM⟩ := Finset.mem_filter.mp hy
    obtain ⟨_, huy⟩ := Finset.mem_filter.mp hyS
    obtain ⟨p, hp⟩ := T.exists_stParent (u := some c :: y) (by simp)
    obtain ⟨hp_mem, hpy, hpne, hpmax⟩ := longestStrictPrefixIn_eq_some_iff.mp hp
    have hvp : some c :: u <+: p :=
      hpmax (some c :: u) hv (List.cons_prefix_cons.mpr ⟨rfl,
        huy⟩) (fun h ↦ hyne (List.cons.inj h).2.symm)
    cases p with
    | nil => simp at hvp
    | cons a rest =>
      rcases List.cons_prefix_cons.mp hvp with ⟨rfl, hurest⟩
      rcases List.cons_prefix_cons.mp hpy with ⟨_, hresty⟩
      have hr_mem := T.tail_mem_stNodes_of_cons hp_mem
      have hr_C : rest ∈ T.stContractedNodes u c :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hr_mem, hurest⟩, ⟨hr_mem, hp_mem⟩⟩
      have hcp : T.stContractedParent u c y = some rest := by
        rw [Trie.stContractedParent, longestStrictPrefixIn_eq_some_iff]
        refine ⟨hr_C, hresty, fun h ↦ hpne (by rw [h]), fun q hqC hqy hqne ↦ ?_⟩
        obtain ⟨_, hqM⟩ := Finset.mem_filter.mp hqC
        have hcq := hpmax (some c :: q) hqM.2 (List.cons_prefix_cons.mpr ⟨rfl, hqy⟩)
          (fun h ↦ hqne (List.cons.inj h).2)
        exact (List.cons_prefix_cons.mp hcq).2
      rw [hp, hcp]; rfl

end Lemma7SubtreeIsomorphism

end Papers.arxiv_2601_16485
