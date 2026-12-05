module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Paul Huber, Guillaume
   Lagarde, Akka Zemmari, "The k-bit Sensitivity of LZ77", arXiv:2602.19649,
   https://arxiv.org/abs/2602.19649. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19649.GeneralUpperBound

import Mathlib.Data.List.Infix
import Mathlib.Tactic.Linarith

/-!
# Section 3.2 (Part 1): Lower-Bound Word Gadgets $(u, u')$ and $(v, v')$

This module constructs and analyzes the two word families $(u, u')$ (`main.tex:899-922`) and
$(v, v')$ (`main.tex:926-950`) used in Section 3.2 of Bathie, Huber, Lagarde, and Zemmari
(`arXiv:2602.19649`), together with general functoriality, subadditivity, and delimited-infix
lemmas for non-overlapping LZ77 parsing.

## Main definitions and results

- `lz77Complexity_append_le`, `lz77Complexity_map_of_injective`, `wordHammingDist_map_of_injective`,
  `lz77Complexity_replicate_triNum_le`, `isInfix_append_delim_iff`: general LZ77 parsing tools.
- `USym`, `uWord`, `uEdited`, `wordHammingDist_uWord_uEdited`, `lz77Complexity_uWord`,
  `lz77Complexity_uEdited`: the additive-$k$ gadget $(u, u')$ (`main.tex:899-922`).
- `VSym`, `vWord`, `vEdited`, `wordHammingDist_vWord_vEdited`, `lz77Complexity_vWord`,
  `lz77Complexity_vEdited`, `lz77Complexity_vBlock_triNum_le`: the factor-$3$ gadget $(v, v')$
  (`main.tex:926-950`).
-/

public section

namespace Papers.arxiv_2602_19649

/-! ## General helpers on `lz77Complexity`, `wordHammingDist`, and delimited infixes -/

section Helpers

/-- Subadditivity of non-overlapping LZ77 complexity under concatenation. -/
theorem lz77Complexity_append_le {α : Type*} [DecidableEq α] (u v : List α) :
    lz77Complexity (u ++ v) ≤ lz77Complexity u + lz77Complexity v := by
  have hfl : (lz77Parse u ++ lz77Parse v).flatten = u ++ v := by
    rw [List.flatten_append, flatten_lz77Parse, flatten_lz77Parse]
  have hmono : ∀ (p h : List α) (ws : List (List α)),
      IsLZ77History h ws → IsLZ77History (p ++ h) ws := by
    intro p h ws hws
    induction ws generalizing h with
    | nil => simp
    | cons x xs ih =>
      rw [isLZ77History_cons] at hws ⊢
      exact ⟨hws.1, hws.2.1.trans ⟨p, [], by simp⟩,
        by simpa [List.append_assoc] using ih (h ++ x) hws.2.2⟩
  have hhist : IsLZ77History [] (lz77Parse u ++ lz77Parse v) := by
    rw [isLZ77History_append, flatten_lz77Parse, List.nil_append]
    exact ⟨isLZ77History_lz77Parse u,
      by simpa using hmono u [] (lz77Parse v) (isLZ77History_lz77Parse v)⟩
  simpa [lz77Complexity_eq_length_lz77Parse] using lz77Complexity_le_of_isLZ77History hfl hhist

/-- General append rule for `IsLZ77Exhaustive` without alphabet disjointness. -/
theorem isLZ77Exhaustive_of_append {α : Type*}
    (h : List α) (ws₁ ws₂ : List (List α))
    (hex₁ : IsLZ77Exhaustive h ws₁)
    (hseam : ws₂ ≠ [] → ∀ p_pre p_last, ws₁ = p_pre ++ [p_last] →
      ¬ (p_last <:+: h ++ p_pre.flatten))
    (hex₂ : IsLZ77Exhaustive (h ++ ws₁.flatten) ws₂) :
    IsLZ77Exhaustive h (ws₁ ++ ws₂) := by
  induction ws₁ generalizing h with
  | nil => simpa using hex₂
  | cons u rest ih =>
    rcases rest with _ | ⟨v, rest'⟩
    · simp only [List.singleton_append, isLZ77Exhaustive_cons]
      refine ⟨fun hne ↦ ?_, by simpa [List.append_assoc] using hex₂⟩
      simpa using hseam hne [] u rfl
    · rw [isLZ77Exhaustive_cons] at hex₁
      simp only [List.cons_append, isLZ77Exhaustive_cons]
      refine ⟨fun _ ↦ hex₁.1 (by simp), ?_⟩
      have hrec := ih (h ++ u) hex₁.2 (fun hne p_pre p_last heq ↦ by
        simpa [List.append_assoc] using hseam hne (u :: p_pre) p_last (by simp [heq]))
        (by simpa [List.append_assoc] using hex₂)
      simpa only [List.cons_append, isLZ77Exhaustive_cons] using hrec

private theorem isInfix_map_iff_of_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) {u v : List α} :
    u.map f <:+: v.map f ↔ u <:+: v := by
  constructor
  · rintro ⟨s, t, hst⟩
    have hlen_tot : s.length + u.length + t.length = v.length := by
      have h := congrArg List.length hst
      simp only [List.length_append, List.length_map] at h
      omega
    have hs_le : s.length ≤ v.length := by omega
    have hsu_le : s.length + u.length ≤ v.length := by omega
    let mid := subword v s.length (s.length + u.length)
    have hv_split : v = v.take s.length ++ mid ++ v.drop (s.length + u.length) := by
      have h1 : v.take (s.length + u.length) = v.take s.length ++ mid := by
        rw [← subword_zero, ← subword_append_subword (Nat.zero_le s.length)
          (Nat.le_add_right s.length u.length), subword_zero]
      rw [← h1, List.take_append_drop]
    have hmap_eq : (v.take s.length).map f ++ mid.map f ++ (v.drop (s.length + u.length)).map f =
        s ++ u.map f ++ t := by
      simpa [List.map_append] using (congrArg (List.map f) hv_split).symm.trans hst.symm
    have hlen1 : ((v.take s.length).map f).length = s.length := by
      simp [Nat.min_eq_left hs_le]
    have hlen2 : ((v.take s.length).map f ++ mid.map f).length = (s ++ u.map f).length := by
      rw [List.length_append, List.length_append, hlen1, List.length_map, List.length_map,
        length_subword hsu_le]
      omega
    obtain ⟨hsu, _⟩ := List.append_inj hmap_eq hlen2
    obtain ⟨_, hmid⟩ := List.append_inj hsu hlen1
    have hmid_eq : mid = u := List.map_injective_iff.mpr hf hmid
    exact hmid_eq ▸ subword_isInfix v _ _
  · rintro ⟨s, t, rfl⟩
    exact ⟨s.map f, t.map f, by simp⟩

/-- Injective alphabet maps commute with `lz77Parse`. -/
theorem lz77Parse_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (w : List α) :
    lz77Parse (w.map f) = (lz77Parse w).map (List.map f) := by
  have hflat : ∀ (ws : List (List α)), (ws.map (List.map f)).flatten = ws.flatten.map f := by
    intro ws
    induction ws with
    | nil => rfl
    | cons u us ih =>
      simp only [List.map_cons, List.flatten_cons, List.map_append]
      rw [ih]
  refine lz77Parse_eq_of_isLZ77Exhaustive (by rw [hflat, flatten_lz77Parse]) ?_ ?_
  · suffices ∀ (h : List α) (ws : List (List α)),
        IsLZ77History h ws → IsLZ77History (h.map f) (ws.map (List.map f)) by
      simpa using this [] (lz77Parse w) (isLZ77History_lz77Parse w)
    intro h ws hws
    induction ws generalizing h with
    | nil => simp
    | cons u us ih =>
      rw [isLZ77History_cons] at hws
      simp only [List.map_cons, isLZ77History_cons]
      refine ⟨by simpa using hws.1, ?_, ?_⟩
      · have hdrop_map : (u.map f).dropLast = u.dropLast.map f := by
          conv_lhs => rw [← List.dropLast_append_getLast hws.1]
          simp
        rw [hdrop_map, isInfix_map_iff_of_injective hf]
        exact hws.2.1
      · simpa [List.map_append] using ih (h ++ u) hws.2.2
  · suffices ∀ (h : List α) (ws : List (List α)),
        IsLZ77Exhaustive h ws → IsLZ77Exhaustive (h.map f) (ws.map (List.map f)) by
      simpa using this [] (lz77Parse w) (isLZ77Exhaustive_lz77Parse w)
    intro h ws hex
    induction ws generalizing h with
    | nil => simp
    | cons u us ih =>
      rw [isLZ77Exhaustive_cons] at hex
      simp only [List.map_cons, isLZ77Exhaustive_cons]
      refine ⟨fun hne ↦ ?_, ?_⟩
      · rw [isInfix_map_iff_of_injective hf]
        exact hex.1 (by intro hus; simp [hus] at hne)
      · simpa [List.map_append] using ih (h ++ u) hex.2

/-- Injective alphabet maps preserve `lz77Complexity`. -/
theorem lz77Complexity_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (w : List α) :
    lz77Complexity (w.map f) = lz77Complexity w := by
  simp [lz77Complexity_eq_length_lz77Parse, lz77Parse_map_of_injective hf]

/-- Injective alphabet maps preserve `wordHammingDist`. -/
theorem wordHammingDist_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (w w' : List α) :
    wordHammingDist (w.map f) (w'.map f) = wordHammingDist w w' := by
  have heq : mismatchPositions (w.map f) (w'.map f) = mismatchPositions w w' := by
    ext i
    simp [mem_mismatchPositions_iff_getElem?, List.getElem?_map, Option.map_inj_right hf]
  simp [wordHammingDist_eq_card_mismatchPositions, heq]

/-- Hamming distance of unequal singleton words is `1`. -/
theorem wordHammingDist_singleton_of_ne {α : Type*} [DecidableEq α] {x y : α} (h : x ≠ y) :
    wordHammingDist [x] [y] = 1 := by
  have hm : mismatchPositions [x] [y] = {0} := by
    ext i
    simp only [Finset.mem_singleton]
    rw [mem_mismatchPositions_iff (w := [x]) (w' := [y]) rfl]
    constructor
    · rintro ⟨hi, _⟩
      simp only [List.length_singleton, Nat.lt_one_iff] at hi
      exact hi
    · rintro rfl
      exact ⟨by simp, by simpa using h⟩
  simp [wordHammingDist_eq_card_mismatchPositions, hm]

/-- Triangular numbers `m * (m + 1) / 2` defined recursively. -/
@[expose] def triNum : ℕ → ℕ
  | 0 => 0
  | m + 1 => triNum m + (m + 1)

theorem two_mul_triNum (m : ℕ) : 2 * triNum m = m * (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [triNum]
    linarith

private def triPhrases {α : Type*} (c : α) : ℕ → List (List α)
  | 0 => []
  | m + 1 => triPhrases c m ++ [List.replicate (m + 1) c]

/-- A unary run of length `triNum m = m(m+1)/2` has non-overlapping LZ77 complexity at most `m`. -/
theorem lz77Complexity_replicate_triNum_le {α : Type*} [DecidableEq α] (c : α) (m : ℕ) :
    lz77Complexity (List.replicate (triNum m) c) ≤ m := by
  have hlen : (triPhrases c m).length = m := by
    induction m with
    | zero => rfl
    | succ m ih => simp [triPhrases, ih]
  have hflat : ∀ k, (triPhrases c k).flatten = List.replicate (triNum k) c := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [triPhrases, triNum, ih, List.replicate_add]
  have hhist : ∀ k, IsLZ77History [] (triPhrases c k) := by
    intro k
    induction k with
    | zero => simp [triPhrases]
    | succ k ih =>
      rw [triPhrases, isLZ77History_append, hflat k, List.nil_append]
      refine ⟨ih, ?_⟩
      rw [isLZ77History_cons]
      refine ⟨by simp, ?_, by simp⟩
      have hdrop : (List.replicate (k + 1) c).dropLast = List.replicate k c := by
        rw [List.replicate_succ', List.dropLast_concat]
      rw [hdrop]
      have hk_le : k ≤ triNum k := by
        have := two_mul_triNum k
        nlinarith
      refine ⟨List.replicate (triNum k - k) c, [], ?_⟩
      rw [List.append_nil, ← List.replicate_add, Nat.sub_add_cancel hk_le]
  exact (lz77Complexity_le_of_isLZ77History (hflat m) (hhist m)).trans hlen.le

/-- If `u` contains no delimiter (`isDelim x = false`) and `isDelim d = true`, then `u` occurs in
`X ++ [d] ++ Y` iff `u` occurs in `X` or in `Y`. -/
theorem isInfix_append_delim_iff {α : Type*} {u X Y : List α} {d : α} {isDelim : α → Bool}
    (hu : ∀ x ∈ u, isDelim x = false) (hd : isDelim d = true) :
    u <:+: X ++ [d] ++ Y ↔ u <:+: X ∨ u <:+: Y := by
  constructor
  · intro hinf
    obtain ⟨a, b, _hab, hb_len, hsub⟩ := exists_subword_of_isInfix hinf
    by_cases hbX : b ≤ X.length
    · left
      have heq : subword (X ++ [d] ++ Y) a b = subword X a b := by
        rw [List.append_assoc]
        exact subword_append_left_eq hbX
      rw [← hsub, heq]
      exact subword_isInfix X a b
    · by_cases haX : X.length + 1 ≤ a
      · right
        have hbY : b - (X.length + 1) ≤ Y.length := by
          simp only [List.length_append, List.length_singleton] at hb_len
          omega
        have heq : subword (X ++ [d] ++ Y) a b =
            subword Y (a - (X.length + 1)) (b - (X.length + 1)) := by
          apply List.ext_getElem
          · rw [length_subword hb_len, length_subword hbY]
            omega
          · intro i hi1 hi2
            rw [getElem_subword hb_len hi1, getElem_subword hbY hi2]
            rw [List.getElem_append_right (by simp; omega)]
            congr 1
            simp only [List.length_append, List.length_singleton]
            omega
        rw [← hsub, heq]
        exact subword_isInfix Y _ _
      · exfalso
        have hi_lt : X.length - a < (subword (X ++ [d] ++ Y) a b).length := by
          rw [length_subword hb_len]
          omega
        have h1 : (subword (X ++ [d] ++ Y) a b)[X.length - a]'hi_lt = d := by
          rw [getElem_subword hb_len hi_lt]
          have hidx : a + (X.length - a) = X.length := by omega
          simp [hidx]
        have hmem : (subword (X ++ [d] ++ Y) a b)[X.length - a]'hi_lt ∈ u :=
          hsub ▸ List.getElem_mem hi_lt
        rw [h1] at hmem
        have hfalse := hu d hmem
        rw [hd] at hfalse
        nomatch hfalse
  · rintro (hX | hY)
    · obtain ⟨s, t, rfl⟩ := hX
      exact ⟨s, t ++ [d] ++ Y, by simp [List.append_assoc]⟩
    · obtain ⟨s, t, rfl⟩ := hY
      exact ⟨X ++ [d] ++ s, t, by simp [List.append_assoc]⟩

/-- Right-cancellation for singleton appends. -/
theorem append_singleton_inj {α : Type*} {xs ys : List α} {x y : α}
    (h : xs ++ [x] = ys ++ [y]) : xs = ys ∧ x = y := by
  have hlen : xs.length = ys.length := by
    have := congrArg List.length h
    simp only [List.length_append, List.length_singleton] at this
    omega
  obtain ⟨h1, h2⟩ := List.append_inj h hlen
  exact ⟨h1, List.singleton_inj.mp h2⟩

/-- If `ws.flatten = w_init ++ [c]` with `c ∉ w_init` and all phrases in `ws` are nonempty, then
the final phrase of `ws` does not occur in the prefix preceding it. -/
theorem last_phrase_not_isInfix_of_fresh_last {α : Type*}
    {ws : List (List α)} {w_init : List α} {c : α}
    (hfl : ws.flatten = w_init ++ [c]) (hc : c ∉ w_init)
    (hne_all : ∀ p ∈ ws, p ≠ [])
    {p_pre : List (List α)} {p_last : List α} (heq : ws = p_pre ++ [p_last]) :
    ¬ (p_last <:+: p_pre.flatten) := by
  intro hinf
  have hp_ne : p_last ≠ [] :=
    hne_all p_last (heq ▸ List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hp_split : p_last = p_last.dropLast ++ [p_last.getLast hp_ne] :=
    (List.dropLast_append_getLast hp_ne).symm
  have hfl2 : (p_pre.flatten ++ p_last.dropLast) ++ [p_last.getLast hp_ne] = w_init ++ [c] := by
    have h1 : ws.flatten = p_pre.flatten ++ p_last := by simp [heq]
    rw [h1, hp_split, ← List.append_assoc] at hfl
    exact hfl
  obtain ⟨hinit_eq, hlast_c⟩ := append_singleton_inj hfl2
  rw [hp_split, hlast_c] at hinf
  have hmem : c ∈ p_pre.flatten := hinf.subset (by simp)
  exact hc (hinit_eq ▸ List.mem_append_left _ hmem)

/-- Every word `w` with pairwise distinct symbols (`w.Nodup`) has `lz77Complexity w = w.length`. -/
theorem lz77Complexity_nodup_eq_length {α : Type*} [DecidableEq α] {w : List α}
    (hnd : w.Nodup) : lz77Complexity w = w.length := by
  let ws := w.map fun x ↦ [x]
  have hfl : ws.flatten = w := by
    suffices ∀ (l : List α), (l.map fun x ↦ [x]).flatten = l from this w
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  have hhist : IsLZ77History [] ws := by
    suffices ∀ h (l : List α), IsLZ77History h (l.map fun x ↦ [x]) from this [] w
    intro h l
    induction l generalizing h with
    | nil => simp
    | cons x xs ih => simp [isLZ77History_cons, ih]
  have hex : IsLZ77Exhaustive [] ws := by
    suffices ∀ h (l : List α), l.Nodup → (∀ x ∈ l, x ∉ h) →
        IsLZ77Exhaustive h (l.map fun x ↦ [x]) from this [] w hnd (by simp)
    intro h l hl habs
    induction l generalizing h with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hl
      simp only [List.map_cons, isLZ77Exhaustive_cons]
      refine ⟨fun _ hinf ↦ habs x List.mem_cons_self (hinf.subset (by simp)), ?_⟩
      refine ih (h ++ [x]) hl.2 fun y hy hmem ↦ ?_
      rcases List.mem_append.mp hmem with hh | hx
      · exact habs y (List.mem_cons_of_mem x hy) hh
      · simp only [List.mem_singleton] at hx
        exact hl.1 (hx ▸ hy)
  rw [lz77Complexity_eq_length_lz77Parse, lz77Parse_eq_of_isLZ77Exhaustive hfl hhist hex]
  simp [ws]

end Helpers

/-! ## Section 3.2 Gadget 1: Additive-$k$ words $(u, u')$ (`main.tex:899-922`) -/

/-- Alphabet $\Sigma = \{b, a_0, \dots, a_{k'}, \sharp_1, \dots, \sharp_{k'}\}$ for the Section 3.2
$(u, u')$ construction (`main.tex:899`). -/
inductive USym (k' : ℕ) : Type
  | b : USym k'
  | a : Fin (k' + 1) → USym k'
  | sharp : Fin k' → USym k'
  deriving DecidableEq

/-- Sub-phrase $a_i b^r$ inside $u_i = \prod_{r=0}^m a_i b^r$ (`main.tex:901`). -/
@[expose] def uSubPhrase (k' : ℕ) (i : Fin (k' + 1)) (r : ℕ) : List (USym k') :=
  USym.a i :: List.replicate r USym.b

/-- Block $u_i = \prod_{r=0}^m a_i b^r$ (`main.tex:901`). -/
@[expose] def uBlock (k' : ℕ) (i : Fin (k' + 1)) (m : ℕ) : List (USym k') :=
  ((List.range (m + 1)).map (uSubPhrase k' i)).flatten

/-- Word $u = u_0 \cdot \prod_{l=1}^{k'} u_0 \sharp_l$ (`main.tex:903`). -/
@[expose] def uWord (m k' : ℕ) : List (USym k') :=
  uBlock k' 0 m ++ ((List.finRange k').map fun l ↦ uBlock k' 0 m ++ [USym.sharp l]).flatten

/-- Perturbed word $u' = u_0 \cdot \prod_{l=1}^{k'} u_l \sharp_l$ (`main.tex:905`). -/
@[expose] def uEdited (m k' : ℕ) : List (USym k') :=
  uBlock k' 0 m ++ ((List.finRange k').map fun l ↦ uBlock k' l.succ m ++ [USym.sharp l]).flatten

private theorem length_uBlock (k' : ℕ) (i : Fin (k' + 1)) (m : ℕ) :
    (uBlock k' i m).length = ((List.range (m + 1)).map fun r ↦ r + 1).sum := by
  unfold uBlock
  rw [List.length_flatten, List.map_map]
  congr 1
  ext r
  simp [uSubPhrase]

private theorem wordHammingDist_uSubPhrase {k' : ℕ} {i₁ i₂ : Fin (k' + 1)} (hne : i₁ ≠ i₂)
    (r : ℕ) :
    wordHammingDist (uSubPhrase k' i₁ r) (uSubPhrase k' i₂ r) = 1 := by
  have heq1 : uSubPhrase k' i₁ r = [USym.a i₁] ++ List.replicate r USym.b := rfl
  have heq2 : uSubPhrase k' i₂ r = [USym.a i₂] ++ List.replicate r USym.b := rfl
  rw [heq1, heq2, wordHammingDist_append (by simp) (by simp), wordHammingDist_self, Nat.add_zero]
  exact wordHammingDist_singleton_of_ne fun h ↦ hne (USym.a.inj h)

private theorem wordHammingDist_uBlock {k' : ℕ} {i₁ i₂ : Fin (k' + 1)} (hne : i₁ ≠ i₂) (m : ℕ) :
    wordHammingDist (uBlock k' i₁ m) (uBlock k' i₂ m) = m + 1 := by
  induction m with
  | zero =>
    have h0 : ∀ i, uBlock k' i 0 = uSubPhrase k' i 0 := fun i ↦ by simp [uBlock]
    rw [h0, h0, wordHammingDist_uSubPhrase hne 0]
  | succ m ih =>
    have hsplit : ∀ i, uBlock k' i (m + 1) = uBlock k' i m ++ uSubPhrase k' i (m + 1) := by
      intro i
      simp [uBlock, List.range_succ]
    rw [hsplit i₁, hsplit i₂, wordHammingDist_append
      (by rw [length_uBlock, length_uBlock]) (by simp [uSubPhrase]),
      ih, wordHammingDist_uSubPhrase hne (m + 1)]

/-- The Hamming distance between `uWord m k'` and `uEdited m k'` is `(m + 1) * k'`
(`main.tex:917`). -/
theorem wordHammingDist_uWord_uEdited (m k' : ℕ) :
    wordHammingDist (uWord m k') (uEdited m k') = (m + 1) * k' ∧
      (uEdited m k').length = (uWord m k').length := by
  have htail : ∀ (ls : List (Fin k')),
      wordHammingDist
        ((ls.map fun l ↦ uBlock k' 0 m ++ [USym.sharp l]).flatten)
        ((ls.map fun l ↦ uBlock k' l.succ m ++ [USym.sharp l]).flatten) =
        (m + 1) * ls.length ∧
      ((ls.map fun l ↦ uBlock k' l.succ m ++ [USym.sharp l]).flatten).length =
        ((ls.map fun l ↦ uBlock k' 0 m ++ [USym.sharp l]).flatten).length := by
    intro ls
    induction ls with
    | nil => simp
    | cons l ls ih =>
      simp only [List.map_cons, List.flatten_cons]
      have hlen_ub : (uBlock k' l.succ m).length = (uBlock k' 0 m).length := by
        rw [length_uBlock, length_uBlock]
      have hlen_head : (uBlock k' l.succ m ++ [USym.sharp l]).length =
          (uBlock k' 0 m ++ [USym.sharp l]).length := by
        simp [hlen_ub]
      refine ⟨?_, by simp [hlen_ub, ih.2]⟩
      rw [wordHammingDist_append hlen_head ih.2, ih.1,
        wordHammingDist_append hlen_ub rfl, wordHammingDist_self, Nat.add_zero,
        wordHammingDist_uBlock (Fin.succ_ne_zero l).symm m]
      simp [Nat.mul_succ, Nat.add_comm]
  obtain ⟨hd, hl⟩ := htail (List.finRange k')
  simp only [List.length_finRange] at hd
  refine ⟨?_, by simp [uWord, uEdited, hl]⟩
  rw [uWord, uEdited, wordHammingDist_append rfl hl, wordHammingDist_self, Nat.zero_add, hd]

private theorem not_uSubPhrase_isInfix_prefix (k' : ℕ) (i : Fin (k' + 1)) (r : ℕ) :
    ¬ (uSubPhrase k' i r <:+: ((List.range r).map (uSubPhrase k' i)).flatten) := by
  induction r with
  | zero => simp [uSubPhrase]
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton]
    set W₀ := ((List.range r).map (uSubPhrase k' i)).flatten
    intro hinf
    obtain ⟨a, b, _hab, hb_len, hsub⟩ := exists_subword_of_isInfix hinf
    have hu_len : (uSubPhrase k' i (r + 1)).length = r + 2 := by simp [uSubPhrase]
    have hba : b - a = r + 2 := by
      have := congrArg List.length hsub
      rwa [length_subword hb_len, hu_len] at this
    by_cases hbW : b ≤ W₀.length
    · apply ih
      have heq : subword (W₀ ++ uSubPhrase k' i r) a b = subword W₀ a b :=
        subword_append_left_eq hbW
      have hinf_W : uSubPhrase k' i (r + 1) <:+: W₀ :=
        hsub ▸ heq ▸ subword_isInfix W₀ a b
      have hpre : uSubPhrase k' i r <+: uSubPhrase k' i (r + 1) := by
        refine ⟨[USym.b], ?_⟩
        simp [uSubPhrase, List.replicate_succ']
      exact hpre.isInfix.trans hinf_W
    · by_cases haW : W₀.length ≤ a
      · simp only [List.length_append, uSubPhrase, List.length_cons,
          List.length_replicate] at hb_len
        omega
      · have hidx_lt : W₀.length - a < (subword (W₀ ++ uSubPhrase k' i r) a b).length := by
          rw [length_subword hb_len]
          omega
        have hrhs : (subword (W₀ ++ uSubPhrase k' i r) a b)[W₀.length - a]? = some (USym.a i) := by
          rw [List.getElem?_eq_getElem hidx_lt, getElem_subword hb_len hidx_lt]
          congr 1
          have hpos : a + (W₀.length - a) = W₀.length := by omega
          have hget : (W₀ ++ uSubPhrase k' i r)[W₀.length]'(by simp [uSubPhrase]) = USym.a i := by
            rw [List.getElem_append_right le_rfl]
            simp [uSubPhrase]
          simp [hpos, hget]
        have hlhs : (uSubPhrase k' i (r + 1))[W₀.length - a]? = some USym.b := by
          rw [List.getElem?_eq_getElem (hsub ▸ hidx_lt)]
          congr 1
          obtain ⟨t, ht⟩ : ∃ t, W₀.length - a = t + 1 := ⟨W₀.length - a - 1, by omega⟩
          simp [ht, uSubPhrase]
        rw [hsub, hlhs] at hrhs
        nomatch hrhs

private theorem not_uSubPhrase_isInfix_after_absent {k' : ℕ} {i : Fin (k' + 1)}
    {h : List (USym k')} (h_absent : USym.a i ∉ h) (r : ℕ) :
    ¬ (uSubPhrase k' i r <:+: h ++ ((List.range r).map (uSubPhrase k' i)).flatten) := by
  intro hinf
  obtain ⟨s, t, hst⟩ := hinf
  have hs_ge : h.length ≤ s.length := by
    by_contra hlt
    have hget := congrArg (fun l ↦ l[s.length]?) hst
    have hlhs : (s ++ uSubPhrase k' i r ++ t)[s.length]? = some (USym.a i) := by
      simp [uSubPhrase, List.append_assoc]
    have hrhs : (h ++ ((List.range r).map (uSubPhrase k' i)).flatten)[s.length]? =
        some (h[s.length]'(by omega)) := by
      rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
    rw [hlhs, hrhs, Option.some.injEq] at hget
    exact h_absent (hget ▸ List.getElem_mem (by omega))
  have hdrop := congrArg (List.drop h.length) hst
  rw [List.drop_left, List.append_assoc s, List.drop_append_of_le_length hs_ge] at hdrop
  exact not_uSubPhrase_isInfix_prefix k' i r ⟨s.drop h.length, t, by simpa using hdrop⟩

private theorem isLZ77History_uBlock (k' : ℕ) (i : Fin (k' + 1)) (h : List (USym k')) (m : ℕ) :
    IsLZ77History h ((List.range (m + 1)).map (uSubPhrase k' i)) := by
  induction m with
  | zero =>
    simp [uSubPhrase, isLZ77History_cons]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, isLZ77History_append]
    refine ⟨ih, ?_⟩
    rw [isLZ77History_cons]
    refine ⟨by simp [uSubPhrase], ?_, by simp⟩
    have hdrop : (uSubPhrase k' i (m + 1)).dropLast = uSubPhrase k' i m := by
      have hconcat : uSubPhrase k' i (m + 1) = uSubPhrase k' i m ++ [USym.b] := by
        simp [uSubPhrase, List.replicate_succ']
      rw [hconcat, List.dropLast_concat]
    rw [hdrop]
    have hlast : uSubPhrase k' i m <:+: ((List.range (m + 1)).map (uSubPhrase k' i)).flatten := by
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton]
      exact ⟨((List.range m).map (uSubPhrase k' i)).flatten, [], by simp⟩
    exact hlast.trans ⟨h, [], by simp⟩

private theorem isLZ77Exhaustive_uBlock (k' : ℕ) (i : Fin (k' + 1)) (h : List (USym k'))
    (h_absent : USym.a i ∉ h) (r : ℕ) :
    IsLZ77Exhaustive h ((List.range r).map (uSubPhrase k' i)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.map_singleton]
    refine isLZ77Exhaustive_of_append h _ _ ih (fun _ p_pre p_last heq ↦ ?_) (by simp)
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp at heq
    · obtain ⟨r₀, rfl⟩ : ∃ r₀, r = r₀ + 1 := ⟨r - 1, by omega⟩
      rw [List.range_succ, List.map_append, List.map_singleton] at heq
      obtain ⟨hpre, hlast⟩ := append_singleton_inj heq
      rw [← hpre, ← hlast]
      exact not_uSubPhrase_isInfix_after_absent h_absent r₀

private theorem sharp_notMem_uBlock (k' : ℕ) (i : Fin (k' + 1)) (m : ℕ) (l : Fin k') :
    USym.sharp l ∉ uBlock k' i m := by
  simp only [uBlock, List.mem_flatten, List.mem_map, List.mem_range]
  rintro ⟨_, ⟨r, _, rfl⟩, hmem⟩
  simp [uSubPhrase] at hmem

private theorem a_notMem_uBlock_of_ne {k' : ℕ} {i j : Fin (k' + 1)} (hij : i ≠ j) (m : ℕ) :
    USym.a i ∉ uBlock k' j m := by
  simp only [uBlock, List.mem_flatten, List.mem_map, List.mem_range]
  rintro ⟨_, ⟨r, _, rfl⟩, hmem⟩
  simp [uSubPhrase, hij] at hmem

/-- Exact LZ77 complexity of `uWord m k'` (`main.tex:919`): $C_{\mathrm{LZ77}}(u) = m + 1 + k'$. -/
theorem lz77Complexity_uWord (m k' : ℕ) :
    lz77Complexity (uWord m k') = m + 1 + k' := by
  let ws₁ := (List.range (m + 1)).map (uSubPhrase k' 0)
  let ws₂ := (List.finRange k').map fun l ↦ uBlock k' 0 m ++ [USym.sharp l]
  have hfl : (ws₁ ++ ws₂).flatten = uWord m k' := by
    simp [ws₁, ws₂, uWord, uBlock, List.flatten_append]
  have hlen : (ws₁ ++ ws₂).length = m + 1 + k' := by simp [ws₁, ws₂]
  suffices lz77Parse (uWord m k') = ws₁ ++ ws₂ by
    rw [lz77Complexity_eq_length_lz77Parse, this, hlen]
  refine lz77Parse_eq_of_isLZ77Exhaustive hfl ?_ ?_
  · rw [isLZ77History_append]
    refine ⟨isLZ77History_uBlock k' 0 [] m, ?_⟩
    suffices ∀ (h : List (USym k')) (ls : List (Fin k')),
        uBlock k' 0 m <:+: h →
        IsLZ77History h (ls.map fun l ↦ uBlock k' 0 m ++ [USym.sharp l]) from
      this _ _ (by simp [ws₁, uBlock])
    intro h ls hinf
    induction ls generalizing h with
    | nil => simp
    | cons l ls ih =>
      simp only [List.map_cons, isLZ77History_cons]
      refine ⟨by simp, ?_, ih _ (hinf.trans ⟨[], _, rfl⟩)⟩
      rw [List.dropLast_concat]
      exact hinf
  · refine isLZ77Exhaustive_of_append [] ws₁ ws₂
      (isLZ77Exhaustive_uBlock k' 0 [] (by simp) (m + 1))
      (fun _ p_pre p_last heq ↦ ?_) ?_
    · dsimp only [ws₁] at heq
      rw [List.range_succ, List.map_append, List.map_singleton] at heq
      obtain ⟨hpre, hlast⟩ := append_singleton_inj heq
      rw [← hpre, ← hlast]
      simpa using not_uSubPhrase_isInfix_prefix k' 0 m
    · suffices ∀ (h : List (USym k')) (ls : List (Fin k')),
          ls.Nodup → (∀ l ∈ ls, USym.sharp l ∉ h) →
          IsLZ77Exhaustive h (ls.map fun l ↦ uBlock k' 0 m ++ [USym.sharp l]) from
        this _ (List.finRange k') (List.nodup_finRange k') fun l _ ↦ by
          simpa [ws₁, uBlock] using sharp_notMem_uBlock k' 0 m l
      intro h ls hnd habs
      induction ls generalizing h with
      | nil => simp
      | cons l ls ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, isLZ77Exhaustive_cons]
        refine ⟨fun _ hinf ↦ habs l List.mem_cons_self (hinf.subset (by simp)), ?_⟩
        refine ih (h ++ (uBlock k' 0 m ++ [USym.sharp l])) hnd.2 fun l' hl' hmem ↦ ?_
        rcases List.mem_append.mp hmem with h1 | h2
        · exact habs l' (List.mem_cons_of_mem l hl') h1
        · rcases List.mem_append.mp h2 with h_ub | h_sh
          · exact sharp_notMem_uBlock k' 0 m l' h_ub
          · simp only [List.mem_singleton, USym.sharp.injEq] at h_sh
            exact hnd.1 (h_sh ▸ hl')

/-- Exact LZ77 complexity of `uEdited m k'` (`main.tex:911-915`):
$C_{\mathrm{LZ77}}(u') = (m + 1)(k' + 1) + k'$ (`m + 1` phrases from $u_0$, plus $m + 2$ phrases
$a_l, a_l b, \dots, a_l b^m, \sharp_l$ for each $1 \le l \le k'$). -/
theorem lz77Complexity_uEdited (m k' : ℕ) :
    lz77Complexity (uEdited m k') = (m + 1) * (k' + 1) + k' := by
  let blockPhrases : Fin k' → List (List (USym k')) := fun l ↦
    (List.range (m + 1)).map (uSubPhrase k' l.succ) ++ [[USym.sharp l]]
  let ws₁ := (List.range (m + 1)).map (uSubPhrase k' 0)
  let ws₂ := ((List.finRange k').map blockPhrases).flatten
  have hfl_block : ∀ l, (blockPhrases l).flatten = uBlock k' l.succ m ++ [USym.sharp l] := by
    intro l
    simp [blockPhrases, uBlock, List.flatten_append]
  have hfl : (ws₁ ++ ws₂).flatten = uEdited m k' := by
    rw [List.flatten_append]
    congr 1
    dsimp only [ws₂]
    induction (List.finRange k') with
    | nil => rfl
    | cons l ls ih => simp [List.flatten_append, hfl_block, ih]
  have hlen_ws₂ : ∀ (ls : List (Fin k')),
      ((ls.map blockPhrases).flatten).length = ls.length * (m + 2) := by
    intro ls
    induction ls with
    | nil => simp
    | cons l ls ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, ih, List.length_cons]
      have : (blockPhrases l).length = m + 2 := by simp [blockPhrases]
      rw [this]
      ring
  have hlen : (ws₁ ++ ws₂).length = (m + 1) * (k' + 1) + k' := by
    simp only [List.length_append, ws₁, ws₂, List.length_map, List.length_range, hlen_ws₂,
      List.length_finRange]
    ring
  suffices lz77Parse (uEdited m k') = ws₁ ++ ws₂ by
    rw [lz77Complexity_eq_length_lz77Parse, this, hlen]
  refine lz77Parse_eq_of_isLZ77Exhaustive hfl ?_ ?_
  · rw [isLZ77History_append]
    refine ⟨isLZ77History_uBlock k' 0 [] m, ?_⟩
    suffices ∀ (h : List (USym k')) (ls : List (Fin k')),
        IsLZ77History h ((ls.map blockPhrases).flatten) from this _ _
    intro h ls
    induction ls generalizing h with
    | nil => simp
    | cons l ls ih =>
      simp only [List.map_cons, List.flatten_cons, isLZ77History_append]
      refine ⟨?_, ih _⟩
      dsimp only [blockPhrases]
      rw [isLZ77History_append]
      exact ⟨isLZ77History_uBlock k' l.succ h m, by simp [isLZ77History_cons]⟩
  · refine isLZ77Exhaustive_of_append [] ws₁ ws₂
      (isLZ77Exhaustive_uBlock k' 0 [] (by simp) (m + 1))
      (fun _ p_pre p_last heq ↦ ?_) ?_
    · dsimp only [ws₁] at heq
      rw [List.range_succ, List.map_append, List.map_singleton] at heq
      obtain ⟨hpre, hlast⟩ := append_singleton_inj heq
      rw [← hpre, ← hlast]
      simpa using not_uSubPhrase_isInfix_prefix k' 0 m
    · suffices ∀ (h : List (USym k')) (ls : List (Fin k')),
          ls.Nodup →
          (∀ l ∈ ls, USym.a l.succ ∉ h ∧ USym.sharp l ∉ h) →
          IsLZ77Exhaustive h ((ls.map blockPhrases).flatten) by
        refine this _ (List.finRange k') (List.nodup_finRange k') fun l _ ↦ ?_
        simp only [List.nil_append]
        exact ⟨a_notMem_uBlock_of_ne (Fin.succ_ne_zero l) m, sharp_notMem_uBlock k' 0 m l⟩
      intro h ls hnd habs
      induction ls generalizing h with
      | nil => simp
      | cons l ls ih =>
        rw [List.nodup_cons] at hnd
        obtain ⟨ha_abs, hsh_abs⟩ := habs l List.mem_cons_self
        simp only [List.map_cons, List.flatten_cons]
        have hex_blk : IsLZ77Exhaustive h (blockPhrases l) := by
          dsimp only [blockPhrases]
          refine isLZ77Exhaustive_of_append h _ _
            (isLZ77Exhaustive_uBlock k' l.succ h ha_abs (m + 1))
            (fun _ p_pre p_last heq ↦ ?_) (by simp)
          rw [List.range_succ, List.map_append, List.map_singleton] at heq
          obtain ⟨hpre, hlast⟩ := append_singleton_inj heq
          rw [← hpre, ← hlast]
          exact not_uSubPhrase_isInfix_after_absent ha_abs m
        refine isLZ77Exhaustive_of_append h (blockPhrases l) _ hex_blk
          (fun _ p_pre p_last heq hinf ↦ ?_) ?_
        · dsimp only [blockPhrases] at heq
          obtain ⟨hpre, hlast⟩ := append_singleton_inj heq
          rw [← hpre, ← hlast] at hinf
          have hmem : USym.sharp l ∈ h ++ uBlock k' l.succ m :=
            hinf.subset List.mem_cons_self
          rcases List.mem_append.mp hmem with hh | hub
          · exact hsh_abs hh
          · exact sharp_notMem_uBlock k' l.succ m l hub
        · refine ih (h ++ (blockPhrases l).flatten) hnd.2 fun l' hl' ↦ ?_
          have hne_l : l' ≠ l := fun heq ↦ hnd.1 (heq ▸ hl')
          rw [hfl_block]
          obtain ⟨ha', hsh'⟩ := habs l' (List.mem_cons_of_mem l hl')
          refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
          · rcases List.mem_append.mp hmem with hh | h2
            · exact ha' hh
            · rcases List.mem_append.mp h2 with hub | hsh
              · exact a_notMem_uBlock_of_ne (Fin.succ_inj.not.mpr hne_l) m hub
              · simp at hsh
          · rcases List.mem_append.mp hmem with hh | h2
            · exact hsh' hh
            · rcases List.mem_append.mp h2 with hub | hsh
              · exact sharp_notMem_uBlock k' l.succ m l' hub
              · simp [hne_l] at hsh

/-! ## Section 3.2 Gadget 2: Factor-$3$ words $(v, v')$ (`main.tex:924-950`) -/

/-- Alphabet $\Gamma = \{c, d, f, e_0, \dots, e_{p+1}\}$ for the Section 3.2 $(v, v')$
construction (`main.tex:926`). -/
inductive VSym (p : ℕ) : Type
  | c : VSym p
  | d : VSym p
  | f : VSym p
  | e : Fin (p + 2) → VSym p
  deriving DecidableEq

/-- Delimiter-free core $c^i d d c^{i+1}$ of $v_{i, j}$ (`main.tex:928`). -/
@[expose] def vCore (p i : ℕ) : List (VSym p) :=
  List.replicate i VSym.c ++ [VSym.d, VSym.d] ++ List.replicate (i + 1) VSym.c

/-- Block $v_{i, j} = c^i d d c^{i+1} e_j$ (`main.tex:928`). -/
@[expose] def vBlock (p i : ℕ) (j : Fin (p + 2)) : List (VSym p) :=
  vCore p i ++ [VSym.e j]

/-- Edited leading block $c^p f f c^{p+1} e_{p+1}$ (`main.tex:932`). -/
@[expose] def vHeadEdited (p : ℕ) : List (VSym p) :=
  List.replicate p VSym.c ++ [VSym.f, VSym.f] ++ List.replicate (p + 1) VSym.c ++
    [VSym.e ⟨p + 1, by omega⟩]

/-- Shared tail $\prod_{i=0}^p v_{i, i}$ (`main.tex:930-932`). -/
@[expose] def vTail (p : ℕ) : List (VSym p) :=
  ((List.range (p + 1)).attach.map fun ⟨i, hi⟩ ↦
    vBlock p i ⟨i, by simp at hi; omega⟩).flatten

/-- Word $v = v_{p, p+1} \cdot \prod_{i=0}^p v_{i, i}$ (`main.tex:930`). -/
@[expose] def vWord (p : ℕ) : List (VSym p) :=
  vBlock p p ⟨p + 1, by omega⟩ ++ vTail p

/-- Perturbed word $v' = c^p f f c^{p+1} e_{p+1} \cdot \prod_{i=0}^p v_{i, i}$ (`main.tex:932`). -/
@[expose] def vEdited (p : ℕ) : List (VSym p) :=
  vHeadEdited p ++ vTail p

/-- `vWord p` and `vEdited p` have equal length and exact Hamming distance `2` (`main.tex:945`). -/
theorem wordHammingDist_vWord_vEdited (p : ℕ) :
    wordHammingDist (vWord p) (vEdited p) = 2 ∧ (vEdited p).length = (vWord p).length := by
  have hhead_len : (vHeadEdited p).length = (vBlock p p ⟨p + 1, by omega⟩).length := by
    simp [vHeadEdited, vBlock, vCore]
  refine ⟨?_, by simp [vWord, vEdited, hhead_len]⟩
  rw [vWord, vEdited, wordHammingDist_append hhead_len rfl, wordHammingDist_self, Nat.add_zero]
  have hsplit1 : vBlock p p ⟨p + 1, by omega⟩ =
      List.replicate p (VSym.c (p := p)) ++ (([VSym.d] ++ [VSym.d]) ++
        (List.replicate (p + 1) VSym.c ++ [VSym.e ⟨p + 1, by omega⟩])) := by
    simp [vBlock, vCore, List.append_assoc]
  have hsplit2 : vHeadEdited p =
      List.replicate p (VSym.c (p := p)) ++ (([VSym.f] ++ [VSym.f]) ++
        (List.replicate (p + 1) VSym.c ++ [VSym.e ⟨p + 1, by omega⟩])) := by
    simp [vHeadEdited, List.append_assoc]
  have hne_df : (VSym.d : VSym p) ≠ VSym.f := fun h ↦ nomatch h
  rw [hsplit1, hsplit2, wordHammingDist_append rfl (by simp), wordHammingDist_self, Nat.zero_add,
    wordHammingDist_append (by simp) rfl, wordHammingDist_self, Nat.add_zero,
    wordHammingDist_append (by simp) (by simp), wordHammingDist_singleton_of_ne hne_df]

private def swapDF (p : ℕ) : VSym p → VSym p
  | .c => .c
  | .d => .f
  | .f => .d
  | .e j => .e j

private theorem swapDF_injective (p : ℕ) : Function.Injective (swapDF p) := by
  intro x y h
  rcases x with _ | _ | _ | j₁ <;> rcases y with _ | _ | _ | j₂ <;>
    simp only [swapDF, reduceCtorEq, VSym.e.injEq] at h ⊢
  exact h

/-- `vHeadEdited p` and `vBlock p p ⟨p + 1, _⟩` have identical LZ77 complexity $s$
(`main.tex:945`). -/
theorem lz77Complexity_vHeadEdited_eq (p : ℕ) :
    lz77Complexity (vHeadEdited p) = lz77Complexity (vBlock p p ⟨p + 1, by omega⟩) := by
  have hmap : vHeadEdited p = (vBlock p p ⟨p + 1, by omega⟩).map (swapDF p) := by
    simp [vHeadEdited, vBlock, vCore, swapDF, List.map_replicate]
  rw [hmap, lz77Complexity_map_of_injective (swapDF_injective p)]

/-- When $p = \mathrm{triNum}\ m = m(m+1)/2$, the leading block complexity satisfies
$s = C_{\mathrm{LZ77}}(v_{p, p+1}) \le 2 m + 4$. -/
theorem lz77Complexity_vBlock_triNum_le (m : ℕ) :
    lz77Complexity (vBlock (triNum m) (triNum m) ⟨triNum m + 1, by omega⟩) ≤ 2 * m + 4 := by
  set p := triNum m
  have hsplit : vBlock p p ⟨p + 1, by omega⟩ =
      List.replicate p (VSym.c (p := p)) ++ [VSym.d, VSym.d] ++
        List.replicate p VSym.c ++ [VSym.c, VSym.e ⟨p + 1, by omega⟩] := by
    simp [vBlock, vCore, List.replicate_succ', List.append_assoc]
  rw [hsplit]
  have h1 := lz77Complexity_append_le
    (List.replicate p (VSym.c (p := p)) ++ [VSym.d, VSym.d] ++ List.replicate p VSym.c)
    [VSym.c, VSym.e ⟨p + 1, by omega⟩]
  have h2 := lz77Complexity_append_le
    (List.replicate p (VSym.c (p := p)) ++ [VSym.d, VSym.d])
    (List.replicate p VSym.c)
  have h3 := lz77Complexity_append_le
    (List.replicate p (VSym.c (p := p))) [VSym.d, VSym.d]
  have hc_le : lz77Complexity (List.replicate p (VSym.c (p := p))) ≤ m :=
    lz77Complexity_replicate_triNum_le VSym.c m
  have hdd : lz77Complexity ([VSym.d, VSym.d] : List (VSym p)) ≤ 2 :=
    lz77Complexity_le_length _
  have hce : lz77Complexity ([VSym.c, VSym.e ⟨p + 1, by omega⟩] : List (VSym p)) ≤ 2 :=
    lz77Complexity_le_length _
  omega

/-- Exact LZ77 complexity of `vWord p` (`main.tex:947`):
$C_{\mathrm{LZ77}}(v) = C_{\mathrm{LZ77}}(v_{p, p+1}) + p + 1$. -/
theorem lz77Complexity_vWord (p : ℕ) :
    lz77Complexity (vWord p) =
      lz77Complexity (vBlock p p ⟨p + 1, by omega⟩) + (p + 1) := by
  let headW := vBlock p p ⟨p + 1, by omega⟩
  let ws₁ := lz77Parse headW
  let ws₂ := (List.range (p + 1)).attach.map fun ⟨i, hi⟩ ↦
    vBlock p i ⟨i, by simp at hi; omega⟩
  have hfl : (ws₁ ++ ws₂).flatten = vWord p := by
    simp [ws₁, ws₂, vWord, vTail, List.flatten_append, flatten_lz77Parse, headW]
  have hlen : (ws₁ ++ ws₂).length = lz77Complexity headW + (p + 1) := by
    simp [ws₁, ws₂, lz77Complexity_eq_length_lz77Parse]
  suffices lz77Parse (vWord p) = ws₁ ++ ws₂ by
    rw [lz77Complexity_eq_length_lz77Parse, this, hlen]
  refine lz77Parse_eq_of_isLZ77Exhaustive hfl ?_ ?_
  · rw [isLZ77History_append, flatten_lz77Parse, List.nil_append]
    refine ⟨isLZ77History_lz77Parse headW, ?_⟩
    suffices ∀ (h : List (VSym p)) (is : List {i // i ∈ List.range (p + 1)}),
        vCore p p <:+: h →
        IsLZ77History h (is.map fun ⟨i, hi⟩ ↦ vBlock p i ⟨i, by simp at hi; omega⟩) by
      refine this headW _ ⟨[], [VSym.e ⟨p + 1, by omega⟩], rfl⟩
    intro h is hcore
    induction is generalizing h with
    | nil => simp
    | cons iv rest ih =>
      obtain ⟨i, hi⟩ := iv
      have hip : i ≤ p := by simp at hi; omega
      simp only [List.map_cons, isLZ77History_cons]
      refine ⟨by simp [vBlock], ?_, ih _ (hcore.trans ⟨[], _, rfl⟩)⟩
      rw [vBlock, List.dropLast_concat]
      have hsub : vCore p i <:+: vCore p p := by
        refine ⟨List.replicate (p - i) VSym.c, List.replicate (p - i) VSym.c, ?_⟩
        have h1 : List.replicate (p - i) (VSym.c (p := p)) ++ List.replicate i VSym.c =
            List.replicate p VSym.c := by
          rw [← List.replicate_add, Nat.sub_add_cancel hip]
        have h2 : List.replicate (i + 1) (VSym.c (p := p)) ++ List.replicate (p - i) VSym.c =
            List.replicate (p + 1) VSym.c := by
          rw [← List.replicate_add]
          congr 1
          omega
        simp only [vCore, List.append_assoc] at h1 h2 ⊢
        rw [← List.append_assoc (List.replicate (p - i) VSym.c), h1, h2]
      exact hsub.trans hcore
  · refine isLZ77Exhaustive_of_append [] ws₁ ws₂ (isLZ77Exhaustive_lz77Parse headW)
      (fun _ p_pre p_last heq ↦ ?_) ?_
    · simpa using last_phrase_not_isInfix_of_fresh_last (ws := ws₁)
        (w_init := vCore p p) (c := VSym.e ⟨p + 1, by omega⟩) (flatten_lz77Parse headW)
        (by simp [vCore]) (fun _ hu ↦ ne_nil_of_mem_lz77Parse hu) heq
    · rw [flatten_lz77Parse, List.nil_append]
      suffices ∀ (h : List (VSym p)) (is : List {i // i ∈ List.range (p + 1)}),
          is.Nodup → (∀ iv ∈ is, VSym.e ⟨iv.1, by have := iv.2; simp at this; omega⟩ ∉ h) →
          IsLZ77Exhaustive h (is.map fun ⟨i, hi⟩ ↦ vBlock p i ⟨i, by simp at hi; omega⟩) by
        refine this headW _ ((List.nodup_range).attach) fun ⟨i, hi⟩ _ hmem ↦ ?_
        have hip : i ≤ p := by simp at hi; omega
        simp [headW, vBlock, vCore] at hmem
        omega
      intro h is hnd habs
      induction is generalizing h with
      | nil => simp
      | cons iv rest ih =>
        obtain ⟨i, hi⟩ := iv
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, isLZ77Exhaustive_cons]
        refine ⟨fun _ hinf ↦ habs ⟨i, hi⟩ List.mem_cons_self
          (hinf.subset (by simp [vBlock])), ?_⟩
        refine ih (h ++ vBlock p i ⟨i, by simp at hi; omega⟩) hnd.2 fun ⟨j, hj⟩ hj_mem hmem ↦ ?_
        have hne_ij : j ≠ i := fun heq ↦ by subst heq; exact hnd.1 hj_mem
        rcases List.mem_append.mp hmem with hh | hblk
        · exact habs ⟨j, hj⟩ (List.mem_cons_of_mem _ hj_mem) hh
        · simp [vBlock, vCore, hne_ij] at hblk

private def isEDelim {p : ℕ} : VSym p → Bool
  | .e _ => true
  | _ => false

private theorem vCore_getElem_eq_d_iff {p j k : ℕ} (hk : k < (vCore p j).length) :
    (vCore p j)[k] = VSym.d ↔ k = j ∨ k = j + 1 := by
  have hlen : (vCore p j).length = 2 * j + 3 := by simp [vCore]; omega
  have h? : (vCore p j)[k]? = some ((vCore p j)[k]) := List.getElem?_eq_getElem hk
  generalize (vCore p j)[k] = val at h? ⊢
  constructor
  · intro hd
    rw [hd] at h?
    by_cases h1 : k < j
    · exfalso
      unfold vCore at h?
      rw [List.append_assoc, List.getElem?_append_left (by simp; omega),
        List.getElem?_eq_getElem (by simp; omega)] at h?
      simp at h?
    · by_cases h2 : j + 2 ≤ k
      · exfalso
        unfold vCore at h?
        rw [List.getElem?_append_right (by simp; omega),
          List.getElem?_eq_getElem (by simp; omega)] at h?
        simp at h?
      · omega
  · rintro (rfl | rfl)
    · unfold vCore at h?
      rw [List.append_assoc, List.getElem?_append_right (by simp)] at h?
      simp at h?
      exact h?.symm
    · unfold vCore at h?
      rw [List.append_assoc, List.getElem?_append_right (by simp)] at h?
      have hsub : j + 1 - (List.replicate j (VSym.c (p := p))).length = 1 := by simp
      rw [hsub] at h?
      simpa using h?.symm

private theorem not_ci_d_isInfix_vCore {p i j : ℕ} (hji : j < i) :
    ¬ (List.replicate i (VSym.c (p := p)) ++ [VSym.d] <:+: vCore p j) := by
  intro hinf
  obtain ⟨a, b, _hab, hb_len, hsub⟩ := exists_subword_of_isInfix hinf
  have hu_len : (List.replicate i (VSym.c (p := p)) ++ [VSym.d]).length = i + 1 := by simp
  have hba : b - a = i + 1 := by
    have := congrArg List.length hsub
    rwa [length_subword hb_len, hu_len] at this
  have hi_lt : i < (subword (vCore p j) a b).length := by rw [length_subword hb_len]; omega
  have hd_at : (vCore p j)[a + i]'(by omega) = VSym.d := by
    have h1 := congrArg (fun l ↦ l[i]?) hsub
    rw [List.getElem?_eq_getElem hi_lt, getElem_subword hb_len hi_lt] at h1
    rw [List.getElem?_append_right (by simp)] at h1
    simpa using h1
  have hai := (vCore_getElem_eq_d_iff (by omega)).mp hd_at
  have ha0 : a = 0 ∧ i = j + 1 := by omega
  have hj_lt : j < (subword (vCore p j) a b).length := by rw [length_subword hb_len]; omega
  have hget_j := congrArg (fun l ↦ l[j]?) hsub
  rw [List.getElem?_eq_getElem hj_lt, getElem_subword hb_len hj_lt] at hget_j
  have hrhs_c : (List.replicate i (VSym.c (p := p)) ++ [VSym.d])[j]? = some VSym.c := by
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]
    simp
  rw [hrhs_c, Option.some.injEq] at hget_j
  have hd_j : (vCore p j)[a + j]'(by omega) = VSym.d :=
    (vCore_getElem_eq_d_iff (by omega)).mpr (Or.inl (by omega))
  rw [hd_j] at hget_j
  nomatch hget_j

private theorem not_d_ci1_isInfix_vCore {p i j : ℕ} (hji : j < i) :
    ¬ ([VSym.d (p := p)] ++ List.replicate (i + 1) VSym.c <:+: vCore p j) := by
  intro hinf
  obtain ⟨a, b, _hab, hb_len, hsub⟩ := exists_subword_of_isInfix hinf
  have hu_len : ([VSym.d (p := p)] ++ List.replicate (i + 1) VSym.c).length = i + 2 := by simp
  have hcore_len : (vCore p j).length = 2 * j + 3 := by simp [vCore]; omega
  have hba : b - a = i + 2 := by
    have := congrArg List.length hsub
    rwa [length_subword hb_len, hu_len] at this
  have h0_lt : 0 < (subword (vCore p j) a b).length := by rw [length_subword hb_len]; omega
  have hd_at : (vCore p j)[a]'(by omega) = VSym.d := by
    have h1 := congrArg (fun l ↦ l[0]?) hsub
    rw [List.getElem?_eq_getElem h0_lt, getElem_subword hb_len h0_lt] at h1
    simpa using h1
  have ha_eq := (vCore_getElem_eq_d_iff (by omega)).mp hd_at
  rcases ha_eq with ha_j | ha_j1
  · have h1_lt : 1 < (subword (vCore p j) a b).length := by rw [length_subword hb_len]; omega
    have hget1 := congrArg (fun l ↦ l[1]?) hsub
    rw [List.getElem?_eq_getElem h1_lt, getElem_subword hb_len h1_lt] at hget1
    simp only [List.singleton_append, List.getElem?_cons_succ, List.getElem?_replicate,
      Nat.add_pos_right, Nat.lt_one_iff, pos_of_gt, ↓reduceIte, Option.some.injEq] at hget1
    have hd_j1 : (vCore p j)[a + 1]'(by omega) = VSym.d :=
      (vCore_getElem_eq_d_iff (by omega)).mpr (Or.inr (by omega))
    rw [hd_j1] at hget1
    nomatch hget1
  · omega

/-- Exact LZ77 complexity of `vEdited p` (`main.tex:938-949`):
$C_{\mathrm{LZ77}}(v') = C_{\mathrm{LZ77}}(v_{p, p+1}) + 3(p + 1)$. -/
theorem lz77Complexity_vEdited (p : ℕ) :
    lz77Complexity (vEdited p) =
      lz77Complexity (vBlock p p ⟨p + 1, by omega⟩) + 3 * (p + 1) := by
  rw [← lz77Complexity_vHeadEdited_eq p]
  let triple : {i // i ∈ List.range (p + 1)} → List (List (VSym p)) := fun ⟨i, hi⟩ ↦
    [List.replicate i VSym.c ++ [VSym.d],
     [VSym.d] ++ List.replicate (i + 1) VSym.c,
     [VSym.e ⟨i, by simp at hi; omega⟩]]
  let ws₁ := lz77Parse (vHeadEdited p)
  let ws₂ := ((List.range (p + 1)).attach.map triple).flatten
  have hfl_triple : ∀ iv : {i // i ∈ List.range (p + 1)},
      (triple iv).flatten = vBlock p iv.1 ⟨iv.1, by have := iv.2; simp at this; omega⟩ := by
    rintro ⟨i, hi⟩
    simp [triple, vBlock, vCore, List.append_assoc]
  have hfl : (ws₁ ++ ws₂).flatten = vEdited p := by
    rw [List.flatten_append, flatten_lz77Parse]
    congr 1
    dsimp only [ws₂, vTail]
    induction (List.range (p + 1)).attach with
    | nil => rfl
    | cons iv rest ih => simp [List.flatten_append, hfl_triple, ih]
  have hlen_ws₂ : ∀ (is : List {i // i ∈ List.range (p + 1)}),
      ((is.map triple).flatten).length = 3 * is.length := by
    intro is
    induction is with
    | nil => simp
    | cons iv rest ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, ih, List.length_cons]
      have : (triple iv).length = 3 := rfl
      rw [this]
      omega
  have hlen : (ws₁ ++ ws₂).length = lz77Complexity (vHeadEdited p) + 3 * (p + 1) := by
    simp [ws₁, ws₂, lz77Complexity_eq_length_lz77Parse, hlen_ws₂]
  suffices lz77Parse (vEdited p) = ws₁ ++ ws₂ by
    rw [lz77Complexity_eq_length_lz77Parse, this, hlen]
  let prefixList (r : ℕ) (hr : r ≤ p + 1) : List {i // i ∈ List.range (p + 1)} :=
    (List.range r).attach.map fun ⟨i, hi⟩ ↦
      ⟨i, List.mem_range.mpr (lt_of_lt_of_le (List.mem_range.mp hi) hr)⟩
  have hprefix_succ : ∀ r (hr : r + 1 ≤ p + 1),
      prefixList (r + 1) hr = prefixList r (by omega) ++ [⟨r, List.mem_range.mpr (by omega)⟩] := by
    intro r hr
    apply List.ext_getElem
    · simp [prefixList]
    · intro k hk1 _
      simp only [prefixList, List.length_map, List.length_attach, List.length_range] at hk1
      by_cases hkr : k < r
      · rw [List.getElem_append_left (by simp [prefixList, hkr])]; simp [prefixList]
      · have hkeq : k = r := by omega
        subst hkeq
        rw [List.getElem_append_right (by simp [prefixList])]; simp [prefixList]
  have hstep_all : ∀ r (hr : r ≤ p + 1),
      IsLZ77History (vHeadEdited p) (((prefixList r hr).map triple).flatten) ∧
      IsLZ77Exhaustive [] (ws₁ ++ ((prefixList r hr).map triple).flatten) := by
    intro r hr
    induction r with
    | zero =>
      simp [prefixList, ws₁, isLZ77Exhaustive_lz77Parse]
    | succ r ih =>
      obtain ⟨hhist_r, hex_r⟩ := ih (by omega)
      let is_prev := prefixList r (by omega)
      let iv_r : {i // i ∈ List.range (p + 1)} := ⟨r, List.mem_range.mpr (by omega)⟩
      rw [hprefix_succ r hr, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton]
      set H_r : List (VSym p) := vHeadEdited p ++ ((is_prev.map triple).flatten).flatten
      have hdelim_Hr : ∀ u : List (VSym p),
          (∀ x ∈ u, isEDelim x = false) → (VSym.d ∈ u) →
          u <:+: H_r → ∃ j < r, u <:+: vCore p j := by
        intro u hu_nd hd_in hinf
        have hrec : ∀ (k : ℕ) (hk : k ≤ r),
            u <:+: vHeadEdited p ++
              (((prefixList k (hk.trans (by omega))).map triple).flatten).flatten →
            ∃ j < k, u <:+: vCore p j := by
          intro k hk
          induction k with
          | zero =>
            simp only [prefixList, List.range_zero, List.attach_nil, List.map_nil,
              List.flatten_nil, List.append_nil]
            intro hinf0
            exfalso
            have hmem := hinf0.subset hd_in
            simp [vHeadEdited] at hmem
          | succ k ihk =>
            intro hinf_k1
            rw [hprefix_succ k (hk.trans (by omega))] at hinf_k1
            simp only [List.map_append, List.map_singleton, List.flatten_append,
              List.flatten_cons, List.flatten_nil, List.append_nil, hfl_triple] at hinf_k1
            let is_k := prefixList k (by omega)
            have hprev_end_e : ∃ X d_e,
                vHeadEdited p ++ ((is_k.map triple).flatten).flatten = X ++ [VSym.e d_e] := by
              rcases Nat.eq_zero_or_pos k with rfl | hkpos
              · refine ⟨List.replicate p VSym.c ++ [VSym.f, VSym.f] ++ List.replicate (p +
                1) VSym.c,
                  ⟨p + 1, by omega⟩, by simp [is_k, prefixList, vHeadEdited, List.append_assoc]⟩
              · obtain ⟨k₀, rfl⟩ : ∃ k₀, k = k₀ + 1 := ⟨k - 1, by omega⟩
                let is_k₀ := prefixList k₀ (by omega)
                refine ⟨vHeadEdited p ++ ((is_k₀.map triple).flatten).flatten ++ vCore p k₀,
                  ⟨k₀, by omega⟩, ?_⟩
                dsimp only [is_k, is_k₀]
                rw [hprefix_succ k₀ (by omega)]
                simp [List.map_append, List.flatten_append, hfl_triple, vBlock, List.append_assoc]
            have hinf_no_tail : u <:+:
                (vHeadEdited p ++ ((is_k.map triple).flatten).flatten) ++ vCore p k := by
              have hinf_reassoc : u <:+:
                  ((vHeadEdited p ++ ((is_k.map triple).flatten).flatten) ++ vCore p k) ++
                    [VSym.e ⟨k, by omega⟩] ++ [] := by
                simpa only [vBlock, List.append_assoc, List.append_nil] using hinf_k1
              have h1 := (isInfix_append_delim_iff (Y := []) hu_nd
                (d := VSym.e ⟨k, by omega⟩) rfl).mp hinf_reassoc
              rcases h1 with hL | hnil
              · exact hL
              · simp only [List.infix_nil] at hnil
                subst hnil; simp at hd_in
            obtain ⟨X, d_e, hXeq⟩ := hprev_end_e
            rw [hXeq] at hinf_no_tail
            have h2 := (isInfix_append_delim_iff hu_nd (d := VSym.e d_e) rfl).mp hinf_no_tail
            rcases h2 with hX | hcore_k
            · have hprev_inf : u <:+: vHeadEdited p ++ ((is_k.map triple).flatten).flatten :=
                hXeq ▸ (hX.trans ⟨[], [VSym.e d_e], by simp⟩)
              obtain ⟨j, hjk, hj_inf⟩ := ihk (by omega) hprev_inf
              exact ⟨j, by omega, hj_inf⟩
            · exact ⟨k, by omega, hcore_k⟩
        exact hrec r le_rfl hinf
      have hHr_end : ∃ X d_e, H_r = X ++ [VSym.e d_e] ∧ VSym.e d_e ∉ X := by
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · refine ⟨List.replicate p VSym.c ++ [VSym.f, VSym.f] ++ List.replicate (p + 1) VSym.c,
            ⟨p + 1, by omega⟩, ?_, by simp⟩
          simp [H_r, is_prev, prefixList, vHeadEdited, List.append_assoc]
        · obtain ⟨r₀, rfl⟩ : ∃ r₀, r = r₀ + 1 := ⟨r - 1, by omega⟩
          let is_r₀ := prefixList r₀ (by omega)
          refine ⟨vHeadEdited p ++ ((is_r₀.map triple).flatten).flatten ++ vCore p r₀,
            ⟨r₀, by omega⟩, ?_, ?_⟩
          · dsimp only [H_r, is_prev]
            rw [hprefix_succ r₀ (by omega)]
            simp [List.map_append, List.flatten_append, hfl_triple, vBlock, List.append_assoc,
              is_r₀]
          · intro hmem
            rcases List.mem_append.mp hmem with h1 | hc_mem
            · rcases List.mem_append.mp h1 with hhead | hmid
              · simp [vHeadEdited] at hhead
                omega
              · simp only [is_r₀, prefixList, List.mem_flatten, List.mem_map, List.mem_attach,
                  true_and, Subtype.exists, Subtype.mk.injEq, List.mem_range] at hmid
                obtain ⟨_, ⟨_, ⟨_, _, ⟨j, hj_lt_r0, rfl⟩, rfl⟩, htr⟩, hq_mem⟩ := hmid
                simp only [triple, List.mem_cons, List.not_mem_nil, or_false] at htr
                rcases htr with rfl | rfl | rfl
                · simp at hq_mem
                · simp at hq_mem
                · simp only [List.mem_singleton, VSym.e.injEq, Fin.mk.injEq] at hq_mem
                  omega
            · simp [vCore] at hc_mem
      have hhist_triple : IsLZ77History H_r (triple iv_r) := by
        dsimp only [triple, iv_r]
        rw [isLZ77History_cons]
        refine ⟨by simp, ?_, ?_⟩
        · rw [List.dropLast_concat]
          have hcp : List.replicate r (VSym.c (p := p)) <:+: List.replicate p VSym.c :=
            ⟨[], List.replicate (p - r) VSym.c,
              by rw [List.nil_append, ← List.replicate_add, Nat.add_sub_of_le (by omega)]⟩
          have hhead_inf : List.replicate p (VSym.c (p := p)) <:+: H_r :=
            ⟨[], ([VSym.f (p := p), VSym.f] ++ List.replicate (p + 1) VSym.c ++
              [VSym.e ⟨p + 1, by omega⟩]) ++ ((is_prev.map triple).flatten).flatten,
              by simp [H_r, vHeadEdited, List.append_assoc]⟩
          exact hcp.trans hhead_inf
        · rw [isLZ77History_cons]
          refine ⟨by simp, ?_, by simp [isLZ77History_cons]⟩
          have hdrop2 : ([VSym.d (p := p)] ++ List.replicate (r + 1) VSym.c).dropLast =
              [VSym.d] ++ List.replicate r VSym.c := by
            rw [List.replicate_succ', ← List.append_assoc, List.dropLast_concat]
          rw [hdrop2]
          rcases Nat.eq_zero_or_pos r with rfl | hrpos
          · simp only [List.replicate_zero, List.append_nil]
            exact ⟨H_r, [], by simp⟩
          · obtain ⟨r₀, rfl⟩ : ∃ r₀, r = r₀ + 1 := ⟨r - 1, by omega⟩
            have hmem_prev : triple ⟨r₀, List.mem_range.mpr (by omega)⟩ ∈ is_prev.map triple := by
              apply List.mem_map.mpr
              refine ⟨⟨r₀, List.mem_range.mpr (by omega)⟩, ?_, rfl⟩
              simp only [is_prev, prefixList, List.mem_map, List.mem_attach, true_and,
                Subtype.exists, List.mem_range]
              exact ⟨r₀, by omega, rfl⟩
            obtain ⟨s_tr, t_tr, htr_eq⟩ := List.append_of_mem hmem_prev
            have hmid_inf : [VSym.d (p := p)] ++ List.replicate (r₀ + 1) VSym.c <:+:
                ((is_prev.map triple).flatten).flatten := by
              rw [htr_eq, List.flatten_append, List.flatten_cons, List.flatten_append,
                List.flatten_append]
              refine ⟨s_tr.flatten.flatten ++ (List.replicate r₀ VSym.c ++ [VSym.d]),
                [VSym.e ⟨r₀, by omega⟩] ++ t_tr.flatten.flatten, ?_⟩
              simp [triple, List.append_assoc]
            exact hmid_inf.trans ⟨vHeadEdited p,
              List.replicate (r₀ + 1) VSym.c ++ [VSym.d],
              by simp [H_r, List.append_assoc]⟩
      refine ⟨by rw [isLZ77History_append]; exact ⟨hhist_r, hhist_triple⟩, ?_⟩
      rw [← List.append_assoc]
      refine isLZ77Exhaustive_of_append [] (ws₁ ++ (is_prev.map triple).flatten) (triple iv_r)
        hex_r (fun _ p_pre p_last heq ↦ ?_) ?_
      · obtain ⟨X, d_e, hHr_X, hnotX⟩ := hHr_end
        have hfl_prev : (ws₁ ++ (is_prev.map triple).flatten).flatten = X ++ [VSym.e d_e] := by
          rw [List.flatten_append, flatten_lz77Parse, ← hHr_X]
        have hne_all : ∀ q ∈ ws₁ ++ (is_prev.map triple).flatten, q ≠ [] := by
          intro q hmem
          rcases List.mem_append.mp hmem with hm1 | hm2
          · exact ne_nil_of_mem_lz77Parse hm1
          · simp only [List.mem_flatten, List.mem_map] at hm2
            obtain ⟨_, ⟨⟨j, _⟩, _, rfl⟩, htr⟩ := hm2
            simp only [triple, List.mem_cons, List.not_mem_nil, or_false] at htr
            rcases htr with rfl | rfl | rfl <;> simp
        simpa using last_phrase_not_isInfix_of_fresh_last hfl_prev hnotX hne_all heq
      · have hfl_prev : [] ++ (ws₁ ++ (is_prev.map triple).flatten).flatten = H_r := by
          simp [ws₁, H_r, List.flatten_append, flatten_lz77Parse]
        rw [hfl_prev]
        dsimp only [triple, iv_r]
        rw [isLZ77Exhaustive_cons]
        refine ⟨fun _ hinf1 ↦ ?_, ?_⟩
        · obtain ⟨j, hjr, hj_inf⟩ := hdelim_Hr _
            (by
              intro x hx
              simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
              rcases hx with ⟨_, rfl⟩ | rfl <;> rfl)
            (by simp) hinf1
          exact not_ci_d_isInfix_vCore hjr hj_inf
        · rw [isLZ77Exhaustive_cons]
          refine ⟨fun _ hinf2 ↦ ?_, by simp⟩
          obtain ⟨X, d_e, hHr_X, _⟩ := hHr_end
          rw [hHr_X] at hinf2
          have hnd2 : ∀ x ∈ ([VSym.d (p := p)] ++ List.replicate (r + 1) VSym.c),
              isEDelim x = false := by
            intro x hx
            simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
            rcases hx with rfl | ⟨_, rfl⟩ <;> rfl
          have hsplit2 := (isInfix_append_delim_iff hnd2 (d := VSym.e d_e) rfl).mp hinf2
          rcases hsplit2 with hX | hp1
          · have hHr_inf : [VSym.d (p := p)] ++ List.replicate (r + 1) VSym.c <:+: H_r :=
              hHr_X ▸ (hX.trans ⟨[], [VSym.e d_e], by simp⟩)
            obtain ⟨j, hjr, hj_inf⟩ := hdelim_Hr _ hnd2 (by simp) hHr_inf
            exact not_d_ci1_isInfix_vCore hjr hj_inf
          · have hlen_le := hp1.length_le
            simp at hlen_le
  obtain ⟨hhist_full, hex_full⟩ := hstep_all (p + 1) le_rfl
  have hid : prefixList (p + 1) le_rfl = (List.range (p + 1)).attach := by
    apply List.ext_getElem <;> simp [prefixList]
  rw [hid] at hhist_full hex_full
  refine lz77Parse_eq_of_isLZ77Exhaustive hfl ?_ hex_full
  rw [isLZ77History_append, flatten_lz77Parse, List.nil_append]
  exact ⟨isLZ77History_lz77Parse _, hhist_full⟩

/-- `vTail p` ends with `VSym.e ⟨p, _⟩`, which occurs nowhere earlier in `vTail p`. -/
theorem vTail_end_fresh (p : ℕ) :
    ∃ init, vTail p = init ++ [VSym.e ⟨p, by omega⟩] ∧ VSym.e ⟨p, by omega⟩ ∉ init := by
  let is_p := (List.range p).attach.map fun ⟨i, hi⟩ ↦
    (⟨i, List.mem_range.mpr (lt_of_lt_of_le (List.mem_range.mp hi) (by omega))⟩ :
      {i // i ∈ List.range (p + 1)})
  let iv_p : {i // i ∈ List.range (p + 1)} := ⟨p, List.mem_range.mpr (by omega)⟩
  have hsp : (List.range (p + 1)).attach = is_p ++ [iv_p] := by
    apply List.ext_getElem
    · simp [is_p]
    · intro z hz1 _
      simp only [List.length_attach, List.length_range] at hz1
      by_cases hzp : z < p
      · rw [List.getElem_append_left (by simp [is_p, hzp])]; simp [is_p]
      · have hzeq : z = p := by omega
        subst hzeq
        rw [List.getElem_append_right (by simp [is_p])]; simp [is_p, iv_p]
  refine ⟨(is_p.map fun ⟨i, hi⟩ ↦ vBlock p i ⟨i, by simp at hi; omega⟩).flatten ++ vCore p p,
    ?_, ?_⟩
  · unfold vTail
    rw [hsp, List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton]
    simp [vBlock, List.append_assoc, iv_p]
  · intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · simp only [is_p, List.mem_flatten, List.mem_map, List.mem_attach, true_and, Subtype.exists,
        Subtype.mk.injEq, List.mem_range] at h1
      obtain ⟨_, ⟨_, _, ⟨i, hi_lt_p, rfl⟩, rfl⟩, hblk⟩ := h1
      simp [vBlock, vCore] at hblk
      omega
    · simp [vCore] at h2

/-- `uWord m k'` is always nonempty. -/
theorem uWord_ne_nil (m k' : ℕ) : uWord m k' ≠ [] := by
  simp [uWord, uBlock, List.range_succ, uSubPhrase]

/-- `vWord p` is always nonempty. -/
theorem vWord_ne_nil (p : ℕ) : vWord p ≠ [] := by
  simp [vWord, vBlock]

/-- `vWord p` ends with `VSym.e ⟨p, _⟩`, which occurs nowhere earlier in `vWord p`. -/
theorem vWord_end_fresh (p : ℕ) :
    ∃ u_init sym, vWord p = u_init ++ [sym] ∧ sym ∉ u_init := by
  obtain ⟨t_init, ht_eq, ht_not⟩ := vTail_end_fresh p
  refine ⟨vBlock p p ⟨p + 1, by omega⟩ ++ t_init, VSym.e ⟨p, by omega⟩, ?_, ?_⟩
  · simp [vWord, ht_eq, List.append_assoc]
  · intro hmem
    rcases List.mem_append.mp hmem with hh | ht
    · simp [vBlock, vCore] at hh
    · exact ht_not ht

/-- `vEdited p` ends with `VSym.e ⟨p, _⟩`, which occurs nowhere earlier in `vEdited p`. -/
theorem vEdited_end_fresh (p : ℕ) :
    ∃ u_init sym, vEdited p = u_init ++ [sym] ∧ sym ∉ u_init := by
  obtain ⟨t_init, ht_eq, ht_not⟩ := vTail_end_fresh p
  refine ⟨vHeadEdited p ++ t_init, VSym.e ⟨p, by omega⟩, ?_, ?_⟩
  · simp [vEdited, ht_eq, List.append_assoc]
  · intro hmem
    rcases List.mem_append.mp hmem with hh | ht
    · simp [vHeadEdited] at hh
    · exact ht_not ht

/-- Length bounds `(p + 1)^2 ≤ (vWord p).length ≤ (p + 4)^2`. -/
theorem length_vWord_le (p : ℕ) :
    (vWord p).length ≤ (p + 4) ^ 2 ∧ (p + 1) ^ 2 ≤ (vWord p).length := by
  have htail_len : (vTail p).length = (p + 1) * (p + 4) := by
    have h1 : (vTail p).length = ((List.range (p + 1)).map fun i ↦ 2 * i + 4).sum := by
      unfold vTail
      rw [List.length_flatten, List.map_map]
      have hattach : ∀ (l : List ℕ) (f : {x // x ∈ l} → ℕ) (g : ℕ → ℕ),
          (∀ x hx, f ⟨x, hx⟩ = g x) → (l.attach.map f).sum = (l.map g).sum := by
        intro l f g hfg
        have hmap_eq : l.attach.map f = l.map g := by
          apply List.ext_getElem
          · simp
          · intro i hi _
            simp only [List.getElem_map, List.getElem_attach]
            exact hfg _ _
        rw [hmap_eq]
      refine hattach _ _ _ fun i _ ↦ ?_
      simp [vBlock, vCore]
      omega
    rw [h1]
    clear h1
    induction p with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, ih]
      ring
  have hv_len : (vWord p).length = (2 * p + 4) + (p + 1) * (p + 4) := by
    rw [vWord, List.length_append, htail_len]
    simp [vBlock, vCore]
    omega
  rw [hv_len]
  exact ⟨by nlinarith, by nlinarith⟩

end Papers.arxiv_2602_19649
