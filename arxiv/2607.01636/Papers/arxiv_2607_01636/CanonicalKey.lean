module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuta Tsuruzono, Hiroki Arimura, Shunsuke
   Inenaga, "Output-Sensitive Construction of CDAWGs from BWT-Runs", arXiv:2607.01636,
   https://arxiv.org/abs/2607.01636. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.SuffixArray.Search
public import Papers.arxiv_2607_01636.Automata
public import Papers.arxiv_2607_01636.LeftGrowth
import Mathlib.Data.Finset.Max

/-!
# Canonical Keys, Canonical Target Equivalence (Lemma 5), and Maximal-Repeat Reachability

This module formalizes the canonical-key representation and maximal-repeat reachability of
Sections 4–5 of `arXiv:2607.01636`:

* `CanonicalKey`: lexicographically ordered `(L, R, depth)` canonical keys identifying maximal
  repeats (`canonicalKeyOf`, `keyStr`, `canonicalKeyOf_eq_of_isSARange`, `canonicalKeyOf_inj`,
  `canonicalKeyOf_nil`).
* **Lemma 5** (`lem:canonical-target`, `IsMarkedString.canonicalTarget_spec`): `h = bothClosure T
  (a :: w)` is the unique maximal repeat reached from `aw` by unary right-closure followed by
  suffix-tree subtree-isomorphism merging, and two non-sink extensions reach the same CDAWG node
  iff their canonical keys agree.
* **Reachability** (`IsMarkedString.exists_mrep_pred_of_ne_nil`): every non-empty maximal repeat
  of `T = $S#` is reachable from `[]` by a strictly length-increasing sequence of left-extension
  closures (`bothClosure T (a :: u)`).
-/

public section

namespace Papers.arxiv_2607_01636

open Cslib.Algorithms.Lean.SuffixArray

/-! ## Canonical Keys (`\mathsf{key}(w) = (L, R, |w|)`) -/

section CanonicalKeys

/-- Canonical key `(lo, hi, depth)` identifying a suffix-array interval `[lo, hi]` together with
the string depth `depth` (Section 4–5 of `arXiv:2607.01636`). -/
@[ext]
structure CanonicalKey where
  /-- Left endpoint `L` of the closed suffix-array interval `[L, R]`. -/
  lo : ℕ
  /-- Right endpoint `R` of the closed suffix-array interval `[L, R]`. -/
  hi : ℕ
  /-- String depth `|w|`. -/
  depth : ℕ
  deriving DecidableEq, Repr

/-- Lexicographic `≤` on `CanonicalKey`. -/
instance : LE CanonicalKey where
  le a b := a.lo < b.lo ∨ (a.lo = b.lo ∧ (a.hi < b.hi ∨ (a.hi = b.hi ∧ a.depth ≤ b.depth)))

/-- Lexicographic `<` on `CanonicalKey`. -/
instance : LT CanonicalKey where
  lt a b := a.lo < b.lo ∨ (a.lo = b.lo ∧ (a.hi < b.hi ∨ (a.hi = b.hi ∧ a.depth < b.depth)))

/-- Decidable lexicographic `≤` on `CanonicalKey`. -/
instance : DecidableLE CanonicalKey := fun a b ↦
  inferInstanceAs
    (Decidable (a.lo < b.lo ∨ (a.lo = b.lo ∧ (a.hi < b.hi ∨ (a.hi = b.hi ∧ a.depth ≤ b.depth)))))

/-- Decidable lexicographic `<` on `CanonicalKey`. -/
instance : DecidableLT CanonicalKey := fun a b ↦
  inferInstanceAs
    (Decidable (a.lo < b.lo ∨ (a.lo = b.lo ∧ (a.hi < b.hi ∨ (a.hi = b.hi ∧ a.depth < b.depth)))))

/-- Computable lexicographic `LinearOrder` on `CanonicalKey`, used directly by
`Cslib.Algorithms.Lean.TimeM.mergeSort`. -/
instance : LinearOrder CanonicalKey where
  le_refl a := Or.inr ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩
  le_trans a b c hab hbc := by
    rcases hab with h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩ <;> rcases hbc with g1 | ⟨g1, g2 | ⟨g2, g3⟩⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, Or.inl (by omega)⟩
    · exact Or.inr ⟨by omega, Or.inl (by omega)⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, Or.inl (by omega)⟩
    · exact Or.inr ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
  le_antisymm a b hab hba := by
    apply CanonicalKey.ext
    · rcases hab with h1 | ⟨h1, _⟩ <;> rcases hba with g1 | ⟨g1, _⟩ <;> omega
    · rcases hab with h1 | ⟨h1, h2 | ⟨h2, _⟩⟩ <;> rcases hba with g1 | ⟨g1, g2 | ⟨g2, _⟩⟩ <;> omega
    · rcases hab with h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩ <;> rcases hba with g1 | ⟨g1, g2 | ⟨g2, g3⟩⟩ <;>
        omega
  le_total a b := by
    rcases lt_trichotomy a.lo b.lo with h1 | h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases lt_trichotomy a.hi b.hi with h2 | h2 | h2
      · exact Or.inl (Or.inr ⟨h1, Or.inl h2⟩)
      · rcases le_total a.depth b.depth with h3 | h3
        · exact Or.inl (Or.inr ⟨h1, Or.inr ⟨h2, h3⟩⟩)
        · exact Or.inr (Or.inr ⟨h1.symm, Or.inr ⟨h2.symm, h3⟩⟩)
      · exact Or.inr (Or.inr ⟨h1.symm, Or.inl h2⟩)
    · exact Or.inr (Or.inl h1)
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · rcases h with h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, Or.inl h2⟩
        · exact Or.inr ⟨h1, Or.inr ⟨h2, h3.le⟩⟩
      · intro hge
        rcases h with h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩ <;> rcases hge with g1 | ⟨g1, g2 | ⟨g2, g3⟩⟩ <;>
          omega
    · rintro ⟨hle, hnot⟩
      rcases hle with h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, Or.inl h2⟩
      · refine Or.inr ⟨h1, Or.inr ⟨h2, ?_⟩⟩
        by_contra hge
        exact hnot (Or.inr ⟨h1.symm, Or.inr ⟨h2.symm, by omega⟩⟩)
  toDecidableLE := inferInstance
  toDecidableEq := inferInstance
  toDecidableLT := inferInstance

variable {α : Type} [LinearOrder α]

/-- The canonical key `(L, R, |w|)` of a substring `w` of `T`, computed directly via
`Cslib.Algorithms.Lean.SuffixArray.search`. -/
def canonicalKeyOf (T w : List α) : CanonicalKey :=
  let rng := search T (suffixArray T) w
  ⟨rng.1, rng.2 - 1, w.length⟩

/-- Recover the substring of `T` represented by a canonical key `k = (L, R, depth)`: the length-
`depth` prefix of suffix `SA[L]`. -/
def keyStr (T : List α) (k : CanonicalKey) : List α :=
  (T.drop ((suffixArray T)[k.lo]!)).take k.depth

/-- Whenever `[L, R]` is the closed suffix-array interval of `w` in `T`, `canonicalKeyOf T w`
equals `⟨L, R, w.length⟩`. -/
theorem canonicalKeyOf_eq_of_isSARange {T w : List α} {L R : ℕ} (hrng : IsSARange T w L R) :
    canonicalKeyOf T w = ⟨L, R, w.length⟩ := by
  obtain ⟨hLR, hR, hspec⟩ := isSARange_iff.mp hrng
  have hsa := isSuffixArray_suffixArray T
  have hsalen := hsa.length_eq
  have hsearch := search_spec hsa w
  set lo := (search T (suffixArray T) w).1
  set hi := (search T (suffixArray T) w).2
  have hlo_le : lo ≤ hi := hsearch.1
  have hhi_le : hi ≤ T.length := by rw [← hsalen]; exact hsearch.2.1
  have hiff : ∀ r < T.length, (L ≤ r ∧ r ≤ R) ↔ (lo ≤ r ∧ r < hi) := by
    intro r hr
    have hr' : r < (suffixArray T).length := by omega
    rw [← hspec r hr', hsearch.2.2 r hr']
  have hL_in : lo ≤ L ∧ L < hi := (hiff L (by omega)).mp ⟨le_rfl, hLR⟩
  have hR_in : lo ≤ R ∧ R < hi := (hiff R hR).mp ⟨hLR, le_rfl⟩
  have hlo_in : L ≤ lo ∧ lo ≤ R := (hiff lo (by omega)).mpr ⟨le_rfl, by omega⟩
  have hhi1_in : L ≤ hi - 1 ∧ hi - 1 ≤ R := (hiff (hi - 1) (by omega)).mpr ⟨by omega, by omega⟩
  have hlo_eq : lo = L := by omega
  have hhi_eq : hi - 1 = R := by omega
  exact CanonicalKey.ext hlo_eq hhi_eq rfl

/-- `keyStr` inverts `canonicalKeyOf` on every substring of a non-empty string `T`. -/
theorem keyStr_canonicalKeyOf {T w : List α} (hT : T ≠ []) (hw : IsSubstr T w) :
    keyStr T (canonicalKeyOf T w) = w := by
  obtain ⟨L, R, hrng⟩ := exists_isSARange_of_isSubstr hT hw
  rw [canonicalKeyOf_eq_of_isSARange hrng]
  unfold keyStr
  have hL : L < (suffixArray T).length := by
    rw [length_suffixArray]
    have := (isSARange_iff.mp hrng).1
    have := (isSARange_iff.mp hrng).2.1
    omega
  rw [getElem!_pos (suffixArray T) L hL]
  exact (eq_take_drop_of_isSARange hrng).symm

/-- Canonical keys are injective on substrings of any non-empty string `T`. -/
theorem canonicalKeyOf_inj {T w₁ w₂ : List α} (hT : T ≠ [])
    (hw₁ : IsSubstr T w₁) (hw₂ : IsSubstr T w₂)
    (heq : canonicalKeyOf T w₁ = canonicalKeyOf T w₂) : w₁ = w₂ := by
  calc w₁ = keyStr T (canonicalKeyOf T w₁) := (keyStr_canonicalKeyOf hT hw₁).symm
    _ = keyStr T (canonicalKeyOf T w₂) := congrArg (keyStr T) heq
    _ = w₂ := keyStr_canonicalKeyOf hT hw₂

/-- The canonical key of `[]` in any non-empty string `T` is `⟨0, T.length - 1, 0⟩`. -/
theorem canonicalKeyOf_nil {T : List α} (hT : T ≠ []) :
    canonicalKeyOf T [] = ⟨0, T.length - 1, 0⟩ :=
  canonicalKeyOf_eq_of_isSARange (isSARange_nil hT)

end CanonicalKeys

/-! ## Lemma 5 (`lem:canonical-target`) and Reachability of `MRep(T)` -/

section CanonicalTargetAndReachability

variable {α : Type} [LinearOrder α] {S T : List α} {dollar hsh : α}

/-- **Lemma 5**: Let `w ∈ MRep(T)` and `a ∈ lChar T w` such that
`a :: w` occurs at least twice in `T = $S#`. Let `q = rightClosure T (a :: w)` and
`hNode = bothClosure T (a :: w)`. Then:
1. `q` is right-maximal with `startPositions T q = startPositions T (a :: w)` (unary right-closure
   path from `a :: w` to `q`), and `hNode` is a maximal repeat of `T`.
2. The rooted suffix-tree subtrees below `q` and `hNode` are label-isomorphic, and `hNode` is the
   unique maximal repeat of `T` whose suffix-tree subtree is isomorphic to `q`'s.
3. For any two non-sink maximal-repeat extensions `(w₁, a₁)` and `(w₂, a₂)`, their right-closures
   have isomorphic rooted suffix-tree subtrees iff their canonical keys `canonicalKeyOf T h₁` and
   `canonicalKeyOf T h₂` are equal (and iff `h₁ = h₂`). -/
theorem IsMarkedString.canonicalTarget_spec (h : IsMarkedString S dollar hsh T)
    {w : List α} (_hw : IsMaximalRepeat T w) {a : α} (ha : a ∈ lChar T w)
    (hocc2 : 2 ≤ occ T (a :: w)) :
    let q := rightClosure T (a :: w)
    let hNode := bothClosure T (a :: w)
    ∃ (hq : IsRightMaximal T q) (hh : IsMaximalRepeat T hNode),
      startPositions T q = startPositions T (a :: w) ∧
      SuffixSubtreeIso T q hNode hq.isSubstr hh.isSubstr ∧
      (∀ u : List α, (hu : IsMaximalRepeat T u) →
        (SuffixSubtreeIso T q u hq.isSubstr hu.isSubstr ↔ u = hNode)) ∧
      (∀ {w₂ : List α} {a₂ : α}, IsMaximalRepeat T w₂ → a₂ ∈ lChar T w₂ →
        (hocc₂ : 2 ≤ occ T (a₂ :: w₂)) →
        let q₂ := rightClosure T (a₂ :: w₂)
        let h₂ := bothClosure T (a₂ :: w₂)
        (SuffixSubtreeIso T q q₂ hq.isSubstr
            (h.isRightMaximal_rightClosure hocc₂).isSubstr ↔
          canonicalKeyOf T hNode = canonicalKeyOf T h₂) ∧
        (canonicalKeyOf T hNode = canonicalKeyOf T h₂ ↔ hNode = h₂)) := by
  have haw : IsSubstr T (a :: w) := mem_lChar_iff.mp ha
  set q := rightClosure T (a :: w) with hq_def
  set hNode := bothClosure T (a :: w) with hh_def
  have hq : IsRightMaximal T q := h.isRightMaximal_rightClosure hocc2
  have hh : IsMaximalRepeat T hNode := h.isMaximalRepeat_bothClosure hocc2
  have hh_eq : hNode = leftClosure T q := bothClosure_eq T (a :: w)
  have hiso : SuffixSubtreeIso T q hNode hq.isSubstr hh.isSubstr := by
    rw [h.suffixSubtreeIso_iff_leftClosure_eq hq hh.rightMaximal, ← hh_eq]
    exact (leftClosure_eq_self_of_isLeftMaximal hh.leftMaximal).symm
  refine ⟨hq, hh, startPositions_rightClosure haw, hiso, fun u hu ↦ ?_, ?_⟩
  · rw [h.suffixSubtreeIso_iff_leftClosure_eq hq hu.rightMaximal,
      leftClosure_eq_self_of_isLeftMaximal hu.leftMaximal, ← hh_eq, eq_comm]
  · intro w₂ a₂ _ _ hocc₂
    set q₂ := rightClosure T (a₂ :: w₂)
    set h₂ := bothClosure T (a₂ :: w₂)
    have hq₂ : IsRightMaximal T q₂ := h.isRightMaximal_rightClosure hocc₂
    have hh₂ : IsMaximalRepeat T h₂ := h.isMaximalRepeat_bothClosure hocc₂
    have hkey_iff : canonicalKeyOf T hNode = canonicalKeyOf T h₂ ↔ hNode = h₂ :=
      ⟨canonicalKeyOf_inj h.ne_nil hh.isSubstr hh₂.isSubstr, fun heq ↦ congrArg _ heq⟩
    refine ⟨?_, hkey_iff⟩
    rw [h.suffixSubtreeIso_iff_leftClosure_eq hq hq₂, ← bothClosure_eq, ← bothClosure_eq,
      hkey_iff]

/-- **Reachability step for `MRep(T)`**: Every non-empty maximal repeat `m ∈ MRep(T)` arises as
`bothClosure T (a :: u)` (in fact via a hard Weiner link `rightClosure T (a :: u) = a :: u`) from
a strictly shorter maximal repeat `u ∈ MRep(T)` and `a ∈ lChar T u` with `2 ≤ occ T (a :: u)`. -/
theorem IsMarkedString.exists_mrep_pred_of_ne_nil (h : IsMarkedString S dollar hsh T)
    {m : List α} (hm : IsMaximalRepeat T m) (hmne : m ≠ []) :
    ∃ (u : List α) (a : α),
      IsMaximalRepeat T u ∧ u.length < m.length ∧ a ∈ lChar T u ∧
        2 ≤ occ T (a :: u) ∧ rightClosure T (a :: u) = a :: u ∧ bothClosure T (a :: u) = m := by
  have hocc_m : 2 ≤ occ T m := h.two_le_occ_of_isMaximalRepeat hm
  let P := (Finset.range (m.length + 1)).filter fun k ↦ occ T (m.drop k) = occ T m
  have h0P : 0 ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by simp⟩
  have hPne : P.Nonempty := ⟨0, h0P⟩
  let k₀ := P.max' hPne
  have hk₀_mem := Finset.mem_filter.mp (Finset.max'_mem P hPne)
  have hk₀_le : k₀ ≤ m.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₀_mem.1)
  have hocc_q : occ T (m.drop k₀) = occ T m := hk₀_mem.2
  have hk₀_lt : k₀ < m.length := by
    by_contra hge
    have hk_eq : k₀ = m.length := by omega
    rw [hk_eq, List.drop_length, occ_nil] at hocc_q
    have hocc_le : occ T m ≤ T.length := by
      rw [occ_eq_card_startPositions]
      have hsub : startPositions T m ⊆ Finset.range T.length := fun i hi ↦
        Finset.mem_range.mpr (startPositions_lt_length_of_ne_nil hi hmne)
      exact (Finset.card_le_card hsub).trans (by simp)
    omega
  set q := m.drop k₀
  have hq_ne : q ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    simp only [q, List.length_drop, List.length_nil] at this
    omega
  obtain ⟨a, u, hq_eq⟩ := List.exists_cons_of_ne_nil hq_ne
  have hu_eq : u = m.drop (k₀ + 1) := by
    have h1 := List.drop_eq_getElem_cons hk₀_lt
    have h2 : a :: u = m[k₀]'hk₀_lt :: m.drop (k₀ + 1) := hq_eq.symm.trans h1
    exact (List.cons.inj h2).2
  have hu_len : u.length < m.length := by
    rw [hu_eq, List.length_drop]; omega
  have hq_suf_m : q <:+ m := List.drop_suffix k₀ m
  have hq_sub : IsSubstr T q := hq_suf_m.isInfix.trans hm.isSubstr
  have hend_q : endPositions T q = endPositions T m := by
    have hsub := endPositions_suffix_subset (S := T) hq_suf_m
    have hcard : (endPositions T q).card ≤ (endPositions T m).card := by
      rw [card_endPositions_eq_occ, card_endPositions_eq_occ, hocc_q]
    exact (Finset.eq_of_subset_of_card_le hsub hcard).symm
  have hrm_q : IsRightMaximal T q := by
    rw [isRightMaximal_iff]
    refine ⟨hq_sub, ?_⟩
    rw [rChar_eq_of_endPositions_eq hend_q]
    exact hm.rightMaximal.two_le_card
  have hu_suf_q : u <:+ q := by rw [hq_eq]; exact List.suffix_cons a u
  have hu_sub : IsSubstr T u := hu_suf_q.isInfix.trans hq_sub
  have hrm_u : IsRightMaximal T u := by
    rw [isRightMaximal_iff]
    exact ⟨hu_sub, hrm_q.two_le_card.trans (Finset.card_le_card (rChar_subset_of_suffix hu_suf_q))⟩
  have hocc_lt : occ T q < occ T u := by
    have hle := occ_le_of_suffix (S := T) hu_suf_q
    rcases eq_or_lt_of_le hle with heq | hlt
    · exfalso
      have hmem1 : k₀ + 1 ∈ P := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by rw [← hu_eq, ← heq, hocc_q]⟩
      have hle_max : k₀ + 1 ≤ k₀ := Finset.le_max' P _ hmem1
      omega
    · exact hlt
  have hlm_u : IsLeftMaximal T u := by
    rcases eq_or_ne u [] with rfl | hune
    · exact h.isMaximalRepeat_nil.leftMaximal
    · rw [isLeftMaximal_iff]
      refine ⟨hu_sub, ?_⟩
      by_contra hlt2
      have hcard_le1 : (lChar T u).card ≤ 1 := by omega
      have ha_mem : a ∈ lChar T u := mem_lChar_iff.mpr (hq_eq ▸ hq_sub)
      have hlchar_eq : lChar T u = {a} := by
        ext c
        simp only [Finset.mem_singleton]
        constructor
        · intro hc
          exact Finset.card_le_one.mp hcard_le1 _ hc _ ha_mem
        · rintro rfl; exact ha_mem
      have hsub_pos : startPositions T u ⊆ (startPositions T (a :: u)).image (· + 1) := by
        intro i hi
        have hi_pos : 0 < i :=
          h.pos_of_mem_startPositions_of_two_le_occ hune (by omega) hi
        have hilt : i - 1 < T.length := by have := (mem_startPositions_iff.mp hi).1; omega
        set c := T[i - 1]'hilt
        have hpre_c : c :: u <+: T.drop (i - 1) := by
          rw [List.drop_eq_getElem_cons hilt, List.cons_prefix_cons]
          refine ⟨rfl, ?_⟩
          have hidx : i - 1 + 1 = i := by omega
          rw [hidx]
          exact (mem_startPositions_iff.mp hi).2
        have hc_in : c ∈ lChar T u := mem_lChar_iff.mpr
          (isSubstr_iff_startPositions_nonempty.mpr
            ⟨i - 1, mem_startPositions_iff.mpr ⟨hilt.le, hpre_c⟩⟩)
        rw [hlchar_eq, Finset.mem_singleton] at hc_in
        subst hc_in
        exact Finset.mem_image.mpr
          ⟨i - 1, mem_startPositions_iff.mpr ⟨hilt.le, hpre_c⟩, by omega⟩
      have hocc_le_au : occ T u ≤ occ T (a :: u) := by
        rw [occ_eq_card_startPositions, occ_eq_card_startPositions]
        exact (Finset.card_le_card hsub_pos).trans Finset.card_image_le
      rw [← hq_eq] at hocc_le_au
      omega
  have hrc_au : rightClosure T (a :: u) = a :: u :=
    rightClosure_eq_self_of_isRightMaximal (hq_eq ▸ hrm_q)
  have hlc_q : leftClosure T q = m :=
    (eq_leftClosure_of_isLeftMaximal hq_sub hm.leftMaximal hq_suf_m hocc_q.symm).symm
  have hocc_au : 2 ≤ occ T (a :: u) := by rw [← hq_eq, hocc_q]; exact hocc_m
  refine ⟨u, a, (isMaximalRepeat_iff T u).mpr ⟨hlm_u, hrm_u⟩, hu_len,
    mem_lChar_iff.mpr (hq_eq ▸ hq_sub), hocc_au, hrc_au, ?_⟩
  rw [bothClosure_eq, hrc_au, ← hq_eq, hlc_q]

end CanonicalTargetAndReachability

end Papers.arxiv_2607_01636
