module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Grätz, "A Denotational Semantics for
   Synchronized Regular Expressions (extended version)", arXiv:2608.18007,
   https://arxiv.org/abs/2608.18007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18007.BackrefPersistentInvariants
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# Child-Swap and Heavy-Star Machinery for the Persistent-Memory Disproof

This helper module provides the evaluation-tree predicate `OverlapEvalAt`, child-list swap
concretizations (`overlapSwapStar`), the pigeonhole `Bad`-free interval lemma
(`exists_bad_free_interval`), and the subword delimiter-run utilities used in
`BackrefPersistentDisproof` to prove `not_isFullSynchronized_overlapBackref`.

## Main definitions

* `Papers.arxiv_2608_18007.overlapFullSize`
* `Papers.arxiv_2608_18007.overlapFullSubexprs`
* `Papers.arxiv_2608_18007.OverlapEvalAt`
* `Papers.arxiv_2608_18007.listSwap`
* `Papers.arxiv_2608_18007.overlapSwapStar`
* `Papers.arxiv_2608_18007.heavyBound`
* `Papers.arxiv_2608_18007.delimBound`

## Main results

* `Papers.arxiv_2608_18007.overlapSwapStar_evalFull_isSome`
* `Papers.arxiv_2608_18007.overlapSwapStar_evalFull_eq_small`
* `Papers.arxiv_2608_18007.exists_bad_free_interval`
* `Papers.arxiv_2608_18007.exists_heavy_star`
-/

public section

namespace Papers.arxiv_2608_18007

universe u v

/-! ### Full SRegex Evaluation Tree and Child-Swap Machinery -/

/-- Structural AST size (`≥ 1`) of a full synchronized regular expression. -/
@[expose] def overlapFullSize {α : Type u} {L : Type v} : FullSRegex α L → ℕ
  | .empty | .epsilon | .char _ => 1
  | .concat r s | .alt _ r s => 1 + overlapFullSize r + overlapFullSize s
  | .star _ r | .up r => 1 + overlapFullSize r

/-- Every full sregex has `overlapFullSize ≥ 1`. -/
theorem overlapFullSize_pos {α : Type u} {L : Type v} (s : FullSRegex α L) :
    1 ≤ overlapFullSize s := by
  cases s <;> simp [overlapFullSize] <;> omega

/-- List of all syntactic subexpressions of a full sregex. -/
def overlapFullSubexprs {α : Type u} {L : Type v} : FullSRegex α L → List (FullSRegex α L)
  | e@(.empty) | e@(.epsilon) | e@(.char _) => [e]
  | e@(.concat r s) | e@(.alt _ r s) => e :: (overlapFullSubexprs r ++ overlapFullSubexprs s)
  | e@(.star _ r) | e@(.up r) => e :: overlapFullSubexprs r

/-- The number of syntactic subexpressions equals `overlapFullSize`. -/
theorem overlapFullSubexprs_length {α : Type u} {L : Type v} (s : FullSRegex α L) :
    (overlapFullSubexprs s).length = overlapFullSize s := by
  induction s with
  | empty | epsilon | char => rfl
  | concat r s ihr ihs | alt _ r s ihr ihs =>
    simp [overlapFullSubexprs, overlapFullSize, ihr, ihs]; omega
  | star _ r ihr | up r ihr =>
    simp [overlapFullSubexprs, overlapFullSize, ihr]; omega

private theorem mem_overlapFullSubexprs_self {α : Type u} {L : Type v} (s : FullSRegex α L) :
    s ∈ overlapFullSubexprs s := by
  cases s <;> simp [overlapFullSubexprs]

private theorem mem_overlapFullSubexprs_trans {α : Type u} {L : Type v} {a b c : FullSRegex α L}
    (h1 : a ∈ overlapFullSubexprs b) (h2 : b ∈ overlapFullSubexprs c) :
    a ∈ overlapFullSubexprs c := by
  induction c with
  | empty | epsilon | char =>
    simp only [overlapFullSubexprs, List.mem_singleton] at h2
    subst h2; exact h1
  | concat r s ihr ihs | alt _ r s ihr ihs =>
    simp only [overlapFullSubexprs, List.mem_cons, List.mem_append] at h2 ⊢
    rcases h2 with rfl | h | h
    · simp only [overlapFullSubexprs, List.mem_cons, List.mem_append] at h1; exact h1
    · exact Or.inr (Or.inl (ihr h))
    · exact Or.inr (Or.inr (ihs h))
  | star _ r ihr | up r ihr =>
    simp only [overlapFullSubexprs, List.mem_cons] at h2 ⊢
    rcases h2 with rfl | h
    · simp only [overlapFullSubexprs, List.mem_cons] at h1; exact h1
    · exact Or.inr (ihr h)

/-- Reachability of subexpression `t` at world `v` during evaluation of `root` at world `v₀`. -/
inductive OverlapEvalAt {I : Type u} {L : Type v} (C : Concretization I L) (hfull : C.IsFull) :
    FullSRegex OverlapSym L → I → FullSRegex OverlapSym L → I → Prop where
  /-- Root reaches itself at the same world. -/
  | self (t v) : OverlapEvalAt C hfull t v t v
  /-- Step into the left conjunct of a concatenation. -/
  | concat_left {t₁ t₂ v u w} :
      OverlapEvalAt C hfull t₁ v u w → OverlapEvalAt C hfull (.concat t₁ t₂) v u w
  /-- Step into the right conjunct of a concatenation. -/
  | concat_right {t₁ t₂ v u w} :
      OverlapEvalAt C hfull t₂ v u w → OverlapEvalAt C hfull (.concat t₁ t₂) v u w
  /-- Follow the left branch of an alternation when chosen by `C.alt`. -/
  | alt_left {l t₁ t₂ v u w} :
      C.alt l v = .left → OverlapEvalAt C hfull t₁ v u w →
      OverlapEvalAt C hfull (.alt l t₁ t₂) v u w
  /-- Follow the right branch of an alternation when chosen by `C.alt`. -/
  | alt_right {l t₁ t₂ v u w} :
      C.alt l v = .right → OverlapEvalAt C hfull t₂ v u w →
      OverlapEvalAt C hfull (.alt l t₁ t₂) v u w
  /-- Step into a child world `c ∈ C.star l v` of a Kleene star. -/
  | star_child {l r v c u w} :
      c ∈ C.star l v → OverlapEvalAt C hfull r c u w →
      OverlapEvalAt C hfull (.star l r) v u w
  /-- Step up to `C.parent hfull v` under an up-operator. -/
  | up_parent {r v u w} :
      OverlapEvalAt C hfull r (C.parent hfull v) u w → OverlapEvalAt C hfull (.up r) v u w

/-- Transitivity of `OverlapEvalAt`. -/
theorem OverlapEvalAt.trans {I : Type u} {L : Type v} {C : Concretization I L}
    {hfull : C.IsFull} {t₁ t₂ t₃ : FullSRegex OverlapSym L} {v₁ v₂ v₃ : I}
    (h1 : OverlapEvalAt C hfull t₁ v₁ t₂ v₂) (h2 : OverlapEvalAt C hfull t₂ v₂ t₃ v₃) :
    OverlapEvalAt C hfull t₁ v₁ t₃ v₃ := by
  induction h1 with
  | self => exact h2
  | concat_left _ ih => exact .concat_left (ih h2)
  | concat_right _ ih => exact .concat_right (ih h2)
  | alt_left ha _ ih => exact .alt_left ha (ih h2)
  | alt_right ha _ ih => exact .alt_right ha (ih h2)
  | star_child hc _ ih => exact .star_child hc (ih h2)
  | up_parent _ ih => exact .up_parent (ih h2)

/-- Every reached subexpression belongs to `overlapFullSubexprs root`. -/
theorem OverlapEvalAt.mem_fullSubexprs {I : Type u} {L : Type v} {C : Concretization I L}
    {hfull : C.IsFull} {root t : FullSRegex OverlapSym L} {v₀ v : I}
    (h : OverlapEvalAt C hfull root v₀ t v) : t ∈ overlapFullSubexprs root := by
  induction h with
  | self => exact mem_overlapFullSubexprs_self _
  | concat_left _ ih =>
    exact mem_overlapFullSubexprs_trans ih
      (by simp [overlapFullSubexprs, mem_overlapFullSubexprs_self])
  | concat_right _ ih =>
    exact mem_overlapFullSubexprs_trans ih
      (by simp [overlapFullSubexprs, mem_overlapFullSubexprs_self])
  | alt_left _ _ ih =>
    exact mem_overlapFullSubexprs_trans ih
      (by simp [overlapFullSubexprs, mem_overlapFullSubexprs_self])
  | alt_right _ _ ih =>
    exact mem_overlapFullSubexprs_trans ih
      (by simp [overlapFullSubexprs, mem_overlapFullSubexprs_self])
  | star_child _ _ ih =>
    exact mem_overlapFullSubexprs_trans ih
      (by simp [overlapFullSubexprs, mem_overlapFullSubexprs_self])
  | up_parent _ ih =>
    exact mem_overlapFullSubexprs_trans ih
      (by simp [overlapFullSubexprs, mem_overlapFullSubexprs_self])

/-- Every reached subexpression evaluates to a contiguous subword of the root's output. -/
theorem overlapEvalAt_subword {I : Type u} {L : Type v} {C : Concretization I L}
    {hfull : C.IsFull} {root t : FullSRegex OverlapSym L} {v₀ v : I}
    (h : OverlapEvalAt C hfull root v₀ t v) {W : List OverlapSym}
    (hW : C.evalFull hfull root v₀ = some W) :
    ∃ pre mid suf, C.evalFull hfull t v = some mid ∧ W = pre ++ mid ++ suf := by
  induction h generalizing W with
  | self => exact ⟨[], W, [], hW, by simp⟩
  | concat_left _ ih =>
    rw [Concretization.evalFull_concat_eq_some] at hW
    rcases hW with ⟨w₁, w₂, hw₁, _, rfl⟩
    obtain ⟨pre, mid, suf, hmid, rfl⟩ := ih hw₁
    exact ⟨pre, mid, suf ++ w₂, hmid, by simp [List.append_assoc]⟩
  | concat_right _ ih =>
    rw [Concretization.evalFull_concat_eq_some] at hW
    rcases hW with ⟨w₁, w₂, _, hw₂, rfl⟩
    obtain ⟨pre, mid, suf, hmid, rfl⟩ := ih hw₂
    exact ⟨w₁ ++ pre, mid, suf, hmid, by simp [List.append_assoc]⟩
  | alt_left ha _ ih =>
    rw [Concretization.evalFull_alt_eq, ha] at hW
    exact ih hW
  | alt_right ha _ ih =>
    rw [Concretization.evalFull_alt_eq, ha] at hW
    exact ih hW
  | star_child hc _ ih =>
    rw [Concretization.evalFull_star_eq_some] at hW
    rcases hW with ⟨ws, hmapM, rfl⟩
    rw [Concretization.list_mapM_option_eq_some] at hmapM
    rcases hmapM with ⟨hlen, hget⟩
    rw [List.mem_iff_getElem] at hc
    rcases hc with ⟨k, hk, rfl⟩
    obtain ⟨pre, mid, suf, hmid, hwk⟩ := ih (hget k hk)
    have hsplit : ws = ws.take k ++ ws[k]'(by omega) :: ws.drop (k + 1) := by
      rw [← List.drop_eq_getElem_cons (by omega), List.take_append_drop]
    refine ⟨(ws.take k).flatten ++ pre, mid, suf ++ (ws.drop (k + 1)).flatten, hmid, ?_⟩
    conv_lhs => rw [hsplit]
    simp [hwk, List.append_assoc]
  | up_parent _ ih =>
    rw [Concretization.evalFull_up] at hW
    exact ih hW

/-- Swap positions `j₁` and `j₂` of a list `xs`. -/
def listSwap {α : Type*} (xs : List α) (j₁ j₂ : ℕ)
    (h₁ : j₁ < xs.length) (h₂ : j₂ < xs.length) : List α :=
  List.ofFn fun i : Fin xs.length =>
    if i.val = j₁ then xs[j₂]
    else if i.val = j₂ then xs[j₁]
    else xs[i.val]

/-- `listSwap` preserves list length. -/
theorem listSwap_length {α : Type*} (xs : List α) (j₁ j₂ : ℕ)
    (h₁ : j₁ < xs.length) (h₂ : j₂ < xs.length) :
    (listSwap xs j₁ j₂ h₁ h₂).length = xs.length := by
  simp [listSwap]

/-- Element lookup in `listSwap`. -/
theorem listSwap_getElem {α : Type*} (xs : List α) (j₁ j₂ : ℕ)
    (h₁ : j₁ < xs.length) (h₂ : j₂ < xs.length) {k : ℕ} (hk : k < xs.length) :
    (listSwap xs j₁ j₂ h₁ h₂)[k]'(by rw [listSwap_length]; exact hk) =
      if k = j₁ then xs[j₂] else if k = j₂ then xs[j₁] else xs[k] := by
  simp [listSwap]

/-- `listSwap` preserves membership. -/
theorem mem_listSwap_iff {α : Type*} (xs : List α) (j₁ j₂ : ℕ)
    (h₁ : j₁ < xs.length) (h₂ : j₂ < xs.length) (x : α) :
    x ∈ listSwap xs j₁ j₂ h₁ h₂ ↔ x ∈ xs := by
  constructor
  · intro hx
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨k, hk, rfl⟩
    rw [listSwap_length] at hk
    rw [listSwap_getElem xs j₁ j₂ h₁ h₂ hk]
    split_ifs <;> exact List.getElem_mem _
  · intro hx
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨k, hk, rfl⟩
    rw [List.mem_iff_getElem]
    by_cases hk1 : k = j₁
    · subst hk1
      refine ⟨j₂, by rw [listSwap_length]; exact h₂, ?_⟩
      rw [listSwap_getElem xs k j₂ h₁ h₂ h₂]
      by_cases h12 : j₂ = k
      · subst h12; simp
      · simp [h12]
    · by_cases hk2 : k = j₂
      · subst hk2
        refine ⟨j₁, by rw [listSwap_length]; exact h₁, ?_⟩
        rw [listSwap_getElem xs j₁ k h₁ h₂ h₁]
        simp
      · refine ⟨k, by rw [listSwap_length]; exact hk, ?_⟩
        rw [listSwap_getElem xs j₁ j₂ h₁ h₂ hk]
        simp [hk1, hk2]

private theorem list_sum_eq_zero_of_forall {xs : List ℕ} (h : ∀ n ∈ xs, n = 0) : xs.sum = 0 := by
  induction xs with
  | nil => rfl
  | cons n rest ih =>
    simp [h n List.mem_cons_self, ih fun m hm => h m (List.mem_cons_of_mem _ hm)]

private theorem list_ofFn_sum_eq_fin_sum {n : ℕ} (f : Fin n → ℕ) :
    (List.ofFn f).sum = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_def, List.ofFn_eq_map]

private theorem listSwap_flatten_pureA (ws : List (List OverlapSym)) (lo hi j₁ j₂ : ℕ)
    (hlo : lo ≤ j₁) (hj₁ : j₁ ≤ hi) (hlo2 : lo ≤ j₂) (hj₂ : j₂ ≤ hi) (hhi : hi < ws.length)
    (hpure : ∀ k (hk : k < ws.length), lo ≤ k → k ≤ hi → overlapDelimCount ws[k] = 0) :
    (listSwap ws j₁ j₂ (by omega) (by omega)).flatten = ws.flatten := by
  set ws' := listSwap ws j₁ j₂ (by omega) (by omega)
  have hlen : ws'.length = ws.length := listSwap_length _ _ _ _ _
  have hpre : ws'.take lo = ws.take lo := by
    refine List.ext_getElem (by simp [hlen]) fun k h1 h2 => ?_
    have hk_lt : k < lo := by simp at h2; omega
    simp only [List.getElem_take]
    rw [listSwap_getElem ws j₁ j₂ (by omega) (by omega) (by omega)]
    simp [show k ≠ j₁ by omega, show k ≠ j₂ by omega]
  have hsuf : ws'.drop (hi + 1) = ws.drop (hi + 1) := by
    refine List.ext_getElem (by simp [hlen]) fun k h1 h2 => ?_
    simp only [List.getElem_drop]
    rw [listSwap_getElem ws j₁ j₂ (by omega) (by omega) (by simp at h2; omega)]
    simp [show hi + 1 + k ≠ j₁ by omega, show hi + 1 + k ≠ j₂ by omega]
  set mid₁ := (ws'.drop lo).take (hi + 1 - lo)
  set mid₂ := (ws.drop lo).take (hi + 1 - lo)
  have hsplit : ∀ xs : List (List OverlapSym), hi < xs.length →
      xs = xs.take lo ++ (xs.drop lo).take (hi + 1 - lo) ++ xs.drop (hi + 1) := by
    intro xs hxs
    have h1 := List.take_append_drop lo xs
    have h2 := List.take_append_drop (hi + 1 - lo) (xs.drop lo)
    rw [List.drop_drop, show lo + (hi + 1 - lo) = hi + 1 by omega] at h2
    rw [List.append_assoc, h2, h1]
  have hd₁ : overlapDelimCount mid₁.flatten = 0 := by
    rw [overlapDelimCount_flatten]
    refine list_sum_eq_zero_of_forall fun c hc => ?_
    rw [List.mem_map] at hc
    rcases hc with ⟨w, hw, rfl⟩
    rw [List.mem_iff_getElem] at hw
    rcases hw with ⟨k, hk, rfl⟩
    have hk_bound : k < hi + 1 - lo := by simp [mid₁, hlen] at hk; omega
    have hget : mid₁[k]'hk = ws'[lo + k]'(by rw [hlen]; omega) := by simp [mid₁]
    rw [hget, listSwap_getElem ws j₁ j₂ (by omega) (by omega) (by omega)]
    split_ifs
    · exact hpure j₂ (by omega) hlo2 hj₂
    · exact hpure j₁ (by omega) hlo hj₁
    · exact hpure (lo + k) (by omega) (by omega) (by omega)
  have hd₂ : overlapDelimCount mid₂.flatten = 0 := by
    rw [overlapDelimCount_flatten]
    refine list_sum_eq_zero_of_forall fun c hc => ?_
    rw [List.mem_map] at hc
    rcases hc with ⟨w, hw, rfl⟩
    rw [List.mem_iff_getElem] at hw
    rcases hw with ⟨k, hk, rfl⟩
    have hk_bound : k < hi + 1 - lo := by simp [mid₂] at hk; omega
    have hget : mid₂[k]'hk = ws[lo + k]'(by omega) := by simp [mid₂]
    rw [hget]
    exact hpure (lo + k) (by omega) (by omega) (by omega)
  have hsum_eq : (mid₁.map List.length).sum = (mid₂.map List.length).sum := by
    have hlen_m : mid₁.length = hi + 1 - lo := by simp [mid₁, hlen]; omega
    have hlen_m2 : mid₂.length = hi + 1 - lo := by simp [mid₂]; omega
    have hfin : ∀ (f : Fin (hi + 1 - lo) → ℕ) (xs : List (List OverlapSym))
        (hxs : xs.length = hi + 1 - lo),
        (∀ i : Fin (hi + 1 - lo), (xs[i.val]'(by omega)).length = f i) →
        (xs.map List.length).sum = ∑ i : Fin (hi + 1 - lo), f i := by
      intro f xs hxs hf
      have hof : xs.map List.length = List.ofFn f := by
        refine List.ext_getElem (by simp [hxs]) fun i h1 h2 => ?_
        simp only [List.getElem_map, List.getElem_ofFn]
        exact hf ⟨i, by simpa using h2⟩
      rw [hof, list_ofFn_sum_eq_fin_sum]
    let f₂ : Fin (hi + 1 - lo) → ℕ := fun i => (ws[lo + i.val]'(by omega)).length
    let f₁ : Fin (hi + 1 - lo) → ℕ := fun i =>
      (if lo + i.val = j₁ then ws[j₂]'(by omega)
       else if lo + i.val = j₂ then ws[j₁]'(by omega)
       else ws[lo + i.val]'(by omega)).length
    rw [hfin f₁ mid₁ hlen_m (fun i => by
          have := i.isLt
          have : mid₁[i.val]'(by omega) = ws'[lo + i.val]'(by rw [hlen]; omega) := by simp [mid₁]
          rw [this, listSwap_getElem ws j₁ j₂ (by omega) (by omega) (by omega)]),
        hfin f₂ mid₂ hlen_m2 (fun i => by simp [mid₂, f₂])]
    let σ : Equiv.Perm (Fin (hi + 1 - lo)) :=
      Equiv.swap ⟨j₁ - lo, by omega⟩ ⟨j₂ - lo, by omega⟩
    rw [← Equiv.sum_comp σ f₂]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi_lt := i.isLt
    dsimp only [f₁, f₂, σ, Function.comp_apply]
    by_cases h1 : lo + i.val = j₁
    · have hi1 : i = ⟨j₁ - lo, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hi1, Equiv.swap_apply_left]
      simp [show lo + (j₁ - lo) = j₁ by omega, show lo + (j₂ - lo) = j₂ by omega]
    · by_cases h2 : lo + i.val = j₂
      · have hi2 : i = ⟨j₂ - lo, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hi2, Equiv.swap_apply_right]
        simp [show lo + (j₂ - lo) = j₂ by omega, show lo + (j₁ - lo) = j₁ by omega,
          show j₂ ≠ j₁ by omega]
      · have hne1 : i ≠ ⟨j₁ - lo, by omega⟩ := fun h =>
          h1 (by have := congrArg Fin.val h; dsimp only at this; omega)
        have hne2 : i ≠ ⟨j₂ - lo, by omega⟩ := fun h =>
          h2 (by have := congrArg Fin.val h; dsimp only at this; omega)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        simp [h1, h2]
  have hmid_eq : mid₁.flatten = mid₂.flatten := by
    rw [eq_replicate_symA_of_delimCount_zero hd₁, eq_replicate_symA_of_delimCount_zero hd₂]
    simp only [List.length_flatten]
    rw [hsum_eq]
  have hL := hsplit ws' (by rw [hlen]; exact hhi)
  have hR := hsplit ws hhi
  calc ws'.flatten = (ws'.take lo ++ mid₁ ++ ws'.drop (hi + 1)).flatten := by rw [← hL]
    _ = (ws.take lo ++ mid₂ ++ ws.drop (hi + 1)).flatten := by simp [hpre, hsuf, hmid_eq]
    _ = ws.flatten := by rw [← hR]

/-- Concretization obtained by swapping positions `j₁` and `j₂` of `C.star l v` while keeping
all other star lists, choices, and the initial world unchanged. -/
noncomputable def overlapSwapStar {I : Type u} {L : Type v} (C : Concretization I L)
    (l : L) (v : I) (j₁ j₂ : ℕ) (h₁ : j₁ < (C.star l v).length) (h₂ : j₂ < (C.star l v).length) :
    Concretization I L where
  init := C.init
  alt := C.alt
  star l' u := by
    classical
    exact if l' = l ∧ u = v then
      listSwap (C.star l v) j₁ j₂ h₁ h₂
    else C.star l' u

/-- Initial world of `overlapSwapStar` equals `C.init`. -/
theorem overlapSwapStar_init {I : Type u} {L : Type v} (C : Concretization I L)
    (l : L) (v : I) (j₁ j₂ : ℕ) (h₁ : j₁ < (C.star l v).length) (h₂ : j₂ < (C.star l v).length) :
    (overlapSwapStar C l v j₁ j₂ h₁ h₂).init = C.init := by rfl

/-- Star list at `(l, v)` of `overlapSwapStar`. -/
theorem overlapSwapStar_star_self {I : Type u} {L : Type v} (C : Concretization I L)
    (l : L) (v : I) (j₁ j₂ : ℕ) (h₁ : j₁ < (C.star l v).length) (h₂ : j₂ < (C.star l v).length) :
    (overlapSwapStar C l v j₁ j₂ h₁ h₂).star l v = listSwap (C.star l v) j₁ j₂ h₁ h₂ := by
  classical simp [overlapSwapStar]

private theorem overlapSwapStar_edge_iff {I : Type u} {L : Type v} (C : Concretization I L)
    (l : L) (v : I) (j₁ j₂ : ℕ) (h₁ : j₁ < (C.star l v).length) (h₂ : j₂ < (C.star l v).length)
    (u w : I) :
    (overlapSwapStar C l v j₁ j₂ h₁ h₂).Edge u w ↔ C.Edge u w := by
  classical
  simp only [Concretization.edge_iff, overlapSwapStar]
  constructor <;> rintro ⟨l', hl'⟩ <;> refine ⟨l', ?_⟩
  · split_ifs at hl' with h
    · rcases h with ⟨rfl, rfl⟩; exact (mem_listSwap_iff _ _ _ _ _ _).mp hl'
    · exact hl'
  · split_ifs with h
    · rcases h with ⟨rfl, rfl⟩; exact (mem_listSwap_iff _ _ _ _ _ _).mpr hl'
    · exact hl'

/-- `overlapSwapStar` preserves fullness. -/
theorem overlapSwapStar_isFull {I : Type u} {L : Type v} (C : Concretization I L)
    (hfull : C.IsFull) (l : L) (v : I) (j₁ j₂ : ℕ)
    (h₁ : j₁ < (C.star l v).length) (h₂ : j₂ < (C.star l v).length) :
    (overlapSwapStar C l v j₁ j₂ h₁ h₂).IsFull := by
  rw [Concretization.isFull_iff] at hfull ⊢
  intro w
  obtain ⟨u, hu⟩ := hfull w
  exact ⟨u, (overlapSwapStar_edge_iff C l v j₁ j₂ h₁ h₂ u w).mpr hu⟩

/-- `overlapSwapStar` preserves injectivity. -/
theorem overlapSwapStar_isInjective {I : Type u} {L : Type v} (C : Concretization I L)
    (hinj : C.IsInjective) (l : L) (v : I) (j₁ j₂ : ℕ)
    (h₁ : j₁ < (C.star l v).length) (h₂ : j₂ < (C.star l v).length) :
    (overlapSwapStar C l v j₁ j₂ h₁ h₂).IsInjective := by
  rw [Concretization.isInjective_iff] at hinj ⊢
  intro u₁ u₂ w h1 h2
  exact hinj ((overlapSwapStar_edge_iff C l v j₁ j₂ h₁ h₂ u₁ w).mp h1)
    ((overlapSwapStar_edge_iff C l v j₁ j₂ h₁ h₂ u₂ w).mp h2)

private theorem overlapSwapStar_parent {I : Type u} {L : Type v} (C : Concretization I L)
    (hfull : C.IsFull) (hinj : C.IsInjective) (l : L) (v : I) (j₁ j₂ : ℕ)
    (h₁ : j₁ < (C.star l v).length) (h₂ : j₂ < (C.star l v).length) (w : I) :
    (overlapSwapStar C l v j₁ j₂ h₁ h₂).parent
      (overlapSwapStar_isFull C hfull l v j₁ j₂ h₁ h₂) w = C.parent hfull w := by
  refine (overlapSwapStar C l v j₁ j₂ h₁ h₂).parent_eq_of_edge
    (overlapSwapStar_isFull C hfull l v j₁ j₂ h₁ h₂)
    (overlapSwapStar_isInjective C hinj l v j₁ j₂ h₁ h₂) ?_
  rw [overlapSwapStar_edge_iff]
  exact C.edge_parent hfull w

/-- `overlapSwapStar` preserves `OverlapEvalAt` reachability. -/
theorem overlapSwapStar_evalAt {I : Type u} {L : Type v} (C : Concretization I L)
    (hfull : C.IsFull) (hinj : C.IsInjective) (l : L) (v : I) (j₁ j₂ : ℕ)
    (h₁ : j₁ < (C.star l v).length) (h₂ : j₂ < (C.star l v).length)
    {root t : FullSRegex OverlapSym L} {v₀ u : I}
    (h : OverlapEvalAt C hfull root v₀ t u) :
    OverlapEvalAt (overlapSwapStar C l v j₁ j₂ h₁ h₂)
      (overlapSwapStar_isFull C hfull l v j₁ j₂ h₁ h₂) root v₀ t u := by
  classical
  induction h with
  | self => exact .self _ _
  | concat_left _ ih => exact .concat_left ih
  | concat_right _ ih => exact .concat_right ih
  | alt_left ha _ ih => exact .alt_left ha ih
  | alt_right ha _ ih => exact .alt_right ha ih
  | @star_child l' r' u' c _ _ hc _ ih =>
    refine .star_child ?_ ih
    dsimp only [overlapSwapStar]
    split_ifs with heq
    · rcases heq with ⟨rfl, rfl⟩; exact (mem_listSwap_iff _ _ _ _ _ _).mpr hc
    · exact hc
  | up_parent _ ih =>
    refine .up_parent ?_
    rwa [overlapSwapStar_parent C hfull hinj l v j₁ j₂ h₁ h₂]

/-- Swapping two star children preserves definedness (`isSome`) of `evalFull`. -/
theorem overlapSwapStar_evalFull_isSome {I : Type u} {L : Type v} (C : Concretization I L)
    (hfull : C.IsFull) (hinj : C.IsInjective) (l : L) (v : I) (j₁ j₂ : ℕ)
    (h₁ : j₁ < (C.star l v).length) (h₂ : j₂ < (C.star l v).length)
    (t : FullSRegex OverlapSym L) :
    ∀ u w, C.evalFull hfull t u = some w →
      ∃ w', (overlapSwapStar C l v j₁ j₂ h₁ h₂).evalFull
        (overlapSwapStar_isFull C hfull l v j₁ j₂ h₁ h₂) t u = some w' := by
  classical
  set C' := overlapSwapStar C l v j₁ j₂ h₁ h₂
  have hfull' := overlapSwapStar_isFull C hfull l v j₁ j₂ h₁ h₂
  induction t with
  | empty => intro _ _ hw; simp at hw
  | epsilon => intro u _ _; exact ⟨[], Concretization.evalFull_epsilon _ _ _⟩
  | char sym => intro u _ _; exact ⟨[sym], Concretization.evalFull_char _ _ _ _⟩
  | concat t₁ t₂ ih₁ ih₂ =>
    intro u w hw
    rw [Concretization.evalFull_concat_eq_some] at hw
    rcases hw with ⟨w₁, w₂, hw₁, hw₂, rfl⟩
    obtain ⟨w₁', hw₁'⟩ := ih₁ u w₁ hw₁
    obtain ⟨w₂', hw₂'⟩ := ih₂ u w₂ hw₂
    refine ⟨w₁' ++ w₂', ?_⟩
    rw [Concretization.evalFull_concat_eq_some]
    exact ⟨w₁', w₂', hw₁', hw₂', rfl⟩
  | alt l' t₁ t₂ ih₁ ih₂ =>
    intro u w hw
    have halt : C'.alt l' u = C.alt l' u := rfl
    rw [Concretization.evalFull_alt_eq] at hw
    cases ha : C.alt l' u <;> simp only [ha, Choice.apply_left, Choice.apply_right] at hw
    · obtain ⟨w', hw'⟩ := ih₁ u w hw
      refine ⟨w', ?_⟩
      change C'.evalFull hfull' (.alt l' t₁ t₂) u = some w'
      rw [Concretization.evalFull_alt_eq, halt, ha]
      exact hw'
    · obtain ⟨w', hw'⟩ := ih₂ u w hw
      refine ⟨w', ?_⟩
      change C'.evalFull hfull' (.alt l' t₁ t₂) u = some w'
      rw [Concretization.evalFull_alt_eq, halt, ha]
      exact hw'
  | up t₁ ih =>
    intro u w hw
    rw [Concretization.evalFull_up] at hw
    obtain ⟨w', hw'⟩ := ih _ w hw
    refine ⟨w', ?_⟩
    rw [Concretization.evalFull_up, overlapSwapStar_parent C hfull hinj l v j₁ j₂ h₁ h₂]
    exact hw'
  | star l' t₁ ih =>
    intro u w hw
    rw [Concretization.evalFull_star_eq_some] at hw
    rcases hw with ⟨ws, hmapM, rfl⟩
    rw [Concretization.list_mapM_option_eq_some] at hmapM
    rcases hmapM with ⟨hlen, hget⟩
    have hmem : ∀ c ∈ C'.star l' u, ∃ w', C'.evalFull hfull' t₁ c = some w' := by
      intro c hc
      have hc' : c ∈ C.star l' u := by
        dsimp only [C', overlapSwapStar] at hc
        split_ifs at hc with heq
        · rcases heq with ⟨rfl, rfl⟩; exact (mem_listSwap_iff _ _ _ _ _ _).mp hc
        · exact hc
      rw [List.mem_iff_getElem] at hc'
      rcases hc' with ⟨k, hk, rfl⟩
      exact ih _ _ (hget k hk)
    choose fn hfn using fun i : Fin (C'.star l' u).length => hmem _ (List.getElem_mem i.isLt)
    refine ⟨(List.ofFn fn).flatten, ?_⟩
    change C'.evalFull hfull' (.star l' t₁) u = some (List.ofFn fn).flatten
    rw [Concretization.evalFull_star_eq_some]
    refine ⟨List.ofFn fn, ?_, rfl⟩
    rw [Concretization.list_mapM_option_eq_some]
    refine ⟨by simp, fun k hk => ?_⟩
    simpa using hfn ⟨k, hk⟩

/-- On a `Bad`-free interval `[lo, hi]` where every strictly smaller `.star l r'` evaluated at `v`
produces only `symA`s, swapping any `j₁, j₂ ∈ [lo, hi]` leaves all reached subexpressions of size
`≤ bound` unchanged byte-for-byte. -/
theorem overlapSwapStar_evalFull_eq_small {I : Type u} {L : Type v} (C : Concretization I L)
    (hfull : C.IsFull) (hinj : C.IsInjective) (root : FullSRegex OverlapSym L) (W : List OverlapSym)
    (hW : C.evalFull hfull root C.init = some W)
    (l : L) (v : I) (bound lo hi j₁ j₂ : ℕ)
    (hlo1 : lo ≤ j₁) (hj1 : j₁ ≤ hi) (hlo2 : lo ≤ j₂) (hj2 : j₂ ≤ hi)
    (hhi : hi < (C.star l v).length)
    (hpure : ∀ r' : FullSRegex OverlapSym L, overlapFullSize r' < bound →
      OverlapEvalAt C hfull root C.init (.star l r') v →
      ∀ k (hk : k < (C.star l v).length), lo ≤ k → k ≤ hi →
        ∀ w, C.evalFull hfull r' (C.star l v)[k] = some w → overlapDelimCount w = 0) :
    ∀ t : FullSRegex OverlapSym L, overlapFullSize t ≤ bound →
      ∀ u, OverlapEvalAt C hfull root C.init t u →
        (overlapSwapStar C l v j₁ j₂ (by omega) (by omega)).evalFull
          (overlapSwapStar_isFull C hfull l v j₁ j₂ (by omega) (by omega)) t u =
          C.evalFull hfull t u := by
  classical
  set C' := overlapSwapStar C l v j₁ j₂ (by omega) (by omega)
  have hfull' := overlapSwapStar_isFull C hfull l v j₁ j₂ (by omega) (by omega)
  intro t
  induction t with
  | empty => intro _ u _; simp
  | epsilon => intro _ u _; simp
  | char sym => intro _ u _; simp
  | concat t₁ t₂ ih₁ ih₂ =>
    intro hsz u hat
    have h1 := ih₁ (by simp [overlapFullSize] at hsz; omega) u
      (hat.trans (.concat_left (.self _ _)))
    have h2 := ih₂ (by simp [overlapFullSize] at hsz; omega) u
      (hat.trans (.concat_right (.self _ _)))
    obtain ⟨_, mid, _, hmid, _⟩ := overlapEvalAt_subword hat hW
    have hmid_c := hmid
    rw [Concretization.evalFull_concat_eq_some] at hmid_c
    rcases hmid_c with ⟨w₁, w₂, hw₁, hw₂, rfl⟩
    rw [hmid, Concretization.evalFull_concat_eq_some]
    exact ⟨w₁, w₂, h1.trans hw₁, h2.trans hw₂, rfl⟩
  | alt l' t₁ t₂ ih₁ ih₂ =>
    intro hsz u hat
    change C'.evalFull hfull' (.alt l' t₁ t₂) u = C.evalFull hfull (.alt l' t₁ t₂) u
    have halt : C'.alt l' u = C.alt l' u := rfl
    rw [Concretization.evalFull_alt_eq, Concretization.evalFull_alt_eq, halt]
    cases ha : C.alt l' u
    · exact ih₁ (by simp [overlapFullSize] at hsz; omega) u (hat.trans (.alt_left ha (.self _ _)))
    · exact ih₂ (by simp [overlapFullSize] at hsz; omega) u (hat.trans (.alt_right ha (.self _ _)))
  | up t₁ ih =>
    intro hsz u hat
    rw [Concretization.evalFull_up, Concretization.evalFull_up,
      overlapSwapStar_parent C hfull hinj l v j₁ j₂]
    exact ih (by simp [overlapFullSize] at hsz; omega) _ (hat.trans (.up_parent (.self _ _)))
  | star l' t₁ ih =>
    intro hsz u hat
    change C'.evalFull hfull' (.star l' t₁) u = C.evalFull hfull (.star l' t₁) u
    obtain ⟨_, mid, _, hmid, _⟩ := overlapEvalAt_subword hat hW
    rw [hmid]
    rw [Concretization.evalFull_star_eq_some] at hmid ⊢
    rcases hmid with ⟨ws, hmapM, rfl⟩
    rw [Concretization.list_mapM_option_eq_some] at hmapM
    rcases hmapM with ⟨hlen, hget⟩
    have hch : ∀ k (hk : k < (C.star l' u).length),
        C'.evalFull hfull' t₁ (C.star l' u)[k] = some (ws[k]'(by omega)) := fun k hk =>
      (ih (by simp [overlapFullSize] at hsz; omega) _
        (hat.trans (.star_child (List.getElem_mem hk) (.self _ _)))).trans (hget k hk)
    by_cases hlv : l' = l ∧ u = v
    · rcases hlv with ⟨hl', hu'⟩
      subst hl'; subst hu'
      have hst : C'.star l' u = listSwap (C.star l' u) j₁ j₂ (by omega) (by omega) := by
        simp [C', overlapSwapStar]
      refine ⟨listSwap ws j₁ j₂ (by omega) (by omega), ?_, ?_⟩
      · rw [Concretization.list_mapM_option_eq_some]
        refine ⟨by rw [hst, listSwap_length, listSwap_length, hlen], fun k hk => ?_⟩
        have hk' : k < (C.star l' u).length := by rw [hst, listSwap_length] at hk; exact hk
        have h1 : (C'.star l' u)[k]'hk =
            (listSwap (C.star l' u) j₁ j₂ (by omega) (by omega))[k]'(by
              rw [listSwap_length]; exact hk') := by
          simp [hst]
        rw [h1, listSwap_getElem _ _ _ _ _ hk',
          listSwap_getElem ws j₁ j₂ (by omega) (by omega) (by omega)]
        split_ifs
        · exact hch j₂ (by omega)
        · exact hch j₁ (by omega)
        · exact hch k hk'
      · exact (listSwap_flatten_pureA ws lo hi j₁ j₂ hlo1 hj1 hlo2 hj2 (by omega)
          fun k hk hlo_k hhi_k =>
            hpure t₁ (by simp [overlapFullSize] at hsz; omega) hat k (by omega) hlo_k hhi_k
              ws[k] (hget k (by omega))).symm
    · have hst : C'.star l' u = C.star l' u := by simp [C', overlapSwapStar, hlv]
      refine ⟨ws, ?_, rfl⟩
      rw [Concretization.list_mapM_option_eq_some]
      refine ⟨by rw [hst]; exact hlen, fun k hk => ?_⟩
      have hk' : k < (C.star l' u).length := by rwa [hst] at hk
      have h1 : (C'.star l' u)[k]'hk = (C.star l' u)[k]'hk' := by simp [hst]
      rw [h1]
      exact hch k hk'

/-! ### Growth Bounds, Pigeonhole Interval Lemma, and Subword Utilities -/

/-- Heavy-star branching threshold as a function of subexpression size `d`. -/
def heavyBound (S : ℕ) : ℕ → ℕ
  | 0 => 10
  | d + 1 => (S * heavyBound S d + 1) * 10

/-- Monotonicity of `heavyBound`. -/
theorem heavyBound_mono {S : ℕ} (hS : 1 ≤ S) : ∀ {a b}, a ≤ b →
    heavyBound S a ≤ heavyBound S b := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step b _ ih =>
    simp only [heavyBound]
    nlinarith

/-- Lower bound `10 ≤ heavyBound S d`. -/
theorem heavyBound_ge {S : ℕ} (hS : 1 ≤ S) (d : ℕ) : 10 ≤ heavyBound S d :=
  heavyBound_mono hS (Nat.zero_le d)

/-- Unfolding equation `heavyBound S (d + 1) = (S * heavyBound S d + 1) * 10`. -/
theorem heavyBound_succ (S d : ℕ) : heavyBound S (d + 1) = (S * heavyBound S d + 1) * 10 := by rfl

/-- Delimiter-count upper bound when no evaluated star is heavy. -/
def delimBound (S : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => (heavyBound S (d + 1) + 2) * delimBound S d

private theorem delimBound_pos {S : ℕ} (hS : 1 ≤ S) (d : ℕ) : 1 ≤ delimBound S d := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    simp only [delimBound]
    have := heavyBound_ge hS (d + 1)
    nlinarith

private theorem delimBound_mono {S : ℕ} (hS : 1 ≤ S) : ∀ {a b}, a ≤ b →
    delimBound S a ≤ delimBound S b := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step b _ ih =>
    simp only [delimBound]
    have := heavyBound_ge hS (b + 1)
    have := delimBound_pos hS b
    nlinarith

private theorem exists_bad_free_interval_aux {m K : ℕ} (good bad : Finset (Fin m)) :
    ∀ (n a b : ℕ), b ≤ m →
      (bad.filter fun k => a ≤ k.val ∧ k.val < b).card = n →
      K * (n + 1) < ((good.filter fun k => a ≤ k.val ∧ k.val < b) \ bad).card →
      ∃ lo hi : ℕ, a ≤ lo ∧ lo ≤ hi ∧ hi < b ∧
        (∀ k : Fin m, lo ≤ k.val → k.val ≤ hi → k ∉ bad) ∧
        K < (good.filter fun k => lo ≤ k.val ∧ k.val ≤ hi).card := by
  intro n
  induction n with
  | zero =>
    intro a b hbm hcard hgt
    have hpos : 0 < ((good.filter fun k => a ≤ k.val ∧ k.val < b) \ bad).card := by omega
    obtain ⟨k0, hk0⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_sdiff, Finset.mem_filter] at hk0
    have hab : a < b := by omega
    refine ⟨a, b - 1, le_rfl, by omega, by omega, ?_, ?_⟩
    · intro k hlo hhi hbad
      have hmem : k ∈ bad.filter (fun k => a ≤ k.val ∧ k.val < b) :=
        Finset.mem_filter.mpr ⟨hbad, hlo, by omega⟩
      have hne : (bad.filter fun k => a ≤ k.val ∧ k.val < b).card ≠ 0 :=
        Nat.pos_iff_ne_zero.mp (Finset.card_pos.mpr ⟨k, hmem⟩)
      exact hne hcard
    · have hsub : (good.filter fun k => a ≤ k.val ∧ k.val < b) \ bad ⊆
          good.filter fun k => a ≤ k.val ∧ k.val ≤ b - 1 := by
        intro k hk
        simp only [Finset.mem_sdiff, Finset.mem_filter] at hk ⊢
        exact ⟨hk.1.1, hk.1.2.1, by omega⟩
      have hle := Finset.card_le_card hsub
      omega
  | succ n ih =>
    intro a b hbm hcard hgt
    set B := bad.filter fun k => a ≤ k.val ∧ k.val < b
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    set x := B.min' hBne
    have hxB : x ∈ B := Finset.min'_mem B hBne
    have hx_ge : a ≤ x.val := (Finset.mem_filter.mp hxB).2.1
    have hx_lt : x.val < b := (Finset.mem_filter.mp hxB).2.2
    have hx_min : ∀ k ∈ bad, a ≤ k.val → k.val < b → x.val ≤ k.val := fun k hk ha hb =>
      Finset.min'_le B k (Finset.mem_filter.mpr ⟨hk, ha, hb⟩)
    set leftG := good.filter fun k => a ≤ k.val ∧ k.val < x.val
    by_cases hleft : K < leftG.card
    · have hpos : 0 < leftG.card := by omega
      obtain ⟨k0, hk0⟩ := Finset.card_pos.mp hpos
      simp only [leftG, Finset.mem_filter] at hk0
      refine ⟨a, x.val - 1, le_rfl, by omega, by omega, ?_, ?_⟩
      · intro k hlo hhi hbad
        have := hx_min k hbad hlo (by omega)
        omega
      · have hsub : leftG ⊆ good.filter fun k => a ≤ k.val ∧ k.val ≤ x.val - 1 := by
          intro k hk
          simp only [leftG, Finset.mem_filter] at hk ⊢
          exact ⟨hk.1, hk.2.1, by omega⟩
        have := Finset.card_le_card hsub
        omega
    · set rightB := bad.filter fun k => x.val + 1 ≤ k.val ∧ k.val < b
      have hrightB_eq : rightB = B.erase x := by
        ext k
        simp only [rightB, B, Finset.mem_erase, Finset.mem_filter]
        constructor
        · rintro ⟨hk, h1, h2⟩
          exact ⟨fun heq => by subst heq; omega, hk, by omega, h2⟩
        · rintro ⟨hne, hk, h1, h2⟩
          have hle := hx_min k hk h1 h2
          have hne' : k.val ≠ x.val := fun h => hne (Fin.ext h)
          exact ⟨hk, by omega, h2⟩
      have hrightB_card : rightB.card = n := by
        rw [hrightB_eq, Finset.card_erase_of_mem hxB, hcard]; omega
      set rightG := (good.filter fun k => x.val + 1 ≤ k.val ∧ k.val < b) \ bad
      have hsub : (good.filter fun k => a ≤ k.val ∧ k.val < b) \ bad ⊆ leftG ∪ rightG := by
        intro k hk
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_union, leftG, rightG] at hk ⊢
        by_cases hkx : k.val < x.val
        · exact Or.inl ⟨hk.1.1, hk.1.2.1, hkx⟩
        · have hne : k.val ≠ x.val := fun h => hk.2 (by
            rw [Fin.ext h]; exact (Finset.mem_filter.mp hxB).1)
          exact Or.inr ⟨⟨hk.1.1, by omega, hk.1.2.2⟩, hk.2⟩
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le leftG rightG)
      have hright_gt : K * (n + 1) < rightG.card := by nlinarith
      obtain ⟨lo, hi, hlo, hle_lh, hhi, hnobad, hcard_g⟩ :=
        ih (x.val + 1) b hbm hrightB_card hright_gt
      exact ⟨lo, hi, by omega, hle_lh, hhi, hnobad, hcard_g⟩

/-- Pigeonhole interval extraction: if `good \ bad` has more than `K * (bad.card + 1)` indices in
`Fin m`, some `bad`-free interval `[lo, hi]` contains strictly more than `K` elements of `good`. -/
theorem exists_bad_free_interval {m K : ℕ} (good bad : Finset (Fin m))
    (hgt : K * (bad.card + 1) < (good \ bad).card) :
    ∃ lo hi : ℕ, lo ≤ hi ∧ hi < m ∧
      (∀ k : Fin m, lo ≤ k.val → k.val ≤ hi → k ∉ bad) ∧
      K < (good.filter fun k => lo ≤ k.val ∧ k.val ≤ hi).card := by
  have hbad : bad.filter (fun k : Fin m => 0 ≤ k.val ∧ k.val < m) = bad := by ext k; simp
  have hgood : good.filter (fun k : Fin m => 0 ≤ k.val ∧ k.val < m) = good := by ext k; simp
  obtain ⟨lo, hi, _, hle, hhi, hnb, hcg⟩ :=
    exists_bad_free_interval_aux good bad bad.card 0 m le_rfl (by rw [hbad])
      (by rw [hgood]; exact hgt)
  exact ⟨lo, hi, hle, hhi, hnb, hcg⟩

/-- Splitting `ws.flatten` at index `idx`. -/
theorem flatten_split_at {α : Type*} (ws : List (List α)) {idx : ℕ} (h : idx < ws.length) :
    ws.flatten = (ws.take idx).flatten ++ ws[idx] ++ (ws.drop (idx + 1)).flatten := by
  have h1 : ws = ws.take idx ++ ws[idx] :: ws.drop (idx + 1) := by
    rw [← List.drop_eq_getElem_cons h, List.take_append_drop]
  conv_lhs => rw [h1]
  simp only [List.flatten_append, List.flatten_cons, List.append_assoc]

/-- First-component lookup of `overlapDelimRuns` inside a contiguous subword `pre ++ mid ++ suf`. -/
theorem overlapDelimRuns_fst_subword (pre mid suf : List OverlapSym) {t : ℕ}
    (ht : t < overlapDelimCount mid) :
    ((overlapDelimRuns (pre ++ mid ++ suf))[overlapDelimCount pre + t]'(by
        rw [overlapDelimRuns_length, overlapDelimCount_append, overlapDelimCount_append]
        omega)).1 =
      ((overlapDelimRuns mid)[t]'(by rw [overlapDelimRuns_length]; exact ht)).1 := by
  have hf1 := overlapDelimRuns_map_fst (pre ++ mid ++ suf)
  have hf2 := overlapDelimRuns_map_fst mid
  have ha : ((overlapDelimRuns (pre ++ mid ++ suf))[overlapDelimCount pre + t]'(by
      rw [overlapDelimRuns_length, overlapDelimCount_append, overlapDelimCount_append]; omega)).1 =
      (overlapDelims (pre ++ mid ++ suf))[overlapDelimCount pre + t]'(by
        rw [overlapDelims_length, overlapDelimCount_append, overlapDelimCount_append]; omega) := by
    simp only [← hf1, List.getElem_map]
  have hb : ((overlapDelimRuns mid)[t]'(by rw [overlapDelimRuns_length]; exact ht)).1 =
      (overlapDelims mid)[t]'(by rw [overlapDelims_length]; exact ht) := by
    simp only [← hf2, List.getElem_map]
  rw [ha, hb]
  simp only [overlapDelims_append]
  have hlen_l : (overlapDelims pre ++ overlapDelims mid).length =
      overlapDelimCount pre + overlapDelimCount mid := by
    simp [overlapDelims_length]
  rw [List.getElem_append_left (by rw [hlen_l]; omega),
      List.getElem_append_right (by rw [overlapDelims_length]; omega)]
  congr 1
  simp [overlapDelims_length]

/-- Splitting `xs.flatten` around two indices `a < b` separated solely by zero-delimiter entries. -/
theorem flatten_adj_split (xs : List (List OverlapSym)) (a b : ℕ) (hab : a < b)
    (hb : b < xs.length)
    (hmid0 : ∀ k (hk : k < xs.length), a < k → k < b → overlapDelimCount xs[k] = 0) :
    ∃ pre mid suf, xs.flatten = pre ++ xs[a] ++ mid ++ xs[b] ++ suf ∧
      overlapDelimCount pre = ((xs.take a).map overlapDelimCount).sum ∧
      overlapDelimCount mid = 0 := by
  have hsplit : xs = xs.take a ++ [xs[a]] ++ (xs.drop (a + 1)).take (b - (a + 1)) ++
      [xs[b]] ++ xs.drop (b + 1) := by
    have h1 := List.take_append_drop a xs
    have h2 := List.drop_eq_getElem_cons (show a < xs.length by omega)
    have h3 := List.take_append_drop (b - (a + 1)) (xs.drop (a + 1))
    rw [List.drop_drop, show a + 1 + (b - (a + 1)) = b by omega] at h3
    have h4 := List.drop_eq_getElem_cons hb
    rw [h4] at h3
    rw [← h3] at h2
    rw [h2] at h1
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h1.symm
  refine ⟨(xs.take a).flatten, ((xs.drop (a + 1)).take (b - (a + 1))).flatten,
    (xs.drop (b + 1)).flatten, ?_, overlapDelimCount_flatten _, ?_⟩
  · conv_lhs => rw [hsplit]
    simp only [List.flatten_append, List.flatten_singleton, List.append_assoc]
  · rw [overlapDelimCount_flatten]
    refine list_sum_eq_zero_of_forall fun c hc => ?_
    rw [List.mem_map] at hc
    rcases hc with ⟨w, hw, rfl⟩
    rw [List.mem_iff_getElem] at hw
    rcases hw with ⟨k, hk, rfl⟩
    have hk_lt : k < b - (a + 1) := by simp at hk; omega
    have hget : ((xs.drop (a + 1)).take (b - (a + 1)))[k]'hk = xs[a + 1 + k]'(by omega) := by
      simp
    rw [hget]
    exact hmid0 (a + 1 + k) (by omega) (by omega) (by omega)

/-- Phase adjacency between two delimiter-bearing subwords separated by zero delimiters in a word
of `overlapBackref.langPersist`. -/
theorem phase_adj_of_langPersist (W' pre u mid v suf : List OverlapSym)
    (hW' : W' ∈ overlapBackref.langPersist) (hEq : W' = pre ++ u ++ mid ++ v ++ suf)
    (hu : 0 < overlapDelimCount u) (hm : overlapDelimCount mid = 0)
    (hv : 0 < overlapDelimCount v) :
    overlapSymPhase ((overlapDelimRuns v)[0]'(by rw [overlapDelimRuns_length]; exact hv)).1 =
      (overlapSymPhase ((overlapDelimRuns u)[overlapDelimCount u - 1]'(by
        rw [overlapDelimRuns_length]; omega)).1 + 1) % 7 := by
  have hph := (overlap_langPersist_invariants hW').1
  have hlast_idx : overlapDelimCount pre + (overlapDelimCount u - 1) < overlapDelimCount W' := by
    rw [hEq]; simp [overlapDelimCount_append]; omega
  have hfirst_idx : overlapDelimCount pre + overlapDelimCount u < overlapDelimCount W' := by
    rw [hEq]; simp [overlapDelimCount_append]; omega
  have hW_u : W' = pre ++ u ++ (mid ++ v ++ suf) := by rw [hEq]; simp [List.append_assoc]
  have hW_v : W' = (pre ++ u ++ mid) ++ v ++ suf := hEq
  have h_u := overlapDelimRuns_fst_subword pre u (mid ++ v ++ suf) (t := overlapDelimCount u - 1)
    (by omega)
  simp only [← hW_u] at h_u
  have h_v := overlapDelimRuns_fst_subword (pre ++ u ++ mid) v suf (t := 0) hv
  have hoff_v : overlapDelimCount (pre ++ u ++ mid) =
      overlapDelimCount pre + overlapDelimCount u := by
    simp [overlapDelimCount_append, hm]
  simp only [← hW_v, hoff_v, Nat.add_zero] at h_v
  rw [← h_u, ← h_v, hph _ hlast_idx, hph _ hfirst_idx]
  omega

/-- Monotonicity of prefix delimiter-count sums along `ws.take`. -/
theorem sum_take_delimCount_le (ws : List (List OverlapSym)) {idx₁ idx₂ : ℕ}
    (h12 : idx₁ < idx₂) (h2 : idx₂ < ws.length) :
    ((ws.take idx₁).map overlapDelimCount).sum + overlapDelimCount (ws[idx₁]'(by omega)) ≤
      ((ws.take idx₂).map overlapDelimCount).sum := by
  have hsp : ws.take idx₂ = ws.take idx₁ ++
      ws[idx₁]'(by omega) :: (ws.drop (idx₁ + 1)).take (idx₂ - (idx₁ + 1)) := by
    have h1 := List.take_append_drop idx₁ (ws.take idx₂)
    rw [List.take_take, Nat.min_eq_left (by omega)] at h1
    rw [← h1]; congr 1
    rw [List.drop_take, List.drop_eq_getElem_cons (by omega)]
    have hsub : idx₂ - idx₁ = (idx₂ - (idx₁ + 1)) + 1 := by omega
    rw [hsub, List.take_succ_cons]
  rw [hsp]
  simp [List.map_append, List.sum_append]

/-- If `C.evalFull hfull s C.init = some W` produces more than `delimBound |s| |s|` delimiters,
then some reached Kleene star `.star l r` at some world `v` has at least `heavyBound |s| |r|`
delimiter-bearing children. -/
theorem exists_heavy_star {I : Type u} {L : Type v} (C : Concretization I L)
    (hfull : C.IsFull) (s : FullSRegex OverlapSym L) (W : List OverlapSym)
    (hW : C.evalFull hfull s C.init = some W)
    (hgt : delimBound (overlapFullSize s) (overlapFullSize s) < overlapDelimCount W) :
    ∃ (d : ℕ) (l : L) (r : FullSRegex OverlapSym L) (v : I),
      overlapFullSize r = d ∧ OverlapEvalAt C hfull s C.init (.star l r) v ∧
      ∃ S : Finset (Fin (C.star l v).length),
        heavyBound (overlapFullSize s) d ≤ S.card ∧
        ∀ k ∈ S, ∃ w, C.evalFull hfull r (C.star l v)[k.val] = some w ∧
          0 < overlapDelimCount w := by
  classical
  have hS : 1 ≤ overlapFullSize s := overlapFullSize_pos s
  by_contra hno
  have hbound : ∀ (t : FullSRegex OverlapSym L) (u : I) (w : List OverlapSym),
      OverlapEvalAt C hfull s C.init t u → C.evalFull hfull t u = some w →
      overlapDelimCount w ≤ delimBound (overlapFullSize s) (overlapFullSize t) := by
    intro t
    induction t with
    | empty => intro _ _ _ hw; simp at hw
    | epsilon =>
      intro _ _ _ hw
      rw [Concretization.evalFull_epsilon] at hw; cases hw
      rw [overlapDelimCount_nil]; exact Nat.zero_le _
    | char sym =>
      intro _ _ _ hw
      rw [Concretization.evalFull_char] at hw; cases hw
      exact (overlapDelimCount_singleton_le sym).trans (delimBound_pos hS 1)
    | concat t₁ t₂ ih₁ ih₂ =>
      intro u w hat hw
      rw [Concretization.evalFull_concat_eq_some] at hw
      rcases hw with ⟨w₁, w₂, hw₁, hw₂, rfl⟩
      have h1 := ih₁ u w₁ (hat.trans (.concat_left (.self _ _))) hw₁
      have h2 := ih₂ u w₂ (hat.trans (.concat_right (.self _ _))) hw₂
      have hm1 := h1.trans (delimBound_mono hS
        (show overlapFullSize t₁ ≤ overlapFullSize t₁ + overlapFullSize t₂ by omega))
      have hm2 := h2.trans (delimBound_mono hS
        (show overlapFullSize t₂ ≤ overlapFullSize t₁ + overlapFullSize t₂ by omega))
      have hstep : 2 * delimBound (overlapFullSize s) (overlapFullSize t₁ + overlapFullSize t₂) ≤
          delimBound (overlapFullSize s) (1 + overlapFullSize t₁ + overlapFullSize t₂) := by
        rw [show 1 + overlapFullSize t₁ + overlapFullSize t₂ =
          (overlapFullSize t₁ + overlapFullSize t₂) + 1 by omega]
        simp only [delimBound]
        have := delimBound_pos hS (overlapFullSize t₁ + overlapFullSize t₂)
        nlinarith
      rw [overlapDelimCount_append]
      change overlapDelimCount w₁ + overlapDelimCount w₂ ≤
        delimBound (overlapFullSize s) (1 + overlapFullSize t₁ + overlapFullSize t₂)
      omega
    | alt l t₁ t₂ ih₁ ih₂ =>
      intro u w hat hw
      rw [Concretization.evalFull_alt_eq] at hw
      cases ha : C.alt l u <;> simp only [ha, Choice.apply_left, Choice.apply_right] at hw
      · exact (ih₁ u w (hat.trans (.alt_left ha (.self _ _))) hw).trans
          (delimBound_mono hS (by dsimp only [overlapFullSize]; omega))
      · exact (ih₂ u w (hat.trans (.alt_right ha (.self _ _))) hw).trans
          (delimBound_mono hS (by dsimp only [overlapFullSize]; omega))
    | up t₁ ih =>
      intro u w hat hw
      rw [Concretization.evalFull_up] at hw
      exact (ih _ w (hat.trans (.up_parent (.self _ _))) hw).trans
        (delimBound_mono hS (by dsimp only [overlapFullSize]; omega))
    | star l r ih =>
      intro u w hat hw
      rw [Concretization.evalFull_star_eq_some] at hw
      rcases hw with ⟨ws, hmapM, rfl⟩
      rw [Concretization.list_mapM_option_eq_some] at hmapM
      rcases hmapM with ⟨hlen, hget⟩
      set gs : Finset (Fin (C.star l u).length) :=
        Finset.univ.filter fun k =>
          ∃ w', C.evalFull hfull r (C.star l u)[k.val] = some w' ∧ 0 < overlapDelimCount w'
      have hlt : gs.card < heavyBound (overlapFullSize s) (overlapFullSize r) := by
        by_contra hge
        exact hno ⟨overlapFullSize r, l, r, u, rfl, hat, gs, le_of_not_gt hge, fun k hk => by
          simpa [gs] using hk⟩
      have hsum_eq : overlapDelimCount ws.flatten =
          ∑ k : Fin (C.star l u).length, overlapDelimCount (ws[k.val]'(by omega)) := by
        rw [overlapDelimCount_flatten, ← list_ofFn_sum_eq_fin_sum]
        congr 1
        refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => by simp
      rw [hsum_eq]
      have hle_sum : ∑ k : Fin (C.star l u).length, overlapDelimCount (ws[k.val]'(by omega)) ≤
          ∑ _k ∈ gs, delimBound (overlapFullSize s) (overlapFullSize r) := by
        rw [← Finset.sum_subset (Finset.subset_univ gs)]
        · refine Finset.sum_le_sum fun k _ => ?_
          exact ih _ _ (hat.trans (.star_child (List.getElem_mem k.isLt) (.self _ _)))
            (hget k.val k.isLt)
        · intro k _ hnot
          simp only [gs, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
            not_and] at hnot
          have := hnot (ws[k.val]'(by omega)) (hget k.val k.isLt)
          omega
      rw [Finset.sum_const, smul_eq_mul] at hle_sum
      have hBr : heavyBound (overlapFullSize s) (overlapFullSize r) ≤
          heavyBound (overlapFullSize s) (overlapFullSize r + 1) :=
        heavyBound_mono hS (Nat.le_succ _)
      have hstep : heavyBound (overlapFullSize s) (overlapFullSize r) *
            delimBound (overlapFullSize s) (overlapFullSize r) ≤
          delimBound (overlapFullSize s) (overlapFullSize (.star l r)) := by
        change heavyBound (overlapFullSize s) (overlapFullSize r) *
            delimBound (overlapFullSize s) (overlapFullSize r) ≤
          delimBound (overlapFullSize s) (1 + overlapFullSize r)
        rw [show 1 + overlapFullSize r = overlapFullSize r + 1 by omega]
        simp only [delimBound]
        have := delimBound_pos hS (overlapFullSize r)
        nlinarith
      exact hle_sum.trans (le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)) hstep)
  have hle := hbound s C.init W (.self _ _) hW
  omega

end Papers.arxiv_2608_18007

end
