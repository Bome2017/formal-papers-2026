module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Dolatkhah, Hossein Hashemi Doulabi,
   Walter Rei, Michel Gendreau, "A Reinforcement-learning-based Column Generation Algorithm for
   Integrated Operating Room Planning and Scheduling", arXiv:2604.22977 (v1),
   https://arxiv.org/abs/2604.22977. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.InsertIdx
public import Mathlib.Data.List.Perm.Basic

import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Dedup

/-!
# Permutation Crossover and Mutation Operators for Hybrid RGA-CG

Formalizes the finite crossover and mutation operator arm types (`CrossoverOp`, `MutationOp`),
the four permutation mutation operators (`swapListPositions`, `insertListPos`,
`invertListSublist`, `scrambleListSublist`), the three permutation crossover operators
(`orderCrossoverOX1`, `orderBasedCrossoverOX2`, `partiallyMappedCrossoverPMX`), and their
unified dispatch actions (`CrossoverOp.apply`, `MutationOp.apply`) with duplicate-freeness and
`List.Perm` preservation theorems.

## Main declarations

- `Papers.arxiv_2604_22977.CrossoverOp`, `Papers.arxiv_2604_22977.MutationOp`,
  `Papers.arxiv_2604_22977.instFintypeCrossoverOp`,
  `Papers.arxiv_2604_22977.instFintypeMutationOp`,
  `Papers.arxiv_2604_22977.card_crossoverOp`, `Papers.arxiv_2604_22977.card_mutationOp`
- `Papers.arxiv_2604_22977.swapListPositions`, `Papers.arxiv_2604_22977.insertListPos`,
  `Papers.arxiv_2604_22977.invertListSublist`, `Papers.arxiv_2604_22977.scrambleListSublist`
- `Papers.arxiv_2604_22977.orderCrossoverOX1`, `Papers.arxiv_2604_22977.replaceMasked`,
  `Papers.arxiv_2604_22977.orderBasedCrossoverOX2`, `Papers.arxiv_2604_22977.pmxStep`,
  `Papers.arxiv_2604_22977.pmxResolve`, `Papers.arxiv_2604_22977.partiallyMappedCrossoverPMX`
- `Papers.arxiv_2604_22977.CrossoverOp.apply`, `Papers.arxiv_2604_22977.MutationOp.apply`

## Source correspondence

- `main.tex` (`arXiv:2604.22977v1`): Section 6.2,
  Section 6.3, Section 7.4.1, and Appendix D.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_22977

/-! ### 1. Crossover and mutation operator arm types -/

/-- Crossover operator arms available in the Hybrid RGA-CG evolutionary search. -/
inductive CrossoverOp where
  /-- Partially Mapped Crossover (`PMX`). -/ | pmx
  /-- Order Crossover (`OX1`). -/ | ox1
  /-- Order-based Crossover (`OX2`). -/ | ox2
  deriving DecidableEq, Repr

/-- Finite enumeration of the three crossover operator arms. -/
instance instFintypeCrossoverOp : Fintype CrossoverOp where
  elems := {.pmx, .ox1, .ox2}
  complete x := by cases x <;> simp

/-- The crossover operator arm category has cardinality `3`. -/
@[simp]
theorem card_crossoverOp : Fintype.card CrossoverOp = 3 := rfl

/-- Mutation operator arms available in the Hybrid RGA-CG evolutionary search. -/
inductive MutationOp where
  /-- Swap mutation exchanging two positions. -/ | swap
  /-- Insertion mutation removing one entry and inserting it at a target index. -/ | insertion
  /-- Scramble mutation applying a permutation to a contiguous sublist. -/ | scramble
  /-- Inversion mutation reversing a contiguous sublist. -/ | inversion
  deriving DecidableEq, Repr

/-- Finite enumeration of the four mutation operator arms. -/
instance instFintypeMutationOp : Fintype MutationOp where
  elems := {.swap, .insertion, .scramble, .inversion}
  complete x := by cases x <;> simp

/-- The mutation operator arm category has cardinality `4`. -/
@[simp]
theorem card_mutationOp : Fintype.card MutationOp = 4 := rfl

/-! ### 2. Permutation mutation operators -/

/-- Swap mutation exchanging positions `i` and `j` in a list when both are in bounds. -/
def swapListPositions {α : Type*} (L : List α) (i j : ℕ) : List α :=
  if hi : i < L.length then if hj : j < L.length then (L.set i L[j]).set j L[i] else L else L

private lemma cons_set_perm {α : Type*} :
    ∀ (xs : List α) (k : ℕ) (hk : k < xs.length) (a : α), (xs[k] :: xs.set k a).Perm (a :: xs)
  | x :: xs, 0, _, a => List.Perm.swap a x xs
  | x :: xs, k + 1, hk, a => by
    have hk' : k < xs.length := Nat.lt_of_succ_lt_succ hk
    exact (List.Perm.swap x xs[k] (xs.set k a)).trans
      (((cons_set_perm xs k hk' a).cons x).trans (List.Perm.swap a x xs))

private lemma set_set_perm_of_lt {α : Type*} :
    ∀ (L : List α) (i j : ℕ) (_ : i < j) (hj : j < L.length), ((L.set i L[j]).set j L[i]).Perm L
  | _ :: xs, 0, k + 1, _, hj => cons_set_perm xs k (Nat.lt_of_succ_lt_succ hj) _
  | x :: xs, i + 1, j + 1, hij, hj =>
    (set_set_perm_of_lt xs i j (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hj)).cons x

/-- Swap mutation preserves list permutations. -/
theorem swapListPositions_perm {α : Type*} (L : List α) (i j : ℕ) :
    (swapListPositions L i j).Perm L := by
  dsimp [swapListPositions]; split_ifs with hi hj
  · rcases lt_trichotomy i j with hij | rfl | hji
    · exact set_set_perm_of_lt L i j hij hj
    · simp [List.set_getElem_self]
    · rw [List.set_comm L[j] L[i] (Nat.ne_of_gt hji)]; exact set_set_perm_of_lt L j i hji hi
  · exact List.Perm.refl L
  · exact List.Perm.refl L

/-- Swap mutation preserves duplicate-freeness. -/
theorem swapListPositions_nodup {α : Type*} {L : List α} (hNodup : L.Nodup) (i j : ℕ) :
    (swapListPositions L i j).Nodup :=
  (swapListPositions_perm L i j).nodup_iff.mpr hNodup

/-- Insertion mutation removing `L[src]` and reinserting it at `dst` when both are in bounds. -/
def insertListPos {α : Type*} (L : List α) (src dst : ℕ) : List α :=
  if hsrc : src < L.length then
    if dst < L.length then (L.eraseIdx src).insertIdx dst L[src] else L
  else L

/-- Insertion mutation preserves list permutations. -/
theorem insertListPos_perm {α : Type*} (L : List α) (src dst : ℕ) :
    (insertListPos L src dst).Perm L := by
  dsimp [insertListPos]; split_ifs with hsrc hdst
  · have hlen : dst ≤ (L.eraseIdx src).length := by rw [List.length_eraseIdx_of_lt hsrc]; omega
    exact (List.perm_insertIdx L[src] (L.eraseIdx src) hlen).trans
      (List.getElem_cons_eraseIdx_perm hsrc)
  · exact List.Perm.refl L
  · exact List.Perm.refl L

/-- Insertion mutation preserves duplicate-freeness. -/
theorem insertListPos_nodup {α : Type*} {L : List α} (hNodup : L.Nodup) (src dst : ℕ) :
    (insertListPos L src dst).Nodup :=
  (insertListPos_perm L src dst).nodup_iff.mpr hNodup

private lemma take_append_slice_append_drop {α : Type*} (L : List α) (lo len : ℕ) :
    L.take lo ++ (L.drop lo).take len ++ L.drop (lo + len) = L := by
  rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

/-- Inversion mutation reversing the contiguous sublist of length `len` starting at `lo`. -/
def invertListSublist {α : Type*} (L : List α) (lo len : ℕ) : List α :=
  L.take lo ++ ((L.drop lo).take len).reverse ++ L.drop (lo + len)

/-- Inversion mutation preserves list permutations. -/
theorem invertListSublist_perm {α : Type*} (L : List α) (lo len : ℕ) :
    (invertListSublist L lo len).Perm L := by
  dsimp [invertListSublist]
  have hP : (L.take lo ++ ((L.drop lo).take len).reverse ++ L.drop (lo + len)).Perm
      (L.take lo ++ (L.drop lo).take len ++ L.drop (lo + len)) :=
    ((List.reverse_perm _).append_left (L.take lo)).append_right (L.drop (lo + len))
  rwa [take_append_slice_append_drop L lo len] at hP

/-- Inversion mutation preserves duplicate-freeness. -/
theorem invertListSublist_nodup {α : Type*} {L : List α} (hNodup : L.Nodup) (lo len : ℕ) :
    (invertListSublist L lo len).Nodup :=
  (invertListSublist_perm L lo len).nodup_iff.mpr hNodup

/-- Scramble mutation replacing the slice at `lo` with `midPerm` when `midPerm` permutes it. -/
def scrambleListSublist {α : Type*} [DecidableEq α] (L : List α) (lo : ℕ) (midPerm : List α) :
    List α :=
  if midPerm.Perm ((L.drop lo).take midPerm.length) then
    L.take lo ++ midPerm ++ L.drop (lo + midPerm.length)
  else L

/-- Scramble mutation preserves list permutations. -/
theorem scrambleListSublist_perm {α : Type*} [DecidableEq α] (L : List α) (lo : ℕ)
    (midPerm : List α) : (scrambleListSublist L lo midPerm).Perm L := by
  dsimp [scrambleListSublist]; split_ifs with hPerm
  · have hP : (L.take lo ++ midPerm ++ L.drop (lo + midPerm.length)).Perm
        (L.take lo ++ (L.drop lo).take midPerm.length ++ L.drop (lo + midPerm.length)) :=
      (hPerm.append_left (L.take lo)).append_right (L.drop (lo + midPerm.length))
    rwa [take_append_slice_append_drop L lo midPerm.length] at hP
  · exact List.Perm.refl L

/-- Scramble mutation preserves duplicate-freeness. -/
theorem scrambleListSublist_nodup {α : Type*} [DecidableEq α] {L : List α} (hNodup : L.Nodup)
    (lo : ℕ) (midPerm : List α) : (scrambleListSublist L lo midPerm).Nodup :=
  (scrambleListSublist_perm L lo midPerm).nodup_iff.mpr hNodup

/-! ### 3. Order Crossover (`OX1`) and Order-based Crossover (`OX2`) -/

/-- Order Crossover (`OX1`) retaining `(p₁.drop lo).take len` followed by remaining `p₂` entries. -/
def orderCrossoverOX1 {α : Type*} [DecidableEq α] (p₁ p₂ : List α) (lo len : ℕ) : List α :=
  let slice := (p₁.drop lo).take len; slice ++ p₂.filter (fun x ↦ x ∉ slice)

/-- Order Crossover (`OX1`) preserves duplicate-freeness on permutation parents. -/
theorem orderCrossoverOX1_nodup {α : Type*} [DecidableEq α] {p₁ p₂ : List α}
    (hNodup : p₁.Nodup) (hPerm : p₁.Perm p₂) (lo len : ℕ) :
    (orderCrossoverOX1 p₁ p₂ lo len).Nodup := by
  dsimp [orderCrossoverOX1]
  have hSub : List.Sublist ((p₁.drop lo).take len) p₁ :=
    (List.take_sublist len (p₁.drop lo)).trans (List.drop_sublist lo p₁)
  refine List.nodup_append.mpr
    ⟨hSub.nodup hNodup, (hPerm.nodup_iff.mp hNodup).filter _, fun x hx y hy hxy ↦ ?_⟩
  subst hxy; exact (of_decide_eq_true (List.mem_filter.mp hy).2) hx

/-- Order Crossover (`OX1`) produces a permutation of `p₂` when `p₁.Nodup` and `p₁.Perm p₂`. -/
theorem orderCrossoverOX1_perm {α : Type*} [DecidableEq α] {p₁ p₂ : List α}
    (hNodup : p₁.Nodup) (hPerm : p₁.Perm p₂) (lo len : ℕ) :
    (orderCrossoverOX1 p₁ p₂ lo len).Perm p₂ := by
  refine (List.perm_ext_iff_of_nodup (orderCrossoverOX1_nodup hNodup hPerm lo len)
    (hPerm.nodup_iff.mp hNodup)).mpr fun x ↦ ?_
  dsimp [orderCrossoverOX1]; rw [List.mem_append, List.mem_filter]
  have hSub : List.Sublist ((p₁.drop lo).take len) p₁ :=
    (List.take_sublist len (p₁.drop lo)).trans (List.drop_sublist lo p₁)
  by_cases hx : x ∈ (p₁.drop lo).take len
  · simp [hx, hPerm.subset (hSub.subset hx)]
  · simp [hx]

/-- Sequentially replaces entries of `xs` satisfying `mask` with entries drawn from `rs`. -/
def replaceMasked {α : Type*} (mask : α → Bool) : List α → List α → List α
  | [], _ => []
  | x :: xs, [] => x :: xs
  | x :: xs, r :: rs =>
    if mask x then r :: replaceMasked mask xs rs else x :: replaceMasked mask xs (r :: rs)

private lemma replaceMasked_nil_right {α : Type*} (mask : α → Bool) :
    ∀ xs : List α, replaceMasked mask xs [] = xs
  | [] => rfl
  | _ :: _ => rfl

private lemma replaceMasked_of_false {α : Type*} (mask : α → Bool) {x : α} (hx : mask x = false)
    (xs rs : List α) :
    replaceMasked mask (x :: xs) rs = x :: replaceMasked mask xs rs := by
  cases rs with
  | nil => simp only [replaceMasked_nil_right]
  | cons r rs => simp [replaceMasked, hx]

/-- When `(xs.filter mask).length = rs.length`, `replaceMasked mask xs rs` permutes the unmasked
elements `xs.filter (fun x ↦ !mask x)` concatenated with `rs`. -/
theorem replaceMasked_perm_filter_append {α : Type*} (mask : α → Bool) :
    ∀ (xs rs : List α), (xs.filter mask).length = rs.length →
      (replaceMasked mask xs rs).Perm (xs.filter (fun x ↦ !mask x) ++ rs)
  | [], rs, hlen => by
    have hrs : rs = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst hrs; exact List.Perm.refl []
  | x :: xs, rs, hlen => by
    cases hx : mask x with
    | false =>
      rw [List.filter_cons_of_neg (by simp [hx])] at hlen
      rw [replaceMasked_of_false mask hx, List.filter_cons_of_pos (by simp [hx]), List.cons_append]
      exact (replaceMasked_perm_filter_append mask xs rs hlen).cons x
    | true =>
      rw [List.filter_cons_of_pos hx] at hlen
      cases rs with
      | nil => simp at hlen
      | cons r rs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        simp only [replaceMasked, hx, ↓reduceIte]
        rw [List.filter_cons_of_neg (by simp [hx])]
        exact ((replaceMasked_perm_filter_append mask xs rs hlen).cons r).trans
          List.perm_middle.symm

private lemma sublist_filter_mem_eq_of_nodup {α : Type*} [DecidableEq α] :
    ∀ {s l : List α}, s.Sublist l → l.Nodup → l.filter (fun x ↦ decide (x ∈ s)) = s
  | _, _, .slnil, _ => rfl
  | s, a :: l, .cons _ hSub, hl => by
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    have has : a ∉ s := fun h ↦ ha (hSub.subset h)
    rw [List.filter_cons_of_neg (by simp [has])]
    exact sublist_filter_mem_eq_of_nodup hSub hl'
  | _ :: s, a :: l, .cons_cons _ hSub, hl => by
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    rw [List.filter_cons_of_pos (by simp)]
    congr 1
    have hCongr : l.filter (fun x ↦ decide (x ∈ a :: s)) = l.filter (fun x ↦ decide (x ∈ s)) :=
      List.filter_congr fun x hx ↦ by
        have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
        simp [hxa]
    rw [hCongr]
    exact sublist_filter_mem_eq_of_nodup hSub hl'

/-- On a duplicate-free list `p₂`, filtering `p₂` by membership in `(p₂.drop lo).take len` recovers
`(p₂.drop lo).take len` in its exact order. -/
theorem filter_selected_eq_of_nodup {α : Type*} [DecidableEq α] {p₂ : List α}
    (hNodup : p₂.Nodup) (lo len : ℕ) :
    p₂.filter (fun x ↦ x ∈ (p₂.drop lo).take len) = (p₂.drop lo).take len :=
  sublist_filter_mem_eq_of_nodup
    ((List.take_sublist len (p₂.drop lo)).trans (List.drop_sublist lo p₂)) hNodup

/-- Order-based Crossover (`OX2`): replaces the entries of `p₁` belonging to the selected slice
`(p₂.drop lo).take len` in the order in which they appear in `p₂`. -/
def orderBasedCrossoverOX2 {α : Type*} [DecidableEq α] (p₁ p₂ : List α) (lo len : ℕ) : List α :=
  let selected := (p₂.drop lo).take len
  replaceMasked (fun x ↦ decide (x ∈ selected)) p₁ (p₂.filter (fun x ↦ x ∈ selected))

/-- Order-based Crossover (`OX2`) produces a permutation of `p₂` whenever `p₁.Perm p₂`. -/
theorem orderBasedCrossoverOX2_perm {α : Type*} [DecidableEq α] {p₁ p₂ : List α}
    (hPerm : p₁.Perm p₂) (lo len : ℕ) :
    (orderBasedCrossoverOX2 p₁ p₂ lo len).Perm p₂ := by
  dsimp [orderBasedCrossoverOX2]
  let mask : α → Bool := fun x ↦ decide (x ∈ (p₂.drop lo).take len)
  have hlen : (p₁.filter mask).length = (p₂.filter mask).length := (hPerm.filter mask).length_eq
  refine (replaceMasked_perm_filter_append mask p₁ (p₂.filter mask) hlen).trans ?_
  refine ((hPerm.filter (fun x ↦ !mask x)).append_right (p₂.filter mask)).trans ?_
  exact List.perm_append_comm.trans (List.filter_append_perm mask p₂)

/-- Order-based Crossover (`OX2`) preserves duplicate-freeness on permutation parents. -/
theorem orderBasedCrossoverOX2_nodup {α : Type*} [DecidableEq α] {p₁ p₂ : List α}
    (hNodup : p₁.Nodup) (hPerm : p₁.Perm p₂) (lo len : ℕ) :
    (orderBasedCrossoverOX2 p₁ p₂ lo len).Nodup :=
  ((orderBasedCrossoverOX2_perm hPerm lo len).trans hPerm.symm).nodup_iff.mpr hNodup

/-! ### 4. Partially Mapped Crossover (`PMX`) -/

/-- One-step partial mapping sending an entry of `s₁` to the aligned entry of `s₂`. -/
def pmxStep {α : Type*} [DecidableEq α] : List α → List α → α → Option α
  | a :: as, b :: bs, x => if x = a then some b else pmxStep as bs x
  | _, _, _ => none

/-- Bounded chain resolver iterating `pmxStep s₁ s₂` up to `n` steps until exiting `s₁`. -/
def pmxResolve {α : Type*} [DecidableEq α] : ℕ → List α → List α → α → α
  | 0, _, _, x => x
  | n + 1, s₁, s₂, x =>
    match pmxStep s₁ s₂ x with
    | none => x
    | some y => pmxResolve n s₁ s₂ y

/-- Partially Mapped Crossover (`PMX`): copies the middle slice `(p₁.drop lo).take len` from `p₁`
and resolves conflicts in the prefix and suffix of `p₂` via `pmxResolve`. -/
def partiallyMappedCrossoverPMX {α : Type*} [DecidableEq α] (p₁ p₂ : List α) (lo len : ℕ) :
    List α :=
  let s₁ := (p₁.drop lo).take len
  let s₂ := (p₂.drop lo).take len
  (p₂.take lo).map (pmxResolve s₁.length s₁ s₂) ++ s₁ ++
    (p₂.drop (lo + len)).map (pmxResolve s₁.length s₁ s₂)

/-- When `lo + len ≤ p₁.length` and `p₁.length = p₂.length`, the middle slice at `(lo, len)` of
`partiallyMappedCrossoverPMX p₁ p₂ lo len` is `(p₁.drop lo).take len`. -/
theorem partiallyMappedCrossoverPMX_sublist_mid {α : Type*} [DecidableEq α] {p₁ p₂ : List α}
    {lo len : ℕ} (hbound : lo + len ≤ p₁.length) (hlen : p₁.length = p₂.length) :
    ((partiallyMappedCrossoverPMX p₁ p₂ lo len).drop lo).take len = (p₁.drop lo).take len := by
  dsimp [partiallyMappedCrossoverPMX]
  rw [List.append_assoc]
  have hPreLen :
      ((p₂.take lo).map (pmxResolve ((p₁.drop lo).take len).length
        ((p₁.drop lo).take len) ((p₂.drop lo).take len))).length = lo := by
    rw [List.length_map, List.length_take]; omega
  have hMidLen : ((p₁.drop lo).take len).length = len := by
    rw [List.length_take, List.length_drop]; omega
  rw [List.drop_left' hPreLen, List.take_left' hMidLen]

private lemma pmxStep_eq_none_iff {α : Type*} [DecidableEq α] :
    ∀ {s₁ s₂ : List α}, s₁.length = s₂.length → ∀ x : α, pmxStep s₁ s₂ x = none ↔ x ∉ s₁
  | [], _, _, x => by simp [pmxStep]
  | a :: as, [], hlen, _ => by simp at hlen
  | a :: as, b :: bs, hlen, x => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [pmxStep, List.mem_cons, not_or]
    by_cases hxa : x = a
    · simp [hxa]
    · simp [hxa, pmxStep_eq_none_iff hlen x]

private lemma pmxStep_mem {α : Type*} [DecidableEq α] :
    ∀ {s₁ s₂ : List α} {x y : α}, pmxStep s₁ s₂ x = some y → x ∈ s₁ ∧ y ∈ s₂
  | [], _, _, _, h => by simp [pmxStep] at h
  | _ :: _, [], _, _, h => by simp [pmxStep] at h
  | a :: as, b :: bs, x, y, h => by
    simp only [pmxStep] at h
    split_ifs at h with hxa
    · obtain rfl := Option.some.inj h.symm
      exact ⟨hxa ▸ List.mem_cons_self, List.mem_cons_self⟩
    · obtain ⟨hx, hy⟩ := pmxStep_mem h
      exact ⟨List.mem_cons_of_mem a hx, List.mem_cons_of_mem b hy⟩

private lemma pmxStep_symm {α : Type*} [DecidableEq α] :
    ∀ {s₁ s₂ : List α}, s₁.Nodup → s₂.Nodup → ∀ {u v : α},
      pmxStep s₁ s₂ u = some v → pmxStep s₂ s₁ v = some u
  | [], _, _, _, _, _, h => by simp [pmxStep] at h
  | _ :: _, [], _, _, _, _, h => by simp [pmxStep] at h
  | a :: as, b :: bs, hs₁, hs₂, u, v, h => by
    obtain ⟨_, has⟩ := List.nodup_cons.mp hs₁
    obtain ⟨hb, hbs⟩ := List.nodup_cons.mp hs₂
    simp only [pmxStep] at h ⊢
    split_ifs at h with hua
    · obtain rfl := Option.some.inj h.symm; simp [hua]
    · have hvb : v ≠ b := fun hEq ↦ hb (hEq ▸ (pmxStep_mem h).2)
      simp [hvb, pmxStep_symm has hbs h]

private def pmxIterR {α : Type*} [DecidableEq α] (s₁ s₂ : List α) : ℕ → α → Option α
  | 0, x => some x
  | k + 1, x => (pmxIterR s₁ s₂ k x).bind (pmxStep s₁ s₂)

private lemma pmxStep_bind_pmxIterR {α : Type*} [DecidableEq α] (s₁ s₂ : List α) :
    ∀ (k : ℕ) (x : α), (pmxStep s₁ s₂ x).bind (pmxIterR s₁ s₂ k) = pmxIterR s₁ s₂ (k + 1) x
  | 0, x => by cases h : pmxStep s₁ s₂ x <;> simp [pmxIterR, h]
  | k + 1, x => by
    change (pmxStep s₁ s₂ x).bind (fun y ↦ (pmxIterR s₁ s₂ k y).bind (pmxStep s₁ s₂)) =
      (pmxIterR s₁ s₂ (k + 1) x).bind (pmxStep s₁ s₂)
    rw [← Option.bind_assoc, pmxStep_bind_pmxIterR s₁ s₂ k x]

private lemma pmxIterR_injective {α : Type*} [DecidableEq α] {s₁ s₂ : List α}
    (hs₁ : s₁.Nodup) (hs₂ : s₂.Nodup) {x : α} (hx : x ∉ s₂) :
    ∀ {i j : ℕ} {u : α}, pmxIterR s₁ s₂ i x = some u → pmxIterR s₁ s₂ j x = some u → i = j
  | 0, 0, _, _, _ => rfl
  | 0, j + 1, u, hi, hj => by
    obtain rfl := Option.some.inj hi.symm
    obtain ⟨w, _, hw⟩ := Option.bind_eq_some_iff.mp hj
    exact False.elim (hx (pmxStep_mem hw).2)
  | i + 1, 0, u, hi, hj => by
    obtain rfl := Option.some.inj hj.symm
    obtain ⟨w, _, hw⟩ := Option.bind_eq_some_iff.mp hi
    exact False.elim (hx (pmxStep_mem hw).2)
  | i + 1, j + 1, u, hi, hj => by
    obtain ⟨w₁, hi', hw₁⟩ := Option.bind_eq_some_iff.mp hi
    obtain ⟨w₂, hj', hw₂⟩ := Option.bind_eq_some_iff.mp hj
    have hwEq : w₁ = w₂ :=
      Option.some.inj ((pmxStep_symm hs₁ hs₂ hw₁).symm.trans (pmxStep_symm hs₁ hs₂ hw₂))
    exact congrArg (· + 1) (pmxIterR_injective hs₁ hs₂ hx hi' (hwEq ▸ hj'))

private lemma pmxResolve_mem_imp_iterR {α : Type*} [DecidableEq α] {s₁ s₂ : List α}
    (hsLen : s₁.length = s₂.length) :
    ∀ {n : ℕ} {x : α}, pmxResolve n s₁ s₂ x ∈ s₁ →
      ∀ {k : ℕ}, k ≤ n → ∃ u ∈ s₁, pmxIterR s₁ s₂ k x = some u
  | 0, x, hMem, k, hk => by
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    exact ⟨x, hMem, rfl⟩
  | n + 1, x, hMem, k, hk => by
    cases hStep : pmxStep s₁ s₂ x with
    | none =>
      simp only [pmxResolve, hStep] at hMem
      exact False.elim (((pmxStep_eq_none_iff hsLen x).mp hStep) hMem)
    | some y =>
      simp only [pmxResolve, hStep] at hMem
      cases k with
      | zero => exact ⟨x, (pmxStep_mem hStep).1, rfl⟩
      | succ k' =>
        rw [← pmxStep_bind_pmxIterR, hStep]
        exact pmxResolve_mem_imp_iterR hsLen hMem (Nat.le_of_succ_le_succ hk)

private lemma pmxResolve_not_mem {α : Type*} [DecidableEq α] {s₁ s₂ : List α}
    (hs₁ : s₁.Nodup) (hs₂ : s₂.Nodup) (hsLen : s₁.length = s₂.length) {x : α} (hx : x ∉ s₂) :
    pmxResolve s₁.length s₁ s₂ x ∉ s₁ := by
  intro hMem
  let f : Fin (s₁.length + 1) → α := fun k ↦ (pmxIterR s₁ s₂ k.1 x).getD x
  have hfSpec : ∀ k : Fin (s₁.length + 1),
      pmxIterR s₁ s₂ k.1 x = some (f k) ∧ f k ∈ s₁.toFinset := fun k ↦ by
    obtain ⟨u, hu, hEq⟩ := pmxResolve_mem_imp_iterR hsLen hMem (Nat.le_of_lt_succ k.2)
    have hfk : f k = u := by simp [f, hEq]
    exact ⟨hfk ▸ hEq, List.mem_toFinset.mpr (hfk ▸ hu)⟩
  have hfInj : Function.Injective f := fun i j hij ↦
    Fin.ext (pmxIterR_injective hs₁ hs₂ hx (hfSpec i).1 (hij ▸ (hfSpec j).1))
  have hSub : Finset.univ.image f ⊆ s₁.toFinset := fun z hz ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
    exact (hfSpec k).2
  have hCard1 : (Finset.univ.image f).card = s₁.length + 1 := by
    rw [Finset.card_image_of_injective _ hfInj, Finset.card_univ, Fintype.card_fin]
  have hCard2 : (Finset.univ.image f).card ≤ s₁.length :=
    (Finset.card_le_card hSub).trans s₁.toFinset_card_le
  omega

private lemma pmxResolve_exists_iterR {α : Type*} [DecidableEq α] (s₁ s₂ : List α) :
    ∀ (n : ℕ) (u : α), ∃ k ≤ n, pmxIterR s₁ s₂ k u = some (pmxResolve n s₁ s₂ u)
  | 0, u => ⟨0, le_rfl, rfl⟩
  | n + 1, u => by
    cases hStep : pmxStep s₁ s₂ u with
    | none => exact ⟨0, Nat.zero_le _, by simp [pmxIterR, pmxResolve, hStep]⟩
    | some y =>
      obtain ⟨k', hk', hEq⟩ := pmxResolve_exists_iterR s₁ s₂ n y
      refine ⟨k' + 1, Nat.succ_le_succ hk', ?_⟩
      rw [← pmxStep_bind_pmxIterR, hStep, pmxResolve, hStep]
      exact hEq

private lemma pmxIterR_rev_resolve {α : Type*} [DecidableEq α] {s₁ s₂ : List α}
    (hs₁ : s₁.Nodup) (hs₂ : s₂.Nodup) (hsLen : s₁.length = s₂.length) {x : α} (hx : x ∉ s₂) :
    ∀ (k : ℕ) {u : α} (r : ℕ), pmxIterR s₁ s₂ k x = some u → pmxResolve (k + r) s₂ s₁ u = x
  | 0, _, r, h => by
    obtain rfl := Option.some.inj h
    have hNone : pmxStep s₂ s₁ x = none := (pmxStep_eq_none_iff hsLen.symm x).mpr hx
    cases r with
    | zero => rfl
    | succ r' => simp [pmxResolve, hNone]
  | k + 1, u, r, h => by
    obtain ⟨w, hk, hw⟩ := Option.bind_eq_some_iff.mp h
    have hRev : pmxStep s₂ s₁ u = some w := pmxStep_symm hs₁ hs₂ hw
    have hAdd : k + 1 + r = (k + r) + 1 := by omega
    rw [hAdd, pmxResolve, hRev]
    exact pmxIterR_rev_resolve hs₁ hs₂ hsLen hx k r hk

private lemma pmxResolve_leftInv {α : Type*} [DecidableEq α] {s₁ s₂ : List α}
    (hs₁ : s₁.Nodup) (hs₂ : s₂.Nodup) (hsLen : s₁.length = s₂.length) (n : ℕ) {x : α}
    (hx : x ∉ s₂) :
    pmxResolve n s₂ s₁ (pmxResolve n s₁ s₂ x) = x := by
  obtain ⟨k, hk, hEq⟩ := pmxResolve_exists_iterR s₁ s₂ n x
  simpa only [Nat.add_sub_of_le hk] using pmxIterR_rev_resolve hs₁ hs₂ hsLen hx k (n - k) hEq

private lemma pmxResolve_mem_of_subset {α : Type*} [DecidableEq α] {s₁ s₂ p₂ : List α}
    (hSub : ∀ y ∈ s₂, y ∈ p₂) :
    ∀ (n : ℕ) {x : α}, x ∈ p₂ → pmxResolve n s₁ s₂ x ∈ p₂
  | 0, _, hx => hx
  | n + 1, x, hx => by
    cases hStep : pmxStep s₁ s₂ x with
    | none => simpa [pmxResolve, hStep] using hx
    | some y =>
      simp only [pmxResolve, hStep]
      exact pmxResolve_mem_of_subset hSub n (hSub y (pmxStep_mem hStep).2)

/-- Partially Mapped Crossover (`PMX`) preserves duplicate-freeness on permutation parents. -/
theorem partiallyMappedCrossoverPMX_nodup {α : Type*} [DecidableEq α] {p₁ p₂ : List α}
    (hNodup : p₁.Nodup) (hPerm : p₁.Perm p₂) (lo len : ℕ) :
    (partiallyMappedCrossoverPMX p₁ p₂ lo len).Nodup := by
  let s₁ := (p₁.drop lo).take len
  let s₂ := (p₂.drop lo).take len
  let f := pmxResolve s₁.length s₁ s₂
  let outer := p₂.take lo ++ p₂.drop (lo + len)
  have hp₂ : p₂.Nodup := hPerm.nodup_iff.mp hNodup
  have hs₁ : s₁.Nodup :=
    ((List.take_sublist len (p₁.drop lo)).trans (List.drop_sublist lo p₁)).nodup hNodup
  have hsLen : s₁.length = s₂.length := by
    simp only [s₁, s₂, List.length_take, List.length_drop, hPerm.length_eq]
  have hOuterPerm : (outer ++ s₂).Perm p₂ := by
    have h1 : (p₂.take lo ++ p₂.drop (lo + len) ++ s₂).Perm
        (p₂.take lo ++ s₂ ++ p₂.drop (lo + len)) := by
      rw [List.append_assoc, List.append_assoc]
      exact List.perm_append_comm.append_left (p₂.take lo)
    rwa [take_append_slice_append_drop p₂ lo len] at h1
  obtain ⟨hOuterNodup, hs₂, hDisjOuter⟩ := List.nodup_append.mp (hOuterPerm.nodup_iff.mpr hp₂)
  have hChildPerm : (partiallyMappedCrossoverPMX p₁ p₂ lo len).Perm (outer.map f ++ s₁) := by
    dsimp [partiallyMappedCrossoverPMX, outer]
    rw [List.map_append, List.append_assoc, List.append_assoc]
    exact List.perm_append_comm.append_left ((p₂.take lo).map f)
  refine hChildPerm.nodup_iff.mpr (List.nodup_append.mpr ⟨?_, hs₁, ?_⟩)
  · refine hOuterNodup.map_on fun x hx y hy hxy ↦ ?_
    have hxNot : x ∉ s₂ := fun h ↦ hDisjOuter x hx x h rfl
    have hyNot : y ∉ s₂ := fun h ↦ hDisjOuter y hy y h rfl
    have hInvX := pmxResolve_leftInv hs₁ hs₂ hsLen s₁.length hxNot
    have hInvY := pmxResolve_leftInv hs₁ hs₂ hsLen s₁.length hyNot
    exact hInvX.symm.trans ((congrArg (pmxResolve s₁.length s₂ s₁) hxy).trans hInvY)
  · intro z hz y hy hzy
    subst hzy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    exact pmxResolve_not_mem hs₁ hs₂ hsLen (fun h ↦ hDisjOuter x hx x h rfl) hy

/-- Partially Mapped Crossover (`PMX`) produces a permutation of `p₂` on duplicate-free
permutation parents. -/
theorem partiallyMappedCrossoverPMX_perm {α : Type*} [DecidableEq α] {p₁ p₂ : List α}
    (hNodup : p₁.Nodup) (hPerm : p₁.Perm p₂) (lo len : ℕ) :
    (partiallyMappedCrossoverPMX p₁ p₂ lo len).Perm p₂ := by
  let child := partiallyMappedCrossoverPMX p₁ p₂ lo len
  have hChildNodup : child.Nodup := partiallyMappedCrossoverPMX_nodup hNodup hPerm lo len
  have hp₂ : p₂.Nodup := hPerm.nodup_iff.mp hNodup
  have hs₁Sub : List.Sublist ((p₁.drop lo).take len) p₁ :=
    (List.take_sublist len (p₁.drop lo)).trans (List.drop_sublist lo p₁)
  have hs₂Sub : List.Sublist ((p₂.drop lo).take len) p₂ :=
    (List.take_sublist len (p₂.drop lo)).trans (List.drop_sublist lo p₂)
  have hMem : ∀ y ∈ child, y ∈ p₂ := fun y hy ↦ by
    dsimp [child, partiallyMappedCrossoverPMX] at hy
    rw [List.mem_append, List.mem_append] at hy
    rcases hy with (hPre | hMid) | hSuf
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hPre
      exact pmxResolve_mem_of_subset (fun _ h ↦ hs₂Sub.subset h) _ (List.mem_of_mem_take hx)
    · exact hPerm.subset (hs₁Sub.subset hMid)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hSuf
      exact pmxResolve_mem_of_subset (fun _ h ↦ hs₂Sub.subset h) _ (List.mem_of_mem_drop hx)
  have hLen : child.length = p₂.length := by
    have hEq := congrArg List.length (take_append_slice_append_drop p₂ lo len)
    simp only [child, partiallyMappedCrossoverPMX, List.length_append, List.length_map,
      List.length_take, List.length_drop, hPerm.length_eq] at hEq ⊢
    exact hEq
  have hFinEq : child.toFinset = p₂.toFinset := by
    refine Finset.eq_of_subset_of_card_le
      (fun y hy ↦ List.mem_toFinset.mpr (hMem y (List.mem_toFinset.mp hy))) ?_
    rw [List.toFinset_card_of_nodup hChildNodup, List.toFinset_card_of_nodup hp₂, hLen]
  exact (List.perm_ext_iff_of_nodup hChildNodup hp₂).mpr fun y ↦ by
    rw [← List.mem_toFinset, hFinEq, List.mem_toFinset]

/-! ### 5. Unified crossover and mutation operator dispatch -/

/-- Dispatch a `CrossoverOp` arm (`PMX`, `OX1`, or `OX2`) on parent lists `p₁` and `p₂` with slice
parameters `(lo, len)`. -/
def CrossoverOp.apply {α : Type*} [DecidableEq α] (op : CrossoverOp) (p₁ p₂ : List α)
    (lo len : ℕ) : List α :=
  match op with
  | .pmx => partiallyMappedCrossoverPMX p₁ p₂ lo len
  | .ox1 => orderCrossoverOX1 p₁ p₂ lo len
  | .ox2 => orderBasedCrossoverOX2 p₁ p₂ lo len

/-- Every `CrossoverOp` arm preserves duplicate-freeness on permutation parents. -/
theorem CrossoverOp.apply_nodup {α : Type*} [DecidableEq α] (op : CrossoverOp) {p₁ p₂ : List α}
    (hNodup : p₁.Nodup) (hPerm : p₁.Perm p₂) (lo len : ℕ) :
    (op.apply p₁ p₂ lo len).Nodup := by
  cases op with
  | pmx => exact partiallyMappedCrossoverPMX_nodup hNodup hPerm lo len
  | ox1 => exact orderCrossoverOX1_nodup hNodup hPerm lo len
  | ox2 => exact orderBasedCrossoverOX2_nodup hNodup hPerm lo len

/-- Every `CrossoverOp` arm produces a permutation of `p₂` on duplicate-free permutation
parents. -/
theorem CrossoverOp.apply_perm {α : Type*} [DecidableEq α] (op : CrossoverOp) {p₁ p₂ : List α}
    (hNodup : p₁.Nodup) (hPerm : p₁.Perm p₂) (lo len : ℕ) :
    (op.apply p₁ p₂ lo len).Perm p₂ := by
  cases op with
  | pmx => exact partiallyMappedCrossoverPMX_perm hNodup hPerm lo len
  | ox1 => exact orderCrossoverOX1_perm hNodup hPerm lo len
  | ox2 => exact orderBasedCrossoverOX2_perm hPerm lo len

/-- Dispatch a `MutationOp` arm (`swap`, `insertion`, `scramble`, or `inversion`) on list `L` with
index parameters `(a, b)` and scramble candidate `mid`. -/
def MutationOp.apply {α : Type*} [DecidableEq α] (op : MutationOp) (L : List α) (a b : ℕ)
    (mid : List α) : List α :=
  match op with
  | .swap => swapListPositions L a b
  | .insertion => insertListPos L a b
  | .scramble => scrambleListSublist L a mid
  | .inversion => invertListSublist L a b

/-- Every `MutationOp` arm preserves list permutations. -/
theorem MutationOp.apply_perm {α : Type*} [DecidableEq α] (op : MutationOp) (L : List α)
    (a b : ℕ) (mid : List α) :
    (op.apply L a b mid).Perm L := by
  cases op with
  | swap => exact swapListPositions_perm L a b
  | insertion => exact insertListPos_perm L a b
  | scramble => exact scrambleListSublist_perm L a mid
  | inversion => exact invertListSublist_perm L a b

/-- Every `MutationOp` arm preserves duplicate-freeness. -/
theorem MutationOp.apply_nodup {α : Type*} [DecidableEq α] (op : MutationOp) {L : List α}
    (hNodup : L.Nodup) (a b : ℕ) (mid : List α) :
    (op.apply L a b mid).Nodup :=
  (op.apply_perm L a b mid).nodup_iff.mpr hNodup

end Papers.arxiv_2604_22977
