module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Kalmanovich, Gabriel Nivasch,
   "All-even sets in $\mathbb{R}^2$ and $\mathbb{R}^3$", arXiv:2610.38864 (v1),
   https://arxiv.org/abs/2610.38864. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases

/-!
# Flip-Vector Sequences, Symmetries, and Six-Point Table 2 Classification

Formalization of the combinatorial half-turn flip-vector framework and exhaustive six-point
enumeration from Appendix A of Kalmanovich and Nivasch (*All-even sets in $\mathbb{R}^2$ and
$\mathbb{R}^3$*, `arXiv:2610.38864v1`, `AE_paper_v4.tex`, lines 1169–1220, Table 2):

* **Flip vectors and half-turn allowable sequences**: `BlockInterval`, `FlipVector`, `FlipSeq`,
  `IsValidFlipVector`, `FlipVector.IsSinglePair`, `applyFlipVector`, `applyFlipSeq`, and
  `IsValidHalfTurnSeq`.
* **Half-turn rotation and vertical-mirror symmetries**: `mirrorFlipVector`, `rotate1`,
  `mirrorSeq`, and `FlipSeqEquiv`.
* **Exhaustive $n = 6$ classification**: proving that there are exactly $57$ valid
  non-single-pair flip-vector sequences on $6$ points (`halfTurnSeq_six_count_eq_57`), and that
  every such sequence is equivalent under `FlipSeqEquiv 6` to one of the five canonical Table 2
  representatives `seq0`, `seq1`, `seq2`, `seq3`, `seq4` (`halfTurnSeq_six_equiv_table2`).
-/

public section

namespace Papers.arxiv_2610_38864

/-! ### Flip Vectors, Block Reversals, and Half-Turn Sequences -/

section FlipVectors

/-- A closed index interval `(l, r)` representing a contiguous block `[l, r]` of indices to be
reversed during a planar half-turn sweep. -/
abbrev BlockInterval := ℕ × ℕ

/-- A flip vector `((l₀, r₀), …, (l_{k-1}, r_{k-1}))` specifying disjoint sorted blocks reversed
simultaneously at a critical angle. -/
abbrev FlipVector := List BlockInterval

/-- A sequence of flip vectors encountered as a planar point set turns counterclockwise by $\pi$. -/
abbrev FlipSeq := List FlipVector

/-- A flip vector is valid on $n$ points if it is nonempty and consists of strictly sorted,
pairwise disjoint non-trivial intervals $0 \le \ell_0 < r_0 < \ell_1 < \cdots < r_{k-1} < n$. -/
@[expose] def IsValidFlipVector (n : ℕ) (v : FlipVector) : Prop :=
  v ≠ [] ∧ List.Pairwise (fun a b : BlockInterval ↦ a.2 < b.1) v ∧
    ∀ lr ∈ v, lr.1 < lr.2 ∧ lr.2 < n

/-- Definitional unfolding of `IsValidFlipVector`. -/
theorem isValidFlipVector_def (n : ℕ) (v : FlipVector) :
    IsValidFlipVector n v =
      (v ≠ [] ∧ List.Pairwise (fun a b : BlockInterval ↦ a.2 < b.1) v ∧
        ∀ lr ∈ v, lr.1 < lr.2 ∧ lr.2 < n) := by
  rfl

/-- Equivalence unfolding of `IsValidFlipVector`. -/
@[simp, grind =]
theorem isValidFlipVector_iff {n : ℕ} {v : FlipVector} :
    IsValidFlipVector n v ↔
      v ≠ [] ∧ List.Pairwise (fun a b : BlockInterval ↦ a.2 < b.1) v ∧
        ∀ lr ∈ v, lr.1 < lr.2 ∧ lr.2 < n :=
  Iff.rfl

instance instDecidableIsValidFlipVector (n : ℕ) (v : FlipVector) :
    Decidable (IsValidFlipVector n v) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- A flip vector is a *single pair* if it consists of a single adjacent transposition
`[(l, l + 1)]`, which geometrically corresponds to a singly-determined secant direction. -/
@[expose] def FlipVector.IsSinglePair (v : FlipVector) : Prop :=
  ∃ l : ℕ, v = [(l, l + 1)]

/-- Definitional unfolding of `FlipVector.IsSinglePair`. -/
theorem FlipVector.isSinglePair_def (v : FlipVector) :
    FlipVector.IsSinglePair v = ∃ l : ℕ, v = [(l, l + 1)] := by
  rfl

/-- Equivalence unfolding of `FlipVector.IsSinglePair`. -/
@[simp, grind =]
theorem FlipVector.isSinglePair_iff {v : FlipVector} :
    FlipVector.IsSinglePair v ↔ ∃ l : ℕ, v = [(l, l + 1)] :=
  Iff.rfl

instance instDecidableFlipVectorIsSinglePair (v : FlipVector) :
    Decidable (FlipVector.IsSinglePair v) :=
  match v with
  | [(l, r)] =>
    decidable_of_iff (r = l + 1)
      ⟨fun h ↦ by subst h; exact ⟨l, rfl⟩,
       fun ⟨l', h⟩ ↦ by simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h; omega⟩
  | [] => isFalse (by simp)
  | _ :: _ :: _ => isFalse (by simp)

/-- The initial identity permutation `(0, 1, …, n - 1)`. -/
@[expose] def initialPermList (n : ℕ) : List ℕ :=
  List.range n

/-- Definitional unfolding of `initialPermList`. -/
theorem initialPermList_def (n : ℕ) : initialPermList n = List.range n := by
  rfl

/-- The final reversed permutation `(n - 1, …, 1, 0)`. -/
@[expose] def finalPermList (n : ℕ) : List ℕ :=
  (List.range n).reverse

/-- Definitional unfolding of `finalPermList`. -/
theorem finalPermList_def (n : ℕ) : finalPermList n = (List.range n).reverse := by
  rfl

/-- A permutation list is strictly increasing on `[l, r]` if consecutive entries on `[l, r)` are
strictly increasing. -/
@[expose] def isIncreasingOn (perm : List ℕ) (l r : ℕ) : Prop :=
  ∀ k ∈ (List.range r).drop l, perm[k]! < perm[k + 1]!

/-- Definitional unfolding of `isIncreasingOn`. -/
theorem isIncreasingOn_def (perm : List ℕ) (l r : ℕ) :
    isIncreasingOn perm l r = ∀ k ∈ (List.range r).drop l, perm[k]! < perm[k + 1]! := by
  rfl

instance instDecidableIsIncreasingOn (perm : List ℕ) (l r : ℕ) :
    Decidable (isIncreasingOn perm l r) :=
  inferInstanceAs (Decidable (∀ k ∈ (List.range r).drop l, perm[k]! < perm[k + 1]!))

/-- A flip vector `v` is applicable to `perm` if `perm` is strictly increasing on every interval
`(l, r) ∈ v`. -/
@[expose] def isApplicable (perm : List ℕ) (v : FlipVector) : Prop :=
  ∀ lr ∈ v, isIncreasingOn perm lr.1 lr.2

/-- Definitional unfolding of `isApplicable`. -/
theorem isApplicable_def (perm : List ℕ) (v : FlipVector) :
    isApplicable perm v = ∀ lr ∈ v, isIncreasingOn perm lr.1 lr.2 := by
  rfl

instance instDecidableIsApplicable (perm : List ℕ) (v : FlipVector) :
    Decidable (isApplicable perm v) :=
  inferInstanceAs (Decidable (∀ lr ∈ v, isIncreasingOn perm lr.1 lr.2))

/-- Reverse the contiguous slice `[lr.1, lr.2]` of `perm`. -/
@[expose] def reverseInterval (perm : List ℕ) (lr : BlockInterval) : List ℕ :=
  perm.take lr.1 ++ ((perm.drop lr.1).take (lr.2 + 1 - lr.1)).reverse ++ perm.drop (lr.2 + 1)

/-- Definitional unfolding of `reverseInterval`. -/
theorem reverseInterval_def (perm : List ℕ) (lr : BlockInterval) :
    reverseInterval perm lr =
      perm.take lr.1 ++ ((perm.drop lr.1).take (lr.2 + 1 - lr.1)).reverse ++
        perm.drop (lr.2 + 1) := by
  rfl

/-- Apply a flip vector `v` to `perm` by reversing each block in `v`. -/
@[expose] def applyFlipVector (perm : List ℕ) (v : FlipVector) : List ℕ :=
  v.foldl reverseInterval perm

/-- Definitional unfolding of `applyFlipVector`. -/
theorem applyFlipVector_def (perm : List ℕ) (v : FlipVector) :
    applyFlipVector perm v = v.foldl reverseInterval perm := by
  rfl

/-- Apply a sequence of flip vectors sequentially to `perm`. -/
@[expose] def applyFlipSeq (perm : List ℕ) (seq : FlipSeq) : List ℕ :=
  seq.foldl applyFlipVector perm

/-- Definitional unfolding of `applyFlipSeq`. -/
theorem applyFlipSeq_def (perm : List ℕ) (seq : FlipSeq) :
    applyFlipSeq perm seq = seq.foldl applyFlipVector perm := by
  rfl

/-- A flip-vector sequence `seq` is valid starting from permutation `perm` if each step is a valid
non-single-pair flip vector applicable to the current permutation and the sequence terminates at
`finalPermList n`. -/
@[expose] def IsValidHalfTurnSeqFrom (n : ℕ) : List ℕ → FlipSeq → Prop
  | perm, [] => perm = finalPermList n
  | perm, v :: rest =>
    IsValidFlipVector n v ∧ ¬ FlipVector.IsSinglePair v ∧ isApplicable perm v ∧
      IsValidHalfTurnSeqFrom n (applyFlipVector perm v) rest

/-- Base-case unfolding of `IsValidHalfTurnSeqFrom`. -/
@[simp] theorem isValidHalfTurnSeqFrom_nil (n : ℕ) (perm : List ℕ) :
    IsValidHalfTurnSeqFrom n perm [] ↔ perm = finalPermList n :=
  Iff.rfl

/-- Cons-case unfolding of `IsValidHalfTurnSeqFrom`. -/
@[simp] theorem isValidHalfTurnSeqFrom_cons (n : ℕ) (perm : List ℕ)
    (v : FlipVector) (rest : FlipSeq) :
    IsValidHalfTurnSeqFrom n perm (v :: rest) ↔
      IsValidFlipVector n v ∧ ¬ FlipVector.IsSinglePair v ∧ isApplicable perm v ∧
        IsValidHalfTurnSeqFrom n (applyFlipVector perm v) rest :=
  Iff.rfl

instance instDecidableIsValidHalfTurnSeqFrom (n : ℕ) :
    ∀ (perm : List ℕ) (seq : FlipSeq), Decidable (IsValidHalfTurnSeqFrom n perm seq)
  | perm, [] => inferInstanceAs (Decidable (perm = finalPermList n))
  | perm, v :: rest =>
    @instDecidableAnd _ _ (instDecidableIsValidFlipVector n v)
      (@instDecidableAnd _ _ (@instDecidableNot _ (instDecidableFlipVectorIsSinglePair v))
        (@instDecidableAnd _ _ (instDecidableIsApplicable perm v)
          (instDecidableIsValidHalfTurnSeqFrom n (applyFlipVector perm v) rest)))

/-- A flip-vector sequence `seq` on $n$ points is valid (with no singly-determined directions) if
it leads from `(0, 1, …, n - 1)` to `(n - 1, …, 1, 0)` by valid non-single-pair applicable steps. -/
@[expose] def IsValidHalfTurnSeq (n : ℕ) (seq : FlipSeq) : Prop :=
  IsValidHalfTurnSeqFrom n (initialPermList n) seq

/-- Definitional unfolding of `IsValidHalfTurnSeq`. -/
theorem isValidHalfTurnSeq_def (n : ℕ) (seq : FlipSeq) :
    IsValidHalfTurnSeq n seq = IsValidHalfTurnSeqFrom n (initialPermList n) seq := by
  rfl

instance instDecidableIsValidHalfTurnSeq (n : ℕ) (seq : FlipSeq) :
    Decidable (IsValidHalfTurnSeq n seq) :=
  instDecidableIsValidHalfTurnSeqFrom n (initialPermList n) seq

end FlipVectors

/-! ### Half-Turn Rotation and Vertical-Mirror Symmetries -/

section Symmetries

/-- Mirror a flip vector across the midpoint of `0, …, n - 1` (`\overline{p_A(\alpha)}`), sending
`((l₀, r₀), …, (l_{k-1}, r_{k-1}))` to
`((n - 1 - r_{k-1}, n - 1 - l_{k-1}), …, (n - 1 - r₀, n - 1 - l₀))`. -/
@[expose] def mirrorFlipVector (n : ℕ) (v : FlipVector) : FlipVector :=
  v.reverse.map fun lr ↦ (n - 1 - lr.2, n - 1 - lr.1)

/-- Definitional unfolding of `mirrorFlipVector`. -/
theorem mirrorFlipVector_def (n : ℕ) (v : FlipVector) :
    mirrorFlipVector n v = v.reverse.map fun lr ↦ (n - 1 - lr.2, n - 1 - lr.1) := by
  rfl

/-- Single-step cyclic half-turn rotation of a flip-vector sequence, advancing past the first
critical angle and appending its mirrored flip vector at the end. -/
@[expose] def rotate1 (n : ℕ) : FlipSeq → FlipSeq
  | [] => []
  | v :: rest => rest ++ [mirrorFlipVector n v]

/-- Base-case unfolding of `rotate1`. -/
@[simp] theorem rotate1_nil (n : ℕ) : rotate1 n [] = [] := by
  rfl

/-- Definitional unfolding of `rotate1`. -/
theorem rotate1_cons (n : ℕ) (v : FlipVector) (rest : FlipSeq) :
    rotate1 n (v :: rest) = rest ++ [mirrorFlipVector n v] := by
  rfl

/-- Vertical-axis mirror reversal of a flip-vector sequence
(`p_A(\alpha_{m-1}), …, p_A(\alpha_0)`). -/
@[expose] def mirrorSeq (seq : FlipSeq) : FlipSeq :=
  seq.reverse

/-- Definitional unfolding of `mirrorSeq`. -/
theorem mirrorSeq_def (seq : FlipSeq) : mirrorSeq seq = seq.reverse := by
  rfl

/-- Equivalence relation on valid flip-vector sequences on $n$ points generated by cyclic half-turn
rotation (`rotate1 n`) and vertical reflection (`mirrorSeq`). -/
inductive FlipSeqEquiv (n : ℕ) : FlipSeq → FlipSeq → Prop
  | refl (s : FlipSeq) : FlipSeqEquiv n s s
  | rot (s : FlipSeq) (hvalid : ∀ v ∈ s, IsValidFlipVector n v) :
      FlipSeqEquiv n s (rotate1 n s)
  | mirror (s : FlipSeq) (hvalid : ∀ v ∈ s, IsValidFlipVector n v) :
      FlipSeqEquiv n s (mirrorSeq s)
  | symm {s t : FlipSeq} : FlipSeqEquiv n s t → FlipSeqEquiv n t s
  | trans {s t u : FlipSeq} : FlipSeqEquiv n s t → FlipSeqEquiv n t u → FlipSeqEquiv n s u

/-- Iterated single-step half-turn rotations of a flip-vector sequence. -/
@[expose] def iterRotate1 (n : ℕ) : ℕ → FlipSeq → List FlipSeq
  | 0, s => [s]
  | k + 1, s => s :: iterRotate1 n k (rotate1 n s)

/-- All flip-vector sequences obtained from `seq` by at most `2 * seq.length` cyclic half-turn
rotations, optionally composed with vertical mirroring. -/
@[expose] def allEquivSeqs (n : ℕ) (seq : FlipSeq) : List FlipSeq :=
  iterRotate1 n (2 * seq.length) seq ++ iterRotate1 n (2 * seq.length) (mirrorSeq seq)

private theorem all_valid_rotate1 {n : ℕ} {s : FlipSeq}
    (hs : ∀ v ∈ s, IsValidFlipVector n v) :
    ∀ v ∈ rotate1 n s, IsValidFlipVector n v := by
  cases s with
  | nil => simp [rotate1]
  | cons v rest =>
    simp only [rotate1_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro w (hw | rfl)
    · exact hs w (List.mem_cons_of_mem _ hw)
    · rcases hs v (by simp) with ⟨hne, hpair, hbounds⟩
      refine ⟨by simp [mirrorFlipVector, hne], ?_, ?_⟩
      · simp only [mirrorFlipVector]
        rw [List.pairwise_map, List.pairwise_reverse, List.pairwise_iff_getElem]
        intro i j hi hj hij
        rw [List.pairwise_iff_getElem] at hpair
        have hlt := hpair i j hi hj hij
        have hi_b := hbounds v[i] (List.getElem_mem _)
        have hj_b := hbounds v[j] (List.getElem_mem _)
        dsimp only
        omega
      · intro lr hlr
        simp only [mirrorFlipVector, List.mem_map, List.mem_reverse] at hlr
        rcases hlr with ⟨x, hx, rfl⟩
        have hx_b := hbounds x hx
        dsimp only
        omega

private theorem flipSeqEquiv_of_mem_iterRotate1 {n k : ℕ} {s t : FlipSeq}
    (hs : ∀ v ∈ s, IsValidFlipVector n v) (ht : t ∈ iterRotate1 n k s) :
    FlipSeqEquiv n s t := by
  induction k generalizing s with
  | zero =>
    simp only [iterRotate1, List.mem_singleton] at ht
    subst ht
    exact FlipSeqEquiv.refl _
  | succ k ih =>
    simp only [iterRotate1, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact FlipSeqEquiv.refl _
    · exact FlipSeqEquiv.trans (FlipSeqEquiv.rot _ hs) (ih (all_valid_rotate1 hs) ht)

/-- Every sequence in `allEquivSeqs n seq` is equivalent to `seq` under `FlipSeqEquiv n`. -/
theorem flipSeqEquiv_of_mem_allEquivSeqs {n : ℕ} {seq t : FlipSeq}
    (hseq : ∀ v ∈ seq, IsValidFlipVector n v) (ht : t ∈ allEquivSeqs n seq) :
    FlipSeqEquiv n seq t := by
  simp only [allEquivSeqs, List.mem_append] at ht
  rcases ht with ht | ht
  · exact flipSeqEquiv_of_mem_iterRotate1 hseq ht
  · have hmir : ∀ v ∈ mirrorSeq seq, IsValidFlipVector n v :=
      fun v hv ↦ hseq v (List.mem_reverse.mp hv)
    exact FlipSeqEquiv.trans (FlipSeqEquiv.mirror _ hseq) (flipSeqEquiv_of_mem_iterRotate1 hmir ht)

end Symmetries

/-! ### Exhaustive Six-Point Enumeration and Table 2 Classification -/

section EnumerationSix

/-- Canonical Sequence 0 from Table 2 (`(05)`), corresponding to six collinear points. -/
@[expose] def seq0 : FlipSeq :=
  [[(0, 5)]]

/-- Canonical Sequence 1 from Table 2 (`(01,23),(12,34),(01,23,45),(12,34),(23,45),(02,34)`). -/
@[expose] def seq1 : FlipSeq :=
  [[(0, 1), (2, 3)], [(1, 2), (3, 4)], [(0, 1), (2, 3), (4, 5)],
   [(1, 2), (3, 4)], [(2, 3), (4, 5)], [(0, 2), (3, 4)]]

/-- Canonical Sequence 2 from Table 2
(`(12,34),(01,23,45),(12,34),(01,23,45),(12,34),(01,23,45)`). -/
@[expose] def seq2 : FlipSeq :=
  [[(1, 2), (3, 4)], [(0, 1), (2, 3), (4, 5)], [(1, 2), (3, 4)],
   [(0, 1), (2, 3), (4, 5)], [(1, 2), (3, 4)], [(0, 1), (2, 3), (4, 5)]]

/-- Canonical Sequence 3 from Table 2 (`(13),(01,34),(23,45),(12,34),(01,23),(12,34),(01,45)`). -/
@[expose] def seq3 : FlipSeq :=
  [[(1, 3)], [(0, 1), (3, 4)], [(2, 3), (4, 5)], [(1, 2), (3, 4)],
   [(0, 1), (2, 3)], [(1, 2), (3, 4)], [(0, 1), (4, 5)]]

/-- Canonical Sequence 4 from Table 2
(`(01,23),(12,34),(01,23,45),(12,34),(01,23),(12,45),(01,34)`). -/
@[expose] def seq4 : FlipSeq :=
  [[(0, 1), (2, 3)], [(1, 2), (3, 4)], [(0, 1), (2, 3), (4, 5)],
   [(1, 2), (3, 4)], [(0, 1), (2, 3)], [(1, 2), (4, 5)], [(0, 1), (3, 4)]]

/-- The five Table 2 equivalence-class representatives for $n = 6$. -/
@[expose] def table2Seqs : List FlipSeq :=
  [seq0, seq1, seq2, seq3, seq4]

/-- All $26$ valid non-single-pair flip vectors on $n = 6$. -/
@[expose] def allGoodFlipVectors6 : List FlipVector :=
  ((List.range 6).flatMap fun l ↦ ((List.range 6).drop (l + 2)).map fun r ↦ [(l, r)]) ++
  ((List.range 6).flatMap fun l₀ ↦ ((List.range 6).drop (l₀ + 1)).flatMap fun r₀ ↦
    ((List.range 6).drop (r₀ + 1)).flatMap fun l₁ ↦ ((List.range 6).drop (l₁ + 1)).map fun r₁ ↦
      [(l₀, r₀), (l₁, r₁)]) ++
  [[(0, 1), (2, 3), (4, 5)]]

private theorem allGoodFlipVectors6_valid :
    allGoodFlipVectors6.all (fun v ↦ decide (IsValidFlipVector 6 v ∧ ¬ FlipVector.IsSinglePair v)) =
      true := by
  decide

private theorem mem_allGoodFlipVectors6_of_valid {v : FlipVector}
    (hv : IsValidFlipVector 6 v) (hns : ¬ FlipVector.IsSinglePair v) :
    v ∈ allGoodFlipVectors6 := by
  rcases hv with ⟨hne, hpair, hbounds⟩
  match v with
  | [] => exact absurd rfl hne
  | [(l, r)] =>
    have hlr := hbounds (l, r) (by simp)
    have hne1 : r ≠ l + 1 := fun h ↦ hns ⟨l, by simp [h]⟩
    have hl : l < 4 := by omega
    have hr : r < 6 := hlr.2
    interval_cases l <;> interval_cases r <;> first | omega | decide
  | [(l₀, r₀), (l₁, r₁)] =>
    have h0 := hbounds (l₀, r₀) (by simp)
    have h1 := hbounds (l₁, r₁) (by simp)
    have h01 : r₀ < l₁ := (List.pairwise_cons.mp hpair).1 (l₁, r₁) (by simp)
    have hl₀ : l₀ < 3 := by omega
    have hr₀ : r₀ < 4 := by omega
    have hl₁ : l₁ < 5 := by omega
    have hr₁ : r₁ < 6 := h1.2
    interval_cases l₀ <;> interval_cases r₀ <;> interval_cases l₁ <;> interval_cases r₁ <;>
      first | omega | decide
  | [(l₀, r₀), (l₁, r₁), (l₂, r₂)] =>
    have h0 := hbounds (l₀, r₀) (by simp)
    have h2 := hbounds (l₂, r₂) (by simp)
    have h01 : r₀ < l₁ := (List.pairwise_cons.mp hpair).1 (l₁, r₁) (by simp)
    have h12 : r₁ < l₂ := (List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).1 (l₂, r₂)
      (by simp)
    have h1 := hbounds (l₁, r₁) (by simp)
    have heq : [(l₀, r₀), (l₁, r₁), (l₂, r₂)] = [(0, 1), (2, 3), (4, 5)] := by
      simp only [List.cons.injEq, Prod.mk.injEq, and_true]
      omega
    rw [heq]
    decide
  | (l₀, r₀) :: (l₁, r₁) :: (l₂, r₂) :: (l₃, r₃) :: rest =>
    have h0 := hbounds (l₀, r₀) (by simp)
    have h1 := hbounds (l₁, r₁) (by simp)
    have h2 := hbounds (l₂, r₂) (by simp)
    have h3 := hbounds (l₃, r₃) (by simp)
    have h01 : r₀ < l₁ := (List.pairwise_cons.mp hpair).1 (l₁, r₁) (by simp)
    have h12 : r₁ < l₂ := (List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).1 (l₂, r₂)
      (by simp)
    have h23 : r₂ < l₃ :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).2).1
        (l₃, r₃) (by simp)
    omega

/-- Characterization of `allGoodFlipVectors6` as the exact list of valid non-single-pair flip
vectors on $6$ points. -/
theorem mem_allGoodFlipVectors6_iff {v : FlipVector} :
    v ∈ allGoodFlipVectors6 ↔ IsValidFlipVector 6 v ∧ ¬ FlipVector.IsSinglePair v := by
  refine ⟨fun hv ↦ ?_, fun ⟨hv, hns⟩ ↦ mem_allGoodFlipVectors6_of_valid hv hns⟩
  have h := List.all_eq_true.mp allGoodFlipVectors6_valid v hv
  exact decide_eq_true_eq.mp h

/-- Number of inversions in a list of natural numbers. -/
@[expose] def invCount : List ℕ → ℕ
  | [] => 0
  | x :: xs => (xs.map fun y ↦ if y < x then 1 else 0).sum + invCount xs

private theorem ite_lt_nat_le_one (x y : ℕ) : (if x < y then 1 else 0) ≤ 1 := by
  split_ifs <;> omega

private theorem ite_lt_nat_eq_zero {x y : ℕ} (h : ¬ x < y) :
    (if x < y then 1 else 0) = 0 :=
  ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt h)

private theorem ite_lt_nat_eq_one {x y : ℕ} (h : x < y) :
    (if x < y then 1 else 0) = 1 :=
  ite_eq_left_iff.mpr (fun hlt ↦ absurd h hlt)

private theorem invCount_le_fifteen_of_length_six {perm : List ℕ} (hlen : perm.length = 6) :
    invCount perm ≤ 15 := by
  rcases perm with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen
  simp only [invCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have h1 := ite_lt_nat_le_one b a; have h2 := ite_lt_nat_le_one c a
  have h3 := ite_lt_nat_le_one d a; have h4 := ite_lt_nat_le_one e a
  have h5 := ite_lt_nat_le_one f a; have h6 := ite_lt_nat_le_one c b
  have h7 := ite_lt_nat_le_one d b; have h8 := ite_lt_nat_le_one e b
  have h9 := ite_lt_nat_le_one f b; have h10 := ite_lt_nat_le_one d c
  have h11 := ite_lt_nat_le_one e c; have h12 := ite_lt_nat_le_one f c
  have h13 := ite_lt_nat_le_one e d; have h14 := ite_lt_nat_le_one f d
  have h15 := ite_lt_nat_le_one f e
  omega

private theorem applyFlipVector_length_six {perm : List ℕ} (hlen : perm.length = 6)
    {v : FlipVector} (hv : v ∈ allGoodFlipVectors6) :
    (applyFlipVector perm v).length = 6 := by
  rcases perm with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen
  fin_cases hv <;> rfl

private theorem invCount_applyFlipVector_ge_two {perm : List ℕ} (hlen : perm.length = 6)
    {v : FlipVector} (hv : v ∈ allGoodFlipVectors6) (happ : isApplicable perm v) :
    invCount perm + 2 ≤ invCount (applyFlipVector perm v) := by
  rcases perm with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen
  fin_cases hv <;>
    (simp only [isApplicable, isIncreasingOn, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.range_succ, List.range_zero, List.drop_succ_cons,
      List.drop_zero, List.nil_append, List.cons_append, List.getElem!_cons_zero,
      List.getElem!_cons_succ] at happ
     simp only [applyFlipVector, reverseInterval, List.foldl_cons, List.foldl_nil,
       List.take_zero, List.take_succ_cons, List.drop_zero, List.drop_succ_cons,
       List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
       invCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
     simp (discharger := omega) only [ite_lt_nat_eq_zero, ite_lt_nat_eq_one]
     omega)

/-- Exhaustive depth-bounded search generating all valid non-single-pair flip-vector sequences on
$6$ points starting from `perm`. -/
@[expose] def allValidSeqsFrom6 : ℕ → List ℕ → List FlipSeq
  | fuel, perm =>
    if perm == finalPermList 6 then [[]]
    else match fuel with
      | 0 => []
      | fuel' + 1 =>
        (allGoodFlipVectors6.filter fun v ↦ decide (isApplicable perm v)).flatMap fun v ↦
          (allValidSeqsFrom6 fuel' (applyFlipVector perm v)).map (v :: ·)

/-- Step unfolding of `allValidSeqsFrom6`. -/
theorem allValidSeqsFrom6_def (fuel : ℕ) (perm : List ℕ) :
    allValidSeqsFrom6 fuel perm =
      if perm == finalPermList 6 then [[]]
      else match fuel with
        | 0 => []
        | fuel' + 1 =>
          (allGoodFlipVectors6.filter fun v ↦ decide (isApplicable perm v)).flatMap fun v ↦
            (allValidSeqsFrom6 fuel' (applyFlipVector perm v)).map (v :: ·) := by
  cases fuel <;> rfl

private theorem isValidHalfTurnSeqFrom_six_iff_mem_allValidSeqsFrom6 :
    ∀ (fuel : ℕ) {perm : List ℕ},
      perm.length = 6 → 15 - invCount perm ≤ 2 * fuel + 1 → ∀ (seq : FlipSeq),
      IsValidHalfTurnSeqFrom 6 perm seq ↔ seq ∈ allValidSeqsFrom6 fuel perm
  | fuel, perm, _hlen, _hfuel, [] => by
    rw [isValidHalfTurnSeqFrom_nil, allValidSeqsFrom6_def]
    by_cases hfin : perm = finalPermList 6
    · simp [hfin]
    · cases fuel <;> simp [hfin]
  | fuel, perm, hlen, hfuel, v :: rest => by
    rw [isValidHalfTurnSeqFrom_cons, allValidSeqsFrom6_def]
    by_cases hfin : perm = finalPermList 6
    · subst hfin
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_singleton, reduceCtorEq, iff_false,
        not_and]
      intro hv hns happ
      have hv' := mem_allGoodFlipVectors6_iff.mpr ⟨hv, hns⟩
      have hlen6 : (finalPermList 6).length = 6 := by decide
      have hinc := invCount_applyFlipVector_ge_two hlen6 hv' happ
      have hle : invCount (finalPermList 6) = 15 := by decide
      have hle' := invCount_le_fifteen_of_length_six (applyFlipVector_length_six hlen6 hv')
      omega
    · cases fuel with
      | zero =>
        simp only [beq_iff_eq, hfin, ↓reduceIte, List.not_mem_nil, iff_false, not_and]
        intro hv hns happ
        have hv' := mem_allGoodFlipVectors6_iff.mpr ⟨hv, hns⟩
        have hinc := invCount_applyFlipVector_ge_two hlen hv' happ
        have hle' := invCount_le_fifteen_of_length_six (applyFlipVector_length_six hlen hv')
        omega
      | succ fuel' =>
        simp only [beq_iff_eq, hfin, ↓reduceIte, List.mem_flatMap, List.mem_filter,
          decide_eq_true_eq, List.mem_map, List.cons.injEq]
        constructor
        · rintro ⟨hv, hns, happ, hrest⟩
          have hv' := mem_allGoodFlipVectors6_iff.mpr ⟨hv, hns⟩
          have hinc := invCount_applyFlipVector_ge_two hlen hv' happ
          have hlen' := applyFlipVector_length_six hlen hv'
          refine ⟨v, ⟨hv', happ⟩, rest, ?_, rfl, rfl⟩
          exact (isValidHalfTurnSeqFrom_six_iff_mem_allValidSeqsFrom6
            fuel' hlen' (by omega) rest).mp hrest
        · rintro ⟨w, ⟨hw, happ⟩, rest', hmem, rfl, rfl⟩
          obtain ⟨hv, hns⟩ := mem_allGoodFlipVectors6_iff.mp hw
          have hinc := invCount_applyFlipVector_ge_two hlen hw happ
          have hlen' := applyFlipVector_length_six hlen hw
          exact ⟨hv, hns, happ,
            (isValidHalfTurnSeqFrom_six_iff_mem_allValidSeqsFrom6
              fuel' hlen' (by omega) rest').mpr hmem⟩

/-- Characterization of all valid non-single-pair flip-vector sequences on $6$ points as the
explicitly computed list `allValidSeqsFrom6 7 (initialPermList 6)`. -/
theorem isValidHalfTurnSeq_six_iff_mem (seq : FlipSeq) :
    IsValidHalfTurnSeq 6 seq ↔ seq ∈ allValidSeqsFrom6 7 (initialPermList 6) :=
  isValidHalfTurnSeqFrom_six_iff_mem_allValidSeqsFrom6 7 (by decide) (by decide) seq

/-- There are exactly $57$ valid non-single-pair flip-vector sequences on $6$ points. -/
theorem halfTurnSeq_six_count_eq_57 :
    (allValidSeqsFrom6 7 (initialPermList 6)).length = 57 := by
  decide

/-- The $57$ enumerated valid non-single-pair flip-vector sequences on $6$ points are distinct. -/
theorem halfTurnSeq_six_nodup :
    (allValidSeqsFrom6 7 (initialPermList 6)).Nodup := by
  decide

private theorem allValidSeqsFrom6_equiv_table2_check :
    (allValidSeqsFrom6 7 (initialPermList 6)).all
      (fun s ↦ table2Seqs.any fun t ↦ (allEquivSeqs 6 s).contains t) = true := by
  decide

private theorem all_valid_of_isValidHalfTurnSeqFrom {n : ℕ} :
    ∀ {perm : List ℕ} {seq : FlipSeq},
      IsValidHalfTurnSeqFrom n perm seq → ∀ v ∈ seq, IsValidFlipVector n v
  | _, [], _, _, hv => absurd hv (List.not_mem_nil)
  | _, _ :: _, ⟨hw, _, _, hrest⟩, v, hv => by
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact hw
    · exact all_valid_of_isValidHalfTurnSeqFrom hrest v hv'

/-- Every valid non-single-pair flip-vector sequence on $6$ points is equivalent under half-turn
rotation and vertical mirroring to one of the five canonical Table 2 representatives
`seq0`, `seq1`, `seq2`, `seq3`, `seq4`. -/
theorem halfTurnSeq_six_equiv_table2 {seq : FlipSeq} (hseq : IsValidHalfTurnSeq 6 seq) :
    ∃ seq₀ ∈ table2Seqs, FlipSeqEquiv 6 seq seq₀ := by
  have hmem := (isValidHalfTurnSeq_six_iff_mem seq).mp hseq
  have hall := List.all_eq_true.mp allValidSeqsFrom6_equiv_table2_check seq hmem
  rcases List.any_eq_true.mp hall with ⟨seq₀, hseq₀, hcont⟩
  exact ⟨seq₀, hseq₀, flipSeqEquiv_of_mem_allEquivSeqs
    (all_valid_of_isValidHalfTurnSeqFrom hseq) (List.contains_iff_mem.mp hcont)⟩

end EnumerationSix

end Papers.arxiv_2610_38864
