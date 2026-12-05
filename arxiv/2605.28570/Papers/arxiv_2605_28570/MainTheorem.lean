module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Jeffrey Shallit, "Ten Squares Force an Overlap",
arXiv:2605.28570v2 (v2), https://arxiv.org/abs/2605.28570.
Original paper copyright (c) 2026 Jeffrey Shallit, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2605_28570.Lemmas

/-!
# Ten Binary Squares Force an Overlap

This module formalizes the main results from Sections 1 and 3 of Jeffrey Shallit,
*Ten Squares Force an Overlap* (`arXiv:2605.28570v2`):

1. **Sharp square-count plus extendability bound**: if `blocks : List (List Bool)` consists of
   binary squares whose concatenation `w = blocks.flatten` is overlap-free, then
   `blocks.length + leftOverlapFreeExt w + rightOverlapFreeExt w ≤ 9`
   (`List.length_add_overlapFreeExt_flatten_le_nine`, `List.length_add_overlapFreeExt_le_nine`).
   The proof proceeds by strong induction on `w.length` via the Restivo–Salemi factorization
   `w = u ++ μ(y) ++ v`: even-length boundaries align interior squares with `μ`-blocks and descend
   to a shorter square concatenation `z`, while length-`1` boundaries force interior squares into
   `List.baseOverlapFreeSquares` and contradict the breadth-first search bound at `8` blocks.
2. **Ten binary squares force an overlap**: every concatenation of `10` or more binary squares
   contains an overlap factor (`List.not_isOverlapFreeWord_flatten_of_ten_le_squares`,
   `List.exists_infix_isWordOverlap_of_ten_le_squares`).
3. **Optimality of the bound `10`**: Shallit's explicit `9`-square binary product
   `(001)^2 (10)^2 (01)^2 (10)^2 (011001)^2 (10)^2 (01)^2 (10)^2 (011)^2`
   (`List.nineBinarySquaresWitness`) is overlap-free, achieves equality `9 + 0 + 0 = 9` in the
   extendability inequality, and establishes `10` as the least natural number `n` for which every
   concatenation of `n` binary squares contains an overlap (`List.isLeast_squares_forcing_overlap`).

## Main declarations

- `List.length_add_overlapFreeExt_flatten_le_nine`, `List.length_add_overlapFreeExt_le_nine`.
- `List.not_isOverlapFreeWord_flatten_of_ten_le_squares`,
  `List.exists_infix_isWordOverlap_of_ten_le_squares`.
- `List.nineBinarySquaresWitness`, `List.nineBinarySquaresWitness_def`,
  `List.length_nineBinarySquaresWitness`, `List.isWordSquare_of_mem_nineBinarySquaresWitness`,
  `List.isOverlapFreeWord_flatten_nineBinarySquaresWitness`,
  `List.leftOverlapFreeExt_flatten_nineBinarySquaresWitness`,
  `List.rightOverlapFreeExt_flatten_nineBinarySquaresWitness`,
  `List.length_add_overlapFreeExt_nineBinarySquaresWitness`,
  `List.exists_nine_squares_isOverlapFreeWord`.
- `List.forall_squares_not_isOverlapFreeWord_iff_ten_le`,
  `List.forall_le_squares_not_isOverlapFreeWord_iff_ten_le`,
  `List.isLeast_squares_forcing_overlap`.

## Source correspondence

Corresponds to `arxiv3.tex` (`arXiv:2605.28570v2`, Sections 1 and 3):
- Theorem 8 (square-count plus extendability bound) — `length_add_overlapFreeExt_flatten_le_nine`,
  `length_add_overlapFreeExt_le_nine`,
  `length_add_overlapFreeExt_nineBinarySquaresWitness`.
- Theorem 1 (threshold 10 for overlaps and optimality) —
  `not_isOverlapFreeWord_flatten_of_ten_le_squares`,
  `exists_infix_isWordOverlap_of_ten_le_squares`,
  `nineBinarySquaresWitness`, `isWordSquare_of_mem_nineBinarySquaresWitness`,
  `isOverlapFreeWord_flatten_nineBinarySquaresWitness`,
  `leftOverlapFreeExt_flatten_nineBinarySquaresWitness`,
  `rightOverlapFreeExt_flatten_nineBinarySquaresWitness`,
  `exists_nine_squares_isOverlapFreeWord`,
  `forall_squares_not_isOverlapFreeWord_iff_ten_le`,
  `forall_le_squares_not_isOverlapFreeWord_iff_ten_le`,
  `isLeast_squares_forcing_overlap`.
-/

@[expose] public section

namespace Papers.arxiv_2605_28570

open List

local notation "μ_TM" => TauCeti.thueMorseMorphism.expandWord

/-! ### Private helpers on Thue–Morse slices and square concatenations -/

section PrivateHelpers

private lemma wordBlock_thueMorseMorphism (b : Bool) :
    TauCeti.thueMorseMorphism.wordBlock b = [b, !b] := by
  rw [TauCeti.UniformMorphism.wordBlock_def]
  have hfr : finRange 2 = [0, 1] := rfl
  rw [hfr, map_cons, map_cons, map_nil,
    TauCeti.thueMorseMorphism_block_zero, TauCeti.thueMorseMorphism_block_one]

private lemma expandWord_thueMorse_cons (b : Bool) (x : List Bool) :
    μ_TM (b :: x) = b :: (!b) :: μ_TM x := by
  rw [TauCeti.UniformMorphism.expandWord_cons, wordBlock_thueMorseMorphism]; rfl

private lemma expandWord_thueMorse_singleton (b : Bool) : μ_TM [b] = [b, !b] := by
  rw [expandWord_thueMorse_cons, TauCeti.UniformMorphism.expandWord_nil]

private lemma expandWord_thueMorse_take (y : List Bool) (k : ℕ) :
    (μ_TM y).take (2 * k) = μ_TM (y.take k) := by
  induction y generalizing k with
  | nil => simp
  | cons b y ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [expandWord_thueMorse_cons, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
        take_succ_cons, take_succ_cons, take_succ_cons, expandWord_thueMorse_cons, ih k]

private lemma expandWord_thueMorse_drop (y : List Bool) (k : ℕ) :
    (μ_TM y).drop (2 * k) = μ_TM (y.drop k) := by
  induction y generalizing k with
  | nil => simp
  | cons b y ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [expandWord_thueMorse_cons, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
        drop_succ_cons, drop_succ_cons, drop_succ_cons, ih k]

private lemma slice_eq_of_append_eq {α : Type*} {u M v A s B : List α}
    (h : u ++ M ++ v = A ++ s ++ B) (hu : u.length ≤ A.length) (hv : v.length ≤ B.length) :
    s = (M.drop (A.length - u.length)).take s.length := by
  have hlen := congrArg length h
  simp only [length_append] at hlen
  have hAS : A.length + s.length ≤ (u ++ M).length := by rw [length_append]; omega
  have ht := congrArg (take (A.length + s.length)) h
  rw [take_append_of_le_length hAS, ← length_append (as := A) (bs := s), take_left] at ht
  have hd := congrArg (drop A.length) ht
  rw [drop_left, drop_take, length_append, Nat.add_sub_cancel_left] at hd
  rw [show A.length = u.length + (A.length - u.length) by omega, ← drop_drop, drop_left] at hd
  exact hd.symm

private lemma slice_expandWord_thueMorse {u y v A s B : List Bool} {r m : ℕ}
    (h : u ++ μ_TM y ++ v = A ++ s ++ B)
    (hu : u.length ≤ A.length) (hv : v.length ≤ B.length)
    (hr : A.length - u.length = 2 * r) (hm : s.length = 2 * m) :
    s = μ_TM ((y.drop r).take m) := by
  rw [slice_eq_of_append_eq h hu hv, hr, hm, expandWord_thueMorse_drop, expandWord_thueMorse_take]

private lemma pair_slice_expandWord_thueMorse {u y v A B : List Bool} {p q : Bool} {r : ℕ}
    (h : u ++ μ_TM y ++ v = A ++ [p, q] ++ B)
    (hu : u.length ≤ A.length) (hv : v.length ≤ B.length)
    (hr : A.length - u.length = 2 * r) :
    q = !p := by
  have hs := slice_expandWord_thueMorse h hu hv hr (m := 1) rfl
  have hlen_le : ((y.drop r).take 1).length ≤ 1 := length_take_le 1 (y.drop r)
  rcases htake : (y.drop r).take 1 with _ | ⟨c, _ | _⟩
  · rw [htake, TauCeti.UniformMorphism.expandWord_nil] at hs; cases hs
  · rw [htake, expandWord_thueMorse_singleton] at hs
    injection hs with hp hq
    injection hq with hq'
    subst hp
    exact hq'
  · rw [htake] at hlen_le; simp at hlen_le

private lemma two_le_length_of_isWordSquare {s : List Bool} (hs : IsWordSquare s) :
    2 ≤ s.length := by
  rcases isWordSquare_iff.mp hs with ⟨x, hx, rfl⟩
  have hpos := length_pos_of_ne_nil hx
  rw [length_append]; omega

private lemma even_flatten_of_squares {bs : List (List Bool)}
    (hsq : ∀ s ∈ bs, IsWordSquare s) : bs.flatten.length % 2 = 0 := by
  induction bs with
  | nil => simp
  | cons s bs ih =>
    rcases (hsq s mem_cons_self).even_length with ⟨k, hk⟩
    have ih' := ih fun t ht ↦ hsq t (mem_cons_of_mem s ht)
    rw [flatten_cons, length_append, hk]; omega

private lemma two_mul_le_length_flatten_of_squares {bs : List (List Bool)}
    (hsq : ∀ s ∈ bs, IsWordSquare s) : 2 * bs.length ≤ bs.flatten.length := by
  induction bs with
  | nil => simp
  | cons s bs ih =>
    have hs2 := two_le_length_of_isWordSquare (hsq s mem_cons_self)
    have ih' := ih fun t ht ↦ hsq t (mem_cons_of_mem s ht)
    rw [flatten_cons, length_append, length_cons]; omega

private lemma three_way_split {α : Type*} (l : List α) {c d : ℕ} (hcd : c + d ≤ l.length) :
    l = l.take c ++ (l.drop c).take (l.length - c - d) ++ l.drop (l.length - d) := by
  conv_lhs => rw [← take_append_drop c l]
  conv_lhs => rw [← take_append_drop (l.length - c - d) (l.drop c)]
  rw [drop_drop, show c + (l.length - c - d) = l.length - d by omega, append_assoc]

private lemma exists_append_singleton {α : Type*} {x : List α} (hx : x ≠ []) :
    ∃ (init : List α) (last : α), x = init ++ [last] := by
  induction x using List.reverseRecOn with
  | nil => exact False.elim (hx rfl)
  | append_singleton init last _ => exact ⟨init, last, rfl⟩

private lemma exists_cons_append_singleton_of_two_le_length {α : Type*} {x : List α}
    (hx : 2 ≤ x.length) : ∃ (c₀ c₁ : α) (mid : List α), x = [c₀] ++ mid ++ [c₁] := by
  rcases x with _ | ⟨c₀, x'⟩
  · simp at hx
  · have hx' : x' ≠ [] := ne_nil_of_length_pos (by simp at hx; omega)
    obtain ⟨mid, c₁, rfl⟩ := exists_append_singleton hx'
    exact ⟨c₀, c₁, mid, rfl⟩

/-! ### Case 1 helpers: even Restivo–Salemi boundaries -/

private lemma even_boundary_cases {u : List Bool} (hu : u ∈ restivoSalemiBoundary)
    (hev : u.length % 2 = 0) :
    u.length / 2 ≤ 1 ∧ u.length = 2 * (u.length / 2) ∧
      (u.length / 2 = 0 → u = []) ∧ (u.length / 2 = 1 → ∃ a : Bool, u = [a, a]) := by
  rcases mem_restivoSalemiBoundary.mp hu with rfl | rfl | rfl | rfl | rfl <;>
    simp at hev ⊢

private lemma exists_squares_flatten_expandWord :
    ∀ (ms : List (List Bool)) (y' : List Bool),
      (∀ s ∈ ms, IsWordSquare s) → ms.flatten = μ_TM y' →
      ∃ zs : List (List Bool),
        zs.length = ms.length ∧ (∀ t ∈ zs, IsWordSquare t) ∧ y' = zs.flatten
  | [], y', _, hflat => by
    have hlen := congrArg length hflat
    simp only [flatten_nil, length_nil, TauCeti.UniformMorphism.length_expandWord] at hlen
    exact ⟨[], rfl, fun _ h ↦ False.elim (not_mem_nil h), eq_nil_of_length_eq_zero (by omega)⟩
  | s :: ms, y', hsq, hflat => by
    rcases isWordSquare_iff.mp (hsq s mem_cons_self) with ⟨x, hx, rfl⟩
    let k := x.length
    have hy'_ge : k ≤ y'.length := by
      have hlen := congrArg length hflat
      simp only [flatten_cons, length_append, TauCeti.UniformMorphism.length_expandWord] at hlen
      omega
    have hsplit : (x ++ x) ++ ms.flatten = μ_TM (y'.take k) ++ μ_TM (y'.drop k) := by
      rw [← flatten_cons, hflat, ← TauCeti.UniformMorphism.expandWord_append, take_append_drop]
    have hlen_eq : (x ++ x).length = (μ_TM (y'.take k)).length := by
      rw [length_append, TauCeti.UniformMorphism.length_expandWord, length_take_of_le hy'_ge]
      omega
    obtain ⟨hs_eq, hms_eq⟩ := append_inj hsplit hlen_eq
    obtain ⟨t₀, rfl, ht₀_sq⟩ := exists_eq_expandWord_thueMorseMorphism_of_append_self hs_eq
    have ht₀_ne : t₀ ≠ [] := fun hnil ↦ hx (by rw [hnil, TauCeti.UniformMorphism.expandWord_nil])
    obtain ⟨zs', hzs'_len, hzs'_sq, hy'_drop⟩ :=
      exists_squares_flatten_expandWord ms (y'.drop k)
        (fun t ht ↦ hsq t (mem_cons_of_mem _ ht)) hms_eq
    refine ⟨(y'.take k) :: zs', by simp [hzs'_len], ?_, ?_⟩
    · intro t ht
      rcases mem_cons.mp ht with rfl | ht'
      · exact isWordSquare_iff.mpr ⟨t₀, ht₀_ne, ht₀_sq⟩
      · exact hzs'_sq t ht'
    · rw [flatten_cons, ← hy'_drop, take_append_drop]

private lemma leftOverlapFreeExt_descent_even {w y v z : List Bool}
    {leftBlocks : List (List Bool)} {rightFlat : List Bool} {c : ℕ}
    (hw : IsOverlapFreeWord w) (hw16 : 16 ≤ w.length)
    (hy : IsOverlapFreeWord y) (hv : v ∈ restivoSalemiBoundary)
    (hc_le : c ≤ 1) (hleft_len : leftBlocks.length = c)
    (hleft_sq : ∀ s ∈ leftBlocks, IsWordSquare s)
    (hc1_double : c = 1 → ∃ a : Bool, w = [a, a] ++ μ_TM y ++ v)
    (hw_split : w = leftBlocks.flatten ++ μ_TM z ++ rightFlat) :
    leftOverlapFreeExt w + c ≤ leftOverlapFreeExt z := by
  have hc_cases : c = 0 ∨ c = 1 := by omega
  rcases hc_cases with rfl | rfl
  · have hleft_nil : leftBlocks = [] := eq_nil_of_length_eq_zero hleft_len
    rcases leftOverlapFreeExt_eq_zero_or_one w with hL0 | hL1
    · omega
    · obtain ⟨b₀, hb₀⟩ := leftOverlapFreeExt_eq_one_iff.mp hL1
      have hpref : b₀ :: μ_TM z <+: b₀ :: w := by
        rw [hw_split, hleft_nil, flatten_nil, nil_append]
        exact cons_prefix_cons.mpr ⟨rfl, prefix_append _ _⟩
      have hb₀_z : IsOverlapFreeWord ((!b₀) :: z) :=
        isOverlapFreeWord_cons_of_cons_not_expandWord_thueMorseMorphism
          (by simpa only [Bool.not_not] using hb₀.of_prefix hpref)
      have hLz : leftOverlapFreeExt z = 1 := leftOverlapFreeExt_eq_one_iff.mpr ⟨!b₀, hb₀_z⟩
      omega
  · obtain ⟨a, hfac_aa⟩ := hc1_double rfl
    have hLw : leftOverlapFreeExt w = 0 :=
      leftOverlapFreeExt_eq_zero_of_restivoSalemi_double hw hw16 hy hv hfac_aa
    have hleft_pos : 2 ≤ leftBlocks.flatten.length := by
      have hge := two_mul_le_length_flatten_of_squares hleft_sq
      omega
    have hleft_ne : leftBlocks.flatten ≠ [] := ne_nil_of_length_pos (by omega)
    obtain ⟨pref, b₀, hflat_eq⟩ := exists_append_singleton hleft_ne
    have hinf : b₀ :: μ_TM z <:+: w := by
      refine ⟨pref, rightFlat, ?_⟩
      rw [hw_split, hflat_eq]
      simp only [append_assoc, singleton_append]
    have hb₀_z : IsOverlapFreeWord ((!b₀) :: z) :=
      isOverlapFreeWord_cons_of_cons_not_expandWord_thueMorseMorphism
        (by simpa only [Bool.not_not] using hw.of_infix hinf)
    have hLz : leftOverlapFreeExt z = 1 := leftOverlapFreeExt_eq_one_iff.mpr ⟨!b₀, hb₀_z⟩
    omega

private lemma rightOverlapFreeExt_descent_even {w u y z : List Bool}
    {leftFlat : List Bool} {rightBlocks : List (List Bool)} {d : ℕ}
    (hw : IsOverlapFreeWord w) (hw16 : 16 ≤ w.length)
    (hy : IsOverlapFreeWord y) (hu : u ∈ restivoSalemiBoundary)
    (hd_le : d ≤ 1) (hright_len : rightBlocks.length = d)
    (hright_sq : ∀ s ∈ rightBlocks, IsWordSquare s)
    (hd1_double : d = 1 → ∃ b : Bool, w = u ++ μ_TM y ++ [b, b])
    (hw_split : w = leftFlat ++ μ_TM z ++ rightBlocks.flatten) :
    rightOverlapFreeExt w + d ≤ rightOverlapFreeExt z := by
  have hd_cases : d = 0 ∨ d = 1 := by omega
  rcases hd_cases with rfl | rfl
  · have hright_nil : rightBlocks = [] := eq_nil_of_length_eq_zero hright_len
    rcases rightOverlapFreeExt_eq_zero_or_one w with hR0 | hR1
    · omega
    · obtain ⟨b₁, hb₁⟩ := rightOverlapFreeExt_eq_one_iff.mp hR1
      have hsuf : μ_TM z ++ [b₁] <:+ w ++ [b₁] := by
        rw [hw_split, hright_nil, flatten_nil, append_nil]
        exact ⟨leftFlat, by rw [append_assoc]⟩
      have hb₁_z : IsOverlapFreeWord (z ++ [b₁]) :=
        isOverlapFreeWord_append_of_expandWord_thueMorseMorphism_append (hb₁.of_suffix hsuf)
      have hRz : rightOverlapFreeExt z = 1 := rightOverlapFreeExt_eq_one_iff.mpr ⟨b₁, hb₁_z⟩
      omega
  · obtain ⟨b, hfac_bb⟩ := hd1_double rfl
    have hRw : rightOverlapFreeExt w = 0 :=
      rightOverlapFreeExt_eq_zero_of_restivoSalemi_double hw hw16 hy hu hfac_bb
    have hright_pos : 2 ≤ rightBlocks.flatten.length := by
      have hge := two_mul_le_length_flatten_of_squares hright_sq
      omega
    have hright_ne : rightBlocks.flatten ≠ [] := ne_nil_of_length_pos (by omega)
    obtain ⟨b₁, suff, hflat_eq⟩ := exists_cons_of_ne_nil hright_ne
    have hinf : μ_TM z ++ [b₁] <:+: w := by
      refine ⟨leftFlat, suff, ?_⟩
      rw [hw_split, hflat_eq]
      simp only [append_assoc, cons_append, nil_append]
    have hb₁_z : IsOverlapFreeWord (z ++ [b₁]) :=
      isOverlapFreeWord_append_of_expandWord_thueMorseMorphism_append (hw.of_infix hinf)
    have hRz : rightOverlapFreeExt z = 1 := rightOverlapFreeExt_eq_one_iff.mpr ⟨b₁, hb₁_z⟩
    omega

private lemma exists_shorter_counterexample_of_even_boundary {blocks : List (List Bool)}
    {u v y : List Bool}
    (hovf : IsOverlapFreeWord blocks.flatten) (hsq : ∀ s ∈ blocks, IsWordSquare s)
    (h10 : 10 ≤ blocks.length + leftOverlapFreeExt blocks.flatten +
      rightOverlapFreeExt blocks.flatten)
    (hu : u ∈ restivoSalemiBoundary) (hv : v ∈ restivoSalemiBoundary)
    (hy : IsOverlapFreeWord y)
    (hfac : blocks.flatten = u ++ μ_TM y ++ v)
    (hu_even : u.length % 2 = 0) (hv_even : v.length % 2 = 0) :
    ∃ zBlocks : List (List Bool),
      zBlocks.flatten.length < blocks.flatten.length ∧
        IsOverlapFreeWord zBlocks.flatten ∧
        (∀ t ∈ zBlocks, IsWordSquare t) ∧
        10 ≤ zBlocks.length + leftOverlapFreeExt zBlocks.flatten +
          rightOverlapFreeExt zBlocks.flatten := by
  have hLw_le := leftOverlapFreeExt_le_one blocks.flatten
  have hRw_le := rightOverlapFreeExt_le_one blocks.flatten
  have hk8 : 8 ≤ blocks.length := by omega
  have hw16 : 16 ≤ blocks.flatten.length := by
    have hge := two_mul_le_length_flatten_of_squares hsq; omega
  obtain ⟨hc_le, hu_len, _, hc1⟩ := even_boundary_cases hu hu_even
  obtain ⟨hd_le, hv_len, _, hd1⟩ := even_boundary_cases hv hv_even
  set c := u.length / 2
  set d := v.length / 2
  let leftBlocks := blocks.take c
  let midBlocks := (blocks.drop c).take (blocks.length - c - d)
  let rightBlocks := blocks.drop (blocks.length - d)
  have hblk_split : blocks = leftBlocks ++ midBlocks ++ rightBlocks :=
    three_way_split blocks (by omega)
  have hleft_sq : ∀ s ∈ leftBlocks, IsWordSquare s :=
    fun s hs ↦ hsq s (mem_of_mem_take hs)
  have hmid_sq : ∀ s ∈ midBlocks, IsWordSquare s :=
    fun s hs ↦ hsq s (mem_of_mem_drop (mem_of_mem_take hs))
  have hright_sq : ∀ s ∈ rightBlocks, IsWordSquare s :=
    fun s hs ↦ hsq s (mem_of_mem_drop hs)
  have hleft_len : leftBlocks.length = c := length_take_of_le (by omega)
  have hmid_len : midBlocks.length = blocks.length - c - d := by
    simp only [midBlocks, length_take, length_drop]; omega
  have hright_len : rightBlocks.length = d := by simp only [rightBlocks, length_drop]; omega
  have hw_split : blocks.flatten =
      leftBlocks.flatten ++ midBlocks.flatten ++ rightBlocks.flatten := by
    conv_lhs => rw [hblk_split]
    simp only [flatten_append]
  have hu_le_left : u.length ≤ leftBlocks.flatten.length := by
    have hge := two_mul_le_length_flatten_of_squares hleft_sq; omega
  have hv_le_right : v.length ≤ rightBlocks.flatten.length := by
    have hge := two_mul_le_length_flatten_of_squares hright_sq; omega
  have hleft_even := even_flatten_of_squares hleft_sq
  have hmid_even := even_flatten_of_squares hmid_sq
  have hmid_slice : midBlocks.flatten =
      μ_TM ((y.drop ((leftBlocks.flatten.length - u.length) / 2)).take
        (midBlocks.flatten.length / 2)) :=
    slice_expandWord_thueMorse (hfac.symm.trans hw_split) hu_le_left hv_le_right
      (by omega) (by omega)
  obtain ⟨zBlocks, hz_len, hz_sq, hy'_eq⟩ :=
    exists_squares_flatten_expandWord midBlocks _ hmid_sq hmid_slice
  have hmid_eq_μz : midBlocks.flatten = μ_TM zBlocks.flatten := hmid_slice.trans (by rw [hy'_eq])
  have hw_split_z : blocks.flatten =
      leftBlocks.flatten ++ μ_TM zBlocks.flatten ++ rightBlocks.flatten := by
    rwa [← hmid_eq_μz]
  have hz_ovf : IsOverlapFreeWord zBlocks.flatten := by
    refine isOverlapFreeWord_expandWord_thueMorseMorphism_iff.mp ?_
    exact hovf.of_infix ⟨leftBlocks.flatten, rightBlocks.flatten, by
      simpa only [append_assoc] using hw_split_z.symm⟩
  have hz_pos : 2 * zBlocks.length ≤ zBlocks.flatten.length :=
    two_mul_le_length_flatten_of_squares hz_sq
  have hz_lt : zBlocks.flatten.length < blocks.flatten.length := by
    have hmid_le : (μ_TM zBlocks.flatten).length ≤ blocks.flatten.length := by
      have hl := congrArg length hw_split_z
      simp only [length_append] at hl; omega
    rw [TauCeti.UniformMorphism.length_expandWord] at hmid_le
    omega
  have hL_ineq : leftOverlapFreeExt blocks.flatten + c ≤ leftOverlapFreeExt zBlocks.flatten :=
    leftOverlapFreeExt_descent_even hovf hw16 hy hv hc_le hleft_len hleft_sq
      (fun hc_eq ↦ by obtain ⟨a, ha⟩ := hc1 hc_eq; exact ⟨a, by rwa [← ha]⟩) hw_split_z
  have hR_ineq : rightOverlapFreeExt blocks.flatten + d ≤ rightOverlapFreeExt zBlocks.flatten :=
    rightOverlapFreeExt_descent_even hovf hw16 hy hu hd_le hright_len hright_sq
      (fun hd_eq ↦ by obtain ⟨b, hb⟩ := hd1 hd_eq; exact ⟨b, by rwa [← hb]⟩) hw_split_z
  exact ⟨zBlocks, hz_lt, hz_ovf, hz_sq, by omega⟩

/-! ### Case 2 helpers: odd Restivo–Salemi boundaries -/

private lemma odd_boundary_singleton {u : List Bool} (hu : u ∈ restivoSalemiBoundary)
    (hod : u.length % 2 = 1) : ∃ a : Bool, u = [a] := by
  rcases mem_restivoSalemiBoundary.mp hu with rfl | rfl | rfl | rfl | rfl <;>
    simp at hod ⊢

private lemma border_compl_of_cons_sq_overlapFree {a c₀ c₁ : Bool} {mid : List Bool}
    (hovf : IsOverlapFreeWord (a :: (([c₀] ++ mid ++ [c₁]) ++ ([c₀] ++ mid ++ [c₁])))) :
    c₁ = !a := by
  by_cases hca : c₁ = a
  · subst hca
    exfalso
    refine hovf _ (infix_refl _) (isWordOverlap_iff.mpr ⟨c₁, [c₀] ++ mid, ?_⟩)
    simp only [cons_append, nil_append, append_assoc]
  · cases a <;> cases c₁ <;> simp_all

private lemma border_compl_of_snoc_sq_overlapFree {b c₀ c₁ : Bool} {mid : List Bool}
    (hovf : IsOverlapFreeWord ((([c₀] ++ mid ++ [c₁]) ++ ([c₀] ++ mid ++ [c₁])) ++ [b])) :
    c₀ = !b := by
  by_cases hcb : c₀ = b
  · subst hcb
    exfalso
    refine hovf _ (infix_refl _) (isWordOverlap_iff.mpr ⟨c₀, mid ++ [c₁], ?_⟩)
    simp only [cons_append, nil_append, append_assoc]
  · cases b <;> cases c₀ <;> simp_all

private lemma left_ext_of_shifted_factor {w y pref s suff : List Bool} {u₀ v₀ c₀ c₁ : Bool}
    {s_mid : List Bool}
    (hw : IsOverlapFreeWord w) (hfac : w = [u₀] ++ μ_TM y ++ [v₀])
    (hsplit : w = pref ++ s ++ suff) (hs_eq : s = [c₀] ++ s_mid ++ [c₁])
    (hpref_even : pref.length % 2 = 0)
    (hpref_ext : pref = [] → ∃ a : Bool, IsOverlapFreeWord (a :: w)) :
    ∃ a : Bool, IsOverlapFreeWord (a :: s) ∧
      (pref = [] → IsOverlapFreeWord (a :: w)) ∧
      (pref ≠ [] → c₀ = !a ∧ ∃ pref' : List Bool, pref = pref' ++ [a]) := by
  by_cases hp : pref = []
  · obtain ⟨a, ha_w⟩ := hpref_ext hp
    have hpref_as : a :: s <+: a :: w := by
      rw [hsplit, hp, nil_append]
      exact cons_prefix_cons.mpr ⟨rfl, prefix_append _ _⟩
    exact ⟨a, ha_w.of_prefix hpref_as, fun _ ↦ ha_w, fun hne ↦ False.elim (hne hp)⟩
  · obtain ⟨pref', a, hp_eq⟩ := exists_append_singleton hp
    have hinf_as : a :: s <:+: w := ⟨pref', suff, by
      rw [hsplit, hp_eq]; simp only [append_assoc, singleton_append]⟩
    have hp'_len : 1 ≤ pref'.length ∧ (pref'.length - 1) % 2 = 0 := by
      have hl := congrArg length hp_eq
      simp only [length_append, length_singleton] at hl; omega
    have hpair_eq : [u₀] ++ μ_TM y ++ [v₀] = pref' ++ [a, c₀] ++ (s_mid ++ [c₁] ++ suff) := by
      rw [← hfac, hsplit, hp_eq, hs_eq]
      simp only [append_assoc, cons_append, nil_append]
    have hc₀ : c₀ = !a := pair_slice_expandWord_thueMorse hpair_eq
      (by simp only [length_singleton]; exact hp'_len.1)
      (by simp only [length_append, length_singleton]; omega)
      (r := (pref'.length - 1) / 2) (by simp only [length_singleton]; omega)
    exact ⟨a, hw.of_infix hinf_as, fun hp0 ↦ False.elim (hp hp0), fun _ ↦ ⟨hc₀, pref', hp_eq⟩⟩

private lemma right_ext_of_shifted_factor {w y pref s suff : List Bool} {u₀ v₀ c₀ c₁ : Bool}
    {s_mid : List Bool}
    (hw : IsOverlapFreeWord w) (hfac : w = [u₀] ++ μ_TM y ++ [v₀])
    (hsplit : w = pref ++ s ++ suff) (hs_eq : s = [c₀] ++ s_mid ++ [c₁])
    (hpref_even : pref.length % 2 = 0) (hs_mid_even : s_mid.length % 2 = 0)
    (hsuff_even : suff.length % 2 = 0)
    (hsuff_ext : suff = [] → ∃ b : Bool, IsOverlapFreeWord (w ++ [b])) :
    ∃ b : Bool, IsOverlapFreeWord (s ++ [b]) ∧
      (suff = [] → IsOverlapFreeWord (w ++ [b])) ∧
      (suff ≠ [] → b = !c₁ ∧ ∃ suff' : List Bool, suff = b :: suff') := by
  by_cases hsuf : suff = []
  · obtain ⟨b, hb_w⟩ := hsuff_ext hsuf
    have hsuf_sb : s ++ [b] <:+ w ++ [b] := ⟨pref, by rw [hsplit, hsuf, append_nil, append_assoc]⟩
    exact ⟨b, hb_w.of_suffix hsuf_sb, fun _ ↦ hb_w, fun hne ↦ False.elim (hne hsuf)⟩
  · obtain ⟨b, suff', hsuf_eq⟩ := exists_cons_of_ne_nil hsuf
    have hinf_sb : s ++ [b] <:+: w := ⟨pref, suff', by
      rw [hsplit, hsuf_eq]; simp only [append_assoc, cons_append, nil_append]⟩
    have hsuf'_len : 1 ≤ suff'.length := by
      have hl := congrArg length hsuf_eq
      simp only [length_cons] at hl; omega
    have hpair_eq : [u₀] ++ μ_TM y ++ [v₀] = (pref ++ [c₀] ++ s_mid) ++ [c₁, b] ++ suff' := by
      rw [← hfac, hsplit, hsuf_eq, hs_eq]
      simp only [append_assoc, cons_append, nil_append]
    have hA_len : ((pref ++ [c₀] ++ s_mid).length - 1) % 2 = 0 := by
      simp only [length_append, length_singleton]; omega
    have hb : b = !c₁ := pair_slice_expandWord_thueMorse hpair_eq
      (by simp only [length_append, length_singleton]; omega)
      (by simp only [length_singleton]; exact hsuf'_len)
      (r := ((pref ++ [c₀] ++ s_mid).length - 1) / 2)
      (by simp only [length_singleton]; omega)
    exact ⟨b, hw.of_infix hinf_sb, fun hs0 ↦ False.elim (hsuf hs0), fun _ ↦ ⟨hb, suff', hsuf_eq⟩⟩

private lemma mem_baseOverlapFreeSquares_of_shifted_factor
    {w y pref s suff : List Bool} {u₀ v₀ : Bool}
    (hw : IsOverlapFreeWord w)
    (hfac : w = [u₀] ++ μ_TM y ++ [v₀])
    (hsplit : w = pref ++ s ++ suff)
    (hsq : IsWordSquare s)
    (hpref_even : pref.length % 2 = 0) (hsuff_even : suff.length % 2 = 0)
    (hne : pref ≠ [] ∨ suff ≠ [])
    (hpref_ext : pref = [] → ∃ a : Bool, IsOverlapFreeWord (a :: w))
    (hsuff_ext : suff = [] → ∃ b : Bool, IsOverlapFreeWord (w ++ [b])) :
    s ∈ baseOverlapFreeSquares := by
  rcases isWordSquare_iff.mp hsq with ⟨x, hx, rfl⟩
  by_cases hx1 : x.length ≤ 1
  · rcases x with _ | ⟨c, _ | _⟩
    · exact False.elim (hx rfl)
    · cases c <;> simp
    · simp at hx1
  · have hx2 : 2 ≤ x.length := by omega
    obtain ⟨c₀, c₁, mid, hx_eq⟩ := exists_cons_append_singleton_of_two_le_length hx2
    let s_mid := mid ++ [c₁, c₀] ++ mid
    have hs_eq : x ++ x = [c₀] ++ s_mid ++ [c₁] := by
      rw [hx_eq]; simp only [s_mid, cons_append, nil_append, append_assoc]
    have hs_mid_len : s_mid.length = 2 * (mid.length + 1) := by
      simp only [s_mid, length_append, length_cons, length_nil]; omega
    obtain ⟨a, ha_s, ha_w0, ha_ne⟩ :=
      left_ext_of_shifted_factor hw hfac hsplit hs_eq hpref_even hpref_ext
    obtain ⟨b, hb_s, hb_w0, hb_ne⟩ :=
      right_ext_of_shifted_factor hw hfac hsplit hs_eq hpref_even (by omega) hsuff_even hsuff_ext
    have hc₁ : c₁ = !a := border_compl_of_cons_sq_overlapFree (by rwa [← hx_eq])
    have hc₀_b : c₀ = !b := border_compl_of_snoc_sq_overlapFree (by rwa [← hx_eq])
    have hba : b = a := by
      rcases hne with hp_ne | hs_ne
      · have hc₀_a := (ha_ne hp_ne).1
        exact Bool.not_inj (hc₀_b.symm.trans hc₀_a)
      · rw [(hb_ne hs_ne).1, hc₁, Bool.not_not]
    have hc₀ : c₀ = !a := by rwa [hba] at hc₀_b
    have hovf_asa : IsOverlapFreeWord ([a] ++ (x ++ x) ++ [a]) := by
      by_cases hp : pref = []
      · have hs_ne : suff ≠ [] := hne.resolve_left (not_not.mpr hp)
        obtain ⟨suff', hsuf_eq⟩ := (hb_ne hs_ne).2
        have hpref_asa : [a] ++ (x ++ x) ++ [a] <+: a :: w := ⟨suff', by
          rw [hsplit, hp, hsuf_eq, hba]; simp only [cons_append, nil_append, append_assoc]⟩
        exact (ha_w0 hp).of_prefix hpref_asa
      · obtain ⟨pref', hp_eq⟩ := (ha_ne hp).2
        by_cases hsuf : suff = []
        · have hsuf_asa : [a] ++ (x ++ x) ++ [a] <:+ w ++ [b] := ⟨pref', by
            rw [hsplit, hp_eq, hsuf, hba]; simp only [append_nil, append_assoc, singleton_append]⟩
          exact (hb_w0 hsuf).of_suffix hsuf_asa
        · obtain ⟨suff', hsuf_eq⟩ := (hb_ne hsuf).2
          have hinf_asa : [a] ++ (x ++ x) ++ [a] <:+: w := ⟨pref', suff', by
            rw [hsplit, hp_eq, hsuf_eq, hba]; simp only [cons_append, nil_append, append_assoc]⟩
          exact hw.of_infix hinf_asa
    have hmid_eq : [u₀] ++ μ_TM y ++ [v₀] =
        (pref ++ [c₀]) ++ s_mid ++ ([c₁] ++ suff) := by
      rw [← hfac, hsplit, hs_eq]
      simp only [append_assoc, cons_append, nil_append]
    have hs_mid_μ : s_mid = μ_TM ((y.drop (pref.length / 2)).take (mid.length + 1)) :=
      slice_expandWord_thueMorse hmid_eq
        (by simp only [length_append, length_cons, length_nil]; omega)
        (by simp only [length_append, length_cons, length_nil]; omega)
        (by simp only [length_append, length_cons, length_nil]; omega) hs_mid_len
    let y_mid := (y.drop (pref.length / 2)).take (mid.length + 1)
    let t := [a] ++ y_mid ++ [!a]
    have hμt : [a] ++ (x ++ x) ++ [a] = μ_TM t := by
      rw [hs_eq, hc₀, hc₁, hs_mid_μ]
      simp only [t, y_mid, expandWord_thueMorse_cons, TauCeti.UniformMorphism.expandWord_append,
        TauCeti.UniformMorphism.expandWord_nil, Bool.not_not, cons_append, nil_append,
        append_assoc]
    have ht_ovf : IsOverlapFreeWord t :=
      isOverlapFreeWord_expandWord_thueMorseMorphism_iff.mp (hμt ▸ hovf_asa)
    have hx_short : x ∈ shortOddSquareRoots :=
      mem_shortOddSquareRoots_of_cons_sq_snoc_eq_expandWord hx (by simp [t]) ht_ovf hμt
    rcases mem_shortOddSquareRoots.mp hx_short with rfl | rfl | rfl | rfl <;> simp

private lemma false_of_odd_boundary {blocks : List (List Bool)} {u v y : List Bool}
    (hovf : IsOverlapFreeWord blocks.flatten) (hsq : ∀ s ∈ blocks, IsWordSquare s)
    (h10 : 10 ≤ blocks.length + leftOverlapFreeExt blocks.flatten +
      rightOverlapFreeExt blocks.flatten)
    (hu : u ∈ restivoSalemiBoundary) (hv : v ∈ restivoSalemiBoundary)
    (hfac : blocks.flatten = u ++ μ_TM y ++ v)
    (hu_odd : u.length % 2 = 1) (hv_odd : v.length % 2 = 1) : False := by
  obtain ⟨u₀, rfl⟩ := odd_boundary_singleton hu hu_odd
  obtain ⟨v₀, rfl⟩ := odd_boundary_singleton hv hv_odd
  have hLw_le := leftOverlapFreeExt_le_one blocks.flatten
  have hRw_le := rightOverlapFreeExt_le_one blocks.flatten
  set c' := 1 - leftOverlapFreeExt blocks.flatten
  set d' := 1 - rightOverlapFreeExt blocks.flatten
  let leftBlocks := blocks.take c'
  let midBlocks := (blocks.drop c').take (blocks.length - c' - d')
  let rightBlocks := blocks.drop (blocks.length - d')
  have hblk_split : blocks = leftBlocks ++ midBlocks ++ rightBlocks :=
    three_way_split blocks (by omega)
  have hleft_sq : ∀ s ∈ leftBlocks, IsWordSquare s :=
    fun s hs ↦ hsq s (mem_of_mem_take hs)
  have hmid_sq : ∀ s ∈ midBlocks, IsWordSquare s :=
    fun s hs ↦ hsq s (mem_of_mem_drop (mem_of_mem_take hs))
  have hright_sq : ∀ s ∈ rightBlocks, IsWordSquare s :=
    fun s hs ↦ hsq s (mem_of_mem_drop hs)
  have hleft_len : leftBlocks.length = c' := length_take_of_le (by omega)
  have hmid_len : midBlocks.length = blocks.length - c' - d' := by
    simp only [midBlocks, length_take, length_drop]; omega
  have hright_len : rightBlocks.length = d' := by simp only [rightBlocks, length_drop]; omega
  have hm8 : 8 ≤ midBlocks.length := by omega
  have hw_split : blocks.flatten =
      leftBlocks.flatten ++ midBlocks.flatten ++ rightBlocks.flatten := by
    conv_lhs => rw [hblk_split]
    simp only [flatten_append]
  have hP₀_ext : leftBlocks.flatten = [] →
      ∃ a : Bool, IsOverlapFreeWord (a :: blocks.flatten) := fun hnil ↦ by
    have hc0 : c' = 0 := by
      have hge := two_mul_le_length_flatten_of_squares hleft_sq
      rw [hnil, length_nil] at hge; omega
    exact leftOverlapFreeExt_eq_one_iff.mp (by omega)
  have hQ₀_ext : rightBlocks.flatten = [] →
      ∃ b : Bool, IsOverlapFreeWord (blocks.flatten ++ [b]) := fun hnil ↦ by
    have hd0 : d' = 0 := by
      have hge := two_mul_le_length_flatten_of_squares hright_sq
      rw [hnil, length_nil] at hge; omega
    exact rightOverlapFreeExt_eq_one_iff.mp (by omega)
  have hmid_base : ∀ s ∈ midBlocks, s ∈ baseOverlapFreeSquares := by
    intro s hs
    obtain ⟨M₁, M₂, hM_eq⟩ := mem_iff_append.mp hs
    have hM₁_sq : ∀ t ∈ M₁, IsWordSquare t :=
      fun t ht ↦ hmid_sq t (by rw [hM_eq]; exact mem_append_left _ ht)
    have hM₂_sq : ∀ t ∈ M₂, IsWordSquare t :=
      fun t ht ↦ hmid_sq t (by rw [hM_eq]; exact mem_append_right _ (mem_cons_of_mem s ht))
    let pref := leftBlocks.flatten ++ M₁.flatten
    let suff := M₂.flatten ++ rightBlocks.flatten
    have hsplit_s : blocks.flatten = pref ++ s ++ suff := by
      rw [hw_split, hM_eq]
      simp only [pref, suff, flatten_append, flatten_cons, append_assoc]
    have hpref_even : pref.length % 2 = 0 := by
      have e1 := even_flatten_of_squares hleft_sq
      have e2 := even_flatten_of_squares hM₁_sq
      simp only [pref, length_append]; omega
    have hsuff_even : suff.length % 2 = 0 := by
      have e1 := even_flatten_of_squares hM₂_sq
      have e2 := even_flatten_of_squares hright_sq
      simp only [suff, length_append]; omega
    have hne : pref ≠ [] ∨ suff ≠ [] := by
      have hM_len : M₁.length + 1 + M₂.length = midBlocks.length := by
        rw [hM_eq, length_append, length_cons]; omega
      have hM₁_ge := two_mul_le_length_flatten_of_squares hM₁_sq
      have hM₂_ge := two_mul_le_length_flatten_of_squares hM₂_sq
      by_cases hM₁_pos : 1 ≤ M₁.length
      · left; exact ne_nil_of_length_pos (by simp only [pref, length_append]; omega)
      · right; exact ne_nil_of_length_pos (by simp only [suff, length_append]; omega)
    refine mem_baseOverlapFreeSquares_of_shifted_factor hovf hfac hsplit_s (hmid_sq s hs)
      hpref_even hsuff_even hne (fun hp0 ↦ hP₀_ext ?_) (fun hs0 ↦ hQ₀_ext ?_)
    · exact (append_eq_nil_iff.mp hp0).1
    · exact (append_eq_nil_iff.mp hs0).2
  have hmid_ovf : IsOverlapFreeWord midBlocks.flatten :=
    hovf.of_infix ⟨leftBlocks.flatten, rightBlocks.flatten, by
      simpa only [append_assoc] using hw_split.symm⟩
  have hm_lt9 : midBlocks.length < 9 := by
    by_contra hge9
    exact not_isOverlapFreeWord_flatten_of_nine_le_baseOverlapFreeSquares
      (Nat.le_of_not_lt hge9) hmid_base hmid_ovf
  have hm_eq8 : midBlocks.length = 8 := by omega
  have hno_ext := (not_extendable_flatten_of_eight_baseOverlapFreeSquares hm_eq8 hmid_base).1
  by_cases hP₀ : leftBlocks.flatten = []
  · obtain ⟨a₀, ha₀⟩ := hP₀_ext hP₀
    have hpref_mid : a₀ :: midBlocks.flatten <+: a₀ :: blocks.flatten := by
      rw [hw_split, hP₀, nil_append]
      exact cons_prefix_cons.mpr ⟨rfl, prefix_append _ _⟩
    exact hno_ext a₀ (ha₀.of_prefix hpref_mid)
  · obtain ⟨P₀', a₀, hP₀_eq⟩ := exists_append_singleton hP₀
    have hinf_mid : a₀ :: midBlocks.flatten <:+: blocks.flatten := ⟨P₀', rightBlocks.flatten, by
      rw [hw_split, hP₀_eq]; simp only [append_assoc, singleton_append]⟩
    exact hno_ext a₀ (hovf.of_infix hinf_mid)

/-! ### Boolean overlap detector for concrete witness verification -/

private def hasOverlapPrefix (t : List Bool) : Bool :=
  (range (t.length / 2)).any fun k ↦
    let L := k + 1
    !(t.drop (2 * L)).isEmpty && (t.take (L + 1)).isPrefixOf (t.drop L)

private def hasOverlapBool (w : List Bool) : Bool :=
  w.tails.any hasOverlapPrefix

private lemma isOverlapFreeWord_of_hasOverlapBool_eq_false {w : List Bool}
    (h : hasOverlapBool w = false) : IsOverlapFreeWord w := by
  by_contra hnot
  rw [isOverlapFreeWord_iff] at hnot; push Not at hnot
  rcases hnot with ⟨u, ⟨p, q, hpq⟩, hov⟩
  rcases isWordOverlap_iff_take_eq_drop.mp hov with ⟨h3, hmod, htd⟩
  set L := u.length / 2
  have hu_len : u.length = 2 * L + 1 := by omega
  let t := u ++ q
  have ht_mem : t ∈ w.tails := (mem_tails _ _).mpr ⟨p, by rw [← hpq, append_assoc]⟩
  have ht_len : t.length = 2 * L + 1 + q.length := by simp only [t, length_append, hu_len]
  have hpref_t : hasOverlapPrefix t = true := by
    simp only [hasOverlapPrefix, any_eq_true, mem_range, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨L - 1, by omega, ?_, ?_⟩
    · rw [show L - 1 + 1 = L by omega]
      exact Bool.eq_false_iff.mpr
        (mt isEmpty_iff.mp (ne_nil_of_length_pos (by rw [length_drop]; omega)))
    · rw [show L - 1 + 1 = L by omega, isPrefixOf_iff_prefix]
      have h1 : t.take (L + 1) = u.take (L + 1) := take_append_of_le_length (by omega)
      have h2 : t.drop L = u.drop L ++ q := drop_append_of_le_length (by omega)
      rw [show (u.length + 1) / 2 = L + 1 by omega] at htd
      rw [h1, h2, htd]
      exact prefix_append _ _
  have hall : hasOverlapBool w = true := by
    simp only [hasOverlapBool, any_eq_true]
    exact ⟨t, ht_mem, hpref_t⟩
  rw [h] at hall; cases hall

end PrivateHelpers

/-! ### 1. Sharp inequality on square concatenations and one-letter extendability -/

section MainInequality

/-- If `blocks` is a list of binary squares whose concatenation `blocks.flatten` is overlap-free,
then `blocks.length + leftOverlapFreeExt blocks.flatten + rightOverlapFreeExt blocks.flatten ≤ 9`.
-/
theorem length_add_overlapFreeExt_flatten_le_nine {blocks : List (List Bool)}
    (hovf : IsOverlapFreeWord blocks.flatten) (hsq : ∀ s ∈ blocks, IsWordSquare s) :
    blocks.length + leftOverlapFreeExt blocks.flatten +
      rightOverlapFreeExt blocks.flatten ≤ 9 := by
  suffices hmain : ∀ (n : ℕ) (bs : List (List Bool)),
      bs.flatten.length = n → IsOverlapFreeWord bs.flatten → (∀ s ∈ bs, IsWordSquare s) →
      bs.length + leftOverlapFreeExt bs.flatten + rightOverlapFreeExt bs.flatten ≤ 9 from
    hmain blocks.flatten.length blocks rfl hovf hsq
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro bs rfl hbs_ovf hbs_sq
    by_contra hnot
    have h10 : 10 ≤ bs.length + leftOverlapFreeExt bs.flatten + rightOverlapFreeExt bs.flatten :=
      by omega
    have hw_even : bs.flatten.length % 2 = 0 := even_flatten_of_squares hbs_sq
    obtain ⟨u, hu, v, hv, y, hy, hfac⟩ := exists_restivoSalemi_factorization hbs_ovf
    have hpar : u.length % 2 = v.length % 2 := by
      have hl := congrArg length hfac
      simp only [length_append, TauCeti.UniformMorphism.length_expandWord] at hl
      omega
    rcases Nat.mod_two_eq_zero_or_one u.length with hu_even | hu_odd
    · obtain ⟨zBlocks, hz_lt, hz_ovf, hz_sq, hz10⟩ :=
        exists_shorter_counterexample_of_even_boundary hbs_ovf hbs_sq h10 hu hv hy hfac
          hu_even (hpar.symm.trans hu_even)
      have hz_le9 := ih zBlocks.flatten.length hz_lt zBlocks rfl hz_ovf hz_sq
      omega
    · exact false_of_odd_boundary hbs_ovf hbs_sq h10 hu hv hfac
        hu_odd (hpar.symm.trans hu_odd)

/-- If `w` is an overlap-free binary word equal to the concatenation `blocks.flatten` of binary
squares `blocks`, then `blocks.length + leftOverlapFreeExt w + rightOverlapFreeExt w ≤ 9`. -/
theorem length_add_overlapFreeExt_le_nine {w : List Bool} {blocks : List (List Bool)}
    (hw : IsOverlapFreeWord w) (hsq : ∀ s ∈ blocks, IsWordSquare s)
    (hcat : w = blocks.flatten) :
    blocks.length + leftOverlapFreeExt w + rightOverlapFreeExt w ≤ 9 := by
  subst hcat
  exact length_add_overlapFreeExt_flatten_le_nine hw hsq

end MainInequality

/-! ### 2. Ten binary squares force an overlap and optimality of `10` -/

section MainTheoremAndOptimality

/-- Every concatenation of `10` or more binary squares is not overlap-free. -/
theorem not_isOverlapFreeWord_flatten_of_ten_le_squares {blocks : List (List Bool)}
    (hlen : 10 ≤ blocks.length) (hsq : ∀ s ∈ blocks, IsWordSquare s) :
    ¬ IsOverlapFreeWord blocks.flatten := by
  intro hovf
  have hle := length_add_overlapFreeExt_flatten_le_nine hovf hsq
  omega

/-- Every concatenation of `10` or more binary squares contains a contiguous factor that is an
overlap. -/
theorem exists_infix_isWordOverlap_of_ten_le_squares {blocks : List (List Bool)}
    (hlen : 10 ≤ blocks.length) (hsq : ∀ s ∈ blocks, IsWordSquare s) :
    ∃ u : List Bool, u <:+: blocks.flatten ∧ IsWordOverlap u := by
  have h := not_isOverlapFreeWord_flatten_of_ten_le_squares hlen hsq
  rw [isOverlapFreeWord_iff] at h
  push Not at h
  exact h

/-- Explicit `9`-block sequence of binary squares
`(001)^2, (10)^2, (01)^2, (10)^2, (011001)^2, (10)^2, (01)^2, (10)^2, (011)^2`
whose concatenation of length `48` is overlap-free, witnessing optimality of the bound `10`. -/
def nineBinarySquaresWitness : List (List Bool) :=
  [[false, false, true, false, false, true],
   [true, false, true, false],
   [false, true, false, true],
   [true, false, true, false],
   [false, true, true, false, false, true, false, true, true, false, false, true],
   [true, false, true, false],
   [false, true, false, true],
   [true, false, true, false],
   [false, true, true, false, true, true]]

/-- Explicit list representation of `List.nineBinarySquaresWitness`. -/
lemma nineBinarySquaresWitness_def :
    nineBinarySquaresWitness =
      [[false, false, true, false, false, true],
       [true, false, true, false],
       [false, true, false, true],
       [true, false, true, false],
       [false, true, true, false, false, true, false, true, true, false, false, true],
       [true, false, true, false],
       [false, true, false, true],
       [true, false, true, false],
       [false, true, true, false, true, true]] := rfl

/-- `List.nineBinarySquaresWitness` consists of `9` blocks. -/
@[simp, grind =] lemma length_nineBinarySquaresWitness :
    nineBinarySquaresWitness.length = 9 := rfl

/-- Every block in `List.nineBinarySquaresWitness` is a binary square. -/
lemma isWordSquare_of_mem_nineBinarySquaresWitness {s : List Bool}
    (hs : s ∈ nineBinarySquaresWitness) : IsWordSquare s := by
  simp only [nineBinarySquaresWitness_def, mem_cons, not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [isWordSquare_iff.mpr ⟨[false, false, true], by decide, rfl⟩,
    isWordSquare_iff.mpr ⟨[true, false], by decide, rfl⟩,
    isWordSquare_iff.mpr ⟨[false, true], by decide, rfl⟩,
    isWordSquare_iff.mpr ⟨[true, false], by decide, rfl⟩,
    isWordSquare_iff.mpr ⟨[false, true, true, false, false, true], by decide, rfl⟩,
    isWordSquare_iff.mpr ⟨[true, false], by decide, rfl⟩,
    isWordSquare_iff.mpr ⟨[false, true], by decide, rfl⟩,
    isWordSquare_iff.mpr ⟨[true, false], by decide, rfl⟩,
    isWordSquare_iff.mpr ⟨[false, true, true], by decide, rfl⟩]

/-- The concatenation of the `9` binary squares in `List.nineBinarySquaresWitness` is
overlap-free. -/
theorem isOverlapFreeWord_flatten_nineBinarySquaresWitness :
    IsOverlapFreeWord nineBinarySquaresWitness.flatten :=
  isOverlapFreeWord_of_hasOverlapBool_eq_false (by decide)

/-- `nineBinarySquaresWitness.flatten` admits no overlap-free single-letter left extension. -/
theorem leftOverlapFreeExt_flatten_nineBinarySquaresWitness :
    leftOverlapFreeExt nineBinarySquaresWitness.flatten = 0 := by
  have hle := length_add_overlapFreeExt_flatten_le_nine
    isOverlapFreeWord_flatten_nineBinarySquaresWitness
    fun _ hs ↦ isWordSquare_of_mem_nineBinarySquaresWitness hs
  rw [length_nineBinarySquaresWitness] at hle
  omega

/-- `nineBinarySquaresWitness.flatten` admits no overlap-free single-letter right extension. -/
theorem rightOverlapFreeExt_flatten_nineBinarySquaresWitness :
    rightOverlapFreeExt nineBinarySquaresWitness.flatten = 0 := by
  have hle := length_add_overlapFreeExt_flatten_le_nine
    isOverlapFreeWord_flatten_nineBinarySquaresWitness
    fun _ hs ↦ isWordSquare_of_mem_nineBinarySquaresWitness hs
  rw [length_nineBinarySquaresWitness] at hle
  omega

/-- `List.nineBinarySquaresWitness` attains equality `9 + 0 + 0 = 9` in
`List.length_add_overlapFreeExt_flatten_le_nine`. -/
theorem length_add_overlapFreeExt_nineBinarySquaresWitness :
    nineBinarySquaresWitness.length +
      leftOverlapFreeExt nineBinarySquaresWitness.flatten +
      rightOverlapFreeExt nineBinarySquaresWitness.flatten = 9 := by
  rw [length_nineBinarySquaresWitness,
    leftOverlapFreeExt_flatten_nineBinarySquaresWitness,
    rightOverlapFreeExt_flatten_nineBinarySquaresWitness]

/-- There exists a sequence of `9` binary squares whose concatenation is overlap-free. -/
theorem exists_nine_squares_isOverlapFreeWord :
    ∃ blocks : List (List Bool),
      blocks.length = 9 ∧
        (∀ s ∈ blocks, IsWordSquare s) ∧
        IsOverlapFreeWord blocks.flatten :=
  ⟨nineBinarySquaresWitness, length_nineBinarySquaresWitness,
    fun _ hs ↦ isWordSquare_of_mem_nineBinarySquaresWitness hs,
    isOverlapFreeWord_flatten_nineBinarySquaresWitness⟩

/-- Every concatenation of `n` binary squares contains an overlap if and only if `10 ≤ n`. -/
theorem forall_squares_not_isOverlapFreeWord_iff_ten_le {n : ℕ} :
    (∀ blocks : List (List Bool),
      blocks.length = n → (∀ s ∈ blocks, IsWordSquare s) →
        ¬ IsOverlapFreeWord blocks.flatten) ↔ 10 ≤ n := by
  refine ⟨fun h ↦ ?_, fun h10 blocks hlen hsq ↦
    not_isOverlapFreeWord_flatten_of_ten_le_squares (by omega) hsq⟩
  by_contra hlt
  have hn9 : n ≤ 9 := by omega
  let blocks := nineBinarySquaresWitness.take n
  have hlen : blocks.length = n :=
    length_take_of_le (by rw [length_nineBinarySquaresWitness]; exact hn9)
  have hsq : ∀ s ∈ blocks, IsWordSquare s :=
    fun s hs ↦ isWordSquare_of_mem_nineBinarySquaresWitness (mem_of_mem_take hs)
  have hpref : blocks.flatten <+: nineBinarySquaresWitness.flatten := by
    refine ⟨(nineBinarySquaresWitness.drop n).flatten, ?_⟩
    rw [← flatten_append, take_append_drop]
  exact h blocks hlen hsq (isOverlapFreeWord_flatten_nineBinarySquaresWitness.of_prefix hpref)

/-- Every concatenation of `n` or more binary squares contains an overlap if and only if
`10 ≤ n`. -/
theorem forall_le_squares_not_isOverlapFreeWord_iff_ten_le {n : ℕ} :
    (∀ blocks : List (List Bool),
      n ≤ blocks.length → (∀ s ∈ blocks, IsWordSquare s) →
        ¬ IsOverlapFreeWord blocks.flatten) ↔ 10 ≤ n := by
  refine ⟨fun h ↦ forall_squares_not_isOverlapFreeWord_iff_ten_le.mp
    fun blocks hlen hsq ↦ h blocks hlen.ge hsq,
    fun h10 blocks hlen hsq ↦ not_isOverlapFreeWord_flatten_of_ten_le_squares (by omega) hsq⟩

/-- `10` is the least natural number `n` such that every concatenation of `n` binary squares is not
overlap-free. -/
theorem isLeast_squares_forcing_overlap :
    IsLeast {n : ℕ | ∀ blocks : List (List Bool),
      blocks.length = n → (∀ s ∈ blocks, IsWordSquare s) →
        ¬ IsOverlapFreeWord blocks.flatten} 10 :=
  ⟨forall_squares_not_isOverlapFreeWord_iff_ten_le.mpr le_rfl,
    fun _ hn ↦ forall_squares_not_isOverlapFreeWord_iff_ten_le.mp hn⟩

end MainTheoremAndOptimality

end Papers.arxiv_2605_28570
