module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Ochem, "Half-flips are 5-avoidable",
   arXiv:2605.18811, https://arxiv.org/abs/2605.18811. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.HalfFlip
public import PaperLib.Computability.AutomaticSequence.UniformMorphism

/-!
# Morphisms, Infinite Words, and Factor-Closure Infrastructure (`arXiv:2605.18811`)

This module defines the explicit uniform morphisms and infinite words constructed in Pascal Ochem,
*Half-flips are 5-avoidable* (`arXiv:2605.18811`), together with their prolongability, slice
identities, factor-enclosure bounds, and the consecutive-letter transition structure of
$m^\omega(\mathtt{0})$:

- `cWord`: the common length-`48` synchronizing prefix $c \in (\mathrm{Fin}\,5)^{48}$ of every
  letter block $m(a)$.
- `ochemMorphism : TauCeti.UniformMorphism 95 (Fin 5)` and `ochemWord : ℕ → Fin 5`:
  the `95`-uniform morphism $m$ of Section 2 and its prolongable fixed point
  $m^\omega(\mathtt{0})$.
- `f3Block : Fin 5 → Fin 7 → Fin 3`, `f3Word : ℕ → Fin 3`, `f2Block : Fin 5 → Fin 7 → Fin 2`, and
  `f2Word : ℕ → Fin 2`: the `7`-uniform morphisms $f_3$ and $f_2$ of Section 3 and the morphic
  words $f_3(m^\omega(\mathtt{0}))$ and $f_2(m^\omega(\mathtt{0}))$.
- `ochemFactors2`, `ochemFactors3`, `ochemFactors4`: the exact sets of length-`2`, length-`3`, and
  length-`4` factors of `ochemWord`, proved closed under $m$-expansion, yielding both the mod-`5`
  transition law ($b \equiv a + 1$ or $a + 2 \pmod{5}$) and the consecutive-letter extension lemmas
  used in Sections 2 and 3.

## Main declarations

- `Papers.arxiv_2605_18811.cWord`, `Papers.arxiv_2605_18811.ochemBlockList`,
  `Papers.arxiv_2605_18811.ochemMorphism`, `Papers.arxiv_2605_18811.ochemWord`.
- `Papers.arxiv_2605_18811.f3BlockList`, `Papers.arxiv_2605_18811.f3Block`,
  `Papers.arxiv_2605_18811.f3Word`, `Papers.arxiv_2605_18811.f2BlockList`,
  `Papers.arxiv_2605_18811.f2Block`, `Papers.arxiv_2605_18811.f2Word`.
- `Papers.arxiv_2605_18811.infSlice_ochemWord_mul`,
  `Papers.arxiv_2605_18811.infSlice_ochemWord_infix_expandWord`,
  `Papers.arxiv_2605_18811.exists_factor_infix_expandWord_ochemWord`.
- `Papers.arxiv_2605_18811.ochemFactors2`,
  `Papers.arxiv_2605_18811.mem_ochemFactors2_of_factor`,
  `Papers.arxiv_2605_18811.two_letter_factor_ochemWord_step`,
  `Papers.arxiv_2605_18811.right_ext_consecutive_ochemWord`,
  `Papers.arxiv_2605_18811.left_ext_consecutive_ochemWord`,
  `Papers.arxiv_2605_18811.not_both_right_ext_zero_three_ochemWord`,
  `Papers.arxiv_2605_18811.not_both_left_ext_one_four_ochemWord`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2 (`main.tex:69–78`): `cWord`, `ochemBlockList`, `ochemMorphism`, `ochemWord`,
  `isProlongable_ochemMorphism`, `cWord_isPrefix_wordBlock`.
- Section 2 (`main.tex:107–110, 124`): `two_letter_factor_ochemWord_step`,
  `right_ext_consecutive_ochemWord`, `left_ext_consecutive_ochemWord`,
  `not_both_right_ext_zero_three_ochemWord`, `not_both_left_ext_one_four_ochemWord`.
- Section 3 (`main.tex:133–157`): `f3BlockList`, `f3Block`, `f3Word`, `f2BlockList`, `f2Block`,
  `f2Word`.
-/

public section

namespace Papers.arxiv_2605_18811

open TauCeti

/-- The common length-`48` prefix `c = 024130124023013024134124023413024134124023013024` over
`Fin 5` (`main.tex:78`). -/
@[expose] def cWord : List (Fin 5) :=
  [0, 2, 4, 1, 3, 0, 1, 2, 4, 0, 2, 3] ++
    ([0, 1, 3, 0, 2, 4, 1, 3, 4, 1, 2, 4] ++
      ([0, 2, 3, 4, 1, 3, 0, 2, 4, 1, 3, 4] ++
        [1, 2, 4, 0, 2, 3, 0, 1, 3, 0, 2, 4]))

@[simp] theorem length_cWord : cWord.length = 48 := by
  decide +kernel

/-- Explicit length-`95` image list `m(a)` over `Fin 5` for each `a : Fin 5` (`main.tex:71–77`). -/
@[expose] def ochemBlockList : Fin 5 → List (Fin 5)
  | 0 =>
    cWord ++
      ([1, 3, 0, 1, 2, 4, 0, 2, 3, 0, 1, 3] ++
        ([0, 2, 4, 0, 2, 3, 0, 1, 2, 4, 0, 2] ++
          ([4, 1, 3, 4, 1, 2, 4, 0, 2, 3, 0, 1] ++
            [3, 0, 2, 4, 0, 2, 3, 0, 1, 2, 4])))
  | 1 =>
    cWord ++
      ([0, 2, 3, 0, 1, 2, 4, 0, 2, 4, 1, 3] ++
        ([0, 1, 2, 4, 0, 2, 3, 0, 1, 3, 0, 2] ++
          ([4, 0, 2, 3, 4, 1, 2, 4, 0, 2, 4, 1] ++
            [3, 4, 1, 2, 4, 0, 2, 3, 0, 1, 3])))
  | 2 =>
    cWord ++
      ([0, 2, 3, 4, 1, 2, 4, 0, 2, 4, 1, 3] ++
        ([0, 1, 2, 4, 0, 2, 3, 4, 1, 3, 0, 2] ++
          ([4, 1, 3, 0, 1, 2, 4, 0, 2, 3, 0, 1] ++
            [3, 0, 2, 4, 0, 2, 3, 0, 1, 2, 4])))
  | 3 =>
    cWord ++
      ([1, 3, 0, 1, 2, 4, 0, 2, 3, 0, 1, 3] ++
        ([0, 2, 4, 0, 2, 3, 0, 1, 2, 4, 0, 2] ++
          ([4, 1, 3, 4, 1, 2, 4, 0, 2, 3, 0, 1] ++
            [3, 0, 2, 4, 0, 2, 3, 4, 1, 2, 4])))
  | 4 =>
    cWord ++
      ([0, 2, 3, 4, 1, 2, 4, 0, 2, 4, 1, 3] ++
        ([0, 1, 2, 4, 0, 2, 3, 0, 1, 3, 0, 2] ++
          ([4, 0, 2, 3, 4, 1, 2, 4, 0, 2, 4, 1] ++
            [3, 4, 1, 2, 4, 0, 2, 3, 0, 1, 3])))

@[simp] theorem length_ochemBlockList (a : Fin 5) : (ochemBlockList a).length = 95 := by
  revert a; decide +kernel

/-- The `95`-uniform morphism `m` on `Fin 5` (`main.tex:69–78`). -/
@[expose] def ochemMorphism : UniformMorphism 95 (Fin 5) where
  block a d := (ochemBlockList a)[d.1]'(by rw [length_ochemBlockList]; exact d.isLt)

theorem wordBlock_ochemMorphism (a : Fin 5) :
    ochemMorphism.wordBlock a = ochemBlockList a := by
  refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
  · rw [ochemMorphism.length_wordBlock, length_ochemBlockList]
  · rw [ochemMorphism.getElem_wordBlock]
    rfl

/-- Every block `m(a)` starts with the common length-`48` prefix `cWord`. -/
theorem cWord_isPrefix_wordBlock (a : Fin 5) :
    cWord <+: ochemMorphism.wordBlock a := by
  rw [wordBlock_ochemMorphism, List.prefix_iff_eq_take]
  revert a; decide +kernel

/-- The morphism `ochemMorphism` is prolongable at `0 : Fin 5` (`m(0)` starts with `0`). -/
theorem isProlongable_ochemMorphism : ochemMorphism.IsProlongable 0 := by
  rw [UniformMorphism.isProlongable_iff]
  decide +kernel

/-- The pure morphic right-infinite word `m^ω(0) : ℕ → Fin 5` (`main.tex:79`). -/
def ochemWord : ℕ → Fin 5 :=
  ochemMorphism.fixedPoint 0

theorem ochemWord_def : ochemWord = ochemMorphism.fixedPoint 0 := by
  rfl

@[simp] theorem ochemWord_zero : ochemWord 0 = 0 :=
  ochemMorphism.fixedPoint_zero 0

theorem ochemWord_mul_add (n : ℕ) (d : Fin 95) :
    ochemWord (95 * n + d.1) = ochemMorphism.block (ochemWord n) d :=
  isProlongable_ochemMorphism.fixedPoint_mul_add (by omega) d n

theorem ochemWord_div_mod (n : ℕ) :
    ochemWord n = ochemMorphism.block (ochemWord (n / 95)) ⟨n % 95, Nat.mod_lt n (by omega)⟩ :=
  isProlongable_ochemMorphism.fixedPoint_div_mod (by omega) n

/-- Bridging `ochemMorphism.expandWord` and `List.expandUniform ochemMorphism.block`. -/
theorem expandWord_ochemMorphism_eq_expandUniform (w : List (Fin 5)) :
    ochemMorphism.expandWord w = List.expandUniform ochemMorphism.block w := by
  induction w with
  | nil => simp
  | cons a u ih =>
    simp only [UniformMorphism.expandWord_cons, List.expandUniform_cons, ih]
    congr 1
    rw [UniformMorphism.wordBlock_def]
    exact (List.ofFn_eq_map).symm

/-- Bridging `ochemWord` and `InfiniteWord.applyUniform` via fixed-point self-similarity. -/
theorem ochemWord_eq_applyUniform :
    ochemWord = InfiniteWord.applyUniform (by omega : 0 < 95) ochemMorphism.block ochemWord := by
  funext n
  rw [InfiniteWord.applyUniform_def]
  exact ochemWord_div_mod n

/-- Block-aligned slices of `ochemWord` equal `ochemMorphism.expandWord` on the preimage slice. -/
theorem infSlice_ochemWord_mul (i m : ℕ) :
    List.infSlice ochemWord (95 * i) (95 * m) =
      ochemMorphism.expandWord (List.infSlice ochemWord i m) := by
  conv_lhs => rw [ochemWord_eq_applyUniform]
  rw [InfiniteWord.infSlice_applyUniform_mul, expandWord_ochemMorphism_eq_expandUniform]

/-- Every slice of `ochemWord` of length `L` starting at `n` is obtained by dropping `n % 95` and
taking `L` symbols of `ochemMorphism.expandWord (List.infSlice ochemWord (n / 95) (L / 95 + 2))`,
and is an infix thereof. -/
theorem infSlice_ochemWord_infix_expandWord (n L : ℕ) :
    List.infSlice ochemWord n L =
      ((ochemMorphism.expandWord
        (List.infSlice ochemWord (n / 95) (L / 95 + 2))).drop (n % 95)).take L ∧
    List.infSlice ochemWord n L <:+:
      ochemMorphism.expandWord (List.infSlice ochemWord (n / 95) (L / 95 + 2)) := by
  have h := InfiniteWord.infSlice_infix_expandUniform_infSlice
    (by omega : 0 < 95) ochemMorphism.block ochemWord n L
  rw [← ochemWord_eq_applyUniform, ← expandWord_ochemMorphism_eq_expandUniform] at h
  exact h

/-- Any factor `t` of `ochemWord` occurs as an infix of `ochemMorphism.expandWord u` for some
factor `u` of `ochemWord` of length `t.length / 95 + 2`. -/
theorem exists_factor_infix_expandWord_ochemWord {t : List (Fin 5)}
    (ht : List.IsFactorOfInf t ochemWord) :
    ∃ u : List (Fin 5), u.length = t.length / 95 + 2 ∧ List.IsFactorOfInf u ochemWord ∧
      t <:+: ochemMorphism.expandWord u := by
  have ht' : List.IsFactorOfInf t
      (InfiniteWord.applyUniform (by omega : 0 < 95) ochemMorphism.block ochemWord) :=
    ochemWord_eq_applyUniform ▸ ht
  rcases InfiniteWord.exists_factor_infix_expandUniform (by omega : 0 < 95)
      ochemMorphism.block ht' with ⟨u, hlen, hu, hinf⟩
  rw [← expandWord_ochemMorphism_eq_expandUniform] at hinf
  exact ⟨u, hlen, hu, hinf⟩

/-- Conversely, if `U` is a factor of `ochemWord`, then `ochemMorphism.expandWord U` is a factor
of `ochemWord`. -/
theorem isFactorOfInf_expandWord_ochemWord {U : List (Fin 5)}
    (hU : List.IsFactorOfInf U ochemWord) :
    List.IsFactorOfInf (ochemMorphism.expandWord U) ochemWord := by
  rcases hU with ⟨i, hi⟩
  refine ⟨95 * i, ?_⟩
  rw [ochemMorphism.length_expandWord, infSlice_ochemWord_mul, hi]

/-- Explicit length-`7` image list `f_3(a)` over `Fin 3` (`main.tex:140–145`). -/
@[expose] def f3BlockList : Fin 5 → List (Fin 3)
  | 0 => [0, 0, 0, 1, 0, 2, 2]
  | 1 => [0, 1, 0, 2, 1, 2, 2]
  | 2 => [0, 2, 1, 1, 1, 2, 2]
  | 3 => [0, 2, 1, 0, 1, 1, 2]
  | 4 => [0, 0, 0, 2, 1, 2, 2]

@[simp] theorem length_f3BlockList (a : Fin 5) : (f3BlockList a).length = 7 := by
  revert a; decide

/-- The `7`-uniform block map `f_3 : Fin 5 → Fin 7 → Fin 3` (`main.tex:140–145`). -/
@[expose] def f3Block (a : Fin 5) (d : Fin 7) : Fin 3 :=
  (f3BlockList a)[d.1]'(by rw [length_f3BlockList]; exact d.isLt)

theorem ofFn_f3Block (a : Fin 5) : List.ofFn (f3Block a) = f3BlockList a := by
  revert a; decide

/-- The ternary morphic word `f_3(m^ω(0)) : ℕ → Fin 3` (`main.tex:133–145`). -/
def f3Word : ℕ → Fin 3 :=
  InfiniteWord.applyUniform (by omega : 0 < 7) f3Block ochemWord

theorem f3Word_def : f3Word = InfiniteWord.applyUniform (by omega : 0 < 7) f3Block ochemWord := by
  rfl

/-- Explicit length-`7` image list `f_2(a)` over `Fin 2` (`main.tex:151–156`). -/
@[expose] def f2BlockList : Fin 5 → List (Fin 2)
  | 0 => [0, 0, 0, 0, 0, 0, 1]
  | 1 => [0, 1, 0, 1, 0, 0, 1]
  | 2 => [0, 0, 1, 0, 0, 1, 1]
  | 3 => [0, 0, 0, 1, 1, 1, 1]
  | 4 => [1, 0, 1, 1, 0, 1, 1]

@[simp] theorem length_f2BlockList (a : Fin 5) : (f2BlockList a).length = 7 := by
  revert a; decide

/-- The `7`-uniform block map `f_2 : Fin 5 → Fin 7 → Fin 2` (`main.tex:151–156`). -/
@[expose] def f2Block (a : Fin 5) (d : Fin 7) : Fin 2 :=
  (f2BlockList a)[d.1]'(by rw [length_f2BlockList]; exact d.isLt)

theorem ofFn_f2Block (a : Fin 5) : List.ofFn (f2Block a) = f2BlockList a := by
  revert a; decide

/-- The binary morphic word `f_2(m^ω(0)) : ℕ → Fin 2` (`main.tex:133–156`). -/
def f2Word : ℕ → Fin 2 :=
  InfiniteWord.applyUniform (by omega : 0 < 7) f2Block ochemWord

theorem f2Word_def : f2Word = InfiniteWord.applyUniform (by omega : 0 < 7) f2Block ochemWord := by
  rfl

/-! ### Exact Short-Factor Sets and Consecutive-Letter Property of `ochemWord` -/

/-- The `10` admissible `2`-letter factors of `ochemWord`, namely all pairs `[a, b]` with
`b = a + 1` or `b = a + 2` in `Fin 5` (`main.tex:107`). -/
@[expose] def ochemFactors2 : List (List (Fin 5)) :=
  [[0, 1], [0, 2], [1, 2], [1, 3], [2, 3], [2, 4], [3, 0], [3, 4], [4, 0], [4, 1]]

/-- The `17` admissible `3`-letter factors of `ochemWord`. -/
@[expose] def ochemFactors3 : List (List (Fin 5)) :=
  [[0, 1, 2], [0, 1, 3], [0, 2, 3], [0, 2, 4], [1, 2, 4],
   [1, 3, 0], [1, 3, 4], [2, 3, 0], [2, 3, 4]] ++
  [[2, 4, 0], [2, 4, 1], [3, 0, 1], [3, 0, 2], [3, 4, 1],
   [4, 0, 2], [4, 1, 2], [4, 1, 3]]

/-- The `24` admissible `4`-letter factors of `ochemWord`. -/
@[expose] def ochemFactors4 : List (List (Fin 5)) :=
  [[0, 1, 2, 4], [0, 1, 3, 0], [0, 2, 3, 0], [0, 2, 3, 4], [0, 2, 4, 0], [0, 2, 4, 1],
   [1, 2, 4, 0], [1, 3, 0, 1], [1, 3, 0, 2], [1, 3, 4, 1], [2, 3, 0, 1], [2, 3, 4, 1]] ++
  [[2, 4, 0, 2], [2, 4, 1, 3], [3, 0, 1, 2], [3, 0, 1, 3], [3, 0, 2, 4], [3, 4, 1, 2],
   [3, 4, 1, 3], [4, 0, 2, 3], [4, 0, 2, 4], [4, 1, 2, 4], [4, 1, 3, 0], [4, 1, 3, 4]]

private def listEq5 : List (Fin 5) → List (Fin 5) → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x.1 y.1 && listEq5 xs ys
  | _, _ => false

private lemma listEq5_eq_true_iff {u v : List (Fin 5)} : listEq5 u v = true ↔ u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp [listEq5]
  | cons x xs ih =>
    cases v with
    | nil => simp [listEq5]
    | cons y ys =>
      simp only [listEq5, Bool.and_eq_true, Nat.beq_eq, Fin.ext_iff, ih, List.cons.injEq]

private def listMem5 (u : List (Fin 5)) : List (List (Fin 5)) → Bool
  | [] => false
  | v :: vs => listEq5 u v || listMem5 u vs

private lemma listMem5_eq_true_iff {u : List (Fin 5)} {vs : List (List (Fin 5))} :
    listMem5 u vs = true ↔ u ∈ vs := by
  induction vs with
  | nil => simp [listMem5]
  | cons v vs ih =>
    simp only [listMem5, Bool.or_eq_true, listEq5_eq_true_iff, ih, List.mem_cons]

private def take5 : ℕ → List (Fin 5) → List (Fin 5)
  | 0, _ => []
  | _, [] => []
  | n + 1, x :: xs => x :: take5 n xs

private lemma take5_eq_take (n : ℕ) (w : List (Fin 5)) : take5 n w = w.take n := by
  induction n generalizing w with
  | zero => simp [take5]
  | succ n ih =>
    cases w with
    | nil => simp [take5]
    | cons x xs => simp [take5, ih]

private def checkSuffsIn (k : ℕ) (allowed : List (List (Fin 5))) :
    ℕ → List (Fin 5) → Bool
  | 0, _ => true
  | m + 1, [] => listMem5 (take5 k []) allowed && checkSuffsIn k allowed m []
  | m + 1, x :: xs => listMem5 (take5 k (x :: xs)) allowed && checkSuffsIn k allowed m xs

private lemma checkSuffsIn_spec (k : ℕ) (allowed : List (List (Fin 5))) :
    ∀ (m : ℕ) (w : List (Fin 5)),
      checkSuffsIn k allowed m w = true →
        ∀ i < m, ((w.drop i).take k) ∈ allowed := by
  intro m
  induction m with
  | zero => intro _ _ i hi; omega
  | succ m ih =>
    intro w hchk i hi
    cases w with
    | nil =>
      simp only [checkSuffsIn, Bool.and_eq_true, listMem5_eq_true_iff, take5_eq_take] at hchk
      simpa using hchk.1
    | cons x xs =>
      simp only [checkSuffsIn, Bool.and_eq_true, listMem5_eq_true_iff, take5_eq_take] at hchk
      rcases i with _ | i'
      · simpa using hchk.1
      · simpa using ih xs hchk.2 i' (by omega)

private def checkWindowsIn (k : ℕ) (allowed : List (List (Fin 5))) (w : List (Fin 5)) : Bool :=
  checkSuffsIn k allowed (w.length + 1 - k) w

private lemma mem_allowed_of_infix {k : ℕ} {allowed : List (List (Fin 5))} {t w : List (Fin 5)}
    (hchk : checkWindowsIn k allowed w = true) (hlen : t.length = k) (ht : t <:+: w) :
    t ∈ allowed := by
  rcases ht with ⟨s, r, hsr⟩
  have hlen_w : s.length + k + r.length = w.length := by
    have := congrArg List.length hsr
    simp only [List.length_append, hlen] at this
    omega
  have hi : s.length < w.length + 1 - k := by omega
  have hmem := checkSuffsIn_spec k allowed (w.length + 1 - k) w hchk s.length hi
  have hsub : (w.drop s.length).take k = t := by
    rw [← hsr, List.append_assoc, List.drop_left, List.take_left' hlen]
  rwa [hsub] at hmem

private def catL {α : Type*} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: catL xs ys

private def expand5 : List (Fin 5) → List (Fin 5)
  | [] => []
  | a :: as => catL (ochemBlockList a) (expand5 as)

private lemma expand5_eq_expandWord (u : List (Fin 5)) :
    expand5 u = ochemMorphism.expandWord u := by
  induction u with
  | nil => simp [expand5]
  | cons a rest ih =>
    have hcat : ∀ xs ys : List (Fin 5), catL xs ys = xs ++ ys := by
      intro xs ys; induction xs with
      | nil => rfl
      | cons z zs ihz => simp [catL, ihz]
    simp [expand5, hcat, UniformMorphism.expandWord_cons, wordBlock_ochemMorphism, ih]

private def allBlocks2 : List (Fin 5) → Bool
  | [] => true
  | a :: as => checkWindowsIn 2 ochemFactors2 (ochemBlockList a) && allBlocks2 as

private lemma checkWindows2_singletons :
    allBlocks2 [0, 1, 2, 3, 4] = true := by
  decide +kernel

private def allWordsCheck (k : ℕ) (allowed : List (List (Fin 5))) :
    List (List (Fin 5)) → Bool
  | [] => true
  | u :: us => checkWindowsIn k allowed (expand5 u) && allWordsCheck k allowed us

private lemma allWordsCheck_spec {k : ℕ} {allowed ws : List (List (Fin 5))}
    (h : allWordsCheck k allowed ws = true) {u : List (Fin 5)} (hu : u ∈ ws) :
    checkWindowsIn k allowed (expand5 u) = true := by
  induction ws with
  | nil => cases hu
  | cons w ws ih =>
    simp only [allWordsCheck, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hu with rfl | hmem
    · exact h.1
    · exact ih h.2 hmem

private lemma checkWindows2_pairs :
    allWordsCheck 2 ochemFactors2 ochemFactors2 = true := by
  decide +kernel

private lemma checkWindows3_pairs :
    allWordsCheck 3 ochemFactors3 ochemFactors2 = true := by
  decide +kernel

private lemma checkWindows4_pairs :
    allWordsCheck 4 ochemFactors4 ochemFactors2 = true := by
  decide +kernel

/-- Every adjacent pair `[ochemWord i, ochemWord (i + 1)]` belongs to `ochemFactors2`. -/
theorem infSlice_two_mem_ochemFactors2 (i : ℕ) :
    List.infSlice ochemWord i 2 ∈ ochemFactors2 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hinf := (infSlice_ochemWord_infix_expandWord i 2).2
    have hlen : (List.infSlice ochemWord i 2).length = 2 := List.length_infSlice _ _ _
    have hdiv : 2 / 95 + 2 = 2 := rfl
    rw [hdiv] at hinf
    rcases eq_or_ne (i / 95) 0 with hq0 | hqpos
    · rw [hq0] at hinf
      by_cases hi94 : i < 94
      · have h1 : List.infSlice ochemWord i 2 <:+: ochemBlockList 0 := by
          have hm1 := infSlice_ochemWord_mul 0 1
          simp only [Nat.mul_zero, Nat.mul_one, List.infSlice_one, ochemWord_zero,
            UniformMorphism.expandWord_singleton, wordBlock_ochemMorphism] at hm1
          rw [← hm1, List.infSlice_zero_left]
          have h95 : i + 2 ≤ 95 := by omega
          exact (List.infSlice_infix_infPrefix ochemWord i 2).trans
            (List.infPrefix_prefix_of_le h95).isInfix
        have h0 : checkWindowsIn 2 ochemFactors2 (ochemBlockList 0) = true := by
          have h := checkWindows2_singletons
          simp only [allBlocks2, Bool.and_eq_true] at h
          exact h.1
        exact mem_allowed_of_infix h0 hlen h1
      · have hi_eq : i = 94 := by omega
        subst hi_eq
        have hslice02 : List.infSlice ochemWord 0 2 = [0, 2] := by
          have hm1 := infSlice_ochemWord_mul 0 1
          simp only [Nat.mul_zero, Nat.mul_one, List.infSlice_one, ochemWord_zero,
            UniformMorphism.expandWord_singleton, wordBlock_ochemMorphism] at hm1
          have htake := congrArg (List.take 2) hm1
          rw [List.infSlice_zero_left, List.infPrefix_take, Nat.min_eq_left (by omega),
            ← List.infSlice_zero_left] at htake
          exact htake.trans (by decide +kernel)
        rw [hslice02, ← expand5_eq_expandWord] at hinf
        exact mem_allowed_of_infix
          (allWordsCheck_spec checkWindows2_pairs (by decide)) hlen hinf
    · have hlt : i / 95 < i := Nat.div_lt_self (by omega) (by omega)
      have hmem_prev : List.infSlice ochemWord (i / 95) 2 ∈ ochemFactors2 := ih (i / 95) hlt
      rw [← expand5_eq_expandWord] at hinf
      exact mem_allowed_of_infix
        (allWordsCheck_spec checkWindows2_pairs hmem_prev) hlen hinf

/-- Every `2`-letter factor of `ochemWord` belongs to `ochemFactors2`. -/
theorem mem_ochemFactors2_of_factor {u : List (Fin 5)}
    (hu : List.IsFactorOfInf u ochemWord) (hlen : u.length = 2) :
    u ∈ ochemFactors2 := by
  rcases hu with ⟨i, hi⟩
  rw [hlen] at hi
  exact hi ▸ infSlice_two_mem_ochemFactors2 i

/-- Every `3`-letter factor of `ochemWord` belongs to `ochemFactors3`. -/
theorem mem_ochemFactors3_of_factor {u : List (Fin 5)}
    (hu : List.IsFactorOfInf u ochemWord) (hlen : u.length = 3) :
    u ∈ ochemFactors3 := by
  rcases exists_factor_infix_expandWord_ochemWord hu with ⟨w, hw_len, hw_fac, hinf⟩
  rw [hlen] at hw_len
  have hw2 : w ∈ ochemFactors2 := mem_ochemFactors2_of_factor hw_fac hw_len
  rw [← expand5_eq_expandWord] at hinf
  exact mem_allowed_of_infix (allWordsCheck_spec checkWindows3_pairs hw2) hlen hinf

/-- Every `4`-letter factor of `ochemWord` belongs to `ochemFactors4`. -/
theorem mem_ochemFactors4_of_factor {u : List (Fin 5)}
    (hu : List.IsFactorOfInf u ochemWord) (hlen : u.length = 4) :
    u ∈ ochemFactors4 := by
  rcases exists_factor_infix_expandWord_ochemWord hu with ⟨w, hw_len, hw_fac, hinf⟩
  rw [hlen] at hw_len
  have hw2 : w ∈ ochemFactors2 := mem_ochemFactors2_of_factor hw_fac hw_len
  rw [← expand5_eq_expandWord] at hinf
  exact mem_allowed_of_infix (allWordsCheck_spec checkWindows4_pairs hw2) hlen hinf

private lemma step_of_mem_ochemFactors2 :
    ∀ a b : Fin 5, [a, b] ∈ ochemFactors2 → b = a + 1 ∨ b = a + 2 := by
  decide

/-- **Transition rule (`main.tex:107`)**: every `2`-letter factor `[a, b]` of `ochemWord` satisfies
`b = a + 1` or `b = a + 2` in `Fin 5` (modulo `5`). -/
theorem two_letter_factor_ochemWord_step {a b : Fin 5}
    (hab : List.IsFactorOfInf [a, b] ochemWord) :
    b = a + 1 ∨ b = a + 2 :=
  step_of_mem_ochemFactors2 a b (mem_ochemFactors2_of_factor hab rfl)

private lemma consecutive_of_same_left :
    ∀ a μ ν : Fin 5, μ ≠ ν → (μ = a + 1 ∨ μ = a + 2) → (ν = a + 1 ∨ ν = a + 2) →
      μ = ν + 1 ∨ ν = μ + 1 := by
  decide

private lemma consecutive_of_same_right :
    ∀ b μ ν : Fin 5, μ ≠ ν → (b = μ + 1 ∨ b = μ + 2) → (b = ν + 1 ∨ b = ν + 2) →
      μ = ν + 1 ∨ ν = μ + 1 := by
  decide

/-- **Right-extension consecutive-letter lemma (`main.tex:108–109`)**: if `w` is nonempty and
`w ++ [μ]` and `w ++ [ν]` are distinct factors of `ochemWord` (`μ ≠ ν`), then `μ` and `ν` are
consecutive modulo `5` (`μ = ν + 1 ∨ ν = μ + 1`). -/
theorem right_ext_consecutive_ochemWord {w : List (Fin 5)} (hw : w ≠ []) {μ ν : Fin 5}
    (hne : μ ≠ ν) (hμ : List.IsFactorOfInf (w ++ [μ]) ochemWord)
    (hν : List.IsFactorOfInf (w ++ [ν]) ochemWord) :
    μ = ν + 1 ∨ ν = μ + 1 := by
  let a : Fin 5 := w.getLast hw
  have hw_eq : w.dropLast ++ [a] = w := List.dropLast_append_getLast hw
  have haμ : List.IsFactorOfInf [a, μ] ochemWord := by
    refine List.IsFactorOfInf.of_infix ⟨w.dropLast, [], ?_⟩ hμ
    simp only [List.append_nil]
    calc
      w.dropLast ++ [a, μ] = (w.dropLast ++ [a]) ++ [μ] := (List.append_assoc _ [a] [μ]).symm
      _ = w ++ [μ] := by rw [hw_eq]
  have haν : List.IsFactorOfInf [a, ν] ochemWord := by
    refine List.IsFactorOfInf.of_infix ⟨w.dropLast, [], ?_⟩ hν
    simp only [List.append_nil]
    calc
      w.dropLast ++ [a, ν] = (w.dropLast ++ [a]) ++ [ν] := (List.append_assoc _ [a] [ν]).symm
      _ = w ++ [ν] := by rw [hw_eq]
  exact consecutive_of_same_left a μ ν hne
    (two_letter_factor_ochemWord_step haμ) (two_letter_factor_ochemWord_step haν)

/-- **Left-extension consecutive-letter lemma (`main.tex:124`)**: if `w` is nonempty and
`μ :: w` and `ν :: w` are distinct factors of `ochemWord` (`μ ≠ ν`), then `μ` and `ν` are
consecutive modulo `5` (`μ = ν + 1 ∨ ν = μ + 1`). -/
theorem left_ext_consecutive_ochemWord {w : List (Fin 5)} (hw : w ≠ []) {μ ν : Fin 5}
    (hne : μ ≠ ν) (hμ : List.IsFactorOfInf (μ :: w) ochemWord)
    (hν : List.IsFactorOfInf (ν :: w) ochemWord) :
    μ = ν + 1 ∨ ν = μ + 1 := by
  obtain ⟨b, w', rfl⟩ := List.exists_cons_of_ne_nil hw
  have hμb : List.IsFactorOfInf [μ, b] ochemWord :=
    List.IsFactorOfInf.of_infix ⟨[], w', rfl⟩ hμ
  have hνb : List.IsFactorOfInf [ν, b] ochemWord :=
    List.IsFactorOfInf.of_infix ⟨[], w', rfl⟩ hν
  exact consecutive_of_same_right b μ ν hne
    (two_letter_factor_ochemWord_step hμb) (two_letter_factor_ochemWord_step hνb)

/-- For any nonempty word `U`, `U ++ [0]` and `U ++ [3]` cannot both be factors of `ochemWord`
(`main.tex:110`, since `0` and `3` are non-consecutive modulo `5`). -/
theorem not_both_right_ext_zero_three_ochemWord {U : List (Fin 5)} (hU : U ≠ []) :
    ¬ (List.IsFactorOfInf (U ++ [0]) ochemWord ∧ List.IsFactorOfInf (U ++ [3]) ochemWord) := by
  rintro ⟨h0, h3⟩
  have hcons := right_ext_consecutive_ochemWord hU (by decide : (0 : Fin 5) ≠ 3) h0 h3
  exact absurd hcons (by decide)

/-- For any nonempty word `U`, `1 :: U` and `4 :: U` cannot both be factors of `ochemWord`
(`main.tex:124`, since `1` and `4` are non-consecutive modulo `5`). -/
theorem not_both_left_ext_one_four_ochemWord {U : List (Fin 5)} (hU : U ≠ []) :
    ¬ (List.IsFactorOfInf (1 :: U) ochemWord ∧ List.IsFactorOfInf (4 :: U) ochemWord) := by
  rintro ⟨h1, h4⟩
  have hcons := left_ext_consecutive_ochemWord hU (by decide : (1 : Fin 5) ≠ 4) h1 h4
  exact absurd hcons (by decide)

end Papers.arxiv_2605_18811

end
