module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Sóstai, "A Linear-Size
   Block-Partition Fibonacci Encoding for Gödel Numbering", arXiv:2603.25307 (v1),
   https://arxiv.org/abs/2603.25307v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2603_25307.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Blowup of Right-Nested Carryless Pairing

Formalization of Rosko's carryless pairing function, its right-nested sequence encoding over a
shifted alphabet `{1, ..., k}`, and the exponential `Θ(2^m)` worst-case decimal digit growth
proved in Section 5.3 of `arXiv:2603.25307v1`.

## Main declarations

- `Papers.arxiv_2603_25307.fibRank`, `Papers.arxiv_2603_25307.delimiter`,
  `Papers.arxiv_2603_25307.maxZeckIndex`: Fibonacci rank `r(x) = min {e : F_e > x}`,
  even delimiter `B(x) = 2 r(x)`, and maximum Zeckendorf index `R(y) = max Z(y)`.
- `Papers.arxiv_2603_25307.carrylessPair`, `Papers.arxiv_2603_25307.carrylessPair_injective`,
  `Papers.arxiv_2603_25307.maxZeckIndex_carrylessPair`: Rosko's carryless pairing `π(x, y)`,
  its Zeckendorf support decomposition, injectivity, and index-growth formula `B(x) + 2 R(y) - 1`.
- `Papers.arxiv_2603_25307.rightNest`, `Papers.arxiv_2603_25307.bMin`,
  `Papers.arxiv_2603_25307.bMax`, `Papers.arxiv_2603_25307.rightNest_maxZeckIndex_bounds`:
  right-nested pairing of finite sequences and closed-form linear recurrence bounds.
- `Papers.arxiv_2603_25307.shiftedStrings`,
  `Papers.arxiv_2603_25307.rightNestWorstCaseDigits`,
  `Papers.arxiv_2603_25307.rightNestWorstCaseDigits_isTheta`: worst-case `Θ(2^m)` digit count.
- `Papers.arxiv_2603_25307.example_code5_params`,
  `Papers.arxiv_2603_25307.example_code5_recurrence`,
  `Papers.arxiv_2603_25307.example_code5_vs_blockPartition`: concrete symbol-code-5 calculation.

## Source correspondence

- `main.tex` (`arXiv:2603.25307v1`):
  - Section 1, paragraph 2 and Section 5.3 (`sec:blowup`, `carrylessPair`, `rightNest`)
  - Section 5.3, `prop:blowup` (`rightNest_maxZeckIndex_step`, `linear_recurrence_two_add`,
    `rightNest_maxZeckIndex_bounds`, `decimalDigits_rightNest_bounds`,
    `rightNestWorstCaseDigits_isTheta`)
  - Section 5.3, concluding example (`example_code5_params`, `example_code5_recurrence`,
    `example_code5_vs_blockPartition`)

## Formalization Notes

- Section 5.3 (`main.tex:321`) mixes 1-based (`t_1 = a_m`) and 0-based (`t_{m-1}`) indexing;
  `rightNest` formalizes the intended 0-based `m - 1`-pairing recurrence (`M_1 = 21, ...,
  M_4 = 245`), and `Comparisons.lean` (`oneIndexedRightNest_not_injective_two`) gives a
  compiling counterexample to the literal 1-based formula.
-/

public section

namespace Papers.arxiv_2603_25307

/-! ### Rank, Delimiter, and Maximum Zeckendorf Index -/

/-- The Fibonacci rank `r(x) = min {e : F_e > x}`, computed as `Nat.greatestFib x + 1`. -/
def fibRank (x : ℕ) : ℕ :=
  Nat.greatestFib x + 1

/-- Definitional equation for `fibRank`. -/
theorem fibRank_def (x : ℕ) : fibRank x = Nat.greatestFib x + 1 := by
  rfl

/-- The Fibonacci rank `r(x)` is the least index whose Fibonacci number strictly exceeds `x`. -/
theorem fibRank_spec (x : ℕ) :
    x < Nat.fib (fibRank x) ∧ ∀ e < fibRank x, Nat.fib e ≤ x := by
  rw [fibRank_def]
  constructor
  · exact Nat.greatestFib_lt.mp (Nat.lt_succ_self _)
  · intro e he
    have hle : e ≤ Nat.greatestFib x := Nat.lt_succ_iff.mp he
    exact le_trans (Nat.fib_mono hle) (Nat.le_greatestFib.mp le_rfl)

/-- `fibRank x` equals the infimum `sInf {e : ℕ | x < Nat.fib e}`. -/
theorem fibRank_eq_sInf (x : ℕ) :
    fibRank x = sInf {e : ℕ | x < Nat.fib e} := by
  have hleast : IsLeast {e : ℕ | x < Nat.fib e} (fibRank x) := by
    refine ⟨(fibRank_spec x).1, ?_⟩
    intro e he
    change x < Nat.fib e at he
    by_contra hlt
    push Not at hlt
    have hle : Nat.fib e ≤ x := (fibRank_spec x).2 e hlt
    omega
  exact hleast.csInf_eq.symm

/-- The Fibonacci rank `fibRank` is monotone. -/
theorem fibRank_mono : Monotone fibRank := by
  intro x y hxy
  by_contra hlt
  push Not at hlt
  have h1 : Nat.fib (fibRank y) ≤ x := (fibRank_spec x).2 (fibRank y) hlt
  have h2 : y < Nat.fib (fibRank y) := (fibRank_spec y).1
  omega

/-- Every positive natural number has Fibonacci rank at least `3`. -/
theorem three_le_fibRank {x : ℕ} (hx : 0 < x) : 3 ≤ fibRank x := by
  by_contra hlt
  push Not at hlt
  have hle : Nat.fib (fibRank x) ≤ Nat.fib 2 := Nat.fib_mono (by omega)
  have hgt : x < Nat.fib (fibRank x) := (fibRank_spec x).1
  simp only [Nat.fib_two] at hle
  omega

/-- The even delimiter `B(x) = 2 * r(x)` separating the even and odd bands in Rosko's pairing. -/
def delimiter (x : ℕ) : ℕ :=
  2 * fibRank x

/-- Definitional equation for `delimiter`. -/
theorem delimiter_def (x : ℕ) : delimiter x = 2 * fibRank x := by
  rfl

/-- The largest Fibonacci index `R(y) = max Z(y)` in the Zeckendorf support of `y > 0`
(with `R(0) = 0`). -/
def maxZeckIndex (y : ℕ) : ℕ :=
  Nat.greatestFib y

/-- Definitional equation for `maxZeckIndex`. -/
theorem maxZeckIndex_def (y : ℕ) : maxZeckIndex y = Nat.greatestFib y := by
  rfl

/-- For `y > 0`, `maxZeckIndex y` coincides with the maximum element of `zeckendorfSupport y`. -/
theorem maxZeckIndex_eq_max'_zeckendorfSupport {y : ℕ} (hy : 0 < y) :
    maxZeckIndex y = (zeckendorfSupport y).max' (zeckendorfSupport_nonempty_iff.mpr hy) := by
  rw [maxZeckIndex_def, max'_zeckendorfSupport hy]

/-- For every `x`, `fibRank x = maxZeckIndex x + 1`. -/
theorem fibRank_eq_maxZeckIndex_add_one (x : ℕ) :
    fibRank x = maxZeckIndex x + 1 := by
  rfl

/-- For `y > 0`, the maximum Zeckendorf index is at least `2`. -/
theorem two_le_maxZeckIndex {y : ℕ} (hy : 0 < y) : 2 ≤ maxZeckIndex y := by
  have h3 := three_le_fibRank hy
  rw [fibRank_eq_maxZeckIndex_add_one] at h3
  omega

/-- `maxZeckIndex` is monotone. -/
theorem maxZeckIndex_mono : Monotone maxZeckIndex := by
  intro x y hxy
  have h := fibRank_mono hxy
  rw [fibRank_eq_maxZeckIndex_add_one, fibRank_eq_maxZeckIndex_add_one] at h
  omega

/-! ### Rosko's Carryless Pairing -/

/-- Rosko's carryless pairing function `π(x, y)`, placing `Z(x)` into even Fibonacci indices
`2 * e` and `Z(y)` into odd Fibonacci indices `B(x) + 2 * f - 1` above the delimiter `B(x)`. -/
def carrylessPair (x y : ℕ) : ℕ :=
  (∑ e ∈ zeckendorfSupport x, Nat.fib (2 * e)) +
    ∑ f ∈ zeckendorfSupport y, Nat.fib (delimiter x + 2 * f - 1)

/-- Definitional equation for `carrylessPair`. -/
theorem carrylessPair_def (x y : ℕ) :
    carrylessPair x y =
      (∑ e ∈ zeckendorfSupport x, Nat.fib (2 * e)) +
        ∑ f ∈ zeckendorfSupport y, Nat.fib (delimiter x + 2 * f - 1) := by
  rfl

/-- Rosko's carryless pairing maps `(0, 0)` to `0`. -/
@[simp]
theorem carrylessPair_zero_zero : carrylessPair 0 0 = 0 := by
  simp [carrylessPair_def]

private theorem two_le_of_mem_zeckendorfSupport {n e : ℕ} (he : e ∈ zeckendorfSupport n) :
    2 ≤ e :=
  (isZeckendorfSupport_iff.mp (isZeckendorfSupport_zeckendorfSupport n)).1 e he

private theorem le_maxZeckIndex_of_mem_zeckendorfSupport {n e : ℕ}
    (he : e ∈ zeckendorfSupport n) : e ≤ maxZeckIndex n := by
  have hpos : 0 < n := zeckendorfSupport_nonempty_iff.mp ⟨e, he⟩
  rw [maxZeckIndex_eq_max'_zeckendorfSupport hpos]
  exact Finset.le_max' _ _ he

private theorem evenBand_add_five_le_oddBand {x y a b : ℕ}
    (ha : a ∈ (zeckendorfSupport x).image (2 * ·))
    (hb : b ∈ (zeckendorfSupport y).image (fun f ↦ delimiter x + 2 * f - 1)) :
    a + 5 ≤ b := by
  rcases Finset.mem_image.mp ha with ⟨e, he, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨f, hf, rfl⟩
  have he_le : e ≤ maxZeckIndex x := le_maxZeckIndex_of_mem_zeckendorfSupport he
  have hf_ge : 2 ≤ f := two_le_of_mem_zeckendorfSupport hf
  rw [delimiter_def, fibRank_eq_maxZeckIndex_add_one]
  omega

private theorem isZeckendorfSupport_carrylessPair_bands (x y : ℕ) :
    IsZeckendorfSupport
      ((zeckendorfSupport x).image (2 * ·) ∪
        (zeckendorfSupport y).image (fun f ↦ delimiter x + 2 * f - 1)) := by
  rw [isZeckendorfSupport_iff]
  constructor
  · intro k hk
    rcases Finset.mem_union.mp hk with hE | hO
    · rcases Finset.mem_image.mp hE with ⟨e, he, rfl⟩
      have := two_le_of_mem_zeckendorfSupport he
      omega
    · rcases Finset.mem_image.mp hO with ⟨f, hf, rfl⟩
      have := two_le_of_mem_zeckendorfSupport hf
      omega
  · intro a ha b hb hab
    rcases Finset.mem_union.mp ha with haE | haO <;> rcases Finset.mem_union.mp hb with hbE | hbO
    · rcases Finset.mem_image.mp haE with ⟨e₁, _, rfl⟩
      rcases Finset.mem_image.mp hbE with ⟨e₂, _, rfl⟩
      omega
    · have := evenBand_add_five_le_oddBand haE hbO
      omega
    · have := evenBand_add_five_le_oddBand hbE haO
      omega
    · rcases Finset.mem_image.mp haO with ⟨f₁, hf₁, rfl⟩
      rcases Finset.mem_image.mp hbO with ⟨f₂, hf₂, rfl⟩
      have h1 := two_le_of_mem_zeckendorfSupport hf₁
      have h2 := two_le_of_mem_zeckendorfSupport hf₂
      omega

/-- The Zeckendorf support of `carrylessPair x y` is the disjoint union of the doubled even band
from `Z(x)` and the shifted odd band from `Z(y)`. -/
theorem zeckendorfSupport_carrylessPair (x y : ℕ) :
    zeckendorfSupport (carrylessPair x y) =
      (zeckendorfSupport x).image (2 * ·) ∪
        (zeckendorfSupport y).image (fun f ↦ delimiter x + 2 * f - 1) := by
  set E := (zeckendorfSupport x).image (2 * ·)
  set O := (zeckendorfSupport y).image (fun f ↦ delimiter x + 2 * f - 1)
  have hdisj : Disjoint E O := by
    rw [Finset.disjoint_left]
    intro a haE haO
    have := evenBand_add_five_le_oddBand haE haO
    omega
  have hsumE : ∑ k ∈ E, Nat.fib k = ∑ e ∈ zeckendorfSupport x, Nat.fib (2 * e) := by
    rw [Finset.sum_image]
    intro e₁ _ e₂ _ h
    dsimp only at h
    omega
  have hsumO :
      ∑ k ∈ O, Nat.fib k = ∑ f ∈ zeckendorfSupport y, Nat.fib (delimiter x + 2 * f - 1) := by
    rw [Finset.sum_image]
    intro f₁ hf₁ f₂ hf₂ h
    dsimp only at h
    have h1 := two_le_of_mem_zeckendorfSupport hf₁
    have h2 := two_le_of_mem_zeckendorfSupport hf₂
    omega
  have hpair : carrylessPair x y = ∑ k ∈ E ∪ O, Nat.fib k := by
    rw [Finset.sum_union hdisj, hsumE, hsumO, carrylessPair_def]
  rw [hpair]
  exact zeckendorfSupport_sum_fib (isZeckendorfSupport_carrylessPair_bands x y)

private theorem filter_even_zeckendorfSupport_carrylessPair (x y : ℕ) :
    (zeckendorfSupport (carrylessPair x y)).filter (fun n ↦ n % 2 = 0) =
      (zeckendorfSupport x).image (2 * ·) := by
  rw [zeckendorfSupport_carrylessPair]
  ext k
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨⟨e, he, rfl⟩ | ⟨f, hf, rfl⟩, hmod⟩
    · exact ⟨e, he, rfl⟩
    · have hf2 := two_le_of_mem_zeckendorfSupport hf
      rw [delimiter_def] at hmod
      omega
  · rintro ⟨e, he, rfl⟩
    exact ⟨Or.inl ⟨e, he, rfl⟩, by omega⟩

private theorem filter_odd_zeckendorfSupport_carrylessPair (x y : ℕ) :
    (zeckendorfSupport (carrylessPair x y)).filter (fun n ↦ n % 2 = 1) =
      (zeckendorfSupport y).image (fun f ↦ delimiter x + 2 * f - 1) := by
  rw [zeckendorfSupport_carrylessPair]
  ext k
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨⟨e, _, rfl⟩ | ⟨f, hf, rfl⟩, hmod⟩
    · omega
    · exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    have hf2 := two_le_of_mem_zeckendorfSupport hf
    refine ⟨Or.inr ⟨f, hf, rfl⟩, ?_⟩
    rw [delimiter_def]
    omega

/-- Rosko's carryless pairing is injective on `ℕ × ℕ`. -/
theorem carrylessPair_injective : Function.Injective (Function.uncurry carrylessPair) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  dsimp only [Function.uncurry] at h
  have hE : (zeckendorfSupport x₁).image (2 * ·) = (zeckendorfSupport x₂).image (2 * ·) := by
    rw [← filter_even_zeckendorfSupport_carrylessPair x₁ y₁,
      ← filter_even_zeckendorfSupport_carrylessPair x₂ y₂, h]
  have hxZ : zeckendorfSupport x₁ = zeckendorfSupport x₂ :=
    Finset.image_injective (fun a b hab ↦ by omega) hE
  have hx : x₁ = x₂ := by
    rw [← sum_fib_zeckendorfSupport x₁, ← sum_fib_zeckendorfSupport x₂, hxZ]
  subst hx
  have hO :
      (zeckendorfSupport y₁).image (fun f ↦ delimiter x₁ + 2 * f - 1) =
        (zeckendorfSupport y₂).image (fun f ↦ delimiter x₁ + 2 * f - 1) := by
    rw [← filter_odd_zeckendorfSupport_carrylessPair x₁ y₁,
      ← filter_odd_zeckendorfSupport_carrylessPair x₁ y₂, h]
  have hyZ : zeckendorfSupport y₁ = zeckendorfSupport y₂ := by
    have hinj :
        Set.InjOn (fun f ↦ delimiter x₁ + 2 * f - 1)
          (zeckendorfSupport y₁ ∪ zeckendorfSupport y₂ : Set ℕ) := by
      intro f₁ hf₁ f₂ hf₂ heq
      have h1 : 2 ≤ f₁ := by
        rcases hf₁ with h' | h' <;> exact two_le_of_mem_zeckendorfSupport h'
      have h2 : 2 ≤ f₂ := by
        rcases hf₂ with h' | h' <;> exact two_le_of_mem_zeckendorfSupport h'
      dsimp only at heq
      omega
    ext f
    constructor <;> intro hf
    · have hmem :
          delimiter x₁ + 2 * f - 1 ∈
            (zeckendorfSupport y₂).image (fun g ↦ delimiter x₁ + 2 * g - 1) := by
        rw [← hO]
        exact Finset.mem_image_of_mem _ hf
      rcases Finset.mem_image.mp hmem with ⟨g, hg, heq⟩
      have := hinj (Or.inr hg) (Or.inl hf) heq
      rwa [← this]
    · have hmem :
          delimiter x₁ + 2 * f - 1 ∈
            (zeckendorfSupport y₁).image (fun g ↦ delimiter x₁ + 2 * g - 1) := by
        rw [hO]
        exact Finset.mem_image_of_mem _ hf
      rcases Finset.mem_image.mp hmem with ⟨g, hg, heq⟩
      have := hinj (Or.inl hg) (Or.inr hf) heq
      rwa [← this]
  have hy : y₁ = y₂ := by
    rw [← sum_fib_zeckendorfSupport y₁, ← sum_fib_zeckendorfSupport y₂, hyZ]
  rw [hy]

/-- Whenever `y > 0`, `carrylessPair x y` is strictly positive. -/
theorem carrylessPair_pos_of_pos_right {x y : ℕ} (hy : 0 < y) : 0 < carrylessPair x y := by
  rw [← zeckendorfSupport_nonempty_iff, zeckendorfSupport_carrylessPair]
  rcases zeckendorfSupport_nonempty_iff.mpr hy with ⟨f, hf⟩
  exact ⟨delimiter x + 2 * f - 1,
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf)⟩

/-- Exact maximum Zeckendorf index identity `R(π(x, y)) = B(x) + 2 R(y) - 1` for `y > 0`. -/
theorem maxZeckIndex_carrylessPair {x y : ℕ} (hy : 0 < y) :
    maxZeckIndex (carrylessPair x y) = delimiter x + 2 * maxZeckIndex y - 1 := by
  have hpos : 0 < carrylessPair x y := carrylessPair_pos_of_pos_right hy
  have hRy_mem : maxZeckIndex y ∈ zeckendorfSupport y := by
    rw [maxZeckIndex_eq_max'_zeckendorfSupport hy]
    exact Finset.max'_mem _ _
  have hRy_ge : 2 ≤ maxZeckIndex y := two_le_maxZeckIndex hy
  rw [maxZeckIndex_eq_max'_zeckendorfSupport hpos]
  apply le_antisymm
  · rw [Finset.max'_le_iff]
    intro k hk
    rw [zeckendorfSupport_carrylessPair] at hk
    rcases Finset.mem_union.mp hk with hE | hO
    · have hmemO :
          delimiter x + 2 * maxZeckIndex y - 1 ∈
            (zeckendorfSupport y).image (fun f ↦ delimiter x + 2 * f - 1) :=
        Finset.mem_image_of_mem _ hRy_mem
      have := evenBand_add_five_le_oddBand hE hmemO
      omega
    · rcases Finset.mem_image.mp hO with ⟨f, hf, rfl⟩
      have hf_le : f ≤ maxZeckIndex y := le_maxZeckIndex_of_mem_zeckendorfSupport hf
      omega
  · apply Finset.le_max'
    rw [zeckendorfSupport_carrylessPair]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hRy_mem)

/-! ### Right-Nested Sequence Encoding and Recurrence Bounds -/

/-- Right-nested sequence encoding using Rosko's binary pairing: `rightNest [a] = a` and
`rightNest (a :: b :: rest) = carrylessPair a (rightNest (b :: rest))` (with `rightNest [] = 0`). -/
def rightNest : List ℕ → ℕ
  | [] => 0
  | [a] => a
  | a :: b :: rest => carrylessPair a (rightNest (b :: rest))

/-- Right-nesting the empty list yields `0`. -/
@[simp]
theorem rightNest_nil : rightNest [] = 0 := by
  rfl

/-- Right-nesting a singleton list returns its sole entry. -/
@[simp]
theorem rightNest_singleton (a : ℕ) : rightNest [a] = a := by
  rfl

/-- Right-nesting a list of length at least `2` applies `carrylessPair` to the head and the
right-nested tail. -/
@[simp]
theorem rightNest_cons_cons (a b : ℕ) (rest : List ℕ) :
    rightNest (a :: b :: rest) = carrylessPair a (rightNest (b :: rest)) := by
  rfl

/-- Right-nesting any nonempty list of positive natural numbers yields a positive natural
number. -/
theorem rightNest_pos {s : List ℕ} (hne : s ≠ []) (hpos : ∀ a ∈ s, 0 < a) :
    0 < rightNest s := by
  induction s with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil =>
      rw [rightNest_singleton]
      exact hpos a List.mem_cons_self
    | cons b rest =>
      rw [rightNest_cons_cons]
      refine carrylessPair_pos_of_pos_right (ih (List.cons_ne_nil b rest) ?_)
      intro x hx
      exact hpos x (List.mem_cons_of_mem a hx)

/-- One-step recurrence for the maximum Zeckendorf index of a right-nested positive sequence. -/
theorem maxZeckIndex_rightNest_cons {a : ℕ} {s : List ℕ} (hne : s ≠ [])
    (hpos : ∀ x ∈ s, 0 < x) :
    maxZeckIndex (rightNest (a :: s)) = delimiter a + 2 * maxZeckIndex (rightNest s) - 1 := by
  cases s with
  | nil => exact absurd rfl hne
  | cons b rest =>
    rw [rightNest_cons_cons]
    exact maxZeckIndex_carrylessPair (rightNest_pos (List.cons_ne_nil b rest) hpos)

/-- Minimum delimiter `b_min = 2 * min {r(a) : a ∈ {1, ..., k}} = 2 * r(1)` over shifted codes. -/
def bMin : ℕ :=
  2 * fibRank 1

/-- Definitional equation for `bMin`. -/
theorem bMin_def : bMin = 2 * fibRank 1 := by
  rfl

private theorem fibRank_one : fibRank 1 = 3 := by
  have hspec := fibRank_spec 1
  have hge : 3 ≤ fibRank 1 := three_le_fibRank (by omega)
  by_contra hne
  have hlt : 3 < fibRank 1 := by omega
  have hle : Nat.fib 3 ≤ 1 := hspec.2 3 hlt
  have hfib3 : Nat.fib 3 = 2 := by rfl
  omega

/-- The minimum delimiter `bMin` equals `6`. -/
theorem bMin_eq_six : bMin = 6 := by
  rw [bMin_def, fibRank_one]

/-- `bMin` equals the minimum of `2 * r(a)` over `a ∈ {1, ..., k}` for every `k ≥ 1`. -/
theorem bMin_eq_min' {k : ℕ} (hk : 1 ≤ k) :
    bMin =
      ((Finset.Icc 1 k).image (fun a ↦ 2 * fibRank a)).min'
        (Finset.Nonempty.image (Finset.nonempty_Icc.mpr hk) _) := by
  apply le_antisymm
  · rw [Finset.le_min'_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
    rw [Finset.mem_Icc] at ha
    rw [bMin_def]
    exact Nat.mul_le_mul_left 2 (fibRank_mono ha.1)
  · apply Finset.min'_le
    rw [bMin_def]
    exact Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩)

/-- Maximum delimiter `b_max(k) = 2 * max {r(a) : a ∈ {1, ..., k}} = 2 * r(k)` over shifted
codes in `{1, ..., k}`. -/
def bMax (k : ℕ) : ℕ :=
  2 * fibRank k

/-- Definitional equation for `bMax`. -/
theorem bMax_def (k : ℕ) : bMax k = 2 * fibRank k := by
  rfl

/-- `bMax k` equals the maximum of `2 * r(a)` over `a ∈ {1, ..., k}` for every `k ≥ 1`. -/
theorem bMax_eq_max' {k : ℕ} (hk : 1 ≤ k) :
    bMax k =
      ((Finset.Icc 1 k).image (fun a ↦ 2 * fibRank a)).max'
        (Finset.Nonempty.image (Finset.nonempty_Icc.mpr hk) _) := by
  apply le_antisymm
  · apply Finset.le_max'
    rw [bMax_def]
    exact Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)
  · rw [Finset.max'_le_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
    rw [Finset.mem_Icc] at ha
    rw [bMax_def]
    exact Nat.mul_le_mul_left 2 (fibRank_mono ha.2)

private theorem bMin_le_delimiter {a : ℕ} (ha : 1 ≤ a) : bMin ≤ delimiter a := by
  rw [bMin_def, delimiter_def]
  exact Nat.mul_le_mul_left 2 (fibRank_mono ha)

private theorem delimiter_le_bMax {a k : ℕ} (hak : a ≤ k) : delimiter a ≤ bMax k := by
  rw [delimiter_def, bMax_def]
  exact Nat.mul_le_mul_left 2 (fibRank_mono hak)

/-- Two-sided one-step recurrence inequality for `maxZeckIndex (rightNest (a :: s))` when
`a ∈ {1, ..., k}` and `s` is a nonempty list of positive symbol codes. -/
theorem rightNest_maxZeckIndex_step {k a : ℕ} {s : List ℕ} (ha : a ∈ Finset.Icc 1 k)
    (hne : s ≠ []) (hpos : ∀ x ∈ s, 0 < x) :
    2 * maxZeckIndex (rightNest s) + bMin - 1 ≤ maxZeckIndex (rightNest (a :: s)) ∧
      maxZeckIndex (rightNest (a :: s)) ≤ 2 * maxZeckIndex (rightNest s) + bMax k - 1 := by
  rw [Finset.mem_Icc] at ha
  rw [maxZeckIndex_rightNest_cons hne hpos]
  have hlo : bMin ≤ delimiter a := bMin_le_delimiter ha.1
  have hhi : delimiter a ≤ bMax k := delimiter_le_bMax ha.2
  have hb6 : bMin = 6 := bMin_eq_six
  omega

/-- Closed-form solution of the linear recurrence `u (j + 1) = 2 * u j + C`:
`u j + C = (u 0 + C) * 2 ^ j` for all `j`. -/
theorem linear_recurrence_two_add {u : ℕ → ℕ} {C : ℕ}
    (h : ∀ j, u (j + 1) = 2 * u j + C) (j : ℕ) :
    u j + C = (u 0 + C) * 2 ^ j := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [h n]
    calc
      2 * u n + C + C = 2 * (u n + C) := by ring
      _ = 2 * ((u 0 + C) * 2 ^ n) := by rw [ih]
      _ = (u 0 + C) * 2 ^ (n + 1) := by ring

/-- Closed-form lower and upper bounds on `maxZeckIndex (rightNest s)` for any length-`m`
(`m ≥ 1`) sequence `s` with entries in `{1, ..., k}`. -/
theorem rightNest_maxZeckIndex_bounds {k m : ℕ} {s : List ℕ} (hm : 1 ≤ m)
    (hlen : s.length = m) (hmem : ∀ a ∈ s, 1 ≤ a ∧ a ≤ k) :
    (2 + (bMin - 1)) * 2 ^ (m - 1) - (bMin - 1) ≤ maxZeckIndex (rightNest s) ∧
      maxZeckIndex (rightNest s) ≤
        (maxZeckIndex k + (bMax k - 1)) * 2 ^ (m - 1) - (bMax k - 1) := by
  induction s generalizing m with
  | nil =>
    simp at hlen
    omega
  | cons a t ih =>
    cases t with
    | nil =>
      have hm1 : m = 1 := by simpa using hlen.symm
      subst hm1
      have ha := hmem a List.mem_cons_self
      have hge2 : 2 ≤ maxZeckIndex a := two_le_maxZeckIndex (by omega)
      have hlek : maxZeckIndex a ≤ maxZeckIndex k := maxZeckIndex_mono ha.2
      simp only [Nat.sub_self, pow_zero, mul_one, rightNest_singleton]
      omega
    | cons b rest =>
      have ht_len : (b :: rest).length = m - 1 := by
        simp only [List.length_cons] at hlen ⊢
        omega
      have ht_ge1 : 1 ≤ m - 1 := by
        simp only [List.length_cons] at hlen
        omega
      have ht_mem : ∀ x ∈ b :: rest, 1 ≤ x ∧ x ≤ k := fun x hx ↦
        hmem x (List.mem_cons_of_mem a hx)
      have ⟨ih_lo, ih_hi⟩ := ih ht_ge1 ht_len ht_mem
      have ha := hmem a List.mem_cons_self
      have hstep :=
        rightNest_maxZeckIndex_step (Finset.mem_Icc.mpr ha) (List.cons_ne_nil b rest)
          (fun x hx ↦ by have := ht_mem x hx; omega)
      have hb6 : bMin = 6 := bMin_eq_six
      have hbk : 6 ≤ bMax k := by
        have h1 : bMin ≤ delimiter a := bMin_le_delimiter ha.1
        have h2 : delimiter a ≤ bMax k := delimiter_le_bMax ha.2
        omega
      have hpow : 2 ^ (m - 1) = 2 * 2 ^ (m - 1 - 1) := by
        have hsub : m - 1 = (m - 1 - 1) + 1 := by omega
        conv_lhs => rw [hsub, pow_succ']
      constructor
      · have h1 :
            (2 + (bMin - 1)) * 2 ^ (m - 1 - 1) ≤
              maxZeckIndex (rightNest (b :: rest)) + (bMin - 1) := by
          omega
        have h2 :
            (2 + (bMin - 1)) * 2 ^ (m - 1) ≤
              2 * maxZeckIndex (rightNest (b :: rest)) + 2 * (bMin - 1) := by
          rw [hpow]
          nlinarith
        omega
      · have hpow_pos : 1 ≤ 2 ^ (m - 1 - 1) := Nat.one_le_pow _ _ (by omega)
        have h1 :
            maxZeckIndex (rightNest (b :: rest)) + (bMax k - 1) ≤
              (maxZeckIndex k + (bMax k - 1)) * 2 ^ (m - 1 - 1) := by
          have hge : bMax k - 1 ≤ (maxZeckIndex k + (bMax k - 1)) * 2 ^ (m - 1 - 1) :=
            le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_right _ hpow_pos)
          omega
        have h2 :
            2 * maxZeckIndex (rightNest (b :: rest)) + 2 * (bMax k - 1) ≤
              (maxZeckIndex k + (bMax k - 1)) * 2 ^ (m - 1) := by
          rw [hpow]
          nlinarith
        omega

/-! ### Worst-Case Exponential Digit Growth (`prop:blowup`) -/

/-- The finite set of all length-`m` strings over the shifted symbol alphabet `{1, ..., k}`. -/
def shiftedStrings (k m : ℕ) : Finset (List ℕ) :=
  (Finset.univ : Finset (Fin m → Fin k)).image (fun f ↦ List.ofFn (fun i ↦ (f i).val + 1))

/-- Definitional equation for `shiftedStrings`. -/
theorem shiftedStrings_def (k m : ℕ) :
    shiftedStrings k m =
      (Finset.univ : Finset (Fin m → Fin k)).image
        (fun f ↦ List.ofFn (fun i ↦ (f i).val + 1)) := by
  rfl

/-- Membership characterization of `shiftedStrings k m`: lists of length `m` with entries in
`{1, ..., k}`. -/
theorem mem_shiftedStrings_iff {k m : ℕ} {s : List ℕ} :
    s ∈ shiftedStrings k m ↔ s.length = m ∧ ∀ a ∈ s, 1 ≤ a ∧ a ≤ k := by
  rw [shiftedStrings_def, Finset.mem_image]
  constructor
  · rintro ⟨f, _, rfl⟩
    refine ⟨List.length_ofFn, ?_⟩
    intro a ha
    rw [List.mem_ofFn] at ha
    rcases ha with ⟨i, rfl⟩
    exact ⟨Nat.succ_pos _, (f i).isLt⟩
  · rintro ⟨hlen, hmem⟩
    refine ⟨fun i ↦ ⟨s[i.val]'(by omega) - 1, ?_⟩, Finset.mem_univ _, ?_⟩
    · have h := hmem (s[i.val]'(by omega)) (List.getElem_mem _)
      omega
    · apply List.ext_getElem
      · simp [hlen]
      · intro i h₁ h₂
        simp only [List.getElem_ofFn]
        have h := hmem (s[i]'h₂) (List.getElem_mem h₂)
        omega

/-- For `k ≥ 1`, the set of shifted length-`m` strings is nonempty. -/
theorem shiftedStrings_nonempty {k m : ℕ} (hk : 1 ≤ k) :
    (shiftedStrings k m).Nonempty := by
  refine ⟨List.ofFn (fun _ : Fin m ↦ 1), ?_⟩
  rw [mem_shiftedStrings_iff]
  refine ⟨List.length_ofFn, ?_⟩
  intro a ha
  rw [List.mem_ofFn] at ha
  rcases ha with ⟨_, rfl⟩
  exact ⟨le_rfl, hk⟩

/-- Worst-case base-10 digit count of `rightNest` over all length-`m` strings from
`{1, ..., k}`. -/
def rightNestWorstCaseDigits (k m : ℕ) : ℕ :=
  (shiftedStrings k m).sup (fun s ↦ decimalDigits (rightNest s))

/-- Definitional equation for `rightNestWorstCaseDigits`. -/
theorem rightNestWorstCaseDigits_def (k m : ℕ) :
    rightNestWorstCaseDigits k m =
      (shiftedStrings k m).sup (fun s ↦ decimalDigits (rightNest s)) := by
  rfl

private theorem logb_ten_goldenRatio_pos : 0 < Real.logb 10 Real.goldenRatio :=
  Real.logb_pos (by norm_num) Real.one_lt_goldenRatio

/-- Uniform two-sided decimal-digit bounds for every length-`m` (`m ≥ 2`) shifted string encoded
via right-nested carryless pairing. -/
theorem decimalDigits_rightNest_bounds {k m : ℕ} {s : List ℕ} (hm : 2 ≤ m)
    (hs : s ∈ shiftedStrings k m) :
    ((7 * 2 ^ (m - 1) - 7 : ℕ) : ℝ) * Real.logb 10 Real.goldenRatio <
        (decimalDigits (rightNest s) : ℝ) ∧
      (decimalDigits (rightNest s) : ℝ) ≤
        ((maxZeckIndex k + bMax k - 1) * 2 ^ (m - 1) : ℝ) * Real.logb 10 Real.goldenRatio + 1 := by
  rcases mem_shiftedStrings_iff.mp hs with ⟨hlen, hmem⟩
  have hne : s ≠ [] := by
    intro hnil
    rw [hnil] at hlen
    simp at hlen
    omega
  have hpos : 0 < rightNest s := rightNest_pos hne (fun a ha ↦ by have := hmem a ha; omega)
  have hM_ge2 : 2 ≤ maxZeckIndex (rightNest s) := two_le_maxZeckIndex hpos
  have hfib_lo : Nat.fib (maxZeckIndex (rightNest s)) ≤ rightNest s := by
    rw [maxZeckIndex_eq_max'_zeckendorfSupport hpos]
    exact fib_max'_zeckendorfSupport_le hpos
  have hfib_hi : rightNest s < Nat.fib (maxZeckIndex (rightNest s) + 1) := by
    rw [maxZeckIndex_eq_max'_zeckendorfSupport hpos]
    exact lt_fib_succ_max'_zeckendorfSupport hpos
  have ⟨hd_lo, hd_hi⟩ := decimalDigits_bounds_of_fib_le_lt hM_ge2 hfib_lo hfib_hi
  have ⟨hM_lo, hM_hi⟩ := rightNest_maxZeckIndex_bounds (by omega) hlen hmem
  have hb6 : bMin = 6 := bMin_eq_six
  have hlog_pos : 0 < Real.logb 10 Real.goldenRatio := logb_ten_goldenRatio_pos
  constructor
  · have hnat : 7 * 2 ^ (m - 1) - 7 ≤ maxZeckIndex (rightNest s) - 2 := by
      rw [hb6] at hM_lo
      omega
    have hcast :
        ((7 * 2 ^ (m - 1) - 7 : ℕ) : ℝ) ≤ ((maxZeckIndex (rightNest s) - 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hmul :
        ((7 * 2 ^ (m - 1) - 7 : ℕ) : ℝ) * Real.logb 10 Real.goldenRatio ≤
          ((maxZeckIndex (rightNest s) - 2 : ℕ) : ℝ) * Real.logb 10 Real.goldenRatio :=
      mul_le_mul_of_nonneg_right hcast (le_of_lt hlog_pos)
    exact lt_of_le_of_lt hmul hd_lo
  · have hbk_ge1 : 1 ≤ bMax k := by
      rw [bMax_def, fibRank_def]
      omega
    have hnat : maxZeckIndex (rightNest s) ≤ (maxZeckIndex k + (bMax k - 1)) * 2 ^ (m - 1) :=
      le_trans hM_hi (Nat.sub_le _ _)
    have hcast :
        (maxZeckIndex (rightNest s) : ℝ) ≤
          ((maxZeckIndex k + bMax k - 1) * 2 ^ (m - 1) : ℝ) := by
      have h1 :
          (maxZeckIndex (rightNest s) : ℝ) ≤
            (((maxZeckIndex k + (bMax k - 1)) * 2 ^ (m - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have h2 :
          (((maxZeckIndex k + (bMax k - 1)) * 2 ^ (m - 1) : ℕ) : ℝ) =
            ((maxZeckIndex k + bMax k - 1) * 2 ^ (m - 1) : ℝ) := by
        push_cast [Nat.cast_sub hbk_ge1]
        ring
      linarith
    simp only [Nat.add_sub_cancel] at hd_hi
    have hmul :
        (maxZeckIndex (rightNest s) : ℝ) * Real.logb 10 Real.goldenRatio ≤
          ((maxZeckIndex k + bMax k - 1) * 2 ^ (m - 1) : ℝ) * Real.logb 10 Real.goldenRatio :=
      mul_le_mul_of_nonneg_right hcast (le_of_lt hlog_pos)
    linarith

/-- Exponential growth of right-nested carryless pairing (`prop:blowup`): for any alphabet size
`k ≥ 1`, the worst-case decimal digit count over shifted length-`m` strings is `Θ(2^m)`. -/
theorem rightNestWorstCaseDigits_isTheta {k : ℕ} (hk : 1 ≤ k) :
    (fun m : ℕ ↦ (rightNestWorstCaseDigits k m : ℝ)) =Θ[Filter.atTop]
      (fun m : ℕ ↦ (2 : ℝ) ^ m) := by
  have hlog_pos : 0 < Real.logb 10 Real.goldenRatio := logb_ten_goldenRatio_pos
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨((maxZeckIndex k + bMax k - 1 : ℝ) * Real.logb 10 Real.goldenRatio) / 2 + 1, ?_⟩
    refine Filter.eventually_atTop.mpr ⟨2, ?_⟩
    intro m hm
    obtain ⟨s, hs, hsup⟩ :=
      Finset.exists_mem_eq_sup (shiftedStrings k m) (shiftedStrings_nonempty hk)
        (fun s ↦ decimalDigits (rightNest s))
    have hbd := (decimalDigits_rightNest_bounds hm hs).2
    have hpow_eq : (2 : ℝ) ^ (m - 1) * 2 = (2 : ℝ) ^ m := by
      have hsub : m = (m - 1) + 1 := by omega
      conv_rhs => rw [hsub, pow_succ]
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    rw [rightNestWorstCaseDigits_def, hsup]
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    have hrew :
        ((maxZeckIndex k + bMax k - 1) * 2 ^ (m - 1) : ℝ) * Real.logb 10 Real.goldenRatio =
          (((maxZeckIndex k + bMax k - 1 : ℝ) * Real.logb 10 Real.goldenRatio) / 2) *
            (2 : ℝ) ^ m := by
      rw [← hpow_eq]
      ring
    linarith
  · rw [Asymptotics.isBigO_iff]
    refine ⟨2 / (3 * Real.logb 10 Real.goldenRatio), ?_⟩
    refine Filter.eventually_atTop.mpr ⟨2, ?_⟩
    intro m hm
    obtain ⟨s, hs, hsup⟩ :=
      Finset.exists_mem_eq_sup (shiftedStrings k m) (shiftedStrings_nonempty hk)
        (fun s ↦ decimalDigits (rightNest s))
    have hbd := (decimalDigits_rightNest_bounds hm hs).1
    have h2pow : 2 ≤ 2 ^ (m - 1) := by
      have : 2 ^ 1 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    have hnat : 3 * 2 ^ (m - 1) ≤ 7 * 2 ^ (m - 1) - 7 := by omega
    have hcast : (3 : ℝ) * (2 : ℝ) ^ (m - 1) ≤ ((7 * 2 ^ (m - 1) - 7 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hpow_eq : (2 : ℝ) ^ (m - 1) * 2 = (2 : ℝ) ^ m := by
      have hsub : m = (m - 1) + 1 := by omega
      conv_rhs => rw [hsub, pow_succ]
    have hlow :
        (3 / 2 * Real.logb 10 Real.goldenRatio) * (2 : ℝ) ^ m <
          (decimalDigits (rightNest s) : ℝ) := by
      have hmul :
          (3 : ℝ) * (2 : ℝ) ^ (m - 1) * Real.logb 10 Real.goldenRatio ≤
            ((7 * 2 ^ (m - 1) - 7 : ℕ) : ℝ) * Real.logb 10 Real.goldenRatio :=
        mul_le_mul_of_nonneg_right hcast (le_of_lt hlog_pos)
      have hrew :
          (3 / 2 * Real.logb 10 Real.goldenRatio) * (2 : ℝ) ^ m =
            (3 : ℝ) * (2 : ℝ) ^ (m - 1) * Real.logb 10 Real.goldenRatio := by
        rw [← hpow_eq]
        ring
      linarith
    rw [rightNestWorstCaseDigits_def, hsup]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hden_pos : 0 < 3 * Real.logb 10 Real.goldenRatio := by positivity
    have hle :
        (2 : ℝ) ^ m * (3 * Real.logb 10 Real.goldenRatio) ≤
          2 * (decimalDigits (rightNest s) : ℝ) := by
      linarith
    calc
      (2 : ℝ) ^ m =
          ((2 : ℝ) ^ m * (3 * Real.logb 10 Real.goldenRatio)) /
            (3 * Real.logb 10 Real.goldenRatio) := by
        field_simp [ne_of_gt hden_pos]
      _ ≤ (2 * (decimalDigits (rightNest s) : ℝ)) / (3 * Real.logb 10 Real.goldenRatio) :=
        div_le_div_of_nonneg_right hle (le_of_lt hden_pos)
      _ = 2 / (3 * Real.logb 10 Real.goldenRatio) * (decimalDigits (rightNest s) : ℝ) := by
        ring

/-! ### Concrete Symbol-Code-5 Example -/

/-- Exact carryless-pairing parameters for symbol code `5`: `r(5) = 6`, `B(5) = 12`, `R(5) = 5`. -/
theorem example_code5_params :
    fibRank 5 = 6 ∧ delimiter 5 = 12 ∧ maxZeckIndex 5 = 5 := by
  have hspec := fibRank_spec 5
  have hfib5 : Nat.fib 5 = 5 := by rfl
  have hfib6 : Nat.fib 6 = 8 := by rfl
  have hle : fibRank 5 ≤ 6 := by
    by_contra hgt
    push Not at hgt
    have := hspec.2 6 hgt
    omega
  have hge : 6 ≤ fibRank 5 := by
    by_contra hlt
    push Not at hlt
    have hmono : Nat.fib (fibRank 5) ≤ Nat.fib 5 := Nat.fib_mono (by omega)
    have hgt : 5 < Nat.fib (fibRank 5) := hspec.1
    omega
  have hr : fibRank 5 = 6 := by omega
  have hB : delimiter 5 = 12 := by
    rw [delimiter_def, hr]
  have hR : maxZeckIndex 5 = 5 := by
    have := fibRank_eq_maxZeckIndex_add_one 5
    omega
  exact ⟨hr, hB, hR⟩

/-- Exact recurrence values for right-nesting repeated symbol code `5` of lengths `2` through `5`:
`M_1 = 21`, `M_2 = 53`, `M_3 = 117`, `M_4 = 245`. -/
theorem example_code5_recurrence :
    maxZeckIndex (rightNest [5, 5]) = 21 ∧
      maxZeckIndex (rightNest [5, 5, 5]) = 53 ∧
        maxZeckIndex (rightNest [5, 5, 5, 5]) = 117 ∧
          maxZeckIndex (rightNest [5, 5, 5, 5, 5]) = 245 := by
  have ⟨_, hB5, hR5⟩ := example_code5_params
  have h1 : maxZeckIndex (rightNest [5, 5]) = 21 := by
    rw [maxZeckIndex_rightNest_cons (by simp) (by simp), rightNest_singleton, hB5, hR5]
  have h2 : maxZeckIndex (rightNest [5, 5, 5]) = 53 := by
    rw [maxZeckIndex_rightNest_cons (by simp) (by simp), hB5, h1]
  have h3 : maxZeckIndex (rightNest [5, 5, 5, 5]) = 117 := by
    rw [maxZeckIndex_rightNest_cons (by simp) (by simp), hB5, h2]
  have h4 : maxZeckIndex (rightNest [5, 5, 5, 5, 5]) = 245 := by
    rw [maxZeckIndex_rightNest_cons (by simp) (by simp), hB5, h3]
  exact ⟨h1, h2, h3, h4⟩

/-- Comparison with the block-partition encoding for length `5` and alphabet size `k = 10`:
block-partition uses maximum index `5 * 11 = 55`, strictly below `245`. -/
theorem example_code5_vs_blockPartition :
    5 * blockSize 10 = 55 ∧ 55 < maxZeckIndex (rightNest [5, 5, 5, 5, 5]) := by
  rw [blockSize_def, example_code5_recurrence.2.2.2]
  omega

end Papers.arxiv_2603_25307

end
