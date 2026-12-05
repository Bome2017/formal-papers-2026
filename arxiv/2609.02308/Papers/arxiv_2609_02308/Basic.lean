module

/- Source paper attribution (adapted work): Samuel Korsky, "Affine Copies of Three-Point Patterns
in Sets of Integers", arXiv:2609.02308 (v1, 2026), https://arxiv.org/abs/2609.02308.
Copyright © 2026 Samuel Korsky. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode); distributed without warranties
(Section 5 of CC BY 4.0). Adapted into an AI-generated Lean 4 formalization; modified from
the original LaTeX source. No endorsement by the original author is implied. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Three-Point Pattern Counts, Symmetries, Extremal Densities, and Benchmark Bounds

Formalization of Section 1 and Proposition 1.1 (`\label{prop:benchmarks}`) of Samuel Korsky,
*Affine Copies of Three-Point Patterns in Sets of Integers* (`arXiv:2609.02308v1`):

1. **Pattern copy finsets and counts**: finite sets and counts of positive-dilation copies
   (`posCopyFinset`, `posCopyCount`) and nonzero-dilation copies (`copyFinset`, `copyCount`) of
   a three-point pattern `{0, a, b}` in `A : Finset ℤ`, together with empty/singleton identities
   and the characterization of `{0, 1, 2}` (`patternSet_eq_zero_one_two_iff`).
2. **Affine symmetries and linear equation equivalences**: invariance under translation
   (`posCopyCount_translate`, `copyCount_translate`) and coprime scaling (`posCopyCount_mul_pos`,
   `copyCount_mul_ne_zero`), reflection duality (`posCopyCount_neg`, `copyCount_eq_add_reflect`),
   and equivalence with nonconstant solutions to `(b - a)X - bY + aZ = 0`
   (`copyCount_eq_card_linearSol`, `copyCount_one_three_eq_card`).
3. **Extremal counts and asymptotic densities**: `maxPosCopyCount` ($m_P^+$),
   `maxCopyCount` ($m_P$), `posCopyDensity` ($\gamma_P^+$), and `copyDensity` ($\gamma_P$),
   boundedness and realization lemmas, reflection symmetry (`posCopyDensity_reflect`), and
   quadratic-bound bridges (`posCopyDensity_le_of_quad_bound`, `copyDensity_le_of_quad_bound`).
4. **Basic order bounds and interval counts**: the middle-element order bounds
   (`posCopyCount_le_floor_sq_div_four`, `copyCount_le_two_mul_floor_sq_div_four`), exact interval
   counts on `[1, n]` (`posCopyCount_Icc_one`, `copyCount_Icc_one`), explicit linear-error
   asymptotics (`abs_posCopyCount_Icc_one_sub_le`, `posCopyCount_Icc_one_sub_isBigO`,
   `abs_copyCount_Icc_one_sub_le`, `copyCount_Icc_one_sub_isBigO`), asymptotic limits
   (`tendsto_posCopyCount_Icc_one_div_sq`, `tendsto_copyCount_Icc_one_div_sq`), benchmark windows
   (`one_div_two_mul_le_posCopyDensity`, `posCopyDensity_le_quarter`, `one_div_le_copyDensity`,
   `copyDensity_le_half`), exact values for `{0, 1, 2}` (`posCopyDensity_one_two`,
   `copyDensity_one_two`), and `1 / 3 ≤ copyDensity 1 3` (`one_third_le_copyDensity_one_three`).

## Main declarations

* Pattern finsets and counts: `span`, `span_def`, `span_empty`, `span_singleton`, `span_nonneg`,
  `sub_le_span`, `posCopyFinset`, `posCopyFinset_def`, `mem_posCopyFinset_iff`,
  `posCopyFinset_empty`, `posCopyFinset_singleton`, `posCopyCount`, `posCopyCount_def`,
  `posCopyCount_empty`, `posCopyCount_singleton`, `copyFinset`, `copyFinset_def`,
  `mem_copyFinset_iff`, `copyFinset_empty`, `copyFinset_singleton`, `copyCount`, `copyCount_def`,
  `copyCount_empty`, `copyCount_singleton`, `patternSet_eq_zero_one_two_iff`.
* Symmetries and equation equivalences: `posCopyCount_translate`, `copyCount_translate`,
  `posCopyCount_mul_pos`, `copyCount_mul_ne_zero`, `posCopyCount_neg`, `copyCount_eq_add_reflect`,
  `copyCount_eq_card_linearSol`, `copyCount_one_three_eq_card`.
* Extremal counts and densities: `maxPosCopyCount`, `maxPosCopyCount_def`, `maxPosCopyCount_zero`,
  `maxPosCopyCount_one`, `bddAbove_posCopyCount`, `posCopyCount_le_maxPosCopyCount`,
  `exists_card_eq_posCopyCount_eq_maxPosCopyCount`, `maxPosCopyCount_reflect`, `maxCopyCount`,
  `maxCopyCount_def`, `maxCopyCount_zero`, `maxCopyCount_one`, `bddAbove_copyCount`,
  `copyCount_le_maxCopyCount`, `exists_card_eq_copyCount_eq_maxCopyCount`, `posCopyDensity`,
  `posCopyDensity_def`, `isBoundedUnder_le_posCopyDensity_seq`,
  `isCoboundedUnder_le_posCopyDensity_seq`, `posCopyDensity_reflect`,
  `posCopyDensity_le_of_quad_bound`, `copyDensity`, `copyDensity_def`,
  `isBoundedUnder_le_copyDensity_seq`, `isCoboundedUnder_le_copyDensity_seq`,
  `copyDensity_le_of_quad_bound`.
* Benchmark bounds and interval counts: `posCopyCount_le_floor_sq_div_four`,
  `posCopyCount_le_real_sq_div_four`, `posCopyCount_le_nat_sq_div_four`,
  `copyCount_le_two_mul_floor_sq_div_four`, `copyCount_le_real_sq_div_two`,
  `copyCount_le_two_mul_nat_sq_div_four`, `posCopyCount_Icc_one`, `posCopyCount_Icc_one_real`,
  `copyCount_Icc_one`, `copyCount_Icc_one_real`, `abs_posCopyCount_Icc_one_sub_le`,
  `posCopyCount_Icc_one_sub_isBigO`, `abs_copyCount_Icc_one_sub_le`, `copyCount_Icc_one_sub_isBigO`,
  `tendsto_posCopyCount_Icc_one_div_sq`, `tendsto_copyCount_Icc_one_div_sq`,
  `one_div_two_mul_le_posCopyDensity`, `posCopyDensity_le_quarter`, `one_div_le_copyDensity`,
  `copyDensity_le_half`, `posCopyDensity_one_two`, `copyDensity_one_two`,
  `one_third_le_copyDensity_one_three`.

## Source correspondence

Anchored to `_0,1,3__Shifts.tex` (lines 70–325):
* `\label{eq:def-MP-plus}`, `\label{eq:def-MP}`: `posCopyFinset`, `posCopyCount`, `copyFinset`,
  `copyCount`.
* `\label{eq:reflection-relations}`: `posCopyCount_neg`, `copyCount_eq_add_reflect`,
  `posCopyDensity_reflect`.
* Section 1 (`m_P^+`, `m_P`, `\gamma_P^+`, `\gamma_P`): `maxPosCopyCount`, `maxCopyCount`,
  `posCopyDensity`, `copyDensity`.
* `\label{prop:benchmarks}`, `\label{eq:naive-upper-plus}`, `\label{eq:naive-upper}`,
  `\label{eq:interval-general-plus}`, `\label{eq:interval-general}`:
  `posCopyCount_le_floor_sq_div_four`, `copyCount_le_two_mul_floor_sq_div_four`,
  `posCopyCount_Icc_one`, `copyCount_Icc_one`, `abs_posCopyCount_Icc_one_sub_le`,
  `posCopyCount_Icc_one_sub_isBigO`, `abs_copyCount_Icc_one_sub_le`,
  `copyCount_Icc_one_sub_isBigO`.
* `\label{eq:general-pattern-equation}`, `\label{eq:main-equation-intro}`:
  `copyCount_eq_card_linearSol`, `copyCount_one_three_eq_card`.
* `\label{eq:benchmark-window-plus}`, `\label{eq:benchmark-window}`,
  `\label{eq:interval-count-plus}`, `\label{eq:interval-count}`, `\label{eq:013-window}`:
  `tendsto_posCopyCount_Icc_one_div_sq`, `tendsto_copyCount_Icc_one_div_sq`,
  `one_div_two_mul_le_posCopyDensity`, `posCopyDensity_le_quarter`, `one_div_le_copyDensity`,
  `copyDensity_le_half`, `posCopyDensity_one_two`, `copyDensity_one_two`,
  `one_third_le_copyDensity_one_three`.
-/

@[expose] public section

namespace Papers.arxiv_2609_02308

open Filter Finset
open scoped Topology

/-! ### 1. Pattern copy finsets and counts -/

section CopyFinsets

/-- Diameter `max' - min'` of a finite set of integers, returning `0` on the empty set. -/
def span (A : Finset ℤ) : ℤ :=
  if h : A.Nonempty then A.max' h - A.min' h else 0

/-- Definitional unfolding of `span`. -/
theorem span_def (A : Finset ℤ) :
    span A = if h : A.Nonempty then A.max' h - A.min' h else 0 := rfl

/-- The diameter of the empty set is `0`. -/
@[simp]
theorem span_empty : span ∅ = 0 := by
  simp [span_def]

/-- The diameter of a singleton set `{x}` is `0`. -/
@[simp]
theorem span_singleton (x : ℤ) : span {x} = 0 := by
  simp [span_def]

/-- The diameter `span A` is always nonnegative. -/
theorem span_nonneg (A : Finset ℤ) : 0 ≤ span A := by
  rw [span_def]
  split_ifs with h
  · exact sub_nonneg.mpr (A.min'_le _ (A.max'_mem h))
  · exact le_rfl

/-- Any difference `y - x` of elements `x, y ∈ A` is bounded above by `span A`. -/
theorem sub_le_span {A : Finset ℤ} {x y : ℤ} (hx : x ∈ A) (hy : y ∈ A) : y - x ≤ span A := by
  have hA : A.Nonempty := ⟨x, hx⟩
  rw [span_def]
  split_ifs
  exact sub_le_sub (A.le_max' y hy) (A.min'_le x hx)

/-- Finite set of positive-dilation copies `(x, d)` with `d > 0` and
`x, x + a * d, x + b * d ∈ A`. -/
def posCopyFinset (a b : ℕ) (A : Finset ℤ) : Finset (ℤ × ℤ) :=
  (A ×ˢ Finset.Icc 1 (span A + 1)).filter fun p ↦
    p.1 + (a : ℤ) * p.2 ∈ A ∧ p.1 + (b : ℤ) * p.2 ∈ A

/-- Definitional unfolding of `posCopyFinset`. -/
theorem posCopyFinset_def (a b : ℕ) (A : Finset ℤ) :
    posCopyFinset a b A =
      (A ×ˢ Finset.Icc 1 (span A + 1)).filter fun p ↦
        p.1 + (a : ℤ) * p.2 ∈ A ∧ p.1 + (b : ℤ) * p.2 ∈ A := rfl

/-- Membership characterization for `posCopyFinset` when `0 < b`. -/
@[simp, grind =]
theorem mem_posCopyFinset_iff {a b : ℕ} (hb : 0 < b) {A : Finset ℤ} {x d : ℤ} :
    (x, d) ∈ posCopyFinset a b A ↔
      0 < d ∧ x ∈ A ∧ x + (a : ℤ) * d ∈ A ∧ x + (b : ℤ) * d ∈ A := by
  simp only [posCopyFinset_def, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨hx, hd1, _⟩, ha_mem, hb_mem⟩
    exact ⟨by omega, hx, ha_mem, hb_mem⟩
  · rintro ⟨hd, hx, ha_mem, hb_mem⟩
    have hbd : d ≤ (b : ℤ) * d := by nlinarith
    have hspan : (b : ℤ) * d ≤ span A := by linarith [sub_le_span hx hb_mem]
    exact ⟨⟨hx, by omega, by omega⟩, ha_mem, hb_mem⟩

/-- The empty set contains no positive-dilation pattern copies. -/
@[simp]
theorem posCopyFinset_empty (a b : ℕ) : posCopyFinset a b ∅ = ∅ := by
  simp [posCopyFinset_def]

/-- A singleton set `{x}` contains no positive-dilation pattern copies when `0 < b`. -/
@[simp]
theorem posCopyFinset_singleton {a b : ℕ} (hb : 0 < b) (x : ℤ) : posCopyFinset a b {x} = ∅ := by
  ext ⟨y, d⟩
  simp only [mem_posCopyFinset_iff hb, mem_singleton, notMem_empty, iff_false, not_and]
  intro hd hy _ hxb
  subst hy
  have hb0 : (b : ℤ) * d = 0 := by linarith
  rcases mul_eq_zero.mp hb0 with h | h <;> omega

/-- Number `M_P^+(A)` of positive-dilation copies `(x, d)` of `{0, a, b}` in `A`. -/
def posCopyCount (a b : ℕ) (A : Finset ℤ) : ℕ :=
  (posCopyFinset a b A).card

/-- Definitional unfolding of `posCopyCount`. -/
theorem posCopyCount_def (a b : ℕ) (A : Finset ℤ) :
    posCopyCount a b A = (posCopyFinset a b A).card := rfl

/-- The positive-dilation copy count of the empty set is `0`. -/
@[simp]
theorem posCopyCount_empty (a b : ℕ) : posCopyCount a b ∅ = 0 := by
  simp [posCopyCount_def]

/-- The positive-dilation copy count of a singleton `{x}` is `0` when `0 < b`. -/
@[simp]
theorem posCopyCount_singleton {a b : ℕ} (hb : 0 < b) (x : ℤ) : posCopyCount a b {x} = 0 := by
  simp [posCopyCount_def, posCopyFinset_singleton hb]

/-- Finite set of nonzero-dilation copies `(x, d)` with `d ≠ 0` and
`x, x + a * d, x + b * d ∈ A`. -/
def copyFinset (a b : ℕ) (A : Finset ℤ) : Finset (ℤ × ℤ) :=
  (A ×ˢ (Finset.Icc (-(span A + 1)) (span A + 1)).erase 0).filter fun p ↦
    p.1 + (a : ℤ) * p.2 ∈ A ∧ p.1 + (b : ℤ) * p.2 ∈ A

/-- Definitional unfolding of `copyFinset`. -/
theorem copyFinset_def (a b : ℕ) (A : Finset ℤ) :
    copyFinset a b A =
      (A ×ˢ (Finset.Icc (-(span A + 1)) (span A + 1)).erase 0).filter fun p ↦
        p.1 + (a : ℤ) * p.2 ∈ A ∧ p.1 + (b : ℤ) * p.2 ∈ A := rfl

/-- Membership characterization for `copyFinset` when `0 < b`. -/
@[simp, grind =]
theorem mem_copyFinset_iff {a b : ℕ} (hb : 0 < b) {A : Finset ℤ} {x d : ℤ} :
    (x, d) ∈ copyFinset a b A ↔
      d ≠ 0 ∧ x ∈ A ∧ x + (a : ℤ) * d ∈ A ∧ x + (b : ℤ) * d ∈ A := by
  simp only [copyFinset_def, mem_filter, mem_product, mem_erase, mem_Icc]
  constructor
  · rintro ⟨⟨hx, hd0, _⟩, ha_mem, hb_mem⟩
    exact ⟨hd0, hx, ha_mem, hb_mem⟩
  · rintro ⟨hd0, hx, ha_mem, hb_mem⟩
    have hupper : (b : ℤ) * d ≤ span A := by linarith [sub_le_span hx hb_mem]
    have hlower : -span A ≤ (b : ℤ) * d := by linarith [sub_le_span hb_mem hx]
    have hbound : -(span A + 1) ≤ d ∧ d ≤ span A + 1 := by
      rcases lt_or_gt_of_ne hd0 with hd_neg | hd_pos
      · have hbd : (b : ℤ) * d ≤ d := by nlinarith
        omega
      · have hbd : d ≤ (b : ℤ) * d := by nlinarith
        omega
    exact ⟨⟨hx, hd0, hbound⟩, ha_mem, hb_mem⟩

/-- The empty set contains no nonzero-dilation pattern copies. -/
@[simp]
theorem copyFinset_empty (a b : ℕ) : copyFinset a b ∅ = ∅ := by
  simp [copyFinset_def]

/-- A singleton set `{x}` contains no nonzero-dilation pattern copies when `0 < b`. -/
@[simp]
theorem copyFinset_singleton {a b : ℕ} (hb : 0 < b) (x : ℤ) : copyFinset a b {x} = ∅ := by
  ext ⟨y, d⟩
  simp only [mem_copyFinset_iff hb, mem_singleton, notMem_empty, iff_false, not_and]
  intro hd0 hy _ hxb
  subst hy
  have hb0 : (b : ℤ) * d = 0 := by linarith
  rcases mul_eq_zero.mp hb0 with h | h <;> omega

/-- Number `M_P(A)` of nonzero-dilation copies `(x, d)` of `{0, a, b}` in `A`. -/
def copyCount (a b : ℕ) (A : Finset ℤ) : ℕ :=
  (copyFinset a b A).card

/-- Definitional unfolding of `copyCount`. -/
theorem copyCount_def (a b : ℕ) (A : Finset ℤ) :
    copyCount a b A = (copyFinset a b A).card := rfl

/-- The nonzero-dilation copy count of the empty set is `0`. -/
@[simp]
theorem copyCount_empty (a b : ℕ) : copyCount a b ∅ = 0 := by
  simp [copyCount_def]

/-- The nonzero-dilation copy count of a singleton `{x}` is `0` when `0 < b`. -/
@[simp]
theorem copyCount_singleton {a b : ℕ} (hb : 0 < b) (x : ℤ) : copyCount a b {x} = 0 := by
  simp [copyCount_def, copyFinset_singleton hb]

/-- When `0 < a < b`, the normalized three-point set `{0, a, b} : Finset ℤ` equals `{0, 1, 2}`
if and only if `a = 1` and `b = 2`. -/
theorem patternSet_eq_zero_one_two_iff {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    ({0, (a : ℤ), (b : ℤ)} : Finset ℤ) = {0, 1, 2} ↔ a = 1 ∧ b = 2 := by
  constructor
  · intro h
    have ha_mem : (a : ℤ) ∈ ({0, 1, 2} : Finset ℤ) := h ▸ by simp
    have hb_mem : (b : ℤ) ∈ ({0, 1, 2} : Finset ℤ) := h ▸ by simp
    simp only [mem_insert, mem_singleton] at ha_mem hb_mem
    omega
  · rintro ⟨rfl, rfl⟩
    rfl

end CopyFinsets

/-! ### 2. Affine symmetries and linear-equation equivalences -/

section Symmetries

private lemma span_image_add (A : Finset ℤ) (c : ℤ) : span (A.image (· + c)) = span A := by
  by_cases hA : A.Nonempty
  · have hAc : (A.image (· + c)).Nonempty := hA.image _
    have hmax : (A.image (· + c)).max' hAc = A.max' hA + c := by
      refine le_antisymm ?_
        (Finset.le_max' (A.image (· + c)) (A.max' hA + c) (mem_image_of_mem _ (A.max'_mem hA)))
      rw [Finset.max'_le_iff]
      rintro _ hmem
      rcases mem_image.mp hmem with ⟨x, hx, rfl⟩
      linarith [A.le_max' x hx]
    have hmin : (A.image (· + c)).min' hAc = A.min' hA + c := by
      refine le_antisymm
        (Finset.min'_le (A.image (· + c)) (A.min' hA + c) (mem_image_of_mem _ (A.min'_mem hA))) ?_
      rw [Finset.le_min'_iff]
      rintro _ hmem
      rcases mem_image.mp hmem with ⟨x, hx, rfl⟩
      linarith [A.min'_le x hx]
    have h1 : span (A.image (· + c)) =
        (A.image (· + c)).max' hAc - (A.image (· + c)).min' hAc := by
      rw [span_def]; split_ifs; rfl
    have h2 : span A = A.max' hA - A.min' hA := by
      rw [span_def]; split_ifs; rfl
    rw [h1, h2, hmax, hmin]
    ring
  · rw [not_nonempty_iff_eq_empty] at hA
    subst hA
    simp

/-- Translation invariance of `posCopyCount`. -/
theorem posCopyCount_translate (a b : ℕ) (A : Finset ℤ) (c : ℤ) :
    posCopyCount a b (A.image (· + c)) = posCopyCount a b A := by
  simp only [posCopyCount_def]
  refine Finset.card_bij (fun p _ ↦ (p.1 - c, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [posCopyFinset_def, mem_filter, mem_product, mem_Icc, span_image_add] at hp ⊢
    rcases hp with ⟨⟨hx, hd1, hds⟩, ha_mem, hb_mem⟩
    rcases mem_image.mp hx with ⟨x0, hx0, hx0eq⟩
    rcases mem_image.mp ha_mem with ⟨xa, hxa, hxaeq⟩
    rcases mem_image.mp hb_mem with ⟨xb, hxb, hxbeq⟩
    have hx' : p.1 - c = x0 := by linarith
    have hxa' : p.1 - c + (a : ℤ) * p.2 = xa := by linarith
    have hxb' : p.1 - c + (b : ℤ) * p.2 = xb := by linarith
    exact ⟨⟨hx' ▸ hx0, hd1, hds⟩, hxa' ▸ hxa, hxb' ▸ hxb⟩
  · intro p₁ _ p₂ _ h
    rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
    exact Prod.ext (by linarith) h2
  · intro q hq
    simp only [posCopyFinset_def, mem_filter, mem_product, mem_Icc] at hq
    rcases hq with ⟨⟨hx, hd1, hds⟩, ha_mem, hb_mem⟩
    refine ⟨(q.1 + c, q.2), ?_, Prod.ext (by simp) rfl⟩
    simp only [posCopyFinset_def, mem_filter, mem_product, mem_Icc, span_image_add]
    refine ⟨⟨mem_image_of_mem _ hx, hd1, hds⟩, ?_, ?_⟩
    · convert mem_image_of_mem (· + c) ha_mem using 1; ring
    · convert mem_image_of_mem (· + c) hb_mem using 1; ring

/-- Translation invariance of `copyCount`. -/
theorem copyCount_translate (a b : ℕ) (A : Finset ℤ) (c : ℤ) :
    copyCount a b (A.image (· + c)) = copyCount a b A := by
  simp only [copyCount_def]
  refine Finset.card_bij (fun p _ ↦ (p.1 - c, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [copyFinset_def, mem_filter, mem_product, mem_erase, mem_Icc,
      span_image_add] at hp ⊢
    rcases hp with ⟨⟨hx, hd0, hd1, hds⟩, ha_mem, hb_mem⟩
    rcases mem_image.mp hx with ⟨x0, hx0, hx0eq⟩
    rcases mem_image.mp ha_mem with ⟨xa, hxa, hxaeq⟩
    rcases mem_image.mp hb_mem with ⟨xb, hxb, hxbeq⟩
    have hx' : p.1 - c = x0 := by linarith
    have hxa' : p.1 - c + (a : ℤ) * p.2 = xa := by linarith
    have hxb' : p.1 - c + (b : ℤ) * p.2 = xb := by linarith
    exact ⟨⟨hx' ▸ hx0, hd0, hd1, hds⟩, hxa' ▸ hxa, hxb' ▸ hxb⟩
  · intro p₁ _ p₂ _ h
    rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
    exact Prod.ext (by linarith) h2
  · intro q hq
    simp only [copyFinset_def, mem_filter, mem_product, mem_erase, mem_Icc] at hq
    rcases hq with ⟨⟨hx, hd0, hd1, hds⟩, ha_mem, hb_mem⟩
    refine ⟨(q.1 + c, q.2), ?_, Prod.ext (by simp) rfl⟩
    simp only [copyFinset_def, mem_filter, mem_product, mem_erase, mem_Icc, span_image_add]
    refine ⟨⟨mem_image_of_mem _ hx, hd0, hd1, hds⟩, ?_, ?_⟩
    · convert mem_image_of_mem (· + c) ha_mem using 1; ring
    · convert mem_image_of_mem (· + c) hb_mem using 1; ring

private lemma dvd_of_coprime_mul {a b : ℕ} (hcop : Nat.Coprime a b) {c d r s : ℤ}
    (ha : (a : ℤ) * d = c * r) (hb : (b : ℤ) * d = c * s) : c ∣ d := by
  obtain ⟨u, v, huv⟩ := hcop.isCoprime
  refine ⟨u * r + v * s, ?_⟩
  calc
    d = (u * (a : ℤ) + v * (b : ℤ)) * d := by rw [huv, one_mul]
    _ = u * ((a : ℤ) * d) + v * ((b : ℤ) * d) := by ring
    _ = u * (c * r) + v * (c * s) := by rw [ha, hb]
    _ = c * (u * r + v * s) := by ring

/-- Positive scaling invariance of `posCopyCount` for coprime patterns. -/
theorem posCopyCount_mul_pos {a b : ℕ} (hb : 0 < b) (hcop : Nat.Coprime a b) (A : Finset ℤ)
    {c : ℕ} (hc : 0 < c) :
    posCopyCount a b (A.image ((c : ℤ) * ·)) = posCopyCount a b A := by
  have hcZ : (0 : ℤ) < (c : ℤ) := Nat.cast_pos.mpr hc
  simp only [posCopyCount_def]
  refine Finset.card_bij (fun p _ ↦ (p.1 / (c : ℤ), p.2 / (c : ℤ))) ?_ ?_ ?_
  · rintro ⟨x', d'⟩ hp
    rw [mem_posCopyFinset_iff hb] at hp ⊢
    rcases hp with ⟨hd', hx', hxa', hxb'⟩
    rcases mem_image.mp hx' with ⟨x, hx, rfl⟩
    rcases mem_image.mp hxa' with ⟨y, hy, hy_eq⟩
    rcases mem_image.mp hxb' with ⟨z, hz, hz_eq⟩
    obtain ⟨d, rfl⟩ := dvd_of_coprime_mul hcop (by linarith : (a : ℤ) * d' = c * (y - x))
      (by linarith : (b : ℤ) * d' = c * (z - x))
    rw [Int.mul_ediv_cancel_left x hcZ.ne', Int.mul_ediv_cancel_left d hcZ.ne']
    have hd_pos : 0 < d := by nlinarith
    have hya : x + (a : ℤ) * d = y := mul_left_cancel₀ hcZ.ne' (by linarith)
    have hzb : x + (b : ℤ) * d = z := mul_left_cancel₀ hcZ.ne' (by linarith)
    exact ⟨hd_pos, hx, hya ▸ hy, hzb ▸ hz⟩
  · rintro ⟨x₁', d₁'⟩ hp₁ ⟨x₂', d₂'⟩ hp₂ heq
    rw [mem_posCopyFinset_iff hb] at hp₁ hp₂
    rcases mem_image.mp hp₁.2.1 with ⟨x₁, _, rfl⟩
    rcases mem_image.mp hp₂.2.1 with ⟨x₂, _, rfl⟩
    rcases mem_image.mp hp₁.2.2.1 with ⟨y₁, _, hy₁⟩
    rcases mem_image.mp hp₁.2.2.2 with ⟨z₁, _, hz₁⟩
    rcases mem_image.mp hp₂.2.2.1 with ⟨y₂, _, hy₂⟩
    rcases mem_image.mp hp₂.2.2.2 with ⟨z₂, _, hz₂⟩
    obtain ⟨d₁, rfl⟩ := dvd_of_coprime_mul hcop (by linarith : (a : ℤ) * d₁' = c * (y₁ - x₁))
      (by linarith : (b : ℤ) * d₁' = c * (z₁ - x₁))
    obtain ⟨d₂, rfl⟩ := dvd_of_coprime_mul hcop (by linarith : (a : ℤ) * d₂' = c * (y₂ - x₂))
      (by linarith : (b : ℤ) * d₂' = c * (z₂ - x₂))
    simp only [Prod.mk.injEq, Int.mul_ediv_cancel_left _ hcZ.ne'] at heq
    rcases heq with ⟨rfl, rfl⟩
    rfl
  · rintro ⟨x, d⟩ hq
    rw [mem_posCopyFinset_iff hb] at hq
    rcases hq with ⟨hd, hx, hxa, hxb⟩
    refine ⟨((c : ℤ) * x, (c : ℤ) * d), ?_, ?_⟩
    · rw [mem_posCopyFinset_iff hb]
      refine ⟨mul_pos hcZ hd, mem_image_of_mem _ hx, ?_, ?_⟩
      · convert mem_image_of_mem ((c : ℤ) * ·) hxa using 1; ring
      · convert mem_image_of_mem ((c : ℤ) * ·) hxb using 1; ring
    · simp [Int.mul_ediv_cancel_left _ hcZ.ne']

/-- Nonzero integer scaling invariance of `copyCount` for coprime patterns. -/
theorem copyCount_mul_ne_zero {a b : ℕ} (hb : 0 < b) (hcop : Nat.Coprime a b) (A : Finset ℤ)
    {c : ℤ} (hc : c ≠ 0) :
    copyCount a b (A.image (c * ·)) = copyCount a b A := by
  simp only [copyCount_def]
  refine Finset.card_bij (fun p _ ↦ (p.1 / c, p.2 / c)) ?_ ?_ ?_
  · rintro ⟨x', d'⟩ hp
    rw [mem_copyFinset_iff hb] at hp ⊢
    rcases hp with ⟨hd', hx', hxa', hxb'⟩
    rcases mem_image.mp hx' with ⟨x, hx, rfl⟩
    rcases mem_image.mp hxa' with ⟨y, hy, hy_eq⟩
    rcases mem_image.mp hxb' with ⟨z, hz, hz_eq⟩
    obtain ⟨d, rfl⟩ := dvd_of_coprime_mul hcop (by linarith : (a : ℤ) * d' = c * (y - x))
      (by linarith : (b : ℤ) * d' = c * (z - x))
    rw [Int.mul_ediv_cancel_left _ hc, Int.mul_ediv_cancel_left _ hc]
    have hd_ne : d ≠ 0 := fun h0 ↦ hd' (by rw [h0, mul_zero])
    have hya : x + (a : ℤ) * d = y := mul_left_cancel₀ hc (by linarith)
    have hzb : x + (b : ℤ) * d = z := mul_left_cancel₀ hc (by linarith)
    exact ⟨hd_ne, hx, hya ▸ hy, hzb ▸ hz⟩
  · rintro ⟨x₁', d₁'⟩ hp₁ ⟨x₂', d₂'⟩ hp₂ heq
    rw [mem_copyFinset_iff hb] at hp₁ hp₂
    rcases mem_image.mp hp₁.2.1 with ⟨x₁, _, rfl⟩
    rcases mem_image.mp hp₂.2.1 with ⟨x₂, _, rfl⟩
    rcases mem_image.mp hp₁.2.2.1 with ⟨y₁, _, hy₁⟩
    rcases mem_image.mp hp₁.2.2.2 with ⟨z₁, _, hz₁⟩
    rcases mem_image.mp hp₂.2.2.1 with ⟨y₂, _, hy₂⟩
    rcases mem_image.mp hp₂.2.2.2 with ⟨z₂, _, hz₂⟩
    obtain ⟨d₁, rfl⟩ := dvd_of_coprime_mul hcop (by linarith : (a : ℤ) * d₁' = c * (y₁ - x₁))
      (by linarith : (b : ℤ) * d₁' = c * (z₁ - x₁))
    obtain ⟨d₂, rfl⟩ := dvd_of_coprime_mul hcop (by linarith : (a : ℤ) * d₂' = c * (y₂ - x₂))
      (by linarith : (b : ℤ) * d₂' = c * (z₂ - x₂))
    simp only [Prod.mk.injEq, Int.mul_ediv_cancel_left _ hc] at heq
    rcases heq with ⟨rfl, rfl⟩
    rfl
  · rintro ⟨x, d⟩ hq
    rw [mem_copyFinset_iff hb] at hq
    rcases hq with ⟨hd, hx, hxa, hxb⟩
    refine ⟨(c * x, c * d), ?_, ?_⟩
    · rw [mem_copyFinset_iff hb]
      refine ⟨mul_ne_zero hc hd, mem_image_of_mem _ hx, ?_, ?_⟩
      · convert mem_image_of_mem (c * ·) hxa using 1; ring
      · convert mem_image_of_mem (c * ·) hxb using 1; ring
    · simp [Int.mul_ediv_cancel_left _ hc]

/-- Reflection relation for positive-dilation copies (`M_P^+(-A) = M_{P^\vee}^+(A)`). -/
theorem posCopyCount_neg {a b : ℕ} (ha : 0 < a) (hab : a < b) (A : Finset ℤ) :
    posCopyCount a b (A.image (- ·)) = posCopyCount (b - a) b A := by
  have hb : 0 < b := ha.trans hab
  have hba : ((b - a : ℕ) : ℤ) = (b : ℤ) - (a : ℤ) := Int.ofNat_sub hab.le
  simp only [posCopyCount_def]
  refine Finset.card_bij (fun p _ ↦ (-(p.1 + (b : ℤ) * p.2), p.2)) ?_ ?_ ?_
  · rintro ⟨x', d⟩ hp
    rw [mem_posCopyFinset_iff hb] at hp ⊢
    rcases hp with ⟨hd, hx', hxa', hxb'⟩
    rcases mem_image.mp hx' with ⟨u, hu, hu_eq⟩
    rcases mem_image.mp hxa' with ⟨v, hv, hv_eq⟩
    rcases mem_image.mp hxb' with ⟨w, hw, hw_eq⟩
    have h1 : -(x' + (b : ℤ) * d) = w := by linarith
    have h2 : -(x' + (b : ℤ) * d) + ((b - a : ℕ) : ℤ) * d = v := by rw [hba]; linarith
    have h3 : -(x' + (b : ℤ) * d) + (b : ℤ) * d = u := by linarith
    exact ⟨hd, h1 ▸ hw, h2 ▸ hv, h3 ▸ hu⟩
  · rintro ⟨x₁, d₁⟩ _ ⟨x₂, d₂⟩ _ heq
    rcases Prod.mk.inj heq with ⟨hx_eq, rfl⟩
    exact Prod.ext (by linarith) rfl
  · rintro ⟨x, d⟩ hq
    rw [mem_posCopyFinset_iff hb] at hq
    rcases hq with ⟨hd, hx, hba_mem, hb_mem⟩
    refine ⟨(-(x + (b : ℤ) * d), d), ?_, Prod.ext (by dsimp; ring) rfl⟩
    rw [mem_posCopyFinset_iff hb]
    refine ⟨hd, mem_image_of_mem _ hb_mem, ?_, ?_⟩
    · have heq : -(x + (b : ℤ) * d) + (a : ℤ) * d = -(x + ((b - a : ℕ) : ℤ) * d) := by
        rw [hba]; ring
      rw [heq]; exact mem_image_of_mem _ hba_mem
    · have heq : -(x + (b : ℤ) * d) + (b : ℤ) * d = -x := by ring
      rw [heq]; exact mem_image_of_mem _ hx

/-- Decomposition of `copyCount` into positive-dilation copies of `P` and `P^\vee`. -/
theorem copyCount_eq_add_reflect {a b : ℕ} (ha : 0 < a) (hab : a < b) (A : Finset ℤ) :
    copyCount a b A = posCopyCount a b A + posCopyCount (b - a) b A := by
  have hb : 0 < b := ha.trans hab
  have hba : ((b - a : ℕ) : ℤ) = (b : ℤ) - (a : ℤ) := Int.ofNat_sub hab.le
  rw [copyCount_def, ← Finset.card_filter_add_card_filter_not (fun p : ℤ × ℤ ↦ 0 < p.2)]
  congr 1
  · rw [posCopyCount_def]
    congr 1
    ext ⟨x, d⟩
    simp only [mem_filter, mem_copyFinset_iff hb, mem_posCopyFinset_iff hb]
    exact ⟨fun ⟨⟨_, hx, hxa, hxb⟩, hd⟩ ↦ ⟨hd, hx, hxa, hxb⟩,
      fun ⟨hd, hx, hxa, hxb⟩ ↦ ⟨⟨hd.ne', hx, hxa, hxb⟩, hd⟩⟩
  · rw [posCopyCount_def]
    refine Finset.card_bij (fun p _ ↦ (p.1 + (b : ℤ) * p.2, -p.2)) ?_ ?_ ?_
    · rintro ⟨x, d⟩ hp
      simp only [mem_filter, mem_copyFinset_iff hb, not_lt] at hp
      rcases hp with ⟨⟨_, hx, hxa, hxb⟩, hd_le⟩
      rw [mem_posCopyFinset_iff hb]
      refine ⟨by omega, hxb, ?_, ?_⟩
      · rw [show x + (b : ℤ) * d + ((b - a : ℕ) : ℤ) * (-d) = x + (a : ℤ) * d by rw [hba]; ring]
        exact hxa
      · rw [show x + (b : ℤ) * d + (b : ℤ) * (-d) = x by ring]
        exact hx
    · rintro ⟨x₁, d₁⟩ _ ⟨x₂, d₂⟩ _ heq
      rcases Prod.mk.inj heq with ⟨hx_eq, hd_eq⟩
      have hd : d₁ = d₂ := by linarith
      exact Prod.ext (by rw [hd] at hx_eq; linarith) hd
    · rintro ⟨x, d⟩ hq
      rw [mem_posCopyFinset_iff hb] at hq
      rcases hq with ⟨hd, hx, hba_mem, hb_mem⟩
      refine ⟨(x + (b : ℤ) * d, -d), ?_, Prod.ext (by dsimp; ring) (by dsimp; ring)⟩
      simp only [mem_filter, mem_copyFinset_iff hb, not_lt]
      refine ⟨⟨by omega, hb_mem, ?_, ?_⟩, by omega⟩
      · rw [show x + (b : ℤ) * d + (a : ℤ) * (-d) = x + ((b - a : ℕ) : ℤ) * d by rw [hba]; ring]
        exact hba_mem
      · rw [show x + (b : ℤ) * d + (b : ℤ) * (-d) = x by ring]
        exact hx

/-- Equivalence between `copyCount a b A` and nonconstant triples `(x, y, z) ∈ A^3` solving
`(b - a) x - b y + a z = 0` when `0 < a < b` and `gcd(a, b) = 1`. -/
theorem copyCount_eq_card_linearSol {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) (A : Finset ℤ) :
    copyCount a b A =
      ((A ×ˢ A ×ˢ A).filter fun p ↦
        (b - a : ℤ) * p.1 - (b : ℤ) * p.2.1 + (a : ℤ) * p.2.2 = 0 ∧
        ¬(p.1 = p.2.1 ∧ p.2.1 = p.2.2)).card := by
  have hb : 0 < b := ha.trans hab
  rw [copyCount_def]
  refine Finset.card_bij (fun p _ ↦ (p.1, p.1 + (a : ℤ) * p.2, p.1 + (b : ℤ) * p.2)) ?_ ?_ ?_
  · rintro ⟨x, d⟩ hp
    rw [mem_copyFinset_iff hb] at hp
    rcases hp with ⟨hd0, hx, hxa, hxb⟩
    simp only [mem_filter, mem_product]
    refine ⟨⟨hx, hxa, hxb⟩, by ring, ?_⟩
    rintro ⟨hxy, _⟩
    have ha0 : (a : ℤ) * d = 0 := by linarith
    rcases mul_eq_zero.mp ha0 with h | h <;> omega
  · rintro ⟨x₁, d₁⟩ _ ⟨x₂, d₂⟩ _ heq
    rcases Prod.mk.inj heq with ⟨rfl, hrest⟩
    have hzb := (Prod.mk.inj hrest).2
    have hbd : (b : ℤ) * d₁ = (b : ℤ) * d₂ := by linarith
    exact Prod.ext rfl (mul_left_cancel₀ (by positivity) hbd)
  · rintro ⟨x, y, z⟩ hq
    simp only [mem_filter, mem_product] at hq
    rcases hq with ⟨⟨hx, hy, hz⟩, heq, hnonconst⟩
    have hmul : (a : ℤ) * (z - x) = (b : ℤ) * (y - x) := by linarith
    obtain ⟨d, hd⟩ := hcop.symm.isCoprime.dvd_of_dvd_mul_left ⟨y - x, hmul⟩
    have hzx : z = x + (b : ℤ) * d := by linarith
    have hyx : y = x + (a : ℤ) * d := by
      have hby : (b : ℤ) * (y - x) = (b : ℤ) * ((a : ℤ) * d) := by
        rw [← hmul, hd]; ring
      linarith [mul_left_cancel₀ (by positivity : (b : ℤ) ≠ 0) hby]
    have hd0 : d ≠ 0 := fun hd_zero ↦ hnonconst (by simp [hzx, hyx, hd_zero])
    refine ⟨(x, d), (mem_copyFinset_iff hb).mpr ⟨hd0, hx, hyx ▸ hy, hzx ▸ hz⟩, ?_⟩
    simp [hyx, hzx]

/-- Specialization of `copyCount_eq_card_linearSol` to `{0, 1, 3}`:
`M_{\{0, 1, 3\}}(A) = #{(x, y, z) ∈ A^3 : 2x + z = 3y, x, y, z not all equal}`. -/
theorem copyCount_one_three_eq_card (A : Finset ℤ) :
    copyCount 1 3 A =
      ((A ×ˢ A ×ˢ A).filter fun p ↦
        2 * p.1 + p.2.2 = 3 * p.2.1 ∧ ¬(p.1 = p.2.1 ∧ p.2.1 = p.2.2)).card := by
  rw [copyCount_eq_card_linearSol (by decide) (by decide) (by decide)]
  congr 2
  ext ⟨x, y, z⟩
  simp only [Nat.cast_one, Nat.cast_ofNat]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩

end Symmetries

/-! ### 3. Extremal counts and asymptotic densities -/

section ExtremalDensities

private lemma posCopyCount_le_card_sq {a b : ℕ} (hb : 0 < b) (A : Finset ℤ) :
    posCopyCount a b A ≤ A.card ^ 2 := by
  rw [posCopyCount_def, sq, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p ↦ (p.1, p.1 + (b : ℤ) * p.2)) ?_ ?_
  · rintro ⟨x, d⟩ hp
    rw [mem_coe, mem_posCopyFinset_iff hb] at hp
    exact mem_coe.mpr (mem_product.mpr ⟨hp.2.1, hp.2.2.2⟩)
  · rintro ⟨x₁, d₁⟩ _ ⟨x₂, d₂⟩ _ heq
    rcases Prod.mk.inj heq with ⟨rfl, hzb⟩
    have hd : d₁ = d₂ := mul_left_cancel₀ (by positivity) (by linarith : (b : ℤ) * d₁ = b * d₂)
    exact Prod.ext rfl hd

private lemma copyCount_le_two_mul_card_sq {a b : ℕ} (ha : 0 < a) (hab : a < b) (A : Finset ℤ) :
    copyCount a b A ≤ 2 * A.card ^ 2 := by
  rw [copyCount_eq_add_reflect ha hab]
  have hb : 0 < b := ha.trans hab
  have h1 := posCopyCount_le_card_sq (a := a) hb A
  have h2 := posCopyCount_le_card_sq (a := b - a) hb A
  omega

private lemma exists_finset_int_card (n : ℕ) : ∃ A : Finset ℤ, A.card = n :=
  ⟨(Finset.range n).image (fun k : ℕ ↦ (k : ℤ)), by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]⟩

/-- Maximum number `m_P^+(n)` of positive-dilation copies of `{0, a, b}` over `A ⊂ ℤ`
of size `n`. -/
noncomputable def maxPosCopyCount (a b n : ℕ) : ℕ :=
  sSup { k | ∃ A : Finset ℤ, A.card = n ∧ posCopyCount a b A = k }

/-- Definitional unfolding of `maxPosCopyCount`. -/
theorem maxPosCopyCount_def (a b n : ℕ) :
    maxPosCopyCount a b n =
      sSup { k | ∃ A : Finset ℤ, A.card = n ∧ posCopyCount a b A = k } := rfl

/-- The extremal positive-dilation count at size `0` is `0`. -/
@[simp]
theorem maxPosCopyCount_zero (a b : ℕ) : maxPosCopyCount a b 0 = 0 := by
  rw [maxPosCopyCount_def]
  have hset : { k | ∃ A : Finset ℤ, A.card = 0 ∧ posCopyCount a b A = k } = {0} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.card_eq_zero]
    exact ⟨by rintro ⟨A, rfl, rfl⟩; simp, by rintro rfl; exact ⟨∅, rfl, posCopyCount_empty a b⟩⟩
  rw [hset, csSup_singleton]

/-- The extremal positive-dilation count at size `1` is `0` when `0 < b`. -/
@[simp]
theorem maxPosCopyCount_one {a b : ℕ} (hb : 0 < b) : maxPosCopyCount a b 1 = 0 := by
  rw [maxPosCopyCount_def]
  have hset : { k | ∃ A : Finset ℤ, A.card = 1 ∧ posCopyCount a b A = k } = {0} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.card_eq_one]
    exact ⟨by rintro ⟨A, ⟨x, rfl⟩, rfl⟩; simp [hb],
      by rintro rfl; exact ⟨{0}, ⟨0, rfl⟩, posCopyCount_singleton hb 0⟩⟩
  rw [hset, csSup_singleton]

/-- Upper boundedness of the set of achievable positive-dilation copy counts of size `n`
when `0 < a < b`. -/
theorem bddAbove_posCopyCount {a b : ℕ} (ha : 0 < a) (hab : a < b) (n : ℕ) :
    BddAbove { k | ∃ A : Finset ℤ, A.card = n ∧ posCopyCount a b A = k } := by
  refine ⟨n ^ 2, ?_⟩
  rintro k ⟨A, rfl, rfl⟩
  exact posCopyCount_le_card_sq (ha.trans hab) A

/-- Every set `A : Finset ℤ` satisfies `posCopyCount a b A ≤ maxPosCopyCount a b A.card`
when `0 < a < b`. -/
theorem posCopyCount_le_maxPosCopyCount {a b : ℕ} (ha : 0 < a) (hab : a < b) (A : Finset ℤ) :
    posCopyCount a b A ≤ maxPosCopyCount a b A.card :=
  le_csSup (bddAbove_posCopyCount ha hab A.card) ⟨A, rfl, rfl⟩

/-- For every `n : ℕ` and `0 < a < b`, there exists a set `A : Finset ℤ` of size `n` attaining
`maxPosCopyCount a b n`. -/
theorem exists_card_eq_posCopyCount_eq_maxPosCopyCount {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (n : ℕ) :
    ∃ A : Finset ℤ, A.card = n ∧ posCopyCount a b A = maxPosCopyCount a b n := by
  obtain ⟨A₀, hA₀⟩ := exists_finset_int_card n
  have hne : { k | ∃ A : Finset ℤ, A.card = n ∧ posCopyCount a b A = k }.Nonempty :=
    ⟨posCopyCount a b A₀, A₀, hA₀, rfl⟩
  exact Nat.sSup_mem hne (bddAbove_posCopyCount ha hab n)

/-- Reflection invariance of `maxPosCopyCount` when `0 < a < b`. -/
theorem maxPosCopyCount_reflect {a b : ℕ} (ha : 0 < a) (hab : a < b) (n : ℕ) :
    maxPosCopyCount a b n = maxPosCopyCount (b - a) b n := by
  rw [maxPosCopyCount_def, maxPosCopyCount_def]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨A, hcard, rfl⟩
    refine ⟨A.image (- ·),
      by rw [Finset.card_image_of_injective _ neg_injective, hcard], ?_⟩
    have ha' : 0 < b - a := Nat.sub_pos_of_lt hab
    have hab' : b - a < b := Nat.sub_lt (ha.trans hab) ha
    rw [posCopyCount_neg ha' hab', Nat.sub_sub_self hab.le]
  · rintro ⟨A, hcard, rfl⟩
    exact ⟨A.image (- ·),
      by rw [Finset.card_image_of_injective _ neg_injective, hcard], posCopyCount_neg ha hab A⟩

/-- Maximum number `m_P(n)` of nonzero-dilation copies of `{0, a, b}` over `A ⊂ ℤ`
of size `n`. -/
noncomputable def maxCopyCount (a b n : ℕ) : ℕ :=
  sSup { k | ∃ A : Finset ℤ, A.card = n ∧ copyCount a b A = k }

/-- Definitional unfolding of `maxCopyCount`. -/
theorem maxCopyCount_def (a b n : ℕ) :
    maxCopyCount a b n =
      sSup { k | ∃ A : Finset ℤ, A.card = n ∧ copyCount a b A = k } := rfl

/-- The extremal nonzero-dilation count at size `0` is `0`. -/
@[simp]
theorem maxCopyCount_zero (a b : ℕ) : maxCopyCount a b 0 = 0 := by
  rw [maxCopyCount_def]
  have hset : { k | ∃ A : Finset ℤ, A.card = 0 ∧ copyCount a b A = k } = {0} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.card_eq_zero]
    exact ⟨by rintro ⟨A, rfl, rfl⟩; simp, by rintro rfl; exact ⟨∅, rfl, copyCount_empty a b⟩⟩
  rw [hset, csSup_singleton]

/-- The extremal nonzero-dilation count at size `1` is `0` when `0 < b`. -/
@[simp]
theorem maxCopyCount_one {a b : ℕ} (hb : 0 < b) : maxCopyCount a b 1 = 0 := by
  rw [maxCopyCount_def]
  have hset : { k | ∃ A : Finset ℤ, A.card = 1 ∧ copyCount a b A = k } = {0} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.card_eq_one]
    exact ⟨by rintro ⟨A, ⟨x, rfl⟩, rfl⟩; simp [hb],
      by rintro rfl; exact ⟨{0}, ⟨0, rfl⟩, copyCount_singleton hb 0⟩⟩
  rw [hset, csSup_singleton]

/-- Upper boundedness of the set of achievable nonzero-dilation copy counts of size `n`
when `0 < a < b`. -/
theorem bddAbove_copyCount {a b : ℕ} (ha : 0 < a) (hab : a < b) (n : ℕ) :
    BddAbove { k | ∃ A : Finset ℤ, A.card = n ∧ copyCount a b A = k } := by
  refine ⟨2 * n ^ 2, ?_⟩
  rintro k ⟨A, rfl, rfl⟩
  exact copyCount_le_two_mul_card_sq ha hab A

/-- Every set `A : Finset ℤ` satisfies `copyCount a b A ≤ maxCopyCount a b A.card`
when `0 < a < b`. -/
theorem copyCount_le_maxCopyCount {a b : ℕ} (ha : 0 < a) (hab : a < b) (A : Finset ℤ) :
    copyCount a b A ≤ maxCopyCount a b A.card :=
  le_csSup (bddAbove_copyCount ha hab A.card) ⟨A, rfl, rfl⟩

/-- For every `n : ℕ` and `0 < a < b`, there exists a set `A : Finset ℤ` of size `n` attaining
`maxCopyCount a b n`. -/
theorem exists_card_eq_copyCount_eq_maxCopyCount {a b : ℕ} (ha : 0 < a) (hab : a < b) (n : ℕ) :
    ∃ A : Finset ℤ, A.card = n ∧ copyCount a b A = maxCopyCount a b n := by
  obtain ⟨A₀, hA₀⟩ := exists_finset_int_card n
  have hne : { k | ∃ A : Finset ℤ, A.card = n ∧ copyCount a b A = k }.Nonempty :=
    ⟨copyCount a b A₀, A₀, hA₀, rfl⟩
  exact Nat.sSup_mem hne (bddAbove_copyCount ha hab n)

/-- Asymptotic upper density `γ_P^+ = limsup_{n → ∞} m_P^+(n) / n^2`. -/
noncomputable def posCopyDensity (a b : ℕ) : ℝ :=
  Filter.limsup (fun n : ℕ ↦ (maxPosCopyCount a b n : ℝ) / (n : ℝ) ^ 2) Filter.atTop

/-- Definitional unfolding of `posCopyDensity`. -/
theorem posCopyDensity_def (a b : ℕ) :
    posCopyDensity a b =
      Filter.limsup (fun n : ℕ ↦ (maxPosCopyCount a b n : ℝ) / (n : ℝ) ^ 2) Filter.atTop := rfl

/-- Upper-boundedness guard for `Filter.limsup` in `posCopyDensity`. -/
theorem isBoundedUnder_le_posCopyDensity_seq {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ (maxPosCopyCount a b n : ℝ) / (n : ℝ) ^ 2) := by
  refine Filter.isBoundedUnder_of ⟨1, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · obtain ⟨A, hcard, hmax⟩ := exists_card_eq_posCopyCount_eq_maxPosCopyCount ha hab n
    have hle : maxPosCopyCount a b n ≤ n ^ 2 := by
      rw [← hmax, ← hcard]
      exact posCopyCount_le_card_sq (ha.trans hab) A
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast hle)

/-- Coboundedness guard for `Filter.limsup` in `posCopyDensity`. -/
theorem isCoboundedUnder_le_posCopyDensity_seq (a b : ℕ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ (maxPosCopyCount a b n : ℝ) / (n : ℝ) ^ 2) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop fun _ ↦ by positivity

/-- Reflection symmetry `γ_P^+ = γ_{P^\vee}^+` when `0 < a < b`. -/
theorem posCopyDensity_reflect {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    posCopyDensity a b = posCopyDensity (b - a) b := by
  rw [posCopyDensity_def, posCopyDensity_def]
  congr 1; funext n; rw [maxPosCopyCount_reflect ha hab n]

/-- Bridge from a finite quadratic bound on `posCopyCount` to `posCopyDensity a b ≤ c`. -/
theorem posCopyDensity_le_of_quad_bound {a b : ℕ} (ha : 0 < a) (hab : a < b) {c L : ℝ}
    (hbound : ∀ A : Finset ℤ, A.Nonempty →
      (posCopyCount a b A : ℝ) ≤ c * (A.card : ℝ) ^ 2 + L * (A.card : ℝ)) :
    posCopyDensity a b ≤ c := by
  rw [posCopyDensity_def]
  have htend : Filter.Tendsto (fun n : ℕ ↦ c + L / (n : ℝ)) Filter.atTop (𝓝 c) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat L)
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (maxPosCopyCount a b n : ℝ) / (n : ℝ) ^ 2 ≤ c + L / (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    obtain ⟨A, hcard, hmax⟩ := exists_card_eq_posCopyCount_eq_maxPosCopyCount ha hab n
    have hA := hbound A (Finset.card_pos.mp (hcard.symm ▸ hn))
    rw [hcard, hmax] at hA
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)]
    calc
      (maxPosCopyCount a b n : ℝ) ≤ c * (n : ℝ) ^ 2 + L * (n : ℝ) := hA
      _ = (c + L / (n : ℝ)) * (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']
  calc
    Filter.limsup (fun n : ℕ ↦ (maxPosCopyCount a b n : ℝ) / (n : ℝ) ^ 2) Filter.atTop
      ≤ Filter.limsup (fun n : ℕ ↦ c + L / (n : ℝ)) Filter.atTop :=
        Filter.limsup_le_limsup hev (isCoboundedUnder_le_posCopyDensity_seq a b)
          htend.isBoundedUnder_le
    _ = c := htend.limsup_eq

/-- Asymptotic upper density `γ_P = limsup_{n → ∞} m_P(n) / n^2`. -/
noncomputable def copyDensity (a b : ℕ) : ℝ :=
  Filter.limsup (fun n : ℕ ↦ (maxCopyCount a b n : ℝ) / (n : ℝ) ^ 2) Filter.atTop

/-- Definitional unfolding of `copyDensity`. -/
theorem copyDensity_def (a b : ℕ) :
    copyDensity a b =
      Filter.limsup (fun n : ℕ ↦ (maxCopyCount a b n : ℝ) / (n : ℝ) ^ 2) Filter.atTop := rfl

/-- Upper-boundedness guard for `Filter.limsup` in `copyDensity`. -/
theorem isBoundedUnder_le_copyDensity_seq {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ (maxCopyCount a b n : ℝ) / (n : ℝ) ^ 2) := by
  refine Filter.isBoundedUnder_of ⟨2, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · obtain ⟨A, hcard, hmax⟩ := exists_card_eq_copyCount_eq_maxCopyCount ha hab n
    have hle : maxCopyCount a b n ≤ 2 * n ^ 2 := by
      rw [← hmax, ← hcard]
      exact copyCount_le_two_mul_card_sq ha hab A
    exact (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hle)

/-- Coboundedness guard for `Filter.limsup` in `copyDensity`. -/
theorem isCoboundedUnder_le_copyDensity_seq (a b : ℕ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ (maxCopyCount a b n : ℝ) / (n : ℝ) ^ 2) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop fun _ ↦ by positivity

/-- Bridge from a finite quadratic bound on `copyCount` to `copyDensity a b ≤ c`. -/
theorem copyDensity_le_of_quad_bound {a b : ℕ} (ha : 0 < a) (hab : a < b) {c L : ℝ}
    (hbound : ∀ A : Finset ℤ, A.Nonempty →
      (copyCount a b A : ℝ) ≤ c * (A.card : ℝ) ^ 2 + L * (A.card : ℝ)) :
    copyDensity a b ≤ c := by
  rw [copyDensity_def]
  have htend : Filter.Tendsto (fun n : ℕ ↦ c + L / (n : ℝ)) Filter.atTop (𝓝 c) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat L)
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (maxCopyCount a b n : ℝ) / (n : ℝ) ^ 2 ≤ c + L / (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    obtain ⟨A, hcard, hmax⟩ := exists_card_eq_copyCount_eq_maxCopyCount ha hab n
    have hA := hbound A (Finset.card_pos.mp (hcard.symm ▸ hn))
    rw [hcard, hmax] at hA
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)]
    calc
      (maxCopyCount a b n : ℝ) ≤ c * (n : ℝ) ^ 2 + L * (n : ℝ) := hA
      _ = (c + L / (n : ℝ)) * (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']
  calc
    Filter.limsup (fun n : ℕ ↦ (maxCopyCount a b n : ℝ) / (n : ℝ) ^ 2) Filter.atTop
      ≤ Filter.limsup (fun n : ℕ ↦ c + L / (n : ℝ)) Filter.atTop :=
        Filter.limsup_le_limsup hev (isCoboundedUnder_le_copyDensity_seq a b)
          htend.isBoundedUnder_le
    _ = c := htend.limsup_eq

end ExtremalDensities

/-! ### 4. Basic order bounds and interval counts (Proposition 1.1) -/

section Benchmarks

private lemma sum_min_id_sub_eq (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range n, min i (n - 1 - i) = (n - 1) ^ 2 / 4 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_trichotomy n 2 with h1 | rfl | hge
    · obtain rfl : n = 1 := by omega
      simp
    · decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hrec :
          ∑ i ∈ Finset.range (m + 2), min i (m + 2 - 1 - i) =
            ∑ i ∈ Finset.range m, min i (m - 1 - i) + m := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        have h0 : min 0 (m + 2 - 1 - 0) = 0 := by omega
        have hlast : min (m + 1) (m + 2 - 1 - (m + 1)) = 0 := by omega
        rw [h0, hlast, add_zero, add_zero]
        have hstep :
            ∑ x ∈ Finset.range m, min (x + 1) (m + 2 - 1 - (x + 1)) =
              ∑ x ∈ Finset.range m, (min x (m - 1 - x) + 1) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [Finset.mem_range] at hx
          omega
        rw [hstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
          mul_one]
      have hih := ih m (by omega) (by omega)
      rw [hrec, hih]
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hid : (k + 2) ^ 2 = k ^ 2 + 4 * (k + 1) := by ring
      have hdiv : (k + 2) ^ 2 / 4 = k ^ 2 / 4 + (k + 1) := by
        rw [hid, Nat.add_mul_div_left _ _ (by decide)]
      have hk1 : k + 1 + 2 - 1 = k + 2 := rfl
      have hk2 : k + 1 - 1 = k := rfl
      rw [hk1, hk2, hdiv]

private lemma nat_div_four_le_int_floor (k : ℕ) :
    ((k ^ 2 / 4 : ℕ) : ℤ) ≤ Int.floor ((k : ℝ) ^ 2 / 4) := by
  rw [Int.le_floor]
  have hmul : 4 * (k ^ 2 / 4) ≤ k ^ 2 := Nat.mul_div_le (k ^ 2) 4
  have hmulR : (4 : ℝ) * ((k ^ 2 / 4 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hmul
  simp only [Int.cast_natCast]
  linarith

/-- Basic order bound for positive dilations (`ℕ` version, `1 ≤ A.card`):
`M_P^+(A) ≤ (|A| - 1)^2 / 4`. -/
theorem posCopyCount_le_nat_sq_div_four {a b : ℕ} (ha : 0 < a) (hab : a < b)
    {A : Finset ℤ} (hA : 1 ≤ A.card) :
    posCopyCount a b A ≤ (A.card - 1) ^ 2 / 4 := by
  have hb : 0 < b := ha.trans hab
  set n := A.card
  let u : Fin n ↪o ℤ := A.orderEmbOfFin rfl
  rw [posCopyCount_def, Finset.card_eq_sum_card_fiberwise
    (f := fun p : ℤ × ℤ ↦ p.1 + (a : ℤ) * p.2) (t := A)]
  · have hsum_univ :
        ∑ y ∈ Finset.map u.toEmbedding Finset.univ,
            ((posCopyFinset a b A).filter fun p ↦ p.1 + (a : ℤ) * p.2 = y).card ≤
          ∑ i : Fin n, min i.val (n - 1 - i.val) := by
      rw [Finset.sum_map]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      refine le_min ?_ ?_
      · have hinj :
            ((posCopyFinset a b A).filter fun p ↦ p.1 + (a : ℤ) * p.2 = u i).card ≤
              (A.filter (· < u i)).card := by
          refine Finset.card_le_card_of_injOn (fun p ↦ p.1) ?_ ?_
          · rintro ⟨x, d⟩ hp
            simp only [mem_coe, mem_filter, mem_posCopyFinset_iff hb] at hp ⊢
            rcases hp with ⟨⟨hd, hx, _, _⟩, hmid⟩
            have haZ : (0 : ℤ) < (a : ℤ) := Nat.cast_pos.mpr ha
            exact ⟨hx, by nlinarith⟩
          · rintro ⟨x₁, d₁⟩ hp₁ ⟨x₂, d₂⟩ hp₂ (rfl : x₁ = x₂)
            simp only [mem_coe, mem_filter, mem_posCopyFinset_iff hb] at hp₁ hp₂
            have had : (a : ℤ) * d₁ = (a : ℤ) * d₂ := by linarith [hp₁.2, hp₂.2]
            exact Prod.ext rfl (mul_left_cancel₀ (by positivity) had)
        have hlt : (A.filter (· < u i)).card = i.val := by
          rw [← Fin.card_Iio i]
          symm
          refine Finset.card_bij (fun j _ ↦ u j) ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_Iio] at hj
            exact mem_filter.mpr ⟨Finset.orderEmbOfFin_mem A rfl j, u.strictMono hj⟩
          · intro j₁ _ j₂ _ heq
            exact u.injective heq
          · intro x hx
            rw [mem_filter] at hx
            have hmem : x ∈ Set.range u := by rw [Finset.range_orderEmbOfFin]; exact hx.1
            obtain ⟨j, rfl⟩ := hmem
            exact ⟨j, Finset.mem_Iio.mpr (u.lt_iff_lt.mp hx.2), rfl⟩
        exact hinj.trans_eq hlt
      · have hinj :
            ((posCopyFinset a b A).filter fun p ↦ p.1 + (a : ℤ) * p.2 = u i).card ≤
              (A.filter (u i < ·)).card := by
          refine Finset.card_le_card_of_injOn (fun p ↦ p.1 + (b : ℤ) * p.2) ?_ ?_
          · rintro ⟨x, d⟩ hp
            simp only [mem_coe, mem_filter, mem_posCopyFinset_iff hb] at hp ⊢
            rcases hp with ⟨⟨hd, _, _, hxb⟩, hmid⟩
            have habZ : (a : ℤ) < (b : ℤ) := Nat.cast_lt.mpr hab
            exact ⟨hxb, by nlinarith⟩
          · rintro ⟨x₁, d₁⟩ hp₁ ⟨x₂, d₂⟩ hp₂ hzb
            simp only [mem_coe, mem_filter, mem_posCopyFinset_iff hb] at hp₁ hp₂
            have hbaZ : (b : ℤ) - (a : ℤ) ≠ 0 := by
              have : (a : ℤ) < (b : ℤ) := Nat.cast_lt.mpr hab
              omega
            have hbd_sub : ((b : ℤ) - (a : ℤ)) * d₁ = ((b : ℤ) - (a : ℤ)) * d₂ := by
              linarith [hp₁.2, hp₂.2, hzb]
            have hd_eq : d₁ = d₂ := mul_left_cancel₀ hbaZ hbd_sub
            exact Prod.ext (by rw [hd_eq] at hzb; linarith) hd_eq
        have hgt : (A.filter (u i < ·)).card = n - 1 - i.val := by
          rw [← Fin.card_Ioi i]
          symm
          refine Finset.card_bij (fun j _ ↦ u j) ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_Ioi] at hj
            exact mem_filter.mpr ⟨Finset.orderEmbOfFin_mem A rfl j, u.strictMono hj⟩
          · intro j₁ _ j₂ _ heq
            exact u.injective heq
          · intro x hx
            rw [mem_filter] at hx
            have hmem : x ∈ Set.range u := by rw [Finset.range_orderEmbOfFin]; exact hx.1
            obtain ⟨j, rfl⟩ := hmem
            exact ⟨j, Finset.mem_Ioi.mpr (u.lt_iff_lt.mp hx.2), rfl⟩
        exact hinj.trans_eq hgt
    nth_rw 1 [← Finset.map_orderEmbOfFin_univ A rfl]
    refine hsum_univ.trans_eq ?_
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ min i (n - 1 - i))]
    exact sum_min_id_sub_eq n hA
  · rintro ⟨x, d⟩ hp
    exact ((mem_posCopyFinset_iff hb).mp hp).2.2.1

/-- Basic order bound for positive dilations (`ℤ` floor version):
`M_P^+(A) ≤ ⌊(|A| - 1)^2 / 4⌋`. -/
theorem posCopyCount_le_floor_sq_div_four {a b : ℕ} (ha : 0 < a) (hab : a < b) (A : Finset ℤ) :
    (posCopyCount a b A : ℤ) ≤ Int.floor (((A.card : ℝ) - 1) ^ 2 / 4) := by
  by_cases hA : A.card = 0
  · have hAe : A = ∅ := Finset.card_eq_zero.mp hA
    rw [hAe, posCopyCount_empty, Finset.card_empty]
    norm_num
  · have hA1 : 1 ≤ A.card := Nat.one_le_iff_ne_zero.mpr hA
    have hnat : (posCopyCount a b A : ℤ) ≤ (((A.card - 1) ^ 2 / 4 : ℕ) : ℤ) :=
      Int.ofNat_le.mpr (posCopyCount_le_nat_sq_div_four ha hab hA1)
    have hcast : ((A.card - 1 : ℕ) : ℝ) = (A.card : ℝ) - 1 := by
      rw [Nat.cast_sub hA1, Nat.cast_one]
    rw [← hcast]
    exact hnat.trans (nat_div_four_le_int_floor (A.card - 1))

/-- Basic order bound for positive dilations (`ℝ` version):
`M_P^+(A) ≤ (|A| - 1)^2 / 4`. -/
theorem posCopyCount_le_real_sq_div_four {a b : ℕ} (ha : 0 < a) (hab : a < b) (A : Finset ℤ) :
    (posCopyCount a b A : ℝ) ≤ ((A.card : ℝ) - 1) ^ 2 / 4 := by
  have hfl : ((posCopyCount a b A : ℤ) : ℝ) ≤ (Int.floor (((A.card : ℝ) - 1) ^ 2 / 4) : ℝ) :=
    Int.cast_le.mpr (posCopyCount_le_floor_sq_div_four ha hab A)
  simpa using hfl.trans (Int.floor_le (((A.card : ℝ) - 1) ^ 2 / 4))

/-- Basic order bound for both dilation signs (`ℕ` version, `1 ≤ A.card`):
`M_P(A) ≤ 2 * ((|A| - 1)^2 / 4)`. -/
theorem copyCount_le_two_mul_nat_sq_div_four {a b : ℕ} (ha : 0 < a) (hab : a < b)
    {A : Finset ℤ} (hA : 1 ≤ A.card) :
    copyCount a b A ≤ 2 * ((A.card - 1) ^ 2 / 4) := by
  rw [copyCount_eq_add_reflect ha hab]
  have ha' : 0 < b - a := Nat.sub_pos_of_lt hab
  have hab' : b - a < b := Nat.sub_lt (ha.trans hab) ha
  have h1 := posCopyCount_le_nat_sq_div_four ha hab hA
  have h2 := posCopyCount_le_nat_sq_div_four ha' hab' hA
  omega

/-- Basic order bound for both dilation signs (`ℤ` floor version):
`M_P(A) ≤ 2 * ⌊(|A| - 1)^2 / 4⌋`. -/
theorem copyCount_le_two_mul_floor_sq_div_four {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (A : Finset ℤ) :
    (copyCount a b A : ℤ) ≤ 2 * Int.floor (((A.card : ℝ) - 1) ^ 2 / 4) := by
  rw [copyCount_eq_add_reflect ha hab, Nat.cast_add]
  have ha' : 0 < b - a := Nat.sub_pos_of_lt hab
  have hab' : b - a < b := Nat.sub_lt (ha.trans hab) ha
  have h1 := posCopyCount_le_floor_sq_div_four ha hab A
  have h2 := posCopyCount_le_floor_sq_div_four ha' hab' A
  omega

/-- Basic order bound for both dilation signs (`ℝ` version):
`M_P(A) ≤ (|A| - 1)^2 / 2`. -/
theorem copyCount_le_real_sq_div_two {a b : ℕ} (ha : 0 < a) (hab : a < b) (A : Finset ℤ) :
    (copyCount a b A : ℝ) ≤ ((A.card : ℝ) - 1) ^ 2 / 2 := by
  have hfl : ((copyCount a b A : ℤ) : ℝ) ≤
      ((2 * Int.floor (((A.card : ℝ) - 1) ^ 2 / 4) : ℤ) : ℝ) :=
    Int.cast_le.mpr (copyCount_le_two_mul_floor_sq_div_four ha hab A)
  have hle : (Int.floor (((A.card : ℝ) - 1) ^ 2 / 4) : ℝ) ≤ ((A.card : ℝ) - 1) ^ 2 / 4 :=
    Int.floor_le _
  push_cast at hfl
  linarith

private lemma two_dvd_mul_succ (r : ℕ) : 2 ∣ r * (r + 1) := by
  rcases Nat.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k * (2 * k + 1), by rw [hk]; ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by rw [hk]; ring⟩

private lemma sum_Icc_one_id : ∀ r : ℕ, ∑ d ∈ Finset.Icc 1 r, d = r * (r + 1) / 2
  | 0 => by simp
  | r + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega), sum_Icc_one_id r]
    obtain ⟨m, hm⟩ := two_dvd_mul_succ r
    rw [hm]
    have hm2 : (r + 1) * (r + 1 + 1) = 2 * (m + r + 1) := by linarith
    rw [hm2]
    omega

private lemma mul_succ_div_two_le (b r n : ℕ) (hbr : b * r ≤ n - 1) (hn : 1 ≤ n) :
    b * r * (r + 1) / 2 ≤ r * n := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hb_le : b ≤ n - 1 := le_trans (Nat.le_mul_of_pos_right b (Nat.pos_of_ne_zero hr)) hbr
    have h2 : b * r * (r + 1) ≤ 2 * (r * n) := by
      have hbr1 : b * (r + 1) ≤ 2 * n := by
        have : b * (r + 1) = b * r + b := by ring
        omega
      calc
        b * r * (r + 1) = r * (b * (r + 1)) := by ring
        _ ≤ r * (2 * n) := Nat.mul_le_mul_left r hbr1
        _ = 2 * (r * n) := by ring
    omega

private lemma sum_Icc_one_sub_mul {n b : ℕ} :
    ∑ d ∈ Finset.Icc 1 ((n - 1) / b), (n - b * d) =
      ((n - 1) / b) * n - b * ((n - 1) / b) * ((n - 1) / b + 1) / 2 := by
  set r := (n - 1) / b
  have hbr : b * r ≤ n - 1 := Nat.mul_div_le (n - 1) b
  have hsum_add :
      (∑ d ∈ Finset.Icc 1 r, (n - b * d)) + ∑ d ∈ Finset.Icc 1 r, (b * d) = r * n := by
    rw [← Finset.sum_add_distrib]
    have hconst : ∑ d ∈ Finset.Icc 1 r, (n - b * d + b * d) = ∑ _d ∈ Finset.Icc 1 r, n :=
      Finset.sum_congr rfl fun d hd ↦ by
        rw [Finset.mem_Icc] at hd
        have : b * d ≤ b * r := Nat.mul_le_mul_left b hd.2
        omega
    rw [hconst, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, Nat.nsmul_eq_mul]
  have hsum_mul : ∑ d ∈ Finset.Icc 1 r, (b * d) = b * r * (r + 1) / 2 := by
    rw [← Finset.mul_sum, sum_Icc_one_id]
    obtain ⟨m, hm⟩ := two_dvd_mul_succ r
    rw [mul_assoc, hm]
    have h1 : 2 * m / 2 = m := Nat.mul_div_cancel_left m (by decide)
    have h2 : b * (2 * m) / 2 = b * m := by
      rw [show b * (2 * m) = 2 * (b * m) by ring]
      exact Nat.mul_div_cancel_left (b * m) (by decide)
    rw [h1, h2]
  omega

/-- Exact interval formula for positive dilations (`ℕ` version):
for `0 < a < b` and `1 ≤ n`, `M_P^+([n]) = r n - b r (r + 1) / 2` where `r = (n - 1) / b`. -/
theorem posCopyCount_Icc_one {a b n : ℕ} (ha : 0 < a) (hab : a < b) (hn : 1 ≤ n) :
    posCopyCount a b (Finset.Icc 1 (n : ℤ)) =
      ((n - 1) / b) * n - b * ((n - 1) / b) * ((n - 1) / b + 1) / 2 := by
  have hb : 0 < b := ha.trans hab
  set r := (n - 1) / b
  have hbr : b * r ≤ n - 1 := Nat.mul_div_le (n - 1) b
  rw [posCopyCount_def]
  have hcard :
      (posCopyFinset a b (Finset.Icc 1 (n : ℤ))).card =
        ((Finset.Icc 1 r).sigma fun d ↦ Finset.Icc 1 (n - b * d)).card := by
    symm
    refine Finset.card_bij (fun p _ ↦ ((p.2 : ℤ), (p.1 : ℤ))) ?_ ?_ ?_
    · rintro ⟨d, x⟩ hp
      dsimp only
      simp only [mem_sigma, mem_Icc] at hp
      rcases hp with ⟨⟨hd1, hdr⟩, ⟨hx1, hxn⟩⟩
      rw [mem_posCopyFinset_iff hb]
      have hbd : b * d ≤ n - 1 := (Nat.mul_le_mul_left b hdr).trans hbr
      have hxbd : x + b * d ≤ n := by omega
      have hxad : x + a * d ≤ n := by
        have : a * d ≤ b * d := Nat.mul_le_mul_right d hab.le
        omega
      refine ⟨by positivity, ?_, ?_, ?_⟩ <;> rw [Finset.mem_Icc]
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by exact_mod_cast hxad⟩
      · exact ⟨by omega, by exact_mod_cast hxbd⟩
    · rintro ⟨d₁, x₁⟩ _ ⟨d₂, x₂⟩ _ heq
      rcases Prod.mk.inj heq with ⟨hx_eq, hd_eq⟩
      have hx' : x₁ = x₂ := Int.ofNat.inj hx_eq
      have hd' : d₁ = d₂ := Int.ofNat.inj hd_eq
      subst hx' hd'
      rfl
    · rintro ⟨x, d⟩ hq
      rw [mem_posCopyFinset_iff hb] at hq
      rcases hq with ⟨hd, hx_mem, _, hxb_mem⟩
      rw [Finset.mem_Icc] at hx_mem hxb_mem
      have hdZ : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd.le
      have hxZ : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (by omega)
      have hbd_le : b * d.toNat ≤ n - 1 := by
        zify
        rw [hdZ]
        omega
      have hdr : d.toNat ≤ r := (Nat.le_div_iff_mul_le hb).mpr (by rw [mul_comm]; exact hbd_le)
      refine ⟨⟨d.toNat, x.toNat⟩, ?_, Prod.ext hxZ hdZ⟩
      simp only [mem_sigma, mem_Icc]
      refine ⟨⟨by omega, hdr⟩, ⟨by omega, ?_⟩⟩
      have hxbd_nat : x.toNat + b * d.toNat ≤ n := by
        zify
        rw [hxZ, hdZ]
        omega
      omega
  rw [hcard, Finset.card_sigma]
  have hsum :
      ∑ d ∈ Finset.Icc 1 r, (Finset.Icc 1 (n - b * d)).card =
        ∑ d ∈ Finset.Icc 1 r, (n - b * d) :=
    Finset.sum_congr rfl fun d _ ↦ by simp
  rw [hsum]
  exact sum_Icc_one_sub_mul

/-- Exact interval formula for positive dilations (`ℝ` version):
for `0 < a < b` and `1 ≤ n`, `M_P^+([n]) = r * n - b * r * (r + 1) / 2` in `ℝ`. -/
theorem posCopyCount_Icc_one_real {a b n : ℕ} (ha : 0 < a) (hab : a < b) (hn : 1 ≤ n) :
    (posCopyCount a b (Finset.Icc 1 (n : ℤ)) : ℝ) =
      (((n - 1) / b : ℕ) : ℝ) * (n : ℝ) -
        (b : ℝ) * (((n - 1) / b : ℕ) : ℝ) * ((((n - 1) / b : ℕ) : ℝ) + 1) / 2 := by
  set r := (n - 1) / b
  have hle_sub := mul_succ_div_two_le b r n (Nat.mul_div_le (n - 1) b) hn
  rw [posCopyCount_Icc_one ha hab hn, Nat.cast_sub hle_sub]
  obtain ⟨m, hm⟩ := two_dvd_mul_succ r
  have hdiv : b * r * (r + 1) / 2 = b * m := by
    rw [mul_assoc, hm, show b * (2 * m) = 2 * (b * m) by ring]
    exact Nat.mul_div_cancel_left (b * m) (by decide)
  have hmR : (r : ℝ) * ((r : ℝ) + 1) = 2 * (m : ℝ) := by exact_mod_cast hm
  have hbm : (b : ℝ) * (r : ℝ) * ((r : ℝ) + 1) / 2 = (b : ℝ) * (m : ℝ) := by
    rw [mul_assoc, hmR]; ring
  rw [hdiv, hbm]
  push_cast
  rfl

/-- Exact interval formula for both dilation signs (`ℕ` version):
for `0 < a < b` and `1 ≤ n`, `M_P([n]) = 2 * r * n - b * r * (r + 1)` where `r = (n - 1) / b`. -/
theorem copyCount_Icc_one {a b n : ℕ} (ha : 0 < a) (hab : a < b) (hn : 1 ≤ n) :
    copyCount a b (Finset.Icc 1 (n : ℤ)) =
      2 * ((n - 1) / b) * n - b * ((n - 1) / b) * ((n - 1) / b + 1) := by
  rw [copyCount_eq_add_reflect ha hab]
  have ha' : 0 < b - a := Nat.sub_pos_of_lt hab
  have hab' : b - a < b := Nat.sub_lt (ha.trans hab) ha
  rw [posCopyCount_Icc_one ha hab hn, posCopyCount_Icc_one ha' hab' hn]
  set r := (n - 1) / b
  have hle_sub := mul_succ_div_two_le b r n (Nat.mul_div_le (n - 1) b) hn
  obtain ⟨m, hm⟩ := two_dvd_mul_succ r
  have hdiv : b * r * (r + 1) / 2 = b * m := by
    rw [mul_assoc, hm, show b * (2 * m) = 2 * (b * m) by ring]
    exact Nat.mul_div_cancel_left (b * m) (by decide)
  have hfull : b * r * (r + 1) = 2 * (b * m) := by rw [mul_assoc, hm]; ring
  rw [hdiv, hfull]
  have hassoc : 2 * r * n = 2 * (r * n) := by ring
  rw [hassoc]
  omega

/-- Exact interval formula for both dilation signs (`ℝ` version):
for `0 < a < b` and `1 ≤ n`, `M_P([n]) = 2 * r * n - b * r * (r + 1)` in `ℝ`. -/
theorem copyCount_Icc_one_real {a b n : ℕ} (ha : 0 < a) (hab : a < b) (hn : 1 ≤ n) :
    (copyCount a b (Finset.Icc 1 (n : ℤ)) : ℝ) =
      2 * (((n - 1) / b : ℕ) : ℝ) * (n : ℝ) -
        (b : ℝ) * (((n - 1) / b : ℕ) : ℝ) * ((((n - 1) / b : ℕ) : ℝ) + 1) := by
  rw [copyCount_eq_add_reflect ha hab, Nat.cast_add]
  have ha' : 0 < b - a := Nat.sub_pos_of_lt hab
  have hab' : b - a < b := Nat.sub_lt (ha.trans hab) ha
  rw [posCopyCount_Icc_one_real ha hab hn, posCopyCount_Icc_one_real ha' hab' hn]
  ring

/-- Explicit linear error bound for positive-dilation interval counts: for `0 < a < b` and
`1 ≤ n`, `|(M_P^+([n]) : ℝ) - n^2 / (2 b)| ≤ ((b + 1) / 2) * n`. -/
theorem abs_posCopyCount_Icc_one_sub_le {a b n : ℕ} (ha : 0 < a) (hab : a < b) (hn : 1 ≤ n) :
    |(posCopyCount a b (Finset.Icc 1 (n : ℤ)) : ℝ) - (n : ℝ) ^ 2 / (2 * (b : ℝ))| ≤
      ((b : ℝ) + 1) / 2 * (n : ℝ) := by
  have hb : 0 < b := ha.trans hab
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [posCopyCount_Icc_one_real ha hab hn]
  set r := (n - 1) / b
  have hbr_le : b * r ≤ n - 1 := Nat.mul_div_le (n - 1) b
  have hlt_br : n - 1 < b * (r + 1) := Nat.lt_mul_div_succ (n - 1) hb
  rw [mul_add, mul_one] at hlt_br
  have hbrR_le : (b : ℝ) * (r : ℝ) ≤ (n : ℝ) - 1 := by
    have : (b : ℝ) * (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : b * r + 1 ≤ n)
    linarith
  have hltR : (n : ℝ) ≤ (b : ℝ) * (r : ℝ) + (b : ℝ) := by
    exact_mod_cast (by omega : n ≤ b * r + b)
  set δ : ℝ := (n : ℝ) - (b : ℝ) * (r : ℝ)
  have hδ1 : 1 ≤ δ := by linarith
  have hδb : δ ≤ (b : ℝ) := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbr_nonneg : 0 ≤ (b : ℝ) * (r : ℝ) := by positivity
  have hid :
      2 * (b : ℝ) * ((r : ℝ) * (n : ℝ) - (b : ℝ) * (r : ℝ) * ((r : ℝ) + 1) / 2) =
        (n : ℝ) ^ 2 - δ ^ 2 - (b : ℝ) * ((n : ℝ) - δ) := by
    dsimp [δ]; ring
  have hnum_ge :
      (n : ℝ) ^ 2 - (b : ℝ) * ((b : ℝ) + 1) * (n : ℝ) ≤
        2 * (b : ℝ) * ((r : ℝ) * (n : ℝ) - (b : ℝ) * (r : ℝ) * ((r : ℝ) + 1) / 2) := by
    rw [hid]
    have hδsq : δ ^ 2 ≤ (b : ℝ) ^ 2 := by nlinarith
    have hb_n : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 * (n : ℝ) := by nlinarith
    nlinarith
  have hnum_le :
      2 * (b : ℝ) * ((r : ℝ) * (n : ℝ) - (b : ℝ) * (r : ℝ) * ((r : ℝ) + 1) / 2) ≤ (n : ℝ) ^ 2 := by
    rw [hid]
    nlinarith [sq_nonneg δ]
  have hmul_abs :
      |2 * (b : ℝ) * ((r : ℝ) * (n : ℝ) - (b : ℝ) * (r : ℝ) * ((r : ℝ) + 1) / 2) - (n : ℝ) ^ 2| ≤
        (b : ℝ) * ((b : ℝ) + 1) * (n : ℝ) := by
    refine abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hdiv_eq :
      (r : ℝ) * (n : ℝ) - (b : ℝ) * (r : ℝ) * ((r : ℝ) + 1) / 2 - (n : ℝ) ^ 2 / (2 * (b : ℝ)) =
        (2 * (b : ℝ) * ((r : ℝ) * (n : ℝ) - (b : ℝ) * (r : ℝ) * ((r : ℝ) + 1) / 2) - (n : ℝ) ^ 2) /
          (2 * (b : ℝ)) := by
    field_simp [hbR.ne']
  rw [hdiv_eq, abs_div, abs_of_pos (by positivity : 0 < 2 * (b : ℝ)), div_le_iff₀ (by positivity)]
  linarith [hmul_abs, show ((b : ℝ) + 1) / 2 * (n : ℝ) * (2 * (b : ℝ)) =
    (b : ℝ) * ((b : ℝ) + 1) * (n : ℝ) by ring]

/-- Big-O interval asymptotic for positive dilations:
`M_P^+([n]) - n^2 / (2 b) = O_P(n)` as `n → ∞`. -/
theorem posCopyCount_Icc_one_sub_isBigO {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    (fun n : ℕ ↦ (posCopyCount a b (Finset.Icc 1 (n : ℤ)) : ℝ) -
        (n : ℝ) ^ 2 / (2 * (b : ℝ))) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨((b : ℝ) + 1) / 2, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  simpa [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))] using
    abs_posCopyCount_Icc_one_sub_le ha hab hn

/-- Explicit linear error bound for both-signs interval counts: for `0 < a < b` and `1 ≤ n`,
`|(M_P([n]) : ℝ) - n^2 / b| ≤ (b + 1) * n`. -/
theorem abs_copyCount_Icc_one_sub_le {a b n : ℕ} (ha : 0 < a) (hab : a < b) (hn : 1 ≤ n) :
    |(copyCount a b (Finset.Icc 1 (n : ℤ)) : ℝ) - (n : ℝ) ^ 2 / (b : ℝ)| ≤
      ((b : ℝ) + 1) * (n : ℝ) := by
  have hb : 0 < b := ha.trans hab
  have ha' : 0 < b - a := Nat.sub_pos_of_lt hab
  have hab' : b - a < b := Nat.sub_lt hb ha
  have hb_ne : (b : ℝ) ≠ 0 := by positivity
  rw [copyCount_eq_add_reflect ha hab, Nat.cast_add]
  have hid :
      (posCopyCount a b (Finset.Icc 1 (n : ℤ)) : ℝ) +
          (posCopyCount (b - a) b (Finset.Icc 1 (n : ℤ)) : ℝ) - (n : ℝ) ^ 2 / (b : ℝ) =
        ((posCopyCount a b (Finset.Icc 1 (n : ℤ)) : ℝ) - (n : ℝ) ^ 2 / (2 * (b : ℝ))) +
          ((posCopyCount (b - a) b (Finset.Icc 1 (n : ℤ)) : ℝ) -
            (n : ℝ) ^ 2 / (2 * (b : ℝ))) := by
    field_simp [hb_ne]; ring
  rw [hid]
  exact (abs_add_le _ _).trans (by
    linarith [abs_posCopyCount_Icc_one_sub_le ha hab hn,
      abs_posCopyCount_Icc_one_sub_le ha' hab' hn])

/-- Big-O interval asymptotic for both dilation signs:
`M_P([n]) - n^2 / b = O_P(n)` as `n → ∞`. -/
theorem copyCount_Icc_one_sub_isBigO {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    (fun n : ℕ ↦ (copyCount a b (Finset.Icc 1 (n : ℤ)) : ℝ) - (n : ℝ) ^ 2 / (b : ℝ))
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨(b : ℝ) + 1, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  simpa [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))] using
    abs_copyCount_Icc_one_sub_le ha hab hn

/-- Asymptotic limit of the interval count for positive dilations:
`M_P^+([n]) / n^2 → 1 / (2 b)` as `n → ∞`. -/
theorem tendsto_posCopyCount_Icc_one_div_sq {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    Filter.Tendsto
      (fun n : ℕ ↦ (posCopyCount a b (Finset.Icc 1 (n : ℤ)) : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop (𝓝 (1 / (2 * (b : ℝ)))) := by
  have hb : 0 < b := ha.trans hab
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hlow_t :
      Filter.Tendsto (fun n : ℕ ↦ 1 / (2 * (b : ℝ)) - ((b : ℝ) + 1) / 2 / (n : ℝ))
        Filter.atTop (𝓝 (1 / (2 * (b : ℝ)))) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (((b : ℝ) + 1) / 2))
  have hup_t :
      Filter.Tendsto (fun n : ℕ ↦ 1 / (2 * (b : ℝ)) + ((b : ℝ) + 1) / 2 / (n : ℝ))
        Filter.atTop (𝓝 (1 / (2 * (b : ℝ)))) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (((b : ℝ) + 1) / 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_t hup_t ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hbound := (abs_sub_le_iff.mp (abs_posCopyCount_Icc_one_sub_le ha hab hn)).2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [le_div_iff₀ (by positivity)]
    have hid :
        (1 / (2 * (b : ℝ)) - ((b : ℝ) + 1) / 2 / (n : ℝ)) * (n : ℝ) ^ 2 =
          (n : ℝ) ^ 2 / (2 * (b : ℝ)) - ((b : ℝ) + 1) / 2 * (n : ℝ) := by
      field_simp [hbR.ne', hn_pos.ne']
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hbound := (abs_sub_le_iff.mp (abs_posCopyCount_Icc_one_sub_le ha hab hn)).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)]
    have hid :
        (1 / (2 * (b : ℝ)) + ((b : ℝ) + 1) / 2 / (n : ℝ)) * (n : ℝ) ^ 2 =
          (n : ℝ) ^ 2 / (2 * (b : ℝ)) + ((b : ℝ) + 1) / 2 * (n : ℝ) := by
      field_simp [hbR.ne', hn_pos.ne']
    linarith

/-- Asymptotic limit of the interval count for both dilation signs:
`M_P([n]) / n^2 → 1 / b` as `n → ∞`. -/
theorem tendsto_copyCount_Icc_one_div_sq {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    Filter.Tendsto
      (fun n : ℕ ↦ (copyCount a b (Finset.Icc 1 (n : ℤ)) : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop (𝓝 (1 / (b : ℝ))) := by
  have hb : 0 < b := ha.trans hab
  have ha' : 0 < b - a := Nat.sub_pos_of_lt hab
  have hab' : b - a < b := Nat.sub_lt hb ha
  have hsum_fn :
      (fun n : ℕ ↦ (copyCount a b (Finset.Icc 1 (n : ℤ)) : ℝ) / (n : ℝ) ^ 2) =
        fun n : ℕ ↦
          (posCopyCount a b (Finset.Icc 1 (n : ℤ)) : ℝ) / (n : ℝ) ^ 2 +
            (posCopyCount (b - a) b (Finset.Icc 1 (n : ℤ)) : ℝ) / (n : ℝ) ^ 2 := by
    funext n
    rw [copyCount_eq_add_reflect ha hab, Nat.cast_add, add_div]
  rw [hsum_fn]
  have hb_ne : (b : ℝ) ≠ 0 := by positivity
  have hlim : 1 / (2 * (b : ℝ)) + 1 / (2 * (b : ℝ)) = 1 / (b : ℝ) := by
    field_simp [hb_ne]; ring
  rw [← hlim]
  exact (tendsto_posCopyCount_Icc_one_div_sq ha hab).add
    (tendsto_posCopyCount_Icc_one_div_sq ha' hab')

/-- Interval lower bound for `γ_P^+`: `1 / (2 b) ≤ posCopyDensity a b` when `0 < a < b`. -/
theorem one_div_two_mul_le_posCopyDensity {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    1 / (2 * (b : ℝ)) ≤ posCopyDensity a b := by
  rw [posCopyDensity_def]
  have htend := tendsto_posCopyCount_Icc_one_div_sq ha hab
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (posCopyCount a b (Finset.Icc 1 (n : ℤ)) : ℝ) / (n : ℝ) ^ 2 ≤
        (maxPosCopyCount a b n : ℝ) / (n : ℝ) ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hcard : (Finset.Icc (1 : ℤ) (n : ℤ)).card = n := by rw [Int.card_Icc]; omega
    have hle := posCopyCount_le_maxPosCopyCount ha hab (Finset.Icc 1 (n : ℤ))
    rw [hcard] at hle
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity)
  rw [← htend.limsup_eq]
  exact Filter.limsup_le_limsup hev
    (Filter.isCoboundedUnder_le_of_le Filter.atTop fun _ ↦ by positivity)
    (isBoundedUnder_le_posCopyDensity_seq ha hab)

/-- Basic order upper bound for `γ_P^+`: `posCopyDensity a b ≤ 1 / 4` when `0 < a < b`. -/
theorem posCopyDensity_le_quarter {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    posCopyDensity a b ≤ 1 / 4 := by
  refine posCopyDensity_le_of_quad_bound ha hab (c := 1 / 4) (L := 0) fun A hAne ↦ ?_
  have hA1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hAne
  exact (posCopyCount_le_real_sq_div_four ha hab A).trans (by nlinarith)

/-- Interval lower bound for `γ_P`: `1 / b ≤ copyDensity a b` when `0 < a < b`. -/
theorem one_div_le_copyDensity {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    1 / (b : ℝ) ≤ copyDensity a b := by
  rw [copyDensity_def]
  have htend := tendsto_copyCount_Icc_one_div_sq ha hab
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (copyCount a b (Finset.Icc 1 (n : ℤ)) : ℝ) / (n : ℝ) ^ 2 ≤
        (maxCopyCount a b n : ℝ) / (n : ℝ) ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hcard : (Finset.Icc (1 : ℤ) (n : ℤ)).card = n := by rw [Int.card_Icc]; omega
    have hle := copyCount_le_maxCopyCount ha hab (Finset.Icc 1 (n : ℤ))
    rw [hcard] at hle
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity)
  rw [← htend.limsup_eq]
  exact Filter.limsup_le_limsup hev
    (Filter.isCoboundedUnder_le_of_le Filter.atTop fun _ ↦ by positivity)
    (isBoundedUnder_le_copyDensity_seq ha hab)

/-- Basic order upper bound for `γ_P`: `copyDensity a b ≤ 1 / 2` when `0 < a < b`. -/
theorem copyDensity_le_half {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    copyDensity a b ≤ 1 / 2 := by
  refine copyDensity_le_of_quad_bound ha hab (c := 1 / 2) (L := 0) fun A hAne ↦ ?_
  have hA1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hAne
  exact (copyCount_le_real_sq_div_two ha hab A).trans (by nlinarith)

/-- Exact positive-dilation asymptotic density `γ_{\{0, 1, 2\}}^+ = 1 / 4`. -/
theorem posCopyDensity_one_two : posCopyDensity 1 2 = 1 / 4 := by
  refine le_antisymm (posCopyDensity_le_quarter (by decide) (by decide)) ?_
  have h := one_div_two_mul_le_posCopyDensity (a := 1) (b := 2) (by decide) (by decide)
  norm_num at h
  exact h

/-- Exact both-signs asymptotic density `γ_{\{0, 1, 2\}} = 1 / 2`. -/
theorem copyDensity_one_two : copyDensity 1 2 = 1 / 2 := by
  refine le_antisymm (copyDensity_le_half (by decide) (by decide)) ?_
  have h := one_div_le_copyDensity (a := 1) (b := 2) (by decide) (by decide)
  norm_num at h
  exact h

/-- Interval lower bound for `{0, 1, 3}`: `1 / 3 ≤ γ_{\{0, 1, 3\}}`. -/
theorem one_third_le_copyDensity_one_three : 1 / 3 ≤ copyDensity 1 3 := by
  have h := one_div_le_copyDensity (a := 1) (b := 3) (by decide) (by decide)
  norm_num at h
  exact h

end Benchmarks

end Papers.arxiv_2609_02308
