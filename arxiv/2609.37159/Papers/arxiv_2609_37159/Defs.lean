module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Carlucci, Andrea D'Amico, "An
   equivalent form of Hindman's Theorem", arXiv:2609.37159, https://arxiv.org/abs/2609.37159.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.PNat.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Definitions, Alternating Difference Sums, and Statements for Carlucci--D'Amico

This module formalizes the foundational definitions, statement of Hindman's finite sums theorem,
statement of Theorem A, and the non-invariant coloring counterexample from Section 1 of
Carlucci and D'Amico, *An equivalent form of Hindman's Theorem* (`arXiv:2609.37159`).

## Main declarations

- `Papers.arxiv_2609_37159.finiteSums`, `Papers.arxiv_2609_37159.finiteSumsPNat`:
  the set `FS(X)` of finite non-empty sums of distinct elements from a set `X`.
- `Papers.arxiv_2609_37159.evenFiniteSubsets`:
  the family `E(X)` of all finite non-empty subsets of `X` with even cardinality.
- `Papers.arxiv_2609_37159.altDiffSum`:
  the alternating sum of consecutive differences `A(Y) = ∑ i = 1 .. n, (y_{2i} - y_{2i-1})`
  for a finite set `Y` enumerated in increasing order.
- `Papers.arxiv_2609_37159.IsAltSumInvariant`:
  invariance of a coloring `f` on `E(ℕ)` under equality of `altDiffSum`.
- `Papers.arxiv_2609_37159.HindmanFiniteSums`, `Papers.arxiv_2609_37159.TheoremA`,
  `Papers.arxiv_2609_37159.TheoremASubtype`, `Papers.arxiv_2609_37159.theoremA_iff_subtype`:
  formal statements of Hindman's finite sums theorem and Theorem A.
- `Papers.arxiv_2609_37159.modThreeCardColoring`,
  `Papers.arxiv_2609_37159.not_isAltSumInvariant_modThreeCardColoring`,
  `Papers.arxiv_2609_37159.not_monochromatic_modThreeCardColoring`,
  `Papers.arxiv_2609_37159.theoremA_false_without_invariance`:
  the modulo-3 cardinality 2-coloring demonstrating that Theorem A fails without invariance.

## Source correspondence

Corresponds to Section 1 (`Introduction`) of `ht_eq_noap.tex`:
- `FS(X)` and `E(X)`: `finiteSums`, `finiteSumsPNat`, `evenFiniteSubsets`.
- `A(Y)` and invariant colorings: `altDiffSum`, `IsAltSumInvariant`.
- Hindman's finite sums theorem and Theorem A: `HindmanFiniteSums`, `TheoremA`,
  `TheoremASubtype`, `theoremA_iff_subtype`.
- Non-invariant 2-coloring counterexample: `modThreeCardColoring`,
  `not_isAltSumInvariant_modThreeCardColoring`, `not_monochromatic_modThreeCardColoring`,
  `theoremA_false_without_invariance`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2609_37159

/-! ### 1. Finite non-empty subset sums `FS(X)` and even-cardinality finite subsets `E(X)` -/

/-- The set `FS(X)` of all finite non-empty sums of distinct elements from `X : Set ℕ`. -/
def finiteSums (X : Set ℕ) : Set ℕ :=
  {m : ℕ | ∃ F : Finset ℕ, F.Nonempty ∧ (F : Set ℕ) ⊆ X ∧ ∑ y ∈ F, y = m}

/-- Definitional equality for `finiteSums`. -/
theorem finiteSums_def (X : Set ℕ) :
    finiteSums X = {m : ℕ | ∃ F : Finset ℕ, F.Nonempty ∧ (F : Set ℕ) ⊆ X ∧ ∑ y ∈ F, y = m} :=
  rfl

/-- Membership characterization for `finiteSums`. -/
@[simp, grind =] theorem mem_finiteSums_iff {X : Set ℕ} {m : ℕ} :
    m ∈ finiteSums X ↔ ∃ F : Finset ℕ, F.Nonempty ∧ (F : Set ℕ) ⊆ X ∧ ∑ y ∈ F, y = m :=
  Iff.rfl

/-- Inclusion monotonicity for `finiteSums`. -/
theorem finiteSums_mono {X Y : Set ℕ} (hXY : X ⊆ Y) : finiteSums X ⊆ finiteSums Y := by
  rintro m ⟨F, hF_ne, hFX, rfl⟩
  exact ⟨F, hF_ne, hFX.trans hXY, rfl⟩

/-- The set `FS(X)` of all finite non-empty sums of distinct positive integers from `X : Set ℕ+`. -/
def finiteSumsPNat (X : Set ℕ+) : Set ℕ+ :=
  {m : ℕ+ | ∃ F : Finset ℕ+, F.Nonempty ∧ (F : Set ℕ+) ⊆ X ∧ ∑ y ∈ F, (y : ℕ) = (m : ℕ)}

/-- Definitional equality for `finiteSumsPNat`. -/
theorem finiteSumsPNat_def (X : Set ℕ+) :
    finiteSumsPNat X =
      {m : ℕ+ | ∃ F : Finset ℕ+, F.Nonempty ∧ (F : Set ℕ+) ⊆ X ∧ ∑ y ∈ F, (y : ℕ) = (m : ℕ)} :=
  rfl

/-- Membership characterization for `finiteSumsPNat`. -/
@[simp, grind =] theorem mem_finiteSumsPNat_iff {X : Set ℕ+} {m : ℕ+} :
    m ∈ finiteSumsPNat X ↔
      ∃ F : Finset ℕ+, F.Nonempty ∧ (F : Set ℕ+) ⊆ X ∧ ∑ y ∈ F, (y : ℕ) = (m : ℕ) :=
  Iff.rfl

/-- Inclusion monotonicity for `finiteSumsPNat`. -/
theorem finiteSumsPNat_mono {X Y : Set ℕ+} (hXY : X ⊆ Y) :
    finiteSumsPNat X ⊆ finiteSumsPNat Y := by
  rintro m ⟨F, hF_ne, hFX, hsum⟩
  exact ⟨F, hF_ne, hFX.trans hXY, hsum⟩

/-- Characterization of `finiteSumsPNat (Set.range x)` via non-empty index `Finset ℕ` when `x`
is injective. -/
theorem mem_finiteSumsPNat_range_iff_of_injective {x : ℕ → ℕ+} (hx : Function.Injective x)
    {m : ℕ+} :
    m ∈ finiteSumsPNat (Set.range x) ↔
      ∃ H : Finset ℕ, H.Nonempty ∧ ∑ j ∈ H, (x j : ℕ) = (m : ℕ) := by
  classical
  constructor
  · rintro ⟨F, hF_ne, hFX, hsum⟩
    have hsub : ∀ y ∈ F, ∃ j : ℕ, x j = y := fun y hy ↦ hFX hy
    choose g hg using fun y : F ↦ hsub y.1 y.2
    let H : Finset ℕ := F.attach.image g
    have hH_ne : H.Nonempty := by
      obtain ⟨y, hy⟩ := hF_ne
      exact ⟨g ⟨y, hy⟩, Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach F _, rfl⟩⟩
    have himg : H.image x = F := by
      ext y
      simp only [H, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨j, ⟨z, hz, rfl⟩, rfl⟩
        rw [hg ⟨z, hz⟩]
        exact hz
      · intro hy
        exact ⟨g ⟨y, hy⟩, ⟨y, hy, rfl⟩, hg ⟨y, hy⟩⟩
    refine ⟨H, hH_ne, ?_⟩
    rw [← himg, Finset.sum_image] at hsum
    · exact hsum
    · intro a _ b _ hab
      exact hx hab
  · rintro ⟨H, hH_ne, hsum⟩
    refine ⟨H.image x, hH_ne.image x, ?_, ?_⟩
    · intro y hy
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨j, rfl⟩
    · rw [Finset.sum_image]
      · exact hsum
      · intro a _ b _ hab
        exact hx hab

/-- Bridge between `finiteSumsPNat (Set.range x)` and `finiteSums` of `(x · : ℕ)` for an
injective sequence `x : ℕ → ℕ+`. -/
theorem coe_mem_finiteSums_range_iff_of_injective {x : ℕ → ℕ+} (hx : Function.Injective x)
    {m : ℕ+} :
    (m : ℕ) ∈ finiteSums (Set.range (fun j ↦ (x j : ℕ))) ↔ m ∈ finiteSumsPNat (Set.range x) := by
  classical
  have hx_coe : Function.Injective (fun j ↦ (x j : ℕ)) :=
    fun a b h ↦ hx (PNat.coe_inj.mp h)
  rw [mem_finiteSumsPNat_range_iff_of_injective hx, mem_finiteSums_iff]
  constructor
  · rintro ⟨F, hF_ne, hFX, hsum⟩
    choose g hg using fun y : F ↦ hFX y.2
    let H : Finset ℕ := F.attach.image g
    have hH_ne : H.Nonempty := by
      obtain ⟨y, hy⟩ := hF_ne
      exact ⟨g ⟨y, hy⟩, Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach F _, rfl⟩⟩
    have himg : H.image (fun j ↦ (x j : ℕ)) = F := by
      ext y
      simp only [H, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨j, ⟨z, hz, rfl⟩, rfl⟩
        have hgz : (x (g ⟨z, hz⟩) : ℕ) = z := hg ⟨z, hz⟩
        rw [hgz]
        exact hz
      · intro hy
        exact ⟨g ⟨y, hy⟩, ⟨y, hy, rfl⟩, hg ⟨y, hy⟩⟩
    refine ⟨H, hH_ne, ?_⟩
    rw [← himg, Finset.sum_image] at hsum
    · exact hsum
    · intro a _ b _ hab
      exact hx_coe hab
  · rintro ⟨H, hH_ne, hsum⟩
    refine ⟨H.image (fun j ↦ (x j : ℕ)), hH_ne.image _, ?_, ?_⟩
    · intro y hy
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨j, rfl⟩
    · rw [Finset.sum_image]
      · exact hsum
      · intro a _ b _ hab
        exact hx_coe hab

/-- The set `E(X)` of all finite non-empty subsets of `X : Set ℕ` with even cardinality. -/
def evenFiniteSubsets (X : Set ℕ) : Set (Finset ℕ) :=
  {Y : Finset ℕ | Y.Nonempty ∧ Even Y.card ∧ (Y : Set ℕ) ⊆ X}

/-- Definitional equality for `evenFiniteSubsets`. -/
theorem evenFiniteSubsets_def (X : Set ℕ) :
    evenFiniteSubsets X = {Y : Finset ℕ | Y.Nonempty ∧ Even Y.card ∧ (Y : Set ℕ) ⊆ X} :=
  rfl

/-- Membership characterization for `evenFiniteSubsets`. -/
@[simp, grind =] theorem mem_evenFiniteSubsets_iff {X : Set ℕ} {Y : Finset ℕ} :
    Y ∈ evenFiniteSubsets X ↔ Y.Nonempty ∧ Even Y.card ∧ (Y : Set ℕ) ⊆ X :=
  Iff.rfl

/-- Inclusion monotonicity for `evenFiniteSubsets`. -/
theorem evenFiniteSubsets_mono {X Z : Set ℕ} (hXZ : X ⊆ Z) :
    evenFiniteSubsets X ⊆ evenFiniteSubsets Z := by
  rintro Y ⟨hY_ne, hY_even, hYX⟩
  exact ⟨hY_ne, hY_even, hYX.trans hXZ⟩

/-! ### 2. Alternating sum of consecutive differences `A(Y)` and invariant colorings -/

/-- The alternating sum of consecutive differences `A(Y) = ∑ i = 1 .. n, (y_{2i} - y_{2i-1})`
where `{y_1 < y_2 < ... < y_{2n}}` is the increasing enumeration of `Y : Finset ℕ`. -/
def altDiffSum (Y : Finset ℕ) : ℕ :=
  let e := Y.orderEmbOfFin rfl
  ∑ i : Fin (Y.card / 2),
    (e ⟨2 * i.1 + 1, by omega⟩ - e ⟨2 * i.1, by omega⟩)

/-- Definitional equality for `altDiffSum`. -/
theorem altDiffSum_def (Y : Finset ℕ) :
    altDiffSum Y =
      let e := Y.orderEmbOfFin rfl
      ∑ i : Fin (Y.card / 2),
        (e ⟨2 * i.1 + 1, by omega⟩ - e ⟨2 * i.1, by omega⟩) :=
  rfl

private lemma altDiffSum_eq_sum_of_card_eq {Y : Finset ℕ} {k : ℕ} (hcard : Y.card = k)
    {f : Fin k → ℕ} (hf_mem : ∀ x, f x ∈ Y) (hf_mono : StrictMono f) :
    altDiffSum Y =
      ∑ i : Fin (k / 2), (f ⟨2 * i.1 + 1, by omega⟩ - f ⟨2 * i.1, by omega⟩) := by
  rcases hcard with rfl
  have heq_f : f = Y.orderEmbOfFin rfl :=
    Finset.orderEmbOfFin_unique rfl hf_mem hf_mono
  rw [altDiffSum_def, heq_f]

/-- Formula for `altDiffSum Y` when `Y.card = 2 * n` and `f : Fin (2 * n) → ℕ` is any strictly
increasing enumeration of `Y`. -/
theorem altDiffSum_eq_sum_of_strictMono {Y : Finset ℕ} {n : ℕ} (hcard : Y.card = 2 * n)
    {f : Fin (2 * n) → ℕ} (hf_mem : ∀ x, f x ∈ Y) (hf_mono : StrictMono f) :
    altDiffSum Y =
      ∑ i : Fin n, (f ⟨2 * i.1 + 1, by omega⟩ - f ⟨2 * i.1, by omega⟩) := by
  rw [altDiffSum_eq_sum_of_card_eq hcard hf_mem hf_mono]
  refine Finset.sum_bij (fun i _ ↦ ⟨i.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- Evaluation of `altDiffSum` on a two-element set `{a, b}` with `a < b`. -/
@[simp] theorem altDiffSum_pair {a b : ℕ} (hab : a < b) : altDiffSum {a, b} = b - a := by
  have hcard : ({a, b} : Finset ℕ).card = 2 * 1 := Finset.card_pair hab.ne
  let f : Fin 2 → ℕ := fun i ↦ if i.1 = 0 then a else b
  have hf_mem : ∀ x : Fin 2, f x ∈ ({a, b} : Finset ℕ) := by
    intro x
    fin_cases x <;> simp [f]
  have hf_mono : StrictMono f := by
    intro x y hxy
    fin_cases x <;> fin_cases y
    · exact absurd hxy (lt_irrefl 0)
    · simpa [f] using hab
    · exact absurd hxy (by decide)
    · exact absurd hxy (lt_irrefl 1)
  rw [altDiffSum_eq_sum_of_strictMono hcard hf_mem hf_mono]
  simp [f]

/-- Evaluation of `altDiffSum` on `{0, x}` for `0 < x`. -/
theorem altDiffSum_zero_pair {x : ℕ} (hx : 0 < x) : altDiffSum {0, x} = x := by
  rw [altDiffSum_pair hx, Nat.sub_zero]

/-- For every non-empty finite set `Y` of even cardinality, `0 < altDiffSum Y`. -/
theorem altDiffSum_pos {Y : Finset ℕ} (hY : Y.Nonempty) (hEven : Even Y.card) :
    0 < altDiffSum Y := by
  obtain ⟨n, hn⟩ := hEven
  have hcard_pos : 0 < Y.card := Finset.card_pos.mpr hY
  have hn_pos : 0 < n := by omega
  rw [altDiffSum_def]
  let i0 : Fin (Y.card / 2) := ⟨0, by omega⟩
  have hlt : (Y.orderEmbOfFin rfl) ⟨2 * i0.1, by omega⟩ <
      (Y.orderEmbOfFin rfl) ⟨2 * i0.1 + 1, by omega⟩ :=
    (Y.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hterm : 0 < (Y.orderEmbOfFin rfl) ⟨2 * i0.1 + 1, by omega⟩ -
      (Y.orderEmbOfFin rfl) ⟨2 * i0.1, by omega⟩ :=
    Nat.sub_pos_of_lt hlt
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (f := fun i : Fin (Y.card / 2) ↦
      (Y.orderEmbOfFin rfl) ⟨2 * i.1 + 1, by omega⟩ -
      (Y.orderEmbOfFin rfl) ⟨2 * i.1, by omega⟩)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i0))

/-- Shift invariance of `altDiffSum`: translating every element of `Y` by `c : ℕ` preserves
`altDiffSum`. -/
theorem altDiffSum_image_add (Y : Finset ℕ) (c : ℕ) :
    altDiffSum (Y.image (· + c)) = altDiffSum Y := by
  have hinj : Function.Injective (fun y : ℕ ↦ y + c) := fun a b h ↦ add_right_cancel h
  have hcard : (Y.image (· + c)).card = Y.card := Finset.card_image_of_injective Y hinj
  let f : Fin Y.card → ℕ := fun i ↦ Y.orderEmbOfFin rfl i + c
  have hf_mem : ∀ i, f i ∈ Y.image (· + c) := fun i ↦
    Finset.mem_image.mpr ⟨Y.orderEmbOfFin rfl i, Finset.orderEmbOfFin_mem Y rfl i, rfl⟩
  have hf_mono : StrictMono f := fun a b hab ↦
    Nat.add_lt_add_right ((Y.orderEmbOfFin rfl).strictMono hab) c
  rw [altDiffSum_eq_sum_of_card_eq hcard hf_mem hf_mono, altDiffSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [f]
  omega

/-- Block formula for `altDiffSum` on a strictly ordered disjoint union of pairs `{u v, w v}`
for `v : Fin n`. -/
theorem altDiffSum_biUnion_pairs {n : ℕ} (u w : Fin n → ℕ)
    (huw : ∀ v : Fin n, u v < w v)
    (hsep : ∀ v₁ v₂ : Fin n, v₁ < v₂ → w v₁ < u v₂) :
    let Y := Finset.univ.biUnion (fun v : Fin n ↦ ({u v, w v} : Finset ℕ))
    Y.card = 2 * n ∧ altDiffSum Y = ∑ v : Fin n, (w v - u v) := by
  classical
  intro Y
  let f : Fin (2 * n) → ℕ := fun x ↦
    if x.1 % 2 = 0 then u ⟨x.1 / 2, by omega⟩ else w ⟨x.1 / 2, by omega⟩
  have hf_mono : StrictMono f := by
    intro x y hxy
    have hq_le : x.1 / 2 ≤ y.1 / 2 := Nat.div_le_div_right hxy.le
    rcases eq_or_lt_of_le hq_le with hq_eq | hq_lt
    · have hfin : (⟨x.1 / 2, by omega⟩ : Fin n) = ⟨y.1 / 2, by omega⟩ := Fin.ext hq_eq
      dsimp only [f]
      split_ifs with hx_mod hy_mod
      · omega
      · rw [hfin]; exact huw ⟨y.1 / 2, by omega⟩
      · omega
      · omega
    · have hx_le : f x ≤ w ⟨x.1 / 2, by omega⟩ := by
        dsimp only [f]
        split_ifs
        · exact (huw _).le
        · exact le_rfl
      have hy_ge : u ⟨y.1 / 2, by omega⟩ ≤ f y := by
        dsimp only [f]
        split_ifs
        · exact le_rfl
        · exact (huw _).le
      exact lt_of_le_of_lt hx_le (lt_of_lt_of_le (hsep _ _ hq_lt) hy_ge)
  have himg : Finset.univ.image f = Y := by
    ext z
    simp only [Y, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨⟨x.1 / 2, by omega⟩, ?_⟩
      dsimp only [f]
      split_ifs <;> simp
    · rintro ⟨v, hz⟩
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · refine ⟨⟨2 * v.1, by omega⟩, ?_⟩
        dsimp only [f]
        have hm : (2 * v.1) % 2 = 0 := by omega
        have hd : (2 * v.1) / 2 = v.1 := by omega
        simp [hm, hd]
      · rw [Finset.mem_singleton] at hz'
        subst hz'
        refine ⟨⟨2 * v.1 + 1, by omega⟩, ?_⟩
        dsimp only [f]
        have hd : (2 * v.1 + 1) / 2 = v.1 := by omega
        simp [hd]
  have hcard : Y.card = 2 * n := by
    rw [← himg, Finset.card_image_of_injective _ hf_mono.injective, Finset.card_univ,
      Fintype.card_fin]
  have hf_mem : ∀ x : Fin (2 * n), f x ∈ Y := fun x ↦
    himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ x)
  refine ⟨hcard, ?_⟩
  rw [altDiffSum_eq_sum_of_strictMono hcard hf_mem hf_mono]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  dsimp only [f]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  congr 2 <;> ext <;> dsimp <;> omega

/-- Representation of `altDiffSum Y` for `Y ∈ evenFiniteSubsets (Set.range s)` along a strictly
increasing sequence `s : ℕ → ℕ`. -/
theorem exists_strictMono_indices_altDiffSum {s : ℕ → ℕ} (hs : StrictMono s)
    {Y : Finset ℕ} (hY : Y ∈ evenFiniteSubsets (Set.range s)) :
    ∃ (n : ℕ) (j : Fin (2 * n) → ℕ),
      0 < n ∧ StrictMono j ∧
      altDiffSum Y = ∑ i : Fin n, (s (j ⟨2 * i.1 + 1, by omega⟩) - s (j ⟨2 * i.1, by omega⟩)) := by
  obtain ⟨hY_ne, ⟨n, hn⟩, hYs⟩ := hY
  have hcard : Y.card = 2 * n := by omega
  have hn_pos : 0 < n := by
    have := Finset.card_pos.mpr hY_ne
    omega
  let e := Y.orderEmbOfFin hcard
  have he_mem : ∀ x : Fin (2 * n), ∃ k : ℕ, s k = e x :=
    fun x ↦ hYs (Finset.orderEmbOfFin_mem Y hcard x)
  choose j hj using he_mem
  have hj_mono : StrictMono j := by
    intro a b hab
    exact hs.lt_iff_lt.mp (by rw [hj a, hj b]; exact e.strictMono hab)
  have hf_mem : ∀ x : Fin (2 * n), s (j x) ∈ Y := fun x ↦
    hj x ▸ Finset.orderEmbOfFin_mem Y hcard x
  refine ⟨n, j, hn_pos, hj_mono, ?_⟩
  rw [altDiffSum_eq_sum_of_strictMono hcard hf_mem (hs.comp hj_mono)]

/-- A coloring `f : Finset ℕ → α` is invariant if `f Y = f Z` whenever
`Y, Z ∈ evenFiniteSubsets Set.univ` satisfy `altDiffSum Y = altDiffSum Z`. -/
def IsAltSumInvariant {α : Type*} (f : Finset ℕ → α) : Prop :=
  ∀ ⦃Y Z : Finset ℕ⦄,
    Y ∈ evenFiniteSubsets Set.univ →
    Z ∈ evenFiniteSubsets Set.univ →
    altDiffSum Y = altDiffSum Z →
    f Y = f Z

/-- Definitional equality for `IsAltSumInvariant`. -/
theorem isAltSumInvariant_def {α : Type*} (f : Finset ℕ → α) :
    IsAltSumInvariant f =
      (∀ ⦃Y Z : Finset ℕ⦄,
        Y ∈ evenFiniteSubsets Set.univ →
        Z ∈ evenFiniteSubsets Set.univ →
        altDiffSum Y = altDiffSum Z →
        f Y = f Z) :=
  rfl

/-- Unfolding equivalence for `IsAltSumInvariant`. -/
@[simp, grind =] theorem isAltSumInvariant_iff {α : Type*} {f : Finset ℕ → α} :
    IsAltSumInvariant f ↔
      ∀ ⦃Y Z : Finset ℕ⦄,
        Y ∈ evenFiniteSubsets Set.univ →
        Z ∈ evenFiniteSubsets Set.univ →
        altDiffSum Y = altDiffSum Z →
        f Y = f Z :=
  Iff.rfl

/-! ### 3. Statements of Hindman's finite sums theorem and Theorem A -/

/-- **Hindman's finite sums theorem**: every finite coloring `c : ℕ+ → Fin k` of the positive
integers admits an infinite strictly increasing sequence `x : ℕ → ℕ+` of positive integers such
that all finite non-empty sums of distinct elements from `x` have the same color under `c`. -/
def HindmanFiniteSums : Prop :=
  ∀ (k : ℕ) (c : ℕ+ → Fin k),
    ∃ (x : ℕ → ℕ+) (cStar : Fin k), StrictMono x ∧
      ∀ m ∈ finiteSumsPNat (Set.range x), c m = cStar

/-- Definitional equality for `HindmanFiniteSums`. -/
theorem hindmanFiniteSums_def :
    HindmanFiniteSums =
      (∀ (k : ℕ) (c : ℕ+ → Fin k),
        ∃ (x : ℕ → ℕ+) (cStar : Fin k), StrictMono x ∧
          ∀ m ∈ finiteSumsPNat (Set.range x), c m = cStar) :=
  rfl

/-- **Theorem A** (Carlucci--D'Amico): for every invariant `k`-coloring `f` of `E(ℕ)`, there
exists an infinite strictly increasing sequence `s : ℕ → ℕ+` of positive integers such that `f`
is constant on all non-empty finite subsets of `s` of even cardinality. -/
def TheoremA : Prop :=
  ∀ (k : ℕ) (f : Finset ℕ → Fin k), IsAltSumInvariant f →
    ∃ (s : ℕ → ℕ+) (cStar : Fin k), StrictMono s ∧
      ∀ Y ∈ evenFiniteSubsets (Set.range (fun j ↦ (s j : ℕ))), f Y = cStar

/-- Definitional equality for `TheoremA`. -/
theorem theoremA_def :
    TheoremA =
      (∀ (k : ℕ) (f : Finset ℕ → Fin k), IsAltSumInvariant f →
        ∃ (s : ℕ → ℕ+) (cStar : Fin k), StrictMono s ∧
          ∀ Y ∈ evenFiniteSubsets (Set.range (fun j ↦ (s j : ℕ))), f Y = cStar) :=
  rfl

/-- Equivalent formulation of `HindmanFiniteSums` using `finiteSums` on `ℕ` (with positivity guard
`0 < m`). -/
theorem hindmanFiniteSums_iff_finiteSums :
    HindmanFiniteSums ↔
      ∀ (k : ℕ) (c : ℕ+ → Fin k),
        ∃ (x : ℕ → ℕ+) (cStar : Fin k), StrictMono x ∧
          ∀ m ∈ finiteSums (Set.range (fun j ↦ (x j : ℕ))),
            ∀ hm : 0 < m, c ⟨m, hm⟩ = cStar := by
  rw [hindmanFiniteSums_def]
  constructor
  · intro h k c
    obtain ⟨x, cStar, hx_mono, hx_const⟩ := h k c
    refine ⟨x, cStar, hx_mono, fun m hm hpos ↦ ?_⟩
    have hm' : (⟨m, hpos⟩ : ℕ+) ∈ finiteSumsPNat (Set.range x) :=
      (coe_mem_finiteSums_range_iff_of_injective hx_mono.injective).mp hm
    exact hx_const ⟨m, hpos⟩ hm'
  · intro h k c
    obtain ⟨x, cStar, hx_mono, hx_const⟩ := h k c
    refine ⟨x, cStar, hx_mono, fun m hm ↦ ?_⟩
    have hm' : (m : ℕ) ∈ finiteSums (Set.range (fun j ↦ (x j : ℕ))) :=
      (coe_mem_finiteSums_range_iff_of_injective hx_mono.injective).mpr hm
    exact hx_const (m : ℕ) hm' m.2

/-! ### 4. Counterexample showing Theorem A fails without invariance -/

/-- The 2-coloring of finite sets of natural numbers sending `Y` to `0` (blue) when
`Y.card % 3 = 2` and `1` (red) otherwise. -/
def modThreeCardColoring (Y : Finset ℕ) : Fin 2 :=
  if Y.card % 3 = 2 then 0 else 1

/-- Definitional equality for `modThreeCardColoring`. -/
theorem modThreeCardColoring_def (Y : Finset ℕ) :
    modThreeCardColoring Y = (if Y.card % 3 = 2 then 0 else 1) :=
  rfl

/-- `modThreeCardColoring` is not invariant under equality of `altDiffSum`: `{0, 2}` and
`{0, 1, 2, 3}` both have `altDiffSum = 2` but receive different colors. -/
theorem not_isAltSumInvariant_modThreeCardColoring :
    ¬ IsAltSumInvariant modThreeCardColoring := by
  intro hinv
  have hY2 : ({0, 2} : Finset ℕ) ∈ evenFiniteSubsets Set.univ :=
    ⟨⟨0, by simp⟩, ⟨1, by decide⟩, Set.subset_univ _⟩
  have hY4 : ({0, 1, 2, 3} : Finset ℕ) ∈ evenFiniteSubsets Set.univ :=
    ⟨⟨0, by simp⟩, ⟨2, by decide⟩, Set.subset_univ _⟩
  have hA2 : altDiffSum ({0, 2} : Finset ℕ) = 2 := by
    rw [altDiffSum_pair (by decide)]
  have hA4 : altDiffSum ({0, 1, 2, 3} : Finset ℕ) = 2 := by
    have hcard : ({0, 1, 2, 3} : Finset ℕ).card = 2 * 2 := by decide
    let f : Fin 4 → ℕ := fun i ↦ i.1
    have hf_mem : ∀ x : Fin 4, f x ∈ ({0, 1, 2, 3} : Finset ℕ) := by
      intro x
      fin_cases x <;> simp [f]
    have hf_mono : StrictMono f := fun a b hab ↦ hab
    rw [altDiffSum_eq_sum_of_strictMono hcard hf_mem hf_mono]
    decide
  have hcol := hinv hY2 hY4 (hA2.trans hA4.symm)
  simp [modThreeCardColoring_def] at hcol

/-- Every infinite subset `S : Set ℕ` contains elements of `E(S)` of cardinality `2` and `4`
on which `modThreeCardColoring` takes distinct values. -/
theorem exists_evenFiniteSubsets_card_two_and_four_of_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ Y₂ ∈ evenFiniteSubsets S, ∃ Y₄ ∈ evenFiniteSubsets S,
      Y₂.card = 2 ∧ Y₄.card = 4 ∧ modThreeCardColoring Y₂ ≠ modThreeCardColoring Y₄ := by
  obtain ⟨Y₄, hY₄_sub, hY₄_card⟩ := hS.exists_subset_card_eq 4
  obtain ⟨Y₂, hY₂_sub, hY₂_card⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ Y₄.card)
  have hY₂_mem : Y₂ ∈ evenFiniteSubsets S :=
    ⟨Finset.card_pos.mp (by omega), ⟨1, by omega⟩, (Finset.coe_subset.mpr hY₂_sub).trans hY₄_sub⟩
  have hY₄_mem : Y₄ ∈ evenFiniteSubsets S :=
    ⟨Finset.card_pos.mp (by omega), ⟨2, by omega⟩, hY₄_sub⟩
  refine ⟨Y₂, hY₂_mem, Y₄, hY₄_mem, hY₂_card, hY₄_card, ?_⟩
  simp [modThreeCardColoring_def, hY₂_card, hY₄_card]

/-- No infinite strictly increasing sequence of positive integers is monochromatic on `E(S)`
under `modThreeCardColoring`. -/
theorem not_monochromatic_modThreeCardColoring (s : ℕ → ℕ+) (hs : StrictMono s) (cStar : Fin 2) :
    ∃ Y ∈ evenFiniteSubsets (Set.range (fun j ↦ (s j : ℕ))),
      modThreeCardColoring Y ≠ cStar := by
  have hs_inj : Function.Injective (fun j ↦ (s j : ℕ)) :=
    fun a b h ↦ hs.injective (PNat.coe_inj.mp h)
  have hinf : (Set.range (fun j ↦ (s j : ℕ))).Infinite :=
    Set.infinite_range_of_injective hs_inj
  obtain ⟨Y₂, hY₂, Y₄, hY₄, _, _, hne⟩ :=
    exists_evenFiniteSubsets_card_two_and_four_of_infinite hinf
  by_cases h2 : modThreeCardColoring Y₂ = cStar
  · exact ⟨Y₄, hY₄, fun h4 ↦ hne (h2.trans h4.symm)⟩
  · exact ⟨Y₂, hY₂, h2⟩

/-- Without the invariance assumption, the conclusion of Theorem A fails (witnessed by
`modThreeCardColoring`). -/
theorem theoremA_false_without_invariance :
    ¬ ∀ (k : ℕ) (f : Finset ℕ → Fin k),
      ∃ (s : ℕ → ℕ+) (cStar : Fin k), StrictMono s ∧
        ∀ Y ∈ evenFiniteSubsets (Set.range (fun j ↦ (s j : ℕ))), f Y = cStar := by
  intro h
  obtain ⟨s, cStar, hs, hmono⟩ := h 2 modThreeCardColoring
  obtain ⟨Y, hY, hne⟩ := not_monochromatic_modThreeCardColoring s hs cStar
  exact hne (hmono Y hY)

/-- Subtype formulation of Theorem A where the coloring `f` is defined solely on
`evenFiniteSubsets Set.univ`. -/
def TheoremASubtype : Prop :=
  ∀ (k : ℕ) (f : evenFiniteSubsets Set.univ → Fin k),
    (∀ Y Z : evenFiniteSubsets Set.univ,
      altDiffSum Y.1 = altDiffSum Z.1 → f Y = f Z) →
    ∃ (s : ℕ → ℕ+) (cStar : Fin k), StrictMono s ∧
      ∀ (Y : Finset ℕ) (hY : Y ∈ evenFiniteSubsets (Set.range (fun j ↦ (s j : ℕ)))),
        f ⟨Y, evenFiniteSubsets_mono (Set.subset_univ _) hY⟩ = cStar

/-- Definitional equality for `TheoremASubtype`. -/
theorem theoremASubtype_def :
    TheoremASubtype =
      (∀ (k : ℕ) (f : evenFiniteSubsets Set.univ → Fin k),
        (∀ Y Z : evenFiniteSubsets Set.univ,
          altDiffSum Y.1 = altDiffSum Z.1 → f Y = f Z) →
        ∃ (s : ℕ → ℕ+) (cStar : Fin k), StrictMono s ∧
          ∀ (Y : Finset ℕ) (hY : Y ∈ evenFiniteSubsets (Set.range (fun j ↦ (s j : ℕ)))),
            f ⟨Y, evenFiniteSubsets_mono (Set.subset_univ _) hY⟩ = cStar) :=
  rfl

/-- Equivalence between `TheoremA` and its subtype formulation `TheoremASubtype`. -/
theorem theoremA_iff_subtype : TheoremA ↔ TheoremASubtype := by
  classical
  constructor
  · intro hA k f hf_inv
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have h01 : ({0, 1} : Finset ℕ) ∈ evenFiniteSubsets Set.univ :=
        ⟨⟨0, by simp⟩, ⟨1, by decide⟩, Set.subset_univ _⟩
      exact Fin.elim0 (f ⟨{0, 1}, h01⟩)
    · let f' : Finset ℕ → Fin k := fun Y ↦
        if h : Y ∈ evenFiniteSubsets Set.univ then f ⟨Y, h⟩ else ⟨0, hk_pos⟩
      have hf'_inv : IsAltSumInvariant f' := by
        intro Y Z hY hZ hEq
        simp only [f', hY, hZ, ↓reduceDIte]
        exact hf_inv ⟨Y, hY⟩ ⟨Z, hZ⟩ hEq
      obtain ⟨s, cStar, hs_mono, hs_const⟩ := hA k f' hf'_inv
      refine ⟨s, cStar, hs_mono, fun Y hY ↦ ?_⟩
      have hY_univ : Y ∈ evenFiniteSubsets Set.univ :=
        evenFiniteSubsets_mono (Set.subset_univ _) hY
      have hEq := hs_const Y hY
      simpa only [f', hY_univ, ↓reduceDIte] using hEq
  · intro hSub k f hf_inv
    let f' : evenFiniteSubsets Set.univ → Fin k := fun Y ↦ f Y.1
    have hf'_inv : ∀ Y Z : evenFiniteSubsets Set.univ,
        altDiffSum Y.1 = altDiffSum Z.1 → f' Y = f' Z :=
      fun Y Z hEq ↦ hf_inv Y.2 Z.2 hEq
    obtain ⟨s, cStar, hs_mono, hs_const⟩ := hSub k f' hf'_inv
    exact ⟨s, cStar, hs_mono, fun Y hY ↦ hs_const Y hY⟩

end Papers.arxiv_2609_37159
